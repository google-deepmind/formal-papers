module

public import PaperLib.InformationTheory.RenyiCapacity.Basic

import PaperLib.InformationTheory.Renyi.DataProcessing
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Young–Legendre Power Duality and Arimoto Variational Formulas

This module develops the convex-analytic variational framework for finite-alphabet Rényi channel
capacity $R_\alpha(W)$ across finite non-unit orders $\alpha \in (0, 1) \cup (1, \infty)$:

1. **Young–Legendre Power Duality**: scalar Young–Legendre conjugate inequalities and variational
   identities in both $r > 1$ and $0 < r < 1$, together with simplex Hölder–Legendre
   representations on nonempty finite alphabets in $\mathbb{R}$ and $[0, \infty]$.
2. **Norm-Power and Arimoto Variational Formulas**: optimization of $Z_\alpha(p, W)$ over
   $\mathrm{PMF}(X)$ and Arimoto's two-variable variational representations over $(p, V)$.

## Main declarations

- `InformationTheory.young_inequality_rpow`, `InformationTheory.young_inequality_rpow_eq_iff`,
  `InformationTheory.rpow_eq_iSup_legendre`, `InformationTheory.young_inequality_rpow_lt_one`,
  `InformationTheory.young_inequality_rpow_lt_one_eq_iff`,
  `InformationTheory.rpow_eq_legendre_of_lt_one_of_pos`,
  `InformationTheory.rpow_eq_iInf_legendre_of_lt_one`,
  `InformationTheory.sum_mul_rpow_le_of_lt_one`,
  `InformationTheory.exists_isMaxOn_sum_mul_rpow_of_lt_one`,
  `InformationTheory.rpow_sum_rpow_inv_eq_iSup_of_lt_one`,
  `InformationTheory.le_sum_mul_rpow_of_one_lt`,
  `InformationTheory.exists_isMinOn_sum_mul_rpow_of_one_lt`,
  `InformationTheory.rpow_sum_rpow_inv_eq_iInf_of_one_lt`,
  `InformationTheory.exists_ennreal_sum_mul_rpow_eq_of_one_lt`,
  `InformationTheory.ennreal_rpow_sum_rpow_inv_eq_iInf_of_one_lt`: Young–Legendre power duality
  and simplex Hölder–Legendre representations.
- `InformationTheory.isMaxOn_channelSibsonMutualInfo_iff_isMinOn_sibsonPartitionSum_of_lt_one`,
  `InformationTheory.isMaxOn_channelSibsonMutualInfo_iff_isMaxOn_sibsonPartitionSum_of_one_lt`,
  `InformationTheory.exists_isMinOn_sibsonPartitionSum_of_lt_one`,
  `InformationTheory.renyiCapacity_eq_log_iInf_sibsonPartitionSum_of_lt_one`,
  `InformationTheory.exists_isMaxOn_sibsonPartitionSum_of_one_lt`,
  `InformationTheory.renyiCapacity_eq_log_iSup_sibsonPartitionSum_of_one_lt`,
  `InformationTheory.arimotoObjective`, `InformationTheory.arimotoObjective_def`,
  `InformationTheory.earimotoObjective`, `InformationTheory.earimotoObjective_def`,
  `InformationTheory.exists_earimotoObjective_eq_of_lt_one`,
  `InformationTheory.ofReal_sibsonPartitionSum_eq_iInf_earimotoObjective_of_lt_one`,
  `InformationTheory.sibsonPartitionSum_eq_iInf_arimotoObjective_of_lt_one`,
  `InformationTheory.sibsonPartitionSum_eq_iSup_arimotoObjective_of_one_lt`,
  `InformationTheory.earimoto_variational_lt_one`,
  `InformationTheory.arimoto_variational_lt_one`,
  `InformationTheory.arimoto_variational_one_lt`: norm-power and Arimoto variational formulas.

## References

* Tina Shariat, Matt Hoogsteder-Riera, Marco Tomamichel, *Monotonicity of the Rényi channel
  capacity under non-signaling assisted channel simulation*, arXiv:2609.34213 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### Private PMF helper -/

section Helpers

private noncomputable def pmfOfNonnegSumOne {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∑ ω, f ω = 1) : PMF Ω :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (f ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hf0 ω, hf1, ENNReal.ofReal_one])

private lemma pmfOfNonnegSumOne_apply {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∑ ω, f ω = 1) (ω : Ω) :
    pmfOfNonnegSumOne f hf0 hf1 ω = ENNReal.ofReal (f ω) := rfl

private lemma toReal_pmfOfNonnegSumOne_apply {Ω : Type*} [Fintype Ω]
    (f : Ω → ℝ) (hf0 : ∀ ω, 0 ≤ f ω) (hf1 : ∑ ω, f ω = 1) (ω : Ω) :
    (pmfOfNonnegSumOne f hf0 hf1 ω).toReal = f ω :=
  ENNReal.toReal_ofReal (hf0 ω)

end Helpers

/-! ### Young–Legendre power duality and simplex Hölder–Legendre representations -/

section YoungLegendre

/-- **Scalar Young–Legendre inequality ($r > 1$)**: for $r > 1$ with conjugate exponent
$s = r / (r - 1)$ and $a, b \ge 0$, $a b \le a^r / r + b^s / s$. -/
theorem young_inequality_rpow {r a b : ℝ} (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ≤ a ^ r / r + b ^ (r / (r - 1)) / (r / (r - 1)) :=
  Real.young_inequality_of_nonneg ha hb (Real.HolderConjugate.conjExponent hr)

/-- **Equality characterization in Young's inequality ($r > 1$)**: for $r > 1$ and $a, b \ge 0$,
$a b = a^r / r + b^{r/(r-1)} / (r/(r-1))$ if and only if $a^r = b^{r/(r-1)}$. -/
theorem young_inequality_rpow_eq_iff {r a b : ℝ} (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b = a ^ r / r + b ^ (r / (r - 1)) / (r / (r - 1)) ↔ a ^ r = b ^ (r / (r - 1)) :=
  Real.young_inequality_eq_iff_of_nonneg ha hb (Real.HolderConjugate.conjExponent hr)

/-- **Legendre–Fenchel representation of $a^r$ ($r > 1$)**: for $r > 1$ and $a \ge 0$,
$a^r = \sup_{b \ge 0} (r a b - (r - 1) b^{r/(r-1)})$. -/
theorem rpow_eq_iSup_legendre {r a : ℝ} (hr : 1 < r) (ha : 0 ≤ a) :
    a ^ r = ⨆ b : {b : ℝ // 0 ≤ b}, (r * a * b.val - (r - 1) * b.val ^ (r / (r - 1))) := by
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hr1 : r - 1 ≠ 0 := (sub_pos.2 hr).ne'
  have hle : ∀ b : {b : ℝ // 0 ≤ b}, r * a * b.val - (r - 1) * b.val ^ (r / (r - 1)) ≤ a ^ r := by
    rintro ⟨b, hb⟩
    have hy := mul_le_mul_of_nonneg_left (young_inequality_rpow hr ha hb) hr₀.le
    have hs1 : r * (a ^ r / r) = a ^ r := mul_div_cancel₀ _ hr₀.ne'
    have hs2 : r * (b ^ (r / (r - 1)) / (r / (r - 1))) = (r - 1) * b ^ (r / (r - 1)) := by
      field_simp
    linarith
  have hbdd : BddAbove (Set.range fun b : {b : ℝ // 0 ≤ b} ↦
      r * a * b.val - (r - 1) * b.val ^ (r / (r - 1))) :=
    ⟨a ^ r, Set.forall_mem_range.2 hle⟩
  have : Nonempty {b : ℝ // 0 ≤ b} := ⟨⟨0, le_rfl⟩⟩
  refine le_antisymm ?_ (ciSup_le hle)
  let b₀ : {b : ℝ // 0 ≤ b} := ⟨a ^ (r - 1), Real.rpow_nonneg ha (r - 1)⟩
  refine le_ciSup_of_le hbdd b₀ ?_
  have h1 : a * b₀.val = a ^ r := by
    dsimp [b₀]
    rw [← Real.rpow_one_add' ha (by linarith : 1 + (r - 1) ≠ 0), add_sub_cancel]
  have h2 : b₀.val ^ (r / (r - 1)) = a ^ r := by
    dsimp [b₀]
    rw [← Real.rpow_mul ha, mul_div_cancel₀ _ hr1]
  rw [mul_assoc, h1, h2]
  ring_nf
  exact le_rfl

/-- **Scalar Young–Legendre inequality ($0 < r < 1$)**: for $0 < r < 1$, $a \ge 0$, and $b > 0$,
$a^r b^{1-r} \le r a + (1 - r) b$. -/
theorem young_inequality_rpow_lt_one {r a b : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (ha : 0 ≤ a) (hb : 0 < b) :
    a ^ r * b ^ (1 - r) ≤ r * a + (1 - r) * b :=
  Real.geom_mean_le_arith_mean2_weighted hr₀.le (sub_pos.2 hr₁).le ha hb.le
    (add_sub_cancel r 1)

/-- **Equality characterization in Young's inequality ($0 < r < 1$)**: for $0 < r < 1$,
$a \ge 0$, and $b > 0$, $a^r b^{1-r} = r a + (1 - r) b$ if and only if $a = b$. -/
theorem young_inequality_rpow_lt_one_eq_iff {r a b : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (ha : 0 ≤ a) (hb : 0 < b) :
    a ^ r * b ^ (1 - r) = r * a + (1 - r) * b ↔ a = b :=
  Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hr₀ (sub_pos.2 hr₁) ha hb.le
    (add_sub_cancel r 1)

/-- **Attainment of the sub-unit Legendre infimum ($0 < r < 1$, $a > 0$)**: at $c = a^{1-r} > 0$,
$r c^{-1} a + (1 - r) c^{r/(1-r)} = a^r$. -/
theorem rpow_eq_legendre_of_lt_one_of_pos {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 < a) :
    r * (a ^ (1 - r))⁻¹ * a + (1 - r) * (a ^ (1 - r)) ^ (r / (1 - r)) = a ^ r := by
  have h1r : 1 - r ≠ 0 := (sub_pos.2 hr₁).ne'
  have h1 : (a ^ (1 - r))⁻¹ * a = a ^ r := by
    rw [← Real.rpow_neg ha.le, mul_comm, ← Real.rpow_one_add' ha.le
      (by linarith : 1 + -(1 - r) ≠ 0), show (1 : ℝ) + -(1 - r) = r by ring]
  have h2 : (a ^ (1 - r)) ^ (r / (1 - r)) = a ^ r := by
    rw [← Real.rpow_mul ha.le, mul_div_cancel₀ _ h1r]
  rw [mul_assoc, h1, h2]
  ring

/-- **Legendre–Fenchel representation of $a^r$ ($0 < r < 1$)**: for $0 < r < 1$ and $a \ge 0$,
$a^r = \inf_{c > 0} (r c^{-1} a + (1 - r) c^{r/(1-r)})$. -/
theorem rpow_eq_iInf_legendre_of_lt_one {r a : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) (ha : 0 ≤ a) :
    a ^ r = ⨅ c : {c : ℝ // 0 < c}, (r * c.val⁻¹ * a + (1 - r) * c.val ^ (r / (1 - r))) := by
  have h1r_pos : 0 < 1 - r := sub_pos.2 hr₁
  have hle : ∀ c : {c : ℝ // 0 < c}, a ^ r ≤ r * c.val⁻¹ * a + (1 - r) * c.val ^ (r / (1 - r)) := by
    rintro ⟨c, hc⟩
    let b : ℝ := c ^ (1 - r)⁻¹
    have hb_pos : 0 < b := Real.rpow_pos_of_pos hc _
    have hbc : b ^ (1 - r) = c := by
      dsimp [b]
      rw [← Real.rpow_mul hc.le, inv_mul_cancel₀ h1r_pos.ne', Real.rpow_one]
    have hy := young_inequality_rpow_lt_one hr₀ hr₁ ha hb_pos
    rw [hbc] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (inv_pos.2 hc).le
    have h1 : c⁻¹ * (a ^ r * c) = a ^ r := by field_simp
    have h2 : c⁻¹ * (r * a + (1 - r) * b) =
        r * c⁻¹ * a + (1 - r) * c ^ (r / (1 - r)) := by
      have hc1 : c⁻¹ = c ^ (-1 : ℝ) := by
        calc c⁻¹ = (c ^ (1 : ℝ))⁻¹ := by rw [Real.rpow_one]
          _ = c ^ (-1 : ℝ) := (Real.rpow_neg hc.le 1).symm
      have hcb : c⁻¹ * b = c ^ (r / (1 - r)) := by
        dsimp [b]
        rw [hc1, ← Real.rpow_add hc, show (-1 : ℝ) + (1 - r)⁻¹ = r / (1 - r) by field_simp; ring]
      calc c⁻¹ * (r * a + (1 - r) * b)
          = r * c⁻¹ * a + (1 - r) * (c⁻¹ * b) := by ring
        _ = r * c⁻¹ * a + (1 - r) * c ^ (r / (1 - r)) := by rw [hcb]
    linarith
  have hbdd : BddBelow (Set.range fun c : {c : ℝ // 0 < c} ↦
      r * c.val⁻¹ * a + (1 - r) * c.val ^ (r / (1 - r))) :=
    ⟨a ^ r, Set.forall_mem_range.2 hle⟩
  refine le_antisymm (le_ciInf hle) ?_
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [Real.zero_rpow hr₀.ne']
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [zero_add]
    have hexp_pos : 0 < r / (1 - r) := div_pos hr₀ h1r_pos
    let c₀ : {c : ℝ // 0 < c} :=
      ⟨(ε / (2 * (1 - r))) ^ (r / (1 - r))⁻¹, Real.rpow_pos_of_pos (by positivity) _⟩
    refine (ciInf_le hbdd c₀).trans_lt ?_
    have hc₀_pow : c₀.val ^ (r / (1 - r)) = ε / (2 * (1 - r)) := by
      dsimp [c₀]
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one]
    have hval : r * c₀.val⁻¹ * 0 + (1 - r) * c₀.val ^ (r / (1 - r)) = ε / 2 := by
      rw [mul_zero, zero_add, hc₀_pow]
      field_simp
    linarith
  · exact (ciInf_le hbdd ⟨a ^ (1 - r), Real.rpow_pos_of_pos ha_pos _⟩).trans_eq
      (rpow_eq_legendre_of_lt_one_of_pos hr₀ hr₁ ha_pos)

end YoungLegendre

section SimplexHolderLegendre

private lemma sum_mul_rpow_eq_self_of_pos {Y : Type*} [Fintype Y] {α : ℝ} (hα₀ : 0 < α)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) (hS : 0 < ∑ y : Y, u y ^ α⁻¹) :
    let S : ℝ := ∑ y : Y, u y ^ α⁻¹
    let q : PMF Y := pmfOfNonnegSumOne (fun y ↦ u y ^ α⁻¹ / S)
      (fun y ↦ div_nonneg (Real.rpow_nonneg (hu y) α⁻¹) hS.le)
      (by rw [← Finset.sum_div, div_self hS.ne'])
    (∀ y, 0 < u y → 0 < q y) ∧
      ∑ y : Y, u y * (q y).toReal ^ (1 - α) = S ^ α := by
  intro S q
  have hq_toReal : ∀ y, (q y).toReal = u y ^ α⁻¹ / S :=
    toReal_pmfOfNonnegSumOne_apply _ _ _
  refine ⟨fun y hy ↦ ?_, ?_⟩
  · rw [pmfOfNonnegSumOne_apply, ENNReal.ofReal_pos]
    exact div_pos (Real.rpow_pos_of_pos hy α⁻¹) hS
  · have hterm : ∀ y : Y, u y * (q y).toReal ^ (1 - α) = S ^ (α - 1) * u y ^ α⁻¹ := fun y ↦ by
      rw [hq_toReal y]
      rcases (hu y).eq_or_lt with hy0 | hy_pos
      · rw [← hy0, zero_mul, Real.zero_rpow (inv_ne_zero hα₀.ne'), mul_zero]
      · have hexp_ne : 1 + (α⁻¹ - 1) ≠ 0 := by
          rw [add_sub_cancel]
          exact inv_ne_zero hα₀.ne'
        rw [Real.div_rpow (Real.rpow_nonneg hy_pos.le α⁻¹) hS.le,
          ← Real.rpow_mul hy_pos.le, div_eq_mul_inv, ← Real.rpow_neg hS.le,
          show α⁻¹ * (1 - α) = α⁻¹ - 1 by field_simp,
          show -(1 - α) = α - 1 by ring]
        calc u y * (u y ^ (α⁻¹ - 1) * S ^ (α - 1))
            = S ^ (α - 1) * (u y * u y ^ (α⁻¹ - 1)) := by ring
          _ = S ^ (α - 1) * u y ^ α⁻¹ := by
              rw [← Real.rpow_one_add' hy_pos.le hexp_ne, add_sub_cancel]
    simp_rw [hterm, ← Finset.mul_sum]
    change S ^ (α - 1) * S = S ^ α
    rw [← Real.rpow_add_one hS.ne' (α - 1), sub_add_cancel]

private lemma young_term_le_of_lt_one {α u S q : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hu : 0 ≤ u) (hS : 0 < S) (hq : 0 ≤ q) :
    u * q ^ (1 - α) / S ^ α ≤ α * (u ^ α⁻¹ / S) + (1 - α) * q ∧
      (u * q ^ (1 - α) / S ^ α = α * (u ^ α⁻¹ / S) + (1 - α) * q ↔ u ^ α⁻¹ / S = q) := by
  have hr : 1 < α⁻¹ := (one_lt_inv₀ hα₀).mpr hα₁
  have hSa_pos : 0 < S ^ α := Real.rpow_pos_of_pos hS α
  have hconj : α⁻¹ / (α⁻¹ - 1) = (1 - α)⁻¹ := by field_simp
  have h1 : (u / S ^ α) ^ α⁻¹ / α⁻¹ = α * (u ^ α⁻¹ / S) := by
    rw [Real.div_rpow hu hSa_pos.le, ← Real.rpow_mul hS.le,
      mul_inv_cancel₀ hα₀.ne', Real.rpow_one, div_eq_inv_mul, inv_inv, mul_div_assoc']
  have h2 : (q ^ (1 - α)) ^ (1 - α)⁻¹ / (1 - α)⁻¹ = (1 - α) * q := by
    rw [← Real.rpow_mul hq, mul_inv_cancel₀ (sub_pos.2 hα₁).ne',
      Real.rpow_one, div_eq_inv_mul, inv_inv]
  have hy := young_inequality_rpow hr (div_nonneg hu hSa_pos.le) (Real.rpow_nonneg hq (1 - α))
  have heq := young_inequality_rpow_eq_iff hr (div_nonneg hu hSa_pos.le)
    (Real.rpow_nonneg hq (1 - α))
  rw [hconj, h1, h2] at hy heq
  have hmul : u * q ^ (1 - α) / S ^ α = (u / S ^ α) * q ^ (1 - α) := by ring
  rw [← hmul] at hy heq
  refine ⟨hy, heq.trans ?_⟩
  rw [Real.div_rpow hu hSa_pos.le, ← Real.rpow_mul hS.le, mul_inv_cancel₀ hα₀.ne', Real.rpow_one,
    ← Real.rpow_mul hq, mul_inv_cancel₀ (sub_pos.2 hα₁).ne', Real.rpow_one]

/-- **Simplex Hölder upper bound ($0 < \alpha < 1$)**: for $0 < \alpha < 1$,
$u : Y \to \mathbb{R}_{\ge 0}$, and $q \in \mathrm{PMF}(Y)$,
$\sum_y u(y) q(y)^{1 - \alpha} \le (\sum_y u(y)^{1/\alpha})^\alpha$. -/
theorem sum_mul_rpow_le_of_lt_one {Y : Type*} [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) (q : PMF Y) :
    ∑ y : Y, u y * (q y).toReal ^ (1 - α) ≤ (∑ y : Y, u y ^ α⁻¹) ^ α := by
  set S : ℝ := ∑ y : Y, u y ^ α⁻¹
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hu y) α⁻¹
  rcases hS_nn.eq_or_lt with hS0 | hS_pos
  · have hu0 : ∀ y : Y, u y = 0 := fun y ↦ by
      have hterm : u y ^ α⁻¹ = 0 := le_antisymm
        ((Finset.single_le_sum (fun y' _ ↦ Real.rpow_nonneg (hu y') α⁻¹)
          (Finset.mem_univ y)).trans hS0.symm.le)
        (Real.rpow_nonneg (hu y) α⁻¹)
      by_contra hne
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (hu y) (Ne.symm hne)) α⁻¹).ne' hterm
    simp [S, hu0, Real.zero_rpow (inv_ne_zero hα₀.ne'), Real.zero_rpow hα₀.ne']
  · have hSa_pos : 0 < S ^ α := Real.rpow_pos_of_pos hS_pos α
    have hsum : (∑ y : Y, u y * (q y).toReal ^ (1 - α)) / S ^ α ≤ 1 := by
      rw [Finset.sum_div]
      calc ∑ y : Y, u y * (q y).toReal ^ (1 - α) / S ^ α
          ≤ ∑ y : Y, (α * (u y ^ α⁻¹ / S) + (1 - α) * (q y).toReal) :=
            Finset.sum_le_sum fun y _ ↦
              (young_term_le_of_lt_one hα₀ hα₁ (hu y) hS_pos ENNReal.toReal_nonneg).1
        _ = α * (∑ y : Y, u y ^ α⁻¹ / S) + (1 - α) * ∑ y : Y, (q y).toReal := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = 1 := by
            rw [← Finset.sum_div, div_self hS_pos.ne', q.sum_toReal_eq_one]
            ring
    exact (div_le_one hSa_pos).1 hsum

/-- **Attainment and uniqueness for the simplex Hölder supremum ($0 < \alpha < 1$)**:
when `Nonempty Y`, the maximum over $\mathrm{PMF}(Y)$ is attained, and uniquely so when
$u \not\equiv 0$. -/
theorem exists_isMaxOn_sum_mul_rpow_of_lt_one {Y : Type*} [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) :
    ∃ qStar : PMF Y,
      IsMaxOn (fun q : PMF Y ↦ ∑ y : Y, u y * (q y).toReal ^ (1 - α)) Set.univ qStar ∧
      (∑ y : Y, u y * (qStar y).toReal ^ (1 - α)) = (∑ y : Y, u y ^ α⁻¹) ^ α ∧
      ((∃ y : Y, 0 < u y) →
        ∀ q : PMF Y, ∑ y : Y, u y * (q y).toReal ^ (1 - α) = (∑ y : Y, u y ^ α⁻¹) ^ α →
          q = qStar) := by
  set S : ℝ := ∑ y : Y, u y ^ α⁻¹
  by_cases hne : ∃ y : Y, 0 < u y
  · obtain ⟨y₀, hy₀⟩ := hne
    have hS : 0 < S := (Real.rpow_pos_of_pos hy₀ α⁻¹).trans_le
      (Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (hu y) α⁻¹) (Finset.mem_univ y₀))
    let qStar : PMF Y := pmfOfNonnegSumOne (fun y ↦ u y ^ α⁻¹ / S)
      (fun y ↦ div_nonneg (Real.rpow_nonneg (hu y) α⁻¹) hS.le)
      (by rw [← Finset.sum_div, div_self hS.ne'])
    have hqStar_eq : ∑ y : Y, u y * (qStar y).toReal ^ (1 - α) = S ^ α :=
      (sum_mul_rpow_eq_self_of_pos hα₀ hu hS).2
    refine ⟨qStar, fun q _ ↦ (sum_mul_rpow_le_of_lt_one hα₀ hα₁ hu q).trans_eq hqStar_eq.symm,
      hqStar_eq, fun _ q hq ↦ ?_⟩
    have hSa_pos : 0 < S ^ α := Real.rpow_pos_of_pos hS α
    have hsum_eq : ∑ y : Y, (α * (u y ^ α⁻¹ / S) + (1 - α) * (q y).toReal -
        u y * (q y).toReal ^ (1 - α) / S ^ α) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.sum_div, div_self hS.ne', q.sum_toReal_eq_one, ← Finset.sum_div, hq,
        div_self hSa_pos.ne']
      ring
    have hterm_eq : ∀ y ∈ Finset.univ, α * (u y ^ α⁻¹ / S) + (1 - α) * (q y).toReal -
        u y * (q y).toReal ^ (1 - α) / S ^ α = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sub_nonneg.2
        (young_term_le_of_lt_one hα₀ hα₁ (hu y) hS ENNReal.toReal_nonneg).1).1 hsum_eq
    ext y
    have hpow_eq := (young_term_le_of_lt_one hα₀ hα₁ (hu y) hS ENNReal.toReal_nonneg).2.1
      (sub_eq_zero.1 (hterm_eq y (Finset.mem_univ y))).symm
    rw [pmfOfNonnegSumOne_apply, hpow_eq, ENNReal.ofReal_toReal (q.apply_ne_top y)]
  · push Not at hne
    have hu0 : ∀ y : Y, u y = 0 := fun y ↦ le_antisymm (hne y) (hu y)
    refine ⟨PMF.uniformFintype Y, fun q _ ↦ by simp [hu0], by
      simp [S, hu0, Real.zero_rpow (inv_ne_zero hα₀.ne'), Real.zero_rpow hα₀.ne'],
      fun ⟨y, hy⟩ ↦ absurd hy (not_lt.2 (hne y))⟩

/-- **Simplex Hölder–Legendre supremum identity ($0 < \alpha < 1$)**: for $0 < \alpha < 1$,
`Nonempty Y`, and $u : Y \to \mathbb{R}_{\ge 0}$,
$(\sum_y u(y)^{1/\alpha})^\alpha = \sup_{q \in \mathrm{PMF}(Y)} \sum_y u(y) q(y)^{1-\alpha}$. -/
theorem rpow_sum_rpow_inv_eq_iSup_of_lt_one {Y : Type*} [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) :
    (∑ y : Y, u y ^ α⁻¹) ^ α = ⨆ q : PMF Y, ∑ y : Y, u y * (q y).toReal ^ (1 - α) := by
  obtain ⟨qStar, hmax, hval, _⟩ := exists_isMaxOn_sum_mul_rpow_of_lt_one hα₀ hα₁ hu
  have hbdd : BddAbove (Set.range fun q : PMF Y ↦ ∑ y : Y, u y * (q y).toReal ^ (1 - α)) :=
    ⟨∑ y : Y, u y * (qStar y).toReal ^ (1 - α),
      Set.forall_mem_range.2 fun q ↦ hmax (mem_univ q)⟩
  exact le_antisymm (hval ▸ le_ciSup hbdd qStar)
    (ciSup_le fun q ↦ sum_mul_rpow_le_of_lt_one hα₀ hα₁ hu q)

/-- **Simplex reverse Hölder lower bound ($\alpha > 1$)**: for $\alpha > 1$,
$u : Y \to \mathbb{R}_{\ge 0}$, and $q \in \mathrm{PMF}(Y)$ with
$\forall y,\; 0 < u(y) \to 0 < q(y)$,
$(\sum_y u(y)^{1/\alpha})^\alpha \le \sum_y u(y) q(y)^{1-\alpha}$. -/
theorem le_sum_mul_rpow_of_one_lt {Y : Type*} [Fintype Y] {α : ℝ} (hα : 1 < α)
    {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) (q : PMF Y) (hq : ∀ y, 0 < u y → 0 < q y) :
    (∑ y : Y, u y ^ α⁻¹) ^ α ≤ ∑ y : Y, u y * (q y).toReal ^ (1 - α) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  set S : ℝ := ∑ y : Y, u y ^ α⁻¹
  set T : ℝ := ∑ y : Y, u y * (q y).toReal ^ (1 - α)
  by_cases hne : ∃ y : Y, 0 < u y
  · obtain ⟨y₀, hy₀⟩ := hne
    have hqy₀ : 0 < (q y₀).toReal := ENNReal.toReal_pos (hq y₀ hy₀).ne' (q.apply_ne_top y₀)
    have hT_pos : 0 < T :=
      (mul_pos hy₀ (Real.rpow_pos_of_pos hqy₀ (1 - α))).trans_le
        (Finset.single_le_sum (fun y _ ↦ mul_nonneg (hu y)
          (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))) (Finset.mem_univ y₀))
    have hterm : ∀ y : Y, u y ^ α⁻¹ / T ^ α⁻¹ ≤
        α⁻¹ * (u y * (q y).toReal ^ (1 - α) / T) + (α - 1) / α * (q y).toReal := fun y ↦ by
      rcases (hu y).eq_or_lt with hy0 | hy_pos
      · rw [← hy0, Real.zero_rpow (inv_ne_zero hα₀.ne'), zero_div, zero_mul, zero_div, mul_zero,
          zero_add]
        exact mul_nonneg (div_nonneg (sub_pos.2 hα).le hα₀.le) ENNReal.toReal_nonneg
      · have hqy : 0 < (q y).toReal := ENNReal.toReal_pos (hq y hy_pos).ne' (q.apply_ne_top y)
        let a : ℝ := (u y * (q y).toReal ^ (1 - α) / T) ^ α⁻¹
        let b : ℝ := (q y).toReal ^ ((α - 1) / α)
        have ha0 : 0 ≤ a := Real.rpow_nonneg (div_nonneg (mul_nonneg hy_pos.le
          (Real.rpow_nonneg hqy.le (1 - α))) hT_pos.le) α⁻¹
        have hb0 : 0 ≤ b := Real.rpow_nonneg hqy.le _
        have hy := young_inequality_rpow hα ha0 hb0
        have hab : a * b = u y ^ α⁻¹ / T ^ α⁻¹ := by
          dsimp [a, b]
          rw [Real.div_rpow (mul_nonneg hy_pos.le (Real.rpow_nonneg hqy.le (1 - α))) hT_pos.le,
            Real.mul_rpow hy_pos.le (Real.rpow_nonneg hqy.le (1 - α)),
            ← Real.rpow_mul hqy.le, div_mul_eq_mul_div, mul_assoc, ← Real.rpow_add hqy,
            show (1 - α) * α⁻¹ + (α - 1) / α = 0 by field_simp; ring,
            Real.rpow_zero, mul_one]
        have ha_pow : a ^ α / α = α⁻¹ * (u y * (q y).toReal ^ (1 - α) / T) := by
          dsimp [a]
          rw [← Real.rpow_mul (div_nonneg (mul_nonneg hy_pos.le
            (Real.rpow_nonneg hqy.le (1 - α))) hT_pos.le), inv_mul_cancel₀ hα₀.ne',
            Real.rpow_one, div_eq_inv_mul]
        have hb_pow : b ^ (α / (α - 1)) / (α / (α - 1)) = (α - 1) / α * (q y).toReal := by
          dsimp [b]
          rw [← Real.rpow_mul hqy.le,
            show (α - 1) / α * (α / (α - 1)) = 1 by field_simp,
            Real.rpow_one, div_eq_inv_mul, inv_div]
        rwa [hab, ha_pow, hb_pow] at hy
    have hS_le : S ≤ T ^ α⁻¹ := by
      have hTa_pos : 0 < T ^ α⁻¹ := Real.rpow_pos_of_pos hT_pos α⁻¹
      have hdiv : S / T ^ α⁻¹ ≤ 1 := by
        rw [Finset.sum_div]
        calc ∑ y : Y, u y ^ α⁻¹ / T ^ α⁻¹
            ≤ ∑ y : Y, (α⁻¹ * (u y * (q y).toReal ^ (1 - α) / T) +
                (α - 1) / α * (q y).toReal) := Finset.sum_le_sum fun y _ ↦ hterm y
          _ = α⁻¹ * (∑ y : Y, u y * (q y).toReal ^ (1 - α) / T) +
                (α - 1) / α * ∑ y : Y, (q y).toReal := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          _ = 1 := by
              rw [← Finset.sum_div, div_self hT_pos.ne', q.sum_toReal_eq_one]
              field_simp
              ring
      exact (div_le_one hTa_pos).1 hdiv
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun y _ ↦ Real.rpow_nonneg (hu y) α⁻¹
    calc S ^ α ≤ (T ^ α⁻¹) ^ α := Real.rpow_le_rpow hS_nn hS_le hα₀.le
      _ = T := by rw [← Real.rpow_mul hT_pos.le, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
  · push Not at hne
    have hu0 : ∀ y : Y, u y = 0 := fun y ↦ le_antisymm (hne y) (hu y)
    simp [S, T, hu0, Real.zero_rpow (inv_ne_zero hα₀.ne'), Real.zero_rpow hα₀.ne']

/-- **Attainment for the simplex reverse Hölder infimum ($\alpha > 1$)**: when `Nonempty Y`,
the infimum over covering $q \in \mathrm{PMF}(Y)$ is attained. -/
theorem exists_isMinOn_sum_mul_rpow_of_one_lt {Y : Type*} [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα : 1 < α) {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) :
    ∃ qStar : {q : PMF Y // ∀ y, 0 < u y → 0 < q y},
      IsMinOn (fun q : {q : PMF Y // ∀ y, 0 < u y → 0 < q y} ↦
        ∑ y : Y, u y * (q.val y).toReal ^ (1 - α)) Set.univ qStar ∧
      (∑ y : Y, u y * (qStar.val y).toReal ^ (1 - α)) = (∑ y : Y, u y ^ α⁻¹) ^ α := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  set S : ℝ := ∑ y : Y, u y ^ α⁻¹
  by_cases hne : ∃ y : Y, 0 < u y
  · obtain ⟨y₀, hy₀⟩ := hne
    have hS : 0 < S := (Real.rpow_pos_of_pos hy₀ α⁻¹).trans_le
      (Finset.single_le_sum (fun y _ ↦ Real.rpow_nonneg (hu y) α⁻¹) (Finset.mem_univ y₀))
    let q0 : PMF Y := pmfOfNonnegSumOne (fun y ↦ u y ^ α⁻¹ / S)
      (fun y ↦ div_nonneg (Real.rpow_nonneg (hu y) α⁻¹) hS.le)
      (by rw [← Finset.sum_div, div_self hS.ne'])
    obtain ⟨hq0_pos, hq0_eq⟩ := sum_mul_rpow_eq_self_of_pos hα₀ hu hS
    refine ⟨⟨q0, hq0_pos⟩,
      fun q _ ↦ hq0_eq.le.trans (le_sum_mul_rpow_of_one_lt hα hu q.val q.property), hq0_eq⟩
  · push Not at hne
    have hu0 : ∀ y : Y, u y = 0 := fun y ↦ le_antisymm (hne y) (hu y)
    refine ⟨⟨PMF.uniformFintype Y, fun y hy ↦ absurd hy (not_lt.2 (hne y))⟩,
      fun q _ ↦ by simp [hu0], by
        simp [S, hu0, Real.zero_rpow (inv_ne_zero hα₀.ne'), Real.zero_rpow hα₀.ne']⟩

/-- **Simplex Hölder–Legendre infimum identity in $\mathbb{R}$ ($\alpha > 1$)**: for $\alpha > 1$,
`Nonempty Y`, and $u : Y \to \mathbb{R}_{\ge 0}$,
$(\sum_y u(y)^{1/\alpha})^\alpha =
  \inf_{q : \forall y,\, 0 < u(y) \to 0 < q(y)} \sum_y u(y) q(y)^{1-\alpha}$. -/
theorem rpow_sum_rpow_inv_eq_iInf_of_one_lt {Y : Type*} [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα : 1 < α) {u : Y → ℝ} (hu : ∀ y, 0 ≤ u y) :
    (∑ y : Y, u y ^ α⁻¹) ^ α =
      ⨅ q : {q : PMF Y // ∀ y, 0 < u y → 0 < q y},
        ∑ y : Y, u y * (q.val y).toReal ^ (1 - α) := by
  obtain ⟨qStar, hmin, hval⟩ := exists_isMinOn_sum_mul_rpow_of_one_lt hα hu
  let _ : Nonempty {q : PMF Y // ∀ y, 0 < u y → 0 < q y} := ⟨qStar⟩
  have hbdd : BddBelow (Set.range fun q : {q : PMF Y // ∀ y, 0 < u y → 0 < q y} ↦
      ∑ y : Y, u y * (q.val y).toReal ^ (1 - α)) :=
    ⟨∑ y : Y, u y * (qStar.val y).toReal ^ (1 - α),
      Set.forall_mem_range.2 fun q ↦ hmin (mem_univ q)⟩
  exact le_antisymm (le_ciInf fun q ↦ le_sum_mul_rpow_of_one_lt hα hu q.val q.property)
    ((ciInf_le hbdd qStar).trans_eq hval)

/-- **Simplex Hölder–Legendre infimum identity and attainment in $[0, \infty]$ ($\alpha > 1$)**:
for $\alpha > 1$, `Nonempty Y`, and $u : Y \to [0, \infty]$,
$(\sum_y u(y)^{1/\alpha})^\alpha = \inf_{q \in \mathrm{PMF}(Y)} \sum_y u(y) q(y)^{1-\alpha}$,
with attainment when $u$ is finite-valued. -/
theorem exists_ennreal_sum_mul_rpow_eq_of_one_lt {Y : Type*} [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα : 1 < α) {u : Y → ℝ≥0∞} (hu : ∀ y, u y ≠ ⊤) :
    ∃ qStar : PMF Y,
      (∀ q : PMF Y, (∑ y : Y, u y ^ α⁻¹) ^ α ≤ ∑ y : Y, u y * q y ^ (1 - α)) ∧
      (∑ y : Y, u y * qStar y ^ (1 - α)) = (∑ y : Y, u y ^ α⁻¹) ^ α := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  let ur : Y → ℝ := fun y ↦ (u y).toReal
  have hur : ∀ y, 0 ≤ ur y := fun _ ↦ ENNReal.toReal_nonneg
  have hu_eq : ∀ y, u y = ENNReal.ofReal (ur y) := fun y ↦ (ENNReal.ofReal_toReal (hu y)).symm
  have hLHS : (∑ y : Y, u y ^ α⁻¹) ^ α = ENNReal.ofReal ((∑ y : Y, ur y ^ α⁻¹) ^ α) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun y _ ↦
      Real.rpow_nonneg (hur y) α⁻¹) hα₀.le]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Real.rpow_nonneg (hur y) α⁻¹]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hu_eq y, ENNReal.ofReal_rpow_of_nonneg (hur y) (inv_nonneg.2 hα₀.le)]
  obtain ⟨qStar, _, hval⟩ := exists_isMinOn_sum_mul_rpow_of_one_lt hα hur
  have hcover_eq : ∀ q : PMF Y, (∀ y, 0 < u y → 0 < q y) →
      ∑ y : Y, u y * q y ^ (1 - α) =
        ENNReal.ofReal (∑ y : Y, ur y * (q y).toReal ^ (1 - α)) := by
    intro q hq
    rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
      mul_nonneg (hur y) (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rcases eq_or_ne (u y) 0 with hy0 | hy_ne
    · simp [ur, hy0]
    · have hy_pos : 0 < u y := pos_iff_ne_zero.2 hy_ne
      have hqy_pos : 0 < (q y).toReal := ENNReal.toReal_pos (hq y hy_pos).ne' (q.apply_ne_top y)
      rw [ENNReal.ofReal_mul (hur y), hu_eq y]
      congr 1
      rw [← ENNReal.ofReal_rpow_of_pos hqy_pos, ENNReal.ofReal_toReal (q.apply_ne_top y)]
  have hqStar_cov : ∀ y, 0 < u y → 0 < qStar.val y := fun y hy ↦
    qStar.property y (ENNReal.toReal_pos hy.ne' (hu y))
  refine ⟨qStar.val, fun q ↦ ?_, (hcover_eq qStar.val hqStar_cov).trans (by rw [hval, hLHS])⟩
  by_cases hq : ∀ y, 0 < u y → 0 < q y
  · rw [hLHS, hcover_eq q hq]
    exact ENNReal.ofReal_le_ofReal (le_sum_mul_rpow_of_one_lt hα hur q fun y hy ↦
      hq y (hu_eq y ▸ ENNReal.ofReal_pos.2 hy))
  · push Not at hq
    obtain ⟨y₀, hy₀_pos, hy₀_zero⟩ := hq
    have hq0 : q y₀ = 0 := nonpos_iff_eq_zero.1 hy₀_zero
    have htop : u y₀ * q y₀ ^ (1 - α) = ⊤ := by
      rw [hq0, ENNReal.zero_rpow_of_neg (sub_neg.2 hα), ENNReal.mul_top hy₀_pos.ne']
    have hsum_top : ∑ y : Y, u y * q y ^ (1 - α) = ⊤ :=
      top_unique (htop ▸ Finset.single_le_sum (f := fun y : Y ↦ u y * q y ^ (1 - α))
        (fun _ _ ↦ zero_le) (Finset.mem_univ y₀))
    rw [hsum_top]
    exact le_top

/-- **Simplex Hölder–Legendre infimum identity in $[0, \infty]$ ($\alpha > 1$)**: for $\alpha > 1$,
`Nonempty Y`, and $u : Y \to [0, \infty]$,
$(\sum_y u(y)^{1/\alpha})^\alpha = \inf_{q \in \mathrm{PMF}(Y)} \sum_y u(y) q(y)^{1-\alpha}$. -/
theorem ennreal_rpow_sum_rpow_inv_eq_iInf_of_one_lt {Y : Type*} [Fintype Y] [Nonempty Y]
    {α : ℝ} (hα : 1 < α) (u : Y → ℝ≥0∞) :
    (∑ y : Y, u y ^ α⁻¹) ^ α = ⨅ q : PMF Y, ∑ y : Y, u y * q y ^ (1 - α) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  by_cases htop : ∃ y₀ : Y, u y₀ = ⊤
  · obtain ⟨y₀, hy₀⟩ := htop
    have hLHS : (∑ y : Y, u y ^ α⁻¹) ^ α = ⊤ := by
      have h1 : u y₀ ^ α⁻¹ = ⊤ := by simp [hy₀, inv_pos.2 hα₀]
      have h2 : ∑ y : Y, u y ^ α⁻¹ = ⊤ :=
        top_unique (h1 ▸ Finset.single_le_sum (f := fun y : Y ↦ u y ^ α⁻¹)
          (fun _ _ ↦ zero_le) (Finset.mem_univ y₀))
      simp [h2, hα₀]
    have hRHS : (⨅ q : PMF Y, ∑ y : Y, u y * q y ^ (1 - α)) = ⊤ := by
      refine top_unique (le_iInf fun q ↦ ?_)
      have hq_pos : 0 < q y₀ ^ (1 - α) := by
        rcases eq_or_ne (q y₀) 0 with h0 | hne
        · simp [h0, ENNReal.zero_rpow_of_neg (sub_neg.2 hα)]
        · exact ENNReal.rpow_pos (pos_iff_ne_zero.2 hne) (q.apply_ne_top y₀)
      have hterm : u y₀ * q y₀ ^ (1 - α) = ⊤ := by
        rw [hy₀, ENNReal.top_mul hq_pos.ne']
      exact hterm ▸ Finset.single_le_sum (f := fun y : Y ↦ u y * q y ^ (1 - α))
        (fun _ _ ↦ zero_le) (Finset.mem_univ y₀)
    rw [hLHS, hRHS]
  · push Not at htop
    obtain ⟨qStar, hle, heq⟩ := exists_ennreal_sum_mul_rpow_eq_of_one_lt hα htop
    exact le_antisymm (le_iInf hle) ((iInf_le _ qStar).trans_eq heq)

end SimplexHolderLegendre

/-! ### Norm-power and Arimoto variational formulas -/

section NormPowerAndArimoto

/-- For $0 < \alpha < 1$, maximizing $I_\alpha(p, W)$ over $p \in \mathrm{PMF}(X)$ is equivalent to
minimizing the Sibson partition sum $Z_\alpha(p, W)$. -/
theorem isMaxOn_channelSibsonMutualInfo_iff_isMinOn_sibsonPartitionSum_of_lt_one
    {X Y : Type*} [Fintype X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (W : DiscreteChannel X Y) (p : PMF X) :
    IsMaxOn (fun p' : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p' W) Set.univ p ↔
      IsMinOn (fun p' : PMF X ↦ sibsonPartitionSum α p' W) Set.univ p := by
  have hneg : α / (α - 1) < 0 := div_neg_of_pos_of_neg hα₀ (sub_neg.2 hα₁)
  refine ⟨fun hmax p' _ ↦ ?_, fun hmin p' _ ↦ ?_⟩
  · have hle := hmax (mem_univ p')
    change channelSibsonMutualInfo (ENNReal.ofReal α) p' W ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) p W at hle
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁.ne,
      channelSibsonMutualInfo_ofReal_eq hα₀ hα₁.ne] at hle
    have hlog : Real.log (sibsonPartitionSum α p W) ≤ Real.log (sibsonPartitionSum α p' W) := by
      by_contra! hlt
      exact (not_lt.2 hle) (mul_lt_mul_of_neg_left hlt hneg)
    exact (Real.log_le_log_iff (sibsonPartitionSum_pos α p W)
      (sibsonPartitionSum_pos α p' W)).1 hlog
  · change channelSibsonMutualInfo (ENNReal.ofReal α) p' W ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) p W
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα₁.ne,
      channelSibsonMutualInfo_ofReal_eq hα₀ hα₁.ne]
    have hlog : Real.log (sibsonPartitionSum α p W) ≤ Real.log (sibsonPartitionSum α p' W) :=
      (Real.log_le_log_iff (sibsonPartitionSum_pos α p W)
        (sibsonPartitionSum_pos α p' W)).2 (hmin (mem_univ p'))
    exact mul_le_mul_of_nonpos_left hlog hneg.le

/-- For $\alpha > 1$, maximizing $I_\alpha(p, W)$ over $p \in \mathrm{PMF}(X)$ is equivalent to
maximizing the Sibson partition sum $Z_\alpha(p, W)$. -/
theorem isMaxOn_channelSibsonMutualInfo_iff_isMaxOn_sibsonPartitionSum_of_one_lt
    {X Y : Type*} [Fintype X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (W : DiscreteChannel X Y) (p : PMF X) :
    IsMaxOn (fun p' : PMF X ↦ channelSibsonMutualInfo (ENNReal.ofReal α) p' W) Set.univ p ↔
      IsMaxOn (fun p' : PMF X ↦ sibsonPartitionSum α p' W) Set.univ p := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hpos : 0 < α / (α - 1) := div_pos hα₀ (sub_pos.2 hα)
  refine ⟨fun hmax p' _ ↦ ?_, fun hmax p' _ ↦ ?_⟩
  · have hle := hmax (mem_univ p')
    change channelSibsonMutualInfo (ENNReal.ofReal α) p' W ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) p W at hle
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne',
      channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne'] at hle
    have hlog : Real.log (sibsonPartitionSum α p' W) ≤ Real.log (sibsonPartitionSum α p W) :=
      le_of_mul_le_mul_left hle hpos
    exact (Real.log_le_log_iff (sibsonPartitionSum_pos α p' W)
      (sibsonPartitionSum_pos α p W)).1 hlog
  · change channelSibsonMutualInfo (ENNReal.ofReal α) p' W ≤
      channelSibsonMutualInfo (ENNReal.ofReal α) p W
    rw [channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne',
      channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne']
    have hlog : Real.log (sibsonPartitionSum α p' W) ≤ Real.log (sibsonPartitionSum α p W) :=
      (Real.log_le_log_iff (sibsonPartitionSum_pos α p' W)
        (sibsonPartitionSum_pos α p W)).2 (hmax (mem_univ p'))
    exact mul_le_mul_of_nonneg_left hlog hpos.le

/-- Existence of a minimizer $p^* \in \mathrm{PMF}(X)$ of $Z_\alpha(p, W)$ attaining
$R_\alpha(W)$ when $0 < \alpha < 1$. -/
theorem exists_isMinOn_sibsonPartitionSum_of_lt_one {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (W : DiscreteChannel X Y) :
    ∃ pStar : PMF X,
      IsMinOn (fun p : PMF X ↦ sibsonPartitionSum α p W) Set.univ pStar ∧
      sibsonPartitionSum α pStar W = ⨅ p : PMF X, sibsonPartitionSum α p W ∧
      channelSibsonMutualInfo (ENNReal.ofReal α) pStar W = renyiCapacity (ENNReal.ofReal α) W := by
  obtain ⟨pStar, hmax, hcap⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα₁.ne W
  have hmin : IsMinOn (fun p : PMF X ↦ sibsonPartitionSum α p W) Set.univ pStar :=
    (isMaxOn_channelSibsonMutualInfo_iff_isMinOn_sibsonPartitionSum_of_lt_one
      hα₀ hα₁ W pStar).1 hmax
  have hbdd : BddBelow (Set.range fun p : PMF X ↦ sibsonPartitionSum α p W) :=
    ⟨sibsonPartitionSum α pStar W, Set.forall_mem_range.2 fun p ↦ hmin (mem_univ p)⟩
  exact ⟨pStar, hmin, le_antisymm (le_ciInf fun p ↦ hmin (mem_univ p)) (ciInf_le hbdd pStar),
    hcap⟩

/-- **Norm-power variational formula ($0 < \alpha < 1$)**:
$R_\alpha(W) = \frac{\alpha}{\alpha - 1} \log \inf_{p \in \mathrm{PMF}(X)} Z_\alpha(p, W)$. -/
theorem renyiCapacity_eq_log_iInf_sibsonPartitionSum_of_lt_one {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W =
      α / (α - 1) * Real.log (⨅ p : PMF X, sibsonPartitionSum α p W) := by
  obtain ⟨pStar, _, hiInf, hcap⟩ := exists_isMinOn_sibsonPartitionSum_of_lt_one hα₀ hα₁ W
  rw [← hcap, channelSibsonMutualInfo_ofReal_eq hα₀ hα₁.ne, hiInf]

/-- Existence of a maximizer $p^* \in \mathrm{PMF}(X)$ of $Z_\alpha(p, W)$ attaining
$R_\alpha(W)$ when $\alpha > 1$. -/
theorem exists_isMaxOn_sibsonPartitionSum_of_one_lt {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (W : DiscreteChannel X Y) :
    ∃ pStar : PMF X,
      IsMaxOn (fun p : PMF X ↦ sibsonPartitionSum α p W) Set.univ pStar ∧
      sibsonPartitionSum α pStar W = ⨆ p : PMF X, sibsonPartitionSum α p W ∧
      channelSibsonMutualInfo (ENNReal.ofReal α) pStar W = renyiCapacity (ENNReal.ofReal α) W := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  obtain ⟨pStar, hmax, hcap⟩ := exists_isMaxOn_channelSibsonMutualInfo_of_pos hα₀ hα.ne' W
  have hmaxZ : IsMaxOn (fun p : PMF X ↦ sibsonPartitionSum α p W) Set.univ pStar :=
    (isMaxOn_channelSibsonMutualInfo_iff_isMaxOn_sibsonPartitionSum_of_one_lt hα W pStar).1 hmax
  have hbdd : BddAbove (Set.range fun p : PMF X ↦ sibsonPartitionSum α p W) :=
    ⟨sibsonPartitionSum α pStar W, Set.forall_mem_range.2 fun p ↦ hmaxZ (mem_univ p)⟩
  exact ⟨pStar, hmaxZ, le_antisymm (le_ciSup hbdd pStar) (ciSup_le fun p ↦ hmaxZ (mem_univ p)),
    hcap⟩

/-- **Norm-power variational formula ($\alpha > 1$)**:
$R_\alpha(W) = \frac{\alpha}{\alpha - 1} \log \sup_{p \in \mathrm{PMF}(X)} Z_\alpha(p, W)$. -/
theorem renyiCapacity_eq_log_iSup_sibsonPartitionSum_of_one_lt {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W =
      α / (α - 1) * Real.log (⨆ p : PMF X, sibsonPartitionSum α p W) := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  obtain ⟨pStar, _, hiSup, hcap⟩ := exists_isMaxOn_sibsonPartitionSum_of_one_lt hα W
  rw [← hcap, channelSibsonMutualInfo_ofReal_eq hα₀ hα.ne', hiSup]

/-- Real-valued Arimoto two-variable objective
$\sum_{x \in X} \sum_{y \in Y} p(x)^{1/\alpha}\, W(y \mid x)\,
V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$. -/
def arimotoObjective {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) (V : DiscreteChannel Y X) : ℝ :=
  ∑ x : X, ∑ y : Y, (p x).toReal ^ α⁻¹ * (W x y).toReal * (V y x).toReal ^ ((α - 1) / α)

/-- Definitional unfolding of `arimotoObjective`. -/
lemma arimotoObjective_def {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) (V : DiscreteChannel Y X) :
    arimotoObjective α p W V =
      ∑ x : X, ∑ y : Y,
        (p x).toReal ^ α⁻¹ * (W x y).toReal * (V y x).toReal ^ ((α - 1) / α) := rfl

/-- Extended-nonnegative-real Arimoto two-variable objective
$\sum_{x, y} p(x)^{1/\alpha}\, W(y \mid x)\, V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$
in $[0, \infty]$ (incorporating $0^{\frac{\alpha - 1}{\alpha}} = \infty$ for $0 < \alpha < 1$). -/
def earimotoObjective {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) (V : DiscreteChannel Y X) : ℝ≥0∞ :=
  ∑ x : X, ∑ y : Y, p x ^ α⁻¹ * W x y * V y x ^ ((α - 1) / α)

/-- Definitional unfolding of `earimotoObjective`. -/
lemma earimotoObjective_def {X Y : Type*} [Fintype X] [Fintype Y] (α : ℝ) (p : PMF X)
    (W : DiscreteChannel X Y) (V : DiscreteChannel Y X) :
    earimotoObjective α p W V =
      ∑ x : X, ∑ y : Y, p x ^ α⁻¹ * W x y * V y x ^ ((α - 1) / α) := rfl

private lemma ofReal_sibsonPartitionSum_eq {X Y : Type*} [Fintype X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (p : PMF X) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (sibsonPartitionSum α p W) =
      ∑ y : Y, (∑ x : X, (p x ^ α⁻¹ * W x y) ^ α) ^ α⁻¹ := by
  rw [sibsonPartitionSum_def, ENNReal.ofReal_sum_of_nonneg fun y _ ↦ Real.rpow_nonneg
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)) α⁻¹]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [← ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun x _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α))
    (inv_nonneg.2 hα₀.le),
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Real.rpow_nonneg ENNReal.toReal_nonneg α)]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hα₀.le, ← ENNReal.rpow_mul, inv_mul_cancel₀ hα₀.ne',
    ENNReal.rpow_one, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  congr 1
  · exact ENNReal.ofReal_toReal (p.apply_ne_top x)
  · rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hα₀.le,
      ENNReal.ofReal_toReal ((W x).apply_ne_top y)]

/-- Existence of a reverse transition kernel attaining $Z_\alpha(p, W)$ in $[0, \infty]$
when $0 < \alpha < 1$. -/
theorem exists_earimotoObjective_eq_of_lt_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (p : PMF X) (W : DiscreteChannel X Y) :
    ∃ VStar : DiscreteChannel Y X,
      (∀ V : DiscreteChannel Y X,
        ENNReal.ofReal (sibsonPartitionSum α p W) ≤ earimotoObjective α p W V) ∧
      earimotoObjective α p W VStar = ENNReal.ofReal (sibsonPartitionSum α p W) := by
  have hinv : 1 < α⁻¹ := (one_lt_inv₀ hα₀).mpr hα₁
  have hexp : 1 - α⁻¹ = (α - 1) / α := by field_simp
  let u : Y → X → ℝ≥0∞ := fun y x ↦ p x ^ α⁻¹ * W x y
  have hu_ne : ∀ y x, u y x ≠ ⊤ := fun y x ↦
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hα₀.le) (p.apply_ne_top x))
      ((W x).apply_ne_top y)
  have hex : ∀ y : Y, ∃ v : PMF X,
      (∀ v' : PMF X, (∑ x : X, u y x ^ α) ^ α⁻¹ ≤ ∑ x : X, u y x * v' x ^ ((α - 1) / α)) ∧
      (∑ x : X, u y x * v x ^ ((α - 1) / α)) = (∑ x : X, u y x ^ α) ^ α⁻¹ := fun y ↦ by
    simpa only [inv_inv, hexp] using exists_ennreal_sum_mul_rpow_eq_of_one_lt hinv (hu_ne y)
  let VStar : DiscreteChannel Y X := fun y ↦ Classical.choose (hex y)
  have hVStar : ∀ y : Y, ∑ x : X, u y x * VStar y x ^ ((α - 1) / α) =
      (∑ x : X, u y x ^ α) ^ α⁻¹ := fun y ↦ (Classical.choose_spec (hex y)).2
  refine ⟨VStar, fun V ↦ ?_, ?_⟩
  · rw [ofReal_sibsonPartitionSum_eq hα₀, earimotoObjective_def, Finset.sum_comm]
    exact Finset.sum_le_sum fun y _ ↦ (Classical.choose_spec (hex y)).1 (V y)
  · rw [earimotoObjective_def, Finset.sum_comm, ofReal_sibsonPartitionSum_eq hα₀]
    exact Finset.sum_congr rfl fun y _ ↦ hVStar y

/-- Inner Arimoto variational identity in $[0, \infty]$ ($0 < \alpha < 1$):
$Z_\alpha(p, W) = \inf_{V : Y \to \mathrm{PMF}(X)}
  \sum_{x, y} p(x)^{1/\alpha} W(y \mid x) V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$. -/
theorem ofReal_sibsonPartitionSum_eq_iInf_earimotoObjective_of_lt_one {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (sibsonPartitionSum α p W) =
      ⨅ V : DiscreteChannel Y X, earimotoObjective α p W V := by
  obtain ⟨VStar, hle, heq⟩ := exists_earimotoObjective_eq_of_lt_one hα₀ hα₁ p W
  exact le_antisymm (le_iInf hle) ((iInf_le _ VStar).trans_eq heq)

/-- Inner Arimoto variational identity in $\mathbb{R}$ ($0 < \alpha < 1$) over covering reverse
transition kernels. -/
theorem sibsonPartitionSum_eq_iInf_arimotoObjective_of_lt_one {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonPartitionSum α p W =
      ⨅ V : {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x},
        arimotoObjective α p W V.val := by
  let _ : Nonempty Y := (W (Classical.arbitrary X)).support_nonempty.nonempty
  have hexp_neg : (α - 1) / α < 0 := div_neg_of_neg_of_pos (sub_neg.2 hα₁) hα₀
  have hle : ∀ V : {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x},
      sibsonPartitionSum α p W ≤ arimotoObjective α p W V.val := by
    intro V
    have hofReal : ENNReal.ofReal (arimotoObjective α p W V.val) =
        earimotoObjective α p W V.val := by
      rw [arimotoObjective_def, earimotoObjective_def,
        ENNReal.ofReal_sum_of_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg)
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg)
          (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rcases eq_or_ne (W x y) 0 with hW0 | hWne
      · simp [hW0]
      · have hVpos : 0 < (V.val y x).toReal :=
          ENNReal.toReal_pos (V.property x y (pos_iff_ne_zero.2 hWne)).ne'
              ((V.val y).apply_ne_top x)
        rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _)
          ENNReal.toReal_nonneg), ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]
        congr 1
        · congr 1
          · rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (inv_nonneg.2 hα₀.le),
              ENNReal.ofReal_toReal (p.apply_ne_top x)]
          · exact ENNReal.ofReal_toReal ((W x).apply_ne_top y)
        · rw [← ENNReal.ofReal_rpow_of_pos hVpos, ENNReal.ofReal_toReal ((V.val y).apply_ne_top x)]
    have hle_enn := (ofReal_sibsonPartitionSum_eq_iInf_earimotoObjective_of_lt_one
      hα₀ hα₁ p W).trans_le (iInf_le _ V.val)
    rw [← hofReal] at hle_enn
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      mul_nonneg (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg)
        (Real.rpow_nonneg ENNReal.toReal_nonneg _))).1 hle_enn
  let Vunif : {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x} :=
    ⟨fun _ ↦ PMF.uniformFintype X, fun _ _ _ ↦ by simp [PMF.uniformFintype_apply]⟩
  let _ : Nonempty {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x} := ⟨Vunif⟩
  have hbdd :
      BddBelow (Set.range fun V : {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x} ↦
        arimotoObjective α p W V.val) :=
    ⟨sibsonPartitionSum α p W, Set.forall_mem_range.2 hle⟩
  refine le_antisymm (le_ciInf hle) ?_
  obtain ⟨VStar, _, hVStar⟩ := exists_earimotoObjective_eq_of_lt_one hα₀ hα₁ p W
  set I : ℝ := ⨅ V : {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x},
    arimotoObjective α p W V.val
  have hI_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      I ≤ (1 - t) ^ ((α - 1) / α) * sibsonPartitionSum α p W := by
    intro t ⟨ht0, ht1⟩
    let a : ℝ≥0 := ⟨1 - t, sub_nonneg.2 ht1.le⟩
    let b : ℝ≥0 := ⟨t, ht0.le⟩
    have hab : a + b = 1 := NNReal.eq (show (1 - t) + t = 1 by ring)
    let Vt : DiscreteChannel Y X := fun y ↦ (VStar y).mix hab (PMF.uniformFintype X)
    have hVt_cov : ∀ x y, 0 < W x y → 0 < Vt y x := fun x y _ ↦ by
      rw [PMF.mix_apply]
      refine lt_of_lt_of_le ?_ le_add_self
      exact ENNReal.mul_pos (ENNReal.coe_pos.2 ht0).ne' (by simp)
    refine (ciInf_le hbdd ⟨Vt, hVt_cov⟩).trans ?_
    have hZ_eq : sibsonPartitionSum α p W = (earimotoObjective α p W VStar).toReal := by
      rw [hVStar, ENNReal.toReal_ofReal (sibsonPartitionSum_pos α p W).le]
    have hterm_lt : ∀ x y, p x ^ α⁻¹ * W x y * VStar y x ^ ((α - 1) / α) < ⊤ := fun x y ↦
      ((Finset.single_le_sum
        (f := fun y' : Y ↦ p x ^ α⁻¹ * W x y' * VStar y' x ^ ((α - 1) / α))
        (fun _ _ ↦ zero_le) (Finset.mem_univ y)).trans
        (Finset.single_le_sum
          (f := fun x' : X ↦ ∑ y' : Y, p x' ^ α⁻¹ * W x' y' * VStar y' x' ^ ((α - 1) / α))
          (fun _ _ ↦ zero_le) (Finset.mem_univ x))).trans_lt
        (by rw [← earimotoObjective_def, hVStar]; exact ENNReal.ofReal_lt_top)
    rw [arimotoObjective_def, hZ_eq, earimotoObjective_def,
      ENNReal.toReal_sum fun x _ ↦ ENNReal.sum_ne_top.2 fun y _ ↦ (hterm_lt x y).ne,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [ENNReal.toReal_sum fun y _ ↦ (hterm_lt x y).ne, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    rcases eq_or_ne (VStar y x) 0 with hV0 | hVne
    · have hzero : p x ^ α⁻¹ * W x y = 0 := by
        by_contra hne
        have htop : p x ^ α⁻¹ * W x y * VStar y x ^ ((α - 1) / α) = ⊤ := by
          rw [hV0, ENNReal.zero_rpow_of_neg hexp_neg, ENNReal.mul_top hne]
        exact (hterm_lt x y).ne htop
      rcases mul_eq_zero.1 hzero with hp0 | hW0
      · have hp0' : p x = 0 := by
          by_contra hpne
          exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 hpne) (p.apply_ne_top x)).ne' hp0
        simp [hp0', ENNReal.zero_rpow_of_pos (inv_pos.2 hα₀),
          Real.zero_rpow (inv_ne_zero hα₀.ne')]
      · simp [hW0]
    · have hVpos : 0 < (VStar y x).toReal := ENNReal.toReal_pos hVne ((VStar y).apply_ne_top x)
      have hVt_ge : (1 - t) * (VStar y x).toReal ≤ (Vt y x).toReal := by
        rw [PMF.mix_apply, ENNReal.toReal_add
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((VStar y).apply_ne_top x))
          (ENNReal.mul_ne_top ENNReal.coe_ne_top ((PMF.uniformFintype X).apply_ne_top x)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
        exact le_add_of_nonneg_right (mul_nonneg ht0.le ENNReal.toReal_nonneg)
      have hrpow_le : (Vt y x).toReal ^ ((α - 1) / α) ≤
          (1 - t) ^ ((α - 1) / α) * (VStar y x).toReal ^ ((α - 1) / α) := by
        rw [← Real.mul_rpow (sub_pos.2 ht1).le hVpos.le]
        exact Real.rpow_le_rpow_of_nonpos (mul_pos (sub_pos.2 ht1) hVpos) hVt_ge hexp_neg.le
      have htoReal_term : (p x ^ α⁻¹ * W x y * VStar y x ^ ((α - 1) / α)).toReal =
          (p x).toReal ^ α⁻¹ * (W x y).toReal * (VStar y x).toReal ^ ((α - 1) / α) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
      rw [htoReal_term]
      calc (p x).toReal ^ α⁻¹ * (W x y).toReal * (Vt y x).toReal ^ ((α - 1) / α)
          ≤ (p x).toReal ^ α⁻¹ * (W x y).toReal *
              ((1 - t) ^ ((α - 1) / α) * (VStar y x).toReal ^ ((α - 1) / α)) :=
            mul_le_mul_of_nonneg_left hrpow_le
              (mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg)
        _ = (1 - t) ^ ((α - 1) / α) *
              ((p x).toReal ^ α⁻¹ * (W x y).toReal * (VStar y x).toReal ^ ((α - 1) / α)) := by
            ring
  have htend : Tendsto (fun t : ℝ ↦ (1 - t) ^ ((α - 1) / α) * sibsonPartitionSum α p W)
      (𝓝[>] 0) (𝓝 (1 * sibsonPartitionSum α p W)) := by
    refine Tendsto.mul ?_ tendsto_const_nhds
    have hcont : ContinuousAt (fun t : ℝ ↦ (1 - t) ^ ((α - 1) / α)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_mul] at htend
  exact ge_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hI_bound)

/-- Inner Arimoto variational identity ($\alpha > 1$):
$Z_\alpha(p, W) = \sup_{V : Y \to \mathrm{PMF}(X)}
  \sum_{x, y} p(x)^{1/\alpha} W(y \mid x) V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$. -/
theorem sibsonPartitionSum_eq_iSup_arimotoObjective_of_one_lt {X Y : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] {α : ℝ} (hα : 1 < α)
    (p : PMF X) (W : DiscreteChannel X Y) :
    sibsonPartitionSum α p W = ⨆ V : DiscreteChannel Y X, arimotoObjective α p W V := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hinv₀ : 0 < α⁻¹ := inv_pos.2 hα₀
  have hinv₁ : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hinv_inv : (α⁻¹)⁻¹ = α := inv_inv α
  have hexp : 1 - α⁻¹ = (α - 1) / α := by field_simp
  let u : Y → X → ℝ := fun y x ↦ (p x).toReal ^ α⁻¹ * (W x y).toReal
  have hu_nn : ∀ y x, 0 ≤ u y x := fun y x ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg
  have hex : ∀ y : Y, ∃ v : PMF X,
      IsMaxOn (fun v' : PMF X ↦ ∑ x : X, u y x * (v' x).toReal ^ ((α - 1) / α)) Set.univ v ∧
      (∑ x : X, u y x * (v x).toReal ^ ((α - 1) / α)) =
        (∑ x : X, (p x).toReal * (W x y).toReal ^ α) ^ α⁻¹ := fun y ↦ by
    obtain ⟨v, hv_max, hv_eq, _⟩ := exists_isMaxOn_sum_mul_rpow_of_lt_one hinv₀ hinv₁ (hu_nn y)
    simp only [hinv_inv, hexp] at hv_max hv_eq
    have hsum_eq : ∑ x : X, u y x ^ α = ∑ x : X, (p x).toReal * (W x y).toReal ^ α := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Real.mul_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg,
        ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hα₀.ne', Real.rpow_one]
    rw [hsum_eq] at hv_eq
    exact ⟨v, hv_max, hv_eq⟩
  let VStar : DiscreteChannel Y X := fun y ↦ Classical.choose (hex y)
  have hVStar_max : ∀ V : DiscreteChannel Y X, arimotoObjective α p W V ≤
      sibsonPartitionSum α p W := fun V ↦ by
    rw [arimotoObjective_def, sibsonPartitionSum_def, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    exact ((Classical.choose_spec (hex y)).1 (mem_univ (V y))).trans_eq
      ((Classical.choose_spec (hex y)).2)
  have hVStar_eq : arimotoObjective α p W VStar = sibsonPartitionSum α p W := by
    rw [arimotoObjective_def, sibsonPartitionSum_def, Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ ↦ (Classical.choose_spec (hex y)).2
  have hbdd : BddAbove (Set.range fun V : DiscreteChannel Y X ↦ arimotoObjective α p W V) :=
    ⟨sibsonPartitionSum α p W, Set.forall_mem_range.2 hVStar_max⟩
  exact le_antisymm (hVStar_eq ▸ le_ciSup hbdd VStar) (ciSup_le hVStar_max)

/-- **Arimoto two-variable variational formula in $[0, \infty]$ ($0 < \alpha < 1$)**:
$\inf_{p \in \mathrm{PMF}(X)} Z_\alpha(p, W) =
  \inf_{p \in \mathrm{PMF}(X)} \inf_{V : Y \to \mathrm{PMF}(X)}
  \sum_{x, y} p(x)^{1/\alpha} W(y \mid x) V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$. -/
theorem earimoto_variational_lt_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (W : DiscreteChannel X Y) :
    ENNReal.ofReal (⨅ p : PMF X, sibsonPartitionSum α p W) =
      ⨅ p : PMF X, ⨅ V : DiscreteChannel Y X, earimotoObjective α p W V := by
  obtain ⟨pStar, hmin, hiInf, _⟩ := exists_isMinOn_sibsonPartitionSum_of_lt_one hα₀ hα₁ W
  rw [← hiInf]
  refine le_antisymm (le_iInf fun p ↦ ?_) ?_
  · rw [← ofReal_sibsonPartitionSum_eq_iInf_earimotoObjective_of_lt_one hα₀ hα₁ p W]
    exact ENNReal.ofReal_le_ofReal (hmin (mem_univ p))
  · obtain ⟨VStar, _, hVStar⟩ := exists_earimotoObjective_eq_of_lt_one hα₀ hα₁ pStar W
    exact (iInf_le (fun p ↦ ⨅ V : DiscreteChannel Y X, earimotoObjective α p W V) pStar).trans
      ((iInf_le (earimotoObjective α pStar W) VStar).trans_eq hVStar)

/-- **Arimoto two-variable variational formula ($0 < \alpha < 1$)**:
$R_\alpha(W) = \frac{\alpha}{\alpha - 1} \log \inf_{p \in \mathrm{PMF}(X)}
  \inf_{V : \forall x y,\, 0 < W(y \mid x) \to 0 < V(x \mid y)}
  \sum_{x, y} p(x)^{1/\alpha} W(y \mid x) V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$. -/
theorem arimoto_variational_lt_one {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W =
      α / (α - 1) * Real.log
        (⨅ p : PMF X, ⨅ V : {V : DiscreteChannel Y X // ∀ x y, 0 < W x y → 0 < V y x},
          arimotoObjective α p W V.val) := by
  rw [renyiCapacity_eq_log_iInf_sibsonPartitionSum_of_lt_one hα₀ hα₁ W]
  congr 2
  exact iInf_congr fun p ↦ sibsonPartitionSum_eq_iInf_arimotoObjective_of_lt_one hα₀ hα₁ p W

/-- **Arimoto two-variable variational formula ($\alpha > 1$)**:
$R_\alpha(W) = \frac{\alpha}{\alpha - 1} \log \sup_{p \in \mathrm{PMF}(X)}
  \sup_{V : Y \to \mathrm{PMF}(X)}
  \sum_{x, y} p(x)^{1/\alpha} W(y \mid x) V(x \mid y)^{\frac{\alpha - 1}{\alpha}}$. -/
theorem arimoto_variational_one_lt {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]
    {α : ℝ} (hα : 1 < α) (W : DiscreteChannel X Y) :
    renyiCapacity (ENNReal.ofReal α) W =
      α / (α - 1) * Real.log
        (⨆ p : PMF X, ⨆ V : DiscreteChannel Y X, arimotoObjective α p W V) := by
  rw [renyiCapacity_eq_log_iSup_sibsonPartitionSum_of_one_lt hα W]
  congr 2
  exact iSup_congr fun p ↦ sibsonPartitionSum_eq_iSup_arimotoObjective_of_one_lt hα p W

end NormPowerAndArimoto

end InformationTheory

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MonteCarlo.MarsagliaTail
public import PaperLib.Probability.MonteCarlo.ZigguratPartition

/-!
# The Marsaglia--Tsang Ziggurat Sampler and Exact Standard Normal Law

This module formalizes the single-step Marsaglia--Tsang Ziggurat sampler associated with any
`ProbabilityTheory.ZigguratPartition Z` ($Z \ge 2$) and proves unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) that its conditioned output recovers the
standard normal distribution `ProbabilityTheory.gaussianReal 0 1` identically:

* `ProbabilityTheory.ZigguratPartition.layerDensity`: unnormalized accepted sub-density on layer
  $z \in \mathrm{Fin}\,Z$, its universal telescoping representation
  `ProbabilityTheory.ZigguratPartition.layerDensity_eq_min_sub_min`, and the pointwise telescoping
  sum identity `ProbabilityTheory.ZigguratPartition.sum_layerDensity_eq`.
* `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb` and
  `ProbabilityTheory.ZigguratPartition.fastAcceptProb`: fast-path acceptance probabilities
  $x_z / x_{z+1}$ and $\frac{1}{Z} \sum_{z=0}^{Z-1} \frac{x_z}{x_{z+1}} < 1$.
* `ProbabilityTheory.ZigguratPartition.proposalSpaceMeasure`,
  `ProbabilityTheory.ZigguratPartition.acceptEvent`,
  `ProbabilityTheory.ZigguratPartition.stepValue`,
  `ProbabilityTheory.ZigguratPartition.acceptedSubLaw`, and
  `ProbabilityTheory.ZigguratPartition.acceptedLaw`: single-step product proposal space, acceptance
  event, output value, accepted sub-probability measure, and conditioned accepted law.
* `ProbabilityTheory.ZigguratPartition.acceptedSubLaw_eq_smul_gaussianReal`,
  `ProbabilityTheory.ZigguratPartition.acceptProb_eq`,
  `ProbabilityTheory.ZigguratPartition.acceptedLaw_eq_gaussianReal`, and
  `ProbabilityTheory.ZigguratPartition.map_stepValue_cond_acceptEvent`: exact acceptance
  probability $\sqrt{2\pi}/(2ZA)$ and exact recovery of `ProbabilityTheory.gaussianReal 0 1`.

## Main definitions

* `ProbabilityTheory.ZigguratPartition.layerDensity`: layer accepted sub-density on `ℝ`.
* `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb`,
  `ProbabilityTheory.ZigguratPartition.fastAcceptProb`: layerwise and global fast-path acceptance
  probabilities.
* `ProbabilityTheory.ZigguratPartition.layerIndexMeasure`,
  `ProbabilityTheory.ZigguratPartition.proposalSpaceMeasure`,
  `ProbabilityTheory.ZigguratPartition.proposalX`,
  `ProbabilityTheory.ZigguratPartition.proposalY`,
  `ProbabilityTheory.ZigguratPartition.acceptEvent`,
  `ProbabilityTheory.ZigguratPartition.stepValue`,
  `ProbabilityTheory.ZigguratPartition.acceptedSubLaw`,
  `ProbabilityTheory.ZigguratPartition.acceptedLaw`: single-step Ziggurat probability space,
  acceptance region, output map, accepted sub-law, and conditioned output law.

## Main results

* `ProbabilityTheory.ZigguratPartition.layerDensity_of_lt`,
  `ProbabilityTheory.ZigguratPartition.layerDensity_last`,
  `ProbabilityTheory.ZigguratPartition.layerDensity_eq_min_sub_min`,
  `ProbabilityTheory.ZigguratPartition.sum_layerDensity_eq`,
  `ProbabilityTheory.ZigguratPartition.layerDensity_nonneg`,
  `ProbabilityTheory.ZigguratPartition.continuous_layerDensity`,
  `ProbabilityTheory.ZigguratPartition.measurable_layerDensity`: telescoping sub-density identities
  and regularity.
* `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_apply`,
  `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_zero`,
  `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_nonneg`,
  `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb_lt_one`,
  `ProbabilityTheory.ZigguratPartition.fastAcceptProb_def`,
  `ProbabilityTheory.ZigguratPartition.fastAcceptProb_eq_avg`,
  `ProbabilityTheory.ZigguratPartition.fastAcceptProb_nonneg`,
  `ProbabilityTheory.ZigguratPartition.fastAcceptProb_lt_one`: fast-path acceptance bounds.
* `ProbabilityTheory.ZigguratPartition.proposalX_apply`,
  `ProbabilityTheory.ZigguratPartition.proposalY_apply`,
  `ProbabilityTheory.ZigguratPartition.measurableSet_acceptEvent`,
  `ProbabilityTheory.ZigguratPartition.measurable_stepValue`: proposal evaluations and
  measurability.
* `ProbabilityTheory.ZigguratPartition.acceptedSubLaw_eq_smul_gaussianReal`,
  `ProbabilityTheory.ZigguratPartition.acceptProb_eq`,
  `ProbabilityTheory.ZigguratPartition.cond_acceptedSubLaw_univ`,
  `ProbabilityTheory.ZigguratPartition.acceptedLaw_eq_gaussianReal`,
  `ProbabilityTheory.ZigguratPartition.map_stepValue_cond_acceptEvent`: exact acceptance rate and
  standard normal recovery.

## References

* G. Marsaglia and W. W. Tsang, *The Ziggurat Method for Generating Random Variables*,
  Journal of Statistical Software **5**(8) (2000), 1–7.
* G. Marsaglia, *Generating a variable from the tail of the normal distribution*,
  Technometrics **6**(1) (1964), 101–102.
* Emil Løvbak, Frédéric Blondeel, Adam Lee, Lander Vanroye, Andreas Van Barel, et al.,
  *Reversible random number generation for adjoint Monte Carlo simulation of the heat equation*,
  arXiv:2302.02778 (2023) (source licensed under CC BY 4.0).

## Tags

Ziggurat algorithm, standard normal distribution, rejection sampling, Monte Carlo
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace ProbabilityTheory

namespace ZigguratPartition

/-! ### 1. Layer Sub-Densities and Fast-Path Acceptance Probabilities -/

/-- Unnormalized accepted sub-density on Ziggurat layer $z \in \mathrm{Fin}\,Z$:
for upper layers $z < Z - 1$, $(2A)^{-1}(\min(y_z, e^{-x^2/2}) - y_{z+1}) \mathbf{1}_{[-x_{z+1},
x_{z+1}]}(x)$; for the base layer $z = Z - 1$, $(2A)^{-1} y_{Z-1}$ on $|x| < x_{Z-1}$ and
$(2A)^{-1} e^{-x^2/2}$ on $|x| \ge x_{Z-1}$. -/
@[expose] noncomputable def layerDensity {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z)
    (x : ℝ) : ℝ :=
  if z.val + 1 < Z then
    if |x| ≤ P.xGrid z.succ then
      (min (P.yGrid z.castSucc) (Real.exp (-x ^ 2 / 2)) - P.yGrid z.succ) / (2 * P.layerArea)
    else 0
  else
    if |x| < P.xGrid z.castSucc then P.yGrid z.castSucc / (2 * P.layerArea)
    else Real.exp (-x ^ 2 / 2) / (2 * P.layerArea)

/-- Evaluation of `ProbabilityTheory.ZigguratPartition.layerDensity` on upper layers $z < Z - 1$. -/
theorem layerDensity_of_lt {Z : ℕ} (P : ZigguratPartition Z) {z : Fin Z}
    (hz : z.val + 1 < Z) (x : ℝ) :
    P.layerDensity z x =
      if |x| ≤ P.xGrid z.succ then
        (min (P.yGrid z.castSucc) (Real.exp (-x ^ 2 / 2)) - P.yGrid z.succ) / (2 * P.layerArea)
      else 0 :=
  ite_eq_left hz

/-- Evaluation of `ProbabilityTheory.ZigguratPartition.layerDensity` on the base layer
$z = Z - 1$. -/
theorem layerDensity_last {Z : ℕ} (P : ZigguratPartition Z) {z : Fin Z}
    (hz : ¬ z.val + 1 < Z) (x : ℝ) :
    P.layerDensity z x =
      if |x| < P.xGrid z.castSucc then P.yGrid z.castSucc / (2 * P.layerArea)
      else Real.exp (-x ^ 2 / 2) / (2 * P.layerArea) :=
  ite_eq_right hz

/-- Universal telescoping difference representation of
`ProbabilityTheory.ZigguratPartition.layerDensity` valid for every layer $z \in \mathrm{Fin}\,Z$
and every $x \in \mathbb{R}$:
$\mathrm{layerDensity}(z, x) = (2A)^{-1}(\min(y_z, e^{-x^2/2}) - \min(y_{z+1}, e^{-x^2/2}))$. -/
theorem layerDensity_eq_min_sub_min {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) (x : ℝ) :
    P.layerDensity z x =
      (min (P.yGrid z.castSucc) (Real.exp (-x ^ 2 / 2)) -
        min (P.yGrid z.succ) (Real.exp (-x ^ 2 / 2))) /
        (2 * P.layerArea) := by
  by_cases hz : z.val + 1 < Z
  · rw [P.layerDensity_of_lt hz]
    have hysucc : P.yGrid z.succ = Real.exp (-(P.xGrid z.succ) ^ 2 / 2) := by
      rw [show z.succ = (⟨z.val + 1, hz⟩ : Fin Z).castSucc from rfl, P.yGrid_eq_exp ⟨z.val + 1, hz⟩]
    by_cases hx : |x| ≤ P.xGrid z.succ
    · have hsq : x ^ 2 ≤ (P.xGrid z.succ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (P.xGrid_nonneg z.succ)]; exact hx)
      have hle : P.yGrid z.succ ≤ Real.exp (-x ^ 2 / 2) := by rw [hysucc, Real.exp_le_exp]; linarith
      rw [ite_eq_left hx, min_eq_left hle]
    · have hsq : (P.xGrid z.succ) ^ 2 < x ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (P.xGrid_nonneg z.succ)]; exact lt_of_not_ge hx)
      have hexp_lt_succ : Real.exp (-x ^ 2 / 2) < P.yGrid z.succ := by
        rw [hysucc, Real.exp_lt_exp]; linarith
      have hexp_lt_cast : Real.exp (-x ^ 2 / 2) < P.yGrid z.castSucc :=
        lt_trans hexp_lt_succ (P.strictAnti_yGrid (Fin.castSucc_lt_succ (i := z)))
      rw [ite_eq_right hx, min_eq_right hexp_lt_cast.le, min_eq_right hexp_lt_succ.le,
        sub_self, zero_div]
  · rw [P.layerDensity_last hz]
    have hz_last : z.val = Z - 1 := by omega
    rw [show z.succ = Fin.last Z from Fin.ext (by simp [Fin.succ, Fin.last, hz_last]; omega),
      P.yGrid_last, min_eq_left (Real.exp_nonneg _), sub_zero]
    have hycast : P.yGrid z.castSucc = Real.exp (-(P.xGrid z.castSucc) ^ 2 / 2) :=
      P.yGrid_eq_exp z
    by_cases hx : |x| < P.xGrid z.castSucc
    · have hsq : x ^ 2 < (P.xGrid z.castSucc) ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg (P.xGrid_nonneg z.castSucc)]; exact hx)
      have hle : P.yGrid z.castSucc ≤ Real.exp (-x ^ 2 / 2) := by
        rw [hycast, Real.exp_le_exp]; linarith
      rw [ite_eq_left hx, min_eq_left hle]
    · have hsq : (P.xGrid z.castSucc) ^ 2 ≤ x ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (P.xGrid_nonneg z.castSucc)]; exact le_of_not_gt hx)
      have hle : Real.exp (-x ^ 2 / 2) ≤ P.yGrid z.castSucc := by
        rw [hycast, Real.exp_le_exp]; linarith
      rw [ite_eq_right hx, min_eq_right hle]

private lemma fin_sum_sub : ∀ (n : ℕ) (f : Fin (n + 1) → ℝ),
    ∑ z : Fin n, (f z.castSucc - f z.succ) = f 0 - f (Fin.last n)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hcongr : (fun i : Fin n ↦ f i.castSucc.castSucc - f i.castSucc.succ) =
        fun i : Fin n ↦ (fun k : Fin (n + 1) ↦ f k.castSucc) i.castSucc -
          (fun k : Fin (n + 1) ↦ f k.castSucc) i.succ :=
      funext fun i ↦ by rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]
    rw [hcongr, fin_sum_sub n (fun k ↦ f k.castSucc),
      show (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) from Fin.ext rfl,
      show (Fin.last n).succ = Fin.last (n + 1) from Fin.ext rfl]
    ring

/-- Pointwise Ziggurat telescoping identity: for every $x \in \mathbb{R}$,
$\sum_{z : \mathrm{Fin}\,Z} \mathrm{layerDensity}(z, x) = e^{-x^2/2} / (2A)$. -/
theorem sum_layerDensity_eq {Z : ℕ} (P : ZigguratPartition Z) (x : ℝ) :
    ∑ z : Fin Z, P.layerDensity z x = Real.exp (-x ^ 2 / 2) / (2 * P.layerArea) := by
  simp_rw [P.layerDensity_eq_min_sub_min _ x, ← Finset.sum_div]
  rw [fin_sum_sub Z (fun i : Fin (Z + 1) ↦ min (P.yGrid i) (Real.exp (-x ^ 2 / 2)))]
  have hexp_le : Real.exp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  rw [P.yGrid_zero, P.yGrid_last, min_eq_right hexp_le,
    min_eq_left (Real.exp_nonneg _), sub_zero]

/-- Nonnegativity of `ProbabilityTheory.ZigguratPartition.layerDensity`. -/
theorem layerDensity_nonneg {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) (x : ℝ) :
    0 ≤ P.layerDensity z x := by
  rw [P.layerDensity_eq_min_sub_min]
  exact div_nonneg (sub_nonneg.mpr (min_le_min_right _ (P.strictAnti_yGrid.antitone
    (Fin.castSucc_le_succ z)))) (by linarith [P.layerArea_pos])

/-- Continuity of `ProbabilityTheory.ZigguratPartition.layerDensity z` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_layerDensity {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    Continuous (P.layerDensity z) := by
  rw [funext (P.layerDensity_eq_min_sub_min z)]; fun_prop

/-- Measurability of `ProbabilityTheory.ZigguratPartition.layerDensity z`. -/
@[fun_prop]
theorem measurable_layerDensity {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    Measurable (P.layerDensity z) :=
  (P.continuous_layerDensity z).measurable

/-- Layerwise conditional fast-path acceptance probability $x_z / x_{z+1}$ on layer
$z \in \mathrm{Fin}\,Z$. -/
@[expose] noncomputable def layerFastAcceptProb {Z : ℕ} (P : ZigguratPartition Z)
    (z : Fin Z) : ℝ :=
  P.xGrid z.castSucc / P.xGrid z.succ

/-- Evaluation lemma for `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb`. -/
@[simp, grind =]
theorem layerFastAcceptProb_apply {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    P.layerFastAcceptProb z = P.xGrid z.castSucc / P.xGrid z.succ := rfl

/-- On the top layer $z = 0$, the fast-path acceptance probability is $0$ since $x_0 = 0$. -/
theorem layerFastAcceptProb_zero {Z : ℕ} [NeZero Z] (P : ZigguratPartition Z) :
    P.layerFastAcceptProb 0 = 0 := by
  have h0 : (0 : Fin Z).castSucc = (0 : Fin (Z + 1)) := Fin.ext rfl
  rw [layerFastAcceptProb_apply, h0, P.xGrid_zero, zero_div]

/-- Nonnegativity of `ProbabilityTheory.ZigguratPartition.layerFastAcceptProb`. -/
theorem layerFastAcceptProb_nonneg {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    0 ≤ P.layerFastAcceptProb z :=
  div_nonneg (P.xGrid_nonneg z.castSucc) (P.xGrid_succ_pos z).le

/-- Strict upper bound `P.layerFastAcceptProb z < 1`. -/
theorem layerFastAcceptProb_lt_one {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    P.layerFastAcceptProb z < 1 :=
  (div_lt_one (P.xGrid_succ_pos z)).mpr (P.strictMono_xGrid (Fin.castSucc_lt_succ (i := z)))

/-- Global single-step fast-path acceptance probability of the Ziggurat algorithm:
$\frac{1}{Z} \sum_{z=0}^{Z-1} \frac{x_z}{x_{z+1}}$. -/
@[expose] noncomputable def fastAcceptProb {Z : ℕ} (P : ZigguratPartition Z) : ℝ :=
  (1 / (Z : ℝ)) * ∑ z : Fin Z, P.layerFastAcceptProb z

/-- Expanded split-sum form of `ProbabilityTheory.ZigguratPartition.fastAcceptProb`, separating
the upper layers $0 \le z < Z - 1$ from the base layer $z = Z - 1$. -/
theorem fastAcceptProb_def {Z : ℕ} (P : ZigguratPartition Z) :
    P.fastAcceptProb =
      (1 / (Z : ℝ)) *
        ((∑ z : Fin (Z - 1),
            P.xGrid ⟨z.val, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le z.isLt (Nat.sub_le Z 1))⟩ /
              P.xGrid ⟨z.val + 1, by omega⟩) +
          P.xGrid
              ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ /
            P.xGrid (Fin.last Z)) := by
  have hZ : Z = (Z - 1) + 1 := (Nat.sub_add_cancel (Nat.zero_lt_of_lt P.two_le)).symm
  rw [fastAcceptProb]
  congr 1
  generalize_proofs h1 h2 h3
  have hsum : (∑ z : Fin Z, P.layerFastAcceptProb z) =
      (∑ z : Fin ((Z - 1) + 1), P.layerFastAcceptProb (Fin.cast hZ.symm z)) := by
    rw [← Equiv.sum_comp (Fin.castOrderIso hZ).toEquiv]; rfl
  rw [hsum, Fin.sum_univ_castSucc]
  congr 1
  have hlast1 : (Fin.cast hZ.symm (Fin.last (Z - 1))).castSucc = ⟨Z - 1, h3⟩ := Fin.ext (by simp)
  have hlast2 : (Fin.cast hZ.symm (Fin.last (Z - 1))).succ = Fin.last Z :=
    Fin.ext (by simp; omega)
  rw [layerFastAcceptProb_apply, hlast1, hlast2]

/-- Average form `P.fastAcceptProb = (1 / Z) * ∑ z : Fin Z, P.layerFastAcceptProb z`. -/
theorem fastAcceptProb_eq_avg {Z : ℕ} (P : ZigguratPartition Z) :
    P.fastAcceptProb = (1 / (Z : ℝ)) * ∑ z : Fin Z, P.layerFastAcceptProb z := rfl

/-- Nonnegativity of `ProbabilityTheory.ZigguratPartition.fastAcceptProb`. -/
theorem fastAcceptProb_nonneg {Z : ℕ} (P : ZigguratPartition Z) :
    0 ≤ P.fastAcceptProb := by
  rw [P.fastAcceptProb_eq_avg]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ ↦ P.layerFastAcceptProb_nonneg z)

/-- Strict upper bound `P.fastAcceptProb < 1`. -/
theorem fastAcceptProb_lt_one {Z : ℕ} (P : ZigguratPartition Z) :
    P.fastAcceptProb < 1 := by
  have : NeZero Z := ⟨(Nat.zero_lt_of_lt P.two_le).ne'⟩
  rw [P.fastAcceptProb_eq_avg]
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (Nat.zero_lt_of_lt P.two_le)
  have h0_mem : (0 : Fin Z) ∈ Finset.univ := Finset.mem_univ _
  have hsum_le : ∑ z : Fin Z, P.layerFastAcceptProb z ≤
      ∑ z : Fin Z, (if z = (0 : Fin Z) then (0 : ℝ) else 1) := by
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with hz
    · rw [hz, P.layerFastAcceptProb_zero]
    · exact (P.layerFastAcceptProb_lt_one z).le
  have hite : (∑ z : Fin Z, if z = (0 : Fin Z) then (0 : ℝ) else 1) = (Z : ℝ) - 1 := by
    rw [← Finset.add_sum_erase Finset.univ _ h0_mem, ite_eq_left rfl, zero_add]
    have hcongr : ∑ x ∈ Finset.univ.erase (0 : Fin Z), (if x = (0 : Fin Z) then (0 : ℝ) else 1) =
        ∑ _ ∈ Finset.univ.erase (0 : Fin Z), (1 : ℝ) :=
      Finset.sum_congr rfl fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
    rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem h0_mem, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (Nat.zero_lt_of_lt P.two_le),
      Nat.cast_one]
  rw [one_div_mul_eq_div, div_lt_one hZ_pos]
  linarith

/-! ### 2. Single-Step Proposal Space, Acceptance Event, and Output Map -/

/-- Uniform discrete probability measure on `Fin Z`. -/
@[expose] noncomputable def layerIndexMeasure (Z : ℕ) : Measure (Fin Z) :=
  (Z : ℝ≥0∞)⁻¹ • Measure.count

/-- Product proposal space measure on `Fin Z × ℝ × ℝ × ℝ` for a Ziggurat partition $P$,
combining uniform layer choice $z \in \mathrm{Fin}\,Z$, horizontal proposal coordinate
$u_1 \sim \mathrm{Unif}(-1, 1)$, vertical wedge coordinate $u_2 \sim \mathrm{Unif}(0, 1)$, and
symmetric signed Marsaglia tail fallback $\tau$. -/
@[expose] noncomputable def proposalSpaceMeasure {Z : ℕ} (P : ZigguratPartition Z) :
    Measure (Fin Z × ℝ × ℝ × ℝ) :=
  (layerIndexMeasure Z).prod
    ((TauCeti.Probability.uniformMeasure (-1) 1).prod
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        (marsagliaTailSignedLaw
          (P.xGrid
            ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩))))

/-- Horizontal proposal coordinate $\varphi(z, u_1) = x_{z+1} u_1 \in [-x_{z+1}, x_{z+1}]$. -/
@[expose] noncomputable def proposalX {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z)
    (u₁ : ℝ) : ℝ :=
  P.xGrid z.succ * u₁

/-- Evaluation lemma for `ProbabilityTheory.ZigguratPartition.proposalX`. -/
@[simp, grind =]
theorem proposalX_apply {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) (u₁ : ℝ) :
    P.proposalX z u₁ = P.xGrid z.succ * u₁ := rfl

/-- Vertical wedge coordinate $\psi(z, u_2) = y_{z+1} + (y_z - y_{z+1}) u_2 \in (y_{z+1}, y_z]$. -/
@[expose] noncomputable def proposalY {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z)
    (u₂ : ℝ) : ℝ :=
  P.yGrid z.succ + (P.yGrid z.castSucc - P.yGrid z.succ) * u₂

/-- Evaluation lemma for `ProbabilityTheory.ZigguratPartition.proposalY`. -/
@[simp, grind =]
theorem proposalY_apply {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) (u₂ : ℝ) :
    P.proposalY z u₂ = P.yGrid z.succ + (P.yGrid z.castSucc - P.yGrid z.succ) * u₂ := rfl

/-- Single-step acceptance event on `Fin Z × ℝ × ℝ × ℝ`: on upper layers $z < Z - 1$, either
the fast check $|\varphi| < x_z$ holds or the wedge check $\psi \le e^{-\varphi^2/2}$ holds; on
the base layer $z = Z - 1$, every trial produces an accepted draw (either via $|\varphi| < x_{Z-1}$
or via the Marsaglia tail draw $\tau$). -/
@[expose] def acceptEvent {Z : ℕ} (P : ZigguratPartition Z) : Set (Fin Z × ℝ × ℝ × ℝ) :=
  {ω |
    if ω.1.val + 1 < Z then
      |P.proposalX ω.1 ω.2.1| < P.xGrid ω.1.castSucc ∨
        P.proposalY ω.1 ω.2.2.1 ≤ Real.exp (-(P.proposalX ω.1 ω.2.1) ^ 2 / 2)
    else True}

/-- Single-step output value on `Fin Z × ℝ × ℝ × ℝ`: returns $\varphi$ on upper layers or when
$|\varphi| < x_{Z-1}$ on the base layer, and returns the Marsaglia tail draw $\tau$ on the base
layer overhang $|\varphi| \ge x_{Z-1}$. -/
@[expose] noncomputable def stepValue {Z : ℕ} (P : ZigguratPartition Z)
    (ω : Fin Z × ℝ × ℝ × ℝ) : ℝ :=
  if ω.1.val + 1 < Z then P.proposalX ω.1 ω.2.1
  else if |P.proposalX ω.1 ω.2.1| < P.xGrid ω.1.castSucc then P.proposalX ω.1 ω.2.1
  else ω.2.2.2

/-- Single-step Ziggurat accepted sub-probability measure on $\mathbb{R}$. -/
@[expose] noncomputable def acceptedSubLaw {Z : ℕ} (P : ZigguratPartition Z) : Measure ℝ :=
  (P.proposalSpaceMeasure.restrict P.acceptEvent).map P.stepValue

/-- Conditioned single-step Ziggurat accepted probability law on $\mathbb{R}$. -/
@[expose] noncomputable def acceptedLaw {Z : ℕ} (P : ZigguratPartition Z) : Measure ℝ :=
  ProbabilityTheory.cond P.acceptedSubLaw Set.univ

private lemma measurableSet_fin_prod {Z : ℕ} {α : Type*} [MeasurableSpace α]
    {S : Set (Fin Z × α)} (hS : ∀ z : Fin Z, MeasurableSet (Prod.mk z ⁻¹' S)) :
    MeasurableSet S := by
  rw [show S = ⋃ z : Fin Z, ({z} : Set (Fin Z)) ×ˢ (Prod.mk z ⁻¹' S) by ext ⟨z, a⟩; simp]
  exact MeasurableSet.iUnion fun z ↦ (measurableSet_singleton z).prod (hS z)

/-- Measurability of `ProbabilityTheory.ZigguratPartition.acceptEvent`. -/
@[measurability]
theorem measurableSet_acceptEvent {Z : ℕ} (P : ZigguratPartition Z) :
    MeasurableSet P.acceptEvent := by
  refine measurableSet_fin_prod fun z ↦ ?_
  by_cases hz : z.val + 1 < Z
  · rw [show Prod.mk z ⁻¹' P.acceptEvent =
        {q : ℝ × ℝ × ℝ | |P.proposalX z q.1| < P.xGrid z.castSucc} ∪
          {q : ℝ × ℝ × ℝ |
            P.proposalY z q.2.1 ≤ Real.exp (-(P.proposalX z q.1) ^ 2 / 2)} by
      ext q; simp [acceptEvent, hz]]
    exact (measurableSet_lt ((measurable_const.mul measurable_fst).norm) measurable_const).union
      (measurableSet_le (measurable_const.add (measurable_const.mul measurable_snd.fst))
        ((measurable_const.mul measurable_fst).pow_const 2 |>.neg.div_const 2 |>.exp))
  · rw [show Prod.mk z ⁻¹' P.acceptEvent = Set.univ by ext q; simp [acceptEvent, hz]]
    exact MeasurableSet.univ

/-- Measurability of `ProbabilityTheory.ZigguratPartition.stepValue`. -/
@[fun_prop]
theorem measurable_stepValue {Z : ℕ} (P : ZigguratPartition Z) :
    Measurable P.stepValue := by
  intro s hs
  refine measurableSet_fin_prod fun z ↦ hs.preimage ?_
  by_cases hz : z.val + 1 < Z
  · rw [show (fun q : ℝ × ℝ × ℝ ↦ P.stepValue (z, q)) = fun q ↦ P.proposalX z q.1 by
      ext q; simp [stepValue, hz]]
    exact measurable_const.mul measurable_fst
  · rw [show (fun q : ℝ × ℝ × ℝ ↦ P.stepValue (z, q)) =
        fun q ↦ if |P.proposalX z q.1| < P.xGrid z.castSucc then P.proposalX z q.1 else q.2.2 by
      ext q; simp [stepValue, hz]]
    exact Measurable.ite
      (measurableSet_lt ((measurable_const.mul measurable_fst).norm) measurable_const)
      (measurable_const.mul measurable_fst) measurable_snd.snd

/-! ### 3. Slice Measure Identities and Exact Standard Normal Law -/

private lemma map_proposalX_uniformMeasure {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z) :
    (TauCeti.Probability.uniformMeasure (-1) 1).map (P.proposalX z) =
      TauCeti.Probability.uniformMeasure (-P.xGrid z.succ) (P.xGrid z.succ) := by
  have hc : 0 < P.xGrid z.succ := P.xGrid_succ_pos z
  have h1 : TauCeti.Probability.uniformMeasure (-1) 1 =
      (TauCeti.Probability.uniformMeasure 0 1).map (fun t : ℝ ↦ -1 + (1 - (-1)) * t) :=
    (TauCeti.Probability.map_uniformMeasure_affine (by norm_num : (-1 : ℝ) < 1)).symm
  have h2 : (TauCeti.Probability.uniformMeasure 0 1).map
        (fun t : ℝ ↦ -P.xGrid z.succ + (P.xGrid z.succ - (-P.xGrid z.succ)) * t) =
      TauCeti.Probability.uniformMeasure (-P.xGrid z.succ) (P.xGrid z.succ) :=
    TauCeti.Probability.map_uniformMeasure_affine (by linarith)
  have hcomp : P.proposalX z ∘ (fun t : ℝ ↦ -1 + (1 - (-1)) * t) =
      fun t : ℝ ↦ -P.xGrid z.succ + (P.xGrid z.succ - (-P.xGrid z.succ)) * t := by
    ext t; dsimp [proposalX]; ring
  have hmp : Measurable (P.proposalX z) := measurable_const.mul measurable_id
  have hlin : Measurable (fun t : ℝ ↦ -1 + (1 - (-1)) * t) := by fun_prop
  rw [h1, Measure.map_map hmp hlin, hcomp, h2]

private lemma gaussianReal_abs_gt_eq {r : ℝ} (hr : 0 < r) :
    (gaussianReal 0 1) {x : ℝ | r < |x|} =
      ENNReal.ofReal (2 * (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ u in Set.Ioi r, Real.exp (-u ^ 2 / 2)) := by
  have hneg_γ : (gaussianReal 0 1).map Neg.neg = gaussianReal 0 1 := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have htail_lt : {x : ℝ | r < |x|} = Set.Iio (-r) ∪ Set.Ioi r := by
    ext x; rw [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg]; exact or_comm
  have hdisj_lt : Disjoint (Set.Iio (-r)) (Set.Ioi r) := by
    rw [disjoint_left]; intro x h1 h2; linarith [mem_Iio.mp h1, mem_Ioi.mp h2]
  have hIio_γ : (gaussianReal 0 1) (Set.Iio (-r)) = (gaussianReal 0 1) (Set.Ioi r) := by
    have hpre : Neg.neg ⁻¹' Set.Ioi r = Set.Iio (-r) := by ext x; simp
    calc (gaussianReal 0 1) (Set.Iio (-r))
        = ((gaussianReal 0 1).map Neg.neg) (Set.Ioi r) := by
          rw [Measure.map_apply measurable_neg measurableSet_Ioi, hpre]
      _ = (gaussianReal 0 1) (Set.Ioi r) := by rw [hneg_γ]
  have hIoi_eq : (gaussianReal 0 1) (Set.Ioi r) = ENNReal.ofReal (gaussianQ r) := by
    rw [gaussianQ_eq_measureReal_Ioi, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [htail_lt, measure_union hdisj_lt measurableSet_Ioi, hIio_γ, ← two_mul, hIoi_eq,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), gaussianQ_def]
  congr 1; ring

private lemma uniformMeasure_abs_ge {r x_Z : ℝ} (hr : 0 < r) (hrx : r < x_Z) :
    (TauCeti.Probability.uniformMeasure (-x_Z) x_Z) {x : ℝ | r ≤ |x|} =
      ENNReal.ofReal ((x_Z - r) / x_Z) := by
  rw [TauCeti.Probability.uniformMeasure_apply]
  have hinter_eq : {x : ℝ | r ≤ |x|} ∩ Set.Ioc (-x_Z) x_Z =
      ((Set.Ioc (-x_Z) (-r) ∪ Set.Ioc r x_Z) ∪ {r}) := by
    ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioc, mem_union, mem_singleton_iff, le_abs]
    constructor
    · rintro ⟨h1 | h2, hlo, hhi⟩
      · rcases eq_or_lt_of_le h1 with rfl | h1'
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨h1', hhi⟩)
      · exact Or.inl (Or.inl ⟨hlo, by linarith⟩)
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | rfl)
      · exact ⟨Or.inr (by linarith), h1, by linarith⟩
      · exact ⟨Or.inl h1.le, by linarith, h2⟩
      · exact ⟨Or.inl le_rfl, by linarith, hrx.le⟩
  have hdisj_union : Disjoint (Set.Ioc (-x_Z) (-r)) (Set.Ioc r x_Z) := by
    rw [disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  have hdisj_r : Disjoint (Set.Ioc (-x_Z) (-r) ∪ Set.Ioc r x_Z) {r} := by
    rw [disjoint_right]; rintro x rfl (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  have hvol_inter : volume ({x : ℝ | r ≤ |x|} ∩ Set.Ioc (-x_Z) x_Z) =
      ENNReal.ofReal (2 * (x_Z - r)) := by
    rw [hinter_eq, measure_union hdisj_r (measurableSet_singleton r), measure_singleton r,
      add_zero, measure_union hdisj_union measurableSet_Ioc, Real.volume_Ioc, Real.volume_Ioc,
      ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1; ring
  have hxZ_pos : 0 < x_Z := lt_trans hr hrx
  rw [hvol_inter, show x_Z - -x_Z = 2 * x_Z by ring,
    ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [hxZ_pos.ne']

private lemma ae_eq_abs_gt_abs_le (s : Set ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (s ∩ {x : ℝ | r < |x|}) =ᵐ[volume] (s ∩ {x : ℝ | r ≤ |x|}) := by
  have hpair_le : volume ({-r, r} : Set ℝ) ≤ 0 := by
    rw [Set.insert_eq]
    calc volume ({-r} ∪ ({r} : Set ℝ))
        ≤ volume ({-r} : Set ℝ) + volume ({r} : Set ℝ) := measure_union_le _ _
      _ = 0 := by simp [measure_singleton]
  have hpair : volume ({-r, r} : Set ℝ) = 0 := le_antisymm hpair_le bot_le
  have hnull : volume ({x : ℝ | r ≤ |x|} \ {x : ℝ | r < |x|}) = 0 := by
    refine measure_mono_null (t := {-r, r}) ?_ hpair
    intro x ⟨hle, hlt⟩
    rcases (abs_eq hr).mp (le_antisymm (not_lt.mp hlt) hle) with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  refine ae_eq_set.mpr
    ⟨measure_mono_null (fun x ⟨⟨hxs, hlt⟩, hnot⟩ ↦ hnot ⟨hxs, (mem_ofPred_eq.mp hlt).le⟩)
      measure_empty,
      measure_mono_null ?_ hnull⟩
  rintro x ⟨⟨_, hle⟩, hnot⟩; exact ⟨hle, fun hlt ↦ hnot ⟨‹_›, hlt⟩⟩

private lemma layer_slice_measure_upper {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z)
    (hz : z.val + 1 < Z) {s : Set ℝ} (hs : MeasurableSet s) :
    ((TauCeti.Probability.uniformMeasure (-1) 1).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod
          (marsagliaTailSignedLaw
            (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le)
              zero_lt_one)⟩))))
        (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (P.layerDensity z x) := by
  classical
  have hr_tail_pos : 0 < P.xGrid
      ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ :=
    P.xGrid_pos_of_pos (show (0 : Fin (Z + 1)) < ⟨Z - 1, _⟩ from
      Fin.mk_lt_mk.mpr (Nat.sub_pos_of_lt P.two_le))
  let ν₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let ν₂ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let ν₃ : Measure ℝ := marsagliaTailSignedLaw
    (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩)
  have hprob₃ : IsProbabilityMeasure ν₃ := isProbabilityMeasure_marsagliaTailSignedLaw hr_tail_pos
  have hE : MeasurableSet (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) :=
    (P.measurableSet_acceptEvent.inter (hs.preimage P.measurable_stepValue)).preimage
      measurable_prodMk_left
  set c : ℝ := P.xGrid z.succ
  have hc : 0 < c := P.xGrid_succ_pos z
  set a : ℝ := P.xGrid z.castSucc
  have ha_nonneg : 0 ≤ a := P.xGrid_nonneg z.castSucc
  set y_hi : ℝ := P.yGrid z.castSucc
  set y_lo : ℝ := P.yGrid z.succ
  have hy_lt : y_lo < y_hi := P.strictAnti_yGrid (Fin.castSucc_lt_succ (i := z))
  have hy_diff_pos : 0 < y_hi - y_lo := sub_pos.mpr hy_lt
  have harea : c * (y_hi - y_lo) = P.layerArea := P.strip_area_eq z
  -- Step 1: Disintegrate the product slice along horizontal coordinate `u₁`.
  rw [Measure.prod_apply hE]
  have hae_u₁ : ∀ᵐ u₁ ∂ν₁,
      (ν₂.prod ν₃)
          (Prod.mk u₁ ⁻¹' (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s))) =
        ENNReal.ofReal (2 * c) *
          s.indicator (fun x ↦ ENNReal.ofReal (P.layerDensity z x)) (P.proposalX z u₁) := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with u₁ hu₁
    set φ : ℝ := P.proposalX z u₁
    have hφ_abs : |φ| ≤ c := by
      have hu_abs : |u₁| ≤ 1 := abs_le.mpr ⟨hu₁.1.le, hu₁.2⟩
      dsimp [φ, proposalX]; rw [abs_mul, abs_of_pos hc]; exact mul_le_of_le_one_right hc.le hu_abs
    by_cases hφs : φ ∈ s
    · have hslice : Prod.mk u₁ ⁻¹' (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) =
          {u₂ : ℝ | |φ| < a ∨ y_lo + (y_hi - y_lo) * u₂ ≤ Real.exp (-φ ^ 2 / 2)} ×ˢ
            Set.univ := by
        ext ⟨u₂, τ⟩
        simp only [mem_preimage, mem_inter_iff, acceptEvent, stepValue, hz, ↓reduceIte,
          mem_prod, mem_ofPred_eq, mem_univ, and_true]
        change (|φ| < a ∨ proposalY P z u₂ ≤ Real.exp (-φ ^ 2 / 2)) ∧ φ ∈ s ↔
          |φ| < a ∨ y_lo + (y_hi - y_lo) * u₂ ≤ Real.exp (-φ ^ 2 / 2)
        simp [hφs, proposalY, y_lo, y_hi]
      rw [hslice, Measure.prod_prod, measure_univ, mul_one, indicator_of_mem hφs,
        P.layerDensity_of_lt hz, ite_eq_left hφ_abs]
      have hquo : ENNReal.ofReal (2 * c) *
          ENNReal.ofReal ((min y_hi (Real.exp (-φ ^ 2 / 2)) - y_lo) / (2 * P.layerArea)) =
          ENNReal.ofReal ((min y_hi (Real.exp (-φ ^ 2 / 2)) - y_lo) / (y_hi - y_lo)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [← harea]; field_simp [hc.ne', hy_diff_pos.ne']
      rw [hquo]
      by_cases hφa : |φ| < a
      · have huniv_set :
            {u₂ : ℝ | |φ| < a ∨ y_lo + (y_hi - y_lo) * u₂ ≤ Real.exp (-φ ^ 2 / 2)} =
              Set.univ := by ext u₂; simp [hφa]
        have hyhi_lt : y_hi < Real.exp (-φ ^ 2 / 2) := by
          dsimp [y_hi, a]; rw [P.yGrid_eq_exp z, Real.exp_lt_exp]
          linarith [sq_lt_sq' (by linarith [abs_nonneg φ]) hφa, sq_abs φ]
        rw [huniv_set, measure_univ, min_eq_left hyhi_lt.le,
          div_self hy_diff_pos.ne', ENNReal.ofReal_one]
      · have hexp_le : Real.exp (-φ ^ 2 / 2) ≤ y_hi := by
          dsimp [y_hi, a]; rw [P.yGrid_eq_exp z, Real.exp_le_exp]
          linarith [sq_le_sq' (by linarith) (le_of_not_gt hφa), sq_abs φ]
        set t : ℝ := (Real.exp (-φ ^ 2 / 2) - y_lo) / (y_hi - y_lo)
        have ht1 : t ≤ 1 := (div_le_one hy_diff_pos).mpr (by linarith)
        have hIic :
            {u₂ : ℝ | |φ| < a ∨ y_lo + (y_hi - y_lo) * u₂ ≤ Real.exp (-φ ^ 2 / 2)} =
              Set.Iic t := by
          ext u₂; simp only [mem_ofPred_eq, hφa, false_or, mem_Iic, t]
          rw [le_div_iff₀' hy_diff_pos]; constructor <;> intro h <;> linarith
        have hdisj_t : Disjoint (Set.Iio t) {t} :=
          disjoint_left.mpr fun x hx1 hx2 ↦ (mem_Iio.mp hx1).ne (mem_singleton_iff.mp hx2)
        have hsing_t : ν₂ {t} = 0 := by
          rw [TauCeti.Probability.uniformMeasure_apply]
          simp [measure_mono_null inter_subset_left (measure_singleton t)]
        have hν₂_Iic : ν₂ (Set.Iic t) = ENNReal.ofReal t := by
          rw [show Set.Iic t = Set.Iio t ∪ {t} by ext x; simp [le_iff_lt_or_eq],
            measure_union hdisj_t (measurableSet_singleton t), hsing_t, add_zero,
            TauCeti.Probability.uniformMeasure_Iio zero_lt_one ht1]
          simp
        rw [hIic, hν₂_Iic, min_eq_right hexp_le]
    · have hslice : Prod.mk u₁ ⁻¹' (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) = ∅ := by
        ext ⟨u₂, τ⟩
        simp only [mem_preimage, mem_inter_iff, stepValue, hz, ↓reduceIte, mem_empty_iff_false,
          iff_false, not_and]
        intro _
        exact hφs
      rw [hslice, measure_empty, indicator_of_notMem hφs, mul_zero]
  -- Step 2: Push forward `u₁` to `Unif(-c, c)` and identify the `s`-restricted integral.
  rw [lintegral_congr_ae hae_u₁]
  have hmeas_ind : Measurable fun x : ℝ ↦
      ENNReal.ofReal (2 * c) *
        s.indicator (fun y ↦ ENNReal.ofReal (P.layerDensity z y)) x :=
    measurable_const.mul ((P.measurable_layerDensity z).ennreal_ofReal.indicator hs)
  have hmp : Measurable (P.proposalX z) := measurable_const.mul measurable_id
  have hmap : ∫⁻ u₁, ENNReal.ofReal (2 * c) *
        s.indicator (fun x ↦ ENNReal.ofReal (P.layerDensity z x)) (P.proposalX z u₁) ∂ν₁ =
      ∫⁻ x, ENNReal.ofReal (2 * c) *
        s.indicator (fun y ↦ ENNReal.ofReal (P.layerDensity z y)) x ∂
          (TauCeti.Probability.uniformMeasure (-c) c) := by
    rw [← map_proposalX_uniformMeasure P z, lintegral_map hmeas_ind hmp]
  rw [hmap, TauCeti.Probability.uniformMeasure_eq_smul, lintegral_smul_measure,
    lintegral_const_mul _ ((P.measurable_layerDensity z).ennreal_ofReal.indicator hs), smul_eq_mul]
  have hinv_mul : (ENNReal.ofReal (c - -c))⁻¹ * ENNReal.ofReal (2 * c) = 1 := by
    rw [show c - -c = 2 * c by ring]
    exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  rw [← mul_assoc, hinv_mul, one_mul, ← lintegral_indicator hs]
  refine le_antisymm (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
  rw [← lintegral_indicator measurableSet_Ioc]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_iff.mpr (by simp [measure_singleton] : volume {x : ℝ | ¬ x ≠ -c} = 0)] with
    x hxne
  by_cases hxs : x ∈ s
  · by_cases hxIoc : x ∈ Set.Ioc (-c) c
    · simp [hxs, hxIoc]
    · have hnle : ¬ (|x| ≤ c) := fun hle ↦
        hxIoc ⟨lt_of_le_of_ne (abs_le.mp hle).1 hxne.symm, (abs_le.mp hle).2⟩
      change ¬ (|x| ≤ P.xGrid z.succ) at hnle
      simp [hxs, hxIoc, P.layerDensity_of_lt hz, hnle]
  · simp [hxs]

private lemma layer_slice_measure_base {Z : ℕ} (P : ZigguratPartition Z) (z : Fin Z)
    (hz : ¬ z.val + 1 < Z) {s : Set ℝ} (hs : MeasurableSet s) :
    ((TauCeti.Probability.uniformMeasure (-1) 1).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod
          (marsagliaTailSignedLaw
            (P.xGrid ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le)
              zero_lt_one)⟩))))
        (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (P.layerDensity z x) := by
  classical
  have hZ2 := P.two_le
  have hA := P.layerArea_pos
  have hz_last : z.val = Z - 1 := by omega
  have hz_eq : z = ⟨Z - 1, Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one⟩ :=
    Fin.ext hz_last
  set r_tail : ℝ := P.xGrid z.castSucc
  have hr_tail_pos : 0 < r_tail := P.xGrid_pos_of_pos (by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc, hz_last]; omega)
  let ν₁ : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
  let ν₂ : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  let ν₃ : Measure ℝ := marsagliaTailSignedLaw r_tail
  have hprob₃ : IsProbabilityMeasure ν₃ := isProbabilityMeasure_marsagliaTailSignedLaw hr_tail_pos
  set x_Z : ℝ := P.xGrid z.succ
  have hxZ_last : z.succ = Fin.last Z := Fin.ext (by simp [Fin.succ, Fin.last, hz_last]; omega)
  have hxZ_pos : 0 < x_Z := P.xGrid_succ_pos z
  have hr_lt_xZ : r_tail < x_Z := P.strictMono_xGrid (Fin.castSucc_lt_succ (i := z))
  set y_r : ℝ := P.yGrid z.castSucc
  have hyr_pos : 0 < y_r := P.yGrid_pos z
  have hbase_eq : x_Z * y_r = P.layerArea := by
    dsimp [x_Z, y_r]; rw [hxZ_last, hz_eq]; exact P.base_area_eq
  have htail_eq : ∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2) = (x_Z - r_tail) * y_r := by
    dsimp [r_tail, x_Z, y_r]; rw [hxZ_last, hz_eq]; exact P.tail_area_eq
  -- Step 1: Partition the base slice into fast-core `E₁` (`|φ| < r_tail`) and tail fallback `E₂`.
  let E₁ : Set (ℝ × ℝ × ℝ) :=
    {q : ℝ × ℝ × ℝ | |P.proposalX z q.1| < r_tail ∧ P.proposalX z q.1 ∈ s}
  let E₂ : Set (ℝ × ℝ × ℝ) :=
    {q : ℝ × ℝ × ℝ | r_tail ≤ |P.proposalX z q.1| ∧ q.2.2 ∈ s}
  have hE_split : Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s) = E₁ ∪ E₂ := by
    ext ⟨u₁, u₂, τ⟩
    simp only [mem_preimage, mem_inter_iff, acceptEvent, stepValue, hz, ↓reduceIte, mem_union,
      mem_ofPred_eq, E₁, E₂, r_tail]
    split_ifs with hlt
    · simp only [proposalX_apply, abs_mul] at hlt
      simp [hlt, hlt.not_ge]
    · simp only [proposalX_apply, abs_mul] at hlt
      simp [hlt, not_lt.mp hlt]
  have hdisj : Disjoint E₁ E₂ := by
    rw [disjoint_left]; rintro ⟨u₁, u₂, τ⟩ ⟨h1, _⟩ ⟨h2, _⟩; exact h2.not_gt h1
  have hE₂_meas : MeasurableSet E₂ :=
    (measurableSet_le measurable_const (measurable_const.mul measurable_fst).norm).inter
      (hs.preimage measurable_snd.snd)
  have hmp : Measurable (P.proposalX z) := measurable_const.mul measurable_id
  have hmeas_lt_abs : MeasurableSet (s ∩ {x : ℝ | |x| < r_tail}) :=
    hs.inter (measurableSet_lt continuous_abs.measurable measurable_const)
  have hmeas_ge_abs : MeasurableSet (s ∩ {x : ℝ | r_tail ≤ |x|}) :=
    hs.inter (measurableSet_le measurable_const continuous_abs.measurable)
  -- Step 2: Evaluate the fast-core contribution `E₁` via `Unif(-x_Z, x_Z)`.
  have hprod₁ : (ν₁.prod (ν₂.prod ν₃)) E₁ =
      ∫⁻ x in s ∩ {x : ℝ | |x| < r_tail}, ENNReal.ofReal (P.layerDensity z x) := by
    have hE₁_prod : E₁ =
        (P.proposalX z ⁻¹' (s ∩ {x : ℝ | |x| < r_tail})) ×ˢ (Set.univ ×ˢ Set.univ) := by
      ext ⟨u₁, u₂, τ⟩; simp [E₁, and_comm]
    have hsub_Ioc : s ∩ {x : ℝ | |x| < r_tail} ⊆ Set.Ioc (-x_Z) x_Z := by
      rintro x ⟨_, hx⟩; rw [mem_ofPred_eq, abs_lt] at hx; exact ⟨by linarith, by linarith⟩
    rw [hE₁_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
      mul_one, mul_one, ← Measure.map_apply hmp hmeas_lt_abs, map_proposalX_uniformMeasure P z]
    change (TauCeti.Probability.uniformMeasure (-x_Z) x_Z) (s ∩ {x : ℝ | |x| < r_tail}) = _
    rw [TauCeti.Probability.uniformMeasure_apply, inter_eq_left.mpr hsub_Ioc]
    have hconst_eq : (ENNReal.ofReal (x_Z - -x_Z))⁻¹ =
        ENNReal.ofReal (y_r / (2 * P.layerArea)) := by
      rw [show x_Z - -x_Z = 2 * x_Z by ring, ← ENNReal.ofReal_inv_of_pos (by positivity)]
      congr 1; rw [← hbase_eq]; field_simp [hxZ_pos.ne', hyr_pos.ne']
    rw [hconst_eq, ← setLIntegral_const (s ∩ {x : ℝ | |x| < r_tail})]
    refine setLIntegral_congr_fun hmeas_lt_abs fun x ⟨_, hx⟩ ↦ ?_
    have hx' : |x| < P.xGrid z.castSucc := hx
    rw [P.layerDensity_last hz, ite_eq_left hx']
  -- Step 3: Evaluate the tail-overhang contribution `E₂` via `marsagliaTailSignedLaw`.
  have hprod₂ : (ν₁.prod (ν₂.prod ν₃)) E₂ =
      ∫⁻ x in s ∩ {x : ℝ | r_tail ≤ |x|}, ENNReal.ofReal (P.layerDensity z x) := by
    have hE₂_prod : E₂ = (P.proposalX z ⁻¹' {x : ℝ | r_tail ≤ |x|}) ×ˢ (Set.univ ×ˢ s) := by
      ext ⟨u₁, u₂, τ⟩; simp [E₂]
    have hmeas_tail : MeasurableSet {x : ℝ | r_tail ≤ |x|} :=
      measurableSet_le measurable_const continuous_abs.measurable
    have hunif_tail : (TauCeti.Probability.uniformMeasure (-x_Z) x_Z) {x : ℝ | r_tail ≤ |x|} =
        ENNReal.ofReal ((∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2)) / P.layerArea) := by
      rw [uniformMeasure_abs_ge hr_tail_pos hr_lt_xZ, htail_eq, ← hbase_eq]
      congr 1; field_simp [hxZ_pos.ne', hyr_pos.ne']
    rw [hE₂_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul,
      ← Measure.map_apply hmp hmeas_tail, map_proposalX_uniformMeasure P z]
    change (TauCeti.Probability.uniformMeasure (-x_Z) x_Z) {x : ℝ | r_tail ≤ |x|} * ν₃ s = _
    rw [hunif_tail]
    have hν₃ : ν₃ s = ((gaussianReal 0 1) {x : ℝ | r_tail < |x|})⁻¹ *
        (gaussianReal 0 1) (s ∩ {x : ℝ | r_tail < |x|}) := by
      dsimp [ν₃]
      rw [marsagliaTailSignedLaw_eq_cond_gaussianReal hr_tail_pos, cond_apply' hs,
        inter_comm {x : ℝ | r_tail < |x|} s]
    have hI_pos : 0 < ∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2) := by
      have hq : ∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2) =
          Real.sqrt (2 * Real.pi) * gaussianQ r_tail := by
        rw [gaussianQ_def]
        have hne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne]
      rw [hq]; exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (gaussianQ_pos r_tail)
    have hden_pos : 0 < 2 * (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2) :=
      mul_pos (by positivity) hI_pos
    have hnum_nonneg : 0 ≤ (∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2)) / P.layerArea :=
      div_nonneg hI_pos.le P.layerArea_pos.le
    have hpref : ENNReal.ofReal ((∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2)) / P.layerArea) *
        (ENNReal.ofReal (2 * (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2)))⁻¹ =
        ENNReal.ofReal (Real.sqrt (2 * Real.pi) / (2 * P.layerArea)) := by
      rw [← ENNReal.ofReal_inv_of_pos hden_pos, ← ENNReal.ofReal_mul hnum_nonneg]
      congr 1
      have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      set I : ℝ := ∫ u in Set.Ioi r_tail, Real.exp (-u ^ 2 / 2)
      have hI_ne : I ≠ 0 := hI_pos.ne'
      field_simp [hI_ne, hpi_ne, P.layerArea_pos.ne']
    have hmeas_lt : MeasurableSet (s ∩ {x : ℝ | r_tail < |x|}) :=
      hs.inter (measurableSet_lt measurable_const continuous_abs.measurable)
    have hγ_inter : (gaussianReal 0 1) (s ∩ {x : ℝ | r_tail < |x|}) =
        ∫⁻ x in s ∩ {x : ℝ | r_tail < |x|}, ENNReal.ofReal (gaussianPDFReal 0 1 x) := by
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ hmeas_lt]
      simp_rw [gaussianPDF_def]
    rw [hν₃, gaussianReal_abs_gt_eq hr_tail_pos, ← mul_assoc, hpref, hγ_inter,
      ← lintegral_const_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal,
      setLIntegral_congr (ae_eq_abs_gt_abs_le s hr_tail_pos.le)]
    refine setLIntegral_congr_fun hmeas_ge_abs fun x ⟨_, hx⟩ ↦ ?_
    have hx' : r_tail ≤ |x| := hx
    rw [P.layerDensity_last hz, ite_eq_right (not_lt.mpr hx'),
      ← ENNReal.ofReal_mul (by positivity), TauCeti.Probability.gaussianPDFReal_zero_one]
    congr 1
    have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hexp_pt : Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2 / 2) := by ring_nf
    rw [hexp_pt]; field_simp [hpi_ne, P.layerArea_pos.ne']
  -- Step 4: Recombine the disjoint `E₁` and `E₂` integrals over `s`.
  have hdisj_s : Disjoint (s ∩ {x : ℝ | |x| < r_tail}) (s ∩ {x : ℝ | r_tail ≤ |x|}) := by
    rw [disjoint_left]; intro x h1 h2
    simp only [mem_inter_iff, mem_ofPred_eq] at h1 h2; exact h2.2.not_gt h1.2
  have hunion_s : (s ∩ {x : ℝ | |x| < r_tail}) ∪ (s ∩ {x : ℝ | r_tail ≤ |x|}) = s := by
    ext x; simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (lt_or_ge |x| r_tail).elim (fun h ↦ Or.inl ⟨hx, h⟩) (fun h ↦ Or.inr ⟨hx, h⟩)⟩
  have htot : (ν₁.prod (ν₂.prod ν₃)) (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (P.layerDensity z x) := by
    rw [hE_split, measure_union hdisj hE₂_meas, hprod₁, hprod₂,
      ← lintegral_add_measure, ← Measure.restrict_union hdisj_s hmeas_ge_abs, hunion_s]
  simpa [ν₁, ν₂, ν₃, r_tail, hz_eq] using htot

/-- Exact sub-probability measure identity for a single step of the Ziggurat algorithm:
`P.acceptedSubLaw` equals `ENNReal.ofReal (√(2π) / (2 Z A)) • gaussianReal 0 1`. -/
theorem acceptedSubLaw_eq_smul_gaussianReal {Z : ℕ} (P : ZigguratPartition Z) :
    P.acceptedSubLaw =
      ENNReal.ofReal (Real.sqrt (2 * Real.pi) / (2 * (Z : ℝ) * P.layerArea)) •
        gaussianReal 0 1 := by
  classical
  have hA := P.layerArea_pos
  have hr_tail_pos : 0 < P.xGrid
      ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩ :=
    P.xGrid_pos_of_pos (show (0 : Fin (Z + 1)) < ⟨Z - 1, _⟩ from
      Fin.mk_lt_mk.mpr (Nat.sub_pos_of_lt P.two_le))
  have hprob_tail : IsProbabilityMeasure (marsagliaTailSignedLaw (P.xGrid
      ⟨Z - 1, Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩)) :=
    isProbabilityMeasure_marsagliaTailSignedLaw hr_tail_pos
  ext s hs
  -- Step 1: Sum the layer slice integrals using `layer_slice_measure_upper` and `_base`.
  have hE : MeasurableSet (P.acceptEvent ∩ P.stepValue ⁻¹' s) :=
    P.measurableSet_acceptEvent.inter (hs.preimage P.measurable_stepValue)
  rw [acceptedSubLaw, Measure.map_apply P.measurable_stepValue hs,
    Measure.restrict_apply' P.measurableSet_acceptEvent, inter_comm,
    proposalSpaceMeasure, Measure.prod_apply hE, layerIndexMeasure,
    lintegral_smul_measure, lintegral_fintype]
  simp only [Measure.count_singleton, mul_one]
  have hslice : ∀ z : Fin Z,
      ((TauCeti.Probability.uniformMeasure (-1) 1).prod
          ((TauCeti.Probability.uniformMeasure 0 1).prod
            (marsagliaTailSignedLaw
              (P.xGrid
                ⟨Z - 1,
                  Nat.lt_succ_of_lt (Nat.sub_lt (Nat.zero_lt_of_lt P.two_le) zero_lt_one)⟩))))
          (Prod.mk z ⁻¹' (P.acceptEvent ∩ P.stepValue ⁻¹' s)) =
        ∫⁻ x in s, ENNReal.ofReal (P.layerDensity z x) := fun z ↦
    if hz : z.val + 1 < Z then layer_slice_measure_upper P z hz hs
    else layer_slice_measure_base P z hz hs
  simp_rw [hslice]
  -- Step 2: Telescope the layer densities via `sum_layerDensity_eq` and match `gaussianReal 0 1`.
  rw [← lintegral_finsetSum Finset.univ (fun z _ ↦ (P.measurable_layerDensity z).ennreal_ofReal)]
  have hsum_eq : (fun x : ℝ ↦ ∑ z ∈ Finset.univ, ENNReal.ofReal (P.layerDensity z x)) =
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2 / 2) / (2 * P.layerArea)) := by
    ext x
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ P.layerDensity_nonneg z x)]
    exact congrArg ENNReal.ofReal (P.sum_layerDensity_eq x)
  rw [setLIntegral_congr_fun hs (fun x _ ↦ congrFun hsum_eq x),
    _root_.smul_apply, smul_eq_mul, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ hs]
  simp_rw [gaussianPDF_def]
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (Nat.zero_lt_of_lt P.two_le)
  have hZ_inv : (Z : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Z : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast Z, ← ENNReal.ofReal_inv_of_pos hZ_pos]
  have hmeas_rhs : Measurable fun x : ℝ ↦
      ENNReal.ofReal (Real.exp (-x ^ 2 / 2) / (2 * P.layerArea)) :=
    ((measurable_id.pow_const 2).neg.div_const 2).exp.div_const (2 * P.layerArea) |>.ennreal_ofReal
  rw [hZ_inv, smul_eq_mul, ← lintegral_const_mul _ (measurable_gaussianPDFReal 0 1).ennreal_ofReal,
    ← lintegral_const_mul _ hmeas_rhs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    TauCeti.Probability.gaussianPDFReal_zero_one]
  congr 1
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp_pt : Real.exp (-(x ^ 2 / 2)) = Real.exp (-x ^ 2 / 2) := by ring_nf
  rw [hexp_pt]; field_simp [hZ_pos.ne', hpi_ne, P.layerArea_pos.ne']

/-- Single-step acceptance probability on the full Ziggurat proposal space:
`P.proposalSpaceMeasure.real P.acceptEvent =
Real.sqrt (2 * Real.pi) / (2 * (Z : ℝ) * P.layerArea)`. -/
theorem acceptProb_eq {Z : ℕ} (P : ZigguratPartition Z) :
    P.proposalSpaceMeasure.real P.acceptEvent =
      Real.sqrt (2 * Real.pi) / (2 * (Z : ℝ) * P.layerArea) := by
  have huniv : P.acceptedSubLaw Set.univ = P.proposalSpaceMeasure P.acceptEvent := by
    rw [acceptedSubLaw, Measure.map_apply P.measurable_stepValue MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply' P.measurableSet_acceptEvent, univ_inter]
  have h := congrArg (fun μ : Measure ℝ ↦ μ Set.univ) P.acceptedSubLaw_eq_smul_gaussianReal
  rw [huniv, _root_.smul_apply, smul_eq_mul, measure_univ, mul_one] at h
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (Nat.zero_lt_of_lt P.two_le)
  have hA_pos : 0 < P.layerArea := P.layerArea_pos
  rw [Measure.real, h, ENNReal.toReal_ofReal (by positivity)]

/-- Conditioning `P.acceptedSubLaw` on `Set.univ` recovers `ProbabilityTheory.gaussianReal 0 1`
identically. -/
theorem cond_acceptedSubLaw_univ {Z : ℕ} (P : ZigguratPartition Z) :
    ProbabilityTheory.cond P.acceptedSubLaw Set.univ = gaussianReal 0 1 := by
  have hZ_pos : (0 : ℝ) < Z := Nat.cast_pos.mpr (Nat.zero_lt_of_lt P.two_le)
  have hc_pos : 0 < Real.sqrt (2 * Real.pi) / (2 * (Z : ℝ) * P.layerArea) := by
    have hA : 0 < P.layerArea := P.layerArea_pos; positivity
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (2 * Real.pi) / (2 * (Z : ℝ) * P.layerArea))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  ext s
  rw [cond_apply MeasurableSet.univ, P.acceptedSubLaw_eq_smul_gaussianReal, _root_.smul_apply,
    _root_.smul_apply, smul_eq_mul, smul_eq_mul, measure_univ, mul_one, univ_inter,
    ← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul]

/-- Exact standard normal law of the conditioned single-step Ziggurat sampler:
`P.acceptedLaw = ProbabilityTheory.gaussianReal 0 1`. -/
theorem acceptedLaw_eq_gaussianReal {Z : ℕ} (P : ZigguratPartition Z) :
    P.acceptedLaw = gaussianReal 0 1 :=
  P.cond_acceptedSubLaw_univ

/-- Conditioning the full Ziggurat proposal space on `P.acceptEvent` and pushing forward along
`P.stepValue` yields `ProbabilityTheory.gaussianReal 0 1` identically. -/
theorem map_stepValue_cond_acceptEvent {Z : ℕ} (P : ZigguratPartition Z) :
    (P.proposalSpaceMeasure[|P.acceptEvent]).map P.stepValue = gaussianReal 0 1 := by
  have heq : (P.proposalSpaceMeasure[|P.acceptEvent]).map P.stepValue =
      ProbabilityTheory.cond P.acceptedSubLaw Set.univ := by
    ext s hs
    rw [Measure.map_apply P.measurable_stepValue hs,
      cond_apply' (hs.preimage P.measurable_stepValue),
      cond_apply' hs, univ_inter, acceptedSubLaw,
      Measure.map_apply P.measurable_stepValue MeasurableSet.univ,
      Measure.map_apply P.measurable_stepValue hs,
      preimage_univ, Measure.restrict_apply' P.measurableSet_acceptEvent,
      Measure.restrict_apply' P.measurableSet_acceptEvent, univ_inter,
      inter_comm (P.stepValue ⁻¹' s) P.acceptEvent]
  rw [heq, P.cond_acceptedSubLaw_univ]

end ZigguratPartition

end ProbabilityTheory

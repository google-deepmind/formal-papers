module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Standard Interference Functions and Power-Control Fixed-Point Theory

Reusable foundations for Yates's standard interference functions on finite-dimensional
nonnegative orthants `ι → ℝ`, covering positivity, monotonicity, scalability, continuity on the
strictly positive orthant, fixed-point uniqueness, componentwise minimality, and global iterative
convergence:

1. **Standard Interference Functions (`Optimization.IsStandardInterference`)**:
   - Componentwise positivity `0 < D q i` on the nonnegative orthant, order-preservation
     `q₂ ≤ q₁ → D q₂ ≤ D q₁`, and strict subhomogeneity `D (c • q) i < c * D q i` for `1 < c`,
     together with derived bounds `smul_le_of_one_le` (`1 ≤ c`) and `le_smul_inv_of_lt_one`
     (`0 < c < 1`).
2. **Continuity on the Strictly Positive Orthant**:
   - `Optimization.IsStandardInterference.continuousAt_of_pos`: bracketing any point near a
     strictly positive vector `q` between `(1 - δ) • q` and `(1 + δ) • q` yields continuity at `q`.
3. **Fixed-Point Uniqueness, Minimality, Feasibility, and Global Convergence**:
   - `Optimization.IsStandardInterference.fixedPoint_unique`: at most one nonnegative fixed point.
   - `Optimization.IsStandardInterference.iterate_nonneg`, `iterate_zero_monotone`,
     `iterate_zero_le_of_subinvariant`, and `exists_fixedPoint_le_of_subinvariant`: monotone
     convergence of `D^[t] 0` to the componentwise-minimal fixed point whenever a nonnegative
     subinvariant vector `D qBar ≤ qBar` exists.
   - `Optimization.IsStandardInterference.iterate_tendsto`: global convergence of `D^[t] q₀` to
     the unique fixed point from every nonnegative initial vector `q₀` via monotone sandwiching.
   - `Optimization.IsStandardInterference.feasible_iff_exists_fixedPoint`: equivalence of
     subinvariant feasibility under an antitone side constraint `P` with fixed-point feasibility.
4. **Canonical Constructors and `Fin 2` Witnesses**:
   - `Optimization.affineInterference` and `Optimization.supInterference` preserve the standard
     interference axioms; `exists_not_fixedPoint_unique_of_zero_noise_fin2` provides sharpness
     against zero noise (alongside a private `Fin 2` convergence witness).

## Main declarations

- `Optimization.IsStandardInterference`, `Optimization.isStandardInterference_iff`,
  `Optimization.IsStandardInterference.smul_le_of_one_le`,
  `Optimization.IsStandardInterference.le_smul_inv_of_lt_one`.
- `Optimization.IsStandardInterference.continuousAt_of_pos`.
- `Optimization.IsStandardInterference.fixedPoint_unique`,
  `Optimization.IsStandardInterference.iterate_nonneg`,
  `Optimization.IsStandardInterference.iterate_zero_monotone`,
  `Optimization.IsStandardInterference.iterate_zero_le_of_subinvariant`,
  `Optimization.IsStandardInterference.exists_fixedPoint_le_of_subinvariant`,
  `Optimization.IsStandardInterference.iterate_tendsto`,
  `Optimization.IsStandardInterference.feasible_iff_exists_fixedPoint`.
- `Optimization.affineInterference`, `Optimization.affineInterference_def`,
  `Optimization.affineInterference_apply`, `Optimization.isStandardInterference_affineInterference`,
  `Optimization.supInterference`, `Optimization.supInterference_def`,
  `Optimization.supInterference_apply`, `Optimization.isStandardInterference_supInterference`,
  `Optimization.exists_not_fixedPoint_unique_of_zero_noise_fin2`.

## References

* Zhaohui Yang, Cunhua Pan, Wei Xu, Yijin Pan, Ming Chen, et al., *Power Control for Multi-Cell
  Networks with Non-Orthogonal Multiple Access*, arXiv:1707.08204 (2017) (source licensed under
  CC0 1.0).
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace Optimization

/-! ### Standard Interference Functions and Scaling Bounds -/

/-- A self-map `D` on `ι → ℝ` (for a nonempty finite index type `ι`) is a standard interference
function if it is strictly positive on the nonnegative orthant, order-preserving on the
nonnegative orthant, and strictly subhomogeneous under scalar multipliers `c > 1`. -/
structure IsStandardInterference {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : (ι → ℝ) → (ι → ℝ)) : Prop where
  /-- Strict componentwise positivity on the nonnegative orthant. -/
  pos : ∀ q, (∀ i, 0 ≤ q i) → ∀ i, 0 < D q i
  /-- Monotonicity with respect to the componentwise order on the nonnegative orthant. -/
  mono : ∀ q₁ q₂, (∀ i, 0 ≤ q₂ i) → q₂ ≤ q₁ → D q₂ ≤ D q₁
  /-- Strict scalability `D (c • q) i < c * D q i` for `c > 1` on the nonnegative orthant. -/
  scalable : ∀ q c, (∀ i, 0 ≤ q i) → 1 < c → ∀ i, D (c • q) i < c * D q i

/-- Characterization of `IsStandardInterference` in terms of positivity, monotonicity, and
strict scalability. -/
@[grind =]
theorem isStandardInterference_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (D : (ι → ℝ) → (ι → ℝ)) :
    IsStandardInterference D ↔
      (∀ q, (∀ i, 0 ≤ q i) → ∀ i, 0 < D q i) ∧
      (∀ q₁ q₂, (∀ i, 0 ≤ q₂ i) → q₂ ≤ q₁ → D q₂ ≤ D q₁) ∧
      (∀ q c, (∀ i, 0 ≤ q i) → 1 < c → ∀ i, D (c • q) i < c * D q i) :=
  ⟨fun h ↦ ⟨h.pos, h.mono, h.scalable⟩, fun ⟨hp, hm, hs⟩ ↦ ⟨hp, hm, hs⟩⟩

/-- Weak subhomogeneity `D (c • q) ≤ c • D q` for any standard interference function `D`,
nonnegative vector `q`, and multiplier `1 ≤ c`. -/
theorem IsStandardInterference.smul_le_of_one_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {c : ℝ} (hc : 1 ≤ c) :
    D (c • q) ≤ c • D q := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp
  · intro i
    exact (hD.scalable q c hq hc' i).le

/-- Reverse scaling bound `c • D q ≤ D (c • q)` for any standard interference function `D`,
nonnegative vector `q`, and multiplier `0 < c < 1`, obtained by applying scalability to `c⁻¹ > 1`
and `c • q`. -/
theorem IsStandardInterference.le_smul_inv_of_lt_one {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    c • D q ≤ D (c • q) := by
  have hcinv : 1 < c⁻¹ := (one_lt_inv₀ hc0).2 hc1
  have hcq : ∀ i, 0 ≤ (c • q) i := fun i ↦ mul_nonneg hc0.le (hq i)
  intro i
  have hsc := hD.scalable (c • q) c⁻¹ hcq hcinv i
  have hinv_smul : c⁻¹ • (c • q) = q := by
    ext j
    simp [inv_mul_cancel_left₀ hc0.ne']
  rw [hinv_smul] at hsc
  have hmul : c * D q i < c * (c⁻¹ * D (c • q) i) := mul_lt_mul_of_pos_left hsc hc0
  rw [mul_inv_cancel_left₀ hc0.ne'] at hmul
  exact hmul.le

/-! ### Continuity on the Strictly Positive Orthant -/

/-- Every standard interference function `D` is continuous at every strictly positive vector
`q` (`∀ i, 0 < q i`). -/
theorem IsStandardInterference.continuousAt_of_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    ContinuousAt D q := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let qMin : ℝ := Finset.univ.inf' Finset.univ_nonempty q
  let DqMax : ℝ := Finset.univ.sup' Finset.univ_nonempty (D q)
  have hqMin_pos : 0 < qMin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun i _ ↦ hq i)
  have hDqMax_pos : 0 < DqMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (hD.pos q (fun i ↦ (hq i).le) i₀)
      (Finset.le_sup' (D q) (Finset.mem_univ i₀))
  let δ : ℝ := min (ε / (2 * DqMax)) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have h1δ_pos : 0 < 1 - δ := by linarith
  have h1δ_lt : 1 - δ < 1 := by linarith
  have h1δ_ge : 1 ≤ 1 + δ := by linarith
  refine ⟨δ * qMin, mul_pos hδ_pos hqMin_pos, ?_⟩
  intro x hx
  rw [dist_pi_lt_iff (mul_pos hδ_pos hqMin_pos)] at hx
  have hlow : (1 - δ) • q ≤ x := by
    intro i
    have hxi := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hx i)).2
    have hqi : qMin ≤ q i := Finset.inf'_le q (Finset.mem_univ i)
    have hδq : δ * qMin ≤ δ * q i := mul_le_mul_of_nonneg_left hqi hδ_pos.le
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hhigh : x ≤ (1 + δ) • q := by
    intro i
    have hxi := (abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using hx i)).1
    have hqi : qMin ≤ q i := Finset.inf'_le q (Finset.mem_univ i)
    have hδq : δ * qMin ≤ δ * q i := mul_le_mul_of_nonneg_left hqi hδ_pos.le
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  have hlow_nonneg : ∀ i, 0 ≤ ((1 - δ) • q) i :=
    fun i ↦ mul_nonneg h1δ_pos.le (hq i).le
  have hx_nonneg : ∀ i, 0 ≤ x i := fun i ↦ le_trans (hlow_nonneg i) (hlow i)
  have hq_nonneg : ∀ i, 0 ≤ q i := fun i ↦ (hq i).le
  have hD_low : (1 - δ) • D q ≤ D x :=
    le_trans (hD.le_smul_inv_of_lt_one hq_nonneg h1δ_pos h1δ_lt)
      (hD.mono x ((1 - δ) • q) hlow_nonneg hlow)
  have hD_high : D x ≤ (1 + δ) • D q :=
    le_trans (hD.mono ((1 + δ) • q) x hx_nonneg hhigh)
      (hD.smul_le_of_one_le hq_nonneg h1δ_ge)
  have hdist_le : dist (D x) (D q) ≤ δ * DqMax := by
    rw [dist_pi_le_iff (mul_nonneg hδ_pos.le hDqMax_pos.le)]
    intro i
    rw [Real.dist_eq, abs_sub_le_iff]
    have hlo_i := hD_low i
    have hhi_i := hD_high i
    simp only [Pi.smul_apply, smul_eq_mul] at hlo_i hhi_i
    have hDqi_le : D q i ≤ DqMax := Finset.le_sup' (D q) (Finset.mem_univ i)
    have hδD : δ * D q i ≤ δ * DqMax := mul_le_mul_of_nonneg_left hDqi_le hδ_pos.le
    constructor <;> linarith
  have hδDqMax : δ * DqMax ≤ ε / 2 := by
    have h1 : δ ≤ ε / (2 * DqMax) := min_le_left _ _
    calc
      δ * DqMax ≤ (ε / (2 * DqMax)) * DqMax :=
        mul_le_mul_of_nonneg_right h1 hDqMax_pos.le
      _ = ε / 2 := by field_simp [hDqMax_pos.ne']
  linarith

/-! ### Fixed-Point Uniqueness, Minimality, Feasibility, and Iterative Convergence -/

private lemma le_of_fixedPoint {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q₁ q₂ : ι → ℝ} (hq₁ : ∀ i, 0 ≤ q₁ i) (hq₂ : ∀ i, 0 ≤ q₂ i)
    (hfix₁ : D q₁ = q₁) (hfix₂ : D q₂ = q₂) :
    q₂ ≤ q₁ := by
  by_contra hle
  rw [Pi.le_def] at hle
  push Not at hle
  obtain ⟨i₀, hi₀⟩ := hle
  have hq₁_pos : ∀ i, 0 < q₁ i := fun i ↦ hfix₁ ▸ hD.pos q₁ hq₁ i
  let c : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q₂ i / q₁ i)
  have hc_gt_one : 1 < c := by
    have h1 : 1 < q₂ i₀ / q₁ i₀ := (one_lt_div (hq₁_pos i₀)).2 hi₀
    exact lt_of_lt_of_le h1 (Finset.le_sup' (fun i ↦ q₂ i / q₁ i) (Finset.mem_univ i₀))
  have hq₂_le : q₂ ≤ c • q₁ := by
    intro i
    have hdiv : q₂ i / q₁ i ≤ c := Finset.le_sup' (fun j ↦ q₂ j / q₁ j) (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (div_le_iff₀ (hq₁_pos i)).1 hdiv
  obtain ⟨iₘ, -, hiₘ⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ q₂ i / q₁ i)
  have hq₂_eq : q₂ iₘ = c * q₁ iₘ := ((div_eq_iff (hq₁_pos iₘ).ne').1 hiₘ.symm)
  have hmono_iₘ : D q₂ iₘ ≤ D (c • q₁) iₘ := hD.mono (c • q₁) q₂ hq₂ hq₂_le iₘ
  have hsc_iₘ : D (c • q₁) iₘ < c * D q₁ iₘ := hD.scalable q₁ c hq₁ hc_gt_one iₘ
  have hfix₁_iₘ : D q₁ iₘ = q₁ iₘ := congr_fun hfix₁ iₘ
  have hfix₂_iₘ : D q₂ iₘ = q₂ iₘ := congr_fun hfix₂ iₘ
  rw [hfix₁_iₘ] at hsc_iₘ
  rw [hfix₂_iₘ] at hmono_iₘ
  linarith

/-- Any standard interference function `D` admits at most one nonnegative fixed point `D q = q`. -/
theorem IsStandardInterference.fixedPoint_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q₁ q₂ : ι → ℝ} (hq₁ : ∀ i, 0 ≤ q₁ i) (hq₂ : ∀ i, 0 ≤ q₂ i)
    (hfix₁ : D q₁ = q₁) (hfix₂ : D q₂ = q₂) :
    q₁ = q₂ :=
  le_antisymm
    (le_of_fixedPoint hD hq₂ hq₁ hfix₂ hfix₁)
    (le_of_fixedPoint hD hq₁ hq₂ hfix₁ hfix₂)

/-- Every iterate `D^[t] q₀` of a standard interference function starting from a nonnegative vector
`q₀` remains componentwise nonnegative. -/
theorem IsStandardInterference.iterate_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q₀ i) (t : ℕ) :
    ∀ i, 0 ≤ (D^[t] q₀) i := by
  induction t with
  | zero => exact hq₀
  | succ t ih =>
    intro i
    rw [Function.iterate_succ_apply']
    exact (hD.pos (D^[t] q₀) ih i).le

private lemma iterate_mono_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {q₁ q₂ : ι → ℝ} (hq₂ : ∀ i, 0 ≤ q₂ i) (hle : q₂ ≤ q₁) (t : ℕ) :
    D^[t] q₂ ≤ D^[t] q₁ := by
  induction t with
  | zero => exact hle
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hD.mono (D^[t] q₁) (D^[t] q₂) (hD.iterate_nonneg hq₂ t) ih

/-- The sequence of iterates `t ↦ D^[t] 0` starting from the zero vector is componentwise
monotone nondecreasing. -/
theorem IsStandardInterference.iterate_zero_monotone {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D) :
    Monotone (fun t ↦ D^[t] 0) := by
  refine monotone_nat_of_le_succ (fun t ↦ ?_)
  have h0_le : (0 : ι → ℝ) ≤ D 0 :=
    fun i ↦ (hD.pos 0 (fun _ ↦ le_rfl) i).le
  have h := iterate_mono_of_nonneg hD (q₂ := (0 : ι → ℝ)) (fun _ ↦ le_rfl) h0_le t
  simpa only [Function.iterate_succ_apply] using h

/-- Every iterate `D^[t] 0` starting from `0` is bounded above componentwise by any nonnegative
subinvariant vector `qBar` satisfying `D qBar ≤ qBar`. -/
theorem IsStandardInterference.iterate_zero_le_of_subinvariant {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {qBar : ι → ℝ} (hqBar : ∀ i, 0 ≤ qBar i) (hsub : D qBar ≤ qBar) :
    ∀ t, D^[t] 0 ≤ qBar := by
  intro t
  induction t with
  | zero => exact hqBar
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (hD.mono qBar (D^[t] 0) (hD.iterate_nonneg (fun _ ↦ le_rfl) t) ih) hsub

private lemma exists_fixedPoint_tendsto_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    (hfeas : ∃ qBar, (∀ i, 0 ≤ qBar i) ∧ D qBar ≤ qBar) :
    ∃ qStar, (∀ i, 0 < qStar i) ∧ D qStar = qStar ∧
      Filter.Tendsto (fun t ↦ D^[t] 0) Filter.atTop (nhds qStar) ∧
      ∀ q', (∀ i, 0 ≤ q' i) → D q' ≤ q' → qStar ≤ q' := by
  obtain ⟨qBar, hqBar, hsub⟩ := hfeas
  have hbdd : ∀ i, BddAbove (Set.range (fun t ↦ (D^[t] 0) i)) := by
    intro i
    refine ⟨qBar i, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hD.iterate_zero_le_of_subinvariant hqBar hsub t i
  let qStar : ι → ℝ := fun i ↦ ⨆ t, (D^[t] 0) i
  have htendsto : Tendsto (fun t ↦ D^[t] 0) atTop (nhds qStar) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_atTop_ciSup (fun a b hab ↦ hD.iterate_zero_monotone hab i) (hbdd i)
  have hqStar_pos : ∀ i, 0 < qStar i := by
    intro i
    have h1 : 0 < (D^[1] 0) i := by
      simpa using hD.pos 0 (fun _ ↦ le_rfl) i
    exact lt_of_lt_of_le h1 (le_ciSup (hbdd i) 1)
  have hfix : D qStar = qStar := by
    have hD_tendsto : Tendsto (fun t ↦ D (D^[t] 0)) atTop (nhds (D qStar)) :=
      (hD.continuousAt_of_pos hqStar_pos).tendsto.comp htendsto
    have hshift : Tendsto (fun t ↦ D (D^[t] 0)) atTop (nhds qStar) := by
      have h1 : Tendsto (fun t ↦ D^[t + 1] 0) atTop (nhds qStar) :=
        (tendsto_add_atTop_iff_nat 1).2 htendsto
      simpa only [Function.iterate_succ_apply'] using h1
    exact tendsto_nhds_unique hD_tendsto hshift
  have hmin : ∀ q', (∀ i, 0 ≤ q' i) → D q' ≤ q' → qStar ≤ q' := by
    intro q' hq' hsub' i
    exact ciSup_le (fun t ↦ hD.iterate_zero_le_of_subinvariant hq' hsub' t i)
  exact ⟨qStar, hqStar_pos, hfix, htendsto, hmin⟩

/-- If there exists a nonnegative subinvariant vector `D qBar ≤ qBar`, then `D` admits a
strictly positive fixed point `qStar` that is componentwise minimal among all nonnegative
subinvariant vectors. -/
theorem IsStandardInterference.exists_fixedPoint_le_of_subinvariant
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    (hfeas : ∃ qBar, (∀ i, 0 ≤ qBar i) ∧ D qBar ≤ qBar) :
    ∃ qStar, (∀ i, 0 < qStar i) ∧ D qStar = qStar ∧
      ∀ q', (∀ i, 0 ≤ q' i) → D q' ≤ q' → qStar ≤ q' := by
  obtain ⟨qStar, hpos, hfix, -, hmin⟩ := exists_fixedPoint_tendsto_zero hD hfeas
  exact ⟨qStar, hpos, hfix, hmin⟩

/-- Global iterative convergence: if there exists a nonnegative subinvariant vector `D qBar ≤ qBar`,
then from every nonnegative initial vector `q₀`, the iterates `D^[t] q₀` converge to the unique
strictly positive fixed point `qStar` of `D`. -/
theorem IsStandardInterference.iterate_tendsto {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    (hfeas : ∃ qBar, (∀ i, 0 ≤ qBar i) ∧ D qBar ≤ qBar)
    {q₀ : ι → ℝ} (hq₀ : ∀ i, 0 ≤ q₀ i) :
    ∃ qStar, (∀ i, 0 < qStar i) ∧ D qStar = qStar ∧
      Filter.Tendsto (fun t ↦ D^[t] q₀) Filter.atTop (nhds qStar) := by
  obtain ⟨qStar, hqStar_pos, hfix_star, htendsto_zero, -⟩ :=
    exists_fixedPoint_tendsto_zero hD hfeas
  have hqStar_nonneg : ∀ i, 0 ≤ qStar i := fun i ↦ (hqStar_pos i).le
  let c : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ q₀ i / qStar i))
  have hc_ge_one : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc_ge_one
  have hq₀_le : q₀ ≤ c • qStar := by
    intro i
    have hdiv : q₀ i / qStar i ≤ c :=
      le_trans (Finset.le_sup' (fun j ↦ q₀ j / qStar j) (Finset.mem_univ i)) (le_max_right _ _)
    simp only [Pi.smul_apply, smul_eq_mul]
    exact (div_le_iff₀ (hqStar_pos i)).1 hdiv
  let u₀ : ι → ℝ := c • qStar
  have hu₀_nonneg : ∀ i, 0 ≤ u₀ i := fun i ↦ mul_nonneg hc_pos.le (hqStar_nonneg i)
  have hqStar_le_u₀ : qStar ≤ u₀ := by
    intro i
    simp only [u₀, Pi.smul_apply, smul_eq_mul]
    calc
      qStar i = 1 * qStar i := (one_mul _).symm
      _ ≤ c * qStar i := mul_le_mul_of_nonneg_right hc_ge_one (hqStar_nonneg i)
  have hDu₀_le : D u₀ ≤ u₀ := by
    calc
      D (c • qStar) ≤ c • D qStar := hD.smul_le_of_one_le hqStar_nonneg hc_ge_one
      _ = c • qStar := by rw [hfix_star]
  have hu_anti : Antitone (fun t ↦ D^[t] u₀) := by
    refine antitone_nat_of_succ_le (fun t ↦ ?_)
    have hDu₀_nonneg : ∀ i, 0 ≤ (D u₀) i := fun i ↦ (hD.pos u₀ hu₀_nonneg i).le
    have h := iterate_mono_of_nonneg hD hDu₀_nonneg hDu₀_le t
    simpa only [Function.iterate_succ_apply] using h
  have hqStar_le_iter : ∀ t, qStar ≤ D^[t] u₀ := by
    intro t
    have h := iterate_mono_of_nonneg hD hqStar_nonneg hqStar_le_u₀ t
    rwa [Function.iterate_fixed hfix_star t] at h
  have hbdd_below : ∀ i, BddBelow (Set.range (fun t ↦ (D^[t] u₀) i)) := by
    intro i
    refine ⟨qStar i, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hqStar_le_iter t i
  let uStar : ι → ℝ := fun i ↦ ⨅ t, (D^[t] u₀) i
  have htendsto_u : Tendsto (fun t ↦ D^[t] u₀) atTop (nhds uStar) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_atTop_ciInf (fun a b hab ↦ hu_anti hab i) (hbdd_below i)
  have hqStar_le_uStar : qStar ≤ uStar := fun i ↦ le_ciInf (fun t ↦ hqStar_le_iter t i)
  have huStar_pos : ∀ i, 0 < uStar i :=
    fun i ↦ lt_of_lt_of_le (hqStar_pos i) (hqStar_le_uStar i)
  have huStar_fix : D uStar = uStar := by
    have hD_tendsto : Tendsto (fun t ↦ D (D^[t] u₀)) atTop (nhds (D uStar)) :=
      (hD.continuousAt_of_pos huStar_pos).tendsto.comp htendsto_u
    have hshift : Tendsto (fun t ↦ D (D^[t] u₀)) atTop (nhds uStar) := by
      have h1 : Tendsto (fun t ↦ D^[t + 1] u₀) atTop (nhds uStar) :=
        (tendsto_add_atTop_iff_nat 1).2 htendsto_u
      simpa only [Function.iterate_succ_apply'] using h1
    exact tendsto_nhds_unique hD_tendsto hshift
  have huStar_eq : uStar = qStar :=
    hD.fixedPoint_unique (fun i ↦ (huStar_pos i).le) hqStar_nonneg huStar_fix hfix_star
  rw [huStar_eq] at htendsto_u
  have htendsto_q₀ : Tendsto (fun t ↦ D^[t] q₀) atTop (nhds qStar) := by
    rw [tendsto_pi_nhds] at htendsto_zero htendsto_u ⊢
    intro i
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (htendsto_zero i) (htendsto_u i)
      (fun t ↦ iterate_mono_of_nonneg hD (fun _ ↦ le_rfl) hq₀ t i)
      (fun t ↦ iterate_mono_of_nonneg hD hq₀ hq₀_le t i)
  exact ⟨qStar, hqStar_pos, hfix_star, htendsto_q₀⟩

/-- For any antitone predicate `P` on the nonnegative orthant, there exists a nonnegative
subinvariant vector `D q ≤ q` satisfying `P q` if and only if the unique nonnegative fixed point
`qStar` satisfies `P qStar`. -/
theorem IsStandardInterference.feasible_iff_exists_fixedPoint
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {D : (ι → ℝ) → (ι → ℝ)} (hD : IsStandardInterference D)
    {P : (ι → ℝ) → Prop}
    (hP : ∀ q₁ q₂, (∀ i, 0 ≤ q₁ i) → q₁ ≤ q₂ → P q₂ → P q₁) :
    (∃ q, (∀ i, 0 ≤ q i) ∧ D q ≤ q ∧ P q) ↔
      ∃ qStar, (∀ i, 0 ≤ qStar i) ∧ D qStar = qStar ∧ P qStar := by
  constructor
  · rintro ⟨q, hq, hsub, hPq⟩
    obtain ⟨qStar, hqStar_pos, hfix, hmin⟩ :=
      hD.exists_fixedPoint_le_of_subinvariant ⟨q, hq, hsub⟩
    have hqStar_nonneg : ∀ i, 0 ≤ qStar i := fun i ↦ (hqStar_pos i).le
    exact ⟨qStar, hqStar_nonneg, hfix, hP qStar q hqStar_nonneg (hmin q hq hsub) hPq⟩
  · rintro ⟨qStar, hqStar, hfix, hPqStar⟩
    exact ⟨qStar, hqStar, hfix.le, hPqStar⟩

/-! ### Canonical Constructors and `Fin 2` Witnesses -/

/-- Affine interference function `(A * q + σ)_i = (∑ j, A i j * q j) + σ i` induced by a
nonnegative coupling matrix `A` and background noise vector `σ`. -/
@[expose] def affineInterference {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (σ : ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, A i j * q j) + σ i

/-- Definitional unfolding of `affineInterference`. -/
theorem affineInterference_def {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (σ : ι → ℝ) :
    affineInterference A σ = fun q i ↦ (∑ j, A i j * q j) + σ i :=
  rfl

/-- Componentwise evaluation of `affineInterference`. -/
@[simp, grind =]
theorem affineInterference_apply {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (σ : ι → ℝ) (q : ι → ℝ) (i : ι) :
    affineInterference A σ q i = (∑ j, A i j * q j) + σ i :=
  rfl

/-- An affine map `q ↦ A q + σ` with entrywise nonnegative matrix `A` and strictly positive noise
vector `σ` is a standard interference function. -/
theorem isStandardInterference_affineInterference {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : ι → ι → ℝ} {σ : ι → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hσ : ∀ i, 0 < σ i) :
    IsStandardInterference (affineInterference A σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq i
    have hsum : 0 ≤ ∑ j, A i j * q j :=
      Finset.sum_nonneg (fun j _ ↦ mul_nonneg (hA i j) (hq j))
    exact add_pos_of_nonneg_of_pos hsum (hσ i)
  · intro q₁ q₂ _ hle i
    have hsum : ∑ j, A i j * q₂ j ≤ ∑ j, A i j * q₁ j :=
      Finset.sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hA i j))
    simp only [affineInterference_apply]
    linarith
  · intro q c _ hc i
    simp only [affineInterference_apply, Pi.smul_apply, smul_eq_mul]
    have hsum_eq : ∑ j, A i j * (c * q j) = c * ∑ j, A i j * q j := by
      classical
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
        ring
    rw [hsum_eq, mul_add]
    have hσc : σ i < c * σ i := by
      calc
        σ i = 1 * σ i := (one_mul _).symm
        _ < c * σ i := mul_lt_mul_of_pos_right hc (hσ i)
    linarith

/-- Pointwise supremum `q ↦ i ↦ sup_{k ∈ s} D k q i` of a nonempty finite family of interference
functions `D : κ → (ι → ℝ) → (ι → ℝ)`. -/
@[expose] def supInterference {κ ι : Type*} (s : Finset κ) (hs : s.Nonempty)
    (D : κ → (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (i : ι) : ℝ :=
  s.sup' hs (fun k ↦ D k q i)

/-- Definitional unfolding of `supInterference`. -/
theorem supInterference_def {κ ι : Type*} (s : Finset κ) (hs : s.Nonempty)
    (D : κ → (ι → ℝ) → (ι → ℝ)) :
    supInterference s hs D = fun q i ↦ s.sup' hs (fun k ↦ D k q i) :=
  rfl

/-- Componentwise evaluation of `supInterference`. -/
@[simp, grind =]
theorem supInterference_apply {κ ι : Type*} (s : Finset κ) (hs : s.Nonempty)
    (D : κ → (ι → ℝ) → (ι → ℝ)) (q : ι → ℝ) (i : ι) :
    supInterference s hs D q i = s.sup' hs (fun k ↦ D k q i) :=
  rfl

/-- The pointwise supremum over a nonempty finite set `s` of standard interference functions is
again a standard interference function. -/
theorem isStandardInterference_supInterference {κ ι : Type*} [Fintype ι] [Nonempty ι]
    {s : Finset κ} (hs : s.Nonempty) {D : κ → (ι → ℝ) → (ι → ℝ)}
    (hD : ∀ k ∈ s, IsStandardInterference (D k)) :
    IsStandardInterference (supInterference s hs D) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq i
    obtain ⟨k₀, hk₀⟩ := hs
    exact lt_of_lt_of_le ((hD k₀ hk₀).pos q hq i)
      (Finset.le_sup' (fun k ↦ D k q i) hk₀)
  · intro q₁ q₂ hq₂ hle i
    refine Finset.sup'_le hs _ (fun k hk ↦ ?_)
    exact le_trans ((hD k hk).mono q₁ q₂ hq₂ hle i)
      (Finset.le_sup' (fun k' ↦ D k' q₁ i) hk)
  · intro q c hq hc i
    rw [supInterference_apply, Finset.sup'_lt_iff hs]
    intro k hk
    exact lt_of_lt_of_le ((hD k hk).scalable q c hq hc i)
      (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k' ↦ D k' q i) hk)
        (zero_lt_one.trans hc).le)

/-- Concrete `Fin 2` witness of a standard interference function
(`D q = [[0, 1/2], [1/2, 0]] q + 1`) with unique fixed point `(2, 2)` and global iterative
convergence from every nonnegative initial vector. -/
private theorem exists_standardInterference_witness_fin2 :
    ∃ (D : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (qStar : Fin 2 → ℝ),
      IsStandardInterference D ∧ (∀ i, 0 < qStar i) ∧ D qStar = qStar ∧
      ∀ q₀, (∀ i, 0 ≤ q₀ i) → Filter.Tendsto (fun t ↦ D^[t] q₀) Filter.atTop (nhds qStar) := by
  let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else (1 / 2 : ℝ)
  let σ : Fin 2 → ℝ := fun _ ↦ (1 : ℝ)
  let D := affineInterference A σ
  let qStar : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)
  have hD : IsStandardInterference D := by
    refine isStandardInterference_affineInterference ?_ (fun _ ↦ zero_lt_one)
    intro i j
    dsimp [A]
    split_ifs <;> norm_num
  have hqStar_pos : ∀ i, 0 < qStar i := fun _ ↦ by norm_num [qStar]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  have hfix : D qStar = qStar := by
    ext i
    simp only [D, affineInterference_apply, huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    fin_cases i <;> simp [A, σ, qStar] <;> norm_num
  refine ⟨D, qStar, hD, hqStar_pos, hfix, ?_⟩
  intro q₀ hq₀
  obtain ⟨q', hq'_pos, hfix', htendsto⟩ :=
    hD.iterate_tendsto ⟨qStar, fun i ↦ (hqStar_pos i).le, hfix.le⟩ hq₀
  have hq'_eq : q' = qStar :=
    hD.fixedPoint_unique (fun i ↦ (hq'_pos i).le) (fun i ↦ (hqStar_pos i).le) hfix' hfix
  rwa [hq'_eq] at htendsto

/-- Sharpness witness on `Fin 2`: dropping strict noise positivity `0 < σ` in `affineInterference`
allows multiple distinct nonnegative fixed points (`0` and `(1, 1)` for the swap matrix). -/
theorem exists_not_fixedPoint_unique_of_zero_noise_fin2 :
    ∃ (A : Fin 2 → Fin 2 → ℝ),
      (∀ i j, 0 ≤ A i j) ∧
      (∃ q₁ q₂ : Fin 2 → ℝ,
        (∀ i, 0 ≤ q₁ i) ∧ (∀ i, 0 ≤ q₂ i) ∧
        affineInterference A 0 q₁ = q₁ ∧
        affineInterference A 0 q₂ = q₂ ∧
        q₁ ≠ q₂) := by
  let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else (1 : ℝ)
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  refine ⟨A, ?_, 0, fun _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ zero_le_one, ?_, ?_, ?_⟩
  · intro i j
    dsimp [A]
    split_ifs <;> norm_num
  · ext i
    simp only [affineInterference_apply, huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    fin_cases i <;> simp [A]
  · ext i
    simp only [affineInterference_apply, huniv, Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1)]
    fin_cases i <;> simp [A]
  · intro h
    have h0 := congr_fun h 0
    norm_num at h0

end Optimization

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.Geometric.MinkowskiContent.BoxEquivalence

/-!
# Minkowski Content and Box Dimension of Power Sequences

This module develops the power-decay sequence $E_\alpha = \{k^{-\alpha} \mid k \ge 1\} \subseteq
\mathbb{R}$ (`PaperLib.MeasureTheory.powerSeqSet α`) for $\alpha > 0$ under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): basic boundedness and topological API, mean-value
gap bounds `PaperLib.MeasureTheory.powerSeqGap_bounds`, unique tail/core cutoff index
`PaperLib.MeasureTheory.powerSeqCutoff`, exact sausage decomposition
`PaperLib.MeasureTheory.cthickening_powerSeqSet_eq`, exact sausage volume formulas
`PaperLib.MeasureTheory.volume_cthickening_powerSeqSet` and
`PaperLib.MeasureTheory.volume_cthickening_powerSeqSet_cutoff`, unnormalized and normalized
Minkowski content limits `PaperLib.MeasureTheory.tendsto_volume_cthickening_powerSeqSet` and
`PaperLib.MeasureTheory.tendsto_normalized_volume_cthickening_powerSeqSet`, and the canonical
$1 / (\alpha + 1)$-dimensional Minkowski content, non-degeneracy, and box-counting dimension
evaluations.

## Main definitions

* `PaperLib.MeasureTheory.powerSeqSet`: the power-decay sequence
  $E_\alpha = \{k^{-\alpha} \mid k \ge 1\} \subseteq \mathbb{R}$.
* `PaperLib.MeasureTheory.powerSeqCutoff`: unique tail/core cutoff index $m(\varepsilon) \ge 1$
  for $0 < 2\varepsilon \le 1 - 2^{-\alpha}$.
* `PaperLib.MeasureTheory.powerSeqMinkowskiContent`: explicit normalized
  $1 / (\alpha + 1)$-dimensional Minkowski content of $E_\alpha$.

## Main results

* `PaperLib.MeasureTheory.powerSeqSet_subset_Ioc`, `PaperLib.MeasureTheory.isBounded_powerSeqSet`,
  `PaperLib.MeasureTheory.one_mem_powerSeqSet`, `PaperLib.MeasureTheory.nonempty_powerSeqSet`:
  boundedness and inclusion $E_\alpha \subseteq (0, 1]$.
* `PaperLib.MeasureTheory.powerSeqGap_bounds`,
  `PaperLib.MeasureTheory.exists_unique_powerSeqCutoff`,
  `PaperLib.MeasureTheory.powerSeqCutoff_spec`, `PaperLib.MeasureTheory.powerSeqCutoff_eq`:
  MVT gap estimates and unique tail/core cutoff characterization.
* `PaperLib.MeasureTheory.cthickening_powerSeqSet_eq`,
  `PaperLib.MeasureTheory.volume_cthickening_powerSeqSet`,
  `PaperLib.MeasureTheory.volume_cthickening_powerSeqSet_cutoff`: exact $\varepsilon$-sausage
  decomposition and Lebesgue measure.
* `PaperLib.MeasureTheory.powerSeqCutoff_ratio_tendsto`,
  `PaperLib.MeasureTheory.tendsto_volume_cthickening_powerSeqSet`,
  `PaperLib.MeasureTheory.tendsto_normalized_volume_cthickening_powerSeqSet`,
  `PaperLib.MeasureTheory.hasMinkowskiContent_powerSeqSet`,
  `PaperLib.MeasureTheory.isMinkowskiNonDegenerate_powerSeqSet`,
  `PaperLib.MeasureTheory.upperBoxDim_powerSeqSet`,
  `PaperLib.MeasureTheory.lowerBoxDim_powerSeqSet`: cutoff index asymptotics, exact
  Minkowski content, Minkowski non-degeneracy, and upper/lower box-counting dimensions equal to
  $1 / (\alpha + 1)$.

## References

* Michel L. Lapidus and Carl Pomerance, *The Riemann Zeta-Function and the One-Dimensional
  Weyl–Berry Conjecture for Fractal Drums*, Proc. London Math. Soc. (3) 66 (1993), 41–69.
  DOI: `10.1112/plms/s3-66.1.41`.
* Michel L. Lapidus and Machiel van Frankenhuijsen, *Fractal Geometry, Complex Dimensions and
  Zeta Functions*, Springer, 2006. DOI: `10.1007/978-0-387-35208-4`.
* Christina Q. He and Michel L. Lapidus, *Generalized Minkowski content, spectrum of fractal
  drums, fractal strings and the Riemann zeta-function*, Mem. Amer. Math. Soc. 127 (1997),
  no. 608. DOI: `10.1090/memo/0608`.
* Kenneth Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed.,
  Wiley, 2014. ISBN: `978-1-119-94239-9`.
* Siniša Miličić, *Box counting dimensions of generalised fractal nests*, arXiv:1802.00870
  (2018) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal Real Topology
open MeasureTheory Set

namespace PaperLib.MeasureTheory

/-! ### Power Sequence $E_\alpha = \{k^{-\alpha} \mid k \ge 1\}$ and Cutoff Index -/

section Definitions

/-- The power sequence $E_\alpha = \{k^{-\alpha} \mid k \in \mathbb{N},\ k \ge 1\}$
inside $\mathbb{R}$. -/
@[expose]
def powerSeqSet (α : ℝ) : Set ℝ :=
  {x | ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ) ^ (-α)}

/-- Definitional unfolding of `PaperLib.MeasureTheory.powerSeqSet`. -/
theorem powerSeqSet_def (α : ℝ) :
    powerSeqSet α = {x | ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ) ^ (-α)} :=
  rfl

/-- Membership characterization of `PaperLib.MeasureTheory.powerSeqSet`. -/
theorem mem_powerSeqSet_iff {α x : ℝ} :
    x ∈ powerSeqSet α ↔ ∃ k : ℕ, 1 ≤ k ∧ x = (k : ℝ) ^ (-α) :=
  Iff.rfl

/-- For $\alpha \ge 0$, `PaperLib.MeasureTheory.powerSeqSet α` is contained in `(0, 1]`. -/
theorem powerSeqSet_subset_Ioc {α : ℝ} (hα : 0 ≤ α) : powerSeqSet α ⊆ Set.Ioc 0 1 := by
  rintro x ⟨k, hk, rfl⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact ⟨Real.rpow_pos_of_pos (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos hk1 (neg_nonpos.mpr hα)⟩

/-- For $\alpha \ge 0$, `PaperLib.MeasureTheory.powerSeqSet α` is bounded. -/
theorem isBounded_powerSeqSet {α : ℝ} (hα : 0 ≤ α) : Bornology.IsBounded (powerSeqSet α) :=
  (Metric.isBounded_Ioc 0 1).subset (powerSeqSet_subset_Ioc hα)

/-- `1` belongs to `PaperLib.MeasureTheory.powerSeqSet α` (corresponding to $k = 1$). -/
@[simp]
theorem one_mem_powerSeqSet (α : ℝ) : (1 : ℝ) ∈ powerSeqSet α :=
  ⟨1, le_rfl, by simp⟩

/-- `PaperLib.MeasureTheory.powerSeqSet α` is nonempty. -/
@[simp]
theorem nonempty_powerSeqSet (α : ℝ) : (powerSeqSet α).Nonempty :=
  ⟨1, one_mem_powerSeqSet α⟩

private lemma tendsto_rpow_neg_natCast {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-α)) Filter.atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop

private lemma rpow_neg_antitone {α : ℝ} (hα : 0 ≤ α) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b : ℝ) ^ (-α) ≤ (a : ℝ) ^ (-α) :=
  Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr hab) (neg_nonpos.mpr hα)

private lemma rpow_sub_add_one_bounds {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    α * (x + 1) ^ (-(α + 1)) ≤ x ^ (-α) - (x + 1) ^ (-α) ∧
      x ^ (-α) - (x + 1) ^ (-α) ≤ α * x ^ (-(α + 1)) := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-α)) (Set.Icc x (x + 1)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t (-α) (Or.inl (hx.trans_le ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1),
      HasDerivAt (fun t : ℝ ↦ t ^ (-α)) ((-α) * t ^ (-α - 1)) t := fun t ht ↦
    Real.hasDerivAt_rpow_const (Or.inl (hx.trans ht.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-α))
    (fun t : ℝ ↦ (-α) * t ^ (-α - 1)) (lt_add_one x) hcont hderiv
  have hgap : x ^ (-α) - (x + 1) ^ (-α) = α * c ^ (-(α + 1)) := by
    have hx1 : (x + 1) - x = 1 := by ring
    rw [hx1, div_one] at hslope
    have hneg : -α - 1 = -(α + 1) := by ring
    rw [hneg] at hslope
    linarith
  rw [hgap]
  have hexp : -(α + 1) ≤ 0 := by linarith
  refine ⟨mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (hx.trans hc.1) hc.2.le hexp) hα.le,
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx hc.1.le hexp) hα.le⟩

/-- Mean-value theorem bounds on consecutive gaps of `PaperLib.MeasureTheory.powerSeqSet α`:
$\alpha (k + 1)^{-(\alpha + 1)} \le k^{-\alpha} - (k + 1)^{-\alpha} \le \alpha k^{-(\alpha + 1)}$
for $\alpha > 0$ and $k \ge 1$. -/
theorem powerSeqGap_bounds {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ k) :
    α * ((k + 1 : ℝ) ^ (-(α + 1))) ≤ (k : ℝ) ^ (-α) - (k + 1 : ℝ) ^ (-α) ∧
      (k : ℝ) ^ (-α) - (k + 1 : ℝ) ^ (-α) ≤ α * ((k : ℝ) ^ (-(α + 1))) :=
  rpow_sub_add_one_bounds hα (Nat.cast_pos.mpr hk)

private lemma strictAntiOn_rpow_sub_add_one {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fun x : ℝ ↦ x ^ (-α) - (x + 1) ^ (-α)) (Set.Ioi 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi (0 : ℝ))
    (f' := fun x : ℝ ↦ (-α) * x ^ (-α - 1) - (-α) * (x + 1) ^ (-α - 1)) ?_ ?_ ?_
  · exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (Set.mem_Ioi.mp hx).ne').sub
      ((continuousOn_id.add continuousOn_const).rpow_const
        fun x hx ↦ Or.inl (by dsimp; linarith [Set.mem_Ioi.mp hx]))
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hx1 : x + 1 ≠ 0 := by linarith
    have h1 := Real.hasDerivAt_rpow_const (x := x) (p := -α) (Or.inl hx0)
    have h2 := ((hasDerivAt_id x).add_const (1 : ℝ)).rpow_const (p := -α) (Or.inl hx1)
    convert (h1.sub h2).hasDerivWithinAt using 1
    · ext t
      simp
    · simp
  · intro x hx
    rw [interior_Ioi] at hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have hexp : -(α + 1) < 0 := by linarith
    have hpow : (x + 1) ^ (-α - 1) < x ^ (-α - 1) := by
      have hneg : -α - 1 = -(α + 1) := by ring
      rw [hneg]
      exact Real.rpow_lt_rpow_of_neg hx_pos (lt_add_one x) hexp
    nlinarith

private lemma rpow_sub_add_one_antitone {α : ℝ} (hα : 0 < α) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) :
    (b : ℝ) ^ (-α) - (b + 1 : ℝ) ^ (-α) ≤ (a : ℝ) ^ (-α) - (a + 1 : ℝ) ^ (-α) := by
  have ha_pos : (a : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (Nat.cast_pos.mpr ha)
  have hb_pos : (b : ℝ) ∈ Set.Ioi 0 := Set.mem_Ioi.mpr (Nat.cast_pos.mpr (ha.trans hab))
  exact (strictAntiOn_rpow_sub_add_one hα).antitoneOn ha_pos hb_pos (Nat.cast_le.mpr hab)

/-- Existence and uniqueness of the tail/core cutoff index $m \ge 1$ satisfying
$(m + 1)^{-\alpha} - (m + 2)^{-\alpha} < 2\varepsilon \le m^{-\alpha} - (m + 1)^{-\alpha}$
for $\alpha > 0$, $\varepsilon > 0$, and $2\varepsilon \le 1 - 2^{-\alpha}$. -/
theorem exists_unique_powerSeqCutoff {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α)) :
    ∃! m : ℕ, 1 ≤ m ∧
      (m + 1 : ℝ) ^ (-α) - (m + 2 : ℝ) ^ (-α) < 2 * ε ∧
      2 * ε ≤ (m : ℝ) ^ (-α) - (m + 1 : ℝ) ^ (-α) := by
  classical
  let g : ℕ → ℝ := fun k ↦ (k : ℝ) ^ (-α) - (k + 1 : ℝ) ^ (-α)
  -- Step 1: Gaps tend to 0, so some index k ≥ 1 has g k < 2 * ε.
  have htend : Filter.Tendsto (fun k : ℕ ↦ α * (k : ℝ) ^ (-(α + 1))) Filter.atTop (𝓝 0) := by
    have h0 : α * 0 = 0 := mul_zero α
    rw [← h0]
    exact tendsto_const_nhds.mul (tendsto_rpow_neg_natCast (by linarith : 0 < α + 1))
  have hex : ∃ k : ℕ, 1 ≤ k ∧ g k < 2 * ε := by
    have hlt := (htend.eventually (gt_mem_nhds (by positivity : 0 < 2 * ε))).and
      (Filter.eventually_ge_atTop 1)
    obtain ⟨N, hN_lt, hN1⟩ := hlt.exists
    exact ⟨N, hN1, lt_of_le_of_lt (powerSeqGap_bounds hα hN1).2 hN_lt⟩
  -- Step 2: Take the least such index n₀; then m = n₀ - 1 ≥ 1 satisfies the cutoff bounds.
  let n₀ := Nat.find hex
  have hn₀_spec : 1 ≤ n₀ ∧ g n₀ < 2 * ε := Nat.find_spec hex
  have hg1 : 2 * ε ≤ g 1 := by
    simpa [g, show (1 : ℝ) + 1 = 2 by norm_num] using hε_le
  have hn₀_ne_one : n₀ ≠ 1 := fun h ↦ by linarith [h ▸ hn₀_spec.2, hg1]
  have hm1 : 1 ≤ n₀ - 1 := by omega
  have hm_succ : (n₀ - 1 : ℕ) + 1 = n₀ := by omega
  have hm_lt : g ((n₀ - 1 : ℕ) + 1) < 2 * ε := hm_succ ▸ hn₀_spec.2
  have hm_le : 2 * ε ≤ g (n₀ - 1) := by
    by_contra! hlt
    have hmin : n₀ ≤ n₀ - 1 := Nat.find_min' hex ⟨hm1, hlt⟩
    omega
  refine ⟨n₀ - 1, ⟨hm1, ?_, hm_le⟩, ?_⟩
  · simpa [g, Nat.cast_add, Nat.cast_one, add_assoc,
      show (1 : ℝ) + 1 = 2 by norm_num] using hm_lt
  -- Step 3: Uniqueness follows from antitonicity of the consecutive gaps g.
  · rintro m ⟨hm_ge, hm_lt', hm_le'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap := rpow_sub_add_one_antitone hα (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ n₀ - 1)
      have hm_lt'' : g (m + 1) < 2 * ε := by
        simpa [g, Nat.cast_add, Nat.cast_one, add_assoc,
          show (1 : ℝ) + 1 = 2 by norm_num] using hm_lt'
      linarith
    · have hgap := rpow_sub_add_one_antitone hα hn₀_spec.1 (by omega : n₀ ≤ m)
      rw [← hm_succ] at hgap
      linarith

/-- For $\alpha > 0$ and $0 < 2\varepsilon \le 1 - 2^{-\alpha}$, the unique cutoff index $m \ge 1$
separating the $\varepsilon$-isolated tail $\{k^{-\alpha} \mid 1 \le k \le m\}$ from the overlapping
core $\{k^{-\alpha} \mid k \ge m + 1\}$ of `PaperLib.MeasureTheory.powerSeqSet α`. Returns `0`
outside that parameter range. -/
@[expose]
noncomputable def powerSeqCutoff (α ε : ℝ) : ℕ :=
  by
    classical
    exact if h : 0 < α ∧ 0 < ε ∧ 2 * ε ≤ 1 - (2 : ℝ) ^ (-α) then
      (exists_unique_powerSeqCutoff h.1 h.2.1 h.2.2).exists.choose
    else 0

/-- Specification of `PaperLib.MeasureTheory.powerSeqCutoff α ε` when $\alpha > 0$,
$\varepsilon > 0$, and $2\varepsilon \le 1 - 2^{-\alpha}$. -/
theorem powerSeqCutoff_spec {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α)) :
    1 ≤ powerSeqCutoff α ε ∧
      ((powerSeqCutoff α ε : ℝ) + 1) ^ (-α) - ((powerSeqCutoff α ε : ℝ) + 2) ^ (-α) < 2 * ε ∧
      2 * ε ≤ (powerSeqCutoff α ε : ℝ) ^ (-α) - ((powerSeqCutoff α ε : ℝ) + 1) ^ (-α) := by
  classical
  have h : 0 < α ∧ 0 < ε ∧ 2 * ε ≤ 1 - (2 : ℝ) ^ (-α) := ⟨hα, hε, hε_le⟩
  simpa [powerSeqCutoff, h] using (exists_unique_powerSeqCutoff hα hε hε_le).exists.choose_spec

/-- Uniqueness characterization of `PaperLib.MeasureTheory.powerSeqCutoff α ε`. -/
theorem powerSeqCutoff_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α)) {m : ℕ} (hm : 1 ≤ m)
    (h_lt : (m + 1 : ℝ) ^ (-α) - (m + 2 : ℝ) ^ (-α) < 2 * ε)
    (h_le : 2 * ε ≤ (m : ℝ) ^ (-α) - (m + 1 : ℝ) ^ (-α)) :
    powerSeqCutoff α ε = m := by
  have hspec := powerSeqCutoff_spec hα hε hε_le
  exact (exists_unique_powerSeqCutoff hα hε hε_le).unique hspec ⟨hm, h_lt, h_le⟩

end Definitions

/-! ### Exact Sausage Decomposition and Lebesgue Volume -/

section SausageVolume

private lemma isClosed_insert_zero_powerSeqSet {α : ℝ} (hα : 0 < α) :
    IsClosed (insert (0 : ℝ) (powerSeqSet α)) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro y hy
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_powerSeqSet_iff, not_or, not_exists,
    not_and] at hy
  obtain ⟨hy0, hy_seq⟩ := hy
  -- Step 1: Isolate the finite prefix 1 ≤ k ≤ K outside the ball of radius |y|/2 around 0.
  have hdist0 : 0 < |y| / 2 := half_pos (abs_pos.mpr hy0)
  obtain ⟨K, hK⟩ := ((tendsto_rpow_neg_natCast hα).eventually
    (Iio_mem_nhds hdist0)).exists_forall_of_atTop
  let finPts : Finset ℝ := (Finset.Icc 1 K).image (fun k : ℕ ↦ (k : ℝ) ^ (-α))
  have hy_not_fin : y ∉ (finPts : Set ℝ) := by
    simp only [finPts, Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc, not_exists,
      not_and]
    rintro k ⟨hk1, _⟩ hkeq
    exact hy_seq k hk1 hkeq.symm
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp finPts.finite_toSet.isClosed.isOpen_compl
    y hy_not_fin
  -- Step 2: Show the ball of radius min r (|y|/2) around y avoids 0 and every k^{-α}.
  refine ⟨min r (|y| / 2), lt_min hr hdist0, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hz
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, mem_powerSeqSet_iff, not_or, not_exists,
    not_and]
  refine ⟨fun hz0 ↦ ?_, fun k hk1 hzk ↦ ?_⟩
  · have hlt : |y| < |y| / 2 := by
      have hyz : |y| = |z - y| := by rw [hz0, zero_sub, abs_neg]
      conv_lhs => rw [hyz]
      exact hz.trans_le (min_le_right r (|y| / 2))
    linarith [hdist0]
  · by_cases hkK : k ≤ K
    · have hmem : z ∈ (finPts : Set ℝ) := by
        simp only [finPts, Finset.coe_image, Finset.coe_Icc, Set.mem_image, Set.mem_Icc]
        exact ⟨k, ⟨hk1, hkK⟩, hzk.symm⟩
      exact hr_ball (Metric.mem_ball.mpr (hz.trans_le (min_le_left r (|y| / 2)))) hmem
    · have hK_lt : K ≤ k := Nat.le_of_not_le hkK
      have hz_lt : z < |y| / 2 := hzk ▸ hK k hK_lt
      have hz_nonneg : 0 ≤ z := hzk ▸ Real.rpow_nonneg (Nat.cast_nonneg k) (-α)
      have hy_le : |y| ≤ |z - y| + |z| := by
        have htri := abs_sub_le (0 : ℝ) z y
        rw [zero_sub, abs_neg, zero_sub, abs_neg] at htri
        linarith
      rw [abs_of_nonneg hz_nonneg] at hy_le
      have h1 : |z - y| < |y| / 2 := hz.trans_le (min_le_right r (|y| / 2))
      linarith

private lemma zero_mem_closure_powerSeqSet {α : ℝ} (hα : 0 < α) :
    (0 : ℝ) ∈ closure (powerSeqSet α) := by
  refine mem_closure_of_tendsto (tendsto_rpow_neg_natCast hα) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  exact ⟨k, hk, rfl⟩

/-- Exact characterization of the closed $\varepsilon$-thickening of
`PaperLib.MeasureTheory.powerSeqSet α` as a union of the overlapping core interval
$[-\varepsilon, (m + 1)^{-\alpha} + \varepsilon]$ and the $m$ tail intervals
$[k^{-\alpha} - \varepsilon, k^{-\alpha} + \varepsilon]$ for $1 \le k \le m$. -/
theorem cthickening_powerSeqSet_eq {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m)
    (h_lt : (m + 1 : ℝ) ^ (-α) - (m + 2 : ℝ) ^ (-α) < 2 * ε) :
    Metric.cthickening ε (powerSeqSet α) =
      Set.Icc (-ε) ((m + 1 : ℝ) ^ (-α) + ε) ∪
        ⋃ k ∈ Finset.Icc 1 m, Set.Icc ((k : ℝ) ^ (-α) - ε) ((k : ℝ) ^ (-α) + ε) := by
  -- Step 1: Identify closure (powerSeqSet α) as insert 0 (powerSeqSet α).
  have hcl : closure (powerSeqSet α) = insert (0 : ℝ) (powerSeqSet α) := by
    refine Subset.antisymm ?_ ?_
    · exact closure_minimal (Set.subset_insert 0 _) (isClosed_insert_zero_powerSeqSet hα)
    · rw [Set.insert_subset_iff]
      exact ⟨zero_mem_closure_powerSeqSet hα, subset_closure⟩
  have hanti_gap : ∀ {j : ℕ}, m + 1 ≤ j →
      (j : ℝ) ^ (-α) - (j + 1 : ℝ) ^ (-α) ≤ (m + 1 : ℝ) ^ (-α) - (m + 2 : ℝ) ^ (-α) := by
    intro j hj
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] using
      rpow_sub_add_one_antitone hα (Nat.succ_pos m) hj
  refine Subset.antisymm ?_ ?_
  -- Step 2: Forward inclusion by splitting on 0, tail indices k ≤ m, and core indices k ≥ m + 1.
  · intro x hx
    rw [Metric.cthickening_eq_biUnion_closedBall _ hε.le, hcl, Set.mem_iUnion₂] at hx
    rcases hx with ⟨y, rfl | ⟨k, hk1, rfl⟩, hxy⟩
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hxy
      left
      refine ⟨hxy.1, hxy.2.trans (le_add_of_nonneg_left ?_)⟩
      exact Real.rpow_nonneg (by positivity) _
    · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hxy
      by_cases hkm : k ≤ m
      · right
        exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkm⟩, by linarith, by linarith⟩
      · have hmk : m + 1 ≤ k := by omega
        have hk_nonneg : 0 ≤ (k : ℝ) ^ (-α) := Real.rpow_nonneg (Nat.cast_nonneg k) _
        have hk_le_m1 : (k : ℝ) ^ (-α) ≤ (m + 1 : ℝ) ^ (-α) := by
          simpa [Nat.cast_add, Nat.cast_one] using
            rpow_neg_antitone hα.le (Nat.succ_pos m) hmk
        left
        exact ⟨by linarith, by linarith⟩
  -- Step 3: Reverse inclusion on the core interval [-ε, (m + 1)^{-α} + ε] and tail intervals.
  · rintro x (hx | hx)
    · have h0_cthick : Set.Icc (-ε) ε ⊆ Metric.cthickening ε (powerSeqSet α) := by
        intro z hz
        rw [Metric.cthickening_eq_biUnion_closedBall _ hε.le, hcl]
        refine Set.mem_iUnion₂.mpr ⟨0, Set.mem_insert _ _, ?_⟩
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
        exact hz
      by_cases hxε : x ≤ ε
      · exact h0_cthick ⟨hx.1, hxε⟩
      · have hεx : ε < x := not_le.mp hxε
        have hx_pos : 0 < x := hε.trans hεx
        have hm1_mem : ((m + 1 : ℕ) : ℝ) ^ (-α) ∈ powerSeqSet α :=
          ⟨m + 1, Nat.succ_pos m, rfl⟩
        by_cases hxm1 : (m + 1 : ℝ) ^ (-α) - ε ≤ x
        · refine Metric.closedBall_subset_cthickening hm1_mem ε ?_
          rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
          simp only [Nat.cast_add, Nat.cast_one]
          exact ⟨by linarith, by linarith [hx.2]⟩
        · have hex : ∃ k : ℕ, m + 1 ≤ k ∧ (k : ℝ) ^ (-α) ≤ x := by
            have hlt := ((tendsto_rpow_neg_natCast hα).eventually (Iio_mem_nhds hx_pos)).and
              (Filter.eventually_ge_atTop (m + 1))
            obtain ⟨N, hN_lt, hNm⟩ := hlt.exists
            exact ⟨N, hNm, hN_lt.le⟩
          classical
          let k₀ := Nat.find hex
          have hk₀_spec : m + 1 ≤ k₀ ∧ (k₀ : ℝ) ^ (-α) ≤ x := Nat.find_spec hex
          have hk₀_ne : k₀ ≠ m + 1 := by
            intro h
            have : (m + 1 : ℝ) ^ (-α) ≤ x := by
              simpa [h, Nat.cast_add, Nat.cast_one] using hk₀_spec.2
            linarith
          let j := k₀ - 1
          have hj_ge : m + 1 ≤ j := by omega
          have hj_succ : j + 1 = k₀ := by omega
          have hx_lt_j : x < (j : ℝ) ^ (-α) := by
            by_contra! hle_j
            have hmin : k₀ ≤ j := Nat.find_min' hex ⟨hj_ge, hle_j⟩
            omega
          have hgap_j : (j : ℝ) ^ (-α) - (j + 1 : ℝ) ^ (-α) < 2 * ε :=
            (hanti_gap hj_ge).trans_lt h_lt
          have hk₀_le_x : (j + 1 : ℝ) ^ (-α) ≤ x := by
            simpa [← hj_succ, Nat.cast_add, Nat.cast_one] using hk₀_spec.2
          by_cases hx_near_k₀ : x - (j + 1 : ℝ) ^ (-α) ≤ ε
          · refine Metric.closedBall_subset_cthickening (E := powerSeqSet α)
              ⟨k₀, by omega, rfl⟩ ε ?_
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            have heq : (k₀ : ℝ) ^ (-α) = (j + 1 : ℝ) ^ (-α) := by
              rw [← hj_succ, Nat.cast_add, Nat.cast_one]
            rw [heq]
            exact ⟨by linarith, by linarith⟩
          · refine Metric.closedBall_subset_cthickening (E := powerSeqSet α)
              ⟨j, by omega, rfl⟩ ε ?_
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            exact ⟨by linarith, by linarith⟩
    · rcases Set.mem_iUnion₂.mp hx with ⟨k, hk, hxk⟩
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      refine Metric.closedBall_subset_cthickening (E := powerSeqSet α) ⟨k, hk1, rfl⟩ ε ?_
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith [hxk.1], by linarith [hxk.2]⟩

/-- Exact Lebesgue volume of the closed $\varepsilon$-thickening of
`PaperLib.MeasureTheory.powerSeqSet α` in the regime where $m \ge 1$ is the tail/core cutoff
index. -/
theorem volume_cthickening_powerSeqSet {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m)
    (h_lt : (m + 1 : ℝ) ^ (-α) - (m + 2 : ℝ) ^ (-α) < 2 * ε)
    (h_le : 2 * ε ≤ (m : ℝ) ^ (-α) - (m + 1 : ℝ) ^ (-α)) :
    volume (Metric.cthickening ε (powerSeqSet α)) =
      ENNReal.ofReal (((m + 1 : ℝ) ^ (-α)) + 2 * ((m : ℝ) + 1) * ε) := by
  rw [cthickening_powerSeqSet_eq hα hε hm h_lt]
  let I₀ : Set ℝ := Set.Icc (-ε) ((m + 1 : ℝ) ^ (-α) + ε)
  let I : ℕ → Set ℝ := fun k ↦ Set.Icc ((k : ℝ) ^ (-α) - ε) ((k : ℝ) ^ (-α) + ε)
  -- Step 1: Tail intervals I k (1 ≤ k ≤ m) are pairwise a.e.-disjoint.
  have hpair : Set.Pairwise (Finset.Icc 1 m : Set ℕ) (Function.onFun (AEDisjoint volume) I) := by
    have hordered : ∀ {a b : ℕ}, 1 ≤ a → a < b → b ≤ m → AEDisjoint volume (I a) (I b) := by
      intro a b ha hab hbm
      have hgap_a : 2 * ε ≤ (a : ℝ) ^ (-α) - (a + 1 : ℝ) ^ (-α) :=
        h_le.trans (rpow_sub_add_one_antitone hα ha (by omega))
      have hb_le_a1 : (b : ℝ) ^ (-α) ≤ (a + 1 : ℝ) ^ (-α) := by
        simpa [Nat.cast_add, Nat.cast_one] using
          rpow_neg_antitone hα.le (Nat.succ_pos a) (by omega : a + 1 ≤ b)
      have hinter : I a ∩ I b ⊆ {(a : ℝ) ^ (-α) - ε} := by
        intro x ⟨hxa, hxb⟩
        have hx1 : (a : ℝ) ^ (-α) - ε ≤ x := hxa.1
        have hx2 : x ≤ (b : ℝ) ^ (-α) + ε := hxb.2
        have hx_le : x ≤ (a : ℝ) ^ (-α) - ε := by linarith
        exact Set.mem_singleton_iff.mpr (le_antisymm hx_le hx1)
      exact measure_mono_null hinter (measure_singleton _)
    intro a ha b hb hne
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hordered ha.1 hlt hb.2
    · exact (hordered hb.1 hgt ha.2).symm
  -- Step 2: The core interval I₀ is a.e.-disjoint from the union of tail intervals.
  have hdisj_I₀ : AEDisjoint volume I₀ (⋃ k ∈ Finset.Icc 1 m, I k) := by
    have hinter : I₀ ∩ (⋃ k ∈ Finset.Icc 1 m, I k) ⊆ {(m + 1 : ℝ) ^ (-α) + ε} := by
      intro x ⟨hx₀, hxk⟩
      rcases Set.mem_iUnion₂.mp hxk with ⟨k, hk, hxk'⟩
      have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
      have hm_le_k : (m : ℝ) ^ (-α) ≤ (k : ℝ) ^ (-α) :=
        rpow_neg_antitone hα.le (Finset.mem_Icc.mp hk).1 hkm
      have hx1 : (m + 1 : ℝ) ^ (-α) + ε ≤ x := by linarith [hxk'.1, h_le, hm_le_k]
      exact Set.mem_singleton_iff.mpr (le_antisymm hx₀.2 hx1)
    exact measure_mono_null hinter (measure_singleton _)
  -- Step 3: Sum the Lebesgue measures of I₀ and each I k.
  have hmeas_union : NullMeasurableSet (⋃ k ∈ Finset.Icc 1 m, I k) volume :=
    (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc).nullMeasurableSet
  rw [measure_union₀ hmeas_union hdisj_I₀,
    measure_biUnion_finset₀ hpair fun _ _ ↦ measurableSet_Icc.nullMeasurableSet]
  have hvol₀ : volume I₀ = ENNReal.ofReal ((m + 1 : ℝ) ^ (-α) + 2 * ε) := by
    dsimp [I₀]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hvol_k : ∀ k ∈ Finset.Icc 1 m, volume (I k) = ENNReal.ofReal (2 * ε) := by
    intro k _
    dsimp [I]
    rw [Real.volume_Icc]
    congr 1
    ring
  rw [hvol₀, Finset.sum_congr rfl hvol_k, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Specialization of `PaperLib.MeasureTheory.volume_cthickening_powerSeqSet` at the canonical
cutoff index `PaperLib.MeasureTheory.powerSeqCutoff α ε`. -/
theorem volume_cthickening_powerSeqSet_cutoff {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α)) :
    volume (Metric.cthickening ε (powerSeqSet α)) =
      ENNReal.ofReal (((powerSeqCutoff α ε + 1 : ℝ) ^ (-α)) +
        2 * ((powerSeqCutoff α ε : ℝ) + 1) * ε) := by
  obtain ⟨hm1, h_lt, h_le⟩ := powerSeqCutoff_spec hα hε hε_le
  exact volume_cthickening_powerSeqSet hα hε hm1 h_lt h_le

end SausageVolume

/-! ### Minkowski Content and Box-Counting Dimension -/

section MinkowskiContent

/-- Asymptotic equivalence of `PaperLib.MeasureTheory.powerSeqCutoff α ε + 1` and
$(\alpha / (2\varepsilon))^{1 / (\alpha + 1)}$ as $\varepsilon \to 0^+$ for $\alpha > 0$. -/
theorem powerSeqCutoff_ratio_tendsto {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun ε : ℝ ↦ ((powerSeqCutoff α ε : ℝ) + 1) / (α / (2 * ε)) ^ (1 / (α + 1)))
      (𝓝[>] 0) (𝓝 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have h2pow : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hbound_pos : 0 < (1 - (2 : ℝ) ^ (-α)) / 2 := by linarith
  -- Step 1: Set X(ε) := (α / (2ε))^{1 / (α + 1)}, which diverges to +∞ as ε → 0⁺.
  let X : ℝ → ℝ := fun ε ↦ (α / (2 * ε)) ^ (1 / (α + 1))
  have hX_atTop : Filter.Tendsto X (𝓝[>] 0) Filter.atTop := by
    have h2ε : Filter.Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have h2_cont : ContinuousAt (fun ε : ℝ ↦ 2 * ε) 0 := by fun_prop
        simpa using h2_cont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Set.mem_Ioi.mpr (by linarith [Set.mem_Ioi.mp hε])
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ α / (2 * ε)) (𝓝[>] 0) Filter.atTop := by
      simp_rw [div_eq_mul_inv]
      exact Filter.Tendsto.const_mul_atTop hα (tendsto_inv_nhdsGT_zero.comp h2ε)
    exact (tendsto_rpow_atTop (by positivity : 0 < 1 / (α + 1))).comp hdiv
  have hinvX : Filter.Tendsto (fun ε : ℝ ↦ 1 / X ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hX_atTop
  have hlo : Filter.Tendsto (fun ε : ℝ ↦ 1 - 1 / X ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinvX
  have hhi : Filter.Tendsto (fun ε : ℝ ↦ 1 + 1 / X ε) (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add hinvX
  -- Step 2: Squeeze (m + 1) / X between 1 - 1/X and 1 + 1/X via the MVT gap bounds.
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hbound_pos] with ε ⟨hε0, hε_hi⟩
    have hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α) := by linarith
    obtain ⟨_, h_lt, _⟩ := powerSeqCutoff_spec hα hε0 hε_le
    set m := powerSeqCutoff α ε
    have hm2_pos : 0 < (m : ℝ) + 2 := by positivity
    have hgap := (powerSeqGap_bounds hα (by omega : 1 ≤ m + 1)).1
    have hgap' : α * ((m : ℝ) + 2) ^ (-(α + 1)) < 2 * ε := by
      have hgap_cast : α * ((m : ℝ) + 2) ^ (-(α + 1)) ≤
          ((m : ℝ) + 1) ^ (-α) - ((m : ℝ) + 2) ^ (-α) := by
        simpa [Nat.cast_add, Nat.cast_one, add_assoc,
          show (1 : ℝ) + 1 = 2 by norm_num] using hgap
      exact hgap_cast.trans_lt h_lt
    have hinv_lt : α / (2 * ε) < ((m : ℝ) + 2) ^ (α + 1) := by
      have h1 : ((m : ℝ) + 2) ^ (-(α + 1)) < 2 * ε / α := (lt_div_iff₀' hα).mpr hgap'
      rw [Real.rpow_neg hm2_pos.le,
        inv_lt_comm₀ (Real.rpow_pos_of_pos hm2_pos _) (by positivity)] at h1
      have h2 : (2 * ε / α)⁻¹ = α / (2 * ε) := by field_simp [hα.ne', hε0.ne']
      rwa [h2] at h1
    have hX_lt : X ε < (m : ℝ) + 2 := by
      have h1 : (α / (2 * ε)) ^ (1 / (α + 1)) < (((m : ℝ) + 2) ^ (α + 1)) ^ (1 / (α + 1)) :=
        Real.rpow_lt_rpow (by positivity) hinv_lt (by positivity)
      rwa [← Real.rpow_mul hm2_pos.le, mul_one_div_cancel hα1.ne', Real.rpow_one] at h1
    have hX_pos : 0 < X ε := Real.rpow_pos_of_pos (by positivity) _
    rw [le_div_iff₀ hX_pos]
    linarith [show (1 - 1 / X ε) * X ε = X ε - 1 by field_simp [hX_pos.ne']]
  · filter_upwards [Ioo_mem_nhdsGT hbound_pos] with ε ⟨hε0, hε_hi⟩
    have hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α) := by linarith
    obtain ⟨hm1, _, h_le⟩ := powerSeqCutoff_spec hα hε0 hε_le
    set m := powerSeqCutoff α ε
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hgap := (powerSeqGap_bounds hα hm1).2
    have hgap' : 2 * ε ≤ α * (m : ℝ) ^ (-(α + 1)) := h_le.trans hgap
    have hpow_le : (m : ℝ) ^ (α + 1) ≤ α / (2 * ε) := by
      have h1 : 2 * ε / α ≤ (m : ℝ) ^ (-(α + 1)) := (div_le_iff₀' hα).mpr hgap'
      rw [Real.rpow_neg hm_pos.le, le_inv_comm₀ (by positivity)
        (Real.rpow_pos_of_pos hm_pos _)] at h1
      have h2 : (2 * ε / α)⁻¹ = α / (2 * ε) := by field_simp [hα.ne', hε0.ne']
      rwa [h2] at h1
    have hm_le_X : (m : ℝ) ≤ X ε := by
      have h1 : ((m : ℝ) ^ (α + 1)) ^ (1 / (α + 1)) ≤ (α / (2 * ε)) ^ (1 / (α + 1)) :=
        Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
      rwa [← Real.rpow_mul hm_pos.le, mul_one_div_cancel hα1.ne', Real.rpow_one] at h1
    have hX_pos : 0 < X ε := Real.rpow_pos_of_pos (by positivity) _
    rw [div_le_iff₀ hX_pos]
    linarith [show (1 + 1 / X ε) * X ε = X ε + 1 by field_simp [hX_pos.ne']]

/-- The unnormalized $1 / (\alpha + 1)$-dimensional Minkowski content of
`PaperLib.MeasureTheory.powerSeqSet α` equals $(2 / \alpha)^{\alpha / (\alpha + 1)} (\alpha + 1)$
for $\alpha > 0$. -/
theorem tendsto_volume_cthickening_powerSeqSet {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun ε : ℝ ↦ volume (Metric.cthickening ε (powerSeqSet α)) /
        ENNReal.ofReal (ε ^ (α / (α + 1))))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((2 / α) ^ (α / (α + 1)) * (α + 1)))) := by
  have hα1 : 0 < α + 1 := by linarith
  have h2pow : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hα)
  have hbound_pos : 0 < (1 - (2 : ℝ) ^ (-α)) / 2 := by linarith
  -- Step 1: Express the target limit in terms of u(ε) = (m + 1) / X(ε) → 1.
  let X : ℝ → ℝ := fun ε ↦ (α / (2 * ε)) ^ (1 / (α + 1))
  let u : ℝ → ℝ := fun ε ↦ ((powerSeqCutoff α ε : ℝ) + 1) / X ε
  have hu_tendsto : Filter.Tendsto u (𝓝[>] 0) (𝓝 1) := powerSeqCutoff_ratio_tendsto hα
  let f_lim : ℝ → ℝ := fun ε ↦
    (u ε) ^ (-α) * (2 / α) ^ (α / (α + 1)) + u ε * (α * (2 / α) ^ (α / (α + 1)))
  have hf_lim : Filter.Tendsto f_lim (𝓝[>] 0) (𝓝 ((2 / α) ^ (α / (α + 1)) * (α + 1))) := by
    have hu_pow : Filter.Tendsto (fun ε : ℝ ↦ (u ε) ^ (-α)) (𝓝[>] 0) (𝓝 1) := by
      have h1 : (1 : ℝ) ^ (-α) = 1 := Real.one_rpow (-α)
      rw [← h1]
      exact (Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)).tendsto.comp hu_tendsto
    have hlim_eq : 1 * (2 / α) ^ (α / (α + 1)) + 1 * (α * (2 / α) ^ (α / (α + 1))) =
        (2 / α) ^ (α / (α + 1)) * (α + 1) := by ring
    rw [← hlim_eq]
    exact (hu_pow.mul tendsto_const_nhds).add (hu_tendsto.mul tendsto_const_nhds)
  have hofReal : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (f_lim ε)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((2 / α) ^ (α / (α + 1)) * (α + 1)))) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hf_lim
  -- Step 2: Match volume / ε^{α/(α+1)} with ENNReal.ofReal (f_lim ε) for 2ε ≤ 1 - 2^{-α}.
  refine hofReal.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hbound_pos] with ε ⟨hε0, hε_hi⟩
  have hε_le : 2 * ε ≤ 1 - (2 : ℝ) ^ (-α) := by linarith
  set m := powerSeqCutoff α ε
  have hX_pos : 0 < X ε := Real.rpow_pos_of_pos (by positivity) _
  have hu_pos : 0 < u ε := div_pos (by positivity) hX_pos
  have hvol := volume_cthickening_powerSeqSet_cutoff hα hε0 hε_le
  rw [hvol, ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hε0 _)]
  congr 1
  have hm1_eq : (m : ℝ) + 1 = u ε * X ε := (div_mul_cancel₀ _ hX_pos.ne').symm
  have hX_rpow1 : (X ε) ^ (-α) = (2 / α) ^ (α / (α + 1)) * ε ^ (α / (α + 1)) := by
    dsimp [X]
    rw [← Real.rpow_mul (by positivity),
      show (1 / (α + 1)) * (-α) = -(α / (α + 1)) by ring,
      Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
      inv_div, show 2 * ε / α = (2 / α) * ε by ring, Real.mul_rpow (by positivity) hε0.le]
  have h_eps_div : ε / ε ^ (α / (α + 1)) = ε ^ (1 / (α + 1)) := by
    conv_lhs => lhs; rw [← Real.rpow_one ε]
    rw [← Real.rpow_sub hε0]
    congr 1
    field_simp [hα1.ne']
    ring
  have hconst : 2 * (α / 2) ^ (1 / (α + 1)) = α * (2 / α) ^ (α / (α + 1)) := by
    have hpow_sub : (2 / α) ^ (α / (α + 1)) =
        (2 / α) / (2 / α) ^ (1 / (α + 1)) := by
      have hexp : α / (α + 1) = 1 - 1 / (α + 1) := by
        field_simp [hα1.ne']
        ring
      rw [hexp, Real.rpow_sub (by positivity), Real.rpow_one]
    have hinv : ((2 / α) ^ (1 / (α + 1)))⁻¹ = (α / 2) ^ (1 / (α + 1)) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    rw [hpow_sub, div_eq_mul_inv (2 / α), hinv]
    field_simp [hα.ne']
  have hterm1 : ((m : ℝ) + 1) ^ (-α) / ε ^ (α / (α + 1)) =
      (u ε) ^ (-α) * (2 / α) ^ (α / (α + 1)) := by
    rw [hm1_eq, Real.mul_rpow hu_pos.le hX_pos.le, hX_rpow1]
    have hne : ε ^ (α / (α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
    field_simp [hne]
  have hterm2 : 2 * ((m : ℝ) + 1) * ε / ε ^ (α / (α + 1)) =
      u ε * (α * (2 / α) ^ (α / (α + 1))) := by
    rw [mul_div_assoc, h_eps_div, hm1_eq]
    dsimp [X]
    have hX_split : (α / (2 * ε)) ^ (1 / (α + 1)) =
        (α / 2) ^ (1 / (α + 1)) * (ε⁻¹) ^ (1 / (α + 1)) := by
      rw [show α / (2 * ε) = (α / 2) * ε⁻¹ by ring, Real.mul_rpow (by positivity) (by positivity)]
    rw [hX_split, Real.inv_rpow hε0.le]
    have hne : ε ^ (1 / (α + 1)) ≠ 0 := (Real.rpow_pos_of_pos hε0 _).ne'
    calc
      2 * (u ε * ((α / 2) ^ (1 / (α + 1)) * (ε ^ (1 / (α + 1)))⁻¹)) * ε ^ (1 / (α + 1))
        = u ε * (2 * (α / 2) ^ (1 / (α + 1))) *
            ((ε ^ (1 / (α + 1)))⁻¹ * ε ^ (1 / (α + 1))) := by ring
      _ = u ε * (α * (2 / α) ^ (α / (α + 1))) := by
        rw [inv_mul_cancel₀ hne, mul_one, hconst]
  dsimp [f_lim]
  rw [← hterm1, ← hterm2, ← add_div]

/-- The normalized $1 / (\alpha + 1)$-dimensional Minkowski content of
`PaperLib.MeasureTheory.powerSeqSet α` equals
$(2 / (\alpha \sqrt{\pi}))^{\alpha / (\alpha + 1)} (\alpha + 1)
\Gamma(\alpha / (2(\alpha + 1)) + 1)$ for $\alpha > 0$. -/
theorem tendsto_normalized_volume_cthickening_powerSeqSet {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun ε : ℝ ↦ volume (Metric.cthickening ε (powerSeqSet α)) /
        (ENNReal.ofReal (Real.pi ^ ((α / (α + 1)) / 2) /
            Real.Gamma ((α / (α + 1)) / 2 + 1)) *
          ENNReal.ofReal (ε ^ (α / (α + 1)))))
      (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((2 / (α * √Real.pi)) ^ (α / (α + 1)) * (α + 1) *
        Real.Gamma (α / (2 * (α + 1)) + 1)))) := by
  let c : ℝ := Real.pi ^ ((α / (α + 1)) / 2) / Real.Gamma ((α / (α + 1)) / 2 + 1)
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos Real.pi_pos _)
    (Real.Gamma_pos_of_pos (by positivity))
  have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have hc_ne_top : ENNReal.ofReal c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : Filter.Tendsto
      (fun ε : ℝ ↦ (volume (Metric.cthickening ε (powerSeqSet α)) /
        ENNReal.ofReal (ε ^ (α / (α + 1)))) / ENNReal.ofReal c)
      (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal ((2 / α) ^ (α / (α + 1)) * (α + 1)) / ENNReal.ofReal c)) :=
    ENNReal.Tendsto.div_const (tendsto_volume_cthickening_powerSeqSet hα) (Or.inr hc_ne0)
  have hfun_eq : (fun ε : ℝ ↦ (volume (Metric.cthickening ε (powerSeqSet α)) /
        ENNReal.ofReal (ε ^ (α / (α + 1)))) / ENNReal.ofReal c) =
      (fun ε : ℝ ↦ volume (Metric.cthickening ε (powerSeqSet α)) /
        (ENNReal.ofReal c * ENNReal.ofReal (ε ^ (α / (α + 1))))) := by
    ext ε
    simp only [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl hc_ne_top)]
    ring
  have hlim_eq : ENNReal.ofReal ((2 / α) ^ (α / (α + 1)) * (α + 1)) / ENNReal.ofReal c =
      ENNReal.ofReal ((2 / (α * √Real.pi)) ^ (α / (α + 1)) * (α + 1) *
        Real.Gamma (α / (2 * (α + 1)) + 1)) := by
    rw [← ENNReal.ofReal_div_of_pos hc]
    congr 1
    have hsqrt_pow : Real.pi ^ ((α / (α + 1)) / 2) = (√Real.pi) ^ (α / (α + 1)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul Real.pi_pos.le, mul_comm (1 / 2 : ℝ),
        mul_one_div]
    have hdiv_pow : (2 / α) ^ (α / (α + 1)) / (√Real.pi) ^ (α / (α + 1)) =
        (2 / (α * √Real.pi)) ^ (α / (α + 1)) := by
      rw [← Real.div_rpow (by positivity) (Real.sqrt_nonneg _), div_div]
    have hgamma_eq : (α / (α + 1)) / 2 + 1 = α / (2 * (α + 1)) + 1 := by
      field_simp
    have hcalc : ((2 / α) ^ (α / (α + 1)) * (α + 1)) /
        ((√Real.pi) ^ (α / (α + 1)) / Real.Gamma (α / (2 * (α + 1)) + 1)) =
        ((2 / α) ^ (α / (α + 1)) / (√Real.pi) ^ (α / (α + 1))) * (α + 1) *
          Real.Gamma (α / (2 * (α + 1)) + 1) := by
      rw [div_div_eq_mul_div]
      ring
    dsimp [c]
    rw [hsqrt_pow, hgamma_eq, hcalc, hdiv_pow]
  rw [hfun_eq, hlim_eq] at hdiv
  exact hdiv

/-- Exact normalized $1 / (\alpha + 1)$-dimensional Minkowski content of
`PaperLib.MeasureTheory.powerSeqSet α` for $\alpha > 0$. -/
@[expose]
noncomputable def powerSeqMinkowskiContent (α : ℝ) : ℝ :=
  (2 / (α * √Real.pi)) ^ (α / (α + 1)) * (α + 1) * Real.Gamma (α / (2 * (α + 1)) + 1)

/-- Definitional unfolding of `PaperLib.MeasureTheory.powerSeqMinkowskiContent`. -/
theorem powerSeqMinkowskiContent_def (α : ℝ) :
    powerSeqMinkowskiContent α =
      (2 / (α * √Real.pi)) ^ (α / (α + 1)) * (α + 1) * Real.Gamma (α / (2 * (α + 1)) + 1) :=
  rfl

/-- Positivity of `PaperLib.MeasureTheory.powerSeqMinkowskiContent α` for $\alpha > 0$. -/
theorem powerSeqMinkowskiContent_pos {α : ℝ} (hα : 0 < α) :
    0 < powerSeqMinkowskiContent α := by
  rw [powerSeqMinkowskiContent_def]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (by positivity))
    (Real.Gamma_pos_of_pos (by positivity))

/-- For $\alpha > 0$, the isometric image of `PaperLib.MeasureTheory.powerSeqSet α` in
`EuclideanSpace ℝ (Fin 1)` has exact $1 / (\alpha + 1)$-dimensional normalized Minkowski content
equal to `PaperLib.MeasureTheory.powerSeqMinkowskiContent α`. -/
theorem hasMinkowskiContent_powerSeqSet {α : ℝ} (hα : 0 < α) :
    HasMinkowskiContent (1 / (α + 1)) (euclideanSpaceFinOneIsometry '' powerSeqSet α)
      (ENNReal.ofReal (powerSeqMinkowskiContent α)) := by
  have hα1 : (α + 1 : ℝ) ≠ 0 := by linarith
  have hexp : ((1 : ℕ) : ℝ) - 1 / (α + 1) = α / (α + 1) := by
    rw [Nat.cast_one]
    field_simp [hα1]
    ring
  rw [hasMinkowskiContent_iff_tendsto, powerSeqMinkowskiContent_def]
  refine (tendsto_normalized_volume_cthickening_powerSeqSet hα).congr'
    (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only
  rw [minkowskiRatio_def, unitBallVolConst_def,
    volume_cthickening_euclideanSpaceFinOne_image, hexp]

/-- For $\alpha > 0$, the isometric image of `PaperLib.MeasureTheory.powerSeqSet α` in
`EuclideanSpace ℝ (Fin 1)` is Minkowski non-degenerate of dimension $1 / (\alpha + 1)$. -/
theorem isMinkowskiNonDegenerate_powerSeqSet {α : ℝ} (hα : 0 < α) :
    IsMinkowskiNonDegenerate (1 / (α + 1)) (euclideanSpaceFinOneIsometry '' powerSeqSet α) := by
  obtain ⟨hlo, hhi⟩ := (hasMinkowskiContent_iff _ _ _).mp (hasMinkowskiContent_powerSeqSet hα)
  rw [isMinkowskiNonDegenerate_iff, hlo, hhi]
  exact ⟨ENNReal.ofReal_pos.mpr (powerSeqMinkowskiContent_pos hα), ENNReal.ofReal_lt_top⟩

/-- For $\alpha > 0$, the upper box-counting dimension of `PaperLib.MeasureTheory.powerSeqSet α`
in $\mathbb{R}$ equals $1 / (\alpha + 1)$. -/
theorem upperBoxDim_powerSeqSet {α : ℝ} (hα : 0 < α) :
    Metric.upperBoxDim (powerSeqSet α) = ENNReal.ofReal (1 / (α + 1)) := by
  rw [← (euclideanSpaceFinOneIsometry.isometry.biLipschitzOnWith
    (s := powerSeqSet α)).upperBoxDim_image]
  exact (isMinkowskiNonDegenerate_powerSeqSet hα).upperBoxDim_eq

/-- For $\alpha > 0$, the lower box-counting dimension of `PaperLib.MeasureTheory.powerSeqSet α`
in $\mathbb{R}$ equals $1 / (\alpha + 1)$. -/
theorem lowerBoxDim_powerSeqSet {α : ℝ} (hα : 0 < α) :
    Metric.lowerBoxDim (powerSeqSet α) = ENNReal.ofReal (1 / (α + 1)) := by
  rw [← (euclideanSpaceFinOneIsometry.isometry.biLipschitzOnWith
    (s := powerSeqSet α)).lowerBoxDim_image]
  exact (isMinkowskiNonDegenerate_powerSeqSet hα).lowerBoxDim_eq

end MinkowskiContent

end PaperLib.MeasureTheory

module

public import PaperLib.Probability.ProbabilisticMetric.CanonicalDistributions

import Mathlib.Analysis.Real.Cardinality

/-!
# Sibley's Modified Lévy Metric on Distance Distribution Functions

This module constructs Sibley's modified Lévy distance $d_L$
(`ProbabilityTheory.DistanceDistributionFun.sibleyDist`) on $\Delta^+$
(`ProbabilityTheory.DistanceDistributionFun`), equips $\Delta^+$ with the induced
`MetricSpace` structure, characterizes convergence in $(\Delta^+, d_L)$ as pointwise convergence at
all interior continuity points of the limit (`tendsto_dist_iff_forall_continuousAt`), proves that
$p \mapsto V_p$ (`constInterior`) is an isometric embedding $[0, 1] \hookrightarrow \Delta^+$, and
computes exact distances between unit steps $\varepsilon_r$ to prove that $r \mapsto \varepsilon_r$
(`step`) is a closed topological embedding $[0, \infty] \hookrightarrow \Delta^+$.

## Main declarations

* `ProbabilityTheory.DistanceDistributionFun.sibleyDist`,
  `ProbabilityTheory.DistanceDistributionFun.instMetricSpace`,
  `ProbabilityTheory.DistanceDistributionFun.sibleyDist_le_of_forall`,
  `ProbabilityTheory.DistanceDistributionFun.apply_le_of_sibleyDist_lt`: Sibley's modified Lévy
  metric $d_L$ on $\Delta^+$.
* `ProbabilityTheory.DistanceDistributionFun.tendsto_dist_iff_forall_continuousAt`: convergence in
  $(\Delta^+, d_L)$ is equivalent to pointwise convergence at every interior continuity point of the
  limit.
* `ProbabilityTheory.DistanceDistributionFun.dist_constInterior`,
  `ProbabilityTheory.DistanceDistributionFun.isometry_constInterior`: isometric embedding
  $[0, 1] \hookrightarrow (\Delta^+, d_L)$ via $V_p$.
* `ProbabilityTheory.DistanceDistributionFun.dist_step_of_le`,
  `ProbabilityTheory.DistanceDistributionFun.dist_step_top`,
  `ProbabilityTheory.DistanceDistributionFun.continuous_step`,
  `ProbabilityTheory.DistanceDistributionFun.isClosedEmbedding_step`,
  `ProbabilityTheory.DistanceDistributionFun.isEmbedding_step`: exact distances between unit steps
  $\varepsilon_r$ and closed topological embedding $[0, \infty] \hookrightarrow (\Delta^+, d_L)$.

## References

* Hongliang Lai, Mengyu Luo, Jie Zhang, *When is the operation $τ_{T,L}$ a triangle function on
  $\Delta^+$?*, arXiv:2510.26439 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ENNReal NNReal unitInterval

namespace ProbabilityTheory

namespace DistanceDistributionFun

/-! ### 1. Sibley's Modified Lévy Metric `d_L` -/

private def sibleySet (f g : DistanceDistributionFun) : Set ℝ :=
  {h : ℝ | 0 < h ∧ h ≤ 1 ∧ ∀ x : ℝ≥0, (x : ℝ) < 1 / h →
    (f x : ℝ) ≤ (g ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h ∧
    (g x : ℝ) ≤ (f ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h}

/-- Sibley's modified Lévy distance `d_L(f, g)` between two distance distribution functions:
the infimum of `h ∈ (0, 1]` such that `f(x) ≤ g(x + h) + h` and `g(x) ≤ f(x + h) + h` hold for
all `x ∈ [0, 1 / h)`. -/
def sibleyDist (f g : DistanceDistributionFun) : ℝ :=
  sInf {h : ℝ | 0 < h ∧ h ≤ 1 ∧ ∀ x : ℝ≥0, (x : ℝ) < 1 / h →
    (f x : ℝ) ≤ (g ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h ∧
    (g x : ℝ) ≤ (f ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h}

theorem sibleyDist_def (f g : DistanceDistributionFun) :
    sibleyDist f g =
      sInf {h : ℝ | 0 < h ∧ h ≤ 1 ∧ ∀ x : ℝ≥0, (x : ℝ) < 1 / h →
        (f x : ℝ) ≤ (g ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h ∧
        (g x : ℝ) ≤ (f ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h} := by
  rfl

private lemma sibleyDist_eq_sInf_sibleySet (f g : DistanceDistributionFun) :
    sibleyDist f g = sInf (sibleySet f g) := rfl

private lemma bddBelow_sibleySet (f g : DistanceDistributionFun) : BddBelow (sibleySet f g) :=
  ⟨0, fun _ hh ↦ hh.1.le⟩

private lemma one_mem_sibleySet (f g : DistanceDistributionFun) : (1 : ℝ) ∈ sibleySet f g := by
  refine ⟨zero_lt_one, le_rfl, fun x _ ↦ ⟨?_, ?_⟩⟩
  · linarith [unitInterval.le_one (f x), unitInterval.nonneg (g ((x : ℝ≥0∞) + ENNReal.ofReal 1))]
  · linarith [unitInterval.le_one (g x), unitInterval.nonneg (f ((x : ℝ≥0∞) + ENNReal.ofReal 1))]

private lemma nonempty_sibleySet (f g : DistanceDistributionFun) : (sibleySet f g).Nonempty :=
  ⟨1, one_mem_sibleySet f g⟩

private lemma mem_sibleySet_comm {f g : DistanceDistributionFun} {h : ℝ} :
    h ∈ sibleySet f g ↔ h ∈ sibleySet g f := by
  simp only [sibleySet, Set.mem_ofPred_eq]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun _ _ ↦ And.comm

private lemma mem_sibleySet_of_le {f g : DistanceDistributionFun} {h₁ h₂ : ℝ}
    (h₁mem : h₁ ∈ sibleySet f g) (h₁₂ : h₁ ≤ h₂) (h₂1 : h₂ ≤ 1) :
    h₂ ∈ sibleySet f g := by
  refine ⟨lt_of_lt_of_le h₁mem.1 h₁₂, h₂1, fun x hx ↦ ?_⟩
  have hdiv : 1 / h₂ ≤ 1 / h₁ := one_div_le_one_div_of_le h₁mem.1 h₁₂
  have hbound := h₁mem.2.2 x (lt_of_lt_of_le hx hdiv)
  have hshift : (x : ℝ≥0∞) + ENNReal.ofReal h₁ ≤ (x : ℝ≥0∞) + ENNReal.ofReal h₂ :=
    add_le_add_right (ENNReal.ofReal_le_ofReal h₁₂) _
  have hgmono : (g ((x : ℝ≥0∞) + ENNReal.ofReal h₁) : ℝ) ≤
      (g ((x : ℝ≥0∞) + ENNReal.ofReal h₂) : ℝ) :=
    Subtype.coe_le_coe.mpr (g.monotone hshift)
  have hfmono : (f ((x : ℝ≥0∞) + ENNReal.ofReal h₁) : ℝ) ≤
      (f ((x : ℝ≥0∞) + ENNReal.ofReal h₂) : ℝ) :=
    Subtype.coe_le_coe.mpr (f.monotone hshift)
  exact ⟨by linarith [hbound.1], by linarith [hbound.2]⟩

private lemma mem_sibleySet_of_sibleyDist_lt {f g : DistanceDistributionFun} {h : ℝ}
    (hdist : sibleyDist f g < h) (hh1 : h ≤ 1) : h ∈ sibleySet f g := by
  rw [sibleyDist_eq_sInf_sibleySet] at hdist
  obtain ⟨h', hh'mem, hh'lt⟩ :=
    (csInf_lt_iff (bddBelow_sibleySet f g) (nonempty_sibleySet f g)).mp hdist
  exact mem_sibleySet_of_le hh'mem hh'lt.le hh1

private lemma one_div_add_add_le_one_div {h₁ h₂ : ℝ} (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (hsum : h₁ + h₂ ≤ 1) :
    1 / (h₁ + h₂) + h₁ ≤ 1 / h₂ := by
  have hpos : 0 < h₁ + h₂ := add_pos hh₁ hh₂
  rw [div_add' _ _ _ hpos.ne', div_le_div_iff₀ hpos hh₂]
  have hh₂1 : h₂ ≤ 1 := by linarith
  have hmul_le : h₂ * (h₁ + h₂) ≤ 1 := by nlinarith
  nlinarith

private lemma sibley_half_triangle {f g k : DistanceDistributionFun} {h₁ h₂ : ℝ}
    (h₁mem : h₁ ∈ sibleySet f g) (h₂mem : h₂ ∈ sibleySet g k) (hsum : h₁ + h₂ ≤ 1)
    {x : ℝ≥0} (hx : (x : ℝ) < 1 / (h₁ + h₂)) :
    (f x : ℝ) ≤ (k ((x : ℝ≥0∞) + ENNReal.ofReal (h₁ + h₂)) : ℝ) + (h₁ + h₂) := by
  have hh₁ : 0 < h₁ := h₁mem.1
  have hh₂ : 0 < h₂ := h₂mem.1
  have hx1 : (x : ℝ) < 1 / h₁ :=
    lt_of_lt_of_le hx (one_div_le_one_div_of_le hh₁ (by linarith))
  have hfg := (h₁mem.2.2 x hx1).1
  let h₁nn : ℝ≥0 := ⟨h₁, hh₁.le⟩
  let y : ℝ≥0 := x + h₁nn
  have hy_lt : (y : ℝ) < 1 / h₂ := by
    have hy_coe : (y : ℝ) = (x : ℝ) + h₁ := rfl
    rw [hy_coe]
    exact lt_of_lt_of_le (add_lt_add_left hx h₁) (one_div_add_add_le_one_div hh₁ hh₂ hsum)
  have hgk := (h₂mem.2.2 y hy_lt).1
  have hy_enn : (y : ℝ≥0∞) = (x : ℝ≥0∞) + ENNReal.ofReal h₁ := by
    rw [show y = x + h₁nn from rfl, ENNReal.coe_add, ENNReal.ofReal_eq_coe_nnreal hh₁.le]
    rfl
  have hy_shift : (y : ℝ≥0∞) + ENNReal.ofReal h₂ = (x : ℝ≥0∞) + ENNReal.ofReal (h₁ + h₂) := by
    rw [hy_enn, add_assoc, ← ENNReal.ofReal_add hh₁.le hh₂.le]
  rw [hy_shift, hy_enn] at hgk
  linarith

/-- `sibleyDist f g` is nonnegative. -/
theorem sibleyDist_nonneg (f g : DistanceDistributionFun) : 0 ≤ sibleyDist f g := by
  rw [sibleyDist_eq_sInf_sibleySet]
  exact Real.sInf_nonneg fun _ hh ↦ hh.1.le

/-- `sibleyDist f g` is at most `1`. -/
theorem sibleyDist_le_one (f g : DistanceDistributionFun) : sibleyDist f g ≤ 1 :=
  csInf_le (bddBelow_sibleySet f g) (one_mem_sibleySet f g)

/-- `sibleyDist f f = 0`. -/
theorem sibleyDist_self (f : DistanceDistributionFun) : sibleyDist f f = 0 := by
  refine le_antisymm ?_ (sibleyDist_nonneg f f)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let h : ℝ := min ε 1
  have hh0 : 0 < h := lt_min hε zero_lt_one
  have hh1 : h ≤ 1 := min_le_right _ _
  have hmem : h ∈ sibleySet f f := by
    refine ⟨hh0, hh1, fun x _ ↦ ?_⟩
    have hmono : (f x : ℝ) ≤ (f ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) :=
      Subtype.coe_le_coe.mpr (f.monotone le_self_add)
    exact ⟨by linarith, by linarith⟩
  exact (csInf_le (bddBelow_sibleySet f f) hmem).trans (min_le_left _ _)

/-- Symmetry of `sibleyDist`. -/
theorem sibleyDist_comm (f g : DistanceDistributionFun) : sibleyDist f g = sibleyDist g f := by
  rw [sibleyDist_eq_sInf_sibleySet, sibleyDist_eq_sInf_sibleySet]
  congr 1
  ext h
  exact mem_sibleySet_comm

/-- Triangle inequality for `sibleyDist`. -/
theorem sibleyDist_triangle (f g k : DistanceDistributionFun) :
    sibleyDist f k ≤ sibleyDist f g + sibleyDist g k := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  by_cases h1 : 1 ≤ sibleyDist f g + sibleyDist g k + ε
  · exact (sibleyDist_le_one f k).trans h1
  · have hlt1 : sibleyDist f g + sibleyDist g k + ε < 1 := lt_of_not_ge h1
    let h₁ : ℝ := sibleyDist f g + ε / 2
    let h₂ : ℝ := sibleyDist g k + ε / 2
    have hsum_eq : h₁ + h₂ = sibleyDist f g + sibleyDist g k + ε := by
      dsimp only [h₁, h₂]
      ring
    have hsum1 : h₁ + h₂ ≤ 1 := hsum_eq ▸ hlt1.le
    have hh₁1 : h₁ ≤ 1 := by
      have hh₂0 : 0 ≤ h₂ := add_nonneg (sibleyDist_nonneg g k) (by linarith)
      linarith
    have hh₂1 : h₂ ≤ 1 := by
      have hh₁0 : 0 ≤ h₁ := add_nonneg (sibleyDist_nonneg f g) (by linarith)
      linarith
    have h₁mem : h₁ ∈ sibleySet f g :=
      mem_sibleySet_of_sibleyDist_lt (by dsimp only [h₁]; linarith) hh₁1
    have h₂mem : h₂ ∈ sibleySet g k :=
      mem_sibleySet_of_sibleyDist_lt (by dsimp only [h₂]; linarith) hh₂1
    have hmem : h₁ + h₂ ∈ sibleySet f k := by
      refine ⟨add_pos h₁mem.1 h₂mem.1, hsum1, fun x hx ↦ ⟨?_, ?_⟩⟩
      · exact sibley_half_triangle h₁mem h₂mem hsum1 hx
      · have hsum_comm : h₂ + h₁ = h₁ + h₂ := add_comm h₂ h₁
        rw [← hsum_comm] at hx ⊢
        exact sibley_half_triangle (mem_sibleySet_comm.mp h₂mem)
          (mem_sibleySet_comm.mp h₁mem) (hsum_comm ▸ hsum1) hx
    rw [← hsum_eq]
    exact csInf_le (bddBelow_sibleySet f k) hmem

private lemma le_of_sibleyDist_eq_zero {f g : DistanceDistributionFun}
    (h0 : sibleyDist f g = 0) : f ≤ g := by
  intro x
  by_cases hx0 : x = 0
  · simp [hx0]
  · by_cases hxtop : x = ⊤
    · simp [hxtop]
    · have hx0' : 0 < x := pos_iff_ne_zero.mpr hx0
      have hxtop' : x < ⊤ := lt_top_iff_ne_top.mpr hxtop
      rw [f.apply_eq_iSup_lt hx0' hxtop']
      refine iSup₂_le fun t ht ↦ ?_
      have httop : t < ⊤ := ht.trans hxtop'
      lift t to ℝ≥0 using httop.ne
      lift x to ℝ≥0 using hxtop'.ne
      have htx : (t : ℝ) < (x : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp ht
      rw [← Subtype.coe_le_coe]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let h : ℝ := min (min ε 1) (min ((x : ℝ) - (t : ℝ)) (1 / ((t : ℝ) + 1)))
      have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hh0 : 0 < h :=
        lt_min (lt_min hε zero_lt_one) (lt_min (sub_pos.mpr htx) (one_div_pos.mpr ht1_pos))
      have hh1 : h ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
      have hhε : h ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
      have hh_gap : h ≤ (x : ℝ) - (t : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
      have hh_inv : h ≤ 1 / ((t : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have hmem : h ∈ sibleySet f g :=
        mem_sibleySet_of_sibleyDist_lt (h0.symm ▸ hh0) hh1
      have ht_lt : (t : ℝ) < 1 / h := by
        have h1 : (t : ℝ) + 1 ≤ 1 / h := by rwa [le_div_iff₀ hh0, ← le_div_iff₀' ht1_pos]
        linarith
      have hfg := (hmem.2.2 t ht_lt).1
      have hshift : (t : ℝ≥0∞) + ENNReal.ofReal h ≤ (x : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add t.coe_nonneg hh0.le,
          ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      have hgmono : (g ((t : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) ≤ (g x : ℝ) :=
        Subtype.coe_le_coe.mpr (g.monotone hshift)
      linarith

/-- Separability of `sibleyDist`: `sibleyDist f g = 0` implies `f = g`. -/
theorem eq_of_sibleyDist_eq_zero {f g : DistanceDistributionFun}
    (h0 : sibleyDist f g = 0) : f = g :=
  le_antisymm (le_of_sibleyDist_eq_zero h0)
    (le_of_sibleyDist_eq_zero (by rwa [sibleyDist_comm]))

/-- Metric space structure on `DistanceDistributionFun` given by Sibley's modified Lévy metric
`sibleyDist`. -/
instance instMetricSpace : MetricSpace DistanceDistributionFun where
  dist := sibleyDist
  dist_self := sibleyDist_self
  dist_comm := sibleyDist_comm
  dist_triangle := sibleyDist_triangle
  eq_of_dist_eq_zero := eq_of_sibleyDist_eq_zero

theorem dist_eq_sibleyDist (f g : DistanceDistributionFun) :
    dist f g = sibleyDist f g := by
  rfl

/-- Upper bound criterion for the Sibley distance `dist f g`. -/
theorem sibleyDist_le_of_forall {f g : DistanceDistributionFun} {h : ℝ}
    (hh0 : 0 < h) (hh1 : h ≤ 1)
    (H : ∀ x : ℝ≥0, (x : ℝ) < 1 / h →
      (f x : ℝ) ≤ (g ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h ∧
      (g x : ℝ) ≤ (f ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h) :
    dist f g ≤ h :=
  csInf_le (bddBelow_sibleySet f g) ⟨hh0, hh1, H⟩

/-- Pointwise shifted inequality implied by `dist f g < h ≤ 1`. -/
theorem apply_le_of_sibleyDist_lt {f g : DistanceDistributionFun} {h : ℝ}
    (hdist : dist f g < h) (hh1 : h ≤ 1) {x : ℝ≥0} (hx : (x : ℝ) < 1 / h) :
    (f x : ℝ) ≤ (g ((x : ℝ≥0∞) + ENNReal.ofReal h) : ℝ) + h :=
  ((mem_sibleySet_of_sibleyDist_lt hdist hh1).2.2 x hx).1

/-! ### 2. Convergence Characterization in `(Δ⁺, d_L)` -/

private lemma continuousAt_ofReal_of_comp {f : DistanceDistributionFun} {t : ℝ} (ht : 0 < t)
    (hcont : ContinuousAt (fun s : ℝ ↦ f (ENNReal.ofReal s)) t) :
    ContinuousAt f (ENNReal.ofReal t) := by
  have hcont' : ContinuousAt (fun s : ℝ ↦ f (ENNReal.ofReal s)) (ENNReal.ofReal t).toReal := by
    rwa [ENNReal.toReal_ofReal ht.le]
  refine (hcont'.comp (ENNReal.continuousAt_toReal ENNReal.ofReal_lt_top.ne)).congr ?_
  filter_upwards [Iio_mem_nhds ENNReal.ofReal_lt_top] with y hy
  dsimp only [Function.comp_apply]
  rw [ENNReal.ofReal_toReal hy.ne]

private lemma exists_continuousAt_in_Ioo (f : DistanceDistributionFun) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, ContinuousAt (fun s : ℝ ↦ f (ENNReal.ofReal s)) t := by
  let g : ℝ → I := fun s ↦ f (ENNReal.ofReal s)
  have hg_mono : Monotone g := fun s₁ s₂ hs ↦ f.monotone (ENNReal.ofReal_le_ofReal hs)
  have hcnt : {s : ℝ | ¬ ContinuousAt g s}.Countable := hg_mono.countable_not_continuousAt
  by_contra hnone
  push Not at hnone
  exact (Cardinal.Real.Ioo_countable_iff.mp (hcnt.mono fun t ht ↦ hnone t ht)).not_gt hab

/-- Convergence in `(Δ⁺, d_L)` is equivalent to pointwise convergence at every interior continuity
point of the limit. -/
theorem tendsto_dist_iff_forall_continuousAt {ι : Type*} {F : ι → DistanceDistributionFun}
    {l : Filter ι} {f : DistanceDistributionFun} :
    Tendsto F l (𝓝 f) ↔
      ∀ x : ℝ≥0∞, 0 < x → x < ⊤ → ContinuousAt f x → Tendsto (fun i ↦ F i x) l (𝓝 (f x)) := by
  constructor
  · intro hF x hx0 hxtop hcont
    lift x to ℝ≥0 using hxtop.ne
    have hx_pos : (0 : ℝ) < (x : ℝ) := ENNReal.coe_pos.mp hx0
    rw [tendsto_subtype_rng, Metric.tendsto_nhds]
    intro ε hε
    have hcont_r : ∀ᶠ y in 𝓝 (x : ℝ≥0∞), |(f y : ℝ) - (f (x : ℝ≥0∞) : ℝ)| < ε / 2 :=
      (Metric.continuousAt_iff'.mp (continuous_subtypeVal.continuousAt.comp hcont))
        (ε / 2) (half_pos hε)
    obtain ⟨d, hd_pos, hd_mem⟩ :=
      (ENNReal.hasBasis_nhds_of_ne_top ENNReal.coe_ne_top).mem_iff.mp hcont_r
    let d' : ℝ≥0 := (min d 1).toNNReal
    have hd'_pos : 0 < (d' : ℝ) := ENNReal.toNNReal_pos (lt_min hd_pos zero_lt_one).ne'
      ((min_le_right d 1).trans_lt ENNReal.one_lt_top).ne
    have hd'_le : (d' : ℝ≥0∞) ≤ d := by
      rw [ENNReal.coe_toNNReal ((min_le_right d 1).trans_lt ENNReal.one_lt_top).ne]
      exact min_le_left d 1
    let δ : ℝ := min (d' : ℝ) (min ((x : ℝ) / 2) (min (1 / (2 * ((x : ℝ) + 1))) (min 1 (ε / 2))))
    have hδ_pos : 0 < δ := by positivity
    have hδ1 : δ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
    have hδ_eps : δ ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
    have hδ_x : δ < (x : ℝ) :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hx_pos)
    have hδ_inv : (x : ℝ) < 1 / δ := by
      have h1 : δ ≤ 1 / (2 * ((x : ℝ) + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hinv : 2 * ((x : ℝ) + 1) ≤ 1 / δ := by
        rw [le_div_iff₀ hδ_pos]
        exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      linarith
    have hδ_d : ENNReal.ofReal δ ≤ d :=
      (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans
        ((ENNReal.ofReal_coe_nnreal).le.trans hd'_le)
    filter_upwards [Metric.tendsto_nhds.mp hF δ hδ_pos] with i hi
    have hup := apply_le_of_sibleyDist_lt hi hδ1 (x := x) hδ_inv
    have hplus_bd : |(f ((x : ℝ≥0∞) + ENNReal.ofReal δ) : ℝ) - (f (x : ℝ≥0∞) : ℝ)| < ε / 2 :=
      hd_mem ⟨tsub_le_self.trans le_self_add, add_le_add_right hδ_d _⟩
    let x_sub : ℝ≥0 := ⟨(x : ℝ) - δ, by linarith⟩
    have hxsub_lt : (x_sub : ℝ) < 1 / δ := by change (x : ℝ) - δ < 1 / δ; linarith
    have hxsub_add : (x_sub : ℝ≥0∞) + ENNReal.ofReal δ = (x : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add x_sub.coe_nonneg hδ_pos.le]
      change ENNReal.ofReal (((x : ℝ) - δ) + δ) = (x : ℝ≥0∞)
      simp [ENNReal.ofReal_coe_nnreal]
    have hfi' : dist f (F i) < δ := by rwa [dist_comm]
    have hdn : (f (x_sub : ℝ≥0∞) : ℝ) ≤ (F i (x : ℝ≥0∞) : ℝ) + δ := by
      have h := apply_le_of_sibleyDist_lt hfi' hδ1 (x := x_sub) hxsub_lt; rwa [hxsub_add] at h
    have hsub_bd : |(f (x_sub : ℝ≥0∞) : ℝ) - (f (x : ℝ≥0∞) : ℝ)| < ε / 2 :=
      hd_mem ⟨tsub_le_iff_right.mpr (hxsub_add.symm.le.trans (add_le_add_right hδ_d _)),
        (hxsub_add ▸ le_self_add).trans le_self_add⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [abs_lt.mp hsub_bd], by linarith [abs_lt.mp hplus_bd]⟩
  · intro hpt
    rw [Metric.tendsto_nhds]
    intro ε hε
    let h : ℝ := min (ε / 2) 1
    have hh0 : 0 < h := lt_min (half_pos hε) zero_lt_one
    have hh1 : h ≤ 1 := min_le_right _ _
    have hhε : h < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 / h) / (h / 2))
    have hM_mul : 1 / h < (M : ℝ) * (h / 2) := (div_lt_iff₀ (half_pos hh0)).mp hM
    choose t ht_mem ht_cont using fun k : ℕ ↦ exists_continuousAt_in_Ioo f
      (a := (k : ℝ) * (h / 2)) (b := ((k + 1 : ℕ) : ℝ) * (h / 2)) (by push_cast; linarith)
    have ht_pos : ∀ k, 0 < t k := fun k ↦
      lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg k) (half_pos hh0).le) (ht_mem k).1
    have hev : ∀ᶠ i in l, ∀ k ∈ Finset.range (M + 1),
        |(F i (ENNReal.ofReal (t k)) : ℝ) - (f (ENNReal.ofReal (t k)) : ℝ)| < h := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact Metric.tendsto_nhds.mp ((continuous_subtypeVal.tendsto _).comp
        (hpt _ (ENNReal.ofReal_pos.mpr (ht_pos k)) ENNReal.ofReal_lt_top
          (continuousAt_ofReal_of_comp (ht_pos k) (ht_cont k)))) h hh0
    filter_upwards [hev] with i hi
    refine lt_of_le_of_lt (sibleyDist_le_of_forall hh0 hh1 fun x hx ↦ ?_) hhε
    have hxM : (x : ℝ) < t M := hx.trans (hM_mul.trans (ht_mem M).1)
    let S : Finset ℕ := (Finset.range (M + 1)).filter (fun k ↦ (x : ℝ) ≤ t k)
    have hM_mem : M ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self M), hxM.le⟩
    let k : ℕ := S.min' ⟨M, hM_mem⟩
    have hk_mem : k ∈ S := Finset.min'_mem S ⟨M, hM_mem⟩
    have hk_range : k ∈ Finset.range (M + 1) := (Finset.mem_filter.mp hk_mem).1
    have hxk : (x : ℝ) ≤ t k := (Finset.mem_filter.mp hk_mem).2
    have hkx : t k < (x : ℝ) + h := by
      cases hk : k with
      | zero =>
        have h0 : t 0 < h / 2 := by simpa using (ht_mem 0).2
        linarith [x.coe_nonneg]
      | succ k' =>
        rw [hk] at hk_range
        have hk'_range : k' ∈ Finset.range (M + 1) :=
          Finset.mem_range.mpr ((Nat.lt_succ_self k').trans (Finset.mem_range.mp hk_range))
        have hk'_lt : t k' < (x : ℝ) := by
          by_contra hle
          have := Finset.min'_le S k' (Finset.mem_filter.mpr ⟨hk'_range, not_lt.mp hle⟩)
          change k ≤ k' at this; omega
        have hstep1 : (k' : ℝ) * (h / 2) < t k' := (ht_mem k').1
        have hstep2 : t (k' + 1) < (((k' + 1 : ℕ) + 1 : ℕ) : ℝ) * (h / 2) := (ht_mem (k' + 1)).2
        have hwidth : (((k' + 1 : ℕ) + 1 : ℕ) : ℝ) * (h / 2) = (k' : ℝ) * (h / 2) + h := by
          push_cast; ring
        linarith
    have hx_le_enn : (x : ℝ≥0∞) ≤ ENNReal.ofReal (t k) := by
      rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal hxk
    have henn_le_x : ENNReal.ofReal (t k) ≤ (x : ℝ≥0∞) + ENNReal.ofReal h := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add x.coe_nonneg hh0.le]
      exact ENNReal.ofReal_le_ofReal hkx.le
    have hki := abs_lt.mp (hi k hk_range)
    exact ⟨by linarith [Subtype.coe_le_coe.mpr ((F i).monotone hx_le_enn),
        Subtype.coe_le_coe.mpr (f.monotone henn_le_x)],
      by linarith [Subtype.coe_le_coe.mpr (f.monotone hx_le_enn),
        Subtype.coe_le_coe.mpr ((F i).monotone henn_le_x)]⟩

/-! ### 3. Isometric Embedding of `V_p` and Closed Embedding of `ε_r` -/

/-- The interior-constant map `p ↦ constInterior p` preserves metric distance. -/
theorem dist_constInterior (p q : I) :
    dist (constInterior p) (constInterior q) = dist p q := by
  have hd_eq : dist p q = |(p : ℝ) - (q : ℝ)| := by
    rw [Subtype.dist_eq, Real.dist_eq]
  refine le_antisymm ?_ ?_
  · by_cases hpq : p = q
    · simp [hpq]
    · have hd_pos : 0 < dist p q := dist_pos.mpr hpq
      have hd_le1 : dist p q ≤ 1 := by
        rw [hd_eq, abs_le]
        exact ⟨by linarith [p.property.1, q.property.2], by linarith [p.property.2, q.property.1]⟩
      refine sibleyDist_le_of_forall hd_pos hd_le1 fun x _ ↦ ?_
      have hshift_pos : 0 < (x : ℝ≥0∞) + ENNReal.ofReal (dist p q) :=
        lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hd_pos) le_add_self
      have hshift_top : (x : ℝ≥0∞) + ENNReal.ofReal (dist p q) < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩
      rw [constInterior_apply_of_pos_of_lt_top q hshift_pos hshift_top,
        constInterior_apply_of_pos_of_lt_top p hshift_pos hshift_top]
      by_cases hx0 : x = 0
      · subst hx0
        simp only [ENNReal.coe_zero, map_zero, Set.Icc.coe_zero]
        exact ⟨by linarith [q.property.1], by linarith [p.property.1]⟩
      · have hx_pos : (0 : ℝ≥0∞) < (x : ℝ≥0∞) := by exact_mod_cast pos_iff_ne_zero.mpr hx0
        rw [constInterior_apply_of_pos_of_lt_top p hx_pos ENNReal.coe_lt_top,
          constInterior_apply_of_pos_of_lt_top q hx_pos ENNReal.coe_lt_top]
        have habs : |(p : ℝ) - (q : ℝ)| = dist p q := hd_eq.symm
        exact ⟨by linarith [le_abs_self ((p : ℝ) - (q : ℝ))],
          by linarith [neg_le_abs ((p : ℝ) - (q : ℝ))]⟩
  · rw [dist_eq_sibleyDist, sibleyDist_eq_sInf_sibleySet]
    refine le_csInf (nonempty_sibleySet _ _) fun h hh ↦ ?_
    let x : ℝ≥0 := ⟨(1 : ℝ) / 2, by norm_num⟩
    have hx_lt : (x : ℝ) < 1 / h := by
      have h1 : (1 : ℝ) ≤ 1 / h := (one_le_div hh.1).mpr hh.2.1
      have hx_val : (x : ℝ) = 1 / 2 := rfl
      linarith
    have hx_pos : (0 : ℝ≥0∞) < (x : ℝ≥0∞) := by
      have hx_nn : (0 : ℝ≥0) < x := by
        change (0 : ℝ) < (1 : ℝ) / 2
        norm_num
      exact ENNReal.coe_pos.mpr hx_nn
    have hshift_pos : 0 < (x : ℝ≥0∞) + ENNReal.ofReal h :=
      lt_of_lt_of_le hx_pos le_self_add
    have hshift_top : (x : ℝ≥0∞) + ENNReal.ofReal h < ⊤ :=
      ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩
    have hbound := hh.2.2 x hx_lt
    rw [constInterior_apply_of_pos_of_lt_top p hx_pos ENNReal.coe_lt_top,
      constInterior_apply_of_pos_of_lt_top q hx_pos ENNReal.coe_lt_top,
      constInterior_apply_of_pos_of_lt_top q hshift_pos hshift_top,
      constInterior_apply_of_pos_of_lt_top p hshift_pos hshift_top] at hbound
    rw [hd_eq, abs_le]
    exact ⟨by linarith [hbound.2], by linarith [hbound.1]⟩

/-- The interior-constant embedding `constInterior : I → DistanceDistributionFun` is an isometry. -/
theorem isometry_constInterior : Isometry constInterior :=
  Isometry.of_dist_eq dist_constInterior

private lemma exists_lt_of_step_sibley_lt {a : ℝ≥0} {g : DistanceDistributionFun} {d h : ℝ}
    (hh_dist : dist (step (a : ℝ≥0∞)) g < h) (hd1 : d ≤ 1) (hh_lt_d : h < d)
    (ha_lt : a = 0 ∨ h < 1 / (a : ℝ))
    {b : ℝ≥0∞} (hb : ∀ x : ℝ≥0, (x : ℝ) < 1 / h → (x : ℝ≥0∞) + ENNReal.ofReal h < b →
      g ((x : ℝ≥0∞) + ENNReal.ofReal h) = 0)
    (hab : (a : ℝ≥0∞) + ENNReal.ofReal h < b) : False := by
  have hh0 : 0 < h := (sibleyDist_nonneg _ _).trans_lt hh_dist
  have hh1 : h ≤ 1 := hh_lt_d.le.trans hd1
  have ha_inv : (a : ℝ) < 1 / h := by
    rcases ha_lt with rfl | hinv
    · simpa using one_div_pos.mpr hh0
    · have ha_pos : 0 < (a : ℝ) := by
        by_contra hle
        have h0 : (a : ℝ) = 0 := le_antisymm (not_lt.mp hle) a.coe_nonneg
        rw [h0, div_zero] at hinv; linarith
      exact (lt_div_iff₀ hh0).mpr (by rw [mul_comm]; exact (lt_div_iff₀ ha_pos).mp hinv)
  let upper : ℝ := if b = ⊤ then 1 / h else min (1 / h) (b.toReal - h)
  have hupper_gt : (a : ℝ) < upper := by
    by_cases hbtop : b = ⊤
    · dsimp only [upper]; rw [ite_eq_left hbtop]; exact ha_inv
    · have hsum : (a : ℝ≥0∞) + ENNReal.ofReal h = ENNReal.ofReal ((a : ℝ) + h) := by
        rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_add a.coe_nonneg hh0.le]
      have hb_pos : 0 < b.toReal := ENNReal.toReal_pos (ne_of_gt (lt_of_le_of_lt bot_le hab)) hbtop
      rw [← ENNReal.ofReal_toReal hbtop, hsum, ENNReal.ofReal_lt_ofReal_iff hb_pos] at hab
      dsimp only [upper]; rw [ite_eq_right hbtop, lt_min_iff]; exact ⟨ha_inv, by linarith⟩
  obtain ⟨x_r, hax, hx_upper⟩ := exists_between hupper_gt
  let x : ℝ≥0 := ⟨x_r, a.coe_nonneg.trans hax.le⟩
  have hx_lt_inv : (x : ℝ) < 1 / h := by
    by_cases hbtop : b = ⊤
    · dsimp only [upper] at hx_upper; rw [ite_eq_left hbtop] at hx_upper; exact hx_upper
    · dsimp only [upper] at hx_upper; rw [ite_eq_right hbtop, lt_min_iff] at hx_upper
      exact hx_upper.1
  have hx_shift_lt : (x : ℝ≥0∞) + ENNReal.ofReal h < b := by
    by_cases hbtop : b = ⊤
    · subst hbtop; exact ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩
    · dsimp only [upper] at hx_upper; rw [ite_eq_right hbtop, lt_min_iff] at hx_upper
      have hb_pos : 0 < b.toReal := by linarith [a.coe_nonneg.trans hax.le, hx_upper.2]
      rw [← ENNReal.ofReal_toReal hbtop, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add x.coe_nonneg hh0.le, ENNReal.ofReal_lt_ofReal_iff hb_pos]
      change x_r + h < b.toReal; linarith [hx_upper.2]
  have hle := apply_le_of_sibleyDist_lt hh_dist hh1 hx_lt_inv
  rw [step_apply_of_lt (ENNReal.coe_lt_coe.mpr (NNReal.coe_lt_coe.mp hax)),
    hb x hx_lt_inv hx_shift_lt, Set.Icc.coe_one, Set.Icc.coe_zero] at hle
  linarith

/-- Exact Sibley distance between two finite unit step distributions `ε_a` and `ε_b` with
`a ≤ b`. -/
theorem dist_step_of_le {a b : ℝ≥0} (hab : a ≤ b) :
    dist (step (a : ℝ≥0∞)) (step (b : ℝ≥0∞)) =
      if a = 0 then min (b : ℝ) 1 else min ((b : ℝ) - (a : ℝ)) (min (1 / (a : ℝ)) 1) := by
  by_cases heq : a = b
  · subst heq; by_cases ha0 : a = 0 <;> simp [ha0]
  have hlt : a < b := lt_of_le_of_ne hab heq
  let d : ℝ := if a = 0 then min (b : ℝ) 1 else min ((b : ℝ) - (a : ℝ)) (min (1 / (a : ℝ)) 1)
  have hd_pos : 0 < d := by
    by_cases ha0 : a = 0
    · have hb_pos : 0 < (b : ℝ) := by simpa [ha0] using NNReal.coe_lt_coe.mpr hlt
      simpa [d, ha0] using lt_min hb_pos zero_lt_one
    · have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
      simpa [d, ha0] using lt_min (sub_pos.mpr (NNReal.coe_lt_coe.mpr hlt))
        (lt_min (one_div_pos.mpr ha_pos) zero_lt_one)
  have hd1 : d ≤ 1 := by
    by_cases ha0 : a = 0
    · dsimp only [d]; rw [ite_eq_left ha0]; exact min_le_right _ _
    · dsimp only [d]; rw [ite_eq_right ha0]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine le_antisymm ?_ ?_
  · refine sibleyDist_le_of_forall hd_pos hd1 fun x hx ↦ ⟨?_, ?_⟩
    · by_cases hax : (a : ℝ≥0∞) < (x : ℝ≥0∞)
      · rw [step_apply_of_lt hax]
        by_cases hd_eq1 : d = 1
        · change (1 : ℝ) ≤ _
          linarith [unitInterval.nonneg (step (b : ℝ≥0∞) ((x : ℝ≥0∞) + ENNReal.ofReal d))]
        · have hd_lt1 : d < 1 := lt_of_le_of_ne hd1 hd_eq1
          have hax_r : (a : ℝ) < (x : ℝ) := NNReal.coe_lt_coe.mp (ENNReal.coe_lt_coe.mp hax)
          have hbx_r : (b : ℝ) < (x : ℝ) + d := by
            by_cases ha0 : a = 0
            · have hb_lt1 : (b : ℝ) < 1 := by
                by_contra hle
                have hd1' : d = 1 := by
                  dsimp only [d]; rw [ite_eq_left ha0, min_eq_right (not_lt.mp hle)]
                exact hd_lt1.ne hd1'
              have hd_eq : d = (b : ℝ) := by
                dsimp only [d]; rw [ite_eq_left ha0, min_eq_left hb_lt1.le]
              have ha_r : (a : ℝ) = 0 := by simp [ha0]
              linarith
            · have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
              have hlt' : (a : ℝ) < 1 / d := hax_r.trans hx
              have hd_inv : d < 1 / (a : ℝ) :=
                (lt_div_iff₀ ha_pos).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hd_pos).mp hlt')
              have hd_eq : d = (b : ℝ) - (a : ℝ) := by
                have hlt_min : min ((b : ℝ) - (a : ℝ)) (min (1 / (a : ℝ)) 1) < 1 := by
                  simpa [d, ha0] using hd_lt1
                have hd_eq_if : d = min ((b : ℝ) - (a : ℝ)) (min (1 / (a : ℝ)) 1) := by
                  simp [d, ha0]
                rw [hd_eq_if] at hd_inv ⊢
                exact min_eq_left (not_lt.mp fun hgt ↦
                  (lt_min hd_inv hlt_min).ne (min_eq_right hgt.le))
              linarith
          have hbx : (b : ℝ≥0∞) < (x : ℝ≥0∞) + ENNReal.ofReal d := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_add x.coe_nonneg hd_pos.le,
              ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos x.coe_nonneg hd_pos)]
            exact hbx_r
          rw [step_apply_of_lt hbx]; change (1 : ℝ) ≤ (1 : ℝ) + d; linarith
      · rw [step_apply_of_le (not_lt.mp hax) ENNReal.coe_lt_top, Set.Icc.coe_zero]
        linarith [unitInterval.nonneg (step (b : ℝ≥0∞) ((x : ℝ≥0∞) + ENNReal.ofReal d))]
    · have hmono : (step (b : ℝ≥0∞) x : ℝ) ≤
          (step (a : ℝ≥0∞) ((x : ℝ≥0∞) + ENNReal.ofReal d) : ℝ) :=
        Subtype.coe_le_coe.mpr ((step_antitone (ENNReal.coe_le_coe.mpr hab) x).trans
          ((step (a : ℝ≥0∞)).monotone le_self_add))
      linarith
  · by_contra hlt_dist
    push Not at hlt_dist
    obtain ⟨h, hh_dist, hh_lt_d⟩ := exists_between hlt_dist
    have hh0 : 0 < h := (sibleyDist_nonneg _ _).trans_lt hh_dist
    have ha_lt : a = 0 ∨ h < 1 / (a : ℝ) := by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · rw [ite_eq_right ha0] at hh_lt_d
        exact Or.inr (hh_lt_d.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hba : (a : ℝ≥0∞) + ENNReal.ofReal h < (b : ℝ≥0∞) := by
      have hh_sub : h < (b : ℝ) - (a : ℝ) := by
        by_cases ha0 : a = 0
        · have : (a : ℝ) = 0 := by simp [ha0]
          rw [ite_eq_left ha0] at hh_lt_d
          linarith [hh_lt_d.trans_le (min_le_left (b : ℝ) 1)]
        · rw [ite_eq_right ha0] at hh_lt_d; exact hh_lt_d.trans_le (min_le_left _ _)
      have hb_pos : 0 < (b : ℝ) := by linarith [a.coe_nonneg]
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_add a.coe_nonneg hh0.le, ENNReal.ofReal_lt_ofReal_iff hb_pos]
      linarith
    exact exists_lt_of_step_sibley_lt hh_dist hd1 hh_lt_d ha_lt
      (fun x _ hx_lt ↦ step_apply_of_le hx_lt.le
        (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩)) hba

/-- Exact Sibley distance between a finite unit step `ε_a` and `ε_⊤`. -/
theorem dist_step_top (a : ℝ≥0) :
    dist (step (a : ℝ≥0∞)) (step ⊤) = if a = 0 then 1 else min (1 / (a : ℝ)) 1 := by
  let d : ℝ := if a = 0 then 1 else min (1 / (a : ℝ)) 1
  have hd_pos : 0 < d := by
    by_cases ha0 : a = 0
    · simp [d, ha0]
    · have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha0)
      simpa [d, ha0] using lt_min (one_div_pos.mpr ha_pos) zero_lt_one
  have hd1 : d ≤ 1 := by
    by_cases ha0 : a = 0
    · dsimp only [d]; rw [ite_eq_left ha0]
    · dsimp only [d]; rw [ite_eq_right ha0]; exact min_le_right _ _
  refine le_antisymm ?_ ?_
  · refine sibleyDist_le_of_forall hd_pos hd1 fun x hx ↦ ⟨?_, ?_⟩
    · by_cases ha0 : a = 0
      · have hd_eq : d = 1 := by simp [d, ha0]
        linarith [unitInterval.le_one (step (a : ℝ≥0∞) x),
          unitInterval.nonneg (step ⊤ ((x : ℝ≥0∞) + ENNReal.ofReal d))]
      · by_cases hd_eq1 : d = 1
        · linarith [unitInterval.le_one (step (a : ℝ≥0∞) x),
            unitInterval.nonneg (step ⊤ ((x : ℝ≥0∞) + ENNReal.ofReal d))]
        · have hd_lt1 : d < 1 := lt_of_le_of_ne hd1 hd_eq1
          by_cases hx_gt : (a : ℝ≥0∞) < (x : ℝ≥0∞)
          · have hx_a : (a : ℝ) < (x : ℝ) := NNReal.coe_lt_coe.mp (ENNReal.coe_lt_coe.mp hx_gt)
            have hd_eq : d = 1 / (a : ℝ) := by
              have h1 : d = min (1 / (a : ℝ)) 1 := by simp [d, ha0]
              rw [h1] at hd_lt1 ⊢
              exact min_eq_left (not_lt.mp fun hgt ↦ hd_lt1.ne (min_eq_right hgt.le))
            have h1d : 1 / d = (a : ℝ) := by rw [hd_eq, one_div_one_div]
            exact False.elim (not_lt_of_ge h1d.le (hx_a.trans hx))
          · rw [step_apply_of_le (not_lt.mp hx_gt) ENNReal.coe_lt_top, Set.Icc.coe_zero]
            linarith [unitInterval.nonneg (step ⊤ ((x : ℝ≥0∞) + ENNReal.ofReal d))]
    · rw [step_top_apply ENNReal.coe_lt_top, Set.Icc.coe_zero]
      linarith [unitInterval.nonneg (step (a : ℝ≥0∞) ((x : ℝ≥0∞) + ENNReal.ofReal d))]
  · by_contra hlt_dist
    push Not at hlt_dist
    obtain ⟨h, hh_dist, hh_lt_d⟩ := exists_between hlt_dist
    have ha_lt : a = 0 ∨ h < 1 / (a : ℝ) := by
      by_cases ha0 : a = 0
      · exact Or.inl ha0
      · rw [ite_eq_right ha0] at hh_lt_d; exact Or.inr (hh_lt_d.trans_le (min_le_left _ _))
    exact exists_lt_of_step_sibley_lt hh_dist hd1 hh_lt_d ha_lt
      (fun x _ _ ↦ step_top_apply
        (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩))
      (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩)

/-- The unit-step embedding `r ↦ step r` is continuous from `ℝ≥0∞` to `(Δ⁺, d_L)`. -/
@[continuity, fun_prop]
theorem continuous_step : Continuous step := by
  rw [continuous_iff_continuousAt]
  intro r
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  by_cases hr : r = ⊤
  · subst hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    filter_upwards [Ioi_mem_nhds (ENNReal.coe_lt_top : ((N + 1 : ℝ≥0) : ℝ≥0∞) < ⊤)] with y hy
    by_cases hytop : y = ⊤
    · simp [hytop, hε]
    · lift y to ℝ≥0 using hytop
      have hy_gt : (N : ℝ) + 1 < (y : ℝ) := by
        have hcoe' : ((N + 1 : ℝ≥0) : ℝ) < (y : ℝ) :=
          NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hy)
        simpa [NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one] using hcoe'
      have hy0 : y ≠ 0 := by intro h0; rw [h0, NNReal.coe_zero] at hy_gt; linarith
      rw [dist_step_top y, ite_eq_right hy0]
      exact (min_le_left _ _).trans_lt ((one_div_lt_one_div_of_lt hN1 hy_gt).trans hN)
  · lift r to ℝ≥0 using hr
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    have hδ_eps : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    filter_upwards [ENNReal.Icc_mem_nhds ENNReal.coe_ne_top (ENNReal.ofReal_pos.mpr hδ_pos).ne']
      with y hy
    have hy_top : y ≠ ⊤ :=
      (hy.2.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.coe_lt_top, ENNReal.ofReal_lt_top⟩)).ne
    lift y to ℝ≥0 using hy_top
    have hdist_le : dist (step (y : ℝ≥0∞)) (step (r : ℝ≥0∞)) ≤ |(y : ℝ) - (r : ℝ)| := by
      rcases le_total y r with hyr | hry
      · rw [dist_step_of_le hyr,
          abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr hyr)), neg_sub]
        by_cases hy0 : y = 0 <;> simp [hy0]
      · rw [dist_comm, dist_step_of_le hry,
          abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hry))]
        by_cases hr0 : r = 0 <;> simp [hr0]
    have hy_abs : |(y : ℝ) - (r : ℝ)| ≤ δ := by
      rw [abs_le]
      have h1 : (r : ℝ) ≤ (y : ℝ) + δ := by
        have hy1 := tsub_le_iff_right.mp hy.1
        rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add y.coe_nonneg hδ_pos.le,
          ENNReal.ofReal_le_ofReal_iff (add_pos_of_nonneg_of_pos y.coe_nonneg hδ_pos).le] at hy1
      have h2 : (y : ℝ) ≤ (r : ℝ) + δ := by
        have hy2 := hy.2
        rwa [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add r.coe_nonneg hδ_pos.le,
          ENNReal.ofReal_le_ofReal_iff (add_pos_of_nonneg_of_pos r.coe_nonneg hδ_pos).le] at hy2
      exact ⟨by linarith, by linarith⟩
    exact hdist_le.trans_lt (hy_abs.trans_lt hδ_eps)

/-- The unit-step map `step : ℝ≥0∞ → DistanceDistributionFun` is a closed topological
embedding. -/
theorem isClosedEmbedding_step : Topology.IsClosedEmbedding step :=
  continuous_step.isClosedEmbedding step_injective

/-- The unit-step map `step : ℝ≥0∞ → DistanceDistributionFun` is a topological embedding into
`(Δ⁺, d_L)`. -/
theorem isEmbedding_step : Topology.IsEmbedding step :=
  isClosedEmbedding_step.isEmbedding

end DistanceDistributionFun

end ProbabilityTheory

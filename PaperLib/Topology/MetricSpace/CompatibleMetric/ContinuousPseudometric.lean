module

public import PaperLib.Topology.MetricSpace.CompatibleMetric.Defs
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Topology.MetricSpace.Kuratowski

/-!
# Finite-Distance Components, Continuous Pseudometrics, and Metric Extension

This module develops three interrelated parts of `PaperLib.TopologicalSpace.CompatibleMetric`:

1. **Bounded/complete loci, truncation, and finite-distance equivalence classes**:
   `CompatibleMetric.boundedSet`, `CompatibleMetric.completeSet`, `CompatibleMetric.minConst`
   (preserving completeness), and `CompatibleMetric.FiniteDistClass X` (quotient of
   `CompatibleMetric X` by `edist d e < ⊤`), proving every class is clopen, path-connected, and
   meets `completeSet X` when `X` is completely metrizable.
2. **Continuous pseudometrics `PaperLib.TopologicalSpace.ContinuousPseudometric X`**:
   the complete extended metric space `(ContinuousPseudometric X, supEDist)`, subspace restriction,
   isometric inclusion `CompatibleMetric.toContinuousPseudometric`, and density of
   `CompatibleMetric X` in `ContinuousPseudometric X` for every metrizable space `X`.
3. **Hausdorff–Bing–Toruńczyk and Bacon metric extension**:
   extending compatible metrics (`CompatibleMetric.exists_restrict_eq_of_isClosed`) and complete
   compatible metrics (`CompatibleMetric.exists_isComplete_restrict_eq_of_isClosed`) from closed
   subsets of metrizable / completely metrizable spaces.

## Main declarations

- `PaperLib.TopologicalSpace.CompatibleMetric.boundedSet`,
  `PaperLib.TopologicalSpace.CompatibleMetric.completeSet`,
  `PaperLib.TopologicalSpace.CompatibleMetric.minConst`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isBounded_univ_minConst`,
  `PaperLib.TopologicalSpace.CompatibleMetric.IsComplete.minConst`.
- `PaperLib.TopologicalSpace.CompatibleMetric.finiteDistSetoid`,
  `PaperLib.TopologicalSpace.CompatibleMetric.FiniteDistClass`,
  `PaperLib.TopologicalSpace.CompatibleMetric.FiniteDistClass.isClopen`,
  `PaperLib.TopologicalSpace.CompatibleMetric.FiniteDistClass.isPathConnected`,
  `PaperLib.TopologicalSpace.CompatibleMetric.FiniteDistClass.exists_isComplete`.
- `PaperLib.TopologicalSpace.ContinuousPseudometric`,
  `PaperLib.TopologicalSpace.ContinuousPseudometric.supEDist`,
  `PaperLib.TopologicalSpace.ContinuousPseudometric.instEMetricSpace`,
  `PaperLib.TopologicalSpace.ContinuousPseudometric.instCompleteSpace`,
  `PaperLib.TopologicalSpace.ContinuousPseudometric.restrict`,
  `PaperLib.TopologicalSpace.CompatibleMetric.toContinuousPseudometric`,
  `PaperLib.TopologicalSpace.CompatibleMetric.isometry_toContinuousPseudometric`,
  `PaperLib.TopologicalSpace.CompatibleMetric.denseRange_toContinuousPseudometric`.
- `PaperLib.TopologicalSpace.CompatibleMetric.exists_restrict_eq_of_isClosed`,
  `PaperLib.TopologicalSpace.CompatibleMetric.exists_isComplete_restrict_eq_of_isClosed`.

## References

* Yoshito Ishiki, *An isometric extensor of metrics*, arXiv:2407.03030 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open BoundedContinuousFunction Filter Function Set TopologicalSpace Topology
open scoped ENNReal unitInterval

universe u

namespace PaperLib.TopologicalSpace

private lemma exists_real_pos_ofReal_lt {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < r := by
  by_cases htop : r = ⊤
  · exact ⟨1, one_pos, by simp [htop]⟩
  · have h0 : 0 < r.toReal := ENNReal.toReal_pos hr.ne' htop
    refine ⟨r.toReal / 2, half_pos h0, ?_⟩
    have hlt := (ENNReal.ofReal_lt_ofReal_iff h0).mpr (half_lt_self h0)
    rwa [ENNReal.ofReal_toReal htop] at hlt

namespace CompatibleMetric

section MetricHelpers

private lemma isComplete_iff_seq {X : Type*} [TopologicalSpace X] (d : CompatibleMetric X) :
    d.IsComplete ↔
      ∀ u : ℕ → X, (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, d (u m) (u n) < ε) →
        ∃ z : X, Tendsto u atTop (𝓝 z) := by
  let _ : MetricSpace X := d.toMetricSpace
  rw [isComplete_iff]
  exact ⟨fun h u hu ↦ cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr hu),
    fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ h u (Metric.cauchySeq_iff.mp hu)⟩

private lemma continuous_pt {X : Type*} [TopologicalSpace X] (d : CompatibleMetric X) (x : X) :
    Continuous (fun y : X ↦ d x y) := by
  let _ : MetricSpace X := d.toMetricSpace
  exact continuous_dist.comp (continuous_const.prodMk continuous_id)

private lemma tendsto_compatibleMetric_iff {X : Type*} [TopologicalSpace X] (d : CompatibleMetric X)
    {u : ℕ → X} {z : X} :
    Tendsto u atTop (𝓝 z) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) z < ε := by
  let _ : MetricSpace X := d.toMetricSpace
  exact Metric.tendsto_atTop

private lemma eventually_lt_of_tendsto_zero {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, ∀ n ≥ N, f n < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hf ε hε
  exact ⟨N, fun n hn ↦ (abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)).2⟩

private def mkOfDominates {X : Type*} [TopologicalSpace X] (d₀ : CompatibleMetric X)
    (dist : X → X → ℝ) (hself : ∀ x, dist x x = 0)
    (heq : ∀ ⦃x y : X⦄, dist x y = 0 → x = y) (hcomm : ∀ x y, dist x y = dist y x)
    (htri : ∀ x y z, dist x z ≤ dist x y + dist y z)
    (hle : ∀ x y, d₀ x y ≤ dist x y) (hcont : ∀ x, Continuous (fun y ↦ dist x y)) :
    CompatibleMetric X where
  dist := dist; dist_self := hself; eq_of_dist_eq_zero := heq
  dist_comm := hcomm; dist_triangle := htri
  isOpen_iff s := by
    refine ⟨fun hs x hx ↦ ?_, fun hopen ↦ ?_⟩
    · obtain ⟨ε, hε, hball⟩ := (d₀.isOpen_iff s).mp hs x hx
      exact ⟨ε, hε, fun y hy ↦ hball y ((hle x y).trans_lt hy)⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := hopen x hx
      exact ⟨{y : X | dist x y < δ}, hball, isOpen_Iio.preimage (hcont x), by simp [hself x, hδ]⟩

end MetricHelpers

section SubsetsAndTruncation

variable {X : Type*} [t : TopologicalSpace X]

variable (X) in
/-- The subset of bounded compatible metrics on `X`. -/
@[expose]
def boundedSet : Set (CompatibleMetric X) := {d | d.IsBounded Set.univ}

variable (X) in
/-- Definitional unfolding of `CompatibleMetric.boundedSet`. -/
lemma boundedSet_def : boundedSet X = {d : CompatibleMetric X | d.IsBounded Set.univ} := rfl

/-- Membership characterization for `CompatibleMetric.boundedSet`. -/
@[simp, grind =]
lemma mem_boundedSet_iff {d : CompatibleMetric X} : d ∈ boundedSet X ↔ d.IsBounded Set.univ :=
  Iff.rfl

variable (X) in
/-- The subset of complete compatible metrics on `X`. -/
@[expose]
def completeSet : Set (CompatibleMetric X) := {d | d.IsComplete}

variable (X) in
/-- Definitional unfolding of `CompatibleMetric.completeSet`. -/
lemma completeSet_def : completeSet X = {d : CompatibleMetric X | d.IsComplete} := rfl

/-- Membership characterization for `CompatibleMetric.completeSet`. -/
@[simp, grind =]
lemma mem_completeSet_iff {d : CompatibleMetric X} : d ∈ completeSet X ↔ d.IsComplete := Iff.rfl

/-- Truncation `x, y ↦ min (d x y) c` (`0 < c`) of a compatible metric `d`. -/
@[expose]
def minConst (d : CompatibleMetric X) {c : ℝ} (hc : 0 < c) : CompatibleMetric X where
  dist x y := min (d x y) c
  dist_self x := by simp [hc.le]
  eq_of_dist_eq_zero x y h := by
    rw [min_eq_iff] at h
    rcases h with ⟨hd0, -⟩ | ⟨hc0, -⟩
    · exact d.eq_of_dist_eq_zero hd0
    · exact (hc.ne' hc0).elim
  dist_comm x y := by rw [d.dist_comm x y]
  dist_triangle x y z := by
    by_cases hxy : c ≤ d x y
    · have hm : min (d x y) c = c := min_eq_right hxy
      exact (min_le_right (d x z) c).trans (by linarith [le_min (d.dist_nonneg y z) hc.le])
    · by_cases hyz : c ≤ d y z
      · have hm : min (d y z) c = c := min_eq_right hyz
        exact (min_le_right (d x z) c).trans (by linarith [le_min (d.dist_nonneg x y) hc.le])
      · rw [min_eq_left (le_of_not_ge hxy), min_eq_left (le_of_not_ge hyz)]
        exact (min_le_left (d x z) c).trans (d.dist_triangle x y z)
  isOpen_iff s := by
    rw [d.isOpen_iff]
    refine forall₂_congr fun x _ ↦ ⟨fun ⟨ε, hε, hball⟩ ↦ ?_, fun ⟨ε, hε, hball⟩ ↦ ?_⟩
    · refine ⟨min ε c, lt_min hε hc, fun y hy ↦ hball y ?_⟩
      have hyc : min (d x y) c < c := hy.trans_le (min_le_right _ _)
      have hd_eq : min (d x y) c = d x y := min_eq_left (by
        by_contra! hgt; rw [min_eq_right hgt.le] at hyc; exact lt_irrefl c hyc)
      rw [← hd_eq]; exact hy.trans_le (min_le_left _ _)
    · exact ⟨ε, hε, fun y hy ↦ hball y ((min_le_left (d x y) c).trans_lt hy)⟩

/-- Pointwise evaluation of `CompatibleMetric.minConst`. -/
@[simp]
lemma minConst_apply (d : CompatibleMetric X) {c : ℝ} (hc : 0 < c) (x y : X) :
    d.minConst hc x y = min (d x y) c := rfl

/-- Truncation `d.minConst hc` is bounded on `Set.univ`. -/
theorem isBounded_univ_minConst (d : CompatibleMetric X) {c : ℝ} (hc : 0 < c) :
    (d.minConst hc).IsBounded Set.univ :=
  (isBounded_iff _ _).mpr ⟨c, fun x _ y _ ↦ min_le_right (d x y) c⟩

/-- Completeness is preserved by truncation `CompatibleMetric.minConst`. -/
theorem IsComplete.minConst {d : CompatibleMetric X} (hd : d.IsComplete) {c : ℝ} (hc : 0 < c) :
    (d.minConst hc).IsComplete := by
  rw [isComplete_iff_seq] at hd ⊢
  intro u hu
  refine hd u fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hu (min ε (c / 2)) (lt_min hε (by positivity))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hmn : min (d (u m) (u n)) c < min ε (c / 2) := hN m hm n hn
  have hltc : min (d (u m) (u n)) c < c :=
    hmn.trans_le ((min_le_right ε (c / 2)).trans (by linarith))
  have heq : min (d (u m) (u n)) c = d (u m) (u n) := min_eq_left (by
    by_contra! hgt; rw [min_eq_right hgt.le] at hltc; exact lt_irrefl c hltc)
  rw [← heq]; exact hmn.trans_le (min_le_left ε (c / 2))

/-- Pointwise sum of two compatible metrics on `X`. -/
@[expose]
def add (d e : CompatibleMetric X) : CompatibleMetric X where
  dist x y := d x y + e x y
  dist_self x := by simp
  eq_of_dist_eq_zero x y h :=
    d.eq_of_dist_eq_zero (by linarith [d.dist_nonneg x y, e.dist_nonneg x y])
  dist_comm x y := by rw [d.dist_comm x y, e.dist_comm x y]
  dist_triangle x y z := by linarith [d.dist_triangle x y z, e.dist_triangle x y z]
  isOpen_iff s := by
    refine ⟨fun hs x hx ↦ ?_, fun hopen ↦ ?_⟩
    · obtain ⟨ε, hε, hball⟩ := (d.isOpen_iff s).mp hs x hx
      exact ⟨ε, hε, fun y hy ↦ hball y (by linarith [e.dist_nonneg x y])⟩
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := hopen x hx
      exact ⟨{y : X | d x y + e x y < δ}, hball,
        isOpen_Iio.preimage ((continuous_pt d x).add (continuous_pt e x)), by simp [hδ]⟩

/-- Pointwise evaluation of `CompatibleMetric.add`. -/
@[simp]
lemma add_apply (d e : CompatibleMetric X) (x y : X) :
    d.add e x y = d x y + e x y := rfl

/-- Completeness of the right summand transfers to `d.add e`. -/
theorem IsComplete.add_right (d : CompatibleMetric X) {e : CompatibleMetric X} (he : e.IsComplete) :
    (d.add e).IsComplete := by
  rw [isComplete_iff_seq] at he ⊢
  intro u hu
  refine he u fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := hu ε hε
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hlt : d (u m) (u n) + e (u m) (u n) < ε := hN m hm n hn
  linarith [d.dist_nonneg (u m) (u n)]

end SubsetsAndTruncation

private lemma exists_complete_compatibleMetric (X : Type*) [TopologicalSpace X]
    [hcm : IsCompletelyMetrizableSpace X] :
    ∃ d : CompatibleMetric X, d.IsComplete := by
  obtain ⟨mc, hmc_top, hmc_comp⟩ := hcm.complete
  refine ⟨ofMetricSpace mc hmc_top, ?_⟩
  rw [isComplete_iff]
  let m : MetricSpace X := (ofMetricSpace mc hmc_top).toMetricSpace
  have heq : m.toUniformSpace = mc.toUniformSpace := UniformSpace.ext (by
    rw [@PseudoMetricSpace.uniformity_dist X m.toPseudoMetricSpace,
      @PseudoMetricSpace.uniformity_dist X mc.toPseudoMetricSpace]; rfl)
  change @CompleteSpace X m.toUniformSpace
  rw [heq]; exact hmc_comp

section FiniteDistClasses

variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- Equivalence relation `edist d e < ⊤` partitioning `CompatibleMetric X` into finite-distance
components. -/
@[expose]
def finiteDistSetoid : Setoid (CompatibleMetric X) where
  r d e := edist d e < ⊤
  iseqv :=
    { refl d := by simp
      symm h := by rwa [edist_comm]
      trans h1 h2 := (edist_triangle _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨h1, h2⟩) }

variable (X) in
/-- Quotient of `CompatibleMetric X` by the finite-distance relation `edist d e < ⊤`. -/
@[expose]
def FiniteDistClass : Type _ := Quotient (finiteDistSetoid X)

namespace FiniteDistClass

instance instSetLike : SetLike (FiniteDistClass X) (CompatibleMetric X) where
  coe ℭ := {d | Quotient.mk (finiteDistSetoid X) d = ℭ}
  coe_injective := by
    intro ℭ₁ ℭ₂ h
    induction ℭ₁ using Quotient.inductionOn with
    | h d₁ =>
      have hmem : d₁ ∈ (fun ℭ : FiniteDistClass X ↦ {d | Quotient.mk (finiteDistSetoid X) d = ℭ})
          (Quotient.mk (finiteDistSetoid X) d₁) := rfl
      rw [h] at hmem
      exact hmem

/-- Canonical projection from `CompatibleMetric X` to `FiniteDistClass X`. -/
@[expose]
def mk (d : CompatibleMetric X) : FiniteDistClass X := Quotient.mk (finiteDistSetoid X) d

/-- Membership in `FiniteDistClass.mk d` holds iff `edist e d < ⊤`. -/
@[simp]
lemma mem_mk_iff {d e : CompatibleMetric X} : e ∈ mk d ↔ edist e d < ⊤ := Quotient.eq

/-- Every compatible metric belongs to its own finite-distance class. -/
lemma self_mem_mk (d : CompatibleMetric X) : d ∈ mk d := rfl

/-- Every finite-distance class is nonempty. -/
theorem nonempty (ℭ : FiniteDistClass X) : (ℭ : Set (CompatibleMetric X)).Nonempty :=
  Quotient.inductionOn ℭ fun d ↦ ⟨d, self_mem_mk d⟩

/-- Any two compatible metrics in the same finite-distance class are at finite distance. -/
theorem edist_lt_top {ℭ : FiniteDistClass X} {d e : CompatibleMetric X}
    (hd : d ∈ ℭ) (he : e ∈ ℭ) : edist d e < ⊤ :=
  Quotient.exact (hd.trans he.symm)

/-- Finite-distance classes sharing a member coincide. -/
theorem eq_of_mem {ℭ₁ ℭ₂ : FiniteDistClass X} {d : CompatibleMetric X}
    (h₁ : d ∈ ℭ₁) (h₂ : d ∈ ℭ₂) : ℭ₁ = ℭ₂ :=
  h₁.symm.trans h₂

/-- Every finite-distance class is clopen in `(CompatibleMetric X, supEDist)`. -/
theorem isClopen (ℭ : FiniteDistClass X) : IsClopen (ℭ : Set (CompatibleMetric X)) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, EMetric.isOpen_iff]
    intro d hd
    refine ⟨1, one_pos, fun e he hmem ↦ hd ?_⟩
    have hde : edist d e < ⊤ :=
      (edist_comm d e ▸ Metric.mem_eball.mp he).trans ENNReal.one_lt_top
    exact (Quotient.sound hde).trans hmem
  · rw [EMetric.isOpen_iff]
    intro d hd
    refine ⟨1, one_pos, fun e he ↦ ?_⟩
    exact (Quotient.sound ((Metric.mem_eball.mp he).trans ENNReal.one_lt_top)).trans hd

private def convexComb (d e : CompatibleMetric X) (t : I) : CompatibleMetric X where
  dist x y := (1 - (t : ℝ)) * d x y + (t : ℝ) * e x y
  dist_self x := by simp
  eq_of_dist_eq_zero x y h := by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have h1 : 0 ≤ (1 - (t : ℝ)) * d x y :=
        mul_nonneg (sub_nonneg.mpr t.property.2) (d.dist_nonneg x y)
    have h2 : 0 ≤ (t : ℝ) * e x y := mul_nonneg ht0 (e.dist_nonneg x y)
    rcases lt_or_eq_of_le ht0 with htp | ht_zero
    · exact e.eq_of_dist_eq_zero ((mul_eq_zero.mp (by linarith)).resolve_left htp.ne')
    · rw [← ht_zero] at h; simp only [sub_zero, one_mul, zero_mul, add_zero] at h
      exact d.eq_of_dist_eq_zero h
  dist_comm x y := by rw [d.dist_comm x y, e.dist_comm x y]
  dist_triangle x y z := by
    linarith [mul_le_mul_of_nonneg_left (d.dist_triangle x y z) (sub_nonneg.mpr t.property.2),
      mul_le_mul_of_nonneg_left (e.dist_triangle x y z) t.property.1]
  isOpen_iff s := by
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    refine ⟨fun hs x hx ↦ ?_, fun hopen ↦ ?_⟩
    · rcases eq_or_lt_of_le t.property.2 with ht_one | hlt_one
      · obtain ⟨ε, hε, hball⟩ := (e.isOpen_iff s).mp hs x hx
        exact ⟨ε, hε, fun y hy ↦ hball y (by
          rw [ht_one, sub_self, zero_mul, zero_add, one_mul] at hy; exact hy)⟩
      · have h1tp : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt_one
        obtain ⟨ε, hε, hball⟩ := (d.isOpen_iff s).mp hs x hx
        refine ⟨(1 - (t : ℝ)) * ε, mul_pos h1tp hε, fun y hy ↦ hball y ?_⟩
        exact (mul_lt_mul_iff_right₀ h1tp).mp (by linarith [mul_nonneg ht0 (e.dist_nonneg x y)])
    · rw [isOpen_iff_forall_mem_open]
      intro x hx
      obtain ⟨δ, hδ, hball⟩ := hopen x hx
      have hc : Continuous (fun y : X ↦ (1 - (t : ℝ)) * d x y + (t : ℝ) * e x y) :=
        (continuous_const.mul (continuous_pt d x)).add (continuous_const.mul (continuous_pt e x))
      exact ⟨{y : X | (1 - (t : ℝ)) * d x y + (t : ℝ) * e x y < δ}, hball,
        isOpen_Iio.preimage hc, by simp [hδ]⟩

/-- Every finite-distance class is path-connected in `(CompatibleMetric X, supEDist)`. -/
theorem isPathConnected (ℭ : FiniteDistClass X) :
    IsPathConnected (ℭ : Set (CompatibleMetric X)) := by
  obtain ⟨d₀, hd₀⟩ := ℭ.nonempty
  refine ⟨d₀, hd₀, fun {e} he ↦ ?_⟩
  have hfin : edist d₀ e < ⊤ := edist_lt_top hd₀ he
  let M : ℝ := (edist d₀ e).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hbound : ∀ x y, |d₀ x y - e x y| ≤ M :=
    (edist_le_ofReal_iff hM0).mp (by rw [ENNReal.ofReal_toReal hfin.ne])
  let γ : I → CompatibleMetric X := convexComb d₀ e
  have hcont : Continuous γ := by
    rw [EMetric.continuous_iff]
    intro t ε hε
    obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := exists_real_pos_ofReal_lt hε
    let η : ℝ := δ' / (M + 1)
    have hη : 0 < η := div_pos hδ'_pos (by positivity)
    refine ⟨ENNReal.ofReal η, ENNReal.ofReal_pos.mpr hη, fun s hs ↦ ?_⟩
    have hs_lt : |((s : ℝ) - (t : ℝ))| < η := by
      rw [Subtype.edist_eq, edist_dist, Real.dist_eq, ENNReal.ofReal_lt_ofReal_iff hη] at hs
      exact hs
    have hed_le : edist (γ s) (γ t) ≤ ENNReal.ofReal δ' := by
      rw [edist_le_ofReal_iff hδ'_pos.le]
      intro x y
      have hdiff : (γ s) x y - (γ t) x y = ((s : ℝ) - (t : ℝ)) * (e x y - d₀ x y) := by
        change (1 - (s : ℝ)) * d₀ x y + (s : ℝ) * e x y -
          ((1 - (t : ℝ)) * d₀ x y + (t : ℝ) * e x y) = _; ring
      rw [hdiff, abs_mul, abs_sub_comm (e x y) (d₀ x y)]
      calc
        |(s : ℝ) - (t : ℝ)| * |d₀ x y - e x y|
            ≤ η * M := mul_le_mul hs_lt.le (hbound x y) (abs_nonneg _) hη.le
        _ = δ' * (M / (M + 1)) := by dsimp [η]; ring
        _ ≤ δ' * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr (by linarith))
          hδ'_pos.le
        _ = δ' := mul_one δ'
    exact hed_le.trans_lt hδ'_lt
  refine ⟨⟨⟨γ, hcont⟩, by ext; simp [γ, convexComb], by ext; simp [γ, convexComb]⟩, fun t ↦ ?_⟩
  have hed : edist (γ t) d₀ ≤ ENNReal.ofReal M := by
    rw [edist_le_ofReal_iff hM0]
    intro x y
    have hdiff : (γ t) x y - d₀ x y = (t : ℝ) * (e x y - d₀ x y) := by
      change (1 - (t : ℝ)) * d₀ x y + (t : ℝ) * e x y - d₀ x y = _; ring
    rw [hdiff, abs_mul, abs_of_nonneg t.property.1, abs_sub_comm (e x y) (d₀ x y)]
    exact (mul_le_mul t.property.2 (hbound x y) (abs_nonneg _) zero_le_one).trans_eq (one_mul M)
  exact (Quotient.sound (hed.trans_lt ENNReal.ofReal_lt_top)).trans hd₀

/-- When `X` is completely metrizable, every finite-distance class contains a complete compatible
metric. -/
theorem exists_isComplete [IsCompletelyMetrizableSpace X] (ℭ : FiniteDistClass X) :
    ∃ m ∈ ℭ, m.IsComplete := by
  obtain ⟨d₀, hd₀⟩ := ℭ.nonempty
  obtain ⟨dc, hdc⟩ := exists_complete_compatibleMetric X
  let d₁ : CompatibleMetric X := dc.minConst zero_lt_one
  let m : CompatibleMetric X := d₀.add d₁
  have hm_mem : m ∈ ℭ := by
    have hed : edist m d₀ ≤ ENNReal.ofReal 1 := by
      rw [edist_le_ofReal_iff zero_le_one]
      intro x y
      have hdiff : m x y - d₀ x y = d₁ x y := by simp [m]
      rw [hdiff, abs_of_nonneg (d₁.dist_nonneg x y)]
      exact min_le_right (dc x y) 1
    exact (Quotient.sound (hed.trans_lt ENNReal.ofReal_lt_top)).trans hd₀
  exact ⟨m, hm_mem, IsComplete.add_right d₀ (hdc.minConst zero_lt_one)⟩

end FiniteDistClass

end FiniteDistClasses

end CompatibleMetric

/-- A *continuous pseudometric* on a topological space `X` is a real-valued pseudometric `dist` on
`X` that is continuous on `X × X` equipped with the product topology. -/
@[ext]
structure ContinuousPseudometric (X : Type*) [TopologicalSpace X] where
  /-- Distance function `dist : X → X → ℝ`. -/
  dist : X → X → ℝ
  /-- Distance from a point to itself vanishes. -/
  dist_self : ∀ x, dist x x = 0
  /-- Symmetry of `dist`. -/
  dist_comm : ∀ x y, dist x y = dist y x
  /-- Triangle inequality for `dist`. -/
  dist_triangle : ∀ x y z, dist x z ≤ dist x y + dist y z
  /-- Continuity of `(x, y) ↦ dist x y` on `X × X`. -/
  continuous_dist : Continuous (fun p : X × X ↦ dist p.1 p.2)

namespace ContinuousPseudometric

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- Coercion from `ContinuousPseudometric X` to distance functions `X → X → ℝ`. -/
instance instCoeFun : CoeFun (ContinuousPseudometric X) (fun _ ↦ X → X → ℝ) where
  coe ψ := ψ.dist

/-- Evaluation of a `ContinuousPseudometric.mk` constructor via function coercion. -/
@[simp]
lemma coe_mk (dist : X → X → ℝ) (h1 h2 h3 h4) (x y : X) :
    (⟨dist, h1, h2, h3, h4⟩ : ContinuousPseudometric X) x y = dist x y := rfl

/-- Extensionality characterization of `ContinuousPseudometric X` in terms of pointwise distances.
-/
lemma ext_iff' {ψ φ : ContinuousPseudometric X} : ψ = φ ↔ ∀ x y, ψ x y = φ x y :=
  ⟨fun h _ _ ↦ h ▸ rfl, fun h ↦ ContinuousPseudometric.ext (funext₂ h)⟩

/-- Distance from a point to itself is zero for a continuous pseudometric. -/
@[simp]
lemma dist_self' (ψ : ContinuousPseudometric X) (x : X) : ψ x x = 0 := ψ.dist_self x

/-- Symmetry of a continuous pseudometric via function coercion. -/
lemma dist_comm' (ψ : ContinuousPseudometric X) (x y : X) : ψ x y = ψ y x := ψ.dist_comm x y

/-- Nonnegativity of a continuous pseudometric. -/
lemma dist_nonneg (ψ : ContinuousPseudometric X) (x y : X) : 0 ≤ ψ x y := by
  have h := ψ.dist_triangle x y x
  rw [ψ.dist_self x, ψ.dist_comm y x] at h; linarith

/-- The `PseudoMetricSpace X` instance induced by a continuous pseudometric `ψ`. -/
@[expose, instance_reducible]
noncomputable def toPseudoMetricSpace (ψ : ContinuousPseudometric X) : PseudoMetricSpace X where
  dist := ψ.dist; dist_self := ψ.dist_self
  dist_comm := ψ.dist_comm; dist_triangle := ψ.dist_triangle

/-- The distance of `ψ.toPseudoMetricSpace` equals `ψ`. -/
@[simp]
lemma toPseudoMetricSpace_dist (ψ : ContinuousPseudometric X) (x y : X) :
    @Dist.dist X ψ.toPseudoMetricSpace.toDist x y = ψ x y := rfl

end Basic

section EMetric

variable {X : Type*} [TopologicalSpace X]

/-- The extended supremum distance `D_X(ψ, φ) = ⨆ (x, y), |ψ x y - φ x y|` in `ℝ≥0∞` between
two continuous pseudometrics on `X`. -/
@[expose]
noncomputable def supEDist (ψ φ : ContinuousPseudometric X) : ℝ≥0∞ :=
  ⨆ p : X × X, ENNReal.ofReal |ψ p.1 p.2 - φ p.1 p.2|

/-- Definitional unfolding of `ContinuousPseudometric.supEDist`. -/
lemma supEDist_def (ψ φ : ContinuousPseudometric X) :
    supEDist ψ φ = ⨆ p : X × X, ENNReal.ofReal |ψ p.1 p.2 - φ p.1 p.2| := rfl

/-- Triangle inequality for `ContinuousPseudometric.supEDist`. -/
theorem supEDist_triangle (ψ φ χ : ContinuousPseudometric X) :
    supEDist ψ χ ≤ supEDist ψ φ + supEDist φ χ := by
  refine iSup_le fun p ↦ ?_
  calc
    ENNReal.ofReal |ψ p.1 p.2 - χ p.1 p.2|
        ≤ ENNReal.ofReal (|ψ p.1 p.2 - φ p.1 p.2| + |φ p.1 p.2 - χ p.1 p.2|) :=
      ENNReal.ofReal_le_ofReal (abs_sub_le (ψ p.1 p.2) (φ p.1 p.2) (χ p.1 p.2))
    _ = ENNReal.ofReal |ψ p.1 p.2 - φ p.1 p.2| + ENNReal.ofReal |φ p.1 p.2 - χ p.1 p.2| :=
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ supEDist ψ φ + supEDist φ χ :=
      add_le_add (le_iSup (fun q : X × X ↦ ENNReal.ofReal |ψ q.1 q.2 - φ q.1 q.2|) p)
        (le_iSup (fun q : X × X ↦ ENNReal.ofReal |φ q.1 q.2 - χ q.1 q.2|) p)

/-- Extended metric space instance on `ContinuousPseudometric X` induced by `supEDist`. -/
noncomputable instance instEMetricSpace : EMetricSpace (ContinuousPseudometric X) where
  edist := supEDist
  edist_self ψ := by simp [supEDist]
  edist_comm ψ φ := by simp only [supEDist, abs_sub_comm]
  edist_triangle := supEDist_triangle
  eq_of_edist_eq_zero {ψ φ} h := by
    rw [ext_iff']
    intro x y
    have h0 : ENNReal.ofReal |ψ x y - φ x y| ≤ 0 :=
      (le_iSup (fun q : X × X ↦ ENNReal.ofReal |ψ q.1 q.2 - φ q.1 q.2|) (x, y)).trans_eq h
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ENNReal.ofReal_eq_zero.mp (le_antisymm h0 zero_le)))

/-- The extended distance on `ContinuousPseudometric X` equals `supEDist`. -/
@[simp]
lemma edist_eq_supEDist (ψ φ : ContinuousPseudometric X) : edist ψ φ = supEDist ψ φ := rfl

/-- Characterization of `edist ψ φ ≤ ENNReal.ofReal ε` for `0 ≤ ε`. -/
theorem edist_le_ofReal_iff {ψ φ : ContinuousPseudometric X} {ε : ℝ} (hε : 0 ≤ ε) :
    edist ψ φ ≤ ENNReal.ofReal ε ↔ ∀ x y, |ψ x y - φ x y| ≤ ε := by
  rw [edist_eq_supEDist, supEDist_def, iSup_le_iff, Prod.forall]
  exact forall₂_congr fun x y ↦ ENNReal.ofReal_le_ofReal_iff hε

/-- Characterization of `edist ψ φ < ENNReal.ofReal ε` for `0 < ε`. -/
theorem edist_lt_ofReal_iff {ψ φ : ContinuousPseudometric X} {ε : ℝ} (hε : 0 < ε) :
    edist ψ φ < ENNReal.ofReal ε ↔ ∃ δ, 0 ≤ δ ∧ δ < ε ∧ ∀ x y, |ψ x y - φ x y| ≤ δ := by
  refine ⟨fun h ↦ ?_, fun ⟨δ, hδ0, hδε, hle⟩ ↦ ?_⟩
  · have htop : edist ψ φ ≠ ⊤ := ne_top_of_lt h
    refine ⟨(edist ψ φ).toReal, ENNReal.toReal_nonneg, ?_, ?_⟩
    · rw [← ENNReal.ofReal_lt_ofReal_iff hε, ENNReal.ofReal_toReal htop]; exact h
    · rw [← edist_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal htop]
  · exact ((edist_le_ofReal_iff hδ0).mpr hle).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hδε)

/-- Pointwise bound `|ψ x y - φ x y| < ε` deduced from `edist ψ φ < ENNReal.ofReal ε`. -/
theorem abs_sub_lt_of_edist_lt {ψ φ : ContinuousPseudometric X} {ε : ℝ}
    (h : edist ψ φ < ENNReal.ofReal ε) (x y : X) : |ψ x y - φ x y| < ε := by
  have hε : 0 < ε := by
    by_contra! hle; rw [ENNReal.ofReal_of_nonpos hle] at h; exact not_lt_zero h
  obtain ⟨_, _, hδε, hle⟩ := (edist_lt_ofReal_iff hε).mp h
  exact (hle x y).trans_lt hδε

/-- Joint convergence of evaluations on `(ContinuousPseudometric X, supEDist)`. -/
theorem tendsto_apply_of_tendsto_filter {ι : Type*} {l : Filter ι}
    {ψs : ι → ContinuousPseudometric X} {ψ : ContinuousPseudometric X}
    {p q : ι → X} {x y : X}
    (hψ : Tendsto ψs l (𝓝 ψ)) (hp : Tendsto p l (𝓝 x)) (hq : Tendsto q l (𝓝 y)) :
    Tendsto (fun i ↦ ψs i (p i) (q i)) l (𝓝 (ψ x y)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := by positivity
  have hψ_cont : Tendsto (fun i ↦ ψ (p i) (q i)) l (𝓝 (ψ x y)) :=
    ψ.continuous_dist.continuousAt.tendsto.comp (hp.prodMk_nhds hq)
  rw [EMetric.tendsto_nhds] at hψ
  rw [Metric.tendsto_nhds] at hψ_cont
  filter_upwards [hψ (ENNReal.ofReal (ε / 2)) (ENNReal.ofReal_pos.mpr hε2),
    hψ_cont (ε / 2) hε2] with i hi₁ hi₂
  have h1 : |ψs i (p i) (q i) - ψ (p i) (q i)| < ε / 2 := abs_sub_lt_of_edist_lt hi₁ (p i) (q i)
  have h2 : |ψ (p i) (q i) - ψ x y| < ε / 2 := by simpa [Real.dist_eq] using hi₂
  have h3 := abs_sub_le (ψs i (p i) (q i)) (ψ (p i) (q i)) (ψ x y)
  rw [Real.dist_eq]; linarith

/-- `(ContinuousPseudometric X, supEDist)` is a complete extended metric space. -/
noncomputable instance instCompleteSpace : CompleteSpace (ContinuousPseudometric X) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt_cauchy : ∀ x y : X, CauchySeq (fun n ↦ u n x y) := fun x y ↦ by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
    exact ⟨N, fun m hm n hn ↦ by
      rw [Real.dist_eq]; exact abs_sub_lt_of_edist_lt (hN m hm n hn) x y⟩
  choose f hf using fun x y ↦ cauchySeq_tendsto_of_complete (hpt_cauchy x y)
  have hf_unif : TendstoUniformly (fun n (p : X × X) ↦ u n p.1 p.2)
      (fun p : X × X ↦ f p.1 p.2) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu (ENNReal.ofReal (ε / 2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    rw [eventually_atTop]
    refine ⟨N, fun n hn p ↦ ?_⟩
    have hle_lim : ∀ m ≥ N, Dist.dist (u n p.1 p.2) (u m p.1 p.2) ≤ ε / 2 := fun m hm ↦ by
      rw [Real.dist_eq]; exact (abs_sub_lt_of_edist_lt (hN n hn m hm) p.1 p.2).le
    have ht : Tendsto (fun m ↦ Dist.dist (u n p.1 p.2) (u m p.1 p.2)) atTop
        (𝓝 (Dist.dist (u n p.1 p.2) (f p.1 p.2))) := tendsto_const_nhds.dist (hf p.1 p.2)
    have hbd := le_of_tendsto ht (eventually_atTop.mpr ⟨N, hle_lim⟩)
    rw [Real.dist_eq] at hbd ⊢
    rw [abs_sub_comm] at hbd
    exact hbd.trans_lt (by linarith)
  have hcont : Continuous (fun p : X × X ↦ f p.1 p.2) :=
    hf_unif.continuous (Frequently.of_forall fun n ↦ (u n).continuous_dist)
  let ψ : ContinuousPseudometric X :=
    { dist := f
      dist_self x := tendsto_nhds_unique (hf x x) (by simp)
      dist_comm x y := tendsto_nhds_unique (hf x y)
        (by simpa only [(u _).dist_comm] using hf y x)
      dist_triangle x y z := le_of_tendsto_of_tendsto' (hf x z) ((hf x y).add (hf y z))
        fun n ↦ (u n).dist_triangle x y z
      continuous_dist := hcont }
  refine ⟨ψ, ?_⟩
  rw [EMetric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_real_pos_ofReal_lt hε
  rw [Metric.tendstoUniformly_iff] at hf_unif
  filter_upwards [hf_unif δ hδ_pos] with n hn
  have hed : edist (u n) ψ ≤ ENNReal.ofReal δ := by
    rw [edist_le_ofReal_iff hδ_pos.le]
    intro x y
    have hlt : Dist.dist (f x y) (u n x y) < δ := hn (x, y)
    rw [Real.dist_eq, abs_sub_comm] at hlt; exact hlt.le
  exact hed.trans_lt hδ_lt

/-- Restriction of a continuous pseudometric `ψ` to a subset `s ⊆ X`. -/
@[expose]
def restrict (ψ : ContinuousPseudometric X) (s : Set X) : ContinuousPseudometric s where
  dist x y := ψ x.val y.val; dist_self x := ψ.dist_self x.val
  dist_comm x y := ψ.dist_comm x.val y.val
  dist_triangle x y z := ψ.dist_triangle x.val y.val z.val
  continuous_dist := ψ.continuous_dist.comp (continuous_subtypeVal.prodMap continuous_subtypeVal)

/-- Pointwise evaluation of `ContinuousPseudometric.restrict`. -/
@[simp]
lemma restrict_apply (ψ : ContinuousPseudometric X) (s : Set X) (x y : s) :
    ψ.restrict s x y = ψ x y := rfl

/-- Restriction does not increase the supremum extended distance. -/
theorem edist_restrict_le (ψ φ : ContinuousPseudometric X) (s : Set X) :
    edist (ψ.restrict s) (φ.restrict s) ≤ edist ψ φ :=
  iSup_le fun p ↦ le_iSup (fun q : X × X ↦ ENNReal.ofReal |ψ q.1 q.2 - φ q.1 q.2|)
    (p.1.val, p.2.val)

end EMetric

end ContinuousPseudometric

namespace CompatibleMetric

section ToContinuousPseudometric

variable {X : Type*} [TopologicalSpace X]

/-- Canonical inclusion of a compatible metric `d` into `ContinuousPseudometric X`. -/
@[expose]
def toContinuousPseudometric (d : CompatibleMetric X) : ContinuousPseudometric X where
  dist := d.dist; dist_self := d.dist_self; dist_comm := d.dist_comm
  dist_triangle := d.dist_triangle
  continuous_dist := let _ : MetricSpace X := d.toMetricSpace; continuous_dist

/-- Pointwise evaluation of `CompatibleMetric.toContinuousPseudometric`. -/
@[simp]
lemma toContinuousPseudometric_apply (d : CompatibleMetric X) (x y : X) :
    d.toContinuousPseudometric x y = d x y := rfl

/-- The inclusion `CompatibleMetric.toContinuousPseudometric` is an isometry. -/
theorem isometry_toContinuousPseudometric :
    Isometry (toContinuousPseudometric (X := X)) := fun _ _ ↦ rfl

/-- `CompatibleMetric.toContinuousPseudometric` commutes with subspace restriction. -/
theorem toContinuousPseudometric_restrict (d : CompatibleMetric X) (s : Set X) :
    (d.restrict s).toContinuousPseudometric = d.toContinuousPseudometric.restrict s := rfl

/-- Transfer of a continuous pseudometric restriction equality back to `CompatibleMetric.restrict`.
-/
theorem exists_eq_toContinuousPseudometric_of_restrict_eq {d : CompatibleMetric X} {s : Set X}
    {ψ : ContinuousPseudometric s} (h : d.toContinuousPseudometric.restrict s = ψ) :
    (d.restrict s).toContinuousPseudometric = ψ := h

/-- For any metrizable space `X`, `CompatibleMetric X` embeds densely into
`ContinuousPseudometric X`. -/
theorem denseRange_toContinuousPseudometric [MetrizableSpace X] :
    DenseRange (toContinuousPseudometric (X := X)) := by
  rw [DenseRange, dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro ψ
  rw [EMetric.mem_closure_iff]
  intro r hr
  obtain ⟨d₀⟩ := (nonempty_iff_metrizableSpace (X := X)).mpr inferInstance
  obtain ⟨ε, hε0, hε_lt⟩ := exists_real_pos_ofReal_lt hr
  let d₁ : CompatibleMetric X := d₀.minConst zero_lt_one
  let d : CompatibleMetric X :=
    { dist x y := ψ x y + (ε / 2) * d₁ x y
      dist_self x := by simp
      eq_of_dist_eq_zero x y h := by
        have hd0 : (ε / 2) * d₁ x y = 0 := by
          linarith [ψ.dist_nonneg x y,
            mul_nonneg (show 0 ≤ ε / 2 by positivity) (d₁.dist_nonneg x y)]
        exact d₁.eq_of_dist_eq_zero ((mul_eq_zero.mp hd0).resolve_left (by positivity))
      dist_comm x y := by rw [ψ.dist_comm x y, d₁.dist_comm x y]
      dist_triangle x y z := by
        linarith [ψ.dist_triangle x y z,
          mul_le_mul_of_nonneg_left (d₁.dist_triangle x y z) (show 0 ≤ ε / 2 by positivity)]
      isOpen_iff s := by
        refine ⟨fun hs x hx ↦ ?_, fun hopen ↦ ?_⟩
        · obtain ⟨η, hη, hball⟩ := (d₁.isOpen_iff s).mp hs x hx
          refine ⟨(ε / 2) * η, mul_pos (by positivity) hη, fun y hy ↦ hball y ?_⟩
          exact (mul_lt_mul_iff_right₀ (show 0 < ε / 2 by positivity)).mp
            (by linarith [ψ.dist_nonneg x y])
        · rw [d₁.isOpen_iff]
          intro x hx
          obtain ⟨η, hη, hball⟩ := hopen x hx
          have hψ_open : IsOpen {y : X | ψ x y < η / 2} :=
            isOpen_Iio.preimage (ψ.continuous_dist.comp (continuous_const.prodMk continuous_id))
          have hx_mem : x ∈ {y : X | ψ x y < η / 2} := by
            simp only [mem_ofPred_eq, ψ.dist_self']; positivity
          obtain ⟨δ, hδ, hψ_ball⟩ := (d₁.isOpen_iff _).mp hψ_open x hx_mem
          refine ⟨min δ (η / ε), lt_min hδ (div_pos hη hε0), fun y hy ↦ hball y ?_⟩
          have hψ_lt : ψ x y < η / 2 := hψ_ball y (hy.trans_le (min_le_left _ _))
          have hmul : (ε / 2) * d₁ x y < (ε / 2) * (η / ε) :=
            mul_lt_mul_of_pos_left (hy.trans_le (min_le_right _ _)) (by positivity)
          have heq : (ε / 2) * (η / ε) = η / 2 := by field_simp [hε0.ne']
          linarith }
  refine ⟨d.toContinuousPseudometric, mem_range_self d, ?_⟩
  have hed : edist ψ d.toContinuousPseudometric ≤ ENNReal.ofReal (ε / 2) := by
    rw [ContinuousPseudometric.edist_le_ofReal_iff (by positivity)]
    intro x y
    have hdiff : ψ x y - d.toContinuousPseudometric x y = -((ε / 2) * d₁ x y) := by simp [d]
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (by positivity) (d₁.dist_nonneg x y))]
    exact (mul_le_mul_of_nonneg_left (min_le_right (d₀ x y) 1) (by positivity)).trans_eq (mul_one _)
  exact hed.trans_lt (((ENNReal.ofReal_lt_ofReal_iff hε0).mpr (by linarith)).trans hε_lt)

end ToContinuousPseudometric

section MetricExtension

private noncomputable def compatKuratowski {Y : Type*} [TopologicalSpace Y]
    (m : CompatibleMetric Y) (y₀ : Y) : Y → (Y →ᵇ ℝ) :=
  let _ : MetricSpace Y := m.toMetricSpace; TauCeti.kuratowskiEmbedding y₀

private lemma compatKuratowski_norm_sub {Y : Type*} [TopologicalSpace Y]
    (m : CompatibleMetric Y) (y₀ x y : Y) :
    ‖compatKuratowski m y₀ x - compatKuratowski m y₀ y‖ = m x y := by
  let _ : MetricSpace Y := m.toMetricSpace
  dsimp [compatKuratowski]
  rw [← dist_eq_norm, (TauCeti.isometry_kuratowskiEmbedding y₀).dist_eq x y]; rfl

private lemma isClosedEmbedding_compatKuratowski_convexHull {Y : Type*} [TopologicalSpace Y]
    (m : CompatibleMetric Y) (y₀ : Y) :
    IsClosedEmbedding (fun y : Y ↦ (⟨compatKuratowski m y₀ y,
      subset_convexHull ℝ _ (mem_range_self y)⟩ :
        ↥(convexHull ℝ (Set.range (compatKuratowski m y₀))))) := by
  let _ : MetricSpace Y := m.toMetricSpace
  exact isClosedEmbedding_kuratowskiEmbedding_convexHull y₀

private noncomputable def compatInfDist {X : Type*} [TopologicalSpace X]
    (d : CompatibleMetric X) (A : Set X) (x : X) : ℝ :=
  let _ : MetricSpace X := d.toMetricSpace; Metric.infDist x A

private lemma exists_restrict_eq_of_isClosed_nonempty {X : Type u} [TopologicalSpace X]
    [MetrizableSpace X] {A : Set X} (hA : IsClosed A) (hA_ne : A.Nonempty)
    (m : CompatibleMetric A) : ∃ w : CompatibleMetric X, w.restrict A = m := by
  obtain ⟨a₀_val, ha₀⟩ := hA_ne
  have hAne : A.Nonempty := ⟨a₀_val, ha₀⟩
  let a₀ : A := ⟨a₀_val, ha₀⟩
  let κ : A → (A →ᵇ ℝ) := compatKuratowski m a₀
  have hκ_cont : Continuous κ := by
    let _ : MetricSpace A := m.toMetricSpace
    exact (TauCeti.isometry_kuratowskiEmbedding a₀).continuous
  let C : Set (A →ᵇ ℝ) := convexHull ℝ (Set.range κ)
  let κC : C(A, C) :=
    ⟨fun a ↦ ⟨κ a, subset_convexHull ℝ _ (mem_range_self a)⟩, hκ_cont.subtype_mk _⟩
  have hκC : Topology.IsClosedEmbedding (fun a : A ↦ κC a) :=
    isClosedEmbedding_compatKuratowski_convexHull m a₀
  obtain ⟨FC, hFC_res, -⟩ := dugundji_extension_of_convex hA
    ⟨κ a₀, subset_convexHull ℝ _ (mem_range_self a₀)⟩ (convex_convexHull ℝ _) κC
  obtain ⟨d₀⟩ := (nonempty_iff_metrizableSpace (X := X)).mpr inferInstance
  let d₁ : CompatibleMetric X := d₀.minConst zero_lt_one
  let j : X → (X →ᵇ ℝ) := compatKuratowski d₁ a₀_val
  have hj_cont : Continuous j := by
    let _ : MetricSpace X := d₁.toMetricSpace
    exact (TauCeti.isometry_kuratowskiEmbedding a₀_val).continuous
  have hj_inj : Function.Injective j := by
    let _ : MetricSpace X := d₁.toMetricSpace
    exact (TauCeti.isometry_kuratowskiEmbedding a₀_val).injective
  have hj_norm_le : ∀ x : X, ‖j x‖ ≤ 1 := fun x ↦ by
    have hj0 : j a₀_val = 0 := by
      let _ : MetricSpace X := d₁.toMetricSpace
      ext y; simp [j, compatKuratowski, TauCeti.kuratowskiEmbedding_apply]
    rw [← sub_zero (j x), ← hj0, compatKuratowski_norm_sub]
    exact min_le_right (d₀ x a₀_val) 1
  let h_emb : A ≃ₜ Set.range κC := hκC.isEmbedding.toHomeomorph
  let g_range : C(Set.range κC, X →ᵇ ℝ) :=
    ⟨fun y ↦ j (h_emb.symm y).val, hj_cont.comp (continuous_subtypeVal.comp h_emb.symm.continuous)⟩
  obtain ⟨htilde, htilde_res, -⟩ := dugundji_extension_space hκC.isClosed_range g_range
  let H : X → (X →ᵇ ℝ) := fun x ↦ htilde (FC x)
  have hH_cont : Continuous H := htilde.continuous.comp FC.continuous
  have hH_mem : ∀ a : A, H a.val = j a.val := fun a ↦ by
    have hFC_a : FC a.val = κC a := ContinuousMap.congr_fun hFC_res a
    dsimp [H]; rw [hFC_a]
    change htilde.restrict (Set.range κC) ⟨κC a, mem_range_self a⟩ = j a.val
    rw [htilde_res]
    exact congrArg (fun z : A ↦ j z.val) (h_emb.symm_apply_apply a)
  let u : X → ℝ := compatInfDist d₁ A
  have hu_cont : Continuous u := by
    let _ : MetricSpace X := d₁.toMetricSpace; exact Metric.continuous_infDist_pt A
  let w_dist : X → X → ℝ := fun x y ↦
    ‖(FC x).val - (FC y).val‖ + ‖(j x - H x) - (j y - H y)‖ + ‖u x • j x - u y • j y‖ + |u x - u y|
  have hw_cont : ∀ x : X, Continuous (fun y : X ↦ w_dist x y) := fun x ↦
    (((continuous_const.sub (continuous_subtypeVal.comp FC.continuous)).norm.add
      (continuous_const.sub (hj_cont.sub hH_cont)).norm).add
      (continuous_const.sub (hu_cont.smul hj_cont)).norm).add (continuous_const.sub hu_cont).abs
  let w : CompatibleMetric X :=
    { dist := w_dist
      dist_self x := by simp [w_dist]
      eq_of_dist_eq_zero x y h := by
        dsimp [w_dist] at h
        have hn1 : ‖(FC x).val - (FC y).val‖ = 0 := by
          linarith [norm_nonneg ((FC x).val - (FC y).val), norm_nonneg ((j x - H x) - (j y - H y)),
            norm_nonneg (u x • j x - u y • j y), abs_nonneg (u x - u y)]
        have hn2 : ‖(j x - H x) - (j y - H y)‖ = 0 := by
          linarith [norm_nonneg ((FC x).val - (FC y).val), norm_nonneg ((j x - H x) - (j y - H y)),
            norm_nonneg (u x • j x - u y • j y), abs_nonneg (u x - u y)]
        have hH_eq : H x = H y :=
          congrArg htilde (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn1)))
        have hjH_eq : j x - H x = j y - H y := sub_eq_zero.mp (norm_eq_zero.mp hn2)
        exact hj_inj (by calc j x = (j x - H x) + H x := by abel
          _ = (j y - H y) + H y := by rw [hjH_eq, hH_eq]
          _ = j y := by abel)
      dist_comm x y := by
        dsimp [w_dist]
        rw [norm_sub_rev (FC x).val (FC y).val, norm_sub_rev (j x - H x) (j y - H y),
          norm_sub_rev (u x • j x) (u y • j y), abs_sub_comm (u x) (u y)]
      dist_triangle x y z := by
        dsimp [w_dist]
        linarith [norm_sub_le_norm_sub_add_norm_sub (FC x).val (FC y).val (FC z).val,
          norm_sub_le_norm_sub_add_norm_sub (j x - H x) (j y - H y) (j z - H z),
          norm_sub_le_norm_sub_add_norm_sub (u x • j x) (u y • j y) (u z • j z),
          abs_sub_le (u x) (u y) (u z)]
      isOpen_iff s := by
        refine ⟨fun hs x hx ↦ ?_, fun hopen ↦ ?_⟩
        · obtain ⟨ε, hε, hball⟩ := (d₁.isOpen_iff s).mp hs x hx
          by_cases hxA : x ∈ A
          · have hHx : H x = j x := hH_mem ⟨x, hxA⟩
            obtain ⟨δ, hδ, hδ_ball⟩ :=
              Metric.continuousAt_iff.mp htilde.continuous.continuousAt (ε / 2) (by positivity)
            refine ⟨min δ (ε / 2), lt_min hδ (by positivity), fun y hy ↦ hball y ?_⟩
            change w_dist x y < min δ (ε / 2) at hy
            dsimp [w_dist] at hy
            have h1 : ‖(FC x).val - (FC y).val‖ < δ := by
              linarith [norm_nonneg ((j x - H x) - (j y - H y)),
                norm_nonneg (u x • j x - u y • j y), abs_nonneg (u x - u y), min_le_left δ (ε / 2)]
            have h2 : ‖(j x - H x) - (j y - H y)‖ < ε / 2 := by
              linarith [norm_nonneg ((FC x).val - (FC y).val),
                norm_nonneg (u x • j x - u y • j y), abs_nonneg (u x - u y), min_le_right δ (ε / 2)]
            have hFC_dist : Dist.dist (FC y) (FC x) < δ := by
              rw [Subtype.dist_eq, dist_eq_norm, norm_sub_rev]; exact h1
            have hH_lt : ‖H x - H y‖ < ε / 2 := by
              have hlt := hδ_ball hFC_dist; rwa [dist_eq_norm, norm_sub_rev] at hlt
            have hj_eq : j x - j y = ((j x - H x) - (j y - H y)) + (H x - H y) := by
              rw [hHx]; abel
            rw [← compatKuratowski_norm_sub d₁ a₀_val x y, hj_eq]
            exact (norm_add_le _ _).trans_lt (by linarith)
          · have hux : 0 < u x := by
              let _ : MetricSpace X := d₁.toMetricSpace
              exact (hA.notMem_iff_infDist_pos hAne).mp hxA
            refine ⟨u x * ε, mul_pos hux hε, fun y hy ↦ hball y ?_⟩
            have hux_bound : u x * d₁ x y ≤ ‖u x • j x - u y • j y‖ + |u x - u y| := by
              have hsmul_eq : u x • (j x - j y) = (u x • j x - u y • j y) - (u x - u y) • j y := by
                ext z; simp; ring
              have hnorm_smul : u x * d₁ x y = ‖u x • (j x - j y)‖ := by
                rw [norm_smul, Real.norm_of_nonneg hux.le, compatKuratowski_norm_sub]
              have hnorm_tri : ‖u x • (j x - j y)‖ ≤
                  ‖u x • j x - u y • j y‖ + ‖(u x - u y) • j y‖ := by
                rw [hsmul_eq]; exact norm_sub_le _ _
              have hnorm_jy : ‖(u x - u y) • j y‖ ≤ |u x - u y| := by
                rw [norm_smul, Real.norm_eq_abs]
                exact (mul_le_mul_of_nonneg_left (hj_norm_le y) (abs_nonneg _)).trans_eq (mul_one _)
              linarith
            have hw_ge : ‖u x • j x - u y • j y‖ + |u x - u y| ≤ w_dist x y := by
              dsimp [w_dist]
              linarith [norm_nonneg ((FC x).val - (FC y).val), norm_nonneg ((j x - H x) - (j y -
                  H y))]
            exact (mul_lt_mul_iff_right₀ hux).mp ((hux_bound.trans hw_ge).trans_lt hy)
        · rw [isOpen_iff_forall_mem_open]
          intro x hx
          obtain ⟨δ, hδ, hball⟩ := hopen x hx
          exact ⟨{y : X | w_dist x y < δ}, hball, isOpen_Iio.preimage (hw_cont x),
            by simp [w_dist, hδ]⟩ }
  refine ⟨w, ?_⟩
  rw [ext_iff']
  intro a b
  have hua : u a.val = 0 := by
    let _ : MetricSpace X := d₁.toMetricSpace; exact (hA.mem_iff_infDist_zero hAne).mp a.property
  have hub : u b.val = 0 := by
    let _ : MetricSpace X := d₁.toMetricSpace; exact (hA.mem_iff_infDist_zero hAne).mp b.property
  have hFCa : (FC a.val).val = κ a := congrArg Subtype.val (ContinuousMap.congr_fun hFC_res a)
  have hFCb : (FC b.val).val = κ b := congrArg Subtype.val (ContinuousMap.congr_fun hFC_res b)
  change w_dist a.val b.val = m a b; dsimp [w_dist]
  rw [hua, hub, hH_mem a, hH_mem b, hFCa, hFCb]
  simp [κ, compatKuratowski_norm_sub m a₀ a b]

/-- **Hausdorff–Bing–Toruńczyk single-metric extension**: every compatible metric on a closed
subset `A` of a metrizable space `X` extends to a compatible metric on `X`. -/
theorem exists_restrict_eq_of_isClosed {X : Type u} [TopologicalSpace X] [MetrizableSpace X]
    {A : Set X} (hA : IsClosed A) (m : CompatibleMetric A) :
    ∃ w : CompatibleMetric X, w.restrict A = m := by
  by_cases hA_ne : A.Nonempty
  · exact exists_restrict_eq_of_isClosed_nonempty hA hA_ne m
  · obtain ⟨w₀⟩ := (nonempty_iff_metrizableSpace (X := X)).mpr inferInstance
    exact ⟨w₀, ext_iff'.mpr fun a _ ↦ (hA_ne ⟨a.val, a.property⟩).elim⟩

private lemma exists_isComplete_restrict_eq_of_isClosed_nonempty {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {A : Set X} (hA : IsClosed A) (hA_ne : A.Nonempty)
    {m : CompatibleMetric A} (hm : m.IsComplete) :
    ∃ w : CompatibleMetric X, w.IsComplete ∧ w.restrict A = m := by
  obtain ⟨w₀, hw₀_res⟩ := exists_restrict_eq_of_isClosed_nonempty hA hA_ne m
  obtain ⟨dc, hdc⟩ := exists_complete_compatibleMetric X
  let d₁ : CompatibleMetric X := dc.minConst zero_lt_one
  have hd₁_comp : d₁.IsComplete := hdc.minConst zero_lt_one
  obtain ⟨x₀, hx₀⟩ := hA_ne
  have hAne : A.Nonempty := ⟨x₀, hx₀⟩
  let j : X → (X →ᵇ ℝ) := compatKuratowski d₁ x₀
  have hj_cont : Continuous j := by
    let _ : MetricSpace X := d₁.toMetricSpace
    exact (TauCeti.isometry_kuratowskiEmbedding x₀).continuous
  let v : X → ℝ := fun x ↦ min (compatInfDist w₀ A x) 1
  have hv_cont : Continuous v := by
    let _ : MetricSpace X := w₀.toMetricSpace
    exact (Metric.continuous_infDist_pt A).min continuous_const
  have hv_nonneg : ∀ x : X, 0 ≤ v x := fun x ↦
    le_min (by let _ : MetricSpace X := w₀.toMetricSpace; exact Metric.infDist_nonneg) zero_le_one
  have hv_mem : ∀ a : A, v a.val = 0 := fun a ↦ by
    have h0 : compatInfDist w₀ A a.val = 0 := by
      let _ : MetricSpace X := w₀.toMetricSpace; exact (hA.mem_iff_infDist_zero hAne).mp a.property
    simp [v, h0]
  let w_dist : X → X → ℝ := fun x y ↦ w₀ x y + ‖v x • j x - v y • j y‖ + |v x - v y|
  let w : CompatibleMetric X :=
    mkOfDominates w₀ w_dist (fun x ↦ by simp [w_dist])
      (fun x y h ↦ by
        dsimp [w_dist] at h
        exact w₀.eq_of_dist_eq_zero (by
          linarith [w₀.dist_nonneg x y,
            norm_nonneg (v x • j x - v y • j y), abs_nonneg (v x - v y)]))
      (fun x y ↦ by
        dsimp [w_dist]
        rw [w₀.dist_comm x y, norm_sub_rev (v x • j x) (v y • j y), abs_sub_comm (v x) (v y)])
      (fun x y z ↦ by
        dsimp [w_dist]
        linarith [w₀.dist_triangle x y z,
          norm_sub_le_norm_sub_add_norm_sub (v x • j x) (v y • j y) (v z • j z),
          abs_sub_le (v x) (v y) (v z)])
      (fun x y ↦ by
        dsimp [w_dist]; linarith [norm_nonneg (v x • j x - v y • j y), abs_nonneg (v x - v y)])
      (fun x ↦ ((continuous_pt w₀ x).add (continuous_const.sub (hv_cont.smul hj_cont)).norm).add
        (continuous_const.sub hv_cont).abs)
  have hw_res : w.restrict A = m := by
    rw [← hw₀_res, ext_iff']
    intro a b
    change w_dist a.val b.val = w₀ a.val b.val; dsimp [w_dist]; rw [hv_mem a, hv_mem b]; simp
  have hw_comp : w.IsComplete := by
    rw [isComplete_iff_seq]
    intro seq hseq
    have hw0_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, w₀ (seq k) (seq l) < ε := fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hseq ε hε
      refine ⟨N, fun k hk l hl ↦ ?_⟩
      have hlt : w_dist (seq k) (seq l) < ε := hN k hk l hl; dsimp [w_dist] at hlt
      linarith [norm_nonneg (v (seq k) • j (seq k) - v (seq l) • j (seq l)),
        abs_nonneg (v (seq k) - v (seq l))]
    have hv_cauchy : CauchySeq (fun n ↦ v (seq n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hseq ε hε
      refine ⟨N, fun k hk l hl ↦ ?_⟩
      have hlt : w_dist (seq k) (seq l) < ε := hN k hk l hl
      rw [Real.dist_eq]; dsimp [w_dist] at hlt
      linarith [w₀.dist_nonneg (seq k) (seq l),
        norm_nonneg (v (seq k) • j (seq k) - v (seq l) • j (seq l))]
    obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
    have hc_nonneg : 0 ≤ c := ge_of_tendsto' hc_lim fun n ↦ hv_nonneg (seq n)
    rcases eq_or_lt_of_le hc_nonneg with hc_zero | hc_pos
    · have hv_zero : Tendsto (fun n ↦ v (seq n)) atTop (𝓝 0) := hc_zero ▸ hc_lim
      have hinf_zero : Tendsto (fun n ↦ compatInfDist w₀ A (seq n)) atTop (𝓝 0) := by
        have hev : (fun n ↦ compatInfDist w₀ A (seq n)) =ᶠ[atTop] fun n ↦ v (seq n) := by
          filter_upwards [hv_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
          have hnot : ¬ (1 ≤ compatInfDist w₀ A (seq n)) := fun hge ↦ by
            have hv1 : v (seq n) = 1 := min_eq_right hge; linarith
          exact (min_eq_left (le_of_not_ge hnot)).symm
        exact hv_zero.congr' hev.symm
      have hex_a : ∀ n : ℕ,
          ∃ a : A, w₀ (seq n) a.val < compatInfDist w₀ A (seq n) + 1 / ((n : ℝ) + 1) := fun n ↦ by
        let _ : MetricSpace X := w₀.toMetricSpace
        have hlt : Metric.infDist (seq n) A < Metric.infDist (seq n) A + 1 / ((n : ℝ) + 1) := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        obtain ⟨y, hyA, hy⟩ := (Metric.infDist_lt_iff hAne).mp hlt
        exact ⟨⟨y, hyA⟩, hy⟩
      choose a ha using hex_a
      have hw0_a_lim : Tendsto (fun n ↦ w₀ (seq n) (a n).val) atTop (𝓝 0) := by
        have hr_lim : Tendsto (fun n : ℕ ↦ compatInfDist w₀ A (seq n) + 1 / ((n : ℝ) + 1))
            atTop (𝓝 (0 + 0)) := hinf_zero.add tendsto_one_div_add_atTop_nhds_zero_nat
        rw [add_zero] at hr_lim
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr_lim
          (fun n ↦ w₀.dist_nonneg (seq n) (a n).val) (fun n ↦ (ha n).le)
      have ha_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, m (a k) (a l) < ε := fun ε hε ↦ by
        obtain ⟨N₁, hN₁⟩ := hw0_cauchy (ε / 3) (by positivity)
        obtain ⟨N₂, hN₂⟩ := eventually_lt_of_tendsto_zero hw0_a_lim (by positivity : 0 < ε / 3)
        refine ⟨max N₁ N₂, fun k hk l hl ↦ ?_⟩
        have h1 : w₀ (seq k) (a k).val < ε / 3 := hN₂ k (hk.trans' (le_max_right N₁ N₂))
        have h2 : w₀ (seq l) (a l).val < ε / 3 := hN₂ l (hl.trans' (le_max_right N₁ N₂))
        have h3 : w₀ (seq k) (seq l) < ε / 3 :=
          hN₁ k (hk.trans' (le_max_left N₁ N₂)) l (hl.trans' (le_max_left N₁ N₂))
        have hm_eq : m (a k) (a l) = w₀ (a k).val (a l).val := by rw [← hw₀_res]; rfl
        rw [hm_eq]
        have htri1 := w₀.dist_triangle (a k).val (seq k) (a l).val
        have htri2 := w₀.dist_triangle (seq k) (seq l) (a l).val
        rw [w₀.dist_comm (a k).val (seq k)] at htri1; linarith
      obtain ⟨z, hz⟩ := (isComplete_iff_seq m).mp hm a ha_cauchy
      have hza_lim : Tendsto (fun n ↦ w₀ (a n).val z.val) atTop (𝓝 0) := by
        have hle := (tendsto_compatibleMetric_iff w₀).mp
          (continuous_subtypeVal.continuousAt.tendsto.comp hz)
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := hle ε hε
        exact ⟨N, fun n hn ↦ by
          simpa [Real.dist_eq, abs_of_nonneg (w₀.dist_nonneg _ _)] using hN n hn⟩
      refine ⟨z.val, (tendsto_compatibleMetric_iff w₀).mpr fun ε hε ↦ ?_⟩
      obtain ⟨N₁, hN₁⟩ := eventually_lt_of_tendsto_zero hw0_a_lim (by positivity : 0 < ε / 2)
      obtain ⟨N₂, hN₂⟩ := eventually_lt_of_tendsto_zero hza_lim (by positivity : 0 < ε / 2)
      exact ⟨max N₁ N₂, fun n hn ↦ by
        linarith [hN₁ n (hn.trans' (le_max_left N₁ N₂)), hN₂ n (hn.trans' (le_max_right N₁ N₂)),
          w₀.dist_triangle (seq n) (a n).val z.val]⟩
    · have hvj_cauchy : CauchySeq (fun n ↦ v (seq n) • j (seq n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hseq ε hε
        refine ⟨N, fun k hk l hl ↦ ?_⟩
        have hlt : w_dist (seq k) (seq l) < ε := hN k hk l hl
        rw [dist_eq_norm]; dsimp [w_dist] at hlt
        linarith [w₀.dist_nonneg (seq k) (seq l), abs_nonneg (v (seq k) - v (seq l))]
      obtain ⟨g, hg_lim⟩ := cauchySeq_tendsto_of_complete hvj_cauchy
      have hinv_lim : Tendsto (fun n ↦ (v (seq n))⁻¹) atTop (𝓝 c⁻¹) := hc_lim.inv₀ hc_pos.ne'
      have hj_lim : Tendsto (fun n ↦ j (seq n)) atTop (𝓝 (c⁻¹ • g)) := by
        have hev : (fun n ↦ (v (seq n))⁻¹ • (v (seq n) • j (seq n))) =ᶠ[atTop]
            fun n ↦ j (seq n) := by
          filter_upwards [hc_lim.eventually (lt_mem_nhds hc_pos)] with n hn
          rw [smul_smul, inv_mul_cancel₀ hn.ne', one_smul]
        exact (hinv_lim.smul hg_lim).congr' hev
      have hd₁_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ l ≥ N, d₁ (seq k) (seq l) < ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hj_lim.cauchySeq ε hε
        refine ⟨N, fun k hk l hl ↦ ?_⟩
        rw [← compatKuratowski_norm_sub d₁ x₀ (seq k) (seq l), ← dist_eq_norm]
        exact hN k hk l hl
      exact (isComplete_iff_seq d₁).mp hd₁_comp seq hd₁_cauchy
  exact ⟨w, hw_comp, hw_res⟩

/-- **Bacon's complete-metric extension**: when `X` is completely metrizable and `A ⊆ X` is closed,
every complete compatible metric on `A` extends to a complete compatible metric on `X`. -/
theorem exists_isComplete_restrict_eq_of_isClosed {X : Type u} [TopologicalSpace X]
    [IsCompletelyMetrizableSpace X] {A : Set X} (hA : IsClosed A)
    {m : CompatibleMetric A} (hm : m.IsComplete) :
    ∃ w : CompatibleMetric X, w.IsComplete ∧ w.restrict A = m := by
  by_cases hA_ne : A.Nonempty
  · exact exists_isComplete_restrict_eq_of_isClosed_nonempty hA hA_ne hm
  · obtain ⟨dc, hdc⟩ := exists_complete_compatibleMetric X
    exact ⟨dc, hdc, ext_iff'.mpr fun a _ ↦ (hA_ne ⟨a.val, a.property⟩).elim⟩

end MetricExtension

end CompatibleMetric

end PaperLib.TopologicalSpace

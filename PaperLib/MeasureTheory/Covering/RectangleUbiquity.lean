module

public import PaperLib.MeasureTheory.Covering.LocalDoublingDensity
public import PaperLib.Probability.Independence.BorelCantelli

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Local Ubiquity of Axis-Aligned Rectangles and Full-Measure Limsup Theorems

Axis-aligned open and closed rectangles in `Fin d → ℝ`, rectangle `limsup` sets, `c`-regular
side-length sequences, local rectangle ubiquity on `[0, 1]^d` (including equivalence between
`L^\infty` and Euclidean `L^2` balls), almost-cover congruent rectangle packings inside
finite-measure open sets, and the Kleinbock–Wang full-measure theorem for shrinking targets of
axis-aligned rectangles.

## Main declarations

- `MeasureTheory.openAxisRect`, `MeasureTheory.openAxisRect_def`,
  `MeasureTheory.mem_openAxisRect_iff`, `MeasureTheory.closedAxisRect`,
  `MeasureTheory.closedAxisRect_def`, `MeasureTheory.mem_closedAxisRect_iff`,
  `MeasureTheory.openAxisRect_subset_closedAxisRect`, `MeasureTheory.isOpen_openAxisRect`,
  `MeasureTheory.isClosed_closedAxisRect`, `MeasureTheory.measurableSet_openAxisRect`,
  `MeasureTheory.measurableSet_closedAxisRect`, `MeasureTheory.volume_openAxisRect`,
  `MeasureTheory.volume_real_openAxisRect`
- `MeasureTheory.rectLimsup`, `MeasureTheory.rectLimsup_def`, `MeasureTheory.mem_rectLimsup_iff`,
  `MeasureTheory.measurableSet_rectLimsup`
- `MeasureTheory.IsSeqCRegular`, `MeasureTheory.isSeqCRegular_def`,
  `MeasureTheory.isSeqCRegular_iff`, `MeasureTheory.IsSeqCRegular.le_pow_mul_of_step`,
  `MeasureTheory.IsSeqCRegular.exists_geometric_decay`
- `MeasureTheory.IsLocallyUbiquitousRect`, `MeasureTheory.isLocallyUbiquitousRect_def`,
  `MeasureTheory.isLocallyUbiquitousRect_iff`,
  `MeasureTheory.isLocallyUbiquitousRect_iff_volume_real`,
  `MeasureTheory.isLocallyUbiquitousRect_iff_euclideanBall`
- `MeasureTheory.exists_disjoint_openAxisRect_packing_of_open`,
  `MeasureTheory.isLocallyDoublingOn_volume_Icc_pi`,
  `MeasureTheory.volume_inter_rectLimsup_eq_one_of_eventually_antitone`,
  `MeasureTheory.volume_inter_rectLimsup_eq_one`, `MeasureTheory.volume_ball_inter_rectLimsup_eq`
- `MeasureTheory.isSeqCRegular_geometric`, `MeasureTheory.not_isSeqCRegular_const_one`,
  `MeasureTheory.isLocallyUbiquitousRect_Icc`, `MeasureTheory.not_isLocallyUbiquitousRect_empty`,
  `MeasureTheory.volume_inter_rectLimsup_eq_zero_of_summable_witness`

## References

* Gerardo González Robert, Mumtaz Hussain, Nikita Shulga, Benjamin Ward, *Approximation by
  uniformly distributed sequences*, arXiv:2507.06583 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Axis-Aligned Rectangles and Limsup Sets -/

section AxisRectangles

variable {d : ℕ}

/-- Open axis-aligned rectangle in `Fin d → ℝ` centered at `c` with half-side-lengths `r`. -/
@[expose]
def openAxisRect (c r : Fin d → ℝ) : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, |x i - c i| < r i}

/-- Definitional unfolding of `MeasureTheory.openAxisRect`. -/
theorem openAxisRect_def (c r : Fin d → ℝ) :
    openAxisRect c r = {x : Fin d → ℝ | ∀ i, |x i - c i| < r i} := rfl

/-- Coordinatewise membership characterization for `MeasureTheory.openAxisRect`. -/
@[simp, grind =]
theorem mem_openAxisRect_iff {c r x : Fin d → ℝ} :
    x ∈ openAxisRect c r ↔ ∀ i, |x i - c i| < r i := Iff.rfl

/-- Closed axis-aligned rectangle in `Fin d → ℝ` centered at `c` with half-side-lengths `r`. -/
@[expose]
def closedAxisRect (c r : Fin d → ℝ) : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, |x i - c i| ≤ r i}

/-- Definitional unfolding of `MeasureTheory.closedAxisRect`. -/
theorem closedAxisRect_def (c r : Fin d → ℝ) :
    closedAxisRect c r = {x : Fin d → ℝ | ∀ i, |x i - c i| ≤ r i} := rfl

/-- Coordinatewise membership characterization for `MeasureTheory.closedAxisRect`. -/
@[simp, grind =]
theorem mem_closedAxisRect_iff {c r x : Fin d → ℝ} :
    x ∈ closedAxisRect c r ↔ ∀ i, |x i - c i| ≤ r i := Iff.rfl

/-- Expressing `openAxisRect c r` as the coordinatewise product of open intervals. -/
theorem openAxisRect_eq_univ_pi (c r : Fin d → ℝ) :
    openAxisRect c r = Set.univ.pi fun i ↦ Set.Ioo (c i - r i) (c i + r i) := by
  ext x; simp only [mem_openAxisRect_iff, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo,
    abs_lt]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Expressing `closedAxisRect c r` as the order interval `Set.Icc (c - r) (c + r)`. -/
theorem closedAxisRect_eq_Icc (c r : Fin d → ℝ) :
    closedAxisRect c r = Set.Icc (c - r) (c + r) := by
  ext x; simp only [mem_closedAxisRect_iff, Set.mem_Icc, Pi.le_def, Pi.sub_apply, Pi.add_apply,
    abs_le]
  exact ⟨fun h ↦ ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩,
    fun ⟨h1, h2⟩ i ↦ ⟨by linarith [h1 i], by linarith [h2 i]⟩⟩

/-- Every open axis-aligned rectangle is contained in the corresponding closed rectangle. -/
theorem openAxisRect_subset_closedAxisRect (c r : Fin d → ℝ) :
    openAxisRect c r ⊆ closedAxisRect c r := fun _ hx i ↦ (hx i).le

/-- Monotonicity of `openAxisRect` in the half-side-length vector `r`. -/
theorem openAxisRect_mono {r₁ r₂ : Fin d → ℝ} (c : Fin d → ℝ) (hr : ∀ i, r₁ i ≤ r₂ i) :
    openAxisRect c r₁ ⊆ openAxisRect c r₂ := fun _ hx i ↦ (hx i).trans_le (hr i)

/-- Monotonicity of `closedAxisRect` in the half-side-length vector `r`. -/
theorem closedAxisRect_mono {r₁ r₂ : Fin d → ℝ} (c : Fin d → ℝ) (hr : ∀ i, r₁ i ≤ r₂ i) :
    closedAxisRect c r₁ ⊆ closedAxisRect c r₂ := fun _ hx i ↦ (hx i).trans (hr i)

/-- Strict inclusion of a closed axis-aligned rectangle inside an open one when `r₁ < r₂`. -/
theorem closedAxisRect_subset_openAxisRect {r₁ r₂ : Fin d → ℝ} (c : Fin d → ℝ)
    (hr : ∀ i, r₁ i < r₂ i) :
    closedAxisRect c r₁ ⊆ openAxisRect c r₂ := fun _ hx i ↦ (hx i).trans_lt (hr i)

/-- An open axis-aligned rectangle with positive half-side-lengths contains its center. -/
theorem self_mem_openAxisRect {c r : Fin d → ℝ} (hr : ∀ i, 0 < r i) :
    c ∈ openAxisRect c r := fun i ↦ by simp [hr i]

/-- A closed axis-aligned rectangle with nonnegative half-side-lengths contains its center. -/
theorem self_mem_closedAxisRect {c r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) :
    c ∈ closedAxisRect c r := fun i ↦ by simp [hr i]

/-- Every open axis-aligned rectangle is an open subset of `Fin d → ℝ`. -/
theorem isOpen_openAxisRect (c r : Fin d → ℝ) : IsOpen (openAxisRect c r) := by
  rw [openAxisRect_eq_univ_pi]; exact isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

/-- Every closed axis-aligned rectangle is a closed subset of `Fin d → ℝ`. -/
theorem isClosed_closedAxisRect (c r : Fin d → ℝ) : IsClosed (closedAxisRect c r) := by
  rw [closedAxisRect_eq_Icc]; exact isClosed_Icc

/-- Every open axis-aligned rectangle is Borel measurable. -/
theorem measurableSet_openAxisRect (c r : Fin d → ℝ) : MeasurableSet (openAxisRect c r) :=
  (isOpen_openAxisRect c r).measurableSet

/-- Every closed axis-aligned rectangle is Borel measurable. -/
theorem measurableSet_closedAxisRect (c r : Fin d → ℝ) : MeasurableSet (closedAxisRect c r) :=
  (isClosed_closedAxisRect c r).measurableSet

/-- An open `L^\infty` metric ball on `Fin d → ℝ` is an open axis-aligned cube. -/
theorem ball_eq_openAxisRect (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    Metric.ball c r = openAxisRect c (fun _ ↦ r) := by
  ext x; simp [Metric.mem_ball, dist_pi_lt_iff hr, Real.dist_eq]

/-- Lebesgue measure of an open axis-aligned rectangle with nonnegative half-side-lengths:
`volume (openAxisRect c r) = ENNReal.ofReal (2 ^ d * ∏ i, r i)`. -/
theorem volume_openAxisRect (c : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) :
    volume (openAxisRect c r) = ENNReal.ofReal (2 ^ d * ∏ i : Fin d, r i) := by
  rw [openAxisRect_eq_univ_pi, Real.volume_pi_Ioo]
  simp_rw [show ∀ i : Fin d, c i + r i - (c i - r i) = 2 * r i from fun _ ↦ by ring]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ mul_nonneg zero_le_two (hr i)),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Real Lebesgue measure of an open axis-aligned rectangle with nonnegative half-side-lengths:
`volume.real (openAxisRect c r) = 2 ^ d * ∏ i, r i`. -/
theorem volume_real_openAxisRect (c : Fin d → ℝ) {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) :
    volume.real (openAxisRect c r) = 2 ^ d * ∏ i : Fin d, r i := by
  rw [measureReal_def, volume_openAxisRect c hr,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg zero_le_two d)
      (Finset.prod_nonneg fun i _ ↦ hr i))]

/-- Every open axis-aligned rectangle has finite Lebesgue measure. -/
theorem volume_openAxisRect_lt_top (c r : Fin d → ℝ) : volume (openAxisRect c r) < ⊤ := by
  rw [openAxisRect_eq_univ_pi, Real.volume_pi_Ioo]
  exact ENNReal.prod_lt_top fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Limsup set `limsup_{k → ∞} ⋃_{c ∈ J_k} openAxisRect c (ψ_k)` of axis-aligned rectangles. -/
@[expose]
def rectLimsup (J : ℕ → Set (Fin d → ℝ)) (ψ : ℕ → Fin d → ℝ) : Set (Fin d → ℝ) :=
  Filter.limsup (fun k : ℕ ↦ ⋃ c ∈ J k, openAxisRect c (ψ k)) Filter.atTop

/-- Definitional unfolding of `MeasureTheory.rectLimsup`. -/
theorem rectLimsup_def (J : ℕ → Set (Fin d → ℝ)) (ψ : ℕ → Fin d → ℝ) :
    rectLimsup J ψ =
      Filter.limsup (fun k : ℕ ↦ ⋃ c ∈ J k, openAxisRect c (ψ k)) Filter.atTop := rfl

/-- Frequently-in-stage membership characterization for `MeasureTheory.rectLimsup`. -/
theorem mem_rectLimsup_iff {J : ℕ → Set (Fin d → ℝ)} {ψ : ℕ → Fin d → ℝ} {x : Fin d → ℝ} :
    x ∈ rectLimsup J ψ ↔ ∃ᶠ k in Filter.atTop, ∃ c ∈ J k, x ∈ openAxisRect c (ψ k) := by
  simp [rectLimsup_def, mem_limsup_iff_frequently_mem]

/-- `rectLimsup J ψ` is always Borel measurable, with no countability or measurability assumption
on `J k`, because each stage union `⋃ c ∈ J k, openAxisRect c (ψ k)` is open. -/
theorem measurableSet_rectLimsup (J : ℕ → Set (Fin d → ℝ)) (ψ : ℕ → Fin d → ℝ) :
    MeasurableSet (rectLimsup J ψ) := by
  rw [rectLimsup_def, limsup_eq_iInf_iSup_of_nat]
  simp only [iInf_eq_iInter, iSup_eq_iUnion]
  exact MeasurableSet.iInter fun _ ↦ (isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
    isOpen_biUnion fun c _ ↦ isOpen_openAxisRect c (ψ k)).measurableSet

end AxisRectangles

/-! ### `c`-Regular Sequences and Local Rectangle Ubiquity on `[0, 1]^d` -/

section Ubiquity

variable {d : ℕ}

/-- A sequence of side-length vectors `ρ : ℕ → Fin d → ℝ` is *`c`-regular* if `0 < c < 1` and
eventually `ρ (k + 1) i ≤ c * ρ k i` for every coordinate `i : Fin d`. -/
@[expose]
def IsSeqCRegular (c : ℝ) (ρ : ℕ → Fin d → ℝ) : Prop :=
  0 < c ∧ c < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin d, ρ (k + 1) i ≤ c * ρ k i

/-- Definitional unfolding of `MeasureTheory.IsSeqCRegular`. -/
theorem isSeqCRegular_def (c : ℝ) (ρ : ℕ → Fin d → ℝ) :
    IsSeqCRegular c ρ =
      (0 < c ∧ c < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin d, ρ (k + 1) i ≤ c * ρ k i) := rfl

/-- Characterization of `MeasureTheory.IsSeqCRegular`. -/
theorem isSeqCRegular_iff {c : ℝ} {ρ : ℕ → Fin d → ℝ} :
    IsSeqCRegular c ρ ↔
      0 < c ∧ c < 1 ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin d, ρ (k + 1) i ≤ c * ρ k i := Iff.rfl

/-- Iterated geometric contraction along a `c`-regular sequence: if `ρ (m + 1) i ≤ c * ρ m i` for
all `m ≥ k₀` with `0 ≤ c`, then `ρ k i ≤ c ^ (k - j) * ρ j i` for all `k₀ ≤ j ≤ k`. -/
theorem IsSeqCRegular.le_pow_mul_of_step {c : ℝ} {ρ : ℕ → Fin d → ℝ} (hc : 0 ≤ c) {k₀ : ℕ}
    (hstep : ∀ k ≥ k₀, ∀ i : Fin d, ρ (k + 1) i ≤ c * ρ k i) {j k : ℕ}
    (hj : k₀ ≤ j) (hjk : j ≤ k) (i : Fin d) :
    ρ k i ≤ c ^ (k - j) * ρ j i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk; clear hjk; rw [Nat.add_sub_cancel_left]
  induction m with
  | zero => simp
  | succ m ih =>
    calc ρ (j + (m + 1)) i = ρ ((j + m) + 1) i := by ring_nf
      _ ≤ c * ρ (j + m) i := hstep (j + m) (by omega) i
      _ ≤ c * (c ^ m * ρ j i) := mul_le_mul_of_nonneg_left ih hc
      _ = c ^ (m + 1) * ρ j i := by rw [← mul_assoc, ← pow_succ']

/-- Existential geometric decay bound extracted from `MeasureTheory.IsSeqCRegular`. -/
theorem IsSeqCRegular.exists_geometric_decay {c : ℝ} {ρ : ℕ → Fin d → ℝ} (h : IsSeqCRegular c ρ) :
    ∃ k₀ : ℕ, ∀ ⦃j k : ℕ⦄, k₀ ≤ j → j ≤ k → ∀ i : Fin d, ρ k i ≤ c ^ (k - j) * ρ j i := by
  obtain ⟨hc0, _, k₀, hstep⟩ := h
  exact ⟨k₀, fun _ _ hj hjk i ↦ IsSeqCRegular.le_pow_mul_of_step hc0.le hstep hj hjk i⟩

/-- A sequence of center sets `J : ℕ → Set (Fin d → ℝ)` is *locally ubiquitous with respect to
rectangle radii `ρ`* on `[0, 1]^d` if there exists `c > 0` such that for every open ball
`B(x₀, r) ⊆ [0, 1]^d` (`x₀ ∈ [0, 1]^d`, `r > 0`), eventually `⋃ y ∈ J k, openAxisRect y (ρ k)`
occupies at least a fraction `c` of `volume (B(x₀, r))`. -/
@[expose]
def IsLocallyUbiquitousRect (J : ℕ → Set (Fin d → ℝ)) (ρ : ℕ → Fin d → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r : ℝ, 0 < r →
    Metric.ball x₀ r ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
    ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x₀ r) ≤
      volume (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k))

/-- Definitional unfolding of `MeasureTheory.IsLocallyUbiquitousRect`. -/
theorem isLocallyUbiquitousRect_def (J : ℕ → Set (Fin d → ℝ)) (ρ : ℕ → Fin d → ℝ) :
    IsLocallyUbiquitousRect J ρ =
      (∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r : ℝ, 0 < r →
        Metric.ball x₀ r ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
        ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x₀ r) ≤
          volume (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k))) := rfl

/-- Characterization of `MeasureTheory.IsLocallyUbiquitousRect`. -/
theorem isLocallyUbiquitousRect_iff {J : ℕ → Set (Fin d → ℝ)} {ρ : ℕ → Fin d → ℝ} :
    IsLocallyUbiquitousRect J ρ ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r : ℝ, 0 < r →
        Metric.ball x₀ r ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
        ∀ᶠ k in Filter.atTop, ENNReal.ofReal c * volume (Metric.ball x₀ r) ≤
          volume (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k)) := Iff.rfl

/-- Equivalence of `MeasureTheory.IsLocallyUbiquitousRect` with its `volume.real` formulation. -/
theorem isLocallyUbiquitousRect_iff_volume_real {J : ℕ → Set (Fin d → ℝ)} {ρ : ℕ → Fin d → ℝ} :
    IsLocallyUbiquitousRect J ρ ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r : ℝ, 0 < r →
        Metric.ball x₀ r ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
        ∀ᶠ k in Filter.atTop, c * volume.real (Metric.ball x₀ r) ≤
          volume.real (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k)) := by
  refine exists_congr fun c ↦ and_congr_right fun hc ↦
    forall₂_congr fun x₀ _ ↦ forall₂_congr fun r hr ↦ imp_congr_right fun _ ↦
      eventually_congr (Eventually.of_forall fun k ↦ ?_)
  have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := by
    rw [Real.volume_pi_ball x₀ hr]; exact ENNReal.ofReal_ne_top
  have hI_fin : volume (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k)) ≠ ⊤ :=
    ne_top_of_le_ne_top hB_fin (measure_mono inter_subset_left)
  rw [← ENNReal.ofReal_le_ofReal_iff measureReal_nonneg, ENNReal.ofReal_mul hc.le,
    measureReal_def, measureReal_def, ENNReal.ofReal_toReal hB_fin, ENNReal.ofReal_toReal hI_fin]

/-- Equivalence of `IsLocallyUbiquitousRect` (`L^\infty` balls) with Euclidean `L^2` open balls
`{x : Fin d → ℝ | √(∑ i, (x i - x₀ i)^2) < r} ⊆ [0, 1]^d`, proved by inscribing `L^\infty` balls
of radius `r / √(max d 1)` inside `L^2` balls and `L^2` balls inside `L^\infty` balls. -/
theorem isLocallyUbiquitousRect_iff_euclideanBall {J : ℕ → Set (Fin d → ℝ)} {ρ : ℕ → Fin d → ℝ} :
    IsLocallyUbiquitousRect J ρ ↔
      ∃ c : ℝ, 0 < c ∧ ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r : ℝ, 0 < r →
        {x : Fin d → ℝ | √(∑ i : Fin d, (x i - x₀ i) ^ 2) < r} ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
        ∀ᶠ k in Filter.atTop,
          ENNReal.ofReal c * volume {x : Fin d → ℝ | √(∑ i : Fin d, (x i - x₀ i) ^ 2) < r} ≤
            volume ({x : Fin d → ℝ | √(∑ i : Fin d, (x i - x₀ i) ^ 2) < r} ∩
              ⋃ y ∈ J k, openAxisRect y (ρ k)) := by
  let B₂ (x₀ : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
    {x : Fin d → ℝ | √(∑ i : Fin d, (x i - x₀ i) ^ 2) < r}
  have hB₂_pre (x₀ : Fin d → ℝ) (r : ℝ) : B₂ x₀ r =
      (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' Metric.ball (WithLp.toLp 2 x₀) r := by
    ext x; simp [B₂, Metric.mem_ball, EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  let ω_d : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_lt : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hω_pos : 0 < ω_d :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' hω_lt.ne
  have hvol_B₂ (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
      volume (B₂ x₀ r) = ENNReal.ofReal (ω_d * r ^ d) := by
    rw [hB₂_pre, (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      Metric.isOpen_ball.measurableSet.nullMeasurableSet]
    by_cases hd : d = 0
    · subst hd
      have h_eq : Metric.ball (WithLp.toLp 2 x₀) r =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 0)) 1 := by
        ext z; simp [Subsingleton.elim z 0, Subsingleton.elim (WithLp.toLp 2 x₀) 0, hr]
      rw [h_eq, pow_zero, mul_one]; exact (ofReal_measureReal (h := hω_lt.ne)).symm
    · have : NeZero d := ⟨hd⟩
      rw [Measure.addHaar_ball volume (WithLp.toLp 2 x₀) hr.le, finrank_euclideanSpace_fin,
        mul_comm, ENNReal.ofReal_mul hω_pos.le]
      congr 1; exact (ofReal_measureReal (h := hω_lt.ne)).symm
  let M : ℝ := √(max (d : ℝ) 1)
  have hM_pos : 0 < M := zero_lt_one.trans_le (Real.one_le_sqrt.mpr (le_max_right _ _))
  have hM_sq : M ^ 2 = max (d : ℝ) 1 := Real.sq_sqrt (by positivity)
  have h_inf_sub_L2 (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
      Metric.ball x₀ (r / M) ⊆ B₂ x₀ r := fun x hx ↦ by
    have hcoord : ∀ i : Fin d, (x i - x₀ i) ^ 2 < (r / M) ^ 2 := fun i ↦ by
      have hi : |x i - x₀ i| < r / M := by
        simpa [Real.dist_eq] using (dist_pi_lt_iff (div_pos hr hM_pos)).mp (Metric.mem_ball.mp hx) i
      exact sq_lt_sq.mpr (by rwa [abs_of_pos (div_pos hr hM_pos)])
    by_cases hd : d = 0
    · subst hd; simp [B₂, hr]
    · obtain ⟨i₀⟩ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
      have hsum_lt :=
        Finset.sum_lt_sum (fun i _ ↦ (hcoord i).le) ⟨i₀, Finset.mem_univ i₀, hcoord i₀⟩
      have hsum_le : ∑ _i : Fin d, (r / M) ^ 2 ≤ r ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        calc (d : ℝ) * (r / M) ^ 2 ≤ M ^ 2 * (r / M) ^ 2 := by
              rw [hM_sq]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
          _ = r ^ 2 := by field_simp [hM_pos.ne']
      exact (Real.sqrt_lt' hr).mpr (hsum_lt.trans_le hsum_le)
  have h_L2_sub_inf (x₀ : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
      B₂ x₀ r ⊆ Metric.ball x₀ r := fun x hx ↦ by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]; intro i; rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq ((Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x₀ j))
      (Finset.mem_univ i)).trans_lt ((Real.sqrt_lt' hr).mp hx)) hr.le
  constructor
  · rintro ⟨c, hc, hubiq⟩
    let c' : ℝ := c * (2 / M) ^ d / ω_d
    have hc' : 0 < c' := by positivity
    refine ⟨c', hc', fun x₀ hx₀ r hr hsub ↦ ?_⟩
    have hrM : 0 < r / M := div_pos hr hM_pos
    filter_upwards [hubiq x₀ hx₀ (r / M) hrM ((h_inf_sub_L2 x₀ hr).trans hsub)] with k hk
    have halg : c' * (ω_d * r ^ d) = c * (2 * (r / M)) ^ d := by
      dsimp [c']; field_simp [hω_pos.ne', hM_pos.ne']; ring
    calc ENNReal.ofReal c' * volume (B₂ x₀ r)
        = ENNReal.ofReal (c * (2 * (r / M)) ^ d) := by
          rw [hvol_B₂ x₀ hr, ← ENNReal.ofReal_mul hc'.le, halg]
      _ = ENNReal.ofReal c * volume (Metric.ball x₀ (r / M)) := by
          rw [ENNReal.ofReal_mul hc.le, Real.volume_pi_ball x₀ hrM, Fintype.card_fin]
      _ ≤ volume (B₂ x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k)) :=
          hk.trans (measure_mono (inter_subset_inter_left _ (h_inf_sub_L2 x₀ hr)))
  · rintro ⟨c, hc, hubiq⟩
    let c' : ℝ := c * ω_d / 2 ^ d
    have hc' : 0 < c' := by positivity
    refine ⟨c', hc', fun x₀ hx₀ r hr hsub ↦ ?_⟩
    filter_upwards [hubiq x₀ hx₀ r hr ((h_L2_sub_inf x₀ hr).trans hsub)] with k hk
    have halg : c' * (2 * r) ^ d = c * (ω_d * r ^ d) := by dsimp [c']; field_simp; ring
    calc ENNReal.ofReal c' * volume (Metric.ball x₀ r)
        = ENNReal.ofReal (c * (ω_d * r ^ d)) := by
          rw [Real.volume_pi_ball x₀ hr, Fintype.card_fin, ← ENNReal.ofReal_mul hc'.le, halg]
      _ = ENNReal.ofReal c * volume (B₂ x₀ r) := by rw [ENNReal.ofReal_mul hc.le, hvol_B₂ x₀ hr]
      _ ≤ volume (Metric.ball x₀ r ∩ ⋃ y ∈ J k, openAxisRect y (ρ k)) :=
          hk.trans (measure_mono (inter_subset_inter_left _ (h_L2_sub_inf x₀ hr)))

end Ubiquity

/-! ### Almost-Cover Congruent Rectangle Packing Inside Open Sets -/

section Packing

variable {d : ℕ}

/-- **Almost-cover congruent rectangle packing**: for any open set `U ⊆ (Fin d → ℝ)` of finite
Lebesgue measure and any `ε > 0`, there exists `δ > 0` such that for every half-side-length vector
`r` with `0 < r i < δ`, there is a finite family `C` of centers whose open rectangles
`openAxisRect y r` (`y ∈ C`) are pairwise disjoint, whose closed rectangles `closedAxisRect y r`
lie in `U`, and whose total volume is at least `(1 - ε) * volume.real U`. -/
theorem exists_disjoint_openAxisRect_packing_of_open {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (hU_fin : volume U < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r : Fin d → ℝ, (∀ i, 0 < r i ∧ r i < δ) →
      ∃ C : Finset (Fin d → ℝ),
        (C : Set (Fin d → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y r) ∧
        (∀ y ∈ C, closedAxisRect y r ⊆ U) ∧
        (1 - ε) * volume.real U ≤ ∑ y ∈ C, volume.real (openAxisRect y r) := by
  classical
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, zero_lt_one, fun _ _ ↦ ⟨∅, by simp, by simp, ?_⟩⟩
    simpa using mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg
  push Not at hε1
  by_cases hU0 : volume U = 0
  · exact ⟨1, zero_lt_one, fun _ _ ↦ ⟨∅, by simp, by simp, by simp [measureReal_def, hU0]⟩⟩
  have hU_pos : 0 < volume.real U := ENNReal.toReal_pos hU0 hU_fin.ne
  have htarget_lt : ENNReal.ofReal ((1 - ε) * volume.real U) < volume U := by
    rw [← ofReal_measureReal (h := hU_fin.ne)]
    exact (ENNReal.ofReal_lt_ofReal_iff hU_pos).mpr (by nlinarith)
  obtain ⟨K, hKU, hK_comp, hK_gt⟩ :=
    hU.measurableSet.exists_lt_isCompact_of_ne_top hU_fin.ne htarget_lt
  obtain ⟨η, hη_pos, hK_thick⟩ := hK_comp.exists_thickening_subset_open hU hKU
  obtain ⟨R, hKR⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨η / 2, half_pos hη_pos, fun r hr ↦ ?_⟩
  have hr_pos : ∀ i, 0 < r i := fun i ↦ (hr i).1
  have hr_lt : ∀ i, r i < η / 2 := fun i ↦ (hr i).2
  let center : (Fin d → ℤ) → (Fin d → ℝ) := fun z i ↦ (2 * (z i : ℝ) + 1) * r i
  have hcenter_inj : Function.Injective center := fun z₁ z₂ hz ↦ by
    ext i; apply Int.cast_injective (α := ℝ)
    linarith [mul_right_cancel₀ (hr_pos i).ne' (congr_fun hz i)]
  have hopen_disj : Pairwise fun z₁ z₂ : Fin d → ℤ ↦
      Disjoint (openAxisRect (center z₁) r) (openAxisRect (center z₂) r) := by
    intro z₁ z₂ hne; rw [Set.disjoint_left]; intro x hx₁ hx₂; apply hne; ext i
    have h₁ := abs_lt.mp (hx₁ i); have h₂ := abs_lt.mp (hx₂ i)
    have hlo : (-1 : ℤ) < z₁ i - z₂ i := Int.cast_lt (R := ℝ).mp
      (by push_cast; nlinarith [h₁.1, h₂.2, hr_pos i])
    have hhi : z₁ i - z₂ i < (1 : ℤ) := Int.cast_lt (R := ℝ).mp
      (by push_cast; nlinarith [h₁.2, h₂.1, hr_pos i])
    omega
  let M_coord : Fin d → ℕ := fun i ↦ ⌈(max R 0 + r i) / (2 * r i)⌉₊ + 1
  let boxZ : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.Icc (-(M_coord i : ℤ)) (M_coord i : ℤ)
  let goodZ : Finset (Fin d → ℤ) :=
    boxZ.filter fun z ↦ (closedAxisRect (center z) r ∩ K).Nonempty
  have hmem_boxZ : ∀ z : Fin d → ℤ, (closedAxisRect (center z) r ∩ K).Nonempty → z ∈ boxZ := by
    intro z ⟨x, hx_rect, hxK⟩; rw [Fintype.mem_piFinset]; intro i
    have hx_norm : |x i| ≤ max R 0 := by
      have hi := (dist_le_pi_dist x 0 i).trans (Metric.mem_closedBall.mp (hKR hxK))
      rw [Real.dist_eq, Pi.zero_apply, sub_zero] at hi; exact hi.trans (le_max_left R 0)
    have hxz := abs_le.mp (hx_rect i); rw [abs_le] at hx_norm
    have h2r : 0 < 2 * r i := by linarith [hr_pos i]
    have hbound : ((M_coord i : ℕ) : ℝ) * (2 * r i) ≥ max R 0 + 3 * r i := by
      have hmul := (div_le_iff₀ h2r).mp (Nat.le_ceil ((max R 0 + r i) / (2 * r i)))
      dsimp only [M_coord]; push_cast; linarith [hr_pos i]
    rw [Finset.mem_Icc]
    exact ⟨Int.cast_le (R := ℝ).mp (by push_cast; nlinarith [hx_norm.1, hxz.2, hr_pos i, hbound]),
      Int.cast_le (R := ℝ).mp (by push_cast; nlinarith [hx_norm.2, hxz.1, hr_pos i, hbound])⟩
  have hK_cov : K ⊆ ⋃ z ∈ goodZ, closedAxisRect (center z) r := fun x hxK ↦ by
    let z : Fin d → ℤ := fun i ↦ ⌊x i / (2 * r i)⌋
    have hxz : x ∈ closedAxisRect (center z) r := fun i ↦ by
      have h2r : 0 < 2 * r i := by linarith [hr_pos i]
      have hfl₁ := (le_div_iff₀ h2r).mp (Int.floor_le (x i / (2 * r i)))
      have hfl₂ := (div_le_iff₀ h2r).mp (Int.lt_floor_add_one (x i / (2 * r i))).le
      rw [abs_le]; dsimp only [center]; constructor <;> linarith
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hmem_boxZ z ⟨x, hxz, hxK⟩, ⟨x, hxz, hxK⟩⟩) hxz
  have hclosed_sub_U : ∀ z ∈ goodZ, closedAxisRect (center z) r ⊆ U := by
    intro z hz y hy; obtain ⟨_, x, hx_rect, hxK⟩ := Finset.mem_filter.mp hz
    refine hK_thick (Metric.mem_thickening_iff.mpr ⟨x, hxK, (dist_pi_lt_iff hη_pos).mpr fun i ↦ ?_⟩)
    have hyz := abs_le.mp (hy i); have hxz := abs_le.mp (hx_rect i)
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hr_lt i]
  have hae_eq : ∀ z : Fin d → ℤ,
      (openAxisRect (center z) r : Set (Fin d → ℝ)) =ᵐ[volume] closedAxisRect (center z) r := by
    intro z; rw [openAxisRect_eq_univ_pi, closedAxisRect_eq_Icc]
    exact Measure.univ_pi_Ioo_ae_eq_Icc (f := center z - r) (g := center z + r)
  refine ⟨goodZ.image center, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]; intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨z₁, _, rfl⟩ := (Set.mem_image _ _ _).mp hy₁
    obtain ⟨z₂, _, rfl⟩ := (Set.mem_image _ _ _).mp hy₂
    exact hopen_disj fun h ↦ hne (congrArg center h)
  · intro y hy; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hclosed_sub_U z hz
  · have hsum_eq : ∑ y ∈ goodZ.image center, volume.real (openAxisRect y r) =
        volume.real (⋃ z ∈ goodZ, closedAxisRect (center z) r) := by
      rw [Finset.sum_image fun _ _ _ _ h ↦ hcenter_inj h,
        ← measureReal_biUnion_finset (fun _ _ _ _ hne ↦ hopen_disj hne)
          (fun _ _ ↦ measurableSet_openAxisRect _ _)
          (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
        measureReal_def, measureReal_def]
      exact congrArg ENNReal.toReal
        (measure_congr (EventuallyEqSet.biUnion goodZ.finite_toSet fun z _ ↦ hae_eq z))
    rw [hsum_eq]
    have h_union_fin : volume (⋃ z ∈ goodZ, closedAxisRect (center z) r) ≠ ⊤ :=
      ne_top_of_le_ne_top hU_fin.ne (measure_mono (iUnion₂_subset hclosed_sub_U))
    exact (ENNReal.ofReal_le_iff_le_toReal h_union_fin).mp (hK_gt.le.trans (measure_mono hK_cov))

end Packing

/-! ### Kleinbock–Wang Full-Measure Theorem for Axis-Aligned Rectangles -/

section KleinbockWang

variable {d : ℕ}

private lemma exists_subball_subset_ball_inter_Icc {x : Fin d → ℝ}
    (hx : x ∈ Set.Icc (0 : Fin d → ℝ) 1) {r : ℝ} (hr : 0 < r) (hle : r ≤ 1) :
    ∃ y ∈ Set.Icc (0 : Fin d → ℝ) 1,
      Metric.ball y (r / 4) ⊆ Metric.ball x r ∩ Set.Icc (0 : Fin d → ℝ) 1 := by
  let y : Fin d → ℝ := fun i ↦ if x i ≤ 1 / 2 then x i + r / 4 else x i - r / 4
  have hyK : y ∈ Set.Icc (0 : Fin d → ℝ) 1 := ⟨fun i ↦ by
    have hx0 : 0 ≤ x i := hx.1 i; change 0 ≤ y i; dsimp only [y]; split_ifs <;> linarith,
    fun i ↦ by
    have hx1 : x i ≤ 1 := hx.2 i; change y i ≤ 1; dsimp only [y]; split_ifs <;> linarith⟩
  refine ⟨y, hyK, fun z hz ↦ ?_⟩
  have hzy : ∀ i : Fin d, |z i - y i| < r / 4 := fun i ↦ by
    simpa [Real.dist_eq] using (dist_pi_lt_iff (by positivity)).mp (Metric.mem_ball.mp hz) i
  refine ⟨Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i ↦ ?_), fun i ↦ ?_, fun i ↦ ?_⟩
  · have hi := abs_lt.mp (hzy i); rw [Real.dist_eq, abs_lt]
    dsimp only [y] at hi; split_ifs at hi <;> constructor <;> linarith
  · have hi := abs_lt.mp (hzy i); have hx0 : 0 ≤ x i := hx.1 i
    change 0 ≤ z i; dsimp only [y] at hi; split_ifs at hi <;> linarith
  · have hi := abs_lt.mp (hzy i); have hx1 : x i ≤ 1 := hx.2 i
    change z i ≤ 1; dsimp only [y] at hi; split_ifs at hi <;> linarith

/-- Lebesgue measure restricted to the unit cube `Set.Icc (0 : Fin d → ℝ) 1` is locally doubling
on `Set.Icc (0 : Fin d → ℝ) 1` with constant `8 ^ d`. -/
theorem isLocallyDoublingOn_volume_Icc_pi (d : ℕ) :
    IsLocallyDoublingOn ((volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1))
      (Set.Icc (0 : Fin d → ℝ) 1) := by
  refine ⟨8 ^ d, by positivity, fun x hx ↦ ⟨1, zero_lt_one, fun r hr hle ↦ ?_⟩⟩
  have h2r : 0 < 2 * r := by linarith
  have hup : ((volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball x (2 * r)) ≤
      ENNReal.ofReal ((4 * r) ^ d) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact (measure_mono inter_subset_left).trans
      (by rw [Real.volume_pi_ball x h2r, Fintype.card_fin]; ring_nf; rfl)
  obtain ⟨y, _, hy_sub⟩ := exists_subball_subset_ball_inter_Icc hx hr hle
  have hlow : ENNReal.ofReal ((r / 2) ^ d) ≤
      ((volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball x r) := by
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    refine (by
      rw [Real.volume_pi_ball y (by positivity), Fintype.card_fin]
      congr 1; ring : ENNReal.ofReal ((r / 2) ^ d) = volume (Metric.ball y (r / 4))).trans_le
      (measure_mono hy_sub)
  calc ((volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball x (2 * r))
      ≤ ENNReal.ofReal ((4 * r) ^ d) := hup
    _ = ENNReal.ofReal (8 ^ d) * ENNReal.ofReal ((r / 2) ^ d) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [← mul_pow]; ring_nf
    _ ≤ ENNReal.ofReal (8 ^ d) *
          ((volume : Measure (Fin d → ℝ)).restrict (Set.Icc 0 1)) (Metric.ball x r) := by gcongr

private lemma exists_disjoint_rect_subfamily_in_ball {x₀ : Fin d → ℝ} {r v : ℝ} (hr : 0 < r)
    {J : Set (Fin d → ℝ)} {ρ : Fin d → ℝ} (hρ_pos : ∀ i, 0 < ρ i) (hρ_lt : ∀ i, ρ i < r / 4)
    (hvol : v ≤ volume.real (Metric.ball x₀ (r / 2) ∩ ⋃ y ∈ J, openAxisRect y ρ)) :
    ∃ F : Finset (Fin d → ℝ), (↑F : Set (Fin d → ℝ)) ⊆ J ∧
      (↑F : Set (Fin d → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y ρ) ∧
      (∀ y ∈ F, openAxisRect y ρ ⊆ Metric.ball x₀ r) ∧
      v ≤ 3 ^ d * ((F.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ i)) := by
  classical
  let t : Set (Fin d → ℝ) := {y ∈ J | (Metric.ball x₀ (r / 2) ∩ openAxisRect y ρ).Nonempty}
  obtain ⟨u, hut, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement (fun y ↦ openAxisRect y ρ) t
      (fun _ ↦ 1) 2 one_lt_two (fun _ _ ↦ zero_le_one) 1 (fun _ _ ↦ le_rfl)
      (fun y _ ↦ ⟨y, self_mem_openAxisRect hρ_pos⟩)
  have hu_in_ball : ∀ y ∈ u, openAxisRect y ρ ⊆ Metric.ball x₀ r := by
    intro y hy z hz; obtain ⟨_, w, hw_ball, hw_rect⟩ := hut hy
    refine Metric.mem_ball.mpr ((dist_pi_lt_iff hr).mpr fun i ↦ ?_)
    have hwx : |w i - x₀ i| < r / 2 := by
      simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hr)).mp (Metric.mem_ball.mp hw_ball) i
    have hwy := abs_lt.mp (hw_rect i); have hzy := abs_lt.mp (hz i); rw [abs_lt] at hwx
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hρ_lt i]
  have hρ_nn : ∀ i, 0 ≤ ρ i := fun i ↦ (hρ_pos i).le
  have hbox_vol_pos : 0 < 2 ^ d * ∏ i : Fin d, ρ i :=
    mul_pos (pow_pos zero_lt_two d) (Finset.prod_pos fun i _ ↦ hρ_pos i)
  have hu_fin : u.Finite := by
    by_contra hu_inf
    obtain ⟨s, hsu, hs_card⟩ := Set.Infinite.exists_subset_card_eq hu_inf
      (⌈(2 * r) ^ d / (2 ^ d * ∏ i : Fin d, ρ i)⌉₊ + 1)
    have hB_fin : volume (Metric.ball x₀ r) ≠ ⊤ := by
      rw [Real.volume_pi_ball x₀ hr]; exact ENNReal.ofReal_ne_top
    have hsum_le : ∑ y ∈ s, volume.real (openAxisRect y ρ) ≤ volume.real (Metric.ball x₀ r) := by
      rw [← measureReal_biUnion_finset (hu_disj.subset hsu)
        (fun _ _ ↦ measurableSet_openAxisRect _ _) (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne)]
      exact measureReal_mono (iUnion₂_subset fun y hy ↦ hu_in_ball y (hsu hy)) hB_fin
    rw [Finset.sum_congr rfl fun y _ ↦ volume_real_openAxisRect y hρ_nn, Finset.sum_const,
      nsmul_eq_mul, hs_card, measureReal_def, Real.volume_pi_ball x₀ hr, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)] at hsum_le
    have hceil := (div_le_iff₀ hbox_vol_pos).mp
      (Nat.le_ceil ((2 * r) ^ d / (2 ^ d * ∏ i : Fin d, ρ i)))
    push_cast at hsum_le; linarith
  let F : Finset (Fin d → ℝ) := hu_fin.toFinset
  have hcov_enlarge : Metric.ball x₀ (r / 2) ∩ (⋃ y ∈ J, openAxisRect y ρ) ⊆
      ⋃ b ∈ F, openAxisRect b (fun i ↦ 3 * ρ i) := by
    rintro z ⟨hz_ball, hz_union⟩; obtain ⟨a, haJ, hza⟩ := mem_iUnion₂.mp hz_union
    obtain ⟨b, hbu, ⟨w, hwa, hwb⟩, -⟩ := hu_cov a ⟨haJ, z, hz_ball, hza⟩
    refine mem_biUnion (hu_fin.mem_toFinset.mpr hbu) fun i ↦ ?_
    have h1 := abs_lt.mp (hza i); have h2 := abs_lt.mp (hwa i); have h3 := abs_lt.mp (hwb i)
    rw [abs_lt]; constructor <;> linarith
  have h_enlarge_fin : volume (⋃ b ∈ F, openAxisRect b (fun i ↦ 3 * ρ i)) ≠ ⊤ :=
    ne_top_of_lt (measure_biUnion_lt_top F.finite_toSet fun _ _ ↦ volume_openAxisRect_lt_top _ _)
  have hv_le : v ≤ ∑ b ∈ F, volume.real (openAxisRect b (fun i ↦ 3 * ρ i)) :=
    (hvol.trans (measureReal_mono hcov_enlarge h_enlarge_fin)).trans
      (measureReal_biUnion_finset_le F _)
  have h_sum_eq : ∑ b ∈ F, volume.real (openAxisRect b (fun i ↦ 3 * ρ i)) =
      3 ^ d * ((F.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ i)) := by
    rw [Finset.sum_congr rfl fun b _ ↦ volume_real_openAxisRect b
      (fun i ↦ mul_nonneg (by norm_num) (hρ_nn i)), Finset.sum_const, nsmul_eq_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  exact ⟨F, fun _ hy ↦ (hut (hu_fin.mem_toFinset.mp hy)).1,
    fun _ hy₁ _ hy₂ hne ↦ hu_disj (hu_fin.mem_toFinset.mp hy₁) (hu_fin.mem_toFinset.mp hy₂) hne,
    fun y hy ↦ hu_in_ball y (hu_fin.mem_toFinset.mp hy), hv_le.trans_eq h_sum_eq⟩

private lemma volume_real_openAxisRect_inter_biUnion_le {y a b ρ : Fin d → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hρ : ∀ i, 0 < ρ i) {F : Finset (Fin d → ℝ)}
    (hF_disj : (↑F : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ openAxisRect z ρ)) :
    volume.real (openAxisRect y a ∩ ⋃ z ∈ F, openAxisRect z b) ≤
      (2 ^ d * ∏ i : Fin d, b i) * ∏ i : Fin d, ((a i + b i) / ρ i + 1) := by
  classical
  let G : Finset (Fin d → ℝ) := F.filter fun z ↦ (openAxisRect y a ∩ openAxisRect z b).Nonempty
  have h_inter_sub : openAxisRect y a ∩ (⋃ z ∈ F, openAxisRect z b) ⊆
      ⋃ z ∈ G, openAxisRect z b := fun x ⟨hxy, hxz⟩ ↦ by
    obtain ⟨z, hzF, hzb⟩ := mem_iUnion₂.mp hxz
    exact mem_biUnion (Finset.mem_filter.mpr ⟨hzF, x, hxy, hzb⟩) hzb
  have hG_enlarge : (⋃ z ∈ G, openAxisRect z ρ) ⊆ openAxisRect y (fun i ↦ a i + b i + ρ i) := by
    intro w hw; obtain ⟨z, hzG, hwz⟩ := mem_iUnion₂.mp hw
    obtain ⟨_, x, hxy, hxz⟩ := Finset.mem_filter.mp hzG; intro i
    have h1 := abs_lt.mp (hxy i); have h2 := abs_lt.mp (hxz i); have h3 := abs_lt.mp (hwz i)
    rw [abs_lt]; constructor <;> linarith
  have hG_disj : (↑G : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ openAxisRect z ρ) :=
    hF_disj.subset (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have h_card_mul : (G.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ i) ≤
      2 ^ d * ∏ i : Fin d, (a i + b i + ρ i) := by
    have h_lhs : (G.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ i) =
        volume.real (⋃ z ∈ G, openAxisRect z ρ) := by
      rw [measureReal_biUnion_finset hG_disj (fun _ _ ↦ measurableSet_openAxisRect _ _)
        (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
        Finset.sum_congr rfl fun z _ ↦ volume_real_openAxisRect z (fun i ↦ (hρ i).le),
        Finset.sum_const, nsmul_eq_mul]
    rw [h_lhs, ← volume_real_openAxisRect y (fun i ↦ by linarith [ha i, hb i, hρ i])]
    exact measureReal_mono hG_enlarge (volume_openAxisRect_lt_top _ _).ne
  have hprod_pos : 0 < 2 ^ d * ∏ i : Fin d, ρ i :=
    mul_pos (pow_pos zero_lt_two d) (Finset.prod_pos fun i _ ↦ hρ i)
  have h_card_le : (G.card : ℝ) ≤ ∏ i : Fin d, ((a i + b i) / ρ i + 1) := by
    rw [← le_div_iff₀ hprod_pos] at h_card_mul
    refine h_card_mul.trans_eq ?_
    rw [mul_div_mul_left _ _ (pow_ne_zero d two_ne_zero), ← Finset.prod_div_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by field_simp [(hρ i).ne']
  have h_union_fin : volume (⋃ z ∈ G, openAxisRect z b) ≠ ⊤ :=
    ne_top_of_lt (measure_biUnion_lt_top G.finite_toSet fun _ _ ↦ volume_openAxisRect_lt_top _ _)
  calc volume.real (openAxisRect y a ∩ ⋃ z ∈ F, openAxisRect z b)
      ≤ ∑ z ∈ G, volume.real (openAxisRect z b) :=
        (measureReal_mono h_inter_sub h_union_fin).trans (measureReal_biUnion_finset_le G _)
    _ = (2 ^ d * ∏ i : Fin d, b i) * (G.card : ℝ) := by
        rw [Finset.sum_congr rfl fun z _ ↦ volume_real_openAxisRect z hb, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
    _ ≤ (2 ^ d * ∏ i : Fin d, b i) * ∏ i : Fin d, ((a i + b i) / ρ i + 1) :=
        mul_le_mul_of_nonneg_left h_card_le
          (mul_nonneg (pow_nonneg zero_le_two d) (Finset.prod_nonneg fun i _ ↦ hb i))

private lemma prod_add_le_prod_add_three_pow_mul {u v : Fin d → ℝ} {θ : ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu2 : ∀ i, u i ≤ 2) (hv0 : ∀ i, 0 ≤ v i) (hvθ : ∀ i, v i ≤ θ)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ∏ i : Fin d, (u i + v i) ≤ (∏ i : Fin d, u i) + 3 ^ d * θ := by
  classical
  rw [Finset.prod_add u v Finset.univ,
    ← Finset.add_sum_erase _ _ (Finset.mem_powerset.mpr (Finset.subset_univ Finset.univ))]
  have huniv_term : (∏ i ∈ (Finset.univ : Finset (Fin d)), u i) *
      (∏ i ∈ Finset.univ \ Finset.univ, v i) = ∏ i : Fin d, u i := by simp
  rw [huniv_term]; refine add_le_add_right ?_ _
  have hterm_le : ∀ s ∈ (Finset.univ : Finset (Fin d)).powerset.erase Finset.univ,
      (∏ i ∈ s, u i) * (∏ i ∈ Finset.univ \ s, v i) ≤
        ((∏ _i ∈ s, (2 : ℝ)) * ∏ _i ∈ Finset.univ \ s, (1 : ℝ)) * θ := by
    intro s hs; obtain ⟨hs_ne, _⟩ := Finset.mem_erase.mp hs
    have hcompl_ne : (Finset.univ \ s).Nonempty := by
      by_contra h_empty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h_empty
      exact hs_ne (Finset.Subset.antisymm (Finset.subset_univ s) h_empty)
    obtain ⟨i₀, hi₀⟩ := hcompl_ne
    have hprod_v : ∏ i ∈ Finset.univ \ s, v i ≤ θ := by
      rw [← Finset.mul_prod_erase _ _ hi₀]
      have herase_le : ∏ i ∈ (Finset.univ \ s).erase i₀, v i ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ ↦ hv0 i) fun i _ ↦ (hvθ i).trans hθ1
      exact (mul_le_mul (hvθ i₀) herase_le (Finset.prod_nonneg fun i _ ↦ hv0 i) hθ0).trans_eq
        (mul_one θ)
    calc (∏ i ∈ s, u i) * (∏ i ∈ Finset.univ \ s, v i)
        ≤ (∏ _i ∈ s, (2 : ℝ)) * θ :=
          mul_le_mul (Finset.prod_le_prod₀ (fun i _ ↦ hu0 i) fun i _ ↦ hu2 i) hprod_v
            (Finset.prod_nonneg fun i _ ↦ hv0 i) (Finset.prod_nonneg fun _ _ ↦ zero_le_two)
      _ = ((∏ _i ∈ s, (2 : ℝ)) * ∏ _i ∈ Finset.univ \ s, (1 : ℝ)) * θ := by simp
  calc ∑ s ∈ (Finset.univ : Finset (Fin d)).powerset.erase Finset.univ,
        (∏ i ∈ s, u i) * (∏ i ∈ Finset.univ \ s, v i)
      ≤ (∑ s ∈ (Finset.univ : Finset (Fin d)).powerset.erase Finset.univ,
          (∏ _i ∈ s, (2 : ℝ)) * ∏ _i ∈ Finset.univ \ s, (1 : ℝ)) * θ := by
        rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm_le
    _ ≤ (∑ s ∈ (Finset.univ : Finset (Fin d)).powerset,
          (∏ _i ∈ s, (2 : ℝ)) * ∏ _i ∈ Finset.univ \ s, (1 : ℝ)) * θ :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun _ _ _ ↦ by positivity) hθ0
    _ = 3 ^ d * θ := by
        rw [← Finset.prod_add (fun _ : Fin d ↦ (2 : ℝ)) (fun _ ↦ (1 : ℝ)) Finset.univ]; norm_num

private lemma volume_real_biUnion_inter_biUnion_le {F_j F_k : Finset (Fin d → ℝ)}
    {ρ_j ρ_k ψ_j ψ_k : Fin d → ℝ} {W V θ : ℝ} (hW : 0 < W) (hV : 0 ≤ V)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hψj_pos : ∀ i, 0 < ψ_j i) (hψk_pos : ∀ i, 0 < ψ_k i)
    (hψρ_j : ∀ i, ψ_j i ≤ ρ_j i) (hψρ_k : ∀ i, ψ_k i ≤ ρ_k i) (hψ_anti : ∀ i, ψ_k i ≤ ψ_j i)
    (hreg : (∀ i, ρ_k i ≤ θ * ρ_j i) ∨ (∀ i, ψ_k i ≤ θ * ψ_j i))
    (hFj_vol : (F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i) ≤ V)
    (hFk_vol : W ≤ (F_k.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_k i))
    (hFj_disj : (↑F_j : Set (Fin d → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y ψ_j))
    (hFk_disj : (↑F_k : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ openAxisRect z ρ_k)) :
    volume.real ((⋃ y ∈ F_j, openAxisRect y ψ_j) ∩ ⋃ z ∈ F_k, openAxisRect z ψ_k) ≤
      (2 ^ d / W) * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) *
        volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) +
      (3 ^ d * V / W) * θ * volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) +
      3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) := by
  have hρj_pos : ∀ i, 0 < ρ_j i := fun i ↦ (hψj_pos i).trans_le (hψρ_j i)
  have hρk_pos : ∀ i, 0 < ρ_k i := fun i ↦ (hψk_pos i).trans_le (hψρ_k i)
  have hFk_disj_ψ : (↑F_k : Set (Fin d → ℝ)).PairwiseDisjoint (fun z ↦ openAxisRect z ψ_k) :=
    hFk_disj.mono fun z ↦ openAxisRect_mono z hψρ_k
  have hEj_eq : volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) =
      (F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ψ_j i) := by
    rw [measureReal_biUnion_finset hFj_disj (fun _ _ ↦ measurableSet_openAxisRect _ _)
      (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
      Finset.sum_congr rfl fun y _ ↦ volume_real_openAxisRect y (fun i ↦ (hψj_pos i).le),
      Finset.sum_const, nsmul_eq_mul]
  have hEk_eq : volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) =
      (F_k.card : ℝ) * (2 ^ d * ∏ i : Fin d, ψ_k i) := by
    rw [measureReal_biUnion_finset hFk_disj_ψ (fun _ _ ↦ measurableSet_openAxisRect _ _)
      (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
      Finset.sum_congr rfl fun z _ ↦ volume_real_openAxisRect z (fun i ↦ (hψk_pos i).le),
      Finset.sum_const, nsmul_eq_mul]
  have h_sum_y : volume.real ((⋃ y ∈ F_j, openAxisRect y ψ_j) ∩ ⋃ z ∈ F_k, openAxisRect z ψ_k) ≤
      (F_j.card : ℝ) * ((2 ^ d * ∏ i : Fin d, ψ_k i) * ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) := by
    have h_bi : ((⋃ y ∈ F_j, openAxisRect y ψ_j) ∩ ⋃ z ∈ F_k, openAxisRect z ψ_k) =
        ⋃ y ∈ F_j, (openAxisRect y ψ_j ∩ ⋃ z ∈ F_k, openAxisRect z ψ_k) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop]
      exact ⟨fun ⟨⟨y, hy, hxy⟩, hz⟩ ↦ ⟨y, hy, hxy, hz⟩, fun ⟨y, hy, hxy, hz⟩ ↦ ⟨⟨y, hy, hxy⟩, hz⟩⟩
    rw [h_bi]
    refine (measureReal_biUnion_finset_le F_j _).trans
      ((Finset.sum_le_sum fun y _ ↦ ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    refine (volume_real_openAxisRect_inter_biUnion_le (fun i ↦ (hψj_pos i).le)
      (fun i ↦ (hψk_pos i).le) hρk_pos hFk_disj).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun i _ ↦ add_nonneg (div_nonneg (add_nonneg (hψj_pos i).le (hψk_pos i).le) (hρk_pos i).le)
        zero_le_one) fun i _ ↦ ?_)
      (mul_nonneg (pow_nonneg zero_le_two d) (Finset.prod_nonneg fun i _ ↦ (hψk_pos i).le))
    exact add_le_add_left (div_le_div_of_nonneg_right
      (show ψ_j i + ψ_k i ≤ 2 * ψ_j i by linarith [hψ_anti i]) (hρk_pos i).le) 1
  have hprod_ρk_pos : 0 < ∏ i : Fin d, ρ_k i := Finset.prod_pos fun i _ ↦ hρk_pos i
  have hprod_ψk_div_nn : 0 ≤ ∏ i : Fin d, (ψ_k i / ρ_k i) :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (hψk_pos i).le (hρk_pos i).le
  have hprod_ψk_div_le : ∏ i : Fin d, (ψ_k i / ρ_k i) ≤
      volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) / W := by
    rw [Finset.prod_div_distrib, le_div_iff₀ hW, hEk_eq]
    have h_ratio_nn : 0 ≤ (∏ i : Fin d, ψ_k i) / ∏ i : Fin d, ρ_k i :=
      div_nonneg (Finset.prod_nonneg fun i _ ↦ (hψk_pos i).le) hprod_ρk_pos.le
    exact (mul_le_mul_of_nonneg_left hFk_vol h_ratio_nn).trans_eq (by field_simp [hprod_ρk_pos.ne'])
  have h_mid :
      (F_j.card : ℝ) * ((2 ^ d * ∏ i : Fin d, ψ_k i) * ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) ≤
        volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
          3 ^ d * V * θ * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
          3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) := by
    rcases hreg with hreg_ρ | hreg_ψ
    · have h_id : (F_j.card : ℝ) * ((2 ^ d * ∏ i : Fin d, ψ_k i) *
          ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) =
            ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) * (∏ i : Fin d, (ψ_k i / ρ_k i)) *
              ∏ i : Fin d, (2 * ψ_j i / ρ_j i + ρ_k i / ρ_j i) := by
        have h_p : (∏ i : Fin d, ψ_k i) * (∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) =
            (∏ i : Fin d, ρ_j i) * (∏ i : Fin d, (ψ_k i / ρ_k i)) *
              ∏ i : Fin d, (2 * ψ_j i / ρ_j i + ρ_k i / ρ_j i) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by field_simp [(hρk_pos i).ne', (hρj_pos i).ne']
        calc (F_j.card : ℝ) * ((2 ^ d * ∏ i : Fin d, ψ_k i) * ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1))
            = (F_j.card : ℝ) * 2 ^ d *
                ((∏ i : Fin d, ψ_k i) * ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) := by ring
          _ = ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) * (∏ i : Fin d, (ψ_k i / ρ_k i)) *
                ∏ i : Fin d, (2 * ψ_j i / ρ_j i + ρ_k i / ρ_j i) := by rw [h_p]; ring
      have h_sub := prod_add_le_prod_add_three_pow_mul
        (u := fun i ↦ 2 * ψ_j i / ρ_j i) (v := fun i ↦ ρ_k i / ρ_j i)
        (fun i ↦ div_nonneg (mul_nonneg zero_le_two (hψj_pos i).le) (hρj_pos i).le)
        (fun i ↦ (div_le_iff₀ (hρj_pos i)).mpr (by linarith [hψρ_j i]))
        (fun i ↦ div_nonneg (hρk_pos i).le (hρj_pos i).le)
        (fun i ↦ (div_le_iff₀ (hρj_pos i)).mpr (hreg_ρ i)) hθ0 hθ1
      have h_u_prod : ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) *
          (∏ i : Fin d, (2 * ψ_j i / ρ_j i)) =
            volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d := by
        rw [hEj_eq]
        have h_c : ∏ i : Fin d, ρ_j i * (2 * ψ_j i / ρ_j i) = ∏ i : Fin d, (2 * ψ_j i) :=
          Finset.prod_congr rfl fun i _ ↦ by field_simp [(hρj_pos i).ne']
        have h_p : (∏ i : Fin d, ρ_j i) * (∏ i : Fin d, (2 * ψ_j i / ρ_j i)) =
            2 ^ d * ∏ i : Fin d, ψ_j i := by
          rw [← Finset.prod_mul_distrib, h_c, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
        calc ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) * (∏ i : Fin d, (2 * ψ_j i / ρ_j i))
            = (F_j.card : ℝ) * 2 ^ d *
                ((∏ i : Fin d, ρ_j i) * ∏ i : Fin d, (2 * ψ_j i / ρ_j i)) := by ring
          _ = (F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ψ_j i) * 2 ^ d := by rw [h_p]; ring
      have h_nonneg_fac :
          0 ≤ ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) * ∏ i : Fin d, (ψ_k i / ρ_k i) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (pow_nonneg zero_le_two d) (Finset.prod_nonneg fun i _ ↦ (hρj_pos i).le)))
          hprod_ψk_div_nn
      rw [h_id]
      calc ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) * (∏ i : Fin d, (ψ_k i / ρ_k i)) *
              ∏ i : Fin d, (2 * ψ_j i / ρ_j i + ρ_k i / ρ_j i)
          ≤ (((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) *
              ∏ i : Fin d, (2 * ψ_j i / ρ_j i)) * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * ((F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ_j i)) * θ *
              (∏ i : Fin d, (ψ_k i / ρ_k i)) :=
            (mul_le_mul_of_nonneg_left h_sub h_nonneg_fac).trans_eq (by ring)
        _ ≤ volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * V * θ * (∏ i : Fin d, (ψ_k i / ρ_k i)) := by rw [h_u_prod]; gcongr
        _ ≤ volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * V * θ * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) :=
            le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by positivity) hθ0) measureReal_nonneg)
    · have h_id : (F_j.card : ℝ) * ((2 ^ d * ∏ i : Fin d, ψ_k i) *
          ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) =
            volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) *
              ∏ i : Fin d, (2 * ψ_k i / ρ_k i + ψ_k i / ψ_j i) := by
        rw [hEj_eq]
        have h_p : (∏ i : Fin d, ψ_k i) * (∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) =
            (∏ i : Fin d, ψ_j i) * ∏ i : Fin d, (2 * ψ_k i / ρ_k i + ψ_k i / ψ_j i) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by field_simp [(hρk_pos i).ne', (hψj_pos i).ne']
        calc (F_j.card : ℝ) * ((2 ^ d * ∏ i : Fin d, ψ_k i) * ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1))
            = (F_j.card : ℝ) * 2 ^ d *
                ((∏ i : Fin d, ψ_k i) * ∏ i : Fin d, (2 * ψ_j i / ρ_k i + 1)) := by ring
          _ = (F_j.card : ℝ) * (2 ^ d * ∏ i : Fin d, ψ_j i) *
                ∏ i : Fin d, (2 * ψ_k i / ρ_k i + ψ_k i / ψ_j i) := by rw [h_p]; ring
      have h_sub := prod_add_le_prod_add_three_pow_mul
        (u := fun i ↦ 2 * ψ_k i / ρ_k i) (v := fun i ↦ ψ_k i / ψ_j i)
        (fun i ↦ div_nonneg (mul_nonneg zero_le_two (hψk_pos i).le) (hρk_pos i).le)
        (fun i ↦ (div_le_iff₀ (hρk_pos i)).mpr (by linarith [hψρ_k i]))
        (fun i ↦ div_nonneg (hψk_pos i).le (hψj_pos i).le)
        (fun i ↦ (div_le_iff₀ (hψj_pos i)).mpr (hreg_ψ i)) hθ0 hθ1
      have h_u_prod : ∏ i : Fin d, (2 * ψ_k i / ρ_k i) = 2 ^ d * ∏ i : Fin d, (ψ_k i / ρ_k i) := by
        simp_rw [mul_div_assoc]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [h_id]
      calc volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) *
              ∏ i : Fin d, (2 * ψ_k i / ρ_k i + ψ_k i / ψ_j i)
          ≤ volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) :=
            (mul_le_mul_of_nonneg_left h_sub measureReal_nonneg).trans_eq (by rw [h_u_prod]; ring)
        _ ≤ volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * V * θ * (∏ i : Fin d, (ψ_k i / ρ_k i)) +
            3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) := by
            linarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 3 ^ d) hV) hθ0)
              hprod_ψk_div_nn]
  have h1_nn : 0 ≤ volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d :=
    mul_nonneg measureReal_nonneg (pow_nonneg zero_le_two d)
  have h2_nn : 0 ≤ 3 ^ d * V * θ := mul_nonneg (mul_nonneg (by positivity) hV) hθ0
  calc volume.real ((⋃ y ∈ F_j, openAxisRect y ψ_j) ∩ ⋃ z ∈ F_k, openAxisRect z ψ_k)
      ≤ volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) * 2 ^ d *
          (volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) / W) +
          3 ^ d * V * θ * (volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) / W) +
          3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) :=
        (h_sum_y.trans h_mid).trans (by gcongr)
    _ = (2 ^ d / W) * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) *
          volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) +
        (3 ^ d * V / W) * θ * volume.real (⋃ z ∈ F_k, openAxisRect z ψ_k) +
        3 ^ d * θ * volume.real (⋃ y ∈ F_j, openAxisRect y ψ_j) := by ring

private lemma sum_range_pow_le_one_div_one_sub {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) (n : ℕ) :
    ∑ t ∈ Finset.range n, c ^ t ≤ 1 / (1 - c) := by
  rw [le_div_iff₀ (sub_pos.mpr hc1)]
  have htel : (∑ t ∈ Finset.range n, c ^ t) * (1 - c) = 1 - c ^ n := by
    induction n with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, add_mul, ih]; ring
  linarith [htel, pow_nonneg hc0 n]

private lemma double_sum_Ico_le_of_strict_lt_bound {a : ℕ → ℝ} {b : ℕ → ℕ → ℝ}
    {α β c : ℝ} {m N : ℕ} (ha_nn : ∀ i ∈ Finset.Ico m N, 0 ≤ a i)
    (hb_diag : ∀ i ∈ Finset.Ico m N, b i i = a i)
    (hb_symm : ∀ i ∈ Finset.Ico m N, ∀ j ∈ Finset.Ico m N, b i j = b j i)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hb_lt : ∀ j ∈ Finset.Ico m N, ∀ k ∈ Finset.Ico m N, j < k →
      b j k ≤ α * a j * a k + β * c ^ (k - j) * (a j + a k)) :
    ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, b i j ≤
      (1 + 4 * β / (1 - c)) * (∑ i ∈ Finset.Ico m N, a i) +
        α * (∑ i ∈ Finset.Ico m N, a i) ^ 2 := by
  have hterm : ∀ i ∈ Finset.Ico m N, ∀ j ∈ Finset.Ico m N,
      b i j ≤ (if i = j then a i else 0) + α * a i * a j +
        β * c ^ (max i j - min i j) * (a i + a j) := by
    intro i hi j hj; rcases lt_trichotomy i j with hij | rfl | hji
    · simp only [hij.ne, ↓reduceIte, zero_add, max_eq_right hij.le, min_eq_left hij.le]
      exact hb_lt i hi j hj hij
    · rw [hb_diag i hi]; simp only [↓reduceIte, max_self, min_self, Nat.sub_self, pow_zero, mul_one]
      linarith [mul_nonneg (mul_nonneg hα (ha_nn i hi)) (ha_nn i hi),
        mul_nonneg hβ (add_nonneg (ha_nn i hi) (ha_nn i hi))]
    · rw [hb_symm i hi j hj]
      simp only [hji.ne', ↓reduceIte, zero_add, max_eq_left hji.le, min_eq_right hji.le]
      simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using hb_lt j hj i hi hji
  have hslice_geom : ∀ i ∈ Finset.Ico m N,
      ∑ j ∈ Finset.Ico m N, c ^ (max i j - min i j) ≤ 2 / (1 - c) := by
    intro i _
    let S₁ := (Finset.Ico m N).filter (fun j ↦ j ≤ i)
    have hsum1 : ∑ j ∈ S₁, c ^ (max i j - min i j) ≤ 1 / (1 - c) := by
      have h_eq : ∑ j ∈ S₁, c ^ (max i j - min i j) = ∑ j ∈ S₁, c ^ (i - j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hij := (Finset.mem_filter.mp hj).2; rw [max_eq_left hij, min_eq_right hij]
      have h_im_sub : S₁.image (fun j ↦ i - j) ⊆ Finset.range (i + 1) := fun t ht ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; exact Finset.mem_range.mpr (by omega)
      have h_im_eq : ∑ t ∈ S₁.image (fun j ↦ i - j), c ^ t = ∑ j ∈ S₁, c ^ (i - j) :=
        Finset.sum_image fun _ hj₁ _ hj₂ _ ↦ by
          have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega
      rw [h_eq, ← h_im_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg h_im_sub fun _ _ _ ↦ pow_nonneg hc0 _).trans
        (sum_range_pow_le_one_div_one_sub hc0 hc1 (i + 1))
    let S₂ := (Finset.Ico m N).filter (fun j ↦ ¬ j ≤ i)
    have hsum2 : ∑ j ∈ S₂, c ^ (max i j - min i j) ≤ 1 / (1 - c) := by
      have h_eq : ∑ j ∈ S₂, c ^ (max i j - min i j) = ∑ j ∈ S₂, c ^ (j - i) :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hij : i ≤ j := le_of_lt (not_le.mp (Finset.mem_filter.mp hj).2)
          rw [max_eq_right hij, min_eq_left hij]
      have h_im_sub : S₂.image (fun j ↦ j - i) ⊆ Finset.range (N + 1) := fun t ht ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht
        have := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).2
        exact Finset.mem_range.mpr (by omega)
      have h_im_eq : ∑ t ∈ S₂.image (fun j ↦ j - i), c ^ t = ∑ j ∈ S₂, c ^ (j - i) :=
        Finset.sum_image fun _ hj₁ _ hj₂ _ ↦ by
          have := not_le.mp (Finset.mem_filter.mp hj₁).2
          have := not_le.mp (Finset.mem_filter.mp hj₂).2; omega
      rw [h_eq, ← h_im_eq]
      exact (Finset.sum_le_sum_of_subset_of_nonneg h_im_sub fun _ _ _ ↦ pow_nonneg hc0 _).trans
        (sum_range_pow_le_one_div_one_sub hc0 hc1 (N + 1))
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ico m N) (fun j ↦ j ≤ i)
      (fun j ↦ c ^ (max i j - min i j))).symm
    linarith [hsplit, hsum1, hsum2, show (1 : ℝ) / (1 - c) + 1 / (1 - c) = 2 / (1 - c) by ring]
  let I := Finset.Ico m N
  have h_upper : ∑ i ∈ I, ∑ j ∈ I, b i j ≤
      (∑ i ∈ I, ∑ j ∈ I, (if i = j then a i else 0)) + (∑ i ∈ I, ∑ j ∈ I, α * a i * a j) +
      (∑ i ∈ I, ∑ j ∈ I, β * c ^ (max i j - min i j) * a i) +
      (∑ i ∈ I, ∑ j ∈ I, β * c ^ (max i j - min i j) * a j) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ by linarith [hterm i hi j hj]
  have h_diag_sum : ∑ i ∈ I, ∑ j ∈ I, (if i = j then a i else 0) = ∑ i ∈ I, a i :=
    Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have h_quad_sum : ∑ i ∈ I, ∑ j ∈ I, α * a i * a j = α * (∑ i ∈ I, a i) ^ 2 := by
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [mul_assoc, ← Finset.mul_sum]
  have h_err1 : ∑ i ∈ I, ∑ j ∈ I, β * c ^ (max i j - min i j) * a i ≤
      (2 * β / (1 - c)) * ∑ i ∈ I, a i := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    have h_row : ∑ j ∈ I, β * c ^ (max i j - min i j) * a i =
        (β * a i) * ∑ j ∈ I, c ^ (max i j - min i j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h_row]
    exact (mul_le_mul_of_nonneg_left (hslice_geom i hi) (mul_nonneg hβ (ha_nn i hi))).trans_eq
      (by ring)
  have h_err2 : ∑ i ∈ I, ∑ j ∈ I, β * c ^ (max i j - min i j) * a j =
      ∑ i ∈ I, ∑ j ∈ I, β * c ^ (max i j - min i j) * a i := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [max_comm, min_comm]
  linarith [h_upper, h_diag_sum, h_quad_sum, h_err1, h_err2,
    show (∑ i ∈ I, a i) + α * (∑ i ∈ I, a i) ^ 2 +
      (2 * β / (1 - c)) * (∑ i ∈ I, a i) + (2 * β / (1 - c)) * (∑ i ∈ I, a i) =
      (1 + 4 * β / (1 - c)) * (∑ i ∈ I, a i) + α * (∑ i ∈ I, a i) ^ 2 by ring]

private lemma rectLimsup_stage_correlation_le
    {ρ ψ : ℕ → Fin d → ℝ} {B : Set (Fin d → ℝ)} {K₀ k₁ k₂ : ℕ}
    {κ c_r : ℝ} (hκ_pos : 0 < κ) (hc_r0 : 0 < c_r) (hc_r1 : c_r < 1)
    (hV_pos : 0 < volume.real B)
    (hψ_pos : ∀ k i, 0 < ψ k i) (hψ_le : ∀ k i, ψ k i ≤ ρ k i)
    (hψ_anti_ge : ∀ ⦃j k : ℕ⦄, k₁ ≤ j → j ≤ k → ∀ i : Fin d, ψ k i ≤ ψ j i)
    (hreg_ge : ∀ ⦃j k : ℕ⦄, k₂ ≤ j → j ≤ k →
      (∀ i : Fin d, ρ k i ≤ c_r ^ (k - j) * ρ j i) ∨
        (∀ i : Fin d, ψ k i ≤ c_r ^ (k - j) * ψ j i))
    (hk1 : k₁ ≤ K₀) (hk2 : k₂ ≤ K₀)
    {F_seq : ℕ → Finset (Fin d → ℝ)}
    (hF_zero : ∀ k < K₀, F_seq k = ∅)
    (hF_disj : ∀ k ≥ K₀,
      (F_seq k : Set (Fin d → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y (ρ k)))
    (hF_vol_up : ∀ k ≥ K₀, ((F_seq k).card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ k i) ≤ volume.real B)
    (hF_vol_lb : ∀ k ≥ K₀, κ * volume.real B ≤ ((F_seq k).card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ k i))
    {E : ℕ → Set (Fin d → ℝ)} (hE_def : ∀ k, E k = ⋃ y ∈ F_seq k, openAxisRect y (ψ k))
    (hE_sub_B : ∀ k, E k ⊆ B)
    {ν : Measure (Fin d → ℝ)}
    (hν_apply : ∀ A : Set (Fin d → ℝ), A ⊆ B → ν.real A = volume.real A / volume.real B)
    (hν_not_sum : ¬ Summable (fun k ↦ ν.real (E k))) :
    let C_q : ℝ := 2 ^ d / κ + 4 * max (3 ^ d / κ) (3 ^ d) / (1 - c_r) + 1
    ∀ (m : ℕ) (M : ℝ), ∃ N ≥ m,
      M ≤ ∑ i ∈ Finset.Ico m N, ν.real (E i) ∧
      ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, ν.real (E i ∩ E j) ≤
        (∑ i ∈ Finset.Ico m N, ν.real (E i)) + C_q * (∑ i ∈ Finset.Ico m N, ν.real (E i)) ^ 2 := by
  intro C_q m M
  let m' : ℕ := max m K₀
  have h_tendsto : Tendsto (fun N ↦ ∑ i ∈ Finset.range N, ν.real (E i)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hν_not_sum
  let target : ℝ := max (max M 1) 0
  obtain ⟨N, hN_sum, hm'N⟩ :=
    ((h_tendsto.eventually_ge_atTop ((∑ i ∈ Finset.range m', ν.real (E i)) + target)).and
      (eventually_ge_atTop m')).exists
  have hS'_ge : target ≤ ∑ i ∈ Finset.Ico m' N, ν.real (E i) := by
    linarith [Finset.sum_range_add_sum_Ico (fun i ↦ ν.real (E i)) hm'N]
  have hIco_sub : Finset.Ico m' N ⊆ Finset.Ico m N :=
    Finset.Ico_subset_Ico_left (le_max_left m K₀)
  have hS_ge_S' : ∑ i ∈ Finset.Ico m' N, ν.real (E i) ≤ ∑ i ∈ Finset.Ico m N, ν.real (E i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ measureReal_nonneg
  refine ⟨N, (le_max_left m K₀).trans hm'N,
    ((le_max_left M 1).trans (le_max_left _ 0)).trans (hS'_ge.trans hS_ge_S'), ?_⟩
  have hE_zero_lt : ∀ i < K₀, E i = ∅ := fun i hi ↦ by rw [hE_def i, hF_zero i hi]; simp
  have h_not_in : ∀ i ∈ Finset.Ico m N, i ∉ Finset.Ico m' N → i < K₀ := fun i hi hnot ↦ by
    obtain ⟨him, hiN⟩ := Finset.mem_Ico.mp hi
    by_contra hge; exact hnot (Finset.mem_Ico.mpr ⟨max_le him (not_lt.mp hge), hiN⟩)
  have h_sum1_eq : ∑ i ∈ Finset.Ico m N, ν.real (E i) = ∑ i ∈ Finset.Ico m' N, ν.real (E i) :=
    (Finset.sum_subset hIco_sub fun i hi hnot ↦ by simp [hE_zero_lt i (h_not_in i hi hnot)]).symm
  have h_sum2_eq : ∑ i ∈ Finset.Ico m N, ∑ j ∈ Finset.Ico m N, ν.real (E i ∩ E j) =
      ∑ i ∈ Finset.Ico m' N, ∑ j ∈ Finset.Ico m' N, ν.real (E i ∩ E j) :=
    ((Finset.sum_subset hIco_sub fun i hi hnot ↦ by
      simp [hE_zero_lt i (h_not_in i hi hnot)]).trans
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_subset hIco_sub fun j hj hnot ↦ by
        simp [hE_zero_lt j (h_not_in j hj hnot)])).symm
  rw [h_sum1_eq, h_sum2_eq]
  have hS_ge1 : 1 ≤ ∑ i ∈ Finset.Ico m' N, ν.real (E i) :=
    ((le_max_right M 1).trans (le_max_left _ 0)).trans hS'_ge
  let β_max : ℝ := max (3 ^ d / κ) (3 ^ d)
  have h_pair_lt : ∀ j ∈ Finset.Ico m' N, ∀ k ∈ Finset.Ico m' N, j < k →
      ν.real (E j ∩ E k) ≤ (2 ^ d / κ) * ν.real (E j) * ν.real (E k) +
        β_max * c_r ^ (k - j) * (ν.real (E j) + ν.real (E k)) := by
    intro j hj k _ hjk
    have hjK₀ : K₀ ≤ j := (le_max_right m K₀).trans (Finset.mem_Ico.mp hj).1
    have hkK₀ : K₀ ≤ k := hjK₀.trans hjk.le
    have hFj_disj_ψ : ((F_seq j : Set (Fin d → ℝ))).PairwiseDisjoint
        (fun y ↦ openAxisRect y (ψ j)) :=
      (hF_disj j hjK₀).mono fun y ↦ openAxisRect_mono y (hψ_le j)
    have h_vol_inter := volume_real_biUnion_inter_biUnion_le
      (W := κ * volume.real B) (V := volume.real B) (θ := c_r ^ (k - j))
      (mul_pos hκ_pos hV_pos) hV_pos.le (pow_nonneg hc_r0.le _) (pow_le_one₀ hc_r0.le hc_r1.le)
      (hψ_pos j) (hψ_pos k) (hψ_le j) (hψ_le k) (hψ_anti_ge (hk1.trans hjK₀) hjk.le)
      (hreg_ge (hk2.trans hjK₀) hjk.le) (hF_vol_up j hjK₀) (hF_vol_lb k hkK₀) hFj_disj_ψ
      (hF_disj k hkK₀)
    rw [hν_apply (E j ∩ E k) (inter_subset_left.trans (hE_sub_B j)),
      hν_apply (E j) (hE_sub_B j), hν_apply (E k) (hE_sub_B k), hE_def j, hE_def k,
      div_le_iff₀ hV_pos]
    have h_b1 : 3 ^ d * volume.real B / (κ * volume.real B) ≤ β_max := by
      rw [mul_div_mul_right _ _ hV_pos.ne']; exact le_max_left _ _
    have h_b2 : (3 : ℝ) ^ d ≤ β_max := le_max_right _ _
    have h_eq_alg :
        ((2 ^ d / κ) * (volume.real (⋃ y ∈ F_seq j, openAxisRect y (ψ j)) / volume.real B) *
          (volume.real (⋃ y ∈ F_seq k, openAxisRect y (ψ k)) / volume.real B) +
          β_max * c_r ^ (k - j) *
            (volume.real (⋃ y ∈ F_seq j, openAxisRect y (ψ j)) / volume.real B +
              volume.real (⋃ y ∈ F_seq k, openAxisRect y (ψ k)) / volume.real B)) *
          volume.real B =
        (2 ^ d / (κ * volume.real B)) * volume.real (⋃ y ∈ F_seq j, openAxisRect y (ψ j)) *
          volume.real (⋃ y ∈ F_seq k, openAxisRect y (ψ k)) +
          β_max * c_r ^ (k - j) * volume.real (⋃ y ∈ F_seq k, openAxisRect y (ψ k)) +
          β_max * c_r ^ (k - j) * volume.real (⋃ y ∈ F_seq j, openAxisRect y (ψ j)) := by
      field_simp [hV_pos.ne', hκ_pos.ne']; ring
    refine h_vol_inter.trans ?_
    rw [h_eq_alg]
    have hpow_nn : 0 ≤ c_r ^ (k - j) := pow_nonneg hc_r0.le _
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_b1 hpow_nn)
      (measureReal_nonneg (μ := volume) (s := ⋃ y ∈ F_seq k, openAxisRect y (ψ k))),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_b2 hpow_nn)
        (measureReal_nonneg (μ := volume) (s := ⋃ y ∈ F_seq j, openAxisRect y (ψ j)))]
  have h_double := double_sum_Ico_le_of_strict_lt_bound
    (a := fun i ↦ ν.real (E i)) (b := fun i j ↦ ν.real (E i ∩ E j))
    (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ by rw [Set.inter_self])
    (fun _ _ _ _ ↦ by rw [Set.inter_comm]) hc_r0.le hc_r1 (by positivity) (by positivity)
    h_pair_lt
  set S := ∑ i ∈ Finset.Ico m' N, ν.real (E i)
  have hS_le_sq : S ≤ S ^ 2 := by nlinarith [hS_ge1]
  calc ∑ i ∈ Finset.Ico m' N, ∑ j ∈ Finset.Ico m' N, ν.real (E i ∩ E j)
      ≤ S + (4 * β_max / (1 - c_r)) * S + (2 ^ d / κ) * S ^ 2 := h_double.trans_eq (by ring)
    _ ≤ S + (4 * β_max / (1 - c_r)) * S ^ 2 + (2 ^ d / κ) * S ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hS_le_sq (by positivity : 0 ≤ 4 * β_max / (1 - c_r))]
    _ ≤ S + C_q * S ^ 2 := by dsimp [C_q, β_max]; nlinarith [sq_nonneg S]

private lemma exists_uniform_pos_density_rectLimsup_eventually_antitone
    {J : ℕ → Set (Fin d → ℝ)} {ρ ψ : ℕ → Fin d → ℝ}
    (hubiq : IsLocallyUbiquitousRect J ρ) (hψ_pos : ∀ k i, 0 < ψ k i)
    (hψ_le : ∀ k i, ψ k i ≤ ρ k i) (hψ_anti : ∃ k₁ : ℕ, ∀ k ≥ k₁, ∀ i : Fin d, ψ (k + 1) i ≤ ψ k i)
    (hρ_zero : ∀ i : Fin d, Filter.Tendsto (fun k ↦ ρ k i) Filter.atTop (nhds 0))
    (hreg : (∃ c, IsSeqCRegular c ρ) ∨ (∃ c, IsSeqCRegular c ψ))
    (hdiv : ¬ Summable (fun k : ℕ ↦ ∏ i : Fin d, (ψ k i / ρ k i))) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x₀ ∈ Set.Icc (0 : Fin d → ℝ) 1, ∀ r : ℝ, 0 < r →
      Metric.ball x₀ r ⊆ Set.Icc (0 : Fin d → ℝ) 1 →
      γ * volume.real (Metric.ball x₀ r) ≤ volume.real (Metric.ball x₀ r ∩ rectLimsup J ψ) := by
  classical
  obtain ⟨c_u, hc_u, hubiq_real⟩ := isLocallyUbiquitousRect_iff_volume_real.mp hubiq
  obtain ⟨k₁, hk₁_step⟩ := hψ_anti
  have hψ_anti_ge : ∀ ⦃j k : ℕ⦄, k₁ ≤ j → j ≤ k → ∀ i : Fin d, ψ k i ≤ ψ j i :=
    fun j k hj hjk i ↦ by
      simpa using IsSeqCRegular.le_pow_mul_of_step zero_le_one
        (fun m hm i' ↦ by simpa using hk₁_step m hm i') hj hjk i
  obtain ⟨c_r, hc_r0, hc_r1, k₂, hreg_ge⟩ :
      ∃ c_r : ℝ, 0 < c_r ∧ c_r < 1 ∧ ∃ k₂ : ℕ, ∀ ⦃j k : ℕ⦄, k₂ ≤ j → j ≤ k →
        (∀ i : Fin d, ρ k i ≤ c_r ^ (k - j) * ρ j i) ∨
          (∀ i : Fin d, ψ k i ≤ c_r ^ (k - j) * ψ j i) := by
    rcases hreg with ⟨c, hc⟩ | ⟨c, hc⟩
    · obtain ⟨k₂, hdec⟩ := hc.exists_geometric_decay
      exact ⟨c, hc.1, hc.2.1, k₂, fun _ _ hj hjk ↦ Or.inl (hdec hj hjk)⟩
    · obtain ⟨k₂, hdec⟩ := hc.exists_geometric_decay
      exact ⟨c, hc.1, hc.2.1, k₂, fun _ _ hj hjk ↦ Or.inr (hdec hj hjk)⟩
  let κ : ℝ := c_u / (2 ^ d * 3 ^ d)
  have hκ_pos : 0 < κ := by positivity
  let C_q : ℝ := 2 ^ d / κ + 4 * max (3 ^ d / κ) (3 ^ d) / (1 - c_r) + 1
  have h1cr : 0 < 1 - c_r := sub_pos.mpr hc_r1
  have hCq_pos : 0 < C_q := by positivity
  refine ⟨C_q⁻¹, inv_pos.mpr hCq_pos, fun x₀ hx₀ r hr hB_sub ↦ ?_⟩
  let B : Set (Fin d → ℝ) := Metric.ball x₀ r
  have hB_fin : volume B ≠ ⊤ := by rw [Real.volume_pi_ball x₀ hr]; exact ENNReal.ofReal_ne_top
  have hV_eq : volume.real B = (2 * r) ^ d := by
    rw [measureReal_def, Real.volume_pi_ball x₀ hr, Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)]
  have hV_pos : 0 < volume.real B := by rw [hV_eq]; positivity
  have hB_ne0 : volume B ≠ 0 := fun h0 ↦ hV_pos.ne' (by simp [measureReal_def, h0])
  have hV'_eq : volume.real (Metric.ball x₀ (r / 2)) = volume.real B / 2 ^ d := by
    rw [measureReal_def, Real.volume_pi_ball x₀ (half_pos hr), Fintype.card_fin,
      ENNReal.toReal_ofReal (pow_nonneg (by positivity) d), hV_eq]; field_simp; ring
  have hev_ubiq := hubiq_real x₀ hx₀ (r / 2) (half_pos hr)
    ((Metric.ball_subset_ball (by linarith)).trans hB_sub)
  have hev_ρ : ∀ᶠ k in Filter.atTop, ∀ i : Fin d, ρ k i < r / 4 :=
    Filter.eventually_all.mpr fun i ↦ (tendsto_order.mp (hρ_zero i)).2 (r / 4) (by positivity)
  obtain ⟨k₃, hk₃⟩ := Filter.eventually_atTop.mp (hev_ubiq.and hev_ρ)
  let K₀ : ℕ := max (max k₁ k₂) k₃
  have hρ_pos : ∀ k i, 0 < ρ k i := fun k i ↦ (hψ_pos k i).trans_le (hψ_le k i)
  have hextract : ∀ k ≥ K₀, ∃ F : Finset (Fin d → ℝ), (↑F : Set (Fin d → ℝ)) ⊆ J k ∧
      (↑F : Set (Fin d → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y (ρ k)) ∧
      (∀ y ∈ F, openAxisRect y (ρ k) ⊆ B) ∧
      κ * volume.real B ≤ (F.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ k i) := by
    intro k hk; obtain ⟨hubiq_k, hρ_lt_k⟩ := hk₃ k ((le_max_right _ _).trans hk)
    obtain ⟨F, hFJ, hF_disj, hF_sub, hF_vol⟩ :=
      exists_disjoint_rect_subfamily_in_ball hr (hρ_pos k) hρ_lt_k hubiq_k
    rw [hV'_eq, ← div_le_iff₀' (by positivity : (0 : ℝ) < 3 ^ d)] at hF_vol
    exact ⟨F, hFJ, hF_disj, hF_sub, (le_of_eq (by dsimp [κ]; field_simp)).trans hF_vol⟩
  let F_seq : ℕ → Finset (Fin d → ℝ) := fun k ↦ if hk : k ≥ K₀ then (hextract k hk).choose else ∅
  let E : ℕ → Set (Fin d → ℝ) := fun k ↦ ⋃ y ∈ F_seq k, openAxisRect y (ψ k)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k ↦
    (F_seq k).measurableSet_biUnion fun y _ ↦ measurableSet_openAxisRect y (ψ k)
  have hE_sub_B : ∀ k, E k ⊆ B := fun k ↦ by
    by_cases hk : k ≥ K₀
    · simp only [E, F_seq, hk, ↓reduceDIte]
      exact iUnion₂_subset fun y hy ↦
        (openAxisRect_mono y (hψ_le k)).trans ((hextract k hk).choose_spec.2.2.1 y hy)
    · simp [E, F_seq, hk]
  have hE_sub_stage : ∀ k, E k ⊆ ⋃ y ∈ J k, openAxisRect y (ψ k) := fun k ↦ by
    by_cases hk : k ≥ K₀
    · simp only [E, F_seq, hk, ↓reduceDIte]
      exact iUnion₂_subset fun y hy ↦ subset_biUnion_of_mem (u := fun z ↦ openAxisRect z (ψ k))
        ((hextract k hk).choose_spec.1 hy)
    · simp [E, F_seq, hk]
  let ν : Measure (Fin d → ℝ) := (volume B)⁻¹ • volume.restrict B
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_mul_cancel hB_ne0 hB_fin]⟩
  have hν_apply : ∀ A : Set (Fin d → ℝ), A ⊆ B → ν.real A = volume.real A / volume.real B := by
    intro A hAB
    rw [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def, div_eq_inv_mul]
    congr 2; rw [Measure.restrict_apply' Metric.isOpen_ball.measurableSet,
      inter_eq_self_of_subset_left hAB]
  have hF_vol_up : ∀ k ≥ K₀,
      ((F_seq k).card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ k i) ≤ volume.real B := by
    intro k hk; simp only [F_seq, hk, ↓reduceDIte]
    have h_eq : ((hextract k hk).choose.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ k i) =
        volume.real (⋃ y ∈ (hextract k hk).choose, openAxisRect y (ρ k)) := by
      rw [measureReal_biUnion_finset (hextract k hk).choose_spec.2.1
        (fun _ _ ↦ measurableSet_openAxisRect _ _) (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
        Finset.sum_congr rfl fun y _ ↦ volume_real_openAxisRect y (fun i ↦ (hρ_pos k i).le),
        Finset.sum_const, nsmul_eq_mul]
    rw [h_eq]; exact measureReal_mono (iUnion₂_subset (hextract k hk).choose_spec.2.2.1) hB_fin
  have hE_lower : ∀ k ≥ K₀, κ * (∏ i : Fin d, (ψ k i / ρ k i)) ≤ ν.real (E k) := by
    intro k hk; rw [hν_apply (E k) (hE_sub_B k), le_div_iff₀ hV_pos]
    simp only [E, F_seq, hk, ↓reduceDIte]
    let Fc := (hextract k hk).choose
    have hFk_disj_ψ : (Fc : Set (Fin d → ℝ)).PairwiseDisjoint (fun y ↦ openAxisRect y (ψ k)) :=
      (hextract k hk).choose_spec.2.1.mono fun y ↦ openAxisRect_mono y (hψ_le k)
    rw [measureReal_biUnion_finset hFk_disj_ψ (fun _ _ ↦ measurableSet_openAxisRect _ _)
      (fun _ _ ↦ (volume_openAxisRect_lt_top _ _).ne),
      Finset.sum_congr rfl fun y _ ↦ volume_real_openAxisRect y (fun i ↦ (hψ_pos k i).le),
      Finset.sum_const, nsmul_eq_mul]
    have hprod_ρ_pos : 0 < ∏ i : Fin d, ρ k i := Finset.prod_pos fun i _ ↦ hρ_pos k i
    have h_ratio_nn : 0 ≤ ∏ i : Fin d, (ψ k i / ρ k i) :=
      Finset.prod_nonneg fun i _ ↦ div_nonneg (hψ_pos k i).le (hρ_pos k i).le
    calc κ * (∏ i : Fin d, (ψ k i / ρ k i)) * volume.real B
        = (∏ i : Fin d, (ψ k i / ρ k i)) * (κ * volume.real B) := by ring
      _ ≤ (∏ i : Fin d, (ψ k i / ρ k i)) * ((Fc.card : ℝ) * (2 ^ d * ∏ i : Fin d, ρ k i)) :=
          mul_le_mul_of_nonneg_left (hextract k hk).choose_spec.2.2.2 h_ratio_nn
      _ = (Fc.card : ℝ) * (2 ^ d * ∏ i : Fin d, ψ k i) := by
          rw [Finset.prod_div_distrib]; field_simp [hprod_ρ_pos.ne']
  have hν_not_sum : ¬ Summable (fun k ↦ ν.real (E k)) := fun hsum ↦ hdiv <|
    (summable_nat_add_iff K₀).mp <| Summable.of_nonneg_of_le
      (fun _ ↦ Finset.prod_nonneg fun i _ ↦ div_nonneg (hψ_pos _ i).le (hρ_pos _ i).le)
      (fun k ↦ (le_inv_mul_iff₀ hκ_pos).mpr (hE_lower (k + K₀) (Nat.le_add_left K₀ k)))
      (((summable_nat_add_iff K₀).mpr hsum).mul_left κ⁻¹)
  have hcorr := rectLimsup_stage_correlation_le hκ_pos hc_r0 hc_r1 hV_pos hψ_pos hψ_le
    hψ_anti_ge hreg_ge ((le_max_left k₁ k₂).trans (le_max_left _ k₃))
    ((le_max_right k₁ k₂).trans (le_max_left _ k₃))
    (fun k hk ↦ by
      dsimp only [F_seq]; split_ifs with h'
      · exact absurd h' (not_le.mpr hk)
      · rfl)
    (fun k hk ↦ by
      dsimp only [F_seq]; split_ifs with h'
      · exact (hextract k h').choose_spec.2.1
      · exact absurd hk h')
    hF_vol_up (fun k hk ↦ by
      dsimp only [F_seq]; split_ifs with h'
      · exact (hextract k h').choose_spec.2.2.2
      · exact absurd hk h')
    (fun _ ↦ rfl) hE_sub_B hν_apply hν_not_sum
  have h_ks := ProbabilityTheory.inv_le_measureReal_limsup_of_frequently_correlation_le
    (μ := ν) hE_meas hCq_pos hcorr
  have h_limsup_sub : Filter.limsup E Filter.atTop ⊆ B ∩ rectLimsup J ψ := fun x hx ↦ by
    rw [mem_limsup_iff_frequently_mem] at hx; obtain ⟨k, hxk⟩ := hx.exists
    exact ⟨hE_sub_B k hxk, (rectLimsup_def J ψ ▸ mem_limsup_iff_frequently_mem).mpr
      (hx.mono fun m hm ↦ hE_sub_stage m hm)⟩
  have h_le_inter : C_q⁻¹ ≤ ν.real (B ∩ rectLimsup J ψ) :=
    h_ks.trans (measureReal_mono h_limsup_sub (measure_ne_top ν _))
  rwa [hν_apply (B ∩ rectLimsup J ψ) inter_subset_left, le_div_iff₀ hV_pos] at h_le_inter

/-- **Kleinbock–Wang Full-Measure Theorem for Rectangles (eventual antitonicity form)**:
under `IsLocallyUbiquitousRect J ρ`, `0 < ψ_k(i) ≤ ρ_k(i)`, eventual coordinatewise antitonicity
of `ψ`, `ρ_k(i) → 0`, `c`-regularity of `ρ` or `ψ`, and divergence of
`∑_k ∏_i (ψ_k(i) / ρ_k(i))`, the set `[0, 1]^d ∩ rectLimsup J ψ` has Lebesgue measure `1`. -/
theorem volume_inter_rectLimsup_eq_one_of_eventually_antitone
    {J : ℕ → Set (Fin d → ℝ)} {ρ ψ : ℕ → Fin d → ℝ}
    (hubiq : IsLocallyUbiquitousRect J ρ) (hψ_pos : ∀ k i, 0 < ψ k i)
    (hψ_le : ∀ k i, ψ k i ≤ ρ k i) (hψ_anti : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ i : Fin d, ψ (k + 1) i ≤ ψ k i)
    (hρ_zero : ∀ i : Fin d, Filter.Tendsto (fun k ↦ ρ k i) Filter.atTop (nhds 0))
    (hreg : (∃ c, IsSeqCRegular c ρ) ∨ (∃ c, IsSeqCRegular c ψ))
    (hdiv : ¬ Summable (fun k : ℕ ↦ ∏ i : Fin d, (ψ k i / ρ k i))) :
    volume (Set.Icc (0 : Fin d → ℝ) 1 ∩ rectLimsup J ψ) = 1 := by
  obtain ⟨γ, hγ_pos, hdens_box⟩ := exists_uniform_pos_density_rectLimsup_eventually_antitone
    hubiq hψ_pos hψ_le hψ_anti hρ_zero hreg hdiv
  let K : Set (Fin d → ℝ) := Set.Icc 0 1
  let μ : Measure (Fin d → ℝ) := (volume : Measure (Fin d → ℝ)).restrict K
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc_pi]; simp⟩
  have hK_compl : μ Kᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hE_meas : MeasurableSet (rectLimsup J ψ) := measurableSet_rectLimsup J ψ
  have hμ_eq_one : μ (rectLimsup J ψ) = 1 := by
    refine measure_eq_one_of_forall_pos_density_measureReal hK_compl
      (isLocallyDoublingOn_volume_Icc_pi d) hE_meas.nullMeasurableSet
      (c := γ / 4 ^ d) (by positivity) fun x hx ↦ ⟨1, zero_lt_one, fun r hr hle ↦ ?_⟩
    obtain ⟨y, hyK, hy_sub⟩ := exists_subball_subset_ball_inter_Icc hx hr hle
    have hy_in_K : Metric.ball y (r / 4) ⊆ K := hy_sub.trans inter_subset_right
    have hy_in_B : Metric.ball y (r / 4) ⊆ Metric.ball x r := hy_sub.trans inter_subset_left
    have hB_fin : volume (Metric.ball x r) ≠ ⊤ := by
      rw [Real.volume_pi_ball x hr]; exact ENNReal.ofReal_ne_top
    have hμ_ball_le : μ.real (Metric.ball x r) ≤ (2 * r) ^ d := by
      calc μ.real (Metric.ball x r)
          ≤ volume.real (Metric.ball x r) := ENNReal.toReal_mono hB_fin <| by
            rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
            exact measure_mono inter_subset_left
        _ = (2 * r) ^ d := by
            rw [measureReal_def, Real.volume_pi_ball x hr, Fintype.card_fin,
              ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)]
    have hvol_y : volume.real (Metric.ball y (r / 4)) = (r / 2) ^ d := by
      rw [measureReal_def, Real.volume_pi_ball y (by positivity), Fintype.card_fin,
        ENNReal.toReal_ofReal (pow_nonneg (by positivity) d)]
      congr 1; ring
    have hμ_inter_ge : volume.real (Metric.ball y (r / 4) ∩ rectLimsup J ψ) ≤
        μ.real (rectLimsup J ψ ∩ Metric.ball x r) := by
      rw [measureReal_def, measureReal_def,
        Measure.restrict_apply (hE_meas.inter Metric.isOpen_ball.measurableSet)]
      refine ENNReal.toReal_mono ?_
        (measure_mono fun z ⟨hzy, hzE⟩ ↦ ⟨⟨hzE, hy_in_B hzy⟩, hy_in_K hzy⟩)
      refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
      rw [Real.volume_Icc_pi]; exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
    calc (γ / 4 ^ d) * μ.real (Metric.ball x r)
        ≤ (γ / 4 ^ d) * (2 * r) ^ d := mul_le_mul_of_nonneg_left hμ_ball_le (by positivity)
      _ = γ * volume.real (Metric.ball y (r / 4)) := by
          rw [hvol_y, show (2 * r : ℝ) ^ d = 4 ^ d * (r / 2) ^ d by rw [← mul_pow]; ring_nf]
          field_simp
      _ ≤ volume.real (Metric.ball y (r / 4) ∩ rectLimsup J ψ) :=
          hdens_box y hyK (r / 4) (by positivity) hy_in_K
      _ ≤ μ.real (rectLimsup J ψ ∩ Metric.ball x r) := hμ_inter_ge
  rwa [Measure.restrict_apply hE_meas, Set.inter_comm] at hμ_eq_one

/-- **Kleinbock–Wang Full-Measure Theorem for Rectangles**: let `J : ℕ → Set (Fin d → ℝ)` be
locally ubiquitous on `[0, 1]^d` with respect to radii `ρ`, let `0 < ψ k i ≤ ρ k i` with `ψ`
coordinatewise antitone and `ρ k i → 0`, suppose either `ρ` or `ψ` is `c`-regular, and suppose
`∑_k ∏_i (ψ k i / ρ k i) = ∞`. Then `volume ([0, 1]^d ∩ rectLimsup J ψ) = 1`. -/
theorem volume_inter_rectLimsup_eq_one {J : ℕ → Set (Fin d → ℝ)} {ρ ψ : ℕ → Fin d → ℝ}
    (hubiq : IsLocallyUbiquitousRect J ρ) (hψ_pos : ∀ k i, 0 < ψ k i)
    (hψ_le : ∀ k i, ψ k i ≤ ρ k i) (hψ_anti : ∀ i : Fin d, Antitone (fun k ↦ ψ k i))
    (hρ_zero : ∀ i : Fin d, Filter.Tendsto (fun k ↦ ρ k i) Filter.atTop (nhds 0))
    (hreg : (∃ c, IsSeqCRegular c ρ) ∨ (∃ c, IsSeqCRegular c ψ))
    (hdiv : ¬ Summable (fun k : ℕ ↦ ∏ i : Fin d, (ψ k i / ρ k i))) :
    volume (Set.Icc (0 : Fin d → ℝ) 1 ∩ rectLimsup J ψ) = 1 :=
  volume_inter_rectLimsup_eq_one_of_eventually_antitone hubiq hψ_pos hψ_le
    ⟨0, fun k _ i ↦ hψ_anti i (Nat.le_succ k)⟩ hρ_zero hreg hdiv

/-- **Kleinbock–Wang Subset / Ball Full-Measure Corollary**: under the hypotheses of
`volume_inter_rectLimsup_eq_one`, every subset `B ⊆ [0, 1]^d` (and in particular every open ball
`B ⊆ [0, 1]^d`) satisfies `volume (B ∩ rectLimsup J ψ) = volume B`. -/
theorem volume_ball_inter_rectLimsup_eq {J : ℕ → Set (Fin d → ℝ)} {ρ ψ : ℕ → Fin d → ℝ}
    (hubiq : IsLocallyUbiquitousRect J ρ) (hψ_pos : ∀ k i, 0 < ψ k i)
    (hψ_le : ∀ k i, ψ k i ≤ ρ k i) (hψ_anti : ∀ i : Fin d, Antitone (fun k ↦ ψ k i))
    (hρ_zero : ∀ i : Fin d, Filter.Tendsto (fun k ↦ ρ k i) Filter.atTop (nhds 0))
    (hreg : (∃ c, IsSeqCRegular c ρ) ∨ (∃ c, IsSeqCRegular c ψ))
    (hdiv : ¬ Summable (fun k : ℕ ↦ ∏ i : Fin d, (ψ k i / ρ k i)))
    {B : Set (Fin d → ℝ)} (hB_sub : B ⊆ Set.Icc (0 : Fin d → ℝ) 1) :
    volume (B ∩ rectLimsup J ψ) = volume B := by
  have hfull := volume_inter_rectLimsup_eq_one hubiq hψ_pos hψ_le hψ_anti hρ_zero hreg hdiv
  have h_cube_vol : volume (Set.Icc (0 : Fin d → ℝ) 1) = 1 := by rw [Real.volume_Icc_pi]; simp
  have h_diff_zero : volume (Set.Icc (0 : Fin d → ℝ) 1 \ rectLimsup J ψ) = 0 := by
    have h_add := measure_inter_add_sdiff (Set.Icc (0 : Fin d → ℝ) 1) (measurableSet_rectLimsup J ψ)
      (μ := volume)
    rw [hfull, h_cube_vol] at h_add
    exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (by rw [add_zero]; exact h_add)
  refine le_antisymm (measure_mono inter_subset_left) ?_
  have hB_cov : B ⊆ (B ∩ rectLimsup J ψ) ∪ (Set.Icc (0 : Fin d → ℝ) 1 \ rectLimsup J ψ) :=
    fun x hx ↦ (Classical.em (x ∈ rectLimsup J ψ)).elim
      (fun hxE ↦ Or.inl ⟨hx, hxE⟩) (fun hxE ↦ Or.inr ⟨hB_sub hx, hxE⟩)
  exact (measure_mono hB_cov).trans ((measure_union_le _ _).trans (by rw [h_diff_zero, add_zero]))

end KleinbockWang

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Positive witness for `IsSeqCRegular`: `ρ k i = (2 : ℝ)⁻¹ ^ k` is `(1 / 2)`-regular. -/
theorem isSeqCRegular_geometric (d : ℕ) :
    IsSeqCRegular (1 / 2 : ℝ) (fun k (_ : Fin d) ↦ (2 : ℝ)⁻¹ ^ k) :=
  ⟨by norm_num, by norm_num, 0, fun k _ _ ↦ by dsimp only; rw [pow_succ']; linarith⟩

/-- Negative witness for `IsSeqCRegular` on nontrivial `Fin (d + 1) → ℝ`: the constant positive
sequence `ρ k i = 1` fails `IsSeqCRegular c` for every `c : ℝ`. -/
theorem not_isSeqCRegular_const_one (d : ℕ) (c : ℝ) :
    ¬ IsSeqCRegular c (fun _ (_ : Fin (d + 1)) ↦ (1 : ℝ)) := by
  rintro ⟨_, hc1, k₀, hstep⟩; linarith [hstep k₀ le_rfl 0]

/-- Positive witness for `IsLocallyUbiquitousRect`: the full unit-cube center sequence
`J k = [0, 1]^d` is locally ubiquitous with respect to any positive radii `ρ`. -/
theorem isLocallyUbiquitousRect_Icc {d : ℕ} {ρ : ℕ → Fin d → ℝ} (hρ : ∀ k i, 0 < ρ k i) :
    IsLocallyUbiquitousRect (fun _ : ℕ ↦ Set.Icc (0 : Fin d → ℝ) 1) ρ := by
  refine ⟨1, zero_lt_one, fun x₀ _ r _ hB_sub ↦ Eventually.of_forall fun k ↦ ?_⟩
  rw [ENNReal.ofReal_one, one_mul]
  exact measure_mono fun x hx ↦ ⟨hx, mem_biUnion (hB_sub hx) (self_mem_openAxisRect (hρ k))⟩

/-- Negative witness for `IsLocallyUbiquitousRect` on `[0, 1]^(d + 1)`: the empty center sequence
`J k = ∅` is not locally ubiquitous with respect to any radii `ρ`. -/
theorem not_isLocallyUbiquitousRect_empty (d : ℕ) (ρ : ℕ → Fin (d + 1) → ℝ) :
    ¬ IsLocallyUbiquitousRect (fun _ : ℕ ↦ (∅ : Set (Fin (d + 1) → ℝ))) ρ := by
  rintro ⟨c, hc, hubiq⟩
  let x₀ : Fin (d + 1) → ℝ := fun _ ↦ 1 / 2
  have hx₀ : x₀ ∈ Set.Icc (0 : Fin (d + 1) → ℝ) 1 :=
    ⟨fun _ ↦ by norm_num [x₀], fun _ ↦ by norm_num [x₀]⟩
  have hB_sub : Metric.ball x₀ (1 / 4) ⊆ Set.Icc (0 : Fin (d + 1) → ℝ) 1 := fun y hy ↦ by
    have hy_coord : ∀ i, |y i - 1 / 2| < 1 / 4 := fun i ↦ by
      simpa [x₀, Real.dist_eq] using (dist_pi_lt_iff (by norm_num)).mp (Metric.mem_ball.mp hy) i
    exact ⟨fun i ↦ by change 0 ≤ y i; linarith [(abs_lt.mp (hy_coord i)).1],
      fun i ↦ by change y i ≤ 1; linarith [(abs_lt.mp (hy_coord i)).2]⟩
  obtain ⟨k, hk⟩ := (hubiq x₀ hx₀ (1 / 4) (by norm_num) hB_sub).exists
  simp only [mem_empty_iff_false, iUnion_of_empty, iUnion_empty, inter_empty, measure_empty,
    Real.volume_pi_ball x₀ (by norm_num : (0 : ℝ) < 1 / 4), Fintype.card_fin] at hk
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal c * ENNReal.ofReal ((2 * (1 / 4 : ℝ)) ^ (d + 1)) :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  exact (not_le_of_gt hpos) hk

/-- Hypothesis-sharpness witness on `Fin 1 → ℝ`: when divergence of `∑_k ∏_i (ψ_k(i) / ρ_k(i))` is
replaced by summability, dyadic grid centers `J_k = {m / 2^k : 0 ≤ m ≤ 2^k}` with
`ρ_k = 2^{-k}` and `ψ_k = 4^{-(k + 1)}` satisfy all other hypotheses of
`volume_inter_rectLimsup_eq_one`, yet `volume ([0, 1]^1 ∩ rectLimsup J ψ) = 0`. -/
theorem volume_inter_rectLimsup_eq_zero_of_summable_witness :
    ∃ (J : ℕ → Set (Fin 1 → ℝ)) (ρ ψ : ℕ → Fin 1 → ℝ),
      IsLocallyUbiquitousRect J ρ ∧ (∀ k i, 0 < ψ k i) ∧ (∀ k i, ψ k i ≤ ρ k i) ∧
      (∀ i, Antitone (fun k ↦ ψ k i)) ∧
      (∀ i, Filter.Tendsto (fun k ↦ ρ k i) Filter.atTop (nhds 0)) ∧
      IsSeqCRegular (1 / 2) ρ ∧ Summable (fun k : ℕ ↦ ∏ i : Fin 1, (ψ k i / ρ k i)) ∧
      volume (Set.Icc (0 : Fin 1 → ℝ) 1 ∩ rectLimsup J ψ) = 0 := by
  classical
  let pt (k m : ℕ) : Fin 1 → ℝ := fun _ ↦ (m : ℝ) / (2 : ℝ) ^ k
  let G (k : ℕ) : Finset (Fin 1 → ℝ) := (Finset.range (2 ^ k + 1)).image (pt k)
  let J (k : ℕ) : Set (Fin 1 → ℝ) := (G k : Set (Fin 1 → ℝ))
  let ρ : ℕ → Fin 1 → ℝ := fun k _ ↦ (1 / 2 : ℝ) ^ k
  let ψ : ℕ → Fin 1 → ℝ := fun k _ ↦ (1 / 4 : ℝ) ^ (k + 1)
  have hubiq : IsLocallyUbiquitousRect J ρ := by
    refine ⟨1, zero_lt_one, fun x₀ _ r _ hB_sub ↦ Eventually.of_forall fun k ↦ ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    refine measure_mono fun x hx ↦ ⟨hx, ?_⟩
    have hxI := hB_sub hx; have hx0 : 0 ≤ x 0 := hxI.1 0; have hx1 : x 0 ≤ 1 := hxI.2 0
    let m : ℕ := ⌊x 0 * (2 : ℝ) ^ k⌋₊
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hm_le : m ≤ 2 ^ k := Nat.floor_le_of_le <|
      (mul_le_mul_of_nonneg_right hx1 h2k_pos.le).trans_eq (by push_cast; ring)
    have hm_mem : pt k m ∈ J k :=
      Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
    refine mem_biUnion hm_mem fun i ↦ ?_
    rw [Subsingleton.elim i 0]
    have hd1 : (m : ℝ) / (2 : ℝ) ^ k ≤ x 0 :=
      (div_le_iff₀ h2k_pos).mpr (Nat.floor_le (mul_nonneg hx0 h2k_pos.le))
    have hd2 : x 0 < (m : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k := by
      rw [← add_div, lt_div_iff₀ h2k_pos]; exact Nat.lt_floor_add_one _
    dsimp only [pt, ρ]; rw [one_div_pow 2 k, abs_lt]; constructor <;> linarith
  have hψ_pos : ∀ k i, 0 < ψ k i := fun k _ ↦ by dsimp only [ψ]; positivity
  have hψ_le : ∀ k i, ψ k i ≤ ρ k i := fun k _ ↦ by
    dsimp only [ψ, ρ]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2) _).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k))
  have hψ_anti : ∀ i : Fin 1, Antitone (fun k ↦ ψ k i) := fun _ _ _ hjk ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.add_le_add_right hjk 1)
  have hρ_zero : ∀ i : Fin 1, Filter.Tendsto (fun k ↦ ρ k i) Filter.atTop (nhds 0) :=
    fun _ ↦ tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hreg : IsSeqCRegular (1 / 2) ρ :=
    ⟨by norm_num, by norm_num, 0, fun k _ _ ↦ by dsimp only [ρ]; rw [pow_succ']⟩
  have h2_sq_pow : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hratio_eq : (fun k : ℕ ↦ ∏ i : Fin 1, (ψ k i / ρ k i)) =
      fun k : ℕ ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k; simp only [Fin.prod_univ_one, ψ, ρ, pow_succ', one_div_pow]
    field_simp; exact h2_sq_pow k
  have hsum : Summable (fun k : ℕ ↦ ∏ i : Fin 1, (ψ k i / ρ k i)) := by
    rw [hratio_eq]; exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hvol_stage : ∀ k : ℕ,
      volume (⋃ y ∈ J k, openAxisRect y (ψ k)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k ↦ by
    have hcard : (G k).card ≤ 2 * 2 ^ k := Finset.card_image_le.trans <| by
      rw [Finset.card_range]; have := Nat.one_le_pow k 2 (by omega); omega
    calc volume (⋃ y ∈ J k, openAxisRect y (ψ k))
        ≤ ∑ y ∈ G k, volume (openAxisRect y (ψ k)) := by
          simpa [J] using measure_biUnion_finset_le (G k) (fun y ↦ openAxisRect y (ψ k))
      _ = (G k).card • ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ (k + 1)) := by
          rw [Finset.sum_congr rfl fun y _ ↦ volume_openAxisRect y (fun i ↦ (hψ_pos k i).le),
            Finset.sum_const, Fin.prod_univ_one, pow_one]
      _ ≤ (2 * 2 ^ k : ℕ) • ENNReal.ofReal (2 * (1 / 4 : ℝ) ^ (k + 1)) :=
          nsmul_le_nsmul_left (by positivity) hcard
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
          rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1; push_cast; simp only [pow_succ', one_div_pow]; field_simp; rw [h2_sq_pow k]; ring
  have htsum_lt : (∑' k : ℕ, volume (⋃ y ∈ J k, openAxisRect y (ψ k))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hvol_stage)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_ne_top
  refine ⟨J, ρ, ψ, hubiq, hψ_pos, hψ_le, hψ_anti, hρ_zero, hreg, hsum,
    measure_mono_null inter_subset_right ?_⟩
  rw [rectLimsup_def]; exact measure_limsup_atTop_eq_zero htsum_lt

end Witnesses

end MeasureTheory

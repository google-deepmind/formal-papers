module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Minkowski Content, Minkowski–Bouligand Dimension, and Euclidean Sausage Geometry

This module develops Minkowski sausages (`Metric.cthickening`), the Euclidean unit-ball volume
normalization constant `MeasureTheory.unitBallVolConst`, normalized and unnormalized Minkowski
content ratios (`MeasureTheory.minkowskiRatio`, `MeasureTheory.minkowskiUnnormRatio`), upper and
lower Minkowski contents (`MeasureTheory.upperMinkowskiContent`,
`MeasureTheory.lowerMinkowskiContent`, `MeasureTheory.HasMinkowskiContent`), Minkowski
non-degeneracy (`MeasureTheory.IsMinkowskiNonDegenerate`), upper and lower Minkowski–Bouligand
dimensions (`MeasureTheory.upperMinkowskiBouligandDim`,
`MeasureTheory.lowerMinkowskiBouligandDim`), and exact
geometric scaling and monotonicity properties of Euclidean Minkowski sausages (including
Kneser–Stachó monotonicity and additivity across radially separated shells).

## Main declarations

- `MeasureTheory.unitBallVolConst`, `MeasureTheory.unitBallVolConst_def`,
  `MeasureTheory.unitBallVolConst_pos`, `MeasureTheory.unitBallVolConst_nonneg`,
  `MeasureTheory.unitBallVolConst_zero`, `MeasureTheory.unitBallVolConst_one`,
  `MeasureTheory.unitBallVolConst_two`, `MeasureTheory.volume_closedBall_eq_unitBallVolConst`:
  the ball-volume constant $\gamma_x = \pi^{x/2} / \Gamma(x/2 + 1)$ and exact closed-ball volume
  in `EuclideanSpace ℝ (Fin n)` for every `n : ℕ`.
- `MeasureTheory.minkowskiRatio`, `MeasureTheory.minkowskiUnnormRatio`,
  `MeasureTheory.minkowskiRatio_def`, `MeasureTheory.minkowskiUnnormRatio_def`,
  `MeasureTheory.minkowskiRatio_eq_div_unitBallVolConst`: normalized and unnormalized Minkowski
  ratios.
- `MeasureTheory.upperMinkowskiContent`, `MeasureTheory.lowerMinkowskiContent`,
  `MeasureTheory.HasMinkowskiContent`,
  `MeasureTheory.lowerMinkowskiContent_le_upperMinkowskiContent`,
  `MeasureTheory.upperMinkowskiContent_mono`, `MeasureTheory.lowerMinkowskiContent_mono`,
  `MeasureTheory.cthickening_closure_eq`, `MeasureTheory.upperMinkowskiContent_closure`,
  `MeasureTheory.lowerMinkowskiContent_closure`, `MeasureTheory.hasMinkowskiContent_iff_tendsto`:
  upper/lower Minkowski contents and exact Minkowski content.
- `MeasureTheory.IsMinkowskiNonDegenerate`, `MeasureTheory.isMinkowskiNonDegenerate_def`,
  `MeasureTheory.isMinkowskiNonDegenerate_iff`, `MeasureTheory.IsMinkowskiNonDegenerate.nonempty`,
  `MeasureTheory.volume_cthickening_eq_top_of_not_isBounded`,
  `MeasureTheory.IsMinkowskiNonDegenerate.isBounded`,
  `MeasureTheory.IsMinkowskiNonDegenerate.nonneg`,
  `MeasureTheory.IsMinkowskiNonDegenerate.le_dim`, `MeasureTheory.IsMinkowskiNonDegenerate.union`,
  `MeasureTheory.IsMinkowskiNonDegenerate.of_two_sided_eventually`: Minkowski non-degeneracy and
  its structural consequences.
- `MeasureTheory.upperMinkowskiBouligandDim`, `MeasureTheory.lowerMinkowskiBouligandDim`,
  `MeasureTheory.lowerMinkowskiBouligandDim_le_upperMinkowskiBouligandDim`,
  `MeasureTheory.tendsto_minkowskiRatio_zero_iff`, `MeasureTheory.tendsto_minkowskiRatio_top_iff`,
  `MeasureTheory.IsMinkowskiNonDegenerate.upperMinkowskiBouligandDim_eq`,
  `MeasureTheory.IsMinkowskiNonDegenerate.lowerMinkowskiBouligandDim_eq`,
  `MeasureTheory.minkowskiBouligandDim_eq_of_two_sided_tendsto`: Minkowski–Bouligand dimensions.
- `MeasureTheory.cthickening_smul_of_pos`, `MeasureTheory.volume_cthickening_smul_of_pos`,
  `MeasureTheory.volume_cthickening_mul_le`, `MeasureTheory.volume_cthickening_mul_ge`,
  `MeasureTheory.volume_cthickening_ne_top_of_isBounded`,
  `MeasureTheory.IsMinkowskiNonDegenerate.volume_cthickening_ne_top`,
  `MeasureTheory.volume_cthickening_two_sided_ennreal_of_isMinkowskiNonDegenerate`,
  `MeasureTheory.volume_cthickening_two_sided_of_isMinkowskiNonDegenerate`,
  `MeasureTheory.cthickening_biUnion_finset`,
  `MeasureTheory.volume_cthickening_inter_eq_zero_of_norm_sep`,
  `MeasureTheory.volume_cthickening_union_eq_add_of_norm_sep`,
  `MeasureTheory.volume_cthickening_biUnion_smul_eq_sum`: homothety scaling, Kneser–Stachó
  monotonicity, two-sided non-degenerate tube bounds, and shell-separation volume additivity.

## References

* Siniša Miličić, *Box counting dimensions of generalised fractal nests*, arXiv:1802.00870
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped ENNReal InnerProductSpace MeasureTheory NNReal Pointwise Topology

namespace MeasureTheory

/-! ### Unit Ball Volume Normalization Constant -/

section UnitBallVolConst

/-- The $x$-dimensional Euclidean unit-ball volume normalization constant
$\gamma_x = \pi^{x/2} / \Gamma(x/2 + 1)$. -/
noncomputable def unitBallVolConst (x : ℝ) : ℝ :=
  Real.pi ^ (x / 2) / Real.Gamma (x / 2 + 1)

/-- Definitional unfolding of `MeasureTheory.unitBallVolConst`. -/
theorem unitBallVolConst_def (x : ℝ) :
    unitBallVolConst x = Real.pi ^ (x / 2) / Real.Gamma (x / 2 + 1) :=
  rfl

/-- Positivity of `MeasureTheory.unitBallVolConst` for `x > -2`. -/
theorem unitBallVolConst_pos {x : ℝ} (hx : -2 < x) : 0 < unitBallVolConst x :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos (x / 2))
    (Real.Gamma_pos_of_pos (by linarith))

/-- Nonnegativity of `MeasureTheory.unitBallVolConst` for `x > -2`. -/
theorem unitBallVolConst_nonneg {x : ℝ} (hx : -2 < x) : 0 ≤ unitBallVolConst x :=
  (unitBallVolConst_pos hx).le

/-- Evaluation `unitBallVolConst 0 = 1`. -/
@[simp, grind =]
theorem unitBallVolConst_zero : unitBallVolConst 0 = 1 := by
  simp [unitBallVolConst_def, Real.Gamma_one]

/-- Evaluation `unitBallVolConst 1 = 2`. -/
@[simp, grind =]
theorem unitBallVolConst_one : unitBallVolConst 1 = 2 := by
  rw [unitBallVolConst_def, ← Real.sqrt_eq_rpow]
  have hgam : Real.Gamma (1 / 2 + 1) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgam]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi]

/-- Evaluation `unitBallVolConst 2 = Real.pi`. -/
@[simp, grind =]
theorem unitBallVolConst_two : unitBallVolConst 2 = Real.pi := by
  simp [unitBallVolConst_def, Real.Gamma_add_one, Real.Gamma_one]

/-- Exact Lebesgue volume of a closed ball of radius `r ≥ 0` in `EuclideanSpace ℝ (Fin n)` for
every `n : ℕ`. -/
theorem volume_closedBall_eq_unitBallVolConst {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (Metric.closedBall x r) = ENNReal.ofReal (unitBallVolConst n * r ^ n) := by
  cases n with
  | zero =>
    have hx0 : x = 0 := Subsingleton.elim x 0
    have hmem : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Metric.closedBall x r := by
      simpa [hx0] using Metric.mem_closedBall_self (x := (0 : EuclideanSpace ℝ (Fin 0))) hr
    rw [volume_euclideanSpace_eq_dirac, Measure.dirac_apply_of_mem hmem]
    simp
  | succ k =>
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin, ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (pow_nonneg hr _), mul_comm (r ^ (k + 1))]
    congr 2
    rw [unitBallVolConst_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul Real.pi_pos.le]
    ring_nf

end UnitBallVolConst

/-! ### Minkowski Ratios and Contents -/

section MinkowskiContent

/-- The normalized $d$-dimensional Minkowski $\varepsilon$-ratio of $S \subseteq \mathbb{R}^n$,
namely $\mathrm{vol}(N_\varepsilon(S)) / (\gamma_{n - d} \varepsilon^{n - d})$. -/
noncomputable def minkowskiRatio {n : ℕ} (d ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    ℝ≥0∞ :=
  volume (Metric.cthickening ε S) /
    (ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) * ENNReal.ofReal (ε ^ ((n : ℝ) - d)))

/-- The unnormalized $d$-dimensional Minkowski $\varepsilon$-ratio of $S \subseteq \mathbb{R}^n$,
namely $\mathrm{vol}(N_\varepsilon(S)) / \varepsilon^{n - d}$. -/
noncomputable def minkowskiUnnormRatio {n : ℕ} (d ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    ℝ≥0∞ :=
  volume (Metric.cthickening ε S) / ENNReal.ofReal (ε ^ ((n : ℝ) - d))

/-- Definitional unfolding of `MeasureTheory.minkowskiRatio`. -/
theorem minkowskiRatio_def {n : ℕ} (d ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiRatio d ε S =
      volume (Metric.cthickening ε S) /
        (ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) * ENNReal.ofReal (ε ^ ((n : ℝ) - d))) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.minkowskiUnnormRatio`. -/
theorem minkowskiUnnormRatio_def {n : ℕ} (d ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiUnnormRatio d ε S =
      volume (Metric.cthickening ε S) / ENNReal.ofReal (ε ^ ((n : ℝ) - d)) :=
  rfl

/-- Relates the normalized and unnormalized Minkowski ratios by dividing by
$\gamma_{n - d} > 0$. -/
theorem minkowskiRatio_eq_div_unitBallVolConst {n : ℕ} {d : ℝ} (hd : -2 < (n : ℝ) - d)
    (ε : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiRatio d ε S =
      minkowskiUnnormRatio d ε S / ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) := by
  have hγ : 0 < unitBallVolConst ((n : ℝ) - d) := unitBallVolConst_pos hd
  have hγ_ne0 : ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hγ).ne'
  rw [minkowskiRatio_def, minkowskiUnnormRatio_def, ENNReal.div_eq_inv_mul,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl hγ_ne0) (.inl ENNReal.ofReal_ne_top)]
  ring

/-- The $d$-dimensional upper Minkowski content of $S \subseteq \mathbb{R}^n$. -/
noncomputable def upperMinkowskiContent {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    ℝ≥0∞ :=
  Filter.limsup (fun ε : ℝ ↦ minkowskiRatio d ε S) (𝓝[>] 0)

/-- The $d$-dimensional lower Minkowski content of $S \subseteq \mathbb{R}^n$. -/
noncomputable def lowerMinkowskiContent {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    ℝ≥0∞ :=
  Filter.liminf (fun ε : ℝ ↦ minkowskiRatio d ε S) (𝓝[>] 0)

/-- A set $S \subseteq \mathbb{R}^n$ has $d$-dimensional Minkowski content equal to `c` if both its
lower and upper Minkowski contents equal `c`. -/
def HasMinkowskiContent {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) (c : ℝ≥0∞) :
    Prop :=
  lowerMinkowskiContent d S = c ∧ upperMinkowskiContent d S = c

/-- Definitional unfolding of `MeasureTheory.upperMinkowskiContent`. -/
theorem upperMinkowskiContent_def {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    upperMinkowskiContent d S = Filter.limsup (fun ε : ℝ ↦ minkowskiRatio d ε S) (𝓝[>] 0) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.lowerMinkowskiContent`. -/
theorem lowerMinkowskiContent_def {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    lowerMinkowskiContent d S = Filter.liminf (fun ε : ℝ ↦ minkowskiRatio d ε S) (𝓝[>] 0) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.HasMinkowskiContent`. -/
theorem hasMinkowskiContent_def {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ≥0∞) :
    HasMinkowskiContent d S c = (lowerMinkowskiContent d S = c ∧ upperMinkowskiContent d S = c) :=
  rfl

/-- Conjunction characterization of `MeasureTheory.HasMinkowskiContent`. -/
@[simp, grind =]
theorem hasMinkowskiContent_iff {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n)))
    (c : ℝ≥0∞) :
    HasMinkowskiContent d S c ↔ lowerMinkowskiContent d S = c ∧ upperMinkowskiContent d S = c :=
  Iff.rfl

/-- Lower Minkowski content is at most upper Minkowski content. -/
theorem lowerMinkowskiContent_le_upperMinkowskiContent {n : ℕ} (d : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    lowerMinkowskiContent d S ≤ upperMinkowskiContent d S :=
  Filter.liminf_le_limsup

private lemma minkowskiRatio_mono_set {n : ℕ} (d ε : ℝ)
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hAB : A ⊆ B) :
    minkowskiRatio d ε A ≤ minkowskiRatio d ε B :=
  ENNReal.div_le_div_right (measure_mono (Metric.cthickening_subset_of_subset ε hAB)) _

/-- Subset monotonicity of upper Minkowski content. -/
@[gcongr]
theorem upperMinkowskiContent_mono {n : ℕ} (d : ℝ) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) :
    upperMinkowskiContent d A ≤ upperMinkowskiContent d B :=
  Filter.limsup_le_limsup (Eventually.of_forall fun ε ↦ minkowskiRatio_mono_set d ε hAB)

/-- Subset monotonicity of lower Minkowski content. -/
@[gcongr]
theorem lowerMinkowskiContent_mono {n : ℕ} (d : ℝ) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAB : A ⊆ B) :
    lowerMinkowskiContent d A ≤ lowerMinkowskiContent d B :=
  Filter.liminf_le_liminf (Eventually.of_forall fun ε ↦ minkowskiRatio_mono_set d ε hAB)

/-- Closed thickening of the closure agrees with closed thickening of the original set. -/
theorem cthickening_closure_eq {α : Type*} [PseudoEMetricSpace α] (ε : ℝ) (S : Set α) :
    Metric.cthickening ε (closure S) = Metric.cthickening ε S :=
  Metric.cthickening_closure

/-- Upper Minkowski content is invariant under taking topological closure. -/
@[simp]
theorem upperMinkowskiContent_closure {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    upperMinkowskiContent d (closure S) = upperMinkowskiContent d S := by
  simp only [upperMinkowskiContent_def, minkowskiRatio_def, cthickening_closure_eq]

/-- Lower Minkowski content is invariant under taking topological closure. -/
@[simp]
theorem lowerMinkowskiContent_closure {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    lowerMinkowskiContent d (closure S) = lowerMinkowskiContent d S := by
  simp only [lowerMinkowskiContent_def, minkowskiRatio_def, cthickening_closure_eq]

/-- Exact Minkowski content holds if and only if the Minkowski ratio converges along `𝓝[>] 0`. -/
theorem hasMinkowskiContent_iff_tendsto {n : ℕ} {d : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    {c : ℝ≥0∞} :
    HasMinkowskiContent d S c ↔
      Filter.Tendsto (fun ε : ℝ ↦ minkowskiRatio d ε S) (𝓝[>] 0) (𝓝 c) := by
  rw [hasMinkowskiContent_iff, lowerMinkowskiContent_def, upperMinkowskiContent_def]
  exact ⟨fun ⟨hinf, hsup⟩ ↦ tendsto_of_liminf_eq_limsup hinf hsup,
    fun ht ↦ ⟨ht.liminf_eq, ht.limsup_eq⟩⟩

end MinkowskiContent

/-! ### Minkowski Non-Degeneracy -/

section NonDegenerate

/-- A set $S \subseteq \mathbb{R}^n$ is $d$-Minkowski non-degenerate if its $d$-dimensional lower
Minkowski content is strictly positive and its $d$-dimensional upper Minkowski content is finite. -/
def IsMinkowskiNonDegenerate {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  0 < lowerMinkowskiContent d S ∧ upperMinkowskiContent d S < ⊤

/-- Definitional unfolding of `MeasureTheory.IsMinkowskiNonDegenerate`. -/
theorem isMinkowskiNonDegenerate_def {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsMinkowskiNonDegenerate d S =
      (0 < lowerMinkowskiContent d S ∧ upperMinkowskiContent d S < ⊤) :=
  rfl

/-- Logical characterization of `MeasureTheory.IsMinkowskiNonDegenerate`. -/
@[simp, grind =]
theorem isMinkowskiNonDegenerate_iff {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsMinkowskiNonDegenerate d S ↔
      0 < lowerMinkowskiContent d S ∧ upperMinkowskiContent d S < ⊤ :=
  Iff.rfl

/-- Closure invariance of `MeasureTheory.IsMinkowskiNonDegenerate`. -/
theorem isMinkowskiNonDegenerate_closure {n : ℕ} (d : ℝ) (S : Set (EuclideanSpace ℝ (Fin n))) :
    IsMinkowskiNonDegenerate d (closure S) ↔ IsMinkowskiNonDegenerate d S := by
  simp only [isMinkowskiNonDegenerate_iff, lowerMinkowskiContent_closure,
    upperMinkowskiContent_closure]

/-- Every $d$-Minkowski non-degenerate set is nonempty. -/
theorem IsMinkowskiNonDegenerate.nonempty {n : ℕ} {d : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsMinkowskiNonDegenerate d S) : S.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  have hzero : lowerMinkowskiContent d S = 0 := by
    simp [lowerMinkowskiContent_def, minkowskiRatio_def, hne]
  exact hzero.not_gt h.1

/-- Inductive construction of an arbitrarily large finite `2 * ε`-separated subset of an unbounded
subset `S` of `EuclideanSpace ℝ (Fin n)`. -/
private lemma exists_finset_separated_of_not_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ¬ Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) :
    ∀ N : ℕ, ∃ F : Finset (EuclideanSpace ℝ (Fin n)),
      F.card = N ∧ (F : Set (EuclideanSpace ℝ (Fin n))) ⊆ S ∧
        (F : Set (EuclideanSpace ℝ (Fin n))).Pairwise fun x y ↦ 2 * ε < dist x y := by
  intro N
  induction N with
  | zero => exact ⟨∅, rfl, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨F, hcard, hFS, hsep⟩ := ih
    let R : ℝ := 2 * ε + 1 + ∑ y ∈ F, ‖y‖
    have hnot : ¬ (S ⊆ Metric.closedBall 0 R) := fun hsub ↦
      hS (Metric.isBounded_closedBall.subset hsub)
    obtain ⟨x, hxS, hxR⟩ := Set.not_subset.mp hnot
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxR
    have hdist : ∀ y ∈ F, 2 * ε < dist x y := fun y hy ↦ by
      have hy_le : ‖y‖ ≤ ∑ z ∈ F, ‖z‖ :=
        Finset.single_le_sum (fun z _ ↦ norm_nonneg z) hy
      have hnorm : ‖x‖ - ‖y‖ ≤ dist x y := by
        rw [dist_eq_norm]
        exact norm_sub_norm_le x y
      linarith
    have hx_not : x ∉ F := fun hxF ↦ by
      have := hdist x hxF
      simp only [dist_self] at this
      linarith
    refine ⟨insert x F, (Finset.card_insert_of_notMem hx_not).trans (by simp [hcard]), ?_, ?_⟩
    · simp only [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hxS, hFS⟩
    · simp only [Finset.coe_insert, Set.pairwise_insert]
      refine ⟨hsep, fun y hy _ ↦ ⟨hdist y hy, ?_⟩⟩
      rw [dist_comm]
      exact hdist y hy

/-- Any unbounded subset of `EuclideanSpace ℝ (Fin n)` has infinite-volume positive closed
thickenings. -/
theorem volume_cthickening_eq_top_of_not_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : ¬ Bornology.IsBounded S) {ε : ℝ} (hε : 0 < ε) :
    volume (Metric.cthickening ε S) = ⊤ := by
  have hm_pos : 0 < volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) := by
    rw [volume_closedBall_eq_unitBallVolConst (0 : EuclideanSpace ℝ (Fin n)) hε.le,
      ENNReal.ofReal_pos]
    exact mul_pos (unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])) (pow_pos hε n)
  rw [eq_top_iff]
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hm_pos.ne' ha.ne
  obtain ⟨F, hcard, hFS, hsep⟩ := exists_finset_separated_of_not_isBounded hS hε N
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      fun y ↦ Metric.closedBall y ε := fun y hy z hz hyz ↦
    Metric.closedBall_disjoint_closedBall (by linarith [hsep hy hz hyz])
  have hsub : (⋃ y ∈ F, Metric.closedBall y ε) ⊆ Metric.cthickening ε S :=
    iUnion₂_subset fun y hy ↦ Metric.closedBall_subset_cthickening (hFS hy) ε
  have hball_eq : ∀ y : EuclideanSpace ℝ (Fin n),
      volume (Metric.closedBall y ε) =
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) := fun y ↦ by
    rw [volume_closedBall_eq_unitBallVolConst y hε.le,
      volume_closedBall_eq_unitBallVolConst 0 hε.le]
  calc
    a ≤ (N : ℝ≥0∞) * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) := hN.le
    _ = ∑ _y ∈ F, volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ε) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ = ∑ y ∈ F, volume (Metric.closedBall y ε) :=
        Finset.sum_congr rfl fun y _ ↦ (hball_eq y).symm
    _ = volume (⋃ y ∈ F, Metric.closedBall y ε) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm
    _ ≤ volume (Metric.cthickening ε S) := measure_mono hsub

/-- Helper: if `IsMinkowskiNonDegenerate d S`, then `0 < unitBallVolConst (n - d)`. -/
private lemma unitBallVolConst_pos_of_isMinkowskiNonDegenerate {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) :
    0 < unitBallVolConst ((n : ℝ) - d) := by
  by_contra! hle
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have htop : ∀ ε : ℝ, 0 < ε → minkowskiRatio d ε S = ⊤ := fun ε hε ↦ by
    have hvol_pos : 0 < volume (Metric.cthickening ε S) := by
      have hball_pos : 0 < volume (Metric.closedBall x₀ ε) := by
        rw [volume_closedBall_eq_unitBallVolConst x₀ hε.le, ENNReal.ofReal_pos]
        exact mul_pos (unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
          (pow_pos hε n)
      exact hball_pos.trans_le (measure_mono (Metric.closedBall_subset_cthickening hx₀ ε))
    rw [minkowskiRatio_def, ENNReal.ofReal_of_nonpos hle, zero_mul, ENNReal.div_zero hvol_pos.ne']
  have hlimsup : upperMinkowskiContent d S = ⊤ := by
    rw [upperMinkowskiContent_def, eq_top_iff]
    exact le_limsup_of_frequently_le
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ (htop ε hε).ge).frequently
  exact h.2.ne hlimsup

/-- Every $d$-Minkowski non-degenerate set is bounded. -/
theorem IsMinkowskiNonDegenerate.isBounded {n : ℕ} {d : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsMinkowskiNonDegenerate d S) : Bornology.IsBounded S := by
  by_contra hnot
  have htop : ∀ ε : ℝ, 0 < ε → minkowskiRatio d ε S = ⊤ := fun ε hε ↦ by
    have hvol := volume_cthickening_eq_top_of_not_isBounded hnot hε
    have hden_ne_top :
        ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) * ENNReal.ofReal (ε ^ ((n : ℝ) - d)) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    rw [minkowskiRatio_def, hvol, ENNReal.top_div_of_ne_top hden_ne_top]
  have hlimsup : upperMinkowskiContent d S = ⊤ := by
    rw [upperMinkowskiContent_def, eq_top_iff]
    exact le_limsup_of_frequently_le
      (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ (htop ε hε).ge).frequently
  exact h.2.ne hlimsup

/-- Every $d$-Minkowski non-degenerate set has `0 ≤ d`. -/
theorem IsMinkowskiNonDegenerate.nonneg {n : ℕ} {d : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsMinkowskiNonDegenerate d S) : 0 ≤ d := by
  by_contra! hd
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have hγ : 0 < unitBallVolConst ((n : ℝ) - d) :=
    unitBallVolConst_pos_of_isMinkowskiNonDegenerate h
  have hγn : 0 < unitBallVolConst n :=
    unitBallVolConst_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlower : ∀ ε : ℝ, 0 < ε →
      ENNReal.ofReal (unitBallVolConst n / unitBallVolConst ((n : ℝ) - d) * ε ^ d) ≤
        minkowskiRatio d ε S := fun ε hε ↦ by
    have hvol_ge : ENNReal.ofReal (unitBallVolConst n * ε ^ n) ≤ volume (Metric.cthickening ε S) :=
      (volume_closedBall_eq_unitBallVolConst x₀ hε.le).symm.le.trans
        (measure_mono (Metric.closedBall_subset_cthickening hx₀ ε))
    have hden_pos : 0 < unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d) :=
      mul_pos hγ (Real.rpow_pos_of_pos hε _)
    have hden_eq :
        ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) * ENNReal.ofReal (ε ^ ((n : ℝ) - d)) =
          ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d)) :=
      (ENNReal.ofReal_mul hγ.le).symm
    have hdiv_eq :
        unitBallVolConst n * ε ^ n / (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d)) =
          unitBallVolConst n / unitBallVolConst ((n : ℝ) - d) * ε ^ d := by
      rw [← Real.rpow_natCast ε n]
      have hpow : ε ^ (n : ℝ) / ε ^ ((n : ℝ) - d) = ε ^ d := by
        rw [← Real.rpow_sub hε]
        ring_nf
      calc
        unitBallVolConst n * ε ^ (n : ℝ) / (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d))
          = (unitBallVolConst n / unitBallVolConst ((n : ℝ) - d)) *
              (ε ^ (n : ℝ) / ε ^ ((n : ℝ) - d)) := by ring
        _ = _ := by rw [hpow]
    rw [minkowskiRatio_def, hden_eq]
    refine le_trans ?_ (ENNReal.div_le_div_right hvol_ge _)
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hden_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), mul_comm _ (unitBallVolConst n * ε ^ n),
      ← div_eq_mul_inv, hdiv_eq]
  have htend_rpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ d) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero hd
  have htend_mul :
      Filter.Tendsto (fun ε : ℝ ↦ unitBallVolConst n / unitBallVolConst ((n : ℝ) - d) * ε ^ d)
        (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop (div_pos hγn hγ) htend_rpow
  have htend_enn :
      Filter.Tendsto
        (fun ε : ℝ ↦ ENNReal.ofReal (unitBallVolConst n / unitBallVolConst ((n : ℝ) - d) * ε ^ d))
        (𝓝[>] 0) (𝓝 ⊤) :=
    ENNReal.tendsto_ofReal_atTop.comp htend_mul
  have hlimsup : upperMinkowskiContent d S = ⊤ := by
    rw [upperMinkowskiContent_def, eq_top_iff, ← htend_enn.limsup_eq]
    exact limsup_le_limsup (Eventually.mono self_mem_nhdsWithin fun ε hε ↦ hlower ε hε)
  exact h.2.ne hlimsup

/-- Closed thickenings of bounded sets in `EuclideanSpace ℝ (Fin n)` have finite volume. -/
theorem volume_cthickening_ne_top_of_isBounded {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) (ε : ℝ) :
    volume (Metric.cthickening ε S) ≠ ⊤ := by
  obtain ⟨R, hR⟩ := (hS.cthickening (δ := ε)).subset_closedBall 0
  have hle : volume (Metric.cthickening ε S) ≤
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)) :=
    measure_mono (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))
  rw [volume_closedBall_eq_unitBallVolConst 0 (le_max_right R 0)] at hle
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Every $d$-Minkowski non-degenerate set in $\mathbb{R}^n$ satisfies `d ≤ n`. -/
theorem IsMinkowskiNonDegenerate.le_dim {n : ℕ} {d : ℝ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsMinkowskiNonDegenerate d S) : d ≤ (n : ℝ) := by
  by_contra! hdn
  have hγ : 0 < unitBallVolConst ((n : ℝ) - d) :=
    unitBallVolConst_pos_of_isMinkowskiNonDegenerate h
  have hM_top : volume (Metric.cthickening 1 S) ≠ ⊤ :=
    volume_cthickening_ne_top_of_isBounded h.isBounded 1
  let M : ℝ := (volume (Metric.cthickening 1 S)).toReal
  have hM_eq : ENNReal.ofReal M = volume (Metric.cthickening 1 S) :=
    ENNReal.ofReal_toReal hM_top
  have hupper : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      minkowskiRatio d ε S ≤ ENNReal.ofReal (M / unitBallVolConst ((n : ℝ) - d) * ε ^ (d - n)) :=
    fun ε hε ↦ by
      have hvol_le : volume (Metric.cthickening ε S) ≤ ENNReal.ofReal M := by
        rw [hM_eq]
        exact measure_mono (Metric.cthickening_mono hε.2.le S)
      have hden_pos : 0 < unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d) :=
        mul_pos hγ (Real.rpow_pos_of_pos hε.1 _)
      have hden_eq :
          ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) * ENNReal.ofReal (ε ^ ((n : ℝ) - d)) =
            ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d)) :=
        (ENNReal.ofReal_mul hγ.le).symm
      have hdiv_eq :
          M / (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d)) =
            M / unitBallVolConst ((n : ℝ) - d) * ε ^ (d - n) := by
        have hpow : (ε ^ ((n : ℝ) - d))⁻¹ = ε ^ (d - n) := by
          rw [← Real.rpow_neg hε.1.le, neg_sub]
        calc
          M / (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d))
            = (M / unitBallVolConst ((n : ℝ) - d)) * (ε ^ ((n : ℝ) - d))⁻¹ := by ring
          _ = _ := by rw [hpow]
      rw [minkowskiRatio_def, hden_eq]
      refine (ENNReal.div_le_div_right hvol_le _).trans_eq ?_
      rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hden_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), mul_comm _ M, ← div_eq_mul_inv,
        hdiv_eq]
  have hdiff_pos : 0 < d - (n : ℝ) := sub_pos.mpr hdn
  have htend_rpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (d - n)) (𝓝[>] 0) (𝓝 0) := by
    have hcont := (Real.continuousAt_rpow_const 0 (d - n) (Or.inr hdiff_pos.le)).tendsto
    rw [Real.zero_rpow hdiff_pos.ne'] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  have htend_mul :
      Filter.Tendsto (fun ε : ℝ ↦ M / unitBallVolConst ((n : ℝ) - d) * ε ^ (d - n))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using htend_rpow.const_mul (M / unitBallVolConst ((n : ℝ) - d))
  have htend_enn :
      Filter.Tendsto
        (fun ε : ℝ ↦ ENNReal.ofReal (M / unitBallVolConst ((n : ℝ) - d) * ε ^ (d - n)))
        (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_mul
  have hliminf : lowerMinkowskiContent d S = 0 := by
    rw [lowerMinkowskiContent_def, ← nonpos_iff_eq_zero]
    calc
      Filter.liminf (fun ε : ℝ ↦ minkowskiRatio d ε S) (𝓝[>] 0)
        ≤ Filter.liminf
            (fun ε : ℝ ↦ ENNReal.ofReal (M / unitBallVolConst ((n : ℝ) - d) * ε ^ (d - n)))
            (𝓝[>] 0) :=
          liminf_le_liminf (Eventually.mono (Ioo_mem_nhdsGT one_pos) hupper)
      _ = 0 := htend_enn.liminf_eq
  exact hliminf.not_gt h.1

/-- Finite union preserves `MeasureTheory.IsMinkowskiNonDegenerate`. -/
theorem IsMinkowskiNonDegenerate.union {n : ℕ} {d : ℝ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} (hA : IsMinkowskiNonDegenerate d A)
    (hB : IsMinkowskiNonDegenerate d B) :
    IsMinkowskiNonDegenerate d (A ∪ B) := by
  refine ⟨hA.1.trans_le (lowerMinkowskiContent_mono d subset_union_left), ?_⟩
  obtain ⟨a, ha⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hA.2
  obtain ⟨b, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hB.2
  have hevA : ∀ᶠ ε in 𝓝[>] (0 : ℝ), minkowskiRatio d ε A < a :=
    eventually_lt_of_limsup_lt ha.1
  have hevB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), minkowskiRatio d ε B < b :=
    eventually_lt_of_limsup_lt hb.1
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), minkowskiRatio d ε (A ∪ B) ≤ (a : ℝ≥0∞) + b := by
    filter_upwards [hevA, hevB] with ε hεA hεB
    have hvol : volume (Metric.cthickening ε (A ∪ B)) ≤
        volume (Metric.cthickening ε A) + volume (Metric.cthickening ε B) := by
      rw [Metric.cthickening_union]
      exact measure_union_le _ _
    have hrat : minkowskiRatio d ε (A ∪ B) ≤ minkowskiRatio d ε A + minkowskiRatio d ε B := by
      rw [minkowskiRatio_def, minkowskiRatio_def, minkowskiRatio_def, ← ENNReal.add_div]
      exact ENNReal.div_le_div_right hvol _
    exact hrat.trans (add_le_add hεA.le hεB.le)
  exact (limsup_le_of_le (by isBoundedDefault) hev).trans_lt
    (ENNReal.add_lt_top.mpr ⟨by simp, by simp⟩)

/-- Two-sided polynomial volume bounds on `(0, ε₀)` imply `MeasureTheory.IsMinkowskiNonDegenerate`.
-/
theorem IsMinkowskiNonDegenerate.of_two_sided_eventually {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hdn : d ≤ (n : ℝ)) {c C ε₀ : ℝ}
    (hc : 0 < c) (hε₀ : 0 < ε₀)
    (hlo : ∀ ε ∈ Set.Ioo 0 ε₀,
      ENNReal.ofReal (c * ε ^ ((n : ℝ) - d)) ≤ volume (Metric.cthickening ε S))
    (hhi : ∀ ε ∈ Set.Ioo 0 ε₀,
      volume (Metric.cthickening ε S) ≤ ENNReal.ofReal (C * ε ^ ((n : ℝ) - d))) :
    IsMinkowskiNonDegenerate d S := by
  have hγ : 0 < unitBallVolConst ((n : ℝ) - d) := unitBallVolConst_pos (by linarith)
  have hev_lo : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal (c / unitBallVolConst ((n : ℝ) - d)) ≤ minkowskiRatio d ε S := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hpow : 0 < ε ^ ((n : ℝ) - d) := Real.rpow_pos_of_pos hε.1 _
    have hden_pos : 0 < unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d) := mul_pos hγ hpow
    rw [minkowskiRatio_def, ← ENNReal.ofReal_mul hγ.le]
    refine le_trans ?_ (ENNReal.div_le_div_right (hlo ε hε) _)
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hden_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    field_simp [hγ.ne', hpow.ne']
  have hev_hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      minkowskiRatio d ε S ≤ ENNReal.ofReal (max C 0 / unitBallVolConst ((n : ℝ) - d)) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hpow : 0 < ε ^ ((n : ℝ) - d) := Real.rpow_pos_of_pos hε.1 _
    have hden_pos : 0 < unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d) := mul_pos hγ hpow
    rw [minkowskiRatio_def, ← ENNReal.ofReal_mul hγ.le]
    refine (ENNReal.div_le_div_right ((hhi ε hε).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left C 0) hpow.le))) _).trans_eq
      ?_
    rw [ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos hden_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le)]
    congr 1
    field_simp [hγ.ne', hpow.ne']
  refine ⟨?_, ?_⟩
  · exact (ENNReal.ofReal_pos.mpr (div_pos hc hγ)).trans_le
      (le_liminf_of_le (by isBoundedDefault) hev_lo)
  · exact (limsup_le_of_le (by isBoundedDefault) hev_hi).trans_lt ENNReal.ofReal_lt_top

end NonDegenerate

/-! ### Minkowski–Bouligand Dimensions -/

section MinkowskiBouligandDim

/-- The upper Minkowski–Bouligand dimension of $S \subseteq \mathbb{R}^n$, defined as the infimum
of exponents $\delta \in \mathbb{R}_{\ge 0}$ for which the unnormalized Minkowski ratio tends to $0$
along `𝓝[>] 0`. -/
noncomputable def upperMinkowskiBouligandDim {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨅ (δ : ℝ≥0) (_ : Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε S) (𝓝[>] 0) (𝓝 0)),
    (δ : ℝ≥0∞)

/-- The lower Minkowski–Bouligand dimension of $S \subseteq \mathbb{R}^n$, defined as the supremum
of exponents $\delta \in \mathbb{R}_{\ge 0}$ for which the unnormalized Minkowski ratio tends to
$\infty$ along `𝓝[>] 0`. -/
noncomputable def lowerMinkowskiBouligandDim {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (δ : ℝ≥0) (_ : Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε S) (𝓝[>] 0) (𝓝 ⊤)),
    (δ : ℝ≥0∞)

/-- Definitional unfolding of `MeasureTheory.upperMinkowskiBouligandDim`. -/
theorem upperMinkowskiBouligandDim_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    upperMinkowskiBouligandDim S =
      ⨅ (δ : ℝ≥0)
        (_ : Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε S) (𝓝[>] 0) (𝓝 0)),
        (δ : ℝ≥0∞) :=
  rfl

/-- Definitional unfolding of `MeasureTheory.lowerMinkowskiBouligandDim`. -/
theorem lowerMinkowskiBouligandDim_def {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) :
    lowerMinkowskiBouligandDim S =
      ⨆ (δ : ℝ≥0)
        (_ : Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (δ : ℝ) ε S) (𝓝[>] 0) (𝓝 ⊤)),
        (δ : ℝ≥0∞) :=
  rfl

/-- Lower Minkowski–Bouligand dimension is bounded above by upper Minkowski–Bouligand dimension. -/
theorem lowerMinkowskiBouligandDim_le_upperMinkowskiBouligandDim {n : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    lowerMinkowskiBouligandDim S ≤ upperMinkowskiBouligandDim S := by
  refine iSup₂_le fun δ₁ h₁ ↦ le_iInf₂ fun δ₂ h₂ ↦ ?_
  by_contra! hlt
  have hlt_coe : (δ₂ : ℝ) < (δ₁ : ℝ) := by exact_mod_cast ENNReal.coe_lt_coe.mp hlt
  have hle_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      minkowskiUnnormRatio (δ₁ : ℝ) ε S ≤ minkowskiUnnormRatio (δ₂ : ℝ) ε S := by
    filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
    have hexp : (n : ℝ) - (δ₁ : ℝ) ≤ (n : ℝ) - (δ₂ : ℝ) := by linarith
    have hrpow_le : ε ^ ((n : ℝ) - (δ₂ : ℝ)) ≤ ε ^ ((n : ℝ) - (δ₁ : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 hexp
    rw [minkowskiUnnormRatio_def, minkowskiUnnormRatio_def]
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hrpow_le) _
  have htop_le : (⊤ : ℝ≥0∞) ≤ 0 := le_of_tendsto_of_tendsto h₁ h₂ hle_ev
  exact ENNReal.top_ne_zero (le_antisymm htop_le zero_le)

/-- For `δ ≤ n`, the normalized and unnormalized Minkowski ratios have the same `→ 0` behavior. -/
theorem tendsto_minkowskiRatio_zero_iff {n : ℕ} {δ : ℝ} (hδ : δ ≤ (n : ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto (fun ε : ℝ ↦ minkowskiRatio δ ε S) (𝓝[>] 0) (𝓝 0) ↔
      Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio δ ε S) (𝓝[>] 0) (𝓝 0) := by
  have hd : -2 < (n : ℝ) - δ := by linarith
  have hγ : 0 < unitBallVolConst ((n : ℝ) - δ) := unitBallVolConst_pos hd
  set c : ℝ≥0∞ := ENNReal.ofReal (unitBallVolConst ((n : ℝ) - δ))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro h
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ c * minkowskiRatio δ ε S) (𝓝[>] 0) (𝓝 (c * 0)) :=
      ENNReal.Tendsto.const_mul h (Or.inr hc_top)
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp only
    rw [minkowskiRatio_eq_div_unitBallVolConst hd ε S, ENNReal.div_eq_inv_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  · intro h
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ c⁻¹ * minkowskiUnnormRatio δ ε S)
        (𝓝[>] 0) (𝓝 (c⁻¹ * 0)) :=
      ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.mpr hc0))
    rw [mul_zero] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp only
    rw [minkowskiRatio_eq_div_unitBallVolConst hd ε S, ENNReal.div_eq_inv_mul, mul_comm]

/-- For `δ ≤ n`, the normalized and unnormalized Minkowski ratios have the same `→ ⊤` behavior. -/
theorem tendsto_minkowskiRatio_top_iff {n : ℕ} {δ : ℝ} (hδ : δ ≤ (n : ℝ))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    Filter.Tendsto (fun ε : ℝ ↦ minkowskiRatio δ ε S) (𝓝[>] 0) (𝓝 ⊤) ↔
      Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio δ ε S) (𝓝[>] 0) (𝓝 ⊤) := by
  have hd : -2 < (n : ℝ) - δ := by linarith
  have hγ : 0 < unitBallVolConst ((n : ℝ) - δ) := unitBallVolConst_pos hd
  set c : ℝ≥0∞ := ENNReal.ofReal (unitBallVolConst ((n : ℝ) - δ))
  have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  constructor
  · intro h
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ c * minkowskiRatio δ ε S) (𝓝[>] 0) (𝓝 (c * ⊤)) :=
      ENNReal.Tendsto.const_mul h (Or.inr hc_top)
    rw [ENNReal.mul_top hc0] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp only
    rw [minkowskiRatio_eq_div_unitBallVolConst hd ε S, ENNReal.div_eq_inv_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]
  · intro h
    have hinv0 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hc_top
    have hmul : Filter.Tendsto (fun ε : ℝ ↦ c⁻¹ * minkowskiUnnormRatio δ ε S)
        (𝓝[>] 0) (𝓝 (c⁻¹ * ⊤)) :=
      ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.mpr hc0))
    rw [ENNReal.mul_top hinv0] at hmul
    refine hmul.congr' (eventually_nhdsWithin_of_forall fun ε _ ↦ ?_)
    dsimp only
    rw [minkowskiRatio_eq_div_unitBallVolConst hd ε S, ENNReal.div_eq_inv_mul, mul_comm]

/-- Two-sided limit criterion for equality of upper and lower Minkowski–Bouligand dimensions. -/
theorem minkowskiBouligandDim_eq_of_two_sided_tendsto {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hup : ∀ ζ : ℝ, 0 < ζ →
      Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (d + ζ) ε S) (𝓝[>] 0) (𝓝 0))
    (hlo : 0 < d → ∀ ζ : ℝ, 0 < ζ → ζ ≤ d →
      Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (d - ζ) ε S) (𝓝[>] 0) (𝓝 ⊤)) :
    lowerMinkowskiBouligandDim S = ENNReal.ofReal d ∧
      upperMinkowskiBouligandDim S = ENNReal.ofReal d := by
  have hupper_le : upperMinkowskiBouligandDim S ≤ ENNReal.ofReal d := by
    refine le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨t, hdt, htb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hdt_real : d < (t : ℝ) := by
      rcases le_or_gt 0 d with hd0 | hd0
      · have hdt' : ENNReal.ofReal d < ENNReal.ofReal (t : ℝ) := by
          simpa only [ENNReal.ofReal_coe_nnreal] using hdt
        have ht_pos : 0 < (t : ℝ) :=
          ENNReal.coe_pos.mp (lt_of_le_of_lt zero_le hdt)
        exact (ENNReal.ofReal_lt_ofReal_iff ht_pos).mp hdt'
      · exact hd0.trans_le (NNReal.coe_nonneg t)
    have hζ : 0 < (t : ℝ) - d := sub_pos.mpr hdt_real
    have htend : Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (t : ℝ) ε S) (𝓝[>] 0) (𝓝 0) := by
      simpa only [add_sub_cancel] using hup ((t : ℝ) - d) hζ
    exact (iInf₂_le t htend).trans_lt htb
  have hle_lower : ENNReal.ofReal d ≤ lowerMinkowskiBouligandDim S := by
    rcases le_or_gt d 0 with hd0 | hd0
    · simp [ENNReal.ofReal_of_nonpos hd0]
    · refine le_of_forall_lt fun b hb ↦ ?_
      obtain ⟨t, hbt, htd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
      have htd_real : (t : ℝ) < d := by
        have htd' : ENNReal.ofReal (t : ℝ) < ENNReal.ofReal d := by
          simpa only [ENNReal.ofReal_coe_nnreal] using htd
        exact (ENNReal.ofReal_lt_ofReal_iff hd0).mp htd'
      have hζ0 : 0 < d - (t : ℝ) := sub_pos.mpr htd_real
      have hζd : d - (t : ℝ) ≤ d := sub_le_self d (NNReal.coe_nonneg t)
      have htend :
          Filter.Tendsto (fun ε : ℝ ↦ minkowskiUnnormRatio (t : ℝ) ε S) (𝓝[>] 0) (𝓝 ⊤) := by
        simpa only [sub_sub_cancel] using hlo hd0 (d - (t : ℝ)) hζ0 hζd
      refine hbt.trans_le ?_
      rw [lowerMinkowskiBouligandDim_def]
      exact le_iSup_of_le t (le_iSup_of_le htend le_rfl)
  have hle := lowerMinkowskiBouligandDim_le_upperMinkowskiBouligandDim S
  exact ⟨le_antisymm (hle.trans hupper_le) hle_lower,
    le_antisymm hupper_le (hle_lower.trans hle)⟩

/-- Rescaling of `minkowskiUnnormRatio` under an exponent shift `d + δ`. -/
private lemma minkowskiUnnormRatio_shift {n : ℕ} {d δ ε : ℝ} (hε : 0 < ε)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    minkowskiUnnormRatio (d + δ) ε S =
      minkowskiUnnormRatio d ε S * ENNReal.ofReal (ε ^ δ) := by
  have h2 : 0 < ε ^ ((n : ℝ) - d) := Real.rpow_pos_of_pos hε _
  have h3 : 0 < ε ^ δ := Real.rpow_pos_of_pos hε _
  have hpow : ε ^ ((n : ℝ) - (d + δ)) = ε ^ ((n : ℝ) - d) * ε ^ (-δ) := by
    rw [← Real.rpow_add hε]
    ring_nf
  rw [minkowskiUnnormRatio_def, minkowskiUnnormRatio_def, hpow, ENNReal.ofReal_mul h2.le,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl (ENNReal.ofReal_pos.mpr h2).ne') (.inl ENNReal.ofReal_ne_top)]
  have hinv : (ENNReal.ofReal (ε ^ (-δ)))⁻¹ = ENNReal.ofReal (ε ^ δ) := by
    rw [Real.rpow_neg hε.le, ENNReal.ofReal_inv_of_pos h3, inv_inv]
  rw [hinv]
  ring

private lemma minkowskiBouligandDim_eq_of_isMinkowskiNonDegenerate {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) :
    lowerMinkowskiBouligandDim S = ENNReal.ofReal d ∧
      upperMinkowskiBouligandDim S = ENNReal.ofReal d := by
  have hdn : d ≤ (n : ℝ) := h.le_dim
  have hγ : 0 < unitBallVolConst ((n : ℝ) - d) := unitBallVolConst_pos (by linarith)
  set cγ : ℝ≥0∞ := ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d))
  have hcγ_top : cγ ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨a, ha⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.1
  obtain ⟨b, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.2
  have hev_lo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (a : ℝ≥0∞) * cγ ≤ minkowskiUnnormRatio d ε S := by
    filter_upwards [eventually_lt_of_lt_liminf ha.2] with ε hε
    rw [minkowskiRatio_eq_div_unitBallVolConst (by linarith) ε S] at hε
    have hcγ0 : cγ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
    exact (ENNReal.le_div_iff_mul_le (.inl hcγ0) (.inl hcγ_top)).mp hε.le
  have hev_hi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), minkowskiUnnormRatio d ε S ≤ (b : ℝ≥0∞) * cγ := by
    filter_upwards [eventually_lt_of_limsup_lt hb.1] with ε hε
    rw [minkowskiRatio_eq_div_unitBallVolConst (by linarith) ε S] at hε
    have hcγ0 : cγ ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
    exact (ENNReal.div_le_iff_le_mul (.inl hcγ0) (.inl hcγ_top)).mp hε.le
  refine minkowskiBouligandDim_eq_of_two_sided_tendsto ?_ ?_
  · intro ζ hζ
    have htend_rpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ ζ) (𝓝[>] 0) (𝓝 0) := by
      have hcont := (Real.continuousAt_rpow_const 0 ζ (Or.inr hζ.le)).tendsto
      rw [Real.zero_rpow hζ.ne'] at hcont
      exact hcont.mono_left nhdsWithin_le_nhds
    have htend_enn : Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (ε ^ ζ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp htend_rpow
    have htend_mul :
        Filter.Tendsto (fun ε : ℝ ↦ ((b : ℝ≥0∞) * cγ) * ENNReal.ofReal (ε ^ ζ))
          (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul htend_enn (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hcγ_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_mul
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [hev_hi, self_mem_nhdsWithin] with ε hε hε0
    rw [minkowskiUnnormRatio_shift hε0 S]
    exact mul_le_mul_of_nonneg_right hε zero_le
  · intro _ ζ hζ _
    have htend_rpow : Filter.Tendsto (fun ε : ℝ ↦ ε ^ (-ζ)) (𝓝[>] 0) atTop :=
      tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr hζ)
    have htend_enn :
        Filter.Tendsto (fun ε : ℝ ↦ ENNReal.ofReal (ε ^ (-ζ))) (𝓝[>] 0) (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp htend_rpow
    have ha0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (by exact_mod_cast ha.1.ne')
    have hmul0 : (a : ℝ≥0∞) * cγ ≠ 0 := mul_ne_zero ha0 (ENNReal.ofReal_pos.mpr hγ).ne'
    have hmul_top : (a : ℝ≥0∞) * cγ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hcγ_top
    have htend_mul :
        Filter.Tendsto (fun ε : ℝ ↦ ((a : ℝ≥0∞) * cγ) * ENNReal.ofReal (ε ^ (-ζ)))
          (𝓝[>] 0) (𝓝 ⊤) := by
      simpa only [ENNReal.mul_top hmul0] using ENNReal.Tendsto.const_mul htend_enn (Or.inr hmul_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_mul tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ le_top)
    filter_upwards [hev_lo, self_mem_nhdsWithin] with ε hε hε0
    rw [show d - ζ = d + (-ζ) by ring, minkowskiUnnormRatio_shift hε0 S]
    exact mul_le_mul_of_nonneg_right hε zero_le

/-- A $d$-Minkowski non-degenerate set has upper Minkowski–Bouligand dimension equal to `d`. -/
theorem IsMinkowskiNonDegenerate.upperMinkowskiBouligandDim_eq {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) :
    upperMinkowskiBouligandDim S = ENNReal.ofReal d :=
  (minkowskiBouligandDim_eq_of_isMinkowskiNonDegenerate h).2

/-- A $d$-Minkowski non-degenerate set has lower Minkowski–Bouligand dimension equal to `d`. -/
theorem IsMinkowskiNonDegenerate.lowerMinkowskiBouligandDim_eq {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) :
    lowerMinkowskiBouligandDim S = ENNReal.ofReal d :=
  (minkowskiBouligandDim_eq_of_isMinkowskiNonDegenerate h).1

end MinkowskiBouligandDim

/-! ### Exact Euclidean Sausage Geometry and Kneser–Stachó Monotonicity -/

section SausageGeometry

/-- Homothety equivariance of closed thickenings for positive scale factors `x > 0`. -/
theorem cthickening_smul_of_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℝ} (hx : 0 < x) (ε : ℝ) (S : Set E) :
    Metric.cthickening ε (x • S) = x • Metric.cthickening (ε / x) S := by
  have hx_enn0 : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hx).ne'
  have hed : ∀ u v : E, edist (x • u) (x • v) = ENNReal.ofReal x * edist u v := fun u v ↦ by
    rw [edist_dist, edist_dist, dist_smul₀, Real.norm_of_nonneg hx.le, ENNReal.ofReal_mul hx.le]
  have hinf : ∀ y : E, Metric.infEDist (x • y) (x • S) = ENNReal.ofReal x * Metric.infEDist y S :=
    fun y ↦ le_antisymm ?_ (Metric.le_infEDist.mpr fun _ ⟨s, hs, hsu⟩ ↦ by
      rw [← hsu, hed]
      exact mul_le_mul_of_nonneg_left (Metric.infEDist_le_edist_of_mem hs) zero_le)
  · ext z
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hx.ne', Metric.mem_cthickening_iff,
      Metric.mem_cthickening_iff]
    have hz_eq : x • (x⁻¹ • z) = z := smul_inv_smul₀ hx.ne' z
    rw [← hz_eq, hinf, hz_eq, mul_comm (ENNReal.ofReal x),
      ← ENNReal.le_div_iff_mul_le (.inl hx_enn0) (.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_div_of_pos hx]
  · rw [mul_comm (ENNReal.ofReal x),
      ← ENNReal.div_le_iff_le_mul (.inl hx_enn0) (.inl ENNReal.ofReal_ne_top),
      Metric.le_infEDist]
    intro s hs
    rw [ENNReal.div_le_iff_le_mul (.inl hx_enn0) (.inl ENNReal.ofReal_ne_top), mul_comm, ← hed]
    exact Metric.infEDist_le_edist_of_mem (Set.smul_mem_smul_set hs)

/-- Exact Lebesgue volume scaling of closed thickenings under positive homotheties `x > 0`. -/
theorem volume_cthickening_smul_of_pos {n : ℕ} {x : ℝ} (hx : 0 < x) (ε : ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    volume (Metric.cthickening ε (x • S)) =
      ENNReal.ofReal (x ^ n) * volume (Metric.cthickening (ε / x) S) := by
  rw [cthickening_smul_of_pos hx ε S, Measure.addHaar_smul_of_nonneg volume hx.le,
    finrank_euclideanSpace_fin]

/-- Nearest-point projection monotonicity in a real inner product space: for any nonempty closed
subset `T` and nearest points `q₁, q₂ ∈ T` to `y₁, y₂`, one has `0 ≤ ⟪y₁ - y₂, q₁ - q₂⟫_ℝ`. -/
private lemma inner_sub_nonneg_of_infDist_eq_dist {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {T : Set E} {y₁ y₂ q₁ q₂ : E} (hq₁ : q₁ ∈ T) (hq₂ : q₂ ∈ T)
    (hd₁ : Metric.infDist y₁ T = dist y₁ q₁) (hd₂ : Metric.infDist y₂ T = dist y₂ q₂) :
    0 ≤ ⟪y₁ - y₂, q₁ - q₂⟫_ℝ := by
  have hle₁ : ‖y₁ - q₁‖ ≤ ‖y₁ - q₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← hd₁]
    exact Metric.infDist_le_dist_of_mem hq₂
  have hle₂ : ‖y₂ - q₂‖ ≤ ‖y₂ - q₁‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm, ← hd₂]
    exact Metric.infDist_le_dist_of_mem hq₁
  have hsq₁ : ‖y₁ - q₁‖ ^ 2 ≤ ‖y₁ - q₂‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (y₁ - q₁), norm_nonneg (y₁ - q₂)]) hle₁
  have hsq₂ : ‖y₂ - q₂‖ ^ 2 ≤ ‖y₂ - q₁‖ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (y₂ - q₂), norm_nonneg (y₂ - q₁)]) hle₂
  rw [norm_sub_sq_real, norm_sub_sq_real] at hsq₁ hsq₂
  have hin : ⟪y₁ - y₂, q₁ - q₂⟫_ℝ = ⟪y₁, q₁⟫_ℝ - ⟪y₁, q₂⟫_ℝ - ⟪y₂, q₁⟫_ℝ + ⟪y₂, q₂⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  linarith

/-- **Kneser–Stachó monotonicity (expanding radii):** for any subset `S` of
`EuclideanSpace ℝ (Fin n)`, `0 < ε`, and `1 ≤ x`,
`volume (Metric.cthickening (x * ε) S) ≤ x ^ n * volume (Metric.cthickening ε S)`. -/
theorem volume_cthickening_mul_le {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) {ε x : ℝ}
    (hε : 0 < ε) (hx : 1 ≤ x) :
    volume (Metric.cthickening (x * ε) S) ≤
      ENNReal.ofReal (x ^ n) * volume (Metric.cthickening ε S) := by
  by_cases hSne : S.Nonempty
  · classical
    let E := EuclideanSpace ℝ (Fin n)
    let T : Set E := closure S
    have hT_ne : T.Nonempty := hSne.closure
    choose p hp_mem hp_dist using fun y : E ↦ isClosed_closure.exists_infDist_eq_dist hT_ne y
    have hxpos : 0 < x := zero_lt_one.trans_le hx
    let t : ℝ := x⁻¹
    have htpos : 0 < t := inv_pos.mpr hxpos
    have htle : t ≤ 1 := inv_le_one_of_one_le₀ hx
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr htle
    let φ : E → E := fun y ↦ t • y + (1 - t) • p y
    have hanti : AntilipschitzWith (Real.toNNReal x) φ := by
      refine AntilipschitzWith.of_le_mul_dist fun y₁ y₂ ↦ ?_
      have hmono : 0 ≤ ⟪y₁ - y₂, p y₁ - p y₂⟫_ℝ :=
        inner_sub_nonneg_of_infDist_eq_dist (hp_mem y₁) (hp_mem y₂) (hp_dist y₁) (hp_dist y₂)
      have hdiff : φ y₁ - φ y₂ = t • (y₁ - y₂) + (1 - t) • (p y₁ - p y₂) := by
        dsimp only [φ]
        rw [smul_sub, smul_sub]
        abel
      have hsq : (t * ‖y₁ - y₂‖) ^ 2 ≤ ‖φ y₁ - φ y₂‖ ^ 2 := by
        rw [hdiff, norm_add_sq_real, norm_smul, Real.norm_of_nonneg htpos.le,
          inner_smul_left, inner_smul_right, mul_pow]
        simp only [starRingEnd_apply, star_trivial]
        have hcross : 0 ≤ 2 * (t * ((1 - t) * ⟪y₁ - y₂, p y₁ - p y₂⟫_ℝ)) :=
          mul_nonneg zero_le_two (mul_nonneg htpos.le (mul_nonneg h1mt hmono))
        have htail : 0 ≤ ‖(1 - t) • (p y₁ - p y₂)‖ ^ 2 := sq_nonneg _
        linarith
      have htdist : t * dist y₁ y₂ ≤ dist (φ y₁) (φ y₂) := by
        rw [dist_eq_norm, dist_eq_norm]
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      rw [Real.coe_toNNReal x hxpos.le]
      calc
        dist y₁ y₂ = x * (t * dist y₁ y₂) := by
          dsimp only [t]
          field_simp [hxpos.ne']
        _ ≤ x * dist (φ y₁) (φ y₂) := mul_le_mul_of_nonneg_left htdist hxpos.le
    have himg_sub : φ '' Metric.cthickening (x * ε) S ⊆ Metric.cthickening ε S := by
      rintro _ ⟨y, hy, rfl⟩
      rw [← cthickening_closure_eq (x * ε) S, Metric.mem_cthickening_iff] at hy
      have hinf : Metric.infDist y T ≤ x * ε :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hxpos.le hε.le) hy
      have hdist_p : dist (φ y) (p y) ≤ ε := by
        have hsub : φ y - p y = t • (y - p y) := by
          dsimp only [φ]
          module
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg htpos.le, ← dist_eq_norm,
          ← hp_dist y]
        calc
          t * Metric.infDist y T ≤ t * (x * ε) := mul_le_mul_of_nonneg_left hinf htpos.le
          _ = ε := by
            dsimp only [t]
            field_simp [hxpos.ne']
      rw [← cthickening_closure_eq ε S]
      exact Metric.closedBall_subset_cthickening (hp_mem y) ε (Metric.mem_closedBall.mpr hdist_p)
    have hμH : (μH[(n : ℝ)] : Measure E).IsAddHaarMeasure := by
      rw [show (n : ℝ) = (Module.finrank ℝ E : ℝ) by rw [finrank_euclideanSpace_fin]]
      infer_instance
    let c : ℝ≥0 := Measure.addHaarScalarFactor (μH[(n : ℝ)] : Measure E) (volume : Measure E)
    have hμ_eq : (μH[(n : ℝ)] : Measure E) = c • (volume : Measure E) :=
      Measure.isAddLeftInvariant_eq_smul (μH[(n : ℝ)] : Measure E) volume
    have hc0 : c ≠ 0 := by
      have hmul :
          c * Measure.addHaarScalarFactor (volume : Measure E) (μH[(n : ℝ)] : Measure E) = 1 := by
        rw [← Measure.addHaarScalarFactor_eq_mul (μH[(n : ℝ)] : Measure E) volume
          (μH[(n : ℝ)] : Measure E), Measure.addHaarScalarFactor_self]
      exact left_ne_zero_of_mul_eq_one hmul
    have hc_enn0 : (c : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hc0
    have hμ_apply : ∀ A : Set E, μH[(n : ℝ)] A = (c : ℝ≥0∞) * volume A := fun A ↦ by
      rw [hμ_eq, smul_apply]
      rfl
    have hle_H := hanti.le_hausdorffMeasure_image (Nat.cast_nonneg n) (Metric.cthickening (x * ε) S)
    have hK_eq : ((Real.toNNReal x : ℝ≥0∞) ^ (n : ℝ)) = ENNReal.ofReal (x ^ n) := by
      rw [ENNReal.rpow_natCast, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal x hxpos.le,
        ENNReal.ofReal_pow hxpos.le]
    have hcalc : (c : ℝ≥0∞) * volume (Metric.cthickening (x * ε) S) ≤
        (c : ℝ≥0∞) * (ENNReal.ofReal (x ^ n) * volume (Metric.cthickening ε S)) := by
      calc
        (c : ℝ≥0∞) * volume (Metric.cthickening (x * ε) S)
          = μH[(n : ℝ)] (Metric.cthickening (x * ε) S) := (hμ_apply _).symm
        _ ≤ (Real.toNNReal x : ℝ≥0∞) ^ (n : ℝ) *
              μH[(n : ℝ)] (φ '' Metric.cthickening (x * ε) S) := hle_H
        _ ≤ ENNReal.ofReal (x ^ n) * μH[(n : ℝ)] (Metric.cthickening ε S) := by
              rw [hK_eq]
              exact mul_le_mul_of_nonneg_left (measure_mono himg_sub) zero_le
        _ = (c : ℝ≥0∞) * (ENNReal.ofReal (x ^ n) * volume (Metric.cthickening ε S)) := by
              rw [hμ_apply]
              ring
    exact (ENNReal.mul_le_mul_iff_right hc_enn0 ENNReal.coe_ne_top).mp hcalc
  · rw [Set.not_nonempty_iff_eq_empty.mp hSne]
    simp

/-- **Kneser–Stachó monotonicity (shrinking radii):** for any subset `S` of
`EuclideanSpace ℝ (Fin n)`, `0 < ε`, and `0 < x ≤ 1`,
`x ^ n * volume (Metric.cthickening ε S) ≤ volume (Metric.cthickening (x * ε) S)`. -/
theorem volume_cthickening_mul_ge {n : ℕ} (S : Set (EuclideanSpace ℝ (Fin n))) {ε x : ℝ}
    (hε : 0 < ε) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ENNReal.ofReal (x ^ n) * volume (Metric.cthickening ε S) ≤
      volume (Metric.cthickening (x * ε) S) := by
  have hle := volume_cthickening_mul_le S (ε := x * ε) (x := x⁻¹) (mul_pos hx0 hε)
    (one_le_inv₀ hx0 |>.mpr hx1)
  rw [← mul_assoc, inv_mul_cancel₀ hx0.ne', one_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (zero_le : 0 ≤ ENNReal.ofReal (x ^ n))
  have hcancel : ENNReal.ofReal (x ^ n) * ENNReal.ofReal (x⁻¹ ^ n) = 1 := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hx0.le n), ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow,
      ENNReal.ofReal_one]
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Two-sided `ENNReal` tube-volume bounds on `(0, L]` for any `d`-Minkowski non-degenerate set.
-/
theorem volume_cthickening_two_sided_ennreal_of_isMinkowskiNonDegenerate {n : ℕ} {d L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) (hL : 0 < L) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ε ∈ Set.Ioc 0 L,
      ENNReal.ofReal (M⁻¹ * ε ^ ((n : ℝ) - d)) ≤ volume (Metric.cthickening ε S) ∧
        volume (Metric.cthickening ε S) ≤ ENNReal.ofReal (M * ε ^ ((n : ℝ) - d)) := by
  have hd0 : 0 ≤ d := h.nonneg
  have hdn : d ≤ (n : ℝ) := h.le_dim
  have hnd : 0 ≤ (n : ℝ) - d := sub_nonneg.mpr hdn
  have hγ : 0 < unitBallVolConst ((n : ℝ) - d) := unitBallVolConst_pos (by linarith)
  obtain ⟨a, ha⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.1
  obtain ⟨b, hb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h.2
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha.1
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have h0b : (0 : ℝ≥0∞) < b := lt_of_le_of_lt zero_le hb.1
    exact_mod_cast h0b
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (a : ℝ≥0∞) ≤ minkowskiRatio d ε S ∧ minkowskiRatio d ε S ≤ (b : ℝ≥0∞) := by
    filter_upwards [eventually_lt_of_lt_liminf ha.2, eventually_lt_of_limsup_lt hb.1] with ε hε1 hε2
    exact ⟨hε1.le, hε2.le⟩
  obtain ⟨ε₀, hε₀_pos, hε₀⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hev
  let c₁ : ℝ := (a : ℝ) * unitBallVolConst ((n : ℝ) - d)
  let C₁ : ℝ := (b : ℝ) * unitBallVolConst ((n : ℝ) - d)
  have hc₁_pos : 0 < c₁ := mul_pos ha_pos hγ
  have hC₁_pos : 0 < C₁ := mul_pos hb_pos hγ
  have hsmall : ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ENNReal.ofReal (c₁ * ε ^ ((n : ℝ) - d)) ≤ volume (Metric.cthickening ε S) ∧
        volume (Metric.cthickening ε S) ≤ ENNReal.ofReal (C₁ * ε ^ ((n : ℝ) - d)) := by
    intro ε hε
    obtain ⟨hlo_r, hhi_r⟩ := hε₀ hε
    have hden_eq :
        ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d)) * ENNReal.ofReal (ε ^ ((n : ℝ) - d)) =
          ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d)) :=
      (ENNReal.ofReal_mul hγ.le).symm
    have hden0 : ENNReal.ofReal (unitBallVolConst ((n : ℝ) - d) * ε ^ ((n : ℝ) - d)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (mul_pos hγ (Real.rpow_pos_of_pos hε.1 _))).ne'
    rw [minkowskiRatio_def, hden_eq] at hlo_r hhi_r
    rw [ENNReal.le_div_iff_mul_le (.inl hden0) (.inl ENNReal.ofReal_ne_top)] at hlo_r
    rw [ENNReal.div_le_iff_le_mul (.inl hden0) (.inl ENNReal.ofReal_ne_top)] at hhi_r
    have hpow_nn : 0 ≤ ε ^ ((n : ℝ) - d) := Real.rpow_nonneg hε.1.le _
    constructor
    · refine le_trans ?_ hlo_r
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg a)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      dsimp only [c₁]
      ring
    · refine hhi_r.trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg b)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      dsimp only [C₁]
      ring
  let δ : ℝ := ε₀ / 2
  have hδ_mem : δ ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨half_pos hε₀_pos, half_lt_self hε₀_pos⟩
  have hδ_pos : 0 < δ := hδ_mem.1
  let c₂ : ℝ := c₁ * (δ / L) ^ ((n : ℝ) - d)
  let C₂ : ℝ := C₁ * (L / δ) ^ d
  have hc₂_pos : 0 < c₂ := mul_pos hc₁_pos (Real.rpow_pos_of_pos (div_pos hδ_pos hL) _)
  have hC₂_pos : 0 < C₂ := mul_pos hC₁_pos (Real.rpow_pos_of_pos (div_pos hL hδ_pos) _)
  let M : ℝ := max (max 1 (max c₁⁻¹ c₂⁻¹)) (max C₁ C₂)
  refine ⟨M, le_trans (le_max_left 1 _) (le_max_left _ _), fun ε hε ↦ ?_⟩
  have hM1 : 1 ≤ M := le_trans (le_max_left 1 _) (le_max_left _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hMinv_c₁ : M⁻¹ ≤ c₁ := by
    have hc₁_inv : c₁⁻¹ ≤ M :=
      (le_max_left c₁⁻¹ c₂⁻¹).trans ((le_max_right 1 _).trans (le_max_left _ _))
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc₁_pos) hc₁_inv
  have hMinv_c₂ : M⁻¹ ≤ c₂ := by
    have hc₂_inv : c₂⁻¹ ≤ M :=
      (le_max_right c₁⁻¹ c₂⁻¹).trans ((le_max_right 1 _).trans (le_max_left _ _))
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hc₂_pos) hc₂_inv
  have hC₁_M : C₁ ≤ M := (le_max_left C₁ C₂).trans (le_max_right _ _)
  have hC₂_M : C₂ ≤ M := (le_max_right C₁ C₂).trans (le_max_right _ _)
  have hpow_nn : 0 ≤ ε ^ ((n : ℝ) - d) := Real.rpow_nonneg hε.1.le _
  rcases lt_or_ge ε ε₀ with hlt | hge
  · obtain ⟨hlo_s, hhi_s⟩ := hsmall ε ⟨hε.1, hlt⟩
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hMinv_c₁ hpow_nn)).trans hlo_s,
      hhi_s.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁_M hpow_nn))⟩
  · have hδε : δ ≤ ε := (half_lt_self hε₀_pos).le.trans hge
    obtain ⟨hlo_δ, hhi_δ⟩ := hsmall δ hδ_mem
    constructor
    · have hc₂_le : c₂ * ε ^ ((n : ℝ) - d) ≤ c₁ * δ ^ ((n : ℝ) - d) := by
        have hεL : ε ^ ((n : ℝ) - d) ≤ L ^ ((n : ℝ) - d) :=
          Real.rpow_le_rpow hε.1.le hε.2 hnd
        have hdiv : (δ / L) ^ ((n : ℝ) - d) * ε ^ ((n : ℝ) - d) ≤ δ ^ ((n : ℝ) - d) := by
          rw [Real.div_rpow hδ_pos.le hL.le, div_mul_eq_mul_div,
            div_le_iff₀ (Real.rpow_pos_of_pos hL _)]
          exact mul_le_mul_of_nonneg_left hεL (Real.rpow_nonneg hδ_pos.le _)
        dsimp only [c₂]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hdiv hc₁_pos.le
      exact (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right hMinv_c₂ hpow_nn).trans hc₂_le)).trans
        (hlo_δ.trans (measure_mono (Metric.cthickening_mono hδε S)))
    · let x : ℝ := ε / δ
      have hx1 : 1 ≤ x := (one_le_div hδ_pos).mpr hδε
      have hmul_eq : x * δ = ε := div_mul_cancel₀ ε hδ_pos.ne'
      have hks := volume_cthickening_mul_le S hδ_pos hx1
      rw [hmul_eq] at hks
      have hprod_le : x ^ n * (C₁ * δ ^ ((n : ℝ) - d)) ≤ C₂ * ε ^ ((n : ℝ) - d) := by
        have hpow_eq : (ε / δ) ^ n * δ ^ ((n : ℝ) - d) = (ε / δ) ^ d * ε ^ ((n : ℝ) - d) := by
          rw [← Real.rpow_natCast (ε / δ) n,
            Real.div_rpow hε.1.le hδ_pos.le, Real.div_rpow hε.1.le hδ_pos.le]
          have hε0 : ε ^ (n : ℝ) = ε ^ d * ε ^ ((n : ℝ) - d) := by
            rw [← Real.rpow_add hε.1]
            ring_nf
          have hδ0 : δ ^ ((n : ℝ) - d) = δ ^ (n : ℝ) * (δ ^ d)⁻¹ := by
            rw [← Real.rpow_neg hδ_pos.le, ← Real.rpow_add hδ_pos, ← sub_eq_add_neg]
          rw [hε0, hδ0]
          have hδn : δ ^ (n : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hδ_pos _).ne'
          field_simp [hδn]
        have hεL_d : (ε / δ) ^ d ≤ (L / δ) ^ d :=
          Real.rpow_le_rpow (div_nonneg hε.1.le hδ_pos.le)
            (div_le_div_of_nonneg_right hε.2 hδ_pos.le) hd0
        calc
          x ^ n * (C₁ * δ ^ ((n : ℝ) - d))
            = C₁ * ((ε / δ) ^ n * δ ^ ((n : ℝ) - d)) := by dsimp only [x]; ring
          _ = C₁ * ((ε / δ) ^ d * ε ^ ((n : ℝ) - d)) := by rw [hpow_eq]
          _ ≤ C₁ * ((L / δ) ^ d * ε ^ ((n : ℝ) - d)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hεL_d hpow_nn) hC₁_pos.le
          _ = C₂ * ε ^ ((n : ℝ) - d) := by dsimp only [C₂]; ring
      calc
        volume (Metric.cthickening ε S)
          ≤ ENNReal.ofReal (x ^ n) * volume (Metric.cthickening δ S) := hks
        _ ≤ ENNReal.ofReal (x ^ n) * ENNReal.ofReal (C₁ * δ ^ ((n : ℝ) - d)) :=
            mul_le_mul_of_nonneg_left hhi_δ zero_le
        _ = ENNReal.ofReal (x ^ n * (C₁ * δ ^ ((n : ℝ) - d))) :=
            (ENNReal.ofReal_mul (pow_nonneg (div_nonneg hε.1.le hδ_pos.le) n)).symm
        _ ≤ ENNReal.ofReal (M * ε ^ ((n : ℝ) - d)) :=
            ENNReal.ofReal_le_ofReal (hprod_le.trans (mul_le_mul_of_nonneg_right hC₂_M hpow_nn))

/-- Two-sided real tube-volume bounds on `(0, L]` for any `d`-Minkowski non-degenerate set. -/
theorem volume_cthickening_two_sided_of_isMinkowskiNonDegenerate {n : ℕ} {d L : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) (hL : 0 < L) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ ε ∈ Set.Ioc 0 L,
      M⁻¹ * ε ^ ((n : ℝ) - d) ≤ volume.real (Metric.cthickening ε S) ∧
        volume.real (Metric.cthickening ε S) ≤ M * ε ^ ((n : ℝ) - d) := by
  obtain ⟨M, hM, hbounds⟩ := volume_cthickening_two_sided_ennreal_of_isMinkowskiNonDegenerate h hL
  refine ⟨M, hM, fun ε hε ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hbounds ε hε
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hpow_nn : 0 ≤ ε ^ ((n : ℝ) - d) := Real.rpow_nonneg hε.1.le _
  have hne_top : volume (Metric.cthickening ε S) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hhi
  constructor
  · have h1 := ENNReal.toReal_mono hne_top hlo
    rwa [ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hM_pos.le) hpow_nn)] at h1
  · have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hhi
    rwa [ENNReal.toReal_ofReal (mul_nonneg hM_pos.le hpow_nn)] at h2

/-- Closed thickenings of any $d$-Minkowski non-degenerate set have finite volume. -/
theorem IsMinkowskiNonDegenerate.volume_cthickening_ne_top {n : ℕ} {d : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (h : IsMinkowskiNonDegenerate d S) (ε : ℝ) :
    volume (Metric.cthickening ε S) ≠ ⊤ :=
  volume_cthickening_ne_top_of_isBounded h.isBounded ε

/-- Finite indexed union distributes over `Metric.cthickening`. -/
theorem cthickening_biUnion_finset {α ι : Type*} [PseudoEMetricSpace α] (ε : ℝ)
    (s : Finset ι) (f : ι → Set α) :
    Metric.cthickening ε (⋃ i ∈ s, f i) = ⋃ i ∈ s, Metric.cthickening ε (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Metric.cthickening_union, ih]

/-- Auxiliary: if `∀ a ∈ A, ‖a‖ ≤ R` and `0 ≤ ε`, then every `x ∈ cthickening ε A` satisfies
`‖x‖ ≤ R + ε`. -/
private lemma norm_le_of_mem_cthickening {E : Type*} [NormedAddCommGroup E]
    {A : Set E} {R ε : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R) (hε : 0 ≤ ε) {x : E}
    (hx : x ∈ Metric.cthickening ε A) : ‖x‖ ≤ R + ε := by
  by_cases hAne : A.Nonempty
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hinf : Metric.infDist x A ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε (Metric.mem_cthickening_iff.mp hx)
    obtain ⟨a, haA, hxa⟩ := (Metric.infDist_lt_iff hAne).mp (lt_add_of_le_of_pos hinf hη)
    have htri := dist_triangle x a 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith [hA a haA]
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Metric.cthickening_empty] at hx
    exact hx.elim

/-- Auxiliary: if `∀ b ∈ B, R ≤ ‖b‖` and `0 ≤ ε`, then every `x ∈ cthickening ε B` satisfies
`R - ε ≤ ‖x‖`. -/
private lemma le_norm_of_mem_cthickening {E : Type*} [NormedAddCommGroup E]
    {B : Set E} {R ε : ℝ} (hB : ∀ b ∈ B, R ≤ ‖b‖) (hε : 0 ≤ ε) {x : E}
    (hx : x ∈ Metric.cthickening ε B) : R - ε ≤ ‖x‖ := by
  by_cases hBne : B.Nonempty
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    have hinf : Metric.infDist x B ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal hε (Metric.mem_cthickening_iff.mp hx)
    obtain ⟨b, hbB, hxb⟩ := (Metric.infDist_lt_iff hBne).mp (lt_add_of_le_of_pos hinf hη)
    have htri := dist_triangle b x 0
    rw [dist_zero_right, dist_zero_right, dist_comm b x] at htri
    linarith [hB b hbB]
  · rw [Set.not_nonempty_iff_eq_empty.mp hBne, Metric.cthickening_empty] at hx
    exact hx.elim

/-- Null intersection of thickenings of radially separated sets in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_cthickening_inter_eq_zero_of_norm_sep {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {R₁ R₂ ε : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R₁)
    (hB : ∀ b ∈ B, R₂ ≤ ‖b‖) (hsep : R₁ + 2 * ε ≤ R₂) (hlt : R₁ < R₂) (hε : 0 ≤ ε) :
    volume (Metric.cthickening ε A ∩ Metric.cthickening ε B) = 0 := by
  cases n with
  | zero =>
    have hempty : Metric.cthickening ε A ∩ Metric.cthickening ε B = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxA hxB
      have h1 : ‖x‖ ≤ R₁ + ε := norm_le_of_mem_cthickening hA hε hxA
      have h2 : R₂ - ε ≤ ‖x‖ := le_norm_of_mem_cthickening hB hε hxB
      have hx0 : x = 0 := Subsingleton.elim x 0
      rw [hx0, norm_zero] at h1 h2
      by_cases hAne : A.Nonempty
      · obtain ⟨a, ha⟩ := hAne
        have ha0 : a = 0 := Subsingleton.elim a 0
        have haR : 0 ≤ R₁ := by simpa [ha0] using hA a ha
        by_cases hBne : B.Nonempty
        · obtain ⟨b, hb⟩ := hBne
          have hb0 : b = 0 := Subsingleton.elim b 0
          have hbR : R₂ ≤ 0 := by simpa [hb0] using hB b hb
          linarith
        · rw [Set.not_nonempty_iff_eq_empty.mp hBne, Metric.cthickening_empty] at hxB
          exact hxB
      · rw [Set.not_nonempty_iff_eq_empty.mp hAne, Metric.cthickening_empty] at hxA
        exact hxA
    rw [hempty, measure_empty]
  | succ k =>
    rcases lt_or_eq_of_le hsep with hstrict | heq
    · have hempty : Metric.cthickening ε A ∩ Metric.cthickening ε B = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hxA hxB
        have h1 : ‖x‖ ≤ R₁ + ε := norm_le_of_mem_cthickening hA hε hxA
        have h2 : R₂ - ε ≤ ‖x‖ := le_norm_of_mem_cthickening hB hε hxB
        linarith
      rw [hempty, measure_empty]
    · have hsub : Metric.cthickening ε A ∩ Metric.cthickening ε B ⊆
          Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) (R₁ + ε) := by
        intro x hx
        have h1 : ‖x‖ ≤ R₁ + ε := norm_le_of_mem_cthickening hA hε hx.1
        have h2 : R₂ - ε ≤ ‖x‖ := le_norm_of_mem_cthickening hB hε hx.2
        rw [Metric.mem_sphere, dist_zero_right]
        linarith
      exact measure_mono_null hsub (Measure.addHaar_sphere volume 0 (R₁ + ε))

/-- Volume additivity of thickenings of radially separated sets in `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_cthickening_union_eq_add_of_norm_sep {n : ℕ}
    {A B : Set (EuclideanSpace ℝ (Fin n))} {R₁ R₂ ε : ℝ} (hA : ∀ a ∈ A, ‖a‖ ≤ R₁)
    (hB : ∀ b ∈ B, R₂ ≤ ‖b‖) (hsep : R₁ + 2 * ε ≤ R₂) (hlt : R₁ < R₂) (hε : 0 ≤ ε) :
    volume (Metric.cthickening ε (A ∪ B)) =
      volume (Metric.cthickening ε A) + volume (Metric.cthickening ε B) := by
  have hinter := volume_cthickening_inter_eq_zero_of_norm_sep hA hB hsep hlt hε
  have hadd := measure_union_add_inter (μ := volume)
    (s := Metric.cthickening ε A) (t := Metric.cthickening ε B)
    Metric.isClosed_cthickening.measurableSet
  rw [hinter, add_zero, ← Metric.cthickening_union] at hadd
  exact hadd

/-- Finite-union additivity for any family of measurable sets with pairwise null intersections. -/
private lemma measure_biUnion_finset_eq_sum_of_inter_null {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → Set α} (hf_meas : ∀ i ∈ s, MeasurableSet (f i))
    (hnull : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (f i ∩ f j) = 0) :
    μ (⋃ i ∈ s, f i) = ∑ i ∈ s, μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_meas_s : ∀ i ∈ s, MeasurableSet (f i) :=
      fun i hi ↦ hf_meas i (Finset.mem_insert_of_mem hi)
    have hnull_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → μ (f i ∩ f j) = 0 :=
      fun i hi j hj hij ↦ hnull i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have ih' := ih hf_meas_s hnull_s
    have hinter : μ (f a ∩ ⋃ i ∈ s, f i) = 0 := by
      rw [Set.inter_iUnion₂, ← nonpos_iff_eq_zero]
      calc
        μ (⋃ i ∈ s, f a ∩ f i) ≤ ∑ i ∈ s, μ (f a ∩ f i) := measure_biUnion_finset_le s _
        _ = 0 := Finset.sum_eq_zero fun i hi ↦
            hnull a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
              (fun hEq ↦ ha (hEq ▸ hi))
    have hmeas_u : MeasurableSet (⋃ i ∈ s, f i) :=
      Finset.measurableSet_biUnion s fun i hi ↦ hf_meas_s i hi
    have hadd := measure_union_add_inter (μ := μ)
      (s := f a) (t := ⋃ i ∈ s, f i) hmeas_u
    rw [hinter, add_zero] at hadd
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha, ← ih', hadd]

/-- Additivity of Minkowski sausage volumes over a finite family of radially separated dilations
of a subset of the unit sphere. -/
theorem volume_cthickening_biUnion_smul_eq_sum {n : ℕ} {ι : Type*}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : S ⊆ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (s : Finset ι) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 ≤ r i) {ε : ℝ}
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * ε ≤ |r i - r j| ∧ r i ≠ r j) :
    volume (Metric.cthickening ε (⋃ i ∈ s, (r i) • S)) =
      ∑ i ∈ s, volume (Metric.cthickening ε ((r i) • S)) := by
  rw [cthickening_biUnion_finset]
  refine measure_biUnion_finset_eq_sum_of_inter_null s
    (fun _ _ ↦ Metric.isClosed_cthickening.measurableSet) fun i hi j hj hij ↦ ?_
  have hnorm : ∀ k ∈ s, ∀ x ∈ (r k) • S, ‖x‖ = r k := by
    intro k hk x hx
    rcases hx with ⟨u, hu, rfl⟩
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hS hu
    rw [norm_smul, Real.norm_of_nonneg (hr k hk), hu_norm, mul_one]
  obtain ⟨habs, hne⟩ := hsep i hi j hj hij
  rcases le_or_gt 0 ε with hε | hε
  · rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep_ij : r i + 2 * ε ≤ r j := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlt.le)] at habs
        linarith
      exact volume_cthickening_inter_eq_zero_of_norm_sep (fun x hx ↦ (hnorm i hi x hx).le)
        (fun x hx ↦ (hnorm j hj x hx).ge) hsep_ij hlt hε
    · have hsep_ji : r j + 2 * ε ≤ r i := by
        rw [abs_of_nonneg (sub_nonneg.mpr hgt.le)] at habs
        linarith
      rw [Set.inter_comm]
      exact volume_cthickening_inter_eq_zero_of_norm_sep (fun x hx ↦ (hnorm j hj x hx).le)
        (fun x hx ↦ (hnorm i hi x hx).ge) hsep_ji hgt hε
  · have hsub_sph : ∀ k ∈ s, Metric.cthickening ε ((r k) • S) ⊆
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) (r k) := fun k hk ↦ by
      rw [Metric.cthickening_of_nonpos hε.le]
      refine Metric.isClosed_sphere.closure_subset_iff.mpr fun x hx ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right]
      exact hnorm k hk x hx
    have hempty : Metric.cthickening ε ((r i) • S) ∩ Metric.cthickening ε ((r j) • S) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxi hxj
      have h1 := Metric.mem_sphere.mp (hsub_sph i hi hxi)
      have h2 := Metric.mem_sphere.mp (hsub_sph j hj hxj)
      rw [dist_zero_right] at h1 h2
      exact hne (h1.symm.trans h2)
    rw [hempty, measure_empty]

end SausageGeometry

end MeasureTheory

end

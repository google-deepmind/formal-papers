module

public import PaperLib.MeasureTheory.Geometric.PackingMeasure
public import PaperLib.Topology.MetricSpace.AssouadDimension
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Ahlfors--David Regularity, Hausdorff Equivalence, and Dimension Coincidence

Scale-bounded, uniformly local, set-theoretic Ahlfors--David, and global Ahlfors regularity on
pseudometric and metric spaces, with uniform local doubling, separated packing and external
covering bounds, global Assouad homogeneity, two-sided Hausdorff measure equivalence, four-way
dimension coincidence ($\dim_{\mathrm{H}} = \dim_{\mathrm{P}} = \overline{\dim}_{\mathrm{B}} =
\dim_{\mathrm{A}} = s$), and Euclidean and Dirac witnesses.

## Main declarations

- `IsAhlforsRegularUpTo`, `IsUnifLocAhlforsRegularOn`, `IsAhlforsDavidRegularSet`,
  `IsGloballyAhlforsRegularMeasure` (in `MeasureTheory`)
- `IsAhlforsRegularUpTo.measure_closedBall_two_mul_le`, `isUnifLocDoublingMeasure`,
  `packingNumber_inter_closedBall_le`, `externalCoveringNumber_inter_closedBall_le`,
  `exists_isAssouadHomogeneous`, `assouadDim_le`, `isDoubling_of_univ`
- `IsAhlforsRegularUpTo.measure_le_hausdorffMeasure`, `hausdorffMeasure_le_measure`,
  `hausdorffMeasure_le_measure_inter_of_isOpen`
- `IsAhlforsRegularUpTo.dimH_eq`, `packingDim_eq`, `upperBoxDim_eq`, `assouadDim_eq`,
  `dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq`,
  `IsAhlforsDavidRegularSet.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq`
- `isAhlforsRegularUpTo_dirac_singleton`, `not_isAhlforsDavidRegularSet_singleton_of_pos`,
  `isUnifLocAhlforsRegularOn_volume_euclideanSpace`, `isAhlforsDavidRegularSet_euclideanUnitCube`,
  `dimH_euclideanUnitCube`, `packingDim_euclideanUnitCube`, `upperBoxDim_euclideanUnitCube`,
  `assouadDim_euclideanUnitCube`, `not_isUnifLocAhlforsRegularOn_dirac_zero_real`,
  `not_isAhlforsRegularUpTo_dirac_zero_real`, `not_isUnifLocAhlforsRegularOn_zero`
-/

@[expose] public section

open Bornology Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Definitions, Projections, Monotonicity, and Finite-Mass Criterion -/

section Definitions
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure $\mu$ on $X$ is *Ahlfors $(s, c_1, c_2)$-regular on $E \subseteq X$ up to scale
$R_0 \in (0, \infty]$* if $s \ge 0$, $c_1, c_2 > 0$, $R_0 > 0$, and
$c_1 r^s \le \mu(E \cap \overline{B}(x, r)) \le c_2 r^s$ for all $x \in E$ and $0 < r < R_0$. -/
def IsAhlforsRegularUpTo (μ : Measure X) (s c₁ c₂ : ℝ) (R₀ : ℝ≥0∞) (E : Set X) : Prop :=
  0 ≤ s ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < R₀ ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R₀ →
    ENNReal.ofReal (c₁ * r ^ s) ≤ μ (E ∩ Metric.closedBall x r) ∧
      μ (E ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s)

/-- Definitional unfolding of `MeasureTheory.IsAhlforsRegularUpTo`. -/
theorem isAhlforsRegularUpTo_def (μ : Measure X) (s c₁ c₂ : ℝ) (R₀ : ℝ≥0∞) (E : Set X) :
    IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E = (0 ≤ s ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < R₀ ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R₀ →
        ENNReal.ofReal (c₁ * r ^ s) ≤ μ (E ∩ Metric.closedBall x r) ∧
          μ (E ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s)) := rfl

/-- Characterization of `MeasureTheory.IsAhlforsRegularUpTo` by its defining conditions. -/
@[simp, grind =]
theorem isAhlforsRegularUpTo_iff {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X} :
    IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E ↔ 0 ≤ s ∧ 0 < c₁ ∧ 0 < c₂ ∧ 0 < R₀ ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < R₀ →
        ENNReal.ofReal (c₁ * r ^ s) ≤ μ (E ∩ Metric.closedBall x r) ∧
          μ (E ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s) := Iff.rfl

/-- A measure $\mu$ on $X$ is *uniformly locally Ahlfors $s$-regular on $E \subseteq X$* if it is
Ahlfors $(s, c_1, c_2)$-regular on $E$ up to some scale $R_0 > 0$. -/
def IsUnifLocAhlforsRegularOn (μ : Measure X) (s : ℝ) (E : Set X) : Prop :=
  ∃ c₁ c₂ : ℝ, ∃ R₀ : ℝ≥0∞, IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E

/-- Definitional unfolding of `MeasureTheory.IsUnifLocAhlforsRegularOn`. -/
theorem isUnifLocAhlforsRegularOn_def (μ : Measure X) (s : ℝ) (E : Set X) :
    IsUnifLocAhlforsRegularOn μ s E = ∃ c₁ c₂ R₀, IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E := rfl

/-- Characterization of `MeasureTheory.IsUnifLocAhlforsRegularOn` by scale-bounded regularity. -/
@[simp, grind =] theorem isUnifLocAhlforsRegularOn_iff {μ : Measure X} {s : ℝ} {E : Set X} :
    IsUnifLocAhlforsRegularOn μ s E ↔ ∃ c₁ c₂ R₀, IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E := Iff.rfl

/-- A subset $E \subseteq X$ of a Borel pseudometric space is an *Ahlfors--David $s$-regular set*
if some Borel measure $\mu$ on $X$ is uniformly locally Ahlfors $s$-regular on $E$. -/
@[nolint unusedArguments]
def IsAhlforsDavidRegularSet [BorelSpace X] (s : ℝ) (E : Set X) : Prop :=
  ∃ μ : Measure X, IsUnifLocAhlforsRegularOn μ s E

/-- Definitional unfolding of `MeasureTheory.IsAhlforsDavidRegularSet`. -/
theorem isAhlforsDavidRegularSet_def [BorelSpace X] (s : ℝ) (E : Set X) :
    IsAhlforsDavidRegularSet s E = ∃ μ : Measure X, IsUnifLocAhlforsRegularOn μ s E := rfl

/-- Characterization of `MeasureTheory.IsAhlforsDavidRegularSet` by a witness Borel measure. -/
@[simp, grind =] theorem isAhlforsDavidRegularSet_iff [BorelSpace X] {s : ℝ} {E : Set X} :
    IsAhlforsDavidRegularSet s E ↔ ∃ μ : Measure X, IsUnifLocAhlforsRegularOn μ s E := Iff.rfl

/-- A Borel measure $\mu$ on $X$ is *globally Ahlfors $s$-regular* if $\mu$ is Ahlfors
$(s, c_1, c_2)$-regular on $\mathrm{supp}(\mu)$ up to scale $\mathrm{diam}(\mathrm{supp}(\mu))$. -/
@[nolint unusedArguments]
def IsGloballyAhlforsRegularMeasure [BorelSpace X] (μ : Measure X) (s : ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, IsAhlforsRegularUpTo μ s c₁ c₂ (Metric.ediam (Measure.support μ)) (Measure.support μ)

/-- Definitional unfolding of `MeasureTheory.IsGloballyAhlforsRegularMeasure`. -/
theorem isGloballyAhlforsRegularMeasure_def [BorelSpace X] (μ : Measure X) (s : ℝ) :
    IsGloballyAhlforsRegularMeasure μ s = ∃ c₁ c₂ : ℝ,
      IsAhlforsRegularUpTo μ s c₁ c₂ (Metric.ediam (Measure.support μ)) (Measure.support μ) := rfl

/-- Characterization of `MeasureTheory.IsGloballyAhlforsRegularMeasure` on `Measure.support μ`. -/
@[simp, grind =]
theorem isGloballyAhlforsRegularMeasure_iff [BorelSpace X] {μ : Measure X} {s : ℝ} :
    IsGloballyAhlforsRegularMeasure μ s ↔ ∃ c₁ c₂ : ℝ,
      IsAhlforsRegularUpTo μ s c₁ c₂ (Metric.ediam (Measure.support μ)) (Measure.support μ) :=
  Iff.rfl
variable {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ R₀' : ℝ≥0∞} {E : Set X}

/-- Nonnegativity $s \ge 0$ of the regularity exponent. -/
theorem IsAhlforsRegularUpTo.nonneg_dim (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) : 0 ≤ s := h.1

/-- Strict positivity $c_1 > 0$ of the lower Ahlfors constant. -/
theorem IsAhlforsRegularUpTo.c₁_pos (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) : 0 < c₁ := h.2.1

/-- Strict positivity $c_2 > 0$ of the upper Ahlfors constant. -/
theorem IsAhlforsRegularUpTo.c₂_pos (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) : 0 < c₂ := h.2.2.1

/-- Strict positivity $R_0 > 0$ of the regularity scale horizon. -/
theorem IsAhlforsRegularUpTo.R₀_pos (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) : 0 < R₀ := h.2.2.2.1

private lemma IsAhlforsRegularUpTo.exists_pos_lt_R₀ (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ENNReal.ofReal r₀ < R₀ := by
  obtain ⟨r₀, -, hr₀, hr₀R⟩ := ENNReal.lt_iff_exists_real_btwn.mp h.R₀_pos
  exact ⟨r₀, ENNReal.ofReal_pos.mp hr₀, hr₀R⟩

/-- Lower closed-ball mass bound $c_1 r^s \le \mu(E \cap \overline{B}(x, r))$. -/
theorem IsAhlforsRegularUpTo.le_measure_inter_closedBall (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) (hrR : ENNReal.ofReal r < R₀) :
    ENNReal.ofReal (c₁ * r ^ s) ≤ μ (E ∩ Metric.closedBall x r) := (h.2.2.2.2 x hx r hr hrR).1

/-- Upper closed-ball mass bound $\mu(E \cap \overline{B}(x, r)) \le c_2 r^s$. -/
theorem IsAhlforsRegularUpTo.measure_inter_closedBall_le (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr : 0 < r) (hrR : ENNReal.ofReal r < R₀) :
    μ (E ∩ Metric.closedBall x r) ≤ ENNReal.ofReal (c₂ * r ^ s) := (h.2.2.2.2 x hx r hr hrR).2

/-- Existential projection from `IsAhlforsRegularUpTo` to `IsUnifLocAhlforsRegularOn`. -/
theorem IsAhlforsRegularUpTo.isUnifLocAhlforsRegularOn (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) :
    IsUnifLocAhlforsRegularOn μ s E := ⟨c₁, c₂, R₀, h⟩

/-- Existential projection from `IsUnifLocAhlforsRegularOn` to `IsAhlforsDavidRegularSet`. -/
theorem IsUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet [BorelSpace X]
    (h : IsUnifLocAhlforsRegularOn μ s E) : IsAhlforsDavidRegularSet s E := ⟨μ, h⟩

/-- On any nonempty set $E$, $c_1 \le c_2$. -/
theorem IsAhlforsRegularUpTo.c₁_le_c₂ (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : E.Nonempty) :
    c₁ ≤ c₂ := by
  obtain ⟨x, hx⟩ := hE; obtain ⟨r, hr, hrR⟩ := h.exists_pos_lt_R₀
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos hr s
  have hle := (h.le_measure_inter_closedBall hx hr hrR).trans
    (h.measure_inter_closedBall_le hx hr hrR)
  exact le_of_mul_le_mul_right
    ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg h.c₂_pos.le hrs.le)).mp hle) hrs

/-- Shrinking the positive scale horizon $0 < R_0' \le R_0$ preserves `IsAhlforsRegularUpTo`. -/
theorem IsAhlforsRegularUpTo.mono_scale (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hR₀'_pos : 0 < R₀') (hR₀' : R₀' ≤ R₀) : IsAhlforsRegularUpTo μ s c₁ c₂ R₀' E :=
  ⟨h.nonneg_dim, h.c₁_pos, h.c₂_pos, hR₀'_pos, fun x hx r hr hrR' ↦
    h.2.2.2.2 x hx r hr (hrR'.trans_le hR₀')⟩

/-- If $\mathrm{diam}(E) < R_0$, then $\mu(E) < \infty$. -/
theorem IsAhlforsRegularUpTo.measure_lt_top_of_ediam_lt (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hdiam : Metric.ediam E < R₀) : μ E < ⊤ := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  obtain ⟨r, -, hr_ediam, hrR⟩ := ENNReal.lt_iff_exists_real_btwn.mp hdiam
  have hr : 0 < r := ENNReal.ofReal_pos.mp (zero_le.trans_lt hr_ediam)
  have hsub : E ⊆ E ∩ Metric.closedBall x₀ r := fun y hy ↦ ⟨hy, mem_closedBall.mpr <|
    dist_edist y x₀ ▸ ENNReal.toReal_le_of_le_ofReal hr.le
      ((edist_le_ediam_of_mem hy hx₀).trans hr_ediam.le)⟩
  exact (measure_mono hsub).trans_lt
    ((h.measure_inter_closedBall_le hx₀ hr hrR).trans_lt ENNReal.ofReal_lt_top)

/-- Any totally bounded Ahlfors-regular set $E$ has finite measure $\mu(E) < \infty$. -/
theorem IsAhlforsRegularUpTo.measure_lt_top_of_totallyBounded
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (htb : TotallyBounded E) : μ E < ⊤ := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp htb (r₀ / 2) (half_pos hr₀)
  have hcov : E ⊆ ⋃ z ∈ t, E ∩ Metric.ball z (r₀ / 2) := fun y hy ↦ by
    rcases mem_iUnion₂.mp (ht_cov hy) with ⟨z, hzt, hyz⟩; exact mem_iUnion₂.mpr ⟨z, hzt, hy, hyz⟩
  refine (measure_mono hcov).trans_lt (measure_biUnion_lt_top ht_fin fun z _ ↦ ?_)
  rcases (E ∩ Metric.ball z (r₀ / 2)).eq_empty_or_nonempty with hemp | ⟨x, hxE, hxz⟩
  · simp [hemp]
  have hsub : E ∩ Metric.ball z (r₀ / 2) ⊆ E ∩ Metric.closedBall x r₀ := fun y ⟨hyE, hyz⟩ ↦
    ⟨hyE, mem_closedBall.mpr (by
      rw [mem_ball] at hxz hyz
      have htri := dist_triangle y z x; rw [dist_comm z x] at htri; linarith)⟩
  exact (measure_mono hsub).trans_lt
    ((h.measure_inter_closedBall_le hxE hr₀ hr₀R).trans_lt ENNReal.ofReal_lt_top)
end Definitions

/-! ### Uniform Local Doubling, Covering & Packing Bounds, and Assouad Homogeneity -/

section AmbientDoubling
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}

/-- Quantitative closed-ball doubling on $X$: for $0 < r$ with $2r < R_0$,
$\mu(\overline{B}(x, 2r)) \le (2^s c_2 / c_1)\,\mu(\overline{B}(x, r))$. -/
theorem IsAhlforsRegularUpTo.measure_closedBall_two_mul_le
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ (Set.univ : Set X)) (x : X) {r : ℝ} (hr : 0 < r)
    (hrR : ENNReal.ofReal (2 * r) < R₀) :
    μ (Metric.closedBall x (2 * r)) ≤
      ENNReal.ofReal (2 ^ s * c₂ / c₁) * μ (Metric.closedBall x r) := by
  have hlow := h.le_measure_inter_closedBall (mem_univ x) hr
    ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrR)
  have hup := h.measure_inter_closedBall_le (mem_univ x) (by positivity) hrR
  rw [univ_inter] at hlow hup
  have h_alg : c₂ * (2 * r) ^ s = (2 ^ s * c₂ / c₁) * (c₁ * r ^ s) := by
    rw [Real.mul_rpow zero_le_two hr.le]; have hc₁ := h.c₁_pos.ne'; field_simp [hc₁]
  have h_nn : 0 ≤ 2 ^ s * c₂ / c₁ :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two s) h.c₂_pos.le) h.c₁_pos.le
  exact hup.trans ((by rw [h_alg, ENNReal.ofReal_mul h_nn] : _ = _).trans_le
    (mul_le_mul_of_nonneg_left hlow zero_le))

/-- Any measure Ahlfors $(s, c_1, c_2)$-regular on $X$ up to $R_0 > 0$ is uniformly locally
doubling (`IsUnifLocDoublingMeasure`). -/
theorem IsAhlforsRegularUpTo.isUnifLocDoublingMeasure
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ (Set.univ : Set X)) : IsUnifLocDoublingMeasure μ := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀; refine ⟨⟨Real.toNNReal (2 ^ s * c₂ / c₁), ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with ε hε x
  exact h.measure_closedBall_two_mul_le x hε.1
    ((ENNReal.ofReal_le_ofReal (by linarith [hε.2])).trans_lt hr₀R)

/-- Any measure uniformly locally Ahlfors $s$-regular on $X$ is uniformly locally doubling. -/
theorem IsUnifLocAhlforsRegularOn.isUnifLocDoublingMeasure
    (h : IsUnifLocAhlforsRegularOn μ s (Set.univ : Set X)) : IsUnifLocDoublingMeasure μ := by
  rcases h with ⟨_, _, _, h⟩; exact h.isUnifLocDoublingMeasure
end AmbientDoubling

section MeasureInterHelpers
private lemma tendsto_div_rpow_zero (c a b : ℝ) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ c * (a / (n + 2 + b : ℝ)) ^ p) atTop (𝓝 0) := by
  have h_div : Tendsto (fun n : ℕ ↦ a / (n + 2 + b : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds)
  simpa [Real.zero_rpow hp.ne'] using (h_div.rpow_const (Or.inr hp.le)).const_mul c

private lemma tsum_le_measure_inter_of_pairwiseDisjoint {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {E S u : Set X} {B : X → Set X} {w : u → ℝ≥0∞} (hdisj : u.PairwiseDisjoint B)
    (hmeas : ∀ x ∈ u, MeasurableSet (B x)) (hsub : ∀ x ∈ u, B x ⊆ S)
    (hw : ∀ x : u, w x ≤ μ (E ∩ B x)) : ∑' x : u, w x ≤ μ (E ∩ S) := by
  rw [tsum_eq_iSup_sum]; refine iSup_le fun F ↦ ?_
  let F' : Finset X := F.map ⟨Subtype.val, Subtype.val_injective⟩
  have hF'u : (F' : Set X) ⊆ u := fun x hx ↦ by
    rcases Finset.mem_map.mp hx with ⟨y, -, rfl⟩; exact y.property
  have hmu : MeasurableSet (⋃ x ∈ F', B x) :=
    MeasurableSet.biUnion F'.countable_toSet fun x hx ↦ hmeas x (hF'u hx)
  calc ∑ x ∈ F, w x ≤ ∑ x ∈ F, μ (E ∩ B x) := Finset.sum_le_sum fun x _ ↦ hw x
    _ = ∑ x ∈ F', (μ.restrict E) (B x) := by
      rw [Finset.sum_map]; exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp; rw [Measure.restrict_apply (hmeas x x.property), inter_comm]
    _ = (μ.restrict E) (⋃ x ∈ F', B x) :=
      (measure_biUnion_finset (hdisj.subset hF'u) fun x hx ↦ hmeas x (hF'u hx)).symm
    _ = μ (E ∩ ⋃ x ∈ F', B x) := by rw [Measure.restrict_apply hmu, inter_comm]
    _ ≤ μ (E ∩ S) := measure_mono (inter_subset_inter_right E <|
      iUnion₂_subset fun x hx ↦ hsub x (hF'u hx))

private lemma pairwiseDisjoint_closedBall_of_isSeparated {X : Type*} [PseudoMetricSpace X]
    {r : ℝ≥0} {C : Set X} (hsep : Metric.IsSeparated (2 * r : ℝ≥0) C) :
    C.PairwiseDisjoint (fun y ↦ Metric.closedBall y (r : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hne; rw [Function.onFun, disjoint_left]; intro z hz₁ hz₂
  have hgt : ((2 * r : ℝ≥0) : ℝ≥0∞) < edist y₁ y₂ := hsep hy₁ hy₂ hne
  rw [edist_dist, ENNReal.coe_lt_ofReal, NNReal.coe_mul, NNReal.coe_ofNat] at hgt
  rw [mem_closedBall] at hz₁ hz₂
  have htri := dist_triangle y₁ z y₂; rw [dist_comm y₁ z] at htri; linarith

private lemma ediam_closedBall_le {X : Type*} [PseudoMetricSpace X] (x : X) (r : ℝ) :
    Metric.ediam (Metric.closedBall x r) ≤ ENNReal.ofReal (2 * r) :=
  Metric.ediam_le fun y hy z hz ↦ by
    rw [edist_dist]; rw [mem_closedBall] at hy hz
    have htri := dist_triangle y x z; rw [dist_comm x z] at htri
    exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma externalCoveringNumber_le_packingNumber {X : Type*} [PseudoMetricSpace X]
    (ε : ℝ≥0) (A : Set X) : Metric.externalCoveringNumber ε A ≤ Metric.packingNumber ε A :=
  (Metric.externalCoveringNumber_le_coveringNumber ε A).trans
    (Metric.coveringNumber_le_packingNumber ε A)
end MeasureInterHelpers

section CoveringAndAssouad
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
private lemma packingNumber_le_of_inter_closedBall_subset
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) {A S : Set X} (hAE : A ⊆ E) {r : ℝ≥0} (hr : 0 < r)
    (hrR : ENNReal.ofReal (r : ℝ) < R₀) (hsub : ∀ y ∈ A, Metric.closedBall y (r : ℝ) ⊆ S)
    (hfin : μ (E ∩ S) ≠ ⊤) :
    (Metric.packingNumber (2 * r) A : ℝ≥0∞) * ENNReal.ofReal (c₁ * (r : ℝ) ^ s) ≤ μ (E ∩ S) ∧
      Metric.packingNumber (2 * r) A ≠ ⊤ := by
  have hr_real : (0 : ℝ) < r := hr; let K : ℝ≥0∞ := ENNReal.ofReal (c₁ * (r : ℝ) ^ s)
  have hK0 : K ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr_real s))).ne'
  have hCb : ∀ C ⊆ A, Metric.IsSeparated (2 * r : ℝ≥0) C → (C.encard : ℝ≥0∞) * K ≤ μ (E ∩ S) :=
    fun C hCA hCsep ↦ (ENNReal.tsum_set_const C K).symm.trans_le
      (tsum_le_measure_inter_of_pairwiseDisjoint (pairwiseDisjoint_closedBall_of_isSeparated hCsep)
        (fun _ _ ↦ measurableSet_closedBall) (fun y hy ↦ hsub y (hCA hy)) fun y ↦
        h.le_measure_inter_closedBall (hAE (hCA y.property)) hr_real hrR)
  let B : ℕ := ⌊(μ (E ∩ S) / K).toReal⌋₊
  have hpack_ne : Metric.packingNumber (2 * r) A ≠ ⊤ :=
    (lt_of_le_of_lt (a := Metric.packingNumber (2 * r) A) (b := (B : ℕ∞))
      (iSup₂_le fun C hCA ↦ iSup_le fun hCsep ↦ by
        have hdiv : (C.encard : ℝ≥0∞) ≤ μ (E ∩ S) / K :=
          (ENNReal.le_div_iff_mul_le (Or.inl hK0) (Or.inl ENNReal.ofReal_ne_top)).mpr
            (hCb C hCA hCsep)
        have hlt : μ (E ∩ S) / K < ⊤ := ENNReal.div_lt_top hfin hK0
        lift C.encard to ℕ using ENat.toENNReal_ne_top.mp (hdiv.trans_lt hlt).ne with m
        exact Nat.cast_le.mpr (Nat.le_floor ((ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
          (by simpa [ENNReal.ofReal_natCast] using hdiv)))) (ENat.natCast_lt_top B)).ne
  obtain ⟨C₀, hC₀A, -, hC₀sep, hC₀card⟩ := Metric.exists_set_encard_eq_packingNumber hpack_ne
  exact ⟨hC₀card ▸ hCb C₀ hC₀A hC₀sep, hpack_ne⟩

/-- Local $(2r)$-packing bound $M_{2r}(E \cap \overline{B}(x, R)) \le (2^s c_2 / c_1) (R / r)^s$
for $x \in E$, $0 < R$ with $2R < R_0$, and $0 < r \le R$. -/
theorem IsAhlforsRegularUpTo.packingNumber_inter_closedBall_le
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) {x : X} (hx : x ∈ E) {R : ℝ} (hR : 0 < R)
    (hRR₀ : ENNReal.ofReal (2 * R) < R₀) {r : ℝ≥0} (hr : 0 < r) (hrR : (r : ℝ) ≤ R) :
    (Metric.packingNumber (2 * r) (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal (2 ^ s * c₂ / c₁ * (R / (r : ℝ)) ^ s) := by
  have hr_real : (0 : ℝ) < r := hr
  have hrR₀ : ENNReal.ofReal (r : ℝ) < R₀ := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hRR₀
  have hsub : ∀ y ∈ E ∩ Metric.closedBall x R,
      Metric.closedBall y (r : ℝ) ⊆ Metric.closedBall x (2 * R) := fun y hy z hzy ↦ by
    have hyx := hy.2; rw [mem_closedBall] at hyx hzy ⊢; linarith [dist_triangle z y x]
  have hup := h.measure_inter_closedBall_le hx (by positivity) hRR₀
  have hmul := (packingNumber_le_of_inter_closedBall_subset h inter_subset_left hr hrR₀ hsub
    (hup.trans_lt ENNReal.ofReal_lt_top).ne).1.trans hup
  have hc₁r_pos : 0 < c₁ * (r : ℝ) ^ s := mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr_real s)
  have h_alg : c₂ * (2 * R) ^ s / (c₁ * (r : ℝ) ^ s) = 2 ^ s * c₂ / c₁ * (R / (r : ℝ)) ^ s := by
    rw [Real.mul_rpow zero_le_two hR.le, Real.div_rpow hR.le hr_real.le]
    have hc₁ := h.c₁_pos.ne'; have hrs := (Real.rpow_pos_of_pos hr_real s).ne'
    field_simp [hc₁, hrs]
  rw [← h_alg, ENNReal.ofReal_div_of_pos hc₁r_pos]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc₁r_pos).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr hmul

/-- Local $(2r)$-covering and packing chain $N^{\mathrm{ext}}_{2r}(E \cap \overline{B}(x, R)) \le
M_{2r}(E \cap \overline{B}(x, R)) \le (2^s c_2 / c_1) (R / r)^s$. -/
theorem IsAhlforsRegularUpTo.externalCoveringNumber_inter_closedBall_le
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) {x : X} (hx : x ∈ E) {R : ℝ} (hR : 0 < R)
    (hRR₀ : ENNReal.ofReal (2 * R) < R₀) {r : ℝ≥0} (hr : 0 < r) (hrR : (r : ℝ) ≤ R) :
    (Metric.externalCoveringNumber (2 * r) (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
        (Metric.packingNumber (2 * r) (E ∩ Metric.closedBall x R) : ℝ≥0∞) ∧
      (Metric.externalCoveringNumber (2 * r) (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
        ENNReal.ofReal (2 ^ s * c₂ / c₁ * (R / (r : ℝ)) ^ s) := by
  have hle := ENat.toENNReal_mono (externalCoveringNumber_le_packingNumber (2 * r)
    (E ∩ Metric.closedBall x R))
  exact ⟨hle, hle.trans (h.packingNumber_inter_closedBall_le hx hR hRR₀ hr hrR)⟩

/-- Global Assouad homogeneity of bounded finite-mass Ahlfors-regular sets: if $E$ is bounded and
$\mu(E) < \infty$, there exists $C > 0$ such that $E$ is $(C, s)$-Assouad homogeneous. -/
theorem IsAhlforsRegularUpTo.exists_isAssouadHomogeneous
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hbdd : Bornology.IsBounded E) (hfin : μ E ≠ ⊤) :
    ∃ C : ℝ≥0, 0 < C ∧ Metric.IsAssouadHomogeneous C (NNReal.mk s h.nonneg_dim) E := by
  rcases E.eq_empty_or_nonempty with rfl | _
  · exact ⟨1, zero_lt_one, Metric.isAssouadHomogeneous_iff.mpr fun _ hx ↦ False.elim hx⟩
  obtain ⟨M_diam, hM_diam⟩ := Metric.isBounded_iff.mp hbdd
  let D : ℝ := max M_diam 1; have hD1 : 1 ≤ D := le_max_right _ _
  have hD_pos : 0 < D := zero_lt_one.trans_le hD1; obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀
  let ρ₀ : ℝ := min (r₀ / 3) 1; have hρ₀_pos : 0 < ρ₀ := lt_min (by positivity) zero_lt_one
  have hρ₀_le1 : ρ₀ ≤ 1 := min_le_right _ _; let ρ : ℝ≥0 := Real.toNNReal ρ₀
  have hρ_coe : (ρ : ℝ) = ρ₀ := Real.coe_toNNReal ρ₀ hρ₀_pos.le
  have hρ_pos : 0 < ρ := NNReal.coe_pos.mp (hρ_coe ▸ hρ₀_pos)
  have h2ρ_lt : ENNReal.ofReal (2 * (ρ : ℝ)) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by rw [hρ_coe]; linarith [min_le_left (r₀ / 3) 1])).trans_lt hr₀R
  let C₁ : ℝ≥0 := Real.toNNReal (4 ^ s * c₂ / c₁)
  let C₂ : ℝ≥0 := Real.toNNReal (((μ E).toReal / c₁) * (2 * D / ρ₀ ^ 2) ^ s)
  let C : ℝ≥0 := max 1 (max C₁ C₂)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _),
    Metric.isAssouadHomogeneous_iff.mpr fun x hx r R hr hrR ↦ ?_⟩
  have hr_real : (0 : ℝ) < r := hr
  rw [(by rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mk]; push_cast; rfl :
    (↑(C * (R / r) ^ (NNReal.mk s h.nonneg_dim : ℝ)) : ℝ≥0∞) =
      ENNReal.ofReal ((C : ℝ) * ((R : ℝ) / (r : ℝ)) ^ s))]
  by_cases hRρ : R ≤ ρ
  · have hR_real : (0 : ℝ) < R := hr.trans_le hrR
    have h2R_lt : ENNReal.ofReal (2 * (R : ℝ)) < R₀ :=
      (ENNReal.ofReal_le_ofReal (by have : (R : ℝ) ≤ ρ := hRρ; linarith)).trans_lt h2ρ_lt
    have hb := (h.externalCoveringNumber_inter_closedBall_le hx hR_real h2R_lt (half_pos hr)
      (by exact_mod_cast (NNReal.half_le_self r).trans hrR)).2
    rw [(by ext; push_cast; ring : (2 : ℝ≥0) * (r / 2) = r)] at hb
    have h4 : (2 : ℝ) ^ s * (2 : ℝ) ^ s = (4 : ℝ) ^ s := by
      rw [← Real.mul_rpow zero_le_two zero_le_two]; norm_num
    have heq : 2 ^ s * c₂ / c₁ * ((R : ℝ) / ((r / 2 : ℝ≥0) : ℝ)) ^ s =
        (4 ^ s * c₂ / c₁) * ((R : ℝ) / (r : ℝ)) ^ s := by
      rw [(by rw [NNReal.coe_div, NNReal.coe_ofNat]; ring :
          (R : ℝ) / ((r / 2 : ℝ≥0) : ℝ) = 2 * ((R : ℝ) / (r : ℝ))),
        Real.mul_rpow zero_le_two (div_nonneg hR_real.le hr_real.le), ← h4]; ring
    have hC₁_nn : 0 ≤ 4 ^ s * c₂ / c₁ :=
      div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) s) h.c₂_pos.le) h.c₁_pos.le
    have hC₁_le : 4 ^ s * c₂ / c₁ ≤ (C : ℝ) := (Real.coe_toNNReal _ hC₁_nn).symm.trans_le
      (NNReal.coe_le_coe.mpr ((le_max_left C₁ C₂).trans (le_max_right 1 _)))
    exact (hb.trans_eq (congrArg ENNReal.ofReal heq)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC₁_le (by positivity)))
  push Not at hRρ
  by_cases hrD : D < (r : ℝ)
  · have hed : Metric.ediam (E ∩ Metric.closedBall x R) ≤ r := Metric.ediam_le fun u hu v hv ↦ by
      rw [edist_dist]; exact (ENNReal.ofReal_le_ofReal
        (((hM_diam hu.1 hv.1).trans (le_max_left _ _)).trans hrD.le)).trans_eq
          ENNReal.ofReal_coe_nnreal
    have h1 : (Metric.externalCoveringNumber r (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤ 1 := by
      simpa using ENat.toENNReal_mono (Metric.externalCoveringNumber_le_one_of_ediam_le hed)
    have hC1 : (1 : ℝ) ≤ C := NNReal.coe_le_coe.mpr (le_max_left 1 _)
    have hpow1 : (1 : ℝ) ≤ ((R : ℝ) / (r : ℝ)) ^ s :=
      Real.one_le_rpow ((one_le_div hr_real).mpr hrR) h.nonneg_dim
    exact h1.trans (ENNReal.ofReal_one.symm.trans_le (ENNReal.ofReal_le_ofReal (by nlinarith)))
  push Not at hrD; let r' : ℝ≥0 := min r ρ; have hr'_pos : 0 < r' := lt_min hr hρ_pos
  have hr'_real : (0 : ℝ) < r' := hr'_pos
  have hr'2_real : (0 : ℝ) < ((r' / 2 : ℝ≥0) : ℝ) := half_pos hr'_pos
  have hr'2_lt : ENNReal.ofReal ((r' / 2 : ℝ≥0) : ℝ) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by
      have hle : (r' : ℝ) ≤ ρ := min_le_right r ρ
      rw [NNReal.coe_div, NNReal.coe_ofNat]; linarith [hρ₀_pos, hρ_coe])).trans_lt h2ρ_lt
  have hmul := (packingNumber_le_of_inter_closedBall_subset h (A := E ∩ Metric.closedBall x R)
    inter_subset_left (half_pos hr'_pos) hr'2_lt (fun _ _ ↦ subset_univ _)
    (by simpa only [inter_univ] using hfin)).1
  rw [inter_univ, (by ext; push_cast; ring : (2 : ℝ≥0) * (r' / 2) = r')] at hmul
  have hcov_le_pack : (Metric.externalCoveringNumber r (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
      Metric.packingNumber r' (E ∩ Metric.closedBall x R) :=
    ENat.toENNReal_mono ((Metric.externalCoveringNumber_anti (min_le_left r ρ)).trans
      (externalCoveringNumber_le_packingNumber r' _))
  have hc₁r'_pos : 0 < c₁ * ((r' / 2 : ℝ≥0) : ℝ) ^ s :=
    mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr'2_real s)
  have hpack_le : (Metric.packingNumber r' (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal ((μ E).toReal / (c₁ * ((r' / 2 : ℝ≥0) : ℝ) ^ s)) := by
    rw [ENNReal.ofReal_div_of_pos hc₁r'_pos, ENNReal.ofReal_toReal hfin]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hc₁r'_pos).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mpr hmul
  have hR_gt : ρ₀ < (R : ℝ) := hρ_coe ▸ (NNReal.coe_lt_coe.mpr hRρ)
  have hscale_base : ((r' / 2 : ℝ≥0) : ℝ)⁻¹ ≤ (2 * D / ρ₀ ^ 2) * ((R : ℝ) / (r : ℝ)) := by
    rw [NNReal.coe_div, NNReal.coe_ofNat, inv_div, div_le_iff₀ hr'_real, div_mul_div_comm,
      div_mul_eq_mul_div, le_div_iff₀ (mul_pos (sq_pos_of_pos hρ₀_pos) hr_real)]
    rcases le_total r ρ with hr_le | hρ_le
    · have hr'_eq : (r' : ℝ) = r := congrArg NNReal.toReal (min_eq_left hr_le)
      have hsq : ρ₀ ^ 2 ≤ D * (R : ℝ) :=
        (by nlinarith : ρ₀ ^ 2 ≤ 1 * ρ₀).trans (mul_le_mul hD1 hR_gt.le hρ₀_pos.le hD_pos.le)
      rw [hr'_eq]; nlinarith
    · have hr'_eq : (r' : ℝ) = ρ₀ := (congrArg NNReal.toReal (min_eq_right hρ_le)).trans hρ_coe
      have hprod : ρ₀ * (r : ℝ) ≤ (R : ℝ) * D :=
        mul_le_mul hR_gt.le hrD hr_real.le (hρ₀_pos.trans hR_gt).le
      rw [hr'_eq]; nlinarith
  have hμc_nn : 0 ≤ (μ E).toReal / c₁ := div_nonneg ENNReal.toReal_nonneg h.c₁_pos.le
  have hC₂_nn : 0 ≤ ((μ E).toReal / c₁) * (2 * D / ρ₀ ^ 2) ^ s :=
    mul_nonneg hμc_nn (Real.rpow_nonneg (by positivity) s)
  have hC₂_le : ((μ E).toReal / c₁) * (2 * D / ρ₀ ^ 2) ^ s ≤ (C : ℝ) :=
    (Real.coe_toNNReal _ hC₂_nn).symm.trans_le
      (NNReal.coe_le_coe.mpr ((le_max_right C₁ C₂).trans (le_max_right 1 _)))
  refine (hcov_le_pack.trans hpack_le).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_mul_eq_div_div, div_eq_mul_inv, ← Real.inv_rpow hr'2_real.le]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (inv_nonneg.mpr hr'2_real.le) hscale_base
    h.nonneg_dim) hμc_nn).trans ((by rw [Real.mul_rpow (by positivity) (by positivity),
      ← mul_assoc] : _ = _).le.trans (mul_le_mul_of_nonneg_right hC₂_le (by positivity)))

/-- If $\mathrm{diam}(E) < R_0$, then $E$ is $(C, s)$-Assouad homogeneous for some $C > 0$. -/
theorem IsAhlforsRegularUpTo.exists_isAssouadHomogeneous_of_ediam_lt
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hdiam : Metric.ediam E < R₀) :
    ∃ C : ℝ≥0, 0 < C ∧ Metric.IsAssouadHomogeneous C (NNReal.mk s h.nonneg_dim) E :=
  h.exists_isAssouadHomogeneous (Metric.isBounded_iff_ediam_ne_top.mpr (lt_top_of_lt hdiam).ne)
    (h.measure_lt_top_of_ediam_lt hdiam).ne

/-- Bounded finite-mass Ahlfors $s$-regular sets satisfy $\dim_{\mathrm{A}}(E) \le s$. -/
theorem IsAhlforsRegularUpTo.assouadDim_le (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hbdd : Bornology.IsBounded E) (hfin : μ E ≠ ⊤) : Metric.assouadDim E ≤ ENNReal.ofReal s := by
  obtain ⟨C, -, hC⟩ := h.exists_isAssouadHomogeneous hbdd hfin
  rw [ENNReal.ofReal_eq_coe_nnreal h.nonneg_dim]
  exact Metric.assouadDim_le_of_isAssouadHomogeneous hC

/-- If $X$ is bounded and carries a finite Borel measure Ahlfors $(s, c_1, c_2)$-regular on $X$ up
to scale $R_0$, then $X$ is a metric doubling space. -/
theorem IsAhlforsRegularUpTo.isDoubling_of_univ
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ (Set.univ : Set X))
    (hbdd : Bornology.IsBounded (Set.univ : Set X)) (hfin : μ Set.univ ≠ ⊤) : Metric.IsDoubling X :=
  Metric.isDoubling_iff_assouadDim_univ_lt_top.mpr <|
    (h.assouadDim_le hbdd hfin).trans_lt ENNReal.ofReal_lt_top
end CoveringAndAssouad

/-! ### Two-Sided Equivalence with $s$-Dimensional Hausdorff Measure -/

section HausdorffEquivalence
private lemma iInf_hausdorff_cover_le_tsum {X : Type*} [MetricSpace X] {d : ℝ} (hd : 0 ≤ d)
    {δ : ℝ≥0∞} {A u : Set X} [Countable u] {rad : X → ℝ} (hrad : ∀ y ∈ u, 0 ≤ rad y)
    (hδ : ∀ y ∈ u, ENNReal.ofReal (2 * rad y) ≤ δ)
    (hcov : A ⊆ ⋃ y ∈ u, Metric.closedBall y (rad y)) :
    (⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ),
      ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) ≤
        ∑' y : u, ENNReal.ofReal ((2 * rad y) ^ d) := by
  have : Encodable u := Encodable.ofCountable u
  let t : ℕ → Set X := fun n ↦ match Encodable.decode₂ u n with
    | some y => Metric.closedBall (y : X) (rad y) | none => ∅
  have hst : A ⊆ ⋃ n, t n := fun z hz ↦ by
    rcases mem_iUnion₂.mp (hcov hz) with ⟨y, hyu, hzy⟩
    exact mem_iUnion.mpr ⟨Encodable.encode (⟨y, hyu⟩ : u), by
      simp only [t, Encodable.decode₂_encode]; exact hzy⟩
  have ht : ∀ n, Metric.ediam (t n) ≤ δ := fun n ↦ by
    dsimp only [t]; split
    · next y _ => exact (ediam_closedBall_le _ _).trans (hδ y y.property)
    · simp
  refine iInf₂_le_of_le t hst (iInf_le_of_le ht ?_)
  let f : ℕ → ℝ≥0∞ := fun n ↦ ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d
  have hsupp : Function.support f ⊆ Set.range (Encodable.encode : u → ℕ) := fun n hn ↦ by
    rw [Function.mem_support] at hn; dsimp only [f, t] at hn
    cases hdec : Encodable.decode₂ u n with
    | none => simp [hdec] at hn | some y => exact ⟨y, Encodable.decode₂_eq_some.mp hdec⟩
  rw [← Encodable.encode_injective.tsum_eq hsupp]; refine tsum_le_tsum fun y ↦ ?_
  dsimp only [f]; rw [(by simp [t] : t (Encodable.encode y) = Metric.closedBall (y : X) (rad y))]
  exact iSup_le fun _ ↦ (ENNReal.rpow_le_rpow (ediam_closedBall_le _ _) hd).trans_eq
    (ENNReal.ofReal_rpow_of_nonneg (mul_nonneg zero_le_two (hrad y y.property)) hd)

private lemma measure_inter_singleton_eq_zero_of_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hs : 0 < s) {x : X} (hx : x ∈ E) :
    μ (E ∩ {x}) = 0 := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀
  have hg : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c₂ * (r₀ / (n + 2 + 0 : ℝ)) ^ s)) atTop (𝓝 0) :=
    ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal (tendsto_div_rpow_zero c₂ r₀ 0 hs)
  refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hg fun n ↦ ?_) zero_le
  have hrn_pos : 0 < r₀ / (n + 2 + 0 : ℝ) := by positivity
  exact (measure_mono (inter_subset_inter_right E
    (singleton_subset_iff.mpr (mem_closedBall_self hrn_pos.le)))).trans
    (h.measure_inter_closedBall_le hx hrn_pos
      ((ENNReal.ofReal_le_ofReal (div_le_self hr₀.le (by linarith))).trans_lt hr₀R))
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}

/-- Lower Hausdorff bound: $\mu(A) \le c_2\,\mu_{\mathrm{H}}^s(A)$ for every $A \subseteq E$. -/
theorem IsAhlforsRegularUpTo.measure_le_hausdorffMeasure (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    {A : Set X} (hAE : A ⊆ E) : μ A ≤ ENNReal.ofReal c₂ * μH[s] A := by
  obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀; let δ₀ : ℝ≥0∞ := ENNReal.ofReal (r₀ / 2)
  have hδ₀_pos : 0 < δ₀ := ENNReal.ofReal_pos.mpr (half_pos hr₀)
  have hδ₀_lt : δ₀ < R₀ := (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hr₀R
  have hc₂_ne0 : ENNReal.ofReal c₂ ≠ 0 := (ENNReal.ofReal_pos.mpr h.c₂_pos).ne'
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (Or.inl hc₂_ne0) (Or.inl ENNReal.ofReal_ne_top),
    Measure.hausdorffMeasure_apply]
  refine le_trans ?_ (le_iSup₂ δ₀ hδ₀_pos); refine le_iInf₂ fun t hst ↦ le_iInf fun ht ↦ ?_
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc₂_ne0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hpiece : ∀ n, μ (A ∩ t n) ≤
      ENNReal.ofReal c₂ * ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ s := fun n ↦ by
    rcases (A ∩ t n).eq_empty_or_nonempty with hemp | ⟨x, hxA, hxt⟩
    · simp [hemp]
    have htn_ne : (t n).Nonempty := ⟨x, hxt⟩; have hxE : x ∈ E := hAE hxA
    simp only [htn_ne, iSup_pos]; have hed_lt : Metric.ediam (t n) < R₀ := (ht n).trans_lt hδ₀_lt
    let d_n : ℝ := (Metric.ediam (t n)).toReal
    have hd_ofReal : ENNReal.ofReal d_n = Metric.ediam (t n) :=
      ENNReal.ofReal_toReal (lt_top_of_lt hed_lt).ne
    rcases ENNReal.toReal_nonneg.eq_or_lt with hd0 | hd_pos
    · have hed0 : Metric.ediam (t n) = 0 := by rw [← hd_ofReal]; dsimp [d_n]; rw [← hd0]; simp
      have hsub_sing : A ∩ t n ⊆ E ∩ {x} := fun z ⟨hzA, hzt⟩ ↦ ⟨hAE hzA, mem_singleton_iff.mpr <|
        edist_eq_zero.mp (le_antisymm ((edist_le_ediam_of_mem hzt hxt).trans_eq hed0) zero_le)⟩
      rcases h.nonneg_dim.eq_or_lt with hs0 | hs_pos
      · subst hs0
        simpa using (measure_mono hsub_sing).trans ((measure_mono (inter_subset_inter_right E
          (singleton_subset_iff.mpr (mem_closedBall_self (half_pos hr₀).le)))).trans
          (by simpa using h.measure_inter_closedBall_le hxE (half_pos hr₀) hδ₀_lt))
      · exact ((measure_mono hsub_sing).trans_eq
          (measure_inter_singleton_eq_zero_of_pos h hs_pos hxE)).trans zero_le
    · have hsub_ball : A ∩ t n ⊆ E ∩ Metric.closedBall x d_n := fun z ⟨hzA, hzt⟩ ↦
        ⟨hAE hzA, mem_closedBall.mpr <| dist_edist z x ▸ ENNReal.toReal_le_of_le_ofReal hd_pos.le
          ((edist_le_ediam_of_mem hzt hxt).trans_eq hd_ofReal.symm)⟩
      exact (measure_mono hsub_ball).trans ((h.measure_inter_closedBall_le hxE hd_pos
        (hd_ofReal.trans_lt hed_lt)).trans_eq (by
          rw [ENNReal.ofReal_mul h.c₂_pos.le, ← ENNReal.ofReal_rpow_of_pos hd_pos, hd_ofReal]))
  have hcov_inter : A ⊆ ⋃ n, (A ∩ t n) := fun z hz ↦ by
    rcases mem_iUnion.mp (hst hz) with ⟨n, hzn⟩; exact mem_iUnion.mpr ⟨n, hz, hzn⟩
  exact ((measure_mono hcov_inter).trans (measure_iUnion_le _)).trans
    ((tsum_le_tsum hpiece).trans_eq ENNReal.tsum_mul_left)

/-- Global upper bound $\mu_{\mathrm{H}}^s(A) \le (4^s / c_1)\,\mu(E)$ for $A \subseteq E$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_le_measure (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    {A : Set X} (hAE : A ⊆ E) : μH[s] A ≤ ENNReal.ofReal (4 ^ s / c₁) * μ E := by
  have hK_pos : 0 < 4 ^ s / c₁ := div_pos (Real.rpow_pos_of_pos (by norm_num) s) h.c₁_pos
  by_cases hfin : μ E = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
  rw [Measure.hausdorffMeasure_apply]; refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨ρ, -, hρ_pos_enn, hρ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hδ h.R₀_pos)
  have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp hρ_pos_enn; let r : ℝ≥0 := Real.toNNReal (ρ / 4)
  have hr_coe : (r : ℝ) = ρ / 4 := Real.coe_toNNReal _ (by positivity)
  have hr_pos : 0 < r := NNReal.coe_pos.mp (hr_coe ▸ by positivity)
  have hrR₀ : ENNReal.ofReal (r : ℝ) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt (lt_min_iff.mp hρ_lt).2
  have h4r_δ : ENNReal.ofReal (2 * (2 * (r : ℝ))) ≤ δ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans (lt_min_iff.mp hρ_lt).1.le
  obtain ⟨hmul, hpack_ne⟩ := packingNumber_le_of_inter_closedBall_subset h hAE hr_pos hrR₀
    (fun _ _ ↦ subset_univ _) (by simpa only [inter_univ] using hfin)
  rw [inter_univ] at hmul; let u : Set X := Metric.maximalSeparatedSet (2 * r) A
  have hu_fin : u.Finite := by
    rw [← encard_lt_top_iff, Metric.encard_maximalSeparatedSet hpack_ne]; exact hpack_ne.lt_top
  have : Countable u := hu_fin.countable.to_subtype
  have hcov : A ⊆ ⋃ y ∈ u, Metric.closedBall y (2 * (r : ℝ)) := by
    have hc := Metric.isCover_iff_subset_iUnion_closedBall.mp
      (Metric.isCover_maximalSeparatedSet hpack_ne)
    simpa [u, NNReal.coe_mul, NNReal.coe_ofNat] using hc
  have h_alg : (2 * (2 * (r : ℝ))) ^ s = (4 ^ s / c₁) * (c₁ * (r : ℝ) ^ s) := by
    have hr_real : (0 : ℝ) < r := hr_pos
    rw [(by ring : 2 * (2 * (r : ℝ)) = 4 * (r : ℝ)), Real.mul_rpow (by positivity) hr_real.le]
    have hc₁ := h.c₁_pos.ne'; field_simp [hc₁]
  refine (iInf_hausdorff_cover_le_tsum h.nonneg_dim (fun _ _ ↦ by positivity)
    (fun _ _ ↦ h4r_δ) hcov).trans ?_
  rw [ENNReal.tsum_set_const, Metric.encard_maximalSeparatedSet hpack_ne, h_alg,
    ENNReal.ofReal_mul hK_pos.le, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hmul zero_le

/-- Local Vitali $5r$-covering upper Hausdorff bound: $\mu_{\mathrm{H}}^s(A) \le
(10^s / c_1)\,\mu(E \cap U)$ for every $A \subseteq E$ and open $U \supseteq A$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_le_measure_inter_of_isOpen
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) {A U : Set X} (hAE : A ⊆ E) (hU : IsOpen U)
    (hAU : A ⊆ U) : μH[s] A ≤ ENNReal.ofReal (10 ^ s / c₁) * μ (E ∩ U) := by
  classical
  have hK_pos : 0 < 10 ^ s / c₁ := div_pos (Real.rpow_pos_of_pos (by norm_num) s) h.c₁_pos
  by_cases hfin : μ (E ∩ U) = ⊤
  · rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
  rw [Measure.hausdorffMeasure_apply]; refine iSup₂_le fun δ hδ ↦ ?_
  obtain ⟨ρ, -, hρ_pos_enn, hρ_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_min hδ h.R₀_pos)
  have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp hρ_pos_enn
  let r_max : ℝ := min (ρ / 10) 1; have hrmax_pos : 0 < r_max := lt_min (by positivity) zero_lt_one
  have hex_rad : ∀ x : X, ∃ r : ℝ, (x ∈ A → 0 < r ∧ r ≤ r_max ∧ Metric.closedBall x r ⊆ U) := by
    intro x; by_cases hxA : x ∈ A
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x (hAU hxA)
      exact ⟨min (ε / 2) r_max, fun _ ↦ ⟨lt_min (half_pos hε) hrmax_pos, min_le_right _ _,
        (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))).trans hball⟩⟩
    · exact ⟨0, fun h_abs ↦ False.elim (hxA h_abs)⟩
  choose r_fn hr_fn using hex_rad
  obtain ⟨u, huA, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall A (fun a ↦ a) r_fn r_max
      (fun x hx ↦ (hr_fn x hx).2.1) 5 (by norm_num)
  have hr_pos : ∀ b ∈ u, 0 < r_fn b := fun b hb ↦ (hr_fn b (huA hb)).1
  have hr_R₀ : ∀ b ∈ u, ENNReal.ofReal (r_fn b) < R₀ := fun b hb ↦
    (ENNReal.ofReal_le_ofReal (((hr_fn b (huA hb)).2.1).trans
      ((min_le_left _ _).trans (by linarith)))).trans_lt (lt_min_iff.mp hρ_lt).2
  have htsum_le : ∑' b : u, ENNReal.ofReal (c₁ * (r_fn b) ^ s) ≤ μ (E ∩ U) :=
    tsum_le_measure_inter_of_pairwiseDisjoint hu_disj (fun _ _ ↦ measurableSet_closedBall)
      (fun b hb ↦ (hr_fn b (huA hb)).2.2) fun b ↦
      h.le_measure_inter_closedBall (hAE (huA b.property)) (hr_pos b b.property)
          (hr_R₀ b b.property)
  have : Countable u := by
    have hsupp_cnt :=
      Summable.countable_support_ennreal (htsum_le.trans_lt (lt_top_iff_ne_top.mpr hfin)).ne
    have hsupp_univ : (Function.support fun b : u ↦ ENNReal.ofReal (c₁ * (r_fn b) ^ s)) = univ :=
      eq_univ_iff_forall.mpr fun b ↦
        (ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (Real.rpow_pos_of_pos
            (hr_pos b b.property) s))).ne'
    exact countable_univ_iff.mp (hsupp_univ ▸ hsupp_cnt)
  have hcov : A ⊆ ⋃ b ∈ u, Metric.closedBall b (5 * r_fn b) := fun a ha ↦ by
    obtain ⟨b, hbu, hab⟩ := hu_cov a ha
    exact mem_iUnion₂.mpr ⟨b, hbu, hab (mem_closedBall_self (hr_fn a ha).1.le)⟩
  have h10_δ : ∀ b ∈ u, ENNReal.ofReal (2 * (5 * r_fn b)) ≤ δ := fun b hb ↦
    (ENNReal.ofReal_le_ofReal (by
      linarith [((hr_fn b (huA hb)).2.1).trans (min_le_left (ρ / 10) 1)])).trans
      (lt_min_iff.mp hρ_lt).1.le
  refine (iInf_hausdorff_cover_le_tsum h.nonneg_dim
    (fun b hb ↦ mul_nonneg (by norm_num) (hr_pos b hb).le) h10_δ hcov).trans ?_
  have h_term : ∀ b : u, ENNReal.ofReal ((2 * (5 * r_fn b)) ^ s) =
      ENNReal.ofReal (10 ^ s / c₁) * ENNReal.ofReal (c₁ * (r_fn b) ^ s) := fun b ↦ by
    rw [← ENNReal.ofReal_mul hK_pos.le, (by ring : 2 * (5 * r_fn b) = 10 * r_fn b),
      Real.mul_rpow (by positivity) (hr_pos b b.property).le]
    congr 1; have hc₁ := h.c₁_pos.ne'; field_simp [hc₁]
  simp_rw [h_term]; rw [ENNReal.tsum_mul_left]; exact mul_le_mul_of_nonneg_left htsum_le zero_le

/-- Strict positivity $0 < \mu_{\mathrm{H}}^s(E)$ on any nonempty Ahlfors $s$-regular set $E$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_pos (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hE : E.Nonempty) : 0 < μH[s] E := by
  obtain ⟨x₀, hx₀⟩ := hE; obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀
  have hpos : 0 < ENNReal.ofReal c₂ * μH[s] E :=
    (ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr₀ s))).trans_le
      ((h.le_measure_inter_closedBall hx₀ hr₀ hr₀R).trans
        ((measure_mono inter_subset_left).trans (h.measure_le_hausdorffMeasure Subset.rfl)))
  exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hpos

/-- Finiteness $\mu_{\mathrm{H}}^s(E) < \infty$ whenever $\mu(E) < \infty$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_lt_top (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hfin : μ E ≠ ⊤) : μH[s] E < ⊤ :=
  (h.hausdorffMeasure_le_measure Subset.rfl).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin.lt_top)

/-- If $\mathrm{diam}(E) < R_0$, then $\mu_{\mathrm{H}}^s(E) < \infty$. -/
theorem IsAhlforsRegularUpTo.hausdorffMeasure_lt_top_of_ediam_lt
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hdiam : Metric.ediam E < R₀) : μH[s] E < ⊤ :=
  h.hausdorffMeasure_lt_top (h.measure_lt_top_of_ediam_lt hdiam).ne
end HausdorffEquivalence

/-! ### Dimension Coincidence for Bounded Ahlfors--David Regular Sets -/

section DimensionCoincidence
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} {s c₁ c₂ : ℝ} {R₀ : ℝ≥0∞} {E : Set X}

/-- Nonempty finite-mass Ahlfors $(s, c_1, c_2)$-regular sets satisfy $\dim_{\mathrm{H}}(E) = s$. -/
theorem IsAhlforsRegularUpTo.dimH_eq (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hE : E.Nonempty) (hfin : μ E ≠ ⊤) : dimH E = ENNReal.ofReal s := by
  let s₀ : ℝ≥0 := Real.toNNReal s; have hs₀ : (s₀ : ℝ) = s := Real.coe_toNNReal s h.nonneg_dim
  exact dimH_of_hausdorffMeasure_ne_zero_ne_top (by rw [hs₀]; exact (h.hausdorffMeasure_pos hE).ne')
    (by rw [hs₀]; exact (h.hausdorffMeasure_lt_top hfin).ne)

/-- Nonempty bounded finite-mass Ahlfors $s$-regular sets satisfy $\dim_{\mathrm{P}}(E) = s$. -/
theorem IsAhlforsRegularUpTo.packingDim_eq (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hE : E.Nonempty) (hbdd : Bornology.IsBounded E) (hfin : μ E ≠ ⊤) :
    Metric.packingDim E = ENNReal.ofReal s :=
  le_antisymm (((Metric.packingDim_le_upperBoxDim E).trans hbdd.upperBoxDim_le_assouadDim).trans
    (h.assouadDim_le hbdd hfin)) ((h.dimH_eq hE hfin).symm.trans_le (Metric.dimH_le_packingDim E))

/-- Bounded nonempty finite-mass Ahlfors $s$-regular sets: $\overline{\dim}_{\mathrm{B}}(E) = s$. -/
theorem IsAhlforsRegularUpTo.upperBoxDim_eq (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hE : E.Nonempty) (hbdd : Bornology.IsBounded E) (hfin : μ E ≠ ⊤) :
    Metric.upperBoxDim E = ENNReal.ofReal s :=
  le_antisymm (hbdd.upperBoxDim_le_assouadDim.trans (h.assouadDim_le hbdd hfin))
    ((h.dimH_eq hE hfin).symm.trans_le (Metric.dimH_le_upperBoxDim E))

/-- Nonempty bounded finite-mass Ahlfors $s$-regular sets satisfy $\dim_{\mathrm{A}}(E) = s$. -/
theorem IsAhlforsRegularUpTo.assouadDim_eq (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E)
    (hE : E.Nonempty) (hbdd : Bornology.IsBounded E) (hfin : μ E ≠ ⊤) :
    Metric.assouadDim E = ENNReal.ofReal s :=
  le_antisymm (h.assouadDim_le hbdd hfin)
    ((h.upperBoxDim_eq hE hbdd hfin).symm.trans_le hbdd.upperBoxDim_le_assouadDim)

/-- Four-way dimension coincidence $\dim_{\mathrm{H}}(E) = \dim_{\mathrm{P}}(E) =
\overline{\dim}_{\mathrm{B}}(E) = \dim_{\mathrm{A}}(E) = s$ for nonempty bounded finite-mass
Ahlfors $(s, c_1, c_2)$-regular sets. -/
theorem IsAhlforsRegularUpTo.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : E.Nonempty) (hbdd : Bornology.IsBounded E)
    (hfin : μ E ≠ ⊤) :
    dimH E = ENNReal.ofReal s ∧ Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧ Metric.assouadDim E = ENNReal.ofReal s :=
  ⟨h.dimH_eq hE hfin, h.packingDim_eq hE hbdd hfin, h.upperBoxDim_eq hE hbdd hfin,
    h.assouadDim_eq hE hbdd hfin⟩

/-- Four-way dimension coincidence when $E$ is nonempty and $\mathrm{diam}(E) < R_0$. -/
theorem IsAhlforsRegularUpTo.dimensions_eq_of_ediam_lt
    (h : IsAhlforsRegularUpTo μ s c₁ c₂ R₀ E) (hE : E.Nonempty) (hdiam : Metric.ediam E < R₀) :
    dimH E = ENNReal.ofReal s ∧ Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧ Metric.assouadDim E = ENNReal.ofReal s :=
  h.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq hE
    (Metric.isBounded_iff_ediam_ne_top.mpr (lt_top_of_lt hdiam).ne)
    (h.measure_lt_top_of_ediam_lt hdiam).ne

/-- Four-way dimension coincidence for any nonempty totally bounded Ahlfors--David $s$-regular
set $E$ (requiring no auxiliary finiteness hypothesis on the witness measure). -/
theorem IsAhlforsDavidRegularSet.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq
    (h : IsAhlforsDavidRegularSet s E) (hE : E.Nonempty) (htb : TotallyBounded E) :
    dimH E = ENNReal.ofReal s ∧ Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧ Metric.assouadDim E = ENNReal.ofReal s := by
  rcases h with ⟨μ, c₁, c₂, R₀, hμ⟩
  exact hμ.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq hE htb.isBounded
    (hμ.measure_lt_top_of_totallyBounded htb).ne

/-- On a proper metric space, every nonempty bounded Ahlfors--David $s$-regular set $E$ satisfies
$\dim_{\mathrm{H}}(E) = \dim_{\mathrm{P}}(E) = \overline{\dim}_{\mathrm{B}}(E) =
\dim_{\mathrm{A}}(E) = s$. -/
theorem IsAhlforsDavidRegularSet.dimensions_eq_of_isBounded [ProperSpace X]
    (h : IsAhlforsDavidRegularSet s E) (hE : E.Nonempty) (hbdd : Bornology.IsBounded E) :
    dimH E = ENNReal.ofReal s ∧ Metric.packingDim E = ENNReal.ofReal s ∧
      Metric.upperBoxDim E = ENNReal.ofReal s ∧ Metric.assouadDim E = ENNReal.ofReal s :=
  h.dimH_and_packingDim_and_upperBoxDim_and_assouadDim_eq hE
    ((Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).totallyBounded.subset
      subset_closure)
end DimensionCoincidence

/-! ### Concrete Witnesses: Dirac Masses, Euclidean Spaces, Unit Cubes, and Non-Regularity -/

section DiracAndNonRegularWitnesses
/-- Point mass $\delta_{x_0}$ is Ahlfors $(0, 1, 1)$-regular on $\{x_0\}$ up to $\infty$. -/
theorem isAhlforsRegularUpTo_dirac_singleton {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (x₀ : X) :
    IsAhlforsRegularUpTo (Measure.dirac x₀) 0 1 1 ⊤ ({x₀} : Set X) := by
  refine ⟨le_rfl, zero_lt_one, zero_lt_one, ENNReal.zero_lt_top, fun x hx r hr _ ↦ ?_⟩
  rw [mem_singleton_iff.mp hx]
  have hmem : x₀ ∈ ({x₀} : Set X) ∩ Metric.closedBall x₀ r :=
    ⟨mem_singleton x₀, mem_closedBall_self hr.le⟩
  simp [Measure.dirac_apply_of_mem hmem]

/-- Every singleton $\{x_0\}$ in a Borel pseudometric space is an Ahlfors--David $0$-regular set. -/
theorem isAhlforsDavidRegularSet_zero_singleton {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) : IsAhlforsDavidRegularSet 0 ({x₀} : Set X) :=
  (isAhlforsRegularUpTo_dirac_singleton x₀).isUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet

/-- For $s > 0$, no measure on $X$ is uniformly locally Ahlfors $s$-regular on $\{x_0\}$. -/
theorem not_isUnifLocAhlforsRegularOn_singleton_of_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {μ : Measure X} {s : ℝ} (hs : 0 < s) (x₀ : X) :
    ¬ IsUnifLocAhlforsRegularOn μ s ({x₀} : Set X) := by
  rintro ⟨c₁, c₂, R₀, h⟩; obtain ⟨r₁, hr₁, hr₁R⟩ := h.exists_pos_lt_R₀
  have hsing : ∀ r > (0 : ℝ), ({x₀} : Set X) ∩ Metric.closedBall x₀ r = {x₀} := fun r hr ↦
    inter_eq_left.mpr (singleton_subset_iff.mpr (mem_closedBall_self hr.le))
  have hlow₁ : ENNReal.ofReal (c₁ * r₁ ^ s) ≤ μ {x₀} := by
    simpa only [hsing r₁ hr₁] using h.le_measure_inter_closedBall (mem_singleton x₀) hr₁ hr₁R
  obtain ⟨n, hn⟩ := ((tendsto_order.mp (tendsto_div_rpow_zero c₂ r₁ 0 hs)).2 (c₁ * r₁ ^ s)
    (mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr₁ s))).exists
  have hr₂ : 0 < r₁ / (n + 2 + 0 : ℝ) := by positivity
  have hr₂R : ENNReal.ofReal (r₁ / (n + 2 + 0 : ℝ)) < R₀ :=
    (ENNReal.ofReal_le_ofReal (div_le_self hr₁.le (by linarith))).trans_lt hr₁R
  have hup₂ : μ {x₀} ≤ ENNReal.ofReal (c₂ * (r₁ / (n + 2 + 0 : ℝ)) ^ s) := by
    simpa only [hsing _ hr₂] using h.measure_inter_closedBall_le (mem_singleton x₀) hr₂ hr₂R
  linarith [(ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg h.c₂_pos.le (Real.rpow_nonneg hr₂.le s))).mp (hlow₁.trans hup₂)]

/-- For $s > 0$, a singleton $\{x_0\}$ is never an Ahlfors--David $s$-regular set. -/
theorem not_isAhlforsDavidRegularSet_singleton_of_pos {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {s : ℝ} (hs : 0 < s) (x₀ : X) :
    ¬ IsAhlforsDavidRegularSet s ({x₀} : Set X) := fun ⟨_, hμ⟩ ↦
  not_isUnifLocAhlforsRegularOn_singleton_of_pos hs x₀ hμ

/-- On $\mathbb{R}$, $\delta_0$ is not uniformly locally Ahlfors $1$-regular on $\mathbb{R}$. -/
theorem not_isUnifLocAhlforsRegularOn_dirac_zero_real :
    ¬ IsUnifLocAhlforsRegularOn (Measure.dirac (0 : ℝ)) 1 (Set.univ : Set ℝ) := by
  rintro ⟨c₁, c₂, R₀, h⟩; obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀
  let r : ℝ := min (r₀ / 2) (1 / 2); have hr : 0 < r := lt_min (half_pos hr₀) (by norm_num)
  have hlow := h.le_measure_inter_closedBall (mem_univ (1 : ℝ)) hr
    ((ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (by linarith))).trans_lt hr₀R)
  have hnotmem : (0 : ℝ) ∉ Metric.closedBall (1 : ℝ) r := by
    rw [mem_closedBall, Real.dist_eq, zero_sub, abs_neg, abs_one]
    exact not_le_of_gt ((min_le_right _ _).trans_lt (by norm_num))
  rw [univ_inter, Measure.dirac_apply' 0 measurableSet_closedBall,
    Set.indicator_of_notMem hnotmem] at hlow
  exact absurd hlow (not_le_of_gt
    (ENNReal.ofReal_pos.mpr (mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr 1))))

/-- On $\mathbb{R}$, $\delta_0$ is not Ahlfors $(1, c_1, c_2)$-regular on $\mathbb{R}$ up to any
scale $R_0$. -/
theorem not_isAhlforsRegularUpTo_dirac_zero_real (c₁ c₂ : ℝ) (R₀ : ℝ≥0∞) :
    ¬ IsAhlforsRegularUpTo (Measure.dirac (0 : ℝ)) 1 c₁ c₂ R₀ (Set.univ : Set ℝ) :=
  fun h ↦ not_isUnifLocAhlforsRegularOn_dirac_zero_real h.isUnifLocAhlforsRegularOn

/-- The zero measure is never uniformly locally Ahlfors $s$-regular on any nonempty set $E$. -/
theorem not_isUnifLocAhlforsRegularOn_zero {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (s : ℝ) {E : Set X} (hE : E.Nonempty) : ¬ IsUnifLocAhlforsRegularOn (0 : Measure X) s E := by
  rintro ⟨c₁, c₂, R₀, h⟩; obtain ⟨x₀, hx₀⟩ := hE; obtain ⟨r₀, hr₀, hr₀R⟩ := h.exists_pos_lt_R₀
  have hlow := h.le_measure_inter_closedBall hx₀ hr₀ hr₀R
  exact absurd hlow (not_le_of_gt (by simp [mul_pos h.c₁_pos (Real.rpow_pos_of_pos hr₀ s)]))

/-- The zero measure is never globally Ahlfors $s$-regular. -/
theorem not_isGloballyAhlforsRegularMeasure_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (s : ℝ) :
    ¬ IsGloballyAhlforsRegularMeasure (0 : Measure X) s :=
  fun ⟨_, _, h⟩ ↦ by have hpos := h.R₀_pos; simp at hpos
end DiracAndNonRegularWitnesses

section EuclideanWitnesses
/-- On $\mathbb{R}^d$, Lebesgue `volume` is Ahlfors $(d, \omega_d, \omega_d)$-regular on
$\mathbb{R}^d$ up to scale $\infty$, where $\omega_d = \mathcal{L}^d(\overline{B}(0, 1))$. -/
theorem isAhlforsRegularUpTo_volume_euclideanSpace (d : ℕ) : IsAhlforsRegularUpTo volume (d : ℝ)
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1))
      ⊤ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  let ω_d : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hlt : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    (ProperSpace.isCompact_closedBall 0 1).measure_lt_top
  have hω_pos : 0 < ω_d :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume 0 one_pos).ne' hlt.ne
  refine ⟨Nat.cast_nonneg d, hω_pos, hω_pos, ENNReal.zero_lt_top, fun x _ r hr _ ↦ ?_⟩
  have hvol : volume (Set.univ ∩ Metric.closedBall x r) = ENNReal.ofReal (ω_d * r ^ (d : ℝ)) := by
    rw [univ_inter, Measure.addHaar_closedBall' volume x hr.le, finrank_euclideanSpace_fin,
      ← Real.rpow_natCast r d, mul_comm, ENNReal.ofReal_mul hω_pos.le]
    congr 1; exact (ENNReal.ofReal_toReal hlt.ne).symm
  exact ⟨hvol.ge, hvol.le⟩

/-- Lebesgue `volume` is uniformly locally Ahlfors $d$-regular on $\mathbb{R}^d$. -/
theorem isUnifLocAhlforsRegularOn_volume_euclideanSpace (d : ℕ) :
    IsUnifLocAhlforsRegularOn volume (d : ℝ) (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  (isAhlforsRegularUpTo_volume_euclideanSpace d).isUnifLocAhlforsRegularOn

/-- For $d \ge 1$, Lebesgue `volume` on $\mathbb{R}^d$ is globally Ahlfors $d$-regular. -/
theorem isGloballyAhlforsRegularMeasure_volume_euclideanSpace {d : ℕ} (hd : 0 < d) :
    IsGloballyAhlforsRegularMeasure (volume : Measure (EuclideanSpace ℝ (Fin d))) (d : ℝ) := by
  have : NeZero d := ⟨hd.ne'⟩
  have hediam : Metric.ediam (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = ⊤ :=
    not_ne_iff.mp (mt Metric.isBounded_iff_ediam_ne_top.mpr
      (NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin d))))
  rw [isGloballyAhlforsRegularMeasure_iff, Measure.support_eq_univ, hediam]
  exact ⟨_, _, isAhlforsRegularUpTo_volume_euclideanSpace d⟩

/-- On the Euclidean unit cube $Q_d = [0, 1]^d \subseteq \mathbb{R}^d$, Lebesgue `volume` is
Ahlfors $(d, (\max(d, 1))^{-d/2}, \omega_d)$-regular up to scale $R_0 = 1$. -/
theorem isAhlforsRegularUpTo_volume_euclideanUnitCube (d : ℕ) :
    IsAhlforsRegularUpTo volume (d : ℝ) ((Real.sqrt (max (d : ℝ) 1))⁻¹ ^ d)
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) 1
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
  let c₁ : ℝ := (Real.sqrt (max (d : ℝ) 1))⁻¹ ^ d
  have huniv := isAhlforsRegularUpTo_volume_euclideanSpace d
  refine ⟨Nat.cast_nonneg d, by positivity, huniv.c₂_pos, zero_lt_one, fun x hx r hr hr1 ↦ ?_⟩
  have hr_lt1 : r < 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp (ENNReal.ofReal_one ▸ hr1)
  refine ⟨?_, (measure_mono (inter_subset_inter_left _ (subset_univ _))).trans
    (huniv.measure_inter_closedBall_le (mem_univ x) hr ENNReal.ofReal_lt_top)⟩
  let M : ℝ := Real.sqrt (max (d : ℝ) 1)
  have hM_ge1 : 1 ≤ M := Real.one_le_sqrt.mpr (le_max_right _ _)
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge1
  have hM_sq : M ^ 2 = max (d : ℝ) 1 := Real.sq_sqrt (by positivity)
  let δ : ℝ := r / M; have hδ_pos : 0 < δ := div_pos hr hM_pos
  have hδ_le1 : δ ≤ 1 := (div_le_self hr.le hM_ge1).trans hr_lt1.le
  let a : Fin d → ℝ := fun i ↦ min (x i) (1 - δ)
  let box_pi : Set (Fin d → ℝ) := Set.univ.pi fun i ↦ Set.Icc (a i) (a i + δ)
  let box_L2 : Set (EuclideanSpace ℝ (Fin d)) := (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' box_pi
  have hbox_sub : box_L2 ⊆ {y : EuclideanSpace ℝ (Fin d) | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} ∩
      Metric.closedBall x r := fun y hy ↦ by
    have hy_i : ∀ i : Fin d, y i ∈ Set.Icc (a i) (a i + δ) := fun i ↦ hy i (mem_univ i)
    refine ⟨fun i ↦ ⟨le_trans (le_min (hx i).1 (sub_nonneg.mpr hδ_le1)) (hy_i i).1,
      (hy_i i).2.trans (by linarith [min_le_right (x i) (1 - δ)])⟩, ?_⟩
    rw [mem_closedBall, EuclideanSpace.dist_eq]
    have hcoord : ∀ i : Fin d, dist (y i) (x i) ^ 2 ≤ δ ^ 2 := fun i ↦ by
      obtain ⟨h_lo, h_hi⟩ := hy_i i; have h_min1 : a i ≤ x i := min_le_left _ _
      have h_min2 : x i - δ ≤ a i := le_min (by linarith) (by linarith [(hx i).2])
      rw [Real.dist_eq, sq_abs]; exact sq_le_sq' (by linarith) (by linarith)
    have hsum_le : ∑ i : Fin d, dist (y i) (x i) ^ 2 ≤ r ^ 2 :=
      (Finset.sum_le_sum fun i _ ↦ hcoord i).trans
        ((by simp [δ] : ∑ _i : Fin d, δ ^ 2 = (d : ℝ) * (r / M) ^ 2).le.trans
          ((mul_le_mul_of_nonneg_right ((le_max_left (d : ℝ) 1).trans_eq hM_sq.symm)
            (sq_nonneg _)).trans_eq (by field_simp [hM_pos.ne'])))
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq hr.le)
  have hmeas_box : MeasurableSet box_pi := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hvol_box : volume box_L2 = ENNReal.ofReal (c₁ * r ^ (d : ℝ)) := by
    rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage hmeas_box.nullMeasurableSet,
      volume_pi_pi]
    simp_rw [(fun i ↦ by rw [Real.volume_Icc, add_sub_cancel_left] :
        ∀ i : Fin d, volume (Set.Icc (a i) (a i + δ)) = ENNReal.ofReal δ),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow hδ_pos.le]
    congr 1; rw [Real.rpow_natCast]; dsimp [c₁, δ, M]; rw [div_eq_mul_inv, mul_pow, mul_comm]
  exact hvol_box.symm.trans_le (measure_mono hbox_sub)

/-- The Euclidean unit cube $[0, 1]^d \subseteq \mathbb{R}^d$ is Ahlfors--David $d$-regular. -/
theorem isAhlforsDavidRegularSet_euclideanUnitCube (d : ℕ) :
    IsAhlforsDavidRegularSet (d : ℝ) {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Icc (0 : ℝ) 1} :=
  (isAhlforsRegularUpTo_volume_euclideanUnitCube
    d).isUnifLocAhlforsRegularOn.isAhlforsDavidRegularSet

private lemma dimensions_euclideanUnitCube_aux (d : ℕ) :
    dimH {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d ∧
      Metric.packingDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d ∧
      Metric.upperBoxDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d ∧
      Metric.assouadDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d := by
  let Q_d : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have hne : Q_d.Nonempty := ⟨0, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  have hsub_ball : Q_d ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt d) := by
    intro x hx; rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by simp : ∑ _i : Fin d, (1 : ℝ) = d))
    obtain ⟨hx0, hx1⟩ := hx i; rw [Real.norm_of_nonneg hx0]; nlinarith
  have hbdd : Bornology.IsBounded Q_d := Metric.isBounded_closedBall.subset hsub_ball
  simpa only [ENNReal.ofReal_natCast] using
    (isAhlforsDavidRegularSet_euclideanUnitCube d).dimensions_eq_of_isBounded hne hbdd

/-- Exact Hausdorff dimension $\dim_{\mathrm{H}}([0, 1]^d) = d$ of the Euclidean unit cube. -/
theorem dimH_euclideanUnitCube (d : ℕ) :
    dimH {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d :=
  (dimensions_euclideanUnitCube_aux d).1

/-- Exact packing dimension $\dim_{\mathrm{P}}([0, 1]^d) = d$ of the Euclidean unit cube. -/
theorem packingDim_euclideanUnitCube (d : ℕ) :
    Metric.packingDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d :=
  (dimensions_euclideanUnitCube_aux d).2.1

/-- Exact upper box dimension $\overline{\dim}_{\mathrm{B}}([0, 1]^d) = d$ of the unit cube. -/
theorem upperBoxDim_euclideanUnitCube (d : ℕ) :
    Metric.upperBoxDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d :=
  (dimensions_euclideanUnitCube_aux d).2.2.1

/-- Exact Assouad dimension $\dim_{\mathrm{A}}([0, 1]^d) = d$ of the Euclidean unit cube. -/
theorem assouadDim_euclideanUnitCube (d : ℕ) :
    Metric.assouadDim {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} = d :=
  (dimensions_euclideanUnitCube_aux d).2.2.2
end EuclideanWitnesses
end MeasureTheory

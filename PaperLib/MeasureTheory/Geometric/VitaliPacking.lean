module

public import PaperLib.MeasureTheory.Geometric.AhlforsRegular

import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Open-Ball Ahlfors Regularity, Disjoint Ball Packing, and Vitali Preimage Bounds

Open-ball uniform local Ahlfors regularity (`MeasureTheory.IsOpenBallAhlforsRegularWith`), its
two-way equivalence with closed-ball Ahlfors--David regularity (`MeasureTheory.IsAhlforsRegularUpTo`
and `MeasureTheory.IsUnifLocAhlforsRegularOn`), open-ball scaling and cross-space subset
comparability, finite disjoint ball packing bounds, separability-free countability of disjoint
positive-radius ball families, countable Vitali $5r$-subfamily extraction, quantitative Vitali
preimage packing and multiplicity bounds, and Lebesgue/zero-measure witnesses.

## Main declarations

- `MeasureTheory.IsOpenBallAhlforsRegularWith`,
  `MeasureTheory.isOpenBallAhlforsRegularWith_def`,
  `MeasureTheory.isOpenBallAhlforsRegularWith_iff`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.mono`
- `MeasureTheory.IsAhlforsRegularUpTo.isOpenBallAhlforsRegularWith`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.isAhlforsRegularUpTo`,
  `MeasureTheory.isUnifLocAhlforsRegularOn_univ_iff_exists_isOpenBallAhlforsRegularWith`
- `MeasureTheory.IsOpenBallAhlforsRegularWith.measure_ball_mul_le`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.measure_ball_mul_le_of_one_le`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.measureReal_ball_mul_le`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.le_measure_of_ball_subset`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.measure_le_of_subset_ball`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.le_measure_of_ball_inv_mul_subset`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.mul_measure_ball_le_of_ball_inv_mul_subset`
- `MeasureTheory.IsOpenBallAhlforsRegularWith.card_mul_le_measure_of_pairwiseDisjoint`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.card_mul_le_measureReal_of_pairwiseDisjoint`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.card_le_mul_measureReal_div_of_pairwiseDisjoint`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.card_le_of_pairwiseDisjoint_subsets_containing_ball`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.card_mul_le_of_pairwiseDisjoint_subsets_ball`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.card_le_of_pairwiseDisjoint_subsets_ball`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.countable_of_pairwiseDisjoint_ball_of_measure_lt_top`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.countable_of_pairwiseDisjoint_ball_of_isOpen`
- `MeasureTheory.IsOpenBallAhlforsRegularWith.exists_countable_vitali_subfamily_of_three_lt`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.exists_countable_vitali_subfamily`
- `MeasureTheory.IsOpenBallAhlforsRegularWith.measure_ball_le_of_vitali_preimage_packing`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.mul_le_of_vitali_preimage_packing`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.multiplicity_le_of_vitali_preimage_packing`,
  `MeasureTheory.IsOpenBallAhlforsRegularWith.multiplicity_le_of_preimage_ball_subsets`
- `MeasureTheory.isOpenBallAhlforsRegularWith_real_volume`,
  `MeasureTheory.not_isOpenBallAhlforsRegularWith_zero`,
  `MeasureTheory.not_isOpenBallAhlforsRegularWith_dirac_zero_real`
-/

@[expose] public section

open Function Metric Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Open-Ball Uniform Local Ahlfors Regularity and Basic API -/

section OpenBallAhlfors

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure $\mu$ on a pseudometric space $X$ is *open-ball Ahlfors $(q, C)$-regular up to scale
$r_0$* if $q \ge 0$, $C \ge 1$, $r_0 > 0$, and
$C^{-1} r^q \le \mu(B(x, r)) \le C r^q$ for all $x \in X$ and $0 < r < r_0$. -/
def IsOpenBallAhlforsRegularWith (μ : Measure X) (q C r₀ : ℝ) : Prop :=
  0 ≤ q ∧ 1 ≤ C ∧ 0 < r₀ ∧
    ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal (C⁻¹ * r ^ q) ≤ μ (Metric.ball x r) ∧
        μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ q)

/-- Definitional unfolding of `MeasureTheory.IsOpenBallAhlforsRegularWith`. -/
theorem isOpenBallAhlforsRegularWith_def (μ : Measure X) (q C r₀ : ℝ) :
    IsOpenBallAhlforsRegularWith μ q C r₀ =
      (0 ≤ q ∧ 1 ≤ C ∧ 0 < r₀ ∧
        ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
          ENNReal.ofReal (C⁻¹ * r ^ q) ≤ μ (Metric.ball x r) ∧
            μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ q)) := rfl

/-- Characterization of `MeasureTheory.IsOpenBallAhlforsRegularWith` by its defining conditions. -/
@[simp, grind =]
theorem isOpenBallAhlforsRegularWith_iff {μ : Measure X} {q C r₀ : ℝ} :
    IsOpenBallAhlforsRegularWith μ q C r₀ ↔
      0 ≤ q ∧ 1 ≤ C ∧ 0 < r₀ ∧
        ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
          ENNReal.ofReal (C⁻¹ * r ^ q) ≤ μ (Metric.ball x r) ∧
            μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ q) := Iff.rfl

variable {μ : Measure X} {q C r₀ : ℝ}

/-- Nonnegativity $q \ge 0$ of the regularity exponent. -/
theorem IsOpenBallAhlforsRegularWith.nonneg_dim
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : 0 ≤ q := h.1

/-- Lower bound $1 \le C$ on the regularity constant. -/
theorem IsOpenBallAhlforsRegularWith.one_le_C
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : 1 ≤ C := h.2.1

/-- Strict positivity $0 < C$ of the regularity constant. -/
theorem IsOpenBallAhlforsRegularWith.C_pos
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : 0 < C := zero_lt_one.trans_le h.one_le_C

/-- Strict positivity $0 < C^{-1}$ of the inverse regularity constant. -/
theorem IsOpenBallAhlforsRegularWith.C_inv_pos
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : 0 < C⁻¹ := inv_pos.mpr h.C_pos

/-- Strict positivity $0 < r_0$ of the scale horizon. -/
theorem IsOpenBallAhlforsRegularWith.r₀_pos
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : 0 < r₀ := h.2.2.1

/-- Lower open-ball mass bound $C^{-1} r^q \le \mu(B(x, r))$ for $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.le_measure_ball (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) :
    ENNReal.ofReal (C⁻¹ * r ^ q) ≤ μ (Metric.ball x r) := (h.2.2.2 x r hr hr₀).1

/-- Upper open-ball mass bound $\mu(B(x, r)) \le C r^q$ for $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_le (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) :
    μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ q) := (h.2.2.2 x r hr hr₀).2

/-- Strict positivity $0 < \mu(B(x, r))$ for $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_pos (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) : 0 < μ (Metric.ball x r) :=
  (ENNReal.ofReal_pos.mpr (mul_pos h.C_inv_pos (Real.rpow_pos_of_pos hr q))).trans_le
    (h.le_measure_ball x hr hr₀)

/-- Finiteness $\mu(B(x, r)) < \infty$ for $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_lt_top (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) : μ (Metric.ball x r) < ⊤ :=
  (h.measure_ball_le x hr hr₀).trans_lt ENNReal.ofReal_lt_top

/-- Non-infinity $\mu(B(x, r)) \ne \infty$ for $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_ne_top (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) : μ (Metric.ball x r) ≠ ⊤ :=
  (h.measure_ball_lt_top x hr hr₀).ne

/-- Real-valued lower open-ball mass bound $C^{-1} r^q \le \mu_{\mathbb{R}}(B(x, r))$. -/
theorem IsOpenBallAhlforsRegularWith.le_measureReal_ball (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) : C⁻¹ * r ^ q ≤ μ.real (Metric.ball x r) := by
  have hnn : 0 ≤ C⁻¹ * r ^ q := mul_nonneg h.C_inv_pos.le (Real.rpow_nonneg hr.le q)
  rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono (h.measure_ball_ne_top x hr hr₀) (h.le_measure_ball x hr hr₀)

/-- Real-valued upper open-ball mass bound $\mu_{\mathbb{R}}(B(x, r)) \le C r^q$. -/
theorem IsOpenBallAhlforsRegularWith.measureReal_ball_le (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) : μ.real (Metric.ball x r) ≤ C * r ^ q := by
  have hnn : 0 ≤ C * r ^ q := mul_nonneg h.C_pos.le (Real.rpow_nonneg hr.le q)
  rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (h.measure_ball_le x hr hr₀)

/-- Strict positivity $0 < \mu_{\mathbb{R}}(B(x, r))$ for $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.measureReal_ball_pos
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) (x : X) {r : ℝ} (hr : 0 < r) (hr₀ : r < r₀) :
    0 < μ.real (Metric.ball x r) :=
  (mul_pos h.C_inv_pos (Real.rpow_pos_of_pos hr q)).trans_le (h.le_measureReal_ball x hr hr₀)

/-- Enlarging the constant $C \le C'$ and shrinking the scale horizon $0 < r_0' \le r_0$ preserve
`IsOpenBallAhlforsRegularWith`. -/
theorem IsOpenBallAhlforsRegularWith.mono (h : IsOpenBallAhlforsRegularWith μ q C r₀)
    {C' r₀' : ℝ} (hC : C ≤ C') (hr₀'_pos : 0 < r₀') (hr₀' : r₀' ≤ r₀) :
    IsOpenBallAhlforsRegularWith μ q C' r₀' := by
  refine ⟨h.nonneg_dim, h.one_le_C.trans hC, hr₀'_pos, fun x r hr hr₀_lt ↦ ?_⟩
  have hpow : 0 ≤ r ^ q := Real.rpow_nonneg hr.le q
  have hr₀_orig : r < r₀ := hr₀_lt.trans_le hr₀'
  refine ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (inv_anti₀ h.C_pos hC) hpow)).trans (h.le_measure_ball x hr hr₀_orig), ?_⟩
  exact (h.measure_ball_le x hr hr₀_orig).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC hpow))

/-! ### Two-Way Equivalence with Closed-Ball Ahlfors--David Regularity -/

/-- Closed-ball Ahlfors regularity on `Set.univ` up to scale $R_0$ implies open-ball Ahlfors
regularity up to any positive real scale $r_0$ with $r_0 \le R_0$. -/
theorem IsAhlforsRegularUpTo.isOpenBallAhlforsRegularWith {c₁ c₂ : ℝ} {R₀ : ℝ≥0∞}
    (h : IsAhlforsRegularUpTo μ q c₁ c₂ R₀ (Set.univ : Set X))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀ : ENNReal.ofReal r₀ ≤ R₀) :
    IsOpenBallAhlforsRegularWith μ q (max 1 (max (2 ^ q / c₁) c₂)) r₀ := by
  set C : ℝ := max 1 (max (2 ^ q / c₁) c₂)
  have h2q_pos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos zero_lt_two q
  have hC_ge_inv : 2 ^ q / c₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_c₂ : c₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨h.nonneg_dim, le_max_left _ _, hr₀_pos, fun x r hr hr_lt ↦ ?_⟩
  have hrR₀ : ENNReal.ofReal r < R₀ :=
    ((ENNReal.ofReal_lt_ofReal_iff hr₀_pos).mpr hr_lt).trans_le hr₀
  have hhalfR₀ : ENNReal.ofReal (r / 2) < R₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt hrR₀
  have hlow := h.le_measure_inter_closedBall (mem_univ x) (half_pos hr) hhalfR₀
  have hup := h.measure_inter_closedBall_le (mem_univ x) hr hrR₀
  rw [univ_inter] at hlow hup
  have hC_inv_le : C⁻¹ ≤ c₁ / 2 ^ q := by
    have h1 := inv_anti₀ (div_pos h2q_pos h.c₁_pos) hC_ge_inv
    rwa [inv_div] at h1
  have hlow_alg : C⁻¹ * r ^ q ≤ c₁ * (r / 2) ^ q := by
    rw [Real.div_rpow hr.le zero_le_two]
    have h1 := mul_le_mul_of_nonneg_right hC_inv_le (Real.rpow_nonneg hr.le q)
    exact h1.trans_eq (by ring)
  refine ⟨(ENNReal.ofReal_le_ofReal hlow_alg).trans
    (hlow.trans (measure_mono (Metric.closedBall_subset_ball (half_lt_self hr)))), ?_⟩
  exact ((measure_mono Metric.ball_subset_closedBall).trans hup).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC_ge_c₂ (Real.rpow_nonneg hr.le q)))

/-- Open-ball Ahlfors $(q, C)$-regularity up to scale $r_0$ implies closed-ball Ahlfors
$(q, C^{-1}, C \cdot 2^q)$-regularity on `Set.univ` up to scale $r_0 / 2$. -/
theorem IsOpenBallAhlforsRegularWith.isAhlforsRegularUpTo
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) :
    IsAhlforsRegularUpTo μ q C⁻¹ (C * 2 ^ q) (ENNReal.ofReal (r₀ / 2)) (Set.univ : Set X) := by
  have h2q_pos : 0 < (2 : ℝ) ^ q := Real.rpow_pos_of_pos zero_lt_two q
  rw [isAhlforsRegularUpTo_iff]
  refine ⟨h.nonneg_dim, h.C_inv_pos, mul_pos h.C_pos h2q_pos,
    ENNReal.ofReal_pos.mpr (half_pos h.r₀_pos), fun x _ r hr hr_lt ↦ ?_⟩
  have hr_half : r < r₀ / 2 := (ENNReal.ofReal_lt_ofReal_iff (half_pos h.r₀_pos)).mp hr_lt
  rw [univ_inter]
  refine ⟨(h.le_measure_ball x hr (by linarith)).trans (measure_mono Metric.ball_subset_closedBall),
    ?_⟩
  have hsub : Metric.closedBall x r ⊆ Metric.ball x (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hup := (measure_mono hsub).trans (h.measure_ball_le x (by linarith) (by linarith))
  refine hup.trans_eq (congrArg ENNReal.ofReal ?_)
  rw [Real.mul_rpow zero_le_two hr.le]; ring

/-- Open-ball Ahlfors regularity implies `IsUnifLocAhlforsRegularOn` on `Set.univ`. -/
theorem IsOpenBallAhlforsRegularWith.isUnifLocAhlforsRegularOn
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) :
    IsUnifLocAhlforsRegularOn μ q (Set.univ : Set X) :=
  h.isAhlforsRegularUpTo.isUnifLocAhlforsRegularOn

/-- Open-ball Ahlfors regularity implies uniform local measure doubling. -/
theorem IsOpenBallAhlforsRegularWith.isUnifLocDoublingMeasure
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) : IsUnifLocDoublingMeasure μ :=
  h.isAhlforsRegularUpTo.isUnifLocDoublingMeasure

/-- Full two-way equivalence between uniform local closed-ball Ahlfors $q$-regularity on $X$ and
open-ball Ahlfors $q$-regularity on $X$. -/
theorem isUnifLocAhlforsRegularOn_univ_iff_exists_isOpenBallAhlforsRegularWith :
    IsUnifLocAhlforsRegularOn μ q (Set.univ : Set X) ↔
      ∃ C r₀, IsOpenBallAhlforsRegularWith μ q C r₀ := by
  constructor
  · intro h
    obtain ⟨c₁, c₂, R₀, hreg⟩ := isUnifLocAhlforsRegularOn_iff.mp h
    obtain ⟨r₀, -, hr₀_pos, hr₀_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp hreg.R₀_pos
    exact ⟨_, r₀, hreg.isOpenBallAhlforsRegularWith (ENNReal.ofReal_pos.mp hr₀_pos) hr₀_lt.le⟩
  · rintro ⟨C, r₀, h⟩
    exact h.isUnifLocAhlforsRegularOn

/-! ### Open-Ball Scaling, Doubling, and Cross-Space Subset Comparability -/

/-- Open-ball scaling comparison: for $0 < a$, $0 < r < r_0$, and $a r < r_0$,
$\mu(B(x, a r)) \le (C^2 a^q) \mu(B(x, r))$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_mul_le
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) (x : X) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr₀ : r < r₀) (har₀ : a * r < r₀) :
    μ (Metric.ball x (a * r)) ≤ ENNReal.ofReal (C ^ 2 * a ^ q) * μ (Metric.ball x r) := by
  have hup := h.measure_ball_le x (mul_pos ha hr) har₀
  have hlow := h.le_measure_ball x hr hr₀
  have hC_ne : C ≠ 0 := h.C_pos.ne'
  have hnn : 0 ≤ C ^ 2 * a ^ q := mul_nonneg (sq_nonneg C) (Real.rpow_nonneg ha.le q)
  have halg : C * (a * r) ^ q = (C ^ 2 * a ^ q) * (C⁻¹ * r ^ q) := by
    rw [Real.mul_rpow ha.le hr.le]; field_simp [hC_ne]
  exact hup.trans ((by rw [halg, ENNReal.ofReal_mul hnn] : _ = _).trans_le
    (mul_le_mul_of_nonneg_left hlow zero_le))

/-- Open-ball dilation comparison for $a \ge 1$: for $0 < r$ and $a r < r_0$,
$\mu(B(x, a r)) \le (C^2 a^q) \mu(B(x, r))$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_mul_le_of_one_le
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) (x : X) {a r : ℝ}
    (ha : 1 ≤ a) (hr : 0 < r) (har₀ : a * r < r₀) :
    μ (Metric.ball x (a * r)) ≤ ENNReal.ofReal (C ^ 2 * a ^ q) * μ (Metric.ball x r) :=
  h.measure_ball_mul_le x (zero_lt_one.trans_le ha) hr (by nlinarith) har₀

/-- Real-valued open-ball scaling comparison: for $0 < a$, $0 < r < r_0$, and $a r < r_0$,
$\mu_{\mathbb{R}}(B(x, a r)) \le (C^2 a^q) \mu_{\mathbb{R}}(B(x, r))$. -/
theorem IsOpenBallAhlforsRegularWith.measureReal_ball_mul_le
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) (x : X) {a r : ℝ}
    (ha : 0 < a) (hr : 0 < r) (hr₀ : r < r₀) (har₀ : a * r < r₀) :
    μ.real (Metric.ball x (a * r)) ≤ C ^ 2 * a ^ q * μ.real (Metric.ball x r) := by
  have hup := h.measureReal_ball_le x (mul_pos ha hr) har₀
  have hlow := h.le_measureReal_ball x hr hr₀
  have hC_ne : C ≠ 0 := h.C_pos.ne'
  have hnn : 0 ≤ C ^ 2 * a ^ q := mul_nonneg (sq_nonneg C) (Real.rpow_nonneg ha.le q)
  have halg : C * (a * r) ^ q = (C ^ 2 * a ^ q) * (C⁻¹ * r ^ q) := by
    rw [Real.mul_rpow ha.le hr.le]; field_simp [hC_ne]
  exact hup.trans (halg.le.trans (mul_le_mul_of_nonneg_left hlow hnn))

/-- Lower mass bound for any set containing an open ball $B(x, r)$ with $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.le_measure_of_ball_subset
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) {x : X} {r : ℝ} {s : Set X}
    (hr : 0 < r) (hr₀ : r < r₀) (hsub : Metric.ball x r ⊆ s) :
    ENNReal.ofReal (C⁻¹ * r ^ q) ≤ μ s :=
  (h.le_measure_ball x hr hr₀).trans (measure_mono hsub)

/-- Upper mass bound for any subset of an open ball $B(x, r)$ with $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.measure_le_of_subset_ball
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) {x : X} {r : ℝ} {s : Set X}
    (hr : 0 < r) (hr₀ : r < r₀) (hsub : s ⊆ Metric.ball x r) :
    μ s ≤ ENNReal.ofReal (C * r ^ q) :=
  (measure_mono hsub).trans (h.measure_ball_le x hr hr₀)

/-- Lower mass bound for any set containing a scaled open ball $B(x, L^{-1} r)$ with $L \ge 1$
and $0 < r < r_0$. -/
theorem IsOpenBallAhlforsRegularWith.le_measure_of_ball_inv_mul_subset
    (h : IsOpenBallAhlforsRegularWith μ q C r₀) {x : X} {L r : ℝ} {s : Set X}
    (hL : 1 ≤ L) (hr : 0 < r) (hr₀ : r < r₀) (hsub : Metric.ball x (L⁻¹ * r) ⊆ s) :
    ENNReal.ofReal (C⁻¹ * L⁻¹ ^ q * r ^ q) ≤ μ s := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hL_inv_pos : 0 < L⁻¹ := inv_pos.mpr hL_pos
  have hL_inv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hLr_lt : L⁻¹ * r < r₀ := (mul_le_of_le_one_left hr.le hL_inv_le).trans_lt hr₀
  have hlow := h.le_measure_of_ball_subset (mul_pos hL_inv_pos hr) hLr_lt hsub
  refine (le_of_eq (congrArg ENNReal.ofReal ?_)).trans hlow
  rw [Real.mul_rpow hL_inv_pos.le hr.le, mul_assoc]

/-- Cross-space comparison between two open-ball Ahlfors $(q, C)$-regular spaces with shared
parameters $(q, C, r_0)$: if $B(x, L^{-1} r) \subseteq s$ with $L \ge 1$ and $0 < r < r_0$, then
$(C^2 L^q)^{-1} \mu'(B(y, r)) \le \mu(s)$. -/
theorem IsOpenBallAhlforsRegularWith.mul_measure_ball_le_of_ball_inv_mul_subset
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] {μ' : Measure Y}
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hμ' : IsOpenBallAhlforsRegularWith μ' q C r₀)
    {x : X} {y : Y} {L r : ℝ} {s : Set X}
    (hL : 1 ≤ L) (hr : 0 < r) (hr₀ : r < r₀) (hsub : Metric.ball x (L⁻¹ * r) ⊆ s) :
    ENNReal.ofReal (C ^ 2 * L ^ q)⁻¹ * μ' (Metric.ball y r) ≤ μ s := by
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have hK_nn : 0 ≤ (C ^ 2 * L ^ q)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (sq_nonneg C) (Real.rpow_nonneg hL_pos.le q))
  have hC_ne : C ≠ 0 := hμ.C_pos.ne'
  have hLq_ne : L ^ q ≠ 0 := (Real.rpow_pos_of_pos hL_pos q).ne'
  have halg : (C ^ 2 * L ^ q)⁻¹ * (C * r ^ q) = C⁻¹ * L⁻¹ ^ q * r ^ q := by
    rw [Real.inv_rpow hL_pos.le]; field_simp [hC_ne, hLq_ne]
  calc
    ENNReal.ofReal (C ^ 2 * L ^ q)⁻¹ * μ' (Metric.ball y r)
      ≤ ENNReal.ofReal (C ^ 2 * L ^ q)⁻¹ * ENNReal.ofReal (C * r ^ q) :=
        mul_le_mul_of_nonneg_left (hμ'.measure_ball_le y hr hr₀) zero_le
    _ = ENNReal.ofReal (C⁻¹ * L⁻¹ ^ q * r ^ q) := by
        rw [← ENNReal.ofReal_mul hK_nn, halg]
    _ ≤ μ s := hμ.le_measure_of_ball_inv_mul_subset hL hr hr₀ hsub

end OpenBallAhlfors

/-! ### Disjoint Ball Packing and Countability without Separability -/

section DisjointBallPacking

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {q C r₀ : ℝ}

/-- Finite disjoint ball packing lower mass bound in $[0, \infty]$: for pairwise disjoint open
balls $B(x_i, r) \subseteq E$ ($i \in s$) with $0 < r < r_0$,
$|s| \cdot C^{-1} r^q \le \mu(E)$. -/
theorem IsOpenBallAhlforsRegularWith.card_mul_le_measure_of_pairwiseDisjoint
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {s : Finset ι}
    {x : ι → X} {r : ℝ} {E : Set X} (hr : 0 < r) (hr₀ : r < r₀)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (x i) r))
    (hsub : ∀ i ∈ s, Metric.ball (x i) r ⊆ E) :
    (s.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ q) ≤ μ E := by
  calc
    (s.card : ℝ≥0∞) * ENNReal.ofReal (C⁻¹ * r ^ q)
      = ∑ _i ∈ s, ENNReal.ofReal (C⁻¹ * r ^ q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ s, μ (Metric.ball (x i) r) :=
        Finset.sum_le_sum fun i _ ↦ hμ.le_measure_ball (x i) hr hr₀
    _ = μ (⋃ i ∈ s, Metric.ball (x i) r) :=
        (measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ μ E := measure_mono (iUnion₂_subset hsub)

/-- Real-valued finite disjoint ball packing lower bound: when $\mu(E) \ne \infty$,
$|s| \cdot C^{-1} r^q \le \mu_{\mathbb{R}}(E)$. -/
theorem IsOpenBallAhlforsRegularWith.card_mul_le_measureReal_of_pairwiseDisjoint
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {s : Finset ι}
    {x : ι → X} {r : ℝ} {E : Set X} (hr : 0 < r) (hr₀ : r < r₀) (hE : μ E ≠ ⊤)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (x i) r))
    (hsub : ∀ i ∈ s, Metric.ball (x i) r ⊆ E) :
    (s.card : ℝ) * (C⁻¹ * r ^ q) ≤ μ.real E := by
  have hle := hμ.card_mul_le_measure_of_pairwiseDisjoint hr hr₀ hdisj hsub
  have hnn : 0 ≤ C⁻¹ * r ^ q := mul_nonneg hμ.C_inv_pos.le (Real.rpow_nonneg hr.le q)
  have htoReal := ENNReal.toReal_mono hE hle
  simpa [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn] using htoReal

/-- Real-valued cardinality bound for finite pairwise disjoint open balls inside a finite-measure
set $E$: $|s| \le C \cdot \mu_{\mathbb{R}}(E) / r^q$. -/
theorem IsOpenBallAhlforsRegularWith.card_le_mul_measureReal_div_of_pairwiseDisjoint
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {s : Finset ι}
    {x : ι → X} {r : ℝ} {E : Set X} (hr : 0 < r) (hr₀ : r < r₀) (hE : μ E ≠ ⊤)
    (hdisj : (s : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (x i) r))
    (hsub : ∀ i ∈ s, Metric.ball (x i) r ⊆ E) :
    (s.card : ℝ) ≤ C * μ.real E / r ^ q := by
  have hmul := hμ.card_mul_le_measureReal_of_pairwiseDisjoint hr hr₀ hE hdisj hsub
  have hpos : 0 < C⁻¹ * r ^ q := mul_pos hμ.C_inv_pos (Real.rpow_pos_of_pos hr q)
  have hC_ne : C ≠ 0 := hμ.C_pos.ne'
  have hrq_ne : r ^ q ≠ 0 := (Real.rpow_pos_of_pos hr q).ne'
  refine ((le_div_iff₀ hpos).mpr hmul).trans_eq ?_
  field_simp [hC_ne, hrq_ne]

/-- Cardinality bound for pairwise disjoint subsets $V_i \subseteq E$ ($i \in s$) each containing
an open ball $B(p_i, r)$ with $0 < r < r_0$ and $\mu(E) \ne \infty$:
$|s| \le C \cdot \mu_{\mathbb{R}}(E) / r^q$. -/
theorem IsOpenBallAhlforsRegularWith.card_le_of_pairwiseDisjoint_subsets_containing_ball
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {s : Finset ι}
    {V : ι → Set X} {p : ι → X} {r : ℝ} {E : Set X} (hr : 0 < r) (hr₀ : r < r₀) (hE : μ E ≠ ⊤)
    (hdisj : (s : Set ι).PairwiseDisjoint V) (hsub : ∀ i ∈ s, V i ⊆ E)
    (hball : ∀ i ∈ s, Metric.ball (p i) r ⊆ V i) :
    (s.card : ℝ) ≤ C * μ.real E / r ^ q :=
  hμ.card_le_mul_measureReal_div_of_pairwiseDisjoint hr hr₀ hE
    (fun i hi j hj hij ↦ (hdisj hi hj hij).mono (hball i hi) (hball j hj))
    (fun i hi ↦ (hball i hi).trans (hsub i hi))

/-- Product-form packing bound for pairwise disjoint subsets $V_i \subseteq B(x_0, R)$ containing
balls $B(p_i, r)$ with $0 < r, R < r_0$: $|s| \cdot C^{-1} r^q \le C R^q$. -/
theorem IsOpenBallAhlforsRegularWith.card_mul_le_of_pairwiseDisjoint_subsets_ball
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {s : Finset ι}
    {V : ι → Set X} {p : ι → X} {x₀ : X} {r R : ℝ}
    (hr : 0 < r) (hr₀ : r < r₀) (hR : 0 < R) (hR₀ : R < r₀)
    (hdisj : (s : Set ι).PairwiseDisjoint V)
    (hsub : ∀ i ∈ s, V i ⊆ Metric.ball x₀ R)
    (hball : ∀ i ∈ s, Metric.ball (p i) r ⊆ V i) :
    (s.card : ℝ) * (C⁻¹ * r ^ q) ≤ C * R ^ q :=
  (hμ.card_mul_le_measureReal_of_pairwiseDisjoint hr hr₀ (hμ.measure_ball_ne_top x₀ hR hR₀)
    (fun i hi j hj hij ↦ (hdisj hi hj hij).mono (hball i hi) (hball j hj))
    (fun i hi ↦ (hball i hi).trans (hsub i hi))).trans (hμ.measureReal_ball_le x₀ hR hR₀)

/-- Cardinality bound for pairwise disjoint subsets $V_i \subseteq B(x_0, R)$ containing balls
$B(p_i, r)$ with $0 < r, R < r_0$: $|s| \le C^2 (R / r)^q$. -/
theorem IsOpenBallAhlforsRegularWith.card_le_of_pairwiseDisjoint_subsets_ball
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {s : Finset ι}
    {V : ι → Set X} {p : ι → X} {x₀ : X} {r R : ℝ}
    (hr : 0 < r) (hr₀ : r < r₀) (hR : 0 < R) (hR₀ : R < r₀)
    (hdisj : (s : Set ι).PairwiseDisjoint V)
    (hsub : ∀ i ∈ s, V i ⊆ Metric.ball x₀ R)
    (hball : ∀ i ∈ s, Metric.ball (p i) r ⊆ V i) :
    (s.card : ℝ) ≤ C ^ 2 * (R / r) ^ q := by
  have hmul := hμ.card_mul_le_of_pairwiseDisjoint_subsets_ball hr hr₀ hR hR₀ hdisj hsub hball
  have hpos : 0 < C⁻¹ * r ^ q := mul_pos hμ.C_inv_pos (Real.rpow_pos_of_pos hr q)
  have hC_ne : C ≠ 0 := hμ.C_pos.ne'
  have hrq_ne : r ^ q ≠ 0 := (Real.rpow_pos_of_pos hr q).ne'
  refine ((le_div_iff₀ hpos).mpr hmul).trans_eq ?_
  rw [Real.div_rpow hR.le hr.le]
  field_simp [hC_ne, hrq_ne]

/-- Any pairwise disjoint family of positive-radius open balls contained in a finite-measure set
in an open-ball Ahlfors-regular space is countable (without assuming separability). -/
theorem IsOpenBallAhlforsRegularWith.countable_of_pairwiseDisjoint_ball_of_measure_lt_top
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {F : Set ι}
    {y : ι → X} {r : ι → ℝ} {S : Set X} (hS : μ S < ⊤)
    (hr_pos : ∀ a ∈ F, 0 < r a) (hsub : ∀ a ∈ F, Metric.ball (y a) (r a) ⊆ S)
    (hdisj : F.PairwiseDisjoint (fun a ↦ Metric.ball (y a) (r a))) : F.Countable := by
  have htsum_le : ∑' a : F, μ (Metric.ball (y a.val) (r a.val)) ≤ μ S := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun G ↦ ?_
    have hG_disj : (G : Set F).PairwiseDisjoint (fun a : F ↦ Metric.ball (y a.val) (r a.val)) :=
      fun a _ b _ hab ↦ hdisj a.property b.property (Subtype.coe_ne_coe.mpr hab)
    calc
      ∑ a ∈ G, μ (Metric.ball (y a.val) (r a.val))
        = μ (⋃ a ∈ G, Metric.ball (y a.val) (r a.val)) :=
          (measure_biUnion_finset hG_disj fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
      _ ≤ μ S := measure_mono (iUnion₂_subset fun a _ ↦ hsub a.val a.property)
  have hsupp_cnt : (Function.support (fun a : F ↦ μ (Metric.ball (y a.val) (r a.val)))).Countable :=
    Summable.countable_support_ennreal (htsum_le.trans_lt hS).ne
  have hsupp_univ : Function.support (fun a : F ↦ μ (Metric.ball (y a.val) (r a.val))) =
      Set.univ := by
    refine eq_univ_iff_forall.mpr fun a ↦ ?_
    let ρ : ℝ := min (r a.val) (r₀ / 2)
    have hρ_pos : 0 < ρ := lt_min (hr_pos a.val a.property) (half_pos hμ.r₀_pos)
    have hρ_lt : ρ < r₀ := (min_le_right _ _).trans_lt (half_lt_self hμ.r₀_pos)
    have hpos : 0 < μ (Metric.ball (y a.val) (r a.val)) :=
      (hμ.measure_ball_pos (y a.val) hρ_pos hρ_lt).trans_le
        (measure_mono (Metric.ball_subset_ball (min_le_left _ _)))
    exact hpos.ne'
  exact countable_univ_iff.mp (hsupp_univ ▸ hsupp_cnt)

/-- Any pairwise disjoint family of positive-radius open balls whose centers lie in an open set of
finite measure in an open-ball Ahlfors-regular space is countable (without assuming separability).
-/
theorem IsOpenBallAhlforsRegularWith.countable_of_pairwiseDisjoint_ball_of_isOpen
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {F : Set ι}
    {y : ι → X} {r : ι → ℝ} {U : Set X} (hU_open : IsOpen U) (hU_fin : μ U < ⊤)
    (hy : ∀ a ∈ F, y a ∈ U) (hr_pos : ∀ a ∈ F, 0 < r a)
    (hdisj : F.PairwiseDisjoint (fun a ↦ Metric.ball (y a) (r a))) : F.Countable := by
  classical
  have hex : ∀ a : ι, ∃ ε : ℝ, a ∈ F → 0 < ε ∧ Metric.ball (y a) ε ⊆ U := fun a ↦ by
    by_cases ha : a ∈ F
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (y a) (hy a ha)
      exact ⟨ε, fun _ ↦ ⟨hε, hball⟩⟩
    · exact ⟨1, fun h_abs ↦ (ha h_abs).elim⟩
  choose ε hε using hex
  let r' : ι → ℝ := fun a ↦ min (r a) (ε a)
  exact hμ.countable_of_pairwiseDisjoint_ball_of_measure_lt_top (r := r') hU_fin
    (fun a ha ↦ lt_min (hr_pos a ha) (hε a ha).1)
    (fun a ha ↦ (Metric.ball_subset_ball (min_le_right _ _)).trans (hε a ha).2)
    (fun a ha b hb hab ↦ (hdisj ha hb hab).mono
      (Metric.ball_subset_ball (min_le_left _ _)) (Metric.ball_subset_ball (min_le_left _ _)))

/-! ### Countable Vitali Disjoint Subfamily Extraction -/

/-- Countable Vitali $\tau$-enlargement extraction ($\tau > 3$) for bounded-radius open balls
centered in a finite-measure open set of an open-ball Ahlfors-regular space. -/
theorem IsOpenBallAhlforsRegularWith.exists_countable_vitali_subfamily_of_three_lt
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {F : Set ι}
    {y : ι → X} {r : ι → ℝ} {R τ : ℝ} {U : Set X}
    (hU_open : IsOpen U) (hU_fin : μ U < ⊤) (hy : ∀ a ∈ F, y a ∈ U)
    (hr_pos : ∀ a ∈ F, 0 < r a) (hr_le : ∀ a ∈ F, r a ≤ R) (hτ : 3 < τ) :
    ∃ G ⊆ F, G.Countable ∧ G.PairwiseDisjoint (fun a ↦ Metric.ball (y a) (r a)) ∧
      ∀ a ∈ F, ∃ b ∈ G, Metric.ball (y a) (r a) ⊆ Metric.ball (y b) (τ * r b) := by
  obtain ⟨G, hGF, hG_disj, hG_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball F y r R hr_le τ hτ
  exact ⟨G, hGF,
    hμ.countable_of_pairwiseDisjoint_ball_of_isOpen hU_open hU_fin
      (fun a ha ↦ hy a (hGF ha)) (fun a ha ↦ hr_pos a (hGF ha)) hG_disj,
    hG_disj, hG_cov⟩

/-- Countable Vitali $5r$-subfamily extraction for bounded-radius open balls centered in a
finite-measure open set of an open-ball Ahlfors-regular space. -/
theorem IsOpenBallAhlforsRegularWith.exists_countable_vitali_subfamily
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) {ι : Type*} {F : Set ι}
    {y : ι → X} {r : ι → ℝ} {R : ℝ} {U : Set X}
    (hU_open : IsOpen U) (hU_fin : μ U < ⊤) (hy : ∀ a ∈ F, y a ∈ U)
    (hr_pos : ∀ a ∈ F, 0 < r a) (hr_le : ∀ a ∈ F, r a ≤ R) :
    ∃ G ⊆ F, G.Countable ∧ G.PairwiseDisjoint (fun a ↦ Metric.ball (y a) (r a)) ∧
      ∀ a ∈ F, ∃ b ∈ G, Metric.ball (y a) (r a) ⊆ Metric.ball (y b) (5 * r b) :=
  hμ.exists_countable_vitali_subfamily_of_three_lt hU_open hU_fin hy hr_pos hr_le (by norm_num)

end DisjointBallPacking

/-! ### Quantitative Vitali Preimage Packing and Multiplicity Bounds -/

section VitaliPreimagePacking

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  {μ : Measure X} {μ' : Measure Y} {q C r₀ : ℝ}

/-- Quantitative Vitali preimage packing bound in $[0, \infty]$: given open-ball Ahlfors
$(q, C)$-regular spaces $(X, \mu)$ and $(Y, \mu')$ up to scale $r_0$, $L \ge 1$, $0 < R_Y < r_0$,
and for each $y \in B(y_0, R_Y)$ a radius $r(y) > 0$ with $5 r(y) < r_0$ together with $k$
pairwise disjoint measurable subsets $V(y, i) \subseteq E$ each containing
$B(p(y, i), L^{-1} r(y))$ that stay disjoint across disjoint balls $B(y_1, r(y_1))$ and
$B(y_2, r(y_2))$, one has
$k \cdot (C^2 (5 L)^q)^{-1} \mu'(B(y_0, R_Y)) \le \mu(E)$. -/
theorem IsOpenBallAhlforsRegularWith.measure_ball_le_of_vitali_preimage_packing
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hμ' : IsOpenBallAhlforsRegularWith μ' q C r₀)
    {y₀ : Y} {R_Y L : ℝ} {E : Set X} {k : ℕ}
    {r : Y → ℝ} {V : Y → Fin k → Set X} {p : Y → Fin k → X}
    (hRY_pos : 0 < R_Y) (hRY_lt : R_Y < r₀) (hL : 1 ≤ L)
    (hr_pos : ∀ y ∈ Metric.ball y₀ R_Y, 0 < r y)
    (hr_lt : ∀ y ∈ Metric.ball y₀ R_Y, 5 * r y < r₀)
    (hV_meas : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, MeasurableSet (V y i))
    (hV_sub : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, V y i ⊆ E)
    (hV_ball : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, Metric.ball (p y i) (L⁻¹ * r y) ⊆ V y i)
    (hV_disj_fiber : ∀ y ∈ Metric.ball y₀ R_Y, Pairwise (Disjoint on V y))
    (hV_disj_ball : ∀ y₁ ∈ Metric.ball y₀ R_Y, ∀ y₂ ∈ Metric.ball y₀ R_Y,
      Disjoint (Metric.ball y₁ (r y₁)) (Metric.ball y₂ (r y₂)) →
        ∀ i j : Fin k, Disjoint (V y₁ i) (V y₂ j)) :
    (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ * μ' (Metric.ball y₀ R_Y) ≤ μ E := by
  let U : Set Y := Metric.ball y₀ R_Y
  obtain ⟨G, hGU, hG_cnt, hG_disj, hG_cov⟩ :=
    hμ'.exists_countable_vitali_subfamily (F := U) (y := id) (r := r) (R := r₀ / 5)
      Metric.isOpen_ball (hμ'.measure_ball_lt_top y₀ hRY_pos hRY_lt) (fun _ hy ↦ hy) hr_pos
      (fun y hy ↦ by linarith [hr_lt y hy])
  have : Countable G := hG_cnt.to_subtype
  have hU_cov : U ⊆ ⋃ b : G, Metric.ball b.val (5 * r b.val) := fun y hy ↦ by
    obtain ⟨b, hbG, hsub⟩ := hG_cov y hy
    exact mem_iUnion.mpr ⟨⟨b, hbG⟩, hsub (Metric.mem_ball_self (hr_pos y hy))⟩
  have hμ'U_le : μ' U ≤ ∑' b : G, μ' (Metric.ball b.val (5 * r b.val)) :=
    (measure_mono hU_cov).trans (measure_iUnion_le _)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have h5L_ge1 : 1 ≤ 5 * L := by linarith
  have hpoint : ∀ b : G,
      (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ * μ' (Metric.ball b.val (5 * r b.val)) ≤
        ∑ i : Fin k, μ (V b.val i) := fun b ↦ by
    have hbU : b.val ∈ U := hGU b.property
    have h5r_pos : 0 < 5 * r b.val := mul_pos (by norm_num) (hr_pos b.val hbU)
    have h5r_lt : 5 * r b.val < r₀ := hr_lt b.val hbU
    have hscale : (5 * L)⁻¹ * (5 * r b.val) = L⁻¹ * r b.val := by
      have hL_ne : L ≠ 0 := hL_pos.ne'
      field_simp [hL_ne]
    calc
      (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ * μ' (Metric.ball b.val (5 * r b.val))
        = ∑ _i : Fin k,
            ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ * μ' (Metric.ball b.val (5 * r b.val)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
      _ ≤ ∑ i : Fin k, μ (V b.val i) := Finset.sum_le_sum fun i _ ↦
          hμ.mul_measure_ball_le_of_ball_inv_mul_subset hμ' h5L_ge1 h5r_pos h5r_lt
            (hscale.symm ▸ hV_ball b.val hbU i)
  have hprod_disj : Pairwise (Disjoint on fun p : G × Fin k ↦ V p.1.val p.2) := by
    rintro ⟨b₁, i₁⟩ ⟨b₂, i₂⟩ hne
    by_cases hb : b₁ = b₂
    · subst hb
      have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg (b₁, ·) h)
      exact hV_disj_fiber b₁.val (hGU b₁.property) hi
    · exact hV_disj_ball b₁.val (hGU b₁.property) b₂.val (hGU b₂.property)
        (hG_disj b₁.property b₂.property (Subtype.coe_ne_coe.mpr hb)) i₁ i₂
  have hsum_le_E : ∑' b : G, ∑ i : Fin k, μ (V b.val i) ≤ μ E := by
    calc
      ∑' b : G, ∑ i : Fin k, μ (V b.val i)
        = ∑' b : G, ∑' i : Fin k, μ (V b.val i) := by simp_rw [tsum_fintype]
      _ = ∑' p : G × Fin k, μ (V p.1.val p.2) :=
          (tsum_prod' (f := fun p : G × Fin k ↦ μ (V p.1.val p.2))).symm
      _ = μ (⋃ p : G × Fin k, V p.1.val p.2) :=
          (measure_iUnion hprod_disj fun p ↦ hV_meas p.1.val (hGU p.1.property) p.2).symm
      _ ≤ μ E := measure_mono (iUnion_subset fun p ↦ hV_sub p.1.val (hGU p.1.property) p.2)
  calc
    (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ * μ' U
      ≤ (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ *
          ∑' b : G, μ' (Metric.ball b.val (5 * r b.val)) :=
        mul_le_mul_of_nonneg_left hμ'U_le zero_le
    _ = ∑' b : G,
          (k : ℝ≥0∞) * ENNReal.ofReal (C ^ 2 * (5 * L) ^ q)⁻¹ * μ' (Metric.ball b.val
              (5 * r b.val)) :=
        ENNReal.tsum_mul_left.symm
    _ ≤ ∑' b : G, ∑ i : Fin k, μ (V b.val i) := tsum_le_tsum hpoint
    _ ≤ μ E := hsum_le_E

/-- Product-form quantitative Vitali preimage packing bound when $E = B(x_0, R_X)$ with
$0 < R_X < r_0$: $k \cdot R_Y^q \le C^4 (5 L)^q R_X^q$. -/
theorem IsOpenBallAhlforsRegularWith.mul_le_of_vitali_preimage_packing
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hμ' : IsOpenBallAhlforsRegularWith μ' q C r₀)
    {x₀ : X} {y₀ : Y} {R_X R_Y L : ℝ} {k : ℕ}
    {r : Y → ℝ} {V : Y → Fin k → Set X} {p : Y → Fin k → X}
    (hRX_pos : 0 < R_X) (hRX_lt : R_X < r₀) (hRY_pos : 0 < R_Y) (hRY_lt : R_Y < r₀) (hL : 1 ≤ L)
    (hr_pos : ∀ y ∈ Metric.ball y₀ R_Y, 0 < r y)
    (hr_lt : ∀ y ∈ Metric.ball y₀ R_Y, 5 * r y < r₀)
    (hV_meas : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, MeasurableSet (V y i))
    (hV_sub : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, V y i ⊆ Metric.ball x₀ R_X)
    (hV_ball : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, Metric.ball (p y i) (L⁻¹ * r y) ⊆ V y i)
    (hV_disj_fiber : ∀ y ∈ Metric.ball y₀ R_Y, Pairwise (Disjoint on V y))
    (hV_disj_ball : ∀ y₁ ∈ Metric.ball y₀ R_Y, ∀ y₂ ∈ Metric.ball y₀ R_Y,
      Disjoint (Metric.ball y₁ (r y₁)) (Metric.ball y₂ (r y₂)) →
        ∀ i j : Fin k, Disjoint (V y₁ i) (V y₂ j)) :
    (k : ℝ) * R_Y ^ q ≤ C ^ 4 * (5 * L) ^ q * R_X ^ q := by
  have hpack := hμ.measure_ball_le_of_vitali_preimage_packing hμ' hRY_pos hRY_lt hL hr_pos hr_lt
    hV_meas hV_sub hV_ball hV_disj_fiber hV_disj_ball
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  have h5Lq_pos : 0 < (5 * L) ^ q := Real.rpow_pos_of_pos (mul_pos (by norm_num) hL_pos) q
  have hK_nn : 0 ≤ (C ^ 2 * (5 * L) ^ q)⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (sq_nonneg C) h5Lq_pos.le)
  have hRY_low := hμ'.le_measure_ball y₀ hRY_pos hRY_lt
  have hRX_up := hμ.measure_ball_le x₀ hRX_pos hRX_lt
  have henn : ENNReal.ofReal ((k : ℝ) * (C ^ 2 * (5 * L) ^ q)⁻¹ * (C⁻¹ * R_Y ^ q)) ≤
      ENNReal.ofReal (C * R_X ^ q) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg k) hK_nn),
      ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
    exact (mul_le_mul_of_nonneg_left hRY_low zero_le).trans (hpack.trans hRX_up)
  have hreal : (k : ℝ) * (C ^ 2 * (5 * L) ^ q)⁻¹ * (C⁻¹ * R_Y ^ q) ≤ C * R_X ^ q :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hμ.C_pos.le (Real.rpow_nonneg hRX_pos.le q))).mp henn
  have hfac_pos : 0 < C ^ 3 * (5 * L) ^ q := mul_pos (pow_pos hμ.C_pos 3) h5Lq_pos
  have hC_ne : C ≠ 0 := hμ.C_pos.ne'
  have h5Lq_ne : (5 * L) ^ q ≠ 0 := h5Lq_pos.ne'
  have hmul := mul_le_mul_of_nonneg_left hreal hfac_pos.le
  refine (le_of_eq ?_).trans (hmul.trans_eq ?_)
  · field_simp [hC_ne, h5Lq_ne]
  · ring

/-- Quantitative Vitali multiplicity bound: when $E = B(x_0, R_X)$ with $0 < R_X, R_Y < r_0$,
$(k : \mathbb{R}) \le C^4 (5 L)^q (R_X / R_Y)^q$. -/
theorem IsOpenBallAhlforsRegularWith.multiplicity_le_of_vitali_preimage_packing
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hμ' : IsOpenBallAhlforsRegularWith μ' q C r₀)
    {x₀ : X} {y₀ : Y} {R_X R_Y L : ℝ} {k : ℕ}
    {r : Y → ℝ} {V : Y → Fin k → Set X} {p : Y → Fin k → X}
    (hRX_pos : 0 < R_X) (hRX_lt : R_X < r₀) (hRY_pos : 0 < R_Y) (hRY_lt : R_Y < r₀) (hL : 1 ≤ L)
    (hr_pos : ∀ y ∈ Metric.ball y₀ R_Y, 0 < r y)
    (hr_lt : ∀ y ∈ Metric.ball y₀ R_Y, 5 * r y < r₀)
    (hV_meas : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, MeasurableSet (V y i))
    (hV_sub : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, V y i ⊆ Metric.ball x₀ R_X)
    (hV_ball : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, Metric.ball (p y i) (L⁻¹ * r y) ⊆ V y i)
    (hV_disj_fiber : ∀ y ∈ Metric.ball y₀ R_Y, Pairwise (Disjoint on V y))
    (hV_disj_ball : ∀ y₁ ∈ Metric.ball y₀ R_Y, ∀ y₂ ∈ Metric.ball y₀ R_Y,
      Disjoint (Metric.ball y₁ (r y₁)) (Metric.ball y₂ (r y₂)) →
        ∀ i j : Fin k, Disjoint (V y₁ i) (V y₂ j)) :
    (k : ℝ) ≤ C ^ 4 * (5 * L) ^ q * (R_X / R_Y) ^ q := by
  have hmul := hμ.mul_le_of_vitali_preimage_packing hμ' hRX_pos hRX_lt hRY_pos hRY_lt hL
    hr_pos hr_lt hV_meas hV_sub hV_ball hV_disj_fiber hV_disj_ball
  have hRYq_pos : 0 < R_Y ^ q := Real.rpow_pos_of_pos hRY_pos q
  refine ((le_div_iff₀ hRYq_pos).mpr hmul).trans_eq ?_
  rw [Real.div_rpow hRX_pos.le hRY_pos.le, mul_div_assoc]

/-- Quantitative Vitali multiplicity bound specialized to a map $f \colon X \to Y$ where each
component $V(y, i)$ lies in $f^{-1}(B(y, r(y)))$:
$(k : \mathbb{R}) \le C^4 (5 L)^q (R_X / R_Y)^q$. -/
theorem IsOpenBallAhlforsRegularWith.multiplicity_le_of_preimage_ball_subsets
    (hμ : IsOpenBallAhlforsRegularWith μ q C r₀) (hμ' : IsOpenBallAhlforsRegularWith μ' q C r₀)
    {f : X → Y} {x₀ : X} {y₀ : Y} {R_X R_Y L : ℝ} {k : ℕ}
    {r : Y → ℝ} {V : Y → Fin k → Set X} {p : Y → Fin k → X}
    (hRX_pos : 0 < R_X) (hRX_lt : R_X < r₀) (hRY_pos : 0 < R_Y) (hRY_lt : R_Y < r₀) (hL : 1 ≤ L)
    (hr_pos : ∀ y ∈ Metric.ball y₀ R_Y, 0 < r y)
    (hr_lt : ∀ y ∈ Metric.ball y₀ R_Y, 5 * r y < r₀)
    (hV_meas : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, MeasurableSet (V y i))
    (hV_sub : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, V y i ⊆ Metric.ball x₀ R_X)
    (hV_pre : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, V y i ⊆ f ⁻¹' Metric.ball y (r y))
    (hV_ball : ∀ y ∈ Metric.ball y₀ R_Y, ∀ i : Fin k, Metric.ball (p y i) (L⁻¹ * r y) ⊆ V y i)
    (hV_disj_fiber : ∀ y ∈ Metric.ball y₀ R_Y, Pairwise (Disjoint on V y)) :
    (k : ℝ) ≤ C ^ 4 * (5 * L) ^ q * (R_X / R_Y) ^ q :=
  hμ.multiplicity_le_of_vitali_preimage_packing hμ' hRX_pos hRX_lt hRY_pos hRY_lt hL
    hr_pos hr_lt hV_meas hV_sub hV_ball hV_disj_fiber fun y₁ hy₁ y₂ hy₂ hdisj i j ↦
      (hdisj.preimage f).mono (hV_pre y₁ hy₁ i) (hV_pre y₂ hy₂ j)

end VitaliPreimagePacking

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- One-dimensional Lebesgue measure `volume` on $\mathbb{R}$ is open-ball Ahlfors $(1, 2)$-regular
up to scale $1$. -/
theorem isOpenBallAhlforsRegularWith_real_volume :
    IsOpenBallAhlforsRegularWith (volume : Measure ℝ) 1 2 1 := by
  refine ⟨zero_le_one, by norm_num, zero_lt_one, fun x r hr _ ↦ ?_⟩
  have hvol : volume (Metric.ball x r) = ENNReal.ofReal (2 * r) := by
    rw [Real.ball_eq_Ioo, Real.volume_Ioo]
    congr 1; ring
  rw [hvol, Real.rpow_one]
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), le_rfl⟩

/-- The zero measure on any nonempty pseudometric space is never open-ball Ahlfors regular. -/
theorem not_isOpenBallAhlforsRegularWith_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [Nonempty X] (q C r₀ : ℝ) :
    ¬ IsOpenBallAhlforsRegularWith (0 : Measure X) q C r₀ := by
  intro h
  have x₀ : X := Classical.arbitrary X
  have hpos := h.measure_ball_pos x₀ (half_pos h.r₀_pos) (half_lt_self h.r₀_pos)
  simp at hpos

/-- The Dirac measure $\delta_0$ on $\mathbb{R}$ is not open-ball Ahlfors $1$-regular for any
constants $(C, r_0)$. -/
theorem not_isOpenBallAhlforsRegularWith_dirac_zero_real (C r₀ : ℝ) :
    ¬ IsOpenBallAhlforsRegularWith (Measure.dirac (0 : ℝ)) 1 C r₀ :=
  fun h ↦ not_isUnifLocAhlforsRegularOn_dirac_zero_real h.isUnifLocAhlforsRegularOn

end Witnesses

end MeasureTheory

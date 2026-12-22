module

public import PaperLib.Analysis.RadonTransform.RigidLine

/-!
# Orthogonal Coordinate Slabs and Analytical Radon Transforms of Centered Rectangles

This module develops the affine line-slice geometry, chord parameterizations, directional support
criteria, planar and line-slice Lebesgue integrability, closed-form Radon transform branches, area
and projection integrals, open-rectangle boundary behavior, and roto-translation equivariance for
closed and open orthogonal coordinate slabs and centered axis-aligned rectangles in
$\mathbb{R} \times \mathbb{R}$.

## Main declarations

- `MeasureTheory.planarVerticalBand`, `MeasureTheory.planarHorizontalBand`,
  `MeasureTheory.planarOpenVerticalBand`, `MeasureTheory.planarOpenHorizontalBand`,
  `MeasureTheory.planarCenteredRect`, `MeasureTheory.planarCenteredOpenRect`,
  `MeasureTheory.convex_planarCenteredRect`, `MeasureTheory.convex_planarCenteredOpenRect`:
  closed/open slabs, centered closed/open rectangles, compactness, openness, convexity, and volume.
- `MeasureTheory.preimage_planarRadonLinePoint_planarVerticalBand_of_sin_ne_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_ne_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarVerticalBand_of_sin_eq_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_eq_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_ne_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_ne_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_eq_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_eq_zero`:
  exact Radon line preimages for closed and open slabs at oblique and axis-parallel angles.
- `MeasureTheory.planarRectObliqueEntryParam`, `MeasureTheory.planarRectObliqueExitParam`,
  `MeasureTheory.planarRectEntryParam`, `MeasureTheory.planarRectExitParam`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarCenteredRect_of_ne_zero`,
  `MeasureTheory.preimage_planarRadonLinePoint_planarCenteredOpenRect_of_ne_zero`,
  `MeasureTheory.planarRectObliqueExitParam_sub_entryParam`,
  `MeasureTheory.planarRectObliqueEntryParam_le_exitParam_iff`,
  `MeasureTheory.nonempty_preimage_planarCenteredRect_iff`:
  unclamped oblique and clamped total entry/exit parameters, unconditional rectangle preimages,
  trapezoidal chord difference, and directional support $|p| \le a|\cos\theta| + b|\sin\theta|$.
- `MeasureTheory.planarRadonTransform_indicator_planarCenteredRect`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredRect_of_sin_eq_zero`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredRect_of_cos_eq_zero`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredRect_of_oblique`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredRect_of_gt_support`,
  `MeasureTheory.planarRadonTransform_indicator_planarCenteredOpenRect`,
  `MeasureTheory.planarRadonTransform_indicator_preimage_planarRotoTranslate_planarCenteredRect`:
  master closed-form Radon evaluation, all four piecewise branches, open-rectangle agreement and
  boundary sharpness, 1D projection integral $4\delta a b$, and roto-translation equivariance.

## References

* Monica Dessole, Marta Gatto, Davide Poggiali, Francesca Tedeschi, *Exact sinogram: an
  analytical approach to the Radon transform of phantoms*, arXiv:2302.06283 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section SlabsAndRectangles

/-- Closed vertical slab $S_x(a) = \{(x, y) \in \mathbb{R} \times \mathbb{R} : |x| \le a\}$. -/
def planarVerticalBand (a : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | |xy.1| ≤ a}

/-- Definitional unfolding of `MeasureTheory.planarVerticalBand`. -/
lemma planarVerticalBand_def (a : ℝ) : planarVerticalBand a = {xy : ℝ × ℝ | |xy.1| ≤ a} := rfl

/-- Membership characterization for `MeasureTheory.planarVerticalBand`. -/
@[simp, grind =] theorem mem_planarVerticalBand_iff {a : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarVerticalBand a ↔ |xy.1| ≤ a := Iff.rfl

/-- Closed horizontal slab $S_y(b) = \{(x, y) \in \mathbb{R} \times \mathbb{R} : |y| \le b\}$. -/
def planarHorizontalBand (b : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | |xy.2| ≤ b}

/-- Definitional unfolding of `MeasureTheory.planarHorizontalBand`. -/
lemma planarHorizontalBand_def (b : ℝ) : planarHorizontalBand b = {xy : ℝ × ℝ | |xy.2| ≤ b} := rfl

/-- Membership characterization for `MeasureTheory.planarHorizontalBand`. -/
@[simp, grind =] theorem mem_planarHorizontalBand_iff {b : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarHorizontalBand b ↔ |xy.2| ≤ b := Iff.rfl

/-- Open vertical slab $S_x^\circ(a) = \{(x, y) \in \mathbb{R} \times \mathbb{R} : |x| < a\}$. -/
def planarOpenVerticalBand (a : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | |xy.1| < a}

/-- Definitional unfolding of `MeasureTheory.planarOpenVerticalBand`. -/
lemma planarOpenVerticalBand_def (a : ℝ) :
    planarOpenVerticalBand a = {xy : ℝ × ℝ | |xy.1| < a} := rfl

/-- Membership characterization for `MeasureTheory.planarOpenVerticalBand`. -/
@[simp, grind =] theorem mem_planarOpenVerticalBand_iff {a : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarOpenVerticalBand a ↔ |xy.1| < a := Iff.rfl

/-- `planarOpenVerticalBand a` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarOpenVerticalBand (a : ℝ) : IsOpen (planarOpenVerticalBand a) :=
  isOpen_lt (by fun_prop) continuous_const

/-- `planarOpenVerticalBand a` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_planarOpenVerticalBand (a : ℝ) :
    MeasurableSet (planarOpenVerticalBand a) := (isOpen_planarOpenVerticalBand a).measurableSet

/-- Open horizontal slab $S_y^\circ(b) = \{(x, y) \in \mathbb{R} \times \mathbb{R} : |y| < b\}$. -/
def planarOpenHorizontalBand (b : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | |xy.2| < b}

/-- Definitional unfolding of `MeasureTheory.planarOpenHorizontalBand`. -/
lemma planarOpenHorizontalBand_def (b : ℝ) :
    planarOpenHorizontalBand b = {xy : ℝ × ℝ | |xy.2| < b} := rfl

/-- Membership characterization for `MeasureTheory.planarOpenHorizontalBand`. -/
@[simp, grind =] theorem mem_planarOpenHorizontalBand_iff {b : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarOpenHorizontalBand b ↔ |xy.2| < b := Iff.rfl

/-- `planarOpenHorizontalBand b` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarOpenHorizontalBand (b : ℝ) : IsOpen (planarOpenHorizontalBand b) :=
  isOpen_lt (by fun_prop) continuous_const

/-- `planarOpenHorizontalBand b` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_planarOpenHorizontalBand (b : ℝ) :
    MeasurableSet (planarOpenHorizontalBand b) := (isOpen_planarOpenHorizontalBand b).measurableSet

/-- Centered closed planar rectangle $Q_{a, b} = \{|x| \le a \land |y| \le b\}$. -/
def planarCenteredRect (a b : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | |xy.1| ≤ a ∧ |xy.2| ≤ b}

/-- Definitional unfolding of `MeasureTheory.planarCenteredRect`. -/
lemma planarCenteredRect_def (a b : ℝ) :
    planarCenteredRect a b = {xy : ℝ × ℝ | |xy.1| ≤ a ∧ |xy.2| ≤ b} := rfl

/-- Membership characterization for `MeasureTheory.planarCenteredRect`. -/
@[simp, grind =] theorem mem_planarCenteredRect_iff {a b : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarCenteredRect a b ↔ |xy.1| ≤ a ∧ |xy.2| ≤ b := Iff.rfl

/-- Decomposition `planarCenteredRect a b = planarVerticalBand a ∩ planarHorizontalBand b`. -/
theorem planarCenteredRect_eq_inter_bands (a b : ℝ) :
    planarCenteredRect a b = planarVerticalBand a ∩ planarHorizontalBand b := rfl

/-- Product-interval representation `planarCenteredRect a b = [-a, a] ×ˢ [-b, b]`. -/
theorem planarCenteredRect_eq_prod (a b : ℝ) :
    planarCenteredRect a b = Set.Icc (-a) a ×ˢ Set.Icc (-b) b := by
  ext ⟨x, y⟩; simp only [mem_planarCenteredRect_iff, Set.mem_prod, Set.mem_Icc, abs_le]

/-- `planarCenteredRect a b` is compact in $\mathbb{R} \times \mathbb{R}$. -/
theorem isCompact_planarCenteredRect (a b : ℝ) : IsCompact (planarCenteredRect a b) := by
  rw [planarCenteredRect_eq_prod]; exact isCompact_Icc.prod isCompact_Icc

/-- `planarCenteredRect a b` is closed in $\mathbb{R} \times \mathbb{R}$. -/
theorem isClosed_planarCenteredRect (a b : ℝ) : IsClosed (planarCenteredRect a b) :=
  (isCompact_planarCenteredRect a b).isClosed

/-- `planarCenteredRect a b` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_planarCenteredRect (a b : ℝ) : MeasurableSet (planarCenteredRect a b) :=
  (isClosed_planarCenteredRect a b).measurableSet

/-- `planarCenteredRect a b` is convex over $\mathbb{R}$. -/
theorem convex_planarCenteredRect (a b : ℝ) : Convex ℝ (planarCenteredRect a b) := by
  rw [planarCenteredRect_eq_prod]; exact (convex_Icc (-a) a).prod (convex_Icc (-b) b)

/-- The constant attenuation indicator on `planarCenteredRect a b` has compact support. -/
theorem hasCompactSupport_indicator_planarCenteredRect (a b δ : ℝ) :
    HasCompactSupport (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_planarCenteredRect a b)
    Set.support_indicator_subset

/-- Real Lebesgue volume $\mathrm{vol}_{\mathbb{R}}(Q_{a, b}) = 4 a b$ for $a \ge 0$, $b \ge 0$. -/
theorem volume_real_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (planarCenteredRect a b) = 4 * a * b := by
  rw [Measure.real_def, planarCenteredRect_eq_prod, Measure.volume_eq_prod, Measure.prod_prod,
    ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def,
    Real.volume_real_Icc_of_le (by linarith : -a ≤ a),
    Real.volume_real_Icc_of_le (by linarith : -b ≤ b)]; ring

/-- Lebesgue volume $\mathrm{vol}(Q_{a, b}) = 4 a b$ for $a \ge 0$ and $b \ge 0$. -/
theorem volume_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume (planarCenteredRect a b) = ENNReal.ofReal (4 * a * b) := by
  rw [← ENNReal.ofReal_toReal (isCompact_planarCenteredRect a b).measure_lt_top.ne,
    ← Measure.real_def, volume_real_planarCenteredRect ha hb]

/-- For $a \ge 0$, $b \ge 0$, the constant indicator on `planarCenteredRect a b` is integrable. -/
theorem integrable_indicator_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (δ : ℝ) :
    Integrable (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) volume := by
  rw [integrable_indicator_iff (measurableSet_planarCenteredRect a b)]
  refine integrableOn_const (hs := ?_)
  rw [volume_planarCenteredRect ha hb]; exact ENNReal.ofReal_lt_top.ne

/-- Planar integral $\int \mathbf{1}_{Q_{a, b}} \delta = 4 \delta a b$ for $a \ge 0$, $b \ge 0$. -/
theorem integral_indicator_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (δ : ℝ) :
    (∫ xy : ℝ × ℝ, Set.indicator (planarCenteredRect a b) (fun _ ↦ δ) xy) = 4 * δ * a * b := by
  rw [integral_indicator (measurableSet_planarCenteredRect a b), setIntegral_const,
    volume_real_planarCenteredRect ha hb, smul_eq_mul]; ring

/-- Centered open planar rectangle $Q_{a, b}^{\circ} = \{|x| < a \land |y| < b\}$. -/
def planarCenteredOpenRect (a b : ℝ) : Set (ℝ × ℝ) := {xy : ℝ × ℝ | |xy.1| < a ∧ |xy.2| < b}

/-- Definitional unfolding of `MeasureTheory.planarCenteredOpenRect`. -/
lemma planarCenteredOpenRect_def (a b : ℝ) :
    planarCenteredOpenRect a b = {xy : ℝ × ℝ | |xy.1| < a ∧ |xy.2| < b} := rfl

/-- Membership characterization for `MeasureTheory.planarCenteredOpenRect`. -/
@[simp, grind =] theorem mem_planarCenteredOpenRect_iff {a b : ℝ} {xy : ℝ × ℝ} :
    xy ∈ planarCenteredOpenRect a b ↔ |xy.1| < a ∧ |xy.2| < b := Iff.rfl

/-- Decomposition `planarCenteredOpenRect a b = planarOpenVerticalBand a ∩
planarOpenHorizontalBand b`. -/
theorem planarCenteredOpenRect_eq_inter_bands (a b : ℝ) :
    planarCenteredOpenRect a b = planarOpenVerticalBand a ∩ planarOpenHorizontalBand b := rfl

/-- Product-interval representation `planarCenteredOpenRect a b = (-a, a) ×ˢ (-b, b)`. -/
theorem planarCenteredOpenRect_eq_prod (a b : ℝ) :
    planarCenteredOpenRect a b = Set.Ioo (-a) a ×ˢ Set.Ioo (-b) b := by
  ext ⟨x, y⟩; simp only [mem_planarCenteredOpenRect_iff, Set.mem_prod, Set.mem_Ioo, abs_lt]

/-- `planarCenteredOpenRect a b` is open in $\mathbb{R} \times \mathbb{R}$. -/
theorem isOpen_planarCenteredOpenRect (a b : ℝ) : IsOpen (planarCenteredOpenRect a b) := by
  rw [planarCenteredOpenRect_eq_prod]; exact isOpen_Ioo.prod isOpen_Ioo

/-- `planarCenteredOpenRect a b` is Borel measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_planarCenteredOpenRect (a b : ℝ) :
    MeasurableSet (planarCenteredOpenRect a b) := (isOpen_planarCenteredOpenRect a b).measurableSet

/-- `planarCenteredOpenRect a b` is convex over $\mathbb{R}$. -/
theorem convex_planarCenteredOpenRect (a b : ℝ) : Convex ℝ (planarCenteredOpenRect a b) := by
  rw [planarCenteredOpenRect_eq_prod]; exact (convex_Ioo (-a) a).prod (convex_Ioo (-b) b)

/-- For $a > 0$, $b > 0$, `closure (planarCenteredOpenRect a b) = planarCenteredRect a b`. -/
theorem closure_planarCenteredOpenRect {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    closure (planarCenteredOpenRect a b) = planarCenteredRect a b := by
  rw [planarCenteredOpenRect_eq_prod, planarCenteredRect_eq_prod, closure_prod_eq,
    closure_Ioo (by linarith : -a ≠ a), closure_Ioo (by linarith : -b ≠ b)]

/-- Constant indicator on `planarCenteredOpenRect a b` is Lebesgue integrable on
$\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_indicator_planarCenteredOpenRect (a b δ : ℝ) :
    Integrable (Set.indicator (planarCenteredOpenRect a b) (fun _ ↦ δ)) volume := by
  have hsub : planarCenteredOpenRect a b ⊆ planarCenteredRect a b := fun _ ⟨hx, hy⟩ ↦ ⟨hx.le, hy.le⟩
  rw [integrable_indicator_iff (measurableSet_planarCenteredOpenRect a b)]
  exact integrableOn_const
    (((measure_mono hsub).trans_lt (isCompact_planarCenteredRect a b).measure_lt_top).ne)

end SlabsAndRectangles

section SlabLinePreimages

private lemma abs_cos_eq_one_of_sin_eq_zero {θ : ℝ} (hsin : Real.sin θ = 0) :
    |Real.cos θ| = 1 := by
  have h := Real.cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; rw [hsin] at h; linarith)

private lemma abs_sin_eq_one_of_cos_eq_zero {θ : ℝ} (hcos : Real.cos θ = 0) :
    |Real.sin θ| = 1 := by
  have h := Real.cos_sq_add_sin_sq θ
  exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs]; rw [hcos] at h; linarith)

private lemma cos_ne_zero_of_sin_eq_zero {θ : ℝ} (hsin : Real.sin θ = 0) : Real.cos θ ≠ 0 :=
  abs_ne_zero.mp (by rw [abs_cos_eq_one_of_sin_eq_zero hsin]; exact one_ne_zero)

private lemma sin_ne_zero_of_cos_eq_zero {θ : ℝ} (hcos : Real.cos θ = 0) : Real.sin θ ≠ 0 :=
  abs_ne_zero.mp (by rw [abs_sin_eq_one_of_cos_eq_zero hcos]; exact one_ne_zero)

private lemma abs_planarRadonLinePoint_fst_eq {θ : ℝ} (hsin : Real.sin θ ≠ 0) (p s : ℝ) :
    |p * Real.cos θ - s * Real.sin θ| = |s - p * Real.cos θ / Real.sin θ| * |Real.sin θ| := by
  have hxeq : p * Real.cos θ - s * Real.sin θ =
      -(s - p * Real.cos θ / Real.sin θ) * Real.sin θ := by field_simp [hsin]; ring
  rw [hxeq, abs_mul, abs_neg]

private lemma abs_planarRadonLinePoint_snd_eq {θ : ℝ} (hcos : Real.cos θ ≠ 0) (p s : ℝ) :
    |p * Real.sin θ + s * Real.cos θ| = |s - (-p * Real.sin θ / Real.cos θ)| * |Real.cos θ| := by
  have hyeq : p * Real.sin θ + s * Real.cos θ =
      (s - (-p * Real.sin θ / Real.cos θ)) * Real.cos θ := by field_simp [hcos]; ring
  rw [hyeq, abs_mul]

private lemma abs_sub_mul_le_iff_mem_Icc {c r m s : ℝ} (hm : 0 < m) :
    |s - c| * m ≤ r ↔ s ∈ Set.Icc (c - r / m) (c + r / m) := by
  rw [← le_div_iff₀ hm, abs_le, Set.mem_Icc]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma abs_sub_mul_lt_iff_mem_Ioo {c r m s : ℝ} (hm : 0 < m) :
    |s - c| * m < r ↔ s ∈ Set.Ioo (c - r / m) (c + r / m) := by
  rw [← lt_div_iff₀ hm, abs_lt, Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Oblique vertical closed-slab line preimage ($\sin\theta \ne 0$). -/
theorem preimage_planarRadonLinePoint_planarVerticalBand_of_sin_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (a p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarVerticalBand a} =
      Set.Icc (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
        (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|) := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarVerticalBand_iff, planarRadonLinePoint_fst,
    abs_planarRadonLinePoint_fst_eq hsin, abs_sub_mul_le_iff_mem_Icc (abs_pos.mpr hsin)]

/-- Oblique vertical open-slab line preimage ($\sin\theta \ne 0$). -/
theorem preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (a p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenVerticalBand a} =
      Set.Ioo (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
        (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|) := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarOpenVerticalBand_iff, planarRadonLinePoint_fst,
    abs_planarRadonLinePoint_fst_eq hsin, abs_sub_mul_lt_iff_mem_Ioo (abs_pos.mpr hsin)]

/-- Parallel vertical closed-slab line preimage ($\sin\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarVerticalBand_of_sin_eq_zero {θ : ℝ}
    (hsin : Real.sin θ = 0) (a p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarVerticalBand a} =
      if |p| ≤ a then Set.univ else ∅ := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarVerticalBand_iff, planarRadonLinePoint_fst, hsin,
    mul_zero, sub_zero, abs_mul, abs_cos_eq_one_of_sin_eq_zero hsin, mul_one]
  by_cases hp : |p| ≤ a <;> simp [hp]

/-- Parallel vertical open-slab line preimage ($\sin\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_eq_zero {θ : ℝ}
    (hsin : Real.sin θ = 0) (a p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenVerticalBand a} =
      if |p| < a then Set.univ else ∅ := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarOpenVerticalBand_iff, planarRadonLinePoint_fst,
    hsin, mul_zero, sub_zero, abs_mul, abs_cos_eq_one_of_sin_eq_zero hsin, mul_one]
  by_cases hp : |p| < a <;> simp [hp]

/-- Oblique horizontal closed-slab line preimage ($\cos\theta \ne 0$). -/
theorem preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_ne_zero {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarHorizontalBand b} =
      Set.Icc (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|)
        (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|) := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarHorizontalBand_iff, planarRadonLinePoint_snd,
    abs_planarRadonLinePoint_snd_eq hcos, abs_sub_mul_le_iff_mem_Icc (abs_pos.mpr hcos)]

/-- Oblique horizontal open-slab line preimage ($\cos\theta \ne 0$). -/
theorem preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_ne_zero {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenHorizontalBand b} =
      Set.Ioo (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|)
        (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|) := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarOpenHorizontalBand_iff, planarRadonLinePoint_snd,
    abs_planarRadonLinePoint_snd_eq hcos, abs_sub_mul_lt_iff_mem_Ioo (abs_pos.mpr hcos)]

/-- Parallel horizontal closed-slab line preimage ($\cos\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_eq_zero {θ : ℝ}
    (hcos : Real.cos θ = 0) (b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarHorizontalBand b} =
      if |p| ≤ b then Set.univ else ∅ := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarHorizontalBand_iff, planarRadonLinePoint_snd, hcos,
    mul_zero, add_zero, abs_mul, abs_sin_eq_one_of_cos_eq_zero hcos, mul_one]
  by_cases hp : |p| ≤ b <;> simp [hp]

/-- Parallel horizontal open-slab line preimage ($\cos\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_eq_zero {θ : ℝ}
    (hcos : Real.cos θ = 0) (b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenHorizontalBand b} =
      if |p| < b then Set.univ else ∅ := by
  ext s; simp only [Set.mem_ofPred_eq, mem_planarOpenHorizontalBand_iff, planarRadonLinePoint_snd,
    hcos, mul_zero, add_zero, abs_mul, abs_sin_eq_one_of_cos_eq_zero hcos, mul_one]
  by_cases hp : |p| < b <;> simp [hp]

end SlabLinePreimages

section EntryExitAndRectanglePreimages

/-- Unclamped oblique slab-intersection entry parameter $s_{\mathrm{in}}(a, b, \theta, p)$. -/
noncomputable def planarRectObliqueEntryParam (a b θ p : ℝ) : ℝ :=
  max (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
    (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|)

/-- Function-level unfolding of `MeasureTheory.planarRectObliqueEntryParam`. -/
lemma planarRectObliqueEntryParam_def (a b θ : ℝ) :
    planarRectObliqueEntryParam a b θ = fun p : ℝ ↦
      max (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
        (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|) := rfl

/-- Pointwise evaluation of `MeasureTheory.planarRectObliqueEntryParam`. -/
@[simp, grind =] theorem planarRectObliqueEntryParam_apply (a b θ p : ℝ) :
    planarRectObliqueEntryParam a b θ p =
      max (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
        (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|) := rfl

/-- Unclamped oblique slab-intersection exit parameter $s_{\mathrm{out}}(a, b, \theta, p)$. -/
noncomputable def planarRectObliqueExitParam (a b θ p : ℝ) : ℝ :=
  min (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
    (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|)

/-- Function-level unfolding of `MeasureTheory.planarRectObliqueExitParam`. -/
lemma planarRectObliqueExitParam_def (a b θ : ℝ) :
    planarRectObliqueExitParam a b θ = fun p : ℝ ↦
      min (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
        (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|) := rfl

/-- Pointwise evaluation of `MeasureTheory.planarRectObliqueExitParam`. -/
@[simp, grind =] theorem planarRectObliqueExitParam_apply (a b θ p : ℝ) :
    planarRectObliqueExitParam a b θ p =
      min (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
        (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|) := rfl

/-- Unconditional oblique closed-rectangle line preimage ($\sin\theta \ne 0$, $\cos\theta \ne 0$).
-/
theorem preimage_planarRadonLinePoint_planarCenteredRect_of_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredRect a b} =
      Set.Icc (planarRectObliqueEntryParam a b θ p) (planarRectObliqueExitParam a b θ p) := by
  change {s : ℝ | planarRadonLinePoint θ p s ∈ planarVerticalBand a} ∩
      {s : ℝ | planarRadonLinePoint θ p s ∈ planarHorizontalBand b} = _
  rw [preimage_planarRadonLinePoint_planarVerticalBand_of_sin_ne_zero hsin,
    preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_ne_zero hcos, Set.Icc_inter_Icc]; rfl

/-- Unconditional oblique open-rectangle line preimage ($\sin\theta \ne 0$, $\cos\theta \ne 0$). -/
theorem preimage_planarRadonLinePoint_planarCenteredOpenRect_of_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredOpenRect a b} =
      Set.Ioo (planarRectObliqueEntryParam a b θ p) (planarRectObliqueExitParam a b θ p) := by
  change {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenVerticalBand a} ∩
      {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenHorizontalBand b} = _
  rw [preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_ne_zero hsin,
    preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_ne_zero hcos, Set.Ioo_inter_Ioo]
  rfl

/-- Axis-parallel closed-rectangle line preimage ($\sin\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarCenteredRect_of_sin_eq_zero {θ : ℝ}
    (hsin : Real.sin θ = 0) (a b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredRect a b} =
      if |p| ≤ a then Set.Icc (-b) b else ∅ := by
  change {s : ℝ | planarRadonLinePoint θ p s ∈ planarVerticalBand a} ∩
      {s : ℝ | planarRadonLinePoint θ p s ∈ planarHorizontalBand b} = _
  rw [preimage_planarRadonLinePoint_planarVerticalBand_of_sin_eq_zero hsin,
    preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_ne_zero
      (cos_ne_zero_of_sin_eq_zero hsin)]
  simp only [hsin, mul_zero, zero_div, abs_cos_eq_one_of_sin_eq_zero hsin, div_one, zero_sub,
    zero_add]; split_ifs <;> simp

/-- Axis-parallel closed-rectangle line preimage ($\cos\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarCenteredRect_of_cos_eq_zero {θ : ℝ}
    (hcos : Real.cos θ = 0) (a b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredRect a b} =
      if |p| ≤ b then Set.Icc (-a) a else ∅ := by
  change {s : ℝ | planarRadonLinePoint θ p s ∈ planarVerticalBand a} ∩
      {s : ℝ | planarRadonLinePoint θ p s ∈ planarHorizontalBand b} = _
  rw [preimage_planarRadonLinePoint_planarVerticalBand_of_sin_ne_zero
      (sin_ne_zero_of_cos_eq_zero hcos),
    preimage_planarRadonLinePoint_planarHorizontalBand_of_cos_eq_zero hcos]
  simp only [hcos, mul_zero, zero_div, abs_sin_eq_one_of_cos_eq_zero hcos, div_one, zero_sub,
    zero_add]; split_ifs <;> simp

/-- Axis-parallel open-rectangle line preimage ($\sin\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarCenteredOpenRect_of_sin_eq_zero {θ : ℝ}
    (hsin : Real.sin θ = 0) (a b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredOpenRect a b} =
      if |p| < a then Set.Ioo (-b) b else ∅ := by
  change {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenVerticalBand a} ∩
      {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenHorizontalBand b} = _
  rw [preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_eq_zero hsin,
    preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_ne_zero
      (cos_ne_zero_of_sin_eq_zero hsin)]
  simp only [hsin, mul_zero, zero_div, abs_cos_eq_one_of_sin_eq_zero hsin, div_one, zero_sub,
    zero_add]; split_ifs <;> simp

/-- Axis-parallel open-rectangle line preimage ($\cos\theta = 0$). -/
theorem preimage_planarRadonLinePoint_planarCenteredOpenRect_of_cos_eq_zero {θ : ℝ}
    (hcos : Real.cos θ = 0) (a b p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredOpenRect a b} =
      if |p| < b then Set.Ioo (-a) a else ∅ := by
  change {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenVerticalBand a} ∩
      {s : ℝ | planarRadonLinePoint θ p s ∈ planarOpenHorizontalBand b} = _
  rw [preimage_planarRadonLinePoint_planarOpenVerticalBand_of_sin_ne_zero
      (sin_ne_zero_of_cos_eq_zero hcos),
    preimage_planarRadonLinePoint_planarOpenHorizontalBand_of_cos_eq_zero hcos]
  simp only [hcos, mul_zero, zero_div, abs_sin_eq_one_of_cos_eq_zero hcos, div_one, zero_sub,
    zero_add]; split_ifs <;> simp

private lemma min_sub_max_eq (u₁ u₂ v₁ v₂ : ℝ) :
    min v₁ v₂ - max u₁ u₂ =
      min (min (v₁ - u₁) (v₂ - u₂)) (min (v₁ - u₂) (v₂ - u₁)) := by
  simp only [min_def, max_def]; split_ifs <;> linarith

private lemma min_add_sub_eq_sub_abs (A X : ℝ) :
    min (A + X) (A - X) = A - |X| := by
  rcases le_total 0 X with hX | hX
  · rw [abs_of_nonneg hX, min_eq_right (by linarith)]
  · rw [abs_of_nonpos hX, sub_neg_eq_add, min_eq_left (by linarith)]

/-- Exact unclamped trapezoidal difference for oblique angles ($\sin\theta \ne 0$,
$\cos\theta \ne 0$). -/
theorem planarRectObliqueExitParam_sub_entryParam {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b p : ℝ) :
    planarRectObliqueExitParam a b θ p - planarRectObliqueEntryParam a b θ p =
      min (min (2 * a / |Real.sin θ|) (2 * b / |Real.cos θ|))
        ((a * |Real.cos θ| + b * |Real.sin θ| - |p|) / (|Real.sin θ| * |Real.cos θ|)) := by
  have habs_sin : |Real.sin θ| ≠ 0 := abs_ne_zero.mpr hsin
  have habs_cos : |Real.cos θ| ≠ 0 := abs_ne_zero.mpr hcos
  rw [planarRectObliqueEntryParam_apply, planarRectObliqueExitParam_apply, min_sub_max_eq]
  have hd1 : (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|) -
      (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|) = 2 * a / |Real.sin θ| := by ring
  have hd2 : (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|) -
      (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|) = 2 * b / |Real.cos θ| := by ring
  have hcenter : p * Real.cos θ / Real.sin θ - (-p * Real.sin θ / Real.cos θ) =
      p / (Real.sin θ * Real.cos θ) := by
    field_simp [hsin, hcos]; linear_combination p * Real.cos_sq_add_sin_sq θ
  have hsum : a / |Real.sin θ| + b / |Real.cos θ| =
      (a * |Real.cos θ| + b * |Real.sin θ|) / (|Real.sin θ| * |Real.cos θ|) := by
    field_simp [habs_sin, habs_cos]
  have hd3 : (p * Real.cos θ / Real.sin θ + a / |Real.sin θ|) -
      (-p * Real.sin θ / Real.cos θ - b / |Real.cos θ|) =
      (a * |Real.cos θ| + b * |Real.sin θ|) / (|Real.sin θ| * |Real.cos θ|) +
        p / (Real.sin θ * Real.cos θ) := by rw [← hsum, ← hcenter]; ring
  have hd4 : (-p * Real.sin θ / Real.cos θ + b / |Real.cos θ|) -
      (p * Real.cos θ / Real.sin θ - a / |Real.sin θ|) =
      (a * |Real.cos θ| + b * |Real.sin θ|) / (|Real.sin θ| * |Real.cos θ|) -
        p / (Real.sin θ * Real.cos θ) := by rw [← hsum, ← hcenter]; ring
  have habs_div : |p / (Real.sin θ * Real.cos θ)| = |p| / (|Real.sin θ| * |Real.cos θ|) := by
    rw [abs_div, abs_mul]
  rw [hd1, hd2, hd3, hd4, min_add_sub_eq_sub_abs, habs_div, ← sub_div]

/-- Directional support equivalence for oblique angles ($\sin\theta \ne 0$, $\cos\theta \ne 0$) and
$a \ge 0$, $b \ge 0$: $s_{\mathrm{in}} \le s_{\mathrm{out}} \iff |p| \le a|\cos\theta| +
b|\sin\theta|$. -/
theorem planarRectObliqueEntryParam_le_exitParam_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (p : ℝ) :
    planarRectObliqueEntryParam a b θ p ≤ planarRectObliqueExitParam a b θ p ↔
      |p| ≤ a * |Real.cos θ| + b * |Real.sin θ| := by
  have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin
  have hcos_pos : 0 < |Real.cos θ| := abs_pos.mpr hcos
  have hprod_pos : 0 < |Real.sin θ| * |Real.cos θ| := mul_pos hsin_pos hcos_pos
  rw [← sub_nonneg, planarRectObliqueExitParam_sub_entryParam hsin hcos a b p, le_min_iff,
    le_min_iff]
  constructor
  · rintro ⟨_, hdiv⟩
    have hmul := mul_nonneg hdiv hprod_pos.le
    rw [div_mul_cancel₀ _ hprod_pos.ne'] at hmul; linarith
  · intro hp
    exact ⟨⟨div_nonneg (by linarith) hsin_pos.le, div_nonneg (by linarith) hcos_pos.le⟩,
      div_nonneg (by linarith) hprod_pos.le⟩

/-- Directional support criterion across all angles ($a \ge 0$, $b \ge 0$): $\gamma_{\theta, p}$
intersects $Q_{a, b}$ iff $|p| \le a|\cos\theta| + b|\sin\theta|$. -/
theorem nonempty_preimage_planarCenteredRect_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredRect a b}.Nonempty ↔
      |p| ≤ a * |Real.cos θ| + b * |Real.sin θ| := by
  by_cases hsin : Real.sin θ = 0
  · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_sin_eq_zero hsin, hsin, abs_zero,
      mul_zero, add_zero, abs_cos_eq_one_of_sin_eq_zero hsin, mul_one]
    split_ifs with hp
    · simp only [Set.nonempty_Icc, hp, iff_true]; linarith
    · simp only [Set.not_nonempty_empty, hp]
  · by_cases hcos : Real.cos θ = 0
    · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_cos_eq_zero hcos, hcos, abs_zero,
        mul_zero, zero_add, abs_sin_eq_one_of_cos_eq_zero hcos, mul_one]
      split_ifs with hp
      · simp only [Set.nonempty_Icc, hp, iff_true]; linarith
      · simp only [Set.not_nonempty_empty, hp]
    · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_ne_zero hsin hcos, Set.nonempty_Icc,
        planarRectObliqueEntryParam_le_exitParam_iff ha hb hsin hcos p]

/-- Empty-slice characterization across all angles ($a \ge 0$, $b \ge 0$). -/
theorem preimage_planarCenteredRect_eq_empty_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (θ p : ℝ) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredRect a b} = ∅ ↔
      a * |Real.cos θ| + b * |Real.sin θ| < |p| := by
  rw [← Set.not_nonempty_iff_eq_empty, nonempty_preimage_planarCenteredRect_iff ha hb θ p, not_le]

private lemma preimage_planarCenteredRect_eq_empty_of_gt_support {a b θ p : ℝ}
    (hp : a * |Real.cos θ| + b * |Real.sin θ| < |p|) :
    {s : ℝ | planarRadonLinePoint θ p s ∈ planarCenteredRect a b} = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  rw [Set.mem_ofPred_eq, mem_planarCenteredRect_iff] at hs
  have hp_eq := ((mem_planarRadonLine_iff θ p (planarRadonLinePoint θ p s)).mp
    (planarRadonLinePoint_mem_planarRadonLine θ p s)).symm
  have h1 := abs_add_le ((planarRadonLinePoint θ p s).1 * Real.cos θ)
    ((planarRadonLinePoint θ p s).2 * Real.sin θ)
  rw [← hp_eq, abs_mul, abs_mul] at h1
  exact not_lt_of_ge (h1.trans (add_le_add (mul_le_mul_of_nonneg_right hs.1 (abs_nonneg _))
    (mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)))) hp

/-- Entry line parameter at which $\gamma_{\theta, t}$ enters `planarCenteredRect a b` ($0$ if
disjoint). -/
noncomputable def planarRectEntryParam (a b θ t : ℝ) : ℝ :=
  if Real.sin θ = 0 then if |t| ≤ a then -b else 0
  else if Real.cos θ = 0 then if |t| ≤ b then -a else 0
  else
    let lo := max (t * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
      (-t * Real.sin θ / Real.cos θ - b / |Real.cos θ|)
    let hi := min (t * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
      (-t * Real.sin θ / Real.cos θ + b / |Real.cos θ|)
    if lo ≤ hi then lo else 0

/-- Definitional unfolding of `MeasureTheory.planarRectEntryParam`. -/
lemma planarRectEntryParam_def (a b θ t : ℝ) :
    planarRectEntryParam a b θ t =
      if Real.sin θ = 0 then if |t| ≤ a then -b else 0
      else if Real.cos θ = 0 then if |t| ≤ b then -a else 0
      else
        let lo := max (t * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
          (-t * Real.sin θ / Real.cos θ - b / |Real.cos θ|)
        let hi := min (t * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
          (-t * Real.sin θ / Real.cos θ + b / |Real.cos θ|)
        if lo ≤ hi then lo else 0 := rfl

/-- Exit line parameter at which $\gamma_{\theta, t}$ exits `planarCenteredRect a b` ($0$ if
disjoint). -/
noncomputable def planarRectExitParam (a b θ t : ℝ) : ℝ :=
  if Real.sin θ = 0 then if |t| ≤ a then b else 0
  else if Real.cos θ = 0 then if |t| ≤ b then a else 0
  else
    let lo := max (t * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
      (-t * Real.sin θ / Real.cos θ - b / |Real.cos θ|)
    let hi := min (t * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
      (-t * Real.sin θ / Real.cos θ + b / |Real.cos θ|)
    if lo ≤ hi then hi else 0

/-- Definitional unfolding of `MeasureTheory.planarRectExitParam`. -/
lemma planarRectExitParam_def (a b θ t : ℝ) :
    planarRectExitParam a b θ t =
      if Real.sin θ = 0 then if |t| ≤ a then b else 0
      else if Real.cos θ = 0 then if |t| ≤ b then a else 0
      else
        let lo := max (t * Real.cos θ / Real.sin θ - a / |Real.sin θ|)
          (-t * Real.sin θ / Real.cos θ - b / |Real.cos θ|)
        let hi := min (t * Real.cos θ / Real.sin θ + a / |Real.sin θ|)
          (-t * Real.sin θ / Real.cos θ + b / |Real.cos θ|)
        if lo ≤ hi then hi else 0 := rfl

/-- At angle $\theta = 0$, `planarRectEntryParam` equals $-b$ for $|t| \le a$ and $0$ otherwise. -/
@[simp, grind =] theorem planarRectEntryParam_zero (a b t : ℝ) :
    planarRectEntryParam a b 0 t = if |t| ≤ a then -b else 0 := by simp [planarRectEntryParam_def]

/-- At angle $\theta = 0$, `planarRectExitParam` equals $b$ for $|t| \le a$ and $0$ otherwise. -/
@[simp, grind =] theorem planarRectExitParam_zero (a b t : ℝ) :
    planarRectExitParam a b 0 t = if |t| ≤ a then b else 0 := by simp [planarRectExitParam_def]

/-- Oblique-angle `if`-formula for `planarRectEntryParam` ($\sin\theta \ne 0$, $\cos\theta \ne 0$).
-/
theorem planarRectEntryParam_of_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0)
    (a b p : ℝ) :
    planarRectEntryParam a b θ p =
      if planarRectObliqueEntryParam a b θ p ≤ planarRectObliqueExitParam a b θ p then
        planarRectObliqueEntryParam a b θ p
      else 0 := by
  rw [planarRectEntryParam_def]
  simp only [hsin, hcos, ↓reduceIte, planarRectObliqueEntryParam_apply,
    planarRectObliqueExitParam_apply]; rfl

/-- Oblique-angle `if`-formula for `planarRectExitParam` ($\sin\theta \ne 0$, $\cos\theta \ne 0$).
-/
theorem planarRectExitParam_of_ne_zero {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0)
    (a b p : ℝ) :
    planarRectExitParam a b θ p =
      if planarRectObliqueEntryParam a b θ p ≤ planarRectObliqueExitParam a b θ p then
        planarRectObliqueExitParam a b θ p
      else 0 := by
  rw [planarRectExitParam_def]
  simp only [hsin, hcos, ↓reduceIte, planarRectObliqueEntryParam_apply,
    planarRectObliqueExitParam_apply]; rfl

/-- `planarRectEntryParam = planarRectObliqueEntryParam` when $\sin\theta \ne 0$,
$\cos\theta \ne 0$, and $s_{\mathrm{in}} \le s_{\mathrm{out}}$. -/
theorem planarRectEntryParam_eq_oblique_of_le {a b θ p : ℝ} (hsin : Real.sin θ ≠ 0)
    (hcos : Real.cos θ ≠ 0)
    (hle : planarRectObliqueEntryParam a b θ p ≤ planarRectObliqueExitParam a b θ p) :
    planarRectEntryParam a b θ p = planarRectObliqueEntryParam a b θ p := by
  rw [planarRectEntryParam_of_ne_zero hsin hcos]; simp only [hle, ↓reduceIte]

/-- `planarRectExitParam = planarRectObliqueExitParam` when $\sin\theta \ne 0$,
$\cos\theta \ne 0$, and $s_{\mathrm{in}} \le s_{\mathrm{out}}$. -/
theorem planarRectExitParam_eq_oblique_of_le {a b θ p : ℝ} (hsin : Real.sin θ ≠ 0)
    (hcos : Real.cos θ ≠ 0)
    (hle : planarRectObliqueEntryParam a b θ p ≤ planarRectObliqueExitParam a b θ p) :
    planarRectExitParam a b θ p = planarRectObliqueExitParam a b θ p := by
  rw [planarRectExitParam_of_ne_zero hsin hcos]; simp only [hle, ↓reduceIte]

/-- `planarRectEntryParam = 0` when $\sin\theta \ne 0$, $\cos\theta \ne 0$, and
$s_{\mathrm{out}} < s_{\mathrm{in}}$. -/
theorem planarRectEntryParam_eq_zero_of_lt_oblique {a b θ p : ℝ} (hsin : Real.sin θ ≠ 0)
    (hcos : Real.cos θ ≠ 0)
    (hlt : planarRectObliqueExitParam a b θ p < planarRectObliqueEntryParam a b θ p) :
    planarRectEntryParam a b θ p = 0 := by
  rw [planarRectEntryParam_of_ne_zero hsin hcos]; simp only [not_le_of_gt hlt, ↓reduceIte]

/-- `planarRectExitParam = 0` when $\sin\theta \ne 0$, $\cos\theta \ne 0$, and
$s_{\mathrm{out}} < s_{\mathrm{in}}$. -/
theorem planarRectExitParam_eq_zero_of_lt_oblique {a b θ p : ℝ} (hsin : Real.sin θ ≠ 0)
    (hcos : Real.cos θ ≠ 0)
    (hlt : planarRectObliqueExitParam a b θ p < planarRectObliqueEntryParam a b θ p) :
    planarRectExitParam a b θ p = 0 := by
  rw [planarRectExitParam_of_ne_zero hsin hcos]; simp only [not_le_of_gt hlt, ↓reduceIte]

/-- Clamped-to-unclamped chord difference ($\sin\theta \ne 0$, $\cos\theta \ne 0$). -/
theorem planarRectExitParam_sub_planarRectEntryParam_eq_max_oblique {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b p : ℝ) :
    planarRectExitParam a b θ p - planarRectEntryParam a b θ p =
      max 0 (planarRectObliqueExitParam a b θ p - planarRectObliqueEntryParam a b θ p) := by
  rw [planarRectEntryParam_of_ne_zero hsin hcos, planarRectExitParam_of_ne_zero hsin hcos]
  split_ifs with hle
  · exact (max_eq_right (sub_nonneg.mpr hle)).symm
  · rw [sub_self]; exact (max_eq_left (by linarith)).symm

/-- Explicit piecewise closed-form chord length for generic angles ($\sin\theta \ne 0$,
$\cos\theta \ne 0$). -/
theorem planarRectExitParam_sub_planarRectEntryParam_of_ne_zero {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b t : ℝ) :
    planarRectExitParam a b θ t - planarRectEntryParam a b θ t =
      max 0
        (min (min (2 * a / |Real.sin θ|) (2 * b / |Real.cos θ|))
          ((a * |Real.cos θ| + b * |Real.sin θ| - |t|) / (|Real.sin θ| * |Real.cos θ|))) := by
  rw [planarRectExitParam_sub_planarRectEntryParam_eq_max_oblique hsin hcos a b t,
    planarRectObliqueExitParam_sub_entryParam hsin hcos a b t]

/-- Ordering `planarRectEntryParam a b θ t ≤ planarRectExitParam a b θ t` ($a, b \ge 0$). -/
theorem planarRectEntryParam_le_planarRectExitParam {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (θ t : ℝ) :
    planarRectEntryParam a b θ t ≤ planarRectExitParam a b θ t := by
  rw [planarRectEntryParam_def, planarRectExitParam_def]; dsimp only; split_ifs <;> linarith

/-- Nonempty slice preimage equals `[planarRectEntryParam, planarRectExitParam]`. -/
theorem preimage_planarRadonLinePoint_planarCenteredRect_of_nonempty {a b θ t : ℝ}
    (hne : {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b}.Nonempty) :
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} =
      Set.Icc (planarRectEntryParam a b θ t) (planarRectExitParam a b θ t) := by
  by_cases hsin : Real.sin θ = 0
  · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_sin_eq_zero hsin] at hne ⊢
    rw [planarRectEntryParam_def, planarRectExitParam_def]; simp only [hsin, ↓reduceIte]
    split_ifs with ht
    · rfl
    · simp only [ht, ↓reduceIte] at hne; exact False.elim (Set.not_nonempty_empty hne)
  · by_cases hcos : Real.cos θ = 0
    · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_cos_eq_zero hcos] at hne ⊢
      rw [planarRectEntryParam_def, planarRectExitParam_def]; simp only [hsin, hcos, ↓reduceIte]
      split_ifs with ht
      · rfl
      · simp only [ht, ↓reduceIte] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_ne_zero hsin hcos] at hne ⊢
      have hle := Set.nonempty_Icc.mp hne
      rw [planarRectEntryParam_eq_oblique_of_le hsin hcos hle,
        planarRectExitParam_eq_oblique_of_le hsin hcos hle]

/-- When the slice preimage is nonempty, $\gamma_{\theta, t}(\mathrm{planarRectEntryParam}) \in
Q_{a, b}$. -/
theorem planarRadonLinePoint_planarRectEntryParam_mem {a b θ t : ℝ}
    (hne : {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b}.Nonempty) :
    planarRadonLinePoint θ t (planarRectEntryParam a b θ t) ∈ planarCenteredRect a b := by
  rcases hne with ⟨s₀, hs₀⟩
  change planarRectEntryParam a b θ t ∈
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b}
  rw [preimage_planarRadonLinePoint_planarCenteredRect_of_nonempty ⟨s₀, hs₀⟩]
  exact ⟨le_rfl, planarRectEntryParam_le_planarRectExitParam
    ((abs_nonneg _).trans hs₀.1) ((abs_nonneg _).trans hs₀.2) θ t⟩

/-- When the slice preimage is nonempty, $\gamma_{\theta, t}(\mathrm{planarRectExitParam}) \in
Q_{a, b}$. -/
theorem planarRadonLinePoint_planarRectExitParam_mem {a b θ t : ℝ}
    (hne : {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b}.Nonempty) :
    planarRadonLinePoint θ t (planarRectExitParam a b θ t) ∈ planarCenteredRect a b := by
  rcases hne with ⟨s₀, hs₀⟩
  change planarRectExitParam a b θ t ∈
    {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b}
  rw [preimage_planarRadonLinePoint_planarCenteredRect_of_nonempty ⟨s₀, hs₀⟩]
  exact ⟨planarRectEntryParam_le_planarRectExitParam
    ((abs_nonneg _).trans hs₀.1) ((abs_nonneg _).trans hs₀.2) θ t, le_rfl⟩

/-- Both `planarRectEntryParam` and `planarRectExitParam` vanish when the line misses $Q_{a, b}$
($a, b \ge 0$). -/
theorem planarRectParams_eq_zero_of_preimage_eq_empty {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {θ t : ℝ} (hemp : {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} = ∅) :
    planarRectEntryParam a b θ t = 0 ∧ planarRectExitParam a b θ t = 0 := by
  by_cases hsin : Real.sin θ = 0
  · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_sin_eq_zero hsin] at hemp
    rw [planarRectEntryParam_def, planarRectExitParam_def]; simp only [hsin, ↓reduceIte]
    split_ifs with ht
    · simp only [ht, ↓reduceIte] at hemp
      have h0 : (0 : ℝ) ∈ Set.Icc (-b) b := ⟨by linarith, hb⟩
      rw [hemp] at h0; exact False.elim h0
    · exact ⟨rfl, rfl⟩
  · by_cases hcos : Real.cos θ = 0
    · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_cos_eq_zero hcos] at hemp
      rw [planarRectEntryParam_def, planarRectExitParam_def]; simp only [hsin, hcos, ↓reduceIte]
      split_ifs with ht
      · simp only [ht, ↓reduceIte] at hemp
        have h0 : (0 : ℝ) ∈ Set.Icc (-a) a := ⟨by linarith, ha⟩
        rw [hemp] at h0; exact False.elim h0
      · exact ⟨rfl, rfl⟩
    · rw [preimage_planarRadonLinePoint_planarCenteredRect_of_ne_zero hsin hcos] at hemp
      have hlt : planarRectObliqueExitParam a b θ t < planarRectObliqueEntryParam a b θ t := by
        by_contra hge
        exact Set.not_nonempty_empty (hemp ▸ Set.nonempty_Icc.mpr (not_lt.mp hge))
      exact ⟨planarRectEntryParam_eq_zero_of_lt_oblique hsin hcos hlt,
        planarRectExitParam_eq_zero_of_lt_oblique hsin hcos hlt⟩

/-- Entry parameter vanishes when the line misses `planarCenteredRect a b` ($a, b \ge 0$). -/
theorem planarRectEntryParam_eq_zero_of_preimage_eq_empty {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {θ t : ℝ} (hemp : {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} = ∅) :
    planarRectEntryParam a b θ t = 0 :=
  (planarRectParams_eq_zero_of_preimage_eq_empty ha hb hemp).1

/-- Exit parameter vanishes when the line misses `planarCenteredRect a b` ($a, b \ge 0$). -/
theorem planarRectExitParam_eq_zero_of_preimage_eq_empty {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {θ t : ℝ} (hemp : {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} = ∅) :
    planarRectExitParam a b θ t = 0 :=
  (planarRectParams_eq_zero_of_preimage_eq_empty ha hb hemp).2

end EntryExitAndRectanglePreimages

section RectangleRadonTransform

private lemma integral_planarRadonTransform_aux {f : ℝ × ℝ → ℝ} (hf : Integrable f volume)
    (θ : ℝ) : (∫ t : ℝ, planarRadonTransform f θ t) = ∫ xy : ℝ × ℝ, f xy := by
  have h := cosineFourierTransform1D_planarRadonTransform hf θ 0
  rw [cosineFourierTransform1D_apply] at h
  simpa only [zero_mul, Real.cos_zero, mul_one] using h

/-- Line-slice Lebesgue integrability of the constant indicator on `planarCenteredRect a b`
($a, b \ge 0$). -/
theorem integrable_planarRadonLinePoint_indicator_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (δ θ t : ℝ) :
    Integrable
      (fun s : ℝ ↦ Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)
        (planarRadonLinePoint θ t s)) volume := by
  have hclosed : IsClosed {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} :=
    (isClosed_planarCenteredRect a b).preimage (continuous_planarRadonLinePoint θ t)
  have hcomp : IsCompact {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} := by
    refine (isCompact_Icc (a := -(a + b)) (b := a + b)).of_isClosed_subset hclosed fun s hs ↦ ?_
    simp only [Set.mem_ofPred_eq, mem_planarCenteredRect_iff, planarRadonLinePoint_fst,
      planarRadonLinePoint_snd] at hs
    have hx_sq : (t * Real.cos θ - s * Real.sin θ) ^ 2 ≤ a ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg ha]; exact hs.1)
    have hy_sq : (t * Real.sin θ + s * Real.cos θ) ^ 2 ≤ b ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg hb]; exact hs.2)
    have hs_sq : s ^ 2 ≤ (a + b) ^ 2 := by
      have hnorm := planarRadonLinePoint_norm_sq θ t s
      nlinarith [sq_nonneg t, mul_nonneg ha hb]
    exact abs_le.mp (by have h := sq_le_sq.mp hs_sq; rwa [abs_of_nonneg (add_nonneg ha hb)] at h)
  change Integrable
    (Set.indicator {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} (fun _ ↦ δ))
    volume
  rw [integrable_indicator_iff hclosed.measurableSet]
  exact integrableOn_const (hs := hcomp.measure_lt_top.ne)

/-- Line-slice Lebesgue integrability of the constant indicator on `planarCenteredOpenRect a b`. -/
theorem integrable_planarRadonLinePoint_indicator_planarCenteredOpenRect (a b δ θ p : ℝ) :
    Integrable
      (fun s : ℝ ↦ Set.indicator (planarCenteredOpenRect a b) (fun _ ↦ δ)
        (planarRadonLinePoint θ p s)) volume := by
  by_cases hsin : Real.sin θ = 0
  · have hpre := preimage_planarRadonLinePoint_planarCenteredOpenRect_of_sin_eq_zero hsin a b p
    split_ifs at hpre with hp
    · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_Ioo δ hpre
    · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_empty δ hpre
  · by_cases hcos : Real.cos θ = 0
    · have hpre := preimage_planarRadonLinePoint_planarCenteredOpenRect_of_cos_eq_zero hcos a b p
      split_ifs at hpre with hp
      · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_Ioo δ hpre
      · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_empty δ hpre
    · exact integrable_planarRadonLinePoint_indicator_of_preimage_eq_Ioo δ
        (preimage_planarRadonLinePoint_planarCenteredOpenRect_of_ne_zero hsin hcos a b p)

/-- Analytical planar Radon transform of the constant indicator on `planarCenteredRect a b`
($a, b \ge 0$). -/
theorem planarRadonTransform_indicator_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (δ θ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ t =
      δ * (planarRectExitParam a b θ t - planarRectEntryParam a b θ t) := by
  rcases Set.eq_empty_or_nonempty
      {s : ℝ | planarRadonLinePoint θ t s ∈ planarCenteredRect a b} with hemp | hne
  · rcases planarRectParams_eq_zero_of_preimage_eq_empty ha hb hemp with ⟨h1, h2⟩
    rw [planarRadonTransform_indicator_of_preimage_eq_empty δ hemp, h1, h2, sub_self, mul_zero]
  · exact planarRadonTransform_indicator_of_preimage_eq_Icc δ
      (preimage_planarRadonLinePoint_planarCenteredRect_of_nonempty hne)
      (planarRectEntryParam_le_planarRectExitParam ha hb θ t)

/-- Vertical axis-parallel Radon branch ($\sin\theta = 0$, $b \ge 0$). -/
theorem planarRadonTransform_indicator_planarCenteredRect_of_sin_eq_zero {b : ℝ} (hb : 0 ≤ b)
    {θ : ℝ} (hsin : Real.sin θ = 0) (a δ p : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ p =
      if |p| ≤ a then 2 * b * δ else 0 := by
  have hpre := preimage_planarRadonLinePoint_planarCenteredRect_of_sin_eq_zero hsin a b p
  split_ifs at hpre ⊢ with hp
  · rw [planarRadonTransform_indicator_of_preimage_eq_Icc δ hpre (by linarith : -b ≤ b)]; ring
  · exact planarRadonTransform_indicator_of_preimage_eq_empty δ hpre

/-- Horizontal axis-parallel Radon branch ($\cos\theta = 0$, $a \ge 0$). -/
theorem planarRadonTransform_indicator_planarCenteredRect_of_cos_eq_zero {a : ℝ} (ha : 0 ≤ a)
    {θ : ℝ} (hcos : Real.cos θ = 0) (b δ p : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ p =
      if |p| ≤ b then 2 * a * δ else 0 := by
  have hpre := preimage_planarRadonLinePoint_planarCenteredRect_of_cos_eq_zero hcos a b p
  split_ifs at hpre ⊢ with hp
  · rw [planarRadonTransform_indicator_of_preimage_eq_Icc δ hpre (by linarith : -a ≤ a)]; ring
  · exact planarRadonTransform_indicator_of_preimage_eq_empty δ hpre

/-- Oblique-angle Radon branch ($\sin\theta \ne 0$, $\cos\theta \ne 0$). -/
theorem planarRadonTransform_indicator_planarCenteredRect_of_oblique {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b δ p : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ p =
      δ * max 0 (planarRectObliqueExitParam a b θ p - planarRectObliqueEntryParam a b θ p) :=
  planarRadonTransform_indicator_of_preimage_eq_Icc_max δ
    (preimage_planarRadonLinePoint_planarCenteredRect_of_ne_zero hsin hcos a b p)

/-- Generic-angle closed-form Radon transform of `planarCenteredRect a b` ($a, b \ge 0$). -/
theorem planarRadonTransform_indicator_planarCenteredRect_of_ne_zero {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (δ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ t =
      δ * max 0
        (min (min (2 * a / |Real.sin θ|) (2 * b / |Real.cos θ|))
          ((a * |Real.cos θ| + b * |Real.sin θ| - |t|) / (|Real.sin θ| * |Real.cos θ|))) := by
  rw [planarRadonTransform_indicator_planarCenteredRect ha hb δ θ t,
    planarRectExitParam_sub_planarRectEntryParam_of_ne_zero hsin hcos a b t]

/-- Outside-support Radon branch ($a|\cos\theta| + b|\sin\theta| < |p|$). -/
theorem planarRadonTransform_indicator_planarCenteredRect_of_gt_support {a b θ p : ℝ}
    (hp : a * |Real.cos θ| + b * |Real.sin θ| < |p|) (δ : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ p = 0 :=
  planarRadonTransform_indicator_of_preimage_eq_empty δ
    (preimage_planarCenteredRect_eq_empty_of_gt_support hp)

/-- Integrating the Radon transform over $t \in \mathbb{R}$ recovers $4 \delta a b$ ($a, b \ge 0$).
-/
theorem integral_planarRadonTransform_indicator_planarCenteredRect {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (δ θ : ℝ) :
    (∫ t : ℝ, planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ t) =
      4 * δ * a * b := by
  rw [integral_planarRadonTransform_aux (integrable_indicator_planarCenteredRect ha hb δ) θ,
    integral_indicator_planarCenteredRect ha hb δ]

/-- Open-rectangle agreement when $\sin\theta \ne 0$ and $\cos\theta \ne 0$. -/
theorem planarRadonTransform_indicator_planarCenteredOpenRect {θ : ℝ}
    (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (a b δ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredOpenRect a b) (fun _ ↦ δ)) θ t =
      planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) θ t := by
  rw [planarRadonTransform_indicator_of_preimage_eq_Ioo_max δ
      (preimage_planarRadonLinePoint_planarCenteredOpenRect_of_ne_zero hsin hcos a b t),
    planarRadonTransform_indicator_planarCenteredRect_of_oblique hsin hcos a b δ t]

/-- Closed-form Radon transform of `planarCenteredOpenRect a b` ($a, b \ge 0$, oblique $\theta$). -/
theorem planarRadonTransform_indicator_planarCenteredOpenRect_eq_mul_sub {a b : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) {θ : ℝ} (hsin : Real.sin θ ≠ 0) (hcos : Real.cos θ ≠ 0) (δ t : ℝ) :
    planarRadonTransform (Set.indicator (planarCenteredOpenRect a b) (fun _ ↦ δ)) θ t =
      δ * (planarRectExitParam a b θ t - planarRectEntryParam a b θ t) := by
  rw [planarRadonTransform_indicator_planarCenteredOpenRect hsin hcos a b δ t,
    planarRadonTransform_indicator_planarCenteredRect ha hb δ θ t]

/-- Sharpness of $\sin\theta \ne 0$ in `planarRadonTransform_indicator_planarCenteredOpenRect`
along $\theta = 0$, $t = a$. -/
theorem planarRadonTransform_indicator_planarCenteredOpenRect_zero_ne {a b δ : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hδ : δ ≠ 0) :
    planarRadonTransform (Set.indicator (planarCenteredOpenRect a b) (fun _ ↦ δ)) 0 a ≠
      planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) 0 a := by
  have hlt : ¬ |a| < a := by rw [abs_of_pos ha]; exact lt_irrefl a
  have hle : |a| ≤ a := by rw [abs_of_pos ha]
  have hpre_open : {s : ℝ | planarRadonLinePoint 0 a s ∈ planarCenteredOpenRect a b} = ∅ := by
    rw [preimage_planarRadonLinePoint_planarCenteredOpenRect_of_sin_eq_zero Real.sin_zero]
    simp only [hlt, ↓reduceIte]
  have hopen :
      planarRadonTransform (Set.indicator (planarCenteredOpenRect a b) (fun _ ↦ δ)) 0 a = 0 :=
    planarRadonTransform_indicator_of_preimage_eq_empty δ hpre_open
  have hclosed :
      planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ)) 0 a =
        2 * b * δ := by
    rw [planarRadonTransform_indicator_planarCenteredRect_of_sin_eq_zero hb.le Real.sin_zero]
    simp only [hle, ↓reduceIte]
  rw [hopen, hclosed]
  exact (mul_ne_zero (mul_ne_zero two_ne_zero hb.ne') hδ).symm

/-- Roto-translated rectangle Radon evaluation under `planarRotoTranslate`. -/
theorem planarRadonTransform_indicator_preimage_planarRotoTranslate_planarCenteredRect
    (a b x₀ y₀ φ δ θ p : ℝ) :
    planarRadonTransform
        (Set.indicator (planarRotoTranslate x₀ y₀ φ ⁻¹' planarCenteredRect a b) (fun _ ↦ δ))
        θ p =
      planarRadonTransform (Set.indicator (planarCenteredRect a b) (fun _ ↦ δ))
        (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) :=
  planarRadonTransform_indicator_preimage_planarRotoTranslate (planarCenteredRect a b) δ x₀ y₀ φ θ p

end RectangleRadonTransform

end MeasureTheory

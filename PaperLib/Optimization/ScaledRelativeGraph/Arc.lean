module

public import PaperLib.Optimization.ScaledRelativeGraph.Classes

/-!
# Complex Arcs and SRG Arc Properties

Right-hand and left-hand complex arcs between a complex number and its conjugate, together with
the right-arc, left-arc, and general arc properties of SRG-full operator classes:

- Right-hand arc `Complex.rightArc` and left-hand arc `Complex.leftArc` between `z` and `conj z`,
  symmetric angle-interval characterization `Complex.mem_rightArc_iff_abs_arg`, endpoint and
  conjugate-symmetry identities, modulus invariance, real-part monotonicity, positive real scaling,
  and inversion `Complex.inv_image_rightArc`.
- Class-level arc predicates `MonotoneOperator.HasRightArcProperty`,
  `MonotoneOperator.HasLeftArcProperty`, and `MonotoneOperator.HasArcProperty` on bundled
  Hilbert-space operator classes.
- Permanence of arc properties under arbitrary intersections, positive real scaling, relational
  inversion (`HasRightArcProperty.classInv`), and negation duality
  (`hasLeftArcProperty_iff_hasRightArcProperty_neg`).
- Arc closure of closed half-planes and real-centered closed disks, right-arc and left-arc
  properties of canonical operator classes (`monotoneClass`, `stronglyMonotoneClass`,
  `cocoerciveClass`, `lipschitzClass`, `averagedClass`, and their negations), and explicit
  separation witnesses.

## Main declarations

- `Complex.rightArc`, `Complex.leftArc`, `Complex.mem_rightArc_iff_abs_arg`,
  `Complex.re_le_of_mem_rightArc`, `Complex.re_le_of_mem_leftArc`, `Complex.inv_image_rightArc`
- `MonotoneOperator.HasRightArcProperty`, `MonotoneOperator.HasLeftArcProperty`,
  `MonotoneOperator.HasArcProperty`
- `MonotoneOperator.HasRightArcProperty.iInter`, `MonotoneOperator.HasRightArcProperty.inter`,
  `MonotoneOperator.HasRightArcProperty.classSmul_pos`,
  `MonotoneOperator.HasRightArcProperty.classInv`,
  `MonotoneOperator.hasLeftArcProperty_iff_hasRightArcProperty_neg`
- `MonotoneOperator.rightArc_subset_re_ge`, `MonotoneOperator.rightArc_subset_closedBall`,
  `MonotoneOperator.leftArc_subset_re_le`, `MonotoneOperator.leftArc_subset_closedBall`
- `MonotoneOperator.hasRightArcProperty_monotoneClass`,
  `MonotoneOperator.hasRightArcProperty_stronglyMonotoneClass`,
  `MonotoneOperator.hasRightArcProperty_cocoerciveClass`,
  `MonotoneOperator.hasRightArcProperty_lipschitzClass`,
  `MonotoneOperator.hasRightArcProperty_averagedClass`,
  `MonotoneOperator.hasLeftArcProperty_neg_monotoneClass`,
  `MonotoneOperator.hasLeftArcProperty_neg_cocoerciveClass`
- `MonotoneOperator.not_hasLeftArcProperty_monotoneClass`,
  `MonotoneOperator.not_hasLeftArcProperty_averagedClass`,
  `MonotoneOperator.not_hasRightArcProperty_neg_monotoneClass`,
  `MonotoneOperator.exists_isSRGFull_not_hasArcProperty`

## References

* Ernest K. Ryu, Robert Hannah, Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via
  2D Euclidean Geometry*, arXiv:1902.09788 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Set
open scoped Real

/-! ### Right-Hand and Left-Hand Complex Arcs -/

namespace Complex

/-- Right-hand circular arc `Arc⁺(z, conj z) = {‖z‖ exp(i (1 - 2 t) arg z) | t ∈ [0, 1]}`
connecting `z` and `conj z` across the right-hand side of the origin. -/
noncomputable def rightArc (z : ℂ) : Set ℂ :=
  {w | ∃ t ∈ Set.Icc (0 : ℝ) 1,
    w = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - 2 * t) * Complex.arg z : ℝ) * Complex.I)}

theorem rightArc_def (z : ℂ) : rightArc z =
    {w | ∃ t ∈ Set.Icc (0 : ℝ) 1,
      w = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - 2 * t) * Complex.arg z : ℝ) * Complex.I)} := rfl

@[simp, grind =] theorem mem_rightArc_iff {z w : ℂ} :
    w ∈ rightArc z ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      w = ((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - 2 * t) * Complex.arg z : ℝ) * Complex.I) := Iff.rfl

/-- Left-hand circular arc `Arc⁻(z, conj z) = -Arc⁺(-z, -conj z)` connecting `z` and `conj z`
across the left-hand side of the origin. -/
noncomputable def leftArc (z : ℂ) : Set ℂ := Neg.neg '' rightArc (-z)

theorem leftArc_def (z : ℂ) : leftArc z = Neg.neg '' rightArc (-z) := rfl

theorem leftArc_eq_neg_rightArc_neg (z : ℂ) : leftArc z = Neg.neg '' rightArc (-z) := rfl

@[simp, grind =] theorem mem_leftArc_iff {z w : ℂ} :
    w ∈ leftArc z ↔ -w ∈ rightArc (-z) := by
  simp only [leftArc_def, Set.mem_image, neg_eq_iff_eq_neg, exists_eq_right]

/-- Symmetric angle-interval characterization `Arc⁺(z, conj z) = {‖z‖ exp(i s) | |s| ≤ |arg z|}`. -/
theorem mem_rightArc_iff_abs_arg {z w : ℂ} :
    w ∈ rightArc z ↔ ∃ s ∈ Set.Icc (-|Complex.arg z|) |Complex.arg z|,
      w = ((‖z‖ : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := by
  rw [mem_rightArc_iff]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨(1 - 2 * t) * Complex.arg z, abs_le.mp ?_, rfl⟩
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)
  · rintro ⟨s, hs, rfl⟩
    have habs : |s| ≤ |Complex.arg z| := abs_le.mpr hs
    rcases eq_or_ne (Complex.arg z) 0 with h0 | hne
    · rw [h0, abs_zero] at habs
      have hs0 : s = 0 := abs_nonpos_iff.mp habs
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hs0, h0]⟩
    · have hdiv : -1 ≤ s / Complex.arg z ∧ s / Complex.arg z ≤ 1 := by
        refine abs_le.mp ?_
        rw [abs_div]
        exact (div_le_one (abs_pos.mpr hne)).mpr habs
      have hs_eq : s = (1 - 2 * ((1 - s / Complex.arg z) / 2)) * Complex.arg z := by
        field_simp [hne]; ring
      refine ⟨(1 - s / Complex.arg z) / 2, ⟨by linarith, by linarith⟩, ?_⟩
      conv_lhs => rw [hs_eq]

@[simp] theorem rightArc_zero : rightArc 0 = {0} := by
  ext w; simp only [mem_rightArc_iff, norm_zero, ofReal_zero, zero_mul, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, hw⟩ ↦ hw, fun hw ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, hw⟩⟩

@[simp] theorem leftArc_zero : leftArc 0 = {0} := by
  rw [leftArc_def, neg_zero, rightArc_zero, Set.image_singleton, neg_zero]

/-- `z` belongs to `rightArc z` (`t = 0`). -/
theorem self_mem_rightArc (z : ℂ) : z ∈ rightArc z :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩

/-- `‖z‖` belongs to `rightArc z` (`t = 1 / 2`). -/
theorem norm_mem_rightArc (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ∈ rightArc z :=
  ⟨1 / 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

/-- Membership in `rightArc z` is invariant under complex conjugation. -/
theorem conj_mem_rightArc_iff {z w : ℂ} : conj w ∈ rightArc z ↔ w ∈ rightArc z := by
  suffices h : ∀ q : ℂ, q ∈ rightArc z → conj q ∈ rightArc z from
    ⟨fun hq ↦ by simpa using h _ hq, h w⟩
  rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hexp : (((1 - 2 * (1 - t)) * Complex.arg z : ℝ) : ℂ) * Complex.I =
      conj ((((1 - 2 * t) * Complex.arg z : ℝ) : ℂ) * Complex.I) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    push_cast; ring
  exact ⟨1 - t, ⟨by linarith, by linarith⟩, by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← hexp]⟩

/-- `conj z` belongs to `rightArc z` (`t = 1`). -/
theorem conj_mem_rightArc (z : ℂ) : conj z ∈ rightArc z :=
  conj_mem_rightArc_iff.mpr (self_mem_rightArc z)

/-- Conjugate symmetry of `rightArc z`. -/
@[simp] theorem conjSet_rightArc (z : ℂ) : conjSet (rightArc z) = rightArc z := by
  ext w; rw [mem_conjSet_iff, conj_mem_rightArc_iff]

/-- Every point on `rightArc z` has norm `‖z‖`. -/
theorem norm_eq_of_mem_rightArc {z w : ℂ} (hw : w ∈ rightArc z) : ‖w‖ = ‖z‖ := by
  obtain ⟨t, _, rfl⟩ := hw
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Every point `w ∈ rightArc z` satisfies `z.re ≤ w.re`. -/
theorem re_le_of_mem_rightArc {z w : ℂ} (hw : w ∈ rightArc z) : z.re ≤ w.re := by
  obtain ⟨s, hs, rfl⟩ := mem_rightArc_iff_abs_arg.mp hw
  have hw_re : (((‖z‖ : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)).re = ‖z‖ * Real.cos s := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]
    ring
  rw [hw_re, ← Complex.norm_mul_cos_arg z]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
  rw [← Real.cos_abs (Complex.arg z), ← Real.cos_abs s]
  exact Real.antitoneOn_cos ⟨abs_nonneg s, (abs_le.mpr hs).trans (Complex.abs_arg_le_pi z)⟩
    ⟨abs_nonneg _, Complex.abs_arg_le_pi z⟩ (abs_le.mpr hs)

/-- Negating `leftArc z` recovers `rightArc (-z)`. -/
theorem rightArc_neg_eq (z : ℂ) : rightArc (-z) = Neg.neg '' leftArc z := by ext w; simp

/-- `z` belongs to `leftArc z`. -/
theorem self_mem_leftArc (z : ℂ) : z ∈ leftArc z :=
  mem_leftArc_iff.mpr (self_mem_rightArc (-z))

/-- `-‖z‖` belongs to `leftArc z`. -/
theorem neg_norm_mem_leftArc (z : ℂ) : -((‖z‖ : ℝ) : ℂ) ∈ leftArc z :=
  mem_leftArc_iff.mpr (by rw [neg_neg, ← norm_neg]; exact norm_mem_rightArc (-z))

/-- Membership in `leftArc z` is invariant under complex conjugation. -/
theorem conj_mem_leftArc_iff {z w : ℂ} : conj w ∈ leftArc z ↔ w ∈ leftArc z := by
  rw [mem_leftArc_iff, ← map_neg, conj_mem_rightArc_iff, ← mem_leftArc_iff]

/-- `conj z` belongs to `leftArc z`. -/
theorem conj_mem_leftArc (z : ℂ) : conj z ∈ leftArc z :=
  conj_mem_leftArc_iff.mpr (self_mem_leftArc z)

/-- Conjugate symmetry of `leftArc z`. -/
@[simp] theorem conjSet_leftArc (z : ℂ) : conjSet (leftArc z) = leftArc z := by
  ext w; rw [mem_conjSet_iff, conj_mem_leftArc_iff]

/-- Every point on `leftArc z` has norm `‖z‖`. -/
theorem norm_eq_of_mem_leftArc {z w : ℂ} (hw : w ∈ leftArc z) : ‖w‖ = ‖z‖ := by
  have h := norm_eq_of_mem_rightArc (mem_leftArc_iff.mp hw)
  rwa [norm_neg, norm_neg] at h

/-- Every point `w ∈ leftArc z` satisfies `w.re ≤ z.re`. -/
theorem re_le_of_mem_leftArc {z w : ℂ} (hw : w ∈ leftArc z) : w.re ≤ z.re := by
  have h := re_le_of_mem_rightArc (mem_leftArc_iff.mp hw)
  simpa using h

/-- Positive real scaling commutes with `rightArc`. -/
theorem rightArc_smul_pos {α : ℝ} (hα : 0 < α) (z : ℂ) :
    rightArc (α • z) = (α • ·) '' rightArc z := by
  have harg : Complex.arg (α • z) = Complex.arg z := by
    rw [Complex.real_smul]; exact Complex.arg_ofReal_mul hα z
  have hnorm : ‖α • z‖ = α * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg hα.le]
  ext w; simp only [mem_rightArc_iff, Set.mem_image, harg, hnorm]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨((‖z‖ : ℝ) : ℂ) * Complex.exp (((1 - 2 * t) * Complex.arg z : ℝ) * Complex.I),
      ⟨t, ht, rfl⟩, ?_⟩
    rw [Complex.real_smul]; push_cast; ring
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨t, ht, ?_⟩
    rw [Complex.real_smul]; push_cast; ring

/-- Positive real scaling commutes with `leftArc`. -/
theorem leftArc_smul_pos {α : ℝ} (hα : 0 < α) (z : ℂ) :
    leftArc (α • z) = (α • ·) '' leftArc z := by
  ext w; simp only [mem_leftArc_iff, Set.mem_image]
  rw [← smul_neg, rightArc_smul_pos hα (-z)]
  simp only [Set.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    exact ⟨-u, by simpa using hu, by rw [smul_neg, heq, neg_neg]⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨-u, hu, smul_neg α u⟩

/-- Complex inversion maps `rightArc z` onto `rightArc z⁻¹` for every `z : ℂ` (including `z = 0`
via `0⁻¹ = 0`). -/
theorem inv_image_rightArc (z : ℂ) : Inv.inv '' rightArc z = rightArc z⁻¹ := by
  ext w; simp only [Set.mem_image, mem_rightArc_iff_abs_arg, Complex.abs_arg_inv, norm_inv]
  constructor
  · rintro ⟨_, ⟨s, ⟨hs1, hs2⟩, rfl⟩, rfl⟩
    refine ⟨-s, ⟨by linarith, by linarith⟩, ?_⟩
    rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
    refine ⟨((‖z‖ : ℝ) : ℂ) * Complex.exp (((-s : ℝ) : ℂ) * Complex.I),
      ⟨-s, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
    rw [mul_inv, Complex.ofReal_inv, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul, neg_neg]

end Complex

/-! ### SRG Arc Properties and Calculus -/

namespace MonotoneOperator

universe u

/-- An operator class `𝒜` satisfies the *right-arc property* if it is SRG-full and
`Complex.rightArc z ⊆ finiteClassSRG 𝒜` for every `z ∈ finiteClassSRG 𝒜`. -/
def HasRightArcProperty (𝒜 : Set HilbertOperator.{u}) : Prop :=
  IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, Complex.rightArc z ⊆ finiteClassSRG 𝒜

theorem hasRightArcProperty_def (𝒜 : Set HilbertOperator.{u}) :
    HasRightArcProperty 𝒜 =
      (IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, Complex.rightArc z ⊆ finiteClassSRG 𝒜) := rfl

@[simp, grind =] theorem hasRightArcProperty_iff {𝒜 : Set HilbertOperator.{u}} :
    HasRightArcProperty 𝒜 ↔
      IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, Complex.rightArc z ⊆ finiteClassSRG 𝒜 := Iff.rfl

/-- An operator class `𝒜` satisfies the *left-arc property* if it is SRG-full and
`Complex.leftArc z ⊆ finiteClassSRG 𝒜` for every `z ∈ finiteClassSRG 𝒜`. -/
def HasLeftArcProperty (𝒜 : Set HilbertOperator.{u}) : Prop :=
  IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, Complex.leftArc z ⊆ finiteClassSRG 𝒜

theorem hasLeftArcProperty_def (𝒜 : Set HilbertOperator.{u}) :
    HasLeftArcProperty 𝒜 =
      (IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, Complex.leftArc z ⊆ finiteClassSRG 𝒜) := rfl

@[simp, grind =] theorem hasLeftArcProperty_iff {𝒜 : Set HilbertOperator.{u}} :
    HasLeftArcProperty 𝒜 ↔
      IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, Complex.leftArc z ⊆ finiteClassSRG 𝒜 := Iff.rfl

/-- An operator class `𝒜` satisfies *an arc property* if it satisfies either the right-arc
property or the left-arc property. -/
def HasArcProperty (𝒜 : Set HilbertOperator.{u}) : Prop :=
  HasRightArcProperty 𝒜 ∨ HasLeftArcProperty 𝒜

theorem hasArcProperty_def (𝒜 : Set HilbertOperator.{u}) :
    HasArcProperty 𝒜 = (HasRightArcProperty 𝒜 ∨ HasLeftArcProperty 𝒜) := rfl

@[simp, grind =] theorem hasArcProperty_iff {𝒜 : Set HilbertOperator.{u}} :
    HasArcProperty 𝒜 ↔ HasRightArcProperty 𝒜 ∨ HasLeftArcProperty 𝒜 := Iff.rfl

theorem HasRightArcProperty.isSRGFull {𝒜 : Set HilbertOperator.{u}} (h : HasRightArcProperty 𝒜) :
    IsSRGFull 𝒜 := h.1

theorem HasLeftArcProperty.isSRGFull {𝒜 : Set HilbertOperator.{u}} (h : HasLeftArcProperty 𝒜) :
    IsSRGFull 𝒜 := h.1

theorem HasArcProperty.isSRGFull {𝒜 : Set HilbertOperator.{u}} (h : HasArcProperty 𝒜) :
    IsSRGFull 𝒜 := h.elim (·.1) (·.1)

theorem HasRightArcProperty.hasArcProperty {𝒜 : Set HilbertOperator.{u}}
    (h : HasRightArcProperty 𝒜) : HasArcProperty 𝒜 := Or.inl h

theorem HasLeftArcProperty.hasArcProperty {𝒜 : Set HilbertOperator.{u}}
    (h : HasLeftArcProperty 𝒜) : HasArcProperty 𝒜 := Or.inr h

/-- Arbitrary intersections preserve `HasRightArcProperty`. -/
theorem HasRightArcProperty.iInter {ι : Type*} {𝒜 : ι → Set HilbertOperator.{u}}
    (h : ∀ i, HasRightArcProperty (𝒜 i)) : HasRightArcProperty (⋂ i, 𝒜 i) := by
  refine ⟨isSRGFull_iInter fun i ↦ (h i).1, ?_⟩
  rw [finiteClassSRG_iInter_of_isSRGFull fun i ↦ (h i).1]
  exact fun z hz w hw ↦ Set.mem_iInter.mpr fun i ↦ (h i).2 z (Set.mem_iInter.mp hz i) hw

/-- Binary intersections preserve `HasRightArcProperty`. -/
theorem HasRightArcProperty.inter {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : HasRightArcProperty 𝒜) (hℬ : HasRightArcProperty ℬ) : HasRightArcProperty (𝒜 ∩ ℬ) :=
  ⟨isSRGFull_inter h𝒜.1 hℬ.1, by
    rw [finiteClassSRG_inter_of_isSRGFull h𝒜.1 hℬ.1]
    exact fun z hz w hw ↦ ⟨h𝒜.2 z hz.1 hw, hℬ.2 z hz.2 hw⟩⟩

/-- Arbitrary intersections preserve `HasLeftArcProperty`. -/
theorem HasLeftArcProperty.iInter {ι : Type*} {𝒜 : ι → Set HilbertOperator.{u}}
    (h : ∀ i, HasLeftArcProperty (𝒜 i)) : HasLeftArcProperty (⋂ i, 𝒜 i) := by
  refine ⟨isSRGFull_iInter fun i ↦ (h i).1, ?_⟩
  rw [finiteClassSRG_iInter_of_isSRGFull fun i ↦ (h i).1]
  exact fun z hz w hw ↦ Set.mem_iInter.mpr fun i ↦ (h i).2 z (Set.mem_iInter.mp hz i) hw

/-- Binary intersections preserve `HasLeftArcProperty`. -/
theorem HasLeftArcProperty.inter {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : HasLeftArcProperty 𝒜) (hℬ : HasLeftArcProperty ℬ) : HasLeftArcProperty (𝒜 ∩ ℬ) :=
  ⟨isSRGFull_inter h𝒜.1 hℬ.1, by
    rw [finiteClassSRG_inter_of_isSRGFull h𝒜.1 hℬ.1]
    exact fun z hz w hw ↦ ⟨h𝒜.2 z hz.1 hw, hℬ.2 z hz.2 hw⟩⟩

/-- Positive real scaling preserves `HasRightArcProperty`. -/
theorem HasRightArcProperty.classSmul_pos {α : ℝ} (hα : 0 < α) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : HasRightArcProperty 𝒜) : HasRightArcProperty (classSmul α 𝒜) := by
  refine ⟨h𝒜.1.classSmul hα.ne', ?_⟩
  rw [finiteClassSRG_classSmul hα.ne']
  rintro _ ⟨z, hz, rfl⟩
  rw [Complex.rightArc_smul_pos hα]
  exact Set.image_mono (h𝒜.2 z hz)

/-- Positive real scaling preserves `HasLeftArcProperty`. -/
theorem HasLeftArcProperty.classSmul_pos {α : ℝ} (hα : 0 < α) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : HasLeftArcProperty 𝒜) : HasLeftArcProperty (classSmul α 𝒜) := by
  refine ⟨h𝒜.1.classSmul hα.ne', ?_⟩
  rw [finiteClassSRG_classSmul hα.ne']
  rintro _ ⟨z, hz, rfl⟩
  rw [Complex.leftArc_smul_pos hα]
  exact Set.image_mono (h𝒜.2 z hz)

/-- Positive real scaling preserves `HasArcProperty`. -/
theorem HasArcProperty.classSmul_pos {α : ℝ} (hα : 0 < α) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : HasArcProperty 𝒜) : HasArcProperty (classSmul α 𝒜) :=
  h𝒜.elim (fun h ↦ Or.inl (h.classSmul_pos hα)) (fun h ↦ Or.inr (h.classSmul_pos hα))

/-- Relational inversion `classInv` preserves `HasRightArcProperty`. -/
theorem HasRightArcProperty.classInv {𝒜 : Set HilbertOperator.{u}} (h𝒜 : HasRightArcProperty 𝒜) :
    HasRightArcProperty (MonotoneOperator.classInv 𝒜) := by
  refine ⟨h𝒜.1.classInv, fun u hu w hw ↦ ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · rw [Complex.rightArc_zero, Set.mem_singleton_iff] at hw; rwa [hw]
  · have hu_inv : u⁻¹ ∈ finiteClassSRG 𝒜 := by
      change ((u : ℂ) : OnePoint ℂ) ∈ classSRG (MonotoneOperator.classInv 𝒜) at hu
      rwa [classSRG_classInv, OnePoint.mem_invSet_iff, OnePoint.extInv_coe_of_ne_zero hu0] at hu
    have hw_arc : w ∈ Inv.inv '' Complex.rightArc u⁻¹ := by
      rwa [Complex.inv_image_rightArc, inv_inv]
    obtain ⟨v, hv, rfl⟩ := hw_arc
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (by
      rw [Complex.norm_eq_of_mem_rightArc hv, norm_inv]
      exact inv_ne_zero (norm_ne_zero_iff.mpr hu0))
    have hv_mem : v ∈ finiteClassSRG 𝒜 := h𝒜.2 u⁻¹ hu_inv hv
    change ((v⁻¹ : ℂ) : OnePoint ℂ) ∈ classSRG (MonotoneOperator.classInv 𝒜)
    rw [classSRG_classInv, OnePoint.mem_invSet_iff,
      OnePoint.extInv_coe_of_ne_zero (inv_ne_zero hv_ne), inv_inv]
    exact hv_mem

/-- Negation duality: `𝒜` satisfies the left-arc property iff `-𝒜 = classSmul (-1) 𝒜` satisfies
the right-arc property. -/
theorem hasLeftArcProperty_iff_hasRightArcProperty_neg {𝒜 : Set HilbertOperator.{u}} :
    HasLeftArcProperty 𝒜 ↔ HasRightArcProperty (classSmul (-1) 𝒜) := by
  have hneg : (-1 : ℝ) ≠ 0 := by norm_num
  have hinv : classSmul (-1) (classSmul (-1) 𝒜) = 𝒜 := by
    rw [classSmul_smul]; norm_num
  have hfin : ∀ z : ℂ, z ∈ finiteClassSRG (classSmul (-1) 𝒜) ↔ -z ∈ finiteClassSRG 𝒜 := by
    intro z; rw [finiteClassSRG_classSmul hneg]; simp [neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨hfull, harc⟩
    refine ⟨hfull.classSmul hneg, fun u hu w hw ↦ (hfin w).mpr ?_⟩
    exact harc (-u) ((hfin u).mp hu) (Complex.mem_leftArc_iff.mpr (by simpa using hw))
  · rintro ⟨hfull, harc⟩
    refine ⟨by simpa [hinv] using hfull.classSmul hneg, fun z hz w hw ↦ ?_⟩
    have hw' : -w ∈ finiteClassSRG (classSmul (-1) 𝒜) :=
      harc (-z) ((hfin (-z)).mpr (by simpa using hz)) (Complex.mem_leftArc_iff.mp hw)
    simpa using (hfin (-w)).mp hw'

/-- Dual negation equivalence: `𝒜` satisfies the right-arc property iff `-𝒜` satisfies the
left-arc property. -/
theorem hasRightArcProperty_iff_hasLeftArcProperty_neg {𝒜 : Set HilbertOperator.{u}} :
    HasRightArcProperty 𝒜 ↔ HasLeftArcProperty (classSmul (-1) 𝒜) := by
  rw [hasLeftArcProperty_iff_hasRightArcProperty_neg, classSmul_smul]; norm_num

/-- Negation preserves `HasArcProperty`. -/
theorem hasArcProperty_neg_iff {𝒜 : Set HilbertOperator.{u}} :
    HasArcProperty (classSmul (-1) 𝒜) ↔ HasArcProperty 𝒜 := by
  rw [hasArcProperty_iff, hasArcProperty_iff, ← hasLeftArcProperty_iff_hasRightArcProperty_neg,
    ← hasRightArcProperty_iff_hasLeftArcProperty_neg, or_comm]

/-! ### Closed Half-Planes, Real-Centered Disks, and Canonical Classes -/

/-- Closed right half-planes `{w ∈ ℂ | μ ≤ w.re}` are closed under `Complex.rightArc`. -/
theorem rightArc_subset_re_ge {z : ℂ} {μ : ℝ} (hz : μ ≤ z.re) :
    Complex.rightArc z ⊆ {w : ℂ | μ ≤ w.re} :=
  fun _ hw ↦ hz.trans (Complex.re_le_of_mem_rightArc hw)

/-- Closed left half-planes `{w ∈ ℂ | w.re ≤ μ}` are closed under `Complex.leftArc`. -/
theorem leftArc_subset_re_le {z : ℂ} {μ : ℝ} (hz : z.re ≤ μ) :
    Complex.leftArc z ⊆ {w : ℂ | w.re ≤ μ} :=
  fun _ hw ↦ (Complex.re_le_of_mem_leftArc hw).trans hz

private lemma norm_sub_ofReal_sq (q : ℂ) (c : ℝ) :
    ‖q - (c : ℂ)‖ ^ 2 = ‖q‖ ^ 2 - 2 * c * q.re + c ^ 2 := by
  have h1 : ‖q - (c : ℂ)‖ ^ 2 = (q.re - c) * (q.re - c) + q.im * q.im := by
    simpa [Complex.normSq_apply] using (Complex.normSq_eq_norm_sq (q - (c : ℂ))).symm
  have h2 : ‖q‖ ^ 2 = q.re * q.re + q.im * q.im := by
    simpa [Complex.normSq_apply] using (Complex.normSq_eq_norm_sq q).symm
  linarith

/-- Every closed disk `Metric.closedBall (c : ℂ) R` centered on `[0, ∞)` is closed under
`Complex.rightArc`. -/
theorem rightArc_subset_closedBall {z : ℂ} {c R : ℝ} (hc : 0 ≤ c)
    (hz : z ∈ Metric.closedBall (c : ℂ) R) :
    Complex.rightArc z ⊆ Metric.closedBall (c : ℂ) R := by
  intro w hw
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  have hR : 0 ≤ R := (norm_nonneg _).trans hz
  refine (sq_le_sq₀ (norm_nonneg _) hR).mp ?_
  have hsq : ‖z - (c : ℂ)‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hnw : ‖w‖ = ‖z‖ := Complex.norm_eq_of_mem_rightArc hw
  have hre : z.re ≤ w.re := Complex.re_le_of_mem_rightArc hw
  rw [norm_sub_ofReal_sq w c, hnw]
  nlinarith [norm_sub_ofReal_sq z c]

/-- Every closed disk `Metric.closedBall (c : ℂ) R` centered on `(-∞, 0]` is closed under
`Complex.leftArc`. -/
theorem leftArc_subset_closedBall {z : ℂ} {c R : ℝ} (hc : c ≤ 0)
    (hz : z ∈ Metric.closedBall (c : ℂ) R) :
    Complex.leftArc z ⊆ Metric.closedBall (c : ℂ) R := by
  have hneg_norm : ∀ q : ℂ, ‖-q - ((-c : ℝ) : ℂ)‖ = ‖q - (c : ℂ)‖ := fun q ↦ by
    rw [← norm_neg]; congr 1; push_cast; ring
  intro w hw
  have hz' : -z ∈ Metric.closedBall ((-c : ℝ) : ℂ) R := by
    rw [Metric.mem_closedBall, dist_eq_norm, hneg_norm]
    rwa [Metric.mem_closedBall, dist_eq_norm] at hz
  have hw' := rightArc_subset_closedBall (neg_nonneg.mpr hc) hz' (Complex.mem_leftArc_iff.mp hw)
  rw [Metric.mem_closedBall, dist_eq_norm, hneg_norm] at hw'
  rwa [Metric.mem_closedBall, dist_eq_norm]

/-- Sufficient criterion for `HasRightArcProperty` when `finiteClassSRG 𝒜` is a closed disk
centered on `[0, ∞)`. -/
theorem hasRightArcProperty_of_finiteClassSRG_eq_closedBall {𝒜 : Set HilbertOperator.{u}}
    {c R : ℝ} (hfull : IsSRGFull 𝒜) (hc : 0 ≤ c)
    (hfin : finiteClassSRG 𝒜 = Metric.closedBall (c : ℂ) R) : HasRightArcProperty 𝒜 :=
  ⟨hfull, by rw [hfin]; exact fun _ hz ↦ rightArc_subset_closedBall hc hz⟩

/-- Sufficient criterion for `HasLeftArcProperty` when `finiteClassSRG 𝒜` is a closed disk
centered on `(-∞, 0]`. -/
theorem hasLeftArcProperty_of_finiteClassSRG_eq_closedBall {𝒜 : Set HilbertOperator.{u}}
    {c R : ℝ} (hfull : IsSRGFull 𝒜) (hc : c ≤ 0)
    (hfin : finiteClassSRG 𝒜 = Metric.closedBall (c : ℂ) R) : HasLeftArcProperty 𝒜 :=
  ⟨hfull, by rw [hfin]; exact fun _ hz ↦ leftArc_subset_closedBall hc hz⟩

/-- Any SRG-full class whose `finiteClassSRG` is a closed disk centered on the real axis satisfies
`HasArcProperty`. -/
theorem hasArcProperty_of_finiteClassSRG_eq_closedBall {𝒜 : Set HilbertOperator.{u}} {c R : ℝ}
    (hfull : IsSRGFull 𝒜) (hfin : finiteClassSRG 𝒜 = Metric.closedBall (c : ℂ) R) :
    HasArcProperty 𝒜 :=
  (le_total 0 c).elim
    (fun hc ↦ Or.inl (hasRightArcProperty_of_finiteClassSRG_eq_closedBall hfull hc hfin))
    (fun hc ↦ Or.inr (hasLeftArcProperty_of_finiteClassSRG_eq_closedBall hfull hc hfin))

/-- `stronglyMonotoneClass μ` satisfies the right-arc property for every `μ : ℝ`. -/
theorem hasRightArcProperty_stronglyMonotoneClass (μ : ℝ) :
    HasRightArcProperty (stronglyMonotoneClass.{u} μ) :=
  ⟨isSRGFull_stronglyMonotoneClass μ, by
    rw [finiteClassSRG_stronglyMonotoneClass]; exact fun _ hz ↦ rightArc_subset_re_ge hz⟩

/-- `monotoneClass` satisfies the right-arc property. -/
theorem hasRightArcProperty_monotoneClass : HasRightArcProperty monotoneClass.{u} := by
  rw [← stronglyMonotoneClass_zero]; exact hasRightArcProperty_stronglyMonotoneClass 0

/-- `cocoerciveClass β` satisfies the right-arc property for every `0 < β`. -/
theorem hasRightArcProperty_cocoerciveClass {β : ℝ} (hβ : 0 < β) :
    HasRightArcProperty (cocoerciveClass.{u} β) :=
  hasRightArcProperty_of_finiteClassSRG_eq_closedBall (isSRGFull_cocoerciveClass hβ)
    (by positivity) (finiteClassSRG_cocoerciveClass hβ)

/-- `lipschitzClass L` satisfies the right-arc property for every `0 ≤ L`. -/
theorem hasRightArcProperty_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    HasRightArcProperty (lipschitzClass.{u} L) :=
  hasRightArcProperty_of_finiteClassSRG_eq_closedBall (isSRGFull_lipschitzClass hL) le_rfl
    (by simpa using finiteClassSRG_lipschitzClass hL)

/-- `averagedClass θ` satisfies the right-arc property for every `θ ∈ (0, 1)`. -/
theorem hasRightArcProperty_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    HasRightArcProperty (averagedClass.{u} θ) :=
  hasRightArcProperty_of_finiteClassSRG_eq_closedBall (isSRGFull_averagedClass hθ)
    (sub_nonneg.mpr hθ.2.le) (finiteClassSRG_averagedClass hθ)

/-- `-monotoneClass = classSmul (-1) monotoneClass` satisfies the left-arc property. -/
theorem hasLeftArcProperty_neg_monotoneClass :
    HasLeftArcProperty (classSmul (-1) monotoneClass.{u}) :=
  hasRightArcProperty_iff_hasLeftArcProperty_neg.mp hasRightArcProperty_monotoneClass

/-- `-cocoerciveClass β = classSmul (-1) (cocoerciveClass β)` satisfies the left-arc property for
`0 < β`. -/
theorem hasLeftArcProperty_neg_cocoerciveClass {β : ℝ} (hβ : 0 < β) :
    HasLeftArcProperty (classSmul (-1) (cocoerciveClass.{u} β)) :=
  hasRightArcProperty_iff_hasLeftArcProperty_neg.mp (hasRightArcProperty_cocoerciveClass hβ)

/-- `-averagedClass θ = classSmul (-1) (averagedClass θ)` satisfies the left-arc property for
`θ ∈ (0, 1)`. -/
theorem hasLeftArcProperty_neg_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    HasLeftArcProperty (classSmul (-1) (averagedClass.{u} θ)) :=
  hasRightArcProperty_iff_hasLeftArcProperty_neg.mp (hasRightArcProperty_averagedClass hθ)

/-! ### Arc-Property Separation Witnesses -/

/-- `monotoneClass` does NOT satisfy the left-arc property. -/
theorem not_hasLeftArcProperty_monotoneClass : ¬ HasLeftArcProperty monotoneClass.{u} := by
  rintro ⟨_, harc⟩
  have h1 : (1 : ℂ) ∈ finiteClassSRG monotoneClass.{u} := by
    rw [finiteClassSRG_monotoneClass]; simp
  have hm1 : (-1 : ℂ) ∈ Complex.leftArc 1 := by
    simpa using Complex.neg_norm_mem_leftArc (1 : ℂ)
  have hmem := harc 1 h1 hm1
  rw [finiteClassSRG_monotoneClass, Set.mem_ofPred_eq] at hmem
  norm_num at hmem

/-- `averagedClass θ` (`θ ∈ (0, 1)`) does NOT satisfy the left-arc property. -/
theorem not_hasLeftArcProperty_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ¬ HasLeftArcProperty (averagedClass.{u} θ) := by
  rintro ⟨_, harc⟩
  have h1 : (1 : ℂ) ∈ finiteClassSRG (averagedClass.{u} θ) := by
    rw [finiteClassSRG_averagedClass hθ, Metric.mem_closedBall, dist_eq_norm,
      show (1 : ℂ) - ((1 - θ : ℝ) : ℂ) = (θ : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hθ.1.le]
  have hm1 : (-1 : ℂ) ∈ Complex.leftArc 1 := by
    simpa using Complex.neg_norm_mem_leftArc (1 : ℂ)
  have hmem := harc 1 h1 hm1
  rw [finiteClassSRG_averagedClass hθ, Metric.mem_closedBall, dist_eq_norm,
    show (-1 : ℂ) - ((1 - θ : ℝ) : ℂ) = ((θ - 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hθ.2])] at hmem
  linarith [hθ.2]

/-- `-monotoneClass` does NOT satisfy the right-arc property. -/
theorem not_hasRightArcProperty_neg_monotoneClass :
    ¬ HasRightArcProperty (classSmul (-1) monotoneClass.{u}) :=
  mt hasLeftArcProperty_iff_hasRightArcProperty_neg.mpr not_hasLeftArcProperty_monotoneClass

/-- `-averagedClass θ` (`θ ∈ (0, 1)`) does NOT satisfy the right-arc property. -/
theorem not_hasRightArcProperty_neg_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    ¬ HasRightArcProperty (classSmul (-1) (averagedClass.{u} θ)) :=
  mt hasLeftArcProperty_iff_hasRightArcProperty_neg.mpr (not_hasLeftArcProperty_averagedClass hθ)

/-- There exists an SRG-full operator class with nonempty finite SRG `{2 + i/2, 2 - i/2}` that
satisfies neither the right-arc property nor the left-arc property. -/
theorem exists_isSRGFull_not_hasArcProperty :
    ∃ 𝒜 : Set HilbertOperator.{u},
      IsSRGFull 𝒜 ∧ (finiteClassSRG 𝒜).Nonempty ∧ ¬ HasArcProperty 𝒜 := by
  let z₀ : ℂ := 2 + (1 / 2 : ℝ) * Complex.I
  let S : Set (OnePoint ℂ) := {((z₀ : ℂ) : OnePoint ℂ), ((conj z₀ : ℂ) : OnePoint ℂ)}
  let 𝒜 : Set HilbertOperator.{u} := {A | srg A.op ⊆ S}
  obtain ⟨T, _, hTsrg⟩ := exists_hilbertOperator_srg_eq_pair.{u} z₀
  have hT_mem : T ∈ 𝒜 := le_of_eq hTsrg
  have hSRG : classSRG 𝒜 = S := Set.Subset.antisymm
    (fun _ hz ↦ let ⟨A, hA, hzA⟩ := mem_classSRG_iff.mp hz; hA hzA)
    (by dsimp only [S]; rw [← hTsrg]; exact srg_subset_classSRG hT_mem)
  have hfull : IsSRGFull 𝒜 := fun A ↦ by rw [hSRG]; rfl
  have hfin : finiteClassSRG 𝒜 = {z₀, conj z₀} := by
    ext w; simp [finiteClassSRG_def, hSRG, S]
  have hz₀_mem : z₀ ∈ finiteClassSRG 𝒜 := by rw [hfin]; simp
  have him_ne : ∀ w ∈ ({z₀, conj z₀} : Set ℂ), w.im ≠ 0 := by
    rintro w (rfl | rfl) <;> simp [z₀]
  refine ⟨𝒜, hfull, ⟨z₀, hz₀_mem⟩, ?_⟩
  rintro (⟨_, hr⟩ | ⟨_, hl⟩)
  · have hm := hr z₀ hz₀_mem (Complex.norm_mem_rightArc z₀)
    rw [hfin] at hm; exact him_ne _ hm (Complex.ofReal_im _)
  · have hm := hl z₀ hz₀_mem (Complex.neg_norm_mem_leftArc z₀)
    rw [hfin] at hm; exact him_ne _ hm (by simp)

end MonotoneOperator

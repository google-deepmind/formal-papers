module

public import PaperLib.Optimization.ScaledRelativeGraph.Representations

/-!
# Minkowski Sums, Relational Compositions, and the Cardioid of Firmly Nonexpansive Operators

Chordal closure and Minkowski sum SRG theorems, cocoercive operator sums, relational composition SRG
theorems under arc properties, sharpness witnesses without chord or arc properties, and the cardioid
SRG of composed firmly nonexpansive operators.

## Main declarations

- `MonotoneOperator.HasChordProperty`, `MonotoneOperator.hasChordProperty_of_convex`,
  `MonotoneOperator.infty_notMem_classSRG_classAdd`,
  `MonotoneOperator.finiteClassSRG_add_subset_classAdd`,
  `MonotoneOperator.finiteClassSRG_classAdd_eq`, `MonotoneOperator.classSRG_classAdd_eq`,
  `MonotoneOperator.classAdd_cocoerciveClass`
- `MonotoneOperator.imagUnitClass`, `MonotoneOperator.not_hasChordProperty_imagUnitClass`,
  `MonotoneOperator.finiteClassSRG_classAdd_imagUnitClass`,
  `MonotoneOperator.finiteClassSRG_add_ssubset_classAdd_imagUnitClass`
- `MonotoneOperator.infty_notMem_classSRG_classComp`,
  `MonotoneOperator.finiteClassSRG_mul_subset_classComp`,
  `MonotoneOperator.finiteClassSRG_classComp_eq`, `MonotoneOperator.classSRG_classComp_eq`,
  `MonotoneOperator.classSRG_classComp_comm`, `MonotoneOperator.not_hasArcProperty_imagUnitClass`,
  `MonotoneOperator.finiteClassSRG_classComp_imagUnitClass`
- `MonotoneOperator.cardioidSet`, `MonotoneOperator.cardioidSet_eq_polar_univ`,
  `MonotoneOperator.mem_cardioidSet_iff_norm_sq`,
  `MonotoneOperator.finiteClassSRG_classComp_averagedClass_half`,
  `MonotoneOperator.classSRG_classComp_averagedClass_half`,
  `MonotoneOperator.classComp_averagedClass_half_ssubset_two_thirds`

## References

* Ernest K. Ryu, Robert Hannah, Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via
  2D Euclidean Geometry*, arXiv:1902.09788 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Set
open scoped InnerProductSpace Pointwise Real

namespace MonotoneOperator

universe u

private lemma norm_sq_complex_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm

private lemma eq_or_eq_conj_of_re_eq_of_norm_sq_eq {w z : ℂ}
    (hre : w.re = z.re) (hnorm : ‖w‖ ^ 2 = ‖z‖ ^ 2) : w = z ∨ w = conj z := by
  have him : w.im ^ 2 = z.im ^ 2 := by
    linarith [norm_sq_complex_eq w, norm_sq_complex_eq z, show w.re ^ 2 = z.re ^ 2 by rw [hre]]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
  · exact Or.inl (Complex.ext hre h)
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp [h]))

/-! ### 2. Chord Property and Minkowski Sum SRG Theorem -/

/-- An operator class `𝒜` satisfies the *chord property* if it is SRG-full and `finiteClassSRG 𝒜`
contains the real line segment between `z` and `starRingEnd ℂ z` for every
`z ∈ finiteClassSRG 𝒜`. -/
def HasChordProperty (𝒜 : Set HilbertOperator.{u}) : Prop :=
  IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, segment ℝ z (starRingEnd ℂ z) ⊆ finiteClassSRG 𝒜

theorem hasChordProperty_def (𝒜 : Set HilbertOperator.{u}) : HasChordProperty 𝒜 =
    (IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, segment ℝ z (starRingEnd ℂ z) ⊆ finiteClassSRG 𝒜) := rfl

@[simp, grind =] theorem hasChordProperty_iff {𝒜 : Set HilbertOperator.{u}} :
    HasChordProperty 𝒜 ↔
      IsSRGFull 𝒜 ∧ ∀ z ∈ finiteClassSRG 𝒜, segment ℝ z (starRingEnd ℂ z) ⊆ finiteClassSRG 𝒜 :=
  Iff.rfl

theorem HasChordProperty.isSRGFull {𝒜 : Set HilbertOperator.{u}} (h : HasChordProperty 𝒜) :
    IsSRGFull 𝒜 := h.1

/-- Any SRG-full class with real-convex `finiteClassSRG` satisfies `HasChordProperty`. -/
theorem hasChordProperty_of_convex {𝒜 : Set HilbertOperator.{u}} (hfull : IsSRGFull 𝒜)
    (hconv : Convex ℝ (finiteClassSRG 𝒜)) : HasChordProperty 𝒜 :=
  ⟨hfull, fun _ hz ↦ hconv.segment_subset hz (conj_mem_finiteClassSRG_iff.mpr hz)⟩

/-- Arbitrary intersections preserve `HasChordProperty`. -/
theorem HasChordProperty.iInter {ι : Type*} {𝒜 : ι → Set HilbertOperator.{u}}
    (h : ∀ i, HasChordProperty (𝒜 i)) : HasChordProperty (⋂ i, 𝒜 i) := by
  refine ⟨isSRGFull_iInter fun i ↦ (h i).1, ?_⟩
  rw [finiteClassSRG_iInter_of_isSRGFull fun i ↦ (h i).1]
  exact fun z hz w hw ↦ Set.mem_iInter.mpr fun i ↦ (h i).2 z (Set.mem_iInter.mp hz i) hw

/-- Binary intersections preserve `HasChordProperty`. -/
theorem HasChordProperty.inter {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : HasChordProperty 𝒜) (hℬ : HasChordProperty ℬ) : HasChordProperty (𝒜 ∩ ℬ) :=
  ⟨isSRGFull_inter h𝒜.1 hℬ.1, by
    rw [finiteClassSRG_inter_of_isSRGFull h𝒜.1 hℬ.1]
    exact fun z hz w hw ↦ ⟨h𝒜.2 z hz.1 hw, hℬ.2 z hz.2 hw⟩⟩

/-- Nonzero real scalar multiplication preserves `HasChordProperty`. -/
theorem HasChordProperty.classSmul {α : ℝ} (hα : α ≠ 0) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : HasChordProperty 𝒜) : HasChordProperty (MonotoneOperator.classSmul α 𝒜) := by
  refine ⟨h𝒜.1.classSmul hα, ?_⟩; rw [finiteClassSRG_classSmul hα]; rintro _ ⟨z, hz, rfl⟩ w hw
  have hconj : conj (α • z) = α • conj z := by
    rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [hconj, segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
  refine ⟨(1 - t) • z + t • conj z, h𝒜.2 z hz (segment_eq_image ℝ z (conj z) ▸ ⟨t, ht, rfl⟩), ?_⟩
  simp only [Complex.real_smul]; push_cast; ring

/-- Identity shifting preserves `HasChordProperty`. -/
theorem HasChordProperty.classShiftId (c : ℝ) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : HasChordProperty 𝒜) : HasChordProperty (MonotoneOperator.classShiftId c 𝒜) := by
  refine ⟨h𝒜.1.classShiftId c, ?_⟩; rw [finiteClassSRG_classShiftId]; rintro _ ⟨z, hz, rfl⟩ w hw
  have hconj : conj ((c : ℂ) + z) = (c : ℂ) + conj z := by rw [map_add, Complex.conj_ofReal]
  rw [hconj, segment_eq_image] at hw; obtain ⟨t, ht, rfl⟩ := hw
  refine ⟨(1 - t) • z + t • conj z, h𝒜.2 z hz (segment_eq_image ℝ z (conj z) ▸ ⟨t, ht, rfl⟩), ?_⟩
  simp only [Complex.real_smul]; push_cast; ring

/-- `stronglyMonotoneClass μ` satisfies `HasChordProperty` for every `μ : ℝ`. -/
theorem hasChordProperty_stronglyMonotoneClass (μ : ℝ) :
    HasChordProperty (stronglyMonotoneClass.{u} μ) := by
  refine hasChordProperty_of_convex (isSRGFull_stronglyMonotoneClass μ) ?_
  rw [finiteClassSRG_stronglyMonotoneClass]; intro x hx y hy a b ha hb hab
  have hx' : μ ≤ x.re := hx; have hy' : μ ≤ y.re := hy; change μ ≤ (a • x + b • y).re
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have h1 := mul_le_mul_of_nonneg_left hx' ha; have h2 := mul_le_mul_of_nonneg_left hy' hb
  have h3 : (a + b) * μ = μ := by rw [hab, one_mul]
  linarith

/-- `monotoneClass` satisfies `HasChordProperty`. -/
theorem hasChordProperty_monotoneClass : HasChordProperty monotoneClass.{u} := by
  rw [← stronglyMonotoneClass_zero]; exact hasChordProperty_stronglyMonotoneClass 0

/-- `cocoerciveClass β` satisfies `HasChordProperty` for every `0 < β`. -/
theorem hasChordProperty_cocoerciveClass {β : ℝ} (hβ : 0 < β) :
    HasChordProperty (cocoerciveClass.{u} β) :=
  hasChordProperty_of_convex (isSRGFull_cocoerciveClass hβ)
    (by rw [finiteClassSRG_cocoerciveClass hβ]; exact convex_closedBall _ _)

/-- `lipschitzClass L` satisfies `HasChordProperty` for every `0 ≤ L`. -/
theorem hasChordProperty_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    HasChordProperty (lipschitzClass.{u} L) :=
  hasChordProperty_of_convex (isSRGFull_lipschitzClass hL)
    (by rw [finiteClassSRG_lipschitzClass hL]; exact convex_closedBall _ _)

/-- `averagedClass θ` satisfies `HasChordProperty` for every `θ ∈ (0, 1)`. -/
theorem hasChordProperty_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    HasChordProperty (averagedClass.{u} θ) :=
  hasChordProperty_of_convex (isSRGFull_averagedClass hθ)
    (by rw [finiteClassSRG_averagedClass hθ]; exact convex_closedBall _ _)

/-- If `∞ ∉ classSRG 𝒜` and `∞ ∉ classSRG ℬ`, then `∞ ∉ classSRG (classAdd 𝒜 ℬ)`. -/
theorem infty_notMem_classSRG_classAdd {𝒜 ℬ : Set HilbertOperator.{u}}
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ) :
    OnePoint.infty ∉ classSRG (classAdd 𝒜 ℬ) := by
  rw [infty_not_mem_classSRG_iff] at hinf𝒜 hinfℬ ⊢; rintro T ⟨A, B, hA, hB, hTop⟩
  rw [hTop]; exact (hinf𝒜 (HilbertOperator.of A) hA).opAdd (hinfℬ (HilbertOperator.of B) hB)

/-- For SRG-full classes with finite SRGs, `finiteClassSRG 𝒜 + finiteClassSRG ℬ ⊆
finiteClassSRG (classAdd 𝒜 ℬ)`. -/
theorem finiteClassSRG_add_subset_classAdd {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ) :
    finiteClassSRG 𝒜 + finiteClassSRG ℬ ⊆ finiteClassSRG (classAdd 𝒜 ℬ) := by
  rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
  refine mem_finiteClassSRG_iff.mpr
    ⟨HilbertOperator.of (opAdd (complexMulOpULift.{u} z₁) (complexMulOpULift.{u} z₂)),
      mem_classAdd_iff.mpr ⟨_, _, h𝒜.complexMulOpULift_mem hinf𝒜 hz₁,
        hℬ.complexMulOpULift_mem hinfℬ hz₂, rfl⟩, ?_⟩
  rw [finiteSRG_def, OnePoint.mem_finitePart_iff, srg_hilbertOperator_of,
    opAdd_complexMulOpULift, srg_complexMulOpULift]
  exact Or.inl rfl

private lemma mem_segment_conj_of_re_eq_of_abs_im_le {z₁ w : ℂ} (hz₁ : 0 ≤ z₁.im)
    (hre : w.re = z₁.re) (him : |w.im| ≤ z₁.im) : w ∈ segment ℝ z₁ (conj z₁) := by
  rcases eq_or_lt_of_le hz₁ with hz0 | hzpos
  · rw [← hz0, abs_nonpos_iff] at him
    rw [show w = z₁ from Complex.ext hre (him.trans hz0)]; exact left_mem_segment ℝ z₁ (conj z₁)
  · rw [segment_eq_image]
    refine ⟨(z₁.im - w.im) / (2 * z₁.im),
      ⟨div_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) him)) (by positivity),
        (div_le_one (by positivity)).mpr (by linarith [neg_le_of_abs_le him])⟩, Complex.ext ?_ ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_re, hre]; ring
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.conj_im]; field_simp [hzpos.ne']; ring

private lemma srgPoint_im_true_nonneg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (u v x y : H) : 0 ≤ (srgPoint u v x y true).im := by
  rw [srgPoint_im_true]; exact mul_nonneg (by positivity) (sin_zeroedAngle_nonneg _ _)

private lemma im_srgPoint_true_eq_norm_perp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {x y : H} (hxy : x ≠ y) (u v : H) :
    (srgPoint u v x y true).im =
      ‖(u - v) - (⟪u - v, x - y⟫_ℝ / ‖x - y‖ ^ 2) • (x - y)‖ / ‖x - y‖ := by
  have hdx : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  refine (sq_eq_sq₀ (srgPoint_im_true_nonneg u v x y) (by positivity)).mp ?_
  have hsq : (srgPoint u v x y true).im ^ 2 =
      ‖srgPoint u v x y true‖ ^ 2 - (srgPoint u v x y true).re ^ 2 := by
    linarith [norm_sq_complex_eq (srgPoint u v x y true)]
  rw [hsq, norm_srgPoint, srgPoint_re u v hxy true, div_pow]
  conv_rhs => rw [div_pow, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  field_simp [hdx.ne']; ring

private lemma classAdd_comm (𝒜 ℬ : Set HilbertOperator.{u}) : classAdd 𝒜 ℬ = classAdd ℬ 𝒜 := by
  ext T; simp only [mem_classAdd_iff]
  exact ⟨fun ⟨A, B, hA, hB, h⟩ ↦ ⟨B, A, hB, hA, h.trans (opAdd_comm A B)⟩,
    fun ⟨B, A, hB, hA, h⟩ ↦ ⟨A, B, hA, hB, h.trans (opAdd_comm B A)⟩⟩

/-- **Minkowski sum SRG theorem** (finite part): for SRG-full classes with finite SRGs such that
at least one satisfies `HasChordProperty`, `finiteClassSRG (classAdd 𝒜 ℬ) = finiteClassSRG 𝒜 +
finiteClassSRG ℬ`. -/
theorem finiteClassSRG_classAdd_eq {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (hchord : HasChordProperty 𝒜 ∨ HasChordProperty ℬ) :
    finiteClassSRG (classAdd 𝒜 ℬ) = finiteClassSRG 𝒜 + finiteClassSRG ℬ := by
  suffices hleft : ∀ {𝒞 𝒟 : Set HilbertOperator.{u}}, IsSRGFull 𝒞 → IsSRGFull 𝒟 →
      OnePoint.infty ∉ classSRG 𝒞 → OnePoint.infty ∉ classSRG 𝒟 → HasChordProperty 𝒞 →
      finiteClassSRG (classAdd 𝒞 𝒟) = finiteClassSRG 𝒞 + finiteClassSRG 𝒟 by
    rcases hchord with hA | hB
    · exact hleft h𝒜 hℬ hinf𝒜 hinfℬ hA
    · rw [classAdd_comm, add_comm]; exact hleft hℬ h𝒜 hinfℬ hinf𝒜 hB
  intro 𝒞 𝒟 h𝒞 h𝒟 hinf𝒞 hinf𝒟 hchord𝒞
  refine Set.Subset.antisymm ?_ (finiteClassSRG_add_subset_classAdd h𝒞 h𝒟 hinf𝒞 hinf𝒟)
  intro z hz; obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hz
  obtain ⟨A, B, hA, hB, hTop⟩ := mem_classAdd_iff.mp hT; rw [hTop] at hzT
  obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := mem_finiteSRG_iff.mp hzT
  obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_opAdd_iff.mp hu
  obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_opAdd_iff.mp hv
  let dx := x - y; let z₁ := srgPoint u₁ v₁ x y true; let z₂ := srgPoint u₂ v₂ x y true
  let zsum := srgPoint (u₁ + u₂) (v₁ + v₂) x y sgn
  have hz₁_mem : z₁ ∈ finiteClassSRG 𝒞 := mem_finiteClassSRG_iff.mpr
    ⟨_, hA, mem_finiteSRG_iff.mpr ⟨x, y, u₁, v₁, true, hu₁, hv₁, hxy, rfl⟩⟩
  have hz₂_mem : z₂ ∈ finiteClassSRG 𝒟 := mem_finiteClassSRG_iff.mpr
    ⟨_, hB, mem_finiteSRG_iff.mpr ⟨x, y, u₂, v₂, true, hu₂, hv₂, hxy, rfl⟩⟩
  have hz₁_im : 0 ≤ z₁.im := srgPoint_im_true_nonneg u₁ v₁ x y
  have hre : zsum.re = z₁.re + z₂.re := by
    dsimp only [zsum, z₁, z₂]
    rw [srgPoint_re _ _ hxy sgn, srgPoint_re _ _ hxy true, srgPoint_re _ _ hxy true,
      show (u₁ + u₂) - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) by abel, inner_add_left, add_div]
  let p₁ := (u₁ - v₁) - (⟪u₁ - v₁, dx⟫_ℝ / ‖dx‖ ^ 2) • dx
  let p₂ := (u₂ - v₂) - (⟪u₂ - v₂, dx⟫_ℝ / ‖dx‖ ^ 2) • dx
  have hperp_add : (u₁ + u₂ - (v₁ + v₂)) -
      (⟪u₁ + u₂ - (v₁ + v₂), dx⟫_ℝ / ‖dx‖ ^ 2) • dx = p₁ + p₂ := by
    dsimp only [p₁, p₂]; rw [show u₁ + u₂ - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) by abel,
      inner_add_left, add_div, add_smul]; abel
  have hdx_pos : 0 < ‖dx‖ := norm_sub_pos_iff.mpr hxy
  have him_abs : |zsum.im| = ‖p₁ + p₂‖ / ‖dx‖ := by
    have habs_srg : |zsum.im| = (srgPoint (u₁ + u₂) (v₁ + v₂) x y true).im := by
      have hcf : srgPoint (u₁ + u₂) (v₁ + v₂) x y false =
          conj (srgPoint (u₁ + u₂) (v₁ + v₂) x y true) := (conj_srgPoint _ _ _ _ true).symm
      dsimp only [zsum]; cases sgn
      · rw [hcf, Complex.conj_im, abs_neg, abs_of_nonneg (srgPoint_im_true_nonneg _ _ _ _)]
      · exact abs_of_nonneg (srgPoint_im_true_nonneg _ _ _ _)
    rw [habs_srg, im_srgPoint_true_eq_norm_perp hxy (u₁ + u₂) (v₁ + v₂)]
    change ‖(u₁ + u₂ - (v₁ + v₂)) - (⟪u₁ + u₂ - (v₁ + v₂), dx⟫_ℝ / ‖dx‖ ^ 2) • dx‖ / ‖dx‖ = _
    rw [hperp_add]
  have him₁ : z₁.im = ‖p₁‖ / ‖dx‖ := im_srgPoint_true_eq_norm_perp hxy u₁ v₁
  have him₂ : z₂.im = ‖p₂‖ / ‖dx‖ := im_srgPoint_true_eq_norm_perp hxy u₂ v₂
  have him_up : |zsum.im| ≤ z₁.im + z₂.im := by
    rw [him_abs, him₁, him₂, ← add_div]
    exact div_le_div_of_nonneg_right (norm_add_le p₁ p₂) hdx_pos.le
  have him_dn : |z₁.im - z₂.im| ≤ |zsum.im| := by
    rw [him_abs, him₁, him₂, ← sub_div, abs_div, abs_of_pos hdx_pos]
    refine div_le_div_of_nonneg_right ?_ hdx_pos.le
    simpa [norm_neg, sub_neg_eq_add] using abs_norm_sub_norm_le p₁ (-p₂)
  let ε : ℝ := if 0 ≤ zsum.im then 1 else -1
  let w₂ : ℂ := if 0 ≤ zsum.im then z₂ else conj z₂; let w₁ : ℂ := zsum - w₂
  have hw₂_mem : w₂ ∈ finiteClassSRG 𝒟 := by
    dsimp only [w₂]; split_ifs <;> [exact hz₂_mem; exact conj_mem_finiteClassSRG_iff.mpr hz₂_mem]
  have hw₁_abs : |w₁.im| ≤ z₁.im := by
    have hzsum_im : zsum.im = ε * |zsum.im| := by
      dsimp only [ε]; split_ifs with h <;> [rw [one_mul, abs_of_nonneg h];
        (rw [abs_of_neg (not_le.mp h)]; ring)]
    have hw₂_im : w₂.im = ε * z₂.im := by dsimp only [w₂, ε]; split_ifs <;> simp
    have hε : |ε| = 1 := by dsimp only [ε]; split_ifs <;> norm_num
    dsimp only [w₁]; rw [Complex.sub_im, hzsum_im, hw₂_im, ← mul_sub, abs_mul, hε, one_mul, abs_le]
    rcases abs_le.mp him_dn with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hw₁_mem : w₁ ∈ finiteClassSRG 𝒞 := hchord𝒞.2 z₁ hz₁_mem <|
    mem_segment_conj_of_re_eq_of_abs_im_le hz₁_im
      (by dsimp only [w₁, w₂]; split_ifs <;> simp [Complex.sub_re, hre]) hw₁_abs
  exact ⟨w₁, hw₁_mem, w₂, hw₂_mem, by dsimp only [w₁]; ring⟩

/-- **Minkowski sum SRG theorem** (extended complex plane): for SRG-full classes with finite SRGs
and `HasChordProperty 𝒜 ∨ HasChordProperty ℬ`, `classSRG (classAdd 𝒜 ℬ) = ((↑) : ℂ → OnePoint ℂ)
'' (finiteClassSRG 𝒜 + finiteClassSRG ℬ)`. -/
theorem classSRG_classAdd_eq {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (hchord : HasChordProperty 𝒜 ∨ HasChordProperty ℬ) :
    classSRG (classAdd 𝒜 ℬ) = ((↑) : ℂ → OnePoint ℂ) '' (finiteClassSRG 𝒜 + finiteClassSRG ℬ) := by
  rw [classSRG_eq_image_finiteClassSRG_of_infty_notMem (infty_notMem_classSRG_classAdd hinf𝒜 hinfℬ),
    finiteClassSRG_classAdd_eq h𝒜 hℬ hinf𝒜 hinfℬ hchord]

/-- **Cocoercive sum formula**: for `0 < β₁` and `0 < β₂`,
`classAdd (cocoerciveClass β₁) (cocoerciveClass β₂) = cocoerciveClass ((β₁⁻¹ + β₂⁻¹)⁻¹)`. -/
theorem classAdd_cocoerciveClass {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) :
    classAdd (cocoerciveClass.{u} β₁) (cocoerciveClass.{u} β₂) =
      cocoerciveClass.{u} ((β₁⁻¹ + β₂⁻¹)⁻¹) := by
  let β : ℝ := (β₁⁻¹ + β₂⁻¹)⁻¹; have hsum : 0 < β₁ + β₂ := add_pos hβ₁ hβ₂
  have hβ_eq : β = (β₁ * β₂) / (β₁ + β₂) := by
    dsimp only [β]; rw [inv_eq_iff_eq_inv]; field_simp [hβ₁.ne', hβ₂.ne']; ring
  have hβ : 0 < β := by rw [hβ_eq]; positivity
  ext T; cases T with | mk H C =>
  change C ∈ onSpace H (classAdd (cocoerciveClass.{u} β₁) (cocoerciveClass.{u} β₂)) ↔
    IsSetCocoercive β C
  rw [mem_onSpace_classAdd_iff]; constructor
  · rintro ⟨A, hA, B, hB, rfl⟩ x y _ _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
    rw [mem_onSpace_iff, mem_cocoerciveClass_iff, HilbertOperator.of_op] at hA hB
    have hdiff : (u₁ + u₂) - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) := by abel
    have hquad : (β₁ + β₂) * (β₁ * ‖u₁ - v₁‖ ^ 2 + β₂ * ‖u₂ - v₂‖ ^ 2) -
        β₁ * β₂ * ‖(u₁ + u₂) - (v₁ + v₂)‖ ^ 2 = ‖β₁ • (u₁ - v₁) - β₂ • (u₂ - v₂)‖ ^ 2 := by
      rw [hdiff, norm_add_sq_real]
      conv_rhs => rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hβ₁.le,
        Real.norm_of_nonneg hβ₂.le, real_inner_smul_left, real_inner_smul_right]
      ring
    have hnorm_le : β * ‖(u₁ + u₂) - (v₁ + v₂)‖ ^ 2 ≤ β₁ * ‖u₁ - v₁‖ ^ 2 + β₂ * ‖u₂ - v₂‖ ^ 2 := by
      rw [hβ_eq, div_mul_eq_mul_div, div_le_iff₀ hsum]
      nlinarith [sq_nonneg ‖β₁ • (u₁ - v₁) - β₂ • (u₂ - v₂)‖, hquad]
    calc β * ‖(u₁ + u₂) - (v₁ + v₂)‖ ^ 2
        ≤ β₁ * ‖u₁ - v₁‖ ^ 2 + β₂ * ‖u₂ - v₂‖ ^ 2 := hnorm_le
      _ ≤ ⟪x - y, u₁ - v₁⟫_ℝ + ⟪x - y, u₂ - v₂⟫_ℝ := add_le_add (hA hu₁ hv₁) (hB hu₂ hv₂)
      _ = ⟪x - y, (u₁ + u₂) - (v₁ + v₂)⟫_ℝ := by rw [hdiff, inner_add_right]
  · intro hC; have hC_sv : IsAtMostSingleValued C := hC.isAtMostSingleValued hβ
    let c₁ : ℝ := β / β₁; let c₂ : ℝ := β / β₂
    have hc_sum : c₁ + c₂ = 1 := by dsimp only [c₁, c₂, β]; field_simp [hβ₁.ne', hβ₂.ne']
    have hsmul : ∀ (c β' : ℝ), 0 < c → β' * c = β →
        opSmul c C ∈ onSpace H (cocoerciveClass.{u} β') := by
      intro c β' hc hcb; rw [mem_onSpace_iff, mem_cocoerciveClass_iff]
      change IsSetCocoercive β' (opSmul c C); rintro x y _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hc.le, mul_pow, real_inner_smul_right,
        show β' * (c ^ 2 * ‖u - v‖ ^ 2) = c * (β * ‖u - v‖ ^ 2) by rw [← hcb]; ring]
      exact mul_le_mul_of_nonneg_left (hC hu hv) hc.le
    refine ⟨opSmul c₁ C, hsmul c₁ β₁ (div_pos hβ hβ₁) (mul_div_cancel₀ _ hβ₁.ne'),
      opSmul c₂ C, hsmul c₂ β₂ (div_pos hβ hβ₂) (mul_div_cancel₀ _ hβ₂.ne'), ?_⟩
    funext x; ext w; simp only [mem_opAdd_iff, mem_opSmul_iff]
    refine ⟨fun hw ↦ ⟨c₁ • w, ⟨w, hw, rfl⟩, c₂ • w, ⟨w, hw, rfl⟩,
      by rw [← add_smul, hc_sum, one_smul]⟩, ?_⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    obtain rfl : u = v := isAtMostSingleValued_iff.mp hC_sv x hu hv
    rwa [← add_smul, hc_sum, one_smul]

/-! ### Chord-Property Sharpness Counterexample -/

/-- Operator class `imagUnitClass` of operators with SRG contained in `{i, -i}`, represented by
`fun a b c ↦ |a - b| + |c|`. -/
def imagUnitClass : Set HilbertOperator.{u} := {A | ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x →
  v ∈ A.op y → |‖u - v‖ ^ 2 - ‖x - y‖ ^ 2| + |⟪u - v, x - y⟫_ℝ| ≤ 0}

theorem imagUnitClass_def : imagUnitClass.{u} = {A | ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x →
    v ∈ A.op y → |‖u - v‖ ^ 2 - ‖x - y‖ ^ 2| + |⟪u - v, x - y⟫_ℝ| ≤ 0} := rfl

@[simp, grind =] theorem mem_imagUnitClass_iff {A : HilbertOperator.{u}} :
    A ∈ imagUnitClass.{u} ↔ ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
      ‖u - v‖ ^ 2 = ‖x - y‖ ^ 2 ∧ ⟪u - v, x - y⟫_ℝ = 0 := by
  change (∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
    |‖u - v‖ ^ 2 - ‖x - y‖ ^ 2| + |⟪u - v, x - y⟫_ℝ| ≤ 0) ↔ _
  refine forall₄_congr fun x y u v ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ⟨fun h ↦ ⟨sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg ⟪u - v, x - y⟫_ℝ])),
        abs_nonpos_iff.mp (by linarith [abs_nonneg (‖u - v‖ ^ 2 - ‖x - y‖ ^ 2)])⟩,
      fun ⟨h1, h2⟩ ↦ by simp [h1, h2]⟩

/-- `imagUnitClass` is SRG-full. -/
theorem isSRGFull_imagUnitClass : IsSRGFull imagUnitClass.{u} :=
  isSRGFull_of_representsClass (h := fun a b c ↦ |a - b| + |c|)
    (fun θ hθ a b c ↦ by dsimp only; rw [← mul_sub, abs_mul θ (a - b), abs_mul θ c,
      abs_of_nonneg hθ, mul_add])
    (fun _ ↦ Iff.rfl)

/-- Every operator in `imagUnitClass` is at most single-valued, so `∞ ∉ classSRG imagUnitClass`. -/
theorem infty_notMem_classSRG_imagUnitClass : OnePoint.infty ∉ classSRG imagUnitClass.{u} := by
  rw [infty_not_mem_classSRG_iff]; intro A hA; rw [mem_imagUnitClass_iff] at hA
  refine isAtMostSingleValued_iff.mpr fun x u hu v hv ↦ ?_; have hn := (hA hu hv).1
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hn
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

private lemma mem_onSpace_imagUnitClass_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {A : H → Set H} :
    A ∈ onSpace H imagUnitClass.{u} ↔ ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y →
      ‖u - v‖ ^ 2 = ‖x - y‖ ^ 2 ∧ ⟪u - v, x - y⟫_ℝ = 0 := mem_imagUnitClass_iff

/-- Exact finite SRG of `imagUnitClass`: `{Complex.I, -Complex.I}`. -/
theorem finiteClassSRG_imagUnitClass :
    finiteClassSRG imagUnitClass.{u} = {Complex.I, -Complex.I} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    obtain ⟨A, hA, hwA⟩ := mem_finiteClassSRG_iff.mp hw
    obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := mem_finiteSRG_iff.mp hwA
    rw [mem_imagUnitClass_iff] at hA; obtain ⟨hnorm, hinner⟩ := hA hu hv
    have hre : (srgPoint u v x y sgn).re = Complex.I.re := by
      rw [srgPoint_re u v hxy sgn, hinner, zero_div, Complex.I_re]
    have hnw : ‖srgPoint u v x y sgn‖ ^ 2 = ‖Complex.I‖ ^ 2 := by
      rw [norm_srgPoint, div_pow, hnorm, div_self (sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)).ne',
        Complex.norm_I, one_pow]
    rcases eq_or_eq_conj_of_re_eq_of_norm_sq_eq hre hnw with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa using h)
  · have hmem : complexMulOpULift.{u} Complex.I ∈
        onSpace (EuclideanSpace ℝ (ULift.{u} (Fin 2))) imagUnitClass.{u} := by
      rw [mem_onSpace_imagUnitClass_iff]; intro x y u v hu hv
      refine ⟨?_, ?_⟩
      · rw [norm_sub_sq_of_mem_complexMulOpULift hu hv, Complex.norm_I, one_pow, one_mul]
      · rw [inner_sub_of_mem_complexMulOpULift hu hv, Complex.I_re, zero_mul]
    have hsrg : srg (complexMulOpULift.{u} Complex.I) =
        {((Complex.I : ℂ) : OnePoint ℂ), (((-Complex.I : ℂ) : ℂ) : OnePoint ℂ)} := by
      rw [srg_complexMulOpULift]; simp
    rintro w (rfl | rfl) <;> refine mem_finiteClassSRG_iff.mpr ⟨_, mem_onSpace_iff.mp hmem, ?_⟩ <;>
      rw [finiteSRG_def, OnePoint.mem_finitePart_iff, srg_hilbertOperator_of, hsrg] <;> simp

/-- `imagUnitClass` does NOT satisfy the chord property. -/
theorem not_hasChordProperty_imagUnitClass : ¬ HasChordProperty imagUnitClass.{u} := by
  rintro ⟨_, hchord⟩
  have h0_seg : (0 : ℂ) ∈ segment ℝ Complex.I (starRingEnd ℂ Complex.I) := by
    rw [segment_eq_image]; refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    simp only [Complex.real_smul]; push_cast; simp; ring
  have h0 := hchord Complex.I (by rw [finiteClassSRG_imagUnitClass]; simp) h0_seg
  rw [finiteClassSRG_imagUnitClass] at h0; simp [Complex.ext_iff] at h0

private abbrev E3 := EuclideanSpace ℝ (ULift.{u} (Fin 3))

private noncomputable def basis3 (k : Fin 3) : E3.{u} :=
  WithLp.toLp 2 fun i ↦ if i.down = k then 1 else 0

private lemma inner_basis3 (j k : Fin 3) :
    ⟪basis3.{u} j, basis3.{u} k⟫_ℝ = if j = k then 1 else 0 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp Equiv.ulift.symm, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;> simp [basis3]

private lemma norm_sq_linComb3 {j k : Fin 3} (hjk : j ≠ k) (a b : ℝ) :
    ‖a • basis3.{u} j + b • basis3.{u} k‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
    mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
    ← real_inner_self_eq_norm_sq (basis3.{u} j), ← real_inner_self_eq_norm_sq (basis3.{u} k),
    inner_basis3, inner_basis3, inner_basis3]; simp [hjk]

private lemma basis3_ne_zero (k : Fin 3) : basis3.{u} k ≠ 0 := fun h ↦ by
  have hn := congrArg (fun v : E3.{u} ↦ ⟪v, v⟫_ℝ) h; rw [inner_basis3, inner_zero_left] at hn
  simp at hn

private lemma norm_sq_basis3 (k : Fin 3) : ‖basis3.{u} k‖ ^ 2 = 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_basis3]; simp

private lemma twoPointOp_zero_basis3_mem_imagUnitClass {k : Fin 3} {u : E3.{u}}
    (hnorm : ‖u‖ ^ 2 = 1) (hinner : ⟪u, basis3.{u} k⟫_ℝ = 0) :
    twoPointOp 0 (basis3.{u} k) 0 u ∈ onSpace E3.{u} imagUnitClass.{u} := by
  rw [mem_onSpace_imagUnitClass_iff]; intro x y p q hp hq; rw [mem_twoPointOp_iff] at hp hq
  rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [norm_sq_basis3, hnorm, hinner]

/-- Sharpness witness for Minkowski sums: `finiteClassSRG (classAdd imagUnitClass imagUnitClass)`
equals the vertical segment `[-2i, 2i]`, strictly containing `{i, -i} + {i, -i} = {-2i, 0, 2i}`.
-/
theorem finiteClassSRG_classAdd_imagUnitClass :
    finiteClassSRG (classAdd imagUnitClass.{u} imagUnitClass.{u}) =
      segment ℝ (-2 * Complex.I) (2 * Complex.I) := by
  have hseg_iff : ∀ w : ℂ, w ∈ segment ℝ (-2 * Complex.I) (2 * Complex.I) ↔
      w.re = 0 ∧ |w.im| ≤ 2 := fun w ↦ by
    rw [segment_eq_image]; constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨by simp [Complex.real_smul], ?_⟩
      simp [Complex.real_smul, abs_le]; constructor <;> linarith
    · rintro ⟨hre, him⟩
      refine ⟨(w.im + 2) / 4, ⟨by linarith [abs_le.mp him], by linarith [abs_le.mp him]⟩,
        Complex.ext ?_ ?_⟩ <;> simp [Complex.real_smul, hre]; ring
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hz
    obtain ⟨A, B, hA, hB, hTop⟩ := mem_classAdd_iff.mp hT; rw [hTop] at hzT
    obtain ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩ := mem_finiteSRG_iff.mp hzT
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := mem_opAdd_iff.mp hu
    obtain ⟨v₁, hv₁, v₂, hv₂, rfl⟩ := mem_opAdd_iff.mp hv
    change A ∈ onSpace T.Space imagUnitClass.{u} at hA
    change B ∈ onSpace T.Space imagUnitClass.{u} at hB
    rw [mem_onSpace_imagUnitClass_iff] at hA hB
    have hdx_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
    have hre : (srgPoint (u₁ + u₂) (v₁ + v₂) x y sgn).re = 0 := by
      rw [srgPoint_re _ _ hxy sgn, show u₁ + u₂ - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) by abel,
        inner_add_left, (hA hu₁ hv₁).2, (hB hu₂ hv₂).2, add_zero, zero_div]
    have hnorm : ‖srgPoint (u₁ + u₂) (v₁ + v₂) x y sgn‖ ≤ 2 := by
      rw [norm_srgPoint, div_le_iff₀ hdx_pos,
        show u₁ + u₂ - (v₁ + v₂) = (u₁ - v₁) + (u₂ - v₂) by abel]
      have h1 : ‖u₁ - v₁‖ = ‖x - y‖ := (sq_eq_sq₀ (norm_nonneg _) hdx_pos.le).mp (hA hu₁ hv₁).1
      have h2 : ‖u₂ - v₂‖ = ‖x - y‖ := (sq_eq_sq₀ (norm_nonneg _) hdx_pos.le).mp (hB hu₂ hv₂).1
      linarith [norm_add_le (u₁ - v₁) (u₂ - v₂), h1, h2]
    exact (hseg_iff _).mpr ⟨hre, (Complex.abs_im_le_norm _).trans hnorm⟩
  · intro z hz; obtain ⟨hz_re, hz_im⟩ := (hseg_iff z).mp hz
    let c : ℝ := |z.im| ^ 2 / 2 - 1; have hsq : |z.im| ^ 2 ≤ 4 := by
      have h1 : |z.im| ≤ 2 := hz_im; have h0 : 0 ≤ |z.im| := abs_nonneg z.im; nlinarith
    have hc1 : -1 ≤ c := by dsimp only [c]; linarith [sq_nonneg |z.im|]
    have hc2 : c ≤ 1 := by dsimp only [c]; linarith
    have hc_le : c ^ 2 ≤ 1 := by nlinarith
    let s : ℝ := √(1 - c ^ 2); have hcs : c ^ 2 + s ^ 2 = 1 := by
      dsimp only [s]; rw [Real.sq_sqrt (sub_nonneg.mpr hc_le)]; ring
    let e₀ := basis3.{u} 0; let e₁ := basis3.{u} 1; let e₂ := basis3.{u} 2
    let u₂ : E3.{u} := c • e₁ + s • e₂
    have hu₂_norm : ‖u₂‖ ^ 2 = 1 := by dsimp only [u₂]; rw [norm_sq_linComb3 (by decide) c s, hcs]
    have hu₂_in : ⟪u₂, e₀⟫_ℝ = 0 := by
      dsimp only [u₂, e₀, e₁, e₂]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_basis3, inner_basis3]
      norm_num
    let Aop := twoPointOp (0 : E3.{u}) e₀ 0 e₁; let Bop := twoPointOp (0 : E3.{u}) e₀ 0 u₂
    have hA : Aop ∈ onSpace E3.{u} imagUnitClass.{u} := twoPointOp_zero_basis3_mem_imagUnitClass
      (norm_sq_basis3 1) (by rw [inner_basis3]; norm_num)
    have hB : Bop ∈ onSpace E3.{u} imagUnitClass.{u} :=
      twoPointOp_zero_basis3_mem_imagUnitClass hu₂_norm hu₂_in
    let p := srgPoint (e₁ + u₂) 0 e₀ 0 true; have hp_re : p.re = 0 := by
      dsimp only [p]; rw [srgPoint_re _ _ (basis3_ne_zero 0) true, sub_zero, sub_zero,
        inner_add_left, hu₂_in, show ⟪e₁, e₀⟫_ℝ = 0 from by rw [inner_basis3]; norm_num,
        add_zero, zero_div]
    have hp_norm : ‖p‖ ^ 2 = |z.im| ^ 2 := by
      have he₀_sq : ‖e₀‖ ^ 2 = 1 := norm_sq_basis3 0
      have hsum_vec : e₁ + u₂ = (1 + c) • e₁ + s • e₂ := by
        dsimp only [u₂]; rw [add_smul, one_smul]; abel
      dsimp only [p]; rw [norm_srgPoint, sub_zero, sub_zero, div_pow, he₀_sq, div_one, hsum_vec,
        norm_sq_linComb3 (by decide) (1 + c) s]
      calc (1 + c) ^ 2 + s ^ 2 = 1 + 2 * c + (c ^ 2 + s ^ 2) := by ring
        _ = |z.im| ^ 2 := by rw [hcs]; dsimp only [c]; ring
    have hp_fin : p ∈ finiteClassSRG (classAdd imagUnitClass.{u} imagUnitClass.{u}) :=
      mem_finiteClassSRG_iff.mpr ⟨HilbertOperator.of (opAdd Aop Bop),
        mem_classAdd_iff.mpr ⟨Aop, Bop, mem_onSpace_iff.mp hA, mem_onSpace_iff.mp hB, rfl⟩,
        mem_finiteSRG_iff.mpr ⟨e₀, 0, e₁ + u₂, 0, true,
          mem_opAdd_iff.mpr ⟨e₁, mem_twoPointOp_iff.mpr (Or.inr ⟨rfl, rfl⟩),
            u₂, mem_twoPointOp_iff.mpr (Or.inr ⟨rfl, rfl⟩), rfl⟩,
          mem_opAdd_iff.mpr ⟨0, mem_twoPointOp_iff.mpr (Or.inl ⟨rfl, rfl⟩),
            0, mem_twoPointOp_iff.mpr (Or.inl ⟨rfl, rfl⟩), add_zero 0⟩, basis3_ne_zero 0, rfl⟩⟩
    rcases eq_or_eq_conj_of_re_eq_of_norm_sq_eq (hz_re.trans hp_re.symm)
        (by rw [norm_sq_complex_eq, hz_re, zero_pow two_ne_zero, zero_add, ← sq_abs z.im, hp_norm])
      with hzp | hzp <;> rw [hzp] <;>
      [exact hp_fin; exact conj_mem_finiteClassSRG_iff.mpr hp_fin]

/-- Strict containment `finiteClassSRG imagUnitClass + finiteClassSRG imagUnitClass ⊂
finiteClassSRG (classAdd imagUnitClass imagUnitClass)`. -/
theorem finiteClassSRG_add_ssubset_classAdd_imagUnitClass :
    finiteClassSRG imagUnitClass.{u} + finiteClassSRG imagUnitClass.{u} ⊂
      finiteClassSRG (classAdd imagUnitClass.{u} imagUnitClass.{u}) := by
  refine ⟨finiteClassSRG_add_subset_classAdd isSRGFull_imagUnitClass isSRGFull_imagUnitClass
    infty_notMem_classSRG_imagUnitClass infty_notMem_classSRG_imagUnitClass, ?_⟩
  intro hsub
  have hI : Complex.I ∈ finiteClassSRG (classAdd imagUnitClass.{u} imagUnitClass.{u}) := by
    rw [finiteClassSRG_classAdd_imagUnitClass, segment_eq_image]
    refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, Complex.ext (by simp [Complex.real_smul]) ?_⟩
    simp [Complex.real_smul]; norm_num
  obtain ⟨z₁, hz₁, z₂, hz₂, heq⟩ := Set.mem_add.mp (hsub hI)
  rw [finiteClassSRG_imagUnitClass] at hz₁ hz₂
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
    have him := congrArg Complex.im heq <;> simp at him; norm_num at him

/-! ### 3. Relational Composition SRG Theorem and Cardioid Theorem -/

/-- If `∞ ∉ classSRG 𝒜` and `∞ ∉ classSRG ℬ`, then `∞ ∉ classSRG (classComp 𝒜 ℬ)`. -/
theorem infty_notMem_classSRG_classComp {𝒜 ℬ : Set HilbertOperator.{u}}
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ) :
    OnePoint.infty ∉ classSRG (classComp 𝒜 ℬ) := by
  rw [infty_not_mem_classSRG_iff] at hinf𝒜 hinfℬ ⊢; rintro T ⟨A, B, hA, hB, hTop⟩
  rw [hTop]; exact (hinf𝒜 (HilbertOperator.of A) hA).opComp (hinfℬ (HilbertOperator.of B) hB)

/-- For SRG-full classes with finite SRGs, `finiteClassSRG 𝒜 * finiteClassSRG ℬ ⊆
finiteClassSRG (classComp 𝒜 ℬ)`. -/
theorem finiteClassSRG_mul_subset_classComp {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ) :
    finiteClassSRG 𝒜 * finiteClassSRG ℬ ⊆ finiteClassSRG (classComp 𝒜 ℬ) := by
  rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩; refine mem_finiteClassSRG_iff.mpr
    ⟨HilbertOperator.of (opComp (complexMulOpULift.{u} z₁) (complexMulOpULift.{u} z₂)),
      mem_classComp_iff.mpr ⟨_, _, h𝒜.complexMulOpULift_mem hinf𝒜 hz₁,
        hℬ.complexMulOpULift_mem hinfℬ hz₂, rfl⟩, ?_⟩
  rw [finiteSRG_def, OnePoint.mem_finitePart_iff, srg_hilbertOperator_of,
    opComp_complexMulOpULift, srg_complexMulOpULift]
  exact Or.inl rfl

private lemma abs_arg_srgPoint_true {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b c d : H} (hne_in : c ≠ d) (hne_out : a ≠ b) :
    |Complex.arg (srgPoint a b c d true)| = zeroedAngle (a - b) (c - d) := by
  have hr : 0 < ‖a - b‖ / ‖c - d‖ := div_pos (norm_sub_pos_iff.mpr hne_out)
    (norm_sub_pos_iff.mpr hne_in)
  let θ := zeroedAngle (a - b) (c - d); have hθ : θ ∈ Set.Ioc (-π) π :=
    ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_pos) (zeroedAngle_nonneg _ _), zeroedAngle_le_pi _ _⟩
  have hsrg : srgPoint a b c d true =
      ((‖a - b‖ / ‖c - d‖ : ℝ) : ℂ) * (Complex.cos θ + Complex.sin θ * Complex.I) := by
    rw [srgPoint_def]; simp [Complex.exp_mul_I, θ]
  rw [hsrg, Complex.arg_mul_cos_add_sin_mul_I hr hθ,
    abs_of_nonneg (zeroedAngle_nonneg (a - b) (c - d))]

private lemma rightArc_point_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {𝒜 : Set HilbertOperator.{u}} (h𝒜 : HasRightArcProperty 𝒜)
    {a b c d : H} (hc : c ≠ d) (ha : a ≠ b) (hmem : srgPoint a b c d true ∈ finiteClassSRG 𝒜)
    {θ θ' : ℝ} (h1 : |zeroedAngle (a - b) (c - d) - θ'| ≤ θ)
    (h2 : θ ≤ zeroedAngle (a - b) (c - d) + θ') (ε : ℝ) (hε : |ε| = 1) :
    ((‖srgPoint a b c d true‖ : ℝ) : ℂ) * Complex.exp ((ε * (θ - θ') : ℝ) * Complex.I) ∈
      finiteClassSRG 𝒜 := by
  refine h𝒜.2 _ hmem (Complex.mem_rightArc_iff_abs_arg.mpr ⟨ε * (θ - θ'), ?_, rfl⟩)
  rw [abs_arg_srgPoint_true hc ha, Set.mem_Icc, ← abs_le, abs_mul, hε, one_mul, abs_le]
  rcases abs_le.mp h1 with ⟨hl, hr⟩; exact ⟨by linarith, by linarith⟩

private lemma finiteClassSRG_classComp_subset_of_rightArc {𝒜 ℬ : Set HilbertOperator.{u}}
    (hne𝒜 : (classSRG 𝒜).Nonempty) (hneℬ : (classSRG ℬ).Nonempty)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (harc : HasRightArcProperty 𝒜 ∨ HasRightArcProperty ℬ) :
    finiteClassSRG (classComp 𝒜 ℬ) ⊆ finiteClassSRG 𝒜 * finiteClassSRG ℬ := by
    intro z hz; obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hz
    obtain ⟨A, B, hA, hB, hTop⟩ := mem_classComp_iff.mp hT; rw [hTop] at hzT
    obtain ⟨x, y, w, q, sgn, hw, hq, hxy, rfl⟩ := mem_finiteSRG_iff.mp hzT
    obtain ⟨u, hu, hwu⟩ := mem_opComp_iff.mp hw; obtain ⟨v, hv, hqv⟩ := mem_opComp_iff.mp hq
    have fin_ne : ∀ {𝒞 : Set HilbertOperator.{u}}, (classSRG 𝒞).Nonempty →
        OnePoint.infty ∉ classSRG 𝒞 → (finiteClassSRG 𝒞).Nonempty := fun ⟨p, hp⟩ hinf ↦ by
      induction p using OnePoint.rec with
      | infty => exact absurd hp hinf
      | coe c => exact ⟨c, hp⟩
    by_cases huv : u = v
    · subst huv; have hA_sv := (infty_not_mem_classSRG_iff.mp hinf𝒜) (HilbertOperator.of A) hA
      obtain rfl : w = q := isAtMostSingleValued_iff.mp hA_sv u hwu hqv
      obtain ⟨a, ha⟩ := fin_ne hne𝒜 hinf𝒜
      exact Set.mem_mul.mpr ⟨a, ha, 0, mem_finiteClassSRG_iff.mpr ⟨_, hB, mem_finiteSRG_iff.mpr
        ⟨x, y, u, u, true, hu, hv, hxy, (srgPoint_same_val x y u true).symm⟩⟩,
        by simp [srgPoint_same_val]⟩
    · by_cases hwq : w = q
      · subst hwq; obtain ⟨b, hb⟩ := fin_ne hneℬ hinfℬ
        exact Set.mem_mul.mpr ⟨0, mem_finiteClassSRG_iff.mpr ⟨_, hA, mem_finiteSRG_iff.mpr
          ⟨u, v, w, w, true, hwu, hqv, huv, (srgPoint_same_val u v w true).symm⟩⟩,
          b, hb, by simp [srgPoint_same_val]⟩
      · let z₁ := srgPoint w q u v true; let z₂ := srgPoint u v x y true
        have hz₁_mem : z₁ ∈ finiteClassSRG 𝒜 := mem_finiteClassSRG_iff.mpr
          ⟨_, hA, mem_finiteSRG_iff.mpr ⟨u, v, w, q, true, hwu, hqv, huv, rfl⟩⟩
        have hz₂_mem : z₂ ∈ finiteClassSRG ℬ := mem_finiteClassSRG_iff.mpr
          ⟨_, hB, mem_finiteSRG_iff.mpr ⟨x, y, u, v, true, hu, hv, hxy, rfl⟩⟩
        have htri := zeroedAngle_sub_le_and_le_add (sub_ne_zero.mpr hwq) (sub_ne_zero.mpr huv)
          (sub_ne_zero.mpr hxy)
        let θ₁ := zeroedAngle (w - q) (u - v); let θ₂ := zeroedAngle (u - v) (x - y)
        let θ := zeroedAngle (w - q) (x - y); let ε : ℝ := if sgn then 1 else -1
        have hε : |ε| = 1 := by dsimp only [ε]; cases sgn <;> norm_num
        have hnorms : ‖z₁‖ * ‖z₂‖ = ‖w - q‖ / ‖x - y‖ := by
          dsimp only [z₁, z₂]; rw [norm_srgPoint, norm_srgPoint]
          field_simp [(norm_sub_pos_iff.mpr huv).ne']
        have hexp : ∀ φ₁ φ₂ : ℝ,
            (((‖z₁‖ : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) *
              (((‖z₂‖ : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I)) =
              ((‖w - q‖ / ‖x - y‖ : ℝ) : ℂ) *
                Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I) := fun φ₁ φ₂ ↦ by
          calc (((‖z₁‖ : ℝ) : ℂ) * Complex.exp ((φ₁ : ℂ) * Complex.I)) *
                (((‖z₂‖ : ℝ) : ℂ) * Complex.exp ((φ₂ : ℂ) * Complex.I))
              = (((‖z₁‖ * ‖z₂‖ : ℝ) : ℂ)) * (Complex.exp ((φ₁ : ℂ) * Complex.I) *
                  Complex.exp ((φ₂ : ℂ) * Complex.I)) := by push_cast; ring
            _ = ((‖w - q‖ / ‖x - y‖ : ℝ) : ℂ) *
                  Complex.exp (((φ₁ + φ₂ : ℝ) : ℂ) * Complex.I) := by
                rw [hnorms, ← Complex.exp_add]; congr 2; push_cast; ring
        have hsgn_eq : ∀ a b c d : T.Space,
            (if sgn then srgPoint a b c d true else conj (srgPoint a b c d true)) =
              ((‖srgPoint a b c d true‖ : ℝ) : ℂ) *
                Complex.exp (((ε * zeroedAngle (a - b) (c - d) : ℝ) : ℂ) * Complex.I) := by
          intro a b c d; rw [norm_srgPoint]; dsimp only [ε]; cases sgn
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [conj_srgPoint, srgPoint_def]; simp [Complex.ofReal_div]
          · simp only [↓reduceIte]; rw [srgPoint_def]; simp [Complex.ofReal_div]
        have hε_eq : (if sgn then (1 : ℂ) else -1) = (ε : ℂ) := by cases sgn <;> simp [ε]
        rcases harc with hA_arc | hB_arc
        · refine Set.mem_mul.mpr ⟨_, rightArc_point_mem hA_arc huv hwq hz₁_mem htri.1 htri.2 ε hε,
            if sgn then z₂ else conj z₂,
            by cases sgn <;> [exact conj_mem_finiteClassSRG_iff.mpr hz₂_mem; exact hz₂_mem], ?_⟩
          dsimp only [z₁, z₂, θ, θ₂]; rw [hsgn_eq u v x y, hexp, srgPoint_def, hε_eq]
          congr 2; push_cast; ring
        · refine Set.mem_mul.mpr ⟨if sgn then z₁ else conj z₁,
            by cases sgn <;> [exact conj_mem_finiteClassSRG_iff.mpr hz₁_mem; exact hz₁_mem], _,
            rightArc_point_mem hB_arc hxy huv hz₂_mem (abs_sub_comm θ₁ θ₂ ▸ htri.1)
              (by linarith [htri.2]) ε hε, ?_⟩
          dsimp only [z₁, z₂, θ, θ₁]; rw [hsgn_eq w q u v, hexp, srgPoint_def, hε_eq]
          congr 2; push_cast; ring

private lemma classComp_classSmul_neg_left (𝒜 ℬ : Set HilbertOperator.{u}) :
    classComp (classSmul (-1) 𝒜) ℬ = classSmul (-1) (classComp 𝒜 ℬ) := by
  ext T; cases T with | mk H C =>
  change C ∈ onSpace H (classComp (classSmul (-1) 𝒜) ℬ) ↔
    C ∈ onSpace H (classSmul (-1) (classComp 𝒜 ℬ))
  rw [mem_onSpace_classComp_iff, mem_onSpace_classSmul_iff]
  simp_rw [mem_onSpace_classSmul_iff, mem_onSpace_classComp_iff]
  exact ⟨fun ⟨_, ⟨A, hA, rfl⟩, B, hB, hC⟩ ↦ ⟨opComp A B, ⟨A, hA, B, hB, rfl⟩,
      by rw [hC, opSmul_opComp]⟩,
    fun ⟨_, ⟨A, hA, B, hB, hD⟩, hC⟩ ↦ ⟨opSmul (-1) A, ⟨A, hA, rfl⟩, B, hB,
      by rw [← hC, hD, opSmul_opComp]⟩⟩

private lemma classComp_classCompSmul_neg_right (𝒜 ℬ : Set HilbertOperator.{u}) :
    classComp 𝒜 (classCompSmul (-1) ℬ) = classCompSmul (-1) (classComp 𝒜 ℬ) := by
  have hop : ∀ {H : Type u} [AddCommGroup H] [Module ℝ H] (A B : H → Set H),
      opComp A (compSmulOp (-1) B) = compSmulOp (-1) (opComp A B) := fun A B ↦ by
    funext x; ext w; simp [compSmulOp_def]
  ext T; cases T with | mk H C =>
  change C ∈ onSpace H (classComp 𝒜 (classCompSmul (-1) ℬ)) ↔
    C ∈ onSpace H (classCompSmul (-1) (classComp 𝒜 ℬ))
  rw [mem_onSpace_classComp_iff, mem_onSpace_classCompSmul_iff]
  simp_rw [mem_onSpace_classCompSmul_iff, mem_onSpace_classComp_iff]
  exact ⟨fun ⟨A, hA, _, ⟨B, hB, rfl⟩, hC⟩ ↦ ⟨opComp A B, ⟨A, hA, B, hB, rfl⟩, by rw [hC, hop]⟩,
    fun ⟨_, ⟨A, hA, B, hB, hD⟩, hC⟩ ↦
      ⟨A, hA, compSmulOp (-1) B, ⟨B, hB, rfl⟩, by rw [← hC, hD, hop]⟩⟩

/-- **Composition SRG theorem** (finite part): for SRG-full classes with nonempty finite SRGs
and `HasArcProperty 𝒜 ∨ HasArcProperty ℬ`, `finiteClassSRG (classComp 𝒜 ℬ) = finiteClassSRG 𝒜 *
finiteClassSRG ℬ`. -/
theorem finiteClassSRG_classComp_eq {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hne𝒜 : (classSRG 𝒜).Nonempty) (hneℬ : (classSRG ℬ).Nonempty)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (harc : HasArcProperty 𝒜 ∨ HasArcProperty ℬ) :
    finiteClassSRG (classComp 𝒜 ℬ) = finiteClassSRG 𝒜 * finiteClassSRG ℬ := by
  refine Set.Subset.antisymm ?_ (finiteClassSRG_mul_subset_classComp h𝒜 hℬ hinf𝒜 hinfℬ)
  have hneg : (-1 : ℝ) ≠ 0 := by norm_num
  have hneg_ne : ∀ {𝒞 : Set HilbertOperator.{u}}, (classSRG 𝒞).Nonempty →
      (OnePoint.smulRealSet (-1) (classSRG 𝒞)).Nonempty := fun ⟨p, hp⟩ ↦
    ⟨OnePoint.extSmulReal (-1) p, p, hp, rfl⟩
  rcases harc with (hA_r | hA_l) | (hB_r | hB_l)
  · exact finiteClassSRG_classComp_subset_of_rightArc hne𝒜 hneℬ hinf𝒜 hinfℬ (Or.inl hA_r)
  · intro z hz
    have hz' : ((-1 : ℝ) • z) ∈ finiteClassSRG (classComp (classSmul (-1) 𝒜) ℬ) := by
      rw [classComp_classSmul_neg_left, finiteClassSRG_classSmul hneg]; exact ⟨z, hz, rfl⟩
    have hsub := finiteClassSRG_classComp_subset_of_rightArc
      (by rw [classSRG_classSmul hneg]; exact hneg_ne hne𝒜) hneℬ
      (by rwa [classSRG_classSmul hneg, OnePoint.infty_mem_smulRealSet_iff]) hinfℬ
      (Or.inl (hasLeftArcProperty_iff_hasRightArcProperty_neg.mp hA_l)) hz'
    rw [finiteClassSRG_classSmul hneg] at hsub
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := Set.mem_mul.mp hsub
    exact ⟨a, ha, b, hb, by simpa [Complex.real_smul] using congrArg Neg.neg hab⟩
  · exact finiteClassSRG_classComp_subset_of_rightArc hne𝒜 hneℬ hinf𝒜 hinfℬ (Or.inr hB_r)
  · intro z hz
    have hz' : ((-1 : ℝ) • z) ∈ finiteClassSRG (classComp 𝒜 (classCompSmul (-1) ℬ)) := by
      rw [classComp_classCompSmul_neg_right, finiteClassSRG_classCompSmul hneg]; exact ⟨z, hz, rfl⟩
    have hsub := finiteClassSRG_classComp_subset_of_rightArc hne𝒜
      (by rw [classSRG_classCompSmul hneg]; exact hneg_ne hneℬ)
      hinf𝒜 (by rwa [classSRG_classCompSmul hneg, OnePoint.infty_mem_smulRealSet_iff])
      (Or.inr (hasLeftArcProperty_iff_hasRightArcProperty_classCompSmul_neg.mp hB_l)) hz'
    rw [finiteClassSRG_classCompSmul hneg] at hsub
    obtain ⟨a, ha, _, ⟨b, hb, rfl⟩, hab⟩ := Set.mem_mul.mp hsub
    exact ⟨a, ha, b, hb, by simpa [Complex.real_smul] using congrArg Neg.neg hab⟩

/-- Commuted composition SRG theorem (finite part): under the same hypotheses as
`finiteClassSRG_classComp_eq`, `finiteClassSRG (classComp ℬ 𝒜) = finiteClassSRG 𝒜 *
finiteClassSRG ℬ`. -/
theorem finiteClassSRG_classComp_comm_eq {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hne𝒜 : (classSRG 𝒜).Nonempty) (hneℬ : (classSRG ℬ).Nonempty)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (harc : HasArcProperty 𝒜 ∨ HasArcProperty ℬ) :
    finiteClassSRG (classComp ℬ 𝒜) = finiteClassSRG 𝒜 * finiteClassSRG ℬ := by
  rw [finiteClassSRG_classComp_eq hℬ h𝒜 hneℬ hne𝒜 hinfℬ hinf𝒜 harc.symm, mul_comm]

/-- **Composition SRG theorem** (extended complex plane):
`classSRG (classComp 𝒜 ℬ) = ((↑) : ℂ → OnePoint ℂ) '' (finiteClassSRG 𝒜 * finiteClassSRG ℬ)`. -/
theorem classSRG_classComp_eq {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hne𝒜 : (classSRG 𝒜).Nonempty) (hneℬ : (classSRG ℬ).Nonempty)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (harc : HasArcProperty 𝒜 ∨ HasArcProperty ℬ) :
    classSRG (classComp 𝒜 ℬ) = ((↑) : ℂ → OnePoint ℂ) '' (finiteClassSRG 𝒜 * finiteClassSRG ℬ) := by
  rw [classSRG_eq_image_finiteClassSRG_of_infty_notMem
      (infty_notMem_classSRG_classComp hinf𝒜 hinfℬ),
    finiteClassSRG_classComp_eq h𝒜 hℬ hne𝒜 hneℬ hinf𝒜 hinfℬ harc]

/-- Order-commutativity of `classSRG (classComp 𝒜 ℬ)` under the hypotheses of
`classSRG_classComp_eq`. -/
theorem classSRG_classComp_comm {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) (hℬ : IsSRGFull ℬ)
    (hne𝒜 : (classSRG 𝒜).Nonempty) (hneℬ : (classSRG ℬ).Nonempty)
    (hinf𝒜 : OnePoint.infty ∉ classSRG 𝒜) (hinfℬ : OnePoint.infty ∉ classSRG ℬ)
    (harc : HasArcProperty 𝒜 ∨ HasArcProperty ℬ) :
    classSRG (classComp 𝒜 ℬ) = classSRG (classComp ℬ 𝒜) := by
  rw [classSRG_classComp_eq h𝒜 hℬ hne𝒜 hneℬ hinf𝒜 hinfℬ harc,
    classSRG_eq_image_finiteClassSRG_of_infty_notMem (infty_notMem_classSRG_classComp hinfℬ hinf𝒜),
    finiteClassSRG_classComp_comm_eq h𝒜 hℬ hne𝒜 hneℬ hinf𝒜 hinfℬ harc]

/-! ### Arc-Property Sharpness Counterexample -/

/-- `imagUnitClass` satisfies neither the right-arc property nor the left-arc property. -/
theorem not_hasArcProperty_imagUnitClass : ¬ HasArcProperty imagUnitClass.{u} := by
  have hI : Complex.I ∈ finiteClassSRG imagUnitClass.{u} := by
    rw [finiteClassSRG_imagUnitClass]; simp
  rintro (⟨_, hr⟩ | ⟨_, hl⟩)
  · have h1 := hr Complex.I hI (Complex.norm_mem_rightArc Complex.I)
    rw [finiteClassSRG_imagUnitClass] at h1; simp [Complex.ext_iff] at h1
  · have hm1 := hl Complex.I hI (Complex.neg_norm_mem_leftArc Complex.I)
    rw [finiteClassSRG_imagUnitClass] at hm1; simp [Complex.ext_iff] at hm1

/-- Sharpness witness for compositions: `finiteClassSRG (classComp imagUnitClass imagUnitClass)`
equals the unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem finiteClassSRG_classComp_imagUnitClass :
    finiteClassSRG (classComp imagUnitClass.{u} imagUnitClass.{u}) = Metric.sphere (0 : ℂ) 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz; obtain ⟨T, hT, hzT⟩ := mem_finiteClassSRG_iff.mp hz
    obtain ⟨A, B, hA, hB, hTop⟩ := mem_classComp_iff.mp hT; rw [hTop] at hzT
    obtain ⟨x, y, w, q, sgn, hw, hq, hxy, rfl⟩ := mem_finiteSRG_iff.mp hzT
    obtain ⟨u, hu, hwu⟩ := mem_opComp_iff.mp hw; obtain ⟨v, hv, hqv⟩ := mem_opComp_iff.mp hq
    rw [mem_imagUnitClass_iff, HilbertOperator.of_op] at hA hB
    have hdx_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy; have hnorm_eq : ‖w - q‖ = ‖x - y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) hdx_pos.le).mp ((hA hwu hqv).1.trans (hB hu hv).1)
    rw [Metric.mem_sphere, dist_zero_right, norm_srgPoint, hnorm_eq, div_self hdx_pos.ne']
  · intro z hz; rw [Metric.mem_sphere, dist_zero_right] at hz
    let e₀ := basis3.{u} 0; let e₁ := basis3.{u} 1; let e₂ := basis3.{u} 2
    let w₀ : E3.{u} := z.re • e₀ + z.im • e₂; have hw₀_norm : ‖w₀‖ ^ 2 = 1 := by
      dsimp only [w₀]
      rw [norm_sq_linComb3 (by decide) z.re z.im, ← norm_sq_complex_eq, hz, one_pow]
    have hw₀_in : ⟪w₀, e₁⟫_ℝ = 0 := by
      dsimp only [w₀, e₀, e₁, e₂]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_basis3, inner_basis3]
      norm_num
    let Aop := twoPointOp (0 : E3.{u}) e₁ 0 w₀; let Bop := twoPointOp (0 : E3.{u}) e₀ 0 e₁
    have hB : Bop ∈ onSpace E3.{u} imagUnitClass.{u} := twoPointOp_zero_basis3_mem_imagUnitClass
      (norm_sq_basis3 1) (by rw [inner_basis3]; norm_num)
    have hA : Aop ∈ onSpace E3.{u} imagUnitClass.{u} :=
      twoPointOp_zero_basis3_mem_imagUnitClass hw₀_norm hw₀_in
    let p := srgPoint w₀ 0 e₀ 0 true; have hp_re : p.re = z.re := by
      dsimp only [p, w₀, e₀, e₂]
      rw [srgPoint_re _ _ (basis3_ne_zero 0) true, sub_zero, sub_zero, ← real_inner_self_eq_norm_sq,
        inner_basis3, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_basis3,
        inner_basis3]; simp
    have hp_norm : ‖p‖ ^ 2 = ‖z‖ ^ 2 := by
      have he₀_norm : ‖e₀‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
        (by simpa using norm_sq_basis3 0)
      dsimp only [p]
      rw [norm_srgPoint, sub_zero, sub_zero, he₀_norm, div_one, hw₀_norm, hz, one_pow]
    have hp_fin : p ∈ finiteClassSRG (classComp imagUnitClass.{u} imagUnitClass.{u}) :=
      mem_finiteClassSRG_iff.mpr ⟨HilbertOperator.of (opComp Aop Bop),
        mem_classComp_iff.mpr ⟨Aop, Bop, mem_onSpace_iff.mp hA, mem_onSpace_iff.mp hB, rfl⟩,
        mem_finiteSRG_iff.mpr ⟨e₀, 0, w₀, 0, true,
          mem_opComp_iff.mpr ⟨e₁, mem_twoPointOp_iff.mpr (Or.inr ⟨rfl, rfl⟩),
            mem_twoPointOp_iff.mpr (Or.inr ⟨rfl, rfl⟩)⟩,
          mem_opComp_iff.mpr ⟨0, mem_twoPointOp_iff.mpr (Or.inl ⟨rfl, rfl⟩),
            mem_twoPointOp_iff.mpr (Or.inl ⟨rfl, rfl⟩)⟩, basis3_ne_zero 0, rfl⟩⟩
    rcases eq_or_eq_conj_of_re_eq_of_norm_sq_eq hp_re.symm hp_norm.symm with hzp | hzp <;>
      rw [hzp] <;> [exact hp_fin; exact conj_mem_finiteClassSRG_iff.mpr hp_fin]

/-- Strict containment `finiteClassSRG imagUnitClass * finiteClassSRG imagUnitClass ⊂
finiteClassSRG (classComp imagUnitClass imagUnitClass)`. -/
theorem finiteClassSRG_mul_ssubset_classComp_imagUnitClass :
    finiteClassSRG imagUnitClass.{u} * finiteClassSRG imagUnitClass.{u} ⊂
      finiteClassSRG (classComp imagUnitClass.{u} imagUnitClass.{u}) := by
  refine ⟨finiteClassSRG_mul_subset_classComp isSRGFull_imagUnitClass isSRGFull_imagUnitClass
    infty_notMem_classSRG_imagUnitClass infty_notMem_classSRG_imagUnitClass, ?_⟩
  intro hsub
  have hI : Complex.I ∈ finiteClassSRG (classComp imagUnitClass.{u} imagUnitClass.{u}) := by
    rw [finiteClassSRG_classComp_imagUnitClass, Metric.mem_sphere, dist_zero_right, Complex.norm_I]
  obtain ⟨z₁, hz₁, z₂, hz₂, heq⟩ := Set.mem_mul.mp (hsub hI)
  rw [finiteClassSRG_imagUnitClass] at hz₁ hz₂
  rcases hz₁ with rfl | rfl <;> rcases hz₂ with rfl | rfl <;>
    have him := congrArg Complex.im heq <;> simp at him

/-! ### Cardioid of Firmly Nonexpansive Composition -/

/-- The cardioid set `{r exp(i φ) | φ ∈ [-π, π], 0 ≤ r ≤ cos(φ / 2)^2} ⊆ ℂ`. -/
noncomputable def cardioidSet : Set ℂ := {z : ℂ | ∃ φ ∈ Set.Icc (-Real.pi) Real.pi,
  ∃ r ∈ Set.Icc 0 (Real.cos (φ / 2) ^ 2), z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)}

theorem cardioidSet_def : cardioidSet = {z : ℂ | ∃ φ ∈ Set.Icc (-Real.pi) Real.pi,
    ∃ r ∈ Set.Icc 0 (Real.cos (φ / 2) ^ 2), z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)} := rfl

@[simp, grind =] theorem mem_cardioidSet_iff {z : ℂ} : z ∈ cardioidSet ↔
    ∃ φ ∈ Set.Icc (-Real.pi) Real.pi, ∃ r ∈ Set.Icc 0 (Real.cos (φ / 2) ^ 2),
      z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := Iff.rfl

private lemma mem_cardioidSet_of_norm_sq {z : ℂ} (hz : 2 * ‖z‖ ^ 2 ≤ ‖z‖ + z.re) :
    z ∈ cardioidSet := by
  rcases eq_or_ne z 0 with rfl | hzne
  · exact ⟨0, ⟨neg_nonpos.mpr Real.pi_nonneg, Real.pi_nonneg⟩, 0, ⟨le_rfl, sq_nonneg _⟩, by simp⟩
  · have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hcos : 1 + Real.cos (Complex.arg z) = 2 * Real.cos (Complex.arg z / 2) ^ 2 := by
      have h := Real.cos_two_mul (Complex.arg z / 2)
      rw [show 2 * (Complex.arg z / 2) = Complex.arg z by ring] at h; linarith
    have hsum : ‖z‖ + z.re = 2 * ‖z‖ * Real.cos (Complex.arg z / 2) ^ 2 := by
      rw [← Complex.norm_mul_cos_arg z]; linear_combination ‖z‖ * hcos
    have hmul : 2 * ‖z‖ * ‖z‖ ≤ 2 * ‖z‖ * Real.cos (Complex.arg z / 2) ^ 2 := by
      rw [← hsum]; linarith [hz, show 2 * ‖z‖ * ‖z‖ = 2 * ‖z‖ ^ 2 by ring]
    exact ⟨Complex.arg z, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩,
      ‖z‖, ⟨hnorm_pos.le, le_of_mul_le_mul_left hmul (by positivity)⟩,
      (Complex.norm_mul_exp_arg_mul_I z).symm⟩

private lemma norm_sq_le_of_polar {z : ℂ} {φ r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ Real.cos (φ / 2) ^ 2) (hz : z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :
    2 * ‖z‖ ^ 2 ≤ ‖z‖ + z.re := by
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_of_nonneg hr0, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_re : z.re = r * Real.cos φ := by
    rw [hz, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, Complex.I_im]; ring
  have hcos : 1 + Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 := by
    have h := Real.cos_two_mul (φ / 2); rw [show 2 * (φ / 2) = φ by ring] at h; linarith
  have hsum : ‖z‖ + z.re = 2 * r * Real.cos (φ / 2) ^ 2 := by
    rw [hnorm, hz_re]; linear_combination r * hcos
  rw [hsum, hnorm]; nlinarith [mul_le_mul_of_nonneg_left hr1 (by positivity : 0 ≤ 2 * r)]

/-- Equivalence of `cardioidSet` with the unrestricted-angle polar description. -/
theorem cardioidSet_eq_polar_univ : cardioidSet = {z : ℂ | ∃ φ : ℝ,
    ∃ r ∈ Set.Icc 0 (Real.cos (φ / 2) ^ 2), z = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)} :=
  Set.Subset.antisymm (fun _ ⟨φ, _, r, hr, hz⟩ ↦ ⟨φ, r, hr, hz⟩)
    (fun _ ⟨_, _, ⟨hr0, hr1⟩, hz⟩ ↦ mem_cardioidSet_of_norm_sq (norm_sq_le_of_polar hr0 hr1 hz))

/-- Algebraic characterization of `cardioidSet`: `z ∈ cardioidSet ↔ 2 * ‖z‖ ^ 2 ≤ ‖z‖ + z.re`. -/
theorem mem_cardioidSet_iff_norm_sq {z : ℂ} : z ∈ cardioidSet ↔ 2 * ‖z‖ ^ 2 ≤ ‖z‖ + z.re :=
  ⟨fun ⟨_, _, _, ⟨hr0, hr1⟩, hz⟩ ↦ norm_sq_le_of_polar hr0 hr1 hz, mem_cardioidSet_of_norm_sq⟩

/-- **Cardioid theorem** (finite SRG): the finite SRG of the composition of two `(1 / 2)`-averaged
(firmly nonexpansive) operator classes equals `cardioidSet`. -/
theorem finiteClassSRG_classComp_averagedClass_half :
    finiteClassSRG (classComp (averagedClass.{u} (1 / 2)) (averagedClass.{u} (1 / 2))) =
      cardioidSet := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hne : (classSRG (averagedClass.{u} (1 / 2))).Nonempty := by
    rw [classSRG_averagedClass hhalf]
    exact ⟨((1 / 2 : ℂ) : OnePoint ℂ), ⟨1 / 2, by norm_num [Metric.mem_closedBall], rfl⟩⟩
  have hinf : OnePoint.infty ∉ classSRG (averagedClass.{u} (1 / 2)) := by
    rw [classSRG_averagedClass hhalf]; simp
  rw [finiteClassSRG_classComp_eq (isSRGFull_averagedClass hhalf) (isSRGFull_averagedClass hhalf)
    hne hne hinf hinf (Or.inl (hasRightArcProperty_averagedClass hhalf).hasArcProperty),
    finiteClassSRG_averagedClass hhalf]
  have hball_iff : ∀ w : ℂ, w ∈ Metric.closedBall ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) (1 / 2) ↔
      ‖w‖ ^ 2 ≤ w.re := fun w ↦ by
    rw [show (1 - (1 / 2 : ℝ) : ℝ) = (1 / 2 : ℝ) by norm_num, Metric.mem_closedBall, dist_eq_norm,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num), norm_sq_complex_eq (w - ((1 / 2 : ℝ) : ℂ)),
      norm_sq_complex_eq w, Complex.sub_re, Complex.sub_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, sub_zero]; constructor <;> intro h <;> linarith
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨w₁, hw₁, w₂, hw₂, rfl⟩; rw [hball_iff] at hw₁ hw₂; rw [mem_cardioidSet_iff_norm_sq]
    have hcs : (conj w₁ * w₂).re ≤ ‖w₁‖ * ‖w₂‖ := by
      have h := Complex.re_le_norm (conj w₁ * w₂); rwa [norm_mul, Complex.norm_conj] at h
    have hid : 2 * (w₁.re * w₂.re) = (w₁ * w₂).re + (conj w₁ * w₂).re := by
      simp [Complex.mul_re]; ring
    have hmul_sq : ‖w₁ * w₂‖ ^ 2 ≤ w₁.re * w₂.re := by
      rw [norm_mul, mul_pow]; exact mul_le_mul hw₁ hw₂ (sq_nonneg _) ((sq_nonneg _).trans hw₁)
    linarith [hmul_sq, hcs, hid, norm_mul w₁ w₂]
  · intro z hz; obtain ⟨φ, hφ, r, ⟨hr0, hr1⟩, rfl⟩ := mem_cardioidSet_iff.mp hz
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have h0 : (0 : ℂ) ∈ Metric.closedBall ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) (1 / 2) := by
        rw [hball_iff]; simp
      exact ⟨0, h0, 0, h0, by simp⟩
    · have hsr_le : √r ≤ Real.cos (φ / 2) := (sq_le_sq₀ (Real.sqrt_nonneg r)
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩)).mp
        (by rwa [Real.sq_sqrt hr0])
      let w : ℂ := (√r : ℂ) * Complex.exp ((φ / 2 : ℝ) * Complex.I)
      have hw_mem : w ∈ Metric.closedBall ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) (1 / 2) := by
        rw [hball_iff]; have hnw : ‖w‖ = √r := by dsimp only [w]; rw [norm_mul,
          Complex.norm_of_nonneg (Real.sqrt_nonneg r), Complex.norm_exp_ofReal_mul_I, mul_one]
        have hw_re : w.re = √r * Real.cos (φ / 2) := by
          dsimp only [w]; rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
            Complex.I_re, Complex.I_im]; ring
        rw [hnw, hw_re, sq]; exact mul_le_mul_of_nonneg_left hsr_le (Real.sqrt_nonneg r)
      refine ⟨w, hw_mem, w, hw_mem, ?_⟩
      calc ((√r : ℂ) * Complex.exp ((φ / 2 : ℝ) * Complex.I)) *
            ((√r : ℂ) * Complex.exp ((φ / 2 : ℝ) * Complex.I))
          = ((√r * √r : ℝ) : ℂ) * (Complex.exp ((φ / 2 : ℝ) * Complex.I) *
              Complex.exp ((φ / 2 : ℝ) * Complex.I)) := by push_cast; ring
        _ = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
            rw [Real.mul_self_sqrt hr0, ← Complex.exp_add]; congr 2; push_cast; ring

/-- **Cardioid theorem** (extended complex plane):
`classSRG (classComp (averagedClass (1 / 2)) (averagedClass (1 / 2))) =
((↑) : ℂ → OnePoint ℂ) '' cardioidSet`. -/
theorem classSRG_classComp_averagedClass_half :
    classSRG (classComp (averagedClass.{u} (1 / 2)) (averagedClass.{u} (1 / 2))) =
      ((↑) : ℂ → OnePoint ℂ) '' cardioidSet := by
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hinf : OnePoint.infty ∉ classSRG (averagedClass.{u} (1 / 2)) := by
    rw [classSRG_averagedClass hhalf]; simp
  rw [classSRG_eq_image_finiteClassSRG_of_infty_notMem (infty_notMem_classSRG_classComp hinf hinf),
    finiteClassSRG_classComp_averagedClass_half]

/-- Composition of two `(1 / 2)`-averaged (firmly nonexpansive) operator classes is strictly
contained in `averagedClass (2 / 3)`. -/
theorem classComp_averagedClass_half_ssubset_two_thirds :
    classComp (averagedClass.{u} (1 / 2)) (averagedClass.{u} (1 / 2)) ⊂
      averagedClass.{u} (2 / 3) := by
  have htwo_thirds : (2 / 3 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  refine ⟨?_, ?_⟩
  · intro T hT; refine (isSRGFull_averagedClass htwo_thirds T).mpr fun z hz ↦ ?_
    have hcomp := srg_subset_classSRG hT hz; rw [classSRG_classComp_averagedClass_half] at hcomp
    obtain ⟨w, hw, rfl⟩ := hcomp; rw [mem_cardioidSet_iff_norm_sq] at hw
    rw [classSRG_averagedClass htwo_thirds]; refine ⟨w, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      show (1 - (2 / 3 : ℝ) : ℝ) = 1 / 3 by norm_num]
    have hdiff : 9 * ‖w - ((1 / 3 : ℝ) : ℂ)‖ ^ 2 = (3 * w.re - 1) ^ 2 + 9 * w.im ^ 2 := by
      rw [norm_sq_complex_eq, Complex.sub_re, Complex.sub_im]; simp; ring
    refine (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 9)).mp ?_
    rw [hdiff]; nlinarith [sq_nonneg (‖w‖ - 1), (norm_sq_complex_eq w).symm, hw]
  · intro hsub; let c : ℝ := -1 / 3
    have hop_mem : HilbertOperator.of (complexMulOpULift.{u} (c : ℂ)) ∈
        averagedClass.{u} (2 / 3) := by
      refine (isSRGFull_averagedClass htwo_thirds _).mpr ?_
      rw [srg_hilbertOperator_of, srg_complexMulOpULift, classSRG_averagedClass htwo_thirds]
      rintro _ (rfl | rfl) <;> refine ⟨(c : ℂ), ?_, by simp⟩ <;>
        · rw [Metric.mem_closedBall, dist_eq_norm]; norm_num [c]
    have hfin : (c : ℂ) ∈
        finiteClassSRG (classComp (averagedClass.{u} (1 / 2)) (averagedClass.{u} (1 / 2))) := by
      refine mem_finiteClassSRG_iff.mpr ⟨_, hsub hop_mem, ?_⟩
      rw [finiteSRG_def, OnePoint.mem_finitePart_iff, srg_hilbertOperator_of,
        srg_complexMulOpULift]
      exact Or.inl rfl
    rw [finiteClassSRG_classComp_averagedClass_half, mem_cardioidSet_iff_norm_sq] at hfin
    norm_num [c] at hfin

end MonotoneOperator

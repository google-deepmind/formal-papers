module

public import PaperLib.Topology.MetricSpace.Correspondence

/-!
# Scaled Metrics, $\ell^1$- and $\ell^2$-Products, and Isometric Realizations

This module develops nonnegative metric rescalings, binary $\ell^1$- and Euclidean $\ell^2$-products
of pseudometric spaces together with their topological, diameter, and properness permanence
properties, metric separation quotient bridges, and isometric realizations with the
Burago–Burago–Ivanov correspondence formula on arbitrary metric spaces.

## Main declarations

- `Metric.ScaledMetric`: nonnegative rescaling $r X$ of a pseudometric space, with
  `Metric.ScaledMetric.homeomorphVal`, `Metric.ScaledMetric.ediam_univ`,
  `Metric.ScaledMetric.diam_univ`, `Metric.ScaledMetric.instBoundedSpace`,
  `Metric.ScaledMetric.instProperSpace`, and `Metric.ScaledMetric.instPathConnectedSpace`.
- `Metric.correspondenceEGHDist_separationQuotient`, `Metric.diam_univ_separationQuotient`,
  `Metric.separationQuotientScaledMetricZeroIsometryEquiv`,
  `Metric.separationQuotientScaledMetricIsometryEquiv`: separation quotient bridges identifying
  $0 \cdot X / {\approx}$ with `PUnit` for nonempty `X` and $r X / {\approx}$ with $r X$ for
  $r \ne 0$.
- `Metric.ProdL1`, `Metric.ProdL2`: binary $\ell^1$-product $X \times_{\ell^1} Y$ and Euclidean
  $\ell^2$-product $X \times_{\ell^2} Y$ inducing the product uniformity and topology, with
  `Metric.ProdL1.ediam_univ`, `Metric.ProdL1.diam_univ`, and permanence of boundedness, properness,
  and path-connectedness.
- `Metric.GHRealization`, `Metric.realizationEGHDist`, `Metric.hausdorffEDist_eq_iInf_thickening`,
  `Metric.realizationEGHDist_eq_correspondenceEGHDist`,
  `Metric.two_mul_realizationEGHDist_eq_iInf_edistortion`: isometric realizations, open-thickening
  Hausdorff formula, the Burago–Burago–Ivanov correspondence identity on arbitrary metric spaces,
  zero-distance congruence, and non-isometric zero-distance and infinite-distance witnesses.

## Source correspondence

- `Metric.ScaledMetric`, `Metric.ScaledMetric.ofVal`,
  `Metric.ScaledMetric.equivVal`, `Metric.ScaledMetric.instPseudoMetricSpace`,
  `Metric.ScaledMetric.instMetricSpace`, `Metric.correspondenceEGHDist_separationQuotient`,
  `Metric.diam_univ_separationQuotient`, `Metric.separationQuotientScaledMetricZeroIsometryEquiv`,
  `Metric.nonempty_separationQuotient_scaledMetric_zero_isometryEquiv`,
  `Metric.separationQuotientScaledMetricIsometryEquiv`, `Metric.ProdL1`, `Metric.ProdL1.equivProd`,
  `Metric.ProdL1.instPseudoMetricSpace`, `Metric.ProdL1.instMetricSpace`,
  `Metric.ProdL1.isometryEquivOfIsometryEquiv`, `Metric.ProdL1.realPUnitIsometryEquiv`,
  `Metric.ProdL1.negFstIsometryEquiv`, `Metric.ProdL2`, `Metric.ProdL2.equivProd`,
  `Metric.ProdL2.instPseudoMetricSpace`, `Metric.ProdL2.instMetricSpace`
- `Metric.ProdL1.homeomorphProd`,
  `Metric.ProdL2.homeomorphProd`, `Metric.ProdL2.max_dist_le_dist`,
  `Metric.ProdL2.dist_le_add_dist`, `Metric.ScaledMetric.ediam_univ`,
  `Metric.ScaledMetric.diam_univ`, `Metric.ProdL1.ediam_univ`, `Metric.ProdL1.diam_univ`,
  `Metric.ScaledMetric.homeomorphVal`, `Metric.ScaledMetric.instBoundedSpace`,
  `Metric.ScaledMetric.instProperSpace`, `Metric.ScaledMetric.instPathConnectedSpace`,
  `Metric.ProdL1.instBoundedSpace`, `Metric.ProdL1.instProperSpace`,
  `Metric.ProdL1.instPathConnectedSpace`
- `Metric.hausdorffEDist_eq_iInf_thickening`,
  `Metric.GHRealization`, `Metric.GHRealization.ofIsometry`, `Metric.realizationEGHDist`,
  `Metric.realizationEGHDist_def`, `Metric.realizationEGHDist_eq_iInf_hausdorffEDist`
-
  `Metric.correspondenceEGHDist_le_hausdorffEDist_of_isometry`,
  `Metric.realizationEGHDist_eq_correspondenceEGHDist`,
  `Metric.two_mul_realizationEGHDist_eq_iInf_edistortion`,
  `Metric.correspondenceEGHDist_eq_of_zero_left`, `Metric.correspondenceEGHDist_eq_of_zero_right`,
  `Metric.correspondenceEGHDist_eq_zero_of_surjective_dist_eq`,
  `Metric.correspondenceEGHDist_eq_zero_of_isometryEquiv`,
  `Metric.correspondenceEGHDist_isometryEquiv_left`,
  `Metric.correspondenceEGHDist_isometryEquiv_right`,
  `Metric.correspondenceEGHDist_Ioo_Icc_zero_one`,
  `Metric.isEmpty_isometryEquiv_Ioo_Icc_zero_one`, `Metric.correspondenceEGHDist_punit_real`

## References

* Ivan N. Mikhailov, *Geodesic in the Gromov-Hausdorff class for which the real line is an
  interior point*, arXiv:2510.22707 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open scoped ENNReal NNReal Topology Uniformity

universe u v w

namespace Metric

/-! ### Scaled Pseudometric Spaces -/

/-- Type copy of `X` whose pseudometric is rescaled by $r \in \mathbb{R}_{\ge 0}$. -/
@[ext] structure ScaledMetric (r : ℝ≥0) (X : Type*) where
  /-- Underlying element of `X`. -/
  val : X

namespace ScaledMetric

/-- Canonical wrapper sending $x \in X$ to `ScaledMetric r X`. -/
def ofVal (r : ℝ≥0) {X : Type*} (x : X) : ScaledMetric r X := ⟨x⟩

/-- Equational unfolding of `Metric.ScaledMetric.ofVal`. -/
theorem ofVal_def (r : ℝ≥0) {X : Type*} (x : X) : ofVal r x = ⟨x⟩ := rfl

@[simp, grind =] theorem ofVal_val (r : ℝ≥0) {X : Type*} (x : X) : (ofVal r x).val = x := rfl

@[simp, grind =] theorem val_ofVal {r : ℝ≥0} {X : Type*} (x : ScaledMetric r X) :
    ofVal r x.val = x := rfl

/-- Canonical bijection between `ScaledMetric r X` and `X`. -/
def equivVal (r : ℝ≥0) (X : Type*) : ScaledMetric r X ≃ X :=
  ⟨val, ofVal r, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivVal_apply {r : ℝ≥0} {X : Type*} (x : ScaledMetric r X) :
    equivVal r X x = x.val := rfl

@[simp, grind =] theorem equivVal_symm_apply {r : ℝ≥0} {X : Type*} (x : X) :
    (equivVal r X).symm x = ofVal r x := rfl

/-- `ScaledMetric r X` inherits nonemptiness from `X`. -/
instance instNonempty {r : ℝ≥0} {X : Type*} [Nonempty X] : Nonempty (ScaledMetric r X) :=
  (equivVal r X).nonempty

/-- `ScaledMetric r X` inherits a default element from `X`. -/
instance instInhabited {r : ℝ≥0} {X : Type*} [Inhabited X] : Inhabited (ScaledMetric r X) :=
  ⟨⟨default⟩⟩

/-- `ScaledMetric r X` is a subsingleton whenever `X` is. -/
instance instSubsingleton {r : ℝ≥0} {X : Type*} [Subsingleton X] :
    Subsingleton (ScaledMetric r X) := (equivVal r X).subsingleton

section PseudoMetricSpace

variable {r : ℝ≥0} {X : Type*} [PseudoMetricSpace X]

/-- Rescaled pseudometric space structure on `ScaledMetric r X`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (ScaledMetric r X) where
  dist x y := (r : ℝ) * dist x.val y.val
  edist x y := (r : ℝ≥0∞) * edist x.val y.val
  dist_self x := by simp
  dist_comm x y := by simp [dist_comm]
  dist_triangle x y z := by
    linarith [mul_le_mul_of_nonneg_left (dist_triangle x.val y.val z.val) r.coe_nonneg]
  edist_dist x y := by
    rw [edist_dist, ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

@[simp, grind =] theorem dist_eq (x y : ScaledMetric r X) :
    dist x y = (r : ℝ) * dist x.val y.val := rfl

/-- Distance between two constructor elements of `ScaledMetric r X`. -/
theorem dist_mk (x y : X) : dist (⟨x⟩ : ScaledMetric r X) ⟨y⟩ = (r : ℝ) * dist x y := rfl

@[simp, grind =] theorem edist_eq (x y : ScaledMetric r X) :
    edist x y = (r : ℝ≥0∞) * edist x.val y.val := rfl

variable (r) in
/-- The canonical map `ofVal r : X → ScaledMetric r X` is $r$-Lipschitz for every $r \ge 0$. -/
theorem lipschitzWith_ofVal : LipschitzWith r (ofVal r : X → ScaledMetric r X) := fun _ _ ↦ le_rfl

variable (r) in
/-- The canonical map `ofVal r : X → ScaledMetric r X` is continuous for every $r \ge 0$. -/
theorem continuous_ofVal : Continuous (ofVal r : X → ScaledMetric r X) :=
  (lipschitzWith_ofVal r).continuous

/-- `ScaledMetric r X` is path-connected for all $r \ge 0$ whenever `X` is path-connected. -/
instance instPathConnectedSpace [PathConnectedSpace X] : PathConnectedSpace (ScaledMetric r X) :=
  (equivVal r X).symm.surjective.pathConnectedSpace (continuous_ofVal r)

variable (r X) in
/-- When $r \ne 0$, `ScaledMetric r X` is homeomorphic to `X`. -/
def homeomorphVal [NeZero r] : ScaledMetric r X ≃ₜ X where
  toEquiv := equivVal r X
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := r⁻¹) fun x y ↦ by
    change dist x.val y.val ≤ (r⁻¹ : ℝ≥0) * ((r : ℝ) * dist x.val y.val)
    rw [NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr (NeZero.ne r)),
      one_mul]).continuous
  continuous_invFun := continuous_ofVal r

@[simp] theorem homeomorphVal_apply [NeZero r] (x : ScaledMetric r X) :
    homeomorphVal r X x = x.val := rfl

@[simp] theorem homeomorphVal_symm_apply [NeZero r] (x : X) :
    (homeomorphVal r X).symm x = ofVal r x := rfl

/-- `ScaledMetric r X` is bounded whenever `X` is bounded. -/
instance instBoundedSpace [BoundedSpace X] : BoundedSpace (ScaledMetric r X) where
  bounded_univ := by
    obtain ⟨C, hC⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
    exact isBounded_iff.mpr ⟨(r : ℝ) * max C 0, fun _ _ _ _ ↦
      mul_le_mul_of_nonneg_left ((hC trivial trivial).trans (le_max_left C 0)) r.coe_nonneg⟩

/-- When $r \ne 0$ and `X` is a proper space, `ScaledMetric r X` is a proper space. -/
instance instProperSpace [ProperSpace X] [NeZero r] : ProperSpace (ScaledMetric r X) where
  isCompact_closedBall x R := by
    have hr : 0 < (r : ℝ) := NNReal.coe_pos.mpr (pos_of_ne_zero (NeZero.ne r))
    have hball : closedBall x R = ofVal r '' closedBall x.val (R / (r : ℝ)) := by
      ext y
      simp only [mem_closedBall, dist_eq, Set.mem_image]
      exact ⟨fun hy ↦ ⟨y.val, (le_div_iff₀' hr).mpr hy, rfl⟩,
        fun ⟨_, hz, hy⟩ ↦ hy ▸ (le_div_iff₀' hr).mp hz⟩
    rw [hball]
    exact (isCompact_closedBall x.val (R / (r : ℝ))).image (continuous_ofVal r)

variable (r) in
/-- The extended diameter of `Set.univ` in `ScaledMetric r X` equals $r \cdot \mathrm{ediam}(X)$
(with $0 \cdot \infty = 0$ at $r = 0$). -/
theorem ediam_univ :
    ediam (Set.univ : Set (ScaledMetric r X)) = (r : ℝ≥0∞) * ediam (Set.univ : Set X) := by
  refine le_antisymm (ediam_le fun x _ y _ ↦ ?_) ?_
  · rw [edist_eq]
    exact mul_le_mul_of_nonneg_left (edist_le_ediam_of_mem trivial trivial) bot_le
  · conv_lhs => simp only [ediam, Set.mem_univ, iSup_pos, ENNReal.mul_iSup]
    refine iSup_le fun x ↦ iSup_le fun y ↦ ?_
    rw [← edist_eq (⟨x⟩ : ScaledMetric r X) ⟨y⟩]
    exact edist_le_ediam_of_mem (Set.mem_univ _) (Set.mem_univ _)

variable (r) in
/-- The diameter of `Set.univ` in `ScaledMetric r X` equals $r \cdot \mathrm{diam}(X)$. -/
theorem diam_univ :
    diam (Set.univ : Set (ScaledMetric r X)) = (r : ℝ) * diam (Set.univ : Set X) := by
  rw [diam, diam, ediam_univ r, ENNReal.toReal_mul, ENNReal.coe_toReal]

end PseudoMetricSpace

/-- When $r \ne 0$ and `X` is a metric space, `ScaledMetric r X` is a metric space. -/
instance instMetricSpace {r : ℝ≥0} {X : Type*} [MetricSpace X] [NeZero r] :
    MetricSpace (ScaledMetric r X) where
  eq_of_dist_eq_zero h := ScaledMetric.ext <| eq_of_dist_eq_zero <|
    ((mul_eq_zero.mp h).resolve_left (NNReal.coe_ne_zero.mpr (NeZero.ne r)))

/-- `ScaledMetric r X` inherits nontriviality from `X`. -/
instance instNontrivial {r : ℝ≥0} {X : Type*} [Nontrivial X] : Nontrivial (ScaledMetric r X) :=
  (equivVal r X).nontrivial

/-- Injectivity characterization for `Metric.ScaledMetric.ofVal`. -/
@[simp, grind =] theorem ofVal_inj {r : ℝ≥0} {X : Type*} {x y : X} :
    ofVal r x = ofVal r y ↔ x = y :=
  (equivVal r X).symm.injective.eq_iff

/-- Injectivity characterization for `Metric.ScaledMetric.val`. -/
@[simp, grind =] theorem val_inj {r : ℝ≥0} {X : Type*} {a b : ScaledMetric r X} :
    a.val = b.val ↔ a = b :=
  (equivVal r X).injective.eq_iff

section ScaledIsometryEquiv
variable {X : Type*} [PseudoMetricSpace X]

/-- For $r \ne 0$, the projection `val : ScaledMetric r X → X` is $r^{-1}$-Lipschitz. -/
theorem lipschitzWith_val (r : ℝ≥0) [NeZero r] :
    LipschitzWith r⁻¹ (val : ScaledMetric r X → X) :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    change dist a.val b.val ≤ (r⁻¹ : ℝ≥0) * ((r : ℝ) * dist a.val b.val)
    rw [NNReal.coe_inv, ← mul_assoc, inv_mul_cancel₀ (NNReal.coe_ne_zero.mpr (NeZero.ne r)),
      one_mul]

/-- Unit scaling `ScaledMetric 1 X` is isometrically equivalent to `X`. -/
def isometryEquivOne (Z : Type*) [PseudoMetricSpace Z] : ScaledMetric 1 Z ≃ᵢ Z where
  toEquiv := equivVal 1 Z
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq]

/-- Forward evaluation of `Metric.ScaledMetric.isometryEquivOne`. -/
@[simp, grind =] theorem isometryEquivOne_apply (a : ScaledMetric 1 X) :
    isometryEquivOne X a = a.val := rfl

/-- Inverse evaluation of `Metric.ScaledMetric.isometryEquivOne`. -/
@[simp, grind =] theorem isometryEquivOne_symm_apply (x : X) :
    (isometryEquivOne X).symm x = ofVal 1 x := rfl

/-- Iterated nonnegative metric scaling composes multiplicatively up to canonical isometric
equivalence. -/
def isometryEquivMul (r₁ r₂ : ℝ≥0) (Z : Type*) [PseudoMetricSpace Z] :
    ScaledMetric r₁ (ScaledMetric r₂ Z) ≃ᵢ ScaledMetric (r₁ * r₂) Z where
  toEquiv := ⟨fun a ↦ ofVal (r₁ * r₂) a.val.val, fun b ↦ ofVal r₁ (ofVal r₂ b.val),
    fun _ ↦ rfl, fun _ ↦ rfl⟩
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq, NNReal.coe_mul, mul_assoc]

/-- Forward evaluation of `Metric.ScaledMetric.isometryEquivMul`. -/
@[simp, grind =] theorem isometryEquivMul_apply (r₁ r₂ : ℝ≥0)
    (a : ScaledMetric r₁ (ScaledMetric r₂ X)) :
    isometryEquivMul r₁ r₂ X a = ofVal (r₁ * r₂) a.val.val := rfl

/-- Inverse evaluation of `Metric.ScaledMetric.isometryEquivMul`. -/
@[simp, grind =] theorem isometryEquivMul_symm_apply (r₁ r₂ : ℝ≥0)
    (b : ScaledMetric (r₁ * r₂) X) :
    (isometryEquivMul r₁ r₂ X).symm b = ofVal r₁ (ofVal r₂ b.val) := rfl

/-- Functorial transport of an isometric equivalence `e : X ≃ᵢ Y` along `ScaledMetric r`. -/
def isometryEquivCongr (r : ℝ≥0) {Y : Type*} [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    ScaledMetric r X ≃ᵢ ScaledMetric r Y where
  toEquiv := ⟨fun a ↦ ofVal r (e a.val), fun b ↦ ofVal r (e.symm b.val),
    fun a ↦ by ext; simp, fun b ↦ by ext; simp⟩
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq, e.dist_eq]

/-- Forward evaluation of `Metric.ScaledMetric.isometryEquivCongr`. -/
@[simp, grind =] theorem isometryEquivCongr_apply (r : ℝ≥0) {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (a : ScaledMetric r X) :
    isometryEquivCongr r e a = ofVal r (e a.val) := rfl

/-- Inverse evaluation of `Metric.ScaledMetric.isometryEquivCongr`. -/
@[simp, grind =] theorem isometryEquivCongr_symm_apply (r : ℝ≥0) {Y : Type*} [PseudoMetricSpace Y]
    (e : X ≃ᵢ Y) (b : ScaledMetric r Y) :
    (isometryEquivCongr r e).symm b = ofVal r (e.symm b.val) := rfl

/-- Isometric equivalence between `ScaledMetric` spaces at equal scale factors. -/
def isometryEquivOfEq {r₁ r₂ : ℝ≥0} (h : r₁ = r₂) (Z : Type*) [PseudoMetricSpace Z] :
    ScaledMetric r₁ Z ≃ᵢ ScaledMetric r₂ Z where
  toEquiv := ⟨fun a ↦ ofVal r₂ a.val, fun b ↦ ofVal r₁ b.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq, h]

/-- For $r \ne 0$, `ScaledMetric r X` is bounded if and only if `X` is bounded. -/
theorem boundedSpace_iff (r : ℝ≥0) [NeZero r] :
    BoundedSpace (ScaledMetric r X) ↔ BoundedSpace X := by
  rw [← Bornology.isBounded_univ, ← Bornology.isBounded_univ, isBounded_iff_ediam_ne_top,
    isBounded_iff_ediam_ne_top, ediam_univ r, Ne, ENNReal.mul_eq_top]
  simp [ENNReal.coe_ne_zero.mpr (NeZero.ne r), ENNReal.coe_ne_top]

/-- For $r \ne 0$, rescaling $s \subseteq \mathbb{R}$ via `ScaledMetric r s` is isometrically
equivalent to the dilated subset `((r : ℝ) * ·) '' s ⊆ ℝ`. -/
def isometryEquivRealImage (r : ℝ≥0) [NeZero r] (s : Set ℝ) :
    ScaledMetric r s ≃ᵢ ((fun x : ℝ ↦ (r : ℝ) * x) '' s) where
  toFun a := ⟨(r : ℝ) * (a.val : ℝ), ⟨a.val.val, a.val.property, rfl⟩⟩
  invFun b := ofVal r ⟨(r : ℝ)⁻¹ * (b : ℝ), by
    have hr : (r : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (NeZero.ne r)
    obtain ⟨x, hx, hbx⟩ := b.property; rw [← hbx, inv_mul_cancel_left₀ hr]; exact hx⟩
  left_inv a := by
    ext; exact inv_mul_cancel_left₀ (NNReal.coe_ne_zero.mpr (NeZero.ne r)) (a.val : ℝ)
  right_inv b := by
    ext; exact mul_inv_cancel_left₀ (NNReal.coe_ne_zero.mpr (NeZero.ne r)) (b : ℝ)
  isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
    simp only [Subtype.dist_eq, Real.dist_eq, dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg r.coe_nonneg]

/-- Forward evaluation of `Metric.ScaledMetric.isometryEquivRealImage`. -/
@[simp, grind =] theorem coe_isometryEquivRealImage_apply (r : ℝ≥0) [NeZero r] (s : Set ℝ)
    (a : ScaledMetric r s) : (isometryEquivRealImage r s a : ℝ) = (r : ℝ) * (a.val : ℝ) := rfl

/-- Inverse evaluation of `Metric.ScaledMetric.isometryEquivRealImage`. -/
@[simp, grind =] theorem coe_val_isometryEquivRealImage_symm_apply (r : ℝ≥0) [NeZero r] (s : Set ℝ)
    (b : (fun x : ℝ ↦ (r : ℝ) * x) '' s) :
    (((isometryEquivRealImage r s).symm b).val : ℝ) = (r : ℝ)⁻¹ * (b : ℝ) := rfl

end ScaledIsometryEquiv

end ScaledMetric

/-! ### Separation Quotient Bridges -/

section SepQuotient

/-- Any distance-preserving surjection $f : X \to Y$ between pseudometric spaces induces zero
correspondence Gromov–Hausdorff distance between `Y` and `X`. -/
theorem correspondenceEGHDist_eq_zero_of_surjective_dist_eq {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {f : X → Y} (hf : Function.Surjective f)
    (hdist : ∀ x₁ x₂ : X, dist (f x₁) (f x₂) = dist x₁ x₂) : correspondenceEGHDist Y X = 0 := by
  let R : Set (Y × X) := {p | f p.2 = p.1}
  have hed : edistortion R ≤ 0 := edistortion_le_iff.mpr (by
    rintro ⟨y₁, x₁⟩ (h₁ : f x₁ = y₁) ⟨y₂, x₂⟩ (h₂ : f x₂ = y₂)
    subst h₁ h₂; simp [hdist x₁ x₂])
  rw [correspondenceEGHDist_def,
    nonpos_iff_eq_zero.mp (iInf₂_le_of_le R ⟨fun y ↦ hf y, fun x ↦ ⟨f x, rfl⟩⟩ hed),
    ENNReal.zero_div]

/-- `SeparationQuotient Y` has zero correspondence Gromov–Hausdorff distance from `Y`. -/
@[simp] theorem correspondenceEGHDist_separationQuotient (Y : Type*) [PseudoMetricSpace Y] :
    correspondenceEGHDist (SeparationQuotient Y) Y = 0 :=
  correspondenceEGHDist_eq_zero_of_surjective_dist_eq
    SeparationQuotient.surjective_mk SeparationQuotient.dist_mk

/-- `SeparationQuotient Y` is bounded whenever `Y` is bounded. -/
instance instBoundedSpaceSeparationQuotient {Y : Type*} [PseudoMetricSpace Y] [BoundedSpace Y] :
    BoundedSpace (SeparationQuotient Y) where
  bounded_univ := by
    obtain ⟨C, hC⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := Y))
    refine isBounded_iff.mpr ⟨C, fun x _ y _ ↦ ?_⟩
    obtain ⟨x₀, rfl⟩ := SeparationQuotient.surjective_mk x
    obtain ⟨y₀, rfl⟩ := SeparationQuotient.surjective_mk y
    simpa only [SeparationQuotient.dist_mk] using hC trivial trivial

/-- Passing to `SeparationQuotient` preserves the diameter of `Set.univ`. -/
@[simp] theorem diam_univ_separationQuotient (Y : Type*) [PseudoMetricSpace Y] :
    diam (Set.univ : Set (SeparationQuotient Y)) = diam (Set.univ : Set Y) := by
  rw [← SeparationQuotient.surjective_mk.range_eq,
    (Isometry.of_dist_eq (SeparationQuotient.dist_mk (α := Y))).diam_range]

/-- Isometric equivalence between `SeparationQuotient (ScaledMetric 0 X)` and `PUnit`. -/
def separationQuotientScaledMetricZeroIsometryEquiv (X : Type*) [PseudoMetricSpace X]
    [Nonempty X] : SeparationQuotient (ScaledMetric 0 X) ≃ᵢ PUnit where
  toFun _ := PUnit.unit
  invFun _ := SeparationQuotient.mk ⟨Classical.arbitrary X⟩
  left_inv q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk q
    exact eq_of_dist_eq_zero (by simp [SeparationQuotient.dist_mk])
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun q₁ q₂ ↦ by
    obtain ⟨x₁, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨x₂, rfl⟩ := SeparationQuotient.surjective_mk q₂
    simp [SeparationQuotient.dist_mk]

/-- Witness that `SeparationQuotient (ScaledMetric 0 X)` is isometric to `PUnit`. -/
theorem nonempty_separationQuotient_scaledMetric_zero_isometryEquiv (X : Type*)
    [PseudoMetricSpace X] [Nonempty X] :
    Nonempty (SeparationQuotient (ScaledMetric 0 X) ≃ᵢ PUnit) :=
  ⟨separationQuotientScaledMetricZeroIsometryEquiv X⟩

/-- Isometric equivalence between `SeparationQuotient (ScaledMetric r X)` and `ScaledMetric r X`
when `X` is a metric space and $r \ne 0$. -/
def separationQuotientScaledMetricIsometryEquiv (r : ℝ≥0) (X : Type*) [MetricSpace X]
    [NeZero r] : SeparationQuotient (ScaledMetric r X) ≃ᵢ ScaledMetric r X where
  toFun := SeparationQuotient.lift id fun _ _ h ↦ h.eq
  invFun := SeparationQuotient.mk
  left_inv := SeparationQuotient.surjective_mk.forall.mpr fun _ ↦ rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq <|
    SeparationQuotient.surjective_mk.forall₂.mpr fun x y ↦ (SeparationQuotient.dist_mk x y).symm

end SepQuotient

/-! ### Binary $\ell^1$-Products of Pseudometric Spaces -/

/-- Cartesian product of `X` and `Y` equipped with the $\ell^1$ sum metric. -/
@[ext] structure ProdL1 (X : Type*) (Y : Type*) where
  /-- First coordinate in `X`. -/
  fst : X
  /-- Second coordinate in `Y`. -/
  snd : Y

namespace ProdL1

/-- Canonical equivalence between `ProdL1 X Y` and `X × Y`. -/
def equivProd (X Y : Type*) : ProdL1 X Y ≃ X × Y :=
  ⟨fun p ↦ (p.fst, p.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply {X Y : Type*} (p : ProdL1 X Y) :
    equivProd X Y p = (p.fst, p.snd) := rfl

@[simp, grind =] theorem equivProd_symm_apply {X Y : Type*} (p : X × Y) :
    (equivProd X Y).symm p = ⟨p.1, p.2⟩ := rfl

/-- `ProdL1 X Y` is nonempty whenever both `X` and `Y` are nonempty. -/
instance instNonempty {X Y : Type*} [Nonempty X] [Nonempty Y] : Nonempty (ProdL1 X Y) :=
  (equivProd X Y).nonempty

/-- `ProdL1 X Y` is inhabited whenever both `X` and `Y` are inhabited. -/
instance instInhabited {X Y : Type*} [Inhabited X] [Inhabited Y] : Inhabited (ProdL1 X Y) :=
  ⟨⟨default, default⟩⟩

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Binary $\ell^1$ pseudometric space structure on `ProdL1 X Y`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (ProdL1 X Y) where
  dist p q := dist p.fst q.fst + dist p.snd q.snd
  edist p q := edist p.fst q.fst + edist p.snd q.snd
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p q r := by
    linarith [dist_triangle p.fst q.fst r.fst, dist_triangle p.snd q.snd r.snd]
  edist_dist p q := by rw [edist_dist, edist_dist, ENNReal.ofReal_add dist_nonneg dist_nonneg]

@[simp, grind =] theorem dist_eq (p q : ProdL1 X Y) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := rfl

@[simp, grind =] theorem edist_eq (p q : ProdL1 X Y) :
    edist p q = edist p.fst q.fst + edist p.snd q.snd := rfl

variable (X Y) in
/-- Homeomorphism between `ProdL1 X Y` and the product topological space `X × Y`. -/
def homeomorphProd : ProdL1 X Y ≃ₜ X × Y where
  toEquiv := equivProd X Y
  continuous_toFun := Continuous.prodMk
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq]
      linarith [dist_nonneg (x := p.snd) (y := q.snd)]).continuous
    (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
      simp only [NNReal.coe_one, one_mul, dist_eq]
      linarith [dist_nonneg (x := p.fst) (y := q.fst)]).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ by
    change dist p.1 q.1 + dist p.2 q.2 ≤ (2 : ℝ) * dist p q
    rw [Prod.dist_eq]
    linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
      le_max_right (dist p.1 q.1) (dist p.2 q.2)]).continuous

@[simp] theorem homeomorphProd_apply (p : ProdL1 X Y) : homeomorphProd X Y p = (p.fst, p.snd) := rfl

@[simp] theorem homeomorphProd_symm_apply (p : X × Y) :
    (homeomorphProd X Y).symm p = ⟨p.1, p.2⟩ := rfl

/-- `ProdL1 X Y` is bounded whenever both factors are bounded. -/
instance instBoundedSpace [BoundedSpace X] [BoundedSpace Y] : BoundedSpace (ProdL1 X Y) where
  bounded_univ := by
    obtain ⟨CX, hCX⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := X))
    obtain ⟨CY, hCY⟩ := isBounded_iff.mp (BoundedSpace.bounded_univ (α := Y))
    exact isBounded_iff.mpr ⟨CX + CY, fun _ _ _ _ ↦ add_le_add (hCX trivial trivial)
      (hCY trivial trivial)⟩

/-- `ProdL1 X Y` is path-connected whenever both factors are path-connected. -/
instance instPathConnectedSpace [PathConnectedSpace X] [PathConnectedSpace Y] :
    PathConnectedSpace (ProdL1 X Y) :=
  (homeomorphProd X Y).symm.surjective.pathConnectedSpace (homeomorphProd X Y).symm.continuous

/-- `ProdL1 X Y` is a proper space whenever both factors are proper spaces. -/
instance instProperSpace [ProperSpace X] [ProperSpace Y] : ProperSpace (ProdL1 X Y) where
  isCompact_closedBall p r :=
    ((homeomorphProd X Y).isCompact_preimage.mpr
      ((isCompact_closedBall p.fst r).prod (isCompact_closedBall p.snd r))).of_isClosed_subset
      isClosed_closedBall fun q hq ↦ by
        rw [mem_closedBall, dist_eq] at hq
        simp only [Set.mem_preimage, homeomorphProd_apply, Set.mem_prod, mem_closedBall]
        exact ⟨by linarith [dist_nonneg (x := q.snd) (y := p.snd)],
          by linarith [dist_nonneg (x := q.fst) (y := p.fst)]⟩

/-- Isometric equivalence on `ProdL1` induced by isometric equivalences on each factor. -/
def isometryEquivOfIsometryEquiv {X' Y' : Type*} [PseudoMetricSpace X'] [PseudoMetricSpace Y']
    (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') : ProdL1 X Y ≃ᵢ ProdL1 X' Y' :=
  ⟨⟨fun p ↦ ⟨eX p.fst, eY p.snd⟩, fun p ↦ ⟨eX.symm p.fst, eY.symm p.snd⟩,
    fun p ↦ by ext <;> simp, fun p ↦ by ext <;> simp⟩,
    Isometry.of_dist_eq fun _ _ ↦ by simp [eX.dist_eq, eY.dist_eq]⟩

@[simp] theorem isometryEquivOfIsometryEquiv_apply {X' Y' : Type*} [PseudoMetricSpace X']
    [PseudoMetricSpace Y'] (eX : X ≃ᵢ X') (eY : Y ≃ᵢ Y') (p : ProdL1 X Y) :
    isometryEquivOfIsometryEquiv eX eY p = ⟨eX p.fst, eY p.snd⟩ := rfl

/-- Canonical isometric equivalence $\mathbb{R} \times_{\ell^1} \Delta_1 \simeq_{\mathrm{isom}}
\mathbb{R}$. -/
def realPUnitIsometryEquiv : ProdL1 ℝ PUnit ≃ᵢ ℝ :=
  ⟨⟨fst, fun s ↦ ⟨s, PUnit.unit⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Isometry.of_dist_eq fun _ _ ↦ by simp⟩

@[simp] theorem realPUnitIsometryEquiv_apply (p : ProdL1 ℝ PUnit) :
    realPUnitIsometryEquiv p = p.fst := rfl

variable (Y) in
/-- Reflection isometry $(s, y) \mapsto (-s, y)$ on $\mathbb{R} \times_{\ell^1} Y$. -/
def negFstIsometryEquiv : ProdL1 ℝ Y ≃ᵢ ProdL1 ℝ Y :=
  ⟨⟨fun p ↦ ⟨-p.fst, p.snd⟩, fun p ↦ ⟨-p.fst, p.snd⟩, fun p ↦ by ext <;> simp,
    fun p ↦ by ext <;> simp⟩, Isometry.of_dist_eq fun _ _ ↦ by simp [dist_neg_neg]⟩

@[simp] theorem negFstIsometryEquiv_apply (p : ProdL1 ℝ Y) :
    negFstIsometryEquiv Y p = ⟨-p.fst, p.snd⟩ := rfl

end PseudoMetricSpace

/-- The extended diameter of `Set.univ` in `ProdL1 X Y` equals the sum of the extended diameters of
`X` and `Y` whenever both `X` and `Y` are nonempty. -/
theorem ediam_univ {X Y : Type*} [PseudoMetricSpace X] [Nonempty X] [PseudoMetricSpace Y]
    [Nonempty Y] :
    ediam (Set.univ : Set (ProdL1 X Y)) =
      ediam (Set.univ : Set X) + ediam (Set.univ : Set Y) := by
  refine le_antisymm (ediam_le fun p _ q _ ↦ ?_) ?_
  · rw [edist_eq]
    exact add_le_add (edist_le_ediam_of_mem trivial trivial)
      (edist_le_ediam_of_mem trivial trivial)
  · by_cases htop : ediam (Set.univ : Set (ProdL1 X Y)) = ⊤
    · rw [htop]; exact le_top
    set C := ediam (Set.univ : Set (ProdL1 X Y))
    let x₀ : X := Classical.arbitrary X
    let y₀ : Y := Classical.arbitrary Y
    have hXC : ediam (Set.univ : Set X) ≤ C := ediam_le fun x₁ _ x₂ _ ↦ by
      simpa [edist_eq] using edist_le_ediam_of_mem (s := (Set.univ : Set (ProdL1 X Y)))
        (Set.mem_univ ⟨x₁, y₀⟩) (Set.mem_univ ⟨x₂, y₀⟩)
    have hYC : ediam (Set.univ : Set Y) ≤ C := ediam_le fun y₁ _ y₂ _ ↦ by
      simpa [edist_eq] using edist_le_ediam_of_mem (s := (Set.univ : Set (ProdL1 X Y)))
        (Set.mem_univ ⟨x₀, y₁⟩) (Set.mem_univ ⟨x₀, y₂⟩)
    have hXtop : ediam (Set.univ : Set X) ≠ ⊤ := ne_top_of_le_ne_top htop hXC
    have hYtop : ediam (Set.univ : Set Y) ≠ ⊤ := ne_top_of_le_ne_top htop hYC
    rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hXtop, hYtop⟩) htop,
      ENNReal.toReal_add hXtop hYtop, ← diam, ← diam]
    have hpair : ∀ x₁ x₂ : X, ∀ y₁ y₂ : Y, dist x₁ x₂ + dist y₁ y₂ ≤ C.toReal :=
      fun x₁ x₂ y₁ y₂ ↦ by
        have hle := ENNReal.toReal_mono htop
          (edist_le_ediam_of_mem (s := (Set.univ : Set (ProdL1 X Y)))
            (Set.mem_univ ⟨x₁, y₁⟩) (Set.mem_univ ⟨x₂, y₂⟩))
        rwa [← dist_edist, dist_eq] at hle
    have hY_le : diam (Set.univ : Set Y) ≤ C.toReal - diam (Set.univ : Set X) := by
      have hCX : 0 ≤ C.toReal - diam (Set.univ : Set X) :=
        sub_nonneg.mpr (ENNReal.toReal_mono htop hXC)
      refine diam_le_of_forall_dist_le hCX fun y₁ _ y₂ _ ↦ ?_
      have hX_le : diam (Set.univ : Set X) ≤ C.toReal - dist y₁ y₂ := by
        have hCy : 0 ≤ C.toReal - dist y₁ y₂ := by linarith [hpair x₀ x₀ y₁ y₂, dist_self x₀]
        exact diam_le_of_forall_dist_le hCy fun x₁ _ x₂ _ ↦ by linarith [hpair x₁ x₂ y₁ y₂]
      linarith
    linarith

/-- The diameter of `Set.univ` in `ProdL1 X Y` equals the sum of the diameters of `X` and `Y`
whenever both `X` and `Y` are nonempty and bounded. -/
theorem diam_univ {X Y : Type*} [PseudoMetricSpace X] [Nonempty X] [BoundedSpace X]
    [PseudoMetricSpace Y] [Nonempty Y] [BoundedSpace Y] :
    diam (Set.univ : Set (ProdL1 X Y)) =
      diam (Set.univ : Set X) + diam (Set.univ : Set Y) := by
  rw [diam, diam, diam, ediam_univ,
    ENNReal.toReal_add (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ)
      (isBounded_iff_ediam_ne_top.mp BoundedSpace.bounded_univ)]

/-- `ProdL1 X Y` is a metric space whenever both factors are metric spaces. -/
instance instMetricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (ProdL1 X Y) where
  eq_of_dist_eq_zero {p q} h := by
    rw [dist_eq] at h
    exact ProdL1.ext
      (eq_of_dist_eq_zero (le_antisymm (by linarith [dist_nonneg (x := p.snd) (y := q.snd)])
        dist_nonneg))
      (eq_of_dist_eq_zero (le_antisymm (by linarith [dist_nonneg (x := p.fst) (y := q.fst)])
        dist_nonneg))

end ProdL1

/-! ### Binary Euclidean $\ell^2$-Products of Pseudometric Spaces -/

/-- Cartesian product of `X` and `Y` equipped with the Euclidean $\ell^2$ product metric. -/
@[ext] structure ProdL2 (X : Type*) (Y : Type*) where
  /-- First coordinate in `X`. -/
  fst : X
  /-- Second coordinate in `Y`. -/
  snd : Y

namespace ProdL2

/-- Canonical equivalence between `ProdL2 X Y` and `X × Y`. -/
def equivProd (X Y : Type*) : ProdL2 X Y ≃ X × Y :=
  ⟨fun p ↦ (p.fst, p.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem equivProd_apply {X Y : Type*} (p : ProdL2 X Y) :
    equivProd X Y p = (p.fst, p.snd) := rfl

@[simp, grind =] theorem equivProd_symm_apply {X Y : Type*} (p : X × Y) :
    (equivProd X Y).symm p = ⟨p.1, p.2⟩ := rfl

/-- `ProdL2 X Y` is nonempty whenever both `X` and `Y` are nonempty. -/
instance instNonempty {X Y : Type*} [Nonempty X] [Nonempty Y] : Nonempty (ProdL2 X Y) :=
  (equivProd X Y).nonempty

/-- `ProdL2 X Y` is inhabited whenever both `X` and `Y` are inhabited. -/
instance instInhabited {X Y : Type*} [Inhabited X] [Inhabited Y] : Inhabited (ProdL2 X Y) :=
  ⟨⟨default, default⟩⟩

section PseudoMetricSpace

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma sqrt_sq_add_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ a + b :=
  Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩

private lemma max_le_sqrt_sq_add {a b : ℝ} :
    max a b ≤ Real.sqrt (a ^ 2 + b ^ 2) :=
  max_le (Real.le_sqrt_of_sq_le (by nlinarith))
    (Real.le_sqrt_of_sq_le (by nlinarith))

/-- Binary Euclidean $\ell^2$ pseudometric space structure on `ProdL2 X Y`, carrying the product
uniformity pulled back along `ProdL2.equivProd`. -/
instance instPseudoMetricSpace : PseudoMetricSpace (ProdL2 X Y) where
  dist p q := Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2)
  dist_self p := by simp
  dist_comm p q := by simp [dist_comm]
  dist_triangle p q r := by
    set a₁ := dist p.fst q.fst
    set b₁ := dist p.snd q.snd
    set a₂ := dist q.fst r.fst
    set b₂ := dist q.snd r.snd
    have ha₁ : 0 ≤ a₁ := dist_nonneg
    have hb₁ : 0 ≤ b₁ := dist_nonneg
    have ha₂ : 0 ≤ a₂ := dist_nonneg
    have hb₂ : 0 ≤ b₂ := dist_nonneg
    have htri₁ : dist p.fst r.fst ≤ a₁ + a₂ := dist_triangle p.fst q.fst r.fst
    have htri₂ : dist p.snd r.snd ≤ b₁ + b₂ := dist_triangle p.snd q.snd r.snd
    have hstep₁ : Real.sqrt (dist p.fst r.fst ^ 2 + dist p.snd r.snd ^ 2) ≤
        Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add
        (sq_le_sq' (by linarith [dist_nonneg (x := p.fst) (y := r.fst)]) htri₁)
        (sq_le_sq' (by linarith [dist_nonneg (x := p.snd) (y := r.snd)]) htri₂))
    refine hstep₁.trans (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    have hcs : a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) * Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])
    have hsq₁ : Real.sqrt (a₁ ^ 2 + b₁ ^ 2) ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hsq₂ : Real.sqrt (a₂ ^ 2 + b₂ ^ 2) ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith
  toUniformSpace := UniformSpace.comap (equivProd X Y) inferInstance
  uniformity_dist := by
    change Filter.comap (Prod.map (equivProd X Y) (equivProd X Y)) (𝓤 (X × Y)) = _
    rw [PseudoMetricSpace.uniformity_dist (α := X × Y), Filter.comap_iInf]
    simp_rw [Filter.comap_iInf, Filter.comap_principal]
    refine le_antisymm ?_ ?_
    · refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le (ε / 2) (half_pos hε)
        (Filter.principal_mono.mpr fun p hp ↦ ?_)
      change dist (p.1.fst, p.1.snd) (p.2.fst, p.2.snd) < ε / 2 at hp
      rw [Prod.dist_eq, max_lt_iff] at hp
      exact (sqrt_sq_add_le_add dist_nonneg dist_nonneg).trans_lt (by linarith [hp.1, hp.2])
    · refine le_iInf₂ fun ε hε ↦ iInf₂_le_of_le ε hε
        (Filter.principal_mono.mpr fun p hp ↦ ?_)
      exact (Prod.dist_eq (x := (p.1.fst, p.1.snd)) (y := (p.2.fst, p.2.snd)) ▸
        max_le_sqrt_sq_add).trans_lt hp

@[simp, grind =] theorem dist_eq (p q : ProdL2 X Y) :
    dist p q = Real.sqrt (dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2) := rfl

/-- Squared Euclidean $\ell^2$-product distance equals the sum of squared factor distances. -/
theorem dist_sq_eq (p q : ProdL2 X Y) :
    dist p q ^ 2 = dist p.fst q.fst ^ 2 + dist p.snd q.snd ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Lower bound comparing `ProdL2` distance against the `max` product distance. -/
theorem max_dist_le_dist (p q : ProdL2 X Y) :
    max (dist p.fst q.fst) (dist p.snd q.snd) ≤ dist p q :=
  max_le_sqrt_sq_add

/-- Upper bound comparing `ProdL2` distance against the $\ell^1$ sum of factor distances. -/
theorem dist_le_add_dist (p q : ProdL2 X Y) :
    dist p q ≤ dist p.fst q.fst + dist p.snd q.snd :=
  sqrt_sq_add_le_add dist_nonneg dist_nonneg

variable (X Y) in
/-- Homeomorphism between `ProdL2 X Y` and the product topological space `X × Y`. -/
def homeomorphProd : ProdL2 X Y ≃ₜ X × Y where
  toEquiv := equivProd X Y
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := 1) fun p q ↦ by
    simp only [NNReal.coe_one, one_mul, Prod.dist_eq]
    exact max_dist_le_dist p q).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ by
    change dist ((equivProd X Y).symm p) ((equivProd X Y).symm q) ≤ (2 : ℝ) * dist p q
    rw [Prod.dist_eq]
    refine (dist_le_add_dist _ _).trans ?_
    simp only [equivProd_symm_apply]
    linarith [le_max_left (dist p.1 q.1) (dist p.2 q.2),
      le_max_right (dist p.1 q.1) (dist p.2 q.2)]).continuous

@[simp] theorem homeomorphProd_apply (p : ProdL2 X Y) : homeomorphProd X Y p = (p.fst, p.snd) := rfl

@[simp] theorem homeomorphProd_symm_apply (p : X × Y) :
    (homeomorphProd X Y).symm p = ⟨p.1, p.2⟩ := rfl

end PseudoMetricSpace

/-- `ProdL2 X Y` is a metric space whenever both factors are metric spaces. -/
instance instMetricSpace {X Y : Type*} [MetricSpace X] [MetricSpace Y] :
    MetricSpace (ProdL2 X Y) where
  eq_of_dist_eq_zero {p q} h := by
    have hmax : max (dist p.fst q.fst) (dist p.snd q.snd) ≤ 0 := h ▸ max_dist_le_dist p q
    exact ProdL2.ext
      (eq_of_dist_eq_zero (le_antisymm ((le_max_left _ _).trans hmax) dist_nonneg))
      (eq_of_dist_eq_zero (le_antisymm ((le_max_right _ _).trans hmax) dist_nonneg))

end ProdL2

/-! ### Isometric Realizations and Burago–Burago–Ivanov Correspondence Identity -/

/-- Open-neighborhood characterization of extended Hausdorff distance via `Metric.thickening`. -/
theorem hausdorffEDist_eq_iInf_thickening {Z : Type*} [PseudoMetricSpace Z] (A B : Set Z) :
    hausdorffEDist A B =
      ⨅ (r : ℝ) (_ : 0 < r) (_ : A ⊆ thickening r B ∧ B ⊆ thickening r A), ENNReal.ofReal r := by
  refine le_antisymm (le_iInf₂ fun r _ ↦ le_iInf fun hAB ↦ hausdorffEDist_le_of_infEDist
      (fun _ ha ↦ (mem_thickening_iff_infEDist_lt.mp (hAB.1 ha)).le)
      (fun _ hb ↦ (mem_thickening_iff_infEDist_lt.mp (hAB.2 hb)).le)) ?_
  by_cases htop : hausdorffEDist A B = ⊤
  · simp [htop]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set d := (hausdorffEDist A B).toReal
  have hr_pos : 0 < d + (ε : ℝ) :=
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hε)
  have hd_eq : ENNReal.ofReal d = hausdorffEDist A B := ENNReal.ofReal_toReal htop
  have hlt : hausdorffEDist A B < ENNReal.ofReal (d + (ε : ℝ)) :=
    hd_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith [NNReal.coe_pos.mpr hε])
  have hAB : A ⊆ thickening (d + (ε : ℝ)) B ∧ B ⊆ thickening (d + (ε : ℝ)) A :=
    ⟨fun _ ha ↦ mem_thickening_iff_infEDist_lt.mpr
      ((infEDist_le_hausdorffEDist_of_mem ha).trans_lt hlt),
     fun _ hb ↦ mem_thickening_iff_infEDist_lt.mpr
      ((hausdorffEDist_comm (s := A) (t := B) ▸
        infEDist_le_hausdorffEDist_of_mem hb).trans_lt hlt)⟩
  exact (iInf₂_le_of_le (d + (ε : ℝ)) hr_pos (iInf_le _ hAB)).trans_eq <| by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε), hd_eq,
      ENNReal.ofReal_coe_nnreal]

/-- Isometric realization of metric spaces `X` and `Y` inside an ambient `Z : Type (max u v)`. -/
structure GHRealization (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    Type (max u v + 1) where
  /-- Ambient metric space hosting isometric copies of `X` and `Y`. -/
  Z : Type (max u v)
  /-- Metric space structure on `Z`. -/
  [instMetric : MetricSpace Z]
  /-- Embedded copy of `X` in `Z`. -/
  X' : Set Z
  /-- Embedded copy of `Y` in `Z`. -/
  Y' : Set Z
  /-- Isometric equivalence between `X` and `X'`. -/
  isoX : X ≃ᵢ X'
  /-- Isometric equivalence between `Y` and `Y'`. -/
  isoY : Y ≃ᵢ Y'

attribute [instance] GHRealization.instMetric

/-- Construct a `GHRealization X Y` from isometric embeddings $f : X \to Z$ and $g : Y \to Z$. -/
def GHRealization.ofIsometry {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {Z : Type (max u v)} [MetricSpace Z] {f : X → Z} {g : Y → Z} (hf : Isometry f)
    (hg : Isometry g) : GHRealization X Y :=
  { Z := Z, instMetric := ‹MetricSpace Z›, X' := Set.range f, Y' := Set.range g,
    isoX := hf.isometryEquivOnRange, isoY := hg.isometryEquivOnRange }

/-- `GHRealization X Y` is always nonempty via the disjoint-union metric on `X ⊕ Y`. -/
instance instNonemptyGHRealization {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] :
    Nonempty (GHRealization X Y) := by
  let _ : MetricSpace (X ⊕ Y) := metricSpaceSum
  exact ⟨GHRealization.ofIsometry isometry_inl isometry_inr⟩

/-- Realization Gromov–Hausdorff distance $\mathrm{ed}_{\mathrm{GH}}^{\mathrm{real}}(X, Y) \in
[0, \infty]$ between metric spaces `X` and `Y`. -/
def realizationEGHDist (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 ≤ r)
    (_ : ∃ M : GHRealization X Y, hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r), ENNReal.ofReal r

/-- Equational unfolding of `Metric.realizationEGHDist`. -/
theorem realizationEGHDist_def (X : Type u) (Y : Type v) [MetricSpace X] [MetricSpace Y] :
    realizationEGHDist X Y =
      ⨅ (r : ℝ) (_ : 0 ≤ r)
        (_ : ∃ M : GHRealization X Y, hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal r),
        ENNReal.ofReal r := rfl

/-- `realizationEGHDist X Y` equals the infimum of `hausdorffEDist M.X' M.Y'` over realizations. -/
theorem realizationEGHDist_eq_iInf_hausdorffEDist (X : Type u) (Y : Type v) [MetricSpace X]
    [MetricSpace Y] :
    realizationEGHDist X Y = ⨅ M : GHRealization X Y, hausdorffEDist M.X' M.Y' := by
  rw [realizationEGHDist_def]
  refine le_antisymm (le_iInf fun M ↦ ?_)
    (le_iInf₂ fun r _ ↦ le_iInf fun ⟨M, hM⟩ ↦ (iInf_le _ M).trans hM)
  by_cases htop : hausdorffEDist M.X' M.Y' = ⊤
  · rw [htop]; exact le_top
  exact (iInf₂_le_of_le _ ENNReal.toReal_nonneg (iInf_le _ ⟨M, (ENNReal.ofReal_toReal htop).ge⟩)
    ).trans_eq (ENNReal.ofReal_toReal htop)

/-- Universe-polymorphic lower bound: for any isometries $f : X \to Z$ and $g : Y \to Z$ into a
pseudometric space `Z`, `correspondenceEGHDist X Y ≤ hausdorffEDist (Set.range f) (Set.range g)`. -/
theorem correspondenceEGHDist_le_hausdorffEDist_of_isometry {X : Type u} {Y : Type v}
    {Z : Type w} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    {f : X → Z} {g : Y → Z} (hf : Isometry f) (hg : Isometry g) :
    correspondenceEGHDist X Y ≤ hausdorffEDist (Set.range f) (Set.range g) := by
  by_cases htop : hausdorffEDist (Set.range f) (Set.range g) = ⊤
  · rw [htop]; exact le_top
  rcases empty_or_nonempty_of_hausdorffEDist_ne_top htop with ⟨hf0, hg0⟩ | _
  · rw [correspondenceEGHDist_def]
    have hle : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) ≤ 0 :=
      iInf₂_le_of_le ∅ (isCorrespondence_empty_iff.mpr
        ⟨Set.range_eq_empty_iff.mp hf0, Set.range_eq_empty_iff.mp hg0⟩) edistortion_empty.le
    rw [nonpos_iff_eq_zero.mp hle, ENNReal.zero_div]; exact bot_le
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    set d := (hausdorffEDist (Set.range f) (Set.range g)).toReal
    have hr_pos : 0 < d + (ε : ℝ) :=
      add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (NNReal.coe_pos.mpr hε)
    have hd_eq : ENNReal.ofReal d = hausdorffEDist (Set.range f) (Set.range g) :=
      ENNReal.ofReal_toReal htop
    have hlt : hausdorffEDist (Set.range f) (Set.range g) < ENNReal.ofReal (d + (ε : ℝ)) :=
      hd_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith [NNReal.coe_pos.mpr hε])
    let R : Set (X × Y) := {p | dist (f p.1) (g p.2) < d + (ε : ℝ)}
    have hR : IsCorrespondence R := by
      refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
      · obtain ⟨_, ⟨y, rfl⟩, hxy⟩ :=
          exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self x) hlt
        rw [edist_dist] at hxy; exact ⟨y, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hxy⟩
      · have hlt' := hausdorffEDist_comm (s := Set.range f) (t := Set.range g) ▸ hlt
        obtain ⟨_, ⟨x, rfl⟩, hyx⟩ :=
          exists_edist_lt_of_hausdorffEDist_lt (Set.mem_range_self y) hlt'
        rw [edist_comm, edist_dist] at hyx
        exact ⟨x, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hyx⟩
    have hed : edistortion R ≤ 2 * ENNReal.ofReal (d + (ε : ℝ)) := by
      rw [edistortion_le_iff]
      rintro ⟨x, y⟩ (hp : dist (f x) (g y) < d + (ε : ℝ))
        ⟨x', y'⟩ (hq : dist (f x') (g y') < d + (ε : ℝ))
      rw [edist_dist, Real.dist_eq, ← hf.dist_eq x x', ← hg.dist_eq y y']
      have habs : |dist (f x) (f x') - dist (g y) (g y')| ≤ 2 * (d + (ε : ℝ)) :=
        abs_sub_le_iff.mpr
          ⟨by linarith [dist_triangle4 (f x) (g y) (g y') (f x'), dist_comm (g y') (f x')],
           by linarith [dist_triangle4 (g y) (f x) (f x') (g y'), dist_comm (g y) (f x)]⟩
      exact (ENNReal.ofReal_le_ofReal habs).trans_eq
        (by rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat])
    calc
      correspondenceEGHDist X Y ≤ edistortion R / 2 := by
        rw [correspondenceEGHDist_def]; gcongr; exact iInf₂_le R hR
      _ ≤ (2 * ENNReal.ofReal (d + (ε : ℝ))) / 2 := by gcongr
      _ = hausdorffEDist (Set.range f) (Set.range g) + ε := by
        rw [mul_comm, ENNReal.mul_div_cancel_right two_ne_zero ENNReal.ofNat_ne_top,
          ENNReal.ofReal_add ENNReal.toReal_nonneg (NNReal.coe_nonneg ε), hd_eq,
          ENNReal.ofReal_coe_nnreal]

private lemma correspondenceEGHDist_eq_top_of_isEmpty_left {X : Type u} {Y : Type v}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] (hX : IsEmpty X) (hY : Nonempty Y) :
    correspondenceEGHDist X Y = ⊤ := by
  have hi : (⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R) = ⊤ :=
    iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦
      False.elim (hX.false (hR.nonempty_iff.mpr hY).some)
  rw [correspondenceEGHDist_def, hi, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]

private lemma exists_ghRealization_hausdorffEDist_le {X : Type u} {Y : Type v} [MetricSpace X]
    [MetricSpace Y] (x₀ : X) {R : Set (X × Y)} (hR : IsCorrespondence R)
    (hfin : edistortion R ≠ ⊤) {ε : ℝ} (hε : 0 < ε) (hdis : distortion R ≤ 2 * ε) :
    ∃ M : GHRealization X Y, hausdorffEDist M.X' M.Y' ≤ ENNReal.ofReal ε := by
  obtain ⟨y₀, hxy₀⟩ := hR.1 x₀
  let _ : Nonempty R := ⟨⟨(x₀, y₀), hxy₀⟩⟩
  let Φ : R → X := fun p ↦ p.val.1
  let Ψ : R → Y := fun p ↦ p.val.2
  let _ : MetricSpace (X ⊕ Y) := glueMetricApprox Φ Ψ ε hε fun p q ↦
    (abs_dist_sub_le_distortion hfin p.property q.property).trans hdis
  have hIl : Isometry (Sum.inl : X → X ⊕ Y) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hIr : Isometry (Sum.inr : Y → X ⊕ Y) := Isometry.of_dist_eq fun _ _ ↦ rfl
  have hhd : hausdorffEDist (Set.range (Sum.inl : X → X ⊕ Y))
      (Set.range (Sum.inr : Y → X ⊕ Y)) ≤ ENNReal.ofReal ε := by
    refine hausdorffEDist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨x, rfl⟩; obtain ⟨y, hxy⟩ := hR.1 x
      refine ⟨Sum.inr y, Set.mem_range_self y, ?_⟩
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal (glueDist_glued_points Φ Ψ ε ⟨(x, y), hxy⟩).le
    · rintro _ ⟨y, rfl⟩; obtain ⟨x, hxy⟩ := hR.2 y
      refine ⟨Sum.inl x, Set.mem_range_self x, ?_⟩
      rw [edist_comm, edist_dist]
      exact ENNReal.ofReal_le_ofReal (glueDist_glued_points Φ Ψ ε ⟨(x, y), hxy⟩).le
  exact ⟨GHRealization.ofIsometry hIl hIr, hhd⟩

/-- Burago–Burago–Ivanov realization identity: for arbitrary metric spaces `X` and `Y`,
`realizationEGHDist X Y = correspondenceEGHDist X Y`. -/
theorem realizationEGHDist_eq_correspondenceEGHDist (X : Type u) (Y : Type v) [MetricSpace X]
    [MetricSpace Y] : realizationEGHDist X Y = correspondenceEGHDist X Y := by
  rw [realizationEGHDist_eq_iInf_hausdorffEDist]
  refine le_antisymm ?_ ?_
  · rcases isEmpty_or_nonempty X with hX | hX
    · rcases isEmpty_or_nonempty Y with hY | hY
      · let _ : MetricSpace (X ⊕ Y) := metricSpaceSum
        have hhd : hausdorffEDist (Set.range (Sum.inl : X → X ⊕ Y))
            (Set.range (Sum.inr : Y → X ⊕ Y)) = 0 := by
          rw [Set.range_eq_empty_iff.mpr hX, Set.range_eq_empty_iff.mpr hY, hausdorffEDist_self]
        exact (iInf_le _ (GHRealization.ofIsometry isometry_inl isometry_inr)).trans
          (hhd.le.trans bot_le)
      · rw [correspondenceEGHDist_eq_top_of_isEmpty_left hX hY]; exact le_top
    · obtain ⟨x₀⟩ := hX
      rcases isEmpty_or_nonempty Y with hY | _
      · rw [correspondenceEGHDist_comm, correspondenceEGHDist_eq_top_of_isEmpty_left hY ⟨x₀⟩]
        exact le_top
      · rw [correspondenceEGHDist_def, ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero)
          (Or.inl ENNReal.ofNat_ne_top)]
        refine le_iInf₂ fun R hR ↦ ?_
        by_cases hfin : edistortion R = ⊤
        · rw [hfin]; exact le_top
        refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
        let ε : ℝ := distortion R / 2 + (δ : ℝ) / 2
        obtain ⟨M, hM⟩ := exists_ghRealization_hausdorffEDist_le x₀ hR hfin
          (add_pos_of_nonneg_of_pos (div_nonneg (distortion_nonneg R) zero_le_two)
            (half_pos (NNReal.coe_pos.mpr hδ))) (by linarith [NNReal.coe_nonneg δ])
        calc
          (⨅ M' : GHRealization X Y, hausdorffEDist M'.X' M'.Y') * 2
            ≤ ENNReal.ofReal ε * 2 := by gcongr; exact (iInf_le _ M).trans hM
          _ = edistortion R + δ := by
              rw [mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
                show 2 * ε = distortion R + (δ : ℝ) by dsimp only [ε]; ring,
                ENNReal.ofReal_add (distortion_nonneg R) (NNReal.coe_nonneg δ),
                ofReal_distortion hfin, ENNReal.ofReal_coe_nnreal]
  · refine le_iInf fun M ↦ ?_
    have hrf : Set.range (Subtype.val ∘ M.isoX) = M.X' := by
      rw [Set.range_comp, M.isoX.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    have hrg : Set.range (Subtype.val ∘ M.isoY) = M.Y' := by
      rw [Set.range_comp, M.isoY.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    simpa only [hrf, hrg] using correspondenceEGHDist_le_hausdorffEDist_of_isometry
      (isometry_subtypeVal.comp M.isoX.isometry) (isometry_subtypeVal.comp M.isoY.isometry)

/-- Twice `realizationEGHDist X Y` equals the infimum of `edistortion` over correspondences. -/
theorem two_mul_realizationEGHDist_eq_iInf_edistortion (X : Type u) (Y : Type v) [MetricSpace X]
    [MetricSpace Y] :
    2 * realizationEGHDist X Y = ⨅ (R : Set (X × Y)) (_ : IsCorrespondence R), edistortion R := by
  rw [realizationEGHDist_eq_correspondenceEGHDist, correspondenceEGHDist_def, mul_comm,
    ENNReal.div_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Left congruence of `correspondenceEGHDist` under zero Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_eq_of_zero_left {A A' B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace A'] [PseudoMetricSpace B] (h : correspondenceEGHDist A A' = 0) :
    correspondenceEGHDist A B = correspondenceEGHDist A' B :=
  le_antisymm ((correspondenceEGHDist_triangle A A' B).trans_eq (by rw [h, zero_add]))
    ((correspondenceEGHDist_triangle A' A B).trans_eq
      (by rw [correspondenceEGHDist_comm A' A, h, zero_add]))

/-- Right congruence of `correspondenceEGHDist` under zero Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_eq_of_zero_right {A B B' : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [PseudoMetricSpace B'] (h : correspondenceEGHDist B B' = 0) :
    correspondenceEGHDist A B = correspondenceEGHDist A B' := by
  rw [correspondenceEGHDist_comm A B, correspondenceEGHDist_comm A B']
  exact correspondenceEGHDist_eq_of_zero_left h

/-- Isometric pseudometric spaces have zero correspondence Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_eq_zero_of_isometryEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) : correspondenceEGHDist X Y = 0 :=
  correspondenceEGHDist_comm X Y ▸
    correspondenceEGHDist_eq_zero_of_surjective_dist_eq e.surjective e.dist_eq

/-- Left isometric-equivalence invariance of `correspondenceEGHDist`. -/
theorem correspondenceEGHDist_isometryEquiv_left {A A' B : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace A'] [PseudoMetricSpace B] (e : A ≃ᵢ A') :
    correspondenceEGHDist A B = correspondenceEGHDist A' B :=
  correspondenceEGHDist_eq_of_zero_left (correspondenceEGHDist_eq_zero_of_isometryEquiv e)

/-- Right isometric-equivalence invariance of `correspondenceEGHDist`. -/
theorem correspondenceEGHDist_isometryEquiv_right {A B B' : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace B] [PseudoMetricSpace B'] (e : B ≃ᵢ B') :
    correspondenceEGHDist A B = correspondenceEGHDist A B' :=
  correspondenceEGHDist_eq_of_zero_right (correspondenceEGHDist_eq_zero_of_isometryEquiv e)

/-- Simultaneous isometric-equivalence invariance of `correspondenceEGHDist`. -/
theorem correspondenceEGHDist_congr {A A' B B' : Type*} [PseudoMetricSpace A]
    [PseudoMetricSpace A'] [PseudoMetricSpace B] [PseudoMetricSpace B']
    (eA : A ≃ᵢ A') (eB : B ≃ᵢ B') :
    correspondenceEGHDist A B = correspondenceEGHDist A' B' :=
  (correspondenceEGHDist_isometryEquiv_left eA).trans
    (correspondenceEGHDist_isometryEquiv_right eB)

/-- Two nonempty compact metric spaces lie at zero Gromov–Hausdorff extended distance if and only
if they are isometrically equivalent. -/
theorem correspondenceEGHDist_eq_zero_iff_nonempty_isometryEquiv {X : Type u} {Y : Type v}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MetricSpace Y] [CompactSpace Y] [Nonempty Y] :
    correspondenceEGHDist X Y = 0 ↔ Nonempty (X ≃ᵢ Y) := by
  rw [GromovHausdorff.correspondenceEGHDist_eq_ofReal_ghDist, ENNReal.ofReal_eq_zero]
  exact ⟨fun hle ↦ GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
      (dist_eq_zero.mp (le_antisymm hle dist_nonneg)),
    fun ⟨e⟩ ↦ (dist_eq_zero.mpr
      (GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨e⟩)).le⟩

/-- Benchmark witness: $(0, 1)$ and $[0, 1]$ have zero Gromov–Hausdorff distance. -/
theorem correspondenceEGHDist_Ioo_Icc_zero_one :
    correspondenceEGHDist (Set.Ioo (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) = 0 := by
  refine le_antisymm ?_ bot_le
  have hle := correspondenceEGHDist_le_hausdorffEDist_of_isometry
    (isometry_subtypeVal : Isometry (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ))
    (isometry_subtypeVal : Isometry (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ))
  rw [Subtype.range_coe, Subtype.range_coe, ← hausdorffEDist_closure_left,
    closure_Ioo (zero_ne_one' ℝ), hausdorffEDist_self] at hle
  exact hle

/-- Benchmark witness: $(0, 1)$ and $[0, 1]$ are not isometric. -/
theorem isEmpty_isometryEquiv_Ioo_Icc_zero_one :
    IsEmpty (Set.Ioo (0 : ℝ) 1 ≃ᵢ Set.Icc (0 : ℝ) 1) := by
  refine ⟨fun e ↦ ?_⟩
  let u : Set.Ioo (0 : ℝ) 1 := e.symm ⟨0, by norm_num⟩
  let v : Set.Ioo (0 : ℝ) 1 := e.symm ⟨1, by norm_num⟩
  have hdist : dist u v = 1 := by rw [e.symm.dist_eq, Subtype.dist_eq, Real.dist_eq]; norm_num
  have hlt : dist u v < 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [u.property.1, v.property.2], by linarith [u.property.2, v.property.1]⟩
  linarith

/-- Benchmark witness: the Gromov–Hausdorff distance between `PUnit` and $\mathbb{R}$ is $\infty$.
-/
theorem correspondenceEGHDist_punit_real : correspondenceEGHDist PUnit ℝ = ⊤ := by
  have htop : (⨅ (R : Set (PUnit × ℝ)) (_ : IsCorrespondence R), edistortion R) = ⊤ := by
    refine iInf_eq_top.mpr fun R ↦ iInf_eq_top.mpr fun hR ↦ ?_
    by_contra hfin
    obtain ⟨u₀, hu₀⟩ := hR.2 0; obtain ⟨u₁, hu₁⟩ := hR.2 (distortion R + 1)
    have hsub := abs_dist_sub_le_distortion hfin hu₀ hu₁
    have hu : dist u₀ u₁ = 0 := by rw [Subsingleton.elim u₀ u₁, dist_self]
    have hr : dist (0 : ℝ) (distortion R + 1) = distortion R + 1 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [distortion_nonneg R])]
    rw [hu, hr, zero_sub, abs_neg, abs_of_nonneg (by linarith [distortion_nonneg R])] at hsub
    linarith
  rw [correspondenceEGHDist_def, htop, ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top]

end Metric

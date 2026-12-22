module

public import PaperLib.Topology.Semicontinuity.Envelope
public import Mathlib.Analysis.Convex.Hull

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Generalized Inverses of Strictly Increasing Functions

Semicontinuous envelopes and generalized inverses of monotone and strictly increasing functions
`f : I → ℝ` on intervals `I ⊆ ℝ`, built on `IsLocallyBoundedOn`, `lscEnvelope`, and `uscEnvelope`
from `PaperLib.Topology.Semicontinuity.Envelope`.

For strictly increasing `f : I → ℝ` on a nonempty interval `I ⊆ ℝ`, `Real.genInv f : ℝ → I` maps
`u ∈ convexHull ℝ (Set.range f)` to `sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I`. It is the
unique monotone left inverse of `f` on `convexHull ℝ (Set.range f)`, is continuous on that hull,
satisfies `genInv (f ∘ g) y = genInv (Subtype.val ∘ g) (genInv f y)` on
`convexHull ℝ (Set.range (f ∘ g))`, and characterizes comparisons against `x : I` via
`lscEnvelope Set.univ f x` and `uscEnvelope Set.univ f x`.

## Main declarations

* Open-interval & range-hull lemmas: `Real.exists_lt_of_isOpen`, `Real.exists_gt_of_isOpen`,
  `Real.mem_convexHull_range_self`, `Real.mem_convexHull_range_iff`,
  `Real.StrictMono.exists_lt_gt_of_mem_convexHull_range`,
  `Real.StrictMono.isOpen_convexHull_range`, `Real.Continuous.convexHull_range_eq_range`.
* Monotone envelopes on `Set.univ`: `Real.Monotone.isLocallyBoundedOn_univ`,
  `Real.lscEnvelope_univ_le`, `Real.le_uscEnvelope_univ`,
  `Real.lscEnvelope_univ_eq_self_of_continuousAt`, `Real.uscEnvelope_univ_eq_self_of_continuousAt`,
  `Real.lowerSemicontinuousAt_iff_lscEnvelope_univ_eq`,
  `Real.upperSemicontinuousAt_iff_uscEnvelope_univ_eq`,
  `Real.continuousAt_iff_lscEnvelope_eq_uscEnvelope`, `Real.Monotone.le_lscEnvelope_univ_of_lt`,
  `Real.Monotone.uscEnvelope_univ_le_of_lt`, `Real.Monotone.lscEnvelope_univ_eq_sSup`,
  `Real.Monotone.uscEnvelope_univ_eq_sInf`,
  `Real.Monotone.uscEnvelope_univ_le_lscEnvelope_univ_of_lt`,
  `Real.StrictMono.uscEnvelope_univ_lt_lscEnvelope_univ`, `Real.StrictMono.lscEnvelope_univ`,
  `Real.StrictMono.uscEnvelope_univ`, `Real.Monotone.lscEnvelope_uscEnvelope_univ`,
  `Real.Monotone.uscEnvelope_lscEnvelope_univ`,
  `Real.lowerSemicontinuousAt_uscEnvelope_univ_iff_continuousAt`,
  `Real.upperSemicontinuousAt_lscEnvelope_univ_iff_continuousAt`,
  `Real.Monotone.countable_not_continuousAt_subtype`, `Real.StrictMono.isOpen_range_of_isOpen`,
  `Real.StrictMono.homeomorphRange`, `Real.StrictMono.coe_homeomorphRange_apply`,
  `Real.StrictMono.homeomorphRange_symm_apply`.
* Generalized inverse & uniqueness: `Real.genInv`, `Real.genInv_def`, `Real.genInv_of_sSup_mem`,
  `Real.coe_genInv_eq_sSup`, `Real.le_genInv_of_le`, `Real.genInv_le_of_le`,
  `Real.apply_le_of_lt_genInv`, `Real.lt_apply_of_genInv_lt`, `Real.genInv_apply`,
  `Real.leftInverse_genInv`, `Real.monotoneOn_genInv`, `Real.apply_genInv_of_mem_range`,
  `Real.genInv_pos_affine`, `Real.eqOn_genInv_of_monotoneOn_leftInv`,
  `Real.existsUnique_monotoneOn_leftInv`, `Real.continuousOn_genInv`, `Real.continuousAt_genInv`,
  `Real.genInv_eq_homeomorphRange_symm`, `Real.genInv_eq_invFun`,
  `Real.strictMonoOn_genInv_of_continuous`.
* Composition & envelope inequalities: `Real.genInv_mem_convexHull_range_iff`,
  `Real.setOf_genInv_mem_convexHull_range_eq`, `Real.genInv_comp_apply`, `Real.eqOn_genInv_comp`,
  `Real.lscEnvelope_genInv_le`, `Real.le_uscEnvelope_genInv`, `Real.genInv_lscEnvelope_eq`,
  `Real.genInv_uscEnvelope_eq`, `Real.genInv_lt_iff`, `Real.genInv_le_iff`, `Real.lt_genInv_iff`,
  `Real.le_genInv_iff`, `Real.genInv_eq_iff`, `Real.genInv_eq_of_mem_Icc_envelopes`,
  `Real.genInv_lscEnvelope_apply`, `Real.genInv_uscEnvelope_apply`,
  `Real.genInv_lt_iff_of_continuousAt`, `Real.genInv_le_iff_of_continuousAt`,
  `Real.lt_genInv_iff_of_continuousAt`, `Real.le_genInv_iff_of_continuousAt`,
  `Real.genInv_eq_iff_of_continuousAt`, `Real.iooJumpGen`, `Real.iooJumpGen_def`,
  `Real.strictMono_iooJumpGen`, `Real.lscEnvelope_iooJumpGen_zero`,
  `Real.uscEnvelope_iooJumpGen_zero`, `Real.not_continuousAt_iooJumpGen_zero`,
  `Real.genInv_iooJumpGen_of_mem_Icc`, `Real.iooJumpGen_genInv_half_ne_half`.

## References

* Zsolt Páles, Paweł Pasteczka, *Hölder- and Minkowski-type inequalities for generalized
  quasi-arithmetic means*, arXiv:2511.05411 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace Real

/-! ### 1. Open-Interval Helpers, Convex Hull of Range, and Monotone Envelopes -/

section OpenAndConvexHull
variable {I : Set ℝ}

private lemma exists_Ioo_subset_of_isOpen (hI : IsOpen I) (x : I) :
    ∃ r > (0 : ℝ), Ioo ((x : ℝ) - r) ((x : ℝ) + r) ⊆ I := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hI x.val x.property
  exact ⟨r, hr, Real.ball_eq_Ioo (x : ℝ) r ▸ hsub⟩

private lemma exists_lt_gt_dist_lt (hI : IsOpen I) (x : I) {r : ℝ} (hr : 0 < r) :
    ∃ u v : I, u < x ∧ dist u x < r ∧ x < v ∧ dist v x < r := by
  obtain ⟨r₁, hr₁, hsub⟩ := exists_Ioo_subset_of_isOpen hI x
  let δ : ℝ := min r r₁ / 2
  have hδ : 0 < δ := by positivity
  have hδr : δ < r := (half_lt_self (lt_min hr hr₁)).trans_le (min_le_left _ _)
  have hδr₁ : δ < r₁ := (half_lt_self (lt_min hr hr₁)).trans_le (min_le_right _ _)
  refine ⟨⟨x.val - δ, hsub ⟨by linarith, by linarith⟩⟩, ⟨x.val +
    δ, hsub ⟨by linarith, by linarith⟩⟩,
    show x.val - δ < x.val by linarith, ?_, show x.val < x.val + δ by linarith, ?_⟩
  · simpa only [Subtype.dist_eq, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
      using hδr
  · simpa only [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ] using hδr

/-- Every point `x` of an open subset `I ⊆ ℝ` admits a strictly smaller element in `I`. -/
theorem exists_lt_of_isOpen (hI : IsOpen I) (x : I) : ∃ u : I, u < x :=
  let ⟨u, _, hu, _⟩ := exists_lt_gt_dist_lt hI x zero_lt_one; ⟨u, hu⟩

/-- Every point `x` of an open subset `I ⊆ ℝ` admits a strictly larger element in `I`. -/
theorem exists_gt_of_isOpen (hI : IsOpen I) (x : I) : ∃ v : I, x < v :=
  let ⟨_, v, _, _, hv, _⟩ := exists_lt_gt_dist_lt hI x zero_lt_one; ⟨v, hv⟩

/-- Every value `f x` belongs to `convexHull ℝ (Set.range f)`. -/
@[simp] theorem mem_convexHull_range_self {α : Type*} (f : α → ℝ) (x : α) :
    f x ∈ convexHull ℝ (Set.range f) := subset_convexHull ℝ (Set.range f) ⟨x, rfl⟩

/-- `u ∈ convexHull ℝ (Set.range f)` iff `f a ≤ u ≤ f b` for some `a, b`. -/
theorem mem_convexHull_range_iff {α : Type*} {f : α → ℝ} {u : ℝ} :
    u ∈ convexHull ℝ (Set.range f) ↔ ∃ a b : α, f a ≤ u ∧ u ≤ f b := by
  refine ⟨fun hu ↦ ?_, fun ⟨a, b, ha, hb⟩ ↦
    (convex_iff_ordConnected.mp (convex_convexHull ℝ (Set.range f))).out
      (mem_convexHull_range_self f a) (mem_convexHull_range_self f b) ⟨ha, hb⟩⟩
  have hord : ({z : ℝ | ∃ a b : α, f a ≤ z ∧ z ≤ f b}).OrdConnected :=
    ⟨fun _ ⟨a, _, ha, _⟩ _ ⟨_, b, _, hb⟩ _ ⟨h1, h2⟩ ↦ ⟨a, b, ha.trans h1, h2.trans hb⟩⟩
  exact convexHull_min (by rintro _ ⟨x, rfl⟩; exact ⟨x, x, le_rfl, le_rfl⟩)
    (convex_iff_ordConnected.mpr hord) hu

/-- On open `I ⊆ ℝ`, every `u ∈ convexHull ℝ (Set.range f)` for `StrictMono f` satisfies
`f a < u < f b` for some `a, b : I`. -/
theorem StrictMono.exists_lt_gt_of_mem_convexHull_range (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    ∃ a b : I, f a < u ∧ u < f b := by
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := mem_convexHull_range_iff.mp hu
  obtain ⟨a, ha⟩ := exists_lt_of_isOpen hI a₀
  obtain ⟨b, hb⟩ := exists_gt_of_isOpen hI b₀
  exact ⟨a, b, (hf ha).trans_le ha₀, hb₀.trans_lt (hf hb)⟩

/-- On open `I ⊆ ℝ`, `convexHull ℝ (Set.range f)` is open for strictly increasing `f : I → ℝ`. -/
theorem StrictMono.isOpen_convexHull_range (hI : IsOpen I) {f : I → ℝ} (hf : StrictMono f) :
    IsOpen (convexHull ℝ (Set.range f)) := by
  rw [isOpen_iff_mem_nhds]; intro u hu
  obtain ⟨a, b, ha, hb⟩ := StrictMono.exists_lt_gt_of_mem_convexHull_range hI hf hu
  exact mem_of_superset (Ioo_mem_nhds ha hb) fun _ hz ↦
    mem_convexHull_range_iff.mpr ⟨a, b, hz.1.le, hz.2.le⟩

/-- For continuous `f : I → ℝ` on order-connected `I ⊆ ℝ`, `convexHull ℝ (Set.range f)` equals
`Set.range f`. -/
theorem Continuous.convexHull_range_eq_range [hI : I.OrdConnected] {f : I → ℝ} (hf : Continuous f) :
    convexHull ℝ (Set.range f) = Set.range f := by
  have hpre : PreconnectedSpace I := Subtype.preconnectedSpace hI.isPreconnected
  exact (convex_iff_ordConnected.mpr (isPreconnected_range hf).ordConnected).convexHull_eq

end OpenAndConvexHull

section GeneralEnvelopes
variable {X : Type*} [TopologicalSpace X]

/-- A function locally bounded on `Set.univ` lies above its lower semicontinuous envelope. -/
theorem lscEnvelope_univ_le {f : X → ℝ} (hf : IsLocallyBoundedOn f univ) (x : X) :
    lscEnvelope univ f x ≤ f x := lscEnvelope_le hf (mem_univ x)

/-- A function locally bounded on `Set.univ` lies below its upper semicontinuous envelope. -/
theorem le_uscEnvelope_univ {f : X → ℝ} (hf : IsLocallyBoundedOn f univ) (x : X) :
    f x ≤ uscEnvelope univ f x := le_uscEnvelope hf (mem_univ x)

private lemma le_lscEnvelope_univ_of_lowerSemicontinuousAt {f : X → ℝ} {x : X}
    (hf : LowerSemicontinuousAt f x) : f x ≤ lscEnvelope univ f x := by
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨U, hU_sub, hU_open, hxU⟩ :=
    mem_nhds_iff.mp ((lowerSemicontinuousAt_iff.mp hf) ((c + f x) / 2) (by linarith))
  have hle : ∀ r ∈ f '' (U ∩ univ), (c + f x) / 2 ≤ r := by
    rintro _ ⟨y, ⟨hyU, -⟩, rfl⟩; exact (hU_sub hyU).le
  have hU_mem : U ∈ lscNbhdSet univ f x :=
    mem_lscNbhdSet_iff.mpr ⟨hU_open, hxU, ⟨(c + f x) / 2, hle⟩⟩
  have hbound : (c + f x) / 2 ≤ lscEnvelope univ f x :=
    (le_csInf (s := f '' (U ∩ univ)) ⟨f x, x, ⟨hxU, mem_univ x⟩, rfl⟩ hle).trans
      (sInf_le_lscEnvelope (mem_univ x) hU_mem)
  linarith

/-- If `f` is continuous at `x`, then `lscEnvelope Set.univ f x = f x`. -/
theorem lscEnvelope_univ_eq_self_of_continuousAt {f : X → ℝ} {x : X} (hf : ContinuousAt f x) :
    lscEnvelope univ f x = f x := by
  obtain ⟨U₀, hU₀_sub, hU₀_open, hxU₀⟩ :=
    mem_nhds_iff.mp (hf.eventually (Ioo_mem_nhds (sub_one_lt (f x)) (lt_add_one (f x))))
  have hU₀ : U₀ ∈ lscNbhdSet univ f x := mem_lscNbhdSet_iff.mpr ⟨hU₀_open, hxU₀, ⟨f x - 1, by
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩; exact (hU₀_sub hy).1.le⟩⟩
  refine le_antisymm ?_ (le_lscEnvelope_univ_of_lowerSemicontinuousAt
    (continuousAt_iff_lower_upperSemicontinuousAt.mp hf).1)
  rw [lscEnvelope_apply]; refine csSup_le ⟨_, U₀, hU₀, rfl⟩ ?_
  rintro _ ⟨U, hU, rfl⟩; obtain ⟨-, hxU, hbdd⟩ := mem_lscNbhdSet_iff.mp hU
  exact csInf_le hbdd ⟨x, ⟨hxU, mem_univ x⟩, rfl⟩

/-- If `f` is continuous at `x`, then `uscEnvelope Set.univ f x = f x`. -/
theorem uscEnvelope_univ_eq_self_of_continuousAt {f : X → ℝ} {x : X} (hf : ContinuousAt f x) :
    uscEnvelope univ f x = f x := by
  have h := lscEnvelope_univ_eq_self_of_continuousAt hf.neg
  rw [lscEnvelope_neg, Pi.neg_apply] at h; linarith

/-- For locally bounded `f`, `LowerSemicontinuousAt f x ↔ lscEnvelope Set.univ f x = f x`. -/
theorem lowerSemicontinuousAt_iff_lscEnvelope_univ_eq {f : X → ℝ} (hf : IsLocallyBoundedOn f univ)
    {x : X} : LowerSemicontinuousAt f x ↔ lscEnvelope univ f x = f x := by
  refine ⟨fun h ↦ le_antisymm (lscEnvelope_univ_le hf x)
    (le_lscEnvelope_univ_of_lowerSemicontinuousAt h), fun h ↦ lowerSemicontinuousAt_iff.mpr ?_⟩
  intro c hc; rw [← h, lscEnvelope_apply] at hc
  have hbdd_sup : BddAbove ((fun U ↦ sInf (f '' (U ∩ univ))) '' lscNbhdSet univ f x) := ⟨f x, by
    rintro _ ⟨U, hU, rfl⟩; obtain ⟨-, hxU, hbdd⟩ := mem_lscNbhdSet_iff.mp hU
    exact csInf_le hbdd ⟨x, ⟨hxU, mem_univ x⟩, rfl⟩⟩
  obtain ⟨_, ⟨U, hU, rfl⟩, hcU⟩ :=
    (lt_csSup_iff hbdd_sup ((hf.lscNbhdSet_nonempty (mem_univ x)).image _)).mp hc
  obtain ⟨hU_open, hxU, hbdd⟩ := mem_lscNbhdSet_iff.mp hU
  filter_upwards [hU_open.mem_nhds hxU] with y hyU
  exact hcU.trans_le (csInf_le hbdd ⟨y, ⟨hyU, mem_univ y⟩, rfl⟩)

/-- For locally bounded `f`, `UpperSemicontinuousAt f x ↔ uscEnvelope Set.univ f x = f x`. -/
theorem upperSemicontinuousAt_iff_uscEnvelope_univ_eq {f : X → ℝ} (hf : IsLocallyBoundedOn f univ)
    {x : X} : UpperSemicontinuousAt f x ↔ uscEnvelope univ f x = f x := by
  rw [← neg_neg f, upperSemicontinuousAt_neg_iff,
    lowerSemicontinuousAt_iff_lscEnvelope_univ_eq hf.neg, lscEnvelope_neg, Pi.neg_apply, neg_inj,
    neg_neg]

/-- For locally bounded `f`, `ContinuousAt f x ↔ lscEnvelope Set.univ f x = uscEnvelope ...`. -/
theorem continuousAt_iff_lscEnvelope_eq_uscEnvelope {f : X → ℝ} (hf : IsLocallyBoundedOn f univ)
    {x : X} : ContinuousAt f x ↔ lscEnvelope univ f x = uscEnvelope univ f x := by
  rw [continuousAt_iff_lower_upperSemicontinuousAt,
    lowerSemicontinuousAt_iff_lscEnvelope_univ_eq hf,
    upperSemicontinuousAt_iff_uscEnvelope_univ_eq hf]
  refine ⟨fun ⟨h1, h2⟩ ↦ h1.trans h2.symm, fun h ↦ ?_⟩
  have h1 := lscEnvelope_univ_le hf x; have h2 := le_uscEnvelope_univ hf x
  exact ⟨by linarith, by linarith⟩

end GeneralEnvelopes

section MonotoneEnvelopes
variable {I : Set ℝ}

/-- Every monotone function `f : I → ℝ` on an open subset `I ⊆ ℝ` is locally bounded on `univ`. -/
theorem Monotone.isLocallyBoundedOn_univ (hI : IsOpen I) {f : I → ℝ} (hf : Monotone f) :
    IsLocallyBoundedOn f univ := by
  rw [isLocallyBoundedOn_real_iff]; intro x _
  obtain ⟨r, hr, hsub⟩ := exists_Ioo_subset_of_isOpen hI x
  let a : I := ⟨x.val - r / 2, hsub ⟨by linarith, by linarith⟩⟩
  let b : I := ⟨x.val + r / 2, hsub ⟨by linarith, by linarith⟩⟩
  refine ⟨Metric.ball x (r / 2), Metric.ball_mem_nhds x (half_pos hr), max |f a| |f b|, ?_⟩
  rintro y ⟨hy, -⟩
  have hdist : |y.val - x.val| < r / 2 := by
    simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hy
  have hay : f a ≤ f y := hf (show x.val - r / 2 ≤ y.val by linarith [(abs_sub_lt_iff.mp hdist).2])
  have hyb : f y ≤ f b := hf (show y.val ≤ x.val + r / 2 by linarith [(abs_sub_lt_iff.mp hdist).1])
  exact abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hay),
    hyb.trans ((le_abs_self _).trans (le_max_right _ _))⟩

/-- For monotone `f : I → ℝ` and `u < x`, `f u ≤ lscEnvelope Set.univ f x`. -/
theorem Monotone.le_lscEnvelope_univ_of_lt {f : I → ℝ} (hf : Monotone f) {u x : I} (hux : u < x) :
    f u ≤ lscEnvelope univ f x := by
  let U : Set I := Subtype.val ⁻¹' Ioi (u : ℝ)
  have hle : ∀ r ∈ f '' (U ∩ univ), f u ≤ r := by rintro _ ⟨w, ⟨hwU, -⟩, rfl⟩; exact hf hwU.le
  have hU : U ∈ lscNbhdSet univ f x :=
    mem_lscNbhdSet_iff.mpr ⟨isOpen_Ioi.preimage continuous_subtypeVal, hux, ⟨f u, hle⟩⟩
  exact (le_csInf (s := f '' (U ∩ univ)) ⟨f x, x, ⟨hux, mem_univ x⟩, rfl⟩ hle).trans
    (sInf_le_lscEnvelope (mem_univ x) hU)

/-- For monotone `f : I → ℝ` and `x < v`, `uscEnvelope Set.univ f x ≤ f v`. -/
theorem Monotone.uscEnvelope_univ_le_of_lt {f : I → ℝ} (hf : Monotone f) {x v : I} (hxv : x < v) :
    uscEnvelope univ f x ≤ f v := by
  let U : Set I := Subtype.val ⁻¹' Iio (v : ℝ)
  have hle : ∀ r ∈ f '' (U ∩ univ), r ≤ f v := by rintro _ ⟨w, ⟨hwU, -⟩, rfl⟩; exact hf hwU.le
  have hU : U ∈ uscNbhdSet univ f x :=
    mem_uscNbhdSet_iff.mpr ⟨isOpen_Iio.preimage continuous_subtypeVal, hxv, ⟨f v, hle⟩⟩
  exact (uscEnvelope_le_sSup (mem_univ x) hU).trans
    (csSup_le (s := f '' (U ∩ univ)) ⟨f x, x, ⟨hxv, mem_univ x⟩, rfl⟩ hle)

/-- On open `I ⊆ ℝ`, `lscEnvelope Set.univ f x = sSup (f '' Set.Iio x)` for monotone `f`. -/
theorem Monotone.lscEnvelope_univ_eq_sSup (hI : IsOpen I) {f : I → ℝ} (hf : Monotone f) (x : I) :
    lscEnvelope univ f x = sSup (f '' Iio x) := by
  obtain ⟨a₀, ha₀⟩ := exists_lt_of_isOpen hI x
  have hbdd_Iio : BddAbove (f '' Iio x) := ⟨f x, by rintro _ ⟨u, hu, rfl⟩; exact hf hu.le⟩
  refine le_antisymm ?_ (csSup_le ⟨f a₀, a₀, ha₀, rfl⟩ ?_)
  · rw [lscEnvelope_apply]; refine csSup_le
      (((Monotone.isLocallyBoundedOn_univ hI hf).lscNbhdSet_nonempty (mem_univ x)).image _) ?_
    rintro _ ⟨U, hU, rfl⟩; obtain ⟨hU_open, hxU, hbdd⟩ := mem_lscNbhdSet_iff.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨u, _, hux, hu_dist, -⟩ := exists_lt_gt_dist_lt hI x hr
    exact (csInf_le hbdd ⟨u, ⟨hball hu_dist, mem_univ u⟩, rfl⟩).trans
      (le_csSup hbdd_Iio ⟨u, hux, rfl⟩)
  · rintro _ ⟨u, hu, rfl⟩; exact Monotone.le_lscEnvelope_univ_of_lt hf hu

/-- On open `I ⊆ ℝ`, `uscEnvelope Set.univ f x = sInf (f '' Set.Ioi x)` for monotone `f`. -/
theorem Monotone.uscEnvelope_univ_eq_sInf (hI : IsOpen I) {f : I → ℝ} (hf : Monotone f) (x : I) :
    uscEnvelope univ f x = sInf (f '' Ioi x) := by
  obtain ⟨b₀, hb₀⟩ := exists_gt_of_isOpen hI x
  have hbdd_Ioi : BddBelow (f '' Ioi x) := ⟨f x, by rintro _ ⟨v, hv, rfl⟩; exact hf hv.le⟩
  refine le_antisymm (le_csInf ⟨f b₀, b₀, hb₀, rfl⟩ ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; exact Monotone.uscEnvelope_univ_le_of_lt hf hv
  · rw [uscEnvelope_apply]; refine le_csInf
      (((Monotone.isLocallyBoundedOn_univ hI hf).uscNbhdSet_nonempty (mem_univ x)).image _) ?_
    rintro _ ⟨U, hU, rfl⟩; obtain ⟨hU_open, hxU, hbdd⟩ := mem_uscNbhdSet_iff.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
    obtain ⟨_, v, -, -, hxv, hv_dist⟩ := exists_lt_gt_dist_lt hI x hr
    exact (csInf_le hbdd_Ioi ⟨v, hxv, rfl⟩).trans
      (le_csSup hbdd ⟨v, ⟨hball hv_dist, mem_univ v⟩, rfl⟩)

/-- On order-connected `I ⊆ ℝ`, `u < x` implies `uscEnvelope Set.univ f u ≤ lscEnvelope ... x`
for monotone `f`. -/
theorem Monotone.uscEnvelope_univ_le_lscEnvelope_univ_of_lt [I.OrdConnected] {f : I → ℝ}
    (hf : Monotone f) {u x : I} (hux : u < x) : uscEnvelope univ f u ≤ lscEnvelope univ f x := by
  obtain ⟨w, huw, hwx⟩ := exists_between hux
  exact (Monotone.uscEnvelope_univ_le_of_lt hf huw).trans
    (Monotone.le_lscEnvelope_univ_of_lt hf hwx)

/-- On order-connected `I ⊆ ℝ`, `u < x` implies `uscEnvelope Set.univ f u < lscEnvelope ... x`
for strictly increasing `f`. -/
theorem StrictMono.uscEnvelope_univ_lt_lscEnvelope_univ [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) {u x : I} (hux : u < x) : uscEnvelope univ f u < lscEnvelope univ f x := by
  obtain ⟨w₁, huw₁, hw₁x⟩ := exists_between hux
  obtain ⟨w₂, hw₁w₂, hw₂x⟩ := exists_between hw₁x
  exact ((Monotone.uscEnvelope_univ_le_of_lt hf.monotone huw₁).trans_lt (hf hw₁w₂)).trans_le
    (Monotone.le_lscEnvelope_univ_of_lt hf.monotone hw₂x)

/-- On an open interval `I ⊆ ℝ`, `lscEnvelope Set.univ f` is strictly increasing for
`StrictMono f`. -/
theorem StrictMono.lscEnvelope_univ [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) : StrictMono (lscEnvelope univ f) := fun u _ hux ↦ by
  have hlb := Monotone.isLocallyBoundedOn_univ hI hf.monotone
  exact ((lscEnvelope_univ_le hlb u).trans (le_uscEnvelope_univ hlb u)).trans_lt
    (StrictMono.uscEnvelope_univ_lt_lscEnvelope_univ hf hux)

/-- On an open interval `I ⊆ ℝ`, `uscEnvelope Set.univ f` is strictly increasing for
`StrictMono f`. -/
theorem StrictMono.uscEnvelope_univ [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) : StrictMono (uscEnvelope univ f) := fun _ x hux ↦ by
  have hlb := Monotone.isLocallyBoundedOn_univ hI hf.monotone
  exact (StrictMono.uscEnvelope_univ_lt_lscEnvelope_univ hf hux).trans_le
    ((lscEnvelope_univ_le hlb x).trans (le_uscEnvelope_univ hlb x))

private lemma monotone_lscEnvelope_univ [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : Monotone f) : Monotone (lscEnvelope univ f) := fun u _ hux ↦ by
  rcases hux.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hlb := Monotone.isLocallyBoundedOn_univ hI hf
    exact ((lscEnvelope_univ_le hlb u).trans (le_uscEnvelope_univ hlb u)).trans
      (Monotone.uscEnvelope_univ_le_lscEnvelope_univ_of_lt hf hlt)

private lemma monotone_uscEnvelope_univ [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : Monotone f) : Monotone (uscEnvelope univ f) := fun _ x hux ↦ by
  rcases hux.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hlb := Monotone.isLocallyBoundedOn_univ hI hf
    exact (Monotone.uscEnvelope_univ_le_lscEnvelope_univ_of_lt hf hlt).trans
      ((lscEnvelope_univ_le hlb x).trans (le_uscEnvelope_univ hlb x))

/-- Absorption `lscEnvelope Set.univ (uscEnvelope Set.univ f) = lscEnvelope Set.univ f` on open
intervals. -/
theorem Monotone.lscEnvelope_uscEnvelope_univ [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : Monotone f) : lscEnvelope univ (uscEnvelope univ f) = lscEnvelope univ f := by
  ext x; have hlb := Monotone.isLocallyBoundedOn_univ hI hf
  have hmono := monotone_uscEnvelope_univ hI hf
  obtain ⟨a₀, ha₀⟩ := exists_lt_of_isOpen hI x
  refine le_antisymm ?_ ?_
  · rw [Monotone.lscEnvelope_univ_eq_sSup hI hmono x]
    refine csSup_le ⟨uscEnvelope univ f a₀, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩; exact Monotone.uscEnvelope_univ_le_lscEnvelope_univ_of_lt hf hu
  · rw [Monotone.lscEnvelope_univ_eq_sSup hI hf x]
    refine csSup_le ⟨f a₀, a₀, ha₀, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (le_uscEnvelope_univ hlb u).trans (Monotone.le_lscEnvelope_univ_of_lt hmono hu)

/-- Absorption `uscEnvelope Set.univ (lscEnvelope Set.univ f) = uscEnvelope Set.univ f` on open
intervals. -/
theorem Monotone.uscEnvelope_lscEnvelope_univ [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : Monotone f) : uscEnvelope univ (lscEnvelope univ f) = uscEnvelope univ f := by
  ext x; have hlb := Monotone.isLocallyBoundedOn_univ hI hf
  have hmono := monotone_lscEnvelope_univ hI hf
  obtain ⟨b₀, hb₀⟩ := exists_gt_of_isOpen hI x
  refine le_antisymm ?_ ?_
  · rw [Monotone.uscEnvelope_univ_eq_sInf hI hf x]
    refine le_csInf ⟨f b₀, b₀, hb₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    exact (Monotone.uscEnvelope_univ_le_of_lt hmono hv).trans (lscEnvelope_univ_le hlb v)
  · rw [Monotone.uscEnvelope_univ_eq_sInf hI hmono x]
    refine le_csInf ⟨lscEnvelope univ f b₀, b₀, hb₀, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩; exact Monotone.uscEnvelope_univ_le_lscEnvelope_univ_of_lt hf hv

/-- For monotone `f` on an open interval `I ⊆ ℝ`, `LowerSemicontinuousAt (uscEnvelope univ f) x`
iff `ContinuousAt f x`. -/
theorem lowerSemicontinuousAt_uscEnvelope_univ_iff_continuousAt [I.OrdConnected] (hI : IsOpen I)
    {f : I → ℝ} (hf : Monotone f) {x : I} :
    LowerSemicontinuousAt (uscEnvelope univ f) x ↔ ContinuousAt f x := by
  rw [lowerSemicontinuousAt_iff_lscEnvelope_univ_eq
      (Monotone.isLocallyBoundedOn_univ hI (monotone_uscEnvelope_univ hI hf)),
    continuousAt_iff_lscEnvelope_eq_uscEnvelope (Monotone.isLocallyBoundedOn_univ hI hf),
    Monotone.lscEnvelope_uscEnvelope_univ hI hf]

/-- For monotone `f` on an open interval `I ⊆ ℝ`, `UpperSemicontinuousAt (lscEnvelope univ f) x`
iff `ContinuousAt f x`. -/
theorem upperSemicontinuousAt_lscEnvelope_univ_iff_continuousAt [I.OrdConnected] (hI : IsOpen I)
    {f : I → ℝ} (hf : Monotone f) {x : I} :
    UpperSemicontinuousAt (lscEnvelope univ f) x ↔ ContinuousAt f x := by
  rw [upperSemicontinuousAt_iff_uscEnvelope_univ_eq
      (Monotone.isLocallyBoundedOn_univ hI (monotone_lscEnvelope_univ hI hf)),
    continuousAt_iff_lscEnvelope_eq_uscEnvelope (Monotone.isLocallyBoundedOn_univ hI hf),
    Monotone.uscEnvelope_lscEnvelope_univ hI hf, eq_comm]

/-- On order-connected `I ⊆ ℝ`, `{x : I | ¬ ContinuousAt f x}` is countable for monotone `f`. -/
theorem Monotone.countable_not_continuousAt_subtype [I.OrdConnected] {f : I → ℝ}
    (hf : Monotone f) : {x : I | ¬ ContinuousAt f x}.Countable :=
  hf.countable_not_continuousAt

/-- The range of a continuous strictly increasing function on an open interval `I ⊆ ℝ` is open. -/
theorem StrictMono.isOpen_range_of_isOpen [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) : IsOpen (Set.range f) :=
  Continuous.convexHull_range_eq_range hfc ▸ StrictMono.isOpen_convexHull_range hI hf

/-- Homeomorphism `I ≃ₜ Set.range f` induced by continuous strictly increasing `f : I → ℝ`. -/
noncomputable def StrictMono.homeomorphRange [hI : I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) : I ≃ₜ Set.range f := by
  have hpre : PreconnectedSpace I := Subtype.preconnectedSpace hI.isPreconnected
  have hord : (Set.range f).OrdConnected := (isPreconnected_range hfc).ordConnected
  have htop : OrderTopology (Set.range f) := orderTopology_of_ordConnected
  exact (hf.orderIso f).toHomeomorph

@[simp, grind =] theorem StrictMono.coe_homeomorphRange_apply [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) (x : I) :
    (StrictMono.homeomorphRange hf hfc x : ℝ) = f x := rfl

@[simp] theorem StrictMono.homeomorphRange_symm_apply [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) (x : I) :
    (StrictMono.homeomorphRange hf hfc).symm ⟨f x, x, rfl⟩ = x :=
  (StrictMono.homeomorphRange hf hfc).symm_apply_apply x

end MonotoneEnvelopes

/-! ### 2. Generalized Inverse Definition and Uniqueness -/

section GeneralizedInverse
variable {I : Set ℝ}

/-- Generalized inverse `f^{(-1)}` of `f : I → ℝ` on nonempty `I ⊆ ℝ`, equal to
`sSup (Subtype.val '' {x : I | f x ≤ u})` when that supremum lies in `I`. -/
noncomputable def genInv [Nonempty I] (f : I → ℝ) (u : ℝ) : I := by
  classical
  exact if h : sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I then
    ⟨sSup (Subtype.val '' {x : I | f x ≤ u}), h⟩
  else Classical.arbitrary I

/-- Explicit definitional unfolding of `Real.genInv`. -/
theorem genInv_def [Nonempty I] (f : I → ℝ) (u : ℝ)
    [Decidable (sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I)] :
    genInv f u = if h : sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I then
      ⟨sSup (Subtype.val '' {x : I | f x ≤ u}), h⟩ else Classical.arbitrary I := by
  unfold genInv; split_ifs <;> rfl

/-- Evaluation of `genInv f u` when `sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I`. -/
theorem genInv_of_sSup_mem [Nonempty I] {f : I → ℝ} {u : ℝ}
    (h : sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I) :
    genInv f u = ⟨sSup (Subtype.val '' {x : I | f x ≤ u}), h⟩ := by
  classical rw [genInv_def]; split_ifs; rfl

private lemma nonempty_image_val_le {f : I → ℝ} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    (Subtype.val '' {x : I | f x ≤ u}).Nonempty :=
  let ⟨a, _, hau, _⟩ := mem_convexHull_range_iff.mp hu; ⟨(a : ℝ), a, hau, rfl⟩

private lemma bddAbove_image_val_le {f : I → ℝ} (hf : StrictMono f) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : BddAbove (Subtype.val '' {x : I | f x ≤ u}) := by
  obtain ⟨_, b, _, hub⟩ := mem_convexHull_range_iff.mp hu
  exact ⟨(b : ℝ), by rintro _ ⟨x, hx : f x ≤ u, rfl⟩; exact hf.le_iff_le.mp (hx.trans hub)⟩

private lemma sSup_image_val_le_mem [hI : I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : sSup (Subtype.val '' {x : I | f x ≤ u}) ∈ I := by
  obtain ⟨a, b, hau, hub⟩ := mem_convexHull_range_iff.mp hu
  refine hI.out a.property b.property ⟨le_csSup (bddAbove_image_val_le hf hu) ⟨a, hau, rfl⟩,
    csSup_le (nonempty_image_val_le hu) ?_⟩
  rintro _ ⟨x, hx : f x ≤ u, rfl⟩; exact hf.le_iff_le.mp (hx.trans hub)

/-- Coercion `(genInv f u : ℝ) = sSup (Subtype.val '' {x : I | f x ≤ u})` on `convexHull` of range.
-/
theorem coe_genInv_eq_sSup [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) :
    (genInv f u : ℝ) = sSup (Subtype.val '' {x : I | f x ≤ u}) := by
  rw [genInv_of_sSup_mem (sSup_image_val_le_mem hf hu)]

/-- Lower bound `x ≤ genInv f u` from `f x ≤ u` for `u ∈ convexHull ℝ (Set.range f)`. -/
theorem le_genInv_of_le [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) {x : I}
    {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) (hx : f x ≤ u) : x ≤ genInv f u := by
  rw [← Subtype.coe_le_coe, coe_genInv_eq_sSup hf hu]
  exact le_csSup (bddAbove_image_val_le hf hu) ⟨x, hx, rfl⟩

/-- Upper bound `genInv f u ≤ x` from `u ≤ f x` for `u ∈ convexHull ℝ (Set.range f)`. -/
theorem genInv_le_of_le [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) {x : I}
    {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) (hx : u ≤ f x) : genInv f u ≤ x := by
  rw [← Subtype.coe_le_coe, coe_genInv_eq_sSup hf hu]
  refine csSup_le (nonempty_image_val_le hu) ?_
  rintro _ ⟨w, hw : f w ≤ u, rfl⟩; exact hf.le_iff_le.mp (hw.trans hx)

/-- If `w < genInv f u` and `u ∈ convexHull ℝ (Set.range f)`, then `f w ≤ u`. -/
theorem apply_le_of_lt_genInv [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) {w : I}
    {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) (hw : w < genInv f u) : f w ≤ u := by
  have hw' : (w : ℝ) < sSup (Subtype.val '' {x : I | f x ≤ u}) := by
    rwa [← coe_genInv_eq_sSup hf hu]
  obtain ⟨_, ⟨x, hx : f x ≤ u, rfl⟩, hwx⟩ :=
    (lt_csSup_iff (bddAbove_image_val_le hf hu) (nonempty_image_val_le hu)).mp hw'
  exact (hf.monotone (Subtype.coe_lt_coe.mp hwx).le).trans hx

/-- If `genInv f u < v` and `u ∈ convexHull ℝ (Set.range f)`, then `u < f v`. -/
theorem lt_apply_of_genInv_lt [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) {v : I}
    {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) (hv : genInv f u < v) : u < f v := by
  by_contra! hfv; exact not_le_of_gt hv (le_genInv_of_le hf hu hfv)

/-- Left inverse identity `genInv f (f x) = x` for strictly increasing `f : I → ℝ`. -/
@[simp] theorem genInv_apply [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f)
    (x : I) : genInv f (f x) = x :=
  le_antisymm (genInv_le_of_le hf (mem_convexHull_range_self f x) le_rfl)
    (le_genInv_of_le hf (mem_convexHull_range_self f x) le_rfl)

/-- `genInv f` is a `Function.LeftInverse` of strictly increasing `f : I → ℝ`. -/
theorem leftInverse_genInv [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) :
    Function.LeftInverse (genInv f) f := genInv_apply hf

/-- `genInv f` is monotone on `convexHull ℝ (Set.range f)` for strictly increasing `f : I → ℝ`. -/
theorem monotoneOn_genInv [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) :
    MonotoneOn (genInv f) (convexHull ℝ (Set.range f)) := fun u hu v hv huv ↦ by
  rw [← Subtype.coe_le_coe, coe_genInv_eq_sSup hf hu, coe_genInv_eq_sSup hf hv]
  exact csSup_le_csSup (bddAbove_image_val_le hf hv) (nonempty_image_val_le hu)
    (image_mono fun _ (hx : f _ ≤ u) ↦ hx.trans huv)

/-- Right inverse on the range: `f (genInv f y) = y` for `y ∈ Set.range f`. -/
theorem apply_genInv_of_mem_range [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f)
    {y : ℝ} (hy : y ∈ Set.range f) : f (genInv f y) = y := by
  obtain ⟨x, rfl⟩ := hy; rw [genInv_apply hf x]

/-- Positive affine covariance `genInv (fun x ↦ a * f x + b) (a * u + b) = genInv f u` (`0 < a`). -/
theorem genInv_pos_affine [Nonempty I] {f : I → ℝ} {a : ℝ} (ha : 0 < a) (b u : ℝ) :
    genInv (fun x ↦ a * f x + b) (a * u + b) = genInv f u := by
  classical
  have hset : {x : I | a * f x + b ≤ a * u + b} = {x : I | f x ≤ u} := by
    ext x; simp [mul_le_mul_iff_right₀ ha]
  simp only [genInv_def, hset]

private lemma eq_genInv_of_monotone_leftInv [Nonempty I] [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) {g : convexHull ℝ (Set.range f) → I} (hg : Monotone g)
    (hleft : ∀ x : I, g ⟨f x, mem_convexHull_range_self f x⟩ = x) :
    g = fun u ↦ genInv f u.val := by
  funext y; refine le_antisymm ?_ ?_
  · by_contra! hlt; obtain ⟨v, hxv, hvg⟩ := exists_between hlt
    have hgv : g y ≤ v := by
      simpa only [hleft v] using hg
        (show y ≤ ⟨f v,
          mem_convexHull_range_self f v⟩ from (lt_apply_of_genInv_lt hf y.property hxv).le)
    exact not_lt_of_ge hgv hvg
  · by_contra! hlt; obtain ⟨u, hgu, hux⟩ := exists_between hlt
    have hug : u ≤ g y := by
      simpa only [hleft u] using
        hg (show ⟨f u, mem_convexHull_range_self f u⟩ ≤
          y from apply_le_of_lt_genInv hf y.property hux)
    exact not_lt_of_ge hug hgu

/-- Uniqueness on `convexHull ℝ (Set.range f)` of a monotone left inverse of `f`. -/
theorem eqOn_genInv_of_monotoneOn_leftInv [Nonempty I] [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) {g : ℝ → I} (hg : MonotoneOn g (convexHull ℝ (Set.range f)))
    (hleft : ∀ x : I, g (f x) = x) : EqOn g (genInv f) (convexHull ℝ (Set.range f)) := fun y hy ↦
  congrFun (eq_genInv_of_monotone_leftInv hf (g := fun u : convexHull ℝ (Set.range f) ↦ g u.val)
    (fun u v huv ↦ hg u.property v.property huv) hleft) ⟨y, hy⟩

/-- Existence and uniqueness of the monotone left inverse of `f` on `convexHull ℝ (Set.range f)`. -/
theorem existsUnique_monotoneOn_leftInv [Nonempty I] [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) : ∃! g : convexHull ℝ (Set.range f) → I,
      Monotone g ∧ ∀ x : I, g ⟨f x, mem_convexHull_range_self f x⟩ = x :=
  ⟨fun u ↦ genInv f u.val,
    ⟨fun u v huv ↦ monotoneOn_genInv hf u.property v.property huv, fun x ↦ genInv_apply hf x⟩,
    fun _ ⟨hg, hleft⟩ ↦ eq_genInv_of_monotone_leftInv hf hg hleft⟩

/-- `genInv f` is continuous on `convexHull ℝ (Set.range f)` for strictly increasing `f : I → ℝ`. -/
theorem continuousOn_genInv [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f) :
    ContinuousOn (genInv f) (convexHull ℝ (Set.range f)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hord : (convexHull ℝ (Set.range f)).OrdConnected :=
    convex_iff_ordConnected.mp (convex_convexHull ℝ (Set.range f))
  have htop₁ : OrderTopology (convexHull ℝ (Set.range f)) := orderTopology_of_ordConnected
  have htop₂ : OrderTopology I := orderTopology_of_ordConnected
  have hmono : Monotone (fun u : convexHull ℝ (Set.range f) ↦ genInv f u.val) :=
    fun u v huv ↦ monotoneOn_genInv hf u.property v.property huv
  exact hmono.continuous_of_surjective fun x ↦
    ⟨⟨f x, mem_convexHull_range_self f x⟩, genInv_apply hf x⟩

/-- On an open interval `I ⊆ ℝ`, `genInv f` is continuous at every `u ∈ convexHull ℝ (Set.range f)`.
-/
theorem continuousAt_genInv [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    ContinuousAt (genInv f) u :=
  (continuousOn_genInv hf).continuousAt ((StrictMono.isOpen_convexHull_range hI hf).mem_nhds hu)

/-- Agreement of `genInv f` with `(StrictMono.homeomorphRange hf hfc).symm` on `Set.range f`. -/
theorem genInv_eq_homeomorphRange_symm [Nonempty I] [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) {y : ℝ} (hy : y ∈ Set.range f) :
    genInv f y = (StrictMono.homeomorphRange hf hfc).symm ⟨y, hy⟩ := by
  obtain ⟨x, rfl⟩ := hy; rw [genInv_apply hf x, StrictMono.homeomorphRange_symm_apply hf hfc x]

/-- Agreement of `genInv f` with `Function.invFun f` on `Set.range f`. -/
theorem genInv_eq_invFun [Nonempty I] [I.OrdConnected] {f : I → ℝ} (hf : StrictMono f)
    {y : ℝ} (hy : y ∈ Set.range f) : genInv f y = Function.invFun f y := by
  obtain ⟨x, rfl⟩ := hy; rw [genInv_apply hf x, Function.leftInverse_invFun hf.injective x]

/-- For continuous strictly increasing `f`, `genInv f` is strictly increasing on `convexHull` of
`Set.range f`. -/
theorem strictMonoOn_genInv_of_continuous [Nonempty I] [I.OrdConnected] {f : I → ℝ}
    (hf : StrictMono f) (hfc : Continuous f) :
    StrictMonoOn (genInv f) (convexHull ℝ (Set.range f)) := by
  rw [Continuous.convexHull_range_eq_range hfc]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  rw [genInv_apply hf a, genInv_apply hf b]; exact hf.lt_iff_lt.mp hab

end GeneralizedInverse

/-! ### 3. Composition Principle -/

section Composition

/-- Preimage characterization `(genInv f y : ℝ) ∈ convexHull ℝ (Set.range (Subtype.val ∘ g)) ↔
y ∈ convexHull ℝ (Set.range (f ∘ g))` for `y ∈ convexHull ℝ (Set.range f)`. -/
theorem genInv_mem_convexHull_range_iff {I J : Set ℝ} (hI : IsOpen I)
    [Nonempty J] [J.OrdConnected] {g : I → J} (hg : StrictMono g) {f : J → ℝ} (hf : StrictMono f)
    {y : ℝ} (hy : y ∈ convexHull ℝ (Set.range f)) :
    (genInv f y : ℝ) ∈ convexHull ℝ (Set.range (Subtype.val ∘ g)) ↔
      y ∈ convexHull ℝ (Set.range (f ∘ g)) := by
  have hg' : StrictMono (Subtype.val ∘ g) := fun _ _ hab ↦ hg hab
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
  · obtain ⟨a, b, ha, hb⟩ := StrictMono.exists_lt_gt_of_mem_convexHull_range hI hg' hmem
    exact mem_convexHull_range_iff.mpr
      ⟨a, b, apply_le_of_lt_genInv hf hy ha, (lt_apply_of_genInv_lt hf hy hb).le⟩
  · obtain ⟨a, b, ha, hb⟩ := mem_convexHull_range_iff.mp hmem
    exact mem_convexHull_range_iff.mpr
      ⟨a, b, Subtype.coe_le_coe.mpr (le_genInv_of_le hf hy ha),
        Subtype.coe_le_coe.mpr (genInv_le_of_le hf hy hb)⟩

/-- Domain set identity for the composed generalized inverse on `convexHull ℝ (Set.range f)`. -/
theorem setOf_genInv_mem_convexHull_range_eq {I J : Set ℝ} (hI : IsOpen I)
    [Nonempty J] [J.OrdConnected] {g : I → J} (hg : StrictMono g) {f : J → ℝ} (hf : StrictMono f) :
    {y ∈ convexHull ℝ (Set.range f) |
        (genInv f y : ℝ) ∈ convexHull ℝ (Set.range (Subtype.val ∘ g))} =
      convexHull ℝ (Set.range (f ∘ g)) := by
  ext y
  refine ⟨fun ⟨hy, hgy⟩ ↦ (genInv_mem_convexHull_range_iff hI hg hf hy).mp hgy, fun hy ↦ ?_⟩
  have hy_f : y ∈ convexHull ℝ (Set.range f) := convexHull_mono (range_comp_subset_range g f) hy
  exact ⟨hy_f, (genInv_mem_convexHull_range_iff hI hg hf hy_f).mpr hy⟩

/-- Composition law `genInv (f ∘ g) y = genInv (Subtype.val ∘ g) (genInv f y)` on
`convexHull ℝ (Set.range (f ∘ g))`. -/
theorem genInv_comp_apply {I J : Set ℝ} [Nonempty I] [I.OrdConnected] [Nonempty J] [J.OrdConnected]
    {g : I → J} (hg : StrictMono g) {f : J → ℝ} (hf : StrictMono f)
    {y : ℝ} (hy : y ∈ convexHull ℝ (Set.range (f ∘ g))) :
    genInv (f ∘ g) y = genInv (Subtype.val ∘ g) (genInv f y) := by
  have hg' : StrictMono (Subtype.val ∘ g) := fun _ _ hab ↦ hg hab
  have hfg : StrictMono (f ∘ g) := hf.comp hg
  have hy_f : y ∈ convexHull ℝ (Set.range f) := convexHull_mono (range_comp_subset_range g f) hy
  obtain ⟨a₀, b₀, ha₀, hb₀⟩ := mem_convexHull_range_iff.mp hy
  have hz_mem : (genInv f y : ℝ) ∈ convexHull ℝ (Set.range (Subtype.val ∘ g)) :=
    mem_convexHull_range_iff.mpr ⟨a₀, b₀, Subtype.coe_le_coe.mpr (le_genInv_of_le hf hy_f ha₀),
      Subtype.coe_le_coe.mpr (genInv_le_of_le hf hy_f hb₀)⟩
  refine le_antisymm ?_ ?_
  · by_contra! hlt; obtain ⟨w, hzw, hwx⟩ := exists_between hlt
    exact not_lt_of_ge (le_genInv_of_le hg' hz_mem
      (Subtype.coe_le_coe.mpr (le_genInv_of_le hf hy_f (apply_le_of_lt_genInv hfg hy hwx)))) hzw
  · by_contra! hlt; obtain ⟨w, hxw, hwz⟩ := exists_between hlt
    exact not_lt_of_ge (genInv_le_of_le hg' hz_mem (Subtype.coe_le_coe.mpr
      (genInv_le_of_le hf hy_f (lt_apply_of_genInv_lt hfg hy hxw).le))) hwz

/-- `Set.EqOn` form of the composition law on `convexHull ℝ (Set.range (f ∘ g))`. -/
theorem eqOn_genInv_comp {I J : Set ℝ} [Nonempty I] [I.OrdConnected] [Nonempty J] [J.OrdConnected]
    {g : I → J} (hg : StrictMono g) {f : J → ℝ} (hf : StrictMono f) :
    EqOn (genInv (f ∘ g)) (fun y ↦ genInv (Subtype.val ∘ g) (genInv f y))
      (convexHull ℝ (Set.range (f ∘ g))) :=
  fun _ hy ↦ genInv_comp_apply hg hf hy

end Composition

/-! ### 4. Envelope Inequality Equivalences and Jump-Function Benchmark -/

section EnvelopeInequalities
variable {I : Set ℝ}

/-- Lower envelope bound `lscEnvelope Set.univ f (genInv f u) ≤ u` on `convexHull ℝ (Set.range f)`.
-/
theorem lscEnvelope_genInv_le [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    lscEnvelope univ f (genInv f u) ≤ u := by
  rw [Monotone.lscEnvelope_univ_eq_sSup hI hf.monotone (genInv f u)]
  obtain ⟨a, ha⟩ := exists_lt_of_isOpen hI (genInv f u)
  refine csSup_le ⟨f a, a, ha, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩; exact apply_le_of_lt_genInv hf hu hw

/-- Upper envelope bound `u ≤ uscEnvelope Set.univ f (genInv f u)` on `convexHull ℝ (Set.range f)`.
-/
theorem le_uscEnvelope_genInv [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    u ≤ uscEnvelope univ f (genInv f u) := by
  rw [Monotone.uscEnvelope_univ_eq_sInf hI hf.monotone (genInv f u)]
  obtain ⟨b, hb⟩ := exists_gt_of_isOpen hI (genInv f u)
  refine le_csInf ⟨f b, b, hb, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩; exact (lt_apply_of_genInv_lt hf hu hv).le

private lemma mem_upperBounds_image_val_of_Iio_subset (hI : IsOpen I) {T₁ T₂ : Set I}
    (hIio : ∀ x ∈ T₂, Iio x ⊆ T₁) {M : ℝ} (hM : M ∈ upperBounds (Subtype.val '' T₁)) :
    M ∈ upperBounds (Subtype.val '' T₂) := by
  rintro _ ⟨x, hx, rfl⟩; refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨r, hr, hsub⟩ := exists_Ioo_subset_of_isOpen hI x
  let δ : ℝ := min (r / 2) (((x : ℝ) - c) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr) (half_pos (sub_pos.mpr hc))
  have hδ_lt_r : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let w : I := ⟨(x : ℝ) - δ, hsub ⟨by linarith, by linarith⟩⟩
  have hcw : c < (w : ℝ) := by
    have hle : δ ≤ ((x : ℝ) - c) / 2 := min_le_right _ _
    change c < (x : ℝ) - δ; linarith
  exact hcw.trans_le (hM ⟨w, hIio x hx (show (x : ℝ) - δ < (x : ℝ) by linarith), rfl⟩)

private lemma sSup_image_val_eq_of_subset_of_Iio_subset (hI : IsOpen I) {T₁ T₂ : Set I}
    (hsub : T₁ ⊆ T₂) (hIio : ∀ x ∈ T₂, Iio x ⊆ T₁) :
    sSup (Subtype.val '' T₁) = sSup (Subtype.val '' T₂) := by
  have hbdd_iff : BddAbove (Subtype.val '' T₁) ↔ BddAbove (Subtype.val '' T₂) :=
    ⟨fun ⟨M, hM⟩ ↦ ⟨M, mem_upperBounds_image_val_of_Iio_subset hI hIio hM⟩,
      fun h ↦ h.mono (image_mono hsub)⟩
  by_cases hne₂ : T₂.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne₂; obtain ⟨w₀, hw₀⟩ := exists_lt_of_isOpen hI x₀
    by_cases hbdd₂ : BddAbove (Subtype.val '' T₂)
    · have hbdd₁ : BddAbove (Subtype.val '' T₁) := hbdd_iff.mpr hbdd₂
      refine le_antisymm (csSup_le_csSup hbdd₂ ⟨w₀.val, w₀, hIio x₀ hx₀ hw₀, rfl⟩ (image_mono hsub))
        (csSup_le ⟨x₀.val, x₀, hx₀, rfl⟩ ?_)
      exact mem_upperBounds_image_val_of_Iio_subset hI hIio fun _ hy ↦ le_csSup hbdd₁ hy
    · rw [Real.sSup_of_not_bddAbove (mt hbdd_iff.mp hbdd₂), Real.sSup_of_not_bddAbove hbdd₂]
  · rw [not_nonempty_iff_eq_empty] at hne₂; simp [eq_empty_of_subset hsub hne₂, hne₂]

/-- Global invariance `genInv (lscEnvelope Set.univ f) = genInv f` for monotone `f` on open `I`. -/
theorem genInv_lscEnvelope_eq [Nonempty I] (hI : IsOpen I) {f : I → ℝ} (hf : Monotone f) :
    genInv (lscEnvelope univ f) = genInv f := by
  funext u; classical
  have hsup : sSup (Subtype.val '' {x : I | f x ≤ u}) =
      sSup (Subtype.val '' {x : I | lscEnvelope univ f x ≤ u}) :=
    sSup_image_val_eq_of_subset_of_Iio_subset hI
      (fun x (hx : f x ≤ u) ↦
        (lscEnvelope_univ_le (Monotone.isLocallyBoundedOn_univ hI hf) x).trans hx)
      fun _ (hx : lscEnvelope univ f _ ≤ u) _ hwx ↦
        (Monotone.le_lscEnvelope_univ_of_lt hf hwx).trans hx
  simp only [genInv_def, hsup]

/-- Global invariance `genInv (uscEnvelope Set.univ f) = genInv f` for monotone `f` on open `I`. -/
theorem genInv_uscEnvelope_eq [Nonempty I] (hI : IsOpen I) {f : I → ℝ} (hf : Monotone f) :
    genInv (uscEnvelope univ f) = genInv f := by
  funext u; classical
  have hsup : sSup (Subtype.val '' {x : I | uscEnvelope univ f x ≤ u}) =
      sSup (Subtype.val '' {x : I | f x ≤ u}) :=
    sSup_image_val_eq_of_subset_of_Iio_subset hI
      (fun x (hx : uscEnvelope univ f x ≤ u) ↦
        (le_uscEnvelope_univ (Monotone.isLocallyBoundedOn_univ hI hf) x).trans hx)
      fun _ (hx : f _ ≤ u) _ hwx ↦ (Monotone.uscEnvelope_univ_le_of_lt hf hwx).trans hx
  simp only [genInv_def, hsup]

/-- Strict upper bound equivalence `genInv f u < x ↔ u < lscEnvelope Set.univ f x`. -/
theorem genInv_lt_iff [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    genInv f u < x ↔ u < lscEnvelope univ f x := by
  refine ⟨fun hlt ↦ (le_uscEnvelope_genInv hI hf hu).trans_lt
    (StrictMono.uscEnvelope_univ_lt_lscEnvelope_univ hf hlt), fun hlt ↦ ?_⟩
  by_contra! hle
  exact not_le_of_gt hlt
    (((StrictMono.lscEnvelope_univ hI hf).monotone hle).trans (lscEnvelope_genInv_le hI hf hu))

/-- Strict lower bound equivalence `x < genInv f u ↔ uscEnvelope Set.univ f x < u`. -/
theorem lt_genInv_iff [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    x < genInv f u ↔ uscEnvelope univ f x < u := by
  refine ⟨fun hlt ↦ (StrictMono.uscEnvelope_univ_lt_lscEnvelope_univ hf hlt).trans_le
    (lscEnvelope_genInv_le hI hf hu), fun hlt ↦ ?_⟩
  by_contra! hle
  exact not_le_of_gt hlt
    ((le_uscEnvelope_genInv hI hf hu).trans ((StrictMono.uscEnvelope_univ hI hf).monotone hle))

/-- Weak upper bound equivalence `genInv f u ≤ x ↔ u ≤ uscEnvelope Set.univ f x`. -/
theorem genInv_le_iff [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    genInv f u ≤ x ↔ u ≤ uscEnvelope univ f x := by
  rw [← not_lt, lt_genInv_iff hI hf hu, not_lt]

/-- Weak lower bound equivalence `x ≤ genInv f u ↔ lscEnvelope Set.univ f x ≤ u`. -/
theorem le_genInv_iff [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    x ≤ genInv f u ↔ lscEnvelope univ f x ≤ u := by
  rw [← not_lt, genInv_lt_iff hI hf hu, not_lt]

/-- Equality characterization `genInv f u = x ↔ u ∈ Icc (lscEnvelope ...) (uscEnvelope ...)`. -/
theorem genInv_eq_iff [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    genInv f u = x ↔ u ∈ Icc (lscEnvelope univ f x) (uscEnvelope univ f x) := by
  rw [le_antisymm_iff, genInv_le_iff hI hf hu, le_genInv_iff hI hf hu, and_comm]; rfl

/-- Any `u ∈ Icc (lscEnvelope Set.univ f x) (uscEnvelope Set.univ f x)` satisfies `genInv f u = x`.
-/
theorem genInv_eq_of_mem_Icc_envelopes [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} {u : ℝ}
    (hu : u ∈ Icc (lscEnvelope univ f x) (uscEnvelope univ f x)) : genInv f u = x := by
  obtain ⟨a, hax⟩ := exists_lt_of_isOpen hI x; obtain ⟨b, hxb⟩ := exists_gt_of_isOpen hI x
  exact (genInv_eq_iff hI hf (mem_convexHull_range_iff.mpr
    ⟨a, b, (Monotone.le_lscEnvelope_univ_of_lt hf.monotone hax).trans hu.1,
      hu.2.trans (Monotone.uscEnvelope_univ_le_of_lt hf.monotone hxb)⟩)).mpr hu

/-- Left inverse evaluation `genInv f (lscEnvelope Set.univ f x) = x` on an open interval. -/
theorem genInv_lscEnvelope_apply [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) (x : I) : genInv f (lscEnvelope univ f x) = x := by
  have hlb := Monotone.isLocallyBoundedOn_univ hI hf.monotone
  exact genInv_eq_of_mem_Icc_envelopes hI hf
    ⟨le_rfl, (lscEnvelope_univ_le hlb x).trans (le_uscEnvelope_univ hlb x)⟩

/-- Left inverse evaluation `genInv f (uscEnvelope Set.univ f x) = x` on an open interval. -/
theorem genInv_uscEnvelope_apply [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) (x : I) : genInv f (uscEnvelope univ f x) = x := by
  have hlb := Monotone.isLocallyBoundedOn_univ hI hf.monotone
  exact genInv_eq_of_mem_Icc_envelopes hI hf
    ⟨(lscEnvelope_univ_le hlb x).trans (le_uscEnvelope_univ hlb x), le_rfl⟩

/-- At a continuity point `x` of `f`, `genInv f u < x ↔ u < f x`. -/
theorem genInv_lt_iff_of_continuousAt [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} (hx : ContinuousAt f x) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : genInv f u < x ↔ u < f x := by
  rw [genInv_lt_iff hI hf hu, lscEnvelope_univ_eq_self_of_continuousAt hx]

/-- At a continuity point `x` of `f`, `genInv f u ≤ x ↔ u ≤ f x`. -/
theorem genInv_le_iff_of_continuousAt [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} (hx : ContinuousAt f x) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : genInv f u ≤ x ↔ u ≤ f x := by
  rw [genInv_le_iff hI hf hu, uscEnvelope_univ_eq_self_of_continuousAt hx]

/-- At a continuity point `x` of `f`, `x < genInv f u ↔ f x < u`. -/
theorem lt_genInv_iff_of_continuousAt [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} (hx : ContinuousAt f x) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : x < genInv f u ↔ f x < u := by
  rw [lt_genInv_iff hI hf hu, uscEnvelope_univ_eq_self_of_continuousAt hx]

/-- At a continuity point `x` of `f`, `x ≤ genInv f u ↔ f x ≤ u`. -/
theorem le_genInv_iff_of_continuousAt [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} (hx : ContinuousAt f x) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : x ≤ genInv f u ↔ f x ≤ u := by
  rw [le_genInv_iff hI hf hu, lscEnvelope_univ_eq_self_of_continuousAt hx]

/-- At a continuity point `x` of `f`, `genInv f u = x ↔ u = f x`. -/
theorem genInv_eq_iff_of_continuousAt [Nonempty I] [I.OrdConnected] (hI : IsOpen I) {f : I → ℝ}
    (hf : StrictMono f) {x : I} (hx : ContinuousAt f x) {u : ℝ}
    (hu : u ∈ convexHull ℝ (Set.range f)) : genInv f u = x ↔ u = f x := by
  rw [genInv_eq_iff hI hf hu, mem_Icc, lscEnvelope_univ_eq_self_of_continuousAt hx,
    uscEnvelope_univ_eq_self_of_continuousAt hx, ← le_antisymm_iff, eq_comm]

end EnvelopeInequalities

section JumpBenchmark

/-- Nonemptiness of the open unit interval `Set.Ioo (-1 : ℝ) 1`. -/
scoped instance instNonemptyIooNegOneOne : Nonempty (Ioo (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩

/-- Jump-discontinuous strictly increasing generator `x ↦ if x < 0 then x else x + 1` on `(-1, 1)`.
-/
noncomputable def iooJumpGen (x : Ioo (-1 : ℝ) 1) : ℝ := by
  classical exact if (x : ℝ) < 0 then (x : ℝ) else (x : ℝ) + 1

/-- Definitional unfolding of `Real.iooJumpGen`. -/
theorem iooJumpGen_def (x : Ioo (-1 : ℝ) 1) [Decidable ((x : ℝ) < 0)] :
    iooJumpGen x = if (x : ℝ) < 0 then (x : ℝ) else (x : ℝ) + 1 := by
  unfold iooJumpGen; split_ifs <;> rfl

private lemma iooJumpGen_of_lt_zero {x : Ioo (-1 : ℝ) 1} (hx : (x : ℝ) < 0) :
    iooJumpGen x = x := by classical rw [iooJumpGen_def, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

private lemma iooJumpGen_of_nonneg {x : Ioo (-1 : ℝ) 1} (hx : 0 ≤ (x : ℝ)) :
    iooJumpGen x = (x : ℝ) + 1 := by
  classical rw [iooJumpGen_def, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx h).elim]

/-- `Real.iooJumpGen` is strictly increasing on `Set.Ioo (-1 : ℝ) 1`. -/
theorem strictMono_iooJumpGen : StrictMono iooJumpGen := fun a b hab ↦ by
  classical
  have hab' : (a : ℝ) < (b : ℝ) := hab
  rw [iooJumpGen_def, iooJumpGen_def]; split_ifs <;> linarith

/-- `lscEnvelope Set.univ iooJumpGen` evaluates to `0` at `0`. -/
theorem lscEnvelope_iooJumpGen_zero : lscEnvelope univ iooJumpGen ⟨0, by norm_num⟩ = 0 := by
  let x₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  change lscEnvelope univ iooJumpGen x₀ = 0
  rw [Monotone.lscEnvelope_univ_eq_sSup isOpen_Ioo strictMono_iooJumpGen.monotone x₀]
  refine le_antisymm (csSup_le ⟨iooJumpGen ⟨-1 / 2, by norm_num⟩, ⟨-1 / 2, by norm_num⟩,
    show (-1 / 2 : ℝ) < 0 by norm_num, rfl⟩ ?_) (le_of_forall_lt fun c hc ↦ ?_)
  · rintro _ ⟨w, hw : (w : ℝ) < 0, rfl⟩; rw [iooJumpGen_of_lt_zero hw]; exact hw.le
  · let t : ℝ := max (-1 / 2) (c / 2)
    have ht_neg : t < 0 := max_lt (by norm_num) (by linarith)
    let w : Ioo (-1 : ℝ) 1 := ⟨t, ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), by linarith⟩⟩
    have hbdd : BddAbove (iooJumpGen '' Iio x₀) :=
      ⟨iooJumpGen x₀, by rintro _ ⟨u, hu, rfl⟩; exact strictMono_iooJumpGen.monotone hu.le⟩
    have hw_le : t ≤ sSup (iooJumpGen '' Iio x₀) := by
      have hw_val : iooJumpGen w = t := iooJumpGen_of_lt_zero ht_neg
      rw [← hw_val]; exact le_csSup hbdd ⟨w, ht_neg, rfl⟩
    exact (lt_of_lt_of_le (by linarith : c < c / 2) (le_max_right _ _)).trans_le hw_le

/-- `uscEnvelope Set.univ iooJumpGen` evaluates to `1` at `0`. -/
theorem uscEnvelope_iooJumpGen_zero : uscEnvelope univ iooJumpGen ⟨0, by norm_num⟩ = 1 := by
  let x₀ : Ioo (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  change uscEnvelope univ iooJumpGen x₀ = 1
  have hge : 1 ≤ uscEnvelope univ iooJumpGen x₀ :=
    calc (1 : ℝ) = (x₀ : ℝ) + 1 := (zero_add 1).symm
      _ = iooJumpGen x₀ := (iooJumpGen_of_nonneg (x := x₀) le_rfl).symm
      _ ≤ uscEnvelope univ iooJumpGen x₀ := le_uscEnvelope_univ
          (Monotone.isLocallyBoundedOn_univ isOpen_Ioo strictMono_iooJumpGen.monotone) x₀
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hge
  let t : ℝ := min (1 / 2) (ε / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hε)
  let v : Ioo (-1 : ℝ) 1 := ⟨t, ⟨by linarith, (min_le_left _ _).trans_lt (by norm_num)⟩⟩
  have hle := Monotone.uscEnvelope_univ_le_of_lt strictMono_iooJumpGen.monotone
    (show x₀ < v from ht_pos)
  rw [iooJumpGen_of_nonneg ht_pos.le] at hle
  exact hle.trans (by linarith [min_le_right (1 / 2) (ε / 2)])

/-- `Real.iooJumpGen` is discontinuous at `0`. -/
theorem not_continuousAt_iooJumpGen_zero : ¬ ContinuousAt iooJumpGen ⟨0, by norm_num⟩ := by
  rw [continuousAt_iff_lscEnvelope_eq_uscEnvelope
      (Monotone.isLocallyBoundedOn_univ isOpen_Ioo strictMono_iooJumpGen.monotone),
    lscEnvelope_iooJumpGen_zero, uscEnvelope_iooJumpGen_zero]
  norm_num

/-- Across the jump gap `[0, 1]`, `genInv iooJumpGen` evaluates constantly to `0`. -/
theorem genInv_iooJumpGen_of_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    genInv iooJumpGen u = ⟨0, by norm_num⟩ :=
  genInv_eq_of_mem_Icc_envelopes isOpen_Ioo strictMono_iooJumpGen
    (by rwa [lscEnvelope_iooJumpGen_zero, uscEnvelope_iooJumpGen_zero])

/-- Right-inverse failure off `Set.range iooJumpGen` inside the gap:
`iooJumpGen (genInv iooJumpGen (1 / 2)) ≠ 1 / 2`. -/
theorem iooJumpGen_genInv_half_ne_half : iooJumpGen (genInv iooJumpGen (1 / 2)) ≠ 1 / 2 := by
  rw [genInv_iooJumpGen_of_mem_Icc ⟨by norm_num, by norm_num⟩, iooJumpGen_of_nonneg le_rfl]
  norm_num

end JumpBenchmark

end Real

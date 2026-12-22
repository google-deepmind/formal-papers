module

public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Locally Bi-Lipschitz and Lipschitz Quotient Mappings

This module develops the metric theory of locally bi-Lipschitz mappings and (local and global)
Lipschitz quotient ($L$-LQ) mappings between metric spaces, bridging
`PaperLib.Topology.MetricSpace.BiLipschitz`, `TauCeti.Topology.MetricSpace.Length`, and
`PaperLib.Geometry.Metric.HopfRinow`.

A mapping $f : X \to Y$ is *$L$-Lipschitz quotient* ($L \ge 1$) if for every $x \in X$ and every
$r > 0$,
$$
  B\bigl(f(x), L^{-1} r\bigr) \subseteq f\bigl(B(x, r)\bigr) \subseteq B\bigl(f(x), L r\bigr),
$$
and *locally $L$-Lipschitz quotient* if these two-sided ball inclusions hold at each $x \in X$ for
all sufficiently small radii $r \in (0, r_0)$. A mapping is *locally $L$-bi-Lipschitz* if every
point $x \in X$ admits a ball $B(x, r)$ mapped $(L, L)$-bi-Lipschitzly onto an open subset of $Y$.
In proper length spaces, locally $L$-bi-Lipschitz maps are locally $L$-LQ; conversely, every
locally $L$-LQ map from a complete locally compact length space into a length space upgrades to a
global $L$-LQ map, and every injective global $L$-LQ map is globally $(L, L)$-bi-Lipschitz.

## Main declarations

- `TauCeti.IsLengthSpace.exists_curve_subset_ball`: joining points in an open ball of a length
  space by a curve staying inside the ball.
- `BiLipschitzWith.inv_mul_dist_le`, `BiLipschitzWith.dist_le_mul`, `biLipschitzWith_self_iff_dist`,
  `biLipschitzOnWith_self_iff_dist`: real-constant two-sided distance bridges for symmetric
  `BiLipschitzWith L L` and `BiLipschitzOnWith L L`.
- `IsLocallyBiLipschitzWith`: locally $L$-bi-Lipschitz predicate (`1 ≤ L`) with `_def`, `_iff`,
  projection, monotonicity, local homeomorphism (`IsLocallyBiLipschitzWith.isLocalHomeomorph`),
  continuity, openness, local injectivity, and global-to-local bridge
  (`BiLipschitzWith.isLocallyBiLipschitzWith`).
- `BiLipschitzOnWith.image_ball_subset_ball`,
  `BiLipschitzOnWith.ball_subset_image_ball_of_isLengthSpace`,
  `IsLocallyBiLipschitzWith.isLocallyLipschitzQuotientWith_of_isLengthSpace`: local two-sided ball
  inclusions in proper/length spaces.
- `IsLipschitzQuotientWith`: global $L$-Lipschitz quotient predicate (`1 ≤ L`) with `_def`, `_iff`,
  projection, monotonicity, Lipschitzness, continuity, openness, surjectivity, and the converse
  characterization `IsLipschitzQuotientWith.biLipschitzWith_of_injective`.
- `IsLocallyLipschitzQuotientWith`: local $L$-Lipschitz quotient predicate (`1 ≤ L`) with `_def`,
  `_iff`, projection, monotonicity, local Lipschitz bound, continuity, variation-based distortion
  bound (`IsLocallyLipschitzQuotientWith.dist_comp_le_eVariationOn`), and the local-to-global
  theorems `IsLocallyLipschitzQuotientWith.isLipschitzQuotientWith_of_properSpace`,
  `IsLocallyLipschitzQuotientWith.isLipschitzQuotientWith`, and
  `IsLocallyBiLipschitzWith.isLipschitzQuotientWith`.
- Positive and negative witnesses on `ℝ`: `isLocallyBiLipschitzWith_id`,
  `isLocallyLipschitzQuotientWith_id`, `isLipschitzQuotientWith_id`,
  `isLocallyBiLipschitzWith_mul_two_real`, `isLocallyLipschitzQuotientWith_mul_two_real`,
  `isLipschitzQuotientWith_mul_two_real`, `not_isLocallyBiLipschitzWith_const_real`,
  `not_isLocallyLipschitzQuotientWith_const_real`, `not_isLipschitzQuotientWith_const_real`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Length-Space Ball Connectivity Helpers -/

namespace TauCeti

section LengthBall

variable {X : Type*} [PseudoMetricSpace X] [IsLengthSpace X]

/-- In a length space, any point `y` in an open ball `Metric.ball x r` can be joined to `x` by a
continuous curve `γ` on `[0, 1]` of total variation strictly less than `r`, whose image on `[0, 1]`
lies inside `Metric.ball x r`. -/
theorem IsLengthSpace.exists_curve_subset_ball {x y : X} {r : ℝ} (hy : y ∈ Metric.ball x r) :
    ∃ γ : ℝ → X, IsCurveJoining γ x y ∧
      eVariationOn γ (Icc 0 1) < ENNReal.ofReal r ∧ γ '' Icc 0 1 ⊆ Metric.ball x r := by
  have hdist : dist x y < r := by rwa [Metric.mem_ball, dist_comm] at hy
  have hr_pos : 0 < r := dist_nonneg.trans_lt hdist
  obtain ⟨γ, hγ, hlen⟩ := IsLengthSpace.exists_eVariationOn_lt_ofReal hdist
  refine ⟨γ, hγ, hlen, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [Metric.mem_ball, dist_comm, ← hγ.source]
  have hed : edist (γ 0) (γ t) < ENNReal.ofReal r :=
    (eVariationOn.edist_le γ (left_mem_Icc.mpr zero_le_one) ht).trans_lt hlen
  rw [edist_dist] at hed
  exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hed

end LengthBall

end TauCeti

/-! ### Real-Constant Bridges for Symmetric Bi-Lipschitz Maps -/

section BiLipschitzBridges

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {L : ℝ≥0} {f : X → Y} {s : Set X}

/-- Lower real-distance distortion bound `(L : ℝ)⁻¹ * dist x y ≤ dist (f x) (f y)` for a globally
`(L, L)`-bi-Lipschitz map with `0 < L`. -/
theorem BiLipschitzWith.inv_mul_dist_le (hf : BiLipschitzWith L L f) (hL : 0 < L) (x y : X) :
    (L : ℝ)⁻¹ * dist x y ≤ dist (f x) (f y) := by
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have h := (biLipschitzWith_iff_dist.mp hf x y).1
  exact (inv_mul_le_iff₀ hL').mpr h

/-- Upper real-distance distortion bound `dist (f x) (f y) ≤ (L : ℝ) * dist x y` for a globally
`(L, L)`-bi-Lipschitz map. -/
theorem BiLipschitzWith.dist_le_mul (hf : BiLipschitzWith L L f) (x y : X) :
    dist (f x) (f y) ≤ (L : ℝ) * dist x y :=
  (biLipschitzWith_iff_dist.mp hf x y).2

/-- Symmetric two-sided real-distance characterization of `BiLipschitzWith L L f` for `0 < L`. -/
theorem biLipschitzWith_self_iff_dist (hL : 0 < L) :
    BiLipschitzWith L L f ↔
      ∀ x y : X, (L : ℝ)⁻¹ * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (L : ℝ) * dist x y := by
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  rw [biLipschitzWith_iff_dist]
  constructor
  · intro h x y
    exact ⟨(inv_mul_le_iff₀ hL').mpr (h x y).1, (h x y).2⟩
  · intro h x y
    exact ⟨(inv_mul_le_iff₀ hL').mp (h x y).1, (h x y).2⟩

/-- Symmetric two-sided real-distance characterization of `BiLipschitzOnWith L L f s` for
`0 < L`. -/
theorem biLipschitzOnWith_self_iff_dist (hL : 0 < L) :
    BiLipschitzOnWith L L f s ↔
      ∀ x ∈ s, ∀ y ∈ s, (L : ℝ)⁻¹ * dist x y ≤ dist (f x) (f y) ∧
        dist (f x) (f y) ≤ (L : ℝ) * dist x y := by
  have hL' : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  rw [biLipschitzOnWith_iff_dist]
  constructor
  · intro h x hx y hy
    exact ⟨(inv_mul_le_iff₀ hL').mpr (h x hx y hy).1, (h x hx y hy).2⟩
  · intro h x hx y hy
    exact ⟨(inv_mul_le_iff₀ hL').mp (h x hx y hy).1, (h x hx y hy).2⟩

end BiLipschitzBridges

/-! ### Definitions and Basic API -/

section Defs

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- A mapping `f : X → Y` between pseudometric spaces is *locally `L`-bi-Lipschitz* (`L : ℝ≥0`) if
`1 ≤ L` and every point `x : X` admits an open ball `Metric.ball x r` (`0 < r`) whose image under
`f` is open in `Y` and on which `f` is `(L, L)`-bi-Lipschitz. -/
@[expose] def IsLocallyBiLipschitzWith (L : ℝ≥0) (f : X → Y) : Prop :=
  1 ≤ L ∧ ∀ x : X, ∃ r : ℝ, 0 < r ∧ IsOpen (f '' Metric.ball x r) ∧
    BiLipschitzOnWith L L f (Metric.ball x r)

/-- A mapping `f : X → Y` between pseudometric spaces is an *`L`-Lipschitz quotient* ($L$-LQ)
mapping (`L : ℝ≥0`) if `1 ≤ L` and for every `x : X` and every radius `r > 0`,
`Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r)`. -/
@[expose] def IsLipschitzQuotientWith (L : ℝ≥0) (f : X → Y) : Prop :=
  1 ≤ L ∧ ∀ (x : X) (r : ℝ), 0 < r →
    Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
      f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r)

/-- A mapping `f : X → Y` between pseudometric spaces is *locally `L`-Lipschitz quotient* (locally
$L$-LQ, `L : ℝ≥0`) if `1 ≤ L` and every point `x : X` admits a threshold radius `r₀ > 0` such that
the two-sided $L$-LQ ball inclusions hold at `x` for all `0 < r < r₀`. -/
@[expose] def IsLocallyLipschitzQuotientWith (L : ℝ≥0) (f : X → Y) : Prop :=
  1 ≤ L ∧ ∀ x : X, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
    Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
      f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r)

section BasicAPI

variable {L L' : ℝ≥0} {f : X → Y}

/-- Definitional unfolding of `IsLocallyBiLipschitzWith`. -/
theorem isLocallyBiLipschitzWith_def :
    IsLocallyBiLipschitzWith L f =
      (1 ≤ L ∧ ∀ x : X, ∃ r : ℝ, 0 < r ∧ IsOpen (f '' Metric.ball x r) ∧
        BiLipschitzOnWith L L f (Metric.ball x r)) :=
  rfl

/-- Unfolding equivalence for `IsLocallyBiLipschitzWith`. -/
theorem isLocallyBiLipschitzWith_iff :
    IsLocallyBiLipschitzWith L f ↔
      1 ≤ L ∧ ∀ x : X, ∃ r : ℝ, 0 < r ∧ IsOpen (f '' Metric.ball x r) ∧
        BiLipschitzOnWith L L f (Metric.ball x r) :=
  Iff.rfl

/-- Definitional unfolding of `IsLipschitzQuotientWith`. -/
theorem isLipschitzQuotientWith_def :
    IsLipschitzQuotientWith L f =
      (1 ≤ L ∧ ∀ (x : X) (r : ℝ), 0 < r →
        Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
          f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r)) :=
  rfl

/-- Unfolding equivalence for `IsLipschitzQuotientWith`. -/
theorem isLipschitzQuotientWith_iff :
    IsLipschitzQuotientWith L f ↔
      1 ≤ L ∧ ∀ (x : X) (r : ℝ), 0 < r →
        Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
          f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r) :=
  Iff.rfl

/-- Definitional unfolding of `IsLocallyLipschitzQuotientWith`. -/
theorem isLocallyLipschitzQuotientWith_def :
    IsLocallyLipschitzQuotientWith L f =
      (1 ≤ L ∧ ∀ x : X, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
          f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r)) :=
  rfl

/-- Unfolding equivalence for `IsLocallyLipschitzQuotientWith`. -/
theorem isLocallyLipschitzQuotientWith_iff :
    IsLocallyLipschitzQuotientWith L f ↔
      1 ≤ L ∧ ∀ x : X, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
        Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
          f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r) :=
  Iff.rfl

/-- Extracts `1 ≤ L` from `IsLocallyBiLipschitzWith L f`. -/
theorem IsLocallyBiLipschitzWith.one_le (hf : IsLocallyBiLipschitzWith L f) : 1 ≤ L :=
  hf.1

/-- Positivity of the constant `L` in `IsLocallyBiLipschitzWith L f`. -/
theorem IsLocallyBiLipschitzWith.pos (hf : IsLocallyBiLipschitzWith L f) : 0 < L :=
  zero_lt_one.trans_le hf.1

/-- Extracts an open bi-Lipschitz ball around `x` from `IsLocallyBiLipschitzWith L f`. -/
theorem IsLocallyBiLipschitzWith.exists_ball (hf : IsLocallyBiLipschitzWith L f) (x : X) :
    ∃ r : ℝ, 0 < r ∧ IsOpen (f '' Metric.ball x r) ∧ BiLipschitzOnWith L L f (Metric.ball x r) :=
  hf.2 x

/-- Constant monotonicity of `IsLocallyBiLipschitzWith`. -/
theorem IsLocallyBiLipschitzWith.mono (hf : IsLocallyBiLipschitzWith L f) (hL : L ≤ L') :
    IsLocallyBiLipschitzWith L' f := by
  refine ⟨hf.1.trans hL, fun x ↦ ?_⟩
  obtain ⟨r, hr, hopen, hbi⟩ := hf.2 x
  exact ⟨r, hr, hopen, hbi.mono_consts hL hL⟩

/-- Extracts `1 ≤ L` from `IsLipschitzQuotientWith L f`. -/
theorem IsLipschitzQuotientWith.one_le (hf : IsLipschitzQuotientWith L f) : 1 ≤ L :=
  hf.1

/-- Positivity of the constant `L` in `IsLipschitzQuotientWith L f`. -/
theorem IsLipschitzQuotientWith.pos (hf : IsLipschitzQuotientWith L f) : 0 < L :=
  zero_lt_one.trans_le hf.1

/-- Lower ball inclusion `Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r` for an
`L`-Lipschitz quotient map. -/
theorem IsLipschitzQuotientWith.ball_subset_image_ball (hf : IsLipschitzQuotientWith L f)
    (x : X) {r : ℝ} (hr : 0 < r) :
    Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r :=
  (hf.2 x r hr).1

/-- Upper ball inclusion `f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r)` for an
`L`-Lipschitz quotient map. -/
theorem IsLipschitzQuotientWith.image_ball_subset_ball (hf : IsLipschitzQuotientWith L f)
    (x : X) {r : ℝ} (hr : 0 < r) :
    f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r) :=
  (hf.2 x r hr).2

/-- Constant monotonicity of `IsLipschitzQuotientWith`. -/
theorem IsLipschitzQuotientWith.mono (hf : IsLipschitzQuotientWith L f) (hL : L ≤ L') :
    IsLipschitzQuotientWith L' f := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  have hL_le : (L : ℝ) ≤ L' := NNReal.coe_le_coe.mpr hL
  refine ⟨hf.1.trans hL, fun x r hr ↦ ⟨?_, ?_⟩⟩
  · refine (Metric.ball_subset_ball ?_).trans (hf.ball_subset_image_ball x hr)
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hL_pos hL_le) hr.le
  · refine (hf.image_ball_subset_ball x hr).trans (Metric.ball_subset_ball ?_)
    exact mul_le_mul_of_nonneg_right hL_le hr.le

/-- Every global `L`-Lipschitz quotient map is locally `L`-Lipschitz quotient. -/
theorem IsLipschitzQuotientWith.isLocallyLipschitzQuotientWith (hf : IsLipschitzQuotientWith L f) :
    IsLocallyLipschitzQuotientWith L f :=
  ⟨hf.1, fun x ↦ ⟨1, zero_lt_one, fun r hr _ ↦ hf.2 x r hr⟩⟩

/-- Extracts `1 ≤ L` from `IsLocallyLipschitzQuotientWith L f`. -/
theorem IsLocallyLipschitzQuotientWith.one_le (hf : IsLocallyLipschitzQuotientWith L f) : 1 ≤ L :=
  hf.1

/-- Positivity of the constant `L` in `IsLocallyLipschitzQuotientWith L f`. -/
theorem IsLocallyLipschitzQuotientWith.pos (hf : IsLocallyLipschitzQuotientWith L f) : 0 < L :=
  zero_lt_one.trans_le hf.1

/-- Extracts a local $L$-LQ radius around `x` from `IsLocallyLipschitzQuotientWith L f`. -/
theorem IsLocallyLipschitzQuotientWith.exists_radius (hf : IsLocallyLipschitzQuotientWith L f)
    (x : X) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ →
      Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
        f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r) :=
  hf.2 x

/-- Constant monotonicity of `IsLocallyLipschitzQuotientWith`. -/
theorem IsLocallyLipschitzQuotientWith.mono (hf : IsLocallyLipschitzQuotientWith L f)
    (hL : L ≤ L') : IsLocallyLipschitzQuotientWith L' f := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  have hL_le : (L : ℝ) ≤ L' := NNReal.coe_le_coe.mpr hL
  refine ⟨hf.1.trans hL, fun x ↦ ?_⟩
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hf.2 x
  refine ⟨r₀, hr₀_pos, fun r hr hrr₀ ↦ ⟨?_, ?_⟩⟩
  · refine (Metric.ball_subset_ball ?_).trans (hr₀ r hr hrr₀).1
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hL_pos hL_le) hr.le
  · refine (hr₀ r hr hrr₀).2.trans (Metric.ball_subset_ball ?_)
    exact mul_le_mul_of_nonneg_right hL_le hr.le

end BasicAPI

end Defs

/-! ### Locally Bi-Lipschitz Mappings and Local Ball Inclusions -/

section LocallyBiLipschitz

/-- A globally `(L, L)`-bi-Lipschitz open map with `1 ≤ L` is locally `L`-bi-Lipschitz. -/
theorem BiLipschitzWith.isLocallyBiLipschitzWith {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : BiLipschitzWith L L f)
    (hopen : IsOpenMap f) (hL : 1 ≤ L) : IsLocallyBiLipschitzWith L f :=
  ⟨hL, fun _ ↦ ⟨1, zero_lt_one, hopen _ Metric.isOpen_ball, hf.biLipschitzOnWith⟩⟩

private noncomputable def openPartialHomeomorphOfBiLipschitzOnBall {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} {x : X} {r : ℝ}
    (hopen : IsOpen (f '' Metric.ball x r)) (hbi : BiLipschitzOnWith L L f (Metric.ball x r)) :
    OpenPartialHomeomorph X Y := by
  have : Nonempty X := ⟨x⟩
  let e : PartialEquiv X Y := hbi.injOn.toPartialEquiv f (Metric.ball x r)
  have he_symm_cont : ContinuousOn e.symm e.target := by
    refine (LipschitzOnWith.of_dist_le_mul (K := L) fun y₁ hy₁ y₂ hy₂ ↦ ?_).continuousOn
    have hdist := hbi.antilipschitzOnWith.le_mul_dist (e.map_target hy₁) (e.map_target hy₂)
    simpa only [show f (e.symm y₁) = y₁ from e.right_inv hy₁,
      show f (e.symm y₂) = y₂ from e.right_inv hy₂] using hdist
  exact {
    toPartialEquiv := e
    open_source := Metric.isOpen_ball
    open_target := hopen
    continuousOn_toFun := hbi.continuousOn
    continuousOn_invFun := he_symm_cont
  }

/-- Every locally `L`-bi-Lipschitz mapping from a metric space into a pseudometric space is a local
homeomorphism. -/
theorem IsLocallyBiLipschitzWith.isLocalHomeomorph {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyBiLipschitzWith L f) :
    IsLocalHomeomorph f := by
  refine IsLocalHomeomorph.mk f fun x ↦ ?_
  obtain ⟨r, hr_pos, hopen_img, hbi⟩ := hf.exists_ball x
  exact ⟨openPartialHomeomorphOfBiLipschitzOnBall hopen_img hbi,
    Metric.mem_ball_self hr_pos, fun _ _ ↦ rfl⟩

/-- Every locally `L`-bi-Lipschitz mapping from a metric space into a pseudometric space is
continuous. -/
protected theorem IsLocallyBiLipschitzWith.continuous {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyBiLipschitzWith L f) :
    Continuous f :=
  hf.isLocalHomeomorph.continuous

/-- Every locally `L`-bi-Lipschitz mapping from a metric space into a pseudometric space is an open
map. -/
protected theorem IsLocallyBiLipschitzWith.isOpenMap {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyBiLipschitzWith L f) :
    IsOpenMap f :=
  hf.isLocalHomeomorph.isOpenMap

/-- Every locally `L`-bi-Lipschitz mapping from a metric space into a pseudometric space is locally
injective. -/
theorem IsLocallyBiLipschitzWith.isLocallyInjective {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyBiLipschitzWith L f) :
    IsLocallyInjective f :=
  hf.isLocalHomeomorph.isLocallyInjective

/-- Upper local ball inclusion: if `f` is `(L, L)`-bi-Lipschitz on `Metric.ball x r` and
`0 < ρ ≤ r`, then `f '' Metric.ball x ρ ⊆ Metric.ball (f x) ((L : ℝ) * ρ)`. -/
theorem BiLipschitzOnWith.image_ball_subset_ball {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} {x : X} {r ρ : ℝ}
    (hbi : BiLipschitzOnWith L L f (Metric.ball x r)) (hL : 0 < L) (hρ : 0 < ρ) (hρr : ρ ≤ r) :
    f '' Metric.ball x ρ ⊆ Metric.ball (f x) ((L : ℝ) * ρ) := by
  rintro _ ⟨z, hz, rfl⟩
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hL
  have hx_mem : x ∈ Metric.ball x r := Metric.mem_ball_self (hρ.trans_le hρr)
  have hz_mem : z ∈ Metric.ball x r := Metric.ball_subset_ball hρr hz
  have hdist : dist (f z) (f x) ≤ (L : ℝ) * dist z x :=
    (biLipschitzOnWith_iff_dist.mp hbi z hz_mem x hx_mem).2
  rw [Metric.mem_ball] at hz ⊢
  exact hdist.trans_lt (mul_lt_mul_of_pos_left hz hL_pos)

/-- Lower local ball inclusion in length spaces: if `X` is a proper metric space, `Y` is a metric
length space, `1 ≤ L`, `0 < ρ < r`, `f '' Metric.ball x r` is open, and `f` is `(L, L)`-bi-Lipschitz
on `Metric.ball x r`, then `Metric.ball (f x) ((L : ℝ)⁻¹ * ρ) ⊆ f '' Metric.ball x ρ`. -/
theorem BiLipschitzOnWith.ball_subset_image_ball_of_isLengthSpace {X Y : Type*} [MetricSpace X]
    [ProperSpace X] [MetricSpace Y] [TauCeti.IsLengthSpace Y] {L : ℝ≥0} {f : X → Y} {x : X}
    {r ρ : ℝ} (hL : 1 ≤ L) (hρ : 0 < ρ) (hρr : ρ < r) (hopen : IsOpen (f '' Metric.ball x r))
    (hbi : BiLipschitzOnWith L L f (Metric.ball x r)) :
    Metric.ball (f x) ((L : ℝ)⁻¹ * ρ) ⊆ f '' Metric.ball x ρ := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr (zero_lt_one.trans_le hL)
  have hL_inv_pos : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr hL_pos
  have hr_pos : 0 < r := hρ.trans hρr
  let U : Set Y := f '' Metric.ball x ρ
  let B : Set Y := Metric.ball (f x) ((L : ℝ)⁻¹ * ρ)
  have hU_open : IsOpen U :=
    (openPartialHomeomorphOfBiLipschitzOnBall hopen hbi).isOpen_image_of_subset_source
      Metric.isOpen_ball (Metric.ball_subset_ball hρr.le)
  have hcl_sub : closure U ∩ B ⊆ U := by
    rintro y ⟨hy_cl, hy_B⟩
    have hK_sub : Metric.closedBall x ρ ⊆ Metric.ball x r :=
      Metric.closedBall_subset_ball hρr
    have hK_comp : IsCompact (f '' Metric.closedBall x ρ) :=
      (isCompact_closedBall x ρ).image_of_continuousOn (hbi.continuousOn.mono hK_sub)
    have hU_sub : U ⊆ f '' Metric.closedBall x ρ := image_mono Metric.ball_subset_closedBall
    have hy_img : y ∈ f '' Metric.closedBall x ρ :=
      closure_minimal hU_sub hK_comp.isClosed hy_cl
    obtain ⟨z, hz_cb, rfl⟩ := hy_img
    refine ⟨z, ?_, rfl⟩
    have hz_r : z ∈ Metric.ball x r := hK_sub hz_cb
    have hx_r : x ∈ Metric.ball x r := Metric.mem_ball_self hr_pos
    have hdist_le : dist z x ≤ (L : ℝ) * dist (f z) (f x) :=
      hbi.antilipschitzOnWith.le_mul_dist hz_r hx_r
    rw [Metric.mem_ball] at hy_B ⊢
    calc
      dist z x ≤ (L : ℝ) * dist (f z) (f x) := hdist_le
      _ < (L : ℝ) * ((L : ℝ)⁻¹ * ρ) := mul_lt_mul_of_pos_left hy_B hL_pos
      _ = ρ := by rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
  have hU_inter_open : IsOpen (U ∩ B) := hU_open.inter Metric.isOpen_ball
  have hUc_inter_open : IsOpen (Uᶜ ∩ B) := by
    have hEq : Uᶜ ∩ B = (closure U)ᶜ ∩ B := by
      ext y
      constructor
      · rintro ⟨hy_notU, hy_B⟩
        exact ⟨fun hy_cl ↦ hy_notU (hcl_sub ⟨hy_cl, hy_B⟩), hy_B⟩
      · rintro ⟨hy_notcl, hy_B⟩
        exact ⟨fun hy_U ↦ hy_notcl (subset_closure hy_U), hy_B⟩
    rw [hEq]
    exact isClosed_closure.isOpen_compl.inter Metric.isOpen_ball
  have hB_cov : B ⊆ U ∩ B ∪ Uᶜ ∩ B := fun y hy ↦ by
    by_cases hyU : y ∈ U
    · exact Or.inl ⟨hyU, hy⟩
    · exact Or.inr ⟨hyU, hy⟩
  have hB_disj : Disjoint (U ∩ B) (Uᶜ ∩ B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1 h1.1
  have hfx_mem : f x ∈ U ∩ B :=
    ⟨⟨x, Metric.mem_ball_self hρ, rfl⟩, Metric.mem_ball_self (mul_pos hL_inv_pos hρ)⟩
  rcases (TauCeti.IsLengthSpace.isPreconnected_ball (f x) ((L : ℝ)⁻¹ * ρ)).subset_or_subset
      hU_inter_open hUc_inter_open hB_disj hB_cov with hsub | hsub
  · exact hsub.trans inter_subset_left
  · exact False.elim (hB_disj.le_bot ⟨hfx_mem, hsub hfx_mem.2⟩)

/-- Every locally `L`-bi-Lipschitz mapping from a proper metric space into a metric length space is
locally `L`-Lipschitz quotient. -/
theorem IsLocallyBiLipschitzWith.isLocallyLipschitzQuotientWith_of_isLengthSpace {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [TauCeti.IsLengthSpace Y] {L : ℝ≥0}
    {f : X → Y} (hf : IsLocallyBiLipschitzWith L f) :
    IsLocallyLipschitzQuotientWith L f := by
  refine ⟨hf.one_le, fun x ↦ ?_⟩
  obtain ⟨r, hr_pos, hopen, hbi⟩ := hf.exists_ball x
  exact ⟨r, hr_pos, fun ρ hρ hρr ↦
    ⟨hbi.ball_subset_image_ball_of_isLengthSpace hf.one_le hρ hρr hopen,
      hbi.image_ball_subset_ball hf.pos hρ hρr.le⟩⟩

end LocallyBiLipschitz

/-! ### Global Lipschitz Quotient API and Injective Converse -/

section GlobalLQ

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable {L : ℝ≥0} {f : X → Y}

/-- Global distance upper bound `dist (f x) (f y) ≤ (L : ℝ) * dist x y` for an `L`-Lipschitz
quotient map. -/
theorem IsLipschitzQuotientWith.dist_le (hf : IsLipschitzQuotientWith L f) (x y : X) :
    dist (f x) (f y) ≤ (L : ℝ) * dist x y := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (L : ℝ)
  have hε_pos : 0 < ε := div_pos hδ hL_pos
  have hr_pos : 0 < dist x y + ε := add_pos_of_nonneg_of_pos dist_nonneg hε_pos
  have hy_mem : y ∈ Metric.ball x (dist x y + ε) := by
    rw [Metric.mem_ball, dist_comm]
    exact lt_add_of_pos_right (dist x y) hε_pos
  have hfy : f y ∈ Metric.ball (f x) ((L : ℝ) * (dist x y + ε)) :=
    hf.image_ball_subset_ball x hr_pos ⟨y, hy_mem, rfl⟩
  rw [Metric.mem_ball, dist_comm] at hfy
  have hLε : (L : ℝ) * ε = δ := mul_div_cancel₀ δ hL_pos.ne'
  linarith

/-- Every `L`-Lipschitz quotient map is `L`-Lipschitz. -/
theorem IsLipschitzQuotientWith.lipschitzWith (hf : IsLipschitzQuotientWith L f) :
    LipschitzWith L f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ hf.dist_le x y

/-- Every `L`-Lipschitz quotient map is continuous. -/
protected theorem IsLipschitzQuotientWith.continuous (hf : IsLipschitzQuotientWith L f) :
    Continuous f :=
  hf.lipschitzWith.continuous

/-- Every `L`-Lipschitz quotient map is an open map. -/
protected theorem IsLipschitzQuotientWith.isOpenMap (hf : IsLipschitzQuotientWith L f) :
    IsOpenMap f := by
  have hL_inv_pos : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hf.pos)
  refine isOpenMap_iff_nhds_le.mpr fun x ↦ ?_
  intro s hs
  rw [Filter.mem_map] at hs
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  refine Metric.mem_nhds_iff.mpr ⟨(L : ℝ)⁻¹ * r, mul_pos hL_inv_pos hr_pos, ?_⟩
  exact (hf.ball_subset_image_ball x hr_pos).trans (image_subset_iff.mpr hr_sub)

/-- Every `L`-Lipschitz quotient map from a nonempty pseudometric space is surjective. -/
protected theorem IsLipschitzQuotientWith.surjective [Nonempty X]
    (hf : IsLipschitzQuotientWith L f) : Function.Surjective f := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  intro y
  let r : ℝ := (L : ℝ) * (dist y (f x₀) + 1)
  have hr_pos : 0 < r := mul_pos hL_pos (add_pos_of_nonneg_of_pos dist_nonneg zero_lt_one)
  have hy_mem : y ∈ Metric.ball (f x₀) ((L : ℝ)⁻¹ * r) := by
    rw [Metric.mem_ball]
    dsimp [r]
    rw [← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
    linarith
  obtain ⟨x, -, hfx⟩ := hf.ball_subset_image_ball x₀ hr_pos hy_mem
  exact ⟨x, hfx⟩

/-- Every injective `L`-Lipschitz quotient map between pseudometric spaces is globally
`(L, L)`-bi-Lipschitz. -/
theorem IsLipschitzQuotientWith.biLipschitzWith_of_injective (hf : IsLipschitzQuotientWith L f)
    (hinj : Function.Injective f) : BiLipschitzWith L L f := by
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  refine ⟨AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_, hf.lipschitzWith⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let r : ℝ := (L : ℝ) * dist (f x) (f y) + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos (mul_nonneg hL_pos.le dist_nonneg) hε
  have hfy : f y ∈ Metric.ball (f x) ((L : ℝ)⁻¹ * r) := by
    rw [Metric.mem_ball, dist_comm]
    dsimp [r]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hL_pos.ne', one_mul]
    exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr hL_pos) hε)
  obtain ⟨z, hz_ball, hfz⟩ := hf.ball_subset_image_ball x hr_pos hfy
  have hzy : z = y := hinj hfz
  rw [hzy, Metric.mem_ball, dist_comm] at hz_ball
  exact hz_ball

end GlobalLQ

/-! ### Local-to-Global Theorem for Lipschitz Quotient Mappings -/

section LocalToGlobalLQ

private lemma eVariationOn_Icc_mono {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X}
    {a s t : ℝ} (hst : s ≤ t) :
    eVariationOn γ (Icc a s) ≤ eVariationOn γ (Icc a t) :=
  eVariationOn.mono γ (Icc_subset_Icc_right hst)

private lemma eVariationOn_Icc_add_Icc {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X}
    {a s t : ℝ} (has : a ≤ s) (hst : s ≤ t) :
    eVariationOn γ (Icc a s) + eVariationOn γ (Icc s t) = eVariationOn γ (Icc a t) := by
  simpa only [univ_inter] using
    eVariationOn.Icc_add_Icc γ (s := univ) has hst (mem_univ s)

private lemma eVariationOn_sub_dist_le {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X}
    {a b s t : ℝ} (hBV : eVariationOn γ (Icc a b) < ⊤)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    dist (γ s) (γ t) ≤
      (eVariationOn γ (Icc a t)).toReal - (eVariationOn γ (Icc a s)).toReal := by
  have hat_ne : eVariationOn γ (Icc a t) ≠ ⊤ :=
    ((eVariationOn_Icc_mono htb).trans_lt hBV).ne
  have has_ne : eVariationOn γ (Icc a s) ≠ ⊤ :=
    ((eVariationOn_Icc_mono (hst.trans htb)).trans_lt hBV).ne
  have hst_ne : eVariationOn γ (Icc s t) ≠ ⊤ :=
    ((eVariationOn.mono γ (Icc_subset_Icc has htb)).trans_lt hBV).ne
  have hadd :
      (eVariationOn γ (Icc a s)).toReal + (eVariationOn γ (Icc s t)).toReal =
        (eVariationOn γ (Icc a t)).toReal := by
    rw [← ENNReal.toReal_add has_ne hst_ne, eVariationOn_Icc_add_Icc has hst]
  have hd : dist (γ s) (γ t) ≤ (eVariationOn γ (Icc s t)).toReal := by
    rw [dist_edist]
    exact ENNReal.toReal_mono hst_ne
      (eVariationOn.edist_le γ (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst))
  linarith

/-- If `f : X → Y` is locally `L`-Lipschitz quotient and `r₀` is a local $L$-LQ radius at `x`, then
`dist (f x) (f z) ≤ (L : ℝ) * dist x z` for every `z : X` with `dist x z < r₀`. -/
theorem IsLocallyLipschitzQuotientWith.dist_le_of_lt {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyLipschitzQuotientWith L f)
    {x : X} {r₀ : ℝ}
    (hr₀ : ∀ r : ℝ, 0 < r → r < r₀ →
      Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
        f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r))
    {z : X} (hz : dist x z < r₀) :
    dist (f x) (f z) ≤ (L : ℝ) * dist x z := by
  have hL : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
  let ε : ℝ := min (δ / (L : ℝ)) ((r₀ - dist x z) / 2)
  have hε_pos : 0 < ε := lt_min (div_pos hδ hL) (half_pos (sub_pos.mpr hz))
  let r : ℝ := dist x z + ε
  have hr_pos : 0 < r := add_pos_of_nonneg_of_pos dist_nonneg hε_pos
  have hr_lt : r < r₀ := by
    have : ε ≤ (r₀ - dist x z) / 2 := min_le_right _ _
    dsimp [r]
    linarith
  have hz_mem : z ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_comm]
    exact lt_add_of_pos_right (dist x z) hε_pos
  have hfz_mem : f z ∈ Metric.ball (f x) ((L : ℝ) * r) :=
    (hr₀ r hr_pos hr_lt).2 ⟨z, hz_mem, rfl⟩
  rw [Metric.mem_ball, dist_comm] at hfz_mem
  have hLε : (L : ℝ) * ε ≤ δ := by
    calc
      (L : ℝ) * ε ≤ (L : ℝ) * (δ / (L : ℝ)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hL.le
      _ = δ := mul_div_cancel₀ δ hL.ne'
  dsimp [r] at hfz_mem
  linarith

/-- Every locally `L`-Lipschitz quotient map between pseudometric spaces is continuous. -/
protected theorem IsLocallyLipschitzQuotientWith.continuous {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyLipschitzQuotientWith L f) :
    Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hf.exists_radius x
  have hL : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  refine ⟨min r₀ (ε / (L : ℝ)), lt_min hr₀_pos (div_pos hε hL), fun z hz ↦ ?_⟩
  rw [dist_comm] at hz ⊢
  have hz_r₀ : dist x z < r₀ := hz.trans_le (min_le_left _ _)
  have hz_ε : dist x z < ε / (L : ℝ) := hz.trans_le (min_le_right _ _)
  calc
    dist (f x) (f z) ≤ (L : ℝ) * dist x z := hf.dist_le_of_lt hr₀ hz_r₀
    _ < (L : ℝ) * (ε / (L : ℝ)) := mul_lt_mul_of_pos_left hz_ε hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-- Endpoint distortion along a rectifiable curve: if `f : X → Y` is locally `L`-Lipschitz quotient
and `γ : ℝ → X` is continuous on `Set.Icc a b` (`a ≤ b`) with finite total variation
`eVariationOn γ (Set.Icc a b) < ⊤`, then
`dist (f (γ a)) (f (γ b)) ≤ (L : ℝ) * (eVariationOn γ (Set.Icc a b)).toReal`. -/
theorem IsLocallyLipschitzQuotientWith.dist_comp_le_eVariationOn {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y}
    (hf : IsLocallyLipschitzQuotientWith L f) {γ : ℝ → X} {a b : ℝ} (hab : a ≤ b)
    (hγ : ContinuousOn γ (Icc a b)) (hBV : eVariationOn γ (Icc a b) < ⊤) :
    dist (f (γ a)) (f (γ b)) ≤ (L : ℝ) * (eVariationOn γ (Icc a b)).toReal := by
  have hL : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  let g : ℝ → ℝ := fun t ↦ (eVariationOn γ (Icc a t)).toReal
  have hg_mono : ∀ {s t : ℝ}, s ≤ t → t ≤ b → g s ≤ g t := fun hst htb ↦
    ENNReal.toReal_mono ((eVariationOn_Icc_mono htb).trans_lt hBV).ne (eVariationOn_Icc_mono hst)
  let S : Set ℝ := {t : ℝ | t ∈ Icc a b ∧ dist (f (γ a)) (f (γ t)) ≤ (L : ℝ) * g t}
  have ha_mem : a ∈ S := by
    refine ⟨left_mem_Icc.mpr hab, ?_⟩
    have : 0 ≤ (L : ℝ) * g a := mul_nonneg hL.le ENNReal.toReal_nonneg
    simpa only [dist_self] using this
  have hS_ne : S.Nonempty := ⟨a, ha_mem⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_Icc : tStar ∈ Icc a b :=
    ⟨le_csSup hS_bdd ha_mem, csSup_le hS_ne fun t ht ↦ ht.1.2⟩
  have htStar_mem : tStar ∈ S := by
    refine ⟨htStar_Icc, ?_⟩
    let C : Set ℝ := {u : ℝ | u ∈ Icc a b ∧ dist (f (γ a)) (f (γ u)) ≤ (L : ℝ) * g tStar}
    have hC_closed : IsClosed C := by
      have h_cont : ContinuousOn (fun u ↦ dist (f (γ a)) (f (γ u))) (Icc a b) :=
        (continuous_const.dist hf.continuous).continuousOn.comp hγ (mapsTo_univ _ _)
      exact h_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hS_sub : S ⊆ C := fun t ht ↦
      ⟨ht.1, ht.2.trans (mul_le_mul_of_nonneg_left
        (hg_mono (le_csSup hS_bdd ht) htStar_Icc.2) hL.le)⟩
    exact (closure_minimal hS_sub hC_closed (csSup_mem_closure hS_ne hS_bdd)).2
  have htStar_eq : tStar = b := by
    refine le_antisymm htStar_Icc.2 ?_
    by_contra hnot
    have hlt : tStar < b := lt_of_not_ge hnot
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hf.exists_radius (γ tStar)
    have h_pre : γ ⁻¹' Metric.ball (γ tStar) r₀ ∈ 𝓝[Icc a b] tStar :=
      hγ tStar htStar_Icc (Metric.ball_mem_nhds (γ tStar) hr₀_pos)
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h_pre
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let t₁ : ℝ := min b (tStar + δ / 2)
    have ht₁_gt : tStar < t₁ := lt_min hlt (by linarith)
    have ht₁_le : t₁ ≤ b := min_le_left _ _
    have ht₁_Icc : t₁ ∈ Icc a b := ⟨htStar_Icc.1.trans ht₁_gt.le, ht₁_le⟩
    have h_dist_lt : dist (γ tStar) (γ t₁) < r₀ := by
      have ht₁_V : t₁ ∈ V := by
        refine hδ_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        have : t₁ ≤ tStar + δ / 2 := min_le_right _ _
        linarith
      have h_mem : γ t₁ ∈ Metric.ball (γ tStar) r₀ := hV_sub ⟨ht₁_V, ht₁_Icc⟩
      rwa [Metric.mem_ball, dist_comm] at h_mem
    have h_step : dist (f (γ tStar)) (f (γ t₁)) ≤ (L : ℝ) * (g t₁ - g tStar) :=
      (hf.dist_le_of_lt hr₀ h_dist_lt).trans
        (mul_le_mul_of_nonneg_left
          (eVariationOn_sub_dist_le hBV htStar_Icc.1 ht₁_gt.le ht₁_le) hL.le)
    have ht₁_S : t₁ ∈ S := by
      refine ⟨ht₁_Icc, ?_⟩
      calc
        dist (f (γ a)) (f (γ t₁))
          ≤ dist (f (γ a)) (f (γ tStar)) + dist (f (γ tStar)) (f (γ t₁)) :=
            dist_triangle _ _ _
        _ ≤ (L : ℝ) * g tStar + (L : ℝ) * (g t₁ - g tStar) := add_le_add htStar_mem.2 h_step
        _ = (L : ℝ) * g t₁ := by ring
    exact not_lt_of_ge (le_csSup hS_bdd ht₁_S) ht₁_gt
  have hb_mem : b ∈ S := htStar_eq ▸ htStar_mem
  exact hb_mem.2

/-- Global upper ball inclusion for locally `L`-Lipschitz quotient maps on length spaces: if `X` is
a length space and `f : X → Y` is locally `L`-LQ, then
`f '' Metric.ball x₀ R ⊆ Metric.ball (f x₀) ((L : ℝ) * R)` for every `x₀ : X` and `R > 0`. -/
theorem IsLocallyLipschitzQuotientWith.image_ball_subset_ball_of_isLengthSpace {X Y : Type*}
    [PseudoMetricSpace X] [TauCeti.IsLengthSpace X] [PseudoMetricSpace Y] {L : ℝ≥0} {f : X → Y}
    (hf : IsLocallyLipschitzQuotientWith L f) (x₀ : X) {R : ℝ} (hR : 0 < R) :
    f '' Metric.ball x₀ R ⊆ Metric.ball (f x₀) ((L : ℝ) * R) := by
  have hL : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨γ, hγ, hlen, -⟩ := TauCeti.IsLengthSpace.exists_curve_subset_ball hx
  have hBV : eVariationOn γ (Icc 0 1) < ⊤ := hlen.trans ENNReal.ofReal_lt_top
  rw [Metric.mem_ball, dist_comm, ← hγ.source, ← hγ.target]
  have hlen_lt : (eVariationOn γ (Icc 0 1)).toReal < R := by
    have htr := (ENNReal.toReal_lt_toReal hBV.ne ENNReal.ofReal_ne_top).mpr hlen
    rwa [ENNReal.toReal_ofReal hR.le] at htr
  calc
    dist (f (γ 0)) (f (γ 1))
      ≤ (L : ℝ) * (eVariationOn γ (Icc 0 1)).toReal :=
        hf.dist_comp_le_eVariationOn zero_le_one hγ.continuousOn hBV
    _ < (L : ℝ) * R := mul_lt_mul_of_pos_left hlen_lt hL

/-- Closed-ball local lower inclusion in proper spaces: if `X` is a proper metric space, `Y` is a
metric space, `f : X → Y` is locally `L`-LQ, and `r₀` is a local $L$-LQ radius at `x`, then
`Metric.closedBall (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.closedBall x r` for all `0 ≤ r < r₀`. -/
theorem IsLocallyLipschitzQuotientWith.closedBall_subset_image_closedBall {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] {L : ℝ≥0} {f : X → Y}
    (hf : IsLocallyLipschitzQuotientWith L f) {x : X} {r₀ : ℝ}
    (hr₀ : ∀ r : ℝ, 0 < r → r < r₀ →
      Metric.ball (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.ball x r ∧
        f '' Metric.ball x r ⊆ Metric.ball (f x) ((L : ℝ) * r))
    {r : ℝ} (hr_nonneg : 0 ≤ r) (hr_lt : r < r₀) :
    Metric.closedBall (f x) ((L : ℝ)⁻¹ * r) ⊆ f '' Metric.closedBall x r := by
  intro w hw
  rw [Metric.mem_closedBall] at hw
  have hL_inv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hf.pos)
  have hex : ∀ s : ℝ, ∃ z : X, s ∈ Ioo r r₀ → z ∈ Metric.ball x s ∧ f z = w := by
    intro s
    by_cases hs : s ∈ Ioo r r₀
    · have hs_pos : 0 < s := hr_nonneg.trans_lt hs.1
      have hw_mem : w ∈ Metric.ball (f x) ((L : ℝ)⁻¹ * s) := by
        rw [Metric.mem_ball]
        exact hw.trans_lt (mul_lt_mul_of_pos_left hs.1 hL_inv)
      obtain ⟨z, hz, hfz⟩ := (hr₀ s hs_pos hs.2).1 hw_mem
      exact ⟨z, fun _ ↦ ⟨hz, hfz⟩⟩
    · exact ⟨x, fun h ↦ (hs h).elim⟩
  choose z hz using hex
  have h_le_prin : map z (𝓝[>] r) ≤ 𝓟 (Metric.closedBall x r₀) := by
    rw [le_principal_iff, mem_map]
    filter_upwards [Ioo_mem_nhdsGT hr_lt] with s hs
    exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hs.2.le (hz s hs).1)
  obtain ⟨z₀, -, hz₀_cl⟩ := (isCompact_closedBall x r₀).exists_clusterPt h_le_prin
  have hz₀_cl' : MapClusterPt z₀ (𝓝[>] r) z := hz₀_cl
  have hfz₀ : f z₀ = w := by
    have hev : (f ∘ z) =ᶠ[𝓝[>] r] fun _ ↦ w := by
      filter_upwards [Ioo_mem_nhdsGT hr_lt] with s hs
      exact (hz s hs).2
    have htend : Tendsto (f ∘ z) (𝓝[>] r) (𝓝 w) :=
      tendsto_const_nhds.congr' hev.symm
    exact eq_of_nhds_neBot (ClusterPt.map hz₀_cl' hf.continuous.continuousAt htend)
  have hz₀_dist : dist z₀ x ≤ r := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hr_min : r < min r₀ (r + ε / 2) := lt_min hr_lt (by linarith)
    have hfreq : ∃ᶠ s in 𝓝[>] r,
        z s ∈ Metric.ball z₀ (ε / 2) ∧ s ∈ Ioo r (min r₀ (r + ε / 2)) :=
      (mapClusterPt_iff_frequently.mp hz₀_cl' (Metric.ball z₀ (ε / 2))
        (Metric.ball_mem_nhds z₀ (half_pos hε))).and_eventually (Ioo_mem_nhdsGT hr_min)
    obtain ⟨s, hzs_ball, hs_Ioo⟩ := hfreq.exists
    have hs_r₀ : s ∈ Ioo r r₀ := ⟨hs_Ioo.1, hs_Ioo.2.trans_le (min_le_left _ _)⟩
    have hs_ε : s < r + ε / 2 := hs_Ioo.2.trans_le (min_le_right _ _)
    have h_dist_zs : dist (z s) x < s := Metric.mem_ball.mp (hz s hs_r₀).1
    have h_dist_z₀ : dist z₀ (z s) < ε / 2 := by
      rw [dist_comm]
      exact Metric.mem_ball.mp hzs_ball
    calc
      dist z₀ x ≤ dist z₀ (z s) + dist (z s) x := dist_triangle z₀ (z s) x
      _ < ε / 2 + (r + ε / 2) := add_lt_add h_dist_z₀ (h_dist_zs.trans hs_ε)
      _ = r + ε := by ring
  exact ⟨z₀, Metric.mem_closedBall.mpr hz₀_dist, hfz₀⟩

/-- Global lower ball inclusion for locally `L`-Lipschitz quotient maps from a proper metric space
into a metric length space:
`Metric.ball (f x₀) ((L : ℝ)⁻¹ * R) ⊆ f '' Metric.ball x₀ R` for every `x₀ : X` and `R > 0`. -/
theorem IsLocallyLipschitzQuotientWith.ball_subset_image_ball_of_isLengthSpace {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [MetricSpace Y] [TauCeti.IsLengthSpace Y] {L : ℝ≥0}
    {f : X → Y} (hf : IsLocallyLipschitzQuotientWith L f) (x₀ : X) {R : ℝ} (hR : 0 < R) :
    Metric.ball (f x₀) ((L : ℝ)⁻¹ * R) ⊆ f '' Metric.ball x₀ R := by
  intro y hy
  have hL : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  have hL_inv : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.mpr hL
  obtain ⟨α, hα, hlen, -⟩ := TauCeti.IsLengthSpace.exists_curve_subset_ball hy
  have hBV : eVariationOn α (Icc 0 1) < ⊤ := hlen.trans ENNReal.ofReal_lt_top
  let g : ℝ → ℝ := fun t ↦ (eVariationOn α (Icc 0 t)).toReal
  have hg_mono : ∀ {s t : ℝ}, s ≤ t → t ≤ 1 → g s ≤ g t := fun hst ht1 ↦
    ENNReal.toReal_mono ((eVariationOn_Icc_mono ht1).trans_lt hBV).ne (eVariationOn_Icc_mono hst)
  let S : Set ℝ :=
    {t : ℝ | t ∈ Icc 0 1 ∧ α t ∈ f '' Metric.closedBall x₀ ((L : ℝ) * g t)}
  have h0_mem : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one, x₀, ?_, hα.source.symm⟩
    have : 0 ≤ (L : ℝ) * g 0 := mul_nonneg hL.le ENNReal.toReal_nonneg
    simpa only [Metric.mem_closedBall, dist_self] using this
  have hS_ne : S.Nonempty := ⟨0, h0_mem⟩
  have hS_bdd : BddAbove S := ⟨1, fun t ht ↦ ht.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_Icc : tStar ∈ Icc 0 1 :=
    ⟨le_csSup hS_bdd h0_mem, csSup_le hS_ne fun t ht ↦ ht.1.2⟩
  have htStar_mem : tStar ∈ S := by
    refine ⟨htStar_Icc, ?_⟩
    let K : Set X := Metric.closedBall x₀ ((L : ℝ) * g tStar)
    have hK_closed : IsClosed (f '' K) :=
      ((isCompact_closedBall x₀ ((L : ℝ) * g tStar)).image hf.continuous).isClosed
    let C : Set ℝ := {u : ℝ | u ∈ Icc 0 1 ∧ α u ∈ f '' K}
    have hC_closed : IsClosed C :=
      hα.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hK_closed
    have hS_sub : S ⊆ C := fun t ht ↦
      ⟨ht.1, image_mono (Metric.closedBall_subset_closedBall
        (mul_le_mul_of_nonneg_left (hg_mono (le_csSup hS_bdd ht) htStar_Icc.2) hL.le)) ht.2⟩
    exact (closure_minimal hS_sub hC_closed (csSup_mem_closure hS_ne hS_bdd)).2
  have htStar_eq : tStar = 1 := by
    refine le_antisymm htStar_Icc.2 ?_
    by_contra hnot
    have hlt : tStar < 1 := lt_of_not_ge hnot
    obtain ⟨xStar, hxStar_cb, hfxStar⟩ := htStar_mem.2
    obtain ⟨r₀, hr₀_pos, hr₀⟩ := hf.exists_radius xStar
    have h_pre : α ⁻¹' Metric.ball (α tStar) ((L : ℝ)⁻¹ * (r₀ / 2)) ∈ 𝓝[Icc 0 1] tStar :=
      hα.continuousOn tStar htStar_Icc
        (Metric.ball_mem_nhds (α tStar) (mul_pos hL_inv (half_pos hr₀_pos)))
    obtain ⟨V, hV_nhds, hV_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h_pre
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    let t₁ : ℝ := min 1 (tStar + δ / 2)
    have ht₁_gt : tStar < t₁ := lt_min hlt (by linarith)
    have ht₁_le : t₁ ≤ 1 := min_le_left _ _
    have ht₁_Icc : t₁ ∈ Icc 0 1 := ⟨htStar_Icc.1.trans ht₁_gt.le, ht₁_le⟩
    have h_dist_lt : dist (α t₁) (α tStar) < (L : ℝ)⁻¹ * (r₀ / 2) := by
      have ht₁_V : t₁ ∈ V := by
        refine hδ_sub ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
        have : t₁ ≤ tStar + δ / 2 := min_le_right _ _
        linarith
      exact Metric.mem_ball.mp (hV_sub ⟨ht₁_V, ht₁_Icc⟩)
    let r : ℝ := (L : ℝ) * dist (α t₁) (α tStar)
    have hr_nonneg : 0 ≤ r := mul_nonneg hL.le dist_nonneg
    have hr_lt : r < r₀ := by
      have h1 : r < (L : ℝ) * ((L : ℝ)⁻¹ * (r₀ / 2)) := mul_lt_mul_of_pos_left h_dist_lt hL
      rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h1
      linarith
    have hαt₁_mem : α t₁ ∈ Metric.closedBall (f xStar) ((L : ℝ)⁻¹ * r) := by
      rw [Metric.mem_closedBall, hfxStar]
      dsimp [r]
      rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
    obtain ⟨x₁, hx₁_cb, hfx₁⟩ :=
      hf.closedBall_subset_image_closedBall hr₀ hr_nonneg hr_lt hαt₁_mem
    have hr_le : r ≤ (L : ℝ) * (g t₁ - g tStar) := by
      dsimp [r]
      rw [dist_comm]
      exact mul_le_mul_of_nonneg_left
        (eVariationOn_sub_dist_le hBV htStar_Icc.1 ht₁_gt.le ht₁_le) hL.le
    have ht₁_S : t₁ ∈ S := by
      refine ⟨ht₁_Icc, x₁, ?_, hfx₁⟩
      rw [Metric.mem_closedBall] at hx₁_cb hxStar_cb ⊢
      calc
        dist x₁ x₀ ≤ dist x₁ xStar + dist xStar x₀ := dist_triangle x₁ xStar x₀
        _ ≤ r + (L : ℝ) * g tStar := add_le_add hx₁_cb hxStar_cb
        _ ≤ (L : ℝ) * (g t₁ - g tStar) + (L : ℝ) * g tStar := add_le_add_left hr_le _
        _ = (L : ℝ) * g t₁ := by ring
    exact not_lt_of_ge (le_csSup hS_bdd ht₁_S) ht₁_gt
  have h1_mem : (1 : ℝ) ∈ S := htStar_eq ▸ htStar_mem
  obtain ⟨x₁, hx₁_cb, hfx₁⟩ := h1_mem.2
  rw [hα.target] at hfx₁
  refine ⟨x₁, ?_, hfx₁⟩
  rw [Metric.mem_closedBall] at hx₁_cb
  rw [Metric.mem_ball]
  have hg1_lt : g 1 < (L : ℝ)⁻¹ * R := by
    have htr := (ENNReal.toReal_lt_toReal hBV.ne ENNReal.ofReal_ne_top).mpr hlen
    rwa [ENNReal.toReal_ofReal (mul_pos hL_inv hR).le] at htr
  calc
    dist x₁ x₀ ≤ (L : ℝ) * g 1 := hx₁_cb
    _ < (L : ℝ) * ((L : ℝ)⁻¹ * R) := mul_lt_mul_of_pos_left hg1_lt hL
    _ = R := by rw [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul]

/-- **Local-to-Global Theorem for $L$-LQ Mappings on Proper Length Spaces**: every locally
`L`-Lipschitz quotient map from a proper metric length space into a metric length space is globally
`L`-Lipschitz quotient. -/
theorem IsLocallyLipschitzQuotientWith.isLipschitzQuotientWith_of_properSpace {X Y : Type*}
    [MetricSpace X] [ProperSpace X] [TauCeti.IsLengthSpace X] [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyLipschitzQuotientWith L f) :
    IsLipschitzQuotientWith L f :=
  ⟨hf.one_le, fun x₀ _ hR ↦
    ⟨hf.ball_subset_image_ball_of_isLengthSpace x₀ hR,
      hf.image_ball_subset_ball_of_isLengthSpace x₀ hR⟩⟩

/-- **Local-to-Global Theorem for $L$-LQ Mappings**: every locally `L`-Lipschitz quotient map from a
complete, locally compact metric length space into a metric length space is globally `L`-Lipschitz
quotient. -/
theorem IsLocallyLipschitzQuotientWith.isLipschitzQuotientWith {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [LocallyCompactSpace X] [TauCeti.IsLengthSpace X] [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyLipschitzQuotientWith L f) :
    IsLipschitzQuotientWith L f := by
  have : ProperSpace X := TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace
  exact hf.isLipschitzQuotientWith_of_properSpace

/-- Every locally `L`-bi-Lipschitz map from a complete, locally compact metric length space into a
metric length space is globally `L`-Lipschitz quotient. -/
theorem IsLocallyBiLipschitzWith.isLipschitzQuotientWith {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [LocallyCompactSpace X] [TauCeti.IsLengthSpace X] [MetricSpace Y]
    [TauCeti.IsLengthSpace Y] {L : ℝ≥0} {f : X → Y} (hf : IsLocallyBiLipschitzWith L f) :
    IsLipschitzQuotientWith L f := by
  have : ProperSpace X := TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace
  exact hf.isLocallyLipschitzQuotientWith_of_isLengthSpace.isLipschitzQuotientWith

end LocalToGlobalLQ

/-! ### Nontrivial Positive and Negative Witnesses on `ℝ` -/

section Witnesses

/-- Positive witness: the identity map on any pseudometric space is locally `1`-bi-Lipschitz. -/
theorem isLocallyBiLipschitzWith_id {X : Type*} [PseudoMetricSpace X] :
    IsLocallyBiLipschitzWith 1 (id : X → X) :=
  BiLipschitzWith.id.isLocallyBiLipschitzWith IsOpenMap.id le_rfl

/-- Positive witness: the identity map on any pseudometric space is a global `1`-Lipschitz quotient
map. -/
theorem isLipschitzQuotientWith_id {X : Type*} [PseudoMetricSpace X] :
    IsLipschitzQuotientWith 1 (id : X → X) := by
  refine ⟨le_rfl, fun x r _ ↦ ?_⟩
  simp

/-- Positive witness: the identity map on any pseudometric space is locally `1`-Lipschitz
quotient. -/
theorem isLocallyLipschitzQuotientWith_id {X : Type*} [PseudoMetricSpace X] :
    IsLocallyLipschitzQuotientWith 1 (id : X → X) :=
  isLipschitzQuotientWith_id.isLocallyLipschitzQuotientWith

/-- Positive nontrivial witness on `ℝ`: the dilation `x ↦ 2 * x` is locally `2`-bi-Lipschitz. -/
theorem isLocallyBiLipschitzWith_mul_two_real :
    IsLocallyBiLipschitzWith 2 (fun x : ℝ ↦ 2 * x) := by
  have hbi : BiLipschitzWith 2 2 (fun x : ℝ ↦ 2 * x) :=
    biLipschitzWith_mul_two_real.mono (by rw [← NNReal.coe_le_coe]; norm_num) le_rfl
  have hopen : IsOpenMap (fun x : ℝ ↦ 2 * x) :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).isOpenMap
  exact hbi.isLocallyBiLipschitzWith hopen (by norm_num)

/-- Positive nontrivial witness on `ℝ`: the dilation `x ↦ 2 * x` is a global `2`-Lipschitz quotient
map. -/
theorem isLipschitzQuotientWith_mul_two_real :
    IsLipschitzQuotientWith 2 (fun x : ℝ ↦ 2 * x) :=
  isLocallyBiLipschitzWith_mul_two_real.isLipschitzQuotientWith

/-- Positive nontrivial witness on `ℝ`: the dilation `x ↦ 2 * x` is locally `2`-Lipschitz
quotient. -/
theorem isLocallyLipschitzQuotientWith_mul_two_real :
    IsLocallyLipschitzQuotientWith 2 (fun x : ℝ ↦ 2 * x) :=
  isLipschitzQuotientWith_mul_two_real.isLocallyLipschitzQuotientWith

/-- Negative witness on `ℝ`: a constant map `ℝ → ℝ` is not locally `L`-bi-Lipschitz for any
`L : ℝ≥0`. -/
theorem not_isLocallyBiLipschitzWith_const_real (L : ℝ≥0) (c : ℝ) :
    ¬ IsLocallyBiLipschitzWith L (fun _ : ℝ ↦ c) := by
  intro hf
  obtain ⟨r, hr_pos, -, hbi⟩ := hf.exists_ball 0
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
  have hhalf : r / 2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hr_pos)]
    linarith
  have heq : (0 : ℝ) = r / 2 := hbi.injOn h0 hhalf rfl
  linarith

/-- Negative witness on `ℝ`: a constant map `ℝ → ℝ` is not locally `L`-Lipschitz quotient for any
`L : ℝ≥0`. -/
theorem not_isLocallyLipschitzQuotientWith_const_real (L : ℝ≥0) (c : ℝ) :
    ¬ IsLocallyLipschitzQuotientWith L (fun _ : ℝ ↦ c) := by
  intro hf
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hf.exists_radius 0
  have hL_pos : (0 : ℝ) < L := NNReal.coe_pos.mpr hf.pos
  have hr_pos : 0 < r₀ / 2 := half_pos hr₀_pos
  have hsub := (hr₀ (r₀ / 2) hr_pos (half_lt_self hr₀_pos)).1
  have hrad_pos : 0 < (L : ℝ)⁻¹ * (r₀ / 2) := mul_pos (inv_pos.mpr hL_pos) hr_pos
  have hw_mem : c + (L : ℝ)⁻¹ * (r₀ / 2) / 2 ∈ Metric.ball c ((L : ℝ)⁻¹ * (r₀ / 2)) := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hrad_pos)]
    linarith
  obtain ⟨_, -, hEq⟩ := hsub hw_mem
  linarith

/-- Negative witness on `ℝ`: a constant map `ℝ → ℝ` is not a global `L`-Lipschitz quotient map for
any `L : ℝ≥0`. -/
theorem not_isLipschitzQuotientWith_const_real (L : ℝ≥0) (c : ℝ) :
    ¬ IsLipschitzQuotientWith L (fun _ : ℝ ↦ c) :=
  fun hf ↦ not_isLocallyLipschitzQuotientWith_const_real L c hf.isLocallyLipschitzQuotientWith

end Witnesses

end

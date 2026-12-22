module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Thickening

/-!
# Nonlinear Manifold, Stable Manifold, and Decoder Widths

This module develops worst-case encoder–decoder reconstruction error `Metric.worstReconError`,
unit-ball decoder error `Metric.worstDecoderError`, and three nonlinear widths on pseudometric,
normed, and inner product spaces: the DeVore–Howard–Micchelli manifold $n$-width
`Metric.manifoldWidth`, the Cohen–DeVore–Petrova–Wojtaszczyk $(n, l)$-stable manifold width
`Metric.stableManifoldWidth`, and the Lipschitz unit-ball $(n, l)$-decoder width
`Metric.decoderWidth`, together with compactness attainment, `Metric.thickening` neighborhood
characterizations, Hilbert comparison against `Metric.kolmogorovWidth`, the normed-space bound
`decoderWidth S n (l ^ 2 * R) ≤ stableManifoldWidth S n l`, and the planar `Metric.parabolicArc`
separation witness.

## Main declarations

* `Metric.worstReconError`, `Metric.worstDecoderError`, `Metric.manifoldWidth`,
  `Metric.stableManifoldWidth`, `Metric.decoderWidth`: error functionals and nonlinear widths.
* `Metric.worstDecoderError_eq_zero_iff`, `Metric.decoderWidth_lt_iff_of_isCompact`,
  `Metric.decoderWidth_lt_iff_subset_thickening_of_isCompact`: compactness and neighborhood API.
* `Metric.manifoldWidth_le_stableManifoldWidth`, `Metric.stableManifoldWidth_le_kolmogorovWidth`,
  `Metric.manifoldWidth_le_kolmogorovWidth`,
  `Metric.decoderWidth_le_stableManifoldWidth_of_forall_norm_le`,
  `Metric.decoderWidth_le_stableManifoldWidth`: nonlinear-to-linear hierarchy and decoder bound.
* `Metric.parabolicArc`, `Metric.decoderWidth_parabolicArc_one_three`,
  `Metric.stableManifoldWidth_parabolicArc_one_three`, `Metric.manifoldWidth_parabolicArc_one`,
  `Metric.kolmogorovWidth_parabolicArc_one`, `Metric.kolmogorovWidth_parabolicArc_one_pos`: strict
  separation between nonlinear $1$-widths and linear Kolmogorov $1$-width in `ℝ²`.

## References

* Zhanhong Ye, Xiang Huang, Hongsheng Liu, Bin Dong, *Meta-Auto-Decoder: A Meta-Learning Based
  Reduced Order Model for Solving Parametric Partial Differential Equations*, arXiv:2302.08263
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal Pointwise

namespace Metric

/-! ### Worst-Case Encoder–Decoder Reconstruction Error -/

section WorstReconError
variable {X Z : Type*} [PseudoMetricSpace X]
/-- Worst-case reconstruction error of `S : Set X` under `enc : X → Z` and `dec : Z → X`. -/
noncomputable def worstReconError (S : Set X) (enc : X → Z) (dec : Z → X) : ℝ :=
  sSup ((fun x ↦ dist x (dec (enc x))) '' S)

theorem worstReconError_def (S : Set X) (enc : X → Z) (dec : Z → X) : worstReconError S enc dec =
    sSup ((fun x ↦ dist x (dec (enc x))) '' S) := rfl

/-- On a compact set `S`, `dist x (dec (enc x))` is bounded above for continuous `enc` and `dec`. -/
theorem bddAbove_image_dist_comp_of_isCompact [TopologicalSpace Z] {S : Set X} (hS : IsCompact S)
    {enc : X → Z} {dec : Z → X} (henc : Continuous enc) (hdec : Continuous dec) : BddAbove ((fun x
    ↦ dist x (dec (enc x))) '' S) := (hS.image (continuous_id.dist (hdec.comp henc))).bddAbove

/-- On a bounded set `S`, `dist x (dec (enc x))` is bounded above for Lipschitz `enc` and `dec`. -/
theorem bddAbove_image_dist_comp_of_lipschitz [PseudoMetricSpace Z] {S : Set X} (hS :
    Bornology.IsBounded S) {l₁ l₂ : ℝ≥0} {enc : X → Z} {dec : Z → X} (henc : LipschitzWith l₁ enc)
    (hdec : LipschitzWith l₂ dec) : BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
  · simp
  · obtain ⟨C, hC⟩ := hS.subset_closedBall x₀
    refine ⟨C + dist x₀ (dec (enc x₀)) + (l₂ * l₁ : ℝ≥0) * C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxC : dist x x₀ ≤ C := Metric.mem_closedBall.mp (hC hx)
    have hlip : dist (dec (enc x₀)) (dec (enc x)) ≤ (l₂ * l₁ : ℝ≥0) * dist x₀ x :=
      (hdec.comp henc).dist_le_mul x₀ x
    calc
      dist x (dec (enc x))
          ≤ dist x x₀ + dist x₀ (dec (enc x₀)) + dist (dec (enc x₀)) (dec (enc x)) :=
            dist_triangle4 x x₀ (dec (enc x₀)) (dec (enc x))
      _ ≤ C + dist x₀ (dec (enc x₀)) + (l₂ * l₁ : ℝ≥0) * dist x₀ x := by gcongr
      _ ≤ C + dist x₀ (dec (enc x₀)) + (l₂ * l₁ : ℝ≥0) * C := by gcongr; rw [dist_comm]; exact hxC

/-- Worst-case reconstruction error is always nonnegative. -/
theorem worstReconError_nonneg (S : Set X) (enc : X → Z) (dec : Z → X) : 0 ≤ worstReconError S enc
    dec := Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact dist_nonneg)

/-- A nonnegative uniform bound on `dist x (dec (enc x))` over `S` bounds `worstReconError`. -/
theorem worstReconError_le {S : Set X} {enc : X → Z} {dec : Z → X} {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈
    S, dist x (dec (enc x)) ≤ r) : worstReconError S enc dec ≤ r :=
  Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

/-- Every `x ∈ S` has reconstruction distance at most `worstReconError S enc dec` when bounded. -/
theorem dist_le_worstReconError {S : Set X} {enc : X → Z} {dec : Z → X} (hbdd : BddAbove ((fun x ↦
    dist x (dec (enc x))) '' S)) {x : X} (hx : x ∈ S) : dist x (dec (enc x)) ≤ worstReconError S
    enc dec := le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `worstReconError` on nonempty sets with bounded error image. -/
theorem worstReconError_le_iff {S : Set X} {enc : X → Z} {dec : Z → X} (hS : S.Nonempty) (hbdd :
    BddAbove ((fun x ↦ dist x (dec (enc x))) '' S)) {r : ℝ} : worstReconError S enc dec ≤ r ↔ ∀ x
    ∈ S, dist x (dec (enc x)) ≤ r := by
  rw [worstReconError_def, csSup_le_iff hbdd (hS.image _), Set.forall_mem_image]

/-- Empty-set vanishing of `Metric.worstReconError`. -/
@[simp] theorem worstReconError_empty (enc : X → Z) (dec : Z → X) : worstReconError (∅ : Set X)
    enc dec = 0 := by simp [worstReconError_def]

/-- Singleton evaluation of `Metric.worstReconError`. -/
@[simp] theorem worstReconError_singleton (x : X) (enc : X → Z) (dec : Z → X) : worstReconError
    ({x} : Set X) enc dec = dist x (dec (enc x)) := by simp [worstReconError_def]

/-- If `dec (enc x) = x` on `S`, then `worstReconError S enc dec = 0`. -/
theorem worstReconError_eq_zero_of_eqOn {S : Set X} {enc : X → Z} {dec : Z → X} (h : ∀ x ∈ S, dec
    (enc x) = x) : worstReconError S enc dec = 0 :=
  le_antisymm (worstReconError_le le_rfl fun x hx ↦ by simp [h x hx])
    (worstReconError_nonneg S enc dec)

/-- Subset monotonicity of `worstReconError` when the larger set has bounded error image. -/
theorem worstReconError_mono_set {S₁ S₂ : Set X} {enc : X → Z} {dec : Z → X} (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove ((fun x ↦ dist x (dec (enc x))) '' S₂)) : worstReconError S₁ enc dec ≤
    worstReconError S₂ enc dec := worstReconError_le (worstReconError_nonneg S₂ enc dec) fun _ hx ↦
    dist_le_worstReconError hbdd (hsub hx)
end WorstReconError
/-- Normed-space residual norm formula for `Metric.worstReconError`. -/
theorem worstReconError_eq_sSup_norm_sub {E Z : Type*} [SeminormedAddCommGroup E] (S : Set E) (enc
    : E → Z) (dec : Z → E) : worstReconError S enc dec = sSup ((fun x ↦ ‖x - dec (enc x)‖) ''
    S) := by
  simp_rw [worstReconError_def, dist_eq_norm]

/-! ### Worst-Case Unit-Ball Decoder Error -/

private lemma nonempty_image_closedBall {X : Type*} {n : ℕ} (dec : EuclideanSpace ℝ (Fin n) → X) :
    (dec '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
  ⟨dec 0, 0, Metric.mem_closedBall_self zero_le_one, rfl⟩

section WorstDecoderError
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}
/-- Worst-case approximation error of `S : Set X` by `dec '' Metric.closedBall 0 1`. -/
noncomputable def worstDecoderError (S : Set X) (dec : EuclideanSpace ℝ (Fin n) → X) : ℝ :=
  sSup ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S)

theorem worstDecoderError_def (S : Set X) (dec : EuclideanSpace ℝ (Fin n) → X) : worstDecoderError
    S dec = sSup ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S) := rfl

/-- On bounded `S`, `Metric.infDist x (dec '' Metric.closedBall 0 1)` is bounded above. -/
theorem bddAbove_image_infDist_closedBall_of_isBounded {S : Set X} (hS : Bornology.IsBounded S)
    (dec : EuclideanSpace ℝ (Fin n) → X) : BddAbove ((fun x ↦ Metric.infDist x (dec ''
    Metric.closedBall 0 1)) '' S) := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (dec 0)
  have h0 : dec 0 ∈ dec '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
  exact ⟨C, by rintro _ ⟨x, hx, rfl⟩; exact
    (Metric.infDist_le_dist_of_mem h0).trans (Metric.mem_closedBall.mp (hC hx))⟩

/-- Worst-case unit-ball decoder error is always nonnegative. -/
theorem worstDecoderError_nonneg (S : Set X) (dec : EuclideanSpace ℝ (Fin n) → X) : 0 ≤
    worstDecoderError S dec :=
  Real.sSup_nonneg (by rintro _ ⟨_, -, rfl⟩; exact Metric.infDist_nonneg)

/-- A nonnegative uniform bound on distances to `dec '' Metric.closedBall 0 1` bounds the error. -/
theorem worstDecoderError_le {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, Metric.infDist x (dec '' Metric.closedBall 0 1) ≤ r) : worstDecoderError S dec ≤
    r := Real.sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hr

/-- Pointwise distance to `dec '' Metric.closedBall 0 1` is bounded by `worstDecoderError S dec`. -/
theorem infDist_le_worstDecoderError {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} (hbdd :
    BddAbove ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S)) {x : X} (hx : x ∈
    S) : Metric.infDist x (dec '' Metric.closedBall 0 1) ≤ worstDecoderError S dec :=
  le_csSup hbdd ⟨x, hx, rfl⟩

/-- Upper-bound characterization of `worstDecoderError` on nonempty sets with bounded error. -/
theorem worstDecoderError_le_iff {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} (hS :
    S.Nonempty) (hbdd : BddAbove ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S))
    {r : ℝ} : worstDecoderError S dec ≤ r ↔ ∀ x ∈ S, Metric.infDist x (dec '' Metric.closedBall 0
    1) ≤ r := by
  rw [worstDecoderError_def, csSup_le_iff hbdd (hS.image _), Set.forall_mem_image]

/-- Empty-set vanishing of `Metric.worstDecoderError`. -/
@[simp] theorem worstDecoderError_empty (dec : EuclideanSpace ℝ (Fin n) → X) : worstDecoderError
    (∅ : Set X) dec = 0 := by simp [worstDecoderError_def]

/-- If `S ⊆ dec '' Metric.closedBall 0 1`, then `worstDecoderError S dec = 0`. -/
theorem worstDecoderError_eq_zero_of_subset {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} (h :
    S ⊆ dec '' Metric.closedBall 0 1) : worstDecoderError S dec = 0 :=
  le_antisymm (worstDecoderError_le le_rfl fun _ hx ↦ (Metric.infDist_zero_of_mem (h hx)).le)
    (worstDecoderError_nonneg S dec)

/-- Subset monotonicity of `worstDecoderError` when the larger set has bounded distance image. -/
theorem worstDecoderError_mono_set {S₁ S₂ : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} (hsub : S₁
    ⊆ S₂) (hbdd : BddAbove ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S₂)) :
    worstDecoderError S₁ dec ≤ worstDecoderError S₂ dec :=
  worstDecoderError_le (worstDecoderError_nonneg S₂ dec) fun _ hx ↦
    infDist_le_worstDecoderError hbdd (hsub hx)
end WorstDecoderError

section WorstDecoderErrorNormed
variable {E : Type*} [SeminormedAddCommGroup E] {n : ℕ}
/-- Normed-space distance formula from `x` to `dec '' Metric.closedBall 0 1`. -/
theorem infDist_image_closedBall_eq_sInf_norm_sub (x : E) (dec : EuclideanSpace ℝ (Fin n) → E) :
    Metric.infDist x (dec '' Metric.closedBall 0 1) = sInf ((fun z ↦ ‖x - dec z‖) ''
    Metric.closedBall 0 1) := by
  rw [Metric.infDist_eq_iInf, ← sInf_image', Set.image_image]; simp_rw [dist_eq_norm]

/-- Normed-space minimax residual formula for `Metric.worstDecoderError`. -/
theorem worstDecoderError_eq_sSup_sInf_norm_sub (S : Set E) (dec : EuclideanSpace ℝ (Fin n) → E) :
    worstDecoderError S dec = sSup ((fun x ↦ sInf ((fun z ↦ ‖x - dec z‖) '' Metric.closedBall 0
    1)) '' S) := by
  simp_rw [worstDecoderError_def, infDist_image_closedBall_eq_sInf_norm_sub]
end WorstDecoderErrorNormed

/-! ### Isometric Zero-Padding and Coordinate Truncation on `EuclideanSpace ℝ (Fin n)` -/

section LatentEmbeddings
private noncomputable def piLpTruncate {m n : ℕ} (hmn : m ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i : Fin m ↦ z (Fin.castLE hmn i))

private noncomputable def piLpPad (n : ℕ) {m : ℕ} (w : EuclideanSpace ℝ (Fin m)) : EuclideanSpace
    ℝ (Fin n) := WithLp.toLp 2 (fun j : Fin n ↦ if hj : (j : ℕ) < m then w ⟨j, hj⟩ else 0)

private lemma piLpTruncate_piLpPad {m n : ℕ} (hmn : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) :
    piLpTruncate hmn (piLpPad n w) = w := by ext i; simp [piLpTruncate, piLpPad]

private lemma norm_piLpTruncate_le {m n : ℕ} (hmn : m ≤ n) (z : EuclideanSpace ℝ (Fin n)) :
    ‖piLpTruncate hmn z‖ ≤ ‖z‖ := by
  have hsq : ‖piLpTruncate hmn z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hmap : (∑ i : Fin m, ‖(piLpTruncate hmn z) i‖ ^ 2) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hmn), ‖z j‖ ^ 2 := by rw [Finset.sum_map]; rfl
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg z) (by simpa [sq] using hsq)

private lemma lipschitzWith_one_piLpTruncate {m n : ℕ} (hmn : m ≤ n) : LipschitzWith 1
    (piLpTruncate hmn) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : piLpTruncate hmn x - piLpTruncate hmn y = piLpTruncate hmn (x - y) := by ext; rfl
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hsub]; exact norm_piLpTruncate_le hmn _

private lemma norm_piLpPad {m n : ℕ} (hmn : m ≤ n) (w : EuclideanSpace ℝ (Fin m)) : ‖piLpPad n w‖
    = ‖w‖ := by
  have hsq : ‖piLpPad n w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    have hsub : (∑ j : Fin n, ‖(piLpPad n w) j‖ ^ 2) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hmn), ‖(piLpPad n w) j‖ ^ 2 := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      have hnot : ¬ (j : ℕ) < m := fun hlt ↦
        hj (Finset.mem_map.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, rfl⟩)
      simp [piLpPad, hnot]
    rw [hsub, Finset.sum_map]; exact Finset.sum_congr rfl fun i _ ↦ by simp [piLpPad, i.isLt]
  exact le_antisymm (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg w) (by simpa [sq] using hsq.le))
    (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq.ge))

private lemma lipschitzWith_one_piLpPad {m n : ℕ} (hmn : m ≤ n) : LipschitzWith 1 (piLpPad n (m :=
    m)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hsub : piLpPad n x - piLpPad n y = piLpPad n (x - y) := by
    ext j; simp only [piLpPad, WithLp.ofLp_sub, Pi.sub_apply]; split_ifs <;> simp
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hsub, norm_piLpPad hmn]

private lemma image_piLpTruncate_closedBall {m n : ℕ} (hmn : m ≤ n) : piLpTruncate hmn ''
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 = Metric.closedBall (0 : EuclideanSpace ℝ
    (Fin m)) 1 := by
  ext w; simp only [Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun ⟨z, hz, h⟩ ↦ h ▸ (norm_piLpTruncate_le hmn z).trans hz,
    fun hw ↦ ⟨piLpPad n w, (norm_piLpPad hmn w).trans_le hw, piLpTruncate_piLpPad hmn w⟩⟩
end LatentEmbeddings

/-! ### Continuous Manifold $n$-Width -/

section ManifoldWidth
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ}
/-- The DeVore–Howard–Micchelli continuous manifold $n$-width of `S : Set X`. -/
noncomputable def manifoldWidth (S : Set X) (n : ℕ) : ℝ :=
  sInf { r : ℝ | ∃ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) → X),
    Continuous enc ∧ Continuous dec ∧
      BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) ∧ worstReconError S enc dec = r }

theorem manifoldWidth_def (S : Set X) (n : ℕ) : manifoldWidth S n = sInf { r : ℝ | ∃ (enc : X →
    EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) → X), Continuous enc ∧ Continuous
    dec ∧ BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) ∧ worstReconError S enc dec = r } := rfl

private abbrev manifoldWidthSet (S : Set X) (n : ℕ) : Set ℝ :=
  { r | ∃ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) → X),
    Continuous enc ∧ Continuous dec ∧
      BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) ∧ worstReconError S enc dec = r }

/-- The continuous manifold $n$-width is always nonnegative. -/
theorem manifoldWidth_nonneg (S : Set X) (n : ℕ) : 0 ≤ manifoldWidth S n :=
  Real.sInf_nonneg (by rintro _ ⟨enc, dec, -, -, -, rfl⟩; exact worstReconError_nonneg S enc dec)

/-- Any continuous pair `(enc, dec)` with bounded error image bounds `manifoldWidth S n`. -/
theorem manifoldWidth_le_worstReconError {S : Set X} {enc : X → EuclideanSpace ℝ (Fin n)} {dec :
    EuclideanSpace ℝ (Fin n) → X} (henc : Continuous enc) (hdec : Continuous dec) (hbdd : BddAbove
    ((fun x ↦ dist x (dec (enc x))) '' S)) : manifoldWidth S n ≤ worstReconError S enc dec :=
  csInf_le ⟨0, by rintro _ ⟨e, d, -, -, -, rfl⟩; exact worstReconError_nonneg S e d⟩
    ⟨enc, dec, henc, hdec, hbdd, rfl⟩

/-- Pointwise tolerance bound for `Metric.manifoldWidth`. -/
theorem manifoldWidth_le_of_forall_dist_le {S : Set X} {enc : X → EuclideanSpace ℝ (Fin n)} {dec :
    EuclideanSpace ℝ (Fin n) → X} (henc : Continuous enc) (hdec : Continuous dec) {r : ℝ} (hr : 0
    ≤ r) (h : ∀ x ∈ S, dist x (dec (enc x)) ≤ r) : manifoldWidth S n ≤ r :=
  (manifoldWidth_le_worstReconError henc hdec ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩).trans
    (worstReconError_le hr h)

/-- Exact continuous reconstruction on `S` implies `manifoldWidth S n = 0`. -/
theorem manifoldWidth_eq_zero_of_eqOn {S : Set X} {enc : X → EuclideanSpace ℝ (Fin n)} {dec :
    EuclideanSpace ℝ (Fin n) → X} (henc : Continuous enc) (hdec : Continuous dec) (h : ∀ x ∈ S,
    dec (enc x) = x) : manifoldWidth S n = 0 :=
  le_antisymm (manifoldWidth_le_of_forall_dist_le henc hdec le_rfl fun x hx ↦ by simp [h x hx])
    (manifoldWidth_nonneg S n)

section Nonempty
variable [Nonempty X]
/-- Lower-bound characterization of `manifoldWidth S n` on bounded subsets. -/
theorem le_manifoldWidth_iff_of_isBounded {S : Set X} (hS : Bornology.IsBounded S) {r : ℝ} : r ≤
    manifoldWidth S n ↔ ∀ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) →
    X), Continuous enc → Continuous dec → BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) → r ≤
    worstReconError S enc dec := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : (manifoldWidthSet S n).Nonempty := ⟨_, fun _ ↦ 0, fun _ ↦ x₀, continuous_const,
    continuous_const, bddAbove_image_dist_comp_of_lipschitz hS (LipschitzWith.const 0)
      (LipschitzWith.const x₀), rfl⟩
  rw [manifoldWidth_def, le_csInf_iff
    ⟨0, by rintro _ ⟨e, d, -, -, -, rfl⟩; exact worstReconError_nonneg S e d⟩ hne]
  exact ⟨fun h enc dec henc hdec hbdd ↦ h _ ⟨enc, dec, henc, hdec, hbdd, rfl⟩,
    by rintro h _ ⟨enc, dec, henc, hdec, hbdd, rfl⟩; exact h enc dec henc hdec hbdd⟩

/-- Lower-bound characterization of `manifoldWidth S n` on compact subsets. -/
theorem le_manifoldWidth_iff_of_isCompact {S : Set X} (hS : IsCompact S) {r : ℝ} : r ≤
    manifoldWidth S n ↔ ∀ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) →
    X), Continuous enc → Continuous dec → r ≤ worstReconError S enc dec := by
  rw [le_manifoldWidth_iff_of_isBounded hS.isBounded]
  exact ⟨fun h enc dec henc hdec ↦
      h enc dec henc hdec (bddAbove_image_dist_comp_of_isCompact hS henc hdec),
    fun h enc dec henc hdec _ ↦ h enc dec henc hdec⟩

/-- Empty-set vanishing of `Metric.manifoldWidth`. -/
@[simp] theorem manifoldWidth_empty (n : ℕ) : manifoldWidth (∅ : Set X) n = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm (manifoldWidth_le_of_forall_dist_le (enc := fun _ ↦ 0) (dec := fun _ ↦ x₀)
    continuous_const continuous_const le_rfl (by simp)) (manifoldWidth_nonneg ∅ n)

/-- Subset monotonicity of `manifoldWidth` when the larger set is bounded. -/
theorem manifoldWidth_mono_set {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂) (hS₂ : Bornology.IsBounded S₂) (n
    : ℕ) : manifoldWidth S₁ n ≤ manifoldWidth S₂ n :=
  (le_manifoldWidth_iff_of_isBounded hS₂).mpr fun _ _ henc hdec hbdd₂ ↦
    (manifoldWidth_le_worstReconError henc hdec (hbdd₂.mono (Set.image_mono hsub))).trans
      (worstReconError_mono_set hsub hbdd₂)

/-- Latent-dimension antitonicity of `manifoldWidth S` on bounded sets. -/
theorem manifoldWidth_antitone {S : Set X} (hS : Bornology.IsBounded S) : Antitone (manifoldWidth
    S) := by
  intro m n hmn
  refine (le_manifoldWidth_iff_of_isBounded hS).mpr fun enc dec henc hdec hbdd ↦ ?_
  let enc' : X → EuclideanSpace ℝ (Fin n) := piLpPad n ∘ enc
  let dec' : EuclideanSpace ℝ (Fin n) → X := dec ∘ piLpTruncate hmn
  have henc' : Continuous enc' := (lipschitzWith_one_piLpPad hmn).continuous.comp henc
  have hdec' : Continuous dec' := hdec.comp (lipschitzWith_one_piLpTruncate hmn).continuous
  have hcomp : ∀ x : X, dec' (enc' x) = dec (enc x) := fun x ↦ by
    simp [enc', dec', piLpTruncate_piLpPad]
  have hbdd' : BddAbove ((fun x ↦ dist x (dec' (enc' x))) '' S) := by simpa only [hcomp] using hbdd
  have herr : worstReconError S enc' dec' = worstReconError S enc dec := by
    simp only [worstReconError_def, hcomp]
  exact (manifoldWidth_le_worstReconError henc' hdec' hbdd').trans_eq herr
end Nonempty
end ManifoldWidth

/-! ### Lipschitz $(n, l)$-Stable Manifold Width -/

section StableManifoldWidth
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ} {l : ℝ≥0}
/-- The Cohen–DeVore–Petrova–Wojtaszczyk $(n, l)$-stable manifold width of `S : Set X`. -/
noncomputable def stableManifoldWidth (S : Set X) (n : ℕ) (l : ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) → X),
    LipschitzWith l enc ∧ LipschitzWith l dec ∧
      BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) ∧ worstReconError S enc dec = r }

theorem stableManifoldWidth_def (S : Set X) (n : ℕ) (l : ℝ≥0) : stableManifoldWidth S n l = sInf {
    r : ℝ | ∃ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) → X),
    LipschitzWith l enc ∧ LipschitzWith l dec ∧ BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) ∧
    worstReconError S enc dec = r } := rfl

private abbrev stableManifoldWidthSet (S : Set X) (n : ℕ) (l : ℝ≥0) : Set ℝ :=
  { r | ∃ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ (Fin n) → X),
    LipschitzWith l enc ∧ LipschitzWith l dec ∧
      BddAbove ((fun x ↦ dist x (dec (enc x))) '' S) ∧ worstReconError S enc dec = r }

/-- The $(n, l)$-stable manifold width is always nonnegative. -/
theorem stableManifoldWidth_nonneg (S : Set X) (n : ℕ) (l : ℝ≥0) : 0 ≤ stableManifoldWidth S n l :=
  Real.sInf_nonneg (by rintro _ ⟨enc, dec, -, -, -, rfl⟩; exact worstReconError_nonneg S enc dec)

/-- Any `l`-Lipschitz pair `(enc, dec)` with bounded error image bounds `stableManifoldWidth`. -/
theorem stableManifoldWidth_le_worstReconError {S : Set X} {enc : X → EuclideanSpace ℝ (Fin n)}
    {dec : EuclideanSpace ℝ (Fin n) → X} (henc : LipschitzWith l enc) (hdec : LipschitzWith l dec)
    (hbdd : BddAbove ((fun x ↦ dist x (dec (enc x))) '' S)) : stableManifoldWidth S n l ≤
    worstReconError S enc dec :=
  csInf_le ⟨0, by rintro _ ⟨e, d, -, -, -, rfl⟩; exact worstReconError_nonneg S e d⟩
    ⟨enc, dec, henc, hdec, hbdd, rfl⟩

/-- Pointwise tolerance bound for `Metric.stableManifoldWidth`. -/
theorem stableManifoldWidth_le_of_forall_dist_le {S : Set X} {enc : X → EuclideanSpace ℝ (Fin n)}
    {dec : EuclideanSpace ℝ (Fin n) → X} (henc : LipschitzWith l enc) (hdec : LipschitzWith l dec)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, dist x (dec (enc x)) ≤ r) : stableManifoldWidth S n l ≤ r :=
  (stableManifoldWidth_le_worstReconError henc hdec
    ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩).trans (worstReconError_le hr h)

/-- Exact `l`-Lipschitz reconstruction on `S` implies `stableManifoldWidth S n l = 0`. -/
theorem stableManifoldWidth_eq_zero_of_eqOn {S : Set X} {enc : X → EuclideanSpace ℝ (Fin n)} {dec
    : EuclideanSpace ℝ (Fin n) → X} (henc : LipschitzWith l enc) (hdec : LipschitzWith l dec) (h :
    ∀ x ∈ S, dec (enc x) = x) : stableManifoldWidth S n l = 0 := le_antisymm
    (stableManifoldWidth_le_of_forall_dist_le henc hdec le_rfl fun x hx ↦ by simp [h x hx])
    (stableManifoldWidth_nonneg S n l)

section Nonempty
variable [Nonempty X]
/-- Lower-bound characterization of `stableManifoldWidth S n l` on bounded subsets. -/
theorem le_stableManifoldWidth_iff {S : Set X} (hS : Bornology.IsBounded S) {r : ℝ} : r ≤
    stableManifoldWidth S n l ↔ ∀ (enc : X → EuclideanSpace ℝ (Fin n)) (dec : EuclideanSpace ℝ
    (Fin n) → X), LipschitzWith l enc → LipschitzWith l dec → r ≤ worstReconError S enc dec := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have he0 : LipschitzWith l (fun _ : X ↦ (0 : EuclideanSpace ℝ (Fin n))) :=
    (LipschitzWith.const 0).weaken (zero_le : 0 ≤ l)
  have hd0 : LipschitzWith l (fun _ : EuclideanSpace ℝ (Fin n) ↦ x₀) :=
    (LipschitzWith.const x₀).weaken (zero_le : 0 ≤ l)
  have hne : (stableManifoldWidthSet S n l).Nonempty :=
    ⟨_, _, _, he0, hd0, bddAbove_image_dist_comp_of_lipschitz hS he0 hd0, rfl⟩
  rw [stableManifoldWidth_def, le_csInf_iff
    ⟨0, by rintro _ ⟨e, d, -, -, -, rfl⟩; exact worstReconError_nonneg S e d⟩ hne]
  exact ⟨fun h enc dec henc hdec ↦
      h _ ⟨enc, dec, henc, hdec, bddAbove_image_dist_comp_of_lipschitz hS henc hdec, rfl⟩,
    by rintro h _ ⟨enc, dec, henc, hdec, -, rfl⟩; exact h enc dec henc hdec⟩

/-- Empty-set vanishing of `Metric.stableManifoldWidth`. -/
@[simp] theorem stableManifoldWidth_empty (n : ℕ) (l : ℝ≥0) : stableManifoldWidth (∅ : Set X) n l
    = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm
    (stableManifoldWidth_le_of_forall_dist_le (enc := fun _ ↦ 0) (dec := fun _ ↦ x₀)
      ((LipschitzWith.const 0).weaken (zero_le : 0 ≤ l))
      ((LipschitzWith.const x₀).weaken (zero_le : 0 ≤ l)) le_rfl (by simp))
    (stableManifoldWidth_nonneg ∅ n l)

/-- Subset monotonicity of `stableManifoldWidth` when the larger set is bounded. -/
theorem stableManifoldWidth_mono_set {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂) (hS₂ : Bornology.IsBounded
    S₂) (n : ℕ) (l : ℝ≥0) : stableManifoldWidth S₁ n l ≤ stableManifoldWidth S₂ n l :=
  (le_stableManifoldWidth_iff hS₂).mpr fun _ _ henc hdec ↦
    (stableManifoldWidth_le_worstReconError henc hdec
        (bddAbove_image_dist_comp_of_lipschitz (hS₂.subset hsub) henc hdec)).trans
      (worstReconError_mono_set hsub (bddAbove_image_dist_comp_of_lipschitz hS₂ henc hdec))

/-- Latent-dimension antitonicity of `stableManifoldWidth S · l` on bounded sets. -/
theorem stableManifoldWidth_antitone_nat {S : Set X} (hS : Bornology.IsBounded S) (l : ℝ≥0) :
    Antitone (fun n ↦ stableManifoldWidth S n l) := by
  intro m n hmn
  refine (le_stableManifoldWidth_iff hS).mpr fun enc dec henc hdec ↦ ?_
  let enc' : X → EuclideanSpace ℝ (Fin n) := piLpPad n ∘ enc
  let dec' : EuclideanSpace ℝ (Fin n) → X := dec ∘ piLpTruncate hmn
  have henc' : LipschitzWith l enc' := by
    simpa [enc', one_mul] using (lipschitzWith_one_piLpPad hmn).comp henc
  have hdec' : LipschitzWith l dec' := by
    simpa [dec', mul_one] using hdec.comp (lipschitzWith_one_piLpTruncate hmn)
  have hcomp : ∀ x : X, dec' (enc' x) = dec (enc x) := fun x ↦ by
    simp [enc', dec', piLpTruncate_piLpPad]
  have herr : worstReconError S enc' dec' = worstReconError S enc dec := by
    simp only [worstReconError_def, hcomp]
  exact (stableManifoldWidth_le_worstReconError henc' hdec'
      (bddAbove_image_dist_comp_of_lipschitz hS henc' hdec')).trans_eq herr

/-- Lipschitz-constant antitonicity of `stableManifoldWidth S n` on bounded sets. -/
theorem stableManifoldWidth_antitone_lip {S : Set X} (hS : Bornology.IsBounded S) (n : ℕ) :
    Antitone (stableManifoldWidth S n) :=
  fun _ _ hl ↦ (le_stableManifoldWidth_iff hS).mpr fun _ _ henc hdec ↦
    stableManifoldWidth_le_worstReconError (henc.weaken hl) (hdec.weaken hl)
      (bddAbove_image_dist_comp_of_lipschitz hS (henc.weaken hl) (hdec.weaken hl))
end Nonempty
end StableManifoldWidth

/-! ### Lipschitz Unit-Ball $(n, l)$-Decoder Width -/

section DecoderWidth
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ} {l : ℝ≥0}
/-- The Lipschitz unit-ball $(n, l)$-decoder width of `S : Set X`. -/
noncomputable def decoderWidth (S : Set X) (n : ℕ) (l : ℝ≥0) : ℝ :=
  sInf { r : ℝ | ∃ dec : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec ∧
    BddAbove ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S) ∧
      worstDecoderError S dec = r }

theorem decoderWidth_def (S : Set X) (n : ℕ) (l : ℝ≥0) : decoderWidth S n l = sInf { r : ℝ | ∃ dec
    : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec ∧ BddAbove ((fun x ↦ Metric.infDist x (dec
    '' Metric.closedBall 0 1)) '' S) ∧ worstDecoderError S dec = r } := rfl

private abbrev decoderWidthSet (S : Set X) (n : ℕ) (l : ℝ≥0) : Set ℝ :=
  { r | ∃ dec : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec ∧
    BddAbove ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0 1)) '' S) ∧
      worstDecoderError S dec = r }

private lemma bddBelow_decoderWidthSet (S : Set X) (n : ℕ) (l : ℝ≥0) : BddBelow (decoderWidthSet S
    n l) :=
  ⟨0, by rintro _ ⟨dec, -, -, rfl⟩; exact worstDecoderError_nonneg S dec⟩

private lemma nonempty_decoderWidthSet_of_isBounded [Nonempty X] {S : Set X} (hS :
    Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) : (decoderWidthSet S n l).Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨_, fun _ ↦ x₀, (LipschitzWith.const x₀).weaken (zero_le : 0 ≤ l),
    bddAbove_image_infDist_closedBall_of_isBounded hS (fun _ ↦ x₀), rfl⟩

/-- The $(n, l)$-decoder width is always nonnegative. -/
theorem decoderWidth_nonneg (S : Set X) (n : ℕ) (l : ℝ≥0) : 0 ≤ decoderWidth S n l :=
  Real.sInf_nonneg (by rintro _ ⟨dec, -, -, rfl⟩; exact worstDecoderError_nonneg S dec)

/-- Any `l`-Lipschitz decoder with bounded error image bounds `decoderWidth S n l`. -/
theorem decoderWidth_le_worstDecoderError {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} (hdec :
    LipschitzWith l dec) (hbdd : BddAbove ((fun x ↦ Metric.infDist x (dec '' Metric.closedBall 0
    1)) '' S)) : decoderWidth S n l ≤ worstDecoderError S dec :=
  csInf_le (bddBelow_decoderWidthSet S n l) ⟨dec, hdec, hbdd, rfl⟩

/-- Pointwise tolerance bound for `Metric.decoderWidth`. -/
theorem decoderWidth_le_of_forall_infDist_le {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X}
    (hdec : LipschitzWith l dec) {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ S, Metric.infDist x (dec ''
    Metric.closedBall 0 1) ≤ r) : decoderWidth S n l ≤ r :=
  (decoderWidth_le_worstDecoderError hdec ⟨r, by rintro _ ⟨x, hx, rfl⟩; exact h x hx⟩).trans
    (worstDecoderError_le hr h)

/-- Covering `S` by `dec '' Metric.closedBall 0 1` for `l`-Lipschitz `dec` gives zero width. -/
theorem decoderWidth_eq_zero_of_subset {S : Set X} {dec : EuclideanSpace ℝ (Fin n) → X} (hdec :
    LipschitzWith l dec) (h : S ⊆ dec '' Metric.closedBall 0 1) : decoderWidth S n l = 0 :=
  le_antisymm (decoderWidth_le_of_forall_infDist_le hdec le_rfl
    fun _ hx ↦ (Metric.infDist_zero_of_mem (h hx)).le) (decoderWidth_nonneg S n l)

section Nonempty
variable [Nonempty X]
/-- Lower-bound characterization of `decoderWidth S n l` on bounded subsets. -/
theorem le_decoderWidth_iff {S : Set X} (hS : Bornology.IsBounded S) {r : ℝ} : r ≤ decoderWidth S
    n l ↔ ∀ dec : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec → r ≤ worstDecoderError S
    dec := by
  rw [decoderWidth_def, le_csInf_iff (bddBelow_decoderWidthSet S n l)
    (nonempty_decoderWidthSet_of_isBounded hS n l)]
  exact ⟨fun h dec hdec ↦
      h _ ⟨dec, hdec, bddAbove_image_infDist_closedBall_of_isBounded hS dec, rfl⟩,
    by rintro h _ ⟨dec, hdec, -, rfl⟩; exact h dec hdec⟩

/-- Empty-set vanishing of `Metric.decoderWidth`. -/
@[simp] theorem decoderWidth_empty (n : ℕ) (l : ℝ≥0) : decoderWidth (∅ : Set X) n l = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact le_antisymm (decoderWidth_le_of_forall_infDist_le (dec := fun _ ↦ x₀)
    ((LipschitzWith.const x₀).weaken (zero_le : 0 ≤ l)) le_rfl (by simp))
    (decoderWidth_nonneg ∅ n l)

/-- Subset monotonicity of `decoderWidth` when the larger set is bounded. -/
theorem decoderWidth_mono_set {S₁ S₂ : Set X} (hsub : S₁ ⊆ S₂) (hS₂ : Bornology.IsBounded S₂) (n :
    ℕ) (l : ℝ≥0) : decoderWidth S₁ n l ≤ decoderWidth S₂ n l :=
  (le_decoderWidth_iff hS₂).mpr fun dec hdec ↦ (decoderWidth_le_worstDecoderError hdec
        (bddAbove_image_infDist_closedBall_of_isBounded (hS₂.subset hsub) dec)).trans
      (worstDecoderError_mono_set hsub (bddAbove_image_infDist_closedBall_of_isBounded hS₂ dec))

/-- Latent-dimension antitonicity of `decoderWidth S · l` on bounded sets. -/
theorem decoderWidth_antitone_nat {S : Set X} (hS : Bornology.IsBounded S) (l : ℝ≥0) : Antitone
    (fun n ↦ decoderWidth S n l) := by
  intro m n hmn
  refine (le_decoderWidth_iff hS).mpr fun dec hdec ↦ ?_
  let dec' : EuclideanSpace ℝ (Fin n) → X := dec ∘ piLpTruncate hmn
  have hdec' : LipschitzWith l dec' := by
    simpa [dec', mul_one] using hdec.comp (lipschitzWith_one_piLpTruncate hmn)
  have himg : dec' '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 =
      dec '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    rw [Set.image_comp, image_piLpTruncate_closedBall hmn]
  have herr : worstDecoderError S dec' = worstDecoderError S dec := by
    simp only [worstDecoderError_def, himg]
  exact (decoderWidth_le_worstDecoderError hdec'
      (bddAbove_image_infDist_closedBall_of_isBounded hS dec')).trans_eq herr

/-- Lipschitz-constant antitonicity of `decoderWidth S n` on bounded sets. -/
theorem decoderWidth_antitone_lip {S : Set X} (hS : Bornology.IsBounded S) (n : ℕ) : Antitone
    (decoderWidth S n) := fun _ _ hl ↦ (le_decoderWidth_iff hS).mpr fun dec hdec ↦
    decoderWidth_le_worstDecoderError (hdec.weaken hl)
      (bddAbove_image_infDist_closedBall_of_isBounded hS dec)
end Nonempty
end DecoderWidth

/-! ### Lipschitz Pushforward and Normed-Space Scaling of Decoder Width -/

section DecoderWidthPushforward
private lemma infDist_image_closedBall_comp_lipschitz_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {n : ℕ} {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (x : X) (dec :
    EuclideanSpace ℝ (Fin n) → X) : Metric.infDist (f x) ((f ∘ dec) '' Metric.closedBall 0 1) ≤ K
    * Metric.infDist x (dec '' Metric.closedBall 0 1) := by
  by_cases hK : K = 0
  · subst hK
    have h0 : f (dec 0) ∈ (f ∘ dec) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
    simpa using (Metric.infDist_le_dist_of_mem h0).trans (by simpa using hf.dist_le_mul x (dec 0))
  · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    rw [← div_le_iff₀' hKpos, Metric.le_infDist (nonempty_image_closedBall dec)]
    rintro _ ⟨z, hz, rfl⟩; rw [div_le_iff₀' hKpos]
    have hmem : f (dec z) ∈ (f ∘ dec) '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨z, hz, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans (hf.dist_le_mul x (dec z))

/-- Pushing a bounded subset `S : Set X` forward along a `K`-Lipschitz map `f : X → Y` bounds its
$(n, K * l)$-decoder width by `K * decoderWidth S n l`. -/
theorem decoderWidth_image_lipschitz_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [Nonempty X] {K l : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) {S : Set X}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    decoderWidth (f '' S) n (K * l) ≤ K * decoderWidth S n l := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; have : Nonempty Y := ⟨f x₀⟩
  by_cases hK : K = 0
  · subst hK
    have hdec0 : LipschitzWith (0 * l) (fun _ : EuclideanSpace ℝ (Fin n) ↦ f x₀) :=
      (LipschitzWith.const (f x₀)).weaken (zero_le : 0 ≤ 0 * l)
    have hle : decoderWidth (f '' S) n (0 * l) ≤ 0 := by
      refine decoderWidth_le_of_forall_infDist_le hdec0 le_rfl ?_
      rintro _ ⟨x, -, rfl⟩
      have hmem : f x₀ ∈ (fun _ : EuclideanSpace ℝ (Fin n) ↦ f x₀) '' Metric.closedBall 0 1 :=
        ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hmem).trans (by simpa using hf.dist_le_mul x x₀)
    simpa using hle
  · have hKpos : (0 : ℝ) < K := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK)
    rw [← div_le_iff₀' hKpos]; refine (le_decoderWidth_iff hS).mpr fun dec hdec ↦ ?_
    rw [div_le_iff₀' hKpos]
    have hbdd := bddAbove_image_infDist_closedBall_of_isBounded hS dec
    refine (decoderWidth_le_worstDecoderError (hf.comp hdec)
      (bddAbove_image_infDist_closedBall_of_isBounded (hf.isBounded_image hS) (f ∘ dec))).trans ?_
    refine worstDecoderError_le (mul_nonneg K.coe_nonneg (worstDecoderError_nonneg S dec)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (infDist_image_closedBall_comp_lipschitz_le hf x dec).trans
      (mul_le_mul_of_nonneg_left (infDist_le_worstDecoderError hbdd hx) K.coe_nonneg)

/-- Scaling a bounded subset `S` of a real seminormed space by `c : ℝ` scales its decoder width by
`|c|` when the decoder Lipschitz bound is scaled by `‖c‖₊`. -/
theorem decoderWidth_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {S :
    Set E} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) : decoderWidth (c • S) n (‖c‖₊ * l) =
    |c| * decoderWidth S n l := by
  have hlip : ∀ a : ℝ, LipschitzWith ‖a‖₊ (fun x : E ↦ a • x) := fun a ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm]
  have himg_c : (fun x : E ↦ c • x) '' S = c • S := rfl
  have hle : decoderWidth (c • S) n (‖c‖₊ * l) ≤ |c| * decoderWidth S n l := by
    simpa [himg_c, Real.norm_eq_abs] using decoderWidth_image_lipschitz_le (hlip c) hS n
  by_cases hc : c = 0
  · subst hc
    exact le_antisymm (by simpa using hle) (by simpa using decoderWidth_nonneg ((0 : ℝ) • S) n 0)
  · refine le_antisymm hle ?_
    have hcS : Bornology.IsBounded (c • S) := himg_c ▸ (hlip c).isBounded_image hS
    have hinv_img : (fun x : E ↦ c⁻¹ • x) '' (c • S) = S := by
      ext x; simp only [Set.mem_image, Set.mem_smul_set]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [inv_smul_smul₀ hc] using hy,
        fun hx ↦ ⟨c • x, ⟨x, hx, rfl⟩, inv_smul_smul₀ hc x⟩⟩
    have hnn : ‖c⁻¹‖₊ * (‖c‖₊ * l) = l := by
      rw [nnNorm_inv, ← mul_assoc, inv_mul_cancel₀ (nnNorm_ne_zero_iff.mpr hc), one_mul]
    have hinv := decoderWidth_image_lipschitz_le (l := ‖c‖₊ * l) (hlip c⁻¹) hcS n
    rw [hinv_img, hnn, coe_nnNorm, norm_inv, Real.norm_eq_abs] at hinv
    have hcpos : 0 < |c| := abs_pos.mpr hc
    calc
      |c| * decoderWidth S n l ≤ |c| * (|c|⁻¹ * decoderWidth (c • S) n (‖c‖₊ * l)) :=
        mul_le_mul_of_nonneg_left hinv hcpos.le
      _ = decoderWidth (c • S) n (‖c‖₊ * l) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
end DecoderWidthPushforward

/-! ### Compactness Attainment and Open-Neighborhood Characterizations for Decoder Width -/

/-- Under continuous `dec : EuclideanSpace ℝ (Fin n) → X`, `dec '' closedBall 0 1` is compact. -/
theorem isCompact_image_closedBall_of_continuous {X : Type*} [TopologicalSpace X] {n : ℕ} {dec :
    EuclideanSpace ℝ (Fin n) → X} (hdec : Continuous dec) : IsCompact (dec '' Metric.closedBall (0
    : EuclideanSpace ℝ (Fin n)) 1) :=
  (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).image hdec

section DecoderWidthCompactnessPseudo
variable {X : Type*} [PseudoMetricSpace X] {n : ℕ} {l : ℝ≥0}
/-- Continuous decoders attain their infimum distance on `closedBall 0 1` for every `x : X`. -/
theorem exists_mem_closedBall_dist_eq_infDist {dec : EuclideanSpace ℝ (Fin n) → X} (hdec :
    Continuous dec) (x : X) : ∃ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1, dist x
    (dec z) = Metric.infDist x (dec '' Metric.closedBall 0 1) := by
  obtain ⟨_, ⟨z, hz, rfl⟩, hy⟩ :=
    (isCompact_image_closedBall_of_continuous hdec).exists_infDist_eq_dist
      (nonempty_image_closedBall dec) x
  exact ⟨z, hz, hy.symm⟩

/-- Pointwise strict `c`-approximation on `S` is equivalent to covering `S` by open `c`-balls. -/
theorem forall_infDist_image_closedBall_lt_iff_subset_biUnion_ball (S : Set X) (dec :
    EuclideanSpace ℝ (Fin n) → X) (c : ℝ) : (∀ x ∈ S, Metric.infDist x (dec '' Metric.closedBall 0
    1) < c) ↔ S ⊆ ⋃ w ∈ dec '' Metric.closedBall 0 1, Metric.ball w c := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨w, hw, hdist⟩ := (Metric.infDist_lt_iff (nonempty_image_closedBall dec)).mp (h x hx)
    exact Set.mem_biUnion hw (Metric.mem_ball.mpr hdist)
  · obtain ⟨w, hw, hball⟩ := Set.mem_iUnion₂.mp (h hx)
    exact (Metric.infDist_lt_iff (nonempty_image_closedBall dec)).mpr
      ⟨w, hw, Metric.mem_ball.mp hball⟩

/-- Pointwise strict `c`-approximation on `S` is equivalent to `S ⊆ Metric.thickening c (...)`. -/
theorem forall_infDist_image_closedBall_lt_iff_subset_thickening (S : Set X) (dec : EuclideanSpace
    ℝ (Fin n) → X) (c : ℝ) : (∀ x ∈ S, Metric.infDist x (dec '' Metric.closedBall 0 1) < c) ↔ S ⊆
    Metric.thickening c (dec '' Metric.closedBall 0 1) := by
  rw [Metric.thickening_eq_biUnion_ball,
    forall_infDist_image_closedBall_lt_iff_subset_biUnion_ball]

/-- Open-ball covering characterization of `decoderWidth S n l < c` on compact `S` (`0 < c`). -/
theorem decoderWidth_lt_iff_of_isCompact [Nonempty X] {S : Set X} (hS : IsCompact S) {c : ℝ} (hc :
    0 < c) : decoderWidth S n l < c ↔ ∃ dec : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec ∧
    S ⊆ ⋃ w ∈ dec '' Metric.closedBall 0 1, Metric.ball w c := by
  constructor
  · intro hlt
    obtain ⟨r, ⟨dec, hdec, hbdd, rfl⟩, hrc⟩ := (csInf_lt_iff (bddBelow_decoderWidthSet S n l)
        (nonempty_decoderWidthSet_of_isBounded hS.isBounded n l)).mp hlt
    exact ⟨dec, hdec,
      (forall_infDist_image_closedBall_lt_iff_subset_biUnion_ball S dec c).mp fun x hx ↦
        (infDist_le_worstDecoderError hbdd hx).trans_lt hrc⟩
  · rintro ⟨dec, hdec, hcov⟩
    have hpt := (forall_infDist_image_closedBall_lt_iff_subset_biUnion_ball S dec c).mpr hcov
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simpa [decoderWidth_empty] using hc
    · obtain ⟨x₀, hx₀, hmax⟩ :=
        hS.exists_isMaxOn hSne (Metric.continuous_infDist_pt _).continuousOn
      have hle : worstDecoderError S dec ≤ Metric.infDist x₀ (dec '' Metric.closedBall 0 1) :=
        worstDecoderError_le Metric.infDist_nonneg fun x hx ↦ hmax hx
      exact (decoderWidth_le_worstDecoderError hdec
        (bddAbove_image_infDist_closedBall_of_isBounded hS.isBounded dec)).trans_lt
          (hle.trans_lt (hpt x₀ hx₀))

/-- `Metric.thickening` characterization of `decoderWidth S n l < c` on compact `S` (`0 < c`). -/
theorem decoderWidth_lt_iff_subset_thickening_of_isCompact [Nonempty X] {S : Set X} (hS :
    IsCompact S) {c : ℝ} (hc : 0 < c) : decoderWidth S n l < c ↔ ∃ dec : EuclideanSpace ℝ (Fin n)
    → X, LipschitzWith l dec ∧ S ⊆ Metric.thickening c (dec '' Metric.closedBall 0 1) := by
  simp_rw [Metric.thickening_eq_biUnion_ball, decoderWidth_lt_iff_of_isCompact hS hc]
end DecoderWidthCompactnessPseudo

section DecoderWidthCompactnessMetric
variable {X : Type*} [MetricSpace X]
/-- In a metric space, continuous `dec` on bounded `S` has zero error iff `S ⊆ dec '' B_n`. -/
theorem worstDecoderError_eq_zero_iff {n : ℕ} {S : Set X} (hS : Bornology.IsBounded S) {dec :
    EuclideanSpace ℝ (Fin n) → X} (hdec : Continuous dec) : worstDecoderError S dec = 0 ↔ S ⊆ dec
    '' Metric.closedBall 0 1 := by
  refine ⟨fun h0 x hx ↦ ?_, worstDecoderError_eq_zero_of_subset⟩
  have hbdd := bddAbove_image_infDist_closedBall_of_isBounded hS dec
  have hinf : Metric.infDist x (dec '' Metric.closedBall 0 1) = 0 :=
    le_antisymm ((infDist_le_worstDecoderError hbdd hx).trans_eq h0) Metric.infDist_nonneg
  obtain ⟨z, hz, hdist⟩ := exists_mem_closedBall_dist_eq_infDist hdec x
  exact ⟨z, hz, (dist_eq_zero.mp (hdist.trans hinf)).symm⟩

/-- Achieved zero `l`-Lipschitz decoder error on bounded `S` is equivalent to unit-ball covering. -/
theorem exists_lipschitzWith_worstDecoderError_eq_zero_iff {S : Set X} (hS : Bornology.IsBounded
    S) (n : ℕ) (l : ℝ≥0) : (∃ dec : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec ∧
    worstDecoderError S dec = 0) ↔ ∃ dec : EuclideanSpace ℝ (Fin n) → X, LipschitzWith l dec ∧ S ⊆
    dec '' Metric.closedBall 0 1 :=
  exists_congr fun _ ↦ and_congr_right fun hdec ↦ worstDecoderError_eq_zero_iff hS hdec.continuous
end DecoderWidthCompactnessMetric

/-! ### Comparison Hierarchy and Main Decoder-vs-Stable-Manifold Theorem -/

section WidthHierarchy
/-- On bounded subsets, `manifoldWidth S n ≤ stableManifoldWidth S n l` for all `l : ℝ≥0`. -/
theorem manifoldWidth_le_stableManifoldWidth {X : Type*} [PseudoMetricSpace X] [Nonempty X] {S :
    Set X} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) : manifoldWidth S n ≤
    stableManifoldWidth S n l := (le_stableManifoldWidth_iff hS).mpr fun _ _ henc hdec ↦
    manifoldWidth_le_worstReconError henc.continuous hdec.continuous
      (bddAbove_image_dist_comp_of_lipschitz hS henc hdec)

/-- In a real inner product space, for bounded `S`, `n : ℕ`, and `1 ≤ l`,
`stableManifoldWidth S n l ≤ kolmogorovWidth ℝ S n`. -/
theorem stableManifoldWidth_le_kolmogorovWidth {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) {l : ℝ≥0} (hl : 1 ≤
    l) : stableManifoldWidth S n l ≤ kolmogorovWidth ℝ S n := by
  refine (le_kolmogorovWidth_iff hS).mpr fun V hV ↦ ?_
  have : FiniteDimensional ℝ V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have hd : Module.finrank ℝ V ≤ n := by
    rw [← Module.finrank_eq_rank] at hV; exact Nat.cast_le.mp hV
  let b := stdOrthonormalBasis ℝ V
  let projV : E → V := fun x ↦ ⟨V.starProjection x, V.starProjection_apply_mem x⟩
  let enc : E → EuclideanSpace ℝ (Fin n) := piLpPad n ∘ b.repr ∘ projV
  let dec : EuclideanSpace ℝ (Fin n) → E := Subtype.val ∘ b.repr.symm ∘ piLpTruncate hd
  have hproj_lip : LipschitzWith 1 projV := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
    exact V.norm_starProjection_apply_le (x - y)
  have henc1 : LipschitzWith 1 enc := by
    have h1 : LipschitzWith 1 (b.repr ∘ projV) := by
      simpa [one_mul] using b.repr.toLinearIsometry.lipschitzWith.comp hproj_lip
    simpa [enc, one_mul] using (lipschitzWith_one_piLpPad hd).comp h1
  have hdec1 : LipschitzWith 1 dec := by
    have h1 : LipschitzWith 1 (Subtype.val ∘ b.repr.symm) := by
      simpa [one_mul] using
        V.subtypeₗᵢ.lipschitzWith.comp b.repr.symm.toLinearIsometry.lipschitzWith
    simpa [dec, one_mul, Function.comp_assoc] using h1.comp (lipschitzWith_one_piLpTruncate hd)
  have henc : LipschitzWith l enc := henc1.weaken hl
  have hdec : LipschitzWith l dec := hdec1.weaken hl
  have hcomp : ∀ x : E, dec (enc x) = V.starProjection x := fun x ↦ by
    simp [enc, dec, projV, piLpTruncate_piLpPad]
  have herr : worstReconError S enc dec = worstApproxError S V := by
    rw [worstReconError_eq_sSup_norm_sub, worstApproxError_eq_sSup_norm_sub_starProjection]
    simp_rw [hcomp]
  exact (stableManifoldWidth_le_worstReconError henc hdec
      (bddAbove_image_dist_comp_of_lipschitz hS henc hdec)).trans_eq herr

/-- In a real inner product space, `manifoldWidth S n ≤ kolmogorovWidth ℝ S n` on bounded `S`. -/
theorem manifoldWidth_le_kolmogorovWidth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ
    E] {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) : manifoldWidth S n ≤ kolmogorovWidth ℝ S
    n := (manifoldWidth_le_stableManifoldWidth hS n 1).trans
    (stableManifoldWidth_le_kolmogorovWidth hS n le_rfl)

/-- **Decoder width vs stable manifold width (explicit radius bound)**: if `∀ u ∈ S, ‖u‖ ≤ R`,
then `decoderWidth S n (l ^ 2 * R) ≤ stableManifoldWidth S n l`. -/
theorem decoderWidth_le_stableManifoldWidth_of_forall_norm_le {E : Type*} [SeminormedAddCommGroup
    E] {S : Set E} {R : ℝ≥0} (hR : ∀ u ∈ S, ‖u‖ ≤ R) (n : ℕ) (l : ℝ≥0) :
    decoderWidth S n (l ^ 2 * R) ≤ stableManifoldWidth S n l := by
  have hS : Bornology.IsBounded S :=
    (Metric.isBounded_closedBall (x := (0 : E)) (r := R)).subset fun u hu ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hR u hu
  refine (le_stableManifoldWidth_iff hS).mpr fun enc dec henc hdec ↦ ?_
  have hbdd := bddAbove_image_dist_comp_of_lipschitz hS henc hdec
  set c : ℝ≥0 := l * R
  have hdist_le : ∀ u ∈ S, dist (enc u) (enc 0) ≤ c := fun u hu ↦ by
    calc
      dist (enc u) (enc 0) ≤ (l : ℝ) * dist u 0 := henc.dist_le_mul u 0
      _ = (l : ℝ) * ‖u‖ := by rw [dist_zero_right]
      _ ≤ (l : ℝ) * (R : ℝ) := mul_le_mul_of_nonneg_left (hR u hu) l.coe_nonneg
      _ = (c : ℝ) := by simp [c]
  by_cases hc : c = 0
  · let decBar : EuclideanSpace ℝ (Fin n) → E := fun _ ↦ dec (enc 0)
    have hdecBar : LipschitzWith (l ^ 2 * R) decBar :=
      (LipschitzWith.const (dec (enc 0))).weaken (zero_le : 0 ≤ l ^ 2 * R)
    refine decoderWidth_le_of_forall_infDist_le hdecBar (worstReconError_nonneg S enc dec)
      fun u hu ↦ ?_
    have hdist0 : dist (enc u) (enc 0) ≤ 0 := by simpa [hc] using hdist_le u hu
    have hmem : dec (enc u) ∈ decBar '' Metric.closedBall 0 1 :=
      ⟨0, Metric.mem_closedBall_self zero_le_one, by simp [decBar, dist_le_zero.mp hdist0]⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans (dist_le_worstReconError hbdd hu)
  · have hcpos : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦ (c : ℝ) • z + enc 0
    have hg : LipschitzWith c g := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
      have hsub : g z₁ - g z₂ = (c : ℝ) • (z₁ - z₂) := by simp [g, smul_sub]
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hcpos.le]
    let decBar : EuclideanSpace ℝ (Fin n) → E := dec ∘ g
    have hdecBar : LipschitzWith (l ^ 2 * R) decBar :=
      (show l * c = l ^ 2 * R by ext; simp [c]; ring) ▸ hdec.comp hg
    refine decoderWidth_le_of_forall_infDist_le hdecBar (worstReconError_nonneg S enc dec)
      fun u hu ↦ ?_
    let zBar : EuclideanSpace ℝ (Fin n) := (c : ℝ)⁻¹ • (enc u - enc 0)
    have hzBar : zBar ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv,
        Real.norm_of_nonneg hcpos.le, ← dist_eq_norm]
      exact (inv_mul_le_iff₀ hcpos).mpr (by simpa using hdist_le u hu)
    have hmem : dec (enc u) ∈ decBar '' Metric.closedBall 0 1 :=
      ⟨zBar, hzBar, by simp [decBar, g, zBar, smul_inv_smul₀ hcpos.ne']⟩
    exact (Metric.infDist_le_dist_of_mem hmem).trans (dist_le_worstReconError hbdd hu)

/-- **Decoder width vs stable manifold width**: on any bounded subset `S` of a seminormed additive
commutative group,
`decoderWidth S n (l ^ 2 * Real.toNNReal (sSup (norm '' S))) ≤ stableManifoldWidth S n l`. -/
theorem decoderWidth_le_stableManifoldWidth {E : Type*} [SeminormedAddCommGroup E]
    {S : Set E} (hS : Bornology.IsBounded S) (n : ℕ) (l : ℝ≥0) : decoderWidth S n (l ^ 2 *
    Real.toNNReal (sSup (norm '' S))) ≤ stableManifoldWidth S n l := by
  obtain ⟨C, hC⟩ := hS.subset_closedBall (0 : E)
  have hbdd_norm : BddAbove (norm '' S) :=
    ⟨C, by rintro _ ⟨u, hu, rfl⟩; simpa [Metric.mem_closedBall, dist_zero_right] using hC hu⟩
  exact decoderWidth_le_stableManifoldWidth_of_forall_norm_le
    (fun u hu ↦ (le_csSup hbdd_norm ⟨u, hu, rfl⟩).trans (Real.le_coe_toNNReal _)) n l
end WidthHierarchy

/-! ### Planar Parabolic Arc Separation Witness in `EuclideanSpace ℝ (Fin 2)` -/

section ParabolicArcWitness
/-- The compact planar parabolic arc `{(t, t ^ 2) | t ∈ [-1, 1]}` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def parabolicArc : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun t : ℝ ↦ WithLp.toLp 2 ![t, t ^ 2]) '' Set.Icc (-1) 1

theorem parabolicArc_def : parabolicArc = (fun t : ℝ ↦ WithLp.toLp 2 ![t, t ^ 2]) '' Set.Icc (-1)
    1 := rfl

/-- The planar parabolic arc `Metric.parabolicArc` is compact. -/
theorem isCompact_parabolicArc : IsCompact parabolicArc := by
  refine isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
  fin_cases i <;> dsimp <;> fun_prop

private def clampUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

private lemma clampUnit_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : clampUnit t = t :=
    by rw [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

private lemma abs_clampUnit_le_one (t : ℝ) : |clampUnit t| ≤ 1 :=
  abs_le.mpr ⟨le_max_left (-1) (min 1 t), max_le (by norm_num) (min_le_left 1 t)⟩

private lemma lipschitzWith_one_clampUnit : LipschitzWith 1 clampUnit :=
  (LipschitzWith.id.const_min 1).const_max (-1)

private noncomputable def parabolicDecoder (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin
    2) := WithLp.toLp 2 ![clampUnit (z 0), (clampUnit (z 0)) ^ 2]

private lemma lipschitzWith_three_parabolicDecoder : LipschitzWith 3 parabolicDecoder := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  set s₁ : ℝ := clampUnit (z₁ 0); set s₂ : ℝ := clampUnit (z₂ 0)
  have hs_diff : |s₁ - s₂| ≤ dist z₁ z₂ := by
    have h1 : |s₁ - s₂| ≤ |z₁ 0 - z₂ 0| := by
      simpa [Real.dist_eq] using lipschitzWith_one_clampUnit.dist_le_mul (z₁ 0) (z₂ 0)
    have hsq : ‖z₁ 0 - z₂ 0‖ ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp
    exact h1.trans (by simpa [dist_eq_norm, Real.norm_eq_abs] using
      nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (z₁ - z₂)) (by simpa [sq] using hsq))
  have hs_sum : (s₁ + s₂) ^ 2 ≤ 4 := by
    obtain ⟨h1, h2⟩ := abs_le.mp ((abs_add_le s₁ s₂).trans
      (add_le_add (abs_clampUnit_le_one _) (abs_clampUnit_le_one _)))
    nlinarith
  have hnorm_sq : ‖parabolicDecoder z₁ - parabolicDecoder z₂‖ ^ 2 ≤ (3 * dist z₁ z₂) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [parabolicDecoder, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hfac : (s₁ - s₂) ^ 2 + (s₁ ^ 2 - s₂ ^ 2) ^ 2 = (s₁ - s₂) ^ 2 * (1 + (s₁ + s₂) ^ 2) := by
      ring
    have hdist_sq : (s₁ - s₂) ^ 2 ≤ dist z₁ z₂ ^ 2 := by
      simpa [sq, sq_abs] using mul_self_le_mul_self (abs_nonneg _) hs_diff
    change (s₁ - s₂) ^ 2 + (s₁ ^ 2 - s₂ ^ 2) ^ 2 ≤ (3 * dist z₁ z₂) ^ 2
    nlinarith [sq_nonneg (s₁ - s₂)]
  rw [dist_eq_norm]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hnorm_sq)

/-- The planar parabolic arc has vanishing $(1, 3)$-decoder width. -/
theorem decoderWidth_parabolicArc_one_three : decoderWidth parabolicArc 1 3 = 0 := by
  refine decoderWidth_eq_zero_of_subset lipschitzWith_three_parabolicDecoder ?_
  rintro _ ⟨t, ht, rfl⟩
  let z : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![t]
  have hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [z, Fin.sum_univ_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      nlinarith [ht.1, ht.2]
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa [sq] using hsq)
  exact ⟨z, hz, by ext i; fin_cases i <;> simp [parabolicDecoder, z, clampUnit_eq_of_mem_Icc ht]⟩

/-- The planar parabolic arc has vanishing $(1, 3)$-stable manifold width. -/
theorem stableManifoldWidth_parabolicArc_one_three : stableManifoldWidth parabolicArc 1 3 = 0 :=
    by
  let enc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ WithLp.toLp 2 ![x 0]
  have henc1 : LipschitzWith 1 enc := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖enc x - enc y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Fin.sum_univ_two]
      simp only [enc, WithLp.ofLp_sub, Pi.sub_apply, Matrix.cons_val_fin_one]
      linarith [sq_nonneg ‖x 1 - y 1‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg (x - y)) (by simpa [sq] using hsq)
  refine stableManifoldWidth_eq_zero_of_eqOn (henc1.weaken (by norm_num))
    lipschitzWith_three_parabolicDecoder ?_
  rintro _ ⟨t, ht, rfl⟩; ext i; fin_cases i <;>
    simp [enc, parabolicDecoder, clampUnit_eq_of_mem_Icc ht]

/-- The planar parabolic arc has vanishing continuous manifold $1$-width. -/
theorem manifoldWidth_parabolicArc_one : manifoldWidth parabolicArc 1 = 0 :=
  le_antisymm ((manifoldWidth_le_stableManifoldWidth isCompact_parabolicArc.isBounded 1 3).trans_eq
    stableManifoldWidth_parabolicArc_one_three) (manifoldWidth_nonneg parabolicArc 1)

/-- The planar parabolic arc has linear Kolmogorov $1$-width equal to `1`. -/
theorem kolmogorovWidth_parabolicArc_one : kolmogorovWidth ℝ parabolicArc 1 = 1 := by
  have hbdd : Bornology.IsBounded parabolicArc := isCompact_parabolicArc.isBounded
  refine le_antisymm ?_ ((le_kolmogorovWidth_iff hbdd).mpr fun V hV ↦ ?_)
  · let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
    have hV₀ : Module.rank ℝ V₀ ≤ 1 := by
      simpa [V₀] using (rank_span_le (R := ℝ) ({e₀} : Set (EuclideanSpace ℝ (Fin 2))))
    refine kolmogorovWidth_le_of_forall_infDist_le hV₀ zero_le_one ?_
    rintro _ ⟨t, ht, rfl⟩
    have hmem : t • e₀ ∈ (V₀ : Set (EuclideanSpace ℝ (Fin 2))) :=
      V₀.smul_mem t (Submodule.subset_span (Set.mem_singleton e₀))
    refine (Metric.infDist_le_dist_of_mem hmem).trans ?_; rw [dist_eq_norm]
    have hsq : ‖WithLp.toLp 2 ![t, t ^ 2] - t • e₀‖ ^ 2 ≤ 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [e₀, WithLp.ofLp_sub, Pi.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
        sq_abs]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      nlinarith [sq_nonneg (t ^ 2)]
    exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa [sq] using hsq)
  · have hfinV : Module.finrank ℝ V ≤ 1 := by
      rw [← Module.finrank_eq_rank] at hV; exact Nat.cast_le.mp hV
    have hsum := Submodule.finrank_add_finrank_orthogonal V; rw [finrank_euclideanSpace_fin] at hsum
    have : Nontrivial Vᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Vᗮ)
    obtain ⟨w, hw0⟩ := exists_ne (0 : Vᗮ)
    let wE : EuclideanSpace ℝ (Fin 2) := w
    have hwnorm : ‖wE‖ ≠ 0 := norm_ne_zero_iff.mpr (Submodule.coe_eq_zero.not.mpr hw0)
    let u : EuclideanSpace ℝ (Fin 2) := ‖wE‖⁻¹ • wE
    have hu_mem : u ∈ Vᗮ := Vᗮ.smul_mem _ w.property
    have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hwnorm]
    have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have h := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin 2 ↦ ℝ) u
      rw [hu_norm, one_pow, Fin.sum_univ_two] at h; simpa [Real.norm_eq_abs, sq_abs] using h.symm
    have hinner_le : ∀ x : EuclideanSpace ℝ (Fin 2),
        |inner ℝ u x| ≤ Metric.infDist x (V : Set (EuclideanSpace ℝ (Fin 2))) := fun x ↦ by
      refine (Metric.le_infDist ⟨0, V.zero_mem⟩).mpr fun v hv ↦ ?_
      have horth : inner ℝ u v = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal V u).mp hu_mem v hv
      calc
        |inner ℝ u x| = |inner ℝ u (x - v)| := by rw [inner_sub_right, horth, sub_zero]
        _ ≤ ‖u‖ * ‖x - v‖ := abs_real_inner_le_norm u (x - v)
        _ = dist x v := by rw [hu_norm, one_mul, dist_eq_norm]
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
    have hp₁ : p₁ ∈ parabolicArc := ⟨1, by norm_num, by simp [p₁]⟩
    have hp₂ : p₂ ∈ parabolicArc := ⟨-1, by norm_num, by simp [p₂]⟩
    have hip₁ : inner ℝ u p₁ = u 0 + u 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₁]
    have hip₂ : inner ℝ u p₂ = -u 0 + u 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [p₂]
    have hmax : 1 ≤ |inner ℝ u p₁| ∨ 1 ≤ |inner ℝ u p₂| := by
      by_contra! hlt
      obtain ⟨_, _⟩ := abs_lt.mp (hip₁ ▸ hlt.1); obtain ⟨_, _⟩ := abs_lt.mp (hip₂ ▸ hlt.2)
      nlinarith
    have hbddV := bddAbove_image_infDist_of_isBounded hbdd V
    rcases hmax with h1 | h2
    · exact h1.trans ((hinner_le p₁).trans (infDist_le_worstApproxError hbddV hp₁))
    · exact h2.trans ((hinner_le p₂).trans (infDist_le_worstApproxError hbddV hp₂))

/-- The planar parabolic arc has strictly positive linear Kolmogorov $1$-width. -/
theorem kolmogorovWidth_parabolicArc_one_pos : 0 < kolmogorovWidth ℝ parabolicArc 1 := by
  rw [kolmogorovWidth_parabolicArc_one]; exact zero_lt_one
end ParabolicArcWitness
end Metric

module

public import PaperLib.Dynamics.IteratedFunctionSystem.OpenSetCondition.StoppingWords
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Euclidean Contracting Similarities, Coding Map, Self-Similar Measure, and OSC Overlap

This module extends finite contracting-similarity iterated function systems to
$\mathbb{R}^d = \mathrm{EuclideanSpace}\;\mathbb{R}\;(\mathrm{Fin}\;d)$:
1. **Metric and Euclidean similitudes**: exact word-map distance scaling and injectivity on metric
   spaces, affine linear-isometry characterization $\varphi(x) = r\,g(x) + z$ on $\mathbb{R}^d$,
   affine word compositions, openness of word images, and $d$-dimensional Lebesgue volume scaling.
2. **Open Set Condition equivalence and attractor containment**: equivalence of bounded
   `Dynamics.SatisfiesOSC` with an arbitrary nonempty invariant disjoint open set on $\mathbb{R}^d$,
   and closure containment `Dynamics.attractor_subset_closure_of_mapsTo` on complete metric spaces.
3. **Euclidean symbolic coding map and strong separation**: `Dynamics.euclideanCodingMap`,
   convergence from arbitrary starting points, symbolic equivariance, uniqueness on the attractor,
   continuity, measurability, injectivity and homeomorphic coding under `Dynamics.SatisfiesSSC`,
   and stopping-word attractor covers.
4. **Natural self-similar measure and bounded overlap**: `Dynamics.euclideanSelfSimilarMeasure`,
   probability normalization, attractor support, self-similarity and stopping-word decompositions,
   cylinder lower bounds, and Euclidean Hutchinson bounded overlap under OSC.

## Main declarations

- `Dynamics.IsContractingSimilarity.dist_wordMap_metric`,
  `Dynamics.IsContractingSimilarity.injective_wordMap_metric`,
  `Dynamics.IsContractingSimilarity.linearIsometryEquiv`,
  `Dynamics.IsContractingSimilarity.linearIsometryEquiv_apply`,
  `Dynamics.IsContractingSimilarity.apply_eq_smul_linearIsometryEquiv_add`,
  `Dynamics.IsContractingSimilarity.exists_linearIsometryEquiv`,
  `Dynamics.isContractingSimilarity_iff_exists_linearIsometryEquiv`,
  `Dynamics.IsContractingSimilarity.wordMap_eq_affine`,
  `Dynamics.IsContractingSimilarity.dist_wordMap_euclidean`,
  `Dynamics.IsContractingSimilarity.isOpen_wordMap_image_euclidean`,
  `Dynamics.IsContractingSimilarity.volume_wordMap_image_euclidean`.
- `Dynamics.satisfiesOSC_iff_exists_isOpen_nonempty`, `Dynamics.attractor_subset_closure_of_mapsTo`.
- `Dynamics.euclideanCodingMap`, `Dynamics.euclideanCodingMap_def`,
  `Dynamics.tendsto_wordMap_zero_euclideanCodingMap`, `Dynamics.tendsto_wordMap_euclideanCodingMap`,
  `Dynamics.euclideanCodingMap_seqPrepend`, `Dynamics.euclideanCodingMap_seqAppendWord`,
  `Dynamics.isCodingMap_euclideanCodingMap`, `Dynamics.range_euclideanCodingMap_eq_attractor`,
  `Dynamics.continuous_euclideanCodingMap`, `Dynamics.measurable_euclideanCodingMap`,
  `Dynamics.range_euclideanCodingMap_eq_of_satisfiesSSC`,
  `Dynamics.injective_euclideanCodingMap_of_satisfiesSSC`,
  `Dynamics.isHomeomorph_euclideanCodingMap_of_satisfiesSSC`,
  `Dynamics.iUnion_stoppingWords_image_attractor_euclidean`.
- `Dynamics.euclideanSelfSimilarMeasure`, `Dynamics.euclideanSelfSimilarMeasure_def`,
  `Dynamics.isProbabilityMeasure_euclideanSelfSimilarMeasure`,
  `Dynamics.euclideanSelfSimilarMeasure_attractor_compl`,
  `Dynamics.euclideanSelfSimilarMeasure_eq_sum_map`,
  `Dynamics.euclideanSelfSimilarMeasure_eq_sum_stoppingWords`,
  `Dynamics.euclideanSelfSimilarMeasure_wordMap_image_ge`,
  `Dynamics.exists_bounded_overlap_euclideanOSC`.

## References

* Yongtao Wang, *Tangent measures of self-similar sets satisfying the strong separation
  condition*, arXiv:2603.16467 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Dynamics

/-! ### Section 1: Metric and Euclidean Similitude Structure -/

section MetricWordMap

variable {ι X : Type*} [MetricSpace X] {r : ι → ℝ} {φ : ι → X → X}

/-- Exact distance scaling under finite-word compositions of contracting similarities on any
metric space. -/
theorem IsContractingSimilarity.dist_wordMap_metric
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι) (x y : X) :
    dist (wordMap φ w x) (wordMap φ w y) = wordProd r w * dist x y := by
  induction w with
  | nil => simp
  | cons i t ih =>
    simp only [wordMap_cons, Function.comp_apply, wordProd_cons, (hsim i).dist_eq, ih, mul_assoc]

/-- Finite-word compositions of contracting similarities on any metric space are injective. -/
theorem IsContractingSimilarity.injective_wordMap_metric
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι) :
    Function.Injective (wordMap φ w) := fun x y hxy ↦ dist_eq_zero.mp <|
  (mul_eq_zero.mp (by
    rw [← IsContractingSimilarity.dist_wordMap_metric hsim, hxy, dist_self])).resolve_left
    (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'

end MetricWordMap

section EuclideanSimilitude

variable {d : ℕ} {r : ℝ} {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

private noncomputable def normalizedLinearIsometry (h : IsContractingSimilarity r φ) :
    EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := by
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ r⁻¹ • (φ u - φ 0)
  have hsub : ∀ x y, ‖f x - f y‖ = ‖x - y‖ := fun x y ↦ by
    dsimp [f]; rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr h.pos), ← dist_eq_norm, h.dist_eq, ← mul_assoc,
      inv_mul_cancel₀ h.pos.ne', one_mul, dist_eq_norm]
  have hnorm : ∀ x, ‖f x‖ = ‖x‖ := fun x ↦ by simpa [f] using hsub x 0
  have hinner : ∀ x y, inner ℝ (f x) (f y) = inner ℝ x y := fun x y ↦ by
    have h1 := norm_sub_sq_real (f x) (f y); have h2 := norm_sub_sq_real x y
    rw [hsub, hnorm, hnorm] at h1; linarith
  refine ⟨⟨⟨f, fun x y ↦ ?_⟩, fun c x ↦ ?_⟩, hnorm⟩
  · have hsq : inner ℝ (f (x + y) - (f x + f y)) (f (x + y) - (f x + f y)) = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, hinner]; ring
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq
  · have hsq : inner ℝ (f (c • x) - c • f x) (f (c • x) - c • f x) = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, hinner]; ring
    rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq

/-- The unique orthogonal linear isometry equivalence $g \in O(d)$ associated with a contracting
similarity $\varphi(x) = r\, g(x) + \varphi(0)$ on $\mathbb{R}^d$, given by
$g(x) = r^{-1}(\varphi(x) - \varphi(0))$. -/
noncomputable def IsContractingSimilarity.linearIsometryEquiv (h : IsContractingSimilarity r φ) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  let L := normalizedLinearIsometry h
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨L.injective, LinearMap.injective_iff_surjective.mp L.injective⟩
  { LinearEquiv.ofBijective L.toLinearMap hbij with norm_map' := L.norm_map }

/-- Pointwise evaluation of `Dynamics.IsContractingSimilarity.linearIsometryEquiv`. -/
@[simp, grind =]
lemma IsContractingSimilarity.linearIsometryEquiv_apply (h : IsContractingSimilarity r φ)
    (x : EuclideanSpace ℝ (Fin d)) : h.linearIsometryEquiv x = r⁻¹ • (φ x - φ 0) := by rfl

/-- Affine decomposition $\varphi(x) = r\, g(x) + \varphi(0)$ via
`Dynamics.IsContractingSimilarity.linearIsometryEquiv`. -/
theorem IsContractingSimilarity.apply_eq_smul_linearIsometryEquiv_add
    (h : IsContractingSimilarity r φ) (x : EuclideanSpace ℝ (Fin d)) :
    φ x = r • h.linearIsometryEquiv x + φ 0 := by
  rw [h.linearIsometryEquiv_apply, smul_smul, mul_inv_cancel₀ h.pos.ne', one_smul, sub_add_cancel]

/-- Every contracting similarity on $\mathbb{R}^d$ has the affine orthogonal form
$\varphi(x) = r\, g(x) + z$ for some $g \in O(d)$ and $z \in \mathbb{R}^d$. -/
theorem IsContractingSimilarity.exists_linearIsometryEquiv (h : IsContractingSimilarity r φ) :
    ∃ (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
      (z : EuclideanSpace ℝ (Fin d)), ∀ x, φ x = r • g x + z :=
  ⟨h.linearIsometryEquiv, φ 0, h.apply_eq_smul_linearIsometryEquiv_add⟩

/-- Characterization of contracting similarities on $\mathbb{R}^d$ as affine maps
$x \mapsto r\, g(x) + z$ with $0 < r < 1$ and $g$ a linear isometry equivalence. -/
theorem isContractingSimilarity_iff_exists_linearIsometryEquiv :
    IsContractingSimilarity r φ ↔
      0 < r ∧ r < 1 ∧
        ∃ (g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
          (z : EuclideanSpace ℝ (Fin d)), ∀ x, φ x = r • g x + z := by
  refine ⟨fun h ↦ ⟨h.pos, h.lt_one, h.exists_linearIsometryEquiv⟩, ?_⟩
  rintro ⟨hr0, hr1, g, z, hφ⟩
  refine ⟨hr0, hr1, fun x y ↦ ?_⟩
  rw [hφ x, hφ y, dist_eq_norm, add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr0, g.norm_map, dist_eq_norm]

end EuclideanSimilitude

section EuclideanWordMap

variable {ι : Type*} {d : ℕ} {r : ι → ℝ}
  {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Finite-word compositions of Euclidean contracting similarities have the affine form
$\varphi_w(x) = r_w\, g_w(x) + \varphi_w(0)$ with $g_w \in O(d)$. -/
theorem IsContractingSimilarity.wordMap_eq_affine
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι) :
    ∃ g : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      ∀ x, wordMap φ w x = wordProd r w • g x + wordMap φ w 0 := by
  induction w with
  | nil => exact ⟨LinearIsometryEquiv.refl ℝ _, fun x ↦ by simp⟩
  | cons i t ih =>
    obtain ⟨g₂, hg₂⟩ := ih
    refine ⟨g₂.trans (hsim i).linearIsometryEquiv, fun x ↦ ?_⟩
    simp only [wordMap_cons, Function.comp_apply, wordProd_cons, LinearIsometryEquiv.trans_apply]
    rw [(hsim i).apply_eq_smul_linearIsometryEquiv_add (wordMap φ t x),
      (hsim i).apply_eq_smul_linearIsometryEquiv_add (wordMap φ t 0), hg₂ x, map_add, map_smul,
      smul_add, smul_smul, add_assoc]

/-- Exact distance scaling under finite-word compositions of Euclidean contracting similarities. -/
theorem IsContractingSimilarity.dist_wordMap_euclidean
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι)
    (x y : EuclideanSpace ℝ (Fin d)) :
    dist (wordMap φ w x) (wordMap φ w y) = wordProd r w * dist x y :=
  IsContractingSimilarity.dist_wordMap_metric hsim w x y

/-- Finite-word compositions of Euclidean contracting similarities map open sets to open sets. -/
theorem IsContractingSimilarity.isOpen_wordMap_image_euclidean
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) : IsOpen (wordMap φ w '' U) := by
  obtain ⟨g, hg⟩ := IsContractingSimilarity.wordMap_eq_affine hsim w
  have hrw : wordProd r w ≠ 0 := (wordProd_pos (fun i ↦ (hsim i).pos) w).ne'
  rw [show wordMap φ w = fun x ↦ wordProd r w • g x + wordMap φ w 0 from funext hg]
  exact ((Homeomorph.addRight (wordMap φ w 0)).isOpenMap.comp
    ((Homeomorph.smulOfNeZero (wordProd r w) hrw).isOpenMap.comp g.toHomeomorph.isOpenMap)) U hU

/-- $d$-dimensional Lebesgue volume scaling under finite-word compositions of Euclidean contracting
similarities: $\mathcal{L}^d(\varphi_w(A)) = r_w^d\, \mathcal{L}^d(A)$. -/
theorem IsContractingSimilarity.volume_wordMap_image_euclidean
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι)
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    volume (wordMap φ w '' A) = ENNReal.ofReal ((wordProd r w) ^ d) * volume A := by
  obtain ⟨g, hg⟩ := IsContractingSimilarity.wordMap_eq_affine hsim w
  have himg : wordMap φ w '' A = (fun y ↦ y + wordMap φ w 0) '' (wordProd r w • (g '' A)) := by
    ext y; simp only [mem_image, mem_smul_set]
    exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨wordProd r w • g x, ⟨g x, ⟨x, hx, rfl⟩, rfl⟩, (hg x).symm.trans h⟩,
      fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, h⟩ ↦ ⟨x, hx, (hg x).trans h⟩⟩
  have hvol_g : volume (g '' A) = volume A := by
    have hpre : g '' A = ⇑g.symm.toMeasurableEquiv ⁻¹' A := g.toEquiv.image_eq_preimage_symm A
    rw [hpre, ← g.symm.toMeasurableEquiv.map_apply, LinearIsometryEquiv.coe_toMeasurableEquiv,
      g.symm.measurePreserving.map_eq]
  rw [himg, image_add_right, measure_preimage_add_right,
    Measure.addHaar_smul_of_nonneg volume (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w),
    finrank_euclideanSpace_fin, hvol_g]

end EuclideanWordMap

/-! ### Section 2: Open Set Condition Equivalence and Attractor Containment -/

section OSCEquivalence

/-- For a finite family of Euclidean contracting similarities, the bounded Open Set Condition
`Dynamics.SatisfiesOSC` is equivalent to the existence of an arbitrary (not necessarily bounded)
nonempty open set $U$ with $\varphi_i(U) \subseteq U$ and pairwise disjoint images
$\varphi_i(U)$. -/
theorem satisfiesOSC_iff_exists_isOpen_nonempty {ι : Type*} [Finite ι] {d : ℕ} {r : ι → ℝ}
    {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) :
    SatisfiesOSC φ ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin d)), IsOpen U ∧ U.Nonempty ∧
        (∀ i : ι, φ i '' U ⊆ U) ∧ Pairwise (fun i j ↦ Disjoint (φ i '' U) (φ j '' U)) := by
  refine ⟨fun ⟨U, h1, _, h3, h4, h5⟩ ↦ ⟨U, h1, h3, h4, h5⟩, ?_⟩
  rintro ⟨U, hU_open, ⟨x₀, hx₀⟩, hU_sub, hU_disj⟩
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨U ∩ ball 0 (‖x₀‖ + 1), hU_open.inter isOpen_ball,
      isBounded_ball.subset inter_subset_right, ⟨x₀, hx₀, by simp [mem_ball]⟩,
      fun i ↦ (IsEmpty.false i).elim, fun i ↦ (IsEmpty.false i).elim⟩
  · let rmax := Finset.univ.sup' Finset.univ_nonempty r
    have h1m : 0 < 1 - rmax := sub_pos.mpr (sup_r_lt_one fun i ↦ (hsim i).lt_one)
    let C := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖φ i 0‖
    let R := max (‖x₀‖ + 1) (C / (1 - rmax) + 1)
    have hx₀_ball : x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin d)) R := by
      rw [mem_ball, dist_zero_right]; exact (lt_add_one ‖x₀‖).trans_le (le_max_left _ _)
    have hR_pos : 0 < R := (norm_nonneg x₀).trans_lt (mem_ball_zero_iff.mp hx₀_ball)
    refine ⟨U ∩ ball 0 R, hU_open.inter isOpen_ball, isBounded_ball.subset inter_subset_right,
      ⟨x₀, hx₀, hx₀_ball⟩, fun i ↦ ?_, fun i j hij ↦
        (hU_disj hij).mono (image_mono inter_subset_left) (image_mono inter_subset_left)⟩
    rintro _ ⟨y, ⟨hyU, hyB⟩, rfl⟩
    refine ⟨hU_sub i ⟨y, hyU, rfl⟩, ?_⟩
    rw [mem_ball, dist_zero_right] at hyB ⊢
    have hstep : ‖φ i y‖ ≤ r i * ‖y‖ + ‖φ i 0‖ := by
      have htri := norm_add_le (φ i y - φ i 0) (φ i 0)
      rwa [sub_add_cancel, ← dist_eq_norm, (hsim i).dist_eq, dist_zero_right] at htri
    have hmul : r i * ‖y‖ < rmax * R :=
      (mul_lt_mul_of_pos_left hyB (hsim i).pos).trans_le
        (mul_le_mul_of_nonneg_right (Finset.le_sup' r (Finset.mem_univ i)) hR_pos.le)
    have hCR : C < (1 - rmax) * R := by
      have h := mul_le_mul_of_nonneg_left (le_max_right (‖x₀‖ + 1) (C / (1 - rmax) + 1)) h1m.le
      rw [mul_add, mul_div_cancel₀ _ h1m.ne', mul_one] at h; linarith
    have hCi : ‖φ i 0‖ ≤ C := Finset.le_sup' (fun j ↦ ‖φ j 0‖) (Finset.mem_univ i)
    linarith

/-- If a nonempty subset $U$ of a complete metric space $X$ is forward invariant under every branch
of a finite contracting-similarity IFS, then its attractor is contained in $\overline{U}$. -/
theorem attractor_subset_closure_of_mapsTo {ι X : Type*} [Fintype ι] [Nonempty ι] [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {r : ι → ℝ} {φ : ι → X → X}
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) {U : Set X} (hU_ne : U.Nonempty)
    (hU_sub : ∀ i : ι, φ i '' U ⊆ U) :
    ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor : Set X) ⊆ closure U := by
  rw [IsHyperbolicIFSWith.attractor_eq]
  refine attractor_subset_of_mapsTo (isHyperbolicIFS_of_isContractingSimilarity hsim)
    isClosed_closure hU_ne.closure fun i ↦ mapsTo_iff_image_subset.mpr <|
      (image_closure_subset_closure_image (hsim i).continuous).trans (closure_mono (hU_sub i))

end OSCEquivalence

/-! ### Section 3: Euclidean Symbolic Coding Map and Strong Separation -/

section EuclideanCoding

variable {ι : Type*} {d : ℕ} {r : ι → ℝ}
  {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- Symbolic coding map $\pi_\varphi(\omega) = \lim_{n \to \infty} \varphi_{[\omega]_n}(0)$
for an iterated function system on $\mathbb{R}^d$. -/
noncomputable def euclideanCodingMap
    (φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → ι) :
    EuclideanSpace ℝ (Fin d) :=
  Filter.limUnder Filter.atTop fun n : ℕ ↦ wordMap φ (seqRestrict ω n) 0

/-- Definitional unfolding of `Dynamics.euclideanCodingMap`. -/
lemma euclideanCodingMap_def
    (φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (ω : ℕ → ι) :
    euclideanCodingMap φ ω =
      Filter.limUnder Filter.atTop fun n : ℕ ↦ wordMap φ (seqRestrict ω n) 0 := by rfl

/-- Finite-word iterates $\varphi_{[\omega]_n}(0)$ converge to `Dynamics.euclideanCodingMap φ ω`. -/
theorem tendsto_wordMap_zero_euclideanCodingMap [Finite ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ wordMap φ (seqRestrict ω n) 0) atTop (𝓝 (euclideanCodingMap φ ω)) := by
  rw [euclideanCodingMap_def]; refine tendsto_nhds_limUnder ?_; cases nonempty_fintype ι
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  let C := Finset.univ.sup' Finset.univ_nonempty fun i ↦ dist (φ i 0) 0
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric ρ C
    (sup_r_lt_one fun i ↦ (hsim i).lt_one) fun n ↦ ?_)
  rw [seqRestrict_succ_append, wordMap_append, Function.comp_apply, wordMap_singleton,
    IsContractingSimilarity.dist_wordMap_euclidean hsim]
  have hp := (wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le) (seqRestrict ω n)).trans_eq
    (by rw [length_seqRestrict])
  have hd : dist (0 : EuclideanSpace ℝ (Fin d)) (φ (ω n) 0) ≤ C := by
    rw [dist_comm]; exact Finset.le_sup' (fun i ↦ dist (φ i 0) 0) (Finset.mem_univ _)
  exact (mul_le_mul hp hd dist_nonneg (pow_nonneg ((hsim (Classical.arbitrary ι)).pos.le.trans
    (Finset.le_sup' r (Finset.mem_univ _))) n)).trans_eq (mul_comm _ _)

/-- For any starting point $x_0 \in \mathbb{R}^d$, the iterates $\varphi_{[\omega]_n}(x_0)$
converge to `Dynamics.euclideanCodingMap φ ω`. -/
theorem tendsto_wordMap_euclideanCodingMap [Finite ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    (ω : ℕ → ι) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ wordMap φ (seqRestrict ω n) x₀) atTop (𝓝 (euclideanCodingMap φ ω)) := by
  cases nonempty_fintype ι
  let ρ := Finset.univ.sup' Finset.univ_nonempty r
  have hρ0 : 0 ≤ ρ := (hsim (Classical.arbitrary ι)).pos.le.trans
    (Finset.le_sup' r (Finset.mem_univ _))
  have h1 : Tendsto (fun n ↦ dist (wordMap φ (seqRestrict ω n) x₀)
      (wordMap φ (seqRestrict ω n) 0)) atTop (𝓝 0) := by
    simp_rw [IsContractingSimilarity.dist_wordMap_euclidean hsim]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
        (sup_r_lt_one fun i ↦ (hsim i).lt_one)).mul_const (dist x₀ 0))
      (fun _ ↦ mul_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) _) dist_nonneg)
      fun n ↦ mul_le_mul_of_nonneg_right ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le)
        (seqRestrict ω n)).trans_eq (by rw [length_seqRestrict])) dist_nonneg
  exact tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (by simpa using h1.add (tendsto_iff_dist_tendsto_zero.mp
      (tendsto_wordMap_zero_euclideanCodingMap hsim ω)))
    (fun _ ↦ dist_nonneg) fun n ↦ dist_triangle _ _ _

/-- Symbolic prepend equivariance: $\pi_\varphi(i\omega) = \varphi_i(\pi_\varphi(\omega))$. -/
theorem euclideanCodingMap_seqPrepend [Finite ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (i : ι) (ω : ℕ → ι) :
    euclideanCodingMap φ (seqPrepend i ω) = φ i (euclideanCodingMap φ ω) := by
  have h1 := ((hsim i).continuous.tendsto _).comp (tendsto_wordMap_zero_euclideanCodingMap hsim ω)
  have h2 := (tendsto_wordMap_zero_euclideanCodingMap hsim (seqPrepend i ω)).comp
    (tendsto_add_atTop_nat 1)
  change Tendsto (fun n : ℕ ↦ wordMap φ (seqRestrict (seqPrepend i ω) (n + 1)) 0) atTop _ at h2
  rw [show (fun n : ℕ ↦ wordMap φ (seqRestrict (seqPrepend i ω) (n + 1)) 0) =
      fun n : ℕ ↦ φ i (wordMap φ (seqRestrict ω n) 0) by ext n; simp] at h2
  exact tendsto_nhds_unique h2 h1

/-- Symbolic word equivariance: $\pi_\varphi(w\omega) = \varphi_w(\pi_\varphi(\omega))$. -/
theorem euclideanCodingMap_seqAppendWord [Finite ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (w : Word ι) (ω : ℕ → ι) :
    euclideanCodingMap φ (seqAppendWord w ω) = wordMap φ w (euclideanCodingMap φ ω) := by
  induction w with
  | nil => rfl
  | cons i t ih => simp [euclideanCodingMap_seqPrepend hsim, ih]

/-- Agreement between `Dynamics.euclideanCodingMap φ` and `Dynamics.existsUnique_codingMap`. -/
theorem isCodingMap_euclideanCodingMap [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) :
    IsCodingMap φ ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
      Set (EuclideanSpace ℝ (Fin d))) (euclideanCodingMap φ) := by
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  obtain ⟨π, hπ, _⟩ := existsUnique_codingMap hhyp
  have hEq : euclideanCodingMap φ = π := funext fun ω ↦ by
    let ρ := Finset.univ.sup' Finset.univ_nonempty r
    have hρ0 : 0 ≤ ρ := (hsim (Classical.arbitrary ι)).pos.le.trans
      (Finset.le_sup' r (Finset.mem_univ _))
    let M : ℝ := sSup ((fun y ↦ dist (0 : EuclideanSpace ℝ (Fin d)) y) '' (hhyp.attractor : Set _))
    refine tendsto_nhds_unique (tendsto_wordMap_zero_euclideanCodingMap hsim ω) <|
      tendsto_iff_dist_tendsto_zero.mpr <| tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0
          (sup_r_lt_one fun i ↦ (hsim i).lt_one)).mul_const M) (fun _ ↦ dist_nonneg) fun n ↦ ?_
    rcases hπ.mem_ifsCell_seqRestrict ω n with ⟨y, hyK, hy_eq⟩
    rw [← hy_eq, IsContractingSimilarity.dist_wordMap_euclidean hsim]
    exact mul_le_mul ((wordProd_le_pow_sup (fun i ↦ (hsim i).pos.le)
        (seqRestrict ω n)).trans_eq (by rw [length_seqRestrict]))
      (le_csSup (hhyp.attractor.isCompact.image (continuous_const.dist continuous_id)).bddAbove
        ⟨y, hyK, rfl⟩) dist_nonneg (pow_nonneg hρ0 n)
  exact hEq ▸ hπ

/-- The range of `Dynamics.euclideanCodingMap φ` equals the Hutchinson–Barnsley attractor. -/
theorem range_euclideanCodingMap_eq_attractor [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) :
    Set.range (euclideanCodingMap φ) =
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) :=
  (isCodingMap_euclideanCodingMap hsim).range_eq

/-- Continuity of `Dynamics.euclideanCodingMap` on the discrete product space
$\mathbb{N} \to \iota$. -/
theorem continuous_euclideanCodingMap [Finite ι] [Nonempty ι] [TopologicalSpace ι]
    [DiscreteTopology ι] (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) :
    Continuous (euclideanCodingMap φ) := by
  cases nonempty_fintype ι
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  have hπ := isCodingMap_euclideanCodingMap hsim
  refine continuous_iff_continuousAt.mpr fun ω ↦ Metric.continuousAt_iff'.mpr fun ε hε ↦ ?_
  let ρ : ℝ := (Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0)
  have htend : Tendsto (fun n : ℕ ↦ ρ ^ n *
      Metric.diam (hhyp.attractor : Set (EuclideanSpace ℝ (Fin d)))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg _)
      (NNReal.coe_lt_one.mpr hhyp.lt_one)).mul_const _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  have hω_mem : ω ∈ PiNat.wordCylinder (seqRestrict ω N) := PiNat.mem_wordCylinder_iff.mpr
    fun k hk ↦ (seqRestrict_getElem (by simpa [length_seqRestrict] using hk)).symm
  refine Filter.mem_of_superset ((PiNat.isOpen_wordCylinder _).mem_nhds hω_mem) fun τ hτ ↦ ?_
  have hτ_eq : seqRestrict τ N = seqRestrict ω N := List.ext_getElem (by simp) fun k hk _ ↦ by
    rw [length_seqRestrict] at hk; rw [seqRestrict_getElem hk, seqRestrict_getElem hk]
    exact (PiNat.mem_wordCylinder_iff.mp hτ k (by simpa using hk)).trans (seqRestrict_getElem hk)
  have hdist := Metric.dist_le_diam_of_mem
    (isCompact_ifsCell hhyp.continuous hhyp.attractor.isCompact _).isBounded
    (hτ_eq ▸ hπ.mem_ifsCell_seqRestrict τ N) (hπ.mem_ifsCell_seqRestrict ω N)
  have hdiam := diam_ifsCell_le hhyp hhyp.attractor.isCompact.isBounded (seqRestrict ω N)
  rw [length_seqRestrict] at hdiam; exact (hdist.trans hdiam).trans_lt (hN N le_rfl)

/-- Measurability of `Dynamics.euclideanCodingMap` on the discrete product measurable space. -/
theorem measurable_euclideanCodingMap [Finite ι] [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) :
    Measurable (euclideanCodingMap φ) := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  have _ : BorelSpace ι :=
    ⟨(eq_top_iff.mpr fun s _ ↦ (MeasurableSet.of_discrete (s := s))).trans
      borel_eq_top_of_discrete.symm⟩
  exact (continuous_euclideanCodingMap hsim).measurable

/-- Under the Strong Separation Condition `Dynamics.SatisfiesSSC φ C`, the range of
`Dynamics.euclideanCodingMap φ` coincides with $C$. -/
theorem range_euclideanCodingMap_eq_of_satisfiesSSC [Finite ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hssc : SatisfiesSSC φ C) :
    Set.range (euclideanCodingMap φ) = C := by
  cases nonempty_fintype ι
  have hC_eq : (⟨⟨C, hssc.isCompact⟩, hssc.nonempty⟩ :
      TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin d))) =
      (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor := by
    rw [IsHyperbolicIFSWith.attractor_eq]
    exact eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_of_isContractingSimilarity hsim)
      hssc.iUnion_image_eq
  rw [range_euclideanCodingMap_eq_attractor hsim, ← hC_eq]; rfl

/-- Under `Dynamics.SatisfiesSSC φ C`, the symbolic coding map `Dynamics.euclideanCodingMap φ`
is injective. -/
theorem injective_euclideanCodingMap_of_satisfiesSSC [Finite ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hssc : SatisfiesSSC φ C) :
    Function.Injective (euclideanCodingMap φ) := by
  have hmem : ∀ ω, euclideanCodingMap φ ω ∈ C := fun ω ↦
    (range_euclideanCodingMap_eq_of_satisfiesSSC hsim hssc) ▸ Set.mem_range_self ω
  have hhead : ∀ ω₁ ω₂ : ℕ → ι, euclideanCodingMap φ ω₁ = euclideanCodingMap φ ω₂ →
      ω₁ 0 = ω₂ 0 := fun ω₁ ω₂ heq ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hssc.pairwise_disjoint hne)
      ⟨euclideanCodingMap φ (seqShift ω₁), hmem _, by
        rw [← euclideanCodingMap_seqPrepend hsim, seqPrepend_zero_seqShift]⟩
      ⟨euclideanCodingMap φ (seqShift ω₂), hmem _, by
        rw [← euclideanCodingMap_seqPrepend hsim, seqPrepend_zero_seqShift, ← heq]⟩
  have hcoord : ∀ n : ℕ, ∀ ω₁ ω₂ : ℕ → ι,
      euclideanCodingMap φ ω₁ = euclideanCodingMap φ ω₂ → ω₁ n = ω₂ n := fun n ↦ by
    induction n with
    | zero => exact hhead
    | succ n ih =>
      intro ω₁ ω₂ heq
      have h0 := hhead ω₁ ω₂ heq
      have hinj : Function.Injective (φ (ω₁ 0)) := by
        simpa [wordMap_singleton] using IsContractingSimilarity.injective_wordMap_metric hsim [ω₁ 0]
      exact ih (seqShift ω₁) (seqShift ω₂) <| hinj <| by
        rw [← euclideanCodingMap_seqPrepend hsim, seqPrepend_zero_seqShift, heq, h0,
          ← euclideanCodingMap_seqPrepend hsim, seqPrepend_zero_seqShift]
  exact fun ω₁ ω₂ heq ↦ funext fun n ↦ hcoord n ω₁ ω₂ heq

/-- Under `Dynamics.SatisfiesSSC φ C`, the codomain-restricted symbolic coding map
$(\mathbb{N} \to \iota) \to C$ is a homeomorphism. -/
theorem isHomeomorph_euclideanCodingMap_of_satisfiesSSC [Finite ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {C : Set (EuclideanSpace ℝ (Fin d))} (hssc : SatisfiesSSC φ C) :
    IsHomeomorph (Set.codRestrict (euclideanCodingMap φ) C fun ω ↦
      (range_euclideanCodingMap_eq_of_satisfiesSSC hsim hssc) ▸ Set.mem_range_self ω) := by
  have hbij : Function.Bijective (Set.codRestrict (euclideanCodingMap φ) C fun ω ↦
      (range_euclideanCodingMap_eq_of_satisfiesSSC hsim hssc) ▸ Set.mem_range_self ω) :=
    ⟨fun _ _ h ↦ injective_euclideanCodingMap_of_satisfiesSSC hsim hssc (congrArg Subtype.val h),
      fun ⟨_, hx⟩ ↦ let ⟨ω, hω⟩ := (range_euclideanCodingMap_eq_of_satisfiesSSC hsim hssc) ▸ hx
        ⟨ω, Subtype.ext hω⟩⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    ((continuous_euclideanCodingMap hsim).subtype_mk _)).isHomeomorph

/-- Stopping-word decomposition of the Euclidean attractor:
$K = \bigcup_{w \in \mathcal{W}(u)} \varphi_w(K)$ for every $u \in (0, 1]$. -/
theorem iUnion_stoppingWords_image_attractor_euclidean [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    (⋃ w ∈ stoppingWords r u,
      wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d)))) =
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d))) := by
  refine Subset.antisymm (iUnion₂_subset fun w _ ↦ ?_) fun x hx ↦ ?_
  · rintro _ ⟨y, hy, rfl⟩; rw [← range_euclideanCodingMap_eq_attractor hsim] at hy ⊢
    obtain ⟨ω, rfl⟩ := hy
    exact ⟨seqAppendWord w ω, euclideanCodingMap_seqAppendWord hsim w ω⟩
  · rw [← range_euclideanCodingMap_eq_attractor hsim] at hx; obtain ⟨ω, rfl⟩ := hx
    obtain ⟨w, ⟨hw, hseq⟩, _⟩ := existsUnique_stoppingWords_prefix
      (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) hu ω
    refine mem_iUnion₂.mpr ⟨w, hw, euclideanCodingMap φ (seqShift^[w.length] ω),
      (range_euclideanCodingMap_eq_attractor hsim) ▸ Set.mem_range_self _, ?_⟩
    rw [← euclideanCodingMap_seqAppendWord hsim, ← hseq, length_seqRestrict,
      seqAppendWord_seqRestrict_seqShift]

end EuclideanCoding

/-! ### Section 4: Natural Self-Similar Measure and Euclidean Bounded Overlap -/

section MeasureAndOverlap

variable {ι : Type*} {d : ℕ} {r : ι → ℝ}
  {φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}

/-- The natural self-similar measure $\mu = (\pi_\varphi)_* \mathbb{P}$ on $\mathbb{R}^d$ with
symbolic Bernoulli weights $p_i = r_i^s$. -/
noncomputable def euclideanSelfSimilarMeasure [Fintype ι]
    (φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (s : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let _ : MeasurableSpace ι := ⊤
  (bernoulliSymMeasure fun i ↦ (r i) ^ s).map (euclideanCodingMap φ)

/-- Definitional unfolding of `Dynamics.euclideanSelfSimilarMeasure`. -/
lemma euclideanSelfSimilarMeasure_def [Fintype ι]
    (φ : ι → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (s : ℝ) :
    euclideanSelfSimilarMeasure φ r s =
      let _ : MeasurableSpace ι := ⊤
      (bernoulliSymMeasure fun i ↦ (r i) ^ s).map (euclideanCodingMap φ) := by rfl

/-- `Dynamics.euclideanSelfSimilarMeasure` is a probability measure whenever
$\sum_{i \in \iota} r_i^s = 1$. -/
theorem isProbabilityMeasure_euclideanSelfSimilarMeasure [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) :
    IsProbabilityMeasure (euclideanSelfSimilarMeasure φ r s) := by
  let _ : MeasurableSpace ι := ⊤
  have _ : IsProbabilityMeasure (∑ i : ι, ENNReal.ofReal ((r i) ^ s) • Measure.dirac i) :=
    ⟨by rw [finset_sum_measure_apply]; simp [← ENNReal.ofReal_sum_of_nonneg
      (fun i _ ↦ Real.rpow_nonneg (hsim i).pos.le s), hdim]⟩
  rw [euclideanSelfSimilarMeasure_def,
    Measure.isProbabilityMeasure_map_iff (measurable_euclideanCodingMap hsim).aemeasurable,
    bernoulliSymMeasure_def]
  infer_instance

/-- `Dynamics.euclideanSelfSimilarMeasure` assigns zero mass to the complement of the attractor. -/
theorem euclideanSelfSimilarMeasure_attractor_compl [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (s : ℝ) :
    euclideanSelfSimilarMeasure φ r s
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
  let _ : MeasurableSpace ι := ⊤
  have hcomp := (isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact
  rw [euclideanSelfSimilarMeasure_def,
    Measure.map_apply (measurable_euclideanCodingMap hsim) hcomp.isClosed.measurableSet.compl,
    ← range_euclideanCodingMap_eq_attractor hsim,
    show euclideanCodingMap φ ⁻¹' (Set.range (euclideanCodingMap φ))ᶜ = ∅ by ext ω; simp,
    measure_empty]

private lemma measurable_seqPrepend_eucl [MeasurableSpace ι] (i : ι) :
    Measurable (seqPrepend i : (ℕ → ι) → ℕ → ι) :=
  measurable_pi_iff.mpr fun n ↦ by
    cases n with
    | zero => simp [seqPrepend]
    | succ k => simpa [seqPrepend] using measurable_pi_apply k

private lemma bernoulliSymMeasure_eq_sum_seqPrepend [Fintype ι] [MeasurableSpace ι]
    {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    bernoulliSymMeasure p =
      ∑ i : ι, ENNReal.ofReal (p i) • (bernoulliSymMeasure p).map (seqPrepend i) := by
  classical
  have h1 := bernoulliSymMeasure_eq_sum_wordsOfLength hp0 hp1 1
  have himg : (Finset.univ : Finset ι).image (fun i : ι ↦ ([i] : Word ι)) =
      wordsOfLengthFinset ι 1 := by
    ext w; simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_wordsOfLengthFinset_iff]
    refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ rfl, fun hw ↦ ?_⟩
    cases w with
    | nil => simp at hw
    | cons i t => exact ⟨i, by rw [List.length_eq_zero_iff.mp (Nat.succ.inj hw)]⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).1)] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [wordProd_singleton, show (seqAppendWord ([i] : Word ι) : (ℕ → ι) → ℕ → ι) = seqPrepend i from
    funext fun _ ↦ rfl]

/-- Self-similarity equation $\mu = \sum_{i \in \iota} r_i^s (\varphi_i)_* \mu$ for
`Dynamics.euclideanSelfSimilarMeasure`. -/
theorem euclideanSelfSimilarMeasure_eq_sum_map [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) :
    euclideanSelfSimilarMeasure φ r s =
      ∑ i : ι, ENNReal.ofReal ((r i) ^ s) • (euclideanSelfSimilarMeasure φ r s).map (φ i) := by
  let _ : MeasurableSpace ι := ⊤
  have hmeas : Measurable (euclideanCodingMap φ) := measurable_euclideanCodingMap hsim
  ext A hA
  rw [euclideanSelfSimilarMeasure_def, Measure.map_apply hmeas hA, finset_sum_measure_apply]
  conv_lhs => rw [bernoulliSymMeasure_eq_sum_seqPrepend
    (fun i ↦ Real.rpow_nonneg (hsim i).pos.le s) hdim, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hf : Measurable (φ i) := (hsim i).continuous.measurable
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.map_apply (measurable_seqPrepend_eucl i) (hmeas hA), Measure.map_apply hf hA,
    Measure.map_apply hmeas (hf hA),
    show seqPrepend i ⁻¹' (euclideanCodingMap φ ⁻¹' A) = euclideanCodingMap φ ⁻¹' (φ i ⁻¹' A) by
      ext ω; simp [euclideanCodingMap_seqPrepend hsim i ω]]

/-- Iterated stopping-word self-similarity equation
$\mu = \sum_{w \in \mathcal{W}(u)} r_w^s (\varphi_w)_* \mu$ on $\mathbb{R}^d$. -/
theorem euclideanSelfSimilarMeasure_eq_sum_stoppingWords [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    euclideanSelfSimilarMeasure φ r s =
      ∑ w ∈ stoppingWords r u,
        ENNReal.ofReal ((wordProd r w) ^ s) •
          (euclideanSelfSimilarMeasure φ r s).map (wordMap φ w) := by
  let μ := euclideanSelfSimilarMeasure φ r s
  have _ := isProbabilityMeasure_euclideanSelfSimilarMeasure hsim hdim
  have hμ_eq := euclideanSelfSimilarMeasure_eq_sum_map hsim hdim
  ext A hA
  let F : Word ι → ℝ≥0∞ :=
    fun w ↦ (ENNReal.ofReal ((wordProd r w) ^ s) • μ.map (wordMap φ w)) A
  have hF_fin : ∀ w : Word ι, F w ≠ ⊤ := fun w ↦ by
    dsimp [F]; rw [smul_apply, smul_eq_mul]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne
  have hstep : ∀ v : Word ι, ∑ i : ι, F (v ++ [i]) = F v := fun v ↦ by
    have hv : Measurable (wordMap φ v) :=
      (continuous_wordMap (fun i ↦ (hsim i).continuous) v).measurable
    rw [show F v = ENNReal.ofReal ((wordProd r v) ^ s) *
        (∑ i : ι, ENNReal.ofReal ((r i) ^ s) • μ.map (φ i)) (wordMap φ v ⁻¹' A) by
      dsimp [F]; rw [smul_apply, smul_eq_mul, Measure.map_apply hv hA, ← hμ_eq],
      finset_sum_measure_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [F]
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.map_apply (continuous_wordMap (fun j ↦ (hsim j).continuous) _).measurable hA,
      Measure.map_apply (hsim i).continuous.measurable (hv hA), wordProd_append, wordProd_singleton,
      Real.mul_rpow (wordProd_nonneg (fun j ↦ (hsim j).pos.le) v) (hsim i).pos.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (wordProd_nonneg (fun j ↦ (hsim j).pos.le) v) s),
      mul_assoc, show wordMap φ (v ++ [i]) ⁻¹' A = φ i ⁻¹' (wordMap φ v ⁻¹' A) by
        ext x; simp [wordMap_append]]
  have htel := sum_stoppingPrefixes_telescoping (fun i ↦ (hsim i).pos)
    (fun i ↦ (hsim i).lt_one) hu fun w ↦ (F w).toReal
  have hzero : ∀ v : Word ι, ∑ i : ι, (F (v ++ [i])).toReal - (F v).toReal = 0 := fun v ↦ by
    rw [← ENNReal.toReal_sum (fun i _ ↦ hF_fin _), hstep v, sub_self]
  simp_rw [hzero, Finset.sum_const_zero] at htel
  have hreal : (F []).toReal = (∑ w ∈ stoppingWords r u, F w).toReal := by
    rw [ENNReal.toReal_sum (fun w _ ↦ hF_fin w)]; linarith
  have hsum_fin : ∑ w ∈ stoppingWords r u, F w ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun w _ ↦ lt_top_iff_ne_top.mpr (hF_fin w)).ne
  rw [finset_sum_measure_apply]
  simpa [F, μ] using (ENNReal.toReal_eq_toReal_iff' (hF_fin []) hsum_fin).mp hreal

/-- Cylinder mass lower bound: $\mu(\varphi_w(K)) \ge r_w^s$ for every finite word
$w \in \iota^*$. -/
theorem euclideanSelfSimilarMeasure_wordMap_image_ge [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i))
    {s : ℝ} (hdim : ∑ i : ι, (r i) ^ s = 1) (w : Word ι) :
    ENNReal.ofReal ((wordProd r w) ^ s) ≤
      euclideanSelfSimilarMeasure φ r s
        (wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin d)))) := by
  let _ : MeasurableSpace ι := ⊤
  have hmeas_img : MeasurableSet
      (wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin d)))) :=
    ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor.isCompact.image
      (continuous_wordMap (fun i ↦ (hsim i).continuous) w)).isClosed.measurableSet
  rw [euclideanSelfSimilarMeasure_def, Measure.map_apply (measurable_euclideanCodingMap hsim)
    hmeas_img, wordProd_rpow (fun i ↦ (hsim i).pos.le) s w,
    ← bernoulliSymMeasure_wordCylinder (fun i ↦ Real.rpow_nonneg (hsim i).pos.le s) hdim w]
  refine measure_mono fun ω hω ↦ ?_
  have hseq : seqRestrict ω w.length = w := List.ext_getElem (length_seqRestrict ω w.length)
    fun k hk _ ↦ by
      rw [seqRestrict_getElem (by simpa [length_seqRestrict] using hk)]
      exact PiNat.mem_wordCylinder_iff.mp hω k (by simpa [length_seqRestrict] using hk)
  refine ⟨euclideanCodingMap φ (seqShift^[w.length] ω),
    (range_euclideanCodingMap_eq_attractor hsim) ▸ Set.mem_range_self _, ?_⟩
  rw [← euclideanCodingMap_seqAppendWord hsim, ← hseq, length_seqRestrict,
    seqAppendWord_seqRestrict_seqShift]

private lemma wordMap_image_subset_of_maps_metric {X : Type*} {ψ : ι → X → X} {U : Set X}
    (hsub : ∀ i : ι, ψ i '' U ⊆ U) (w : Word ι) : wordMap ψ w '' U ⊆ U := by
  induction w with
  | nil => simp
  | cons i t ih => rw [wordMap_cons, image_comp]; exact (image_mono ih).trans (hsub i)

private lemma disjoint_wordMap_image_of_not_prefix_metric {X : Type*} [MetricSpace X]
    {ψ : ι → X → X} (hsim : ∀ i, IsContractingSimilarity (r i) (ψ i)) {U : Set X}
    (hsub : ∀ i, ψ i '' U ⊆ U) (hdisj : Pairwise fun i j ↦ Disjoint (ψ i '' U) (ψ j '' U))
    (w₁ w₂ : Word ι) (h1 : ¬ w₁ <+: w₂) (h2 : ¬ w₂ <+: w₁) :
    Disjoint (wordMap ψ w₁ '' U) (wordMap ψ w₂ '' U) := by
  induction w₁ generalizing w₂ with
  | nil => exact absurd List.nil_prefix h1
  | cons i₁ t₁ ih =>
    cases w₂ with
    | nil => exact absurd List.nil_prefix h2
    | cons i₂ t₂ =>
      rw [wordMap_cons, wordMap_cons, image_comp, image_comp]
      by_cases hij : i₁ = i₂
      · subst hij
        have hinj : Function.Injective (ψ i₁) := by
          simpa [wordMap_singleton] using IsContractingSimilarity.injective_wordMap_metric hsim [i₁]
        have hrec := ih t₂ (fun h ↦ h1 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
          (fun h ↦ h2 (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        exact Set.disjoint_left.mpr fun _ ⟨a, ha, hza⟩ ⟨b, hb, hzb⟩ ↦
          Set.disjoint_left.mp hrec ha ((hinj (hza.trans hzb.symm)) ▸ hb)
      · exact (hdisj hij).mono (image_mono (wordMap_image_subset_of_maps_metric hsub t₁))
          (image_mono (wordMap_image_subset_of_maps_metric hsub t₂))

/-- **Euclidean Hutchinson Bounded-Overlap Lemma**: under the Open Set Condition on $\mathbb{R}^d$,
there exists $M \ge 1$ such that for every $u \in (0, 1]$, $x \in \mathbb{R}^d$, and
$0 < \rho \le u$, at most $M$ stopping-word cylinders $\varphi_w(K)$ ($w \in \mathcal{W}(u)$)
intersect the closed ball $\overline{B}(x, \rho)$. -/
theorem exists_bounded_overlap_euclideanOSC [Fintype ι] [Nonempty ι]
    (hsim : ∀ i : ι, IsContractingSimilarity (r i) (φ i)) (hosc : SatisfiesOSC φ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ u ∈ Ioc (0 : ℝ) 1,
      ∀ (x : EuclideanSpace ℝ (Fin d)) (ρ : ℝ), 0 < ρ → ρ ≤ u →
        ∀ [DecidablePred fun w ↦
          (wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x ρ).Nonempty],
        ((stoppingWords r u).filter fun w ↦
          (wordMap φ w '' ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
            Set (EuclideanSpace ℝ (Fin d))) ∩ closedBall x ρ).Nonempty).card ≤ M := by
  obtain ⟨U, hU_open, hU_bdd, hU_ne, hU_sub, hU_disj⟩ := hosc
  let hhyp := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let K : Set (EuclideanSpace ℝ (Fin d)) := (hhyp.attractor : Set _)
  let rmin := Finset.univ.inf' Finset.univ_nonempty r
  have hrmin0 : 0 < rmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ (hsim i).pos
  obtain ⟨R₀, hR₀⟩ := (hU_bdd.union hhyp.attractor.isCompact.isBounded).subset_closedBall 0
  have hR₀_nn : 0 ≤ R₀ :=
    let ⟨_, hy₀⟩ := hU_ne; dist_nonneg.trans (mem_closedBall.mp (hR₀ (Or.inl hy₀)))
  have hU_lt_top : volume U < ⊤ :=
    (measure_mono fun _ hy ↦ hR₀ (Or.inl hy)).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have hU_vol_pos : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_pos volume hU_ne).ne' hU_lt_top.ne
  let R : ℝ := 2 * R₀ + 1
  have hR_pos : 0 < R := by linarith
  let V₁ : ℝ := (volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hV₁_lt_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) < ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (R ^ d * V₁ / (rmin ^ d * (volume U).toReal)))
  refine ⟨M, Nat.one_le_cast.mp ((le_max_left 1 _).trans hM.le), fun u hu x ρ _ hρu _ ↦ ?_⟩
  let W₀ := (stoppingWords r u).filter fun w ↦ (wordMap φ w '' K ∩ closedBall x ρ).Nonempty
  have hcov : ∀ w ∈ W₀, wordMap φ w '' U ⊆ closedBall x (u * R) := by
    rintro w hw _ ⟨y, hyU, rfl⟩
    obtain ⟨z₀, ⟨t, htK, htz₀⟩, hz₀_ball⟩ := (Finset.mem_filter.mp hw).2
    have hwu := (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos)
      (fun i ↦ (hsim i).lt_one) hu (Finset.mem_filter.mp hw).1).2
    have hyt : dist y t ≤ 2 * R₀ := by
      have h1 : dist y 0 ≤ R₀ := mem_closedBall.mp (hR₀ (Or.inl hyU))
      have h2 : dist 0 t ≤ R₀ := by rw [dist_comm]; exact mem_closedBall.mp (hR₀ (Or.inr htK))
      linarith [dist_triangle y 0 t]
    have hdz : dist (wordMap φ w y) z₀ ≤ u * (2 * R₀) := by
      rw [← htz₀, IsContractingSimilarity.dist_wordMap_euclidean hsim]
      exact (mul_le_mul_of_nonneg_left hyt (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w)).trans
        (mul_le_mul_of_nonneg_right hwu (by linarith))
    rw [mem_closedBall] at hz₀_ball ⊢
    calc dist (wordMap φ w y) x ≤ dist (wordMap φ w y) z₀ + dist z₀ x := dist_triangle _ _ _
      _ ≤ u * (2 * R₀) + u := add_le_add hdz (hz₀_ball.trans hρu)
      _ = u * R := by ring
  have hpw : (W₀ : Set (Word ι)).PairwiseDisjoint fun w ↦ wordMap φ w '' U :=
    fun w₁ hw₁ w₂ hw₂ hne ↦ disjoint_wordMap_image_of_not_prefix_metric hsim hU_sub hU_disj w₁ w₂
      (fun hp ↦ hne (stoppingWords_prefixFree (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
        hu (Finset.mem_filter.mp hw₁).1 (Finset.mem_filter.mp hw₂).1 hp))
      (fun hp ↦ hne (stoppingWords_prefixFree (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
        hu (Finset.mem_filter.mp hw₂).1 (Finset.mem_filter.mp hw₁).1 hp).symm)
  have hball_vol : volume (closedBall x (u * R)) =
      ENNReal.ofReal ((u * R) ^ d) * volume (closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    rw [Measure.addHaar_closedBall' volume x (mul_nonneg hu.1.le hR_pos.le),
      finrank_euclideanSpace_fin, ENNReal.ofReal_pow (mul_nonneg hu.1.le hR_pos.le)]
  have hsum_real : (∑ w ∈ W₀, (volume (wordMap φ w '' U)).toReal) ≤ (u * R) ^ d * V₁ := by
    have hsum_le : ∑ w ∈ W₀, volume (wordMap φ w '' U) ≤ volume (closedBall x (u * R)) := by
      rw [← measure_biUnion_finset hpw fun w _ ↦
        (IsContractingSimilarity.isOpen_wordMap_image_euclidean hsim w hU_open).measurableSet]
      exact measure_mono (iUnion₂_subset hcov)
    have hto := ENNReal.toReal_mono (by
      rw [hball_vol]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV₁_lt_top).ne) hsum_le
    rwa [ENNReal.toReal_sum fun w _ ↦ by
        rw [IsContractingSimilarity.volume_wordMap_image_euclidean hsim]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hU_lt_top).ne,
      hball_vol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hu.1.le hR_pos.le) d)] at hto
  have hcard_mul : (W₀.card : ℝ) * (rmin * u) ^ d * (volume U).toReal ≤ (u * R) ^ d * V₁ := calc
    (W₀.card : ℝ) * (rmin * u) ^ d * (volume U).toReal
        = ∑ _ ∈ W₀, (rmin * u) ^ d * (volume U).toReal := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ w ∈ W₀, (volume (wordMap φ w '' U)).toReal := Finset.sum_le_sum fun w hw ↦ by
        rw [IsContractingSimilarity.volume_wordMap_image_euclidean hsim, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) d)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_pos hrmin0 hu.1).le
          (wordProd_stoppingWords_bounds (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)
            hu (Finset.mem_filter.mp hw).1).1.le d) ENNReal.toReal_nonneg
    _ ≤ (u * R) ^ d * V₁ := hsum_real
  have hcancel : (W₀.card : ℝ) * (rmin ^ d * (volume U).toReal) ≤ R ^ d * V₁ := by
    refine le_of_mul_le_mul_right ?_ (pow_pos hu.1 d)
    have h1 : (W₀.card : ℝ) * (rmin ^ d * (volume U).toReal) * u ^ d =
        (W₀.card : ℝ) * (rmin * u) ^ d * (volume U).toReal := by rw [mul_pow]; ring
    have h2 : R ^ d * V₁ * u ^ d = (u * R) ^ d * V₁ := by rw [mul_pow]; ring
    linarith
  exact Nat.cast_le.mp (((le_div_iff₀ (mul_pos (pow_pos hrmin0 d) hU_vol_pos)).mpr hcancel).trans
    ((le_max_right 1 _).trans hM.le))

end MeasureAndOverlap

end Dynamics

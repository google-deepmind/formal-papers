module

public import PaperLib.MeasureTheory.Geometric.MetricDensity
public import PaperLib.MeasureTheory.Geometric.PurelyUnrectifiable

import PaperLib.MeasureTheory.Covering.AsymptoticallyDoubling
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.HausdorffDensity
import TauCeti.MeasureTheory.Function.Coarea.Eilenberg
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Eilenberg Coarea, Openness-to-Bi-Lipschitz, and Layer Openness in Euclidean Space

This module develops the Euclidean openness and coarea-finiteness infrastructure underlying Bate's
Euclidean David theorem:

1. **Eilenberg coarea fiber finiteness**: for a Lipschitz map $f : X \to \mathbb{R}^n$ on $K$ with
   $\mathcal{H}^n(K) < \infty$, almost every fiber $K \cap f^{-1}(\{y\})$ is finite.
2. **Two-set openness-to-bi-Lipschitz and single-sheet extraction**: quantitative openness of
   $f(B(x, r) \cap K_1)$ at density $> 1/2$ yields local bi-Lipschitzness on $K_0 \subseteq K_1$;
   combined with a.e. finite fibers and Lebesgue density, $(3/4)$-openness on $K'$ yields
   single-sheet $(5/8)$-openness.
3. **Density extraction, Radon–Nikodym thresholding, and layer openness**: asymptotic doubling
   extracts compact high-density subsets, Radon–Nikodym thresholding extracts uniform lower bounds
   across $n$ converging measures, and nested compact chaining layers yield quantitative
   $(3/4)$-openness via Vitali covering.

## Main declarations

- `MeasureTheory.eilenberg_coarea_euclidean_zero`,
  `MeasureTheory.ae_finite_preimage_of_lipschitzOnWith`
- `MeasureTheory.not_purelyUnrectifiable_of_openness_density`,
  `MeasureTheory.exists_singleSheet_compact_of_openness`,
  `MeasureTheory.not_purelyUnrectifiable_of_compact_openness`
- `MeasureTheory.exists_compact_density_subset`,
  `MeasureTheory.exists_rnDeriv_threshold_compact`,
  `MeasureTheory.openness_of_compact_layers`

## References

* David Bate, *Characterising rectifiable metric spaces using tangent spaces*, arXiv:2109.12371
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace MeasureTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Part 1: Eilenberg Coarea Fiber Finiteness -/

section EilenbergCoarea

/-- **Eilenberg coarea inequality** into `EuclideanSpace ℝ (Fin n)` for `0`-dimensional Hausdorff
measure on fibers:
`∫⁻ y, μH[0] (K ∩ f ⁻¹' {y}) ∂volume ≤ volume (ball 0 1) * C ^ n * μH[n] K`. -/
theorem eilenberg_coarea_euclidean_zero {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {n : ℕ} {K : Set X} {C : ℝ≥0} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith C f K) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), μH[0] (K ∩ f ⁻¹' {y}) ∂volume ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) * (C : ℝ≥0∞) ^ n * μH[n] K := by
  simpa [finrank_euclideanSpace_fin, add_zero, ENNReal.rpow_natCast] using
    hf.lintegral_hausdorffMeasure_inter_preimage_le
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (t := 0)

/-- If `K` has finite `n`-dimensional Hausdorff measure and `f : X → EuclideanSpace ℝ (Fin n)`
is Lipschitz on `K`, then `K ∩ f ⁻¹' {y}` is finite for `volume`-almost every `y`. -/
theorem ae_finite_preimage_of_lipschitzOnWith {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {n : ℕ} {K : Set X} {C : ℝ≥0} {f : X → EuclideanSpace ℝ (Fin n)}
    (hf : LipschitzOnWith C f K) (hK : μH[n] K < ⊤) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, (K ∩ f ⁻¹' {y}).Finite := by
  have hae := hf.ae_hausdorffMeasure_inter_preimage_lt_top
    (volume : Measure (EuclideanSpace ℝ (Fin n))) (t := 0)
    (by simpa [finrank_euclideanSpace_fin] using hK.ne)
  filter_upwards [hae] with y hy
  rw [TauCeti.hausdorffMeasure_zero_eq_count] at hy
  by_contra hinf
  rw [Measure.count_apply_infinite hinf] at hy
  exact lt_irrefl _ hy

end EilenbergCoarea

/-! ### Part 2: Two-Set Openness-to-Bi-Lipschitz & Single-Sheet Extraction -/

section OpennessToBiLipschitz

private lemma exists_isCompact_subset_pos {X : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.InnerRegularCompactLTTop] {S : Set X} (hS : MeasurableSet S)
    (hS_fin : μ S ≠ ⊤) (hS_pos : 0 < μ S) :
    ∃ K : Set X, K ⊆ S ∧ IsCompact K ∧ 0 < μ K := by
  obtain ⟨K, hKS, hK_comp, hK_lt⟩ := hS.exists_isCompact_lt_add hS_fin
    (ENNReal.div_pos hS_pos.ne' (ENNReal.ofNat_ne_top (n := 2))).ne'
  refine ⟨K, hKS, hK_comp, ?_⟩
  by_contra! hle
  rw [nonpos_iff_eq_zero.mp hle, zero_add] at hK_lt
  exact (ENNReal.half_le_self.trans_lt hK_lt).false

private lemma isCompact_ball_inter_eq_iUnion {X : Type*} [MetricSpace X] (K : Set X) (x : X)
    (r : ℝ) :
    ball x r ∩ K = ⋃ m : ℕ, closedBall x (r - 1 / ((m : ℝ) + 1)) ∩ K := by
  ext z; simp only [mem_inter_iff, mem_ball, mem_iUnion, mem_closedBall]
  refine ⟨fun ⟨hz, hzK⟩ ↦ ?_, fun ⟨m, hz, hzK⟩ ↦ ⟨?_, hzK⟩⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); exact ⟨m, by linarith, hzK⟩
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    linarith

private lemma ball_eq_iUnion_sub {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    ball x r = ⋃ m : ℕ, ball x (r - 1 / ((m : ℝ) + 1)) := by
  ext z; simp only [mem_ball, mem_iUnion]
  refine ⟨fun hz ↦ ?_, fun ⟨m, hz⟩ ↦ hz.trans_le (sub_le_self _ (by positivity))⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hz); exact ⟨m, by linarith⟩

private lemma measurableSet_image_ball_inter {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y}
    (hf : ContinuousOn f K) (x : X) (r : ℝ) :
    MeasurableSet (f '' (ball x r ∩ K)) := by
  rw [isCompact_ball_inter_eq_iUnion K x r, image_iUnion]
  exact MeasurableSet.iUnion fun m ↦ ((hK.inter_left isClosed_closedBall).image_of_continuousOn
    (hf.mono inter_subset_right)).isClosed.measurableSet

private lemma volume_closedBall_euclideanSpace {n : ℕ} (y : EuclideanSpace ℝ (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) :
    volume (closedBall y r) = volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) *
      ENNReal.ofReal (r ^ n) := by
  rw [Measure.addHaar_closedBall_center, EuclideanSpace.volume_closedBall_eq_div_mul 0 hr,
    ENNReal.rpow_natCast, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_pow,
    ENNReal.ofReal_pow hr, ← mul_assoc, ENNReal.div_mul_cancel (by simp) (by simp), mul_comm]

/-- **Two-set Openness-to-Bi-Lipschitz Lemma**: if `K₀ ⊆ K₁` are compact, `f` is
`C_lip`-Lipschitz and injective on `K₁`, `0 < volume (f '' K₀)`, and at every `x ∈ K₀` and
`0 < r < R₀` the image `f '' (ball x r ∩ K₁)` fills strictly more than half of
`ball (f x) (β * r)`, then `f` is bi-Lipschitz on a positive-volume piece of `K₀`, hence
`¬ PurelyUnrectifiable n K₀`. -/
theorem not_purelyUnrectifiable_of_openness_density {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {K₀ K₁ : Set X} (hK₀₁ : K₀ ⊆ K₁)
    (hK₀ : IsCompact K₀) (hK₁ : IsCompact K₁) {f : X → EuclideanSpace ℝ (Fin n)}
    {C_lip : ℝ≥0} (hf : LipschitzOnWith C_lip f K₁) (hinj : K₁.InjOn f)
    (hpos : 0 < volume (f '' K₀)) {β R₀ θ : ℝ} (hβ : 0 < β) (hR₀ : 0 < R₀)
    (hθ : 1 / 2 < θ)
    (hopen : ∀ x ∈ K₀, ∀ r ∈ Ioo (0 : ℝ) R₀,
      ENNReal.ofReal θ * volume (ball (f x) (β * r)) ≤
        volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K₁))) :
    ¬ PurelyUnrectifiable n K₀ := by
  obtain ⟨F, _, hF_fin, hF_cov⟩ := hK₀.elim_finite_subcover_image (fun _ _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self (half_pos hR₀)⟩)
  have hsub_img : f '' K₀ ⊆ ⋃ x ∈ F, f '' (K₀ ∩ ball x (R₀ / 2)) := by
    rintro y ⟨z, hz, rfl⟩; obtain ⟨x, hxF, hzx⟩ := mem_iUnion₂.mp (hF_cov hz)
    exact mem_iUnion₂.mpr ⟨x, hxF, z, ⟨hz, hzx⟩, rfl⟩
  obtain ⟨x₀, _, hx₀_pos⟩ :
      ∃ x₀ ∈ F, 0 < volume (f '' (K₀ ∩ ball x₀ (R₀ / 2))) := by
    by_contra! hzero
    exact hpos.ne' (measure_mono_null hsub_img ((measure_biUnion_null_iff hF_fin.countable).mpr
      fun x hx ↦ nonpos_iff_eq_zero.mp (hzero x hx)))
  let U₀ : Set X := K₀ ∩ ball x₀ (R₀ / 2)
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · intro hpu; rw [purelyUnrectifiable_zero_iff] at hpu
    rw [hpu, image_empty, measure_empty] at hpos; exact lt_irrefl 0 hpos
  · have : Fact (1 ≤ n) := ⟨hn_pos⟩
    have htend : Tendsto (fun d : ℝ ↦ (1 + d) ^ n) (𝓝 (0 : ℝ)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).pow n
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp
      (Metric.tendsto_nhds.mp htend (2 * θ - 1) (by linarith))
    let δ : ℝ := δ₀ / 2; have hδ_pos : 0 < δ := half_pos hδ₀_pos
    have hδ_pow : (1 + δ) ^ n < 2 * θ := by
      have h1 := hδ₀ (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hδ₀_pos)
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
    let c_inv : ℝ := δ * β / 2; have hc_inv_pos : 0 < c_inv := by positivity
    have hanti : ∀ x ∈ U₀, ∀ y ∈ U₀, c_inv * dist x y ≤ dist (f x) (f y) := by
      intro x hxU y hyU; rcases eq_or_ne x y with rfl | hne; · simp
      by_contra! hlt
      let r : ℝ := dist x y / 2; have hr_pos : 0 < r := half_pos (dist_pos.mpr hne)
      have hr_lt : r < R₀ := by
        have htri := dist_triangle x x₀ y; rw [dist_comm x₀ y] at htri
        dsimp [r]; linarith [mem_ball.mp hxU.2, mem_ball.mp hyU.2]
      have hdisj_dom : Disjoint (ball x r ∩ K₁) (ball y r ∩ K₁) :=
        Set.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have := dist_triangle x z y; rw [dist_comm x z] at this
          have h1 := mem_ball.mp hz1.1; have h2 := mem_ball.mp hz2.1
          dsimp [r] at h1 h2; linarith
      have hdisj_img : Disjoint (f '' (ball x r ∩ K₁)) (f '' (ball y r ∩ K₁)) :=
        Set.disjoint_left.mpr fun _ ⟨a, ha, ha_eq⟩ ⟨b, hb, hb_eq⟩ ↦
          Set.disjoint_left.mp hdisj_dom ha (hinj ha.2 hb.2 (ha_eq.trans hb_eq.symm) ▸ hb)
      let A₁ := ball (f x) (β * r) ∩ f '' (ball x r ∩ K₁)
      let A₂ := ball (f y) (β * r) ∩ f '' (ball y r ∩ K₁)
      have hsub_A₁ : A₁ ⊆ ball (f x) ((1 + δ) * (β * r)) := fun z hz ↦
        (mem_ball.mp hz.1).trans_le (le_mul_of_one_le_left (by positivity) (by linarith))
      have hsub_A₂ : A₂ ⊆ ball (f x) ((1 + δ) * (β * r)) := fun z hz ↦ by
        have hzx := dist_triangle z (f y) (f x)
        have hfyx : dist (f y) (f x) < δ * (β * r) := by
          rw [dist_comm]
          have hmul : δ * (β * r) = c_inv * dist x y := by dsimp [c_inv, r]; ring
          exact hlt.trans_eq hmul.symm
        rw [mem_ball]; linarith [mem_ball.mp hz.1]
      have hvol_union :
          volume A₁ + volume A₂ ≤ volume (ball (f x) ((1 + δ) * (β * r))) := by
        have hmeas_img := measurableSet_image_ball_inter hK₁ hf.continuousOn y r
        rw [← measure_union (hdisj_img.mono inter_subset_right inter_subset_right)
          (isOpen_ball.measurableSet.inter hmeas_img)]
        exact measure_mono (union_subset hsub_A₁ hsub_A₂)
      have hA₂_ge : ENNReal.ofReal θ * volume (ball (f x) (β * r)) ≤ volume A₂ := by
        have h := hopen y hyU.1 r ⟨hr_pos, hr_lt⟩
        rwa [Measure.addHaar_ball_center volume (f y) (β * r),
          ← Measure.addHaar_ball_center volume (f x) (β * r)] at h
      have hvol_scale : volume (ball (f x) ((1 + δ) * (β * r))) =
          ENNReal.ofReal ((1 + δ) ^ n) * volume (ball (f x) (β * r)) := by
        simpa [finrank_euclideanSpace_fin, Measure.addHaar_ball_center] using
          Measure.addHaar_ball_mul_of_pos volume (f x) (by linarith : 0 < 1 + δ) (β * r)
      have hsum_ge : ENNReal.ofReal (2 * θ) * volume (ball (f x) (β * r)) ≤
          ENNReal.ofReal ((1 + δ) ^ n) * volume (ball (f x) (β * r)) := by
        rw [show (2 : ℝ) * θ = θ + θ by ring, ENNReal.ofReal_add (by linarith) (by linarith),
          add_mul]
        exact (add_le_add (hopen x hxU.1 r ⟨hr_pos, hr_lt⟩) hA₂_ge).trans
          (hvol_union.trans_eq hvol_scale)
      have hball_ne0 : volume (ball (f x) (β * r)) ≠ 0 :=
        (isOpen_ball.measure_pos volume ⟨f x, mem_ball_self (mul_pos hβ hr_pos)⟩).ne'
      have hle_enn := (ENNReal.mul_le_mul_iff_left hball_ne0 measure_ball_lt_top.ne).mp hsum_ge
      exact absurd ((ENNReal.ofReal_le_ofReal_iff (pow_nonneg (by linarith) n)).mp hle_enn)
        (not_le_of_gt hδ_pow)
    let K_inv : ℝ≥0 := ⟨c_inv⁻¹, (inv_pos.mpr hc_inv_pos).le⟩
    have hbi : BiLipschitzOnWith K_inv C_lip f U₀ :=
      ⟨AntilipschitzOnWith.of_le_mul_dist fun x hx y hy ↦ by
        calc dist x y = c_inv⁻¹ * (c_inv * dist x y) := by field_simp [hc_inv_pos.ne']
          _ ≤ K_inv * dist (f x) (f y) :=
            mul_le_mul_of_nonneg_left (hanti x hx y hy) K_inv.val_nonneg,
       hf.mono (inter_subset_left.trans hK₀₁)⟩
    have hnot_img : ¬ PurelyUnrectifiable n (f '' U₀) := by
      rw [purelyUnrectifiable_euclideanSpace_iff]; exact hx₀_pos.ne'
    exact fun hK₀_pu ↦
      hnot_img (hbi.purelyUnrectifiable_image_iff.mpr (hK₀_pu.mono inter_subset_left))

private lemma isCompact_inter_preimage_of_continuousOn {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K₀ K : Set X} (hK₀ : IsCompact K₀) (hK₀K : K₀ ⊆ K)
    {f : X → Y} (hf : ContinuousOn f K) {C : Set Y} (hC : IsClosed C) :
    IsCompact {x ∈ K₀ | f x ∈ C} := by
  have : CompactSpace K₀ := isCompact_iff_compactSpace.mp hK₀
  have hcl : IsClosed {x : K₀ | f x.val ∈ C} :=
    hC.preimage (continuousOn_iff_continuous_domRestrict.mp (hf.mono hK₀K))
  rw [show {x ∈ K₀ | f x ∈ C} = Subtype.val '' {x : K₀ | f x.val ∈ C} by
    ext x
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨x, h1⟩, h2, rfl⟩,
      fun ⟨⟨y, h1⟩, h2, h3⟩ ↦ h3 ▸ ⟨h1, h2⟩⟩]
  exact hcl.isCompact.image continuous_subtypeVal

/-- **Finite-preimage single-sheet extraction** (two-set version): if `K'₀ ⊆ K'₁` are compact,
`f : X → ℝ^n` is Lipschitz on `K'₁`, `0 < volume (f '' K'₀)`, `volume`-a.e. fiber
`K'₁ ∩ f ⁻¹' {y}` is finite, and `f` satisfies `(3/4)`-openness density for `(K'₀, K'₁)`,
then there exist compact subsets `K₀ ⊆ K₁ ⊆ K'₀` with `K₁.InjOn f`,
`0 < volume (f '' K₀)`, and `(5/8)`-openness density for `(K₀, K₁)`. -/
theorem exists_singleSheet_compact_of_openness {X : Type*} [MetricSpace X]
    {n : ℕ} {K'₀ K'₁ : Set X} (hK'₀₁ : K'₀ ⊆ K'₁)
    (hK'₀ : IsCompact K'₀) (hK'₁ : IsCompact K'₁)
    {f : X → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0} (hf : LipschitzOnWith C_lip f K'₁)
    (hpos : 0 < volume (f '' K'₀))
    (hae_fin : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, (K'₁ ∩ f ⁻¹' {y}).Finite)
    {β R₀ : ℝ} (hβ : 0 < β) (hR₀ : 0 < R₀)
    (hopen : ∀ x ∈ K'₀, ∀ r ∈ Ioo (0 : ℝ) R₀,
      ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x) (β * r)) ≤
        volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K'₁))) :
    ∃ (K₀ K₁ : Set X) (R₁ : ℝ), K₀ ⊆ K₁ ∧ K₁ ⊆ K'₀ ∧ IsCompact K₀ ∧
      IsCompact K₁ ∧ K₁.InjOn f ∧ 0 < volume (f '' K₀) ∧ 0 < R₁ ∧
      ∀ x ∈ K₀, ∀ r ∈ Ioo (0 : ℝ) R₁,
        ENNReal.ofReal (5 / 8 : ℝ) * volume (ball (f x) (β * r)) ≤
          volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K₁)) := by
  classical
  let C_tup (k m : ℕ) : Set (Fin (k + 1) → X) :=
    {x | x 0 ∈ K'₀ ∧ (∀ i, x i ∈ K'₁) ∧
      (∀ i j, i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (x i) (x j)) ∧
      (∀ i j, f (x i) = f (x j))}
  have hC_comp (k m : ℕ) : IsCompact (C_tup k m) := by
    let U₀ : Set (Fin (k + 1) → X) := Set.univ.pi fun i ↦ if i = 0 then K'₀ else K'₁
    have hU₀ : IsCompact U₀ := isCompact_univ_pi fun i ↦ by split_ifs <;> assumption
    have h2 : IsClosed {x : Fin (k + 1) → X |
        ∀ i j, i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (x i) (x j)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_Ici.preimage ((continuous_apply _).dist (continuous_apply _))
    have hg : ContinuousOn (fun (x : Fin (k + 1) → X) (p : Fin (k + 1) × Fin (k + 1)) ↦
        f (x p.1) - f (x p.2)) U₀ := continuousOn_pi.mpr fun p ↦
      (hf.continuousOn.comp (continuous_apply p.1).continuousOn fun x hx ↦ by
        have := (mem_univ_pi.mp hx) p.1; split_ifs at this; exacts [hK'₀₁ this, this]).sub
      (hf.continuousOn.comp (continuous_apply p.2).continuousOn fun x hx ↦ by
        have := (mem_univ_pi.mp hx) p.2; split_ifs at this; exacts [hK'₀₁ this, this])
    have h3 : IsCompact {x ∈ U₀ | ∀ i j, f (x i) = f (x j)} := by
      simpa [sub_eq_zero, funext_iff] using
        isCompact_inter_preimage_of_continuousOn hU₀ Subset.rfl hg (isClosed_singleton (x := 0))
    have heq : C_tup k m = {x ∈ U₀ | ∀ i j, f (x i) = f (x j)} ∩
        {x : Fin (k + 1) → X |
          ∀ i j, i ≠ j → 1 / ((m : ℝ) + 1) ≤ dist (x i) (x j)} := by
      ext x; simp only [C_tup, U₀, mem_inter_iff, mem_ofPred_eq, mem_univ_pi]
      refine ⟨fun ⟨h0, h1, h2, h3⟩ ↦
        ⟨⟨fun i ↦ by split_ifs with hi <;> [exact hi ▸ h0; exact h1 i], h3⟩, h2⟩,
        fun ⟨⟨h01, h3⟩, h2⟩ ↦ ⟨by simpa using h01 0, fun i ↦ ?_, h2, h3⟩⟩
      have := h01 i; split_ifs at this; exacts [hK'₀₁ this, this]
    exact heq ▸ h3.inter_right h2
  let P_tup (k m : ℕ) := (fun x : Fin (k + 1) → X ↦ f (x 0)) '' C_tup k m
  have hP_comp (k m : ℕ) : IsCompact (P_tup k m) := (hC_comp k m).image_of_continuousOn
    (hf.continuousOn.comp (continuous_apply 0).continuousOn fun _ hx ↦ hx.2.1 0)
  let Q (k : ℕ) := ⋃ m : ℕ, P_tup k m
  let E (k : ℕ) := Q k \ Q (k + 1)
  have hQ_meas (k : ℕ) : MeasurableSet (Q k) :=
    MeasurableSet.iUnion fun m ↦ (hP_comp k m).isClosed.measurableSet
  have hQ_iff (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
      y ∈ Q k ↔ y ∈ f '' K'₀ ∧ (k + 1 : ℕ∞) ≤ (K'₁ ∩ f ⁻¹' {y}).encard := by
    constructor
    · rintro ⟨_, ⟨m, rfl⟩, x, hxC, hfx⟩
      have hinj : Injective x := fun i j hij ↦ by
        by_contra hne; have hd := hxC.2.2.1 i j hne; rw [hij, dist_self] at hd
        linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
      refine ⟨⟨x 0, hxC.1, hfx⟩, ?_⟩
      calc (k + 1 : ℕ∞) = (Set.range x).encard := by rw [hinj.encard_range]; simp
        _ ≤ (K'₁ ∩ f ⁻¹' {y}).encard := encard_mono <| by
            rintro _ ⟨i, rfl⟩; exact ⟨hxC.2.1 i, (hxC.2.2.2 i 0).trans hfx⟩
    · rintro ⟨⟨x₀, hx₀, hfx₀⟩, hle⟩
      have hins : insert x₀ ((K'₁ ∩ f ⁻¹' {y}) \ {x₀}) = K'₁ ∩ f ⁻¹' {y} :=
        insert_sdiff_singleton.trans (insert_eq_of_mem ⟨hK'₀₁ hx₀, hfx₀⟩)
      have hdiff_le : (k : ℕ∞) ≤ ((K'₁ ∩ f ⁻¹' {y}) \ {x₀}).encard := by
        have h_ins_card :
            (K'₁ ∩ f ⁻¹' {y}).encard = ((K'₁ ∩ f ⁻¹' {y}) \ {x₀}).encard + 1 := by
          conv_lhs => rw [← hins]
          exact encard_insert_of_notMem fun h ↦ h.2 rfl
        rw [h_ins_card] at hle
        exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mp hle
      obtain ⟨s₀, hs₀_sub, hs₀_card⟩ :=
        exists_subset_encard_eq (le_of_eq_of_le (by simp) hdiff_le : ((k : ℕ) : ℕ∞) ≤ _)
      have hs₀_fin : s₀.Finite := Set.finite_of_encard_eq_coe hs₀_card
      have hs₀_card' : hs₀_fin.toFinset.card = k := by
        have := hs₀_card; rw [hs₀_fin.encard_eq_coe_toFinset_card] at this; exact_mod_cast this
      let e_fin :=
        (Fintype.equivFinOfCardEq ((Fintype.card_coe hs₀_fin.toFinset).trans hs₀_card')).symm
      let x : Fin (k + 1) → X := Fin.cases x₀ fun i ↦ (e_fin i).val
      have hx_inj : Injective x := fun i j hij ↦ by
        cases i using Fin.cases <;> cases j using Fin.cases
        · rfl
        · exact absurd hij.symm (hs₀_sub (hs₀_fin.mem_toFinset.mp (e_fin _).property)).2
        · exact absurd hij (hs₀_sub (hs₀_fin.mem_toFinset.mp (e_fin _).property)).2
        · exact congrArg Fin.succ (e_fin.injective (Subtype.ext hij))
      let d_min : ℝ :=
        Finset.univ.inf' Finset.univ_nonempty fun p : Fin (k + 1) × Fin (k + 1) ↦
          if p.1 = p.2 then 1 else dist (x p.1) (x p.2)
      have hd_pos : 0 < d_min := (Finset.lt_inf'_iff _).mpr fun p _ ↦ by
        split_ifs with hp; exacts [zero_lt_one, dist_pos.mpr fun h ↦ hp (hx_inj h)]
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd_pos
      refine mem_iUnion.mpr
        ⟨m, x, ⟨hx₀, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j ↦ ?_⟩, hfx₀⟩
      · cases i using Fin.cases with
        | zero => exact hK'₀₁ hx₀
        | succ i => exact (hs₀_sub (hs₀_fin.mem_toFinset.mp (e_fin i).property)).1.1
      · exact (hm.le.trans (Finset.inf'_le (f := fun p : Fin (k + 1) × Fin (k + 1) ↦
          if p.1 = p.2 then 1 else dist (x p.1) (x p.2)) (Finset.mem_univ (i, j)))).trans_eq
          (by simp [hij])
      · have hfx (l) : f (x l) = y := by
          cases l using Fin.cases with
          | zero => exact hfx₀
          | succ l => exact (hs₀_sub (hs₀_fin.mem_toFinset.mp (e_fin l).property)).1.2
        exact (hfx i).trans (hfx j).symm
  have hae_union : ∀ᵐ y ∂volume, y ∈ f '' K'₀ → y ∈ ⋃ k : ℕ, E k := by
    filter_upwards [hae_fin] with y hy_fin ⟨x₀, hx₀, hfx₀⟩
    have hpos_card : 0 < hy_fin.toFinset.card :=
      Finset.card_pos.mpr (by simpa [hy_fin.mem_toFinset] using ⟨x₀, hK'₀₁ hx₀, hfx₀⟩)
    let k : ℕ := hy_fin.toFinset.card - 1
    have hcard_eq : (K'₁ ∩ f ⁻¹' {y}).encard = (k + 1 : ℕ∞) := by
      rw [hy_fin.encard_eq_coe_toFinset_card, show hy_fin.toFinset.card = k + 1 by omega]; simp
    refine mem_iUnion.mpr
      ⟨k, (hQ_iff k y).mpr ⟨⟨x₀, hx₀, hfx₀⟩, by rw [hcard_eq]⟩, fun hq ↦ ?_⟩
    have hle := ((hQ_iff (k + 1) y).mp hq).2; rw [hcard_eq] at hle; norm_cast at hle; omega
  obtain ⟨k, m, hkm_pos⟩ : ∃ k m : ℕ, 0 < volume (E k ∩ P_tup k m) := by
    have hpos_u : 0 < volume (f '' K'₀ ∩ ⋃ k : ℕ, E k) := by
      have hdiff : volume (f '' K'₀ \ ⋃ k : ℕ, E k) = 0 := by
        rw [measure_eq_zero_iff_ae_notMem]
        filter_upwards [hae_union] with y hy ⟨hy1, hy2⟩; exact hy2 (hy hy1)
      by_contra! hle
      exact hpos.ne' (measure_mono_null (fun y hy ↦ (em (y ∈ ⋃ k, E k)).elim
        (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, h⟩))
        (measure_union_null (nonpos_iff_eq_zero.mp hle) hdiff))
    rw [inter_iUnion] at hpos_u; by_contra! hall
    refine hpos_u.ne' (measure_iUnion_null fun k ↦ measure_mono_null (fun y ⟨_, hyE⟩ ↦ by
      obtain ⟨m, hm⟩ := mem_iUnion.mp hyE.1; exact mem_iUnion.mpr ⟨m, hyE, hm⟩)
      (measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hall k m)))
  let N : ℕ := k + 1
  let r₀ : ℝ := 1 / (8 * ((m : ℝ) + 1)); have hr₀_pos : 0 < r₀ := by positivity
  obtain ⟨_, _, ht_cov_fin, ht_cov⟩ := hK'₁.elim_finite_subcover_image
    (fun _ _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_ball_self hr₀_pos⟩)
  let e_cov := (Fintype.equivFinOfCardEq (Fintype.card_coe ht_cov_fin.toFinset)).symm
  let c_ball (b : Fin ht_cov_fin.toFinset.card) : X := (e_cov b).val
  have hc_cov : ∀ x ∈ K'₁, ∃ b, x ∈ closedBall (c_ball b) r₀ := fun x hx ↦ by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (ht_cov hx)
    exact ⟨e_cov.symm ⟨c, ht_cov_fin.mem_toFinset.mpr hc⟩,
      by simpa [c_ball] using ball_subset_closedBall hxc⟩
  let T_tup (a : Fin N → Fin ht_cov_fin.toFinset.card) : Set (Fin N → X) :=
    C_tup k m ∩ {x | ∀ i, x i ∈ closedBall (c_ball (a i)) r₀}
  have hT_comp (a) : IsCompact (T_tup a) := (hC_comp k m).inter_right <| by
    rw [show {x : Fin N → X | ∀ i, x i ∈ closedBall (c_ball (a i)) r₀} =
        ⋂ i, (fun p : Fin N → X ↦ p i) ⁻¹' closedBall (c_ball (a i)) r₀ by ext x; simp]
    exact isClosed_iInter fun i ↦ isClosed_closedBall.preimage (continuous_apply i)
  let P_a (a) := (fun x : Fin N → X ↦ f (x 0)) '' T_tup a
  have hPa_comp (a) : IsCompact (P_a a) := (hT_comp a).image_of_continuousOn
    (hf.continuousOn.comp (continuous_apply 0).continuousOn fun _ hx ↦ hx.1.2.1 0)
  obtain ⟨a, ha_pos⟩ : ∃ a, 0 < volume (E k ∩ P_a a) := by
    have hcov_a : E k ∩ P_tup k m ⊆ ⋃ a, (E k ∩ P_a a) := by
      rintro y ⟨hyE, x, hxC, rfl⟩; choose a ha using fun i ↦ hc_cov (x i) (hxC.2.1 i)
      exact mem_iUnion.mpr ⟨a, hyE, x, ⟨hxC, ha⟩, rfl⟩
    by_contra! hall
    exact hkm_pos.ne' (measure_mono_null hcov_a
      (measure_iUnion_null fun a ↦ nonpos_iff_eq_zero.mp (hall a)))
  let S_a := E k ∩ P_a a
  obtain ⟨Y₀, hY₀_sub, hY₀_comp, hY₀_pos⟩ := exists_isCompact_subset_pos
    (((hQ_meas k).diff (hQ_meas (k + 1))).inter (hPa_comp a).isClosed.measurableSet)
    ((measure_mono inter_subset_right).trans_lt (hPa_comp a).measure_lt_top).ne ha_pos
  let K₁ : Set X := {x ∈ K'₀ ∩ closedBall (c_ball (a 0)) r₀ | f x ∈ Y₀}
  have hK₁_comp : IsCompact K₁ := isCompact_inter_preimage_of_continuousOn
    (hK'₀.inter_right isClosed_closedBall) (inter_subset_left.trans hK'₀₁)
    hf.continuousOn hY₀_comp.isClosed
  have hpre_unique : ∀ y ∈ S_a, ∃ x : Fin N → X, x ∈ T_tup a ∧ f (x 0) = y ∧
      (∀ z ∈ K'₁ ∩ f ⁻¹' {y}, ∃ i : Fin N, z = x i) := fun y hySa ↦ by
    rcases hySa.2 with ⟨x, hxT, rfl⟩; refine ⟨x, hxT, rfl, fun z hz ↦ ?_⟩
    have hx_inj : Injective x := fun i j hij ↦ by
      by_contra hne; have hd := hxT.1.2.2.1 i j hne; rw [hij, dist_self] at hd
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]
    by_contra hnot; push Not at hnot
    have hnotin : z ∉ Set.range x := by rintro ⟨i, rfl⟩; exact hnot i rfl
    have hsub_ext : insert z (Set.range x) ⊆ K'₁ ∩ f ⁻¹' {f (x 0)} := by
      rintro w (rfl | ⟨i, rfl⟩); exacts [hz, ⟨hxT.1.2.1 i, hxT.1.2.2.2 i 0⟩]
    have hcard_ins : (N + 1 : ℕ∞) ≤ (K'₁ ∩ f ⁻¹' {f (x 0)}).encard :=
      calc (N + 1 : ℕ∞) = (insert z (Set.range x)).encard := by
            rw [encard_insert_of_notMem hnotin, hx_inj.encard_range]; simp
        _ ≤ (K'₁ ∩ f ⁻¹' {f (x 0)}).encard := encard_mono hsub_ext
    exact hySa.1.2 ((hQ_iff (k + 1) (f (x 0))).mpr
      ⟨⟨x 0, hxT.1.1, rfl⟩, by simpa [N] using hcard_ins⟩)
  have hidx_zero : ∀ (w : Fin N → X) {i : Fin N} {x : X}, w ∈ T_tup a →
      dist x (c_ball (a 0)) ≤ r₀ → dist (w i) x < 2 * r₀ → i = 0 :=
    fun w {i x} hwT hdx hwx ↦ by
      by_contra hne
      have hsep := hwT.1.2.2.1 i 0 hne
      have htri := (dist_triangle (w i) (c_ball (a 0)) (w 0)).trans
        (add_le_add (dist_triangle (w i) x (c_ball (a 0))) le_rfl)
      rw [dist_comm (c_ball (a 0)) (w 0)] at htri
      have hr₀_eq : 1 / ((m : ℝ) + 1) = 8 * r₀ := by dsimp [r₀]; field_simp
      linarith [mem_closedBall.mp (hwT.2 0), hr₀_eq]
  have hK₁_inj : K₁.InjOn f := fun z₁ hz₁ z₂ hz₂ hfeq ↦ by
    obtain ⟨x, hxT, _, huniq⟩ := hpre_unique (f z₁) (hY₀_sub hz₁.2)
    obtain ⟨i₁, rfl⟩ := huniq z₁ ⟨hK'₀₁ hz₁.1.1, rfl⟩
    obtain ⟨i₂, rfl⟩ := huniq z₂ ⟨hK'₀₁ hz₂.1.1, hfeq.symm⟩
    have h1 := hidx_zero x hxT hz₁.1.2 (by rw [dist_self]; positivity)
    have h2 := hidx_zero x hxT hz₂.1.2 (by rw [dist_self]; positivity)
    rw [h1, h2]
  have hK₁_img : f '' K₁ = Y₀ := by
    ext y; refine ⟨fun ⟨z, hz, hfeq⟩ ↦ hfeq ▸ hz.2, fun hy ↦ ?_⟩
    obtain ⟨x, hxT, rfl, _⟩ := hpre_unique y (hY₀_sub hy)
    exact ⟨x 0, ⟨⟨hxT.1.1, hxT.2 0⟩, hy⟩, rfl⟩
  have hK₁_open_sub : ∀ x ∈ K₁, ∀ r < 2 * r₀,
      Y₀ ∩ f '' (ball x r ∩ K'₁) ⊆ f '' (ball x r ∩ K₁) :=
    fun x hxK₁ r hr y ⟨hyY₀, z, ⟨hzb, hzK'⟩, hfz⟩ ↦ by
      obtain ⟨w, hwT, hfw0, huniq⟩ := hpre_unique y (hY₀_sub hyY₀)
      obtain ⟨i, rfl⟩ := huniq z ⟨hzK', hfz⟩
      have hi0 := hidx_zero w hwT hxK₁.1.2 (hzb.trans hr)
      exact ⟨w 0, ⟨by simpa [hi0] using hzb, ⟨hwT.1.1, hwT.2 0⟩,
        by simpa [hfw0] using hyY₀⟩, by simpa [hi0] using hfz⟩
  have hY₀_dens : ∀ᵐ y ∂volume.restrict Y₀,
      Tendsto (fun ρ : ℝ ↦ volume (Y₀ ∩ ball y ρ) / volume (ball y ρ))
        (𝓝[>] 0) (𝓝 1) := by
    filter_upwards [Besicovitch.ae_tendsto_measure_inter_div volume Y₀] with y hy
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine hy.congr' (eventually_of_mem self_mem_nhdsWithin fun ρ (hρ : 0 < ρ) ↦ ?_)
      simp_rw [show closedBall y ρ = ball y ρ by ext z; simp [Subsingleton.elim z y, hρ, hρ.le]]
    · have : Fact (1 ≤ n) := ⟨hn_pos⟩
      have hball_eq (ρ : ℝ) (hρ : 0 < ρ) : volume (closedBall y ρ) = volume (ball y ρ) := by
        rw [volume_closedBall_euclideanSpace y hρ.le, Measure.addHaar_ball_of_pos volume y hρ,
          finrank_euclideanSpace_fin, mul_comm]
      refine hy.congr' (eventually_of_mem self_mem_nhdsWithin fun ρ (hρ : 0 < ρ) ↦ ?_)
      have hdiff0 : volume (closedBall y ρ \ ball y ρ) = 0 := by
        have hcb_ne : volume (closedBall y ρ) ≠ ⊤ :=
          (isCompact_closedBall y ρ).measure_lt_top.ne
        rw [measure_sdiff ball_subset_closedBall measurableSet_ball.nullMeasurableSet
          (measure_ne_top_of_subset ball_subset_closedBall hcb_ne), hball_eq ρ hρ, tsub_self]
      have hnum_eq : volume (Y₀ ∩ closedBall y ρ) = volume (Y₀ ∩ ball y ρ) := by
        refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ ball_subset_closedBall))
        have hsub :
            Y₀ ∩ closedBall y ρ ⊆ (Y₀ ∩ ball y ρ) ∪ (closedBall y ρ \ ball y ρ) :=
          fun z ⟨hzY, hzc⟩ ↦ (em (z ∈ ball y ρ)).elim (fun h ↦ Or.inl ⟨hzY, h⟩)
            (fun h ↦ Or.inr ⟨hzc, h⟩)
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hdiff0, add_zero]))
      rw [hnum_eq, hball_eq ρ hρ]
  let Y_good (m₀ : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
    {y ∈ Y₀ | ∀ ρ ∈ Ioo (0 : ℝ) (1 / ((m₀ : ℝ) + 1)),
      ENNReal.ofReal (7 / 8 : ℝ) * volume (ball y ρ) ≤ volume (Y₀ ∩ ball y ρ)}
  have hY₀_sub_good : volume (Y₀ \ ⋃ m₀ : ℕ, Y_good m₀) = 0 := by
    have hae' : ∀ᵐ y ∂volume.restrict Y₀,
        ∀ᶠ ρ in 𝓝[>] 0,
          (7 / 8 : ℝ≥0∞) < volume (Y₀ ∩ ball y ρ) / volume (ball y ρ) :=
      hY₀_dens.mono fun _ hy ↦ (tendsto_order.mp hy).1 (7 / 8 : ℝ≥0∞)
        ((ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by norm_num))).mpr (by norm_num))
    rw [ae_restrict_iff' hY₀_comp.isClosed.measurableSet] at hae'
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae'] with y hy ⟨hyY₀, hnot⟩
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).eventually_iff.mp (hy hyY₀)
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hδ_pos
    refine hnot (mem_iUnion.mpr ⟨m₀, hyY₀, fun ρ hρ ↦ ?_⟩)
    have hmul := (ENNReal.lt_div_iff_mul_lt
      (Or.inl (isOpen_ball.measure_pos volume ⟨y, mem_ball_self hρ.1⟩).ne')
      (Or.inl measure_ball_lt_top.ne)).mp (hδ ⟨hρ.1, hρ.2.trans hm₀⟩)
    rw [show ENNReal.ofReal (7 / 8 : ℝ) = (7 / 8 : ℝ≥0∞) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact hmul.le
  obtain ⟨m₀, hm₀_pos⟩ : ∃ m₀ : ℕ, 0 < volume (Y_good m₀) := by
    by_contra! hall
    exact hY₀_pos.ne' (measure_mono_null (fun y hy ↦ (em (y ∈ ⋃ m₀, Y_good m₀)).elim
      Or.inr (fun h ↦ Or.inl ⟨hy, h⟩)) (measure_union_null hY₀_sub_good
      (measure_iUnion_null fun m₀ ↦ nonpos_iff_eq_zero.mp (hall m₀))))
  let Y_c := Y_good m₀
  have hYc_comp : IsCompact Y_c := hY₀_comp.of_isClosed_subset
    (IsSeqClosed.isClosed fun u y hu hy ↦
      ⟨hY₀_comp.isClosed.mem_of_tendsto hy (Eventually.of_forall fun j ↦ (hu j).1),
        fun ρ hρ ↦ by
        let ρs (j : ℕ) : ℝ := ρ * (1 - 1 / ((j : ℝ) + 2))
        have hρs_pos (j : ℕ) : 0 < ρs j := mul_pos hρ.1
          (sub_pos.mpr ((div_lt_one (by positivity)).mpr
            (by linarith [Nat.cast_nonneg (α := ℝ) j])))
        have hρs_lt (j : ℕ) : ρs j < ρ :=
          mul_lt_of_lt_one_right hρ.1 (sub_lt_self 1 (by positivity))
        have hρ_sup : (⨆ j : ℕ, ENNReal.ofReal (7 / 8 : ℝ) *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρs j))) ≤
            volume (Y₀ ∩ ball y ρ) :=
          iSup_le fun j ↦ by
            obtain ⟨l, hl⟩ := Metric.tendsto_atTop.mp hy (ρ - ρs j) (sub_pos.mpr (hρs_lt j))
            have hsub : ball (u l) (ρs j) ⊆ ball y ρ := fun z hz ↦ by
              rw [mem_ball] at hz ⊢; linarith [dist_triangle z (u l) y, hl l le_rfl]
            calc ENNReal.ofReal (7 / 8 : ℝ) *
                    volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρs j))
                = ENNReal.ofReal (7 / 8 : ℝ) * volume (ball (u l) (ρs j)) := by
                  rw [Measure.addHaar_ball_center volume (u l) (ρs j)]
              _ ≤ volume (Y₀ ∩ ball (u l) (ρs j)) :=
                  (hu l).2 (ρs j) ⟨hρs_pos j, (hρs_lt j).trans hρ.2⟩
              _ ≤ volume (Y₀ ∩ ball y ρ) := measure_mono (inter_subset_inter_right Y₀ hsub)
        have htend_vol : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (7 / 8 : ℝ) *
            volume (ball (0 : EuclideanSpace ℝ (Fin n)) (ρs j))) atTop
            (𝓝 (ENNReal.ofReal (7 / 8 : ℝ) * volume (ball y ρ))) := by
          rw [Measure.addHaar_ball_center volume y ρ]
          refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
          have h_inc :
              (⋃ j : ℕ, ball (0 : EuclideanSpace ℝ (Fin n)) (ρs j)) = ball 0 ρ := by
            ext z; simp only [mem_iUnion, mem_ball]
            refine ⟨fun ⟨j, hj⟩ ↦ hj.trans (hρs_lt j), fun hz ↦ ?_⟩
            obtain ⟨j', hj'⟩ := exists_nat_one_div_lt (div_pos (sub_pos.mpr hz) hρ.1)
            refine ⟨j', ?_⟩
            have hmul := (lt_div_iff₀ hρ.1).mp ((one_div_le_one_div_of_le (by positivity)
              (by linarith : (j' : ℝ) + 1 ≤ j' + 2)).trans_lt hj')
            dsimp [ρs]; linarith
          rw [← h_inc]
          exact tendsto_measure_iUnion_atTop fun a b hab ↦
            ball_subset_ball (mul_le_mul_of_nonneg_left (by gcongr) hρ.1.le)
        exact le_of_tendsto htend_vol
          (Eventually.of_forall fun j ↦ (le_iSup _ j).trans hρ_sup)⟩)
    fun _ h ↦ h.1
  let K₀ : Set X := {x ∈ K₁ | f x ∈ Y_c}
  have hK₀_comp : IsCompact K₀ := isCompact_inter_preimage_of_continuousOn hK₁_comp
    (fun _ h ↦ hK'₀₁ h.1.1) hf.continuousOn hYc_comp.isClosed
  have hK₀_img : f '' K₀ = Y_c := by
    ext y; refine ⟨fun ⟨z, hz, hfeq⟩ ↦ hfeq ▸ hz.2, fun hy ↦ ?_⟩
    have hyY₀ : y ∈ Y₀ := hy.1; rw [← hK₁_img] at hyY₀
    obtain ⟨x, hxK₁, rfl⟩ := hyY₀; exact ⟨x, ⟨hxK₁, hy⟩, rfl⟩
  let R₁ : ℝ := min R₀ (min (2 * r₀) (1 / (β * ((m₀ : ℝ) + 1))))
  refine ⟨K₀, K₁, R₁, fun _ h ↦ h.1, fun _ h ↦ h.1.1, hK₀_comp, hK₁_comp, hK₁_inj,
    by rwa [hK₀_img], lt_min hR₀ (lt_min (by positivity) (by positivity)),
    fun x hxK₀ r hr ↦ ?_⟩
  have hβr_lt : β * r < 1 / ((m₀ : ℝ) + 1) :=
    (mul_lt_mul_of_pos_left
      (hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hβ).trans_eq
      (by field_simp [hβ.ne'])
  have h1 := hopen x hxK₀.1.1.1 r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  have h2 := hxK₀.2.2 (β * r) ⟨mul_pos hβ hr.1, hβr_lt⟩
  let U := ball (f x) (β * r); let A := U ∩ f '' (ball x r ∩ K'₁); let B := U ∩ Y₀
  have h_sum_ge :
      ENNReal.ofReal (3 / 4 : ℝ) * volume U + ENNReal.ofReal (7 / 8 : ℝ) * volume U ≤
        volume U + volume (A ∩ B) := by
    have h2' : ENNReal.ofReal (7 / 8 : ℝ) * volume U ≤ volume B := by
      simpa only [U, B, inter_comm] using h2
    have hB_meas : MeasurableSet B :=
      isOpen_ball.measurableSet.inter hY₀_comp.isClosed.measurableSet
    calc ENNReal.ofReal (3 / 4 : ℝ) * volume U + ENNReal.ofReal (7 / 8 : ℝ) * volume U
        ≤ volume A + volume B := add_le_add h1 h2'
      _ = volume (A ∪ B) + volume (A ∩ B) := (measure_union_add_inter A hB_meas).symm
      _ ≤ volume U + volume (A ∩ B) :=
          add_le_add (measure_mono (union_subset inter_subset_left inter_subset_left)) le_rfl
  have h_lhs : ENNReal.ofReal (3 / 4 : ℝ) * volume U + ENNReal.ofReal (7 / 8 : ℝ) * volume U =
      volume U + ENNReal.ofReal (5 / 8 : ℝ) * volume U := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (3 / 4 : ℝ) + 7 / 8 = 1 + 5 / 8 by norm_num,
      ENNReal.ofReal_add zero_le_one (by norm_num), ENNReal.ofReal_one, add_mul, one_mul]
  rw [h_lhs] at h_sum_ge
  exact ((ENNReal.add_le_add_iff_left measure_ball_lt_top.ne).mp h_sum_ge).trans
    (measure_mono fun y ⟨hyA, hyB⟩ ↦ ⟨hyA.1, hK₁_open_sub x hxK₀.1 r
      (hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))) ⟨hyB.2, hyA.2⟩⟩)

/-- Combining Eilenberg coarea finiteness, single-sheet extraction, and
openness-to-bi-Lipschitz: if `K'₀ ⊆ K'₁` are compact with `μH[n] K'₁ < ⊤` and
`f : X → ℝ^n` is Lipschitz with `0 < volume (f '' K'₀)` and `(3/4)`-openness density for
`(K'₀, K'₁)`, then `K'₀` is not purely `n`-unrectifiable. -/
theorem not_purelyUnrectifiable_of_compact_openness {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {K'₀ K'₁ : Set X} (hK'₀₁ : K'₀ ⊆ K'₁)
    (hK'₀ : IsCompact K'₀) (hK'₁ : IsCompact K'₁)
    (hK'₁_fin : μH[n] K'₁ < ⊤) {f : X → EuclideanSpace ℝ (Fin n)} {C_lip : ℝ≥0}
    (hf : LipschitzOnWith C_lip f K'₁) (hpos : 0 < volume (f '' K'₀)) {β R₀ : ℝ}
    (hβ : 0 < β) (hR₀ : 0 < R₀)
    (hopen : ∀ x ∈ K'₀, ∀ r ∈ Ioo (0 : ℝ) R₀,
      ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x) (β * r)) ≤
        volume (ball (f x) (β * r) ∩ f '' (ball x r ∩ K'₁))) :
    ¬ PurelyUnrectifiable n K'₀ := by
  obtain ⟨K₀, K₁, R₁, hK₀₁, hK₁K', hK₀, hK₁, hinj, hK₀_pos, hR₁,
      hopen₁⟩ :=
    exists_singleSheet_compact_of_openness hK'₀₁ hK'₀ hK'₁ hf hpos
      (ae_finite_preimage_of_lipschitzOnWith hf hK'₁_fin) hβ hR₀ hopen
  have hnot_K₀ := not_purelyUnrectifiable_of_openness_density hK₀₁ hK₀ hK₁
    (hf.mono (hK₁K'.trans hK'₀₁)) hinj hK₀_pos hβ hR₁
    (by norm_num : (1 / 2 : ℝ) < 5 / 8) hopen₁
  exact fun hpu ↦ hnot_K₀ (hpu.mono (hK₀₁.trans hK₁K'))

end OpennessToBiLipschitz

/-! ### Part 3: Density Extraction, Radon–Nikodym Thresholding, and Layer Openness -/

section DensityAndLayers

/-- On a compact metric space with an asymptotically doubling finite Borel measure `μ` satisfying
an upper `n`-dimensional ball bound `μ (ball x r) ≤ C₀ r^n`, any compact set `E` of positive
measure contains a positive-measure compact subset `E'` on which `μ (ball x r \ E) < ε_K r^n`
for all sufficiently small `r`. -/
theorem exists_compact_density_subset {K : Type*} [MetricSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} {μ : Measure K} [IsFiniteMeasure μ]
    (hμ_ad : IsAsymptoticallyDoubling μ) {C₀ r₀ : ℝ} (hC₀ : 0 < C₀) (hr₀ : 0 < r₀)
    {E : Set K} (hup : ∀ x ∈ E, ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    (hE_comp : IsCompact E) (hE_pos : 0 < μ E) {ε_K : ℝ} (hε_K : 0 < ε_K) :
    ∃ (E' : Set K) (R_dens : ℝ), E' ⊆ E ∧ IsCompact E' ∧ 0 < μ E' ∧ 0 < R_dens ∧
      ∀ x ∈ E', ∀ r ∈ Ioo (0 : ℝ) R_dens,
        μ (ball x r \ E) < ENNReal.ofReal (ε_K * r ^ n) := by
  have hcl_ball (r : ℝ) (c : ℝ≥0∞) : IsClosed {x : K | μ (ball x r \ E) ≤ c} :=
    IsSeqClosed.isClosed fun u x hu hx ↦ by
      have h_step (j : ℕ) : μ (ball x (r - 1 / ((j : ℝ) + 1)) \ E) ≤ c := by
        obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hx (1 / ((j : ℝ) + 1)) (by positivity)
        have hsub : ball x (r - 1 / ((j : ℝ) + 1)) \ E ⊆ ball (u k) r \ E := fun z hz ↦ by
          have hk' := hk k le_rfl; rw [dist_comm] at hk'
          exact ⟨mem_ball.mpr
            ((dist_triangle z x (u k)).trans_lt (by linarith [mem_ball.mp hz.1])), hz.2⟩
        exact (measure_mono hsub).trans (hu k)
      have hunion : (⋃ j : ℕ, ball x (r - 1 / ((j : ℝ) + 1)) \ E) = ball x r \ E := by
        rw [← iUnion_sdiff, ← ball_eq_iUnion_sub]
      have h_mono : Monotone fun j : ℕ ↦ ball x (r - 1 / ((j : ℝ) + 1)) \ E :=
        fun a b hab z hz ↦ ⟨(mem_ball.mp hz.1).trans_le (by gcongr), hz.2⟩
      change μ (ball x r \ E) ≤ c; rw [← hunion]
      exact le_of_tendsto (tendsto_measure_iUnion_atTop h_mono) (Eventually.of_forall h_step)
  let E_good (m : ℕ) : Set K := {x ∈ E | ∀ r ∈ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)),
    μ (ball x r \ E) ≤ ENNReal.ofReal ((ε_K / 2) * r ^ n)}
  have hE_comp_m (m : ℕ) : IsCompact (E_good m) := by
    have h1 : IsClosed {x : K | ∀ r ∈ Ioo (0 : ℝ) (1 / ((m : ℝ) + 1)),
        μ (ball x r \ E) ≤ ENNReal.ofReal ((ε_K / 2) * r ^ n)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun r ↦ isClosed_iInter fun _ ↦ hcl_ball r _
    exact hE_comp.of_isClosed_subset (hE_comp.isClosed.inter h1) (fun _ h ↦ h.1)
  have hae : μ (E \ ⋃ m : ℕ, E_good m) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    have hae_dens := ae_tendsto_closedBall_density_zero hμ_ad (fun _ _ ↦ measure_lt_top _ _)
      hE_comp.isClosed.measurableSet.compl.nullMeasurableSet
    let δ : ℝ := ε_K / (2 * (C₀ * 2 ^ n + 1)); have hδ_pos : 0 < δ := by positivity
    filter_upwards [hae_dens] with x hx ⟨hxE, hnot⟩
    have ht := (tendsto_order.mp (hx (fun h ↦ h hxE))).2 (ENNReal.ofReal δ)
      (ENNReal.ofReal_pos.mpr hδ_pos)
    obtain ⟨d, hd_pos, hd⟩ := (nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).eventually_iff.mp
      ((ht.and (Ioo_mem_nhdsGT hr₀)).and (Ioo_mem_nhdsGT (half_pos hr₀)))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd_pos
    refine hnot (mem_iUnion.mpr ⟨m, hxE, fun r hr ↦ ?_⟩)
    obtain ⟨⟨h_lt, _⟩, h2r⟩ := hd ⟨hr.1, hr.2.trans hm⟩
    have hsub : ball x r \ E ⊆ Eᶜ ∩ closedBall x r :=
      fun z hz ↦ ⟨hz.2, ball_subset_closedBall hz.1⟩
    have hμ_cb : μ (closedBall x r) ≤ ENNReal.ofReal (C₀ * 2 ^ n * r ^ n) := by
      calc μ (closedBall x r) ≤ μ (ball x (2 * r)) :=
            measure_mono (closedBall_subset_ball (by linarith [hr.1]))
        _ ≤ ENNReal.ofReal (C₀ * (2 * r) ^ n) :=
            hup x hxE (2 * r) ⟨by linarith [hr.1], by linarith [h2r.2]⟩
        _ = ENNReal.ofReal (C₀ * 2 ^ n * r ^ n) := by rw [mul_pow]; ring_nf
    rcases eq_or_ne (μ (closedBall x r)) 0 with h0 | hne0
    · exact ((measure_mono (sdiff_subset.trans ball_subset_closedBall)).trans_eq h0).trans bot_le
    · have hle1 : μ (Eᶜ ∩ closedBall x r) ≤ ENNReal.ofReal δ * μ (closedBall x r) :=
        ((ENNReal.div_lt_iff (Or.inl hne0) (Or.inl (measure_ne_top _ _))).mp h_lt).le
      refine (measure_mono hsub).trans
        (hle1.trans ((mul_le_mul_of_nonneg_left hμ_cb bot_le).trans ?_))
      rw [← ENNReal.ofReal_mul hδ_pos.le]; apply ENNReal.ofReal_le_ofReal
      have : δ * (C₀ * 2 ^ n) ≤ ε_K / 2 := by
        dsimp [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [show 0 ≤ ε_K * C₀ * 2 ^ n by positivity]
      calc δ * (C₀ * 2 ^ n * r ^ n) = (δ * (C₀ * 2 ^ n)) * r ^ n := by ring
        _ ≤ (ε_K / 2) * r ^ n := mul_le_mul_of_nonneg_right this (pow_nonneg hr.1.le n)
  obtain ⟨m, hm_pos⟩ : ∃ m : ℕ, 0 < μ (E_good m) := by
    by_contra! hall
    exact hE_pos.ne' (measure_mono_null (fun x hx ↦ (em (x ∈ ⋃ m, E_good m)).elim
      Or.inr (fun h ↦ Or.inl ⟨hx, h⟩)) (measure_union_null hae
      (measure_iUnion_null fun m ↦ nonpos_iff_eq_zero.mp (hall m))))
  refine ⟨E_good m, 1 / ((m : ℝ) + 1), fun _ h ↦ h.1, hE_comp_m m, hm_pos, by positivity,
    fun x hx r hr ↦ (hx.2 r hr).trans_lt ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε_K (pow_pos hr.1 n))).mpr
    (mul_lt_mul_of_pos_right (half_lt_self hε_K) (pow_pos hr.1 n))

private lemma measure_rnDeriv_lt_le_of_sub_le {K : Type*} [MeasurableSpace K]
    {ν₁ ν₀ μ : Measure K} [IsFiniteMeasure μ]
    (hν₁₀ : ν₁ ≤ ν₀) (hν₀μ : ν₀ ≤ μ)
    (hν₁_ac : ν₁ ≪ μ) {A : Set K} (hA : MeasurableSet A) {c_hi c_lo δ : ℝ}
    (hc_lo0 : 0 ≤ c_lo) (hc_hl : c_lo < c_hi)
    (h_hi : ∀ {E : Set K}, MeasurableSet E → E ⊆ A → ENNReal.ofReal c_hi * μ E ≤ ν₀ E)
    (h_lb : (ν₀ A).toReal - (ν₁ A).toReal ≤ δ * (μ A).toReal) :
    μ {x ∈ A | ν₁.rnDeriv μ x < ENNReal.ofReal c_lo} ≤
      ENNReal.ofReal (δ / (c_hi - c_lo) * (μ A).toReal) := by
  have : IsFiniteMeasure ν₀ := isFiniteMeasure_of_le μ hν₀μ
  have : IsFiniteMeasure ν₁ := isFiniteMeasure_of_le μ (hν₁₀.trans hν₀μ)
  let B := {x ∈ A | ν₁.rnDeriv μ x < ENNReal.ofReal c_lo}
  have hB : MeasurableSet B :=
    hA.inter (measurableSet_lt (Measure.measurable_rnDeriv _ _) measurable_const)
  have hB_lt : μ B ≠ ⊤ := measure_ne_top μ B
  have hν₀_B : c_hi * (μ B).toReal ≤ (ν₀ B).toReal := by
    have := ENNReal.toReal_mono (measure_ne_top ν₀ B) (h_hi hB (sep_subset _ _))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hc_lo0.trans hc_hl.le)] at this
  have hν₁_B : (ν₁ B).toReal ≤ c_lo * (μ B).toReal := by
    have hle : ν₁ B ≤ ENNReal.ofReal c_lo * μ B := by
      rw [← Measure.withDensity_rnDeriv_eq ν₁ μ hν₁_ac, withDensity_apply _ hB]
      exact (setLIntegral_mono' hB fun _ hx ↦ hx.2.le).trans_eq (setLIntegral_const _ _)
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB_lt) hle
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_lo0] at this
  have h0_split : (ν₀ A).toReal = (ν₀ B).toReal + (ν₀ (A \ B)).toReal := by
    rw [← measure_inter_add_sdiff A hB, Set.inter_eq_self_of_subset_right (sep_subset _ _),
      ENNReal.toReal_add (measure_ne_top ν₀ _) (measure_ne_top ν₀ _)]
  have h1_split : (ν₁ A).toReal = (ν₁ B).toReal + (ν₁ (A \ B)).toReal := by
    rw [← measure_inter_add_sdiff A hB, Set.inter_eq_self_of_subset_right (sep_subset _ _),
      ENNReal.toReal_add (measure_ne_top ν₁ _) (measure_ne_top ν₁ _)]
  have hdiff_le : (ν₁ (A \ B)).toReal ≤ (ν₀ (A \ B)).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν₀ _) (hν₁₀ _)
  have h1c : 0 < c_hi - c_lo := sub_pos.mpr hc_hl
  rw [← ENNReal.ofReal_toReal hB_lt]; apply ENNReal.ofReal_le_ofReal
  rw [← mul_le_mul_iff_of_pos_left h1c]
  calc (c_hi - c_lo) * (μ B).toReal ≤ (ν₀ B).toReal - (ν₁ B).toReal := by linarith
    _ ≤ δ * (μ A).toReal := by linarith
    _ = (c_hi - c_lo) * (δ / (c_hi - c_lo) * (μ A).toReal) := by field_simp [h1c.ne']

/-- Given `n ≥ 1` sequences of measures `ν₁ i k ≤ ν₀ i ≤ μ` converging to `ν₀ i` on
a compact set `A` of positive `μ`-measure where each `ν₀ i` satisfies `c_hi * μ ≤ ν₀ i`,
there exist a common index `m` and a positive-measure compact subset `G ⊆ A` on which every
`rnDeriv (ν₁ i m) μ` is at least `c_hi / 2`. -/
theorem exists_rnDeriv_threshold_compact {K : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] {n : ℕ} (hn : 1 ≤ n) {μ : Measure K}
    [IsFiniteMeasure μ] {A : Set K} (hA : IsCompact A) (hA_pos : 0 < μ A)
    {ν₀ : Fin n → Measure K} {ν₁ : Fin n → ℕ → Measure K}
    (hν₁₀ : ∀ i k, ν₁ i k ≤ ν₀ i) (hν₀μ : ∀ i, ν₀ i ≤ μ)
    {c_hi : ℝ} (hc_hi : 0 < c_hi)
    (h_hi : ∀ i {E : Set K}, MeasurableSet E → E ⊆ A →
      ENNReal.ofReal c_hi * μ E ≤ ν₀ i E)
    (h_tend : ∀ i, Tendsto (fun k ↦ ν₁ i k A) atTop (𝓝 (ν₀ i A))) :
    ∃ (m : ℕ) (G : Set K), IsCompact G ∧ G ⊆ A ∧ 0 < μ G ∧
      ∀ i, ∀ x ∈ G, ENNReal.ofReal (c_hi / 2) ≤ (ν₁ i m).rnDeriv μ x := by
  have : CompleteSpace K := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  have hμA_lt : μ A < ⊤ := measure_lt_top μ A
  have hpos_r : 0 < (μ A).toReal := ENNReal.toReal_pos hA_pos.ne' hμA_lt.ne
  have hn_pos : (0 : ℝ) < 4 * (n : ℝ) := by positivity
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ i : Fin n,
      (ν₀ i A).toReal - (ν₁ i m A).toReal ≤ (c_hi / (4 * (n : ℝ))) * (μ A).toReal := by
    have hev : ∀ᶠ m in atTop, ∀ i : Fin n,
        (ν₀ i A).toReal - (ν₁ i m A).toReal ≤ (c_hi / (4 * (n : ℝ))) * (μ A).toReal := by
      refine Filter.eventually_all.mpr fun i ↦ ?_
      have hν₀_lt : ν₀ i A ≠ ⊤ := ((hν₀μ i A).trans_lt hμA_lt).ne
      have hε : 0 < (c_hi / (4 * (n : ℝ))) * (μ A).toReal :=
        mul_pos (div_pos hc_hi hn_pos) hpos_r
      exact ((ENNReal.tendsto_toReal hν₀_lt).comp (h_tend i)).eventually
        (Ioi_mem_nhds (sub_lt_self ((ν₀ i A).toReal) hε)) |>.mono fun _ h ↦ by
          dsimp only [Function.comp_apply] at h; linarith
    exact hev.exists
  let G₀ : Set K := A ∩ ⋂ i, {x | ENNReal.ofReal (c_hi / 2) ≤ (ν₁ i m).rnDeriv μ x}
  have hG₀_meas : MeasurableSet G₀ := hA.isClosed.measurableSet.inter
    (MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (Measure.measurable_rnDeriv _ _))
  have hG₀_pos : 0 < μ G₀ := by
    have h_bad (i : Fin n) := (measure_rnDeriv_lt_le_of_sub_le (hν₁₀ i m) (hν₀μ i)
      (Measure.absolutelyContinuous_of_le ((hν₁₀ i m).trans (hν₀μ i)))
      hA.isClosed.measurableSet (by positivity : 0 ≤ c_hi / 2) (half_lt_self hc_hi)
      (h_hi i) (hm i)).trans_eq (by
        rw [show c_hi / (4 * (n : ℝ)) / (c_hi - c_hi / 2) = 1 / (2 * (n : ℝ)) by
          have := hc_hi.ne'; field_simp; ring])
    have hdiff_lt : μ (A \ G₀) < μ A := by
      have hsub : A \ G₀ ⊆ ⋃ i : Fin n,
          {x ∈ A | (ν₁ i m).rnDeriv μ x < ENNReal.ofReal (c_hi / 2)} :=
        fun x ⟨hxA, hxnot⟩ ↦ by
          have hex : ∃ i, (ν₁ i m).rnDeriv μ x < ENNReal.ofReal (c_hi / 2) := by
            by_contra! hall; exact hxnot ⟨hxA, mem_iInter.mpr fun i ↦ hall i⟩
          obtain ⟨i, hi⟩ := hex; exact mem_iUnion.mpr ⟨i, hxA, hi⟩
      refine ((measure_mono hsub).trans (measure_iUnion_fintype_le μ _)).trans_lt
        ((Finset.sum_le_sum fun i _ ↦ h_bad i).trans_lt ?_)
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        show (n : ℝ) * (1 / (2 * (n : ℝ)) * (μ A).toReal) = (μ A).toReal / 2 by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp]
      conv_rhs => rw [← ENNReal.ofReal_toReal hμA_lt.ne]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr (half_lt_self hpos_r)
    by_contra! h0
    have hle : μ A ≤ μ (A \ G₀) + μ G₀ :=
      (measure_mono fun x hx ↦ (em (x ∈ G₀)).elim Or.inr (fun h ↦ Or.inl ⟨hx, h⟩)).trans
        (measure_union_le _ _)
    rw [nonpos_iff_eq_zero.mp h0, add_zero] at hle; exact not_le_of_gt hdiff_lt hle
  obtain ⟨G, hG_sub, hG_comp, hG_pos⟩ :=
    exists_isCompact_subset_pos hG₀_meas (measure_ne_top μ G₀) hG₀_pos
  exact ⟨m, G, hG_comp, hG_sub.trans inter_subset_left, hG_pos, fun i x hx ↦
    mem_iInter.mp (hG_sub hx).2 i⟩

/-- **Layer-openness theorem**: given `M_lay + 1` nested compact sets `K_seq` satisfying an upper
`n`-regular ball bound `μ (ball x r) ≤ C₀ r^n` and an inductive chaining property `h_chain`
with target radius `Φ * s` and error `(Φ / 2) * s` on `μ`-mass `≥ c_min * s^n`, if
`4 * C₀ * 20^n / c_min ≤ M_lay`, then `f '' (ball x₀ r ∩ K_seq 0)` satisfies
`(3/4)`-openness density inside `ball (f x₀) ((Φ / 8) * r)` for every `x₀ ∈ K_seq M_lay` and
`0 < r < r₀`. -/
theorem openness_of_compact_layers {K : Type*} [MetricSpace K] [MeasurableSpace K]
    [BorelSpace K] {n M_lay : ℕ} (hn : 1 ≤ n) {μ : Measure K}
    {f : K → EuclideanSpace ℝ (Fin n)} (hf_cont : Continuous f)
    {C₀ r₀ Φ c_min : ℝ} (hC₀ : 0 < C₀) (hΦ : 0 < Φ) (hc_min : 0 < c_min)
    (hM_lay : 4 * C₀ * 20 ^ n / c_min ≤ (M_lay : ℝ))
    (K_seq : Fin (M_lay + 1) → Set K)
    (hup : ∀ x ∈ K_seq ⟨M_lay, Nat.lt_succ_self _⟩,
      ∀ r ∈ Ioo (0 : ℝ) r₀, μ (ball x r) ≤ ENNReal.ofReal (C₀ * r ^ n))
    (hK_comp : ∀ m, IsCompact (K_seq m))
    (hK_mono : ∀ m : Fin M_lay, K_seq m.succ ⊆ K_seq m.castSucc)
    (h_chain : ∀ (m : Fin M_lay) {x : K}, x ∈ K_seq m.succ →
      ∀ {s : ℝ}, 0 < s → s < r₀ → ∀ {u : EuclideanSpace ℝ (Fin n)},
      ‖u‖ ≤ Φ * s →
      ∃ B_end : Set K, IsCompact B_end ∧ B_end ⊆ K_seq m.castSucc ∩ ball x s ∧
        ENNReal.ofReal (c_min * s ^ n) ≤ μ B_end ∧
        ∀ y ∈ B_end, dist (f y) (f x + u) ≤ (Φ / 2) * s)
    {x₀ : K} (hx₀ : x₀ ∈ K_seq ⟨M_lay, Nat.lt_succ_self _⟩) {r : ℝ} (hr_pos : 0 < r)
    (hr_r0 : r < r₀) :
    ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x₀) ((Φ / 8) * r)) ≤
      volume (ball (f x₀) ((Φ / 8) * r) ∩ f '' (ball x₀ r ∩ K_seq 0)) := by
  classical
  have : Fact (1 ≤ n) := ⟨hn⟩
  let β := Φ / 8
  have hβ : 0 < β := by positivity
  let rad (m : ℕ) : ℝ := (3 / 4 - (1 / 4) * (1 / 2 : ℝ) ^ (M_lay - m)) * r
  have hrad_pos (m : ℕ) (hm : m ≤ M_lay) : 0 < rad m := by
    have hpow : (1 / 2 : ℝ) ^ (M_lay - m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_pos (by linarith) hr_pos
  have hrad_lt (m : ℕ) : rad m < r := by
    have hpow : 0 < (1 / 2 : ℝ) ^ (M_lay - m) := by positivity
    exact mul_lt_of_lt_one_left hr_pos (by linarith)
  have hrad_step (m : ℕ) (hm : m < M_lay) :
      rad m - rad (m + 1) = (1 / 2 : ℝ) ^ (M_lay - (m + 1)) * (r / 8) := by
    have hexp : M_lay - m = (M_lay - (m + 1)) + 1 := by omega
    dsimp [rad]; rw [hexp, pow_succ]; ring
  let F_lay (m : Fin (M_lay + 1)) : Set (EuclideanSpace ℝ (Fin n)) :=
    f '' (closedBall x₀ (rad m.val) ∩ K_seq m)
  have hF_comp (m : Fin (M_lay + 1)) : IsCompact (F_lay m) :=
    ((hK_comp m).inter_left isClosed_closedBall).image hf_cont
  have hx₀_mem (m : Fin (M_lay + 1)) : x₀ ∈ K_seq m := by
    have hdesc : ∀ k (hk : m.val + k ≤ M_lay),
        x₀ ∈ K_seq ⟨m.val + k, Nat.lt_succ_of_le hk⟩ → x₀ ∈ K_seq m := fun k ↦ by
      induction k with
      | zero => intro hk hx; simpa using hx
      | succ k ih =>
        intro hk hx
        exact ih (Nat.le_of_succ_le hk)
          (hK_mono ⟨m.val + k, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk⟩ hx)
    have htop : x₀ ∈ K_seq ⟨m.val + (M_lay - m.val), Nat.lt_succ_of_le (by omega)⟩ := by
      simpa only [Nat.add_sub_cancel' (Nat.le_of_lt_succ m.isLt)] using hx₀
    exact hdesc (M_lay - m.val) (by omega) htop
  have hF_ne (m : Fin (M_lay + 1)) : (F_lay m).Nonempty :=
    ⟨f x₀, x₀, ⟨mem_closedBall_self (hrad_pos m.val (Nat.le_of_lt_succ m.isLt)).le,
      hx₀_mem m⟩, rfl⟩
  have hF_mono (m : Fin M_lay) : F_lay m.succ ⊆ F_lay m.castSucc := by
    rintro _ ⟨x, ⟨hxcb, hxK⟩, rfl⟩
    refine ⟨x, ⟨closedBall_subset_closedBall ?_ hxcb, hK_mono m hxK⟩, rfl⟩
    have hrad := hrad_step m.val m.isLt
    have hpos_step : 0 < (1 / 2 : ℝ) ^ (M_lay - (m.val + 1)) * (r / 8) := by positivity
    simp only [Fin.val_castSucc, Fin.val_succ]; linarith
  have hF_le : ∀ {a b : Fin (M_lay + 1)}, a.val ≤ b.val → F_lay b ⊆ F_lay a :=
    fun {a b} hab ↦ by
      have h_aux : ∀ k (hk : a.val + k ≤ M_lay),
          F_lay ⟨a.val + k, Nat.lt_succ_of_le hk⟩ ⊆ F_lay a := fun k ↦ by
        induction k with
        | zero => intro hk; simp
        | succ k ih =>
          intro hk
          exact (hF_mono ⟨a.val + k, Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hk⟩).trans
            (ih (Nat.le_of_succ_le hk))
      have hb_eq :
          (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le (by omega)⟩ : Fin (M_lay + 1)) = b := by
        ext; simp; omega
      simpa only [hb_eq] using h_aux (b.val - a.val) (by omega)
  let d_lay (m : Fin (M_lay + 1)) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
    Metric.infDist y (F_lay m)
  let U_0 : Set (EuclideanSpace ℝ (Fin n)) := ball (f x₀) (β * r) \ F_lay 0
  have hd_pos (m : Fin (M_lay + 1)) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ U_0) :
      0 < d_lay m y :=
    ((hF_comp m).isClosed.notMem_iff_infDist_pos (hF_ne m)).mp
      fun h ↦ hy.2 (hF_le (Nat.zero_le m.val) h)
  have h_dist_down : ∀ k (hk : k ≤ M_lay) {y : EuclideanSpace ℝ (Fin n)},
      y ∈ ball (f x₀) (β * r) →
      d_lay ⟨M_lay - k, by omega⟩ y < (1 / 2 : ℝ) ^ k * (β * r) := by
    intro k hk y hy
    induction k with
    | zero =>
      have hx_mem : f x₀ ∈ F_lay ⟨M_lay - 0, by omega⟩ :=
        ⟨x₀, ⟨mem_closedBall_self (hrad_pos (M_lay - 0) (by omega)).le,
          by simpa only [Nat.sub_zero] using hx₀⟩, rfl⟩
      simpa only [pow_zero, one_mul] using
        (Metric.infDist_le_dist_of_mem hx_mem).trans_lt (mem_ball.mp hy)
    | succ k ih =>
      have h_prev := ih (Nat.le_of_succ_le hk)
      let m_idx : Fin M_lay := ⟨M_lay - (k + 1), by omega⟩
      have hm_eq : m_idx.succ = ⟨M_lay - k, by omega⟩ := by ext; simp [m_idx]; omega
      by_cases hy0 : d_lay m_idx.succ y = 0
      · have hyF' : y ∈ F_lay m_idx.castSucc :=
          hF_mono m_idx (((hF_comp m_idx.succ).isClosed.mem_iff_infDist_zero
            (hF_ne m_idx.succ)).mpr hy0)
        change Metric.infDist y (F_lay m_idx.castSucc) < _
        rw [Metric.infDist_zero_of_mem hyF']
        positivity
      · have hd_p : 0 < d_lay m_idx.succ y := lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hy0)
        obtain ⟨z, hzF, hz_eq⟩ :=
          (hF_comp m_idx.succ).exists_infDist_eq_dist (hF_ne m_idx.succ) y
        obtain ⟨x_z, ⟨hxz_cb, hxz_K⟩, rfl⟩ := hzF
        let s := d_lay m_idx.succ y / Φ
        have hs_pos : 0 < s := div_pos hd_p hΦ
        have hs_lt_step : s < rad m_idx.val - rad (m_idx.val + 1) := by
          rw [hrad_step m_idx.val m_idx.isLt,
            show M_lay - (m_idx.val + 1) = k by dsimp [m_idx]; omega]
          calc s = d_lay m_idx.succ y / Φ := rfl
            _ < ((1 / 2 : ℝ) ^ k * (β * r)) / Φ := div_lt_div_of_pos_right (by rwa [hm_eq]) hΦ
            _ = (1 / 2 : ℝ) ^ k * (r / 8) := by dsimp [β]; field_simp
        have hs_lt_r : s < r := hs_lt_step.trans_le (by
          have := hrad_pos (m_idx.val + 1) m_idx.isLt; linarith [hrad_lt m_idx.val])
        have hu_norm : ‖y - f x_z‖ ≤ Φ * s := by
          rw [← dist_eq_norm, ← hz_eq]; dsimp [s, d_lay]; rw [mul_div_cancel₀ _ hΦ.ne']
        obtain ⟨B_end, _, hB_sub, hB_lb, hB_img⟩ :=
          h_chain m_idx hxz_K hs_pos (hs_lt_r.trans hr_r0) hu_norm
        have hB_ne : B_end.Nonempty := ne_empty_iff_nonempty.mp fun h ↦ by
          have : (0 : ℝ≥0∞) < ENNReal.ofReal (c_min * s ^ n) :=
            ENNReal.ofReal_pos.mpr (mul_pos hc_min (pow_pos hs_pos n))
          rw [h, measure_empty] at hB_lb; exact not_lt_of_ge hB_lb this
        obtain ⟨p, hpB⟩ := hB_ne
        have hp_cb : p ∈ closedBall x₀ (rad m_idx.val) := by
          have hp_ball : dist p x_z < s := mem_ball.mp (hB_sub hpB).2
          have hxz_d : dist x_z x₀ ≤ rad (m_idx.val + 1) := by
            simpa only [Fin.val_succ] using mem_closedBall.mp hxz_cb
          exact mem_closedBall.mpr (le_trans (dist_triangle p x_z x₀) (by linarith))
        have hfp_F : f p ∈ F_lay m_idx.castSucc := ⟨p, ⟨hp_cb, (hB_sub hpB).1⟩, rfl⟩
        have hdist_le : dist y (f p) ≤ d_lay m_idx.succ y / 2 := by
          have h1 := hB_img p hpB
          rw [show f x_z + (y - f x_z) = y by abel, dist_comm] at h1
          exact h1.trans_eq (by dsimp [s]; field_simp [hΦ.ne'])
        calc d_lay m_idx.castSucc y ≤ dist y (f p) := Metric.infDist_le_dist_of_mem hfp_F
          _ ≤ d_lay m_idx.succ y / 2 := hdist_le
          _ < ((1 / 2 : ℝ) ^ k * (β * r)) / 2 := div_lt_div_of_pos_right (by rwa [hm_eq]) two_pos
          _ = (1 / 2 : ℝ) ^ (k + 1) * (β * r) := by rw [pow_succ]; ring
  let B_choice (m : Fin M_lay) (y : EuclideanSpace ℝ (Fin n)) (hy : y ∈ U_0) :
      {B_end : Set K //
        IsCompact B_end ∧ B_end ⊆ closedBall x₀ (rad 0) ∩ K_seq m.castSucc ∧
        f '' B_end ⊆ F_lay m.castSucc ∩ closedBall y (d_lay m.succ y / 2) ∧
        ENNReal.ofReal (c_min * (d_lay m.succ y / Φ) ^ n) ≤ μ B_end} := by
    have hdm_lt : d_lay m.succ y < (1 / 2 : ℝ) ^ (M_lay - m.succ.val) * (β * r) := by
      have hm_idx : (⟨M_lay - (M_lay - m.succ.val), by omega⟩ : Fin (M_lay + 1)) = m.succ := by
        ext; simp; omega
      simpa only [hm_idx] using h_dist_down (M_lay - m.succ.val) (by omega) hy.1
    let h_inf := (hF_comp m.succ).exists_infDist_eq_dist (hF_ne m.succ) y
    let z := Classical.choose h_inf
    have hz_spec := Classical.choose_spec h_inf
    let x_z := Classical.choose hz_spec.1
    have hx_z_spec := Classical.choose_spec hz_spec.1
    have hxz_cb : x_z ∈ closedBall x₀ (rad m.succ.val) := hx_z_spec.1.1
    have hxz_K : x_z ∈ K_seq m.succ := hx_z_spec.1.2
    have hz_eq : d_lay m.succ y = dist y (f x_z) := by
      dsimp [d_lay]; rw [hz_spec.2, hx_z_spec.2]
    let s := d_lay m.succ y / Φ
    have hs_pos : 0 < s := div_pos (hd_pos m.succ hy) hΦ
    have hs_lt_step : s < rad m.val - rad (m.val + 1) := by
      rw [hrad_step m.val m.isLt]
      calc s = d_lay m.succ y / Φ := rfl
        _ < ((1 / 2 : ℝ) ^ (M_lay - m.succ.val) * (β * r)) / Φ :=
            div_lt_div_of_pos_right hdm_lt hΦ
        _ = (1 / 2 : ℝ) ^ (M_lay - (m.val + 1)) * (r / 8) := by dsimp [β]; field_simp
    have hs_lt_r : s < r :=
      hs_lt_step.trans_le (by have := hrad_pos (m.val + 1) m.isLt; linarith [hrad_lt m.val])
    have hu_norm : ‖y - f x_z‖ ≤ Φ * s := by
      rw [← dist_eq_norm, ← hz_eq]; dsimp [s, d_lay]; rw [mul_div_cancel₀ _ hΦ.ne']
    let h_ex := h_chain m hxz_K hs_pos (hs_lt_r.trans hr_r0) hu_norm
    let B_end := Classical.choose h_ex
    have hB_spec := Classical.choose_spec h_ex
    have hB_cb : ∀ p ∈ B_end, p ∈ closedBall x₀ (rad m.val) := fun p hp ↦ by
      have hp_ball : dist p x_z < s := mem_ball.mp (hB_spec.2.1 hp).2
      have hxz_d : dist x_z x₀ ≤ rad (m.val + 1) := by
        simpa only [Fin.val_succ] using mem_closedBall.mp hxz_cb
      exact mem_closedBall.mpr (le_trans (dist_triangle p x_z x₀) (by linarith))
    have hrad_m_le : rad m.val ≤ rad 0 := by
      have hpow : (1 / 2 : ℝ) ^ M_lay ≤ (1 / 2 : ℝ) ^ (M_lay - m.val) := by
        simpa only [Nat.sub_zero] using
          pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            (Nat.sub_le M_lay m.val)
      dsimp [rad]; nlinarith [hr_pos]
    refine ⟨B_end, hB_spec.1, fun p hp ↦ ⟨closedBall_subset_closedBall hrad_m_le (hB_cb p hp),
      (hB_spec.2.1 hp).1⟩, ?_, hB_spec.2.2.1⟩
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨⟨p, ⟨by simpa only [Fin.val_castSucc] using hB_cb p hp,
      (hB_spec.2.1 hp).1⟩, rfl⟩, ?_⟩
    have h1 := hB_spec.2.2.2 p hp
    rw [show f x_z + (y - f x_z) = y by abel] at h1
    exact mem_closedBall.mpr (h1.trans_eq (by dsimp [s]; field_simp [hΦ.ne']))
  have hvitali (m : Fin M_lay) : ∃ t_sub ⊆ U_0, t_sub.Countable ∧
      (t_sub.PairwiseDisjoint fun y ↦ closedBall y (d_lay m.succ y / 2)) ∧
      U_0 ⊆ ⋃ y ∈ t_sub, closedBall y (2 * d_lay m.succ y) := by
    have hbd : ∀ y ∈ U_0, d_lay m.succ y / 2 ≤ β * r / 2 := fun y hy ↦ by
      have hx_mem : f x₀ ∈ F_lay m.succ :=
        ⟨x₀, ⟨mem_closedBall_self (hrad_pos m.succ.val (Nat.le_of_lt_succ m.succ.isLt)).le,
          hx₀_mem m.succ⟩, rfl⟩
      have h1 := (Metric.infDist_le_dist_of_mem hx_mem).trans_lt (mem_ball.mp hy.1)
      linarith
    obtain ⟨t_sub, ht_sub, ht_disj, ht_cov⟩ :=
      Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall U_0 id
        (fun y ↦ d_lay m.succ y / 2) (β * r / 2) hbd 4 (by norm_num)
    have ht_open_disj : t_sub.PairwiseDisjoint fun y ↦ ball y (d_lay m.succ y / 2) :=
      ht_disj.mono fun y ↦ ball_subset_closedBall
    have ht_cnt : t_sub.Countable := ht_open_disj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      fun y hy ↦ ⟨y, mem_ball_self (half_pos (hd_pos m.succ (ht_sub hy)))⟩
    refine ⟨t_sub, ht_sub, ht_cnt, ht_disj, fun y hy ↦ ?_⟩
    obtain ⟨b, hb, hsub⟩ := ht_cov y hy
    refine mem_iUnion₂.mpr ⟨b, hb, closedBall_subset_closedBall
      (by linarith [hd_pos m.succ (ht_sub hb)])
      (hsub (mem_closedBall_self (half_pos (hd_pos m.succ hy)).le))⟩
  choose t_sub ht_sub ht_cnt ht_disj ht_cov using hvitali
  let vol1 : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal
  have hvol1_pos : 0 < vol1 := ENNReal.toReal_pos
    (isOpen_ball.measure_pos volume ⟨0, mem_ball_self one_pos⟩).ne' measure_ball_lt_top.ne
  have h_U0_le (m : Fin M_lay) : volume U_0 ≤
      ENNReal.ofReal (4 ^ n * vol1) *
        ∑' y : t_sub m, ENNReal.ofReal ((d_lay m.succ y.val / 2) ^ n) := by
    have h1 : volume U_0 ≤
        ∑' y : t_sub m, volume (closedBall y.val (4 * (d_lay m.succ y.val / 2))) := by
      have hcov' : U_0 ⊆ ⋃ y : t_sub m, closedBall y.val (4 * (d_lay m.succ y.val / 2)) := by
        intro y hy; obtain ⟨b, hb, hbc⟩ := mem_iUnion₂.mp (ht_cov m hy)
        have hcb_eq : 4 * (d_lay m.succ b / 2) = 2 * d_lay m.succ b := by ring
        exact mem_iUnion.mpr ⟨⟨b, hb⟩, by rwa [hcb_eq]⟩
      have : Countable (t_sub m) := (ht_cnt m).to_subtype
      exact (measure_mono hcov').trans (measure_iUnion_le _)
    refine h1.trans ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun y ↦ ?_
    have hpos_r : 0 < d_lay m.succ y.val / 2 := half_pos (hd_pos m.succ (ht_sub m y.property))
    rw [volume_closedBall_euclideanSpace y.val (by positivity),
      show volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal vol1 from
        (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]; ring_nf; rfl
  have h_disj_all :
      (Set.univ : Set (Σ m : Fin M_lay, t_sub m)).PairwiseDisjoint
        fun p ↦ (B_choice p.1 p.2.val (ht_sub p.1 p.2.property)).val := by
    rintro ⟨m₁, y₁, hy₁⟩ _ ⟨m₂, y₂, hy₂⟩ _ hne
    rcases lt_trichotomy m₁.val m₂.val with hm | hm_eq | hm
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      have hz1_img := ((B_choice m₁ y₁ (ht_sub m₁ hy₁)).property.2.2.1 ⟨z, hz1, rfl⟩).2
      have hz2_F := ((B_choice m₂ y₂ (ht_sub m₂ hy₂)).property.2.2.1 ⟨z, hz2, rfl⟩).1
      have h_inf := Metric.infDist_le_dist_of_mem (x := y₁)
        (hF_le (show (m₁.succ : ℕ) ≤ (m₂.castSucc : ℕ) by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega) hz2_F)
      have h_cb : dist (f z) y₁ ≤ d_lay m₁.succ y₁ / 2 := mem_closedBall.mp hz1_img
      rw [dist_comm] at h_inf
      linarith [hd_pos m₁.succ (ht_sub m₁ hy₁)]
    · obtain rfl : m₁ = m₂ := Fin.ext hm_eq
      have hy_ne : y₁ ≠ y₂ := fun h ↦ hne (by subst h; rfl)
      exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ Set.disjoint_left.mp
        (ht_disj m₁ hy₁ hy₂ hy_ne)
        ((B_choice m₁ y₁ (ht_sub m₁ hy₁)).property.2.2.1 ⟨z, hz1, rfl⟩).2
        ((B_choice m₁ y₂ (ht_sub m₁ hy₂)).property.2.2.1 ⟨z, hz2, rfl⟩).2
    · refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
      have hz2_img := ((B_choice m₂ y₂ (ht_sub m₂ hy₂)).property.2.2.1 ⟨z, hz2, rfl⟩).2
      have hz1_F := ((B_choice m₁ y₁ (ht_sub m₁ hy₁)).property.2.2.1 ⟨z, hz1, rfl⟩).1
      have h_inf := Metric.infDist_le_dist_of_mem (x := y₂)
        (hF_le (show (m₂.succ : ℕ) ≤ (m₁.castSucc : ℕ) by
          simp only [Fin.val_succ, Fin.val_castSucc]; omega) hz1_F)
      have h_cb : dist (f z) y₂ ≤ d_lay m₂.succ y₂ / 2 := mem_closedBall.mp hz2_img
      rw [dist_comm] at h_inf
      linarith [hd_pos m₂.succ (ht_sub m₂ hy₂)]
  have (m : Fin M_lay) : Countable (t_sub m) := (ht_cnt m).to_subtype
  have h_sum_total : ∑ m : Fin M_lay, ∑' y : t_sub m,
      μ (B_choice m y.val (ht_sub m y.property)).val ≤ ENNReal.ofReal (C₀ * r ^ n) := by
    have h_tsum_le : (∑' p : (Σ m : Fin M_lay, t_sub m),
        μ (B_choice p.1 p.2.val (ht_sub p.1 p.2.property)).val) ≤ μ (ball x₀ r) := by
      rw [← measure_iUnion (fun a b hab ↦ h_disj_all (mem_univ a) (mem_univ b) hab)
        (fun p ↦
          (B_choice p.1 p.2.val (ht_sub p.1 p.2.property)).property.1.isClosed.measurableSet)]
      refine measure_mono (iUnion_subset fun p z hz ↦ ?_)
      have h1 := ((B_choice p.1 p.2.val (ht_sub p.1 p.2.property)).property.2.1 hz).1
      exact mem_ball.mpr ((mem_closedBall.mp h1).trans_lt (hrad_lt 0))
    have h_sigma : ∑' p : (Σ m : Fin M_lay, t_sub m),
        μ (B_choice p.1 p.2.val (ht_sub p.1 p.2.property)).val =
        ∑ m : Fin M_lay, ∑' y : t_sub m, μ (B_choice m y.val (ht_sub m y.property)).val := by
      rw [tsum_sigma', tsum_fintype]
    rw [← h_sigma]
    exact h_tsum_le.trans (hup x₀ hx₀ r ⟨hr_pos, hr_r0⟩)
  have h_layer_lb (m : Fin M_lay) :
      ENNReal.ofReal (c_min / ((2 * Φ) ^ n * vol1)) * volume U_0 ≤
        ∑' y : t_sub m, μ (B_choice m y.val (ht_sub m y.property)).val := by
    have h1 : ENNReal.ofReal (c_min * (2 / Φ) ^ n) *
        ∑' y : t_sub m, ENNReal.ofReal ((d_lay m.succ y.val / 2) ^ n) ≤
        ∑' y : t_sub m, μ (B_choice m y.val (ht_sub m y.property)).val := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun y ↦ ?_
      refine le_trans ?_ (B_choice m y.val (ht_sub m y.property)).property.2.2.2
      rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc, ← mul_pow, show (2 / Φ) * (d_lay m.succ y.val / 2) = d_lay m.succ y.val / Φ by
        field_simp [hΦ.ne']]
    refine le_trans ?_ h1
    have h2 : ENNReal.ofReal (c_min / ((2 * Φ) ^ n * vol1)) *
        ENNReal.ofReal (4 ^ n * vol1) = ENNReal.ofReal (c_min * (2 / Φ) ^ n) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [div_pow, mul_pow, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
      field_simp [hΦ.ne', hvol1_pos.ne']
    calc ENNReal.ofReal (c_min / ((2 * Φ) ^ n * vol1)) * volume U_0
        ≤ ENNReal.ofReal (c_min / ((2 * Φ) ^ n * vol1)) *
            (ENNReal.ofReal (4 ^ n * vol1) *
              ∑' y : t_sub m, ENNReal.ofReal ((d_lay m.succ y.val / 2) ^ n)) :=
          mul_le_mul_of_nonneg_left (h_U0_le m) bot_le
      _ = ENNReal.ofReal (c_min * (2 / Φ) ^ n) *
            ∑' y : t_sub m, ENNReal.ofReal ((d_lay m.succ y.val / 2) ^ n) := by
          rw [← mul_assoc, h2]
  have h_U0_bound :
      volume U_0 ≤ ENNReal.ofReal (1 / 4 : ℝ) * volume (ball (f x₀) (β * r)) := by
    have hM_pos : 0 < (M_lay : ℝ) := lt_of_lt_of_le (by positivity) hM_lay
    have h_all : ENNReal.ofReal ((M_lay : ℝ) * c_min / ((2 * Φ) ^ n * vol1)) * volume U_0 ≤
        ENNReal.ofReal (C₀ * r ^ n) := by
      have hsum_lb := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ h_layer_lb m
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
        ← ENNReal.ofReal_natCast M_lay, ← ENNReal.ofReal_mul (Nat.cast_nonneg M_lay)] at hsum_lb
      exact (le_of_eq_of_le (by congr 2; ring) hsum_lb).trans h_sum_total
    have h_vol_ball : volume (ball (f x₀) (β * r)) = ENNReal.ofReal (vol1 * β ^ n * r ^ n) := by
      rw [Measure.addHaar_ball_of_pos volume (f x₀) (mul_pos hβ hr_pos),
        finrank_euclideanSpace_fin,
        show volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) = ENNReal.ofReal vol1 from
          (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow]; ring
    have hU0_fin : volume U_0 ≠ ⊤ :=
      (measure_mono sdiff_subset |>.trans_lt measure_ball_lt_top).ne
    have h_real : (volume U_0).toReal ≤ (1 / 4 : ℝ) * (vol1 * β ^ n * r ^ n) := by
      have h_r := ENNReal.toReal_mono ENNReal.ofReal_ne_top h_all
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity)] at h_r
      have hcoef : 0 < (M_lay : ℝ) * c_min / ((2 * Φ) ^ n * vol1) := by positivity
      have h_div : (volume U_0).toReal ≤
          C₀ * r ^ n * ((2 * Φ) ^ n * vol1) / ((M_lay : ℝ) * c_min) := by
        rw [le_div_iff₀ (by positivity)]
        calc (volume U_0).toReal * ((M_lay : ℝ) * c_min)
            = ((M_lay : ℝ) * c_min / ((2 * Φ) ^ n * vol1) * (volume U_0).toReal) *
                ((2 * Φ) ^ n * vol1) := by field_simp [hΦ.ne', hvol1_pos.ne']
          _ ≤ (C₀ * r ^ n) * ((2 * Φ) ^ n * vol1) :=
              mul_le_mul_of_nonneg_right h_r (by positivity)
      refine h_div.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h16 : (16 : ℝ) ^ n ≤ 20 ^ n := by gcongr; norm_num
      calc C₀ * r ^ n * ((2 * Φ) ^ n * vol1)
          = (4 * C₀ * 16 ^ n / c_min) * (c_min * ((1 / 4 : ℝ) * (vol1 * β ^ n * r ^ n))) := by
            dsimp [β]; rw [div_pow, mul_pow, show (16 : ℝ) ^ n = (8 : ℝ) ^ n * 2 ^ n by
              rw [← mul_pow]; norm_num]; field_simp [hc_min.ne']
        _ ≤ (4 * C₀ * 20 ^ n / c_min) *
              (c_min * ((1 / 4 : ℝ) * (vol1 * β ^ n * r ^ n))) := by
            gcongr
        _ ≤ (M_lay : ℝ) * (c_min * ((1 / 4 : ℝ) * (vol1 * β ^ n * r ^ n))) := by
            gcongr
        _ = (1 / 4 : ℝ) * (vol1 * β ^ n * r ^ n) * ((M_lay : ℝ) * c_min) := by ring
    rw [h_vol_ball, ← ENNReal.ofReal_toReal hU0_fin, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal h_real
  have hcov_ball : ball (f x₀) (β * r) ⊆
      U_0 ∪ (ball (f x₀) (β * r) ∩ f '' (ball x₀ r ∩ K_seq 0)) := by
    intro y hy
    by_cases hyF : y ∈ F_lay 0
    · obtain ⟨p, ⟨hpcb, hpK⟩, rfl⟩ := hyF
      exact Or.inr ⟨hy, p,
        ⟨mem_ball.mpr ((mem_closedBall.mp hpcb).trans_lt (hrad_lt 0)), hpK⟩, rfl⟩
    · exact Or.inl ⟨hy, hyF⟩
  have h_sum_ball : volume (ball (f x₀) (β * r)) ≤
      ENNReal.ofReal (1 / 4 : ℝ) * volume (ball (f x₀) (β * r)) +
        volume (ball (f x₀) (β * r) ∩ f '' (ball x₀ r ∩ K_seq 0)) :=
    (measure_mono hcov_ball).trans ((measure_union_le _ _).trans (add_le_add h_U0_bound le_rfl))
  have h_split_1 : volume (ball (f x₀) (β * r)) =
      ENNReal.ofReal (1 / 4 : ℝ) * volume (ball (f x₀) (β * r)) +
        ENNReal.ofReal (3 / 4 : ℝ) * volume (ball (f x₀) (β * r)) := by
    rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, ENNReal.ofReal_one, one_mul]
  nth_rw 1 [h_split_1] at h_sum_ball
  exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_ball_lt_top.ne)).mp h_sum_ball

end DensityAndLayers

end MeasureTheory

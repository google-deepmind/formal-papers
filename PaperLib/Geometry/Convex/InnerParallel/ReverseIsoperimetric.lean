module

public import PaperLib.Geometry.Convex.InnerParallel.Basic
public import PaperLib.Geometry.Convex.InnerParallel.ReverseInradius
public import PaperLib.Geometry.SpaceForm.CutoffVariation

/-!
# Inner Parallel Curvature Scaling and the Euclidean Reverse Isoperimetric Inequality

This module establishes the inner-parallel curvature scaling law for Euclidean $\lambda$-convex
bodies and lenses and proves the Euclidean reverse isoperimetric inequality
(`volume.real L ≤ volume.real K` with $\lambda$-convex lens rigidity) for all dimensions $n \ge 2$
and curvatures $\lambda > 0$.

## Main declarations

- `Convex.closedBall_subset_closedBall_iff_dist`:
  ball-inclusion characterization `closedBall x t ⊆ closedBall z R ↔ dist x z ≤ R - t`.
- `Convex.innerParallel_isLambdaConvexBody`, `Convex.innerParallel_isLambdaLens`:
  curvature scaling $K_t$ is $\frac{\lambda}{1 - \lambda t}$-convex for $t \in [0, r(K))$.
- `Convex.euclidean_cutoffArea_zero_le`, `Convex.euclidean_key_comparison`,
  `Convex.euclidean_cutoffVolAtArea_strictMono`, `Convex.euclidean_reverse_isoperimetric`,
  `Convex.euclidean_reverse_isoperimetric_hausdorff`:
  Euclidean reverse isoperimetric inequality (`volume.real L ≤ volume.real K` and `μHE[n]`) with
  lens rigidity.
- `Convex.euclidean_reverse_isoperimetric_lens_witness`:
  non-vacuity witness for inner-parallel curvature scaling and reverse isoperimetric comparison.

## References

* Kostiantyn Drach, Kateryna Tatarko, *Stability of reverse isoperimetric inequalities in the
  plane: Area, Cheeger, and inradius*, arXiv:2410.06096 (2026) (source licensed under CC BY
  4.0).
-/

public section
noncomputable section

open MeasureTheory Metric Set Filter Module Function
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Convex

/-! ### Section 1: Inner-parallel curvature scaling for $\lambda$-convex bodies and lenses -/

section InnerParallelScaling

/-- In a real normed space, a closed ball of radius $t \ge 0$ centered at $x$ is contained in a
closed ball of radius $R \ge t$ centered at $z$ if and only if `dist x z ≤ R - t`. -/
theorem closedBall_subset_closedBall_iff_dist {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {x z : E} {t R : ℝ} (ht : 0 ≤ t) (htR : t ≤ R) :
    Metric.closedBall x t ⊆ Metric.closedBall z R ↔ dist x z ≤ R - t := by
  refine ⟨fun hsub ↦ ?_, fun hle y hy ↦ (dist_triangle y x z).trans (by
    linarith [mem_closedBall.mp hy])⟩
  by_cases hxz : x = z
  · simp [hxz, sub_nonneg.mpr htR]
  · have hpos : 0 < dist x z := dist_pos.mpr hxz
    let u : E := (t / dist x z) • (x - z)
    have hu_norm : ‖u‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg ht hpos.le), ← dist_eq_norm,
        div_mul_cancel₀ t hpos.ne']
    have hdist := mem_closedBall.mp (hsub (by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, hu_norm]))
    rw [dist_eq_norm, show x + u - z = (1 + t / dist x z) • (x - z) by simp only [u]; module,
      norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm, add_mul, one_mul,
      div_mul_cancel₀ t hpos.ne'] at hdist
    linarith

/-- Curvature scaling of inner parallel bodies: for $n \ge 2$, $\lambda > 0$, a $\lambda$-convex
body $K \subseteq \mathbb{R}^n$, and $t \in [0, r(K))$, the inner parallel body
`innerParallel t K` is a $\frac{\lambda}{1 - \lambda t}$-convex body. -/
theorem innerParallel_isLambdaConvexBody {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (SpaceForm.inradius K)) :
    IsLambdaConvexBody (lam / (1 - lam * t)) (innerParallel t K) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  have ht_lt : t < 1 / lam :=
    ht.2.trans_le (inradius_le_one_div_of_isLambdaConvexBody hn hlam hK)
  have h1mt_pos : 0 < 1 - lam * t := by
    have h1 := mul_lt_mul_of_pos_left ht_lt hlam
    rw [mul_one_div_cancel hlam.ne'] at h1; linarith
  have hinv_eq : 1 / (lam / (1 - lam * t)) = 1 / lam - t := by
    field_simp [hlam.ne', h1mt_pos.ne']
  have hcpt : IsCompact (innerParallel t K) := isCompact_innerParallel hK.1 ht.1
  have hglob_K := hK.isGloballyLambdaConvex hn hlam
  have hsInter := (isGloballyLambdaConvex_iff_eq_sInter hlam hK.1.isClosed hK.2.2.1).mp hglob_K
  let Z : Set E := {z : E | K ⊆ Metric.closedBall z (1 / lam)}
  have hKt_eq : innerParallel t K = ⋂ z ∈ Z, Metric.closedBall z (1 / lam - t) := by
    ext x; rw [mem_innerParallel, mem_iInter₂]
    refine ⟨fun hx z hz ↦
      (closedBall_subset_closedBall_iff_dist ht.1 ht_lt.le).mp (hx.trans hz), fun hx y hy ↦ ?_⟩
    rw [hsInter]; rintro B ⟨z, rfl, hzZ⟩
    exact (closedBall_subset_closedBall_iff_dist ht.1 ht_lt.le).mpr (hx z hzZ) hy
  have hglob_Kt : IsGloballyLambdaConvex (lam / (1 - lam * t)) (innerParallel t K) :=
    fun p hp ↦ by
      have hp_mem : p ∈ innerParallel t K := frontier_subset_iff_isClosed.mpr hcpt.isClosed hp
      have hp_not_int : p ∉ interior (innerParallel t K) := hp.2
      rw [interior_innerParallel_eq hK.1.isBounded ht.1, mem_ofPred_eq, not_and, not_lt]
        at hp_not_int
      rcases ht.1.eq_or_lt with rfl | ht_pos
      · rw [innerParallel_zero] at hp hp_mem ⊢
        obtain ⟨z, hpz, hKz⟩ := hglob_K p hp
        exact ⟨z, by simpa [hinv_eq] using hpz, fun x hx ↦ by
          simpa [hinv_eq, innerParallel_zero] using hKz hx⟩
      · have hp_int_K : p ∈ interior K := interior_mono (hp_mem : Metric.closedBall p t ⊆ K)
          (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds p ht_pos))
        have hKcompl_ne : Kᶜ.Nonempty := by
          obtain ⟨R₀, hR₀⟩ := hK.1.isBounded.subset_closedBall (0 : E)
          let e : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
            ⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), by simp⟩
          let v : E := (max R₀ 0 + 1) • (e : E)
          refine ⟨v, fun hvK ↦ ?_⟩
          have h1 : ‖v‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hvK
          rw [show ‖v‖ = max R₀ 0 + 1 by
            rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ max R₀ 0 + 1),
              norm_eq_of_mem_sphere e, mul_one]] at h1
          linarith [le_max_left R₀ 0]
        obtain ⟨w, hw_cl, hpw_eq⟩ := isClosed_closure.exists_infDist_eq_dist
          (hKcompl_ne.mono subset_closure) p
        rw [Metric.infDist_closure] at hpw_eq
        have hpw_le : dist p w ≤ t := hpw_eq ▸ hp_not_int hp_int_K
        have hw_mem : w ∈ K := hp_mem (mem_closedBall.mpr (dist_comm w p ▸ hpw_le))
        have hw_fr : w ∈ frontier K := ⟨subset_closure hw_mem, by
          rwa [closure_compl, mem_compl_iff] at hw_cl⟩
        obtain ⟨z, hwz, hzZ⟩ := hglob_K w hw_fr
        have hpz_le : dist p z ≤ 1 / lam - t :=
          mem_closedBall.mp (mem_iInter₂.mp (hKt_eq ▸ hp_mem) z hzZ)
        have htri := dist_comm w p ▸ dist_triangle w p z
        have hpz_eq : dist p z = 1 / lam - t := by linarith [mem_sphere.mp hwz]
        exact ⟨z, by rw [mem_sphere, hinv_eq]; exact hpz_eq, fun x hx ↦ by
          rw [mem_closedBall, hinv_eq]
          exact mem_closedBall.mp (mem_iInter₂.mp (hKt_eq ▸ hx) z hzZ)⟩
  exact ⟨hcpt, convex_innerParallel t hK.2.1,
    interior_innerParallel_nonempty_of_lt_inradius hK.1 ht.1 ht.2,
    hglob_Kt.isLocallyLambdaConvex hcpt.isClosed⟩

/-- Curvature scaling of inner parallel lenses: for $n \ge 2$, $\lambda > 0$, a $\lambda$-convex
lens $L \subseteq \mathbb{R}^n$, and $t \in [0, r(L))$, the inner parallel set
`innerParallel t L` is a $\frac{\lambda}{1 - \lambda t}$-convex lens. -/
theorem innerParallel_isLambdaLens {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {L : Set (EuclideanSpace ℝ (Fin n))} (hL : IsLambdaLens lam L) {t : ℝ}
    (ht : t ∈ Set.Ico 0 (SpaceForm.inradius L)) :
    IsLambdaLens (lam / (1 - lam * t)) (innerParallel t L) := by
  have hbody := innerParallel_isLambdaConvexBody hn hlam hL.1 ht
  rcases hL with ⟨hL_body, z₁, z₂, rfl⟩
  have ht_lt : t < 1 / lam :=
    ht.2.trans_le (inradius_le_one_div_of_isLambdaConvexBody hn hlam hL_body)
  have h1mt_pos : 0 < 1 - lam * t := by
    have h1 := mul_lt_mul_of_pos_left ht_lt hlam
    rw [mul_one_div_cancel hlam.ne'] at h1; linarith
  refine ⟨hbody, z₁, z₂, ?_⟩
  ext x
  rw [mem_innerParallel, mem_inter_iff, mem_closedBall, mem_closedBall,
    show 1 / (lam / (1 - lam * t)) = 1 / lam - t by field_simp [hlam.ne', h1mt_pos.ne'],
    subset_inter_iff, closedBall_subset_closedBall_iff_dist ht.1 ht_lt.le,
    closedBall_subset_closedBall_iff_dist ht.1 ht_lt.le]

end InnerParallelScaling

/-! ### Section 2: Euclidean Key Comparison and Reverse Isoperimetric Inequality -/

section ReverseIsoperimetric

private lemma admissibleRadius_zero_of_lt {lam s : ℝ} (hs0 : 0 < s) (hs : s < 1 / lam) :
    SpaceForm.AdmissibleRadius 0 lam s :=
  (SpaceForm.admissibleRadius_iff 0 lam s).mpr ⟨hs0, fun _ ↦ by
    simpa [SpaceForm.lambdaBallRadius_def] using hs⟩

private lemma radialB_zero_pos {lam s : ℝ} (hlam : 0 < lam) : 0 < SpaceForm.radialB 0 lam s := by
  simpa [SpaceForm.radialB_def] using hlam

private def unitVector_fin {n : ℕ} (hn : 1 ≤ n) : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), by simp⟩

private lemma sinPow_integral_zero_pi_div_two_pos (n : ℕ) :
    0 < ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin θ ^ (n - 2) :=
  intervalIntegral.integral_pos (by positivity) (Real.continuous_sin.pow _).continuousOn
    (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le
      (hθ.2.trans (by linarith [Real.pi_pos]))) _)
    ⟨Real.pi / 2, right_mem_Icc.mpr (by positivity), by simp⟩

private lemma cutoffArea_zero_strictMono {n : ℕ} (hn : 2 ≤ n) {lam s₁ s₂ : ℝ} (hlam : 0 < lam)
    (hs₁0 : 0 < s₁) (hs₁₂ : s₁ < s₂) (hs₂ : s₂ < 1 / lam) :
    SpaceForm.cutoffArea n 0 lam s₁ 0 < SpaceForm.cutoffArea n 0 lam s₂ 0 := by
  rw [SpaceForm.cutoffArea_zero hlam (admissibleRadius_zero_of_lt hs₁0 (hs₁₂.trans hs₂)),
    SpaceForm.cutoffArea_zero hlam (admissibleRadius_zero_of_lt (hs₁0.trans hs₁₂) hs₂),
    TauCeti.curvatureSine_zero_left, TauCeti.curvatureSine_zero_left]
  have h1 := TauCeti.roundSphereVolume_pos (n - 2)
  exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hs₁₂ hs₁0.le (by omega)) (sinPow_integral_zero_pi_div_two_pos n))
    (by positivity)

private lemma exists_centered_translate {n : ℕ} (hn : 1 ≤ n) {lam : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K) :
    ∃ K₀ : Set (EuclideanSpace ℝ (Fin n)),
      IsLambdaConvexBody lam K₀ ∧ SpaceForm.inradius K₀ = SpaceForm.inradius K ∧
      closedBall (0 : EuclideanSpace ℝ (Fin n)) (SpaceForm.inradius K₀) ⊆ K₀ ∧
      (μHE[n - 1] (frontier K₀)).toReal = (μHE[n - 1] (frontier K)).toReal ∧
      volume.real K₀ = volume.real K := by
  obtain ⟨_, o, -, hball⟩ := exists_inscribed_ball_euclidean hn hK.1 hK.2.2.1
  let Φ := IsometryEquiv.addLeft (-o)
  have hinr₀ : SpaceForm.inradius (Φ '' K) = SpaceForm.inradius K :=
    SpaceForm.inradius_image_isometryEquiv Φ K
  refine ⟨Φ '' K, (isLambdaConvexBody_image_isometryEquiv Φ).mpr hK, hinr₀, ?_, ?_, ?_⟩
  · rw [hinr₀]
    exact fun x hx ↦ ⟨o + x, hball (by simpa [mem_closedBall, dist_eq_norm] using hx),
      by simp [Φ]⟩
  · have hfr : frontier (Φ '' K) = Φ '' frontier K := (Φ.toHomeomorph.image_frontier K).symm
    rw [hfr, Φ.isometry.euclideanHausdorffMeasure_image]
  · simp only [measureReal_def, ← EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      Φ.isometry.euclideanHausdorffMeasure_image]

/-- **Inscribed-ball surface-area lower bound**: the surface area of a $\lambda$-convex body
$K \subseteq \mathbb{R}^n$ is bounded below by the full-sphere cutoff area of radius
$s \in (0, r(K)]$. -/
theorem euclidean_cutoffArea_zero_le {n : ℕ} (hn : 2 ≤ n) {lam s : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hs0 : 0 < s) (hsr : s ≤ SpaceForm.inradius K) (hs : s < 1 / lam) :
    SpaceForm.cutoffArea n 0 lam s 0 ≤ (μHE[n - 1] (frontier K)).toReal := by
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨K₀, hK₀, hinr₀, hball₀, harea₀, -⟩ := exists_centered_translate (by omega) hK
  have hr0 : 0 < SpaceForm.inradius K₀ :=
    hinr₀.symm ▸ inradius_pos_of_isLambdaConvexBody (by omega) hK
  have h0_int : (0 : E) ∈ interior K₀ :=
    interior_mono hball₀ (mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds 0 hr0))
  have hadm := admissibleRadius_zero_of_lt hs0 hs
  have hb := radialB_zero_pos (s := s) hlam
  have hcut : SpaceForm.cutoffArea n 0 lam s 0 =
      ∫ _ω : sphere (0 : E) 1, s ^ (n - 1) ∂(volume : Measure E).toSphere := by
    rw [← SpaceForm.integral_areaDensity_cutoffDist_eq_cutoffArea
      (finrank_euclideanSpace_fin (n := n)) hn (unitVector_fin (by omega)) hlam hadm hb.le le_rfl
      (by positivity) (fun h ↦ absurd h hb.ne')]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [SpaceForm.cutoffDist_zero, SpaceForm.areaDensity_zero hlam hadm,
      TauCeti.curvatureSine_zero_left]
  rw [← harea₀, euclideanHausdorffMeasure_frontier_eq_integral_radial hn hK₀.1 hK₀.2.1 h0_int,
    hcut]
  refine integral_mono (integrable_const _)
    (integrable_radial_surface_density hn hK₀.1 hK₀.2.1 h0_int) fun ω ↦ ?_
  have hω_ne : (ω : E) ≠ 0 := fun h ↦ by have h1 := norm_eq_of_mem_sphere ω; simp [h] at h1
  have hρ_ge : s ≤ radialFun K₀ (ω : E) := (hsr.trans_eq hinr₀.symm).trans
    (le_csSup (bddAbove_radialSet hK₀.1 hω_ne) ⟨hr0.le, hball₀ (by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr0.le,
        norm_eq_of_mem_sphere ω, mul_one])⟩)
  exact (pow_le_pow_left₀ hs0.le hρ_ge (n - 1)).trans
    ((le_div_iff₀ (radialCosAngle_pos hK₀.1 h0_int ω)).mpr
      (mul_le_of_le_one_right (pow_nonneg (hs0.le.trans hρ_ge) _) (radialCosAngle_le_one K₀ ω)))

/-- **Euclidean Key Comparison Theorem**: for $n \ge 2$, $\lambda > 0$, and any $\lambda$-convex
body $K \subseteq \mathbb{R}^n$ with $r(K) < 1 / \lambda$ and boundary area
$A_0 = (\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal}$, the area-matching cutoff
threshold $T_0 = \mathrm{cutoffThreshold}(n, 0, \lambda, A_0, r(K))$ satisfies
$T_0 \in [0, \pi / 2]$, $\mathrm{cutoffArea}(n, 0, \lambda, r(K), T_0) = A_0$, and
$\mathrm{cutoffVolAtArea}(n, 0, \lambda, A_0, r(K)) \le \mathrm{vol}_n(K)$. -/
theorem euclidean_key_comparison {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hr : SpaceForm.inradius K < 1 / lam) :
    0 ≤ SpaceForm.cutoffThreshold n 0 lam (μHE[n - 1] (frontier K)).toReal
          (SpaceForm.inradius K) ∧
      SpaceForm.cutoffThreshold n 0 lam (μHE[n - 1] (frontier K)).toReal
          (SpaceForm.inradius K) ≤ Real.pi / 2 ∧
      SpaceForm.cutoffArea n 0 lam (SpaceForm.inradius K)
          (SpaceForm.cutoffThreshold n 0 lam (μHE[n - 1] (frontier K)).toReal
            (SpaceForm.inradius K)) = (μHE[n - 1] (frontier K)).toReal ∧
      SpaceForm.cutoffVolAtArea n 0 lam (μHE[n - 1] (frontier K)).toReal
          (SpaceForm.inradius K) ≤ volume.real K := by
  let E := EuclideanSpace ℝ (Fin n)
  set r := SpaceForm.inradius K
  set A₀ := (μHE[n - 1] (frontier K)).toReal
  set T₀ := SpaceForm.cutoffThreshold n 0 lam A₀ r
  have hr0 : 0 < r := inradius_pos_of_isLambdaConvexBody (by omega) hK
  have hadm := admissibleRadius_zero_of_lt hr0 hr
  have hb := radialB_zero_pos (s := r) hlam
  let e₀ : sphere (0 : E) 1 := unitVector_fin (by omega)
  have hhi : A₀ ≤ SpaceForm.cutoffArea n 0 lam r (Real.pi / 2) := by
    have hLr := isLambdaLens_euclideanLens hlam hr0 hr.le 0 e₀
    have hinr : r = SpaceForm.inradius (euclideanLens lam 0 e₀ r) :=
      (inradius_euclideanLens (by omega) hlam hr0 hr.le 0 e₀).symm
    have hle := (euclidean_reverse_inradius_area_le hn hlam hK hLr hinr).1
    rwa [euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hLr, ← hinr] at hle
  obtain ⟨hT₀0, hT₀le, _, hT₀eq⟩ := SpaceForm.cutoffThreshold_spec hn hlam hadm hb.le
    (euclidean_cutoffArea_zero_le hn hlam hK hr0 le_rfl hr) fun _ ↦ hhi
  obtain ⟨K₀, hK₀, hinr₀, hball₀, harea₀, hvol₀⟩ := exists_centered_translate (by omega) hK
  obtain ⟨Q, Θ, hQne, -, hQ_hemi, hΘ_cont, hΘ_mem, -, hΘ_le, -, harea_le, hvol_eq⟩ :=
    exists_theta_of_isLambdaConvexBody hn hlam hK₀ hball₀ (hinr₀.symm ▸ hr)
  rw [hinr₀, harea₀] at harea_le; rw [hinr₀, hvol₀] at hvol_eq
  have hfin : 2 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hn
  have hcomp : SpaceForm.cutoffVol n 0 lam r T₀ ≤ volume.real K := by
    rw [hvol_eq]
    exact SpaceForm.key_comparison_of_superlevel_le (finrank_euclideanSpace_fin (n := n)) hn e₀
      hlam hadm hb.le hT₀0 hT₀le (fun h ↦ absurd h hb.ne') hΘ_cont.measurable
      (fun ω ↦ hΘ_mem ω) (fun h ↦ absurd h hb.ne')
      (fun t _ ↦ (measure_mono fun ω hω ↦ lt_of_lt_of_le hω (hΘ_le ω)).trans
        (Metric.measure_setOf_sphereSetDist_gt_le hfin hQne hQ_hemi e₀ t))
      (hT₀eq.trans_le harea_le)
  exact ⟨hT₀0, hT₀le, hT₀eq, by rwa [SpaceForm.cutoffVolAtArea_def]⟩

/-- Strict monotonicity of the area-constrained cutoff volume
`s ↦ SpaceForm.cutoffVolAtArea n 0 lam A₀ s` on `[inradius L, inradius K]`. -/
theorem euclidean_cutoffVolAtArea_strictMono {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L)
    (harea : (μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal)
    (hr : SpaceForm.inradius K < 1 / lam) :
    StrictMonoOn
      (SpaceForm.cutoffVolAtArea n 0 lam (μHE[n - 1] (frontier K)).toReal)
      (Icc (SpaceForm.inradius L) (SpaceForm.inradius K)) := by
  set r₀ := SpaceForm.inradius L
  set r := SpaceForm.inradius K
  have hr₀_pos : 0 < r₀ := inradius_pos_of_isLambdaConvexBody (by omega) hL.1
  have hr_pos : 0 < r := inradius_pos_of_isLambdaConvexBody (by omega) hK
  have hr₀_lt : r₀ < 1 / lam := ((euclidean_reverse_inradius hn hlam hK hL harea).1).trans_lt hr
  have hA₀_lens : (μHE[n - 1] (frontier K)).toReal =
      SpaceForm.cutoffArea n 0 lam r₀ (Real.pi / 2) := by
    rw [harea, euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL]
  have hstrict_lens := strictMonoOn_cutoffArea_zero_pi_div_two hn hlam
  exact (SpaceForm.strictMonoOn_cutoffVolAtArea hn hlam
    (admissibleRadius_zero_of_lt hr₀_pos hr₀_lt) (admissibleRadius_zero_of_lt hr_pos hr)
    (radialB_zero_pos (s := r) hlam).le
    (fun s hs ↦ euclidean_cutoffArea_zero_le hn hlam hK (hr₀_pos.trans_le hs.1) hs.2
      (hs.2.trans_lt hr))
    (fun s hs _ ↦ hA₀_lens ▸ hstrict_lens.monotoneOn ⟨hr₀_pos, hr₀_lt.le⟩
      ⟨hr₀_pos.trans_le hs.1, (hs.2.trans_lt hr).le⟩ hs.1)
    (fun s hs ↦ (cutoffArea_zero_strictMono hn hlam (hr₀_pos.trans hs.1) hs.2 hr).trans_le
      (euclidean_cutoffArea_zero_le hn hlam hK hr_pos le_rfl hr))
    (fun s hs ↦ hA₀_lens ▸ hstrict_lens ⟨hr₀_pos, hr₀_lt.le⟩
      ⟨hr₀_pos.trans hs.1, (hs.2.trans hr).le⟩ hs.1)).2

/-- **Euclidean Reverse Isoperimetric Inequality and Rigidity**: for $n \ge 2$, $\lambda > 0$, a
$\lambda$-convex body $K \subseteq \mathbb{R}^n$, and a $\lambda$-convex lens
$L \subseteq \mathbb{R}^n$ with
$(\mu_{\mathrm{HE}}^{n-1}(\partial K)).\mathrm{toReal} =
  (\mu_{\mathrm{HE}}^{n-1}(\partial L)).\mathrm{toReal}$, we have
`volume.real L ≤ volume.real K`, with equality `volume.real K = volume.real L` if and only if
$K$ is a $\lambda$-convex lens. -/
theorem euclidean_reverse_isoperimetric {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L)
    (harea : (μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal) :
    volume.real L ≤ volume.real K ∧ (volume.real K = volume.real L ↔ IsLambdaLens lam K) := by
  set r₀ := SpaceForm.inradius L
  set r := SpaceForm.inradius K
  obtain ⟨hr_le, hrig⟩ := euclidean_reverse_inradius hn hlam hK hL harea
  rcases hr_le.eq_or_lt with hr_eq | hr_lt_r
  · have hK_lens : IsLambdaLens lam K := hrig.mp hr_eq.symm
    have hvol_eq : volume.real K = volume.real L := by
      rw [volume_real_isLambdaLens hn hlam hK_lens, volume_real_isLambdaLens hn hlam hL, hr_eq]
    exact ⟨hvol_eq.ge, ⟨fun _ ↦ hK_lens, fun _ ↦ hvol_eq⟩⟩
  · have hr_lt_inv : r < 1 / lam := lt_of_le_of_ne
      (inradius_le_one_div_of_isLambdaConvexBody hn hlam hK) fun hr_top ↦ by
        obtain ⟨o, hK_eq⟩ := (inradius_eq_one_div_iff_exists_closedBall hn hlam hK).mp hr_top
        exact hr_lt_r.ne' (hrig.mpr (hK_eq ▸ isLambdaLens_closedBall hlam o))
    have hr₀_adm := admissibleRadius_zero_of_lt
      (inradius_pos_of_isLambdaConvexBody (by omega) hL.1) (hr_lt_r.trans hr_lt_inv)
    have hM_r₀ : SpaceForm.cutoffVolAtArea n 0 lam (μHE[n - 1] (frontier K)).toReal r₀ =
        volume.real L := by
      rw [SpaceForm.cutoffVolAtArea_def, harea,
        euclideanHausdorffMeasure_frontier_isLambdaLens hn hlam hL,
        SpaceForm.cutoffThreshold_eq_pi_div_two hn hlam hr₀_adm (radialB_zero_pos hlam),
        volume_real_isLambdaLens hn hlam hL]
    have hM_lt := euclidean_cutoffVolAtArea_strictMono hn hlam hK hL harea hr_lt_inv
      (left_mem_Icc.mpr hr_lt_r.le) (right_mem_Icc.mpr hr_lt_r.le) hr_lt_r
    have hM_le := (euclidean_key_comparison hn hlam hK hr_lt_inv).2.2.2
    have hvol_lt : volume.real L < volume.real K := by linarith [hM_r₀, hM_lt, hM_le]
    exact ⟨hvol_lt.le, ⟨fun heq ↦ absurd heq hvol_lt.ne',
      fun hK_lens ↦ absurd (hrig.mpr hK_lens) hr_lt_r.ne'⟩⟩

/-- **Euclidean Reverse Isoperimetric Inequality and Rigidity (Hausdorff measure form)** for
`μHE[n]`. -/
theorem euclidean_reverse_isoperimetric_hausdorff {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam)
    {K L : Set (EuclideanSpace ℝ (Fin n))} (hK : IsLambdaConvexBody lam K)
    (hL : IsLambdaLens lam L)
    (harea : (μHE[n - 1] (frontier K)).toReal = (μHE[n - 1] (frontier L)).toReal) :
    (μHE[n] L).toReal ≤ (μHE[n] K).toReal ∧
      ((μHE[n] K).toReal = (μHE[n] L).toReal ↔ IsLambdaLens lam K) := by
  simp only [EuclideanSpace.euclideanHausdorffMeasure_eq_volume, ← measureReal_def]
  exact euclidean_reverse_isoperimetric hn hlam hK hL harea

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` for inner-parallel curvature scaling and
strict reverse isoperimetric separation on the closed disk of radius $1 / 2$. -/
theorem euclidean_reverse_isoperimetric_lens_witness :
    let D := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)
    IsLambdaConvexBody 1 D ∧ ¬ IsLambdaLens 1 D ∧
      ∃ L : Set (EuclideanSpace ℝ (Fin 2)), IsLambdaLens 1 L ∧
        (μHE[1] (frontier D)).toReal = (μHE[1] (frontier L)).toReal ∧
        volume.real L < volume.real D := by
  obtain ⟨hD, hnot, L, hL, hper, -⟩ := isLambdaConvexBody_not_isLambdaLens_witness
  obtain ⟨hle, hrig⟩ := euclidean_reverse_isoperimetric (by norm_num) zero_lt_one hD hL hper
  exact ⟨hD, hnot, L, hL, hper, lt_of_le_of_ne hle fun heq ↦ hnot (hrig.mp heq.symm)⟩

end ReverseIsoperimetric

end Convex

end

module

public import PaperLib.Geometry.Convex.Jung
public import PaperLib.Geometry.Euclidean.FedererReach
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.MetricSpace.Thickening

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Reach Equality, Nearest-Point Estimates, Offset Retractions, and Spherical Jung Bounds

This module develops Euclidean reach estimates, tubular homotopy equivalences, and spherical
Jung enclosing-ball bounds in real inner product spaces (`Metric` namespace):

- **Ray extension and equality of medial and Federer reach** for closed subsets of proper real
  inner product spaces (`Metric.mem_metricProjSet_add_smul_of_le_medialReachEdist`,
  `Metric.medialReachEdist_eq_federerReachEdist`, `Metric.medialReach_eq_federerReach`).
- **Nearest-point projection distance bounds** on open tubular neighborhoods of closed sets with
  positive reach (`Metric.dist_nearestPointProj_sq_le`, `Metric.dist_nearestPointProj_le_sqrt_div`,
  `Metric.dist_nearestPointProj_le_sqrt_div_mul`, `Metric.dist_nearestPointProj_le_sqrt_two`,
  `Metric.dist_nearestPointProj_le_sqrt_two_mul`).
- **Normal deviation from tangent subspaces**
  (`Metric.norm_sub_starProjection_le_of_le_federerReachEdist`,
  `Metric.norm_sub_starProjection_le_of_isBilateralTangentSubspace`,
  `Metric.norm_sub_starProjection_le_of_le_medialReachEdist`,
  `Metric.infDist_mk'_eq_norm_sub_starProjection`, `Metric.infDist_mk'_le_of_le_federerReachEdist`,
  `Metric.infDist_mk'_le_of_le_medialReachEdist`).
- **Tubular deformation retraction** realizing `Metric.thickening r S` as homotopy equivalent to `S`
  via the nearest-point projection (`Metric.thickeningHomotopyEquiv`).
- **Contractibility of intrinsic ball intersections** for balls of radius `< √2 * R` centered on
  a closed set of reach at least `R`
  (`Metric.contractibleSpace_iInter_ball_inter_of_le_medialReachEdist`).
- **Jung's constant and spherical Jung bound** (`Metric.jungConst`,
  `Metric.circumradius_le_jungConst_sub_one_of_subset_sphere`,
  `Metric.exists_ball_subset_sphere_jung`).

## Main declarations

- `Metric.medialReachEdist_eq_federerReachEdist`, `Metric.medialReach_eq_federerReach`: equality
  of medial reach and Federer reach for closed subsets of proper real inner product spaces.
- `Metric.dist_nearestPointProj_le_sqrt_div`, `Metric.dist_nearestPointProj_le_sqrt_two`:
  explicit upper bounds on `dist x (nearestPointProj S y)` for `x ∈ S`.
- `Metric.norm_sub_starProjection_le_of_le_federerReachEdist`,
  `Metric.infDist_mk'_le_of_le_federerReachEdist`: second-order bound on normal deviation from a
  tangent subspace.
- `Metric.thickeningHomotopyEquiv`: homotopy equivalence between `S` and
  `Metric.thickening r S` for `0 < r ≤ R`.
- `Metric.contractibleSpace_iInter_ball_inter_of_le_medialReachEdist`: contractibility of any
  nonempty intersection of open balls centered on `S` of radii `< √2 * R` with `S`.
- `Metric.jungConst`, `Metric.circumradius_le_jungConst_sub_one_of_subset_sphere`,
  `Metric.exists_ball_subset_sphere_jung`: Jung's dimension constant and codimension-one
  circumradius bound for small subsets of the unit sphere.
-/

public section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology unitInterval

namespace Metric

/-! ### Ray extension and equality of medial and Federer reach -/

section InnerProductHelpers

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma eq_smul_of_forall_inner_lt_zero {a b : V} (hb : b ≠ 0)
    (h : ∀ v : V, ⟪v, b⟫ < 0 → ⟪a, v⟫ ≤ 0) :
    ∃ c : ℝ, 0 ≤ c ∧ a = c • b := by
  have hb2 : 0 < ‖b‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hb)
  set c : ℝ := ⟪a, b⟫ / ‖b‖ ^ 2
  set v₀ : V := a - c • b
  have hv₀_orth : ⟪v₀, b⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      div_mul_cancel₀ _ hb2.ne', sub_self]
  have hav₀ : ⟪a, v₀⟫ = ‖v₀‖ ^ 2 := by
    have ha_eq : a = v₀ + c • b := by simp [v₀]
    nth_rw 1 [ha_eq]
    rw [inner_add_left, real_inner_smul_left, real_inner_comm v₀ b, hv₀_orth, mul_zero, add_zero,
      real_inner_self_eq_norm_sq]
  have hv₀_zero : v₀ = 0 := by
    by_contra hv₀_ne
    have hpos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    set δ : ℝ := ‖v₀‖ ^ 2 / (2 * (|⟪a, b⟫| + 1))
    have hδ_pos : 0 < δ := div_pos hpos (by positivity)
    have hlt : ⟪v₀ - δ • b, b⟫ < 0 := by
      rw [inner_sub_left, hv₀_orth, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_sub]
      nlinarith
    have hle := h (v₀ - δ • b) hlt
    rw [inner_sub_right, hav₀, real_inner_smul_right] at hle
    have hab : δ * ⟪a, b⟫ ≤ δ * |⟪a, b⟫| := mul_le_mul_of_nonneg_left (le_abs_self _) hδ_pos.le
    have hstrict : δ * |⟪a, b⟫| < ‖v₀‖ ^ 2 := by
      rw [show δ * |⟪a, b⟫| = (‖v₀‖ ^ 2 * |⟪a, b⟫|) / (2 * (|⟪a, b⟫| + 1)) by ring,
        div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg ⟪a, b⟫]
    linarith
  have hc_nonneg : 0 ≤ c := by
    have hneg_lt : ⟪-b, b⟫ < 0 := by rw [inner_neg_left, real_inner_self_eq_norm_sq]; linarith
    have hab_nonneg : 0 ≤ ⟪a, b⟫ := by
      have := h (-b) hneg_lt; rw [inner_neg_right] at this; linarith
    exact div_nonneg hab_nonneg hb2.le
  exact ⟨c, hc_nonneg, sub_eq_zero.mp hv₀_zero⟩

private lemma norm_convex_combo_sub_sq (t : ℝ) (q p a : V) :
    ‖((1 - t) • q + t • p) - a‖ ^ 2 =
      (1 - t) * ‖q - a‖ ^ 2 + t * ‖p - a‖ ^ 2 - t * (1 - t) * ‖q - p‖ ^ 2 := by
  have h1 : ((1 - t) • q + t • p) - a = (1 - t) • (q - a) + t • (p - a) := by module
  have h2 : ‖q - p‖ ^ 2 = ‖q - a‖ ^ 2 - 2 * ⟪q - a, p - a⟫ + ‖p - a‖ ^ 2 := by
    rw [show q - p = (q - a) - (p - a) by abel, norm_sub_sq_real]
  rw [h1, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  nlinarith

end InnerProductHelpers

section ReachEquality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

private lemma inner_nonpos_of_isMaxOn_infDist_sq {S : Set V} (hS_ne : S.Nonempty)
    (hS : IsClosed S) {B : Set V} {w v : V} (hw_unp : w ∈ unpSet S)
    (hw_max : IsMaxOn (fun y ↦ infDist y S ^ 2) B w)
    (hray : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, w + t • v ∈ B) :
    ⟪w - nearestPointProj S w, v⟫ ≤ 0 := by
  obtain ⟨δ, hδ_pos, hδ⟩ := hray
  have hγ : HasDerivAt (fun t : ℝ ↦ w + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add w
  have hf_w : HasFDerivAt (fun y ↦ infDist y S ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - nearestPointProj S w)) (w + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hasFDerivAt_infDist_sq hS_ne hS hw_unp
  have hf := hf_w.comp_hasDerivAt 0 hγ
  have hnonpos : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ • (((fun y ↦ infDist y S ^ 2) ∘ fun s : ℝ ↦ w + s • v) (0 + t) -
        ((fun y ↦ infDist y S ^ 2) ∘ fun s : ℝ ↦ w + s • v) 0) ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with t ht
    simp only [Function.comp_apply, zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
      (sub_nonpos.mpr (hw_max (hδ t ht)))
  have hle := le_of_tendsto hf.tendsto_slope_zero_right hnonpos
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul] at hle
  linarith

private lemma ray_extension_step {S : Set V} (hS : IsClosed S) {R r ε : ℝ}
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {p u : V} (hp : p ∈ S) (hu : ‖u‖ = 1)
    (hε_pos : 0 < ε) (hε_lt_r : ε < r) (hrε_lt : r + ε < R)
    (hproj : p ∈ metricProjSet S (p + r • u)) :
    p ∈ metricProjSet S (p + (r + ε) • u) := by
  have hr_pos : 0 < r := hε_pos.trans hε_lt_r
  have hS_ne : S.Nonempty := ⟨p, hp⟩
  have hunp_sub : {w : V | infDist w S < R} ⊆ unpSet S :=
    (infDist_lt_subset_unpSet_iff hS_ne hS R).mpr hreach
  set z : V := p + r • u
  have hz_inf : infDist z S = r := by
    rw [← (mem_metricProjSet_iff_dist_eq_infDist.mp hproj).2, dist_eq_norm,
      add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, hu, mul_one]
  have hB_sub : closedBall z ε ⊆ unpSet S := fun w hw ↦ hunp_sub <| by
    change infDist w S < R
    have hle : infDist w S ≤ infDist z S + dist w z := infDist_le_infDist_add_dist
    have hdist : dist w z ≤ ε := mem_closedBall.mp hw
    linarith
  obtain ⟨w, hwB, hw_max⟩ := (isCompact_closedBall z ε).exists_isMaxOn
    (nonempty_closedBall.mpr hε_pos.le) ((continuous_infDist_pt S).pow 2).continuousOn
  have hw_unp : w ∈ unpSet S := hB_sub hwB
  set q : V := nearestPointProj S w
  have hq_proj : q ∈ metricProjSet S w := nearestPointProj_mem_metricProjSet_of_mem_unpSet hw_unp
  have hwq_norm : ‖w - q‖ = infDist w S := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj_of_mem_unpSet hw_unp
  have hwq_ge : r ≤ ‖w - q‖ := by
    have hsq : infDist z S ^ 2 ≤ infDist w S ^ 2 := hw_max (mem_closedBall_self hε_pos.le)
    rw [hz_inf, ← hwq_norm] at hsq
    nlinarith [norm_nonneg (w - q)]
  have hwz_eq : ‖w - z‖ = ε := by
    refine le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hwB) ?_
    by_contra! hlt
    have hray : ∃ δ > 0, ∀ t ∈ Ioo (0 : ℝ) δ, w + t • (w - q) ∈ closedBall z ε := by
      refine ⟨(ε - ‖w - z‖) / (‖w - q‖ + 1), div_pos (sub_pos.mpr hlt) (by positivity),
        fun t ht ↦ ?_⟩
      rw [mem_closedBall, dist_eq_norm, show w + t • (w - q) - z = (w - z) + t • (w - q) by abel]
      have h1 : ‖(w - z) + t • (w - q)‖ ≤ ‖w - z‖ + t * ‖w - q‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg ht.1.le] using norm_add_le (w - z) (t • (w - q))
      have h2 := (lt_div_iff₀ (by positivity : 0 < ‖w - q‖ + 1)).mp ht.2
      nlinarith [ht.1]
    have hle0 := inner_nonpos_of_isMaxOn_infDist_sq hS_ne hS hw_unp hw_max hray
    rw [real_inner_self_eq_norm_sq] at hle0
    nlinarith
  have hwz_ne : w - z ≠ 0 := by intro h; rw [h, norm_zero] at hwz_eq; linarith
  have hcone : ∀ v : V, ⟪v, w - z⟫ < 0 → ⟪w - q, v⟫ ≤ 0 := fun v hv ↦
    inner_nonpos_of_isMaxOn_infDist_sq hS_ne hS hw_unp hw_max
      ⟨(-2 * ⟪v, w - z⟫) / (‖v‖ ^ 2 + 1), div_pos (by linarith) (by positivity), fun t ht ↦ by
        rw [mem_closedBall, dist_eq_norm, show w + t • v - z = (w - z) + t • v by abel]
        have hmul := (lt_div_iff₀ (by positivity : 0 < ‖v‖ ^ 2 + 1)).mp ht.2
        have hsq : ‖(w - z) + t • v‖ ^ 2 ≤ ε ^ 2 := by
          rw [norm_add_sq_real, hwz_eq, real_inner_smul_right, real_inner_comm v (w - z),
            norm_smul, Real.norm_of_nonneg ht.1.le]
          nlinarith [ht.1]
        nlinarith [norm_nonneg ((w - z) + t • v)]⟩
  obtain ⟨c, hc_nonneg, hcol⟩ := eq_smul_of_forall_inner_lt_zero hwz_ne hcone
  have hc_gt : 1 < c := by
    have : ‖w - q‖ = c * ε := by rw [hcol, norm_smul, Real.norm_of_nonneg hc_nonneg, hwz_eq]
    nlinarith
  have hc_pos : 0 < c := zero_lt_one.trans hc_gt
  have hz_combo : z = (1 - (1 - c⁻¹)) • q + (1 - c⁻¹) • w := by
    have h1 : w - z = c⁻¹ • (w - q) := by rw [hcol, inv_smul_smul₀ hc_pos.ne']
    have h2 : z = w - c⁻¹ • (w - q) := by rw [← h1]; abel
    rw [h2, sub_sub_cancel, smul_sub, sub_smul, one_smul]; abel
  have hproj_z : nearestPointProj S z = q := by
    rw [hz_combo]
    exact nearestPointProj_combo_eq hq_proj
      ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hc_gt.le), sub_lt_self 1 (inv_pos.mpr hc_pos)⟩
  have hqp : q = p :=
    hproj_z.symm.trans (eq_nearestPointProj_of_mem_unpSet (hB_sub (mem_closedBall_self hε_pos.le))
      hproj).symm
  have hcm1_pos : 0 < c - 1 := sub_pos.mpr hc_gt
  have hcm1_smul : (c - 1) • (w - z) = r • u := by
    rw [sub_smul, one_smul, ← hcol, hqp]; simp [z]
  have hcm1_eq : c - 1 = r / ε := by
    have hnorm := congrArg (‖·‖) hcm1_smul
    simp only [norm_smul, Real.norm_of_nonneg hcm1_pos.le, Real.norm_of_nonneg hr_pos.le,
      hwz_eq, hu, mul_one] at hnorm
    exact eq_div_of_mul_eq hε_pos.ne' hnorm
  have hwz_vec : w - z = ε • u := by
    have h1 := congrArg ((c - 1)⁻¹ • ·) hcm1_smul
    rw [inv_smul_smul₀ hcm1_pos.ne', smul_smul, hcm1_eq,
      show (r / ε)⁻¹ * r = ε by field_simp [hr_pos.ne', hε_pos.ne']] at h1
    exact h1
  have hw_eq : w = p + (r + ε) • u := by
    calc w = z + (w - z) := by abel
      _ = (p + r • u) + ε • u := by rw [hwz_vec]
      _ = p + (r + ε) • u := by rw [add_smul, add_assoc]
  rwa [hqp, hw_eq] at hq_proj

/-- Ray extension for nearest-point projections: if $S$ is closed in a proper real inner product
space with $\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$,
$p \in S$, $\|u\| = 1$, and $p \in \Pi_S(p + r_0 u)$ for some $r_0 \in (0, R)$, then
$p \in \Pi_S(p + t u)$ for every $t \in [0, R)$. -/
theorem mem_metricProjSet_add_smul_of_le_medialReachEdist {S : Set V} (hS : IsClosed S)
    {R r₀ : ℝ} (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {p u : V} (hp : p ∈ S)
    (hu : ‖u‖ = 1) (hr₀ : r₀ ∈ Ioo 0 R) (hproj : p ∈ metricProjSet S (p + r₀ • u))
    {t : ℝ} (ht : t ∈ Ico 0 R) :
    p ∈ metricProjSet S (p + t • u) := by
  have hshrink : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ < s₂ →
      p ∈ metricProjSet S (p + s₂ • u) → p ∈ metricProjSet S (p + s₁ • u) := by
    intro s₁ s₂ hs₁ hlt hs₂
    have hs₂_pos : 0 < s₂ := hs₁.trans_lt hlt
    have hcombo : p + s₁ • u = (1 - s₁ / s₂) • p + (s₁ / s₂) • (p + s₂ • u) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hs₂_pos.ne', sub_smul, one_smul]; abel
    rw [hcombo, metricProjSet_combo_eq_singleton hs₂
      ⟨div_nonneg hs₁ hs₂_pos.le, (div_lt_one hs₂_pos).mpr hlt⟩]
    exact mem_singleton p
  set A : Set ℝ := {s ∈ Ioo 0 R | p ∈ metricProjSet S (p + s • u)}
  have hA_ne : A.Nonempty := ⟨r₀, hr₀, hproj⟩
  have hA_bdd : BddAbove A := ⟨R, fun _ hs ↦ hs.1.2.le⟩
  have hsup_eq : sSup A = R := by
    refine le_antisymm (csSup_le hA_ne fun _ hs ↦ hs.1.2.le) ?_
    by_contra! hlt
    have hsup_pos : 0 < sSup A := hr₀.1.trans_le (le_csSup hA_bdd ⟨hr₀, hproj⟩)
    let δ : ℝ := min (sSup A / 3) ((R - sSup A) / 2)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ_le1 : δ ≤ sSup A / 3 := min_le_left _ _
    have hδ_le2 : δ ≤ (R - sSup A) / 2 := min_le_right _ _
    let r : ℝ := sSup A - δ / 2
    obtain ⟨s, hsA, hr_lt_s⟩ := exists_lt_of_lt_csSup hA_ne (show r < sSup A by dsimp [r]; linarith)
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hδ_lt_r : δ < r := by dsimp [r]; linarith
    have hrδ_lt : r + δ < R := by dsimp [r]; linarith
    have hext := ray_extension_step hS hreach hp hu hδ_pos hδ_lt_r hrδ_lt
      (hshrink r s hr_pos.le hr_lt_s hsA.2)
    have hmem : r + δ ∈ A := ⟨⟨by linarith, hrδ_lt⟩, hext⟩
    have hle := le_csSup hA_bdd hmem
    dsimp only [r] at hle; linarith
  obtain ⟨s, hsA, ht_lt_s⟩ := exists_lt_of_lt_csSup hA_ne (hsup_eq.symm ▸ ht.2)
  exact hshrink t s ht.1 ht_lt_s hsA.2

private lemma ofReal_le_federerReachEdist_of_le_medialReachEdist {S : Set V}
    (hS_ne : S.Nonempty) (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) :
    ENNReal.ofReal R ≤ federerReachEdist S := by
  have hunp_sub : {w : V | infDist w S < R} ⊆ unpSet S :=
    (infDist_lt_subset_unpSet_iff hS_ne hS R).mpr hreach
  rw [federerReachEdist_def]
  refine le_iInf₂ fun p hp ↦ ?_
  rw [federerReachAtEdist_def]
  refine le_sSup fun v hv hlt ↦ ?_
  have hv_lt : ‖v‖ < R := (ENNReal.ofReal_lt_ofReal_iff hR).mp hlt
  by_cases hv0 : v = 0
  · subst hv0; simpa using self_mem_metricProjSet hp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set u : V := ‖v‖⁻¹ • v
  have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv0
  have hu_cone : u ∈ federerNormalCone S p := by
    rw [federerNormalCone_def] at hv ⊢
    exact smul_mem_polarCone (inv_nonneg.mpr hv_pos.le) hv
  rw [show p + v = p + ‖v‖ • u by simp [u, smul_inv_smul₀ hv_pos.ne']]
  let ε : ℕ → ℝ := fun k ↦ R / ((k : ℝ) + 2)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ div_pos hR (by positivity)
  have hε_lt : ∀ k, ε k < R := fun k ↦
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h2 := h1.const_mul R
    rw [mul_zero] at h2
    exact h2.congr fun k ↦ by
      simp only [ε, Nat.cast_add, Nat.cast_one, div_eq_mul_inv]
      ring
  let y : ℕ → V := fun k ↦ p + ε k • u
  let q : ℕ → V := fun k ↦ nearestPointProj S (y k)
  have hyp_norm : ∀ k, ‖y k - p‖ = ε k := fun k ↦ by
    simp [y, norm_smul, Real.norm_of_nonneg (hε_pos k).le, hu_norm]
  have hy_unp : ∀ k, y k ∈ unpSet S := fun k ↦ hunp_sub <| by
    change infDist (y k) S < R
    have hle : infDist (y k) S ≤ ‖y k - p‖ := by
      rw [← dist_eq_norm]; exact infDist_le_dist_of_mem hp
    linarith [hyp_norm k, hε_lt k]
  have hq_proj : ∀ k, q k ∈ metricProjSet S (y k) := fun k ↦
    nearestPointProj_mem_metricProjSet_of_mem_unpSet (hy_unp k)
  by_cases hex : ∃ k, q k = p
  · obtain ⟨k, hk⟩ := hex
    have hp_proj : p ∈ metricProjSet S (p + ε k • u) := by
      have h := hq_proj k; dsimp only [y] at h; rwa [hk] at h
    exact mem_metricProjSet_add_smul_of_le_medialReachEdist hS hreach hp hu_norm
      ⟨hε_pos k, hε_lt k⟩ hp_proj ⟨hv_pos.le, hv_lt⟩
  push Not at hex
  have hyq_lt : ∀ k, ‖y k - q k‖ < ε k := fun k ↦ by
    have hle : ‖y k - q k‖ ≤ ε k := hyp_norm k ▸ (mem_metricProjSet_iff_norm.mp (hq_proj k)).2 p hp
    refine lt_of_le_of_ne hle fun heq ↦ hex k ?_
    have hp_mem : p ∈ metricProjSet S (y k) := mem_metricProjSet_iff_norm.mpr ⟨hp, fun z hz ↦ by
      rw [hyp_norm k, ← heq]; exact (mem_metricProjSet_iff_norm.mp (hq_proj k)).2 z hz⟩
    exact (eq_nearestPointProj_of_mem_unpSet (hy_unp k) hp_mem).symm
  have hqp_pos : ∀ k, 0 < ‖q k - p‖ := fun k ↦ norm_pos_iff.mpr (sub_ne_zero.mpr (hex k))
  have hqp_lt : ∀ k, ‖q k - p‖ < 2 * ε k := fun k ↦ by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (q k) (y k) p
    rw [norm_sub_rev (q k) (y k)] at h1; linarith [hyq_lt k, hyp_norm k]
  let r : ℕ → ℝ := fun k ↦ ‖q k - p‖ / ε k
  obtain ⟨L, hL_mem, φ, hφ_mono, hr_tend⟩ := isCompact_Icc.tendsto_subseq (x := r) fun k ↦
    ⟨div_nonneg (norm_nonneg _) (hε_pos k).le, (div_le_iff₀ (hε_pos k)).mpr (hqp_lt k).le⟩
  have hq_tend : Tendsto (fun k ↦ q (φ k)) atTop (𝓝 p) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hqp_lt (φ k)).le)
      (by simpa only [Function.comp_def, mul_zero] using
        (hε_tend.comp hφ_mono.tendsto_atTop).const_mul 2)
  rcases hL_mem.1.eq_or_lt with hL0 | hL_pos
  · rw [← hL0] at hr_tend
    let d : ℕ → V := fun k ↦ (ε (φ k))⁻¹ • (y (φ k) - q (φ k))
    have hd_tend : Tendsto d atTop (𝓝 u) := by
      have hsub_zero : Tendsto (fun k ↦ (ε (φ k))⁻¹ • (q (φ k) - p)) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact hr_tend.congr fun k ↦ by
          dsimp only [Function.comp_def, r]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ k)).le), div_eq_inv_mul]
      have htmp : Tendsto (fun k ↦ u - (ε (φ k))⁻¹ • (q (φ k) - p)) atTop (𝓝 u) := by
        simpa only [sub_zero] using (tendsto_const_nhds (x := u)).sub hsub_zero
      refine htmp.congr fun k ↦ ?_
      dsimp only [d, y]
      rw [show p + ε (φ k) • u - q (φ k) = ε (φ k) • u - (q (φ k) - p) by abel,
        smul_sub (ε (φ k))⁻¹ (ε (φ k) • u) (q (φ k) - p),
        inv_smul_smul₀ (hε_pos (φ k)).ne']
    have hd_norm : Tendsto (fun k ↦ ‖d k‖) atTop (𝓝 1) := by simpa only [hu_norm] using hd_tend.norm
    let uSeq : ℕ → V := fun k ↦ ‖d k‖⁻¹ • d k
    have huSeq_tend : Tendsto uSeq atTop (𝓝 u) := by
      simpa only [inv_one, one_smul] using (hd_norm.inv₀ one_ne_zero).smul hd_tend
    have hproj_ev : ∀ᶠ k in atTop, q (φ k) ∈ metricProjSet S (q (φ k) + ‖v‖ • uSeq k) := by
      filter_upwards [hd_norm.eventually (lt_mem_nhds zero_lt_one)] with k hk_pos
      set ρ : ℝ := ‖y (φ k) - q (φ k)‖
      have hρ_eq : ρ = ε (φ k) * ‖d k‖ := by
        simp only [ρ, d, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos (φ k)).le)]
        rw [← mul_assoc, mul_inv_cancel₀ (hε_pos (φ k)).ne', one_mul]
      have hρ_pos : 0 < ρ := by rw [hρ_eq]; exact mul_pos (hε_pos (φ k)) hk_pos
      have hy_eq : y (φ k) = q (φ k) + ρ • uSeq k := by
        have h1 : ρ • uSeq k = y (φ k) - q (φ k) := by
          simp only [uSeq, hρ_eq, smul_smul]
          rw [mul_assoc, mul_inv_cancel₀ hk_pos.ne', mul_one]
          simp only [d, smul_inv_smul₀ (hε_pos (φ k)).ne']
        rw [h1]; abel
      exact mem_metricProjSet_add_smul_of_le_medialReachEdist hS hreach
        (metricProjSet_subset S _ (hq_proj (φ k))) (norm_smul_inv_norm (norm_pos_iff.mp hk_pos))
        ⟨hρ_pos, (hyq_lt (φ k)).trans (hε_lt (φ k))⟩
        (hy_eq ▸ hq_proj (φ k)) ⟨hv_pos.le, hv_lt⟩
    refine mem_metricProjSet_iff_norm.mpr ⟨hp, fun z hz ↦ le_of_tendsto_of_tendsto
      (by simpa only [add_sub_cancel_left] using (huSeq_tend.const_smul ‖v‖).norm)
      (((hq_tend.add (huSeq_tend.const_smul ‖v‖)).sub tendsto_const_nhds).norm) ?_⟩
    filter_upwards [hproj_ev] with k hk
    simpa only [add_sub_cancel_left] using (mem_metricProjSet_iff_norm.mp hk).2 z hz
  · let wSeq : ℕ → V := fun k ↦ ‖q (φ k) - p‖⁻¹ • (q (φ k) - p)
    obtain ⟨w, _, ψ, hψ_mono, hw_tend⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq (x := wSeq)
      fun k ↦ by rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (sub_ne_zero.mpr (hex _))
    let cSeq : ℕ → ℝ≥0 := fun k ↦ ⟨‖q (φ (ψ k)) - p‖⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩
    have hw_tan : w ∈ tangentConeAt ℝ≥0 S p := mem_tangentConeAt_of_seq atTop
      cSeq (fun k ↦ q (φ (ψ k)) - p)
      (by rw [tendsto_sub_nhds_zero_iff]; exact hq_tend.comp hψ_mono.tendsto_atTop)
      (Eventually.of_forall fun k ↦ by
        simpa only [add_sub_cancel] using metricProjSet_subset S _ (hq_proj (φ (ψ k))))
      (hw_tend.congr fun k ↦ (NNReal.smul_def (cSeq k) (q (φ (ψ k)) - p)).symm)
    have hinner_ge : ∀ k, r (φ (ψ k)) / 2 ≤ ⟪u, wSeq (ψ k)⟫ := fun k ↦ by
      set m := φ (ψ k)
      have hsq_lt : ‖y m - q m‖ ^ 2 < ε m ^ 2 := by
        have := hyq_lt m; nlinarith [norm_nonneg (y m - q m), hε_pos m]
      have hexp : ‖y m - q m‖ ^ 2 = ε m ^ 2 - 2 * ε m * ⟪u, q m - p⟫ + ‖q m - p‖ ^ 2 := by
        rw [show y m - q m = ε m • u - (q m - p) by simp [y]; abel, norm_sub_sq_real,
          norm_smul, Real.norm_of_nonneg (hε_pos m).le, hu_norm, mul_one, real_inner_smul_left]
        ring
      have hdiv : ‖q m - p‖ / (2 * ε m) < ‖q m - p‖⁻¹ * ⟪u, q m - p⟫ := by
        rw [div_lt_iff₀ (by positivity : 0 < 2 * ε m)]
        have h3 : ‖q m - p‖ = ‖q m - p‖⁻¹ * ‖q m - p‖ ^ 2 := by field_simp [(hqp_pos m).ne']
        nlinarith [inv_pos.mpr (hqp_pos m)]
      have hrew : ⟪u, wSeq (ψ k)⟫ = ‖q m - p‖⁻¹ * ⟪u, q m - p⟫ := by
        simp [wSeq, m, real_inner_smul_right]
      rw [hrew]; simpa only [r, div_div, mul_comm (ε m) 2] using hdiv.le
    have hge : L / 2 ≤ ⟪u, w⟫ := le_of_tendsto_of_tendsto
      ((hr_tend.comp hψ_mono.tendsto_atTop).div_const 2)
      ((continuous_const.inner continuous_id).tendsto w |>.comp hw_tend)
      (Eventually.of_forall hinner_ge)
    linarith [mem_federerNormalCone_iff.mp hu_cone w hw_tan]

/-- Equality of extended medial reach and extended Federer reach for every closed subset of a
proper real inner product space. -/
theorem medialReachEdist_eq_federerReachEdist {S : Set V} (hS : IsClosed S) :
    medialReachEdist S = federerReachEdist S := by
  refine le_antisymm ?_ (federerReachEdist_le_medialReachEdist S)
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · simp
  by_contra! hlt
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between hlt
  set R : ℝ := r.toReal
  have hofReal : ENNReal.ofReal R = r := ENNReal.ofReal_toReal (ne_top_of_lt hr_lt)
  have hR_pos : 0 < R := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg le_rfl).mp
    (by simpa [hofReal] using (bot_le : (0 : ℝ≥0∞) ≤ federerReachEdist S).trans_lt hr_gt)
  have hle := ofReal_le_federerReachEdist_of_le_medialReachEdist hS_ne hS hR_pos
    (hofReal.symm ▸ hr_lt.le)
  exact not_lt_of_ge hle (hofReal.symm ▸ hr_gt)

/-- Equality of real medial reach and real Federer reach for every closed subset of a proper real
inner product space. -/
theorem medialReach_eq_federerReach {S : Set V} (hS : IsClosed S) :
    medialReach S = federerReach S := by
  rw [medialReach_def, federerReach_def, medialReachEdist_eq_federerReachEdist hS]

end ReachEquality

/-! ### Nearest-point projection distance estimates -/

section NearestPointEstimates

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

/-- Squared nearest-point projection distance estimate: for a closed subset $S$ with
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$),
$x \in S$, and $y \in V$ with $d(y, S) < R$,
$(R - d(y, S)) d(x, \pi_S(y))^2 \le R (d(x, y)^2 - d(y, S)^2)$. -/
theorem dist_nearestPointProj_sq_le {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {x y : V} (hx : x ∈ S)
    (hy : infDist y S < R) :
    (R - infDist y S) * dist x (nearestPointProj S y) ^ 2 ≤
      R * (dist x y ^ 2 - infDist y S ^ 2) := by
  have hfed : ENNReal.ofReal R ≤ federerReachEdist S :=
    medialReachEdist_eq_federerReachEdist hS ▸ hreach
  have hy_unp : y ∈ unpSet S := (infDist_lt_subset_unpSet_iff ⟨x, hx⟩ hS R).mpr hreach hy
  set p := nearestPointProj S y
  have hp_proj : p ∈ metricProjSet S y := nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  have hnorm_yp : ‖y - p‖ = infDist y S := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj_of_mem_unpSet hy_unp
  have hinner := (ofReal_le_federerReachEdist_iff_inner_le hR).mp hfed p
    (metricProjSet_subset S y hp_proj) x hx (y - p)
    (sub_mem_federerNormalCone_of_mem_metricProjSet hp_proj)
  rw [hnorm_yp] at hinner
  have hexp : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪y - p, x - p⟫ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real, real_inner_comm (x - p) (y - p)]
  rw [dist_eq_norm, dist_eq_norm, hnorm_yp] at *
  have hmul := mul_le_mul_of_nonneg_left hinner hR.le
  rw [show R * (infDist y S / R * ‖x - p‖ ^ 2) = infDist y S * ‖x - p‖ ^ 2 by
    field_simp [hR.ne']] at hmul
  nlinarith

/-- Sharp nearest-point projection distance bound: for a closed subset $S$ with
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$),
$x \in S$, and $y \in V$ with $d(y, S) < R$,
$d(x, \pi_S(y)) \le \sqrt{\frac{R}{R - d(y, S)}(d(x, y)^2 - d(y, S)^2)}$. -/
theorem dist_nearestPointProj_le_sqrt_div {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {x y : V} (hx : x ∈ S)
    (hy : infDist y S < R) :
    dist x (nearestPointProj S y) ≤
      Real.sqrt ((R / (R - infDist y S)) * (dist x y ^ 2 - infDist y S ^ 2)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.mpr hy)]
  exact dist_nearestPointProj_sq_le hS hR hreach hx hy

/-- Multiplicative nearest-point projection distance bound: for a closed subset $S$ with
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$),
$x \in S$, and $y \in V$ with $d(y, S) < R$,
$d(x, \pi_S(y)) \le \sqrt{\frac{R}{R - d(y, S)}}\, d(x, y)$. -/
theorem dist_nearestPointProj_le_sqrt_div_mul {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {x y : V} (hx : x ∈ S)
    (hy : infDist y S < R) :
    dist x (nearestPointProj S y) ≤ Real.sqrt (R / (R - infDist y S)) * dist x y := by
  have hdiv_nonneg : 0 ≤ R / (R - infDist y S) := div_nonneg hR.le (sub_pos.mpr hy).le
  calc dist x (nearestPointProj S y)
      ≤ Real.sqrt ((R / (R - infDist y S)) * (dist x y ^ 2 - infDist y S ^ 2)) :=
        dist_nearestPointProj_le_sqrt_div hS hR hreach hx hy
    _ ≤ Real.sqrt ((R / (R - infDist y S)) * dist x y ^ 2) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hdiv_nonneg)
    _ = Real.sqrt (R / (R - infDist y S)) * dist x y := by
        rw [Real.sqrt_mul hdiv_nonneg, Real.sqrt_sq dist_nonneg]

/-- Refined nearest-point projection distance bound independent of $d(y, S)$: for a closed subset
$S$ with $\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$),
$x \in S$, and $y \in V$ with $d(x, y) < R$,
$d(x, \pi_S(y)) \le \sqrt{\frac{2 R}{R + \sqrt{R^2 - d(x, y)^2}}}\, d(x, y)$. -/
theorem dist_nearestPointProj_le_sqrt_two {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {x y : V} (hx : x ∈ S)
    (hxy : dist x y < R) :
    dist x (nearestPointProj S y) ≤
      Real.sqrt ((2 * R) / (R + Real.sqrt (R ^ 2 - dist x y ^ 2))) * dist x y := by
  set a := dist x y
  set t := infDist y S
  set s := Real.sqrt (R ^ 2 - a ^ 2)
  have ht_lt : t < R := (infDist_le_dist_of_mem hx).trans_lt (dist_comm x y ▸ hxy)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = R ^ 2 - a ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (by nlinarith [dist_nonneg (x := x) (y := y)]))
  have hRs_pos : 0 < R + s := by linarith
  have halg : (a ^ 2 - t ^ 2) * (R + s) ≤ 2 * a ^ 2 * (R - t) := by
    have hid : 2 * a ^ 2 * (R - t) - (a ^ 2 - t ^ 2) * (R + s) = (R + s) * (t - (R - s)) ^ 2 := by
      nlinarith [hs_sq]
    nlinarith [sq_nonneg (t - (R - s))]
  have hfrac : (R / (R - t)) * (a ^ 2 - t ^ 2) ≤ ((2 * R) / (R + s)) * a ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      ((div_le_div_iff₀ (sub_pos.mpr ht_lt) hRs_pos).mpr halg) hR.le
    calc (R / (R - t)) * (a ^ 2 - t ^ 2) = R * ((a ^ 2 - t ^ 2) / (R - t)) := by ring
      _ ≤ R * ((2 * a ^ 2) / (R + s)) := h1
      _ = ((2 * R) / (R + s)) * a ^ 2 := by ring
  calc dist x (nearestPointProj S y)
      ≤ Real.sqrt ((R / (R - t)) * (a ^ 2 - t ^ 2)) :=
        dist_nearestPointProj_le_sqrt_div hS hR hreach hx ht_lt
    _ ≤ Real.sqrt (((2 * R) / (R + s)) * a ^ 2) := Real.sqrt_le_sqrt hfrac
    _ = Real.sqrt ((2 * R) / (R + s)) * a := by
        rw [Real.sqrt_mul (div_nonneg (by positivity) hRs_pos.le), Real.sqrt_sq dist_nonneg]

/-- Uniform $\sqrt{2}$ nearest-point projection bound: for a closed subset $S$ with
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$),
$x \in S$, and $y \in V$ with $d(x, y) < R$, $d(x, \pi_S(y)) \le \sqrt{2}\, d(x, y)$. -/
theorem dist_nearestPointProj_le_sqrt_two_mul {S : Set V} (hS : IsClosed S) {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) {x y : V} (hx : x ∈ S)
    (hxy : dist x y < R) :
    dist x (nearestPointProj S y) ≤ Real.sqrt 2 * dist x y := by
  have hs_nonneg : 0 ≤ Real.sqrt (R ^ 2 - dist x y ^ 2) := Real.sqrt_nonneg _
  have hfrac : (2 * R) / (R + Real.sqrt (R ^ 2 - dist x y ^ 2)) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  exact (dist_nearestPointProj_le_sqrt_two hS hR hreach hx hxy).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfrac) dist_nonneg)

end NearestPointEstimates

/-! ### Normal deviation from tangent subspaces -/

section TangentSubspaceDeviation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Second-order normal-deviation bound from a linear subspace $W$ whose orthogonal complement lies
in Federer's normal cone $N(S, p)$: for $p, q \in S$ with $d(p, q) < R$ and
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$,
$\|(q - p) - P_W(q - p)\| \le (1 - \sqrt{1 - (\|P_W(q - p)\| / R)^2}) R$. -/
theorem norm_sub_starProjection_le_of_le_federerReachEdist {S : Set V} {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) (hpq : dist p q < R) :
    ‖(q - p) - W.starProjection (q - p)‖ ≤
      (1 - Real.sqrt (1 - (‖W.starProjection (q - p)‖ / R) ^ 2)) * R := by
  set u : V := W.starProjection (q - p)
  set v : V := (q - p) - u
  have hv_orth : v ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (q - p)
  have huv_zero : ⟪v, u⟫ = 0 :=
    W.starProjection_inner_eq_zero (q - p) u (W.starProjection_apply_mem _)
  have hpyth : ‖q - p‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hsplit : q - p = u + v := by simp [v]
    rw [hsplit, norm_add_sq_real, real_inner_comm v u, huv_zero, mul_zero, add_zero]
  have hpq_norm : ‖q - p‖ < R := by rwa [dist_eq_norm, norm_sub_rev] at hpq
  have hpq_sq : ‖q - p‖ ^ 2 < R ^ 2 := by nlinarith [norm_nonneg (q - p)]
  have hv_lt : ‖v‖ < R := by nlinarith [sq_nonneg ‖u‖, norm_nonneg v]
  have hrad_nonneg : 0 ≤ 1 - (‖u‖ / R) ^ 2 := by
    rw [sub_nonneg, div_pow, div_le_one (sq_pos_of_pos hR)]
    nlinarith [sq_nonneg ‖v‖, norm_nonneg u]
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]
    exact mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _)))) hR.le
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
  have hinner := (ofReal_le_federerReachEdist_iff_inner_le hR).mp hreach p hp q hq v (hW hv_orth)
  have hvqp : ⟪v, q - p⟫ = ‖v‖ ^ 2 := by
    have hsplit : q - p = u + v := by simp [v]
    rw [hsplit, inner_add_right, huv_zero, zero_add, real_inner_self_eq_norm_sq]
  rw [hvqp, hpyth] at hinner
  have hquad : 2 * R * ‖v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hinner hR.le
    rw [show (‖v‖ / R) * (‖u‖ ^ 2 + ‖v‖ ^ 2) * R = ‖v‖ * (‖u‖ ^ 2 + ‖v‖ ^ 2) by
      field_simp [hR.ne']] at hmul
    nlinarith
  have hRv_sq : R ^ 2 * (1 - (‖u‖ / R) ^ 2) ≤ (R - ‖v‖) ^ 2 := by
    rw [show R ^ 2 * (1 - (‖u‖ / R) ^ 2) = R ^ 2 - ‖u‖ ^ 2 by field_simp [hR.ne']]; nlinarith
  have hsqrt : R * Real.sqrt (1 - (‖u‖ / R) ^ 2) ≤ R - ‖v‖ := by
    have h1 : (R * Real.sqrt (1 - (‖u‖ / R) ^ 2)) ^ 2 ≤ (R - ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad_nonneg]; exact hRv_sq
    nlinarith [mul_nonneg hR.le (Real.sqrt_nonneg (1 - (‖u‖ / R) ^ 2))]
  linarith

/-- Second-order normal-deviation bound at a point where $W$ is a bilateral tangent subspace to
$S$. -/
theorem norm_sub_starProjection_le_of_isBilateralTangentSubspace {S : Set V} {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : IsBilateralTangentSubspace S p W) (hpq : dist p q < R) :
    ‖(q - p) - W.starProjection (q - p)‖ ≤
      (1 - Real.sqrt (1 - (‖W.starProjection (q - p)‖ / R) ^ 2)) * R :=
  norm_sub_starProjection_le_of_le_federerReachEdist hR hreach hp hq
    hW.federerNormalCone_eq.symm.subset hpq

/-- Second-order normal-deviation bound in a proper real inner product space stated in terms of
`medialReachEdist` for a closed subset $S$. -/
theorem norm_sub_starProjection_le_of_le_medialReachEdist [ProperSpace V] {S : Set V}
    (hS : IsClosed S) {W : Submodule ℝ V} [W.HasOrthogonalProjection] {p q : V} {R : ℝ}
    (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) (hpq : dist p q < R) :
    ‖(q - p) - W.starProjection (q - p)‖ ≤
      (1 - Real.sqrt (1 - (‖W.starProjection (q - p)‖ / R) ^ 2)) * R :=
  norm_sub_starProjection_le_of_le_federerReachEdist hR
    (medialReachEdist_eq_federerReachEdist hS ▸ hreach) hp hq hW hpq

/-- Distance from a point $q$ to the affine subspace $p + W$ equals the norm of the orthogonal
component $(q - p) - P_W(q - p)$. -/
theorem infDist_mk'_eq_norm_sub_starProjection (W : Submodule ℝ V) [W.HasOrthogonalProjection]
    (p q : V) :
    infDist q (AffineSubspace.mk' p W : Set V) = ‖(q - p) - W.starProjection (q - p)‖ := by
  have h1 : (AffineSubspace.mk' p W : Set V) = (p + ·) '' (W : Set V) := by
    ext x
    simp only [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, mem_image]
    exact ⟨fun hx ↦ ⟨x - p, hx, by abel⟩, fun ⟨w, hw, hwx⟩ ↦ by simpa [← hwx] using hw⟩
  have h2 : infDist q (AffineSubspace.mk' p W : Set V) = infDist (q - p) (W : Set V) := by
    rw [h1, infDist_eq_iInf, infDist_eq_iInf]
    refine le_antisymm ?_ ?_
    · refine le_ciInf fun w ↦ ?_
      have hle := ciInf_le (f := fun x : ↥((p + ·) '' (W : Set V)) ↦ dist q x.val)
        ⟨0, forall_mem_range.2 fun _ ↦ dist_nonneg⟩ ⟨p + w.val, ⟨w.val, w.property, rfl⟩⟩
      simpa only [dist_eq_norm, show q - (p + w.val) = (q - p) - w.val by abel] using hle
    · refine le_ciInf fun x ↦ ?_
      obtain ⟨w, hw, hwx⟩ := x.property
      have hle := ciInf_le (f := fun w : ↥(W : Set V) ↦ dist (q - p) w.val)
        ⟨0, forall_mem_range.2 fun _ ↦ dist_nonneg⟩ ⟨w, hw⟩
      simpa only [← hwx, dist_eq_norm, show q - (p + w) = (q - p) - w by abel] using hle
  rw [h2, ← W.dist_starProjection_eq_infDist (q - p), dist_eq_norm]

/-- Affine tangent-plane distance bound: for $p, q \in S$ with $d(p, q) < R$ and
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}_{\mathrm{e}}(S)$,
$d(q, p + W) \le (1 - \sqrt{1 - (\|P_W(q - p)\| / R)^2}) R$. -/
theorem infDist_mk'_le_of_le_federerReachEdist {S : Set V} {W : Submodule ℝ V}
    [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ federerReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) (hpq : dist p q < R) :
    infDist q (AffineSubspace.mk' p W : Set V) ≤
      (1 - Real.sqrt (1 - (‖W.starProjection (q - p)‖ / R) ^ 2)) * R := by
  rw [infDist_mk'_eq_norm_sub_starProjection]
  exact norm_sub_starProjection_le_of_le_federerReachEdist hR hreach hp hq hW hpq

/-- Affine tangent-plane distance bound stated in terms of `medialReachEdist` for a closed subset
$S$ of a proper real inner product space. -/
theorem infDist_mk'_le_of_le_medialReachEdist [ProperSpace V] {S : Set V} (hS : IsClosed S)
    {W : Submodule ℝ V} [W.HasOrthogonalProjection] {p q : V} {R : ℝ} (hR : 0 < R)
    (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hp : p ∈ S) (hq : q ∈ S)
    (hW : (Wᗮ : Set V) ⊆ federerNormalCone S p) (hpq : dist p q < R) :
    infDist q (AffineSubspace.mk' p W : Set V) ≤
      (1 - Real.sqrt (1 - (‖W.starProjection (q - p)‖ / R) ^ 2)) * R :=
  infDist_mk'_le_of_le_federerReachEdist hR (medialReachEdist_eq_federerReachEdist hS ▸ hreach)
    hp hq hW hpq

end TangentSubspaceDeviation

/-! ### Tubular offset deformation retraction -/

section OffsetDeformationRetraction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

/-- Homotopy equivalence between a nonempty closed subset $S$ and its open $r$-thickening
`Metric.thickening r S` for $0 < r \le R \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$,
realized by inclusion and the nearest-point projection $\pi_S$. -/
noncomputable def thickeningHomotopyEquiv {S : Set V} (hS_ne : S.Nonempty)
    (hS : IsClosed S) {R r : ℝ} (hreach : ENNReal.ofReal R ≤ medialReachEdist S)
    (hr_pos : 0 < r) (hr_le : r ≤ R) :
    ContinuousMap.HomotopyEquiv ↥S ↥(thickening r S) := by
  have hunp : ∀ y : ↥(thickening r S), y.val ∈ unpSet S := fun y ↦
    (infDist_lt_subset_unpSet_iff hS_ne hS R).mpr hreach
      (((mem_thickening_iff_infDist_lt hS_ne).mp y.property).trans_le hr_le)
  let toFun : C(↥S, ↥(thickening r S)) :=
    ⟨fun x ↦ ⟨x.val, (mem_thickening_iff_infDist_lt hS_ne).mpr
        (by rw [infDist_zero_of_mem x.property]; exact hr_pos)⟩,
      continuous_subtypeVal.subtype_mk _⟩
  let invFun : C(↥(thickening r S), ↥S) :=
    ⟨fun y ↦ ⟨nearestPointProj S y.val, nearestPointProj_mem_of_mem_unpSet (hunp y)⟩,
      Continuous.subtype_mk
        (continuous_iff_continuousAt.mpr fun y ↦
          (continuousAt_nearestPointProj hS_ne hS (hunp y)).comp
            continuous_subtypeVal.continuousAt) _⟩
  refine ⟨toFun, invFun, ?_, ?_⟩
  · have hleft : invFun.comp toFun = ContinuousMap.id ↥S := by
      ext x; exact nearestPointProj_of_mem x.property
    rw [hleft]
  · refine ⟨⟨⟨fun p : I × ↥(thickening r S) ↦
        ⟨(1 - (p.1 : ℝ)) • nearestPointProj S p.2.val + (p.1 : ℝ) • p.2.val, ?_⟩, ?_⟩, ?_, ?_⟩⟩
    · rw [mem_thickening_iff_infDist_lt hS_ne]
      have hle := infDist_le_dist_of_mem
        (x := (1 - (p.1 : ℝ)) • nearestPointProj S p.2.val + (p.1 : ℝ) • p.2.val)
        (nearestPointProj_mem_of_mem_unpSet (hunp p.2))
      have hdist : dist ((1 - (p.1 : ℝ)) • nearestPointProj S p.2.val + (p.1 : ℝ) • p.2.val)
          (nearestPointProj S p.2.val) = (p.1 : ℝ) * infDist p.2.val S := by
        rw [dist_eq_norm,
          show (1 - (p.1 : ℝ)) • nearestPointProj S p.2.val + (p.1 : ℝ) • p.2.val -
            nearestPointProj S p.2.val =
                (p.1 : ℝ) • (p.2.val - nearestPointProj S p.2.val) by module,
          norm_smul, Real.norm_of_nonneg p.1.property.1, ← dist_eq_norm,
          dist_nearestPointProj_of_mem_unpSet (hunp p.2)]
      calc infDist ((1 - (p.1 : ℝ)) • nearestPointProj S p.2.val + (p.1 : ℝ) • p.2.val) S
          ≤ (p.1 : ℝ) * infDist p.2.val S := hdist ▸ hle
        _ ≤ 1 * infDist p.2.val S := mul_le_mul_of_nonneg_right p.1.property.2 infDist_nonneg
        _ = infDist p.2.val S := one_mul _
        _ < r := (mem_thickening_iff_infDist_lt hS_ne).mp p.2.property
    · refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp (invFun.continuous.comp continuous_snd))).add
        ((continuous_subtypeVal.comp continuous_fst).smul
          (continuous_subtypeVal.comp continuous_snd))
    · intro y; ext; simp [toFun, invFun]
    · intro y; ext; simp

/-- The forward map of `thickeningHomotopyEquiv` is the inclusion of $S$ into
`Metric.thickening r S`. -/
@[simp]
lemma thickeningHomotopyEquiv_apply_val {S : Set V} (hS_ne : S.Nonempty) (hS : IsClosed S)
    {R r : ℝ} (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hr_pos : 0 < r) (hr_le : r ≤ R)
    (x : ↥S) :
    ((thickeningHomotopyEquiv hS_ne hS hreach hr_pos hr_le x :
      ↥(thickening r S)) : V) = x.val := by
  rfl

/-- The inverse map of `thickeningHomotopyEquiv` is the nearest-point projection onto $S$. -/
@[simp]
lemma thickeningHomotopyEquiv_symm_apply_val {S : Set V} (hS_ne : S.Nonempty) (hS : IsClosed S)
    {R r : ℝ} (hreach : ENNReal.ofReal R ≤ medialReachEdist S) (hr_pos : 0 < r) (hr_le : r ≤ R)
    (y : ↥(thickening r S)) :
    (((thickeningHomotopyEquiv hS_ne hS hreach hr_pos hr_le).symm y :
      ↥S) : V) = nearestPointProj S y.val := by
  rfl

end OffsetDeformationRetraction

/-! ### Contractibility of intrinsic ball intersections -/

section BallIntersectionContractibility

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [ProperSpace V]

private lemma convex_combo_nearestPointProj_mem_iInter_ball {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S)
    {ι : Type*} [Nonempty ι] {x : ι → V} (hx : ∀ i, x i ∈ S)
    {r : ι → ℝ} (hr_lt : ∀ i, r i < Real.sqrt 2 * R)
    {p q : V} (hpU : p ∈ (⋂ i, ball (x i) (r i)) ∩ S) (hqU : q ∈ (⋂ i, ball (x i) (r i)) ∩ S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    infDist ((1 - t) • q + t • p) S < R ∧
      nearestPointProj S ((1 - t) • q + t • p) ∈ (⋂ i, ball (x i) (r i)) ∩ S := by
  have hfed : ENNReal.ofReal R ≤ federerReachEdist S :=
    medialReachEdist_eq_federerReachEdist hS ▸ hreach
  have hunp_sub : {w : V | infDist w S < R} ⊆ unpSet S :=
    (infDist_lt_subset_unpSet_iff ⟨p, hpU.2⟩ hS R).mpr hreach
  have hr_pos : ∀ i, 0 < r i := fun i ↦
    dist_nonneg.trans_lt (mem_ball.mp (mem_iInter.mp hpU.1 i))
  set y : V := (1 - t) • q + t • p
  have hinf_lt : infDist y S < R := by
    by_cases hcase : t * (1 - t) * ‖q - p‖ ^ 2 < R ^ 2
    · rcases le_total t (1 - t) with hle | hle
      · have hsq : t ^ 2 ≤ t * (1 - t) := by nlinarith [ht.1]
        have hyq : ‖y - q‖ ^ 2 < R ^ 2 := by
          rw [show y - q = t • (p - q) by simp [y]; module, norm_smul,
            Real.norm_of_nonneg ht.1, mul_pow, norm_sub_rev p q]
          nlinarith [sq_nonneg ‖q - p‖]
        exact (infDist_le_dist_of_mem hqU.2).trans_lt
          (by rw [dist_eq_norm]; nlinarith [norm_nonneg (y - q)])
      · have hsq : (1 - t) ^ 2 ≤ t * (1 - t) := by nlinarith [sub_nonneg.mpr ht.2]
        have hyp : ‖y - p‖ ^ 2 < R ^ 2 := by
          rw [show y - p = (1 - t) • (q - p) by simp [y]; module, norm_smul,
            Real.norm_of_nonneg (sub_nonneg.mpr ht.2), mul_pow]
          nlinarith [sq_nonneg ‖q - p‖]
        exact (infDist_le_dist_of_mem hpU.2).trans_lt
          (by rw [dist_eq_norm]; nlinarith [norm_nonneg (y - p)])
    · push Not at hcase
      obtain ⟨i₀⟩ := ‹Nonempty ι›
      have h2R2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
      have hq0 : ‖q - x i₀‖ ^ 2 < 2 * R ^ 2 := by
        have hlt : ‖q - x i₀‖ < Real.sqrt 2 * R := by
          rw [← dist_eq_norm]; exact (mem_ball.mp (mem_iInter.mp hqU.1 i₀)).trans (hr_lt i₀)
        nlinarith [norm_nonneg (q - x i₀)]
      have hp0 : ‖p - x i₀‖ ^ 2 < 2 * R ^ 2 := by
        have hlt : ‖p - x i₀‖ < Real.sqrt 2 * R := by
          rw [← dist_eq_norm]; exact (mem_ball.mp (mem_iInter.mp hpU.1 i₀)).trans (hr_lt i₀)
        nlinarith [norm_nonneg (p - x i₀)]
      have hcombo_lt : (1 - t) * ‖q - x i₀‖ ^ 2 + t * ‖p - x i₀‖ ^ 2 < 2 * R ^ 2 := by
        rcases ht.1.eq_or_lt with rfl | ht_pos
        · linarith
        · nlinarith [sub_nonneg.mpr ht.2]
      have hyx0 : ‖y - x i₀‖ ^ 2 < R ^ 2 := by rw [norm_convex_combo_sub_sq]; linarith
      exact (infDist_le_dist_of_mem (hx i₀)).trans_lt
        (by rw [dist_eq_norm]; nlinarith [norm_nonneg (y - x i₀)])
  have hy_unp : y ∈ unpSet S := hunp_sub hinf_lt
  set z : V := nearestPointProj S y
  set d : ℝ := infDist y S
  have hz_proj : z ∈ metricProjSet S y := nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  have hzS : z ∈ S := metricProjSet_subset S y hz_proj
  have hyz_norm : ‖y - z‖ = d := by
    rw [← dist_eq_norm]; exact dist_nearestPointProj_of_mem_unpSet hy_unp
  have hd_bound : 2 * R * d ≤ d ^ 2 + t * (1 - t) * ‖q - p‖ ^ 2 := by
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero, zero_pow two_ne_zero, zero_add]
      exact mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg _)
    have hd_pos : 0 < d := lt_of_le_of_ne infDist_nonneg (Ne.symm hd0)
    have hfed_inner := (ofReal_le_federerReachEdist_iff_inner_le hR).mp hfed
    have hnc := sub_mem_federerNormalCone_of_mem_metricProjSet hz_proj
    have h1 := hfed_inner z hzS q hqU.2 (y - z) hnc
    have h2 := hfed_inner z hzS p hpU.2 (y - z) hnc
    rw [hyz_norm] at h1 h2
    have hlhs : (1 - t) * (2 * ⟪y - z, q - z⟫) + t * (2 * ⟪y - z, p - z⟫) = 2 * d ^ 2 := by
      have hlin : (1 - t) • (q - z) + t • (p - z) = y - z := by simp [y]; module
      calc (1 - t) * (2 * ⟪y - z, q - z⟫) + t * (2 * ⟪y - z, p - z⟫)
          = 2 * ⟪y - z, (1 - t) • (q - z) + t • (p - z)⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
        _ = 2 * d ^ 2 := by rw [hlin, real_inner_self_eq_norm_sq, hyz_norm]
    have hcomb : 2 * d ^ 2 ≤ (d / R) * ((1 - t) * ‖q - z‖ ^ 2 + t * ‖p - z‖ ^ 2) := by
      have h1' := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ht.2)
      have h2' := mul_le_mul_of_nonneg_left h2 ht.1
      linarith
    have hapol := norm_convex_combo_sub_sq t q p z
    rw [hyz_norm] at hapol
    have hsum_eq : (1 - t) * ‖q - z‖ ^ 2 + t * ‖p - z‖ ^ 2 = d ^ 2 + t * (1 - t) * ‖q - p‖ ^ 2 :=
      by linarith
    rw [hsum_eq] at hcomb
    have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hR.le hd_pos.le)
    rw [show (R / d) * (2 * d ^ 2) = 2 * R * d by field_simp [hd_pos.ne'],
      show (R / d) * ((d / R) * (d ^ 2 + t * (1 - t) * ‖q - p‖ ^ 2)) =
        d ^ 2 + t * (1 - t) * ‖q - p‖ ^ 2 by field_simp [hR.ne', hd_pos.ne']] at hmul
    exact hmul
  refine ⟨hinf_lt, mem_iInter.mpr fun i ↦ ?_, hzS⟩
  rw [mem_ball, dist_comm]
  have hq_i : ‖q - x i‖ ^ 2 < r i ^ 2 := by
    have hlt : ‖q - x i‖ < r i := by rw [← dist_eq_norm]; exact mem_ball.mp (mem_iInter.mp hqU.1 i)
    nlinarith [norm_nonneg (q - x i)]
  have hp_i : ‖p - x i‖ ^ 2 < r i ^ 2 := by
    have hlt : ‖p - x i‖ < r i := by rw [← dist_eq_norm]; exact mem_ball.mp (mem_iInter.mp hpU.1 i)
    nlinarith [norm_nonneg (p - x i)]
  have hcombo_i : (1 - t) * ‖q - x i‖ ^ 2 + t * ‖p - x i‖ ^ 2 < r i ^ 2 := by
    rcases ht.1.eq_or_lt with rfl | ht_pos
    · linarith
    · nlinarith [sub_nonneg.mpr ht.2]
  have hxy_sq : dist (x i) y ^ 2 =
      (1 - t) * ‖q - x i‖ ^ 2 + t * ‖p - x i‖ ^ 2 - t * (1 - t) * ‖q - p‖ ^ 2 := by
    rw [dist_comm, dist_eq_norm, norm_convex_combo_sub_sq]
  have hr_sq_le : r i ^ 2 ≤ 2 * R ^ 2 := by
    have h2R2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by rw [mul_pow, Real.sq_sqrt zero_le_two]
    nlinarith [hr_lt i, hr_pos i]
  have hsq := dist_nearestPointProj_sq_le hS hR hreach (hx i) hinf_lt
  have hstrict : R * (dist (x i) y ^ 2 - d ^ 2) < (R - d) * r i ^ 2 := by
    have h1 : dist (x i) y ^ 2 - d ^ 2 < r i ^ 2 - 2 * R * d := by linarith
    have h2 : R * (r i ^ 2 - 2 * R * d) ≤ (R - d) * r i ^ 2 := by
      nlinarith [infDist_nonneg (x := y) (s := S)]
    nlinarith
  have hdist_sq : dist (x i) z ^ 2 < r i ^ 2 := by nlinarith [sub_pos.mpr hinf_lt]
  nlinarith [dist_nonneg (x := x i) (y := z), hr_pos i]

/-- Contractibility of nonempty intersections of open balls with a closed set of positive reach:
if $S$ is closed in a proper real inner product space with
$\mathrm{ENNReal.ofReal}(R) \le \mathrm{reach}^{\mathrm{med}}_{\mathrm{e}}(S)$ ($R > 0$),
and $\{B(x_i, r_i)\}_{i \in \iota}$ is any nonempty family of open balls centered at $x_i \in S$
with radii $r_i < \sqrt{2}\, R$, then $(\bigcap_i B(x_i, r_i)) \cap S$ is contractible whenever it
is nonempty. -/
theorem contractibleSpace_iInter_ball_inter_of_le_medialReachEdist {S : Set V} (hS : IsClosed S)
    {R : ℝ} (hR : 0 < R) (hreach : ENNReal.ofReal R ≤ medialReachEdist S)
    {ι : Type*} [Nonempty ι] {x : ι → V} (hx : ∀ i, x i ∈ S)
    {r : ι → ℝ} (hr_lt : ∀ i, r i < Real.sqrt 2 * R)
    (hne : ((⋂ i, ball (x i) (r i)) ∩ S).Nonempty) :
    ContractibleSpace ↥((⋂ i, ball (x i) (r i)) ∩ S) := by
  set U : Set V := (⋂ i, ball (x i) (r i)) ∩ S
  obtain ⟨p, hpU⟩ := hne
  have hunp_sub : {w : V | infDist w S < R} ⊆ unpSet S :=
    (infDist_lt_subset_unpSet_iff ⟨p, hpU.2⟩ hS R).mpr hreach
  have hstep := fun {q} (hq : q ∈ U) {t} (ht : t ∈ Icc (0 : ℝ) 1) ↦
    convex_combo_nearestPointProj_mem_iInter_ball hS hR hreach hx hr_lt hpU hq ht
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨⟨p, hpU⟩, ⟨⟨⟨fun s : I × ↥U ↦
      ⟨nearestPointProj S ((1 - (s.1 : ℝ)) • s.2.val + (s.1 : ℝ) • p),
        (hstep s.2.property s.1.property).2⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · refine Continuous.subtype_mk ?_ _
    let g : I × ↥U → V := fun s ↦ (1 - (s.1 : ℝ)) • s.2.val + (s.1 : ℝ) • p
    have hg : Continuous g :=
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
        (continuous_subtypeVal.comp continuous_snd)).add
        ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
    exact continuous_iff_continuousAt.mpr fun s ↦
      ContinuousAt.comp (g := nearestPointProj S) (f := g)
        (continuousAt_nearestPointProj ⟨p, hpU.2⟩ hS (hunp_sub (hstep s.2.property s.1.property).1))
        hg.continuousAt
  · intro q; ext; simp [nearestPointProj_of_mem q.property.2]
  · intro q; ext; simp [nearestPointProj_of_mem hpU.2]

end BallIntersectionContractibility

/-! ### Jung's constant and spherical Jung bound -/

section SphericalJung

/-- Jung's dimension constant $\lambda_n = \sqrt{\frac{n}{2(n + 1)}}$. -/
noncomputable def jungConst (n : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1)))

/-- Definitional square-root formula for `Metric.jungConst`. -/
lemma jungConst_def (n : ℕ) :
    jungConst n = Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) := by
  rfl

/-- Jung's constant $\lambda_n$ is nonnegative for all $n$. -/
lemma jungConst_nonneg (n : ℕ) : 0 ≤ jungConst n :=
  Real.sqrt_nonneg _

/-- The square of Jung's constant is $\lambda_n^2 = \frac{n}{2(n + 1)}$. -/
lemma jungConst_sq (n : ℕ) : jungConst n ^ 2 = (n : ℝ) / (2 * ((n : ℝ) + 1)) :=
  Real.sq_sqrt (by positivity)

/-- Jung's constant is strictly positive for $n \ge 1$. -/
lemma jungConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < jungConst n := by
  rw [jungConst_def]
  exact Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr hn) (by positivity))

/-- Jung's constant is strictly less than $1 / \sqrt{2}$ for every $n \in \mathbb{N}$. -/
lemma jungConst_lt_inv_sqrt_two (n : ℕ) : jungConst n < 1 / Real.sqrt 2 := by
  have h1 : (n : ℝ) / (2 * ((n : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  calc jungConst n = Real.sqrt ((n : ℝ) / (2 * ((n : ℝ) + 1))) := jungConst_def n
    _ < Real.sqrt (1 / 2) := Real.sqrt_lt_sqrt (by positivity) h1
    _ = 1 / Real.sqrt 2 := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Jung's constant vanishes in dimension $0$. -/
@[simp]
lemma jungConst_zero : jungConst 0 = 0 := by
  simp [jungConst_def]

/-- In dimension $1$, Jung's constant equals $1 / 2$. -/
@[simp]
lemma jungConst_one : jungConst 1 = 1 / 2 := by
  rw [jungConst_def]
  norm_num
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

/-- Jung's constant $n \mapsto \lambda_n$ is strictly increasing in the dimension $n$. -/
theorem strictMono_jungConst : StrictMono jungConst := by
  intro m n hmn
  rw [jungConst_def, jungConst_def]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  have hmn' : (m : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hmn
  nlinarith

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Codimension-one circumradius bound on the unit sphere: any nonempty subset $A$ of the unit
sphere $S(0, 1) \subseteq V$ with $\mathrm{diam}(A) \le \sqrt{2}$ has circumradius at most
$\lambda_{\dim V - 1} \cdot \mathrm{diam}(A)$. -/
theorem circumradius_le_jungConst_sub_one_of_subset_sphere {A : Set V} (hA : A.Nonempty)
    (hsub : A ⊆ sphere (0 : V) 1) (hdiam : diam A ≤ Real.sqrt 2) :
    circumradius A (circumcenter hA (isBounded_sphere.subset hsub)) ≤
      jungConst (Module.finrank ℝ V - 1) * diam A := by
  have hbdd : Bornology.IsBounded A := isBounded_sphere.subset hsub
  set K : Set V := closure A
  have hK_ne : K.Nonempty := hA.closure
  have hK_sub : K ⊆ sphere (0 : V) 1 := closure_minimal hsub isClosed_sphere
  have hK_comp : IsCompact K :=
    (isCompact_sphere (0 : V) 1).of_isClosed_subset isClosed_closure hK_sub
  set c : V := circumcenter hA hbdd
  have hc_K : IsCircumcenter K c :=
    (isCircumcenter_closure_iff hbdd).mpr (isCircumcenter_circumcenter hA hbdd)
  have hR_K : circumradius K c = circumradius A c := circumradius_closure hbdd c
  set R : ℝ := circumradius A c
  have hR_lt_one : R < 1 := by
    have hjung := jung_circumradius_le hA hbdd
    rw [← jungConst_def] at hjung
    have h1 : (1 / Real.sqrt 2) * Real.sqrt 2 = 1 := by
      have : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp
    rcases diam_nonneg (s := A).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hjung; linarith
    · calc R ≤ jungConst (Module.finrank ℝ V) * diam A := hjung
        _ < (1 / Real.sqrt 2) * diam A :=
            mul_lt_mul_of_pos_right (jungConst_lt_inv_sqrt_two _) hpos
        _ ≤ (1 / Real.sqrt 2) * Real.sqrt 2 := mul_le_mul_of_nonneg_left hdiam (by positivity)
        _ = 1 := h1
  have hc_ne : c ≠ 0 := by
    intro hc0
    obtain ⟨a₀, ha₀⟩ := hA
    have ha₀_norm : dist c a₀ = 1 := by rw [hc0, dist_comm]; exact mem_sphere.mp (hsub ha₀)
    linarith [dist_le_circumradius hbdd ha₀ c]
  set S : Set V := circumcenterContactSet K c
  have hc_conv : c ∈ convexHull ℝ S :=
    (isCircumcenter_iff_mem_convexHull_circumcenterContactSet hK_ne hK_comp).mp hc_K
  have hS_ne : S.Nonempty := by
    by_contra! h_emp; rw [h_emp, convexHull_empty] at hc_conv; exact hc_conv
  have hS_inner : ∀ a ∈ S, 2 * ⟪a, c⟫ = 1 + ‖c‖ ^ 2 - R ^ 2 := fun a ha ↦ by
    have ha1 : ‖a‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hK_sub ha.1
    have haR : ‖a - c‖ = R := by rw [← dist_eq_norm, dist_comm, ← hR_K]; exact ha.2
    have hsq : R ^ 2 = 1 - 2 * ⟪a, c⟫ + ‖c‖ ^ 2 := by rw [← haR, norm_sub_sq_real, ha1, one_pow]
    linarith
  have hc_inner : 2 * ⟪c, c⟫ = 1 + ‖c‖ ^ 2 - R ^ 2 := by
    have hconv_hyp : Convex ℝ {x : V | 2 * ⟪x, c⟫ = 1 + ‖c‖ ^ 2 - R ^ 2} := by
      intro x hx y hy a b _ _ hab
      change 2 * ⟪a • x + b • y, c⟫ = 1 + ‖c‖ ^ 2 - R ^ 2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hx' : 2 * ⟪x, c⟫ = 1 + ‖c‖ ^ 2 - R ^ 2 := hx
      have hy' : 2 * ⟪y, c⟫ = 1 + ‖c‖ ^ 2 - R ^ 2 := hy
      nlinarith
    exact convexHull_min (fun a ha ↦ hS_inner a ha) hconv_hyp hc_conv
  have hS_orth : ∀ a ∈ S, a - c ∈ (ℝ ∙ c)ᗮ := fun a ha ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left]
    linarith [hS_inner a ha, hc_inner]
  have hS_comp : IsCompact S :=
    hK_comp.inter_right (isClosed_eq (continuous_const.dist continuous_id) continuous_const)
  have hS_rad : circumradius S c = R := by
    refine le_antisymm (circumradius_le hS_ne fun a ha ↦ (ha.2.trans hR_K).le) ?_
    obtain ⟨a₀, ha₀⟩ := hS_ne
    exact (ha₀.2.trans hR_K).symm.trans_le (dist_le_circumradius hS_comp.isBounded ha₀ c)
  have hS_contact : circumcenterContactSet S c = S := by
    ext a; simp only [mem_circumcenterContactSet, hS_rad]
    exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ha.2.trans hR_K⟩⟩
  have hS_cc : IsCircumcenter S c :=
    (isCircumcenter_iff_mem_convexHull_circumcenterContactSet hS_ne hS_comp).mpr
      (hS_contact.symm ▸ hc_conv)
  set W : Submodule ℝ V := (ℝ ∙ c)ᗮ
  set T : Set W := {w : W | c + (w : V) ∈ S}
  have hT_ne : T.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hS_ne
    exact ⟨⟨a₀ - c, hS_orth a₀ ha₀⟩, by
      change c + (a₀ - c) ∈ S; simpa only [add_sub_cancel] using ha₀⟩
  have hT_dist : ∀ w ∈ T, dist (0 : W) w = R := fun w hw ↦ by
    rw [Subtype.dist_eq, Submodule.coe_zero, dist_zero_left, ← hR_K, ← hw.2, dist_eq_norm,
      show c - (c + (w : V)) = -(w : V) by abel, norm_neg]
  have hT_bdd : Bornology.IsBounded T :=
    isBounded_closedBall.subset fun w hw ↦ by rw [mem_closedBall, dist_comm, hT_dist w hw]
  have hT_rad0 : circumradius T (0 : W) = R := by
    refine le_antisymm (circumradius_le hT_ne fun w hw ↦ (hT_dist w hw).le) ?_
    obtain ⟨w₀, hw₀⟩ := hT_ne
    exact (hT_dist w₀ hw₀).symm.trans_le (dist_le_circumradius hT_bdd hw₀ 0)
  have hT_cc : IsCircumcenter T (0 : W) := by
    rw [isCircumcenter_iff]
    intro y
    rw [hT_rad0, ← hS_rad]
    refine ((isCircumcenter_iff.mp hS_cc) (c + (y : V))).trans (circumradius_le hS_ne fun a ha ↦ ?_)
    let w : W := ⟨a - c, hS_orth a ha⟩
    have hwT : w ∈ T := by change c + (a - c) ∈ S; simpa only [add_sub_cancel] using ha
    have heq : dist (c + (y : V)) a = dist y w := by
      rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]; congr 1; simp [w]; abel
    rw [heq]; exact dist_le_circumradius hT_bdd hwT y
  have hT_diam : diam T ≤ diam A := by
    rw [← diam_closure (s := A)]
    refine diam_le_of_forall_dist_le diam_nonneg fun w₁ hw₁ w₂ hw₂ ↦ ?_
    have heq : dist w₁ w₂ = dist (c + (w₁ : V)) (c + (w₂ : V)) := by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]; congr 1; abel
    rw [heq]; exact dist_le_diam_of_mem hK_comp.isBounded hw₁.1 hw₂.1
  have hfinW : Module.finrank ℝ W = Module.finrank ℝ V - 1 := by
    have hsum := (ℝ ∙ c).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hc_ne] at hsum
    change Module.finrank ℝ (ℝ ∙ c)ᗮ = Module.finrank ℝ V - 1
    omega
  have hjungW := jung_circumradius_le hT_ne hT_bdd
  rw [← eq_circumcenter_of_isCircumcenter hT_ne hT_bdd hT_cc, hT_rad0, hfinW,
    ← jungConst_def] at hjungW
  exact hjungW.trans (mul_le_mul_of_nonneg_left hT_diam (jungConst_nonneg _))

/-- Spherical Jung enclosing-ball theorem: in a real inner product space of dimension $n \ge 2$,
any nonempty subset $A$ of the unit sphere $S(0, 1)$ with $\mathrm{diam}(A) < r \le \sqrt{2}$ is
contained in an open Euclidean ball of radius $\lambda_{n - 1} r$. -/
theorem exists_ball_subset_sphere_jung (hn : 2 ≤ Module.finrank ℝ V) {A : Set V} (hA : A.Nonempty)
    (hsub : A ⊆ sphere (0 : V) 1) {r : ℝ} (hdiam : diam A < r) (hr : r ≤ Real.sqrt 2) :
    ∃ c : V, ∀ a ∈ A, dist c a < jungConst (Module.finrank ℝ V - 1) * r := by
  have hbdd : Bornology.IsBounded A := isBounded_sphere.subset hsub
  refine ⟨circumcenter hA hbdd, fun a ha ↦ ?_⟩
  have h1 := dist_le_circumradius hbdd ha (circumcenter hA hbdd)
  have h2 := circumradius_le_jungConst_sub_one_of_subset_sphere hA hsub (hdiam.le.trans hr)
  exact (h1.trans h2).trans_lt (mul_lt_mul_of_pos_left hdiam (jungConst_pos (by omega)))

end SphericalJung

end Metric

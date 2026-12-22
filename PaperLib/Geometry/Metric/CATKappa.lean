module

public import PaperLib.Geometry.Metric.Alexandrov.Basic
public import PaperLib.Geometry.Metric.CATZeroAngle
public import PaperLib.Geometry.SpaceForm.ModelMetric

/-!
# $\mathrm{CAT}(\kappa)$ Curvature Spaces and Contractibility of Small Balls

Foundational theory of metric spaces of curvature bounded above by $\kappa \in \mathbb{R}$ in the
sense of Alexandrov:

1. **Model diameter and $\mathrm{CAT}(\kappa)$ spaces**: `Metric.catKappaDiameter` and
   `Metric.IsCATKappaSpace` with `@[simp]`/`_def`/`_iff` APIs.
2. **Curvature $\kappa = 0$ characterization**: `Metric.isCATKappaSpace_zero_iff` identifying
   `Metric.IsCATKappaSpace 0 X` with completeness together with `TauCeti.IsCATZeroSpace X`.
3. **Contractibility of closed balls in $\mathrm{CAT}(1)$ spaces**:
   `Metric.contractibleSpace_closedBall_of_isCATKappaSpace_one`, showing every nonempty closed ball
   of radius $R \le \pi / 2$ in a $\mathrm{CAT}(1)$ space is contractible via geodesic contraction.
4. **Witnesses**: positive witness `Metric.isCATKappaSpace_real` on $\mathbb{R}$, and negative
   witnesses `Metric.not_isCATKappaSpace_zero_sphereSpace` on $S^1$ and
   `Metric.not_isCATKappaSpace_zero_pair_real` on $\{0, 1\}$.

## Main declarations

- `Metric.catKappaDiameter`, `Metric.IsCATKappaSpace`, `Metric.isCATKappaSpace_zero_iff`,
  `Metric.contractibleSpace_closedBall_of_isCATKappaSpace_one`.
- `Metric.isCATKappaSpace_real`, `Metric.not_isCATKappaSpace_zero_sphereSpace`,
  `Metric.not_isCATKappaSpace_zero_pair_real`.

## References

* Alexander Lytchak, Koichi Nagano, Stephan Stadler, *CAT(0) 4-manifolds are Euclidean*,
  arXiv:2109.09438 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal Topology RealInnerProductSpace

namespace Metric

section CATKappa

/-- Diameter $D_\kappa \in (0, \infty]$ of the complete simply connected model surface $M^2_\kappa$
of constant curvature $\kappa$: $\pi / \sqrt{\kappa}$ for $\kappa > 0$ and $\infty$ for
$\kappa \le 0$. -/
noncomputable def catKappaDiameter (κ : ℝ) : ENNReal :=
  if 0 < κ then ENNReal.ofReal (Real.pi / Real.sqrt κ) else ⊤

theorem catKappaDiameter_def (κ : ℝ) :
    catKappaDiameter κ = if 0 < κ then ENNReal.ofReal (Real.pi / Real.sqrt κ) else ⊤ := rfl

theorem catKappaDiameter_of_nonpos {κ : ℝ} (hκ : κ ≤ 0) : catKappaDiameter κ = ⊤ := by
  simp [catKappaDiameter_def, not_lt.mpr hκ]

@[simp, grind =]
theorem catKappaDiameter_zero : catKappaDiameter 0 = ⊤ := catKappaDiameter_of_nonpos le_rfl

theorem catKappaDiameter_of_pos {κ : ℝ} (hκ : 0 < κ) :
    catKappaDiameter κ = ENNReal.ofReal (Real.pi / Real.sqrt κ) := by
  simp [catKappaDiameter_def, hκ]

/-- A complete metric space $X$ is a *$\mathrm{CAT}(\kappa)$ space* if every pair of points with
extended distance strictly less than `catKappaDiameter κ` is joined by a constant-speed minimizing
geodesic segment, and every geodesic hinge $(\gamma, \sigma)$ at $p$ to $x \ne p$, $y \ne p$ of
triangle perimeter strictly less than $2 \cdot \mathrm{catKappaDiameter}\,\kappa$ satisfies
$\tilde{\angle}_\kappa(\gamma(s)\, p\, \sigma(t)) \le \tilde{\angle}_\kappa(x\, p\, y)$ for all
$s, t \in (0, 1]$. -/
def IsCATKappaSpace (κ : ℝ) (X : Type*) [MetricSpace X] : Prop :=
  CompleteSpace X ∧
    (∀ x y : X, edist x y < catKappaDiameter κ →
      ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y) ∧
    (∀ (p x y : X) (γ σ : ℝ → X), x ≠ p → y ≠ p →
      TauCeti.IsGeodesicSegment γ p x → TauCeti.IsGeodesicSegment σ p y →
      edist p x + edist p y + edist x y < 2 * catKappaDiameter κ →
      ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
        comparisonAngleK κ p (γ s) (σ t) ≤ comparisonAngleK κ p x y)

theorem isCATKappaSpace_def (κ : ℝ) (X : Type*) [MetricSpace X] :
    IsCATKappaSpace κ X = (CompleteSpace X ∧
      (∀ x y : X, edist x y < catKappaDiameter κ →
        ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y) ∧
      (∀ (p x y : X) (γ σ : ℝ → X), x ≠ p → y ≠ p →
        TauCeti.IsGeodesicSegment γ p x → TauCeti.IsGeodesicSegment σ p y →
        edist p x + edist p y + edist x y < 2 * catKappaDiameter κ →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
          comparisonAngleK κ p (γ s) (σ t) ≤ comparisonAngleK κ p x y)) := rfl

@[grind =]
theorem isCATKappaSpace_iff {κ : ℝ} {X : Type*} [MetricSpace X] :
    IsCATKappaSpace κ X ↔ CompleteSpace X ∧
      (∀ x y : X, edist x y < catKappaDiameter κ →
        ∃ γ : ℝ → X, TauCeti.IsGeodesicSegment γ x y) ∧
      (∀ (p x y : X) (γ σ : ℝ → X), x ≠ p → y ≠ p →
        TauCeti.IsGeodesicSegment γ p x → TauCeti.IsGeodesicSegment σ p y →
        edist p x + edist p y + edist x y < 2 * catKappaDiameter κ →
        ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
          comparisonAngleK κ p (γ s) (σ t) ≤ comparisonAngleK κ p x y) := Iff.rfl

private lemma concat_midpoint_isGeodesicSegment {X : Type*} [PseudoMetricSpace X]
    {x y m : X} {γ₁ γ₂ : ℝ → X}
    (hx : dist x m = dist x y / 2) (hy : dist m y = dist x y / 2)
    (hγ₁ : TauCeti.IsGeodesicSegment γ₁ x m) (hγ₂ : TauCeti.IsGeodesicSegment γ₂ m y) :
    TauCeti.IsGeodesicSegment (fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)) x y := by
  let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
  have hhalf : γ (1 / 2) = m := by simp only [γ, le_rfl, ↓reduceIte]; norm_num [hγ₁.target]
  have hdist_le_half (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
      (hs2 : s ≤ 1 / 2) (ht2 : 1 / 2 ≤ t) : dist (γ s) (γ t) = (t - s) * dist x y := by
    have hs1 : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have ht1 : 2 * t - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
    have hγs : γ s = γ₁ (2 * s) := by simp only [γ, hs2, ↓reduceIte]
    have hγt : γ t = γ₂ (2 * t - 1) := by
      rcases eq_or_lt_of_le ht2 with rfl | hlt
      · rw [hhalf]; norm_num [hγ₂.source]
      · simp only [γ, not_le.mpr hlt, ↓reduceIte]
    have hd_xs : dist x (γ s) = s * dist x y := by
      rw [hγs, hγ₁.dist_source_apply hs1, hx]; ring
    have hd_sm : dist (γ s) m = (1 / 2 - s) * dist x y := by
      rw [hγs, hγ₁.dist_apply_target hs1, hx]; ring
    have hd_mt : dist m (γ t) = (t - 1 / 2) * dist x y := by
      rw [hγt, hγ₂.dist_source_apply ht1, hy]; ring
    have hd_ty : dist (γ t) y = (1 - t) * dist x y := by
      rw [hγt, hγ₂.dist_apply_target ht1, hy]; ring
    refine le_antisymm ?_ ?_
    · linarith [dist_triangle (γ s) m (γ t)]
    · linarith [dist_triangle x (γ s) y, dist_triangle (γ s) (γ t) y]
  refine ⟨by norm_num [hγ₁.source], by norm_num [hγ₂.target], fun s hs t ht ↦ ?_⟩
  by_cases hs2 : s ≤ 1 / 2 <;> by_cases ht2 : t ≤ 1 / 2
  · simp only [hs2, ht2, ↓reduceIte]
    rw [hγ₁.dist_eq _ ⟨by linarith [hs.1], by linarith⟩ _ ⟨by linarith [ht.1], by linarith⟩, hx,
      show 2 * s - 2 * t = 2 * (s - t) by ring, abs_mul, abs_of_pos two_pos]
    ring
  · rw [hdist_le_half s t hs ht hs2 (le_of_not_ge ht2), abs_of_nonpos (by linarith), neg_sub]
  · rw [dist_comm, hdist_le_half t s ht hs ht2 (le_of_not_ge hs2), abs_of_nonneg (by linarith)]
  · simp only [hs2, ht2, ↓reduceIte]
    rw [hγ₂.dist_eq _ ⟨by linarith, by linarith [hs.2]⟩ _ ⟨by linarith, by linarith [ht.2]⟩, hy,
      show 2 * s - 1 - (2 * t - 1) = 2 * (s - t) by ring, abs_mul, abs_of_pos two_pos]
    ring

/-- At curvature $\kappa = 0$, `Metric.IsCATKappaSpace 0 X` is equivalent to completeness together
with `TauCeti.IsCATZeroSpace X`. -/
theorem isCATKappaSpace_zero_iff {X : Type*} [MetricSpace X] :
    IsCATKappaSpace 0 X ↔ CompleteSpace X ∧ TauCeti.IsCATZeroSpace X := by
  constructor
  · rintro ⟨hcomp, hgeo, hcmp⟩
    have hgeoSpace : TauCeti.IsGeodesicSpace X :=
      ⟨fun x y ↦ hgeo x y (by rw [catKappaDiameter_zero]; exact edist_lt_top x y)⟩
    refine ⟨hcomp, { toIsGeodesicSpace := hgeoSpace, dist_sq_le_of_dist_eq_half := ?_ }⟩
    intro x y m hx hy z
    by_cases hxy : x = y
    · subst hxy; rw [dist_self, zero_div, dist_eq_zero] at hx; subst hx; simp
    by_cases hxz : x = z
    · subst hxz; rw [dist_self, hx]; ring_nf; linarith [sq_nonneg (dist x y)]
    obtain ⟨γ₁, hγ₁⟩ := hgeoSpace.exists_isGeodesicSegment x m
    obtain ⟨γ₂, hγ₂⟩ := hgeoSpace.exists_isGeodesicSegment m y
    obtain ⟨σ, hσ⟩ := hgeoSpace.exists_isGeodesicSegment x z
    let γ : ℝ → X := fun t ↦ if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
    have hγ : TauCeti.IsGeodesicSegment γ x y := concat_midpoint_isGeodesicSegment hx hy hγ₁ hγ₂
    have hperim : edist x y + edist x z + edist y z < 2 * catKappaDiameter 0 := by
      rw [catKappaDiameter_zero, ENNReal.mul_top two_ne_zero]
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨edist_lt_top x y, edist_lt_top x z⟩, edist_lt_top y z⟩
    have hang := hcmp x y z γ σ (Ne.symm hxy) (Ne.symm hxz) hγ hσ hperim
      (1 / 2) ⟨by norm_num, by norm_num⟩ 1 ⟨zero_lt_one, le_rfl⟩
    have hγ_half : γ (1 / 2) = m := by simp only [γ, le_rfl, ↓reduceIte]; norm_num [hγ₁.target]
    rw [hγ_half, hσ.target, comparisonAngleK_zero, comparisonAngleK_zero] at hang
    have hcos : comparisonCos x y z ≤ comparisonCos x m z := by
      have h1 := Real.cos_le_cos_of_nonneg_of_le_pi (comparisonAngle_nonneg x m z)
        (comparisonAngle_le_pi x y z) hang
      rwa [cos_comparisonAngle, cos_comparisonAngle] at h1
    rw [comparisonCos_def, comparisonCos_def, hx] at hcos
    have hdxy : 0 < dist x y := dist_pos.mpr hxy
    have hdxz : 0 < dist x z := dist_pos.mpr hxz
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hcos
    rw [dist_comm z m, dist_comm z x, dist_comm z y]
    exact le_of_mul_le_mul_left (by nlinarith) (mul_pos hdxy hdxz)
  · rintro ⟨hcomp, hcat0⟩
    refine ⟨hcomp, fun x y _ ↦ ⟨TauCeti.catZeroGeodesic x y,
        TauCeti.isGeodesicSegment_catZeroGeodesic x y⟩,
      fun p x y γ σ hx hy hγ hσ _ s hs t ht ↦ ?_⟩
    rw [comparisonAngleK_zero, comparisonAngleK_zero]
    have h := comparisonAngle_mono_of_isCATZeroSpace hx hy hγ hσ hs ⟨zero_lt_one, le_rfl⟩
      ht ⟨zero_lt_one, le_rfl⟩ hs.2 ht.2
    rwa [hγ.target, hσ.target] at h

private lemma perimeter_real_lt_of_edist_lt {X : Type*} [MetricSpace X] {κ : ℝ} (hκ : 0 < κ)
    {p x y : X} (hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ) :
    dist p x + dist p y + dist x y < 2 * (Real.pi / Real.sqrt κ) := by
  rw [catKappaDiameter_of_pos hκ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
    ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg] at hperim
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hperim

/-- Every nonempty closed ball $\overline{B}(v, R)$ of radius $0 \le R \le \pi / 2$ in a
$\mathrm{CAT}(1)$ metric space is contractible. -/
theorem contractibleSpace_closedBall_of_isCATKappaSpace_one {S : Type*} [MetricSpace S]
    (hcat : IsCATKappaSpace 1 S) (v : S) {R : ℝ} (hR0 : 0 ≤ R) (hR : R ≤ Real.pi / 2) :
    ContractibleSpace ↥(closedBall v R) := by
  have hgeod : ∀ x : ↥(closedBall v R),
      ∃ γ : ℝ → S, TauCeti.IsGeodesicSegment γ v x.val := fun x ↦
    hcat.2.1 v x.val (by
      rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist]
      exact (ENNReal.ofReal_lt_ofReal_iff Real.pi_pos).mpr
        ((mem_closedBall'.mp x.property).trans_lt (by linarith [Real.pi_pos])))
  choose γ hγ using hgeod
  have hmem : ∀ (x : ↥(closedBall v R)) (t : unitInterval),
      γ x (1 - (t : ℝ)) ∈ closedBall v R := fun x t ↦ by
    rw [mem_closedBall']
    have hu : (1 - (t : ℝ)) ∈ Icc (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr t.property.2, sub_le_self 1 t.property.1⟩
    rw [(hγ x).dist_source_apply hu]
    exact (mul_le_of_le_one_left dist_nonneg hu.2).trans (mem_closedBall'.mp x.property)
  let H : ↥(closedBall v R) × unitInterval → ↥(closedBall v R) :=
    fun p ↦ ⟨γ p.1 (1 - (p.2 : ℝ)), hmem p.1 p.2⟩
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    rintro ⟨x₀, t₀⟩
    rw [Metric.continuousAt_iff]
    intro ε hε
    set ε' : ℝ := min (ε / 2) (Real.pi / 2)
    have hε' : 0 < ε' := lt_min (half_pos hε) (half_pos Real.pi_pos)
    have hε'_le_pi : ε' ≤ Real.pi := (min_le_right _ _).trans (by linarith [Real.pi_pos])
    set u₀ : ℝ := 1 - (t₀ : ℝ)
    have hu₀ : u₀ ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr t₀.property.2, sub_le_self 1 t₀.property.1⟩
    have hspatial : ∃ δ₁ > 0, ∀ y : ↥(closedBall v R),
        dist x₀ y < δ₁ → dist (γ y u₀) (γ x₀ u₀) < ε' := by
      by_cases hxv : x₀.val = v
      · refine ⟨ε', hε', fun y hy ↦ ?_⟩
        have hgx : γ x₀ u₀ = v := by
          rw [← dist_eq_zero, dist_comm, (hγ x₀).dist_source_apply hu₀, hxv, dist_self, mul_zero]
        rw [hgx, dist_comm, (hγ y).dist_source_apply hu₀]
        calc
          u₀ * dist v y.val ≤ dist v y.val := mul_le_of_le_one_left dist_nonneg hu₀.2
          _ = dist x₀ y := by change dist v y.val = dist x₀.val y.val; rw [hxv]
          _ < ε' := hy
      · by_cases hu0 : u₀ = 0
        · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
          have hgx : γ x₀ u₀ = v := by rw [hu0, (hγ x₀).source]
          have hgy : γ y u₀ = v := by rw [hu0, (hγ y).source]
          simpa [hgx, hgy] using hε'
        · have hu0_pos : 0 < u₀ := lt_of_le_of_ne hu₀.1 (Ne.symm hu0)
          have ha_pos : 0 < dist v x₀.val := dist_pos.mpr (Ne.symm hxv)
          have ha_le : dist v x₀.val ≤ Real.pi / 2 := (mem_closedBall'.mp x₀.property).trans hR
          have ha_lt_pi : dist v x₀.val < Real.pi := ha_le.trans_lt (by linarith [Real.pi_pos])
          have hsa_pos : 0 < Real.sin (dist v x₀.val) :=
            Real.sin_pos_of_pos_of_lt_pi ha_pos ha_lt_pi
          let g : ℝ × ℝ → ℝ := fun bc ↦
            Real.cos (u₀ * dist v x₀.val) * Real.cos (u₀ * bc.1) +
              Real.sin (u₀ * dist v x₀.val) * Real.sin (u₀ * bc.1) *
                ((Real.cos bc.2 - Real.cos (dist v x₀.val) * Real.cos bc.1) /
                  (Real.sin (dist v x₀.val) * Real.sin bc.1))
          have hg_lim : ContinuousAt g (dist v x₀.val, 0) := by
            refine ((continuousAt_const.mul (Real.continuous_cos.continuousAt.comp
              (continuousAt_const.mul continuousAt_fst))).add
              ((continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
                (continuousAt_const.mul continuousAt_fst))).mul
                (((Real.continuous_cos.continuousAt.comp continuousAt_snd).sub
                  (continuousAt_const.mul (Real.continuous_cos.continuousAt.comp
                    continuousAt_fst))).div
                  (continuousAt_const.mul (Real.continuous_sin.continuousAt.comp
                    continuousAt_fst)) (mul_ne_zero hsa_pos.ne' hsa_pos.ne'))))
          have hg_val : g (dist v x₀.val, 0) = 1 := by
            simp only [g, Real.cos_zero, ← sq]
            have h1 : 1 - Real.cos (dist v x₀.val) ^ 2 = Real.sin (dist v x₀.val) ^ 2 := by
              linarith [Real.sin_sq_add_cos_sq (dist v x₀.val)]
            rw [h1, div_self (sq_pos_of_pos hsa_pos).ne', mul_one]
            linarith [Real.sin_sq_add_cos_sq (u₀ * dist v x₀.val)]
          have hcos_lt : Real.cos ε' < 1 := by
            rw [← Real.cos_zero]
            exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hε'.le, hε'_le_pi⟩ hε'
          have hnhds : g ⁻¹' Ioi (Real.cos ε') ∈ 𝓝 (dist v x₀.val, 0) :=
            hg_lim.preimage_mem_nhds (by rw [hg_val]; exact Ioi_mem_nhds hcos_lt)
          rw [Metric.mem_nhds_iff] at hnhds
          obtain ⟨δ₀, hδ₀, hball_g⟩ := hnhds
          refine ⟨min δ₀ (min (dist v x₀.val / 2) (Real.pi / 2)),
            lt_min hδ₀ (lt_min (half_pos ha_pos) (half_pos Real.pi_pos)), fun y hy ↦ ?_⟩
          have hy_δ₀ : dist x₀ y < δ₀ := hy.trans_le (min_le_left _ _)
          have hy_a2 : dist x₀ y < dist v x₀.val / 2 :=
            hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))
          have hy_pi2 : dist x₀ y < Real.pi / 2 :=
            hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))
          have hy_ne : y.val ≠ v := fun h ↦ by
            have heq : dist x₀ y = dist v x₀.val := by
              change dist x₀.val y.val = dist v x₀.val; rw [h, dist_comm]
            linarith
          have hb_le : dist v y.val ≤ Real.pi / 2 := (mem_closedBall'.mp y.property).trans hR
          have hb_lt_pi : dist v y.val < Real.pi := hb_le.trans_lt (by linarith [Real.pi_pos])
          have hperim : edist v x₀.val + edist v y.val +
              edist x₀.val y.val < 2 * catKappaDiameter 1 := by
            rw [catKappaDiameter_of_pos one_pos, Real.sqrt_one, div_one, edist_dist, edist_dist,
              edist_dist, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_add dist_nonneg dist_nonneg,
              ← ENNReal.ofReal_add (add_nonneg dist_nonneg dist_nonneg) dist_nonneg]
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
              (by change dist v x₀.val + dist v y.val + dist x₀ y < 2 * Real.pi; linarith)
          have hang := hcat.2.2 v x₀.val y.val (γ x₀) (γ y) hxv hy_ne (hγ x₀) (hγ y) hperim
            u₀ ⟨hu0_pos, hu₀.2⟩ u₀ ⟨hu0_pos, hu₀.2⟩
          have hg_in : Real.cos ε' < g (dist v y.val, dist x₀ y) := by
            apply hball_g
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
              abs_of_nonneg dist_nonneg]
            have hy_δ₀' : dist y.val x₀.val < δ₀ := by
                simpa [Subtype.dist_eq, dist_comm] using hy_δ₀
            have habs : |dist v y.val - dist v x₀.val| < δ₀ := by
              simpa [dist_comm] using (abs_dist_sub_le y.val x₀.val v).trans_lt hy_δ₀'
            exact ⟨habs, hy_δ₀⟩
          have hcos_ge : g (dist v y.val, dist x₀ y) ≤ Real.cos (dist (γ x₀ u₀) (γ y u₀)) := by
            have hu_x : dist v (γ x₀ u₀) < Real.pi / Real.sqrt 1 := by
              rw [Real.sqrt_one, div_one, (hγ x₀).dist_source_apply hu₀]
              exact (mul_le_of_le_one_left dist_nonneg hu₀.2).trans_lt ha_lt_pi
            have hu_y : dist v (γ y u₀) < Real.pi / Real.sqrt 1 := by
              rw [Real.sqrt_one, div_one, (hγ y).dist_source_apply hu₀]
              exact (mul_le_of_le_one_left dist_nonneg hu₀.2).trans_lt hb_lt_pi
            have hu_perim : dist v (γ x₀ u₀) + dist v (γ y u₀) + dist (γ x₀ u₀) (γ y u₀) ≤
                2 * Real.pi / Real.sqrt 1 := by
              rw [Real.sqrt_one, div_one, (hγ x₀).dist_source_apply hu₀,
                (hγ y).dist_source_apply hu₀]
              have htri := dist_triangle (γ x₀ u₀) v (γ y u₀)
              rw [dist_comm (γ x₀ u₀) v, (hγ x₀).dist_source_apply hu₀,
                (hγ y).dist_source_apply hu₀] at htri
              nlinarith [hu₀.2, dist_nonneg (x := v) (y := x₀.val),
                dist_nonneg (x := v) (y := y.val)]
            have hlaw := cos_mul_dist_eq_of_comparisonAngleK one_pos hu_x hu_y hu_perim
            rw [Real.sqrt_one, one_mul, one_mul, one_mul, (hγ x₀).dist_source_apply hu₀,
              (hγ y).dist_source_apply hu₀] at hlaw
            have hperi_xy :
                dist v x₀.val + dist v y.val + dist x₀.val y.val ≤ 2 * Real.pi / Real.sqrt 1 := by
              rw [mul_div_assoc]; exact (perimeter_real_lt_of_edist_lt one_pos hperim).le
            have hcos_ang : comparisonCosK 1 v x₀.val y.val ≤
                Real.cos (comparisonAngleK 1 v (γ x₀ u₀) (γ y u₀)) := by
              rw [← cos_comparisonAngleK_of_pos (by rwa [Real.sqrt_one, div_one])
                (by rwa [Real.sqrt_one, div_one]) hperi_xy]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩
                ⟨comparisonAngleK_nonneg _ _ _ _, comparisonAngleK_le_pi _ _ _ _⟩ hang
            have hcmp_eq : comparisonCosK 1 v x₀.val y.val =
                (Real.cos (dist x₀ y) - Real.cos (dist v x₀.val) * Real.cos (dist v y.val)) /
                  (Real.sin (dist v x₀.val) * Real.sin (dist v y.val)) := by
              rw [comparisonCosK_def]
              simp only [show ¬(1 : ℝ) < 0 by norm_num, one_ne_zero, ↓reduceIte,
                Real.sqrt_one, one_mul]
              rfl
            rw [hlaw]; dsimp only [g]; rw [← hcmp_eq]
            have hsin_x : 0 ≤ Real.sin (u₀ * dist v x₀.val) :=
              (Real.sin_pos_of_pos_of_lt_pi (mul_pos hu0_pos ha_pos)
                (by nlinarith [hu₀.2])).le
            have hsin_y : 0 ≤ Real.sin (u₀ * dist v y.val) :=
              (Real.sin_pos_of_pos_of_lt_pi (mul_pos hu0_pos (dist_pos.mpr (Ne.symm hy_ne)))
                (by nlinarith [hu₀.2])).le
            nlinarith [mul_nonneg hsin_x hsin_y]
          have hd_le_pi : dist (γ x₀ u₀) (γ y u₀) ≤ Real.pi := by
            have htri := dist_triangle (γ x₀ u₀) v (γ y u₀)
            rw [dist_comm (γ x₀ u₀) v, (hγ x₀).dist_source_apply hu₀,
              (hγ y).dist_source_apply hu₀] at htri
            nlinarith [hu₀.2, dist_nonneg (x := v) (y := x₀.val), dist_nonneg (x := v) (y := y.val)]
          by_contra! hge
          rw [dist_comm] at hge
          have hcos_bad := Real.strictAntiOn_cos.antitoneOn
            ⟨hε'.le, hε'_le_pi⟩ ⟨dist_nonneg, hd_le_pi⟩ hge
          linarith
    obtain ⟨δ₁, hδ₁, hsp⟩ := hspatial
    refine ⟨min δ₁ (ε' / (R + 1)), lt_min hδ₁ (div_pos hε' (by linarith)), ?_⟩
    rintro ⟨y, s⟩ hy
    rw [Prod.dist_eq, max_lt_iff] at hy
    have h1 : dist (γ y (1 - (s : ℝ))) (γ y u₀) < ε' := by
      rw [(hγ y).dist_eq _ ⟨sub_nonneg.mpr s.property.2, sub_le_self 1 s.property.1⟩ _ hu₀]
      have hst : |(1 - (s : ℝ)) - u₀| = dist s t₀ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm]; congr 1; ring
      rw [hst]
      calc
        dist s t₀ * dist v y.val ≤ dist s t₀ * R :=
          mul_le_mul_of_nonneg_left (mem_closedBall'.mp y.property) dist_nonneg
        _ < (ε' / (R + 1)) * (R + 1) := by
          gcongr
          · exact hy.2.trans_le (min_le_right _ _)
          · linarith
        _ = ε' := div_mul_cancel₀ _ (by linarith)
    have h2 := hsp y (dist_comm y x₀ ▸ hy.1.trans_le (min_le_left _ _))
    change dist (γ y (1 - (s : ℝ))) (γ x₀ u₀) < ε
    calc
      dist (γ y (1 - (s : ℝ))) (γ x₀ u₀) ≤
          dist (γ y (1 - (s : ℝ))) (γ y u₀) + dist (γ y u₀) (γ x₀ u₀) := dist_triangle _ _ _
      _ < ε' + ε' := add_lt_add h1 h2
      _ ≤ ε := by linarith [min_le_left (ε / 2) (Real.pi / 2)]
  let v₀ : ↥(closedBall v R) := ⟨v, mem_closedBall_self hR0⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨v₀, ⟨{
    toFun := fun p ↦ H (p.2, p.1)
    continuous_toFun := hH_cont.comp (continuous_snd.prodMk continuous_fst)
    map_zero_left := fun x ↦ by
      ext; change γ x (1 - 0) = x.val; rw [sub_zero, (hγ x).target]
    map_one_left := fun x ↦ by
      ext; change γ x (1 - 1) = v; rw [sub_self, (hγ x).source] }⟩⟩

/-- Positive witness: the real line $\mathbb{R}$ is a $\mathrm{CAT}(\kappa)$ space for every
curvature bound $\kappa \in \mathbb{R}$. -/
theorem isCATKappaSpace_real (κ : ℝ) : IsCATKappaSpace κ ℝ := by
  refine ⟨inferInstance, fun x y _ ↦ ⟨AffineMap.lineMap x y,
      { source := AffineMap.lineMap_apply_zero x y
        target := AffineMap.lineMap_apply_one x y
        dist_eq := fun u _ v _ ↦ by rw [dist_lineMap_lineMap, Real.dist_eq] }⟩,
    fun p x y γ σ hx hy hγ hσ hperim s hs t ht ↦ ?_⟩
  have hγs : γ s = p + s * (x - p) := by
    have hline := hγ.eq_lineMap (Ioc_subset_Icc_self hs)
    rw [AffineMap.lineMap_apply_ring'] at hline; linarith
  have hσt : σ t = p + t * (y - p) := by
    have hline := hσ.eq_lineMap (Ioc_subset_Icc_self ht)
    rw [AffineMap.lineMap_apply_ring'] at hline; linarith
  have hx0 : x - p ≠ 0 := sub_ne_zero.mpr hx
  have hy0 : y - p ≠ 0 := sub_ne_zero.mpr hy
  rcases (lt_or_gt_of_ne (mul_ne_zero hx0 hy0)).symm with hsame | hopp
  · have hdist_eq : dist (γ s) (σ t) = |dist p (γ s) - dist p (σ t)| := by
      rw [hγs, hσt, Real.dist_eq, Real.dist_eq, Real.dist_eq, show p + s * (x - p) -
          (p + t * (y - p)) = s * (x - p) - t * (y - p) by ring,
        show p - (p + s * (x - p)) = -(s * (x - p)) by ring,
        show p - (p + t * (y - p)) = -(t * (y - p)) by ring, abs_neg, abs_neg]
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · have hyn : y - p < 0 := by nlinarith
        rw [abs_of_neg (mul_neg_of_pos_of_neg hs.1 hxn),
          abs_of_neg (mul_neg_of_pos_of_neg ht.1 hyn),
          show -(s * (x - p)) - -(t * (y - p)) = -(s * (x - p) - t * (y - p)) by ring, abs_neg]
      · have hyp : 0 < y - p := by nlinarith
        rw [abs_of_pos (mul_pos hs.1 hxp), abs_of_pos (mul_pos ht.1 hyp)]
    have hds : 0 < dist p (γ s) := by
      rw [hγ.dist_source_apply (Ioc_subset_Icc_self hs)]; exact mul_pos hs.1 (dist_pos.mpr hx.symm)
    have hdt : 0 < dist p (σ t) := by
      rw [hσ.dist_source_apply (Ioc_subset_Icc_self ht)]; exact mul_pos ht.1 (dist_pos.mpr hy.symm)
    have hcos1 : comparisonCosK κ p (γ s) (σ t) = 1 := by
      rw [comparisonCosK_def]
      rcases lt_trichotomy κ 0 with hκ | rfl | hκ
      · simp only [hκ, ↓reduceIte, hdist_eq]
        have hr := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
        have ha : Real.sqrt (-κ) * |dist p (γ s) - dist p (σ t)| =
            |Real.sqrt (-κ) * dist p (γ s) - Real.sqrt (-κ) * dist p (σ t)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hr]
        rw [ha, Real.cosh_abs, Real.cosh_sub]
        field_simp [(Real.sinh_pos_iff.mpr (mul_pos hr hds)).ne',
          (Real.sinh_pos_iff.mpr (mul_pos hr hdt)).ne']; ring
      · simp only [lt_self_iff_false, ↓reduceIte, comparisonCos_def, hdist_eq, sq_abs]
        field_simp [hds.ne', hdt.ne']; ring
      · simp only [not_lt.mpr hκ.le, hκ.ne', ↓reduceIte, hdist_eq]
        have hr := Real.sqrt_pos.mpr hκ
        have hpr := perimeter_real_lt_of_edist_lt hκ hperim
        have hlt_x : dist p x < Real.pi / Real.sqrt κ := by
          linarith [dist_triangle p y x, dist_comm y x]
        have hlt_y : dist p y < Real.pi / Real.sqrt κ := by linarith [dist_triangle p x y]
        have hlt_s : dist p (γ s) < Real.pi / Real.sqrt κ := by
          rw [hγ.dist_source_apply (Ioc_subset_Icc_self hs)]
          exact (mul_le_of_le_one_left dist_nonneg hs.2).trans_lt hlt_x
        have hlt_t : dist p (σ t) < Real.pi / Real.sqrt κ := by
          rw [hσ.dist_source_apply (Ioc_subset_Icc_self ht)]
          exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hlt_y
        have hsa := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hds)
          (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp hlt_s)).ne'
        have hsb := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hdt)
          (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp hlt_t)).ne'
        have ha : Real.sqrt κ * |dist p (γ s) - dist p (σ t)| =
            |Real.sqrt κ * dist p (γ s) - Real.sqrt κ * dist p (σ t)| := by
          rw [← mul_sub, abs_mul, abs_of_pos hr]
        rw [ha, Real.cos_abs, Real.cos_sub]
        field_simp [hsa, hsb]; ring
    rw [comparisonAngleK_def, hcos1, Real.arccos_one]
    exact comparisonAngleK_nonneg κ p x y
  · have hdist_add : dist x y = dist p x + dist p y := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq, show p - x = -(x - p) by ring,
        show p - y = -(y - p) by ring, abs_neg, abs_neg, show x - y = (x - p) - (y - p) by ring]
      rcases lt_or_gt_of_ne hx0 with hxn | hxp
      · have hyp : 0 < y - p := by nlinarith
        rw [abs_of_neg hxn, abs_of_pos hyp, abs_of_neg (by linarith)]; ring
      · have hyn : y - p < 0 := by nlinarith
        rw [abs_of_pos hxp, abs_of_neg hyn, abs_of_pos (by linarith)]; ring
    have hcos_neg1 : comparisonCosK κ p x y = -1 := by
      have hdx : 0 < dist p x := dist_pos.mpr hx.symm
      have hdy : 0 < dist p y := dist_pos.mpr hy.symm
      rw [comparisonCosK_def]
      rcases lt_trichotomy κ 0 with hκ | rfl | hκ
      · simp only [hκ, ↓reduceIte, hdist_add, mul_add, Real.cosh_add]
        have hr := Real.sqrt_pos.mpr (neg_pos.mpr hκ)
        field_simp [(Real.sinh_pos_iff.mpr (mul_pos hr hdx)).ne',
          (Real.sinh_pos_iff.mpr (mul_pos hr hdy)).ne']; ring
      · simp only [lt_self_iff_false, ↓reduceIte, comparisonCos_def, hdist_add]
        field_simp [hdx.ne', hdy.ne']; ring
      · simp only [not_lt.mpr hκ.le, hκ.ne', ↓reduceIte, hdist_add, mul_add, Real.cos_add]
        have hr := Real.sqrt_pos.mpr hκ
        have hpr := perimeter_real_lt_of_edist_lt hκ hperim
        have hsa := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hdx)
          (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp (by linarith))).ne'
        have hsb := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hr hdy)
          (by rw [mul_comm]; exact (lt_div_iff₀ hr).mp (by linarith))).ne'
        field_simp [hsa, hsb]; ring
    rw [comparisonAngleK_def κ p x y, hcos_neg1, Real.arccos_neg_one]
    exact comparisonAngleK_le_pi κ p (γ s) (σ t)

/-- Negative witness on the unit circle `SpaceForm.SphereSpace 1 1`: $S^1$ is not a
$\mathrm{CAT}(0)$ space. -/
theorem not_isCATKappaSpace_zero_sphereSpace :
    ¬ IsCATKappaSpace 0 (SpaceForm.SphereSpace 1 1) := by
  intro h
  obtain ⟨_, hcat0⟩ := isCATKappaSpace_zero_iff.mp h
  let x : SpaceForm.SphereSpace 1 1 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let m : SpaceForm.SphereSpace 1 1 := ⟨⟨EuclideanSpace.single 1 1, by simp⟩⟩
  have hxm : ⟪(x.val : EuclideanSpace ℝ (Fin 2)), (m.val : EuclideanSpace ℝ (Fin 2))⟫ = 0 := by
    simp [x, m, PiLp.inner_apply]
  have hd (u v : SpaceForm.SphereSpace 1 1) :
      dist u v = Real.arccos ⟪(u.val : EuclideanSpace ℝ (Fin 2)), v.val⟫ := by
    rw [SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one]
  have hd_xy : dist x (-x) = Real.pi := by
    rw [hd, SpaceForm.SphereSpace.coe_val_neg, inner_neg_right, real_inner_self_eq_norm_sq,
      x.norm_val]; norm_num
  have hd_xm : dist x m = dist x (-x) / 2 := by rw [hd_xy, hd, hxm, Real.arccos_zero]
  have hd_my : dist m (-x) = dist x (-x) / 2 := by
    rw [hd_xy, hd, SpaceForm.SphereSpace.coe_val_neg, inner_neg_right, real_inner_comm, hxm,
      neg_zero, Real.arccos_zero]
  have hcn := hcat0.dist_sq_le_of_dist_eq_half hd_xm hd_my (-m)
  have hd_mm : dist (-m) m = Real.pi := by
    rw [hd, SpaceForm.SphereSpace.coe_val_neg, inner_neg_left, real_inner_self_eq_norm_sq,
      m.norm_val]; norm_num
  have hd_mx : dist (-m) x = Real.pi / 2 := by
    rw [hd, SpaceForm.SphereSpace.coe_val_neg, inner_neg_left, real_inner_comm, hxm, neg_zero,
      Real.arccos_zero]
  have hd_mnegx : dist (-m) (-x) = Real.pi / 2 := by
    rw [hd, SpaceForm.SphereSpace.coe_val_neg, SpaceForm.SphereSpace.coe_val_neg, inner_neg_left,
      inner_neg_right, neg_neg, real_inner_comm, hxm, Real.arccos_zero]
  rw [hd_mm, hd_mx, hd_mnegx, hd_xy] at hcn
  nlinarith [Real.pi_pos]

/-- Negative witness on the two-point metric subspace $\{0, 1\} \subseteq \mathbb{R}$: it is not a
$\mathrm{CAT}(0)$ space. -/
theorem not_isCATKappaSpace_zero_pair_real : ¬ IsCATKappaSpace 0 ↥({(0 : ℝ), 1} : Set ℝ) := by
  intro h
  let p0 : ↥({(0 : ℝ), 1} : Set ℝ) := ⟨0, Or.inl rfl⟩
  let p1 : ↥({(0 : ℝ), 1} : Set ℝ) := ⟨1, Or.inr rfl⟩
  obtain ⟨γ, hγ⟩ := h.2.1 p0 p1 (by rw [catKappaDiameter_zero]; exact edist_lt_top _ _)
  have h1 : dist p0 (γ (1 / 2)) = (1 / 2 : ℝ) * dist p0 p1 :=
    hγ.dist_source_apply ⟨by norm_num, by norm_num⟩
  have h01 : dist p0 p1 = 1 := by simp [p0, p1, Subtype.dist_eq, Real.dist_eq]
  rw [h01, mul_one, Subtype.dist_eq, Real.dist_eq] at h1
  rcases (γ (1 / 2)).property with hval | hval
  · rw [hval] at h1; norm_num [p0] at h1
  · rw [mem_singleton_iff] at hval; rw [hval] at h1; norm_num [p0] at h1

end CATKappa

end Metric

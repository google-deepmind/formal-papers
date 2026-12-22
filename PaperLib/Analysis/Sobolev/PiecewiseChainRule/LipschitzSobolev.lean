module

public import TauCeti.Analysis.Sobolev.W1p.Lipschitz.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Bounded Lipschitz Maps in Weak Sobolev Spaces

This module establishes the embedding of Lipschitz maps on open subsets of finite-dimensional real
normed and inner product spaces into weak derivative spaces and first-order Sobolev spaces
`W^{1,p}(Ω, μ)` for every exponent `1 ≤ p ≤ ∞` (including the endpoint `p = ∞`), together with
coordinate projections for `EuclideanSpace ℝ (Fin m)`-valued Lipschitz maps and a nontrivial
positive witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `LipschitzOnWith.hasWeakFDerivOn_fderiv`: a `K`-Lipschitz map on an open set `Ω` between
  finite-dimensional real normed spaces has weak Fréchet derivative `fderiv ℝ u` on `Ω` satisfying
  `‖fderiv ℝ u x‖ ≤ K` for every `x ∈ Ω`.
* `LipschitzOnWith.euclidean_coord`, `LipschitzOnWith.hasWeakFDerivOn_euclidean_fderiv_comp`:
  coordinate-wise Lipschitz regularity and weak Fréchet derivative compatibility for
  `EuclideanSpace ℝ (Fin m)`-valued Lipschitz maps.
* `TauCeti.W1p.ofLipschitzOnWith`,
  `TauCeti.W1p.value_ofLipschitzOnWith_ae`, `TauCeti.W1p.gradient_ofLipschitzOnWith_ae`,
  `TauCeti.W1p.ae_norm_gradient_ofLipschitzOnWith_le`,
  `TauCeti.W1p.norm_gradient_ofLipschitzOnWith_top_le`,
  `TauCeti.W1p.ofExponentLE_ofLipschitzOnWith`,
  `TauCeti.W1p.ofLipschitzOnWith_eq_of_value_ae_eq`,
  `TauCeti.W1p.ofLipschitzOnWith_coord`: canonical `W^{1,p}(Ω, μ)` embedding of a Lipschitz
  function on a bounded open set, norm bounds, exponent-lowering compatibility, and Euclidean
  coordinate projection.
* `Sobolev.lipschitzOnWith_hingeFin2`, `Sobolev.w1pHingeFin2`, `Sobolev.w1pHingeFin2_def`,
  `Sobolev.norm_gradient_w1pHingeFin2_le`, `Sobolev.norm_gradient_w1pHingeFin2_eq`:
  positive witness `x ↦ max (x 0) 0` in `W^{1,∞}(ball 0 1)` on `EuclideanSpace ℝ (Fin 2)` with
  gradient norm equal to `1`.

## References

* Charles Pierre, Guy Vallet, *A mathematical model of marine mucilage, the case of the liga on
  the Basque coast*, arXiv:2301.03476 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Weak Fréchet derivatives of Lipschitz maps on open sets -/

namespace LipschitzOnWith

section WeakDeriv

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {Ω : Opens E}

/-- A `K`-Lipschitz map `u : E → F` on an open set `Ω` between finite-dimensional real normed
spaces has `fderiv ℝ u` as its weak Fréchet derivative on `Ω`, and `‖fderiv ℝ u x‖ ≤ K` for every
point `x ∈ Ω`. -/
theorem hasWeakFDerivOn_fderiv {K : ℝ≥0} {u : E → F}
    (hu : LipschitzOnWith K u Ω) :
    HasWeakFDerivOn μ Ω u (fderiv ℝ u) ∧ ∀ x ∈ (Ω : Set E), ‖fderiv ℝ u x‖ ≤ K := by
  have hu_loc : LocallyLipschitzOn (Ω : Set E) u :=
    fun _ _ ↦ ⟨K, Ω, self_mem_nhdsWithin, hu⟩
  refine ⟨hu_loc.hasWeakFDerivOn_fderiv, fun x hx ↦ ?_⟩
  exact norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hx) hu

/-- Each coordinate `x ↦ u x i` of a `K`-Lipschitz map into `EuclideanSpace ℝ (Fin m)` is
`K`-Lipschitz on the same domain. -/
theorem euclidean_coord {E : Type*} [PseudoEMetricSpace E]
    {m : ℕ} {K : ℝ≥0} {s : Set E} {u : E → EuclideanSpace ℝ (Fin m)}
    (hu : LipschitzOnWith K u s) (i : Fin m) :
    LipschitzOnWith K (fun x ↦ u x i) s := by
  intro x hx y hy
  rw [edist_dist]
  calc ENNReal.ofReal (dist (u x i) (u y i))
      = ENNReal.ofReal ‖(u x - u y) i‖ := by simp [Real.dist_eq]
    _ ≤ ENNReal.ofReal ‖u x - u y‖ := ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ i)
    _ = ENNReal.ofReal (dist (u x) (u y)) := by rw [dist_eq_norm]
    _ = edist (u x) (u y) := (edist_dist _ _).symm
    _ ≤ K * edist x y := hu hx hy

end WeakDeriv

section WeakDerivEuclid

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}

/-- For a `K`-Lipschitz map `u : E → EuclideanSpace ℝ (Fin m)` on an open set `Ω`, each coordinate
map `x ↦ u x i` has weak Fréchet derivative `x ↦ (EuclideanSpace.proj i).comp (fderiv ℝ u x)` on
`Ω`, which agrees almost everywhere on `Ω` with `fderiv ℝ (fun x ↦ u x i)` and has operator norm
bounded by `K` at every point of `Ω`. -/
theorem hasWeakFDerivOn_euclidean_fderiv_comp {m : ℕ} {K : ℝ≥0}
    {u : E → EuclideanSpace ℝ (Fin m)} (hu : LipschitzOnWith K u Ω) (i : Fin m) :
    HasWeakFDerivOn μ Ω (fun x ↦ u x i)
      (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x)) ∧
      ((fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x)) =ᵐ[μ.restrict Ω]
        fderiv ℝ (fun x ↦ u x i)) ∧
      ∀ x ∈ (Ω : Set E), ‖(EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x)‖ ≤ K := by
  have hweak := (hu.hasWeakFDerivOn_fderiv (μ := μ)).1.clm_comp
    (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hcoord := (hu.euclidean_coord i).hasWeakFDerivOn_fderiv (μ := μ)
  have hproj : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ (1 : ℝ) :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [EuclideanSpace.proj] using PiLp.norm_apply_le z i
  refine ⟨hweak, hweak.ae_eq hcoord.1, fun x hx ↦ ?_⟩
  calc ‖(EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x)‖
      ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ * ‖fderiv ℝ u x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * K := mul_le_mul hproj
        ((hu.hasWeakFDerivOn_fderiv (μ := μ)).2 x hx)
        (norm_nonneg _) zero_le_one
    _ = K := one_mul _

end WeakDerivEuclid

end LipschitzOnWith

/-! ### Bounded Lipschitz maps in `W^{1,p}(Ω, μ)` for `1 ≤ p ≤ ∞` -/

namespace TauCeti.W1p

private lemma exists_abs_le_of_lipschitzOnWith {E : Type*} [NormedAddCommGroup E]
    {Ω : Opens E} (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzOnWith K u Ω) :
    ∃ K₀ : ℝ, ∀ x ∈ (Ω : Set E), |u x| ≤ K₀ := by
  rcases (Ω : Set E).eq_empty_or_nonempty with hΩe | ⟨x₀, hx₀⟩
  · exact ⟨0, by simp [hΩe]⟩
  · obtain ⟨R, hR⟩ := hΩ.subset_closedBall x₀
    refine ⟨(K : ℝ) * max R 0 + ‖u x₀‖, fun x hx ↦ ?_⟩
    have hdist : dist x x₀ ≤ max R 0 := (mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
    calc |u x|
        = ‖u x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖u x - u x₀‖ + ‖u x₀‖ := norm_le_norm_sub_add _ _
      _ = dist (u x) (u x₀) + ‖u x₀‖ := by rw [dist_eq_norm]
      _ ≤ K * dist x x₀ + ‖u x₀‖ := add_le_add (hu.dist_le_mul x hx x₀ hx₀) le_rfl
      _ ≤ K * max R 0 + ‖u x₀‖ := by gcongr

section BoundedLipschitzW1p

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {Ω : Opens E}

section Exponent

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Canonical `W^{1,p}(Ω, μ)` element associated to a `K`-Lipschitz function `u : E → ℝ` on a
bounded open set `Ω`, for any exponent `1 ≤ p ≤ ∞`. -/
noncomputable def ofLipschitzOnWith (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℝ≥0}
    {u : E → ℝ} (hu : LipschitzOnWith K u Ω) : W1p μ Ω p :=
  (exists_value_gradient_ae_eq_of_lipschitzOnWith (mu := μ) (Omega := Ω) (p := p) hu
    (exists_abs_le_of_lipschitzOnWith hΩ hu).choose_spec hΩ.measure_lt_top.ne).choose

/-- The Sobolev value of `ofLipschitzOnWith hΩ hu` agrees almost everywhere on `Ω` with `u`. -/
theorem value_ofLipschitzOnWith_ae (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℝ≥0}
    {u : E → ℝ} (hu : LipschitzOnWith K u Ω) :
    value (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ hu) =ᵐ[μ.restrict Ω] u :=
  (exists_value_gradient_ae_eq_of_lipschitzOnWith (mu := μ) (Omega := Ω) (p := p) hu
    (exists_abs_le_of_lipschitzOnWith hΩ hu).choose_spec hΩ.measure_lt_top.ne).choose_spec.1

/-- The weak gradient of `ofLipschitzOnWith hΩ hu` agrees almost everywhere on `Ω` with the
Riesz dual of `fderiv ℝ u`. -/
theorem gradient_ofLipschitzOnWith_ae (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℝ≥0}
    {u : E → ℝ} (hu : LipschitzOnWith K u Ω) :
    gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ hu) =ᵐ[μ.restrict Ω]
      (fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x)) :=
  (exists_value_gradient_ae_eq_of_lipschitzOnWith (mu := μ) (Omega := Ω) (p := p) hu
    (exists_abs_le_of_lipschitzOnWith hΩ hu).choose_spec hΩ.measure_lt_top.ne).choose_spec.2

/-- The weak gradient of `ofLipschitzOnWith hΩ hu` has pointwise norm bounded by `K` almost
everywhere on `Ω`. -/
theorem ae_norm_gradient_ofLipschitzOnWith_le (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzOnWith K u Ω) :
    ∀ᵐ x ∂μ.restrict Ω,
      ‖gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ hu) x‖ ≤ K :=
  ae_norm_gradient_le_of_lipschitzOnWith _ (value_ofLipschitzOnWith_ae hΩ hu) hu

/-- Any element of `W^{1,p}(Ω, μ)` whose value agrees almost everywhere on `Ω` with a Lipschitz
function `u` equals `ofLipschitzOnWith hΩ hu`. -/
theorem ofLipschitzOnWith_eq_of_value_ae_eq (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzOnWith K u Ω) {U : W1p μ Ω p}
    (hU : value U =ᵐ[μ.restrict Ω] u) :
    U = ofLipschitzOnWith hΩ hu :=
  ext_value (Lp.ext (hU.trans (value_ofLipschitzOnWith_ae hΩ hu).symm))

/-- The `L^∞` weak-gradient norm of `ofLipschitzOnWith` at `p = ⊤` is bounded above by the
Lipschitz constant `K`. -/
theorem norm_gradient_ofLipschitzOnWith_top_le (hΩ : Bornology.IsBounded (Ω : Set E))
    {K : ℝ≥0} {u : E → ℝ} (hu : LipschitzOnWith K u Ω) :
    ‖gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := ⊤) hΩ hu)‖ ≤ K :=
  MeasureTheory.Lp.norm_le_of_ae_bound_top K.coe_nonneg
    (ae_norm_gradient_ofLipschitzOnWith_le hΩ hu)

/-- Lowering the Sobolev exponent maps the canonical Lipschitz Sobolev class at exponent `q` to
the canonical Lipschitz Sobolev class at exponent `p ≤ q`. -/
@[simp]
theorem ofExponentLE_ofLipschitzOnWith {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [IsFiniteMeasure (μ.restrict (Ω : Set E))] (hpq : p ≤ q)
    (hΩ : Bornology.IsBounded (Ω : Set E)) {K : ℝ≥0} {u : E → ℝ}
    (hu : LipschitzOnWith K u Ω) :
    ofExponentLE hpq (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := q) hΩ hu) =
      ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ hu :=
  ext_value (Lp.ext (by
    rw [coeFn_value_ofExponentLE]
    exact (value_ofLipschitzOnWith_ae (μ := μ) (Ω := Ω) (p := q) hΩ hu).trans
      (value_ofLipschitzOnWith_ae (μ := μ) (Ω := Ω) (p := p) hΩ hu).symm))

/-- Coordinate characterization of `ofLipschitzOnWith` for a `K`-Lipschitz map
`u : E → EuclideanSpace ℝ (Fin m)`: each coordinate `x ↦ u x i` defines a `W^{1,p}(Ω, μ)` class
whose value is `u · i` a.e., whose weak gradient is the Riesz dual of
`(EuclideanSpace.proj i).comp (fderiv ℝ u ·)` a.e., and whose gradient norm is bounded a.e. by
`K`. -/
theorem ofLipschitzOnWith_coord (hΩ : Bornology.IsBounded (Ω : Set E)) {m : ℕ}
    {K : ℝ≥0} {u : E → EuclideanSpace ℝ (Fin m)} (hu : LipschitzOnWith K u Ω) (i : Fin m) :
    value (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ (hu.euclidean_coord i))
        =ᵐ[μ.restrict Ω] (fun x ↦ u x i) ∧
      gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ (hu.euclidean_coord i))
        =ᵐ[μ.restrict Ω] (fun x ↦ (InnerProductSpace.toDual ℝ E).symm
          ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ u x))) ∧
      ∀ᵐ x ∂μ.restrict Ω,
        ‖gradient (ofLipschitzOnWith (μ := μ) (Ω := Ω) (p := p) hΩ
          (hu.euclidean_coord i)) x‖ ≤ K := by
  have hcomp := hu.hasWeakFDerivOn_euclidean_fderiv_comp (μ := μ) i
  refine ⟨value_ofLipschitzOnWith_ae hΩ (hu.euclidean_coord i), ?_,
    ae_norm_gradient_ofLipschitzOnWith_le hΩ (hu.euclidean_coord i)⟩
  filter_upwards [gradient_ofLipschitzOnWith_ae (p := p) hΩ (hu.euclidean_coord i),
    hcomp.2.1] with x hg hfd
  rw [hg, hfd]

end Exponent

end BoundedLipschitzW1p

end TauCeti.W1p

/-! ### Positive Euclidean witness in `W^{1,∞}(ball 0 1)` -/

namespace Sobolev

section Witness

/-- The coordinate hinge `x ↦ max (x 0) 0` on `EuclideanSpace ℝ (Fin 2)` is `1`-Lipschitz on
`ball 0 1`. -/
theorem lipschitzOnWith_hingeFin2 :
    LipschitzOnWith 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ max (x 0) 0)
      (Metric.ball 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
  calc dist (max (x 0) 0) (max (y 0) 0)
      = |max (x 0) 0 - max (y 0) 0| := Real.dist_eq _ _
    _ ≤ |x 0 - y 0| := abs_max_sub_max_le_abs (x 0) (y 0) 0
    _ = ‖(x - y) 0‖ := by simp
    _ ≤ ‖x - y‖ := PiLp.norm_apply_le (x - y) 0
    _ = (1 : ℝ≥0) * dist x y := by simp [dist_eq_norm]

/-- Canonical element of `W^{1,∞}(ball 0 1)` on `EuclideanSpace ℝ (Fin 2)` representing the hinge
`x ↦ max (x 0) 0`. -/
noncomputable def w1pHingeFin2 :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ ⊤ :=
  W1p.ofLipschitzOnWith Metric.isBounded_ball lipschitzOnWith_hingeFin2

/-- Definitional formula for `Sobolev.w1pHingeFin2`. -/
theorem w1pHingeFin2_def :
    w1pHingeFin2 = W1p.ofLipschitzOnWith Metric.isBounded_ball lipschitzOnWith_hingeFin2 := by rfl

/-- The `L^∞` weak-gradient norm of `w1pHingeFin2` on `ball 0 1` is at most `1`. -/
theorem norm_gradient_w1pHingeFin2_le : ‖W1p.gradient w1pHingeFin2‖ ≤ 1 :=
  W1p.norm_gradient_ofLipschitzOnWith_top_le Metric.isBounded_ball lipschitzOnWith_hingeFin2

/-- The `L^∞` weak-gradient norm of `w1pHingeFin2` on `ball 0 1` equals `1`. -/
theorem norm_gradient_w1pHingeFin2_eq : ‖W1p.gradient w1pHingeFin2‖ = 1 := by
  refine le_antisymm norm_gradient_w1pHingeFin2_le ?_
  let V : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ {x | 0 < x 0}
  have hV_open : IsOpen V :=
    Metric.isOpen_ball.inter
      (isOpen_Ioi.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hV_sub : V ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := Set.inter_subset_left
  have hx₀ : ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ∈ V := by
    refine ⟨?_, ?_⟩
    · simp [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single]
      norm_num
    · simp [PiLp.smul_apply, EuclideanSpace.single]
  have hV_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) V :=
    hV_open.measure_pos volume ⟨_, hx₀⟩
  have hneBot : (ae (volume.restrict V)).NeBot := ae_restrict_neBot.mpr hV_pos.ne'
  have hgrad_ae : ∀ᵐ x ∂volume.restrict V,
      W1p.gradient w1pHingeFin2 x =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) 0) := by
    have hres := ae_restrict_of_ae_restrict_of_subset hV_sub
      (W1p.gradient_ofLipschitzOnWith_ae (μ := volume)
        (Ω := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩) (p := ⊤)
        Metric.isBounded_ball lipschitzOnWith_hingeFin2)
    filter_upwards [hres, ae_restrict_mem hV_open.measurableSet] with x hx hxV
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ max (y 0) 0) =ᶠ[𝓝 x]
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) := by
      filter_upwards [hV_open.mem_nhds hxV] with y hyV
      exact max_eq_left hyV.2.le
    have hfd : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ max (y 0) 0) x =
        EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) :=
      (heq.fderiv_eq).trans (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv
    rw [w1pHingeFin2_def, hx, hfd]
  have hbound_ae := ae_restrict_of_ae_restrict_of_subset hV_sub
    (MeasureTheory.Lp.ae_norm_le_norm_top (W1p.gradient w1pHingeFin2))
  obtain ⟨x, hgx, hbx⟩ := (hgrad_ae.and hbound_ae).exists
  have hproj_norm : ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ = 1 := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
      simpa [EuclideanSpace.proj] using PiLp.norm_apply_le z 0) ?_
    have hsingle : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [PiLp.norm_single]
    calc (1 : ℝ) = ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ := by simp
      _ ≤ ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ *
          ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).le_opNorm _
      _ = ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ := by rw [hsingle, mul_one]
  calc (1 : ℝ) = ‖EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)‖ := hproj_norm.symm
    _ = ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm
          (EuclideanSpace.proj (𝕜 := ℝ) 0)‖ :=
        (LinearIsometryEquiv.norm_map _ _).symm
    _ = ‖W1p.gradient w1pHingeFin2 x‖ := by rw [hgx]
    _ ≤ ‖W1p.gradient w1pHingeFin2‖ := hbx

end Witness

end Sobolev

end

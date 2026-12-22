/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.TubularRetraction

import PaperLib.Geometry.RetractRational.AnalyticChart
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Linear-Uniformizer Curve Charts, Weighted Jet Interpolation, and Valuation Pole Cancellation

Foundational analytic and algebraic results on nonsingular real affine curves (`localKrullDim ≤ 1`)
used to prove uniform regular approximation into compact nonsingular rational varieties under
standard Lean axioms:

1. **Component-meeting real-analytic Weierstrass approximation**
   (`MvPolynomial.IsNonsingular.exists_analyticOnNhd_approx_meeting_zariskiOpen`): perturbs any
   continuous map `g : C(X, Z)` into a compact nonsingular Zariski-irreducible real algebraic set
   `Z` to a real-analytic map `h` on an ambient open neighborhood `W ⊇ X` within uniform distance
   `ε` of `g` such that every Euclidean connected component of `X` meets the preimage of a given
   nonempty Zariski-open subset `U_Z ⊆ Z`.
2. **Affine-linear polynomial uniformizer charts and dimension-0 isolation**
   (`MvPolynomial.IsNonsingularAt.exists_linear_uniformizer_curve_chart`,
   `MvPolynomial.IsNonsingularAt.isOpen_singleton_of_localKrullDim_eq_zero`): equips every
   nonsingular point `p : X` of local Krull dimension `1` with a real-analytic local curve chart
   `ψ_p` inverted by an affine-linear polynomial `u_p` with quadratic Euclidean comparability, and
   shows that nonsingular points of local Krull dimension `0` are isolated open singletons in `X`.
3. **Weighted Hermite jet Stone–Weierstrass polynomial interpolation**
   (`MvPolynomial.IsNonsingular.exists_weighted_jet_polynomial`): approximates any real-analytic
   scalar function `φ` on `W ⊇ X` by an ambient polynomial `P` whose error on `X` is bounded by a
   prescribed multiple `δ` of the `M`-th power of the product of squared Euclidean distances to a
   finite set `S_fin` of dimension-1 nonsingular points.
4. **Coordinate-stalk valuation-ring pole cancellation**
   (`MvPolynomial.IsNonsingular.isRegularFunction_of_eqOn_div_dense_curve`): uses the discrete
   valuation / field structure (`ValuationRing`) of the regular local coordinate stalks of
   dimension `≤ 1` to promote any continuous function `f : X → ℝ` satisfying a polynomial clearing
   relation `eval x.1 Ψ * f x = eval x.1 Φ` with `Dense {x : X | eval x.1 Ψ ≠ 0}` to a global
   regular function `IsRegularFunction f`.

## Main declarations

- `MvPolynomial.IsNonsingular.exists_analyticOnNhd_approx_meeting_zariskiOpen`
- `MvPolynomial.IsNonsingularAt.exists_linear_uniformizer_curve_chart`
- `MvPolynomial.IsNonsingularAt.isOpen_singleton_of_localKrullDim_eq_zero`
- `MvPolynomial.IsNonsingular.exists_weighted_jet_polynomial`
- `MvPolynomial.IsNonsingular.isRegularFunction_of_eqOn_div_dense_curve`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Set Topology
open scoped ContDiff

namespace MvPolynomial

private theorem exists_uniform_ball_in_open {ι : Type*} [PseudoMetricSpace ι]
    {K Ω : Set ι} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ K, ∀ z : ι, dist z y < δ → z ∈ Ω := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hy ↦ hy.elim⟩
  have hrad : ∀ y : K, ∃ r : ℝ, 0 < r ∧ Metric.ball y.val (2 * r) ⊆ Ω := fun y ↦ by
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ y.val (hKΩ y.property)
    exact ⟨R / 2, half_pos hR, by simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hsub⟩
  choose r hr_pos hball using hrad
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover (fun y : K ↦ Metric.ball y.val (r y))
    (fun _ ↦ Metric.isOpen_ball)
    (fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos _)⟩)
  obtain ⟨y₀, hy₀⟩ := hKne
  obtain ⟨i₀, hi₀_s, _⟩ := mem_iUnion₂.mp (hs_cov hy₀)
  obtain ⟨i_min, _, hi_min_le⟩ := s.exists_min_image r ⟨i₀, hi₀_s⟩
  refine ⟨r i_min, hr_pos i_min, fun y hyK z hzy ↦ ?_⟩
  obtain ⟨i, hi_s, hy_ball⟩ := mem_iUnion₂.mp (hs_cov hyK)
  refine hball i (Metric.mem_ball.mpr ?_)
  have h1 : dist z y < r i := hzy.trans_le (hi_min_le i hi_s)
  have h2 : dist y i.val < r i := Metric.mem_ball.mp hy_ball
  linarith [dist_triangle z y i.val]

/-- **Component-meeting real-analytic Weierstrass approximation**: for a compact nonsingular real
algebraic set `X ⊆ σ → ℝ`, a compact nonsingular Zariski-irreducible real algebraic set
`Z ⊆ ρ → ℝ`, a nonempty Zariski-open subset `U_Z ⊆ Z`, a continuous map `g : C(X, Z)`, and any
`ε > 0`, there exist an open neighborhood `W ⊆ σ → ℝ` of `X` and a real-analytic map
`h : (σ → ℝ) → (ρ → ℝ)` on `W` mapping `W` into `Z` within uniform distance `ε` of `g` on `X` such
that every Euclidean connected component of `X` meets `{x : X | h x.1 ∈ U_Z}`. -/
theorem IsNonsingular.exists_analyticOnNhd_approx_meeting_zariskiOpen {σ ρ : Type*}
    [Fintype σ] [Fintype ρ] {X : Set (σ → ℝ)} {Z U_Z : Set (ρ → ℝ)}
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hZ : IsAlgebraicSet ℝ Z) (hZirr : IsZariskiIrreducible Z)
    (hZcomp : IsCompact Z) (hZns : IsNonsingular ℝ Z)
    (hUZ : IsZariskiOpenIn U_Z Z) (hUZne : U_Z.Nonempty)
    (g : C(X, Z)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (W : Set (σ → ℝ)) (h : (σ → ℝ) → (ρ → ℝ)),
      IsOpen W ∧ X ⊆ W ∧ AnalyticOnNhd ℝ h W ∧ (∀ w ∈ W, h w ∈ Z) ∧
      (∀ x : X, dist (h x.val) (g x).val < ε) ∧
      (∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.val ∈ U_Z) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨∅, 0, isOpen_empty, Subset.rfl, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
      fun x ↦ x.property.elim, fun x ↦ x.property.elim⟩
  have : LocallyConnectedSpace X := hXns.locallyConnectedSpace hX
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  obtain ⟨Ω_Z, π_Z, hΩ_open, hZΩ, hπ_an, hπ_mem, hπ_id⟩ :=
    IsNonsingular.exists_analytic_tubular_retraction hZ hZns hZcomp Subset.rfl
  obtain ⟨δ₀, hδ₀_pos, hδ₀_tube⟩ := exists_uniform_ball_in_open hZcomp hΩ_open hZΩ
  let r₀ : ℝ := δ₀ / 2
  have hr₀_pos : 0 < r₀ := half_pos hδ₀_pos
  let T_Z : Set (ρ → ℝ) :=
    (fun p : (ρ → ℝ) × (ρ → ℝ) ↦ p.1 + p.2) '' (Z ×ˢ Metric.closedBall 0 r₀)
  have hT_comp : IsCompact T_Z :=
    (hZcomp.prod (ProperSpace.isCompact_closedBall (0 : ρ → ℝ) r₀)).image
      (continuous_fst.add continuous_snd)
  have hT_Ω : T_Z ⊆ Ω_Z := by
    rintro _ ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
    refine hδ₀_tube z hz (z + v) ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    have hvr : ‖v‖ ≤ δ₀ / 2 := by simpa [r₀, Metric.mem_closedBall, dist_zero_right] using hv
    linarith
  have hZ_T : Z ⊆ T_Z := fun z hz ↦
    ⟨(z, 0), ⟨hz, Metric.mem_closedBall_self hr₀_pos.le⟩, add_zero z⟩
  have hπ_uc : UniformContinuousOn π_Z T_Z :=
    hT_comp.uniformContinuousOn_of_continuous (hπ_an.continuousOn.mono hT_Ω)
  obtain ⟨η₀, hη₀_pos, hη₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hπ_uc (ε / 2) (half_pos hε)
  let η₁ : ℝ := min r₀ η₀
  have hη₁_pos : 0 < η₁ := lt_min hr₀_pos hη₀_pos
  have hUZ_dense : Dense (Subtype.val ⁻¹' U_Z : Set Z) :=
    IsNonsingular.dense_of_isZariskiOpenIn hZ hZirr hZns hUZ hUZne
  have hex_near : ∀ y : X, ∃ z : Z, z.val ∈ U_Z ∧ dist z.val (g y).val < η₁ := fun y ↦ by
    obtain ⟨z, hzU, hz_ball⟩ :=
      Metric.mem_closure_iff.mp (hUZ_dense (g y)) η₁ hη₁_pos
    exact ⟨z, hzU, by simpa [Subtype.dist_eq, dist_comm] using hz_ball⟩
  choose zNear hzNear_U hzNear_dist using hex_near
  let repOf : Set X → X := fun C ↦
    if hC : ∃ y : X, connectedComponent y = C then Classical.choose hC
    else ⟨hXne.some, hXne.some_mem⟩
  have hrep_cc : ∀ x : X, connectedComponent (repOf (connectedComponent x)) =
      connectedComponent x := fun x ↦ by
    dsimp only [repOf]
    split_ifs with hC
    · exact Classical.choose_spec hC
    · exact False.elim (hC ⟨x, rfl⟩)
  let shiftOf : Set X → (ρ → ℝ) := fun C ↦ (zNear (repOf C)).val - (g (repOf C)).val
  have hshift_norm : ∀ C : Set X, ‖shiftOf C‖ < η₁ := fun C ↦ by
    simpa [shiftOf, dist_eq_norm] using hzNear_dist (repOf C)
  have hshift_T : ∀ (z : Z) (C : Set X), z.val + shiftOf C ∈ T_Z := fun z C ↦
    ⟨(z.val, shiftOf C), ⟨z.property, Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact (hshift_norm C).le.trans (min_le_left r₀ η₀))⟩, rfl⟩
  let g₁_fun : X → Z := fun x ↦
    ⟨π_Z ((g x).val + shiftOf (connectedComponent x)),
      hπ_mem _ (hT_Ω (hshift_T (g x) (connectedComponent x)))⟩
  have hg₁_cont : Continuous g₁_fun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let C₀ := connectedComponent x₀
    let loc_fun : X → Z := fun x ↦
      ⟨π_Z ((g x).val + shiftOf C₀), hπ_mem _ (hT_Ω (hshift_T (g x) C₀))⟩
    have hloc_cont : Continuous loc_fun :=
      Continuous.subtype_mk
        (hπ_an.continuousOn.comp_continuous
          ((continuous_subtypeVal.comp g.continuous).add continuous_const)
          fun x ↦ hT_Ω (hshift_T (g x) C₀)) _
    refine hloc_cont.continuousAt.congr (Filter.eventually_of_mem
      (isOpen_connectedComponent.mem_nhds mem_connectedComponent) fun x hx ↦ ?_)
    have hcc : connectedComponent x = C₀ := (connectedComponent_eq hx).symm
    simp only [g₁_fun, loc_fun, hcc]
  have hg₁_dist : ∀ x : X, dist (g₁_fun x).val (g x).val < ε / 2 := fun x ↦ by
    let C := connectedComponent x
    have h1 : (g x).val + shiftOf C ∈ T_Z := hshift_T (g x) C
    have h2 : (g x).val ∈ T_Z := hZ_T (g x).property
    have hid : π_Z (g x).val = (g x).val := hπ_id (g x).val ⟨hZΩ (g x).property, (g x).property⟩
    have hdist_eq : dist (g₁_fun x).val (g x).val =
        dist (π_Z ((g x).val + shiftOf C)) (π_Z (g x).val) := by
      change dist (π_Z ((g x).val + shiftOf C)) (g x).val = _
      rw [hid]
    rw [hdist_eq]
    refine hη₀_uc _ h1 _ h2 ?_
    rw [dist_eq_norm, add_sub_cancel_left]
    exact (hshift_norm C).trans_le (min_le_right r₀ η₀)
  have hg₁_rep_U : ∀ x : X, (g₁_fun (repOf (connectedComponent x))).val ∈ U_Z := fun x ↦ by
    let r := repOf (connectedComponent x)
    have hcc : connectedComponent r = connectedComponent x := hrep_cc x
    have hsum : (g r).val + shiftOf (connectedComponent r) = (zNear r).val := by
      rw [hcc]
      exact add_sub_cancel (g r).val (zNear r).val
    change π_Z ((g r).val + shiftOf (connectedComponent r)) ∈ U_Z
    rw [hsum, hπ_id (zNear r).val ⟨hZΩ (zNear r).property, (zNear r).property⟩]
    exact hzNear_U r
  obtain ⟨Q_U, hUZ_eq⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hUZ
  have hUZ_openZ : IsOpen (Subtype.val ⁻¹' U_Z : Set Z) := by
    have heq : (Subtype.val ⁻¹' U_Z : Set Z) = {z : Z | eval z.val Q_U ≠ 0} := by
      ext z
      rw [mem_preimage, hUZ_eq]
      simp [z.property]
    rw [heq]
    exact isOpen_ne.preimage ((continuous_eval Q_U).comp continuous_subtypeVal)
  obtain ⟨s_comp, hs_comp⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ connectedComponent x) (fun _ ↦ isOpen_connectedComponent)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, mem_connectedComponent⟩)
  have hrad_U : ∀ c : X, (g₁_fun (repOf (connectedComponent c))).val ∈ U_Z →
      ∃ δ : ℝ, 0 < δ ∧ ∀ z : Z,
        dist z.val (g₁_fun (repOf (connectedComponent c))).val < δ → z.val ∈ U_Z := fun c hcU ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ :=
      Metric.isOpen_iff.mp hUZ_openZ (g₁_fun (repOf (connectedComponent c))) hcU
    exact ⟨δ, hδ_pos, fun z hz ↦ hball (by simpa [Subtype.dist_eq] using hz)⟩
  let radOf : X → ℝ := fun c ↦
    if hc : (g₁_fun (repOf (connectedComponent c))).val ∈ U_Z then
      Classical.choose (hrad_U c hc)
    else 1
  have hradOf_pos : ∀ c : X, 0 < radOf c := fun c ↦ by
    dsimp only [radOf]
    split_ifs with hc
    · exact (Classical.choose_spec (hrad_U c hc)).1
    · exact zero_lt_one
  have hfold : ∀ s : Finset X,
      0 < s.fold min (ε / 2) radOf ∧
      s.fold min (ε / 2) radOf ≤ ε / 2 ∧
      ∀ c ∈ s, s.fold min (ε / 2) radOf ≤ radOf c := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨half_pos hε, le_rfl, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | insert a s ha ih =>
      simp only [Finset.fold_insert ha]
      refine ⟨lt_min (hradOf_pos a) ih.1, (min_le_right _ _).trans ih.2.1, fun c hc ↦ ?_⟩
      rcases Finset.mem_insert.mp hc with rfl | hcs
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (ih.2.2 c hcs)
  let δ_U : ℝ := s_comp.fold min (ε / 2) radOf
  have hδ_U_pos : 0 < δ_U := (hfold s_comp).1
  have hδ_U_le_half : δ_U ≤ ε / 2 := (hfold s_comp).2.1
  have hδ_U_le_rad : ∀ c ∈ s_comp, δ_U ≤ radOf c := (hfold s_comp).2.2
  obtain ⟨W, h, hW_open, hXW, hh_an, hhZ, hh_dist⟩ :=
    IsNonsingular.exists_analyticOnNhd_approx hXcomp hZ hZcomp hZns ⟨g₁_fun, hg₁_cont⟩ hδ_U_pos
  refine ⟨W, h, hW_open, hXW, hh_an, hhZ, fun x ↦ ?_, fun x ↦ ?_⟩
  · calc
      dist (h x.val) (g x).val ≤ dist (h x.val) (g₁_fun x).val + dist (g₁_fun x).val (g x).val :=
        dist_triangle _ _ _
      _ < δ_U + ε / 2 := add_lt_add (hh_dist x) (hg₁_dist x)
      _ ≤ ε / 2 + ε / 2 := add_le_add_left hδ_U_le_half _
      _ = ε := add_halves ε
  · obtain ⟨c, hc_s, hx_cc⟩ := mem_iUnion₂.mp (hs_comp (mem_univ x))
    have hcc_eq : connectedComponent x = connectedComponent c := (connectedComponent_eq hx_cc).symm
    let y : X := repOf (connectedComponent c)
    refine ⟨y, hrep_cc c |>.trans hcc_eq.symm, ?_⟩
    have hcU : (g₁_fun y).val ∈ U_Z := hg₁_rep_U c
    have hrad_spec := (Classical.choose_spec (hrad_U c hcU)).2
    have hrad_eq : radOf c = Classical.choose (hrad_U c hcU) := by
      dsimp only [radOf]
      split_ifs with hc
      · rfl
      · exact False.elim (hc hcU)
    refine hrad_spec ⟨h y.val, hhZ y.val (hXW y.property)⟩ ?_
    rw [← hrad_eq]
    exact (hh_dist y).trans_le (hδ_U_le_rad c hc_s)

private theorem exists_poly_jet_approx_analyticAt_zero :
    ∀ (K : ℕ) {φ : ℝ → ℝ}, AnalyticAt ℝ φ 0 →
      ∃ (P_t : Polynomial ℝ) (δ B : ℝ), 0 < δ ∧ 0 ≤ B ∧
        ∀ s : ℝ, |s| < δ → |φ s - P_t.eval s| ≤ B * |s| ^ (K + 1)
  | 0, φ, hφ => by
    obtain ⟨p, hp⟩ := hφ
    let φ₁ : ℝ → ℝ := dslope φ 0
    have hφ₁_an : AnalyticAt ℝ φ₁ 0 := ⟨_, hp.dslope_fslope⟩
    have hφ₁_cont : ContinuousAt φ₁ 0 := hφ₁_an.continuousAt
    have h_ev : ∀ᶠ s : ℝ in 𝓝 0, |φ₁ s| < |φ₁ 0| + 1 :=
      hφ₁_cont.abs.eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_add_one |φ₁ 0|))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp h_ev
    refine ⟨Polynomial.C (φ 0), δ, |φ₁ 0| + 1, hδ_pos, by positivity, fun s hs ↦ ?_⟩
    have hsub : φ s - φ 0 = s * φ₁ s := by
      have h := sub_smul_dslope φ 0 s
      simpa [φ₁, sub_zero, smul_eq_mul] using h.symm
    rw [Polynomial.eval_C, hsub, abs_mul, pow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hδ (by simpa [Real.dist_eq] using hs)).le (abs_nonneg s)
  | K + 1, φ, hφ => by
    obtain ⟨p, hp⟩ := hφ
    let φ₁ : ℝ → ℝ := dslope φ 0
    have hφ₁_an : AnalyticAt ℝ φ₁ 0 := ⟨_, hp.dslope_fslope⟩
    obtain ⟨P₁, δ, B, hδ_pos, hB, hP₁⟩ := exists_poly_jet_approx_analyticAt_zero K hφ₁_an
    refine ⟨Polynomial.C (φ 0) + Polynomial.X * P₁, δ, B, hδ_pos, hB, fun s hs ↦ ?_⟩
    have hsub : φ s - (φ 0 + s * P₁.eval s) = s * (φ₁ s - P₁.eval s) := by
      have h := sub_smul_dslope φ 0 s
      have h1 : φ s - φ 0 = s * φ₁ s := by simpa [φ₁, sub_zero, smul_eq_mul] using h.symm
      linarith
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hsub, abs_mul, pow_succ', mul_comm B]
    have hle := mul_le_mul_of_nonneg_left (hP₁ s hs) (abs_nonneg s)
    linarith

/-- **Affine-linear polynomial uniformizer chart at a dimension-1 nonsingular point**: for a real
algebraic set `X ⊆ σ → ℝ` (`[Fintype σ]`), an ambient open neighborhood `W ⊇ X`, and a nonsingular
point `p : X` with `localKrullDim ℝ X p = 1`, there exist `r_p > 0`, an open neighborhood
`U_p ⊆ X` of `p`, a homeomorphism `α_p : Metric.ball 0 r_p ≃ₜ U_p` sending `0` to `p`, a
real-analytic curve `ψ_p : ℝ → (σ → ℝ)` on `Metric.ball 0 r_p` with `ψ_p 0 = p.1`, an
affine-linear polynomial `u_p : MvPolynomial σ ℝ` satisfying `eval (ψ_p s) u_p = s` along the
chart, and quadratic Euclidean comparability constants `0 < c_lo` and `0 < C_hi`. -/
theorem IsNonsingularAt.exists_linear_uniformizer_curve_chart {σ : Type*} [Fintype σ]
    {X W : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hW_open : IsOpen W) (hXW : X ⊆ W)
    {p : X} (hp_ns : IsNonsingularAt ℝ X p) (hdim : localKrullDim ℝ X p = 1) :
    ∃ (r_p : ℝ) (U_p : Set X) (α_p : Metric.ball (0 : ℝ) r_p ≃ₜ U_p)
      (ψ_p : ℝ → (σ → ℝ)) (u_p : MvPolynomial σ ℝ) (c_lo C_hi : ℝ) (hr_pos : 0 < r_p),
      IsOpen U_p ∧ p ∈ U_p ∧ 0 < c_lo ∧ 0 < C_hi ∧
      (α_p ⟨0, Metric.mem_ball_self hr_pos⟩).val = p ∧
      AnalyticOnNhd ℝ ψ_p (Metric.ball (0 : ℝ) r_p) ∧
      ψ_p 0 = p.val ∧
      (∀ s : Metric.ball (0 : ℝ) r_p,
        ψ_p s.val = (α_p s).val.val ∧ ψ_p s.val ∈ W ∧ eval (ψ_p s.val) u_p = s.val) ∧
      (∀ s ∈ Metric.ball (0 : ℝ) r_p,
        c_lo * s ^ 2 ≤ ∑ i : σ, (ψ_p s i - p.val i) ^ 2 ∧
        ∑ i : σ, (ψ_p s i - p.val i) ^ 2 ≤ C_hi * s ^ 2) := by
  obtain ⟨Ω, r, Φ, Ψ, _, hΩ_open, hp_Ω, hΩ_W, hr_pos, hΦ_an, hΨ_an, hΦ_p, hΨ_0,
      hBij, hL, hR, hX_iff, _, _, _⟩ :=
    hp_ns.exists_analytic_submanifold_chart hX hW_open (hXW p.property)
  let d := localKrullDim ℝ X p
  let k := Fintype.card σ - d
  let idx₀ : Fin d := finCongr hdim.symm 0
  let inVec : ℝ → (Fin d → ℝ) × (Fin k → ℝ) := fun t ↦ (fun _ ↦ t, 0)
  have hinVec_an : AnalyticOnNhd ℝ inVec univ := fun t _ ↦ by
    have h1 : AnalyticAt ℝ (fun s : ℝ ↦ (fun _ : Fin d ↦ s)) t :=
      (ContinuousLinearMap.pi fun _ : Fin d ↦ ContinuousLinearMap.id ℝ ℝ).analyticAt t
    have h2 : AnalyticAt ℝ (fun _ : ℝ ↦ (0 : Fin k → ℝ)) t := analyticAt_const
    have heq : inVec = fun s ↦
        ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ) (fun _ ↦ s) +
          ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin k → ℝ) 0 := by
      ext s j
      · simp [inVec]
      · simp [inVec]
    rw [heq]
    exact (((ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin k → ℝ)).analyticAt _).comp h1).add
      (((ContinuousLinearMap.inr ℝ (Fin d → ℝ) (Fin k → ℝ)).analyticAt _).comp h2)
  let γ₀ : ℝ → (σ → ℝ) := fun t ↦ Ψ (inVec t)
  have hin_B : ∀ t ∈ Metric.ball (0 : ℝ) r,
      inVec t ∈ Metric.ball (0 : Fin d → ℝ) r ×ˢ Metric.ball (0 : Fin k → ℝ) r := fun t ht ↦ by
    refine ⟨?_, Metric.mem_ball_self hr_pos⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hr_pos]
    intro _
    simpa [inVec, Real.dist_eq] using ht
  have hγ₀_an : AnalyticOnNhd ℝ γ₀ (Metric.ball (0 : ℝ) r) := fun t ht ↦
    (hΨ_an (inVec t) (hin_B t ht)).comp (hinVec_an t (mem_univ t))
  have hγ₀_0 : γ₀ 0 = p.val := hΨ_0
  have hΦ_γ₀ : ∀ t ∈ Metric.ball (0 : ℝ) r, (Φ (γ₀ t)).1 idx₀ = t := fun t ht ↦ by
    have h := congrArg Prod.fst (hR (inVec t) (hin_B t ht))
    exact congrFun h idx₀
  have hderiv_ne : deriv γ₀ 0 ≠ 0 := by
    intro h0
    have hγ₀_d : HasDerivAt γ₀ (deriv γ₀ 0) 0 :=
      (hγ₀_an 0 (Metric.mem_ball_self hr_pos)).differentiableAt.hasDerivAt
    have hΦ_d : HasFDerivAt Φ (fderiv ℝ Φ p.val) (γ₀ 0) := by
      rw [hγ₀_0]
      exact (hΦ_an p.val hp_Ω).differentiableAt.hasFDerivAt
    let projIdx : ((Fin d → ℝ) × (Fin k → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) idx₀).comp
        (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin k → ℝ))
    have hcomp_d : HasDerivAt (fun t : ℝ ↦ projIdx (Φ (γ₀ t)))
        (projIdx (fderiv ℝ Φ p.val (deriv γ₀ 0))) 0 :=
      (projIdx.hasFDerivAt.comp (γ₀ 0) hΦ_d).comp_hasDerivAt 0 hγ₀_d
    have hid_ev : (fun t : ℝ ↦ projIdx (Φ (γ₀ t))) =ᶠ[𝓝 0] id :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_pos) fun t ht ↦ hΦ_γ₀ t ht
    have h1 := (hcomp_d.congr_of_eventuallyEq hid_ev.symm).unique (hasDerivAt_id (0 : ℝ))
    rw [h0, map_zero, map_zero] at h1
    exact zero_ne_one h1
  obtain ⟨s₀, hs₀_ne⟩ : ∃ s₀ : σ, deriv γ₀ 0 s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hderiv_ne (funext hall)
  let v₀ : ℝ := deriv γ₀ 0 s₀
  let u_p : MvPolynomial σ ℝ := C v₀⁻¹ * (MvPolynomial.X s₀ - C (p.val s₀))
  let τ : ℝ → ℝ := fun t ↦ eval (γ₀ t) u_p
  have hτ_eq : ∀ t : ℝ, τ t = v₀⁻¹ * (γ₀ t s₀ - p.val s₀) := fun t ↦ by
    simp [τ, u_p]
  have hτ_0 : τ 0 = 0 := by simp [hτ_eq, hγ₀_0]
  have hτ_an : AnalyticOnNhd ℝ τ (Metric.ball (0 : ℝ) r) := fun t ht ↦ by
    have hproj : AnalyticAt ℝ (fun z : σ → ℝ ↦ z s₀) (γ₀ t) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) s₀).analyticAt (γ₀ t)
    have hc : AnalyticAt ℝ (fun s : ℝ ↦ γ₀ s s₀) t := hproj.comp (hγ₀_an t ht)
    have hfun : τ = fun s ↦ v₀⁻¹ * (γ₀ s s₀ - p.val s₀) := funext hτ_eq
    rw [hfun]
    exact analyticAt_const.mul (hc.sub analyticAt_const)
  have hτ_deriv : HasDerivAt τ 1 0 := by
    have hγ₀_d : HasDerivAt γ₀ (deriv γ₀ 0) 0 :=
      (hγ₀_an 0 (Metric.mem_ball_self hr_pos)).differentiableAt.hasDerivAt
    have hcoord_d : HasDerivAt (fun t : ℝ ↦ γ₀ t s₀) v₀ 0 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) s₀).hasFDerivAt.comp_hasDerivAt
        0 hγ₀_d
    have hsub_d : HasDerivAt (fun t : ℝ ↦ γ₀ t s₀ - p.val s₀) v₀ 0 :=
      hcoord_d.sub_const (p.val s₀)
    have hmul_d : HasDerivAt (fun t : ℝ ↦ v₀⁻¹ * (γ₀ t s₀ - p.val s₀)) (v₀⁻¹ * v₀) 0 :=
      hsub_d.const_mul v₀⁻¹
    rw [inv_mul_cancel₀ hs₀_ne] at hmul_d
    rwa [show (fun t : ℝ ↦ v₀⁻¹ * (γ₀ t s₀ - p.val s₀)) = τ from (funext hτ_eq).symm] at hmul_d
  have hτ_fderiv : HasFDerivAt τ (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) 0 := by
    have hclm : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) =
        (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) := by
      ext
      simp
    exact hclm ▸ hτ_deriv.hasFDerivAt
  have hτ_cd0 : ContDiffAt ℝ ω τ 0 := (hτ_an 0 (Metric.mem_ball_self hr_pos)).contDiffAt
  have hn_om : (ω : ℕ∞ω) ≠ 0 := by simp
  let φ_τ := hτ_cd0.toOpenPartialHomeomorph τ hτ_fderiv hn_om
  have hφ_coe : (φ_τ : ℝ → ℝ) = τ := rfl
  have h0_src : (0 : ℝ) ∈ φ_τ.source := hτ_cd0.mem_toOpenPartialHomeomorph_source hτ_fderiv hn_om
  have hsymm_cd0 : ContDiffAt ℝ ω φ_τ.symm (τ 0) := hτ_cd0.to_localInverse hτ_fderiv hn_om
  rw [hτ_0] at hsymm_cd0
  have hsymm_0 : φ_τ.symm 0 = 0 := by
    have h := φ_τ.left_inv h0_src
    rwa [hφ_coe, hτ_0] at h
  obtain ⟨r_an, hr_an_pos, hsymm_an_ball⟩ := hsymm_cd0.analyticAt.exists_ball_analyticOnNhd
  let T_good : Set ℝ :=
    φ_τ.target ∩ φ_τ.symm ⁻¹' (φ_τ.source ∩ Metric.ball (0 : ℝ) r)
  have hT_good_open : IsOpen T_good :=
    φ_τ.isOpen_inter_preimage_symm (φ_τ.open_source.inter Metric.isOpen_ball)
  have h0_T_good : (0 : ℝ) ∈ T_good :=
    ⟨hτ_0 ▸ φ_τ.map_source h0_src, by simp [hsymm_0, h0_src, Metric.mem_ball_self hr_pos]⟩
  obtain ⟨r_tg, hr_tg_pos, hball_T_good⟩ := Metric.isOpen_iff.mp hT_good_open 0 h0_T_good
  let r₁ : ℝ := min r_an r_tg
  have hr₁_pos : 0 < r₁ := lt_min hr_an_pos hr_tg_pos
  let ψ_p : ℝ → (σ → ℝ) := fun s ↦ γ₀ (φ_τ.symm s)
  have hsymm_in : ∀ s ∈ Metric.ball (0 : ℝ) r₁,
      s ∈ φ_τ.target ∧ φ_τ.symm s ∈ φ_τ.source ∧ φ_τ.symm s ∈ Metric.ball (0 : ℝ) r := by
    intro s hs
    have hs_tg := hball_T_good (Metric.ball_subset_ball (min_le_right r_an r_tg) hs)
    exact ⟨hs_tg.1, hs_tg.2.1, hs_tg.2.2⟩
  have hψ_an₁ : AnalyticOnNhd ℝ ψ_p (Metric.ball (0 : ℝ) r₁) := fun s hs ↦
    (hγ₀_an (φ_τ.symm s) (hsymm_in s hs).2.2).comp
      (hsymm_an_ball s (Metric.ball_subset_ball (min_le_left r_an r_tg) hs))
  have hψ_0 : ψ_p 0 = p.val := by simp [ψ_p, hsymm_0, hγ₀_0]
  obtain ⟨K₀, hK₀_ev⟩ := Asymptotics.isBigO_iff.mp
    (hψ_an₁ 0 (Metric.mem_ball_self hr₁_pos)).differentiableAt.isBigO_sub
  obtain ⟨r_lip, hr_lip_pos, hlip_ball⟩ := Metric.eventually_nhds_iff.mp hK₀_ev
  let r_p : ℝ := min r₁ r_lip
  have hr_p_pos : 0 < r_p := lt_min hr₁_pos hr_lip_pos
  have hψ_mem : ∀ s ∈ Metric.ball (0 : ℝ) r_p,
      ψ_p s ∈ Ω ∧ ψ_p s ∈ X ∧ ψ_p s ∈ W ∧ eval (ψ_p s) u_p = s := fun s hs ↦ by
    have hs₁ : s ∈ Metric.ball (0 : ℝ) r₁ := Metric.ball_subset_ball (min_le_left _ _) hs
    obtain ⟨hs_tgt, _, ht_r⟩ := hsymm_in s hs₁
    have hinB := hin_B (φ_τ.symm s) ht_r
    obtain ⟨z, hzΩ, hΦz⟩ := hBij.surjOn hinB
    have hγ_Ω : ψ_p s ∈ Ω := by
      change Ψ (inVec (φ_τ.symm s)) ∈ Ω
      rwa [← hΦz, hL z hzΩ]
    have hγ_X : ψ_p s ∈ X :=
      (hX_iff (ψ_p s) hγ_Ω).mpr (congrArg Prod.snd (hR (inVec (φ_τ.symm s)) hinB))
    have hτ_s : eval (ψ_p s) u_p = s := by
      change τ (φ_τ.symm s) = s
      rw [← hφ_coe]
      exact φ_τ.right_inv hs_tgt
    exact ⟨hγ_Ω, hγ_X, hΩ_W hγ_Ω, hτ_s⟩
  let U_p : Set X :=
    {y : X | y.val ∈ Ω ∧ (Φ y.val).1 idx₀ ∈ φ_τ.source ∩ Metric.ball (0 : ℝ) r ∧
      eval y.val u_p ∈ Metric.ball (0 : ℝ) r_p}
  have hUp_open : IsOpen U_p := by
    have h1 : IsOpen {y : X | y.val ∈ Ω} := hΩ_open.preimage continuous_subtypeVal
    have h2 : IsOpen {y : X | y.val ∈ Ω ∧
        (Φ y.val).1 idx₀ ∈ φ_τ.source ∩ Metric.ball (0 : ℝ) r} := by
      let f_idx : {y : X | y.val ∈ Ω} → ℝ := fun y ↦ (Φ y.val.val).1 idx₀
      have hf_cont : Continuous f_idx :=
        (continuous_apply idx₀).comp (continuous_fst.comp
          (hΦ_an.continuousOn.comp_continuous
            (continuous_subtypeVal.comp continuous_subtypeVal) fun y ↦ y.property))
      have hpre :=
        (φ_τ.open_source.inter (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r))).preimage hf_cont
      have himg := h1.isOpenMap_subtypeVal _ hpre
      convert himg using 1
      ext y
      exact ⟨fun ⟨hyΩ, hmem⟩ ↦ ⟨⟨y, hyΩ⟩, hmem, rfl⟩,
        fun ⟨⟨_, hyΩ⟩, hmem, heq⟩ ↦ heq ▸ ⟨hyΩ, hmem⟩⟩
    have h3 : IsOpen {y : X | eval y.val u_p ∈ Metric.ball (0 : ℝ) r_p} :=
      (Metric.isOpen_ball (x := (0 : ℝ)) (ε := r_p)).preimage
        ((continuous_eval u_p).comp continuous_subtypeVal)
    convert h2.inter h3 using 1
    ext y
    simp [U_p, and_assoc]
  have hp_Up : p ∈ U_p := by
    refine ⟨hp_Ω, ?_, ?_⟩
    · rw [hΦ_p]
      exact ⟨h0_src, Metric.mem_ball_self hr_pos⟩
    · have hu0 : eval p.val u_p = 0 := by simp [u_p]
      rw [hu0]
      exact Metric.mem_ball_self hr_p_pos
  have hUp_eq_ψ : ∀ y : U_p, ψ_p (eval y.val.val u_p) = y.val.val := fun y ↦ by
    obtain ⟨hyΩ, ⟨ht_src, ht_r⟩, _⟩ := y.property
    let t : ℝ := (Φ y.val.val).1 idx₀
    have hΦ2 : (Φ y.val.val).2 = 0 := (hX_iff y.val.val hyΩ).mp y.val.property
    have hΦ1 : (Φ y.val.val).1 = fun _ : Fin d ↦ t := by
      ext j
      have hj : j = idx₀ := by
        apply (finCongr hdim).injective
        ext
        omega
      rw [hj]
    have hΦ_eq : Φ y.val.val = inVec t := Prod.ext hΦ1 hΦ2
    have hy_γ : y.val.val = γ₀ t := by
      rw [← hL y.val.val hyΩ, hΦ_eq]
    have hu_τ : eval y.val.val u_p = φ_τ t := by
      rw [hy_γ]
      rfl
    rw [hu_τ]
    change γ₀ (φ_τ.symm (φ_τ t)) = y.val.val
    rw [φ_τ.left_inv ht_src, ← hy_γ]
  have hψ_an_rp : AnalyticOnNhd ℝ ψ_p (Metric.ball (0 : ℝ) r_p) :=
    hψ_an₁.mono (Metric.ball_subset_ball (min_le_left _ _))
  have hψ_Up : ∀ s : Metric.ball (0 : ℝ) r_p,
      (⟨ψ_p s.val, (hψ_mem s.val s.property).2.1⟩ : X) ∈ U_p := fun s ↦ by
    have hs₁ : s.val ∈ Metric.ball (0 : ℝ) r₁ :=
      Metric.ball_subset_ball (min_le_left _ _) s.property
    obtain ⟨_, hsymm_src, hsymm_r⟩ := hsymm_in s.val hs₁
    have hΦ_idx : (Φ (ψ_p s.val)).1 idx₀ = φ_τ.symm s.val :=
      hΦ_γ₀ (φ_τ.symm s.val) hsymm_r
    refine ⟨(hψ_mem s.val s.property).1, ?_, ?_⟩
    · rw [hΦ_idx]
      exact ⟨hsymm_src, hsymm_r⟩
    · rw [(hψ_mem s.val s.property).2.2.2]
      exact s.property
  let toUp : Metric.ball (0 : ℝ) r_p → U_p := fun s ↦
    ⟨⟨ψ_p s.val, (hψ_mem s.val s.property).2.1⟩, hψ_Up s⟩
  let invUp : U_p → Metric.ball (0 : ℝ) r_p := fun y ↦
    ⟨eval y.val.val u_p, y.property.2.2⟩
  have htoUp_cont : Continuous toUp :=
    Continuous.subtype_mk
      (Continuous.subtype_mk
        (hψ_an_rp.continuousOn.comp_continuous continuous_subtypeVal fun s ↦ s.property) _) _
  have hinvUp_cont : Continuous invUp :=
    Continuous.subtype_mk
      ((continuous_eval u_p).comp (continuous_subtypeVal.comp continuous_subtypeVal)) _
  let α_p : Metric.ball (0 : ℝ) r_p ≃ₜ U_p :=
    { toFun := toUp
      invFun := invUp
      left_inv := fun s ↦ Subtype.ext (hψ_mem s.val s.property).2.2.2
      right_inv := fun y ↦ Subtype.ext (Subtype.ext (hUp_eq_ψ y))
      continuous_toFun := htoUp_cont
      continuous_invFun := hinvUp_cont }
  let K₁ : ℝ := max 1 K₀
  let C_hi : ℝ := max 1 ((Fintype.card σ : ℝ) * K₁ ^ 2)
  have hC_hi_pos : 0 < C_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨r_p, U_p, α_p, ψ_p, u_p, v₀ ^ 2, C_hi, hr_p_pos, hUp_open, hp_Up,
    sq_pos_of_ne_zero hs₀_ne, hC_hi_pos, Subtype.ext hψ_0, hψ_an_rp, hψ_0,
    fun s ↦ ⟨rfl, (hψ_mem s.val s.property).2.2.1, (hψ_mem s.val s.property).2.2.2⟩,
    fun s hs ↦ ⟨?_, ?_⟩⟩
  · have hu_s : v₀⁻¹ * (ψ_p s s₀ - p.val s₀) = s := by
      simpa [u_p] using (hψ_mem s hs).2.2.2
    have hdiff_s₀ : ψ_p s s₀ - p.val s₀ = v₀ * s := by
      calc
        ψ_p s s₀ - p.val s₀ = v₀ * (v₀⁻¹ * (ψ_p s s₀ - p.val s₀)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hs₀_ne, one_mul]
        _ = v₀ * s := by rw [hu_s]
    have hsq_s₀ : v₀ ^ 2 * s ^ 2 = (ψ_p s s₀ - p.val s₀) ^ 2 := by
      rw [hdiff_s₀]
      ring
    rw [hsq_s₀]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (ψ_p s i - p.val i)) (Finset.mem_univ s₀)
  · have hs_lip : dist s 0 < r_lip :=
      Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hs)
    have hnorm_le : ‖ψ_p s - p.val‖ ≤ K₁ * |s| := by
      have h0 := hlip_ball hs_lip
      rw [hψ_0, sub_zero, Real.norm_eq_abs] at h0
      exact h0.trans (mul_le_mul_of_nonneg_right (le_max_right 1 K₀) (abs_nonneg s))
    have hK₁_pos : 0 ≤ K₁ := le_trans zero_le_one (le_max_left 1 K₀)
    have hcoord_sq : ∀ i : σ, (ψ_p s i - p.val i) ^ 2 ≤ K₁ ^ 2 * s ^ 2 := fun i ↦ by
      have hi_abs : |ψ_p s i - p.val i| ≤ K₁ * |s| :=
        (norm_le_pi_norm (ψ_p s - p.val) i).trans hnorm_le
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hi_abs 2
      simpa [sq_abs, mul_pow] using hsq
    calc
      ∑ i : σ, (ψ_p s i - p.val i) ^ 2
        ≤ ∑ _i : σ, (K₁ ^ 2 * s ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord_sq i
      _ = ((Fintype.card σ : ℝ) * K₁ ^ 2) * s ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ C_hi * s ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s)

/-- At a nonsingular point `p : X` of a real algebraic set `X ⊆ σ → ℝ` (`[Finite σ]`) of local
Krull dimension `localKrullDim ℝ X p = 0`, the singleton `{p}` is Euclidean-open in `X`. -/
theorem IsNonsingularAt.isOpen_singleton_of_localKrullDim_eq_zero {σ : Type*} [Finite σ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) {p : X}
    (hp_ns : IsNonsingularAt ℝ X p) (hdim : localKrullDim ℝ X p = 0) :
    IsOpen ({p} : Set X) := by
  obtain ⟨W, hW_open, hpW, ⟨e⟩⟩ := hp_ns.exists_nhds_homeomorph_euclidean_ball hX
  have hW_eq : W = {p} := by
    refine Subset.antisymm (fun y hy ↦ mem_singleton_iff.mpr ?_) (singleton_subset_iff.mpr hpW)
    have he_val : (e ⟨y, hy⟩).val = (e ⟨p, hpW⟩).val :=
      (EuclideanSpace.equiv (Fin (localKrullDim ℝ X p)) ℝ).injective <|
        funext fun i ↦ False.elim (Nat.not_lt_zero i.val (hdim ▸ i.isLt))
    exact congrArg Subtype.val (e.injective (Subtype.ext he_val))
  exact hW_eq ▸ hW_open

private noncomputable def distSqPoly {σ : Type*} [Fintype σ] (z : σ → ℝ) : MvPolynomial σ ℝ :=
  ∑ i : σ, (MvPolynomial.X i - C (z i)) ^ 2

private theorem eval_distSqPoly {σ : Type*} [Fintype σ] (z w : σ → ℝ) :
    eval w (distSqPoly z) = ∑ i : σ, (w i - z i) ^ 2 := by
  simp [distSqPoly]

private theorem eval_distSqPoly_nonneg {σ : Type*} [Fintype σ] (z w : σ → ℝ) :
    0 ≤ eval w (distSqPoly z) := by
  rw [eval_distSqPoly]
  exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i - z i)

private theorem eval_distSqPoly_eq_zero_iff {σ : Type*} [Fintype σ] (z w : σ → ℝ) :
    eval w (distSqPoly z) = 0 ↔ w = z := by
  rw [eval_distSqPoly]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j - z j)).mp h
    i (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

private theorem eval_distSqPoly_pos_of_ne {σ : Type*} [Fintype σ] {z w : σ → ℝ} (h : w ≠ z) :
    0 < eval w (distSqPoly z) :=
  lt_of_le_of_ne (eval_distSqPoly_nonneg z w)
    (Ne.symm ((eval_distSqPoly_eq_zero_iff z w).not.mpr h))

private theorem eval_aeval_mvPolynomial {σ : Type*} (u : MvPolynomial σ ℝ)
    (P : Polynomial ℝ) (w : σ → ℝ) :
    eval w (Polynomial.aeval u P) = P.eval (eval w u) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | monomial k c => simp

private theorem one_sub_geom_factor :
    ∀ (N : ℕ) (y : ℝ), 1 - (1 - y) * (∑ k ∈ Finset.range N, y ^ k) = y ^ N
  | 0, _ => by simp
  | N + 1, y => by
    rw [Finset.sum_range_succ, mul_add]
    have ih := one_sub_geom_factor N y
    calc
      1 - ((1 - y) * ∑ k ∈ Finset.range N, y ^ k + (1 - y) * y ^ N)
        = (1 - (1 - y) * ∑ k ∈ Finset.range N, y ^ k) - (1 - y) * y ^ N := by ring
      _ = y ^ N - (1 - y) * y ^ N := by rw [ih]
      _ = y ^ (N + 1) := by ring

private theorem exists_mvPolynomial_approx_on_compact {σ : Type*} {X : Set (σ → ℝ)}
    (hX : IsCompact X) (g : C(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : MvPolynomial σ ℝ, ∀ x : X, |eval x.val P - g x| < ε := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let evalAlgHom : MvPolynomial σ ℝ →ₐ[ℝ] C(X, ℝ) :=
    { toFun := fun P ↦ ⟨fun x : X ↦ eval x.val P, (continuous_eval P).comp continuous_subtypeVal⟩
      map_one' := by
        ext
        simp
      map_mul' := fun _ _ ↦ by
        ext
        simp
      map_zero' := by
        ext
        simp
      map_add' := fun _ _ ↦ by
        ext
        simp
      commutes' := fun _ ↦ by
        ext
        simp }
  have hsep : evalAlgHom.range.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨i, hi⟩ : ∃ i : σ, x.val i ≠ y.val i := by
      by_contra hall
      push Not at hall
      exact hxy (Subtype.ext (funext hall))
    refine ⟨fun z : X ↦ z.val i, ⟨evalAlgHom (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, ?_⟩, hi⟩
    ext z
    simp [evalAlgHom]
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    evalAlgHom.range hsep
  have hg_mem : g ∈ closure (evalAlgHom.range : Set C(X, ℝ)) := by
    change g ∈ evalAlgHom.range.topologicalClosure
    rw [hdense]
    trivial
  obtain ⟨_, ⟨P, rfl⟩, hP_dist⟩ := Metric.mem_closure_iff.mp hg_mem ε hε
  refine ⟨P, fun x ↦ ?_⟩
  have hlt : dist (evalAlgHom P x) (g x) < ε :=
    (ContinuousMap.dist_apply_le_dist x).trans_lt (by simpa [dist_comm] using hP_dist)
  simpa [evalAlgHom, Real.dist_eq] using hlt

/-- **Weighted Hermite jet Stone–Weierstrass polynomial interpolation**: given a compact real
algebraic set `X ⊆ σ → ℝ` (`[Fintype σ]`), an ambient open neighborhood `W ⊇ X`, a finite subset
`S_fin : Finset X` of nonsingular points of local Krull dimension `1`, a real-analytic scalar
function `φ : (σ → ℝ) → ℝ` on `W`, an exponent `M ≥ 1`, and `δ > 0`, there exists a polynomial
`P : MvPolynomial σ ℝ` satisfying
`|eval x.1 P - φ x.1| ≤ eval x.1 (∏ p ∈ S_fin, (∑ i : σ, (X i - C (p.1 i)) ^ 2) ^ M) * δ` on `X`. -/
theorem IsNonsingular.exists_weighted_jet_polynomial {σ : Type*} [Fintype σ]
    {X W : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X)
    (hW_open : IsOpen W) (hXW : X ⊆ W)
    (S_fin : Finset X) (hS_ns : ∀ p ∈ S_fin, IsNonsingularAt ℝ X p)
    (hS_dim : ∀ p ∈ S_fin, localKrullDim ℝ X p = 1)
    {φ : (σ → ℝ) → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    {M : ℕ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : MvPolynomial σ ℝ,
      ∀ x : X,
        |eval x.val P - φ x.val| ≤
          eval x.val (∏ p ∈ S_fin, (∑ i : σ, (MvPolynomial.X i - C (p.val i)) ^ 2) ^ M) * δ := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨0, fun x ↦ x.property.elim⟩
  let N_jet : ℕ := 2 * M + 1
  choose r_p U_p α_p ψ_p u_p c_lo C_hi hr_pos hUp_open hp_Up hc_lo hC_hi hα_0
    hψ_an hψ_0 hψ_spec hψ_quad using fun p : S_fin ↦
      (hS_ns p.val p.property).exists_linear_uniformizer_curve_chart hX hW_open hXW
          (hS_dim p.val p.property)
  have hφψ_an : ∀ p : S_fin, AnalyticAt ℝ (fun s ↦ φ (ψ_p p s)) 0 := fun p ↦ by
    have h0W : ψ_p p 0 ∈ W := (hψ_0 p).symm ▸ hXW p.val.property
    exact (hφ (ψ_p p 0) h0W).comp (hψ_an p 0 (Metric.mem_ball_self (hr_pos p)))
  choose P_t δ_t B_t hδ_t hB_t hP_t using fun p : S_fin ↦
    exists_poly_jet_approx_analyticAt_zero (2 * M) (hφψ_an p)
  let J_p : S_fin → MvPolynomial σ ℝ := fun p ↦ Polynomial.aeval (u_p p) (P_t p)
  let A_p : S_fin → MvPolynomial σ ℝ := fun p ↦
    ∏ l ∈ S_fin.erase p.val,
      (C ((eval p.val.val (distSqPoly l.val))⁻¹) * distSqPoly l.val) ^ N_jet
  let E_p : S_fin → MvPolynomial σ ℝ := fun p ↦
    A_p p * ∑ k ∈ Finset.range N_jet, (1 - A_p p) ^ k
  let T : MvPolynomial σ ℝ := ∑ p ∈ S_fin.attach, E_p p * J_p p
  let Q_S : MvPolynomial σ ℝ := ∏ p ∈ S_fin, distSqPoly p.val ^ M
  have hbound_poly : ∀ G : MvPolynomial σ ℝ,
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x : X, |eval x.val G| ≤ K := fun G ↦ by
    obtain ⟨K₀, hK₀⟩ := hXcomp.exists_bound_of_continuousOn (continuous_eval G).continuousOn
    exact ⟨max 0 K₀, le_max_left 0 K₀, fun x ↦ (hK₀ x.val x.property).trans (le_max_right 0 K₀)⟩
  have hlocal_T : ∀ q : S_fin, ∃ (r_q B_q : ℝ),
      0 < r_q ∧ r_q ≤ r_p q ∧ 0 ≤ B_q ∧
      ∀ s : ℝ, |s| < r_q → |φ (ψ_p q s) - eval (ψ_p q s) T| ≤ B_q * |s| ^ N_jet := fun q ↦ by
    have hη_an : AnalyticAt ℝ (fun s ↦ 1 - eval (ψ_p q s) (A_p q)) 0 := by
      have hp_an : AnalyticAt ℝ (fun z : σ → ℝ ↦ eval z (1 - A_p q)) (ψ_p q 0) :=
        AnalyticOnNhd.eval_mvPolynomial (1 - A_p q) (ψ_p q 0) (mem_univ _)
      have hcomp := hp_an.comp (hψ_an q 0 (Metric.mem_ball_self (hr_pos q)))
      simpa [Function.comp_def, map_sub, map_one] using hcomp
    have hη_0 : (1 : ℝ) - eval (ψ_p q 0) (A_p q) = 0 := by
      rw [hψ_0 q]
      have hprod1 : eval q.val.val (A_p q) = 1 := by
        simp only [A_p, map_prod, map_pow, map_mul, eval_C]
        refine Finset.prod_eq_one fun l hl ↦ ?_
        have hne : q.val.val ≠ l.val :=
          Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hl).symm
        rw [inv_mul_cancel₀ (eval_distSqPoly_pos_of_ne hne).ne', one_pow]
      rw [hprod1, sub_self]
    obtain ⟨ps_η, hps_η⟩ := hη_an
    let η₁ : ℝ → ℝ := dslope (fun s ↦ 1 - eval (ψ_p q s) (A_p q)) 0
    have hη₁_an : AnalyticAt ℝ η₁ 0 := ⟨_, hps_η.dslope_fslope⟩
    have hη₁_cont : ContinuousAt η₁ 0 := hη₁_an.continuousAt
    have hη₁_ev : ∀ᶠ s : ℝ in 𝓝 0, |η₁ s| < |η₁ 0| + 1 :=
      hη₁_cont.abs.eventually
        ((isOpen_lt continuous_id continuous_const).mem_nhds (lt_add_one |η₁ 0|))
    obtain ⟨r_η, hr_η_pos, hr_η⟩ := Metric.eventually_nhds_iff.mp hη₁_ev
    let C_η : ℝ := |η₁ 0| + 1
    have hC_η_nn : 0 ≤ C_η := by positivity
    obtain ⟨K_Jq, hK_Jq_nn, hK_Jq⟩ := hbound_poly (J_p q)
    have hother_term : ∀ p ∈ S_fin.attach.erase q,
        ∃ B_pq : ℝ, 0 ≤ B_pq ∧ ∀ s : ℝ, |s| < min 1 (r_p q) →
          |eval (ψ_p q s) (E_p p * J_p p)| ≤ B_pq * |s| ^ N_jet := fun p hp ↦ by
      have hp_ne_q : p ≠ q := Finset.ne_of_mem_erase hp
      have hq_mem_er : q.val ∈ S_fin.erase p.val :=
        Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hp_ne_q.symm, q.property⟩
      let A_rest : MvPolynomial σ ℝ :=
        ∏ l ∈ (S_fin.erase p.val).erase q.val,
          (C ((eval p.val.val (distSqPoly l.val))⁻¹) * distSqPoly l.val) ^ N_jet
      let c_pq : ℝ := (eval p.val.val (distSqPoly q.val.val))⁻¹ ^ N_jet
      let G_rest : MvPolynomial σ ℝ :=
        C c_pq * A_rest * (∑ k ∈ Finset.range N_jet, (1 - A_p p) ^ k) * J_p p
      obtain ⟨K_rest, hK_rest_nn, hK_rest⟩ := hbound_poly G_rest
      refine ⟨(C_hi q) ^ N_jet * K_rest, mul_nonneg (pow_nonneg (hC_hi q).le _) hK_rest_nn,
        fun s hs ↦ ?_⟩
      have hs_rp : s ∈ Metric.ball (0 : ℝ) (r_p q) := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact hs.trans_le (min_le_right 1 (r_p q))
      have hs_le1 : |s| ≤ 1 := (hs.trans_le (min_le_left 1 (r_p q))).le
      have hψ_X : ψ_p q s ∈ X := (hψ_spec q ⟨s, hs_rp⟩).1 ▸ ((α_p q ⟨s, hs_rp⟩).val.property)
      have hAp_split : A_p p =
          (C ((eval p.val.val (distSqPoly q.val.val))⁻¹) * distSqPoly q.val.val) ^ N_jet * A_rest :=
        (Finset.mul_prod_erase (S_fin.erase p.val)
          (fun l ↦ (C ((eval p.val.val
              (distSqPoly l.val))⁻¹) * distSqPoly l.val) ^ N_jet) hq_mem_er).symm
      have hEJ_eq : eval (ψ_p q s) (E_p p * J_p p) =
          eval (ψ_p q s) (distSqPoly q.val.val) ^ N_jet * eval (ψ_p q s) G_rest := by
        simp only [E_p, G_rest, c_pq, hAp_split, mul_pow, map_mul, map_pow, eval_C]
        ring
      have hdsq_le : |eval (ψ_p q s) (distSqPoly q.val.val)| ≤ C_hi q * |s| := by
        rw [abs_of_nonneg (eval_distSqPoly_nonneg _ _), eval_distSqPoly]
        have hquad := (hψ_quad q s hs_rp).2
        have hsq_le : s ^ 2 ≤ |s| := by
          rw [ ← sq_abs, sq]
          exact mul_le_of_le_one_right (abs_nonneg s) hs_le1
        exact hquad.trans (mul_le_mul_of_nonneg_left hsq_le (hC_hi q).le)
      have hpow_le : |eval (ψ_p q s) (distSqPoly q.val.val)| ^ N_jet ≤
          (C_hi q) ^ N_jet * |s| ^ N_jet := by
        simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hdsq_le N_jet
      rw [hEJ_eq, abs_mul, abs_pow]
      calc
        |eval (ψ_p q s) (distSqPoly q.val.val)| ^ N_jet * |eval (ψ_p q s) G_rest|
          ≤ ((C_hi q) ^ N_jet * |s| ^ N_jet) * K_rest :=
            mul_le_mul hpow_le (hK_rest ⟨ψ_p q s, hψ_X⟩) (abs_nonneg _)
              (mul_nonneg (pow_nonneg (hC_hi q).le _) (pow_nonneg (abs_nonneg s) _))
        _ = ((C_hi q) ^ N_jet * K_rest) * |s| ^ N_jet := by ring
    choose B_pq hB_pq_nn hB_pq using fun p : {p // p ∈ S_fin.attach.erase q} ↦
      hother_term p.val p.property
    let r_q : ℝ := min (min 1 (r_p q)) (min (δ_t q) r_η)
    have hr_q_pos : 0 < r_q :=
      lt_min (lt_min zero_lt_one (hr_pos q)) (lt_min (hδ_t q) hr_η_pos)
    let B_sum : ℝ := ∑ p : {p // p ∈ S_fin.attach.erase q}, B_pq p
    have hB_sum_nn : 0 ≤ B_sum := Finset.sum_nonneg fun p _ ↦ hB_pq_nn p
    let B_q : ℝ := B_t q + C_η ^ N_jet * K_Jq + B_sum
    have hBq_nn : 0 ≤ B_q :=
      add_nonneg (add_nonneg (hB_t q) (mul_nonneg (pow_nonneg hC_η_nn _) hK_Jq_nn)) hB_sum_nn
    refine ⟨r_q, B_q, hr_q_pos,
      (min_le_left _ _).trans (min_le_right 1 (r_p q)), hBq_nn, fun s hs ↦ ?_⟩
    have hs_1rp : |s| < min 1 (r_p q) := hs.trans_le (min_le_left _ _)
    have hs_rp : s ∈ Metric.ball (0 : ℝ) (r_p q) := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      exact hs_1rp.trans_le (min_le_right 1 (r_p q))
    have hs_δt : |s| < δ_t q := (hs.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
    have hs_rη : dist s 0 < r_η := by
      rw [Real.dist_eq, sub_zero]
      exact (hs.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
    have hψ_X : ψ_p q s ∈ X := (hψ_spec q ⟨s, hs_rp⟩).1 ▸ ((α_p q ⟨s, hs_rp⟩).val.property)
    have hJq_eval : eval (ψ_p q s) (J_p q) = (P_t q).eval s := by
      rw [eval_aeval_mvPolynomial, (hψ_spec q ⟨s, hs_rp⟩).2.2]
    have h1_bound : |φ (ψ_p q s) - eval (ψ_p q s) (J_p q)| ≤ B_t q * |s| ^ N_jet := by
      rw [hJq_eval]
      exact hP_t q s hs_δt
    have h1_sub_Eq : 1 - eval (ψ_p q s) (E_p q) = (1 - eval (ψ_p q s) (A_p q)) ^ N_jet := by
      simp only [E_p, map_mul, map_sum, map_pow, map_sub, map_one]
      simpa [sub_sub_cancel] using one_sub_geom_factor N_jet (1 - eval (ψ_p q s) (A_p q))
    have hη_le : |1 - eval (ψ_p q s) (A_p q)| ≤ C_η * |s| := by
      have hds := sub_smul_dslope (fun t ↦ 1 - eval (ψ_p q t) (A_p q)) 0 s
      have heq_s : 1 - eval (ψ_p q s) (A_p q) = s * η₁ s := by
        have h0 := hη_0
        have h1 : (1 - eval (ψ_p q s) (A_p q)) - (1 - eval (ψ_p q 0) (A_p q)) = s * η₁ s := by
          simpa [η₁, sub_zero, smul_eq_mul] using hds.symm
        linarith
      rw [heq_s, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hr_η hs_rη).le (abs_nonneg s)
    have h2_bound : |(1 - eval (ψ_p q s) (E_p q)) * eval (ψ_p q s) (J_p q)| ≤
        (C_η ^ N_jet * K_Jq) * |s| ^ N_jet := by
      rw [h1_sub_Eq, abs_mul, abs_pow]
      have hpow : |1 - eval (ψ_p q s) (A_p q)| ^ N_jet ≤ C_η ^ N_jet * |s| ^ N_jet := by
        simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hη_le N_jet
      calc
        |1 - eval (ψ_p q s) (A_p q)| ^ N_jet * |eval (ψ_p q s) (J_p q)|
          ≤ (C_η ^ N_jet * |s| ^ N_jet) * K_Jq :=
            mul_le_mul hpow (hK_Jq ⟨ψ_p q s, hψ_X⟩) (abs_nonneg _)
              (mul_nonneg (pow_nonneg hC_η_nn _) (pow_nonneg (abs_nonneg s) _))
        _ = (C_η ^ N_jet * K_Jq) * |s| ^ N_jet := by ring
    have h3_bound : |∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p)| ≤
        B_sum * |s| ^ N_jet := by
      have hattach_sum : ∑ p ∈ S_fin.attach.erase q, |eval (ψ_p q s) (E_p p * J_p p)| =
          ∑ p : {p // p ∈ S_fin.attach.erase q}, |eval (ψ_p q s) (E_p p.val * J_p p.val)| :=
        (Finset.sum_attach (S_fin.attach.erase q)
          (fun p ↦ |eval (ψ_p q s) (E_p p * J_p p)|)).symm
      calc
        |∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p)|
          ≤ ∑ p ∈ S_fin.attach.erase q, |eval (ψ_p q s) (E_p p * J_p p)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ p : {p // p ∈ S_fin.attach.erase q}, |eval (ψ_p q s) (E_p p.val * J_p p.val)| :=
            hattach_sum
        _ ≤ ∑ p : {p // p ∈ S_fin.attach.erase q}, B_pq p * |s| ^ N_jet :=
            Finset.sum_le_sum fun p _ ↦ hB_pq p s hs_1rp
        _ = B_sum * |s| ^ N_jet := (Finset.sum_mul _ _ _).symm
    have hT_split : eval (ψ_p q s) T =
        eval (ψ_p q s) (E_p q) * eval (ψ_p q s) (J_p q) +
          ∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p) := by
      simp only [T, map_sum]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach S_fin q), map_mul]
    have hdecomp : φ (ψ_p q s) - eval (ψ_p q s) T =
        (φ (ψ_p q s) - eval (ψ_p q s) (J_p q)) +
          ((1 - eval (ψ_p q s) (E_p q)) * eval (ψ_p q s) (J_p q) -
            ∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p)) := by
      rw [hT_split]
      ring
    rw [hdecomp]
    calc
      |(φ (ψ_p q s) - eval (ψ_p q s) (J_p q)) +
          ((1 - eval (ψ_p q s) (E_p q)) * eval (ψ_p q s) (J_p q) -
            ∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p))|
        ≤ |φ (ψ_p q s) - eval (ψ_p q s) (J_p q)| +
            |(1 - eval (ψ_p q s) (E_p q)) * eval (ψ_p q s) (J_p q) -
              ∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p)| := abs_add_le _ _
      _ ≤ |φ (ψ_p q s) - eval (ψ_p q s) (J_p q)| +
            (|(1 - eval (ψ_p q s) (E_p q)) * eval (ψ_p q s) (J_p q)| +
              |∑ p ∈ S_fin.attach.erase q, eval (ψ_p q s) (E_p p * J_p p)|) :=
            add_le_add_right (abs_sub _ _) _
      _ ≤ B_t q * |s| ^ N_jet +
            ((C_η ^ N_jet * K_Jq) * |s| ^ N_jet + B_sum * |s| ^ N_jet) :=
            add_le_add h1_bound (add_le_add h2_bound h3_bound)
      _ = B_q * |s| ^ N_jet := by ring
  choose r_q B_q hr_q_pos hr_q_le hB_q_nn hB_q using hlocal_T
  have hQS_nonneg : ∀ w : σ → ℝ, 0 ≤ eval w Q_S := fun w ↦ by
    simp only [Q_S, map_prod, map_pow]
    exact Finset.prod_nonneg fun p _ ↦ pow_nonneg (eval_distSqPoly_nonneg _ _) M
  have hQS_pos_off : ∀ x : X, x ∉ S_fin → 0 < eval x.val Q_S := fun x hx ↦ by
    simp only [Q_S, map_prod, map_pow]
    refine Finset.prod_pos fun p hp ↦ pow_pos (eval_distSqPoly_pos_of_ne ?_) M
    exact Subtype.coe_ne_coe.mpr fun hxp ↦ hx (hxp ▸ hp)
  have hQS_zero_on : ∀ p ∈ S_fin, eval p.val Q_S = 0 := fun p hp ↦ by
    simp only [Q_S, map_prod, map_pow]
    rw [← Finset.mul_prod_erase S_fin _ hp,
      (eval_distSqPoly_eq_zero_iff p.val p.val).mpr rfl,
      zero_pow (Nat.one_le_iff_ne_zero.mp hM), zero_mul]
  let R_fun : X → ℝ := fun x ↦
    if x ∈ S_fin then 0 else (φ x.val - eval x.val T) / eval x.val Q_S
  have hR_cont : Continuous R_fun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    by_cases hx₀ : x₀ ∈ S_fin
    · let q : S_fin := ⟨x₀, hx₀⟩
      let Q_other : MvPolynomial σ ℝ := ∏ l ∈ S_fin.erase q.val, distSqPoly l.val ^ M
      have hQo_0_pos : 0 < eval (ψ_p q 0) Q_other := by
        rw [hψ_0 q]
        simp only [Q_other, map_prod, map_pow]
        refine Finset.prod_pos fun l hl ↦ pow_pos (eval_distSqPoly_pos_of_ne ?_) M
        exact Subtype.coe_ne_coe.mpr (Finset.ne_of_mem_erase hl).symm
      let c_Qo : ℝ := eval (ψ_p q 0) Q_other / 2
      have hc_Qo_pos : 0 < c_Qo := half_pos hQo_0_pos
      have hQo_cont : ContinuousAt (fun s : ℝ ↦ eval (ψ_p q s) Q_other) 0 :=
        ((continuous_eval Q_other).continuousAt.comp
          (hψ_an q 0 (Metric.mem_ball_self (hr_pos q))).continuousAt)
      have hQo_ev : ∀ᶠ s : ℝ in 𝓝 0, c_Qo < eval (ψ_p q s) Q_other :=
        hQo_cont.eventually
          ((isOpen_lt continuous_const continuous_id).mem_nhds (half_lt_self hQo_0_pos))
      obtain ⟨r_o, hr_o_pos, hr_o⟩ := Metric.eventually_nhds_iff.mp hQo_ev
      let r_loc : ℝ := min (r_q q) r_o
      have hr_loc_pos : 0 < r_loc := lt_min (hr_q_pos q) hr_o_pos
      have hr_loc_rp : r_loc ≤ r_p q := (min_le_left _ _).trans (hr_q_le q)
      let U_loc : Set X := {y : X | y ∈ U_p q ∧ |eval y.val (u_p q)| < r_loc}
      have hU_loc_open : IsOpen U_loc :=
        (hUp_open q).inter
          ((isOpen_lt (continuous_abs.comp ((continuous_eval (u_p q)).comp continuous_subtypeVal))
            continuous_const))
      have hx₀_U_loc : x₀ ∈ U_loc := by
        refine ⟨hp_Up q, ?_⟩
        have hu0 : eval x₀.val (u_p q) = 0 := by
          have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (r_p q) := Metric.mem_ball_self (hr_pos q)
          have h1 := (hψ_spec q ⟨0, h0_mem⟩).2.2
          rwa [hψ_0 q] at h1
        rw [hu0, abs_zero]
        exact hr_loc_pos
      let c_denom : ℝ := (c_lo q) ^ M * c_Qo
      have hc_denom_pos : 0 < c_denom := mul_pos (pow_pos (hc_lo q) M) hc_Qo_pos
      let K_lip : ℝ := B_q q / c_denom
      have hK_lip_nn : 0 ≤ K_lip := div_nonneg (hB_q_nn q) hc_denom_pos.le
      have hbound_U_loc : ∀ y ∈ U_loc, |R_fun y| ≤ K_lip * |eval y.val (u_p q)| := fun y hy ↦ by
        by_cases hyS : y ∈ S_fin
        · simp only [R_fun, hyS, ↓reduceIte, abs_zero]
          exact mul_nonneg hK_lip_nn (abs_nonneg _)
        · simp only [R_fun, hyS, ↓reduceIte]
          let s : ℝ := eval y.val (u_p q)
          have hs_loc : |s| < r_loc := hy.2
          have hs_rp : s ∈ Metric.ball (0 : ℝ) (r_p q) := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero]
            exact hs_loc.trans_le hr_loc_rp
          have hy_eq : (α_p q ⟨s, hs_rp⟩).val = y := by
            let t := (α_p q).symm ⟨y, hy.1⟩
            have ht_app : (α_p q t).val = y := congrArg Subtype.val ((α_p q).apply_symm_apply _)
            have ht_val : t.val = s := by
              rw [← (hψ_spec q t).2.2, (hψ_spec q t).1, ht_app]
            have ht_eq : t = ⟨s, hs_rp⟩ := Subtype.ext ht_val
            rw [← ht_eq, ht_app]
          have hψ_y : ψ_p q s = y.val := by
            rw [(hψ_spec q ⟨s, hs_rp⟩).1, hy_eq]
          have hs_ne : s ≠ 0 := by
            intro hs0
            have hy_x₀ : y = x₀ := by
              rw [← hy_eq]
              have h0_eq : (⟨s, hs_rp⟩ : Metric.ball (0 : ℝ) (r_p q)) =
                  ⟨0, Metric.mem_ball_self (hr_pos q)⟩ := Subtype.ext hs0
              rw [h0_eq, hα_0 q]
            exact hyS (hy_x₀ ▸ hx₀)
          have hs_pos : 0 < |s| := abs_pos.mpr hs_ne
          have hs_rq : |s| < r_q q := hs_loc.trans_le (min_le_left _ _)
          have hs_ro : dist s 0 < r_o := by
            rw [Real.dist_eq, sub_zero]
            exact hs_loc.trans_le (min_le_right _ _)
          have hQo_lo : c_Qo ≤ eval y.val Q_other := by
            rw [← hψ_y]
            exact (hr_o hs_ro).le
          have hqq_lo : (c_lo q) ^ M * |s| ^ (2 * M) ≤ eval y.val (distSqPoly q.val.val ^ M) := by
            rw [← hψ_y, map_pow, eval_distSqPoly]
            have h1 := pow_le_pow_left₀ (mul_nonneg (hc_lo q).le (sq_nonneg s))
              (hψ_quad q s hs_rp).1 M
            have hpow_eq : (s ^ 2) ^ M = |s| ^ (2 * M) := by
              rw [← sq_abs, ← pow_mul]
            simpa [mul_pow, hpow_eq] using h1
          have hQS_lo : c_denom * |s| ^ (2 * M) ≤ eval y.val Q_S := by
            have hQS_split : eval y.val Q_S =
                eval y.val (distSqPoly q.val.val ^ M) * eval y.val Q_other := by
              simp only [Q_S, Q_other, map_prod]
              exact (Finset.mul_prod_erase S_fin _ hx₀).symm
            rw [hQS_split]
            calc
              c_denom * |s| ^ (2 * M)
                = ((c_lo q) ^ M * |s| ^ (2 * M)) * c_Qo := by ring
              _ ≤ eval y.val (distSqPoly q.val.val ^ M) * eval y.val Q_other :=
                mul_le_mul hqq_lo hQo_lo hc_Qo_pos.le (by
                  rw [map_pow]
                  exact pow_nonneg (eval_distSqPoly_nonneg _ _) M)
          have hden_pos : 0 < c_denom * |s| ^ (2 * M) :=
            mul_pos hc_denom_pos (pow_pos hs_pos (2 * M))
          have hnum_hi : |φ y.val - eval y.val T| ≤ B_q q * |s| ^ N_jet := by
            rw [← hψ_y]
            exact hB_q q s hs_rq
          rw [abs_div, abs_of_pos (hQS_pos_off y hyS)]
          calc
            |φ y.val - eval y.val T| / eval y.val Q_S
              ≤ (B_q q * |s| ^ N_jet) / (c_denom * |s| ^ (2 * M)) :=
                div_le_div₀ (mul_nonneg (hB_q_nn q) (pow_nonneg (abs_nonneg s) _))
                  hnum_hi hden_pos hQS_lo
            _ = K_lip * (|s| ^ (2 * M) * |s|) / (c_denom * |s| ^ (2 * M)) * c_denom := by
                simp only [K_lip, N_jet, pow_succ]
                field_simp [hc_denom_pos.ne']
            _ = K_lip * |s| := by
                have hs_pow_ne : |s| ^ (2 * M) ≠ 0 := pow_ne_zero (2 * M) hs_pos.ne'
                field_simp [hc_denom_pos.ne', hs_pow_ne]
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hmaj_cont : ContinuousAt (fun y : X ↦ K_lip * |eval y.val (u_p q)|) x₀ :=
        continuousAt_const.mul (continuous_abs.continuousAt.comp
          ((continuous_eval (u_p q)).continuousAt.comp continuous_subtypeVal.continuousAt))
      have hmaj_0 : K_lip * |eval x₀.val (u_p q)| = 0 := by
        have hu0 : eval x₀.val (u_p q) = 0 := by
          have h0_mem : (0 : ℝ) ∈ Metric.ball (0 : ℝ) (r_p q) := Metric.mem_ball_self (hr_pos q)
          have h1 := (hψ_spec q ⟨0, h0_mem⟩).2.2
          rwa [hψ_0 q] at h1
        simp [hu0]
      have h_ev : ∀ᶠ y : X in 𝓝 x₀, y ∈ U_loc ∧ K_lip * |eval y.val (u_p q)| < ε :=
        Filter.inter_mem (hU_loc_open.mem_nhds hx₀_U_loc)
          (hmaj_cont.eventually ((isOpen_lt continuous_id continuous_const).mem_nhds (by
            dsimp only [id]
            rw [hmaj_0]
            exact hε)))
      obtain ⟨δ_c, hδ_c_pos, hδ_c⟩ := Metric.eventually_nhds_iff.mp h_ev
      refine ⟨δ_c, hδ_c_pos, fun y hy ↦ ?_⟩
      obtain ⟨hy_U, hy_lt⟩ := hδ_c hy
      have hRx₀ : R_fun x₀ = 0 := by simp [R_fun, hx₀]
      rw [Real.dist_eq, hRx₀, sub_zero]
      exact (hbound_U_loc y hy_U).trans_lt hy_lt
    · have hopen_compl : IsOpen {y : X | y ∉ S_fin} :=
        (S_fin.finite_toSet.isClosed).isOpen_compl
      have hquot_cont : ContinuousAt
          (fun y : X ↦ (φ y.val - eval y.val T) / eval y.val Q_S) x₀ := by
        have hφ_c : ContinuousAt (fun y : X ↦ φ y.val) x₀ :=
          (hφ x₀.val (hXW x₀.property)).continuousAt.comp continuous_subtypeVal.continuousAt
        have hT_c : ContinuousAt (fun y : X ↦ eval y.val T) x₀ :=
          (continuous_eval T).continuousAt.comp continuous_subtypeVal.continuousAt
        have hQ_c : ContinuousAt (fun y : X ↦ eval y.val Q_S) x₀ :=
          (continuous_eval Q_S).continuousAt.comp continuous_subtypeVal.continuousAt
        exact (hφ_c.sub hT_c).div hQ_c (hQS_pos_off x₀ hx₀).ne'
      refine hquot_cont.congr (Filter.eventually_of_mem (hopen_compl.mem_nhds hx₀) fun y hy ↦ ?_)
      have hy_not : y ∉ S_fin := hy
      simp [R_fun, hy_not]
  obtain ⟨H, hH⟩ := exists_mvPolynomial_approx_on_compact hXcomp ⟨R_fun, hR_cont⟩ hδ
  refine ⟨T + Q_S * H, fun x ↦ ?_⟩
  by_cases hxS : x ∈ S_fin
  · let q : S_fin := ⟨x, hxS⟩
    have hTx : φ x.val - eval x.val T = 0 := by
      have h0 := hB_q q 0 (by simpa using hr_q_pos q)
      rw [hψ_0 q, abs_zero, zero_pow (Nat.succ_ne_zero _), mul_zero] at h0
      exact abs_nonpos_iff.mp h0
    have hQx : eval x.val Q_S = 0 := hQS_zero_on x hxS
    simp only [map_add, map_mul, hQx, zero_mul, add_zero]
    have heq0 : eval x.val T - φ x.val = 0 := by linarith
    rw [heq0, abs_zero]
    exact mul_nonneg (hQS_nonneg x.val) hδ.le
  · have hR_eq : φ x.val - eval x.val T = eval x.val Q_S * R_fun x := by
      simp only [R_fun, hxS, ↓reduceIte]
      exact (mul_div_cancel₀ _ (hQS_pos_off x hxS).ne').symm
    have hdiff : eval x.val (T + Q_S * H) - φ x.val =
        eval x.val Q_S * (eval x.val H - R_fun x) := by
      simp only [map_add, map_mul]
      linarith
    rw [hdiff, abs_mul, abs_of_nonneg (hQS_nonneg x.val)]
    exact mul_le_mul_of_nonneg_left (hH x).le (hQS_nonneg x.val)

/-- **Coordinate-stalk valuation-ring pole cancellation on nonsingular curves**: if `X ⊆ σ → ℝ`
(`[Finite σ]`) is nonsingular with `localKrullDim ℝ X x ≤ 1` everywhere, `f : X → ℝ` is
continuous, and `Φ Ψ : MvPolynomial σ ℝ` satisfy `Dense {x : X | eval x.1 Ψ ≠ 0}` and
`eval x.1 Ψ * f x = eval x.1 Φ` on `X`, then `f` is a global regular function on `X`. -/
theorem IsNonsingular.isRegularFunction_of_eqOn_div_dense_curve {σ : Type*} [Finite σ]
    {X : Set (σ → ℝ)} (hXns : IsNonsingular ℝ X) (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    {f : X → ℝ} (hf_cont : Continuous f) (Φ Ψ : MvPolynomial σ ℝ)
    (hdense : Dense {x : X | eval x.val Ψ ≠ 0})
    (hrel : ∀ x : X, eval x.val Ψ * f x = eval x.val Φ) :
    IsRegularFunction f := by
  intro x₀
  let mkX := Ideal.Quotient.mk (vanishingIdeal ℝ X)
  let R_x := coordStalk ℝ X x₀
  have : IsRegularLocalRing R_x := isNonsingularAt_iff_isRegularLocalRing_coordStalk.mp (hXns x₀)
  have : IsDomain R_x := (hXns x₀).isDomain_coordStalk
  have hfr_wb :
      (Module.finrank (IsLocalRing.ResidueField R_x) (IsLocalRing.CotangentSpace R_x) :
        WithBot ℕ∞) = (localKrullDim ℝ X x₀ : WithBot ℕ∞) :=
    ((IsRegularLocalRing.iff_finrank_cotangentSpace R_x).mp inferInstance).trans
      (ringKrullDim_coordStalk_eq_localKrullDim X x₀)
  have hfr_nat :
      Module.finrank (IsLocalRing.ResidueField R_x) (IsLocalRing.CotangentSpace R_x) =
        localKrullDim ℝ X x₀ := by
    exact_mod_cast hfr_wb
  have hfr_le :
      Module.finrank (IsLocalRing.ResidueField R_x) (IsLocalRing.CotangentSpace R_x) ≤ 1 :=
    hfr_nat.le.trans (hXdim x₀)
  have hval : ValuationRing R_x :=
    (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain R_x _ (by simp) _ (by simp)).mp hfr_le
  have hvanish : ∀ (T_p : MvPolynomial σ ℝ) (g : X → ℝ), Continuous g →
      (∀ w : X, eval w.val T_p * eval w.val Ψ * g w = 0) →
      ∀ y : X, eval y.val T_p ≠ 0 → g y = 0 := fun T_p g hg_cont hzero y hyT ↦ by
    by_contra hgy
    let U : Set X := {w : X | eval w.val T_p ≠ 0 ∧ g w ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_ne.preimage ((continuous_eval T_p).comp continuous_subtypeVal)).inter
        (isOpen_ne.preimage hg_cont)
    obtain ⟨w, hwU, hwΨ⟩ := mem_closure_iff.mp (hdense y) U hU_open ⟨hyT, hgy⟩
    exact mul_ne_zero (mul_ne_zero hwU.1 hwΨ) hwU.2 (hzero w)
  let a : R_x := algebraMap (CoordinateRing ℝ X) R_x (mkX Φ)
  let b : R_x := algebraMap (CoordinateRing ℝ X) R_x (mkX Ψ)
  have hex_dvd : ∃ d : R_x, b * d = a := by
    obtain ⟨c, hac | hbc⟩ := @PreValuationRing.cond R_x _ hval.toPreValuationRing a b
    · by_cases hc_unit : IsUnit c
      · obtain ⟨u, rfl⟩ := hc_unit
        refine ⟨↑u⁻¹, ?_⟩
        rw [← hac, mul_assoc, Units.mul_inv, mul_one]
      · obtain ⟨⟨r_num, ⟨s_den, hs_den⟩⟩, hc_mk⟩ :=
          IsLocalization.mk'_surjective (coordMaximalIdeal ℝ X x₀).primeCompl c
        dsimp only at hc_mk
        obtain ⟨C_num, rfl⟩ := Ideal.Quotient.mk_surjective r_num
        obtain ⟨C_den, rfl⟩ := Ideal.Quotient.mk_surjective s_den
        have hC_den_ne : eval x₀.val C_den ≠ 0 := by
          rwa [Ideal.mem_primeCompl_iff, mk_mem_coordMaximalIdeal_iff] at hs_den
        have hc_spec : c * algebraMap (CoordinateRing ℝ X) R_x (mkX C_den) =
            algebraMap (CoordinateRing ℝ X) R_x (mkX C_num) := by
          rw [mul_comm, ← hc_mk]
          exact IsLocalization.mk'_spec' R_x (mkX C_num) ⟨mkX C_den, hs_den⟩
        have hC_num_zero : eval x₀.val C_num = 0 := by
          by_contra hne
          have hnum_mem : mkX C_num ∈ (coordMaximalIdeal ℝ X x₀).primeCompl := by
            rwa [Ideal.mem_primeCompl_iff, mk_mem_coordMaximalIdeal_iff]
          have hu_num : IsUnit (algebraMap (CoordinateRing ℝ X) R_x (mkX C_num)) :=
            IsLocalization.map_units R_x ⟨mkX C_num, hnum_mem⟩
          rw [← hc_spec] at hu_num
          exact hc_unit (isUnit_of_mul_isUnit_left hu_num)
        have hab_eq : algebraMap (CoordinateRing ℝ X) R_x (mkX (Φ * C_num)) =
            algebraMap (CoordinateRing ℝ X) R_x (mkX (Ψ * C_den)) := by
          calc
            algebraMap (CoordinateRing ℝ X) R_x (mkX (Φ * C_num))
              = a * algebraMap (CoordinateRing ℝ X) R_x (mkX C_num) := by
                  simp only [a, map_mul]
            _ = a * (c * algebraMap (CoordinateRing ℝ X) R_x (mkX C_den)) := by rw [← hc_spec]
            _ = (a * c) * algebraMap (CoordinateRing ℝ X) R_x (mkX C_den) := by ring
            _ = b * algebraMap (CoordinateRing ℝ X) R_x (mkX C_den) := by rw [hac]
            _ = algebraMap (CoordinateRing ℝ X) R_x (mkX (Ψ * C_den)) := by
                  simp only [b, map_mul]
        obtain ⟨⟨t_el, ht_mem⟩, ht_eq⟩ :=
          (IsLocalization.eq_iff_exists (coordMaximalIdeal ℝ X x₀).primeCompl R_x).mp hab_eq
        obtain ⟨T_p, rfl⟩ := Ideal.Quotient.mk_surjective t_el
        have hT_ne : eval x₀.val T_p ≠ 0 := by
          rwa [Ideal.mem_primeCompl_iff, mk_mem_coordMaximalIdeal_iff] at ht_mem
        have hvan_all : ∀ w : X,
            eval w.val T_p * eval w.val Ψ * (f w * eval w.val C_num - eval w.val C_den) = 0 :=
                fun w ↦ by
          have hsub_mem : T_p * (Φ * C_num) - T_p * (Ψ * C_den) ∈ vanishingIdeal ℝ X := by
            rw [← Ideal.Quotient.eq_zero_iff_mem]
            have ht_mk : mkX (T_p * (Φ * C_num)) = mkX (T_p * (Ψ * C_den)) := by
              simpa only [mkX, map_mul] using ht_eq
            rw [map_sub]
            exact sub_eq_zero.mpr ht_mk
          have heval0 : eval w.val (T_p * (Φ * C_num) - T_p * (Ψ * C_den)) = 0 := by
            simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hsub_mem w.val w.property
          simp only [map_sub, map_mul, ← hrel w] at heval0
          linarith
        have herr_cont : Continuous (fun w : X ↦ f w * eval w.val C_num - eval w.val C_den) :=
          (hf_cont.mul ((continuous_eval C_num).comp continuous_subtypeVal)).sub
            ((continuous_eval C_den).comp continuous_subtypeVal)
        have herr_x₀ := hvanish T_p _ herr_cont hvan_all x₀ hT_ne
        rw [hC_num_zero, mul_zero, zero_sub, neg_eq_zero] at herr_x₀
        exact False.elim (hC_den_ne herr_x₀)
    · exact ⟨c, hbc⟩
  obtain ⟨d, hbd⟩ := hex_dvd
  obtain ⟨⟨r_num, ⟨s_den, hs_den⟩⟩, hd_mk⟩ :=
    IsLocalization.mk'_surjective (coordMaximalIdeal ℝ X x₀).primeCompl d
  dsimp only at hd_mk
  obtain ⟨P_loc, rfl⟩ := Ideal.Quotient.mk_surjective r_num
  obtain ⟨Q_loc, rfl⟩ := Ideal.Quotient.mk_surjective s_den
  have hQ_ne : eval x₀.val Q_loc ≠ 0 := by
    rwa [Ideal.mem_primeCompl_iff, mk_mem_coordMaximalIdeal_iff] at hs_den
  have hd_spec : d * algebraMap (CoordinateRing ℝ X) R_x (mkX Q_loc) =
      algebraMap (CoordinateRing ℝ X) R_x (mkX P_loc) := by
    rw [mul_comm, ← hd_mk]
    exact IsLocalization.mk'_spec' R_x (mkX P_loc) ⟨mkX Q_loc, hs_den⟩
  have hba_eq : algebraMap (CoordinateRing ℝ X) R_x (mkX (Ψ * P_loc)) =
      algebraMap (CoordinateRing ℝ X) R_x (mkX (Φ * Q_loc)) := by
    calc
      algebraMap (CoordinateRing ℝ X) R_x (mkX (Ψ * P_loc))
        = b * algebraMap (CoordinateRing ℝ X) R_x (mkX P_loc) := by simp only [b, map_mul]
      _ = b * (d * algebraMap (CoordinateRing ℝ X) R_x (mkX Q_loc)) := by rw [← hd_spec]
      _ = (b * d) * algebraMap (CoordinateRing ℝ X) R_x (mkX Q_loc) := by ring
      _ = a * algebraMap (CoordinateRing ℝ X) R_x (mkX Q_loc) := by rw [hbd]
      _ = algebraMap (CoordinateRing ℝ X) R_x (mkX (Φ * Q_loc)) := by simp only [a, map_mul]
  obtain ⟨⟨t_el, ht_mem⟩, ht_eq⟩ :=
    (IsLocalization.eq_iff_exists (coordMaximalIdeal ℝ X x₀).primeCompl R_x).mp hba_eq
  obtain ⟨T_p, rfl⟩ := Ideal.Quotient.mk_surjective t_el
  have hT_ne : eval x₀.val T_p ≠ 0 := by
    rwa [Ideal.mem_primeCompl_iff, mk_mem_coordMaximalIdeal_iff] at ht_mem
  have hvan_all : ∀ w : X,
      eval w.val T_p * eval w.val Ψ * (eval w.val P_loc - f w * eval w.val Q_loc) = 0 := fun w ↦ by
    have hsub_mem : T_p * (Ψ * P_loc) - T_p * (Φ * Q_loc) ∈ vanishingIdeal ℝ X := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have ht_mk : mkX (T_p * (Ψ * P_loc)) = mkX (T_p * (Φ * Q_loc)) := by
        simpa only [mkX, map_mul] using ht_eq
      rw [map_sub]
      exact sub_eq_zero.mpr ht_mk
    have heval0 : eval w.val (T_p * (Ψ * P_loc) - T_p * (Φ * Q_loc)) = 0 := by
      simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hsub_mem w.val w.property
    simp only [map_sub, map_mul, ← hrel w] at heval0
    linarith
  have herr_cont : Continuous (fun w : X ↦ eval w.val P_loc - f w * eval w.val Q_loc) :=
    ((continuous_eval P_loc).comp continuous_subtypeVal).sub
      (hf_cont.mul ((continuous_eval Q_loc).comp continuous_subtypeVal))
  let V_zar : Set (σ → ℝ) := {z ∈ X | eval z (T_p * Q_loc) ≠ 0}
  refine ⟨V_zar, P_loc, Q_loc,
    isZariskiOpenIn_iff_exists_eval_ne_zero.mpr ⟨T_p * Q_loc, rfl⟩,
    ⟨x₀.property, by
      rw [map_mul]
      exact mul_ne_zero hT_ne hQ_ne⟩, fun y hyV ↦ ?_⟩
  have hy_prod : eval y.val T_p * eval y.val Q_loc ≠ 0 := by simpa [map_mul] using hyV.2
  have hyT : eval y.val T_p ≠ 0 := left_ne_zero_of_mul hy_prod
  have hyQ : eval y.val Q_loc ≠ 0 := right_ne_zero_of_mul hy_prod
  have herr_y := hvanish T_p _ herr_cont hvan_all y hyT
  refine ⟨hyQ, ?_⟩
  rw [eq_div_iff hyQ]
  linarith

end MvPolynomial

module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.FiniteTypeDomain
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.NegLogOneSubNormSq
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Levi Pseudoconvexity and Exhaustions of Graph Sublevel Domains

Foundations (under standard Lean axioms) linking `Complex.IsPseudoconvex` and the boundary Levi form
`TauCeti.leviForm`:

1. **Holomorphic pullback of continuous plurisubharmonic functions** on finite-dimensional complex
   Euclidean spaces, proved via bump-function mollification (`ContDiffBump.normed`) and the `C²`
   Levi criterion (`Complex.isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg`).
2. **Necessity of the boundary Levi condition**: every pseudoconvex domain with a local `C²`
   defining function `r` has nonnegative Levi form on the complex tangent space at every regular
   boundary point, proved via quadratic holomorphic osculating discs.
3. **Sufficiency for graph sublevel domains**: every `C²` graph defining function
   `r (w + t • e₀) = r w + t` whose boundary Levi form is positive semidefinite cuts out a
   pseudoconvex sublevel domain `{w ∈ ball 0 ρ | r w < 0}` with an explicit strictly
   plurisubharmonic exhaustion `-log (1 - exp (K * r w)) + A * ‖w‖² - log (1 - ‖ρ⁻¹ • w‖²)`.

## Main declarations

* `Complex.isPlurisubharmonicOn_comp_contDiffOn`: holomorphic pullback of continuous PSH functions.
* `Complex.re_leviForm_nonneg_of_isPseudoconvex`: pseudoconvexity implies boundary Levi positivity.
* `Complex.isPseudoconvex_graph_sublevel`: boundary Levi positivity implies pseudoconvexity for
  `Re w₀`-graph sublevel domains.
* `Complex.zero_mem_frontier_graph_sublevel`: boundary membership of `0` for normalized graph
  sublevel domains.
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff Convolution Real Topology

namespace Complex

/-! ### Holomorphic Pullback of Continuous Plurisubharmonic Functions -/

section HolomorphicPullback

private lemma isPlurisubharmonicOn_mollified {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_cont : ContinuousOn u Ω) (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω)
    {K : Set (EuclideanSpace ℂ (Fin n))} (hK : IsCompact K)
    {δ : ℝ} (hK_sub : cthickening δ K ⊆ Ω)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < δ / 2) :
    let uExt : EuclideanSpace ℂ (Fin n) → ℝ := Set.indicator (cthickening δ K) u
    let φ : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) := ⟨ε / 2, ε, half_pos hε, half_lt_self hε⟩
    let uSm : EuclideanSpace ℂ (Fin n) → ℝ :=
      φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt
    ContDiff ℝ 2 uSm ∧
      IsPlurisubharmonicOn (fun z ↦ (uSm z : EReal)) (thickening (δ / 2) K) ∧
      ∀ z ∈ thickening (δ / 2) K,
        uSm z = ∫ y, φ.normed volume y * u (z - y) := by
  intro uExt φ uSm
  have hct_comp : IsCompact (cthickening δ K) := hK.cthickening
  have huExt_int : Integrable uExt volume :=
    ((hu_cont.mono hK_sub).integrableOn_compact hct_comp).integrable_indicator
      isClosed_cthickening.measurableSet
  have huSm_cd : ContDiff ℝ 2 uSm :=
    φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      φ.contDiff_normed huExt_int.locallyIntegrable
  have hφ_zero_of_not_ball : ∀ y, y ∉ ball (0 : EuclideanSpace ℂ (Fin n)) ε →
      φ.normed volume y = 0 := fun y hy ↦ by
    by_contra hne
    exact hy (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
  have huSm_eq : ∀ z ∈ thickening (δ / 2) K, uSm z = ∫ y, φ.normed volume y * u (z - y) := by
    intro z hz
    simp only [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ε
    · have hzy : z - y ∈ cthickening δ K := by
        rw [mem_thickening_iff] at hz
        obtain ⟨k, hk, hzk⟩ := hz
        refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨k, hk, ?_⟩)
        have h1 : dist (z - y) k ≤ dist (z - y) z + dist z k := dist_triangle _ _ _
        have h2 : dist (z - y) z = ‖y‖ := by simp
        have h3 : ‖y‖ < ε := by simpa [mem_ball_zero_iff] using hy
        linarith
      simp [uExt, Set.indicator_of_mem hzy]
    · simp [hφ_zero_of_not_ball y hy]
  refine ⟨huSm_cd, ?_, huSm_eq⟩
  refine (isPlurisubharmonicOn_coe_iff huSm_cd.continuous.continuousOn).2 fun z hz v hD ↦ ?_
  have hslice_mem : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε,
      ∀ ζ ∈ closedBall (0 : ℂ) 1, z - y + ζ • v ∈ cthickening δ K := by
    intro y hy ζ hζ
    have hzv : z + ζ • v ∈ thickening (δ / 2) K := hD ⟨ζ, hζ, rfl⟩
    rw [mem_thickening_iff] at hzv
    obtain ⟨k, hk, hdist⟩ := hzv
    refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨k, hk, ?_⟩)
    have h1 : dist (z - y + ζ • v) k ≤ dist (z - y + ζ • v) (z + ζ • v) + dist (z + ζ • v) k :=
      dist_triangle _ _ _
    have h2 : dist (z - y + ζ • v) (z + ζ • v) = ‖y‖ := by
      rw [dist_eq_norm]
      have : z - y + ζ • v - (z + ζ • v) = -y := by abel
      rw [this, norm_neg]
    have h3 : ‖y‖ ≤ ε := by simpa [mem_closedBall_zero_iff] using hy
    linarith
  let F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ := fun y θ ↦
    φ.normed volume y * uExt (z - y + circleMap 0 1 θ • v)
  have hF_cont_on : ContinuousOn (Function.uncurry F)
      ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π)) := by
    have hmap : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        z - p.1 + circleMap 0 1 p.2 • v)
        ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π)) := by
      fun_prop
    have hmaps : MapsTo (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        z - p.1 + circleMap 0 1 p.2 • v)
        ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π))
        (cthickening δ K) := by
      rintro ⟨y, θ⟩ ⟨hy, _⟩
      exact hslice_mem y hy (circleMap 0 1 θ) (by simp)
    have huF : ContinuousOn (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦
        φ.normed volume p.1 * u (z - p.1 + circleMap 0 1 p.2 • v))
        ((closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) ×ˢ Icc (0 : ℝ) (2 * π)) :=
      (φ.continuous_normed.comp continuous_fst).continuousOn.mul
        ((hu_cont.mono hK_sub).comp hmap hmaps)
    refine huF.congr fun p hp ↦ ?_
    simp [F, Function.uncurry, uExt, Set.indicator_of_mem (hmaps hp)]
  let S : Set (EuclideanSpace ℂ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℂ (Fin n)) ε ×ˢ Icc (0 : ℝ) (2 * π)
  have hS_comp : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * π))
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν) := by
    have hF_ind : Integrable (Set.indicator S (Function.uncurry F))
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν) :=
      (hF_cont_on.integrableOn_compact hS_comp).integrable_indicator hS_comp.measurableSet
    refine hF_ind.congr ?_
    have hprod_eq : (volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν =
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)).restrict
          (univ ×ˢ Ioc (0 : ℝ) (2 * π)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_eq]
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp ↦ ?_
    by_cases hpS : p ∈ S
    · exact Set.indicator_of_mem hpS _
    · rw [Set.indicator_of_notMem hpS]
      have hy : p.1 ∉ ball (0 : EuclideanSpace ℂ (Fin n)) ε := fun hyb ↦
        hpS ⟨ball_subset_closedBall hyb, Ioc_subset_Icc_self hp.2⟩
      simp [F, Function.uncurry, hφ_zero_of_not_ball p.1 hy]
  have hpoint : ∀ y, φ.normed volume y * uExt (z - y) ≤
      (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := by
    intro y
    by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ε
    · have hy_cl : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε := ball_subset_closedBall hy
      have hsubD : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω := by
        rintro _ ⟨ζ, hζ, rfl⟩
        exact hK_sub (hslice_mem y hy_cl ζ hζ)
      have hzmy : z - y ∈ Ω := by
        simpa using hsubD ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      have hpsh_y := hu_psh.le_circleAverage hu_cont hzmy hsubD
      have hzy_ct : z - y ∈ cthickening δ K := by
        simpa using hslice_mem y hy_cl 0 (mem_closedBall_self zero_le_one)
      have hcircle_eq : φ.normed volume y * Real.circleAverage (fun ζ ↦ u (z - y + ζ • v)) 0 1 =
          (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
        rw [← mul_assoc, mul_comm (φ.normed volume y), mul_assoc, ← integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
        have hmem := hslice_mem y hy_cl (circleMap 0 1 θ) (by simp)
        simp [F, uExt, Set.indicator_of_mem hmem]
      rw [← hcircle_eq, show uExt (z - y) = u (z - y) from Set.indicator_of_mem hzy_ct u]
      exact mul_le_mul_of_nonneg_left hpsh_y (φ.nonneg_normed y)
    · simp [F, hφ_zero_of_not_ball y hy]
  have hLHS_int : Integrable (fun y ↦ φ.normed volume y * uExt (z - y)) volume := by
    have hcont : ContinuousOn (fun y ↦ φ.normed volume y * uExt (z - y))
        (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) := by
      have hmaps : MapsTo (fun y ↦ z - y) (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε)
          (cthickening δ K) := fun y hy ↦ by
        simpa using hslice_mem y hy 0 (mem_closedBall_self zero_le_one)
      have h1 : ContinuousOn (fun y ↦ φ.normed volume y * u (z - y))
          (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) :=
        φ.continuous_normed.continuousOn.mul
          ((hu_cont.mono hK_sub).comp (continuous_const.sub continuous_id).continuousOn hmaps)
      exact h1.congr fun y hy ↦ by simp [uExt, Set.indicator_of_mem (hmaps hy)]
    refine ((hcont.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      isClosed_closedBall.measurableSet).congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]
      simp [hφ_zero_of_not_ball y (fun hb ↦ hy (ball_subset_closedBall hb))]
  have hRHS_int : Integrable (fun y ↦ (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ) volume :=
    (hF_int.integral_prod_left).const_mul (2 * π)⁻¹
  have hle := integral_mono hLHS_int hRHS_int hpoint
  have hswap : ∫ y, (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ =
      Real.circleAverage (fun ζ ↦ uSm (z + ζ • v)) 0 1 := by
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int, Real.circleAverage_def,
      smul_eq_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    simp only [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul, F]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    have : z + circleMap 0 1 θ • v - y = z - y + circleMap 0 1 θ • v := by abel
    rw [this]
  have huSm_z : uSm z = ∫ y, φ.normed volume y * uExt (z - y) := by
    simp [uSm, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  linarith

/-- **Holomorphic pullback of continuous plurisubharmonic functions.** If `u : ℂⁿ → ℝ` is continuous
and plurisubharmonic on an open set `Ω ⊆ ℂⁿ`, and `f : V → ℂⁿ` is complex `C²` on an open set
`U ⊆ V` mapping into `Ω`, then `u ∘ f` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_comp_contDiffOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {n : ℕ} {U : Set V} (hU : IsOpen U) {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {f : V → EuclideanSpace ℂ (Fin n)} (hf : ContDiffOn ℂ 2 f U) (hf_maps : MapsTo f U Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    IsPlurisubharmonicOn (fun w ↦ (u (f w) : EReal)) U := by
  have huf_cont : ContinuousOn (fun w ↦ u (f w)) U := hu_cont.comp hf.continuousOn hf_maps
  refine (isPlurisubharmonicOn_coe_iff huf_cont).2 fun w₀ hw₀ v hD ↦ ?_
  let g : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ f (w₀ + ζ • v)
  have hg_cont : ContinuousOn g (closedBall (0 : ℂ) 1) :=
    hf.continuousOn.comp (by fun_prop) fun ζ hζ ↦ hD ⟨ζ, hζ, rfl⟩
  let K : Set (EuclideanSpace ℂ (Fin n)) := g '' closedBall (0 : ℂ) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hg_cont
  have hK_sub : K ⊆ Ω := by
    rintro _ ⟨ζ, hζ, rfl⟩
    exact hf_maps (hD ⟨ζ, hζ, rfl⟩)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := hK_comp.exists_thickening_subset_open hΩ hK_sub
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hct_sub : cthickening δ K ⊆ Ω :=
    (cthickening_subset_thickening' hδ₀_pos (half_lt_self hδ₀_pos) K).trans hδ₀_sub
  have hu_uc : UniformContinuousOn u (cthickening δ K) :=
    hK_comp.cthickening.uniformContinuousOn_of_continuous (hu_cont.mono hct_sub)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  obtain ⟨ε₀, hε₀_pos, hε₀_uc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (η / 2) (half_pos hη)
  let ε : ℝ := min (ε₀ / 2) (δ / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hε₀_pos) (by positivity)
  have hε_lt_δ : ε < δ / 2 := (min_le_right _ _).trans_lt (by linarith)
  have hε_lt_ε₀ : ε < ε₀ := (min_le_left _ _).trans_lt (half_lt_self hε₀_pos)
  obtain ⟨huSm_cd, huSm_psh, huSm_eq⟩ :=
    isPlurisubharmonicOn_mollified hu_cont hu_psh hK_comp hct_sub hε_pos hε_lt_δ
  let uExt : EuclideanSpace ℂ (Fin n) → ℝ := Set.indicator (cthickening δ K) u
  let φ : ContDiffBump (0 : EuclideanSpace ℂ (Fin n)) :=
    ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let uSm : EuclideanSpace ℂ (Fin n) → ℝ :=
    φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] uExt
  have huSm_approx : ∀ x ∈ K, |uSm x - u x| ≤ η / 2 := by
    intro x hx
    have hx_th : x ∈ thickening (δ / 2) K := self_subset_thickening (half_pos hδ_pos) K hx
    have hx_ct : x ∈ cthickening δ K := self_subset_cthickening (E := K) hx
    dsimp only [uSm, φ, uExt]
    rw [huSm_eq x hx_th]
    have h1 : (∫ y, φ.normed volume y * u (x - y)) - u x =
        ∫ y, φ.normed volume y * (u (x - y) - u x) := by
      have hconst : u x = ∫ y, φ.normed volume y * u x := by
        rw [integral_mul_const, φ.integral_normed, one_mul]
      conv_lhs => rw [hconst]
      rw [← integral_sub]
      · refine integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
      · have hcont : ContinuousOn (fun y ↦ φ.normed volume y * u (x - y))
            (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε) := by
          have hmaps : MapsTo (fun y ↦ x - y) (closedBall (0 : EuclideanSpace ℂ (Fin n)) ε)
              (cthickening δ K) := fun y hy ↦ by
            refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨x, hx, ?_⟩)
            have hny : ‖y‖ ≤ ε := by simpa [mem_closedBall_zero_iff] using hy
            simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            linarith
          exact φ.continuous_normed.continuousOn.mul
            ((hu_cont.mono hct_sub).comp (continuous_const.sub continuous_id).continuousOn hmaps)
        refine ((hcont.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
          isClosed_closedBall.measurableSet).congr (Eventually.of_forall fun y ↦ ?_)
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) ε
        · exact Set.indicator_of_mem hy _
        · rw [Set.indicator_of_notMem hy]
          have hφ0 : φ.normed volume y = 0 := by
            by_contra hne
            exact hy (ball_subset_closedBall (φ.support_normed_eq (μ := volume) ▸
              Function.mem_support.mpr hne))
          simp [hφ0]
      · exact φ.integrable_normed.mul_const (u x)
    rw [h1]
    calc |∫ y, φ.normed volume y * (u (x - y) - u x)|
        = ‖∫ y, φ.normed volume y * (u (x - y) - u x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ y, ‖φ.normed volume y * (u (x - y) - u x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, φ.normed volume y * (η / 2) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (φ.integrable_normed.mul_const _) (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) ε
          · have hny : ‖y‖ < ε := by simpa [mem_ball_zero_iff] using hy
            have hxy_ct : x - y ∈ cthickening δ K := by
              refine thickening_subset_cthickening δ K (mem_thickening_iff.mpr ⟨x, hx, ?_⟩)
              simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            have hdist : dist (x - y) x < ε₀ := by
              simp only [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            have hdu : |u (x - y) - u x| ≤ η / 2 := (hε₀_uc (x - y) hxy_ct x hx_ct hdist).le
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed y)]
            exact mul_le_mul_of_nonneg_left hdu (φ.nonneg_normed y)
          · have hφ0 : φ.normed volume y = 0 := by
              by_contra hne
              exact hy (φ.support_normed_eq (μ := volume) ▸ Function.mem_support.mpr hne)
            simp [hφ0]
      _ = η / 2 := by rw [integral_mul_const, φ.integral_normed, one_mul]
  let W : Set (EuclideanSpace ℂ (Fin n)) := thickening (δ / 2) K
  let D : Set ℂ := {ζ : ℂ | w₀ + ζ • v ∈ U ∧ g ζ ∈ W}
  have hD_open : IsOpen D := by
    have h1 : IsOpen {ζ : ℂ | w₀ + ζ • v ∈ U} := hU.preimage (by fun_prop)
    have hg_cont1 : ContinuousOn g {ζ : ℂ | w₀ + ζ • v ∈ U} :=
      hf.continuousOn.comp (by fun_prop) fun _ h ↦ h
    exact hg_cont1.isOpen_inter_preimage h1 isOpen_thickening
  have hD_cl : closedBall (0 : ℂ) 1 ⊆ D := fun ζ hζ ↦
    ⟨hD ⟨ζ, hζ, rfl⟩, self_subset_thickening (half_pos hδ_pos) K ⟨ζ, hζ, rfl⟩⟩
  have hg_cd : ContDiffOn ℂ 2 g D :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun _ h ↦ h.1
  have huSm_levi : ∀ z ∈ W, ∀ ξ : EuclideanSpace ℂ (Fin n),
      0 ≤ (TauCeti.leviForm uSm z ξ ξ).re :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_thickening
      huSm_cd.contDiffOn).mp huSm_psh
  have hcomp_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (uSm (g ζ) : EReal)) D := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hD_open
      (huSm_cd.contDiffOn.comp (hg_cd.restrict_scalars ℝ) fun _ h ↦ h.2)).mpr fun ζ hζ a ↦ ?_
    change 0 ≤ (TauCeti.leviForm (uSm ∘ g) ζ a a).re
    rw [TauCeti.leviForm_comp_apply huSm_cd.contDiffAt (hg_cd.contDiffAt (hD_open.mem_nhds hζ))]
    exact huSm_levi (g ζ) hζ.2 _
  have havg_sm : uSm (g 0) ≤ Real.circleAverage (fun ζ ↦ uSm (g ζ)) 0 1 := by
    have h0D : (0 : ℂ) ∈ D := hD_cl (mem_closedBall_self zero_le_one)
    have hD_img : (fun ζ : ℂ ↦ (0 : ℂ) + ζ • (1 : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ D := by
      rintro _ ⟨ζ, hζ, rfl⟩; simpa using hD_cl hζ
    simpa using hcomp_psh.le_circleAverage
      (huSm_cd.continuous.continuousOn.comp hg_cd.continuousOn fun _ h ↦ h.2) h0D hD_img
  have hci_sm : CircleIntegrable (fun ζ ↦ uSm (g ζ)) 0 1 :=
    (huSm_cd.continuous.continuousOn.comp hg_cont (mapsTo_univ _ _)).mono
      (sphere_subset_closedBall.trans (by simp)) |>.circleIntegrable'
  have hci_u : CircleIntegrable (fun ζ ↦ u (g ζ)) 0 1 :=
    ((hu_cont.comp hg_cont fun ζ hζ ↦ hK_sub ⟨ζ, hζ, rfl⟩).mono
      (sphere_subset_closedBall.trans (by simp))).circleIntegrable'
  have havg_le : Real.circleAverage (fun ζ ↦ uSm (g ζ)) 0 1 ≤
      Real.circleAverage (fun ζ ↦ u (g ζ)) 0 1 + η / 2 := by
    have hmono := Real.circleAverage_mono hci_sm (hci_u.add (circleIntegrable_const (η / 2) 0 1))
      fun ζ hζ ↦ by
        have hζ_cl : ζ ∈ closedBall (0 : ℂ) 1 := by
          rw [mem_sphere_zero_iff_norm, abs_one] at hζ
          simp [hζ]
        have h := huSm_approx (g ζ) ⟨ζ, hζ_cl, rfl⟩
        simp only [Pi.add_apply]
        linarith [(abs_le.mp h).2]
    rwa [Real.circleAverage_add hci_u (circleIntegrable_const (η / 2) 0 1),
      Real.circleAverage_const] at hmono
  have h0_approx := huSm_approx (g 0) ⟨0, mem_closedBall_self zero_le_one, rfl⟩
  have hg0 : g 0 = f w₀ := by simp [g]
  rw [hg0] at h0_approx havg_sm
  linarith [(abs_le.mp h0_approx).1]

end HolomorphicPullback

/-! ### Necessity of Boundary Levi Positivity -/

section BoundaryLeviNecessity

private lemma taylor_second_order_plane_aux {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    (fun ζ : ℂ ↦ g ζ - g 0 - fderiv ℝ g 0 ζ - (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) 0 ζ ζ) =o[𝓝 0]
      fun ζ : ℂ ↦ ‖ζ‖ ^ 2 := by
  let P : ℂ → ℝ := fun ζ ↦ g ζ - g 0 - fderiv ℝ g 0 ζ - (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ g) 0 ζ ζ
  have hhd2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) 0) 0 :=
    hg.hasFDerivAt_fderiv le_rfl
  obtain ⟨r, hr, hgd⟩ := Metric.eventually_nhds_iff.1
    ((hg.eventually (by simp)).mono fun ζ hζ ↦ hζ.differentiableAt two_ne_zero)
  let B := ball (0 : ℂ) r
  have hP_deriv : ∀ ζ ∈ B, HasFDerivWithinAt P
      (fderiv ℝ g ζ - fderiv ℝ g 0 - (2 : ℝ)⁻¹ •
        ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ)) B ζ := fun ζ hζ ↦ by
    have hdζ : HasFDerivAt g (fderiv ℝ g ζ) ζ := (hgd hζ).hasFDerivAt
    have hquad : HasFDerivAt (fun w : ℂ ↦ fderiv ℝ (fderiv ℝ g) 0 w w)
        ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ) ζ := by
      simpa using ((fderiv ℝ (fderiv ℝ g) 0).hasFDerivAt.comp ζ (hasFDerivAt_id ζ)).clm_apply
        (hasFDerivAt_id ζ)
    exact ((((hdζ.sub_const (g 0)).sub (fderiv ℝ g 0).hasFDerivAt).sub
      (hquad.const_smul (2 : ℝ)⁻¹))).hasFDerivWithinAt
  have hsymm : ∀ ζ : ℂ,
      (2 : ℝ)⁻¹ • ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ) =
        fderiv ℝ (fderiv ℝ g) 0 ζ := fun ζ ↦ by
    ext w
    have hs := hg.isSymmSndFDerivAt (by simp) ζ w
    simp only [smul_apply, add_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    linarith
  have hP'_o : (fun ζ : ℂ ↦ fderiv ℝ g ζ - fderiv ℝ g 0 - (2 : ℝ)⁻¹ •
      ((fderiv ℝ (fderiv ℝ g) 0) ζ + (fderiv ℝ (fderiv ℝ g) 0).flip ζ)) =o[𝓝[B] 0]
      fun ζ : ℂ ↦ ‖ζ - 0‖ ^ 1 := by
    simp_rw [hsymm, pow_one]
    exact (hhd2.isLittleO.norm_right.mono nhdsWithin_le_nhds).congr'
      (Eventually.of_forall fun ζ ↦ by simp) (Eventually.of_forall fun _ ↦ rfl)
  have hPo := (convex_ball (0 : ℂ) r).isLittleO_pow_succ (mem_ball_self hr) hP_deriv hP'_o
  rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds 0 hr)] at hPo
  simpa [P] using hPo

private lemma fderiv_fderiv_comp_quad_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : E → ℝ} {w v a : E} (hr : ContDiffAt ℝ 2 r w) :
    let γ : ℂ → E := fun ζ ↦ w + ζ • v + (ζ ^ 2) • a
    fderiv ℝ (r ∘ γ) 0 = (fderiv ℝ r w).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight v) ∧
      ∀ ζ : ℂ, fderiv ℝ (fderiv ℝ (r ∘ γ)) 0 ζ ζ =
        fderiv ℝ (fderiv ℝ r) w (ζ • v) (ζ • v) + fderiv ℝ r w ((2 * ζ ^ 2) • a) := by
  intro γ
  have hγ_deriv : ∀ ζ : ℂ, HasFDerivAt γ
      ((ContinuousLinearMap.id ℝ ℂ).smulRight (v + (2 * ζ) • a)) ζ := fun ζ ↦ by
    have h1 : HasFDerivAt (fun z : ℂ ↦ w + z • v) ((ContinuousLinearMap.id ℝ ℂ).smulRight v) ζ := by
      have hid : HasFDerivAt (fun z : ℂ ↦ z) (ContinuousLinearMap.id ℝ ℂ) ζ :=
        hasFDerivAt_id ζ
      exact (hid.smul_const v).const_add w
    have h2 : HasFDerivAt (fun z : ℂ ↦ (z ^ 2) • a)
        ((ContinuousLinearMap.id ℝ ℂ).smulRight ((2 * ζ) • a)) ζ := by
      have hsq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (2 * ζ) ζ := by
        simpa using hasDerivAt_pow 2 ζ
      have hsq' : HasFDerivAt (fun z : ℂ ↦ z ^ 2)
          ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2 * ζ)).restrictScalars ℝ) ζ :=
        hsq.hasFDerivAt.restrictScalars ℝ
      have := hsq'.smul_const a
      convert this using 1
      ext h
      simp [mul_smul, mul_comm]
    convert h1.add h2 using 1
    ext h
    simp [smul_add]
  have hγ0 : γ 0 = w := by simp [γ]
  have hr_ev : ∀ᶠ z in 𝓝 (γ 0), DifferentiableAt ℝ r z := by
    rw [hγ0]
    exact (hr.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt two_ne_zero
  have hγ_cont : ContinuousAt γ 0 := by fun_prop
  have hfd_ev : ∀ᶠ ζ in 𝓝 (0 : ℂ),
      fderiv ℝ (r ∘ γ) ζ =
        (fderiv ℝ r (γ ζ)).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight (v + (2 * ζ) • a)) := by
    filter_upwards [hγ_cont.eventually hr_ev] with ζ hζ
    exact ((hζ.hasFDerivAt).comp ζ (hγ_deriv ζ)).fderiv
  have hfd0 : fderiv ℝ (r ∘ γ) 0 =
      (fderiv ℝ r w).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight v) := by
    simpa [hγ0] using hfd_ev.self_of_nhds
  refine ⟨hfd0, fun ζ ↦ ?_⟩
  have h1 : HasFDerivAt (fun z : ℂ ↦ fderiv ℝ r (γ z))
      ((fderiv ℝ (fderiv ℝ r) w).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight v)) 0 := by
    have hB : HasFDerivAt (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) w) (γ 0) := by
      rw [hγ0]; exact hr.hasFDerivAt_fderiv le_rfl
    have hγ0' : HasFDerivAt γ ((ContinuousLinearMap.id ℝ ℂ).smulRight v) 0 := by
      simpa using hγ_deriv 0
    exact hB.comp 0 hγ0'
  have h2 : HasFDerivAt (fun z : ℂ ↦ ζ • (v + (2 * z) • a))
      ((ContinuousLinearMap.id ℝ ℂ).smulRight ((2 * ζ) • a)) 0 := by
    have hlin : HasFDerivAt (fun z : ℂ ↦ ζ • v + (2 * ζ) • (z • a))
        ((ContinuousLinearMap.id ℝ ℂ).smulRight ((2 * ζ) • a)) 0 := by
      have hid : HasFDerivAt (fun z : ℂ ↦ z) (ContinuousLinearMap.id ℝ ℂ) (0 : ℂ) :=
        hasFDerivAt_id (0 : ℂ)
      have ha : HasFDerivAt (fun z : ℂ ↦ z • a) ((ContinuousLinearMap.id ℝ ℂ).smulRight a) 0 := by
        simpa using hid.smul_const a
      have := (ha.const_smul (2 * ζ)).const_add (ζ • v)
      convert this using 1
      ext h
      simp [smul_smul, mul_comm, mul_left_comm]
    refine hlin.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    simp only [smul_add, smul_smul]
    congr 1; congr 1; ring
  have heval : HasFDerivAt (fun z : ℂ ↦ fderiv ℝ (r ∘ γ) z ζ)
      (((fderiv ℝ (fderiv ℝ r) w).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight v)).flip (ζ • v) +
        (fderiv ℝ r w).comp ((ContinuousLinearMap.id ℝ ℂ).smulRight ((2 * ζ) • a))) 0 := by
    have hclm := h1.clm_apply h2
    have hfeq : (fun z : ℂ ↦ fderiv ℝ (r ∘ γ) z ζ) =ᶠ[𝓝 (0 : ℂ)]
        (fun z : ℂ ↦ fderiv ℝ r (γ z) (ζ • (v + (2 * z) • a))) :=
      hfd_ev.mono fun z hz ↦ by simp [hz]
    refine (hclm.congr_of_eventuallyEq hfeq).congr_fderiv ?_
    ext k
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hγ0, mul_zero, zero_smul,
      add_zero]
    exact add_comm _ _
  have hfd2_eq : fderiv ℝ (fderiv ℝ (r ∘ γ)) 0 ζ ζ =
      fderiv ℝ (fun z : ℂ ↦ fderiv ℝ (r ∘ γ) z ζ) 0 ζ := by
    have hγ_cd : ContDiff ℂ 2 γ :=
      (contDiff_const.add (contDiff_id.smul contDiff_const)).add
        ((contDiff_id.pow 2).smul contDiff_const)
    have hcd : ContDiffAt ℝ 2 (r ∘ γ) 0 :=
      (hγ0.symm ▸ hr).comp 0 (hγ_cd.restrict_scalars ℝ).contDiffAt
    have hhd : HasFDerivAt (fderiv ℝ (r ∘ γ)) (fderiv ℝ (fderiv ℝ (r ∘ γ)) 0) 0 :=
      hcd.hasFDerivAt_fderiv le_rfl
    have hclm : HasFDerivAt (fun z : ℂ ↦ fderiv ℝ (r ∘ γ) z ζ)
        ((ContinuousLinearMap.apply ℝ ℝ ζ).comp (fderiv ℝ (fderiv ℝ (r ∘ γ)) 0)) 0 :=
      (ContinuousLinearMap.apply ℝ ℝ ζ).hasFDerivAt.comp 0 hhd
    simpa using congrArg (fun L ↦ L ζ) hclm.fderiv.symm
  rw [hfd2_eq, heval.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  congr 1; congr 1; congr 1; ring

/-- **Boundary Levi pseudoconvexity from `Complex.IsPseudoconvex`.** If `Ω ⊆ ℂⁿ` is pseudoconvex
and `r` is a local `C²` defining function of `Ω` on `U`, then at every boundary point
`w ∈ frontier Ω ∩ U` with `fderiv ℝ r w ≠ 0`, the Levi form `TauCeti.leviForm r w` is positive
semidefinite on the complex tangent space `ker (StrongDual.extendRCLike (fderiv ℝ r w))`. -/
theorem re_leviForm_nonneg_of_isPseudoconvex {n : ℕ}
    {Ω U : Set (EuclideanSpace ℂ (Fin n))} {p w : EuclideanSpace ℂ (Fin n)}
    {r : EuclideanSpace ℂ (Fin n) → ℝ}
    (hpsc : IsPseudoconvex Ω) (hdef : IsDefiningFunctionAt Ω p U r)
    (hwF : w ∈ frontier Ω) (hwU : w ∈ U) (hw_fd : fderiv ℝ r w ≠ 0)
    {v : EuclideanSpace ℂ (Fin n)}
    (hv : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w) v = 0) :
    0 ≤ (TauCeti.leviForm r w v v).re := by
  by_contra hneg
  push Not at hneg
  set κ : ℝ := (TauCeti.leviForm r w v v).re
  set L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ := fderiv ℝ r w
  set B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ r) w
  have hr_w : ContDiffAt ℝ 2 r w := hdef.contDiffOn.contDiffAt (hdef.isOpen.mem_nhds hwU)
  have hrw0 : r w = 0 := (hdef.mem_frontier_iff hwU).mp hwF
  have hLv : L v = 0 := by
    have h := congrArg Complex.re hv
    simpa [StrongDual.extendRCLike_apply] using h
  have hLIv : L (I • v) = 0 := by
    have h := congrArg Complex.im hv
    simpa [StrongDual.extendRCLike_apply] using h
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : EuclideanSpace ℂ (Fin n), L ν₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hw_fd (ContinuousLinearMap.ext hall)
  let α : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) L ν₀
  have hα_ne : α ≠ 0 := fun h ↦
    hν₀ (by simpa [α, StrongDual.extendRCLike_apply] using congrArg Complex.re h)
  let ν : EuclideanSpace ℂ (Fin n) := α⁻¹ • ν₀
  have hLν_ext : StrongDual.extendRCLike (𝕜 := ℂ) L ν = 1 := by
    simp [ν, α, inv_mul_cancel₀ hα_ne]
  have hL_smul_ν : ∀ μ : ℂ, L (μ • ν) = μ.re := fun μ ↦ by
    have h1 : StrongDual.extendRCLike (𝕜 := ℂ) L (μ • ν) = μ := by
      rw [map_smul, hLν_ext, smul_eq_mul, mul_one]
    have h2 := congrArg Complex.re h1
    rw [StrongDual.extendRCLike_apply] at h2
    simpa using h2
  have hLν1 : L ν = 1 := by simpa using hL_smul_ν 1
  let c : ℂ := ⟨(B v v - B (I • v) (I • v)) / 4, -B v (I • v) / 2⟩
  let a : EuclideanSpace ℂ (Fin n) := (-c) • ν
  let γ : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ w + ζ • v + (ζ ^ 2) • a
  have hγ_cd : ContDiff ℂ 2 γ :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).add
      ((contDiff_id.pow 2).smul contDiff_const)
  have hγ0 : γ 0 = w := by simp [γ]
  have hg_cd : ContDiffAt ℝ 2 (r ∘ γ) 0 :=
    (hγ0.symm ▸ hr_w).comp 0 (hγ_cd.restrict_scalars ℝ).contDiffAt
  obtain ⟨hfd1, hfd2⟩ := fderiv_fderiv_comp_quad_curve (a := a) (v := v) hr_w
  have hfd1_zero : ∀ ζ : ℂ, fderiv ℝ (r ∘ γ) 0 ζ = 0 := fun ζ ↦ by
    rw [hfd1]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply]
    have hdecomp : ζ • v = ζ.re • v + ζ.im • (I • v) := by
      conv_lhs => rw [← Complex.re_add_im ζ]
      rw [add_smul, mul_smul]
      change (algebraMap ℝ ℂ ζ.re) • v + (algebraMap ℝ ℂ ζ.im) • (I • v) = _
      rw [algebraMap_smul, algebraMap_smul]
    rw [hdecomp, map_add, map_smul, map_smul, hLv, hLIv, smul_zero, smul_zero, add_zero]
  have hfd2_eq : ∀ ζ : ℂ, fderiv ℝ (fderiv ℝ (r ∘ γ)) 0 ζ ζ = 2 * κ * ‖ζ‖ ^ 2 := fun ζ ↦ by
    rw [hfd2 ζ]
    have hdecomp : ζ • v = ζ.re • v + ζ.im • (I • v) := by
      conv_lhs => rw [← Complex.re_add_im ζ]
      rw [add_smul, mul_smul]
      change (algebraMap ℝ ℂ ζ.re) • v + (algebraMap ℝ ℂ ζ.im) • (I • v) = _
      rw [algebraMap_smul, algebraMap_smul]
    have hBsymm : B (I • v) v = B v (I • v) := hr_w.isSymmSndFDerivAt (by simp) (I • v) v
    have hBval : B (ζ • v) (ζ • v) =
        ζ.re ^ 2 * B v v + 2 * ζ.re * ζ.im * B v (I • v) + ζ.im ^ 2 * B (I • v) (I • v) := by
      rw [hdecomp]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hBsymm]
      ring
    have hLa : L ((2 * ζ ^ 2) • a) = (-2 * c * ζ ^ 2).re := by
      have : (2 * ζ ^ 2) • a = (-2 * c * ζ ^ 2) • ν := by
        simp only [a, smul_smul]; congr 1; ring
      rw [this, hL_smul_ν]
    have hnorm : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hκ : κ = (B v v + B (I • v) (I • v)) / 4 := by
      simp [κ, B, TauCeti.re_leviForm_apply]
    rw [hBval, hLa, hnorm, hκ]
    simp only [c, sq, mul_re, mul_im, neg_re, neg_im, re_ofNat, im_ofNat]
    ring
  have htaylor := taylor_second_order_plane_aux hg_cd
  have htaylor' : (fun ζ : ℂ ↦ r (γ ζ) - κ * ‖ζ‖ ^ 2) =o[𝓝 (0 : ℂ)] fun ζ : ℂ ↦ ‖ζ‖ ^ 2 := by
    refine htaylor.congr' (Eventually.of_forall fun ζ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [Function.comp_apply, hγ0, hrw0, hfd1_zero, hfd2_eq]
    ring
  have hpos_half : 0 < -κ / 2 := by linarith
  have hsmall := htaylor'.bound hpos_half
  have hcont_fd : ContinuousAt (fderiv ℝ r) w :=
    (hdef.contDiffOn.fderiv_of_isOpen hdef.isOpen (m := 1) (by norm_num)).continuousOn.continuousAt
      (hdef.isOpen.mem_nhds hwU)
  have hfd_pos : ∀ᶠ x in 𝓝 w, (1 / 2 : ℝ) < fderiv ℝ r x ν := by
    have hval : ContinuousAt (fun x ↦ fderiv ℝ r x ν) w :=
      ((ContinuousLinearMap.apply ℝ ℝ ν).continuous.continuousAt).comp hcont_fd
    exact hval.eventually (Ioi_mem_nhds (by linarith [hLν1]))
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.eventually_nhds_iff.mp
    (hfd_pos.and (hdef.isOpen.mem_nhds hwU))
  have hγ_ball_ev : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ ∈ ball w (η / 2) :=
    hγ_cd.continuous.continuousAt.eventually (hγ0.symm ▸ ball_mem_nhds w (half_pos hη_pos))
  obtain ⟨δ, hδ_pos, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hsmall.and hγ_ball_ev)
  let δ₁ : ℝ := δ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ_pos
  have hγ_ball : ∀ ζ ∈ closedBall (0 : ℂ) δ₁, dist (γ ζ) w < η / 2 := fun ζ hζ ↦ by
    have hζ' : dist ζ 0 < δ := by
      have : ‖ζ‖ ≤ δ₁ := by simpa [mem_closedBall_zero_iff] using hζ
      simpa [dist_zero_right] using this.trans_lt (half_lt_self hδ_pos)
    exact (hδ_prop hζ').2
  have hγ_le : ∀ ζ ∈ closedBall (0 : ℂ) δ₁, r (γ ζ) ≤ (κ / 2) * ‖ζ‖ ^ 2 := fun ζ hζ ↦ by
    have hζ' : dist ζ 0 < δ := by
      have : ‖ζ‖ ≤ δ₁ := by simpa [mem_closedBall_zero_iff] using hζ
      simpa [dist_zero_right] using this.trans_lt (half_lt_self hδ_pos)
    have hb := (hδ_prop hζ').1
    rw [Real.norm_eq_abs, norm_pow, norm_norm] at hb
    linarith [(abs_le.mp hb).2]
  let t₁ : ℝ := η / (4 * (‖ν‖ + 1))
  have ht₁_pos : 0 < t₁ := by positivity
  have hshift_in : ∀ ζ ∈ closedBall (0 : ℂ) δ₁, ∀ t ∈ Icc (0 : ℝ) t₁,
      γ ζ - t • ν ∈ ball w η := fun ζ hζ t ht ↦ by
    have h1 : dist (γ ζ - t • ν) w ≤ dist (γ ζ - t • ν) (γ ζ) + dist (γ ζ) w :=
      dist_triangle _ _ _
    have h2 : dist (γ ζ - t • ν) (γ ζ) = t * ‖ν‖ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    have h3 : t * ‖ν‖ ≤ η / 4 := by
      calc t * ‖ν‖ ≤ t₁ * (‖ν‖ + 1) := by
            have := ht.2
            nlinarith [norm_nonneg ν]
        _ = η / 4 := by dsimp only [t₁]; field_simp
    have h4 := hγ_ball ζ hζ
    rw [mem_ball]
    linarith
  have hshift_le : ∀ ζ ∈ closedBall (0 : ℂ) δ₁, ∀ t ∈ Icc (0 : ℝ) t₁,
      r (γ ζ - t • ν) ≤ r (γ ζ) - t / 2 := fun ζ hζ t ht ↦ by
    by_cases ht0 : t = 0
    · simp [ht0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      let φ : ℝ → ℝ := fun s ↦ r (γ ζ - s • ν)
      have hφ_deriv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt φ (-fderiv ℝ r (γ ζ - s • ν) ν) s :=
        fun s hs ↦ by
          have hs_in : γ ζ - s • ν ∈ ball w η := hshift_in ζ hζ s ⟨hs.1, hs.2.trans ht.2⟩
          have hr_diff : DifferentiableAt ℝ r (γ ζ - s • ν) :=
            (hdef.contDiffOn.contDiffAt (hdef.isOpen.mem_nhds (hη_sub hs_in).2)).differentiableAt
              two_ne_zero
          have hpath : HasDerivAt (fun u : ℝ ↦ γ ζ - u • ν) (-ν) s := by
            have h1 : HasDerivAt (fun u : ℝ ↦ u • ν) ((1 : ℝ) • ν) s :=
              (hasDerivAt_id s).smul_const ν
            rw [one_smul] at h1
            exact h1.const_sub (γ ζ)
          have hc := hr_diff.hasFDerivAt.comp_hasDerivAt s hpath
          rw [map_neg] at hc
          exact hc
      obtain ⟨c₀, hc₀, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ -fderiv ℝ r (γ ζ - s • ν) ν)
        ht_pos (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ hφ_deriv s (Ioo_subset_Icc_self hs))
      have hc₀_in : γ ζ - c₀ • ν ∈ ball w η :=
        hshift_in ζ hζ c₀ ⟨hc₀.1.le, hc₀.2.le.trans ht.2⟩
      have hfd_gt : (1 / 2 : ℝ) < fderiv ℝ r (γ ζ - c₀ • ν) ν := (hη_sub hc₀_in).1
      rw [sub_zero] at hmv
      have hsub : φ t - φ 0 = (-fderiv ℝ r (γ ζ - c₀ • ν) ν) * t :=
        (div_eq_iff ht_pos.ne').mp hmv.symm
      dsimp only [φ] at hsub
      simp only [zero_smul, sub_zero] at hsub
      nlinarith
  obtain ⟨hΩ_open, ψ, hψ_cont, hψ_psh, hψ_exh⟩ := isPseudoconvex_iff.mp hpsc
  let S : Set (EuclideanSpace ℂ (Fin n)) :=
    (fun p : ℂ × ℝ ↦ γ p.1 - p.2 • ν) '' (sphere (0 : ℂ) δ₁ ×ˢ Icc (0 : ℝ) t₁)
  have hS_comp : IsCompact S :=
    ((isCompact_sphere (0 : ℂ) δ₁).prod isCompact_Icc).image (by fun_prop)
  have hS_sub : S ⊆ Ω := by
    rintro _ ⟨⟨ζ, t⟩, ⟨hζ, ht⟩, rfl⟩
    have hζ_cl : ζ ∈ closedBall (0 : ℂ) δ₁ := sphere_subset_closedBall hζ
    have hmemU : γ ζ - t • ν ∈ U := (hη_sub (hshift_in ζ hζ_cl t ht)).2
    have hr_neg : r (γ ζ - t • ν) < 0 := by
      have h1 := hshift_le ζ hζ_cl t ht
      have h2 := hγ_le ζ hζ_cl
      have h3 : ‖ζ‖ = δ₁ := by simpa [mem_sphere_zero_iff_norm] using hζ
      rw [h3] at h2
      have h4 : (κ / 2) * δ₁ ^ 2 < 0 := mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hδ₁_pos)
      linarith [ht.1]
    exact (hdef.mem_inter_iff hmemU).mpr hr_neg
  have hS_ne : S.Nonempty := ⟨γ (δ₁ : ℂ) - (0 : ℝ) • ν,
    ⟨(δ₁ : ℂ), 0⟩, ⟨by simp [abs_of_pos hδ₁_pos], ⟨le_rfl, ht₁_pos.le⟩⟩, rfl⟩
  obtain ⟨zmax, _, hzmax⟩ := hS_comp.exists_isMaxOn hS_ne (hψ_cont.mono hS_sub)
  set C : ℝ := ψ zmax
  have hw_in_K : ∀ t ∈ Ioc (0 : ℝ) t₁, w - t • ν ∈ {z ∈ Ω | ψ z ≤ C} := by
    intro t ht
    let γt : ℂ → EuclideanSpace ℂ (Fin n) := fun ζ ↦ γ ζ - t • ν
    have hγt_cd : ContDiff ℂ 2 γt := hγ_cd.sub contDiff_const
    let Wt : Set ℂ := γt ⁻¹' Ω
    have hWt_open : IsOpen Wt := hΩ_open.preimage hγt_cd.continuous
    have hWt_cl : closedBall (0 : ℂ) δ₁ ⊆ Wt := fun ζ hζ ↦ by
      have hmemU : γt ζ ∈ U := (hη_sub (hshift_in ζ hζ t ⟨ht.1.le, ht.2⟩)).2
      have hr_neg : r (γt ζ) < 0 := by
        have h1 := hshift_le ζ hζ t ⟨ht.1.le, ht.2⟩
        have h2 := hγ_le ζ hζ
        have h3 : (κ / 2) * ‖ζ‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
        linarith [ht.1]
      exact (hdef.mem_inter_iff hmemU).mpr hr_neg
    have hcomp_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ (ψ (γt ζ) : EReal)) Wt :=
      isPlurisubharmonicOn_comp_contDiffOn hWt_open hΩ_open hγt_cd.contDiffOn (fun _ h ↦ h)
        hψ_cont hψ_psh
    have h0Wt : (0 : ℂ) ∈ Wt := hWt_cl (mem_closedBall_self hδ₁_pos.le)
    have hD_img : (fun ζ : ℂ ↦ (0 : ℂ) + ζ • (1 : ℂ)) '' closedBall (0 : ℂ) δ₁ ⊆ Wt := by
      rintro _ ⟨ζ, hζ, rfl⟩; simpa using hWt_cl hζ
    have hle_avg := hcomp_psh.le_circleAverage_of_pos (hψ_cont.comp hγt_cd.continuous.continuousOn
      fun _ h ↦ h) h0Wt hδ₁_pos hD_img
    simp only [zero_add, smul_eq_mul, mul_one, Function.comp_apply] at hle_avg
    have hci : CircleIntegrable (fun ζ ↦ ψ (γt ζ)) 0 δ₁ :=
      ((hψ_cont.comp hγt_cd.continuous.continuousOn fun _ h ↦ h).mono
        (by
          intro ζ hζ
          apply hWt_cl
          rw [mem_sphere_zero_iff_norm, abs_of_pos hδ₁_pos] at hζ
          simp [hζ])).circleIntegrable'
    have havg_le : Real.circleAverage (fun ζ ↦ ψ (γt ζ)) 0 δ₁ ≤ C := by
      have hmono := Real.circleAverage_mono hci (circleIntegrable_const C 0 δ₁) fun ζ hζ ↦ by
        rw [abs_of_pos hδ₁_pos] at hζ
        exact hzmax ⟨(ζ, t), ⟨hζ, ⟨ht.1.le, ht.2⟩⟩, rfl⟩
      rwa [Real.circleAverage_const] at hmono
    have hγt0 : γt 0 = w - t • ν := by simp [γt, hγ0]
    refine ⟨hγt0 ▸ h0Wt, ?_⟩
    simpa [hγt0] using hle_avg.trans havg_le
  have hK_closed : IsClosed {z ∈ Ω | ψ z ≤ C} := (hψ_exh C).isClosed
  have htend : Tendsto (fun t : ℝ ↦ w - t • ν) (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    have h1 : Tendsto (fun t : ℝ ↦ w - t • ν) (𝓝 (0 : ℝ)) (𝓝 (w - (0 : ℝ) • ν)) :=
      (continuous_const.sub (continuous_id.smul continuous_const)).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), w - t • ν ∈ {z ∈ Ω | ψ z ≤ C} :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT ht₁_pos) hw_in_K
  have hw_mem : w ∈ {z ∈ Ω | ψ z ≤ C} := hK_closed.mem_of_tendsto htend hev
  exact hwF.2 (hΩ_open.interior_eq.symm ▸ hw_mem.1)

end BoundaryLeviNecessity

/-! ### Sufficiency for `Re w₀`-Graph Sublevel Domains -/

section GraphSublevelExhaustion

private lemma hasDerivAt_neg_log_one_sub_exp {K s : ℝ} (hK : 0 < K) (hs : s < 0) :
    HasDerivAt (fun u : ℝ ↦ -Real.log (1 - Real.exp (K * u)))
      (K * Real.exp (K * s) / (1 - Real.exp (K * s))) s := by
  have he_lt : Real.exp (K * s) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK hs)
  have h1e_pos : 0 < 1 - Real.exp (K * s) := sub_pos.mpr he_lt
  have h1 : HasDerivAt (fun u : ℝ ↦ K * u) K s := by
    simpa using (hasDerivAt_id s).const_mul K
  have h2 : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (K * u)) (-(Real.exp (K * s) * K)) s :=
    (hasDerivAt_const s (1 : ℝ)).sub (h1.exp) |>.congr_deriv (by ring)
  have h3 := (h2.log h1e_pos.ne').neg
  refine h3.congr_deriv ?_
  field_simp [h1e_pos.ne']

private lemma hasDerivAt_deriv_neg_log_one_sub_exp {K s : ℝ} (hK : 0 < K) (hs : s < 0) :
    HasDerivAt (deriv (fun u : ℝ ↦ -Real.log (1 - Real.exp (K * u))))
      (K ^ 2 * Real.exp (K * s) / (1 - Real.exp (K * s)) ^ 2) s := by
  have he_lt : Real.exp (K * s) < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK hs)
  have h1e_pos : 0 < 1 - Real.exp (K * s) := sub_pos.mpr he_lt
  have heq : deriv (fun u : ℝ ↦ -Real.log (1 - Real.exp (K * u))) =ᶠ[𝓝 s]
      fun u : ℝ ↦ K * Real.exp (K * u) / (1 - Real.exp (K * u)) :=
    (eventually_lt_nhds hs).mono fun u hu ↦ (hasDerivAt_neg_log_one_sub_exp hK hu).deriv
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have h1 : HasDerivAt (fun u : ℝ ↦ K * u) K s := by
    simpa using (hasDerivAt_id s).const_mul K
  have hnum : HasDerivAt (fun u : ℝ ↦ K * Real.exp (K * u)) (K * (Real.exp (K * s) * K)) s :=
    h1.exp.const_mul K
  have hden : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (K * u)) (-(Real.exp (K * s) * K)) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub h1.exp).congr_deriv (by ring)
  refine (hnum.div hden h1e_pos.ne').congr_deriv ?_
  field_simp [h1e_pos.ne']
  ring

private lemma contDiffAt_neg_log_one_sub_exp {K s : ℝ} (hK : 0 < K) (hs : s < 0) :
    ContDiffAt ℝ 2 (fun u : ℝ ↦ -Real.log (1 - Real.exp (K * u))) s := by
  have h1e_pos : 0 < 1 - Real.exp (K * s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK hs))
  exact ((contDiffAt_const.sub ((contDiffAt_const.mul contDiffAt_id).exp)).log h1e_pos.ne').neg

private lemma norm_leviForm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {r : E → ℝ} {w x y : E} {M : ℝ} (hM : ‖fderiv ℝ (fderiv ℝ r) w‖ ≤ M) :
    ‖TauCeti.leviForm r w x y‖ ≤ M * ‖x‖ * ‖y‖ := by
  set B := fderiv ℝ (fderiv ℝ r) w
  have hB : ∀ u v : E, |B u v| ≤ M * ‖u‖ * ‖v‖ := fun u v ↦ by
    calc |B u v| = ‖B u v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B u‖ * ‖v‖ := (B u).le_opNorm v
      _ ≤ (‖B‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm u) (norm_nonneg v)
      _ ≤ (M * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM (norm_nonneg u)) (norm_nonneg v)
  have hre : |(TauCeti.leviForm r w x y).re| ≤ M * ‖x‖ * ‖y‖ / 2 := by
    rw [TauCeti.re_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := abs_add_le (B x y) (B (I • x) (I • y))
    have h2 := hB x y
    have h3 : |B (I • x) (I • y)| ≤ M * ‖x‖ * ‖y‖ := by
      simpa [norm_smul] using hB (I • x) (I • y)
    linarith
  have him : |(TauCeti.leviForm r w x y).im| ≤ M * ‖x‖ * ‖y‖ / 2 := by
    rw [TauCeti.im_leviForm_apply, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 := abs_sub (B (I • x) y) (B x (I • y))
    have h2 : |B (I • x) y| ≤ M * ‖x‖ * ‖y‖ := by simpa [norm_smul] using hB (I • x) y
    have h3 : |B x (I • y)| ≤ M * ‖x‖ * ‖y‖ := by simpa [norm_smul] using hB x (I • y)
    linarith
  have hle := Complex.norm_le_abs_re_add_abs_im (TauCeti.leviForm r w x y)
  linarith

/-- **Pseudoconvexity of Levi-pseudoconvex `Re w₀`-graph sublevel domains.**
If `r` is `C²` on `ball 0 R`, satisfies `r (w + t • e₀) = r w + t` for real `t`, projects
`Ω_ρ := {w ∈ ball 0 ρ | r w < 0}` along `e₀` into `{z ∈ ball 0 R | r z = 0}`, and has nonnegative
boundary Levi form on `T^{1,0} {r = 0} ∩ ball 0 R`, then `Ω_ρ` is pseudoconvex. -/
theorem isPseudoconvex_graph_sublevel {n : ℕ} {ρ R : ℝ} (hρ : 0 < ρ)
    {r : EuclideanSpace ℂ (Fin (n + 1)) → ℝ}
    (hr_cd : ContDiffOn ℝ 2 r (ball 0 R))
    (hsub : closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ ⊆ ball 0 R)
    (hr_trans : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R, ∀ t : ℝ,
      w + (t : ℂ) • EuclideanSpace.single 0 1 ∈ ball 0 R →
      r (w + (t : ℂ) • EuclideanSpace.single 0 1) = r w + t)
    (hproj : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ, r w < 0 →
      w + ((-r w : ℝ) : ℂ) • EuclideanSpace.single 0 1 ∈ ball 0 R)
    (hlevi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R, r w = 0 →
      ∀ v : EuclideanSpace ℂ (Fin (n + 1)),
        StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w) v = 0 →
        0 ≤ (TauCeti.leviForm r w v v).re) :
    IsPseudoconvex {w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ | r w < 0} := by
  let e₀ : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let Ω : Set (EuclideanSpace ℂ (Fin (n + 1))) := {w ∈ ball 0 ρ | r w < 0}
  have hΩ_sub_R : Ω ⊆ ball 0 R := fun w hw ↦ hsub (ball_subset_closedBall hw.1)
  have hΩ_open : IsOpen Ω :=
    (hr_cd.continuousOn.mono (ball_subset_closedBall.trans hsub)).isOpen_inter_preimage
      isOpen_ball isOpen_Iio
  -- Uniform bound `M ≥ 1` for `‖D²r‖` on `closedBall 0 ρ`.
  have hD2_cont : ContinuousOn (fun w ↦ ‖fderiv ℝ (fderiv ℝ r) w‖) (closedBall 0 ρ) :=
    ((hr_cd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).fderiv_of_isOpen isOpen_ball
      (m := 0) le_rfl).continuousOn.norm.mono hsub
  obtain ⟨wM, _, hwM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ).exists_isMaxOn
      ⟨0, mem_closedBall_self hρ.le⟩ hD2_cont
  let M : ℝ := max 1 ‖fderiv ℝ (fderiv ℝ r) wM‖
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hD2_le : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ,
      ‖fderiv ℝ (fderiv ℝ r) w‖ ≤ M := fun w hw ↦
    (hwM (ball_subset_closedBall hw)).trans (le_max_right _ _)
  -- Translation invariance of `fderiv ℝ r` and `leviForm r` along real multiples of `e₀`.
  have htrans_fderiv : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R, ∀ t : ℝ,
      w + (t : ℂ) • e₀ ∈ ball 0 R →
      fderiv ℝ r (w + (t : ℂ) • e₀) = fderiv ℝ r w := fun w hw t hwt ↦ by
    have hshift : ∀ᶠ z in 𝓝 w, r (z + (t : ℂ) • e₀) = r z + t := by
      have hopen1 : IsOpen (ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R) := isOpen_ball
      have hopen2 : IsOpen {z | z + (t : ℂ) • e₀ ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R} :=
        isOpen_ball.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen1.mem_nhds hw, hopen2.mem_nhds hwt] with z hz hzt
      exact hr_trans z hz t hzt
    have h1 : HasFDerivAt (fun z ↦ r (z + (t : ℂ) • e₀)) (fderiv ℝ r (w + (t : ℂ) • e₀)) w := by
      have hr' : DifferentiableAt ℝ r (w + (t : ℂ) • e₀) :=
        (hr_cd.contDiffAt (isOpen_ball.mem_nhds hwt)).differentiableAt two_ne_zero
      have hcomp := hr'.hasFDerivAt.comp w ((hasFDerivAt_id w).add_const ((t : ℂ) • e₀))
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have h2 : HasFDerivAt (fun z ↦ r z + t) (fderiv ℝ r w) w := by
      have hr' : DifferentiableAt ℝ r w :=
        (hr_cd.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt two_ne_zero
      exact hr'.hasFDerivAt.add_const t
    exact h1.unique (h2.congr_of_eventuallyEq hshift)
  have htrans_levi : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R, ∀ t : ℝ,
      w + (t : ℂ) • e₀ ∈ ball 0 R →
      TauCeti.leviForm r (w + (t : ℂ) • e₀) = TauCeti.leviForm r w := fun w hw t hwt ↦ by
    have hshift : ∀ᶠ z in 𝓝 w, fderiv ℝ r (z + (t : ℂ) • e₀) = fderiv ℝ r z := by
      have hopen2 : IsOpen {z | z + (t : ℂ) • e₀ ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R} :=
        isOpen_ball.preimage (continuous_id.add continuous_const)
      filter_upwards [isOpen_ball.mem_nhds hw, hopen2.mem_nhds hwt] with z hz hzt
      exact htrans_fderiv z hz t hzt
    have h1 : HasFDerivAt (fun z ↦ fderiv ℝ r (z + (t : ℂ) • e₀))
        (fderiv ℝ (fderiv ℝ r) (w + (t : ℂ) • e₀)) w := by
      have hhd := (hr_cd.contDiffAt (isOpen_ball.mem_nhds hwt)).hasFDerivAt_fderiv le_rfl
      have hcomp := hhd.comp w ((hasFDerivAt_id w).add_const ((t : ℂ) • e₀))
      rw [ContinuousLinearMap.comp_id] at hcomp
      exact hcomp
    have h2 : HasFDerivAt (fderiv ℝ r) (fderiv ℝ (fderiv ℝ r) w) w :=
      (hr_cd.contDiffAt (isOpen_ball.mem_nhds hw)).hasFDerivAt_fderiv le_rfl
    have heq2 : fderiv ℝ (fderiv ℝ r) (w + (t : ℂ) • e₀) = fderiv ℝ (fderiv ℝ r) w :=
      h1.unique (h2.congr_of_eventuallyEq hshift)
    rw [TauCeti.leviForm_def, TauCeti.leviForm_def, heq2]
  have hfderiv_e₀ : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R, fderiv ℝ r w e₀ = 1 := by
    intro w hw
    have hline : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), r (w + (t : ℂ) • e₀) = r w + t := by
      have hcont : Continuous (fun t : ℝ ↦ w + (t : ℂ) • e₀) :=
        continuous_const.add ((Complex.continuous_ofReal).smul continuous_const)
      have hmem : ball (0 : EuclideanSpace ℂ (Fin (n + 1))) R ∈ 𝓝 (w + ((0 : ℝ) : ℂ) • e₀) := by
        rw [Complex.ofReal_zero, zero_smul, add_zero]
        exact isOpen_ball.mem_nhds hw
      filter_upwards [hcont.continuousAt.eventually hmem] with t ht
      exact hr_trans w hw t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ r (w + (t : ℂ) • e₀)) (fderiv ℝ r w e₀) 0 := by
      have hr' : DifferentiableAt ℝ r w :=
        (hr_cd.contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt two_ne_zero
      have hhr : HasFDerivAt r (fderiv ℝ r w) (w + ((0 : ℝ) : ℂ) • e₀) := by
        rw [Complex.ofReal_zero, zero_smul, add_zero]; exact hr'.hasFDerivAt
      have hpath : HasDerivAt (fun t : ℝ ↦ w + (t : ℂ) • e₀) e₀ 0 := by
        have : (fun t : ℝ ↦ w + (t : ℂ) • e₀) = fun t : ℝ ↦ w + t • e₀ := by
          ext t; simp [Complex.real_smul]
        rw [this]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add w
      exact hhr.comp_hasDerivAt 0 hpath
    have h2 : HasDerivAt (fun t : ℝ ↦ r w + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (r w)
    exact h1.unique (h2.congr_of_eventuallyEq hline)
  -- Construct the explicit strictly PSH exhaustion `ψ` on `Ω`.
  let K : ℝ := 8 * M
  have hK_pos : 0 < K := by positivity
  let A : ℝ := 8 * M ^ 2 + 1
  let φ : ℝ → ℝ := fun s ↦ -Real.log (1 - Real.exp (K * s))
  let gball : EuclideanSpace ℂ (Fin (n + 1)) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun w ↦ ((ρ⁻¹ : ℝ) : ℂ) • w
  have hgball_cd : ContDiff ℂ 2 gball := contDiff_id.const_smul ((ρ⁻¹ : ℝ) : ℂ)
  let ψ : EuclideanSpace ℂ (Fin (n + 1)) → ℝ := fun w ↦
    φ (r w) + A * ‖w‖ ^ 2 + (-Real.log (1 - ‖gball w‖ ^ 2))
  have hgball_norm : ∀ w, ‖gball w‖ = ρ⁻¹ * ‖w‖ := fun w ↦ by
    dsimp only [gball]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hρ).le]
  have hgball_lt_one : ∀ w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ, ‖gball w‖ < 1 :=
    fun w hw ↦ by
      rw [hgball_norm]
      have hw' : ‖w‖ < ρ := by simpa [mem_ball_zero_iff] using hw
      calc ρ⁻¹ * ‖w‖ < ρ⁻¹ * ρ := mul_lt_mul_of_pos_left hw' (inv_pos.mpr hρ)
        _ = 1 := inv_mul_cancel₀ hρ.ne'
  have hψ_cd : ContDiffOn ℝ 2 ψ Ω := fun w hw ↦ by
    have hr_at : ContDiffAt ℝ 2 r w := hr_cd.contDiffAt (isOpen_ball.mem_nhds (hΩ_sub_R hw))
    have h1 : ContDiffAt ℝ 2 (φ ∘ r) w := (contDiffAt_neg_log_one_sub_exp hK_pos hw.2).comp w hr_at
    have h2 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ A * ‖z‖ ^ 2) w :=
      ((contDiff_norm_sq ℂ).const_smul A).contDiffAt
    have h3 : ContDiffAt ℝ 2 (fun z ↦ -Real.log (1 - ‖gball z‖ ^ 2)) w :=
      TauCeti.contDiffAt_neg_log_one_sub_norm_sq ℂ
        (hgball_cd.restrict_scalars ℝ).contDiffAt (hgball_lt_one w hw.1)
    exact ((h1.add h2).add h3).contDiffWithinAt
  have hψ_strict : ∀ w ∈ Ω, TauCeti.IsStrictlyPlurisubharmonicAt ψ w := fun w hw ↦
    TauCeti.isStrictlyPlurisubharmonicAt_iff.mpr fun v hv ↦ by
    have hr_at : ContDiffAt ℝ 2 r w := hr_cd.contDiffAt (isOpen_ball.mem_nhds (hΩ_sub_R hw))
    have h1_cd : ContDiffAt ℝ 2 (φ ∘ r) w :=
      (contDiffAt_neg_log_one_sub_exp hK_pos hw.2).comp w hr_at
    have h2_cd : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ A * ‖z‖ ^ 2) w :=
      ((contDiff_norm_sq ℂ).const_smul A).contDiffAt
    have h3_cd : ContDiffAt ℝ 2 (fun z ↦ -Real.log (1 - ‖gball z‖ ^ 2)) w :=
      TauCeti.contDiffAt_neg_log_one_sub_norm_sq ℂ
        (hgball_cd.restrict_scalars ℝ).contDiffAt (hgball_lt_one w hw.1)
    have hlevi_split : (TauCeti.leviForm ψ w v v).re =
        (TauCeti.leviForm (φ ∘ r) w v v).re + A * ‖v‖ ^ 2 +
          (TauCeti.leviForm (fun z ↦ -Real.log (1 - ‖gball z‖ ^ 2)) w v v).re := by
      have heq : ψ = (fun z ↦ (φ ∘ r) z + A * ‖z‖ ^ 2) +
          fun z ↦ -Real.log (1 - ‖gball z‖ ^ 2) := rfl
      have heq1 : (fun z ↦ (φ ∘ r) z + A * ‖z‖ ^ 2) =
          (φ ∘ r) + (fun z ↦ A * ‖z‖ ^ 2) := rfl
      rw [heq, TauCeti.leviForm_add (h1_cd.add h2_cd) h3_cd, heq1, TauCeti.leviForm_add h1_cd h2_cd]
      simp only [LinearMap.add_apply, add_re]
      congr 1; congr 1
      have hsm : (fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ A * ‖z‖ ^ 2) =
          A • fun z : EuclideanSpace ℂ (Fin (n + 1)) ↦ ‖z‖ ^ 2 := rfl
      rw [hsm, TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq]
      simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
    have h3_nonneg : 0 ≤ (TauCeti.leviForm (fun z ↦ -Real.log (1 - ‖gball z‖ ^ 2)) w v v).re :=
      (sq_nonneg _).trans
        (TauCeti.norm_fderiv_apply_sq_le_re_leviForm_neg_log_one_sub_norm_sq
          hgball_cd.contDiffAt (hgball_lt_one w hw.1) v)
    -- Lower bound `(leviForm r w v v).re` using tangential projection along `e₀`.
    let w' : EuclideanSpace ℂ (Fin (n + 1)) := w + ((-r w : ℝ) : ℂ) • e₀
    have hw'_ball : w' ∈ ball 0 R := hproj w hw.1 hw.2
    have hw'_zero : r w' = 0 := by
      rw [hr_trans w (hΩ_sub_R hw) (-r w) hw'_ball]; ring
    have hfd_eq : fderiv ℝ r w' = fderiv ℝ r w := htrans_fderiv w (hΩ_sub_R hw) (-r w) hw'_ball
    have hL_eq : TauCeti.leviForm r w' = TauCeti.leviForm r w :=
      htrans_levi w (hΩ_sub_R hw) (-r w) hw'_ball
    let dR : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] ℂ :=
      StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w)
    let α : ℂ := dR e₀
    have hα_ge : 1 ≤ ‖α‖ := by
      have hre : α.re = 1 := by
        simpa [α, dR, StrongDual.extendRCLike_apply] using hfderiv_e₀ w (hΩ_sub_R hw)
      calc (1 : ℝ) = |α.re| := by rw [hre, abs_one]
        _ ≤ ‖α‖ := Complex.abs_re_le_norm α
    have hα_ne : α ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hα_ge)
    let lam : ℂ := dR v / α
    let vT : EuclideanSpace ℂ (Fin (n + 1)) := v - lam • e₀
    have hvT_ker : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w') vT = 0 := by
      rw [hfd_eq]
      change dR (v - lam • e₀) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hα_ne, sub_self]
    have hlevi_vT : 0 ≤ (TauCeti.leviForm r w vT vT).re := by
      rw [← hL_eq]; exact hlevi w' hw'_ball hw'_zero vT hvT_ker
    let ξ : ℝ := ‖dR v‖
    have hlam_le : ‖lam‖ ≤ ξ := by
      rw [norm_div]
      exact div_le_self (norm_nonneg _) hα_ge
    have hH_symm := TauCeti.isSymm_leviForm hr_at
    have hH_expand : (TauCeti.leviForm r w vT vT).re =
        (TauCeti.leviForm r w v v).re - 2 * (conj lam * TauCeti.leviForm r w e₀ v).re +
          ‖lam‖ ^ 2 * (TauCeti.leviForm r w e₀ e₀).re := by
      have h1 : TauCeti.leviForm r w (v - lam • e₀) (v - lam • e₀) =
          TauCeti.leviForm r w v v - lam * TauCeti.leviForm r w v e₀ -
            conj lam * TauCeti.leviForm r w e₀ v +
            (conj lam * lam) * TauCeti.leviForm r w e₀ e₀ := by
        simp only [map_sub, map_smul, map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, starRingEnd_apply]
        ring
      have hconj : conj (lam * TauCeti.leviForm r w v e₀) =
          conj lam * TauCeti.leviForm r w e₀ v := by
        rw [map_mul, hH_symm.eq]
      have hre_eq : (lam * TauCeti.leviForm r w v e₀).re =
          (conj lam * TauCeti.leviForm r w e₀ v).re := by
        rw [← Complex.conj_re, hconj]
      have hcl : conj lam * lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [show vT = v - lam • e₀ from rfl, h1, hcl]
      simp only [add_re, sub_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre_eq]
      ring
    have hM_w : ‖fderiv ℝ (fderiv ℝ r) w‖ ≤ M := hD2_le w hw.1
    have hH_e0_v : |(conj lam * TauCeti.leviForm r w e₀ v).re| ≤ M * ξ * ‖v‖ := by
      calc |(conj lam * TauCeti.leviForm r w e₀ v).re|
          ≤ ‖conj lam * TauCeti.leviForm r w e₀ v‖ := Complex.abs_re_le_norm _
        _ = ‖lam‖ * ‖TauCeti.leviForm r w e₀ v‖ := by rw [norm_mul, Complex.norm_conj]
        _ ≤ ξ * (M * ‖e₀‖ * ‖v‖) := mul_le_mul hlam_le (norm_leviForm_le hM_w) (norm_nonneg _)
            (norm_nonneg _)
        _ = M * ξ * ‖v‖ := by rw [he₀_norm]; ring
    have hH_e0_e0 : |(TauCeti.leviForm r w e₀ e₀).re| ≤ M := by
      calc |(TauCeti.leviForm r w e₀ e₀).re|
          ≤ ‖TauCeti.leviForm r w e₀ e₀‖ := Complex.abs_re_le_norm _
        _ ≤ M * ‖e₀‖ * ‖e₀‖ := norm_leviForm_le hM_w
        _ = M := by rw [he₀_norm]; ring
    have hH_lower : -2 * M * ξ * ‖v‖ - M * ξ ^ 2 ≤ (TauCeti.leviForm r w v v).re := by
      have h1 := (abs_le.mp hH_e0_v).1
      have h2 := (abs_le.mp hH_e0_e0).2
      have hlam_sq : ‖lam‖ ^ 2 ≤ ξ ^ 2 := by nlinarith [norm_nonneg lam]
      nlinarith [sq_nonneg ‖lam‖]
    -- Compute `leviForm (φ ∘ r) w v v` and complete the square!
    have hcomp := TauCeti.leviForm_scalar_comp_apply (contDiffAt_neg_log_one_sub_exp hK_pos hw.2)
      hr_at v v
    have hcomp_re : (TauCeti.leviForm (φ ∘ r) w v v).re =
        deriv φ (r w) * (TauCeti.leviForm r w v v).re +
          iteratedDeriv 2 φ (r w) * (ξ ^ 2 / 4) := by
      have hcongr := congrArg Complex.re hcomp
      have hnorm_sq : conj (dR v) * dR v = ((ξ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change (TauCeti.leviForm (φ ∘ r) w v v).re = _ at hcongr
      rw [hcongr]
      have hdR_eq : conj (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w) v) *
          StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ r w) v = ((ξ ^ 2 : ℝ) : ℂ) := hnorm_sq
      rw [hdR_eq]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, inv_re, inv_im, re_ofNat, im_ofNat,
        normSq_ofNat, zero_mul, sub_zero]
      ring
    set e : ℝ := Real.exp (K * r w)
    have he_pos : 0 < e := Real.exp_pos _
    have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK_pos hw.2)
    have h1e_pos : 0 < 1 - e := sub_pos.mpr he_lt
    have hφ1 : deriv φ (r w) = K * e / (1 - e) :=
      (hasDerivAt_neg_log_one_sub_exp hK_pos hw.2).deriv
    have hφ2 : iteratedDeriv 2 φ (r w) = K ^ 2 * e / (1 - e) ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hasDerivAt_deriv_neg_log_one_sub_exp hK_pos hw.2).deriv
    have hφ1_pos : 0 < deriv φ (r w) := by rw [hφ1]; positivity
    have hquad_nonneg : 0 ≤ (TauCeti.leviForm (φ ∘ r) w v v).re + 8 * M ^ 2 * ‖v‖ ^ 2 := by
      rw [hcomp_re]
      have hstep1 : deriv φ (r w) * (-2 * M * ξ * ‖v‖ - M * ξ ^ 2) +
          iteratedDeriv 2 φ (r w) * (ξ ^ 2 / 4) + 8 * M ^ 2 * ‖v‖ ^ 2 ≤
          deriv φ (r w) * (TauCeti.leviForm r w v v).re +
          iteratedDeriv 2 φ (r w) * (ξ ^ 2 / 4) + 8 * M ^ 2 * ‖v‖ ^ 2 := by
        nlinarith
      refine le_trans ?_ hstep1
      rw [hφ1, hφ2]
      have hkey : K * e / (1 - e) * (-2 * M * ξ * ‖v‖ - M * ξ ^ 2) +
          K ^ 2 * e / (1 - e) ^ 2 * (ξ ^ 2 / 4) + 8 * M ^ 2 * ‖v‖ ^ 2 =
          8 * M ^ 2 * e * (ξ / (1 - e) - ‖v‖) ^ 2 +
            8 * M ^ 2 * (1 - e) * ‖v‖ ^ 2 +
            8 * M ^ 2 * e * e * (ξ / (1 - e)) ^ 2 := by
        dsimp only [K]
        field_simp [h1e_pos.ne']
        ring
      rw [hkey]
      positivity
    rw [hlevi_split]
    have hv_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    dsimp only [A]
    linarith
  -- Assemble `IsPseudoconvex Ω`.
  refine isPseudoconvex_iff.mpr ⟨hΩ_open, ψ, hψ_cd.continuousOn,
    isPlurisubharmonicOn_coe_of_isStrictlyPlurisubharmonicAt hΩ_open hψ_cd hψ_strict, fun c ↦ ?_⟩
  let S : Set (EuclideanSpace ℂ (Fin (n + 1))) := {w ∈ Ω | ψ w ≤ c}
  have hec_pos : 0 < Real.exp (-c) := Real.exp_pos (-c)
  -- Sublevel compactness: `ψ w ≤ c` forces `r w ≤ K⁻¹ log(1 - exp(-c)) < 0` and
  -- `‖w‖ ≤ ρ * sqrt(1 - exp(-c)) < ρ`.
  let s₀ : ℝ := max 0 (1 - Real.exp (-c))
  have hs₀_lt : s₀ < 1 := max_lt zero_lt_one (by linarith)
  have hs₀_nonneg : 0 ≤ s₀ := le_max_left _ _
  let ρc : ℝ := ρ * Real.sqrt s₀
  have hρc_lt : ρc < ρ := by
    have hsqrt : Real.sqrt s₀ < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; simpa using hs₀_lt
    nlinarith
  have hS_sub_ball : S ⊆ closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ρc := fun w hw ↦ by
    have hφ_nonneg : 0 ≤ φ (r w) := by
      dsimp only [φ]
      have he_pos : 0 < Real.exp (K * r w) := Real.exp_pos _
      have h1e_pos : 0 < 1 - Real.exp (K * r w) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK_pos hw.1.2))
      exact neg_nonneg.mpr (Real.log_nonpos h1e_pos.le (by linarith))
    have hA_nonneg : 0 ≤ A * ‖w‖ ^ 2 := by positivity
    have hball_le : -Real.log (1 - ‖gball w‖ ^ 2) ≤ c := by
      have := hw.2; dsimp only [ψ] at this; linarith
    have h1g_pos : 0 < 1 - ‖gball w‖ ^ 2 := by
      nlinarith [hgball_lt_one w hw.1.1, norm_nonneg (gball w)]
    have hlog_ge : -c ≤ Real.log (1 - ‖gball w‖ ^ 2) := by linarith
    have hexp_le : Real.exp (-c) ≤ 1 - ‖gball w‖ ^ 2 := by
      simpa [Real.exp_log h1g_pos] using Real.exp_le_exp.mpr hlog_ge
    have hg_sq : ‖gball w‖ ^ 2 ≤ s₀ := (by linarith : ‖gball w‖ ^ 2 ≤ 1 - Real.exp (-c)).trans
      (le_max_right _ _)
    rw [hgball_norm, mul_pow] at hg_sq
    have hw_sq : ‖w‖ ^ 2 ≤ ρc ^ 2 := by
      dsimp only [ρc]
      rw [mul_pow, Real.sq_sqrt hs₀_nonneg]
      have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have h1 : (ρ ^ 2)⁻¹ * ‖w‖ ^ 2 ≤ s₀ := by simpa [inv_pow] using hg_sq
      calc ‖w‖ ^ 2 = ρ ^ 2 * ((ρ ^ 2)⁻¹ * ‖w‖ ^ 2) := by field_simp [hρ.ne']
        _ ≤ ρ ^ 2 * s₀ := mul_le_mul_of_nonneg_left h1 hρ2.le
    rw [mem_closedBall_zero_iff]
    have hρc_nonneg : 0 ≤ ρc := by positivity
    nlinarith [norm_nonneg w]
  refine (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ρc).of_isClosed_subset
    (closure_subset_iff_isClosed.mp fun w hw_cl ↦ ?_) hS_sub_ball
  have hw_cb : w ∈ closedBall (0 : EuclideanSpace ℂ (Fin (n + 1))) ρc :=
    isClosed_closedBall.closure_subset_iff.mpr hS_sub_ball hw_cl
  have hw_ball : w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ :=
    closedBall_subset_ball hρc_lt hw_cb
  have hne := mem_closure_iff_nhdsWithin_neBot.mp hw_cl
  have hr_exp_le : Real.exp (K * r w) ≤ 1 - Real.exp (-c) := by
    have hcont_exp : ContinuousAt (fun z ↦ Real.exp (K * r z)) w :=
      Real.continuous_exp.continuousAt.comp
        (continuousAt_const.mul (hr_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds
          (hsub (ball_subset_closedBall hw_ball)))))
    refine le_of_tendsto (hcont_exp.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun z (hz : z ∈ S) ↦ ?_)
    have hball_nonneg : 0 ≤ -Real.log (1 - ‖gball z‖ ^ 2) := by
      have h1g_pos : 0 < 1 - ‖gball z‖ ^ 2 := by
        nlinarith [hgball_lt_one z hz.1.1, norm_nonneg (gball z)]
      exact neg_nonneg.mpr (Real.log_nonpos h1g_pos.le (by nlinarith [sq_nonneg ‖gball z‖]))
    have hA_nonneg : 0 ≤ A * ‖z‖ ^ 2 := by positivity
    have hφ_le : φ (r z) ≤ c := by
      have := hz.2; dsimp only [ψ] at this; linarith
    have h1e_pos : 0 < 1 - Real.exp (K * r z) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg hK_pos hz.1.2))
    have hexp_le : Real.exp (-c) ≤ 1 - Real.exp (K * r z) := by
      have : -c ≤ Real.log (1 - Real.exp (K * r z)) := by dsimp only [φ] at hφ_le; linarith
      simpa [Real.exp_log h1e_pos] using Real.exp_le_exp.mpr this
    linarith
  have hrw_neg : r w < 0 := by
    have hexp_lt : Real.exp (K * r w) < 1 := by linarith
    have hKr_neg : K * r w < 0 := Real.exp_lt_one_iff.mp hexp_lt
    exact (mul_neg_iff.mp hKr_neg).resolve_right (fun h ↦ hK_pos.not_gt h.1) |>.2
  have hwΩ : w ∈ Ω := ⟨hw_ball, hrw_neg⟩
  exact ⟨hwΩ, le_of_tendsto
    ((hψ_cd.continuousOn.continuousAt (hΩ_open.mem_nhds hwΩ)).tendsto.mono_left
      nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ (hz : _ ∈ S) ↦ hz.2)⟩

/-- If `r` is continuous on `ball 0 ρ` (`ρ > 0`), vanishes at `0`, and satisfies
`r ((t : ℂ) • e₀) = t` for `|t| < ρ`, then `0 ∈ frontier {w ∈ ball 0 ρ | r w < 0}`. -/
theorem zero_mem_frontier_graph_sublevel {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {r : EuclideanSpace ℂ (Fin (n + 1)) → ℝ}
    (hr_cont : ContinuousOn r (ball 0 ρ))
    (hr_axis : ∀ t : ℝ, |t| < ρ → r ((t : ℂ) • EuclideanSpace.single 0 1) = t) :
    (0 : EuclideanSpace ℂ (Fin (n + 1))) ∈
      frontier {w ∈ ball (0 : EuclideanSpace ℂ (Fin (n + 1))) ρ | r w < 0} := by
  let Ω : Set (EuclideanSpace ℂ (Fin (n + 1))) := {w ∈ ball 0 ρ | r w < 0}
  have hΩ_open : IsOpen Ω := hr_cont.isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hr0 : r 0 = 0 := by
    simpa using hr_axis 0 (by simpa using hρ)
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε ↦ ?_, ?_⟩
  · let t : ℝ := min (ε / 2) (ρ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hρ)
    have ht_lt_ρ : |-t| < ρ := by
      rw [abs_neg, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hρ)
    have ht_lt_ε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    refine ⟨((-t : ℝ) : ℂ) • EuclideanSpace.single 0 1, ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        show ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ))‖ = 1 by simp, mul_one]
      exact ht_lt_ρ
    · rw [hr_axis (-t) ht_lt_ρ]; linarith
    · rw [dist_zero_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos ht_pos, show ‖(EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ))‖ = 1 by simp,
        mul_one]
      exact ht_lt_ε
  · rw [hΩ_open.interior_eq]
    intro h0
    exact lt_irrefl (0 : ℝ) (hr0 ▸ h0.2)

end GraphSublevelExhaustion

end Complex

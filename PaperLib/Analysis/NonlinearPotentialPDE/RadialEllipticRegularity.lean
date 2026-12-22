module

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplaceRegularized

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundaryData
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.BoundedDomain
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.CurvedBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.FlatBoundary
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Global
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Interval
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Line
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Morrey
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Scaled
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.ZeroOrder
import TauCeti.Analysis.PDE.Regularity.HolderContinuity
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Interior `C²` Regularity for Regularized Radial Elliptic Equations

For any `w : RadialEllipticWeight` and any weak solution `h ∈ W^{1,2}(Ω)` of
`-div (w.flux (∇h)) = 0` on an open set `Ω ⊆ ℝ^{n+1}`, this module establishes interior
`H²_loc → C^{1,β}_loc → C²_loc` regularity
(`RadialEllipticWeight.exists_contDiffOn_two_of_isWeakSol`):

1. Nirenberg difference quotients (`exists_nirenberg_bound_of_isWeakSol`) produce weak second
   derivatives `∂_k h ∈ W^{1,2}(V)` on every compactly contained subdomain `V ⊂⊂ Ω` solving the
   differentiated linear divergence-form equation with uniformly elliptic matrix `w.diffMatrix (∇h)`
   (`exists_partial_sol_of_isWeakSol`).
2. De Giorgi's theorem (`exists_holderOnWith_preciseRepresentative_of_isCompact`) makes each `∂_k h`
   locally Hölder continuous, so `w.diffMatrix (∇h)` is locally `β`-Hölder (`β = α / 2 ∈ (0, 1)`).
3. Divergence-form Schauder regularity
   (`exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm`) makes
   `∇(∂_k h)` locally Hölder continuous, and `HasWeakFDerivOn.exists_contDiffOn_succ_ae_eq` plus
   local gluing (`TauCeti.exists_contDiffOn_ae_eq_of_locally`) yield a classical `C²`
   representative on `Ω`.
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section InteriorC2

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- Uniform `L²` Nirenberg bound on difference quotients of `∇h` on any compactly contained open
set `V ⊂⊂ Ω`. -/
private lemma exists_nirenberg_bound_of_isWeakSol {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω V : Opens E} (w : RadialEllipticWeight)
    {h : W1p m Ω 2} (hh : w.IsWeakSol h)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    (e : E) (he : ‖e‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ r : ℝ, 0 < r ∧
      cthickening (2 * r) (closure (V : Set E)) ⊆ (Ω : Set E) ∧
      ∀ t : ℝ, t ≠ 0 → |t| < r →
        eLpNorm (fun x ↦ t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x)) 2
          (m.restrict (V : Set E)) ≤ ENNReal.ofReal C := by
  obtain ⟨ρ, hρ, hρΩ⟩ := hVc.exists_cthickening_subset_open Ω.isOpen hVΩ
  set r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρ
  have h2r : cthickening (2 * r) (closure (V : Set E)) ⊆ (Ω : Set E) := by
    rwa [show 2 * r = ρ by ring]
  let U : Opens E := ⟨thickening r (closure (V : Set E)), isOpen_thickening⟩
  have hUΩ : U ≤ Ω := fun x hx ↦
    h2r (cthickening_mono (by linarith) _ (thickening_subset_cthickening _ _ hx))
  obtain ⟨η, M, hη_cd, hη_rng, hη_one, hη_cpt, hη_ts, hM0, _, hgradηM⟩ :=
    hVc.exists_contDiff_cutoff_with_bounds U.isOpen (self_subset_thickening hr _)
  have hη_mem : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ hη_rng (mem_range_self x)
  let η2 : E → ℝ := fun x ↦ (η x) ^ 2
  have hη2_cd : ContDiff ℝ ∞ η2 := hη_cd.pow 2
  have hη2_grad : ∀ x, ∇ η2 x = (2 * η x) • ∇ η x := fun x ↦ by
    have hd : HasFDerivAt η2 ((2 * η x) • fderiv ℝ η x) x := by
      have h1 := (hη_cd.differentiable (by simp) x).hasFDerivAt.pow 2
      simpa [η2, pow_one, mul_comm] using h1
    rw [_root_.gradient, hd.fderiv, map_smul]; rfl
  have hη2_cpt : HasCompactSupport η2 := by
    change HasCompactSupport ((fun y : ℝ ↦ y ^ 2) ∘ η)
    exact hη_cpt.comp_left (by simp)
  have hη2_ts : tsupport η2 ⊆ (U : Set E) :=
    (tsupport_comp_subset (g := fun y : ℝ ↦ y ^ 2) (by simp) η).trans hη_ts
  set M2 : ℝ := 2 * M + 1
  have hM2 : 0 ≤ M2 := by positivity
  have hη2M : ∀ x ∈ (U : Set E), |η2 x| ≤ M2 := fun x _ ↦ by
    have h01 := hη_mem x
    rw [abs_of_nonneg (sq_nonneg _)]
    have : (η x) ^ 2 ≤ 1 := by nlinarith
    linarith [hM0]
  have hgradη2M : ∀ x ∈ (U : Set E), ‖∇ η2 x‖ ≤ M2 := fun x _ ↦ by
    rw [hη2_grad, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(hη_mem x).1])]
    have h1 := hgradηM x
    have h2 := (hη_mem x).2
    nlinarith [norm_nonneg (∇ η x)]
  have hK_thick : cthickening r (tsupport η) ⊆ (Ω : Set E) := by
    intro x hx
    refine h2r (mem_cthickening_iff.mpr ?_)
    have hx_le : infEDist x (tsupport η) ≤ ENNReal.ofReal r := mem_cthickening_iff.mp hx
    by_cases hne : (tsupport η).Nonempty
    · obtain ⟨y, hy, hy_min⟩ := hη_cpt.exists_isMinOn hne
        (continuous_const.edist continuous_id).continuousOn
      have hxy : edist x y ≤ ENNReal.ofReal r :=
        (le_infEDist.mpr fun z hz ↦ hy_min hz).trans hx_le
      have hdy : infEDist y (closure (V : Set E)) < ENNReal.ofReal r :=
        mem_thickening_iff_infEDist_lt.mp (hη_ts hy)
      calc infEDist x (closure (V : Set E))
          ≤ edist x y + infEDist y (closure (V : Set E)) :=
            infEDist_le_edist_add_infEDist
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := add_le_add hxy hdy.le
        _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, infEDist_empty] at hx_le
      exact absurd hx_le (not_le.mpr ENNReal.ofReal_lt_top)
  set α_lo : ℝ := (1 - w.θLo) * w.cLo
  have hα_lo : 0 < α_lo := mul_pos w.one_sub_θ_lo_pos w.hc_lo
  set Λ_hi : ℝ := (1 + w.θHi) * w.cHi
  have hΛ_hi : 0 < Λ_hi := mul_pos w.one_add_θ_hi_pos w.c_hi_pos
  set C : ℝ := (4 * Λ_hi * M / α_lo) * ‖W1p.gradient h‖
  refine ⟨C, by positivity, r, hr, h2r, fun t _ htr ↦ ?_⟩
  have hUt : MapsTo (· + t • e) U Ω := fun x hx ↦ by
    refine h2r (mem_cthickening_iff.mpr ?_)
    have hdx : infEDist x (closure (V : Set E)) < ENNReal.ofReal r :=
      mem_thickening_iff_infEDist_lt.mp hx
    calc infEDist (x + t • e) (closure (V : Set E))
        ≤ edist (x + t • e) x + infEDist x (closure (V : Set E)) :=
          infEDist_le_edist_add_infEDist
      _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
          gcongr
          rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he,
            mul_one]
          exact ENNReal.ofReal_le_ofReal htr.le
      _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
  let Dh : W1p m U 2 := W1p.differenceQuotient hUΩ e t hUt h
  have hv_mem : W1p.contDiffSMul η2 hη2_cd hM2 hη2M hgradη2M Dh ∈ w1p0Submodule m U 2 :=
    W1p.contDiffSMul_mem_w1p0Submodule_of_hasCompactSupport (by simp) hη2_cd hM2 hη2M hgradη2M
      hη2_cpt hη2_ts Dh
  let v : W1p0 m U 2 := ⟨W1p.contDiffSMul η2 hη2_cd hM2 hη2M hgradη2M Dh, hv_mem⟩
  have hvS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ tsupport η →
      W1p.value (v : W1p m U 2) x = 0 := by
    filter_upwards [W1p.value_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh] with x hx hxS
    have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxS
    rw [hx]; simp [η2, h0]
  have hvgS : ∀ᵐ x ∂m.restrict (U : Set E), x ∉ tsupport η →
      W1p.gradient (v : W1p m U 2) x = 0 := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh] with x hx hxS
    have h0 : η x = 0 := image_eq_zero_of_notMem_tsupport hxS
    rw [hx, hη2_grad]; simp [η2, h0]
  have htest := w.integral_flux_diffQuot_eq_zero hh hUΩ he htr hη_cpt hK_thick v hvS hvgS
  let Q : E → E := fun x ↦ t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x)
  let DF : E → E := fun x ↦ t⁻¹ • (w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x))
  have hQ_ae : ∀ᵐ x ∂m.restrict (U : Set E), W1p.gradient Dh x = Q x :=
    W1p.gradient_differenceQuotient_ae hUΩ e t hUt h
  have hDF_mem : MemLp DF 2 (m.restrict (U : Set E)) := by
    have hQ_mem : MemLp Q 2 (m.restrict (U : Set E)) := (Lp.memLp (W1p.gradient Dh)).ae_eq hQ_ae
    have hmeas : AEStronglyMeasurable DF (m.restrict (U : Set E)) := by
      have h1 : AEStronglyMeasurable (fun x ↦ W1p.gradient h (x + t • e))
          (m.restrict (U : Set E)) :=
        ((Lp.memLp (W1p.gradient h)).comp_add_right_restrict_of_mapsTo hUt).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x ↦ W1p.gradient h x) (m.restrict (U : Set E)) :=
        (Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure (Measure.restrict_mono hUΩ le_rfl)
      exact ((w.contDiff_flux.continuous.comp_aestronglyMeasurable h1).sub
        (w.contDiff_flux.continuous.comp_aestronglyMeasurable h2)).const_smul t⁻¹
    refine (hQ_mem.norm.const_mul Λ_hi).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
    simp only [DF, Q, norm_smul, Real.norm_eq_abs]
    calc |t⁻¹| * ‖w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)‖
        ≤ |t⁻¹| * (Λ_hi * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by
          gcongr; exact w.norm_flux_sub_le _ _
      _ = Λ_hi * (|t⁻¹| * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by ring
  have hInt_test : Integrable (fun x ↦ ⟪DF x, W1p.gradient (v : W1p m U 2) x⟫_ℝ)
      (m.restrict (U : Set E)) :=
    memLp_two_integrable_inner hDF_mem (Lp.memLp (W1p.gradient (v : W1p m U 2)))
  have hQ_sq : Integrable (fun x ↦ ‖Q x‖ ^ 2) (m.restrict (U : Set E)) :=
    ((Lp.memLp (W1p.gradient Dh)).ae_eq hQ_ae).norm.integrable_sq
  have hInt_lhs : Integrable (fun x ↦ (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2))
      (m.restrict (U : Set E)) := by
    refine (hQ_sq.const_mul (α_lo / 2)).mono'
      (((hη_cd.continuous.pow 2).aestronglyMeasurable.mul
        hQ_sq.aestronglyMeasurable).const_mul _) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hη1 : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_mem x).1, (hη_mem x).2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg _) hη1) (half_pos hα_lo).le
  have hInt_rhs : Integrable (fun x ↦ (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2)
      (m.restrict (U : Set E)) :=
    ((Lp.memLp (W1p.value Dh)).integrable_sq.congr (Eventually.of_forall fun x ↦ by
      simp)).const_mul _
  have hpt : ∀ᵐ x ∂m.restrict (U : Set E),
      (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) -
        (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2 ≤
      ⟪DF x, W1p.gradient (v : W1p m U 2) x⟫_ℝ := by
    filter_upwards [W1p.gradient_contDiffSMul_ae hη2_cd hM2 hη2M hgradη2M Dh,
      hQ_ae] with x hgv hQx
    change _ ≤ ⟪DF x, W1p.gradient (W1p.contDiffSMul η2 hη2_cd hM2 hη2M hgradη2M Dh) x⟫_ℝ
    rw [hgv, hQx, hη2_grad, inner_add_right]
    have hterm1 : ⟪DF x, η2 x • Q x⟫_ℝ = (η x) ^ 2 * ⟪DF x, Q x⟫_ℝ := inner_smul_right _ _ _
    have hterm2 : ⟪DF x, W1p.value Dh x • (2 * η x) • ∇ η x⟫_ℝ =
        W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ) := by
      rw [inner_smul_right, inner_smul_right]
    rw [hterm1, hterm2]
    have h1 : α_lo * ‖Q x‖ ^ 2 ≤ ⟪DF x, Q x⟫_ℝ := by
      simp only [DF, Q, inner_smul_left, inner_smul_right, RCLike.conj_to_real, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      have := w.inner_flux_sub_ge (W1p.gradient h (x + t • e)) (W1p.gradient h x)
      nlinarith [sq_nonneg (t⁻¹)]
    have h2 : |⟪DF x, ∇ η x⟫_ℝ| ≤ Λ_hi * ‖Q x‖ * M := by
      calc |⟪DF x, ∇ η x⟫_ℝ|
          ≤ ‖DF x‖ * ‖∇ η x‖ := abs_real_inner_le_norm _ _
        _ ≤ (Λ_hi * ‖Q x‖) * M := by
            gcongr
            · simp only [DF, Q, norm_smul, Real.norm_eq_abs]
              calc |t⁻¹| * ‖w.flux (W1p.gradient h (x + t • e)) - w.flux (W1p.gradient h x)‖
                  ≤ |t⁻¹| * (Λ_hi * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by
                    gcongr; exact w.norm_flux_sub_le _ _
                _ = Λ_hi * (|t⁻¹| * ‖W1p.gradient h (x + t • e) - W1p.gradient h x‖) := by ring
            · exact hgradηM x
    have h3 : -(2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M)) ≤
        W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ) := by
      have hab : |W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ)| ≤
          2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (hη_mem x).1]
        have : 2 * |W1p.value Dh x| * η x * |⟪DF x, ∇ η x⟫_ℝ| ≤
            2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M) :=
          mul_le_mul_of_nonneg_left h2
            (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hη_mem x).1)
        linarith
      linarith [neg_abs_le (W1p.value Dh x * (2 * η x * ⟪DF x, ∇ η x⟫_ℝ))]
    have hyoung : 2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M) ≤
        (α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) +
          (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2 := by
      have hsq : 0 ≤ (α_lo * (η x * ‖Q x‖) - 4 * Λ_hi * M * |W1p.value Dh x|) ^ 2 :=
        sq_nonneg _
      have hsqv : |W1p.value Dh x| ^ 2 = (W1p.value Dh x) ^ 2 := sq_abs _
      have h48 : 0 ≤ 4 * α_lo * Λ_hi * M * |W1p.value Dh x| * η x * ‖Q x‖ := by
        have hη0 := (hη_mem x).1
        positivity
      have hmul : 2 * α_lo * (2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M)) ≤
          2 * α_lo * ((α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) +
            (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2) := by
        have hclear : 2 * α_lo * ((α_lo / 2) * ((η x) ^ 2 * ‖Q x‖ ^ 2) +
              (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * (W1p.value Dh x) ^ 2) =
            α_lo ^ 2 * ((η x) ^ 2 * ‖Q x‖ ^ 2) + 16 * Λ_hi ^ 2 * M ^ 2 * (W1p.value Dh x) ^ 2 := by
          field_simp [hα_lo.ne']; ring
        have hexp : (α_lo * (η x * ‖Q x‖) - 4 * Λ_hi * M * |W1p.value Dh x|) ^ 2 =
            α_lo ^ 2 * ((η x) ^ 2 * ‖Q x‖ ^ 2) + 16 * Λ_hi ^ 2 * M ^ 2 * |W1p.value Dh x| ^ 2 -
              8 * α_lo * Λ_hi * M * |W1p.value Dh x| * η x * ‖Q x‖ := by ring
        have hlhs : 2 * α_lo * (2 * |W1p.value Dh x| * η x * (Λ_hi * ‖Q x‖ * M)) =
            4 * α_lo * Λ_hi * M * |W1p.value Dh x| * η x * ‖Q x‖ := by ring
        rw [hsqv] at hexp
        rw [hclear, hlhs]
        linarith [hsq, h48, hexp]
      exact le_of_mul_le_mul_left hmul (by positivity)
    have h1' : α_lo * ((η x) ^ 2 * ‖Q x‖ ^ 2) ≤ (η x) ^ 2 * ⟪DF x, Q x⟫_ℝ := by
      nlinarith [sq_nonneg (η x)]
    linarith
  have hint_le : (α_lo / 2) * ∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m ≤
      (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * ∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m := by
    have hm := integral_mono_ae (hInt_lhs.sub hInt_rhs) hInt_test hpt
    simp only [Pi.sub_apply] at hm
    have htest' : ∫ x in (U : Set E), ⟪DF x, W1p.gradient (v : W1p m U 2) x⟫_ℝ ∂m = 0 := htest
    rw [htest', integral_sub hInt_lhs hInt_rhs, integral_const_mul, integral_const_mul] at hm
    linarith
  have hDh_bound : ∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m ≤ ‖W1p.gradient h‖ ^ 2 := by
    have hUc : IsCompact (closure (U : Set E)) :=
      (hVc.isBounded.thickening (δ := r)).isCompact_closure
    have hseg : ∀ x ∈ closure (U : Set E), ∀ s ∈ Icc (0 : ℝ) 1,
        x + s • t • e ∈ (Ω : Set E) := fun x hx s hs ↦ by
      refine h2r (mem_cthickening_iff.mpr ?_)
      have hdx : infEDist x (closure (V : Set E)) ≤ ENNReal.ofReal r :=
        mem_cthickening_iff.mp ((closure_thickening_subset_cthickening r _) hx)
      calc infEDist (x + s • t • e) (closure (V : Set E))
          ≤ edist (x + s • t • e) x + infEDist x (closure (V : Set E)) :=
            infEDist_le_edist_add_infEDist
        _ ≤ ENNReal.ofReal r + ENNReal.ofReal r := by
            gcongr
            rw [edist_dist, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_smul,
              Real.norm_eq_abs, Real.norm_eq_abs, he, mul_one, abs_of_nonneg hs.1]
            exact ENNReal.ofReal_le_ofReal
              ((mul_le_of_le_one_left (abs_nonneg t) hs.2).trans htr.le)
        _ = ENNReal.ofReal (2 * r) := by rw [← ENNReal.ofReal_add hr.le hr.le, two_mul]
    have hel := W1p.eLpNorm_inv_mul_value_comp_add_smul_sub_le (by simp) h e t hUc subset_rfl hseg
    have hinner : eLpNorm (fun x ↦ ⟪e, W1p.gradient h x⟫_ℝ) 2 (m.restrict (Ω : Set E)) ≤
        eLpNorm (W1p.gradient h : E → E) 2 (m.restrict (Ω : Set E)) := by
      refine eLpNorm_mono_ae (aestronglyMeasurable_const.inner
        (Lp.aestronglyMeasurable (W1p.gradient h))) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm e _).trans (by rw [he, one_mul])
    have hval_le : ‖W1p.value Dh‖ ≤ ‖W1p.gradient h‖ := by
      have h1 : eLpNorm (W1p.value Dh : E → ℝ) 2 (m.restrict (U : Set E)) ≤
          eLpNorm (W1p.gradient h : E → E) 2 (m.restrict (Ω : Set E)) := by
        rw [eLpNorm_congr_ae (W1p.value_differenceQuotient_ae hUΩ e t hUt h)]
        exact (eLpNorm_mono_measure _ (Measure.restrict_mono subset_closure le_rfl)).trans
          (hel.trans hinner)
      rw [Lp.norm_def, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) h1
    have hsq : ∫ x in (U : Set E), (W1p.value Dh x) ^ 2 ∂m = ‖W1p.value Dh‖ ^ 2 :=
      W1p.integral_value_sq_eq_norm_value_sq Dh
    rw [hsq]
    exact pow_le_pow_left₀ (norm_nonneg _) hval_le 2
  have hV_le_U : ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤
      ∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m := by
    have hVU : (V : Set E) ⊆ (U : Set E) := subset_closure.trans (self_subset_thickening hr _)
    have hηQ : Integrable (fun x ↦ (η x) ^ 2 * ‖Q x‖ ^ 2) (m.restrict (U : Set E)) := by
      refine hQ_sq.mono' ((hη_cd.continuous.pow 2).aestronglyMeasurable.mul
        hQ_sq.aestronglyMeasurable) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have : (η x) ^ 2 ≤ 1 := by nlinarith [(hη_mem x).1, (hη_mem x).2]
      exact mul_le_of_le_one_left (sq_nonneg _) this
    calc ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m
        = ∫ x in (V : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m := by
          refine setIntegral_congr_fun V.isOpen.measurableSet fun x hx ↦ ?_
          have h1 : η x = 1 := interior_subset (hη_one (subset_closure hx))
          rw [h1]; ring
      _ ≤ ∫ x in (U : Set E), (η x) ^ 2 * ‖Q x‖ ^ 2 ∂m :=
          setIntegral_mono_set hηQ (Eventually.of_forall fun x ↦ by positivity)
            hVU.eventuallySubset
  have hsq_C : ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤ C ^ 2 := by
    have h1 : (α_lo / 2) * ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤
        (8 * Λ_hi ^ 2 * M ^ 2 / α_lo) * ‖W1p.gradient h‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hV_le_U (half_pos hα_lo).le).trans
        (hint_le.trans (mul_le_mul_of_nonneg_left hDh_bound (by positivity)))
    have h2 : ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m ≤
        (16 * Λ_hi ^ 2 * M ^ 2 / α_lo ^ 2) * ‖W1p.gradient h‖ ^ 2 := by
      have ha2 : 0 < α_lo / 2 := half_pos hα_lo
      refine ((le_div_iff₀' ha2).mpr h1).trans_eq ?_
      field_simp [hα_lo.ne']; ring
    exact h2.trans_eq (by dsimp only [C]; field_simp [hα_lo.ne']; ring)
  have hQ_memV : MemLp Q 2 (m.restrict (V : Set E)) :=
    ((Lp.memLp (W1p.gradient Dh)).ae_eq hQ_ae).mono_measure
      (Measure.restrict_mono (subset_closure.trans (self_subset_thickening hr _)) le_rfl)
  rw [show eLpNorm Q 2 (m.restrict (V : Set E)) =
      ENNReal.ofReal (Real.sqrt (∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m)) by
    have hnorm : ‖hQ_memV.toLp Q‖ = Real.sqrt (∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m) := by
      have hsq : ∫ x in (V : Set E), ‖hQ_memV.toLp Q x‖ ^ 2 ∂m = ‖hQ_memV.toLp Q‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        exact (real_inner_self_eq_norm_sq _).symm
      have heq : ∫ x in (V : Set E), ‖hQ_memV.toLp Q x‖ ^ 2 ∂m =
          ∫ x in (V : Set E), ‖Q x‖ ^ 2 ∂m :=
        integral_congr_ae (hQ_memV.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      rw [← heq, hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [← hnorm, Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact (eLpNorm_congr_ae hQ_memV.coeFn_toLp).symm]
  exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, hsq_C⟩)

/-- Density of smooth test functions `𝓓(V, ℝ)` in `L²(V)`. -/
private lemma exists_testFunction_dist_lt_L2 {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {V : Opens E}
    (f : Lp ℝ 2 (m.restrict (V : Set E))) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : 𝓓(V, ℝ), ‖testFunctionLp (mu := m) 2 ψ - f‖ < ε := by
  have hdense := W1p0.denseRange_valueL_two (mu := m) (Omega := V)
  obtain ⟨_, ⟨u, rfl⟩, hu⟩ := Metric.mem_closure_iff.mp (hdense f) (ε / 2) (half_pos hε)
  have hu_mem : (u : W1p m V 2) ∈ closure (Set.range (W1p.ofTestFunctionₗ m V 2)) := by
    have h : (u : W1p m V 2) ∈ w1p0Submodule m V 2 := u.property
    rw [← SetLike.mem_coe, coe_w1p0Submodule] at h
    exact h
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.mp hu_mem (ε / 2) (half_pos hε)
  refine ⟨ψ, ?_⟩
  rw [dist_eq_norm, norm_sub_rev] at hψ hu
  have h1 : ‖W1p.value (W1p.ofTestFunctionₗ m V 2 ψ) - W1p0.valueL u‖ < ε / 2 := by
    rw [W1p0.valueL_apply, ← map_sub]
    exact (W1p.norm_value_le _).trans_lt hψ
  rw [← W1p.value_ofTestFunctionₗ (mu := m) (Omega := V) (p := 2) ψ]
  have htr := norm_add_le (W1p.value (W1p.ofTestFunctionₗ m V 2 ψ) - W1p0.valueL u)
    (W1p0.valueL u - f)
  simp only [sub_add_sub_cancel] at htr
  linarith

private lemma memLp_smul_const_two {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure E} {f : E → ℝ} (hf : MemLp f 2 μ) (v : E) :
    MemLp (fun x ↦ f x • v) 2 μ := by
  simpa [Function.comp_def] using (ContinuousLinearMap.toSpanSingleton ℝ v).comp_memLp' hf

/-- Continuity of `ξ ↦ w.diffMatrix ξ`. -/
private lemma continuous_diffMatrix (w : RadialEllipticWeight) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.diffMatrix ξ) := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  have heq : (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) ↦ w.diffMatrix ξ i j) =
      fun ξ ↦ ⟪b i, w.fluxDeriv ξ (b j)⟫_ℝ := funext fun ξ ↦ by
    rw [← w.matrixBilinearForm_diffMatrix, matrixBilinearForm_apply]
    simp [b, dotProduct, Matrix.mulVec, EuclideanSpace.basisFun_apply]
  rw [heq]
  exact continuous_const.inner (w.continuous_fluxDeriv_apply.comp
    (continuous_id.prodMk continuous_const))

/-- Existence of the weak directional derivative `∂_e ⟪∇h, f⟫` in `L²(V)` from Nirenberg bounds. -/
private lemma exists_weakLineDeriv_grad_coord {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω V : Opens E} (w : RadialEllipticWeight)
    {h : W1p m Ω 2} (hh : w.IsWeakSol h)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    (e f : E) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    ∃ g : Lp ℝ 2 (m.restrict (V : Set E)),
      HasWeakLineDerivOn m V (fun x ↦ ⟪W1p.gradient h x, f⟫_ℝ) g e := by
  obtain ⟨C, hC0, r, hr, h2r, hbound⟩ := exists_nirenberg_bound_of_isWeakSol w hh hVc hVΩ e he
  have hV_sub : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient h x, f⟫_ℝ) (V : Set E) m :=
    (((W1p.hasWeakFDerivOn h).hasWeakLineDerivOn f).locallyIntegrableOn_deriv.mono_set
      hV_sub).congr (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
  obtain ⟨g, -, hwd⟩ :=
    exists_norm_le_hasWeakLineDerivOn_of_frequently_eLpNorm_inv_mul_sub_le hloc e hC0
      fun K hKV _ ↦ by
        refine Eventually.frequently ?_
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr),
          self_mem_nhdsWithin] with t ht ht0
        have htr : |t| < r := by simpa [Real.dist_eq] using ht
        have hpt : ∀ x, ‖t⁻¹ * (⟪W1p.gradient h (x + t • e), f⟫_ℝ -
            ⟪W1p.gradient h x, f⟫_ℝ)‖ ≤
            ‖t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x)‖ := fun x ↦ by
          have heq : t⁻¹ * (⟪W1p.gradient h (x + t • e), f⟫_ℝ - ⟪W1p.gradient h x, f⟫_ℝ) =
              ⟪t⁻¹ • (W1p.gradient h (x + t • e) - W1p.gradient h x), f⟫_ℝ := by
            rw [inner_smul_left, inner_sub_left]; simp
          rw [heq, Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans (by rw [hf, mul_one])
        have hmeas : AEStronglyMeasurable
            (fun x ↦ t⁻¹ * (⟪W1p.gradient h (x + t • e), f⟫_ℝ - ⟪W1p.gradient h x, f⟫_ℝ))
            (m.restrict K) := by
          have hKt : MapsTo (· + t • e) (V : Set E) (Ω : Set E) := fun x hx ↦
            h2r (mem_cthickening_of_dist_le (x + t • e) x (2 * r) (closure (V : Set E))
              (subset_closure hx)
              (by rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
                  linarith))
          have h1 := ((Lp.memLp (W1p.gradient h)).comp_add_right_restrict_of_mapsTo
            hKt).aestronglyMeasurable.mono_measure (Measure.restrict_mono hKV le_rfl)
          have h2 := (Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure
            (Measure.restrict_mono (hKV.trans hV_sub) le_rfl)
          exact (((h1.inner aestronglyMeasurable_const).sub
            (h2.inner aestronglyMeasurable_const)).const_mul t⁻¹)
        exact (eLpNorm_mono_ae hmeas (Eventually.of_forall hpt)).trans
          ((eLpNorm_mono_measure _ (Measure.restrict_mono hKV le_rfl)).trans (hbound t ht0 htr))
  exact ⟨g, hwd⟩

/-- Differentiated weak equation `∫_V ⟪∇d, w.fluxDeriv (∇h) (∇φ)⟫ = 0` for a directional
derivative `d = ∂_e h` on `V ⊂⊂ Ω`, proved by passing the difference-quotient identity to the
limit via Nirenberg's `L²` bound and test-function approximation. -/
private lemma integral_inner_fluxDeriv_eq_zero_of_isWeakSol {E ι : Type*} [Fintype ι]
    [Nonempty ι] [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E}
    [m.IsAddHaarMeasure]
    {Ω V : Opens E} (w : RadialEllipticWeight) {h : W1p m Ω 2} (hh : w.IsWeakSol h)
    (hVc : IsCompact (closure (V : Set E))) (hVΩ : closure (V : Set E) ⊆ (Ω : Set E))
    (b : OrthonormalBasis ι ℝ E) {e : E} (he : ‖e‖ = 1)
    (d : W1p m V 2) (g : ι → Lp ℝ 2 (m.restrict (V : Set E)))
    (hd_grad : (W1p.gradient d : E → E) =ᵐ[m.restrict (V : Set E)] fun x ↦ ∑ j : ι, g j x • b j)
    (hg_wd : ∀ j : ι, HasWeakLineDerivOn m V (fun x ↦ ⟪W1p.gradient h x, b j⟫_ℝ) (g j) e)
    (φ : 𝓓(V, ℝ)) :
    ∫ x in (V : Set E), ⟪W1p.gradient d x, w.fluxDeriv (W1p.gradient h x) (∇ (φ : E → ℝ) x)⟫_ℝ ∂m =
      0 := by
  have hV_sub : (V : Set E) ⊆ (Ω : Set E) := subset_closure.trans hVΩ
  obtain ⟨C, hC0, r, hr, h2r, hbound⟩ := exists_nirenberg_bound_of_isWeakSol w hh hVc hVΩ e he
  have hts : Tendsto (fun m : ℕ ↦ r / (m + 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hG_ext : MemLp ((Ω : Set E).indicator (W1p.gradient h : E → E)) 2 m :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr
      (Lp.memLp (W1p.gradient h))
  have htr_L2 : Tendsto (fun k : ℕ ↦
      eLpNorm (fun x ↦ (Ω : Set E).indicator (W1p.gradient h) (x + (r / (k + 2 : ℝ)) • e) -
        (Ω : Set E).indicator (W1p.gradient h) x) 2 m) atTop (𝓝 0) :=
    (hG_ext.tendsto_eLpNorm_comp_add_sub (by simp)).comp
      (by simpa [zero_smul] using hts.smul_const e)
  have htr_meas : TendstoInMeasure m
      (fun (k : ℕ) x ↦ (Ω : Set E).indicator (W1p.gradient h) (x + (r / (k + 2 : ℝ)) • e))
      atTop ((Ω : Set E).indicator (W1p.gradient h)) :=
    tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num) htr_L2
  obtain ⟨ns, hns_mono, hns_ae⟩ := htr_meas.exists_seq_tendsto_ae
  let tSeq : ℕ → ℝ := fun k ↦ r / (ns k + 2 : ℝ)
  have htSeq_pos : ∀ k, 0 < tSeq k := fun k ↦ div_pos hr (by positivity)
  have htSeq_lt : ∀ k, |tSeq k| < r := fun k ↦ by
    rw [abs_of_pos (htSeq_pos k)]; exact div_lt_self hr (by norm_cast; omega)
  have htSeq_tendsto : Tendsto tSeq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hts.comp hns_mono.tendsto_atTop) (Eventually.of_forall fun k ↦ (htSeq_pos k).ne')
  have hVt : ∀ k, MapsTo (· + tSeq k • e) (V : Set E) (Ω : Set E) := fun k x hx ↦
    h2r (mem_cthickening_of_dist_le (x + tSeq k • e) x (2 * r) (closure (V : Set E))
      (subset_closure hx) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one]
        linarith [htSeq_lt k]))
  have hgrad_ae_V : ∀ᵐ x ∂m.restrict (V : Set E),
      Tendsto (fun k ↦ W1p.gradient h (x + tSeq k • e)) atTop (𝓝 (W1p.gradient h x)) := by
    filter_upwards [ae_restrict_of_ae hns_ae, ae_restrict_mem V.isOpen.measurableSet] with x hx hxV
    rw [indicator_of_mem (hV_sub hxV)] at hx
    refine hx.congr fun k ↦ indicator_of_mem (hVt k hxV) _
  let Qm : ℕ → E → E := fun k x ↦ (tSeq k)⁻¹ • (W1p.gradient h (x + tSeq k • e) - W1p.gradient h x)
  let Bm : ℕ → E → E := fun k x ↦
    w.avgFluxDeriv (W1p.gradient h x) (W1p.gradient h (x + tSeq k • e)) (∇ (φ : E → ℝ) x)
  let B0 : E → E := fun x ↦ w.fluxDeriv (W1p.gradient h x) (∇ (φ : E → ℝ) x)
  have hφg_cont : Continuous (fun x ↦ ∇ (φ : E → ℝ) x) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hφg_mem : MemLp (fun x ↦ ∇ (φ : E → ℝ) x) 2 (m.restrict (V : Set E)) :=
    (Lp.memLp (gradientTestFunctionLp (mu := m) 2 φ)).ae_eq
      (gradientTestFunctionLp_apply_ae (mu := m) 2 φ)
  have h2_meas : AEStronglyMeasurable (fun x ↦ W1p.gradient h x) (m.restrict (V : Set E)) :=
    (Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure (Measure.restrict_mono hV_sub le_rfl)
  have hB0_mem : MemLp B0 2 (m.restrict (V : Set E)) := by
    have hmeas : AEStronglyMeasurable B0 (m.restrict (V : Set E)) :=
      w.continuous_fluxDeriv_apply.comp_aestronglyMeasurable
        (h2_meas.prodMk hφg_cont.aestronglyMeasurable)
    refine (hφg_mem.norm.const_mul ((1 + w.θHi) * w.cHi)).mono' hmeas
      (Eventually.of_forall fun x ↦ w.norm_fluxDeriv_apply_le_const _ _)
  have hBm_mem : ∀ k, MemLp (Bm k) 2 (m.restrict (V : Set E)) := fun k ↦ by
    have h1 := ((Lp.memLp (W1p.gradient h)).comp_add_right_restrict_of_mapsTo
      (hVt k)).aestronglyMeasurable
    have hmeas : AEStronglyMeasurable (Bm k) (m.restrict (V : Set E)) :=
      w.continuous_avgFluxDeriv.comp_aestronglyMeasurable
        (h2_meas.prodMk (h1.prodMk hφg_cont.aestronglyMeasurable))
    refine (hφg_mem.norm.const_mul ((1 + w.θHi) * w.cHi)).mono' hmeas
      (Eventually.of_forall fun x ↦ w.norm_avgFluxDeriv_le _ _ _)
  have hQm_zero : ∀ k, ∫ x in (V : Set E), ⟪Qm k x, Bm k x⟫_ℝ ∂m = 0 := fun k ↦ by
    let vφ : W1p0 m V 2 := ⟨W1p.ofTestFunctionₗ m V 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    have hvS : ∀ᵐ x ∂m.restrict (V : Set E), x ∉ tsupport (φ : E → ℝ) →
        W1p.value (vφ : W1p m V 2) x = 0 := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with x hx hxS
      rw [hx]; exact image_eq_zero_of_notMem_tsupport hxS
    have hvgS : ∀ᵐ x ∂m.restrict (V : Set E), x ∉ tsupport (φ : E → ℝ) →
        W1p.gradient (vφ : W1p m V 2) x = 0 := by
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := m) 2 φ] with x hx hxS
      change W1p.gradient (W1p.ofTestFunctionₗ m V 2 φ) x = 0
      rw [W1p.gradient_ofTestFunctionₗ, hx]
      have h0 : fderiv ℝ (φ : E → ℝ) x = 0 := by
        have hev : (φ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hxS)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        rw [hev.fderiv_eq, fderiv_const_apply]
      rw [_root_.gradient, h0, map_zero]
    have hSΩ : cthickening r (tsupport (φ : E → ℝ)) ⊆ (Ω : Set E) :=
      (cthickening_mono (by linarith) _).trans
        ((cthickening_subset_of_subset _ (φ.tsupport_subset.trans subset_closure)).trans h2r)
    have ht0 := w.integral_flux_diffQuot_eq_zero hh hV_sub he (htSeq_lt k)
      φ.hasCompactSupport hSΩ vφ hvS hvgS
    rw [← ht0]
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := m) 2 φ] with x hx
    change ⟪Qm k x, Bm k x⟫_ℝ =
      ⟪(tSeq k)⁻¹ • (w.flux (W1p.gradient h (x + tSeq k • e)) - w.flux (W1p.gradient h x)),
        W1p.gradient (W1p.ofTestFunctionₗ m V 2 φ) x⟫_ℝ
    rw [W1p.gradient_ofTestFunctionₗ, hx]
    simp only [Qm, Bm, inner_smul_left, RCLike.conj_to_real]
    rw [w.inner_flux_sub_eq_avgFluxDeriv]
  have hBm_L2 : Tendsto (fun k ↦ ∫ x in (V : Set E), ‖Bm k x - B0 x‖ ^ 2 ∂m) atTop (𝓝 0) := by
    have hdom : Integrable (fun x ↦ (2 * (1 + w.θHi) * w.cHi * ‖∇ (φ : E → ℝ) x‖) ^ 2)
        (m.restrict (V : Set E)) := by
      have heq : (fun x ↦ (2 * (1 + w.θHi) * w.cHi * ‖∇ (φ : E → ℝ) x‖) ^ 2) =
          fun x ↦ (2 * (1 + w.θHi) * w.cHi) ^ 2 * ‖∇ (φ : E → ℝ) x‖ ^ 2 := funext fun _ ↦ by ring
      rw [heq]; exact hφg_mem.norm.integrable_sq.const_mul _
    have hlim0 := tendsto_integral_of_dominated_convergence
      (F := fun k x ↦ ‖Bm k x - B0 x‖ ^ 2) (f := fun _ ↦ (0 : ℝ))
      (fun x ↦ (2 * (1 + w.θHi) * w.cHi * ‖∇ (φ : E → ℝ) x‖) ^ 2)
      (fun k ↦ ((hBm_mem k).sub hB0_mem).aestronglyMeasurable.norm.pow 2) hdom
      (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := w.norm_avgFluxDeriv_le (W1p.gradient h x) (W1p.gradient h (x + tSeq k • e))
          (∇ (φ : E → ℝ) x)
        have h2 := w.norm_fluxDeriv_apply_le_const (W1p.gradient h x) (∇ (φ : E → ℝ) x)
        have h3 : ‖Bm k x - B0 x‖ ≤ 2 * (1 + w.θHi) * w.cHi * ‖∇ (φ : E → ℝ) x‖ := by
          linarith [norm_sub_le (Bm k x) (B0 x)]
        exact pow_le_pow_left₀ (norm_nonneg _) h3 2)
      (by
        filter_upwards [hgrad_ae_V] with x hx
        have ht := (w.tendsto_avgFluxDeriv (W1p.gradient h x) (∇ (φ : E → ℝ) x) hx).sub
          (tendsto_const_nhds (x := B0 x))
        have ht2 := (ht.norm.pow 2)
        simpa only [Bm, B0, sub_self, norm_zero, zero_pow two_ne_zero] using ht2)
    simpa using hlim0
  suffices hzero : ∀ ε > 0, |∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x⟫_ℝ ∂m| < ε by
    by_contra hne; exact absurd (hzero _ (abs_pos.mpr hne)) (lt_irrefl _)
  intro ε hε
  have hQm_mem : ∀ k, MemLp (Qm k) 2 (m.restrict (V : Set E)) := fun k ↦ by
    have h1 := (Lp.memLp (W1p.gradient h)).comp_add_right_restrict_of_mapsTo (hVt k)
    have h2 := (Lp.memLp (W1p.gradient h)).mono_measure (Measure.restrict_mono hV_sub le_rfl)
    exact (h1.sub h2).const_smul (tSeq k)⁻¹
  have hQm_norm : ∀ k, ‖(hQm_mem k).toLp (Qm k)‖ ≤ C := fun k ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hQm_mem k).coeFn_toLp]
    have h1 := hbound (tSeq k) (htSeq_pos k).ne' (htSeq_lt k)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans (by rw [ENNReal.toReal_ofReal hC0])
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  set M_err : ℝ := (C + ‖W1p.gradient d‖ + 1) * (Fintype.card ι : ℝ)
  have hMerr : 0 < M_err := by positivity
  have hψ_ex : ∀ j : ι, ∃ ψ : 𝓓(V, ℝ),
      ‖testFunctionLp (mu := m) 2 ψ - ((innerSL ℝ (b j)).comp_memLp' hB0_mem).toLp _‖ <
        ε / (3 * M_err) := fun j ↦
    exists_testFunction_dist_lt_L2 _ (by positivity)
  choose ψ hψ_dist using hψ_ex
  have hcoord_lim : ∀ j : ι,
      Tendsto (fun k ↦ ∫ x in (V : Set E), ⟪Qm k x, b j⟫_ℝ * (ψ j : E → ℝ) x ∂m) atTop
        (𝓝 (∫ x in (V : Set E), g j x * (ψ j : E → ℝ) x ∂m)) := fun j ↦ by
    have hloc : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient h x, b j⟫_ℝ) (V : Set E) m :=
      (((W1p.hasWeakFDerivOn h).hasWeakLineDerivOn (b j)).locallyIntegrableOn_deriv.mono_set
        hV_sub).congr (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
    have hl := (integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hloc (ψ j) e).comp
      htSeq_tendsto
    have htarget : -∫ x, lineDeriv ℝ (ψ j : E → ℝ) x e * ⟪W1p.gradient h x, b j⟫_ℝ ∂m =
        ∫ x in (V : Set E), g j x * (ψ j : E → ℝ) x ∂m := by
      have hwd := (hg_wd j).integral_lineDeriv_smul_eq_neg_integral_smul (ψ j)
      simp only [smul_eq_mul] at hwd
      rw [hwd, neg_neg, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx ((ψ j).tsupport_subset hmem))]]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
    rw [htarget] at hl
    refine hl.congr fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport (fun hmem ↦ hx ((ψ j).tsupport_subset hmem))]]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Qm, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  let Ψ : E → E := fun x ↦ ∑ j : ι, (ψ j : E → ℝ) x • b j
  have hψ_mem : ∀ j, MemLp (fun x ↦ (ψ j : E → ℝ) x) 2 (m.restrict (V : Set E)) := fun j ↦
    (Lp.memLp (testFunctionLp (mu := m) 2 (ψ j))).ae_eq
      (testFunctionLp_apply_ae (mu := m) 2 (ψ j))
  have hΨ_mem : MemLp Ψ 2 (m.restrict (V : Set E)) :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_const_two (hψ_mem j) (b j)
  have hΨ_lim : Tendsto (fun k ↦ ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m) atTop
      (𝓝 (∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m)) := by
    have hsum_lim := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ ↦ hcoord_lim j
    have h1 : ∀ k, ∑ j : ι, ∫ x in (V : Set E), ⟪Qm k x, b j⟫_ℝ * (ψ j : E → ℝ) x ∂m =
        ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m := fun k ↦ by
      rw [← integral_finsetSum _ fun j _ ↦ ?_]
      · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        simp only [Ψ, inner_sum, inner_smul_right, mul_comm]
      · have hq := ((innerSL ℝ (b j)).comp_memLp' (hQm_mem k)).ae_eq
          (Eventually.of_forall fun x ↦ by
            rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
        exact (hq.integrable_mul (hψ_mem j)).congr (Eventually.of_forall fun _ ↦ rfl)
    have h2 : ∑ j : ι, ∫ x in (V : Set E), g j x * (ψ j : E → ℝ) x ∂m =
        ∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m := by
      have hint : ∀ j ∈ (Finset.univ : Finset ι),
          Integrable (fun x ↦ g j x * (ψ j : E → ℝ) x) (m.restrict (V : Set E)) := fun j _ ↦
        ((Lp.memLp (g j)).integrable_mul (hψ_mem j)).congr (Eventually.of_forall fun _ ↦ rfl)
      rw [← integral_finsetSum _ hint]
      refine integral_congr_ae (hd_grad.mono fun x hx ↦ ?_)
      dsimp only; rw [hx]
      simp only [Ψ, inner_sum, sum_inner, inner_smul_right, real_inner_smul_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [b.orthonormal.2 hij])
        (fun hj ↦ absurd (Finset.mem_univ j) hj), real_inner_self_eq_norm_sq, b.orthonormal.1 j,
        one_pow, mul_one, mul_comm]
    simpa only [h1, h2] using hsum_lim
  have hΨ_B0_norm : ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ <
      ε / (3 * (C + ‖W1p.gradient d‖ + 1)) := by
    let term : ι → Lp E 2 (m.restrict (V : Set E)) :=
      fun j ↦ (memLp_smul_const_two ((hψ_mem j).sub ((innerSL ℝ (b j)).comp_memLp' hB0_mem))
        (b j)).toLp _
    have hsum_eq : (hΨ_mem.sub hB0_mem).toLp (Ψ - B0) = ∑ j : ι, term j := by
      apply Lp.ext
      have hfin := Lp.coeFn_finsetSum (Finset.univ : Finset ι) term
      have hall : ∀ᵐ x ∂m.restrict (V : Set E), ∀ j : ι,
          term j x = ((ψ j : E → ℝ) x - ⟪b j, B0 x⟫_ℝ) • b j :=
        ae_all_iff.mpr fun j ↦
          (memLp_smul_const_two ((hψ_mem j).sub ((innerSL ℝ (b j)).comp_memLp' hB0_mem))
            (b j)).coeFn_toLp.mono fun x hx ↦ by
            simpa [term, Pi.sub_apply, Function.comp_apply, innerSL_apply_apply] using hx
      filter_upwards [(hΨ_mem.sub hB0_mem).coeFn_toLp, hfin, hall] with x hx hfs hj
      rw [hx, hfs, Finset.sum_apply, Pi.sub_apply]
      have hdecomp : B0 x = ∑ j : ι, ⟪b j, B0 x⟫_ℝ • b j := by
        simpa [real_inner_comm] using (b.sum_repr' (B0 x)).symm
      calc Ψ x - B0 x
          = (∑ j : ι, (ψ j : E → ℝ) x • b j) - (∑ j : ι, ⟪b j, B0 x⟫_ℝ • b j) := by rw [← hdecomp]
        _ = ∑ j : ι, ((ψ j : E → ℝ) x - ⟪b j, B0 x⟫_ℝ) • b j := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (sub_smul _ _ _).symm
        _ = ∑ j : ι, term j x := Finset.sum_congr rfl fun j _ ↦ (hj j).symm
    have hterm_norm : ∀ j : ι, ‖term j‖ < ε / (3 * M_err) := fun j ↦ by
      have heq_n : ‖term j‖ =
          ‖testFunctionLp (mu := m) 2 (ψ j) -
            ((innerSL ℝ (b j)).comp_memLp' hB0_mem).toLp _‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        congr 1
        refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
        filter_upwards [(memLp_smul_const_two
            ((hψ_mem j).sub ((innerSL ℝ (b j)).comp_memLp' hB0_mem)) (b j)).coeFn_toLp,
          Lp.coeFn_sub (testFunctionLp (mu := m) 2 (ψ j))
            (((innerSL ℝ (b j)).comp_memLp' hB0_mem).toLp _),
          testFunctionLp_apply_ae (mu := m) 2 (ψ j),
          ((innerSL ℝ (b j)).comp_memLp' hB0_mem).coeFn_toLp] with x h1 h2 h3 h4
        change ‖(memLp_smul_const_two
            ((hψ_mem j).sub ((innerSL ℝ (b j)).comp_memLp' hB0_mem)) (b j)).toLp _ x‖ = _
        rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, norm_smul, b.orthonormal.1 j, mul_one]
      rw [heq_n]; exact hψ_dist j
    rw [hsum_eq]
    calc ‖∑ j : ι, term j‖
        ≤ ∑ j : ι, ‖term j‖ := norm_sum_le _ _
      _ < ∑ _j : ι, (ε / (3 * M_err)) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ hterm_norm j
      _ = (Fintype.card ι : ℝ) * (ε / (3 * M_err)) := by simp
      _ = ε / (3 * (C + ‖W1p.gradient d‖ + 1)) := by
          dsimp only [M_err]; field_simp [hcard.ne']
  have hBm_ev : ∀ᶠ k in atTop,
      |∫ x in (V : Set E), ⟪Qm k x, B0 x - Bm k x⟫_ℝ ∂m| < ε / 3 := by
    have hsqrt : Tendsto (fun k ↦ C * Real.sqrt (∫ x in (V : Set E), ‖Bm k x - B0 x‖ ^ 2 ∂m))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul ((Real.continuous_sqrt.tendsto 0).comp hBm_L2)
    filter_upwards [hsqrt.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))] with k hk
    have hsub := hB0_mem.sub (hBm_mem k)
    have h1 : |∫ x in (V : Set E), ⟪Qm k x, B0 x - Bm k x⟫_ℝ ∂m| ≤
        ‖(hQm_mem k).toLp (Qm k)‖ * ‖hsub.toLp (B0 - Bm k)‖ :=
      abs_integral_inner_le (hQm_mem k) hsub
    have hnorm_eq : ‖hsub.toLp (B0 - Bm k)‖ =
        Real.sqrt (∫ x in (V : Set E), ‖Bm k x - B0 x‖ ^ 2 ∂m) := by
      have hsq : ∫ x in (V : Set E), ‖hsub.toLp (B0 - Bm k) x‖ ^ 2 ∂m =
          ‖hsub.toLp (B0 - Bm k)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        exact (real_inner_self_eq_norm_sq _).symm
      have hcongr : ∫ x in (V : Set E), ‖hsub.toLp (B0 - Bm k) x‖ ^ 2 ∂m =
          ∫ x in (V : Set E), ‖Bm k x - B0 x‖ ^ 2 ∂m :=
        integral_congr_ae (hsub.coeFn_toLp.mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.sub_apply, norm_sub_rev])
      rw [← hcongr, hsq, Real.sqrt_sq (norm_nonneg _)]
    have h2 : ‖(hQm_mem k).toLp (Qm k)‖ * ‖hsub.toLp (B0 - Bm k)‖ ≤
        C * Real.sqrt (∫ x in (V : Set E), ‖Bm k x - B0 x‖ ^ 2 ∂m) := by
      rw [hnorm_eq]; exact mul_le_mul_of_nonneg_right (hQm_norm k) (Real.sqrt_nonneg _)
    linarith
  have hΨ_ev : ∀ᶠ k in atTop,
      |∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m -
        ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m| < ε / 3 := by
    have hlim := Metric.tendsto_atTop.mp hΨ_lim (ε / 3) (by positivity)
    filter_upwards [Filter.eventually_atTop.mpr hlim] with k hk
    rw [Real.dist_eq, abs_sub_comm] at hk
    exact hk
  obtain ⟨k, hk1, hk2⟩ := (hBm_ev.and hΨ_ev).exists
  have hdecomp : ∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x⟫_ℝ ∂m =
      (∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m) +
      (∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m -
        ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m) +
      (∫ x in (V : Set E), ⟪Qm k x, Ψ x - B0 x⟫_ℝ ∂m) +
      (∫ x in (V : Set E), ⟪Qm k x, B0 x - Bm k x⟫_ℝ ∂m) := by
    have hi1 := memLp_two_integrable_inner (Lp.memLp (W1p.gradient d)) (hB0_mem.sub hΨ_mem)
    have hi2 := memLp_two_integrable_inner (Lp.memLp (W1p.gradient d)) hΨ_mem
    have hi3 := memLp_two_integrable_inner (hQm_mem k) hΨ_mem
    have hi4 := memLp_two_integrable_inner (hQm_mem k) (hΨ_mem.sub hB0_mem)
    have hi5 := memLp_two_integrable_inner (hQm_mem k) (hB0_mem.sub (hBm_mem k))
    simp only [Pi.sub_apply] at hi1 hi4 hi5
    have hL : (∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m) +
        (∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m) =
        ∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x⟫_ℝ ∂m := by
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [inner_sub_right]; ring
    have hR : (∫ x in (V : Set E), ⟪Qm k x, Ψ x - B0 x⟫_ℝ ∂m) +
        (∫ x in (V : Set E), ⟪Qm k x, B0 x - Bm k x⟫_ℝ ∂m) =
        ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m := by
      rw [← integral_add hi4 hi5]
      have hcomb : (fun x ↦ ⟪Qm k x, Ψ x - B0 x⟫_ℝ + ⟪Qm k x, B0 x - Bm k x⟫_ℝ) =
          fun x ↦ ⟪Qm k x, Ψ x⟫_ℝ - ⟪Qm k x, Bm k x⟫_ℝ := funext fun x ↦ by
        rw [inner_sub_right, inner_sub_right]; ring
      rw [hcomb, integral_sub hi3 (memLp_two_integrable_inner (hQm_mem k) (hBm_mem k)),
        hQm_zero k, sub_zero]
    linarith
  have hnorm_rev : ‖(hB0_mem.sub hΨ_mem).toLp (B0 - Ψ)‖ =
      ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [(hB0_mem.sub hΨ_mem).coeFn_toLp, (hΨ_mem.sub hB0_mem).coeFn_toLp] with x h1 h2
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, norm_sub_rev]
  have hA : |∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m| ≤
      ‖W1p.gradient d‖ * ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ := by
    simpa [hnorm_rev] using abs_integral_inner_le (Lp.memLp (W1p.gradient d)) (hB0_mem.sub hΨ_mem)
  have hC : |∫ x in (V : Set E), ⟪Qm k x, Ψ x - B0 x⟫_ℝ ∂m| ≤
      C * ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ :=
    (abs_integral_inner_le (hQm_mem k) (hΨ_mem.sub hB0_mem)).trans
      (mul_le_mul_of_nonneg_right (hQm_norm k) (norm_nonneg _))
  have hAC : |∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m| +
      |∫ x in (V : Set E), ⟪Qm k x, Ψ x - B0 x⟫_ℝ ∂m| < ε / 3 := by
    have hsum : (‖W1p.gradient d‖ + C) * ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ ≤
        (C + ‖W1p.gradient d‖ + 1) * ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have hlt : (C + ‖W1p.gradient d‖ + 1) * ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖ < ε / 3 := by
      have hpos : 0 < C + ‖W1p.gradient d‖ + 1 := by positivity
      calc (C + ‖W1p.gradient d‖ + 1) * ‖(hΨ_mem.sub hB0_mem).toLp (Ψ - B0)‖
          < (C + ‖W1p.gradient d‖ + 1) * (ε / (3 * (C + ‖W1p.gradient d‖ + 1))) :=
            mul_lt_mul_of_pos_left hΨ_B0_norm hpos
        _ = ε / 3 := by field_simp [hpos.ne']
    linarith
  rw [hdecomp]
  linarith [abs_add_le
    ((∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m) +
      (∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m -
        ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m) +
      (∫ x in (V : Set E), ⟪Qm k x, Ψ x - B0 x⟫_ℝ ∂m))
    (∫ x in (V : Set E), ⟪Qm k x, B0 x - Bm k x⟫_ℝ ∂m),
    abs_add_le
    ((∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m) +
      (∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m -
        ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m))
    (∫ x in (V : Set E), ⟪Qm k x, Ψ x - B0 x⟫_ℝ ∂m),
    abs_add_le
    (∫ x in (V : Set E), ⟪W1p.gradient d x, B0 x - Ψ x⟫_ℝ ∂m)
    (∫ x in (V : Set E), ⟪W1p.gradient d x, Ψ x⟫_ℝ ∂m -
      ∫ x in (V : Set E), ⟪Qm k x, Ψ x⟫_ℝ ∂m)]

/-- Differentiated weak linear elliptic equation on `V ⊂⊂ Ω` for each partial derivative `∂_k h`. -/
private lemma exists_partial_sol_of_isWeakSol (w : RadialEllipticWeight)
    {h : W1p volume Ω 2} (hh : w.IsWeakSol h)
    {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (k : Fin (n + 1)) :
    ∃ d : W1p volume V 2,
      W1p.value d =ᵐ[volume.restrict (V : Set _)]
        (fun x ↦ ⟪W1p.gradient h x, EuclideanSpace.basisFun (Fin (n + 1)) ℝ k⟫_ℝ) ∧
      HasWeakLineDerivOn volume V (W1p.value h) (W1p.value d)
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k) ∧
      ∀ v : W1p0 volume V 2,
        energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 d (v : W1p volume V 2) = 0 := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have hV_sub : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := subset_closure.trans hVΩ
  have hg_ex : ∀ j : Fin (n + 1), ∃ g : Lp ℝ 2 (volume.restrict (V : Set _)),
      HasWeakLineDerivOn volume V (fun x ↦ ⟪W1p.gradient h x, b j⟫_ℝ) g (b k) :=
    fun j ↦ exists_weakLineDeriv_grad_coord w hh hVc hVΩ (b k) (b j)
      (b.orthonormal.1 k) (b.orthonormal.1 j)
  choose g hg_wd using hg_ex
  have hval_mem : MemLp (fun x ↦ ⟪W1p.gradient h x, b k⟫_ℝ) 2 (volume.restrict (V : Set _)) :=
    ((innerSL ℝ (b k)).comp_memLp' ((Lp.memLp (W1p.gradient h)).mono_measure
      (Measure.restrict_mono hV_sub le_rfl))).ae_eq
      (Eventually.of_forall fun x ↦ by
        rw [Function.comp_apply, innerSL_apply_apply, real_inner_comm])
  have hgrad_mem : MemLp (fun x ↦ ∑ j : Fin (n + 1), g j x • b j) 2
      (volume.restrict (V : Set _)) :=
    memLp_finsetSum Finset.univ fun j _ ↦ memLp_smul_const_two (Lp.memLp (g j)) (b j)
  have hwd_d : HasWeakFDerivOn volume V (hval_mem.toLp _)
      (fun x ↦ innerSL ℝ (hgrad_mem.toLp _ x)) := by
    have hwd_raw : HasWeakFDerivOn volume V (fun x ↦ ⟪W1p.gradient h x, b k⟫_ℝ)
        (fun x ↦ innerSL ℝ (∑ j : Fin (n + 1), g j x • b j)) := by
      have hloc_k : LocallyIntegrableOn (fun x ↦ ⟪W1p.gradient h x, b k⟫_ℝ) (V : Set _) volume :=
        (((W1p.hasWeakFDerivOn h).hasWeakLineDerivOn (b k)).locallyIntegrableOn_deriv.mono_set
          hV_sub).congr (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
      refine b.toBasis.hasWeakFDerivOn_of_forall hloc_k fun j ↦ ?_
      have hcoeff : ∀ x, innerSL ℝ (∑ i : Fin (n + 1), g i x • b i) (b j) = g j x := fun x ↦ by
        simp [innerSL_apply_apply, b.inner_eq_ite]
      simp only [OrthonormalBasis.coe_toBasis, hcoeff]
      have h1 : HasWeakLineDerivOn volume V (W1p.value h)
          (fun x ↦ ⟪W1p.gradient h x, b j⟫_ℝ) (b j) :=
        (((W1p.hasWeakFDerivOn h).mono hV_sub).hasWeakLineDerivOn (b j)).congr_ae_deriv
          (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
      have h2 : HasWeakLineDerivOn volume V (W1p.value h)
          (fun x ↦ ⟪W1p.gradient h x, b k⟫_ℝ) (b k) :=
        (((W1p.hasWeakFDerivOn h).mono hV_sub).hasWeakLineDerivOn (b k)).congr_ae_deriv
          (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])
      exact h1.comm (hg_wd j) h2
    exact (hwd_raw.congr_ae hval_mem.coeFn_toLp.symm).congr_ae_deriv
      (hgrad_mem.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  let d : W1p volume V 2 := W1p.mk (hval_mem.toLp _) (hgrad_mem.toLp _) hwd_d
  have hd_val : W1p.value d =ᵐ[volume.restrict (V : Set _)]
      fun x ↦ ⟪W1p.gradient h x, b k⟫_ℝ := by
    rw [W1p.value_mk]; exact hval_mem.coeFn_toLp
  have hd_grad :
      (W1p.gradient d : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)]
      fun x ↦ ∑ j : Fin (n + 1), g j x • b j := by
    rw [W1p.gradient_mk]; exact hgrad_mem.coeFn_toLp
  have hd_wd : HasWeakLineDerivOn volume V (W1p.value h) (W1p.value d) (b k) :=
    ((((W1p.hasWeakFDerivOn h).mono hV_sub).hasWeakLineDerivOn (b k)).congr_ae_deriv
      (Eventually.of_forall fun x ↦ by simp [innerSL_apply_apply])).congr_ae_deriv hd_val.symm
  have ha_meas : AEStronglyMeasurable (fun x ↦ w.diffMatrix (W1p.gradient h x))
      (volume.restrict (V : Set _)) :=
    (continuous_diffMatrix w).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure
        (Measure.restrict_mono hV_sub le_rfl))
  have huell := w.uniformlyEllipticOn_diffMatrix (V : Set _) (W1p.gradient h)
  have hcoeff : MemLp (fun x ↦ energyIntegrand (w.diffMatrix (W1p.gradient h x)) 0 0) ⊤
      (volume.restrict (V : Set _)) :=
    memLp_energyIntegrand_of_bounds (beta := 0) (gamma := 0)
      (mul_nonneg w.one_add_θ_hi_pos.le w.c_hi_pos.le) ha_meas
      aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx η ξ ↦ ((uniformlyEllipticOn_iff.mp huell).2.2 hx).2 η ξ)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  refine ⟨d, hd_val, hd_wd, ?_⟩
  have heqv : (∀ v : W1p0 volume V 2,
      energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 d (v : W1p volume V 2) = 0) ↔
      ∀ v : W1p0 volume V 2,
        energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) (fun _ ↦ 0) (fun _ ↦ 0) d
          (v : W1p volume V 2) =
          ∫ x in (V : Set _), (0 : Lp ℝ 2 (volume.restrict (V : Set _))) x *
            W1p.value (v : W1p volume V 2) x := by
    refine forall_congr' fun v ↦ ?_
    have h0 : ∫ x in (V : Set _), (0 : Lp ℝ 2 (volume.restrict (V : Set _))) x *
        W1p.value (v : W1p volume V 2) x = 0 := by
      refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
      filter_upwards
        [Lp.coeFn_zero ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))] with x hx
      rw [hx]; simp
    rw [h0]; rfl
  rw [heqv, forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff 0 d]
  intro φ
  have h0rhs : ∫ x in (V : Set _), (0 : Lp ℝ 2 (volume.restrict (V : Set _))) x * (φ : _ → ℝ) x =
      0 := by
    refine (integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards
      [Lp.coeFn_zero ℝ 2 (volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))] with x hx
    rw [hx]; simp
  rw [h0rhs]
  change energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 d
    (W1p.ofTestFunctionₗ volume V 2 φ) = 0
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hLHS_eq : ∫ x in (V : Set _),
        matrixBilinearForm (w.diffMatrix (W1p.gradient h x))
          (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) (W1p.gradient d x) =
      ∫ x in (V : Set _),
        ⟪W1p.gradient d x, w.fluxDeriv (W1p.gradient h x) (∇ (φ : _ → ℝ) x)⟫_ℝ := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx, w.matrixBilinearForm_diffMatrix,
      w.inner_fluxDeriv_symm, real_inner_comm]
  rw [hLHS_eq]
  exact integral_inner_fluxDeriv_eq_zero_of_isWeakSol w hh hVc hVΩ b (b.orthonormal.1 k)
    d g hd_grad hg_wd φ

/-- Halving the Hölder exponent on a closed ball `closedBall x₀ R`. -/
private lemma holderOnWith_half_exp {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {C α : ℝ≥0} {f : E → F} {x₀ : E} {R : ℝ} (hR : 0 ≤ R)
    (hf : HolderOnWith C α f (closedBall x₀ R)) :
    HolderOnWith (C * (2 * R).toNNReal ^ ((α / 2 : ℝ≥0) : ℝ)) (α / 2) f (closedBall x₀ R) := by
  intro x hx y hy
  have hxy_d : dist x y ≤ 2 * R := by
    calc dist x y ≤ dist x x₀ + dist x₀ y := dist_triangle x x₀ y
      _ = dist x x₀ + dist y x₀ := by rw [dist_comm x₀ y]
      _ ≤ R + R := add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hy)
      _ = 2 * R := by ring
  have hxy_e : edist x y ≤ ((2 * R).toNNReal : ℝ≥0∞) := by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
    exact ENNReal.ofReal_le_ofReal hxy_d
  have hadd : (α : ℝ) = ((α / 2 : ℝ≥0) : ℝ) + ((α / 2 : ℝ≥0) : ℝ) := by
    push_cast; ring
  calc edist (f x) (f y)
      ≤ (C : ℝ≥0∞) * edist x y ^ (α : ℝ) := hf x hx y hy
    _ = (C : ℝ≥0∞) * (edist x y ^ ((α / 2 : ℝ≥0) : ℝ) * edist x y ^ ((α / 2 : ℝ≥0) : ℝ)) := by
        rw [hadd, ENNReal.rpow_add_of_nonneg _ _ (NNReal.coe_nonneg _)
          (NNReal.coe_nonneg _)]
    _ ≤ (C : ℝ≥0∞) * (((2 * R).toNNReal : ℝ≥0∞) ^ ((α / 2 : ℝ≥0) : ℝ) *
          edist x y ^ ((α / 2 : ℝ≥0) : ℝ)) := by
        gcongr
    _ = ((C * (2 * R).toNNReal ^ ((α / 2 : ℝ≥0) : ℝ) : ℝ≥0) : ℝ≥0∞) *
          edist x y ^ ((α / 2 : ℝ≥0) : ℝ) := by
        rw [ENNReal.coe_mul, ENNReal.coe_rpow_of_nonneg _ (NNReal.coe_nonneg _), mul_assoc]

/-- Composition of `matrixBilinearForm ∘ w.diffMatrix` with a `β`-Hölder map on a compact set. -/
private lemma holderOnWith_matrixBilinearForm_diffMatrix_comp (w : RadialEllipticWeight)
    {K : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hK : IsCompact K)
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))} {KG β : ℝ≥0}
    (hβ : 0 < β) (hG : HolderOnWith KG β G K) :
    ∃ Ka : ℝ≥0, HolderOnWith Ka β (fun x ↦ matrixBilinearForm (w.diffMatrix (G x))) K := by
  have hG_cpt : IsCompact (G '' K) := hK.image_of_continuousOn (hG.continuousOn hβ)
  obtain ⟨RG, hRG⟩ := hG_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
  let Afun : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    fun ξ ↦ matrixBilinearForm (w.diffMatrix ξ)
  have hA_cd : ContDiff ℝ ∞ Afun := w.contDiff_matrixBilinearForm_diffMatrix
  obtain ⟨L, hL⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) RG).exists_bound_of_continuousOn
      ((hA_cd.continuous_fderiv (by simp)).norm).continuousOn
  have hA_lip : LipschitzOnWith L.toNNReal Afun (closedBall 0 RG) := by
    refine (convex_closedBall 0 RG).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun ξ _ ↦ (hA_cd.differentiable (by simp) ξ)) fun ξ hξ ↦ ?_
    have h1 := hL ξ hξ
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ (le_trans (norm_nonneg _) h1)]; exact h1)
  refine ⟨L.toNNReal * KG, ?_⟩
  have hcomp := (holderOnWith_one.mpr hA_lip).comp hG fun x hx ↦ hRG ⟨x, hx, rfl⟩
  simpa [one_mul, Real.rpow_one, Function.comp_def, Afun] using hcomp

/-- De Giorgi `C^β` representative `G =ᵐ ∇h` on `closedBall x₀ (2 * ρ) ⊆ V` with `0 < β < 1`. -/
private lemma exists_holderOnWith_grad_ae_eq (w : RadialEllipticWeight)
    {h : W1p volume Ω 2} {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ} (hρ : 0 < ρ)
    (hVΩ : (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ (Ω : Set _))
    (hKV : closedBall x₀ (2 * ρ) ⊆ (V : Set _))
    (d : Fin (n + 1) → W1p volume V 2)
    (hd_val : ∀ k, W1p.value (d k) =ᵐ[volume.restrict (V : Set _)]
      fun x ↦ ⟪W1p.gradient h x, EuclideanSpace.basisFun (Fin (n + 1)) ℝ k⟫_ℝ)
    (hd_eq : ∀ k (v : W1p0 volume V 2),
      energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 (d k) (v : W1p volume V 2) = 0) :
    ∃ (β KG : ℝ≥0) (G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      0 < β ∧ β < 1 ∧ HolderOnWith KG β G (closedBall x₀ (2 * ρ)) ∧
      (W1p.gradient h : _ → EuclideanSpace ℝ (Fin (n + 1))) =ᵐ[volume.restrict (V : Set _)] G := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall x₀ (2 * ρ)
  obtain ⟨α, hα_pos, hα_le1, hDG⟩ := exists_holderOnWith_preciseRepresentative_of_isCompact
    (ι := Fin (n + 1)) (mu := volume) (lam := (1 - w.θLo) * w.cLo) (Lam := (1 + w.θHi) * w.cHi)
  have ha_meas : AEStronglyMeasurable (fun x ↦ w.diffMatrix (W1p.gradient h x))
      (volume.restrict (V : Set _)) :=
    (continuous_diffMatrix w).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable (W1p.gradient h)).mono_measure (Measure.restrict_mono hVΩ le_rfl))
  have hhol_k : ∀ k : Fin (n + 1), ∃ Ck : ℝ≥0,
      HolderOnWith Ck α (preciseRepresentative volume (W1p.value (d k))) K := fun k ↦
    hDG (w.uniformlyEllipticOn_diffMatrix (V : Set _) (W1p.gradient h)) ha_meas (hd_eq k)
      (isCompact_closedBall x₀ (2 * ρ)) hKV
  choose Ck hCk using hhol_k
  set β : ℝ≥0 := α / 2
  have hβ_pos : 0 < β := half_pos hα_pos
  have hβ_lt1 : β < 1 := by
    have : (β : ℝ) < 1 := by
      have h1 : (α : ℝ) ≤ 1 := hα_le1
      have h2 : (β : ℝ) = (α : ℝ) / 2 := by simp [β]
      linarith
    exact_mod_cast this
  let Ck' : Fin (n + 1) → ℝ≥0 := fun k ↦ Ck k * (2 * (2 * ρ)).toNNReal ^ (β : ℝ)
  have hCk' : ∀ k, HolderOnWith (Ck' k) β (preciseRepresentative volume (W1p.value (d k))) K :=
    fun k ↦ holderOnWith_half_exp (by positivity) (hCk k)
  let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun x ↦ ∑ k : Fin (n + 1), preciseRepresentative volume (W1p.value (d k)) x • b k
  set KG : ℝ≥0 := ∑ k : Fin (n + 1), Ck' k
  have hG_hol : HolderOnWith KG β G K := by
    intro x hx y hy
    rw [edist_dist, edist_dist]
    have hdist : dist (G x) (G y) ≤ (KG : ℝ) * dist x y ^ (β : ℝ) := by
      rw [dist_eq_norm]
      have hsub : G x - G y = ∑ k : Fin (n + 1),
          (preciseRepresentative volume (W1p.value (d k)) x -
            preciseRepresentative volume (W1p.value (d k)) y) • b k := by
        simp only [G, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ (sub_smul _ _ _).symm
      rw [hsub]
      calc ‖∑ k : Fin (n + 1),
            (preciseRepresentative volume (W1p.value (d k)) x -
              preciseRepresentative volume (W1p.value (d k)) y) • b k‖
          ≤ ∑ k : Fin (n + 1),
            ‖(preciseRepresentative volume (W1p.value (d k)) x -
              preciseRepresentative volume (W1p.value (d k)) y) • b k‖ := norm_sum_le _ _
        _ = ∑ k : Fin (n + 1),
            dist (preciseRepresentative volume (W1p.value (d k)) x)
              (preciseRepresentative volume (W1p.value (d k)) y) :=
            Finset.sum_congr rfl fun k _ ↦ by
              rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 k, mul_one, Real.dist_eq]
        _ ≤ ∑ k : Fin (n + 1), (Ck' k : ℝ) * dist x y ^ (β : ℝ) :=
            Finset.sum_le_sum fun k _ ↦ (hCk' k).dist_le hx hy
        _ = (KG : ℝ) * dist x y ^ (β : ℝ) := by
            rw [← Finset.sum_mul]; push_cast [KG]; rfl
    calc ENNReal.ofReal (dist (G x) (G y))
        ≤ ENNReal.ofReal ((KG : ℝ) * dist x y ^ (β : ℝ)) := ENNReal.ofReal_le_ofReal hdist
      _ = (KG : ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ (β : ℝ) := by
          rw [ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _)]
  have hG_ae : (W1p.gradient h : _ → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (V : Set _)] G := by
    have hall : ∀ᵐ x ∂volume.restrict (V : Set _), ∀ k : Fin (n + 1),
        preciseRepresentative volume (W1p.value (d k)) x = ⟪W1p.gradient h x, b k⟫_ℝ :=
      ae_all_iff.mpr fun k ↦
        (ae_eq_restrict_preciseRepresentative V.isOpen
          ((W1p.hasWeakFDerivOn (d k)).locallyIntegrableOn)).symm.trans (hd_val k)
    filter_upwards [hall] with x hx
    have hsum : G x = ∑ k : Fin (n + 1), ⟪W1p.gradient h x, b k⟫_ℝ • b k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hx k]
    rw [hsum]
    simp_rw [real_inner_comm]
    exact (b.sum_repr' (W1p.gradient h x)).symm
  exact ⟨β, KG, G, hβ_pos, hβ_lt1, hG_hol, hG_ae⟩

/-- From continuity of the precise representative of `∇dk` on `S ⊆ V`, extract a `C¹(S)`
representative `gk` serving as the weak `e`-derivative of `h` on `S`. -/
private lemma exists_contDiffOn_one_of_continuousOn_preciseRep {E : Type*} [MeasurableSpace E]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {m : Measure E} [m.IsAddHaarMeasure] {Ω V S : Opens E}
    {h : W1p m Ω 2} {dk : W1p m V 2} {e : E}
    (hdk_wd : HasWeakLineDerivOn m V (W1p.value h) (W1p.value dk) e)
    (hSV : (S : Set E) ⊆ (V : Set E))
    (hPc : ContinuousOn (preciseRepresentative m (W1p.gradient dk : E → E)) (S : Set E)) :
    ∃ gk : E → ℝ, ContDiffOn ℝ 1 gk (S : Set E) ∧ HasWeakLineDerivOn m S (W1p.value h) gk e := by
  have hdP : (W1p.gradient dk : E → E) =ᵐ[m.restrict (S : Set E)]
      preciseRepresentative m (W1p.gradient dk : E → E) :=
    ae_restrict_of_ae_restrict_of_subset hSV
      (ae_eq_restrict_preciseRepresentative V.isOpen (W1p.locallyIntegrableOn_gradient dk))
  have hweak : HasWeakFDerivOn m S (W1p.value dk)
      (fun x ↦ innerSL ℝ (preciseRepresentative m (W1p.gradient dk : E → E) x)) :=
    ((W1p.hasWeakFDerivOn dk).mono hSV).congr_ae_deriv (hdP.fun_comp (innerSL ℝ))
  obtain ⟨gk, hgk, hdgk, -⟩ := hweak.exists_contDiffOn_one_ae_eq
    ((innerSL ℝ).continuous.comp_continuousOn hPc)
  exact ⟨gk, hgk, (hdk_wd.mono hSV).congr_ae_deriv hdgk⟩

/-- Replace `W1p.gradient h` by an a.e.-equal representative `G` inside the test-function
formulation of `energyFormH1 (w.diffMatrix ∘ ·) 0 0 dk = 0`. -/
private lemma energyFormH1_diffMatrix_congr_ae (w : RadialEllipticWeight)
    {h : W1p volume Ω 2} {V : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hG_ae : (W1p.gradient h : _ → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))] G)
    {dk : W1p volume V 2}
    (hdk_eq : ∀ v : W1p0 volume V 2,
      energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 dk (v : W1p volume V 2) = 0)
    (φ : 𝓓(V, ℝ)) :
    energyFormH1 (fun x ↦ w.diffMatrix (G x)) 0 0 dk (W1p.ofTestFunctionₗ volume V 2 φ) =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))), ∇ (φ : _ → ℝ) x⟫_ℝ := by
  have h0 : ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ⟪(0 : EuclideanSpace ℝ (Fin (n + 1))), ∇ (φ : _ → ℝ) x⟫_ℝ = 0 := by simp
  rw [h0, energyFormH1_zero_zero_eq_setIntegral]
  have hcongr : ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        matrixBilinearForm (w.diffMatrix (G x))
          (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) (W1p.gradient dk x) =
      ∫ x in (V : Set (EuclideanSpace ℝ (Fin (n + 1)))),
        matrixBilinearForm (w.diffMatrix (W1p.gradient h x))
          (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x) (W1p.gradient dk x) :=
    integral_congr_ae (hG_ae.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr, ← energyFormH1_zero_zero_eq_setIntegral]
  exact hdk_eq ⟨W1p.ofTestFunctionₗ volume V 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩

/-- Divergence-form Schauder `C¹` regularity on `S ⊂⊂ V` for one partial derivative `d = ∂_k h`. -/
private lemma exists_contDiffOn_one_partial_of_holder (w : RadialEllipticWeight)
    {h : W1p volume Ω 2} {V S : Opens (EuclideanSpace ℝ (Fin (n + 1)))}
    {G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {Ka β : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ) (hβ_pos : 0 < β) (hβ_lt1 : β < 1)
    (hSV : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (hS_thick : thickening ρ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (ha_hol : HolderOnWith Ka β (fun x ↦ matrixBilinearForm (w.diffMatrix (G x)))
      (thickening ρ (S : Set (EuclideanSpace ℝ (Fin (n + 1))))))
    (hG_ae : (W1p.gradient h : _ → EuclideanSpace ℝ (Fin (n + 1)))
      =ᵐ[volume.restrict (V : Set (EuclideanSpace ℝ (Fin (n + 1))))] G)
    (k : Fin (n + 1)) (dk : W1p volume V 2)
    (hdk_wd : HasWeakLineDerivOn volume V (W1p.value h) (W1p.value dk)
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k))
    (hdk_eq : ∀ v : W1p0 volume V 2,
      energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 dk (v : W1p volume V 2) = 0) :
    ∃ gk : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 1 gk (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      HasWeakLineDerivOn volume S (W1p.value h) gk
        (EuclideanSpace.basisFun (Fin (n + 1)) ℝ k) := by
  obtain ⟨_, _, hSch⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := n) hβ_pos hβ_lt1 (lam := (1 - w.θLo) * w.cLo) (Lam := (1 + w.θHi) * w.cHi)
      (M := (Ka : ℝ) * ρ ^ (β : ℝ))
  have hzero_hol : HolderOnWith 0 β (fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))))
      (thickening ρ (S : Set (EuclideanSpace ℝ (Fin (n + 1))))) := fun _ _ _ _ ↦ by simp
  have huell := w.uniformlyEllipticOn_diffMatrix (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) G
  have hgrad_hol := hSch (Omega := V) (u := dk) (a := fun x ↦ w.diffMatrix (G x))
    (G := fun _ ↦ 0) (Ka := Ka) (KG := 0) (S := (S : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (R := ρ) huell ha_hol hzero_hol le_rfl (energyFormH1_diffMatrix_congr_ae w hG_ae hdk_eq)
    hρ hS_thick
  exact exists_contDiffOn_one_of_continuousOn_preciseRep (m := volume) hdk_wd hSV
    (hgrad_hol.continuousOn hβ_pos)

/-- Local interior `C²` regularity on a ball `ball x₀ ρ` with `closedBall x₀ (4 * ρ) ⊆ Ω`. -/
private lemma exists_contDiffOn_two_ball_of_isWeakSol (w : RadialEllipticWeight)
    {h : W1p volume Ω 2} (hh : w.IsWeakSol h)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : closedBall x₀ (4 * ρ) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 g (ball x₀ ρ) ∧
      W1p.value h =ᵐ[volume.restrict (ball x₀ ρ)] g := by
  let b := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  let V : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ (3 * ρ), isOpen_ball⟩
  let S : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball x₀ ρ, isOpen_ball⟩
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := closedBall x₀ (2 * ρ)
  have hV_cl : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ closedBall x₀ (3 * ρ) :=
    closure_ball_subset_closedBall
  have hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    (isCompact_closedBall x₀ (3 * ρ)).of_isClosed_subset isClosed_closure hV_cl
  have hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hV_cl.trans ((closedBall_subset_closedBall (by linarith)).trans hball)
  have hKV : K ⊆ (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) := closedBall_subset_ball (by linarith)
  have hSV : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin (n + 1)))) := ball_subset_ball (by linarith)
  have hS_thick : thickening ρ (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ K :=
    (Metric.thickening_ball x₀ ρ ρ).trans ((ball_subset_closedBall).trans
      (closedBall_subset_closedBall (by linarith)))
  have hpart : ∀ k : Fin (n + 1), ∃ d : W1p volume V 2,
      W1p.value d =ᵐ[volume.restrict (V : Set _)] (fun x ↦ ⟪W1p.gradient h x, b k⟫_ℝ) ∧
      HasWeakLineDerivOn volume V (W1p.value h) (W1p.value d) (b k) ∧
      ∀ v : W1p0 volume V 2,
        energyFormH1 (fun x ↦ w.diffMatrix (W1p.gradient h x)) 0 0 d (v : W1p volume V 2) = 0 :=
    fun k ↦ exists_partial_sol_of_isWeakSol w hh hVc hVΩ k
  choose d hd_val hd_wd hd_eq using hpart
  obtain ⟨β, KG, G, hβ_pos, hβ_lt1, hG_hol, hG_ae⟩ :=
    exists_holderOnWith_grad_ae_eq w hρ (subset_closure.trans hVΩ) hKV d hd_val hd_eq
  obtain ⟨Ka, ha_hol⟩ := holderOnWith_matrixBilinearForm_diffMatrix_comp w
    (isCompact_closedBall x₀ (2 * ρ)) hβ_pos hG_hol
  have hfirst : ∀ k : Fin (n + 1), ∃ gk : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 1 gk (S : Set _) ∧ HasWeakLineDerivOn volume S (W1p.value h) gk (b k) :=
    fun k ↦ exists_contDiffOn_one_partial_of_holder w hρ hβ_pos hβ_lt1 hSV
      (hS_thick.trans hKV) (ha_hol.mono hS_thick) hG_ae k (d k) (hd_wd k) (hd_eq k)
  choose g hg hdg using hfirst
  have hSO : (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hSV.trans (subset_closure.trans hVΩ)
  obtain ⟨hD, huD⟩ := contDiffOn_sum_innerSL_and_hasWeakFDerivOn hg
    ((W1p.hasWeakFDerivOn h).locallyIntegrableOn.mono_set hSO) hdg
  obtain ⟨g_loc, hg_loc, hug, -⟩ := huD.exists_contDiffOn_succ_ae_eq (n := 1) hD
  exact ⟨g_loc, by exact_mod_cast hg_loc, hug⟩

/-- **Interior `C²` regularity for regularized radial elliptic weak solutions.**
Every weak `W^{1,2}(Ω)` solution `h` of `-div (w.flux (∇h)) = 0` on an open set `Ω ⊆ ℝ^{n+1}`
admits a classical `C²(Ω)` representative `hcl` agreeing a.e. with `h` and with `∇hcl =ᵐ ∇h`. -/
theorem RadialEllipticWeight.exists_contDiffOn_two_of_isWeakSol (w : RadialEllipticWeight)
    {h : W1p volume Ω 2} (hh : w.IsWeakSol h) :
    ∃ hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 hcl Ω ∧
      W1p.value h =ᵐ[volume.restrict (Ω : Set _)] hcl ∧
      (W1p.gradient h : _ → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (Ω : Set _)] fun x ↦ ∇ hcl x := by
  have hreg : ∃ hcl : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 hcl Ω ∧ W1p.value h =ᵐ[volume.restrict (Ω : Set _)] hcl := by
    refine TauCeti.exists_contDiffOn_ae_eq_of_locally fun x hx ↦ ?_
    obtain ⟨r, hr, hrΩ⟩ := nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds hx)
    have h4 : closedBall x (4 * (r / 4)) ⊆ (Ω : Set _) := by
      rwa [show 4 * (r / 4) = r by ring]
    obtain ⟨g, hg, hug⟩ := exists_contDiffOn_two_ball_of_isWeakSol w hh (by positivity) h4
    exact ⟨ball x (r / 4), ball_mem_nhds x (by positivity), g, hg, hug⟩
  obtain ⟨hcl, hhcl_cd, hhcl_val⟩ := hreg
  have hwd1 : HasWeakFDerivOn volume Ω hcl (fun x ↦ innerSL ℝ (W1p.gradient h x)) :=
    (W1p.hasWeakFDerivOn h).congr_ae hhcl_val
  have hwd2 : HasWeakFDerivOn volume Ω hcl (fun x ↦ innerSL ℝ (∇ hcl x)) :=
    hasWeakFDerivOn_gradient_of_contDiffOn (hhcl_cd.of_le (by norm_num))
  have hae_sl := hwd1.ae_eq hwd2
  refine ⟨hcl, hhcl_cd, hhcl_val, hae_sl.mono fun x hx ↦ ?_⟩
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).injective hx

end InteriorC2

end TauCeti.PDE

end

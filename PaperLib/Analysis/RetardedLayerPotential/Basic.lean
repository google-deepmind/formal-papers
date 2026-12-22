module

public import PaperLib.Analysis.RetardedLayerPotential.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Connected.PathConnected
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Regular Exterior Domains, Euclidean Balls, and Weakly Singular Newtonian Integrals in `ℝ³`

Standard Lean axioms geometric and potential-theoretic foundations for three-dimensional Lipschitz,
`C²`, and
`C^∞` exterior domains, Euclidean ball benchmarks, positive finite two-dimensional Hausdorff
boundary area, and weak singularity integrability and strict positivity of Newtonian single-layer
boundary integrals.

## Main declarations

* `Set.IsContDiffDomain.isLipschitzDomain`: smooth-to-Lipschitz domain inclusion (`1 ≤ n`).
* `TauCeti.isContDiffDomain_ball_three`, `TauCeti.isContDiffDomain_two_ball_three`,
  `TauCeti.isLipschitzDomain_ball_three`, `TauCeti.isPathConnected_compl_closedBall_three`,
  `TauCeti.isConnected_compl_closure_ball_three`,
  `TauCeti.euclideanHausdorffMeasure_frontier_ball_three`: smooth/Lipschitz regularity, exterior
  connectedness, and `4 * π * a ^ 2` surface area of Euclidean balls in `ℝ³`.
* `TauCeti.euclideanHausdorffMeasure_frontier_pos_and_lt_top`: positive finite `μHE[2]` boundary
  area on nonempty bounded Lipschitz domains in `ℝ³`.
* `TauCeti.integrableOn_inv_norm_closedBall_fin_two`,
  `TauCeti.setIntegral_inv_norm_closedBall_fin_two`,
  `TauCeti.integral_inv_norm_closedBall_fin_two_le`,
  `TauCeti.euclideanHausdorffMeasure_two_singleton`,
  `TauCeti.integrableOn_newtonianKernel_frontier`,
  `TauCeti.newtonianBoundaryIntegral_frontier_pos`: polar `L¹` integrability and exact `2 * π * r`
  evaluation for `‖y‖⁻¹` on two-dimensional closed balls, singleton nullity of `μHE[2]` in `ℝ³`,
  and `L¹(frontier D, μHE[2])` integrability and strict positivity of `newtonianBoundaryIntegral`
  across `ℝ³` (both on and off `frontier D`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Set

section ContDiffToLipschitz

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every `C^n` domain with `1 ≤ n` (in particular every `C²` domain and every `C^∞` domain) is a
Lipschitz domain modeled on the same tangential space `E`. -/
theorem IsContDiffDomain.isLipschitzDomain {n : WithTop ℕ∞} {Ω : Set F}
    (h : Ω.IsContDiffDomain n E) (hn : (1 : WithTop ℕ∞) ≤ n) :
    Ω.IsLipschitzDomain E := by
  have h₁ : Ω.IsContDiffDomain 1 E := h.mono hn
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith]
  intro x₀ hx₀
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ :=
    (Set.isContDiffDomain_iff.mp h₁).2 x₀ hx₀
  have hnorm : ‖fderiv ℝ φ 0‖₊ < (1 : ℝ≥0) := by simp [hdφ]
  obtain ⟨ψ, b', _, _, _, hchart⟩ :=
    TauCeti.exists_isLipschitzChartWith_of_contDiffAt ha hb hφ0 hφ hnorm hgraph
  exact ⟨1, (Set.isLipschitzDomainAtWith_iff Ω 1 x₀).mpr ⟨e, ψ, a, b', hex, hchart⟩⟩

end ContDiffToLipschitz

end Set

namespace TauCeti

/-! ### Smooth-to-Lipschitz hierarchy, Euclidean balls, and weakly singular Newtonian integrals -/

section DomainsAndNewtonian

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private def splitThreeEquiv : E3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × E2) where
  toLinearEquiv :=
    { toFun := fun x ↦ WithLp.toLp 2 (x 0, !₂[x 1, x 2])
      invFun := fun p ↦ !₂[p.fst, p.snd 0, p.snd 1]
      map_add' := fun _ _ ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> [simp; ext i]; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> [simp; ext i]; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ by
        apply WithLp.ofLp_injective; apply Prod.ext <;> [rfl; ext i]; fin_cases i <;> rfl }
  norm_map' := fun _ ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Fin.sum_univ_two, add_assoc]

private lemma isContDiffDomain_ball_model {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : WithLp 2 (ℝ × E)) {r : ℝ} (hr : 0 < r) :
    (ball c r).IsContDiffDomain ∞ E := by
  refine Set.isContDiffDomain_iff.mpr ⟨isOpen_ball, fun x hx ↦ ?_⟩
  have hxc : ‖c - x‖ = r := by
    rw [← dist_eq_norm, dist_comm]
    exact frontier_ball_subset_sphere hx
  set u : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  set v : WithLp 2 (ℝ × E) := r⁻¹ • (c - x)
  have hu : ‖u‖ = 1 := by simp [u]
  have hv : ‖v‖ = ‖u‖ := by
    rw [hu, norm_smul, hxc, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_cancel₀ hr.ne']
  set R := (ℝ ∙ (v - u))ᗮ.reflection
  have hRu : R u = v := by
    rw [← Submodule.reflection_sub hv, Submodule.reflection_reflection]
  let e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.vaddConst ℝ x).symm.trans R.toAffineIsometryEquiv
  have he : ∀ z, e.symm z - c = R (z - r • u) := by
    intro z
    have hsymm : e.symm z = R z + x := by
      rw [e.symm_apply_eq]
      simp [e, AffineIsometryEquiv.coe_trans, R, Submodule.reflection_reflection]
    rw [hsymm, map_sub, map_smul, hRu, smul_inv_smul₀ hr.ne']
    abel
  refine ⟨e, fun y ↦ r - √(r ^ 2 - ‖y‖ ^ 2), r, r, by simp [e], hr, hr, by simp [hr.le],
    contDiffAt_const.sub ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt
      (by simp [hr.ne'])), ?_, fun z hz ↦ ?_⟩
  · simpa using ((hasFDerivAt_sqrt_sub_norm_sq (x := (0 : E)) (a := r ^ 2)
      (by simp [hr.ne'])).const_sub r).fderiv
  · rw [mem_normalCylinder] at hz
    have hpos : 0 ≤ r - z.fst := by linarith [hz.2.1]
    have hsq : ‖z - r • u‖ ^ 2 = (z.fst - r) ^ 2 + ‖z.snd‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [u, Real.norm_eq_abs, sq_abs]
    rw [mem_ball, dist_eq_norm, he, LinearIsometryEquiv.norm_map, sub_lt_comm,
      Real.lt_sqrt hpos, ← sq_lt_sq₀ (norm_nonneg _) hr.le, hsq]
    constructor <;> intro h <;> nlinarith

/-- Every open ball `ball y₀ a` (`a > 0`) in `ℝ³` is a smooth (`C^∞`) domain modeled on `ℝ²`. -/
theorem isContDiffDomain_ball_three (y₀ : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a) :
    (ball y₀ a).IsContDiffDomain ∞ (EuclideanSpace ℝ (Fin 2)) := by
  have hmodel := isContDiffDomain_ball_model (splitThreeEquiv y₀) ha
  have himg : splitThreeEquiv.symm.toAffineIsometryEquiv '' ball (splitThreeEquiv y₀) a =
      ball y₀ a := by
    simp
  simpa only [himg] using
    hmodel.image_affineIsometryEquiv splitThreeEquiv.symm.toAffineIsometryEquiv

/-- Every open ball `ball y₀ a` (`a > 0`) in `ℝ³` is a `C²` domain modeled on `ℝ²`. -/
theorem isContDiffDomain_two_ball_three (y₀ : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a) :
    (ball y₀ a).IsContDiffDomain 2 (EuclideanSpace ℝ (Fin 2)) :=
  (isContDiffDomain_ball_three y₀ ha).mono (WithTop.coe_le_coe.mpr le_top)

/-- Every open ball `ball y₀ a` (`a > 0`) in `ℝ³` is a Lipschitz domain modeled on `ℝ²`. -/
theorem isLipschitzDomain_ball_three (y₀ : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a) :
    (ball y₀ a).IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) :=
  (isContDiffDomain_ball_three y₀ ha).isLipschitzDomain (WithTop.coe_le_coe.mpr le_top)

/-- For every `y₀ ∈ ℝ³` and `a ≥ 0`, the strict exterior `(closedBall y₀ a)ᶜ` is path-connected. -/
theorem isPathConnected_compl_closedBall_three (y₀ : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 ≤ a) :
    IsPathConnected (closedBall y₀ a)ᶜ := by
  have hrank : 1 < Module.rank ℝ E3 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hsph : IsPathConnected (sphere (0 : E3) 1) :=
    isPathConnected_sphere hrank 0 zero_le_one
  have hIoi : IsPathConnected (Ioi a) :=
    (convex_Ioi a).isPathConnected ⟨a + 1, by simp⟩
  convert (hsph.prod hIoi).image (f := fun p : E3 × ℝ ↦ y₀ + p.2 • p.1) (by fun_prop)
  ext x
  simp only [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le, mem_image, mem_prod,
    mem_sphere_zero_iff_norm, mem_Ioi, Prod.exists]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · have hpos : 0 < ‖x - y₀‖ := ha.trans_lt hx
    refine ⟨‖x - y₀‖⁻¹ • (x - y₀), ‖x - y₀‖, ⟨?_, hx⟩, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_sub_cancel]
  · rintro ⟨u, r, ⟨hu, hr⟩, rfl⟩
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (ha.trans hr.le)]
    exact hr

/-- For every `y₀ ∈ ℝ³` and `a > 0`, the exterior `(closure (ball y₀ a))ᶜ` is connected. -/
theorem isConnected_compl_closure_ball_three (y₀ : EuclideanSpace ℝ (Fin 3)) {a : ℝ} (ha : 0 < a) :
    IsConnected (closure (ball y₀ a))ᶜ := by
  rw [closure_ball y₀ ha.ne']
  exact (isPathConnected_compl_closedBall_three y₀ ha.le).isConnected

/-- Two-dimensional Euclidean Hausdorff surface area of `frontier (ball y₀ a)` in `ℝ³` equals
`4 * π * a ^ 2` for `a > 0`. -/
theorem euclideanHausdorffMeasure_frontier_ball_three (y₀ : EuclideanSpace ℝ (Fin 3)) {a : ℝ}
    (ha : 0 < a) :
    μHE[2] (frontier (ball y₀ a)) = ENNReal.ofReal (4 * Real.pi * a ^ 2) := by
  have hsph := euclideanHausdorffMeasure_sphere (E := E3) y₀ ha
  rw [finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_three] at hsph
  simp only [Nat.add_one_sub_one, Nat.cast_ofNat, one_pow, ENNReal.ofReal_one, one_mul] at hsph
  rw [frontier_ball y₀ ha.ne', hsph, ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_ofNat 3,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- On any nonempty bounded Lipschitz domain `D ⊂ ℝ³`, `frontier D` has strictly positive and
finite two-dimensional Euclidean Hausdorff measure: `0 < μHE[2] (frontier D) < ⊤`. -/
theorem euclideanHausdorffMeasure_frontier_pos_and_lt_top
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2))) :
    0 < μHE[2] (frontier D) ∧ μHE[2] (frontier D) < ⊤ := by
  classical
  obtain ⟨_, x₀, hx₀⟩ :=
    isCompact_and_nonempty_frontier_of_nonempty_isBounded hD_ne hD_lip.isOpen hD_bdd
  have hfinrank : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  constructor
  · obtain ⟨L₀, hAt₀⟩ :=
      Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hD_lip x₀ hx₀
    obtain ⟨e₀, φ₀, a₀, b₀, hex₀, hchart₀⟩ := (Set.isLipschitzDomainAtWith_iff D L₀ x₀).mp hAt₀
    obtain ⟨b', _, hchart', hlt⟩ := hchart₀.exists_mono_radii_two_mul_lt
    have ha₀ := ((Set.isLipschitzChartWith_iff ..).mp hchart').1
    have hb' := ((Set.isLipschitzChartWith_iff ..).mp hchart').2.1
    have hball_sub : ball (0 : E2) b' ⊆ normalGraphEmbedding φ₀ ⁻¹' normalCylinder a₀ b' := by
      intro z hz
      rw [mem_ball_zero_iff] at hz
      have hlip_z : |φ₀ z| ≤ (L₀ : ℝ) * b' := by
        have hd := hchart'.lipschitzWith.dist_le_mul z 0
        rw [hchart'.apply_zero, Real.dist_eq, sub_zero, dist_zero_right] at hd
        exact hd.trans (mul_le_mul_of_nonneg_left hz.le (NNReal.coe_nonneg L₀))
      have habs : |φ₀ z| < a₀ := by linarith [NNReal.coe_nonneg L₀]
      rw [abs_lt] at habs
      rw [mem_preimage, mem_normalCylinder, normalGraphEmbedding_fst, normalGraphEmbedding_snd]
      exact ⟨habs.1, habs.2, hz⟩
    have hpos_ball : 0 < volume (ball (0 : E2) b') := measure_ball_pos volume 0 hb'
    have hle1 : volume (ball (0 : E2) b') ≤
        volume (normalGraphEmbedding φ₀ ⁻¹' normalCylinder a₀ b') := measure_mono hball_sub
    have hle2 := hchart'.volume_le_euclideanHausdorffMeasure_frontier_inter
    rw [hfinrank] at hle2
    exact ((hpos_ball.trans_le hle1).trans_le hle2).trans_le (measure_mono inter_subset_left)
  · simpa [finrank_euclideanSpace_fin] using
      hD_lip.euclideanHausdorffMeasure_frontier_lt_top hD_bdd

private lemma integrableOn_and_integral_inv_norm_ball_fin_two {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun z : E2 ↦ ‖z‖⁻¹) (ball 0 b) volume ∧
      (∫ z in ball (0 : E2) b, ‖z‖⁻¹) = 2 * Real.pi * b := by
  have hint : IntegrableOn (fun z : E2 ↦ ‖z‖⁻¹) (ball 0 b) volume := by
    rw [integrableOn_fun_norm_addHaar (μ := volume) (f := fun r : ℝ ↦ r⁻¹),
      finrank_euclideanSpace_fin]
    exact (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).congr_fun
      (fun r hr ↦ by
        change (1 : ℝ) = r ^ 1 * r⁻¹
        rw [pow_one]
        exact (mul_inv_cancel₀ hr.1.ne').symm)
      measurableSet_Ioo
  refine ⟨hint, ?_⟩
  have hind : (∫ z in ball (0 : E2) b, ‖z‖⁻¹) =
      ∫ z : E2, (Iio b).indicator (fun r : ℝ ↦ r⁻¹) ‖z‖ := by
    rw [← integral_indicator isOpen_ball.measurableSet]
    congr 1
    ext z
    by_cases hz : ‖z‖ < b <;> simp [mem_ball, dist_zero_right, hz]
  rw [hind, integral_fun_norm_addHaar (μ := volume), finrank_euclideanSpace_fin,
    show (volume : Measure E2).real (ball 0 1) = Real.pi by
      simp [Measure.real, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_ofReal Real.pi_pos.le],
    setIntegral_congr_fun measurableSet_Ioi (g := (Ioo 0 b).indicator (fun _ : ℝ ↦ (1 : ℝ)))
      fun r hr ↦ by
        by_cases hrb : r < b
        · rw [indicator_of_mem (mem_Iio.mpr hrb), indicator_of_mem (mem_Ioo.mpr ⟨hr, hrb⟩)]
          change r ^ 1 * r⁻¹ = 1
          rw [pow_one]
          exact mul_inv_cancel₀ hr.ne'
        · rw [indicator_of_notMem (by simp [hrb]),
            indicator_of_notMem (fun h ↦ hrb (mem_Ioo.mp h).2), smul_zero],
    setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr Ioo_subset_Ioi_self]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hb.le]
  ring

private lemma lintegral_inv_norm_ball_fin_two {b : ℝ} (hb : 0 < b) :
    ∫⁻ z in ball (0 : E2) b, ENNReal.ofReal ‖z‖⁻¹ = ENNReal.ofReal (2 * Real.pi * b) := by
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_inv_norm_ball_fin_two hb
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _)), hval]

/-- The weakly singular two-dimensional radial kernel `y ↦ ‖y‖⁻¹` is Lebesgue-integrable on every
closed ball `closedBall (0 : EuclideanSpace ℝ (Fin 2)) r`. -/
theorem integrableOn_inv_norm_closedBall_fin_two (r : ℝ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖⁻¹) (closedBall 0 r) volume := by
  have hb : 0 < max 1 (r + 1) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine (integrableOn_and_integral_inv_norm_ball_fin_two hb).1.mono_set fun y hy ↦ ?_
  rw [mem_closedBall_zero_iff] at hy
  rw [mem_ball_zero_iff]
  linarith [le_max_right 1 (r + 1)]

/-- Exact polar-coordinate evaluation of the two-dimensional weakly singular integral: for `0 ≤ r`,
`∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ‖y‖⁻¹ = 2 * π * r`. -/
theorem setIntegral_inv_norm_closedBall_fin_two {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ‖y‖⁻¹) = 2 * Real.pi * r := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [closedBall_zero]
  · have hae : (ball (0 : E2) r : Set E2) =ᵐ[volume] closedBall 0 r :=
      ae_eq_of_subset_of_measure_ge ball_subset_closedBall
        (by rw [InnerProductSpace.volume_closedBall, InnerProductSpace.volume_ball])
        isOpen_ball.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne
    rw [← setIntegral_congr_set hae, (integrableOn_and_integral_inv_norm_ball_fin_two hr_pos).2]

/-- Polar-coordinate bound on the two-dimensional weakly singular integral: for `0 ≤ r`,
`∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ‖y‖⁻¹ ≤ 2 * π * r`. -/
theorem integral_inv_norm_closedBall_fin_two_le {r : ℝ} (hr : 0 ≤ r) :
    (∫ y in closedBall (0 : EuclideanSpace ℝ (Fin 2)) r, ‖y‖⁻¹) ≤ 2 * Real.pi * r :=
  (setIntegral_inv_norm_closedBall_fin_two hr).le

/-- Weak singularity integrability: on any nonempty bounded Lipschitz domain `D ⊂ ℝ³`, the
Newtonian single-layer kernel `y ↦ (4 * π * ‖x - y‖)⁻¹` is `μHE[2]`-integrable on `frontier D` for
every point `x ∈ ℝ³` (both off and on `frontier D`). -/
theorem integrableOn_newtonianKernel_frontier
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    IntegrableOn (fun y ↦ (4 * Real.pi * ‖x - y‖)⁻¹) (frontier D) μHE[2] := by
  have hfin := (euclideanHausdorffMeasure_frontier_pos_and_lt_top hD_ne hD_bdd hD_lip).2
  have hne := (isCompact_and_nonempty_frontier_of_nonempty_isBounded hD_ne hD_lip.isOpen hD_bdd).2
  have hmeas : Measurable fun y : E3 ↦ (4 * Real.pi * ‖x - y‖)⁻¹ :=
    (continuous_const.mul
      (continuous_norm.comp (continuous_const.sub continuous_id))).measurable.inv
  by_cases hx : x ∈ frontier D
  · obtain ⟨L, hAt⟩ :=
      Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.mp hD_lip x hx
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff D L x).mp hAt
    let U : Set E3 := e ⁻¹' normalCylinder a b
    have hU_open : IsOpen U := (isOpen_normalCylinder a b).preimage e.continuous
    have hxU : x ∈ U := by
      have ha := ((Set.isLipschitzChartWith_iff ..).mp hchart).1
      have hb := ((Set.isLipschitzChartWith_iff ..).mp hchart).2.1
      simpa [U, hex] using zero_mem_normalCylinder (E := E2) ha hb
    rw [← inter_union_sdiff (frontier D) U]
    refine IntegrableOn.union ?_ ?_
    · refine ⟨hmeas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ by positivity)]
      have hb_pos := ((Set.isLipschitzChartWith_iff ..).mp hchart).2.1
      let g : E2 → ℝ≥0∞ := (ball 0 b).indicator fun z ↦ ENNReal.ofReal ((4 * Real.pi * ‖z‖)⁻¹)
      have hg_meas : Measurable g :=
        ((continuous_const.mul continuous_norm).measurable.inv.ennreal_ofReal).indicator
          measurableSet_ball
      have hpt : ∀ y ∈ frontier D ∩ U,
          ENNReal.ofReal ((4 * Real.pi * ‖x - y‖)⁻¹) ≤ g (e y).snd := by
        intro y ⟨hyF, hyU⟩
        have hy_ball : (e y).snd ∈ ball (0 : E2) b := by
          have hz := mem_normalCylinder.mp hyU
          simpa [mem_ball, dist_zero_right] using hz.2.2
        rw [show g (e y).snd = ENNReal.ofReal ((4 * Real.pi * ‖(e y).snd‖)⁻¹) from
          indicator_of_mem hy_ball _]
        by_cases hzero : (e y).snd = 0
        · have hf : (e y).fst = φ (e y).snd :=
            hchart.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hyF hyU
          have hfst0 : (e y).fst = 0 := by rw [hf, hzero, hchart.apply_zero]
          have hey : e y = 0 := norm_eq_zero.mp <| by
            have hsq := WithLp.prod_norm_sq_eq_of_L2 (e y)
            rw [hfst0, hzero, norm_zero, norm_zero] at hsq
            nlinarith [norm_nonneg (e y)]
          have hyx : y = x := e.injective (hey.trans hex.symm)
          subst hyx
          simp [hzero]
        · have hsnd_pos : 0 < ‖(e y).snd‖ := norm_pos_iff.mpr hzero
          have hnorm_ge : ‖(e y).snd‖ ≤ ‖x - y‖ := by
            have h1 : ‖x - y‖ = ‖e y‖ := by
              rw [← dist_eq_norm, ← e.isometry.dist_eq, hex, dist_zero_left]
            have h2 : ‖(e y).snd‖ ^ 2 ≤ ‖e y‖ ^ 2 := by
              rw [WithLp.prod_norm_sq_eq_of_L2]
              nlinarith [sq_nonneg (e y).fst]
            rw [h1]
            nlinarith [norm_nonneg (e y)]
          exact ENNReal.ofReal_le_ofReal
            (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_ge (by positivity)))
      have hfinrank : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
      have hmap_le := hchart.map_snd_euclideanHausdorffMeasure_frontier_inter_le
      rw [hfinrank] at hmap_le
      calc ∫⁻ y in frontier D ∩ U, ENNReal.ofReal ((4 * Real.pi * ‖x - y‖)⁻¹) ∂μHE[2]
          ≤ ∫⁻ y in frontier D ∩ U, g (e y).snd ∂μHE[2] :=
            lintegral_mono_ae ((ae_restrict_iff'
              (isClosed_frontier.measurableSet.inter hU_open.measurableSet)).mpr
              (Eventually.of_forall hpt))
        _ = ∫⁻ z, g z ∂(((μHE[2] : Measure E3).restrict (frontier D ∩ U)).map fun y ↦ (e y).snd) :=
            (lintegral_map hg_meas e.measurable_snd_apply).symm
        _ ≤ ∫⁻ z, g z ∂(((L + 1 : ℝ≥0) : ℝ≥0∞) ^ 2 • (volume : Measure E2)) :=
            lintegral_mono' hmap_le le_rfl
        _ < ⊤ := by
            rw [lintegral_smul_measure, smul_eq_mul, lintegral_indicator measurableSet_ball]
            have hfactor : ∀ z : E2, ENNReal.ofReal ((4 * Real.pi * ‖z‖)⁻¹) =
                ENNReal.ofReal (4 * Real.pi)⁻¹ * ENNReal.ofReal ‖z‖⁻¹ := fun z ↦ by
              rw [mul_inv, ENNReal.ofReal_mul (by positivity)]
            simp_rw [hfactor]
            rw [lintegral_const_mul' (ENNReal.ofReal (4 * Real.pi)⁻¹)
                (fun z : E2 ↦ ENNReal.ofReal ‖z‖⁻¹) ENNReal.ofReal_ne_top,
              lintegral_inv_norm_ball_fin_two hb_pos]
            finiteness
    · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hxU)
      refine (integrableOn_const (C := (4 * Real.pi * r)⁻¹)
        ((measure_mono sdiff_subset).trans_lt hfin).ne).mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isClosed_frontier.measurableSet.diff hU_open.measurableSet)]
        with y hy
      have hy_not_ball : y ∉ ball x r := fun hmem ↦ hy.2 (hr_sub hmem)
      have hr_le : r ≤ ‖x - y‖ := by
        simpa [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] using hy_not_ball
      rw [Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hr_le (by positivity))
  · refine (integrableOn_const (C := (4 * Real.pi * infDist x (frontier D))⁻¹) hfin.ne).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with y hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact newtonianKernel_le_of_notMem_frontier hne hx hy

/-- Singletons in `ℝ³` have zero two-dimensional Euclidean Hausdorff surface measure `μHE[2]`. -/
@[simp] theorem euclideanHausdorffMeasure_two_singleton (x : EuclideanSpace ℝ (Fin 3)) :
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 3))) {x} = 0 := by
  have : NullSingletonClass (μH[(2 : ℝ)] : Measure E3) :=
    Measure.nullSingletonClass_hausdorff E3 (by norm_num)
  simp [Measure.euclideanHausdorffMeasure_def]

/-- Strict positivity of `newtonianBoundaryIntegral` on `frontier D` for every nonempty bounded
Lipschitz domain `D ⊂ ℝ³` and every `x ∈ ℝ³` (both on and off `frontier D`). -/
theorem newtonianBoundaryIntegral_frontier_pos
    {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD_ne : D.Nonempty) (hD_bdd : Bornology.IsBounded D)
    (hD_lip : D.IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < newtonianBoundaryIntegral (frontier D) x := by
  obtain ⟨hpos_area, hfin_area⟩ :=
    euclideanHausdorffMeasure_frontier_pos_and_lt_top hD_ne hD_bdd hD_lip
  have hint := integrableOn_newtonianKernel_frontier hD_ne hD_bdd hD_lip x
  have hK : IsCompact (frontier D) :=
    hD_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall x
  let R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hae : (frontier D \ {x} : Set E3) =ᵐ[μHE[2]] frontier D :=
    sdiff_ae_eq_self.mpr (le_antisymm ((measure_mono inter_subset_right).trans_eq
      (euclideanHausdorffMeasure_two_singleton x)) bot_le)
  have hpos_real : 0 < (μHE[2] : Measure E3).real (frontier D) :=
    ENNReal.toReal_pos hpos_area.ne' hfin_area.ne
  rw [newtonianBoundaryIntegral_def, ← setIntegral_congr_set hae]
  have hlow : (μHE[2] : Measure E3).real (frontier D \ {x}) * (4 * Real.pi * R)⁻¹ ≤
      ∫ y in frontier D \ {x}, (4 * Real.pi * ‖x - y‖)⁻¹ ∂μHE[2] := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on
      (integrableOn_const ((measure_mono sdiff_subset).trans_lt hfin_area).ne)
      (hint.mono_set sdiff_subset)
      (isClosed_frontier.measurableSet.diff (measurableSet_singleton x)) fun y hy ↦ by
        have hxy : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr (Ne.symm (mem_singleton_iff.not.mp hy.2))
        have hdist : ‖x - y‖ ≤ R := by
          have hd : dist y x ≤ R₀ := mem_closedBall.mp (hR₀ hy.1)
          rw [dist_eq_norm, norm_sub_rev] at hd
          exact hd.trans (le_max_right 1 R₀)
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hdist (by positivity))
  rw [measureReal_congr hae] at hlow
  exact lt_of_lt_of_le (by positivity) hlow

end DomainsAndNewtonian

end TauCeti
end

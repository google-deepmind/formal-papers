module

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicWeingarten
public import TauCeti.Analysis.Normed.Lp.GraphDomain
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Outward Gauss–Green and First Minkowski Identity on `C^2` Bounded Open Sets

Adapted rigid `C^2` boundary graph charts, global compactly supported `C^1` Cahn–Hoffman vector
field extensions, outward Gauss–Green divergence theorem, and the first Minkowski integral identity
on `IsC2BoundedOpen` domains in `ℝ^{n+1}` (`1 ≤ n`).

## Main declarations

* `HypersurfaceRigidity.exists_c2GraphChart_of_isC2BoundedOpen`:
  at every boundary point of an `IsC2BoundedOpen` set in `ℝ^{n+1}` (`1 ≤ n`), constructs an adapted
  affine isometry frame and compactly supported `C^2` normal graph representing `Ω`, `frontier Ω`,
  `closure Ω`, and the outward unit normal `ν`.
* `HypersurfaceRigidity.exists_global_c1_outwardNormal`,
  `HypersurfaceRigidity.exists_global_cahnHoffman_extension`:
  global `C^1` compactly supported extensions of `ν` and `∇F ∘ ν` off `frontier Ω`.
* `HypersurfaceRigidity.gaussGreen_c2BoundedOpen`,
  `HypersurfaceRigidity.first_minkowski_c2BoundedOpen`:
  outward Gauss–Green divergence theorem and first Minkowski identity.
-/

@[expose] public section

namespace HypersurfaceRigidity

open Filter MeasureTheory Metric Module Set
open scoped ContDiff Manifold Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Adapted `C^2` Boundary Graph Charts and Global `C^1` Extensions -/

section C2ChartsAndExtensions

private lemma norm_inv_norm_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (y : P) : e y = e.linearIsometryEquiv y + e 0 := by
  have h := e.map_vadd (0 : P) y
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at h

private lemma affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const
    (e 0)

private lemma affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {k : WithTop ℕ∞} (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ k e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private lemma normalGraphEmbedding_eq {V : Type*} (g : V → ℝ) (y : V) :
    TauCeti.normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))

private lemma continuous_normalGraphEmbedding {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (TauCeti.normalGraphEmbedding g) := by
  have h : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

/-- Constructs an adapted rigid coordinate system `e` and compactly supported `C^2` boundary graph
`g : ℝ^n → ℝ` around any boundary point `x₀ ∈ frontier Ω` of an `IsC2BoundedOpen n Ω` (`1 ≤ n`). -/
theorem exists_c2GraphChart_of_isC2BoundedOpen {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν)
    {x₀ : Euc[n + 1]} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n]))
      (g : Euc[n] → ℝ) (a b : ℝ),
      e x₀ = 0 ∧ e.linear (-ν x₀) = WithLp.toLp 2 (1, 0) ∧
      0 < a ∧ 0 < b ∧ ContDiff ℝ 2 g ∧ HasCompactSupport g ∧
      g 0 = 0 ∧ fderiv ℝ g 0 = 0 ∧
      (∀ z ∈ TauCeti.normalCylinder a b,
        e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
      (∀ z ∈ TauCeti.normalCylinder a b,
        e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
      (∀ z ∈ TauCeti.normalCylinder a b,
        e.symm z ∈ closure Ω ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1) ∧
      (∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
        e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
          -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y)) := by
  rcases hν x₀ hx₀ with ⟨hν1, U, hU, hx₀U, φ₀, hφ₀cd, hφ₀Ω, hφ₀fr, hgrad₀, hνx₀⟩
  obtain ⟨r₀, hr₀, hr₀U⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  let bump₀ : ContDiffBump x₀ := ⟨r₀ / 2, 3 * r₀ / 4, by positivity, by linarith⟩
  let φ : Euc[n + 1] → ℝ := fun y ↦ bump₀ y * φ₀ y
  have hφ_cd : ContDiff ℝ 2 φ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball x₀ r₀
    · exact bump₀.contDiff.contDiffAt.mul
        (hφ₀cd.contDiffAt (hU.mem_nhds (hr₀U hy)))
    · have hnot : y ∉ tsupport bump₀ := by
        rw [bump₀.tsupport_eq]
        exact fun hm ↦ hy (closedBall_subset_ball (by dsimp [bump₀]; linarith) hm)
      have hev : φ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport bump₀).isOpen_compl.mem_nhds hnot] with w hw
        simp [φ, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let V : Set Euc[n + 1] := ball x₀ (r₀ / 2)
  have hV_sub : V ⊆ U := (ball_subset_ball (by linarith)).trans hr₀U
  have hφ_eq : ∀ y ∈ V, φ y = φ₀ y := fun y hy ↦ by
    simp [φ, bump₀.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hx₀V : x₀ ∈ V := mem_ball_self (half_pos hr₀)
  have hφ_ev : φ =ᶠ[𝓝 x₀] φ₀ := Filter.eventually_of_mem (isOpen_ball.mem_nhds hx₀V) hφ_eq
  have hgrad_x₀ : gradient φ x₀ = gradient φ₀ x₀ := by
    apply (InnerProductSpace.toDual ℝ Euc[n + 1]).injective
    rw [toDual_gradient, toDual_gradient, hφ_ev.fderiv_eq]
  have hφ0 : φ x₀ = 0 := by rw [hφ_eq x₀ hx₀V]; exact (hφ₀fr x₀ hx₀U).mp hx₀
  have hgrad_ne : gradient φ x₀ ≠ 0 := hgrad_x₀ ▸ hgrad₀
  set ν_in : Euc[n + 1] := -ν x₀
  have hν_in : ‖ν_in‖ = 1 := by simp [ν_in, hν1]
  obtain ⟨e, hex₀, heν⟩ :=
    TauCeti.PDE.exists_unitNormal_affineIsometryEquiv (by omega : 2 ≤ n + 1) x₀ ν_in hν_in
  have he0 : e.symm 0 = x₀ := by rw [← hex₀, e.symm_apply_apply]
  let ψ : WithLp 2 (ℝ × Euc[n]) → ℝ := fun z ↦ -φ (e.symm z)
  let Φ : WithLp 2 (ℝ × Euc[n]) → WithLp 2 (ℝ × Euc[n]) :=
    fun z ↦ WithLp.toLp 2 (ψ z, (WithLp.ofLp z).2)
  have hψ_cd : ContDiff ℝ 2 ψ :=
    (hφ_cd.comp (affineIsometryEquiv_contDiff e.symm)).neg
  have hΦ_cd : ContDiff ℝ 2 Φ :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.contDiff.comp
      (hψ_cd.prodMk (WithLp.sndL 2 ℝ ℝ Euc[n]).contDiff)
  have hψ0 : ψ 0 = 0 := by simp [ψ, he0, hφ0]
  have hΦ0 : Φ 0 = 0 := WithLp.ofLp_injective 2 (Prod.ext (by simp [Φ, hψ0]) rfl)
  set c : ℝ := ‖gradient φ x₀‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hgrad_ne
  have hψ_deriv : HasFDerivAt ψ (c • WithLp.fstL 2 ℝ ℝ Euc[n]) 0 := by
    have hφ_at : HasFDerivAt φ (InnerProductSpace.toDual ℝ _ (gradient φ x₀)) x₀ :=
      hasGradientAt_iff_hasFDerivAt.mp (hφ_cd.differentiable (by norm_num) x₀).hasGradientAt
    have hcomp := ((he0 ▸ hφ_at).comp 0 (affineIsometryEquiv_hasFDerivAt e.symm 0)).neg
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply, WithLp.fstL_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_eq_mul]
    have hgrad_colin : gradient φ x₀ = (-c) • ν_in := by
      dsimp [ν_in, c]
      rw [hνx₀, ← hgrad_x₀, smul_neg, neg_smul, neg_neg, smul_smul,
        mul_inv_cancel₀ hc_pos.ne', one_smul]
    have hsymm_lin : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    rw [he0, hgrad_colin, real_inner_smul_left, ← e.linearIsometryEquiv.inner_map_map, hsymm_lin,
      e.linearIsometryEquiv.apply_symm_apply]
    have heν' : e.linearIsometryEquiv ν_in = WithLp.toLp 2 (1, (0 : Euc[n])) := heν
    rw [heν', WithLp.prod_inner_apply]
    simp [neg_mul]
  let L : WithLp 2 (ℝ × Euc[n]) ≃L[ℝ] WithLp 2 (ℝ × Euc[n]) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).trans <|
      (ContinuousLinearEquiv.prodCongr
        (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc_pos.ne'))
        (ContinuousLinearEquiv.refl ℝ Euc[n])).trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm
  have hΦ_deriv : HasFDerivAt Φ (L : WithLp 2 (ℝ × Euc[n]) →L[ℝ] WithLp 2 (ℝ × Euc[n])) 0 := by
    have hpair := hψ_deriv.prodMk (WithLp.sndL 2 ℝ ℝ Euc[n]).hasFDerivAt
    refine ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.hasFDerivAt.comp 0
      hpair).congr_fderiv ?_
    ext v; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [L]) (by simp [L]))
  have hΦ_strict :
      HasStrictFDerivAt Φ (L : WithLp 2 (ℝ × Euc[n]) →L[ℝ] WithLp 2 (ℝ × Euc[n])) 0 :=
    hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_deriv (by norm_num)
  let ph := hΦ_strict.toOpenPartialHomeomorph Φ
  have h0src : (0 : WithLp 2 (ℝ × Euc[n])) ∈ ph.source :=
    hΦ_strict.mem_toOpenPartialHomeomorph_source
  have h0tgt : (0 : WithLp 2 (ℝ × Euc[n])) ∈ ph.target := by
    simpa [hΦ0] using hΦ_strict.image_mem_toOpenPartialHomeomorph_target
  have hsymm0 : ph.symm 0 = 0 := by
    simpa [hΦ0, HasStrictFDerivAt.localInverse_def, ph] using hΦ_strict.localInverse_apply_image
  let inc : Euc[n] → WithLp 2 (ℝ × Euc[n]) := fun y ↦ WithLp.toLp 2 ((0 : ℝ), y)
  have hinc_cd : ContDiff ℝ 2 inc :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  let g₀ : Euc[n] → ℝ := fun y ↦ (WithLp.ofLp (ph.symm (inc y))).1
  have hg₀0 : g₀ 0 = 0 := by change (WithLp.ofLp (ph.symm 0)).1 = 0; rw [hsymm0]; rfl
  have hg₀_fderiv0 : fderiv ℝ g₀ 0 = 0 := by
    have hsymm_deriv : HasFDerivAt ph.symm
        (L.symm : WithLp 2 (ℝ × Euc[n]) →L[ℝ] WithLp 2 (ℝ × Euc[n])) 0 := by
      simpa [hΦ0, HasStrictFDerivAt.localInverse_def, ph] using
        hΦ_strict.to_localInverse.hasFDerivAt
    have hinc_deriv : HasFDerivAt inc
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ ℝ Euc[n])) 0 :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.hasFDerivAt.comp 0
        (ContinuousLinearMap.inr ℝ ℝ Euc[n]).hasFDerivAt
    have h0inc : inc 0 = 0 := rfl
    have hcomp1 := (h0inc ▸ hsymm_deriv).comp 0 hinc_deriv
    have htot : HasFDerivAt g₀ _ 0 := (WithLp.fstL 2 ℝ ℝ Euc[n]).hasFDerivAt.comp 0 hcomp1
    rw [htot.fderiv]; ext v; simp [L]
  have hds_pos : 0 < fderiv ℝ ψ 0 (WithLp.toLp 2 (1, (0 : Euc[n]))) := by
    rw [hψ_deriv.fderiv]; simp [hc_pos]
  have hds_cont : Continuous (fun z : WithLp 2 (ℝ × Euc[n]) ↦
      fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : Euc[n])))) :=
    (hψ_cd.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hopen_good : IsOpen (ph.source ∩ (e.symm ⁻¹' V) ∩
      {z | 0 < fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : Euc[n])))}) :=
    (ph.open_source.inter (isOpen_ball.preimage e.symm.continuous)).inter
      (isOpen_lt continuous_const hds_cont)
  have h0_good : (0 : WithLp 2 (ℝ × Euc[n])) ∈ ph.source ∩ (e.symm ⁻¹' V) ∩
      {z | 0 < fderiv ℝ ψ z (WithLp.toLp 2 (1, (0 : Euc[n])))} :=
    ⟨⟨h0src, by simpa [he0] using hx₀V⟩, hds_pos⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hopen_good 0 h0_good
  have hsymm_cd_of : ∀ w ∈ ph.target, ph.symm w ∈ ball (0 : WithLp 2 (ℝ × Euc[n])) r₁ →
      ContDiffAt ℝ 2 ph.symm w := by
    intro w hw hball
    set z := ph.symm w
    have hd_pos : 0 < fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) := (hr₁_sub hball).2
    set d : ℝ := fderiv ℝ ψ z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n])))
    let Dψ : WithLp 2 (ℝ × Euc[n]) →L[ℝ] ℝ := fderiv ℝ ψ z
    let Dψy : Euc[n] →L[ℝ] ℝ :=
      Dψ.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℝ Euc[n]))
    have hDψ_eq : ∀ v : WithLp 2 (ℝ × Euc[n]),
        Dψ v = d * (WithLp.ofLp v).1 + Dψy (WithLp.ofLp v).2 := fun v ↦ by
      have hv : v = (WithLp.ofLp v).1 • WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n])) +
          WithLp.toLp 2 ((0 : ℝ), (WithLp.ofLp v).2) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      conv_lhs => rw [hv]
      rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl
    let DF_fwd : WithLp 2 (ℝ × Euc[n]) →L[ℝ] WithLp 2 (ℝ × Euc[n]) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.toContinuousLinearMap.comp
        (Dψ.prod (WithLp.sndL 2 ℝ ℝ Euc[n]))
    let DF_inv : WithLp 2 (ℝ × Euc[n]) →L[ℝ] WithLp 2 (ℝ × Euc[n]) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.toContinuousLinearMap.comp
        ((d⁻¹ • (WithLp.fstL 2 ℝ ℝ Euc[n] - Dψy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))).prod
          (WithLp.sndL 2 ℝ ℝ Euc[n]))
    let DF_equiv : WithLp 2 (ℝ × Euc[n]) ≃L[ℝ] WithLp 2 (ℝ × Euc[n]) :=
      ContinuousLinearEquiv.ofContinuousLinearMap DF_fwd DF_inv
        (ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 (Prod.ext (by
          change Dψ (WithLp.toLp 2 (d⁻¹ * ((WithLp.ofLp v).1 - Dψy (WithLp.ofLp v).2),
            (WithLp.ofLp v).2)) = (WithLp.ofLp v).1
          rw [hDψ_eq]; field_simp [hd_pos.ne']; ring) (by simp [DF_fwd, DF_inv])))
        (ContinuousLinearMap.ext fun v ↦ WithLp.ofLp_injective 2 (Prod.ext (by
          change d⁻¹ * (Dψ v - Dψy (WithLp.ofLp v).2) = (WithLp.ofLp v).1
          rw [hDψ_eq v]; field_simp [hd_pos.ne']; ring) (by simp [DF_fwd, DF_inv])))
    have hΦ_at : HasFDerivAt Φ
        (DF_equiv : WithLp 2 (ℝ × Euc[n]) →L[ℝ] WithLp 2 (ℝ × Euc[n])) z :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.hasFDerivAt.comp z
        ((hψ_cd.differentiable (by norm_num) z).hasFDerivAt.prodMk
          (WithLp.sndL 2 ℝ ℝ Euc[n]).hasFDerivAt)
    exact ph.contDiffAt_symm hw hΦ_at hΦ_cd.contDiffAt
  have h0inc : inc 0 = 0 := rfl
  have hsymm_cont0 : ContinuousAt (ph.symm ∘ inc) 0 :=
    (h0inc ▸ ph.symm.continuousAt h0tgt).comp hinc_cd.continuous.continuousAt
  have htgt_ev : ∀ᶠ y in 𝓝 (0 : Euc[n]), inc y ∈ ph.target :=
    (ph.open_target.preimage hinc_cd.continuous).mem_nhds h0tgt
  have hsrc_ball_ev :
      ∀ᶠ y in 𝓝 (0 : Euc[n]), ph.symm (inc y) ∈ ball (0 : WithLp 2 (ℝ × Euc[n])) r₁ := by
    have h0val : (ph.symm ∘ inc) 0 = 0 := hsymm0
    exact hsymm_cont0.eventually (h0val ▸ Metric.ball_mem_nhds 0 hr₁)
  have hcd_ev : ∀ᶠ y in 𝓝 (0 : Euc[n]), ContDiffAt ℝ 2 g₀ y := by
    filter_upwards [htgt_ev, hsrc_ball_ev] with y hy_tgt hy_ball
    exact (WithLp.fstL 2 ℝ ℝ Euc[n]).contDiff.contDiffAt.comp _
      ((hsymm_cd_of (inc y) hy_tgt hy_ball).comp y hinc_cd.contDiffAt)
  have hg₀_cont0 : ContinuousAt g₀ 0 :=
    (WithLp.fstL 2 ℝ ℝ Euc[n]).continuous.continuousAt.comp hsymm_cont0
  have hball_ev : ∀ᶠ y in 𝓝 (0 : Euc[n]), |g₀ y| < r₁ / 4 :=
    hg₀_cont0.abs.eventually (gt_mem_nhds (by dsimp only; rw [hg₀0, abs_zero]; linarith))
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.eventually_nhds_iff.mp (hcd_ev.and (htgt_ev.and hball_ev))
  set a : ℝ := r₁ / 2
  set b : ℝ := min (r₁ / 2) (r₂ / 2)
  have ha : 0 < a := by positivity
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  let bump : ContDiffBump (0 : Euc[n]) := ⟨b, 3 * r₂ / 4, hb,
    lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  let g : Euc[n] → ℝ := fun y ↦ bump y * g₀ y
  have hg_cd : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball (0 : Euc[n]) r₂
    · exact bump.contDiff.contDiffAt.mul
        (hr₂_sub (by simpa [dist_zero_right] using hy)).1
    · have hnot : y ∉ tsupport bump := by
        rw [bump.tsupport_eq]
        exact fun hmem ↦ hy (closedBall_subset_ball (by dsimp [bump]; linarith) hmem)
      have hev : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport bump).isOpen_compl.mem_nhds hnot] with w hw
        simp [g, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg_cpt : HasCompactSupport g := bump.hasCompactSupport.mul_right
  have hg_eq : ∀ y ∈ ball (0 : Euc[n]) b, g y = g₀ y := fun y hy ↦ by
    simp [g, bump.one_of_mem_closedBall (ball_subset_closedBall hy)]
  have hg_ev0 : g =ᶠ[𝓝 (0 : Euc[n])] g₀ := Filter.eventually_of_mem (ball_mem_nhds 0 hb) hg_eq
  have hg0 : g 0 = 0 := by rw [hg_eq 0 (mem_ball_self hb), hg₀0]
  have hg_fderiv0 : fderiv ℝ g 0 = 0 := by rw [hg_ev0.fderiv_eq, hg₀_fderiv0]
  have hcyl_ball : TauCeti.normalCylinder a b ⊆ ball (0 : WithLp 2 (ℝ × Euc[n])) r₁ := by
    intro z hz
    rw [TauCeti.mem_normalCylinder] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₁.le,
      WithLp.prod_norm_sq_eq_of_L2]
    have h1 : |z.fst| < r₁ / 2 := abs_lt.mpr ⟨hz.1, hz.2.1⟩
    have h2 : ‖z.snd‖ < r₁ / 2 := hz.2.2.trans_le (min_le_left _ _)
    have h1sq : ‖z.fst‖ ^ 2 < (r₁ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have h2sq : ‖z.snd‖ ^ 2 < (r₁ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z.snd]) h2
    linarith [sq_pos_of_pos hr₁]
  have hcyl_V : e.symm '' TauCeti.normalCylinder a b ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩; exact (hr₁_sub (hcyl_ball hz)).1.2
  have hg_zero_ψ : ∀ y ∈ ball (0 : Euc[n]) b, ψ (WithLp.toLp 2 (g y, y)) = 0 := fun y hy ↦ by
    have hyr₂ : dist y 0 < r₂ := by
      rw [dist_zero_right]
      exact (mem_ball_zero_iff.mp hy).trans (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have htgt : inc y ∈ ph.target := (hr₂_sub hyr₂).2.1
    have hinv : Φ (ph.symm (inc y)) = inc y := ph.right_inv htgt
    have hsnd : (WithLp.ofLp (ph.symm (inc y))).2 = y := by
      have h2 := congrArg (fun w ↦ (WithLp.ofLp w).2) hinv
      simpa [Φ, inc] using h2
    have hsymm_eq : ph.symm (inc y) = WithLp.toLp 2 (g y, y) := by
      rw [hg_eq y hy]
      exact WithLp.ofLp_injective 2 (Prod.ext rfl hsnd)
    have h1 := congrArg (fun w ↦ (WithLp.ofLp w).1) hinv
    rw [hsymm_eq] at h1
    simpa [Φ, inc] using h1
  have hg_bound : ∀ z ∈ TauCeti.normalCylinder a b, |g (WithLp.ofLp z).2| < a / 2 := fun z hz ↦ by
    rw [TauCeti.mem_normalCylinder] at hz
    have hyb : z.snd ∈ ball (0 : Euc[n]) b := mem_ball_zero_iff.mpr hz.2.2
    have hyr₂ : dist z.snd 0 < r₂ := by
      rw [dist_zero_right]; exact hz.2.2.trans (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    change |g z.snd| < a / 2
    rw [hg_eq z.snd hyb]; dsimp [a]; linarith [(hr₂_sub hyr₂).2.2]
  -- Monotonicity of `s ↦ ψ (s, y)` on `(-a, a)` since `∂_s ψ > 0` on `ball 0 r₁`.
  have hψ_mono : ∀ y ∈ ball (0 : Euc[n]) b,
      StrictMonoOn (fun s : ℝ ↦ ψ (WithLp.toLp 2 (s, y))) (Ioo (-a) a) := fun y hy ↦ by
    have hmem_cyl : ∀ s ∈ Ioo (-a) a, WithLp.toLp 2 (s, y) ∈ TauCeti.normalCylinder a b :=
      fun s hs ↦ TauCeti.mem_normalCylinder.mpr ⟨hs.1, hs.2, mem_ball_zero_iff.mp hy⟩
    have hd : ∀ s ∈ Ioo (-a) a, HasDerivAt (fun t ↦ ψ (WithLp.toLp 2 (t, y)))
        (fderiv ℝ ψ (WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, 0))) s := fun s _ ↦
      TauCeti.hasDerivAt_comp_toLp_fst (hψ_cd.differentiable (by norm_num) _)
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hs
    rw [(hd s hs).deriv]
    exact (hr₁_sub (hcyl_ball (hmem_cyl s hs))).2
  have hmem_Ω : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1 := fun z hz ↦ by
    have hzV : e.symm z ∈ V := hcyl_V ⟨z, hz, rfl⟩
    have hzU : e.symm z ∈ U := hV_sub hzV
    rw [hφ₀Ω (e.symm z) hzU, ← hφ_eq (e.symm z) hzV]
    have hψ_neg : φ (e.symm z) = -ψ z := by simp [ψ]
    rw [hψ_neg, neg_lt_zero,
      ← hg_zero_ψ z.snd (mem_ball_zero_iff.mpr (TauCeti.mem_normalCylinder.mp hz).2.2)]
    change ψ (WithLp.toLp 2 (g z.snd, z.snd)) < ψ z ↔ g z.snd < z.fst
    have hgy_in : g z.snd ∈ Ioo (-a) a := by
      have hbnd : |g z.snd| < a / 2 := hg_bound z hz
      rw [abs_lt] at hbnd; exact ⟨by linarith, by linarith⟩
    have hzs_in : z.fst ∈ Ioo (-a) a :=
      ⟨(TauCeti.mem_normalCylinder.mp hz).1, (TauCeti.mem_normalCylinder.mp hz).2.1⟩
    have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    rw [hz_eq]
    exact (hψ_mono z.snd (mem_ball_zero_iff.mpr (TauCeti.mem_normalCylinder.mp hz).2.2)).lt_iff_lt
      hgy_in hzs_in
  have hmem_fr : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := fun z hz ↦ by
    have hzV : e.symm z ∈ V := hcyl_V ⟨z, hz, rfl⟩
    have hzU : e.symm z ∈ U := hV_sub hzV
    rw [hφ₀fr (e.symm z) hzU, ← hφ_eq (e.symm z) hzV]
    have hψ_neg : φ (e.symm z) = -ψ z := by simp [ψ]
    rw [hψ_neg, neg_eq_zero,
      ← hg_zero_ψ z.snd (mem_ball_zero_iff.mpr (TauCeti.mem_normalCylinder.mp hz).2.2)]
    change ψ z = ψ (WithLp.toLp 2 (g z.snd, z.snd)) ↔ z.fst = g z.snd
    have hgy_in : g z.snd ∈ Ioo (-a) a := by
      have hbnd : |g z.snd| < a / 2 := hg_bound z hz
      rw [abs_lt] at hbnd; exact ⟨by linarith, by linarith⟩
    have hzs_in : z.fst ∈ Ioo (-a) a :=
      ⟨(TauCeti.mem_normalCylinder.mp hz).1, (TauCeti.mem_normalCylinder.mp hz).2.1⟩
    have hz_eq : z = WithLp.toLp 2 (z.fst, z.snd) := rfl
    rw [hz_eq]
    exact (hψ_mono z.snd (mem_ball_zero_iff.mpr
      (TauCeti.mem_normalCylinder.mp hz).2.2)).injOn.eq_iff hzs_in hgy_in
  have hmem_cl : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ closure Ω ↔ g (WithLp.ofLp z).2 ≤ (WithLp.ofLp z).1 := fun z hz ↦ by
    rw [closure_eq_interior_union_frontier, hΩ.1.interior_eq, mem_union,
      hmem_Ω z hz, hmem_fr z hz]
    exact ⟨fun h ↦ h.elim le_of_lt ge_of_eq, fun h ↦ lt_or_eq_of_le h |>.imp id Eq.symm⟩
  -- Compute outward unit normal formula along the graph!
  have hnorm_formula : ∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
      e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) := by
    intro y hy
    let z₀ := TauCeti.normalGraphEmbedding g y
    let x := e.symm z₀
    have hx_fr : x ∈ frontier Ω := (hmem_fr z₀ hy).mpr (by simp [z₀])
    let w : WithLp 2 (ℝ × Euc[n]) := -e.linear (ν x)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]; rw [norm_neg]
      change ‖e.linearIsometryEquiv (ν x)‖ = 1
      rw [e.linearIsometryEquiv.norm_map, (hν x hx_fr).1]
    -- Show `w` is orthogonal to the graph tangent `(Dg y v, v)` and `w.fst ≥ 0`.
    rcases hν x hx_fr with ⟨-, Ux, hUx, hxUx, φx, hφx_cd, hφx_Ω, hφx_fr, hgx_ne, hνx_eq⟩
    let ψx : WithLp 2 (ℝ × Euc[n]) → ℝ := fun z ↦ -φx (e.symm z)
    have hψx_fd : HasFDerivAt ψx
        (‖gradient φx x‖ • InnerProductSpace.toDual ℝ _ w) z₀ := by
      have hφx_at : HasFDerivAt φx (InnerProductSpace.toDual ℝ _ (gradient φx x)) (e.symm z₀) :=
        hasGradientAt_iff_hasFDerivAt.mp
          ((hφx_cd.contDiffAt (hUx.mem_nhds hxUx)).differentiableAt (by norm_num)).hasGradientAt
      have hc := (hφx_at.comp z₀ (affineIsometryEquiv_hasFDerivAt e.symm z₀)).neg
      refine hc.congr_fderiv ?_
      ext v
      simp only [neg_apply, ContinuousLinearMap.comp_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, smul_eq_mul]
      have hg_col : gradient φx x = ‖gradient φx x‖ • ν x := by
        rw [hνx_eq, smul_inv_smul₀ (norm_pos_iff.mpr hgx_ne).ne']
      have hsymm_l : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
      have hw_def : w = -e.linearIsometryEquiv (ν x) := rfl
      conv_lhs =>
        rw [hg_col, real_inner_smul_left, ← e.linearIsometryEquiv.inner_map_map, hsymm_l,
          e.linearIsometryEquiv.apply_symm_apply]
      rw [hw_def, inner_neg_left]; ring
    have hng_cont : Continuous (TauCeti.normalGraphEmbedding g) :=
      continuous_normalGraphEmbedding hg_cd.continuous
    have hzero_ev : (fun y' ↦ ψx (TauCeti.normalGraphEmbedding g y')) =ᶠ[𝓝 y] 0 := by
      filter_upwards [((TauCeti.isOpen_normalCylinder a b).inter
          (hUx.preimage e.symm.continuous)).preimage hng_cont |>.mem_nhds ⟨hy, hxUx⟩]
        with y' hy'
      dsimp [ψx]
      rw [(hφx_fr _ hy'.2).mp ((hmem_fr _ hy'.1).mpr (by simp)), neg_zero]
    have hzero_fd := (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq hzero_ev
    have hcomp_fd := hψx_fd.comp y
      (hg_cd.differentiable (by norm_num) y).hasFDerivAt.normalGraphEmbedding
    have hfd_eq := hcomp_fd.unique hzero_fd
    have hgnx_pos : 0 < ‖gradient φx x‖ := norm_pos_iff.mpr hgx_ne
    have hsnd : w.snd = -(w.fst • gradient g y) := by
      refine ext_inner_right ℝ fun v ↦ ?_
      have hv := congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M v) hfd_eq
      simp only [ContinuousLinearMap.comp_apply, smul_apply, zero_apply,
        InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply,
        ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_eq, smul_eq_mul] at hv
      have hv' := (mul_eq_zero.mp hv).resolve_left hgnx_pos.ne'
      have hg_fd : fderiv ℝ g y v = inner ℝ (gradient g y) v := by
        have h := (hasGradientAt_iff_hasFDerivAt.mp
          (hg_cd.differentiable (by norm_num) y).hasGradientAt).fderiv
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M v) h
      rw [hg_fd] at hv'
      rw [inner_neg_left, real_inner_smul_left]
      simp only [RCLike.inner_apply, conj_trivial] at hv'
      have hw1 : w.ofLp.1 = w.fst := rfl
      have hw2 : w.ofLp.2 = w.snd := rfl
      rw [hw1, hw2] at hv'
      linarith
    have hw_eq : w = w.fst • WithLp.toLp 2 ((1 : ℝ), -gradient g y) :=
      WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp [hsnd, smul_neg]))
    have hfst_nn : 0 ≤ w.fst := by
      have hl : HasDerivAt (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y))
          (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) 0 :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[n]).symm.hasFDerivAt.comp_hasDerivAt 0
          (((hasDerivAt_id (0 : ℝ)).const_add (g y)).prodMk (hasDerivAt_const 0 y))
      have h0z : WithLp.toLp 2 (g y + (0 : ℝ), y) = z₀ :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp [z₀]) (by simp [z₀]))
      have hψx_fd0 : HasFDerivAt ψx (‖gradient φx x‖ • InnerProductSpace.toDual ℝ _ w)
          (WithLp.toLp 2 (g y + (0 : ℝ), y)) := h0z.symm ▸ hψx_fd
      have hline : HasDerivAt (fun t : ℝ ↦ ψx (WithLp.toLp 2 (g y + t, y)))
          (‖gradient φx x‖ * w.fst) 0 := by
        refine (hψx_fd0.comp_hasDerivAt 0 hl).congr_deriv ?_
        simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
          WithLp.prod_inner_apply]
        change ‖gradient φx x‖ * (inner ℝ w.ofLp.1 1 + inner ℝ w.ofLp.2 0) =
          ‖gradient φx x‖ * w.ofLp.1
        simp
      have hψx0 : ψx (WithLp.toLp 2 (g y, y)) = 0 := by
        rw [show WithLp.toLp 2 (g y, y) = z₀ from (normalGraphEmbedding_eq g y).symm]
        dsimp [ψx]; rw [(hφx_fr x hxUx).mp hx_fr, neg_zero]
      have hcont_t : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (g y + t, y)) :=
        (WithLp.homeomorphProd 2 ℝ Euc[n]).symm.continuous.comp
          ((continuous_const.add continuous_id).prodMk continuous_const)
      have hev_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          0 ≤ slope (fun s ↦ ψx (WithLp.toLp 2 (g y + s, y))) 0 t := by
        filter_upwards [nhdsWithin_le_nhds
            (((TauCeti.isOpen_normalCylinder a b).inter
              (hUx.preimage e.symm.continuous)).preimage hcont_t |>.mem_nhds
                (by
                  change WithLp.toLp 2 (g y + 0, y) ∈
                    TauCeti.normalCylinder a b ∩ e.symm ⁻¹' Ux
                  rw [h0z]; exact ⟨hy, hxUx⟩)),
          self_mem_nhdsWithin] with t ht htpos
        have htΩ : e.symm (WithLp.toLp 2 (g y + t, y)) ∈ Ω :=
          (hmem_Ω _ ht.1).mpr (by change g y < g y + t; linarith [mem_Ioi.mp htpos])
        have hpos_ψ : 0 < ψx (WithLp.toLp 2 (g y + t, y)) :=
          neg_pos.mpr ((hφx_Ω _ ht.2).mp htΩ)
        rw [slope_def_field, add_zero, hψx0, sub_zero, sub_zero]
        exact div_nonneg hpos_ψ.le (mem_Ioi.mp htpos).le
      have htend := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hline.hasDerivWithinAt
      have hprod_nn : 0 ≤ ‖gradient φx x‖ * w.fst := ge_of_tendsto htend hev_pos
      exact nonneg_of_mul_nonneg_right hprod_nn hgnx_pos
    have hnorm_vec : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ =
        Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
      have hng : ‖gradient g y‖ = ‖fderiv ℝ g y‖ := by
        rw [gradient, (InnerProductSpace.toDual ℝ Euc[n]).symm.norm_map]
      have hsq : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ ^ 2 = 1 + ‖fderiv ℝ g y‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]; simp [hng]
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hfst_val : w.fst = (Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ := by
      have h1 : 1 = w.fst * Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) :=
        hw_norm.symm.trans (by
          have hn1 : ‖w‖ = |w.fst| * ‖WithLp.toLp 2 ((1 : ℝ), -gradient g y)‖ := by
            conv_lhs => rw [hw_eq]
            rw [norm_smul, Real.norm_eq_abs]
          rw [hn1, abs_of_nonneg hfst_nn, hnorm_vec])
      exact eq_inv_of_mul_eq_one_left h1.symm
    have heq_neg : e.linear (ν x) = -w := by simp [w]
    rw [heq_neg, hw_eq, ← hfst_val, neg_smul]
  exact ⟨e, g, a, b, hex₀, heν, ha, hb, hg_cd, hg_cpt, hg0, hg_fderiv0,
    hmem_Ω, hmem_fr, hmem_cl, hnorm_formula⟩

/-- Constructs a global `C^1` compactly supported vector field `N` agreeing with `ν` everywhere on
`frontier Ω`. -/
theorem exists_global_c1_outwardNormal {n : ℕ}
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) :
    ∃ N : Euc[n + 1] → Euc[n + 1],
      ContDiff ℝ 1 N ∧ HasCompactSupport N ∧ ∀ x ∈ frontier Ω, N x = ν x := by
  classical
  have hloc : ∀ x₀ ∈ frontier Ω, ∃ r > 0, ∃ N₀ : Euc[n + 1] → Euc[n + 1],
      ContDiffOn ℝ 1 N₀ (ball x₀ r) ∧ ∀ y ∈ ball x₀ r ∩ frontier Ω, N₀ y = ν y := by
    intro x₀ hx₀
    rcases hν x₀ hx₀ with ⟨-, U, hU, hx₀U, φ, hφcd, hφΩ, hφfr, hg_ne, -⟩
    have hg_cd : ContDiffOn ℝ 1 (gradient φ) U :=
      (InnerProductSpace.toDual ℝ Euc[n + 1]).symm.contDiff.comp_contDiffOn
        (hφcd.fderiv_of_isOpen hU (by norm_num))
    let U₀ : Set Euc[n + 1] := {y ∈ U | gradient φ y ≠ 0}
    have hU₀_open : IsOpen U₀ := hg_cd.continuousOn.isOpen_inter_preimage hU isOpen_compl_singleton
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀_open x₀ ⟨hx₀U, hg_ne⟩
    let N₀ : Euc[n + 1] → Euc[n + 1] := fun y ↦ ‖gradient φ y‖⁻¹ • gradient φ y
    have hg_ball : ContDiffOn ℝ 1 (gradient φ) (ball x₀ r) := hg_cd.mono fun y hy ↦ (hball hy).1
    have hN₀_cd : ContDiffOn ℝ 1 N₀ (ball x₀ r) :=
      ((hg_ball.norm ℝ fun y hy ↦ (hball hy).2).inv
        fun y hy ↦ norm_ne_zero_iff.mpr (hball hy).2).smul hg_ball
    refine ⟨r, hr, N₀, hN₀_cd, fun y ⟨hyb, hyfr⟩ ↦ ?_⟩
    have hν₀ : IsOutwardUnitNormal Ω (fun z ↦ if z = y then N₀ y else ν z) := fun z hz ↦ by
      by_cases hzy : z = y
      · subst hzy
        simp only [↓reduceIte]
        exact ⟨norm_inv_norm_smul (hball hyb).2, U, hU, (hball hyb).1, φ, hφcd, hφΩ, hφfr,
          (hball hyb).2, rfl⟩
      · simpa [hzy] using hν z hz
    simpa using hν₀.eqOn_frontier hν hyfr
  choose r hr N₀ hN₀_cd hN₀_ag using hloc
  obtain ⟨Fset, hFcov⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun x : frontier Ω ↦ ball x.val (r x.val x.property)) (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  let Ucov : Option Fset → Set Euc[n + 1] := fun
    | none => (frontier Ω)ᶜ
    | some i => ball i.val.val (r i.val.val i.val.property)
  have hUcov_open : ∀ i : Option Fset, IsOpen (Ucov i) := by
    rintro (_ | _)
    · exact isClosed_frontier.isOpen_compl
    · exact isOpen_ball
  have hUcov_univ : (univ : Set Euc[n + 1]) ⊆ ⋃ i : Option Fset, Ucov i := fun y _ ↦ by
    by_cases hy : y ∈ frontier Ω
    · obtain ⟨x, hxF, hyb⟩ := mem_iUnion₂.mp (hFcov hy)
      exact mem_iUnion.mpr ⟨some ⟨x, hxF⟩, hyb⟩
    · exact mem_iUnion.mpr ⟨none, hy⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Euc[n + 1]) isClosed_univ Ucov hUcov_open hUcov_univ
  let piece : Fset → Euc[n + 1] → Euc[n + 1] :=
      fun i y ↦ χ (some i) y • N₀ i.val.val i.val.property y
  have hpiece_cd : ∀ i : Fset, ContDiff ℝ 1 (piece i) := fun i ↦ by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ ball i.val.val (r i.val.val i.val.property)
    · exact (((χ (some i)).contMDiff.contDiff.of_le (by simp)).contDiffAt).smul
        ((hN₀_cd i.val.val i.val.property).contDiffAt (isOpen_ball.mem_nhds hy))
    · have hnot : y ∉ tsupport (χ (some i)) := fun hm ↦ hy (hχ (some i) hm)
      have hev : piece i =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        simp [piece, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hpiece_cs : ∀ i : Fset, HasCompactSupport (piece i) := fun i ↦ by
    have hχ_cs : HasCompactSupport (χ (some i)) :=
      Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
        (isBounded_ball.subset (hχ (some i)))
    exact hχ_cs.smul_right
  let N : Euc[n + 1] → Euc[n + 1] := fun y ↦ ∑ i : Fset, piece i y
  have hN_cs : HasCompactSupport N := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun i : Fset ↦ hpiece_cs i) fun y hy ↦ ?_
    rw [Function.mem_support] at hy
    have hex : ∃ i : Fset, piece i y ≠ 0 := by
      by_contra hall; push Not at hall
      exact hy (by simp [N, hall])
    rcases hex with ⟨i, hi⟩
    exact mem_iUnion.mpr ⟨i, subset_tsupport _ (Function.mem_support.mpr hi)⟩
  refine ⟨N, ContDiff.sum fun i _ ↦ hpiece_cd i, hN_cs, fun x hx ↦ ?_⟩
  have hχ_none : χ none x = 0 :=
    image_eq_zero_of_notMem_tsupport fun hm ↦ hχ none hm hx
  have hsum1 : ∑ i : Option Fset, χ i x = 1 := by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ x)
  rw [Fintype.sum_option, hχ_none, zero_add] at hsum1
  have hterm : ∀ i : Fset, piece i x = χ (some i) x • ν x := fun i ↦ by
    by_cases hxi : x ∈ ball i.val.val (r i.val.val i.val.property)
    · dsimp [piece]; rw [hN₀_ag i.val.val i.val.property x ⟨hxi, hx⟩]
    · have h0 : χ (some i) x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hxi (hχ (some i) hm)
      simp [piece, h0]
  change (∑ i : Fset, piece i x) = ν x
  simp_rw [hterm]
  rw [← Finset.sum_smul, hsum1, one_smul]

/-- Constructs a global `C^1` compactly supported vector field `Ξ` agreeing with `∇F ∘ ν` along
`frontier Ω` whose tangential divergence equals `HF` everywhere on `frontier Ω`. -/
theorem exists_global_cahnHoffman_extension {n : ℕ}
    {F : Euc[n + 1] → ℝ} (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF) :
    ∃ (Ξ : Euc[n + 1] → Euc[n + 1]) (V₀ : Set Euc[n + 1]),
      ContDiff ℝ 1 Ξ ∧ HasCompactSupport Ξ ∧ IsOpen V₀ ∧ frontier Ω ⊆ V₀ ∧
      (∀ x ∈ frontier Ω, Ξ x = gradient F (ν x)) ∧
      (∀ x ∈ frontier Ω, HF x =
        (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ Ξ x e[i]) e[i]) -
          inner ℝ (fderiv ℝ Ξ x (ν x)) (ν x)) := by
  classical
  obtain ⟨N, hN_cd, hN_cs, hN_eq⟩ := exists_global_c1_outwardNormal hΩ hMC.1
  let W : Set Euc[n + 1] := {y | (1 / 2 : ℝ) < ‖N y‖}
  have hW_open : IsOpen W := isOpen_lt continuous_const hN_cd.continuous.norm
  have hfr_W : frontier Ω ⊆ W := fun x hx ↦ by
    change (1 / 2 : ℝ) < ‖N x‖
    rw [hN_eq x hx, (hMC.1 x hx).1]; norm_num
  let cov : Bool → Set Euc[n + 1] := fun | true => W | false => (frontier Ω)ᶜ
  have hcov_open : ∀ b : Bool, IsOpen (cov b) := fun
    | true => hW_open
    | false => isClosed_frontier.isOpen_compl
  have hcov_univ : (univ : Set Euc[n + 1]) ⊆ ⋃ b : Bool, cov b := fun y _ ↦ by
    by_cases hy : y ∈ frontier Ω
    · exact mem_iUnion.mpr ⟨true, hfr_W hy⟩
    · exact mem_iUnion.mpr ⟨false, hy⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Euc[n + 1]) isClosed_univ cov hcov_open hcov_univ
  let η : Euc[n + 1] → ℝ := χ true
  have hη_cd : ContDiff ℝ ∞ η := (χ true).contMDiff.contDiff
  have hη_W : tsupport η ⊆ W := hχ true
  let V₀ : Set Euc[n + 1] := W ∩ (tsupport (χ false))ᶜ
  have hV₀_open : IsOpen V₀ := hW_open.inter (isClosed_tsupport _).isOpen_compl
  have hfr_V₀ : frontier Ω ⊆ V₀ := fun x hx ↦
    ⟨hfr_W hx, fun hm ↦ hχ false hm hx⟩
  have hη_one : ∀ y ∈ V₀, η y = 1 := fun y hy ↦ by
    have hsum : ∑ b : Bool, χ b y = 1 := by
      simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one (mem_univ y)
    have hfalse : χ false y = 0 := image_eq_zero_of_notMem_tsupport hy.2
    rw [Fintype.sum_bool, hfalse, add_zero] at hsum
    exact hsum
  have hgF_cd : ContDiffOn ℝ 1 (gradient F) ({(0 : Euc[n + 1])}ᶜ) :=
    (InnerProductSpace.toDual ℝ Euc[n + 1]).symm.contDiff.comp_contDiffOn
      (hconv.contDiffOn.fderiv_of_isOpen isOpen_compl_singleton (by norm_num))
  let Ξ : Euc[n + 1] → Euc[n + 1] := fun y ↦ η y • gradient F (N y)
  have hΞ_cd : ContDiff ℝ 1 Ξ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyW : y ∈ W
    · have hNy : N y ≠ 0 := by
        intro h0; have : (1 / 2 : ℝ) < ‖N y‖ := hyW; simp [h0] at this; linarith
      have hgN : ContDiffAt ℝ 1 (fun z ↦ gradient F (N z)) y :=
        (hgF_cd.contDiffAt (isOpen_compl_singleton.mem_nhds hNy)).comp y hN_cd.contDiffAt
      exact ((hη_cd.of_le (by simp)).contDiffAt).smul hgN
    · have hnot : y ∉ tsupport η := fun hm ↦ hyW (hη_W hm)
      have hev : Ξ =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with w hw
        simp [Ξ, image_eq_zero_of_notMem_tsupport hw]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hΞ_cs : HasCompactSupport Ξ := by
    refine HasCompactSupport.of_support_subset_isCompact hN_cs fun y hy ↦ ?_
    refine subset_tsupport N ?_
    intro hN0
    have hy_notW : y ∉ W := fun hyW ↦ by
      change (1 / 2 : ℝ) < ‖N y‖ at hyW
      rw [hN0, norm_zero] at hyW; norm_num at hyW
    have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy_notW (hη_W hm)
    exact hy (by simp [Ξ, hη0])
  have hΞ_V₀ : ∀ y ∈ V₀, Ξ y = gradient F (N y) := fun y hy ↦ by
    simp [Ξ, hη_one y hy]
  have hΞ_fr : ∀ x ∈ frontier Ω, Ξ x = gradient F (ν x) := fun x hx ↦ by
    rw [hΞ_V₀ x (hfr_V₀ hx), hN_eq x hx]
  refine ⟨Ξ, V₀, hΞ_cd, hΞ_cs, hV₀_open, hfr_V₀, hΞ_fr, fun x hx ↦ ?_⟩
  rcases hMC.2 x hx with ⟨U₂, hU₂, hxU₂, νExt, hνExt_cd, hνExt_ag, hνExt_ne, hHFx⟩
  let Ξ₂ : Euc[n + 1] → Euc[n + 1] := fun y ↦ gradient F (νExt y)
  have hΞ₂_cd : ContDiffOn ℝ 1 Ξ₂ U₂ := hgF_cd.comp hνExt_cd hνExt_ne
  -- Both `Ξ` and `Ξ₂` agree with `∇F ∘ ν` on `frontier Ω`, so their tangential traces agree!
  have hν1 : ‖ν x‖ = 1 := (hMC.1 x hx).1
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
  let bK := stdOrthonormalBasis ℝ K
  have htrace_eq : ∀ L : Euc[n + 1] →L[ℝ] Euc[n + 1],
      (∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i]) - inner ℝ (L (ν x)) (ν x) =
        ∑ j, inner ℝ (L (bK j)) (bK j) := fun L ↦ by
    have hsum_e : ∀ w : Euc[n + 1], ∑ i : Fin (n + 1), inner ℝ w e[i] • e[i] = w := fun w ↦ by
      ext k; simp [EuclideanSpace.inner_single_right, Pi.single_apply]
    have hdecomp : ∀ w : Euc[n + 1],
        w = inner ℝ (ν x) w • ν x + ∑ j, inner ℝ (bK j : Euc[n + 1]) w • (bK j : Euc[n + 1]) :=
      fun w ↦ by
        have hmem : w - inner ℝ (ν x) w • ν x ∈ K := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
            real_inner_smul_left, real_inner_self_eq_norm_sq, hν1, one_pow, mul_one,
            real_inner_comm, sub_self]
        have hrep := congrArg K.subtype (bK.sum_repr' ⟨w - inner ℝ (ν x) w • ν x, hmem⟩)
        simp only [map_sum, map_smul, Submodule.subtype_apply] at hrep
        have hrep' : (∑ j, inner ℝ (bK j : Euc[n + 1]) w • (bK j : Euc[n + 1])) =
            w - inner ℝ (ν x) w • ν x := by
          rw [← hrep]; refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • (bK j : Euc[n + 1])) ?_
          rw [Submodule.coe_inner, inner_sub_right, real_inner_smul_right,
            Submodule.mem_orthogonal_singleton_iff_inner_left.mp
                (bK j).property, mul_zero, sub_zero]
        rw [hrep', add_sub_cancel]
    have hterm : ∀ i : Fin (n + 1), inner ℝ (L e[i]) e[i] =
        inner ℝ (L (inner ℝ (ν x) e[i] • e[i])) (ν x) +
          ∑ j, inner ℝ (L (inner ℝ (bK j : Euc[n + 1]) e[i] • e[i])) (bK j) := fun i ↦ by
      conv_lhs => rw [show inner ℝ (L e[i]) e[i] =
        inner ℝ (L e[i]) (inner ℝ (ν x) e[i] • ν x +
          ∑ j, inner ℝ (bK j : Euc[n + 1]) e[i] • (bK j : Euc[n + 1])) from
          congrArg (inner ℝ (L e[i])) (hdecomp e[i])]
      rw [inner_add_right, inner_sum, real_inner_smul_right, map_smul, real_inner_smul_left]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [real_inner_smul_right, map_smul, real_inner_smul_left]
    have hsum_all : ∑ i : Fin (n + 1), inner ℝ (L e[i]) e[i] =
        inner ℝ (L (ν x)) (ν x) + ∑ j, inner ℝ (L (bK j)) (bK j) := by
      simp_rw [hterm, Finset.sum_add_distrib]; congr 1
      · rw [← sum_inner, ← map_sum, hsum_e (ν x)]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← sum_inner, ← map_sum, hsum_e (bK j)]
    linarith [hsum_all]
  rw [hHFx, htrace_eq (fderiv ℝ Ξ₂ x), htrace_eq (fderiv ℝ Ξ x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hMC.1 x hx with ⟨-, Ux, hUx, hxUx, φx, hφx_cd, -, hφx_fr, hgx_ne, hνx_eq⟩
  have hv_orth : inner ℝ (ν x) (bK j).val = 0 := by
    rw [real_inner_comm]
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bK j).property
  have hv_g : inner ℝ (gradient φx x) (bK j).val = 0 :=
    (mul_eq_zero.mp (by rwa [hνx_eq, real_inner_smul_left] at hv_orth)).resolve_left
      (inv_ne_zero (norm_pos_iff.mpr hgx_ne).ne')
  rcases exists_frontier_curve_tangent hx hUx hxUx hφx_cd hφx_fr hgx_ne hv_g with
    ⟨γ, hγ0, hγfr, hγd⟩
  have hd₁ : HasFDerivAt Ξ₂ (fderiv ℝ Ξ₂ x) (γ 0) :=
    hγ0.symm ▸ ((hΞ₂_cd.contDiffAt (hU₂.mem_nhds hxU₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hd₂ : HasFDerivAt Ξ (fderiv ℝ Ξ x) (γ 0) :=
    hγ0.symm ▸ (hΞ_cd.differentiable one_ne_zero x).hasFDerivAt
  have hev : (Ξ₂ ∘ γ) =ᶠ[𝓝 0] (Ξ ∘ γ) := by
    filter_upwards [hγfr, hγd.continuousAt.preimage_mem_nhds (hγ0.symm ▸ hU₂.mem_nhds hxU₂)]
      with t htfr htU₂
    dsimp [Ξ₂]
    rw [hνExt_ag (γ t) ⟨htU₂, htfr⟩, (hΞ_fr (γ t) htfr).symm]
  have hfd_eq := (hd₁.comp_hasDerivAt 0 hγd).unique
    ((hd₂.comp_hasDerivAt 0 hγd).congr_of_eventuallyEq hev)
  rw [hfd_eq]

end C2ChartsAndExtensions

/-! ### 2. Outward Gauss–Green Divergence Theorem and Minkowski Identities -/

section GaussGreenAndMinkowski

private lemma setIntegral_epigraph_eq_integral_prod {m : ℕ}
    {g : Euc[m] → ℝ} (hg : Continuous g) {h : WithLp 2 (ℝ × Euc[m]) → ℝ}
    (hh : Continuous h) (hhc : HasCompactSupport h) :
    ∫ z in {z : WithLp 2 (ℝ × Euc[m]) | g z.snd < z.fst}, h z =
      ∫ p : ℝ × Euc[m], h (WithLp.toLp 2 (p.1 + g p.2, p.2))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hInt : Integrable h volume := hh.integrable_of_hasCompactSupport hhc
  have h_emb : MeasurableEmbedding (WithLp.toLp 2 : ℝ × Euc[m] → WithLp 2 (ℝ × Euc[m])) :=
    (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.measurableEmbedding
  have hpre : ∫ z in {z : WithLp 2 (ℝ × Euc[m]) | g z.snd < z.fst}, h z =
      ∫ p in {p : ℝ × Euc[m] | g p.2 < p.1}, h (WithLp.toLp 2 p) := by
    rw [← (WithLp.volume_preserving_toLp ℝ Euc[m]).setIntegral_preimage_emb h_emb h]; rfl
  rw [hpre]
  have hopen_p : IsOpen {p : ℝ × Euc[m] | g p.2 < p.1} :=
    isOpen_lt (hg.comp continuous_snd) continuous_fst
  rw [← integral_indicator hopen_p.measurableSet]
  have hind_int : Integrable
      ({p : ℝ × Euc[m] | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)))
      (volume.prod volume) :=
    ((WithLp.volume_preserving_toLp ℝ Euc[m]).integrable_comp_emb h_emb |>.mpr hInt).indicator
      hopen_p.measurableSet
  rw [Measure.volume_eq_prod, integral_prod_symm _ hind_int]
  have hfiber : ∀ y : Euc[m],
      (∫ s : ℝ, {p : ℝ × Euc[m] | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y)) =
        ∫ t in Ioi (0 : ℝ), h (WithLp.toLp 2 (t + g y, y)) := fun y ↦ by
    have hset : ∀ s : ℝ,
        {p : ℝ × Euc[m] | g p.2 < p.1}.indicator (fun p ↦ h (WithLp.toLp 2 p)) (s, y) =
          (Ioi (g y)).indicator (fun s ↦ h (WithLp.toLp 2 (s, y))) s := fun s ↦ by
      by_cases hs : g y < s <;> simp [hs]
    simp_rw [hset]
    rw [← integral_indicator measurableSet_Ioi (f := fun t ↦ h (WithLp.toLp 2 (t + g y, y))),
      ← integral_add_right_eq_self (fun t ↦ (Ioi (0 : ℝ)).indicator
        (fun u ↦ h (WithLp.toLp 2 (u + g y, y))) t) (-g y)]
    congr 1; funext s
    by_cases hs : g y < s
    · have hs' : 0 < s + -g y := by linarith
      simp [hs, hs', add_assoc]
    · have hs' : ¬ 0 < s + -g y := by linarith
      simp [hs, hs']
  simp_rw [hfiber]
  let hshear_homeo : Homeomorph (ℝ × Euc[m]) (WithLp 2 (ℝ × Euc[m])) :=
    { toFun := fun p ↦ WithLp.toLp 2 (p.1 + g p.2, p.2)
      invFun := fun z ↦ (z.fst - g z.snd, z.snd)
      left_inv := fun p ↦ by simp
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.continuous.comp
        ((continuous_fst.add (hg.comp continuous_snd)).prodMk continuous_snd)
      continuous_invFun :=
        ((WithLp.continuous_fst 2 ℝ Euc[m]).sub
          (hg.comp (WithLp.continuous_snd 2 ℝ Euc[m]))).prodMk
            (WithLp.continuous_snd 2 ℝ Euc[m]) }
  have hprod_int : Integrable (fun p : ℝ × Euc[m] ↦ h (WithLp.toLp 2 (p.1 + g p.2, p.2)))
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    ((hh.comp hshear_homeo.continuous).integrable_of_hasCompactSupport
      (hhc.comp_homeomorph hshear_homeo)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
  rw [integral_prod_symm _ hprod_int]

private lemma trace_fderiv_prodEuclid {m : ℕ}
    {G : WithLp 2 (ℝ × Euc[m]) → WithLp 2 (ℝ × Euc[m])}
    {z : WithLp 2 (ℝ × Euc[m])} (hG : DifferentiableAt ℝ G z) :
    LinearMap.trace ℝ (WithLp 2 (ℝ × Euc[m])) (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) := by
  let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let b2 : OrthonormalBasis (Fin m) ℝ Euc[m] := EuclideanSpace.basisFun (Fin m) ℝ
  let b := b1.prod b2
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    Fintype.sum_sum_type, Fintype.sum_unique]
  have hfst : inner ℝ (b (Sum.inl ())) (fderiv ℝ G z (b (Sum.inl ()))) =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) := by
    have hcomp : fderiv ℝ (fun w ↦ (G w).fst) z =
        (WithLp.fstL 2 ℝ ℝ Euc[m]).comp (fderiv ℝ G z) :=
      ((WithLp.fstL 2 ℝ ℝ Euc[m]).hasFDerivAt.comp z hG.hasFDerivAt).fderiv
    rw [hcomp]
    simp [b, b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply]
  rw [hfst]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcomp : fderiv ℝ (fun w ↦ (G w).snd j) z =
      ((EuclideanSpace.proj j : Euc[m] →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Euc[m])).comp
        (fderiv ℝ G z) :=
    (((EuclideanSpace.proj j : Euc[m] →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ Euc[m])).hasFDerivAt.comp z hG.hasFDerivAt).fderiv
  rw [hcomp]
  simp [b, b2, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
    EuclideanSpace.inner_single_left]

private lemma integral_epigraph_trace_fderiv {m : ℕ}
    {g : Euc[m] → ℝ} (hg : ContDiff ℝ 1 g)
    {G : WithLp 2 (ℝ × Euc[m]) → WithLp 2 (ℝ × Euc[m])}
    (hG : ContDiff ℝ 1 G) (hGc : HasCompactSupport G) :
    ∫ z in {z : WithLp 2 (ℝ × Euc[m]) | g z.snd < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × Euc[m])) (fderiv ℝ G z).toLinearMap =
      -(∫ y : Euc[m],
        inner ℝ (G (WithLp.toLp 2 (g y, y))) (WithLp.toLp 2 ((1 : ℝ), -gradient g y))) := by
  let S : Set (WithLp 2 (ℝ × Euc[m])) := {z | g z.snd < z.fst}
  have hGd : ∀ z, DifferentiableAt ℝ G z := hG.differentiable one_ne_zero
  have hgd : ∀ y, DifferentiableAt ℝ g y := hg.differentiable one_ne_zero
  let T : WithLp 2 (ℝ × Euc[m]) ≃ₜ WithLp 2 (ℝ × Euc[m]) :=
    { toFun := fun z ↦ WithLp.toLp 2 (z.fst + g z.snd, z.snd)
      invFun := fun z ↦ WithLp.toLp 2 (z.fst - g z.snd, z.snd)
      left_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      right_inv := fun z ↦ WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      continuous_toFun := (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ Euc[m]).add
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ Euc[m]))).prodMk
            (WithLp.continuous_snd 2 ℝ Euc[m]))
      continuous_invFun := (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.continuous.comp
        (((WithLp.continuous_fst 2 ℝ Euc[m]).sub
          (hg.continuous.comp (WithLp.continuous_snd 2 ℝ Euc[m]))).prodMk
            (WithLp.continuous_snd 2 ℝ Euc[m])) }
  have hT_cd : ContDiff ℝ 1 (T : WithLp 2 (ℝ × Euc[m]) → WithLp 2 (ℝ × Euc[m])) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[m]).symm.contDiff.comp
      (((WithLp.fstL 2 ℝ ℝ Euc[m]).contDiff.add
        (hg.comp (WithLp.sndL 2 ℝ ℝ Euc[m]).contDiff)).prodMk
          (WithLp.sndL 2 ℝ ℝ Euc[m]).contDiff)
  have hG1_cd : ContDiff ℝ 1 (fun w ↦ (G w).fst) :=
    (WithLp.fstL 2 ℝ ℝ Euc[m]).contDiff.comp hG
  have hG1_cs : HasCompactSupport (fun w ↦ (G w).fst) :=
    hGc.comp_left (g := fun w : WithLp 2 (ℝ × Euc[m]) ↦ w.fst) rfl
  have hG2_cd : ∀ j : Fin m, ContDiff ℝ 1 (fun w ↦ (G w).snd j) := fun j ↦
    (((EuclideanSpace.proj j : Euc[m] →L[ℝ] ℝ).comp
      (WithLp.sndL 2 ℝ ℝ Euc[m])).contDiff).comp hG
  have hG2_cs : ∀ j : Fin m, HasCompactSupport (fun w ↦ (G w).snd j) := fun j ↦
    hGc.comp_left (g := fun w : WithLp 2 (ℝ × Euc[m]) ↦ w.snd j) rfl
  have hnorm : ∫ z in S, fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) =
      -(∫ y : Euc[m], (G (WithLp.toLp 2 (g y, y))).fst) := by
    have hcont : Continuous
        (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) :=
      (hG1_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun z ↦
        fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) :=
      hG1_cs.fderiv_apply ℝ _
    rw [setIntegral_epigraph_eq_integral_prod hg.continuous hcont hcs]
    let H1 : WithLp 2 (ℝ × Euc[m]) → ℝ := fun z ↦ (G (T z)).fst
    have hH1_cd : ContDiff ℝ 1 H1 := hG1_cd.comp hT_cd
    have hH1_cs : HasCompactSupport H1 := hG1_cs.comp_homeomorph T
    have hderiv_eq : ∀ p : ℝ × Euc[m],
        fderiv ℝ (fun w ↦ (G w).fst) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((1 : ℝ), 0)) =
        fderiv ℝ H1 (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := fun p ↦ by
      have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × Euc[m]) ↦ w.fst + g w.snd)
          ((WithLp.fstL 2 ℝ ℝ Euc[m]) + (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ Euc[m]))
          (WithLp.toLp 2 p) :=
        (WithLp.fstL 2 ℝ ℝ Euc[m]).hasFDerivAt.add
          ((hgd p.2).hasFDerivAt.comp (WithLp.toLp 2 p) (WithLp.sndL 2 ℝ ℝ Euc[m]).hasFDerivAt)
      have hT_fd := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[m]).symm.hasFDerivAt.comp _
        (h1.prodMk (WithLp.sndL 2 ℝ ℝ Euc[m]).hasFDerivAt)
      have hH1_fd : HasFDerivAt H1 _ (WithLp.toLp 2 p) :=
        ((hG1_cd.differentiable one_ne_zero _).hasFDerivAt).comp (WithLp.toLp 2 p) hT_fd
      have hTp : T (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1 + g p.2, p.2) := rfl
      rw [hH1_fd.fderiv]; simp [hTp]
    simp_rw [hderiv_eq]
    rw [TauCeti.integral_prod_fderiv_normal hH1_cd hH1_cs 0]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    change (G (WithLp.toLp 2 (0 + g y, y))).fst = (G (WithLp.toLp 2 (g y, y))).fst
    rw [zero_add]
  have htang : ∀ j : Fin m,
      ∫ z in S, fderiv ℝ (fun w ↦ (G w).snd j) z
          (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) =
        ∫ y : Euc[m], fderiv ℝ g y (EuclideanSpace.single j 1) *
          (G (WithLp.toLp 2 (g y, y))).snd j := fun j ↦ by
    let vj : Euc[m] := EuclideanSpace.single j 1
    have hcont : Continuous (fun z ↦
        fderiv ℝ (fun w ↦ (G w).snd j) z (WithLp.toLp 2 ((0 : ℝ), vj))) :=
      ((hG2_cd j).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hcs : HasCompactSupport (fun z ↦
        fderiv ℝ (fun w ↦ (G w).snd j) z (WithLp.toLp 2 ((0 : ℝ), vj))) :=
      (hG2_cs j).fderiv_apply ℝ _
    rw [setIntegral_epigraph_eq_integral_prod hg.continuous hcont hcs]
    let Hj : WithLp 2 (ℝ × Euc[m]) → ℝ := fun z ↦ (G (T z)).snd j
    have hHj_cd : ContDiff ℝ 1 Hj := (hG2_cd j).comp hT_cd
    have hHj_cs : HasCompactSupport Hj := (hG2_cs j).comp_homeomorph T
    have hchain : ∀ p : ℝ × Euc[m],
        fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((0 : ℝ), vj)) =
          fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) +
          fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)) := fun p ↦ by
      have h1 : HasFDerivAt (fun w : WithLp 2 (ℝ × Euc[m]) ↦ w.fst + g w.snd)
          ((WithLp.fstL 2 ℝ ℝ Euc[m]) + (fderiv ℝ g p.2).comp (WithLp.sndL 2 ℝ ℝ Euc[m]))
          (WithLp.toLp 2 p) :=
        (WithLp.fstL 2 ℝ ℝ Euc[m]).hasFDerivAt.add
          ((hgd p.2).hasFDerivAt.comp (WithLp.toLp 2 p) (WithLp.sndL 2 ℝ ℝ Euc[m]).hasFDerivAt)
      have hT_fd := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[m]).symm.hasFDerivAt.comp _
        (h1.prodMk (WithLp.sndL 2 ℝ ℝ Euc[m]).hasFDerivAt)
      have hHj_fd : HasFDerivAt Hj _ (WithLp.toLp 2 p) :=
        (((hG2_cd j).differentiable one_ne_zero _).hasFDerivAt).comp (WithLp.toLp 2 p) hT_fd
      have hTp : T (WithLp.toLp 2 p) = WithLp.toLp 2 (p.1 + g p.2, p.2) := rfl
      rw [hHj_fd.fderiv]
      let L := fderiv ℝ (fun w ↦ (G w).snd j) (T (WithLp.toLp 2 p))
      have hv_split : WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj) =
          WithLp.toLp 2 ((0 : ℝ), vj) +
            fderiv ℝ g p.2 vj • WithLp.toLp 2 ((1 : ℝ), (0 : Euc[m])) :=
        WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))
      have hL_eq : L (WithLp.toLp 2 (fderiv ℝ g p.2 vj, vj)) =
          L (WithLp.toLp 2 ((0 : ℝ), vj)) +
            fderiv ℝ g p.2 vj * L (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[m]))) := by
        rw [hv_split, map_add, map_smul, smul_eq_mul]
      simpa [L, hTp] using hL_eq
    have h0_tang := TauCeti.integral_prod_fderiv_tangent hHj_cd hHj_cs 0 vj
    have hInt1 : Integrable (fun p : ℝ × Euc[m] ↦
        fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
          (WithLp.toLp 2 ((0 : ℝ), vj)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
      ((hcont.comp (T.continuous.comp
        (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.continuous)).integrable_of_hasCompactSupport
        ((hcs.comp_homeomorph T).comp_homeomorph (WithLp.homeomorphProd 2 ℝ Euc[m]).symm))
          |>.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hInt2 : Integrable (fun p : ℝ × Euc[m] ↦
        fderiv ℝ g p.2 vj * fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0)))
        ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      have hc1 : Continuous (fun p : ℝ × Euc[m] ↦ fderiv ℝ g p.2 vj) :=
        ((hg.continuous_fderiv one_ne_zero).comp continuous_snd).clm_apply continuous_const
      have hc2 : Continuous (fun p : ℝ × Euc[m] ↦
          fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        ((hHj_cd.continuous_fderiv one_ne_zero).comp
          (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.continuous).clm_apply continuous_const
      have hcs2 : HasCompactSupport (fun p : ℝ × Euc[m] ↦
          fderiv ℝ g p.2 vj * fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))) :=
        ((hHj_cs.fderiv_apply ℝ (WithLp.toLp 2 ((1 : ℝ), 0))).comp_homeomorph
          (WithLp.homeomorphProd 2 ℝ Euc[m]).symm).mul_left
      exact (hc1.mul hc2).integrable_of_hasCompactSupport hcs2 |>.mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hsum_zero :
        (∫ p : ℝ × Euc[m], fderiv ℝ (fun w ↦ (G w).snd j) (WithLp.toLp 2 (p.1 + g p.2, p.2))
            (WithLp.toLp 2 ((0 : ℝ), vj)) ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) +
        (∫ p : ℝ × Euc[m], fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume)) = 0 := by
      rw [← integral_add hInt1 hInt2]
      simpa only [← hchain] using h0_tang
    have h2_val :
        ∫ p : ℝ × Euc[m], fderiv ℝ g p.2 vj *
            fderiv ℝ Hj (WithLp.toLp 2 p) (WithLp.toLp 2 ((1 : ℝ), 0))
            ∂((volume.restrict (Ioi (0 : ℝ))).prod volume) =
          -(∫ y : Euc[m], fderiv ℝ g y vj * (G (WithLp.toLp 2 (g y, y))).snd j) := by
      rw [integral_prod_symm _ hInt2, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [integral_const_mul]
      have he : Topology.IsClosedEmbedding (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) :=
        (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.isClosedEmbedding.comp
          (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
            (continuous_id.prodMk continuous_const) (fun _ _ h ↦ (Prod.mk.inj h).1)
            (fun C hC ↦ by
              have heq : (fun t : ℝ ↦ (t, y)) '' C =
                  {p : ℝ × Euc[m] | p.2 = y} ∩ Prod.fst ⁻¹' C := by
                ext ⟨s, y'⟩; simp [and_comm, eq_comm]
              rw [heq]
              exact (isClosed_eq continuous_snd continuous_const).inter
                (hC.preimage continuous_fst)))
      have hline : ContDiff ℝ 1 (fun t : ℝ ↦ Hj (WithLp.toLp 2 (t, y))) :=
        hHj_cd.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Euc[m]).symm.contDiff.comp
          (contDiff_id.prodMk contDiff_const))
      have hftc := (hHj_cs.comp_isClosedEmbedding he).integral_Ioi_deriv_eq hline 0
      have hderiv_t : ∀ t : ℝ,
          fderiv ℝ Hj (WithLp.toLp 2 (t, y)) (WithLp.toLp 2 ((1 : ℝ), 0)) =
            deriv (fun s : ℝ ↦ Hj (WithLp.toLp 2 (s, y))) t := fun t ↦
        (TauCeti.hasDerivAt_comp_toLp_fst (hHj_cd.differentiable one_ne_zero _)).deriv.symm
      simp_rw [hderiv_t]
      rw [hftc, mul_neg]; congr 1
      change fderiv ℝ g y vj * (G (WithLp.toLp 2 (0 + g y, y))).snd j = _
      rw [zero_add]
    linarith
  have htr : ∀ z, LinearMap.trace ℝ (WithLp 2 (ℝ × Euc[m])) (fderiv ℝ G z).toLinearMap =
      fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0)) +
      ∑ j : Fin m, fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1)) :=
    fun z ↦ trace_fderiv_prodEuclid (hGd z)
  change ∫ z in S, LinearMap.trace ℝ (WithLp 2 (ℝ × Euc[m])) (fderiv ℝ G z).toLinearMap = _
  simp_rw [htr]
  have hInt_n : IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).fst) z (WithLp.toLp 2 ((1 : ℝ), 0))) S :=
    (((hG1_cd.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (hG1_cs.fderiv_apply ℝ _)).integrableOn
  have hInt_t : ∀ j : Fin m, IntegrableOn
      (fun z ↦ fderiv ℝ (fun w ↦ (G w).snd j) z
        (WithLp.toLp 2 ((0 : ℝ), EuclideanSpace.single j 1))) S := fun j ↦
    ((((hG2_cd j).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      ((hG2_cs j).fderiv_apply ℝ _)).integrableOn
  rw [integral_add hInt_n (integrable_finsetSum _ fun j _ ↦ hInt_t j),
    integral_finsetSum _ fun j _ ↦ hInt_t j, hnorm,
    Finset.sum_congr rfl fun j _ ↦ htang j]
  have he_graph : Topology.IsClosedEmbedding (fun y : Euc[m] ↦ WithLp.toLp 2 (g y, y)) :=
    (WithLp.homeomorphProd 2 ℝ Euc[m]).symm.isClosedEmbedding.comp
      (Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        (hg.continuous.prodMk continuous_id) (fun _ _ h ↦ (Prod.mk.inj h).2)
        (fun C hC ↦ by
          have heq : (fun y : Euc[m] ↦ (g y, y)) '' C =
              {p : ℝ × Euc[m] | p.1 = g p.2} ∩ Prod.snd ⁻¹' C := by
            ext ⟨s, y⟩; simp only [mem_image, mem_inter_iff, mem_ofPred_eq, mem_preimage,
              Prod.mk.injEq]
            exact ⟨fun ⟨y', hy', h1, h2⟩ ↦ ⟨h2 ▸ h1.symm, h2 ▸ hy'⟩,
              fun ⟨hs, hy⟩ ↦ ⟨y, hy, hs.symm, rfl⟩⟩
          rw [heq]
          exact (isClosed_eq continuous_fst (hg.continuous.comp continuous_snd)).inter
            (hC.preimage continuous_snd)))
  have hG_bd_int : Integrable (fun y : Euc[m] ↦ (G (WithLp.toLp 2 (g y, y))).fst) :=
    (hG1_cd.continuous.comp he_graph.continuous).integrable_of_hasCompactSupport
      (hG1_cs.comp_isClosedEmbedding he_graph)
  have hG_tang_int : ∀ j : Fin m, Integrable
      (fun y : Euc[m] ↦ fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (g y, y))).snd j) := fun j ↦
    (((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      ((hG2_cd j).continuous.comp he_graph.continuous)).integrable_of_hasCompactSupport
      ((hG2_cs j).comp_isClosedEmbedding he_graph).mul_left
  rw [← integral_finsetSum _ fun j _ ↦ hG_tang_int j, neg_add_eq_sub, ← neg_sub,
    ← integral_sub hG_bd_int (integrable_finsetSum _ fun j _ ↦ hG_tang_int j)]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [WithLp.prod_inner_apply]
  simp only [inner_neg_right, RCLike.inner_apply, conj_trivial]
  have hinner : inner ℝ (G (WithLp.toLp 2 (g y, y))).snd (gradient g y) =
      ∑ j : Fin m, fderiv ℝ g y (EuclideanSpace.single j 1) *
        (G (WithLp.toLp 2 (g y, y))).snd j := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hgj : gradient g y j = fderiv ℝ g y (EuclideanSpace.single j 1) := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp (hgd y).hasGradientAt).fderiv
      have h1 : fderiv ℝ g y (EuclideanSpace.single j 1) =
          inner ℝ (gradient g y) (EuclideanSpace.single j 1) := by
        rw [← InnerProductSpace.toDual_apply_apply]
        exact congrArg (fun M : Euc[m] →L[ℝ] ℝ ↦ M (EuclideanSpace.single j 1)) hfd
      rw [h1, EuclideanSpace.inner_single_right]; simp
    simp only [star_trivial, hgj, mul_comm]
  change (G (WithLp.toLp 2 (g y, y))).fst -
      ∑ i : Fin m, fderiv ℝ g y (EuclideanSpace.single i 1) *
        (G (WithLp.toLp 2 (g y, y))).snd i =
    1 * (G (WithLp.toLp 2 (g y, y))).fst +
      -inner ℝ (G (WithLp.toLp 2 (g y, y))).snd (gradient g y)
  rw [hinner]; ring

private lemma gaussGreen_local_c2Chart {n : ℕ} {Ω : Set Euc[n + 1]} (hΩopen : IsOpen Ω)
    {ν N : Euc[n + 1] → Euc[n + 1]} (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    {e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])} {g : Euc[n] → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ 2 g)
    (hmem_Ω : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1)
    (hmem_fr : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)
    (hnorm_formula : ∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
      e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y))
    {Z : Euc[n + 1] → Euc[n + 1]} (hZ : ContDiff ℝ 1 Z) (hZc : HasCompactSupport Z)
    (hZsupp : tsupport Z ⊆ e.symm '' TauCeti.normalCylinder a b) :
    ∫ x in Ω, TauCeti.PDE.divVec Z x =
      ∫ x in frontier Ω, inner ℝ (Z x) (N x) ∂μHE[n] := by
  have hfin : Module.finrank ℝ Euc[n] = n := finrank_euclideanSpace_fin
  let G : WithLp 2 (ℝ × Euc[n]) → WithLp 2 (ℝ × Euc[n]) := fun z ↦ e.linear (Z (e.symm z))
  have hG_cd : ContDiff ℝ 1 G :=
    e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
      (hZ.comp (affineIsometryEquiv_contDiff e.symm))
  have hG_cs : HasCompactSupport G :=
    (hZc.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero _)
  have hG_supp : tsupport G ⊆ TauCeti.normalCylinder a b := by
    refine (tsupport_comp_subset (map_zero _) _).trans ?_
    refine (tsupport_comp_subset_preimage Z e.symm.continuous).trans ?_
    intro z hz; obtain ⟨w, hw, hwz⟩ := hZsupp hz; rwa [e.symm.injective hwz] at hw
  have hvol : ∫ x in Ω, TauCeti.PDE.divVec Z x =
      ∫ z in {z : WithLp 2 (ℝ × Euc[n]) | g z.snd < z.fst},
        LinearMap.trace ℝ (WithLp 2 (ℝ × Euc[n])) (fderiv ℝ G z).toLinearMap := by
    have hpre : ∫ x in Ω, TauCeti.PDE.divVec Z x =
        ∫ z in e.symm ⁻¹' Ω,
          LinearMap.trace ℝ (WithLp 2 (ℝ × Euc[n])) (fderiv ℝ G z).toLinearMap := by
      rw [← e.symm.measurePreserving.setIntegral_preimage_emb
        e.symm.toHomeomorph.measurableEmbedding (TauCeti.PDE.divVec Z) Ω]
      refine setIntegral_congr_fun (hΩopen.preimage e.symm.continuous).measurableSet fun z _ ↦ ?_
      have h1 := TauCeti.PDE.divVec_eq_trace_comp_affineIsometryEquiv e
        (hZ.differentiable one_ne_zero (e.symm z))
      simpa [G, e.apply_symm_apply] using h1
    rw [hpre]
    have hS_open : IsOpen {z : WithLp 2 (ℝ × Euc[n]) | g z.snd < z.fst} :=
      isOpen_lt (hg_cd.continuous.comp (WithLp.continuous_snd 2 ℝ Euc[n]))
        (WithLp.continuous_fst 2 ℝ Euc[n])
    rw [← integral_indicator (hΩopen.preimage e.symm.continuous).measurableSet,
      ← integral_indicator hS_open.measurableSet]
    congr 1; funext z
    by_cases hzc : z ∈ TauCeti.normalCylinder a b
    · have hiff : z ∈ e.symm ⁻¹' Ω ↔ z ∈ {w : WithLp 2 (ℝ × Euc[n]) | g w.snd < w.fst} :=
        hmem_Ω z hzc
      by_cases hzΩ : z ∈ e.symm ⁻¹' Ω
      · rw [indicator_of_mem hzΩ, indicator_of_mem (hiff.mp hzΩ)]
      · rw [indicator_of_notMem hzΩ, indicator_of_notMem (mt hiff.mpr hzΩ)]
    · have hfd0 : fderiv ℝ G z = 0 := fderiv_of_notMem_tsupport ℝ fun h ↦ hzc (hG_supp h)
      simp [Set.indicator_apply, hfd0]
  rw [hvol, integral_epigraph_trace_fderiv (hg_cd.of_le (by norm_num)) hG_cd hG_cs]
  let s : Set Euc[n] := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
  have hs_meas : MeasurableSet s :=
    ((TauCeti.isOpen_normalCylinder a b).preimage
      (continuous_normalGraphEmbedding hg_cd.continuous)).measurableSet
  have hzero_off_s : ∀ y : Euc[n], y ∉ s →
      inner ℝ (G (WithLp.toLp 2 (g y, y))) (WithLp.toLp 2 ((1 : ℝ), -gradient g y)) = 0 := by
    intro y hy
    have hG0 : G (WithLp.toLp 2 (g y, y)) = 0 := by
      rw [← normalGraphEmbedding_eq]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hG_supp h)
    simp [hG0]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_off_s, ← integral_neg]
  have hrew : (∫ y in s,
      -inner ℝ (G (WithLp.toLp 2 (g y, y))) (WithLp.toLp 2 ((1 : ℝ), -gradient g y))) =
      ∫ y in s, Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
        inner ℝ (Z (e.symm (TauCeti.normalGraphEmbedding g y)))
          (N (e.symm (TauCeti.normalGraphEmbedding g y))) := by
    refine setIntegral_congr_fun hs_meas fun y hy ↦ ?_
    have hsq_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hx_fr : e.symm (TauCeti.normalGraphEmbedding g y) ∈ frontier Ω :=
      (hmem_fr _ hy).mpr (by simp)
    have hvec : -WithLp.toLp 2 ((1 : ℝ), -gradient g y) =
        Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) •
          e.linear (N (e.symm (TauCeti.normalGraphEmbedding g y))) := by
      rw [hN_eq _ hx_fr, hnorm_formula y hy, smul_smul, mul_neg,
        mul_inv_cancel₀ hsq_pos.ne', neg_one_smul]
    rw [← inner_neg_right, ← normalGraphEmbedding_eq g y, hvec,
      real_inner_smul_right, smul_eq_mul]
    congr 1
    exact e.linearIsometryEquiv.inner_map_map _ _
  rw [hrew,
    ← TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      hs_meas (fun y _ ↦ hg_cd.differentiable (by norm_num) y)
      (fun z ↦ inner ℝ (Z (e.symm z)) (N (e.symm z)))]
  have himg : TauCeti.normalGraphEmbedding g '' s =
      e.symm ⁻¹' (frontier Ω ∩ e.symm '' TauCeti.normalCylinder a b) := by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hmem_fr _ hy).mpr (by simp), ⟨TauCeti.normalGraphEmbedding g y, hy, rfl⟩⟩
    · rintro ⟨hzfr, w, hw, hwz⟩
      have hzw : z = w := e.symm.injective hwz.symm; subst hzw
      have hfst : (WithLp.ofLp z).1 = g (WithLp.ofLp z).2 := (hmem_fr z hw).mp hzfr
      have hng : TauCeti.normalGraphEmbedding g z.snd = z := by
        rw [normalGraphEmbedding_eq]
        exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
      refine ⟨z.snd, ?_, hng⟩
      change z.snd ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
      rwa [mem_preimage, hng]
  rw [himg, hfin]
  have hmp : MeasurePreserving e.symm μHE[n] μHE[n] :=
    e.symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
  rw [hmp.setIntegral_preimage_emb e.symm.toHomeomorph.measurableEmbedding
    (fun x ↦ inner ℝ (Z x) (N x)) (frontier Ω ∩ e.symm '' TauCeti.normalCylinder a b)]
  have hmeas_cyl : MeasurableSet (e.symm '' TauCeti.normalCylinder a b) :=
    (e.symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder a b)).measurableSet
  rw [← integral_indicator (isClosed_frontier.measurableSet.inter hmeas_cyl),
    ← integral_indicator isClosed_frontier.measurableSet]
  congr 1; funext x
  by_cases hxc : x ∈ e.symm '' TauCeti.normalCylinder a b
  · by_cases hxfr : x ∈ frontier Ω <;> simp [hxfr, hxc]
  · have hZ0 : Z x = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hxc (hZsupp h)
    by_cases hxfr : x ∈ frontier Ω <;> simp [hxfr, hxc, hZ0]

/-- **Outward Gauss–Green Divergence Theorem on `C^2` Bounded Open Sets**: for `1 ≤ n`, any
`C^2` bounded nonempty open set `Ω ⊆ ℝ^{n+1}` with outward unit normal `ν`, and any vector field
`Z ∈ C^1(ℝ^{n+1}, ℝ^{n+1})`,
`∫_{x ∈ Ω} div Z(x) dx = ∫_{x ∈ frontier Ω} ⟪Z(x), ν(x)⟫ dμHE[n](x)`. -/
theorem gaussGreen_c2BoundedOpen {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν)
    {Z : Euc[n + 1] → Euc[n + 1]} (hZ : ContDiff ℝ 1 Z) :
    (∫ x in Ω, ∑ i : Fin (n + 1), inner ℝ (fderiv ℝ Z x e[i]) e[i]) =
      ∫ x in frontier Ω, inner ℝ (Z x) (ν x) ∂μHE[n] := by
  classical
  obtain ⟨N, hN_cd, _, hN_eq⟩ := exists_global_c1_outwardNormal hΩ hν
  have hdiv_eq : ∀ x, (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ Z x e[i]) e[i]) =
      TauCeti.PDE.divVec Z x := fun x ↦ by
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)]
    simp [EuclideanSpace.basisFun_apply]
  simp_rw [hdiv_eq]
  have hchart_at : ∀ x₀ ∈ frontier Ω,
      ∃ (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])) (g : Euc[n] → ℝ) (a b : ℝ),
        x₀ ∈ e.symm '' TauCeti.normalCylinder a b ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ 2 g ∧
        (∀ z ∈ TauCeti.normalCylinder a b,
          e.symm z ∈ Ω ↔ g (WithLp.ofLp z).2 < (WithLp.ofLp z).1) ∧
        (∀ z ∈ TauCeti.normalCylinder a b,
          e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
        (∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
          e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
            -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y)) := by
    intro x₀ hx₀
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, -, -, hmem_Ω, hmem_fr, -, hnorm_f⟩ :=
      exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hν hx₀
    exact ⟨e, g, a, b, ⟨0, TauCeti.zero_mem_normalCylinder ha hb,
      by rw [← hex, e.symm_apply_apply]⟩, ha, hb, hg_cd, hmem_Ω, hmem_fr, hnorm_f⟩
  choose e g a b hx_cyl ha hb hg_cd hmem_Ω hmem_fr hnorm_f using hchart_at
  obtain ⟨t, ht⟩ := hΩ.isCompact_frontier.elim_finite_subcover
    (fun x : frontier Ω ↦ (e x.val x.property).symm '' TauCeti.normalCylinder
        (a x.val x.property) (b x.val x.property))
    (fun x ↦ (e x.val x.property).symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder _ _))
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_cyl x hx⟩)
  let U : Option t → Set Euc[n + 1] := fun
    | none => Ω
    | some i => (e i.val.val i.val.property).symm '' TauCeti.normalCylinder
        (a i.val.val i.val.property) (b i.val.val i.val.property)
  have hU_open : ∀ i : Option t, IsOpen (U i) := by
    rintro (_ | i)
    · exact hΩ.1
    · exact (e i.val.val i.val.property).symm.toHomeomorph.isOpenMap _
        (TauCeti.isOpen_normalCylinder _ _)
  have hU_bdd : ∀ i : Option t, Bornology.IsBounded (U i) := by
    rintro (_ | i)
    · exact hΩ.2.1
    · exact (e i.val.val i.val.property).symm.lipschitzWith.isBounded_image
        (TauCeti.isBounded_normalCylinder _ _)
  have hU_cov : closure Ω ⊆ ⋃ i : Option t, U i := fun x hx ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact mem_iUnion.mpr ⟨none, hxΩ⟩
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.1.interior_eq]⟩
      obtain ⟨i, hit, hxi⟩ := mem_iUnion₂.mp (ht hxfr)
      exact mem_iUnion.mpr ⟨some ⟨i, hit⟩, hxi⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, Euc[n + 1]) isClosed_closure U hU_open hU_cov
  have hχ_cs : ∀ i : Option t, HasCompactSupport (χ i) := fun i ↦
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hU_bdd i).subset (hχ i))
  have hχ_sum : ∀ x ∈ closure Ω, ∑ i : Option t, χ i x = 1 := fun x hx ↦ by
    simpa [finsum_eq_sum_of_fintype] using χ.sum_eq_one hx
  let Zi : Option t → Euc[n + 1] → Euc[n + 1] := fun i x ↦ χ i x • Z x
  have hZi_cd : ∀ i, ContDiff ℝ 1 (Zi i) := fun i ↦
    ((χ i).contMDiff.contDiff.of_le (by simp)).smul hZ
  have hZi_cs : ∀ i, HasCompactSupport (Zi i) := fun i ↦ (hχ_cs i).smul_right
  have hdiv_of_fderiv0 : ∀ {W : Euc[n + 1] → Euc[n + 1]} {x : Euc[n + 1]},
      fderiv ℝ W x = 0 → TauCeti.PDE.divVec W x = 0 := fun {W x} h0 ↦ by
    rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ), h0]
    simp
  have hZi_gg : ∀ i : Option t,
      ∫ x in Ω, TauCeti.PDE.divVec (Zi i) x =
        ∫ x in frontier Ω, inner ℝ (Zi i x) (N x) ∂μHE[n] := by
    rintro (_ | i)
    · have hsupp : tsupport (Zi none) ⊆ Ω := (tsupport_smul_subset_left _ _).trans (hχ none)
      have hdiv0 : ∀ x ∉ Ω, TauCeti.PDE.divVec (Zi none) x = 0 := fun x hx ↦
        hdiv_of_fderiv0 (fderiv_of_notMem_tsupport ℝ fun h ↦ hx (hsupp h))
      have hlhs : ∫ x in Ω, TauCeti.PDE.divVec (Zi none) x = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hdiv0]
        exact TauCeti.PDE.integral_divVec_eq_zero (hZi_cd none) (hZi_cs none)
      have hrhs : ∫ x in frontier Ω, inner ℝ (Zi none x) (N x) ∂μHE[n] = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hxfr
        have hnot : x ∉ tsupport (Zi none) := fun h ↦ hxfr.2 (hΩ.1.interior_eq.symm ▸ hsupp h)
        simp [image_eq_zero_of_notMem_tsupport hnot]
      rw [hlhs, hrhs]
    · exact gaussGreen_local_c2Chart hΩ.1 hN_eq (hg_cd i.val.val i.val.property)
        (hmem_Ω i.val.val i.val.property) (hmem_fr i.val.val i.val.property)
            (hnorm_f i.val.val i.val.property)
        (hZi_cd (some i)) (hZi_cs (some i))
        ((tsupport_smul_subset_left _ _).trans (hχ (some i)))
  have hdiv_sum : ∀ x ∈ Ω, TauCeti.PDE.divVec Z x =
      ∑ i : Option t, TauCeti.PDE.divVec (Zi i) x := fun x hx ↦ by
    have hev : Z =ᶠ[𝓝 x] fun y ↦ ∑ i : Option t, Zi i y := by
      filter_upwards [hΩ.1.mem_nhds hx] with y hy
      simp only [Zi, ← Finset.sum_smul, hχ_sum y (subset_closure hy), one_smul]
    have h1 : TauCeti.PDE.divVec Z x =
        TauCeti.PDE.divVec (fun y ↦ ∑ i : Option t, Zi i y) x := by
      rw [TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ),
        TauCeti.PDE.divVec_eq_sum_orthonormalBasis (EuclideanSpace.basisFun (Fin (n + 1)) ℝ),
        hev.fderiv_eq]
    rw [h1, TauCeti.PDE.divVec_sum Finset.univ fun i _ ↦ (hZi_cd i).differentiable one_ne_zero x]
  have hint_vol : ∀ i : Option t, IntegrableOn (TauCeti.PDE.divVec (Zi i)) Ω := fun i ↦
    ((TauCeti.PDE.continuous_divVec (hZi_cd i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hZi_cs i) fun x hx ↦ by
        by_contra hnot
        exact hx (hdiv_of_fderiv0 (fderiv_of_notMem_tsupport ℝ hnot)))).integrableOn
  have hfin_fr : Fact (μHE[n] (frontier Ω) < ⊤) := ⟨hΩ.measure_frontier_lt_top⟩
  have hint_surf : ∀ i : Option t,
      IntegrableOn (fun x ↦ inner ℝ (Zi i x) (N x)) (frontier Ω) μHE[n] := fun i ↦ by
    have hcont : Continuous (fun x ↦ inner ℝ (Zi i x) (N x)) :=
      (hZi_cd i).continuous.inner hN_cd.continuous
    obtain ⟨C, hC⟩ := hΩ.isCompact_frontier.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable C ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
    exact hC x hx
  have hvol_eq : ∫ x in Ω, TauCeti.PDE.divVec Z x =
      ∑ i : Option t, ∫ x in Ω, TauCeti.PDE.divVec (Zi i) x := by
    rw [setIntegral_congr_fun hΩ.1.measurableSet hdiv_sum,
      integral_finsetSum _ fun i _ ↦ hint_vol i]
  have hsurf_eq : ∫ x in frontier Ω, inner ℝ (Z x) (ν x) ∂μHE[n] =
      ∑ i : Option t, ∫ x in frontier Ω, inner ℝ (Zi i x) (N x) ∂μHE[n] := by
    rw [← integral_finsetSum _ fun i _ ↦ hint_surf i]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ ?_
    simp only [Zi, ← sum_inner, ← Finset.sum_smul, hχ_sum x (frontier_subset_closure hx),
      one_smul, hN_eq x hx]
  rw [hvol_eq, hsurf_eq]
  exact Finset.sum_congr rfl fun i _ ↦ hZi_gg i

/-- **First Minkowski Identity**: for `1 ≤ n` and any `C^2` bounded nonempty open set
`Ω ⊆ ℝ^{n+1}` with outward unit normal `ν`,
`(n + 1) * euclideanVolume n Ω = ∫_{x ∈ frontier Ω} ⟪x, ν(x)⟫ dμHE[n](x)`. -/
theorem first_minkowski_c2BoundedOpen {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν) :
    ((n : ℝ) + 1) * euclideanVolume n Ω =
      ∫ x in frontier Ω, inner ℝ x (ν x) ∂μHE[n] := by
  have hgg := gaussGreen_c2BoundedOpen hn hΩ hν (Z := fun x ↦ x) contDiff_id
  have hdiv : ∀ x : Euc[n + 1],
      (∑ i : Fin (n + 1), inner ℝ (fderiv ℝ (fun y : Euc[n + 1] ↦ y) x e[i]) e[i]) =
        (n : ℝ) + 1 := fun x ↦ by
    rw [fderiv_fun_id]
    simp [PiLp.norm_single, Finset.sum_const, nsmul_eq_mul]
  simp_rw [hdiv] at hgg
  rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm, ← euclideanVolume_def] at hgg
  exact hgg

end GaussGreenAndMinkowski

end HypersurfaceRigidity

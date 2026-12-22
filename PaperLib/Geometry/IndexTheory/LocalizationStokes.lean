/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.CartanLocalization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Lie.FundamentalVectorField
import PaperLib.Geometry.IndexTheory.InvariantOneForm
import PaperLib.Geometry.IndexTheory.PrimitiveStokes
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Stokes Localization Limits for Berline–Vergne Equivariant Localization

Assembles the adapted invariant one-form (`InvariantOneForm`) and the boundaryless Stokes cutoff
identity (`PrimitiveStokes`) to evaluate the localization limit for positive even dimensions
`2 * (m' + 1)`.

## Main declarations

- `TauCeti.berlineVergne_equivariant_localization_succ`: positive-dimensional Berline–Vergne
  equivariant localization identity obtained by passing the Stokes cutoff integral to the limit.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open ContinuousAlternatingMap (wedge wedge_def pairedWedge constOfIsEmpty)
open scoped ContDiff Manifold

namespace TauCeti
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

private def castRough {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) : RoughForm I M ℝ b := h ▸ φ

private lemma castRough_apply {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) (x : M)
    (v : Fin b → TangentSpace I x) : castRough h φ x v = φ x (v ∘ Fin.cast h) := by subst h; rfl

private lemma castAlt_apply {a b : ℕ} (h : a = b) (f : E [⋀^Fin a]→L[ℝ] ℝ) (v : Fin b → E) :
    (h ▸ f : E [⋀^Fin b]→L[ℝ] ℝ) v = f (v ∘ Fin.cast h) := by subst h; rfl

private lemma tsupport_castRough {a b : ℕ} (h : a = b) (φ : RoughForm I M ℝ a) :
    tsupport (α := E [⋀^Fin b]→L[ℝ] ℝ) (castRough h φ) =
      tsupport (α := E [⋀^Fin a]→L[ℝ] ℝ) φ := by subst h; rfl

private lemma continuousAt_cast {X : Type*} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    {f : X → E [⋀^Fin a]→L[ℝ] ℝ} {x : X} (hf : ContinuousAt f x) :
    ContinuousAt (fun y ↦ (h ▸ f y : E [⋀^Fin b]→L[ℝ] ℝ)) x := by subst h; exact hf

private lemma tsupport_subset_of_zero_outside {X Y : Type*} [TopologicalSpace X] [Zero Y]
    {S : Set X} (hSc : IsClosed S) {f : X → Y} (h0 : ∀ x ∉ S, f x = 0) :
    tsupport f ⊆ S :=
  closure_minimal (fun x hx ↦ by_contra fun h ↦ hx (h0 x h)) hSc

end

/-- Positive-dimensional Atiyah–Bott–Berline–Vergne equivariant localization (`m = m' + 1`). -/
theorem berlineVergne_equivariant_localization_succ
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
    [TopologicalSpace HG] (IG : ModelWithCorners ℝ EG HG) [TopologicalSpace G] [ChartedSpace HG G]
    [Group G] [LieGroup IG ∞ G] [CompactSpace G] [T2Space G] [BoundarylessManifold IG G]
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M] [T2Space M] [MulAction G M]
    [ContMDiffSMul IG I ∞ G M] {m' : ℕ}
    (o : Manifold.Orientation I M (Fin (2 * (m' + 1))))
    (X : GroupLieAlgebra IG G) (w : M → Fin (m' + 1) → ℝ)
    (s : Finset M) (hs : ∀ p, p ∈ s ↔ fundamentalVectorField I X p = 0)
    (b : ∀ p ∈ s, Module.Basis (Fin (2 * (m' + 1))) ℝ E)
    (hb_or : ∀ p (hp : p ∈ s), (b p hp).orientation = o.orientationAt p)
    (hb_mat : ∀ p (hp : p ∈ s),
      LinearMap.toMatrix (b p hp) (b p hp)
        (-((deriv (fun t : ℝ ↦ (mfderiv I I
          (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p : E →L[ℝ] E))
          0 : E →L[ℝ] E)).toLinearMap) = rotationSkewMatrix (w p))
    (hnd : ∀ p ∈ s, ∀ j : Fin (m' + 1), w p j ≠ 0)
    (η : (k : Fin (m' + 2)) → SmoothForm I M ℝ (2 * k.val))
    (hη : ∀ k : Fin (m' + 1),
      mextDeriv (η k.castSucc).val =
          RoughForm.interior (fundamentalVectorField I X) (η k.succ).val) :
    integralTopForm o (η (Fin.last (m' + 1))).val =
      ∑ p ∈ s, (2 * Real.pi) ^ (m' + 1) * ((η 0).val p 0) / ∏ j : Fin (m' + 1), w p j := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨r, hr, B₀, b₁₀, e₀, α, hBs₀, hBp₀, hTs₀, hbo₀, hbr₀, hpe₀, hep₀, het₀, hed₀, hes₀,
    hey₀, hev₀, heo₀, hαi, hαp, hαl₀⟩ :=
    exists_linearization_and_invariant_oneForm IG I o X s hs b hb_or
  obtain ⟨ρ, hρs, hρr, hρ1, hρ0⟩ := exists_smooth_radial_cutoff
  let ε : ℕ → ℝ := fun n ↦ r / ((n : ℝ) + 2)
  have hεp : ∀ n, 0 < ε n := fun _ ↦ div_pos hr (by positivity)
  have hεle : ∀ n, ε n ≤ r / 2 := fun n ↦
    div_le_div_of_nonneg_left hr.le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hεb : ∀ n, ε n ∈ Icc 0 (r / 2) := fun n ↦ ⟨(hεp n).le, hεle n⟩
  have hεlt : ∀ n, ε n < r := fun n ↦ (hεle n).trans_lt (half_lt_self hr)
  have hε0 : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let η_top : SmoothForm I M ℝ (2 * (m' + 1)) := η (Fin.last (m' + 1))
  let dα : SmoothForm I M ℝ 2 := ⟨mextDeriv α.val, mextDeriv_mem_smoothBundleForms α.property⟩
  let γ : (j : ℕ) → RoughForm I M ℝ (2 * j + 1) := fun j y ↦
    -((α.val y ![fundamentalVectorField I X y]) ^ (j + 1))⁻¹ •
      (SmoothForm.wedge (SmoothForm.wedgePow dα j) α).val y
  let β : RoughForm I M ℝ (2 * m' + 1) := ∑ k : Fin (m' + 1),
    castRough (by omega : 2 * (m' - k.val) + 1 + 2 * k.val = 2 * m' + 1)
      ((γ (m' - k.val)).wedge (η k.castSucc).val)
  let ρ_M : ℕ → ∀ p ∈ s, M → ℝ := fun n p hp ↦
    Set.indicator (e₀ p hp).source fun y ↦ ρ (B₀ p hp (e₀ p hp y) (e₀ p hp y) / (ε n) ^ 2)
  let f n (p : {p // p ∈ s}) : RoughForm I M ℝ (2 * (m' + 1)) :=
      fun y ↦ ρ_M n p.val p.property y • η_top.val y
  have hloc : ∀ p : {p // p ∈ s},
      Tendsto (fun n ↦ integralTopForm o (f n p)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ integralTopForm o
        (castRough (by omega : 0 + 1 + (2 * m' + 1) = 2 * (m' + 1))
          ((mextDeriv (RoughForm.ofFunction I (ρ_M n p.val p.property))).wedge β)))
        atTop (𝓝 ((2 * Real.pi) ^ (m' + 1) * ((η 0).val p.val 0) / ∏ j : Fin (m' +
            1), w p.val j)) := by
    rintro ⟨p, hp⟩
    let B := B₀ p hp; let b₁ := b₁₀ p hp; let e := e₀ p hp
    let T : E →L[ℝ] E := deriv (fun t : ℝ ↦ (mfderiv I I
      (fun y : M ↦ mulInvariantExp (I := IG) (G := G) (t • X) • y) p : E →L[ℝ] E)) 0
    have hBp := hBp₀ p hp; have het := het₀ p hp; have hes := hes₀ p hp
    let μ := b₁.addHaar; let ev := ContinuousAlternatingMap.apply ℝ E ℝ b₁
    have hBcd : ContDiff ℝ ∞ (fun z : E ↦ B z z) :=
      B.isBoundedBilinearMap.contDiff.comp (contDiff_id.prodMk contDiff_id)
    have hBc := hBcd.continuous
    have hBnn : ∀ z, 0 ≤ B z z := fun z ↦ if h0 : z = 0 then by simp [h0] else (hBp z h0).le
    let K₀ := {z : E | B z z ≤ 3 / 4}
    have hK₀ := isCompact_closed_sublevel_bilinear hBp (3 / 4)
    have htz : ∀ {t z}, t ∈ Icc 0 (r / 2) → z ∈ K₀ → t • z ∈ e.target := fun {t z} ht hz ↦ by
      rw [het]; change B (t • z) (t • z) < r ^ 2; simp only [map_smul, smul_apply, smul_eq_mul]
      have hz' : B z z ≤ 3 / 4 := hz
      nlinarith [mul_le_mul ht.2 ht.2 ht.1 (half_pos hr).le, sq_pos_of_pos hr, hBnn z]
    have hpb_c : ∀ {k} (φ : SmoothForm I M ℝ k) {u}, u ∈ e.target →
        ContinuousAt (Y := E [⋀^Fin k]→L[ℝ] ℝ) (mpullback 𝓘(ℝ, E) I e.symm φ.val) u := by
      intro k φ u hu
      exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace (s := univ)
        ((((φ.contMDiff _).of_le (by simp : (0 : WithTop ℕ∞) ≤ ∞)).mpullback_form
          (((hey₀ p hp _ hu).contMDiffAt (e.open_target.mem_nhds hu)).of_le
            (by simp : (1 : WithTop ℕ∞) ≤ ∞)) (by simp)).contMDiffWithinAt)).continuousWithinAt
        |>.continuousAt univ_mem
    have hesd : ∀ {y}, y ∈ e.source → MDifferentiableAt I 𝓘(ℝ, E) e y := fun hy ↦
      ((hes _ hy).contMDiffAt (e.open_source.mem_nhds hy)).mdifferentiableAt (by simp)
    have hpb_id : ∀ {k} (φ : RoughForm I M ℝ k) {y}, y ∈ e.source →
        mpullback I 𝓘(ℝ, E) e (mpullback 𝓘(ℝ, E) I e.symm φ) y = φ y := by
      intro k φ y hy
      rw [← mpullback_comp_at (hesd hy) (((hey₀ p hp _ (e.map_source hy)).contMDiffAt
        (e.open_target.mem_nhds (e.map_source hy))).mdifferentiableAt (by simp)) φ]
      have hev : (e.symm ∘ e) =ᶠ[𝓝 y] id :=
        eventually_of_mem (e.open_source.mem_nhds hy) fun _ hz ↦ e.left_inv hz
      ext v; rw [mpullback_apply, Function.comp_apply, e.left_inv hy, hev.mfderiv_eq, mfderiv_id]
      rfl
    have hchart : ∀ {S : Set E}, IsCompact S → S ⊆ e.target →
        ∀ (φ : E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ), Continuous φ → tsupport φ ⊆ S →
          ∀ {ψ : RoughForm I M ℝ (2 * (m' + 1))},
            tsupport (α := E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ) ψ ⊆ e.source →
            (∀ y ∈ e.source, ∀ v, ψ y v = φ (e y) (fun i ↦ mfderiv I 𝓘(ℝ, E) e y (v i))) →
            integralTopForm o ψ = ∫ u, φ u b₁ ∂μ := by
      intro S hSc hSs φ hφc hφs ψ hψs hψφ
      let φ_r : RoughForm 𝓘(ℝ, E) E ℝ (2 * (m' + 1)) := φ
      have hsm : IsSmoothForm 𝓘(ℝ, E) 0 φ_r :=
        isSmoothForm_modelSpace_iff.mpr (contDiff_zero.mpr hφc)
      have hcp := hSc.of_isClosed_subset (isClosed_tsupport _) hφs
      rw [e.integralTopForm_of_eq_mpullback_of_isOrientationPreservingAt (eqOn_refl _ _) (heo₀ p hp)
          (hsm.integrableTopForm hcp b₁) (hφs.trans hSs) hψs
          (fun y hy ↦ by ext v; rw [mpullback_apply]; exact hψφ y hy v),
        integralTopForm_model_eq_integral _ _ hsm hcp b₁ rfl]; rfl
    have hrescale : ∀ (F : E → ℝ) (n : ℕ),
        ∫ u, F u ∂μ = (ε n) ^ (2 * (m' + 1)) * ∫ z, F (ε n • z) ∂μ := fun F n ↦ by
      rw [Measure.integral_comp_smul_of_nonneg (μ := μ) F (ε n) (hR := (hεp n).le),
        show Module.finrank ℝ E = 2 * (m' + 1) by simpa using o.card_eq.symm, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (hεp n).ne'), one_mul]
    have hdct : ∀ {S : Set E}, IsCompact S → ∀ (d : ℕ)
        (Φ : ℝ → E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ), (∀ t, ∀ z ∉ S, Φ t z = 0) →
        (∀ {t z}, t ∈ Icc 0 (r / 2) → z ∈ S → ContinuousAt (fun q : ℝ × E ↦ Φ q.1 q.2) (t, z)) →
        (∀ t ∈ Icc 0 (r / 2), Continuous (Φ t)) ∧
        Tendsto (fun n ↦ ∫ z, (ε n) ^ d * Φ (ε n) z b₁ ∂μ) atTop
          (𝓝 (∫ z, (0 : ℝ) ^ d * Φ 0 z b₁ ∂μ)) := by
      intro S hSc d Φ hΦ0 hΦca
      have hΦc : ∀ t ∈ Icc 0 (r / 2), Continuous (Φ t) := fun t ht ↦
        continuous_iff_continuousAt.mpr fun z ↦ by
          by_cases hz : z ∈ S
          · exact (hΦca ht hz).comp (continuousAt_const.prodMk continuousAt_id)
          · exact continuousAt_const.congr <|
              eventually_of_mem (hSc.isClosed.isOpen_compl.mem_nhds hz) fun x hx ↦ (hΦ0 t x hx).symm
      have hco : ContinuousOn (fun q : ℝ × E ↦ q.1 ^ d * Φ q.1 q.2 b₁) (Icc 0 (r / 2) ×ˢ S) :=
        fun _ h ↦ ((continuous_fst.pow d).continuousAt.mul
          (ev.continuous.continuousAt.comp (hΦca h.1 h.2))).continuousWithinAt
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod hSc).exists_bound_of_continuousOn hco
      refine ⟨hΦc, tendsto_integral_of_dominated_convergence
        (F := fun n z ↦ (ε n) ^ d * Φ (ε n) z b₁) (f := fun z ↦ (0 : ℝ) ^ d * Φ 0 z b₁)
        (S.indicator fun _ ↦ max C 0)
        (fun n ↦ (continuous_const.mul (ev.continuous.comp (hΦc _ (hεb n)))).aestronglyMeasurable)
        ((integrableOn_const (hs := hSc.measure_lt_top.ne)).integrable_indicator
          hSc.isClosed.measurableSet)
        (fun n ↦ ae_of_all μ fun z ↦ by
          by_cases hz : z ∈ S
          · rw [indicator_of_mem hz]
            exact (hC (ε n, z) ⟨hεb n, hz⟩).trans (le_max_left _ _)
          · simp [indicator_of_notMem hz, hΦ0 (ε n) z hz])
        (ae_of_all μ fun z ↦ by
          by_cases hz : z ∈ S
          · exact (hco (0, z) ⟨⟨le_rfl, (half_pos hr).le⟩, hz⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (hε0.prodMk_nhds tendsto_const_nhds) (.of_forall fun n ↦ ⟨hεb n, hz⟩))
          · simp [hΦ0 _ z hz])⟩
    have hpr := fun n ↦ radial_cutoff_in_chart_props hBp het hes hρs hρ1 hρ0 (hεp n) (hεlt n)
    refine ⟨?_, ?_⟩
    · let η_fn : E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := mpullback 𝓘(ℝ, E) I e.symm η_top.val
      let Φ₀ : ℝ → E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := fun t z ↦ ρ (B z z) • η_fn (t • z)
      have hΦ0 : ∀ t, ∀ z ∉ K₀, Φ₀ t z = 0 := fun _ z hz ↦ by
        dsimp only [Φ₀]; rw [hρ0 _ (not_le.mp hz).le, zero_smul]
      obtain ⟨hΦc, hlim⟩ := hdct hK₀ (2 * (m' + 1)) Φ₀ hΦ0 fun ht hz ↦
        ((hρs.continuous.comp hBc).comp continuous_snd).continuousAt.smul
          ((hpb_c η_top (htz ht hz)).comp (f := fun q : ℝ × E ↦ q.1 • q.2)
            (continuous_fst.smul continuous_snd).continuousAt)
      have h0 : ∫ z, (0 : ℝ) ^ (2 * (m' + 1)) * Φ₀ 0 z b₁ ∂μ = 0 := by simp
      rw [← h0]; refine hlim.congr fun n ↦ Eq.symm ?_
      let φ_n : E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := fun u ↦ ρ (B u u / (ε n) ^ 2) • η_fn u
      have hφeq : φ_n = fun u ↦ Φ₀ (ε n) ((ε n)⁻¹ • u) := funext fun u ↦ by
        dsimp only [φ_n, Φ₀]
        rw [smul_inv_smul₀ (hεp n).ne', map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        congr 2; field_simp [(hεp n).ne']
      have hKnc := hK₀.image (continuous_const_smul (ε n))
      rw [hchart hKnc (by rintro _ ⟨z, hz, rfl⟩; exact htz (hεb n) hz) φ_n
        (hφeq ▸ (hΦc _ (hεb n)).comp (continuous_const_smul _))
        (tsupport_subset_of_zero_outside hKnc.isClosed fun u hu ↦ by
          rw [hφeq]; exact hΦ0 _ _ fun hm ↦ hu ⟨_, hm, smul_inv_smul₀ (hεp n).ne' u⟩)
        (ψ := f n ⟨p, hp⟩)
        ((tsupport_subset_of_zero_outside (isClosed_tsupport (ρ_M n p hp)) fun y hy ↦ by
          dsimp only [f]; rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]; rfl).trans
          ((hpr n).2.1.trans (hpr n).2.2.1))
        (fun y hy v ↦ by
          have h1 := congrArg (fun f ↦ f v) (hpb_id η_top.val hy)
          rw [mpullback_apply] at h1
          change ρ_M n p hp y * η_top.val y v = ρ (B (e y) (e y) / (ε n) ^ 2) *
            mpullback 𝓘(ℝ, E) I e.symm η_top.val (e y) (fun i ↦ mfderiv I 𝓘(ℝ, E) e y (v i))
          rw [h1]; simp [ρ_M, indicator_of_mem hy, B, e]),
        hrescale _ n, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all μ fun z ↦ by simp [hφeq, inv_smul_smul₀ (hεp n).ne'])
    · let η_fn : (k : Fin (m' + 1)) → E → E [⋀^Fin (2 * k.val)]→L[ℝ] ℝ :=
        fun k ↦ mpullback 𝓘(ℝ, E) I e.symm (η k.castSucc).val
      let A := {z : E | 1 / 4 ≤ B z z ∧ B z z ≤ 3 / 4}
      have hAc : IsCompact A := hK₀.of_isClosed_subset
        ((isClosed_le continuous_const hBc).inter (isClosed_le hBc continuous_const))
        fun _ hz ↦ hz.2
      have hAnz : ∀ z ∈ A, B (T z) (T z) ≠ 0 := fun z hz ↦
        (hBp (T z) fun hT0 ↦ by
          have hz0 : z = 0 := (LinearMap.equivOfDetNeZero (-T.toLinearMap) (by
            rw [← LinearMap.det_toMatrix (b p hp), hb_mat p hp, det_rotationSkewMatrix]
            exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (hnd p hp j))).injective
            (by simpa [LinearMap.equivOfDetNeZero] using hT0.trans (map_zero T).symm)
          subst hz0; simp [A] at hz; linarith [hz.1]).ne'
      let dρ₁ : E → E [⋀^Fin 1]→L[ℝ] ℝ :=
        extDeriv fun u : E ↦ constOfIsEmpty ℝ E (Fin 0) (ρ (B u u))
      have hdρ₁c : Continuous dρ₁ := by
        let ι := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
        rw [show dρ₁ = fun u ↦ ι (fderiv ℝ (fun x : E ↦ ρ (B x x)) u) by
          ext u v; simp [dρ₁, ι, extDeriv_constOfIsEmpty]]
        exact ι.continuous.comp
          ((hρs.comp hBcd).fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).continuous
      have hdρ₁0 : ∀ z ∉ A, dρ₁ z = 0 := fun z hz ↦ by
        have hc : ∀ (c : ℝ) {U : Set E}, IsOpen U → z ∈ U → (∀ u ∈ U, ρ (B u u) = c) →
            dρ₁ z = 0 := by
          intro c U hU hzU h
          have hev : (fun u ↦ constOfIsEmpty ℝ E (Fin 0) (ρ (B u u))) =ᶠ[𝓝 z]
              fun _ ↦ constOfIsEmpty ℝ E (Fin 0) c :=
            eventually_of_mem (hU.mem_nhds hzU) fun u hu ↦ by dsimp only; rw [h u hu]
          dsimp only [dρ₁]; rw [hev.extDeriv_eq, ContinuousAlternatingMap.extDeriv_const]; rfl
        rcases not_and_or.mp hz with h | h
        · exact hc 1 (isOpen_lt hBc continuous_const) (not_le.mp h) fun u hu ↦
            hρ1 _ ⟨by linarith [hBnn u], hu.le⟩
        · exact hc 0 (isOpen_lt continuous_const hBc) (not_le.mp h) fun u hu ↦ hρ0 _ hu.le
      let Ψ : (k : Fin (m' + 1)) → ℝ → E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := fun k t z ↦
        (by omega : 1 + (2 * (m' - k.val) + 1 + 2 * k.val) = 2 * (m' + 1)) ▸
          wedge (dρ₁ z) (wedge (modelGamma B T (m' - k.val) z) (η_fn k (t • z)))
      have hΨ0 : ∀ k t, ∀ z ∉ A, Ψ k t z = 0 := fun k t z hz ↦ by
        ext v; dsimp only [Ψ]
        rw [castAlt_apply, hdρ₁0 z hz, wedge_def, ContinuousAlternatingMap.pairedWedge_zero_left]
        rfl
      have hΨd : ∀ k, (∀ t ∈ Icc 0 (r / 2), Continuous (Ψ k t)) ∧
          Tendsto (fun n ↦ ∫ z, (ε n) ^ (2 * k.val) * Ψ k (ε n) z b₁ ∂μ) atTop
            (𝓝 (∫ z, (0 : ℝ) ^ (2 * k.val) * Ψ k 0 z b₁ ∂μ)) := fun k ↦
        hdct hAc (2 * k.val) (Ψ k) (hΨ0 k) fun {t z} ht hz ↦ by
          have hcw : ∀ {a b} {φ : ℝ × E → E [⋀^Fin a]→L[ℝ] ℝ} {ψ : ℝ × E → E [⋀^Fin b]→L[ℝ] ℝ},
              ContinuousAt φ (t, z) → ContinuousAt ψ (t, z) →
              ContinuousAt (fun q ↦ wedge (φ q) (ψ q)) (t, z) := by
            intro a b φ ψ hφ hψ
            exact (((ContinuousAlternatingMap.pairedWedgeCLM (E := E) (k := a) (l := b)
              (ContinuousLinearMap.mul ℝ ℝ)).continuous.continuousAt.comp hφ).clm_apply hψ).congr <|
              .of_forall fun _ ↦ by simp [wedge_def]
          have hopen : IsOpen {x : E | B (T x) (T x) ≠ 0} := isOpen_ne.preimage
            (B.isBoundedBilinearMap.continuous.comp (T.continuous.prodMk T.continuous))
          have h2 : ContinuousAt (modelGamma B T (m' - k.val)) z :=
            (contDiffOn_modelGamma B T (m' - k.val) z (hAnz z hz)).continuousWithinAt.continuousAt
              (hopen.mem_nhds (hAnz z hz))
          exact continuousAt_cast (by omega : 1 + (2 * (m' - k.val) + 1 + 2 * k.val) = 2 * (m' + 1))
            (hcw (hdρ₁c.comp continuous_snd).continuousAt
              (hcw (ContinuousAt.comp (g := modelGamma B T (m' - k.val)) (f := fun q : ℝ × E ↦ q.2)
                  h2 continuousAt_snd)
                ((hpb_c (η k.castSucc) (htz ht hz.2)).comp (f := fun tz : ℝ × E ↦ tz.1 • tz.2)
                  (continuous_fst.smul continuous_snd).continuousAt)))
      have hpull : ∀ n, integralTopForm o
          (castRough (by omega : 0 + 1 + (2 * m' + 1) = 2 * (m' + 1))
            ((mextDeriv (RoughForm.ofFunction I (ρ_M n p hp))).wedge β)) =
          ∑ k : Fin (m' + 1), ∫ z, (ε n) ^ (2 * k.val) * Ψ k (ε n) z b₁ ∂μ := fun n ↦ by
        let g_ε : E → ℝ := fun u ↦ ρ (B u u / (ε n) ^ 2)
        let dρ_ε : E → E [⋀^Fin 1]→L[ℝ] ℝ := extDeriv fun u : E ↦ constOfIsEmpty ℝ E (Fin 0) (g_ε u)
        let φ_k : Fin (m' + 1) → E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := fun k u ↦
          (by omega : 1 + (2 * (m' - k.val) + 1 + 2 * k.val) = 2 * (m' + 1)) ▸
            wedge (dρ_ε u) (wedge (modelGamma B T (m' - k.val) u) (η_fn k u))
        let φ_n : E → E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ := fun u ↦ ∑ k, φ_k k u
        have hsc : ∀ k z, (ε n) ^ (2 * (m' + 1)) • φ_k k (ε n • z) =
            (ε n) ^ (2 * k.val) • Ψ k (ε n) z := fun k z ↦ by
          have hd : 1 + (2 * (m' - k.val) + 1 + 2 * k.val) = 2 * (m' + 1) := by omega
          have hsm : ∀ {d} (Φ : E [⋀^Fin d]→L[ℝ] ℝ),
              Φ.compContinuousLinearMap (ε n • ContinuousLinearMap.id ℝ E) = (ε n) ^ d • Φ :=
            fun Φ ↦ by
              ext v; change Φ (fun i ↦ ε n • v i) = _
              simpa [Finset.prod_const] using Φ.toMultilinearMap.map_smul_univ (fun _ ↦ ε n) v
          ext v; rw [smul_apply, smul_apply,
            smul_eq_mul, smul_eq_mul]; dsimp only [φ_k, Ψ]; rw [castAlt_apply hd, castAlt_apply hd]
          let Φ := wedge (dρ_ε (ε n • z))
            (wedge (modelGamma B T (m' - k.val) (ε n • z)) (η_fn k (ε n • z)))
          change (ε n) ^ (2 * (m' + 1)) * Φ (v ∘ Fin.cast hd) = _
          rw [← smul_eq_mul, ← smul_apply,
            show (ε n) ^ (2 * (m' + 1)) = (ε n) ^ (1 + (2 * (m' - k.val) + 1 + 2 * k.val)) from
              congrArg _ hd.symm, ← hsm Φ]
          simp only [Φ, dρ_ε, g_ε, dρ₁, wedge_def,
            ContinuousAlternatingMap.pairedWedge_compContinuousLinearMap,
            extDeriv_radialCutoff_comp_smul B hρs (hεp n).ne' z,
            modelGamma_compContinuousLinearMap_smul B T (m' - k.val) (hεp n).ne' z,
            hsm (η_fn k (ε n • z)), ContinuousAlternatingMap.pairedWedge_smul_right,
            smul_apply, smul_eq_mul]
        have hφ_eq : ∀ k, φ_k k = fun u ↦ ((ε n) ^ (2 * (m' + 1)))⁻¹ •
            ((ε n) ^ (2 * k.val) • Ψ k (ε n) ((ε n)⁻¹ • u)) := fun k ↦ funext fun u ↦ by
          have h := hsc k ((ε n)⁻¹ • u); rw [smul_inv_smul₀ (hεp n).ne'] at h
          rw [← h, inv_smul_smul₀ (pow_ne_zero _ (hεp n).ne')]
        have hAnc := hAc.image (continuous_const_smul (ε n))
        have hφ0 : ∀ k, ∀ u ∉ (ε n • ·) '' A, φ_k k u = 0 := fun k u hu ↦ by
          rw [hφ_eq]; dsimp only
          rw [hΨ0 k (ε n) _ fun hm ↦ hu ⟨_, hm, smul_inv_smul₀ (hεp n).ne' u⟩,
            smul_zero, smul_zero]
        have hφc : ∀ k, Continuous (φ_k k) := fun k ↦ by
          rw [hφ_eq k]
          exact ((((hΨd k).1 _ (hεb n)).comp (continuous_const_smul (ε n)⁻¹)).const_smul
            ((ε n) ^ (2 * k.val))).const_smul (((ε n) ^ (2 * (m' + 1)))⁻¹)
        rw [hchart hAnc (by rintro _ ⟨z, hz, rfl⟩; exact htz (hεb n) hz.2)
          φ_n (continuous_finsetSum Finset.univ fun k _ ↦ hφc k)
          (tsupport_subset_of_zero_outside hAnc.isClosed fun u hu ↦
            Finset.sum_eq_zero fun k _ ↦ hφ0 k u hu)
          (by
            rw [tsupport_castRough]
            refine (tsupport_subset_of_zero_outside (isClosed_tsupport (ρ_M n p hp))
              fun y hy ↦ ?_).trans ((hpr n).2.1.trans (hpr n).2.2.1)
            have hev0 : ∀ᶠ z in 𝓝 y, RoughForm.ofFunction I (ρ_M n p hp) z =
                (0 : RoughForm I M ℝ 0) z :=
              eventually_of_mem ((isClosed_tsupport (ρ_M n p hp)).isOpen_compl.mem_nhds hy)
                fun z hz ↦ by
                  ext; simp [RoughForm.ofFunction_apply, image_eq_zero_of_notMem_tsupport hz]
            ext v; rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply',
              mextDeriv_congr_of_eventuallyEq hev0, mextDeriv_zero]; simp; rfl)
          (fun y hy v ↦ by
            let dρ_r : RoughForm 𝓘(ℝ, E) E ℝ 1 := dρ_ε
            have hdρ : mextDeriv (RoughForm.ofFunction I (ρ_M n p hp)) y =
                mpullback I 𝓘(ℝ, E) e dρ_r y := by
              have hev : ∀ᶠ z in 𝓝 y, RoughForm.ofFunction I (ρ_M n p hp) z =
                  RoughForm.ofFunction I (g_ε ∘ e) z :=
                eventually_of_mem (e.open_source.mem_nhds hy) fun z hz ↦ by
                  ext; simp [ρ_M, g_ε, B, e, RoughForm.ofFunction_apply, indicator_of_mem hz]
              have hg : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) g_ε (e y) :=
                ((hρs.comp (hBcd.div_const _)).differentiable (by simp) _).mdifferentiableAt
              rw [mextDeriv_congr_of_eventuallyEq hev,
                ← mpullback_mextDeriv_ofFunction_apply (hesd hy) hg]
              ext u; rw [mpullback_apply, mpullback_apply, mextDeriv_eq_extDeriv]
              rw [show RoughForm.ofFunction 𝓘(ℝ, E) g_ε =
                  fun u : E ↦ constOfIsEmpty ℝ E (Fin 0) (g_ε u) from
                funext fun _ ↦ by ext; rw [RoughForm.ofFunction_apply]; rfl]
            let mul := ContinuousLinearMap.mul ℝ ℝ
            rw [castRough_apply, RoughForm.wedge_def, RoughForm.wedgeWith_apply', hdρ]
            rw [show β y = ∑ k : Fin (m' + 1), castRough (b := 2 * m' + 1)
                (by simp only [Fin.val_castSucc]; omega)
                ((γ (m' - k.val)).wedge (η k.castSucc).val) y from Finset.sum_apply y _ _]
            let wv : Fin (2 * (m' + 1)) → E := fun i ↦ mfderiv I 𝓘(ℝ, E) e y (v i)
            change pairedWedge mul mul.continuous₂ (mpullback I 𝓘(ℝ, E) e dρ_r y) _
                (v ∘ Fin.cast (by omega)) = (∑ k : Fin (m' + 1), φ_k k (e y)) wv
            rw [ContinuousAlternatingMap.pairedWedge_sum_right, sum_apply,
              sum_apply]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            have hcpb : ∀ {a b} (h : a = b) (f : RoughForm I M ℝ a) (g : RoughForm 𝓘(ℝ, E) E ℝ a)
                (_ : f y = mpullback I 𝓘(ℝ, E) e g y) (u : Fin (1 + b) → TangentSpace I y),
                pairedWedge mul mul.continuous₂
                  (mpullback I 𝓘(ℝ, E) e dρ_r y) (castRough h f y) u =
                castRough (congrArg (1 + ·) h) (dρ_r.wedge g) (e y)
                  (fun i ↦ mfderiv I 𝓘(ℝ, E) e y (u i)) := by
              rintro a _ rfl f g h u; dsimp only [castRough]
              rw [h, ← RoughForm.wedgeWith_apply', ← RoughForm.wedge_def, ← mpullback_wedge,
                mpullback_apply]
            let mg : RoughForm 𝓘(ℝ, E) E ℝ (2 * (m' - k.val) + 1) := modelGamma B T (m' - k.val)
            let ηr : RoughForm 𝓘(ℝ, E) E ℝ (2 * k.val) :=
                mpullback 𝓘(ℝ, E) I e.symm (η k.castSucc).val
            rw [hcpb _ _ (mg.wedge ηr) (by
              have hγ : γ (m' - k.val) y = mpullback I 𝓘(ℝ, E) e mg y :=
                local_gamma_eq_mpullback_modelGamma hes (hev₀ p hp) (hαl₀ p hp) (m' - k.val) hy
              rw [mpullback_wedge]; ext u; rw [RoughForm.wedge_def, RoughForm.wedgeWith_apply',
                RoughForm.wedge_def, RoughForm.wedgeWith_apply', hγ,
                hpb_id (η k.castSucc).val hy]), castRough_apply]
            dsimp only [φ_k]; rw [castAlt_apply]
            simp only [RoughForm.wedge_def, RoughForm.wedgeWith_apply', wedge_def]
            dsimp only [mg, ηr, η_fn, dρ_r, wv]; rfl),
          show (fun u ↦ φ_n u b₁) = fun u ↦ ∑ k, φ_k k u b₁ from
            funext fun _ ↦ sum_apply _ _ _,
          integral_finsetSum (f := fun k u ↦ φ_k k u b₁) Finset.univ fun k _ ↦
            (ev.continuous.comp (hφc k)).integrable_of_hasCompactSupport
              (hAnc.of_isClosed_subset isClosed_closure
                (tsupport_subset_of_zero_outside hAnc.isClosed fun u hu ↦ by simp [hφ0 k u hu]))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hrescale _ n, ← integral_const_mul]
        exact integral_congr_ae (ae_of_all μ fun z ↦ by
          simpa using congrArg (fun f : E [⋀^Fin (2 * (m' + 1))]→L[ℝ] ℝ ↦ f b₁) (hsc k z))
      simp_rw [hpull]
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using
        tendsto_finsetSum Finset.univ fun (k : Fin (m' + 1)) _ ↦ show Tendsto _ atTop (𝓝 (if k = 0
            then (2 * Real.pi) ^ (m' + 1) * ((η 0).val p 0) / ∏ j : Fin (m' + 1), w p j
            else 0)) from by
          have hlim := (hΨd k).2
          by_cases hk0 : k = 0
          · subst hk0; simp only [↓reduceIte]
            have hη0 : (η_fn 0 0 : E [⋀^Fin 0]→L[ℝ] ℝ) 0 = (η 0).val p 0 := by
              change (mpullback 𝓘(ℝ, E) I e.symm (η (Fin.castSucc 0)).val 0) 0 = _
              rw [mpullback_apply,
                show e.symm 0 = p by rw [← hep₀ p hp]; exact e.left_inv (hpe₀ p hp)]
              exact congrArg ((η 0).val p) (funext fun i ↦ Fin.elim0 (Fin.cast (by simp) i))
            have hG0 : ∀ z, (0 : ℝ) ^ (2 * (0 : Fin (m' + 1)).val) * Ψ 0 0 z b₁ = ((η 0).val p 0) *
                wedge (dρ₁ z) (modelGamma B T m' z) (b₁ ∘ Fin.cast (by omega)) := fun z ↦ by
              let g : E [⋀^Fin 0]→L[ℝ] ℝ := η_fn 0 0
              have hw : wedge (modelGamma B T m' z) g = (η 0).val p 0 • modelGamma B T m' z := by
                ext u; rw [wedge_def, ContinuousAlternatingMap.pairedWedge_apply_zero_right,
                  ContinuousLinearMap.mul_apply', smul_apply, smul_eq_mul,
                  mul_comm, ← hη0]; congr 2
              dsimp only [Ψ]
              rw [show (0 : ℝ) ^ (2 * (0 : Fin (m' + 1)).val) = 1 by simp, one_mul,
                castAlt_apply, zero_smul]
              change wedge (dρ₁ z) (wedge (modelGamma B T m' z) g) (b₁ ∘ Fin.cast (by omega)) = _
              rw [hw, wedge_def, ContinuousAlternatingMap.pairedWedge_smul_right]; simp [wedge_def]
            simp_rw [hG0] at hlim; rw [integral_const_mul] at hlim
            rwa [show (∫ z, wedge (dρ₁ z) (modelGamma B T m' z) (b₁ ∘ Fin.cast (by omega)) ∂μ) =
                (2 * Real.pi) ^ (m' + 1) / ∏ j : Fin (m' + 1), w p j from
                integral_extDeriv_cutoff_wedge_modelGamma (b p hp) b₁ T (w p) (hb_mat p hp)
                  (hnd p hp) B (hBs₀ p hp) hBp (hTs₀ p hp) (hbo₀ p hp) (hbr₀ p hp)
                  hρs hρr hρ1 hρ0, mul_div_assoc', mul_comm ((η 0).val p 0)] at hlim
          · simp only [hk0, ↓reduceIte]
            simpa [zero_pow (mul_ne_zero two_ne_zero fun h ↦ hk0 (Fin.ext h))] using hlim
  have hbulk : Tendsto (fun n ↦ integralTopForm o
      (fun y ↦ (1 - ∑ p ∈ s.attach, ρ_M n p.val p.property y) • η_top.val y)) atTop
      (𝓝 (integralTopForm o η_top.val)) :=
    (by simpa using tendsto_const_nhds.sub (tendsto_finsetSum s.attach fun p _ ↦ (hloc p).1) :
      Tendsto (fun n ↦ integralTopForm o η_top.val - ∑ p ∈ s.attach,
        integralTopForm o (f n p)) atTop _).congr fun n ↦ by
      have hη0 : IsSmoothForm I 0 η_top.val := η_top.isSmoothForm.of_le (by simp)
      have hsm : ∀ p ∈ s.attach, IsSmoothForm I 0 (f n p) := fun p _ ↦ hη0.fun_smul
        ((radial_cutoff_in_chart_props (hBp₀ p.val p.property) (het₀ p.val p.property)
            (hes₀ p.val p.property)
          hρs hρ1 hρ0 (hεp n) (hεlt n)).1.of_le (by simp))
      have hχ : (fun y ↦ (1 - ∑ p ∈ s.attach, ρ_M n p.val p.property y) • η_top.val y) =
          η_top.val + -(∑ p ∈ s.attach, f n p) := by
        funext y; ext v; simp [f, sub_mul, Finset.sum_mul]; ring
      have hadd := integralTopForm_add_of_compactSpace o
        (hχ ▸ hη0.add (IsSmoothForm.sum _ _ hsm).neg) (IsSmoothForm.sum _ _ hsm)
      rw [show _ + ∑ p ∈ s.attach, f n p = η_top.val by rw [hχ, neg_add_cancel_right],
        integralTopForm_sum o _ s.attach fun p hp ↦
          (hsm p hp).integrableTopForm (isClosed_tsupport _).isCompact
            (Module.finBasisOfFinrankEq ℝ E (by simpa using o.card_eq.symm))] at hadd
      linarith
  simpa only [Finset.sum_attach s (fun p ↦ (2 * Real.pi) ^ (m' + 1) * ((η 0).val p 0) /
    ∏ j : Fin (m' + 1), w p j)] using tendsto_nhds_unique (hbulk.congr fun n ↦
      stokes_cutoff_identity o (contMDiff_fundamentalVectorField (m := 1) (n := ∞) (by simp) X)
        α hαi hαp η hη B₀ hBp₀ e₀ hpe₀ hep₀ het₀ hed₀ hes₀ hρs hρ1 hρ0 (hεp n) (hεlt n))
      (tendsto_finsetSum s.attach fun p _ ↦ (hloc p).2)

end TauCeti

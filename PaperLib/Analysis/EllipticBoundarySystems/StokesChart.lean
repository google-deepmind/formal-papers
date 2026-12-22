/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.StokesHigherOrder
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import TauCeti.Analysis.Sobolev.Wkp.ChangeOfVariables
public import TauCeti.Analysis.Sobolev.Trace.Epigraph.Basic
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Cutoff
import TauCeti.Analysis.Sobolev.LipschitzDomain.Flattening
import TauCeti.Analysis.Sobolev.Trace.Continuous
import TauCeti.Analysis.Sobolev.Wkp.Extension
import TauCeti.Analysis.Sobolev.Wkp.Extension.Estimate
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Chart localization, higher-order flattening, and rigid Stokes rotation

This module builds the geometric and higher-order Sobolev transport machinery connecting the
flattened half-space higher-order Stokes regularity theorem (`StokesHigherOrder`) with bounded
$C^{k+2,\gamma}$ domains with separated Dirichlet--Neumann boundaries:

1. Smoothness of affine isometries, surface Jacobian `√(1 + ‖a‖²)` regularity, and
   commutation of `W1p.halfSpaceTrace` with `wkpBoundedSMulL`.
2. Higher-order rigid-motion transport `wkpCompAffineIsometryEquivL` on `W^{k,2}` via the closed
   graph theorem, and norm-nonincreasing artificial-boundary zero extension.
3. Localizing a $C^{k+2}$ boundary chart profile to small gradient oscillation `≤ 1 / 4` while
   preserving global $C^{k+2}$ derivative bounds and `Set.IsLipschitzChartWith`, plus
   `Wkp.IsChangeOfVariables` for `graphFlattening` and the exact shear-gradient adjoint identity.
4. Orthogonal frame rotation of vector-valued Sobolev spaces preserving gradient inner products,
   divergence, value pairings, and partial boundary trace pairings.
-/

public section

noncomputable section

open MeasureTheory Metric Set TopologicalSpace Filter Topology
open scoped ContDiff Distributions Gradient ENNReal NNReal InnerProductSpace LineDeriv

namespace TauCeti.PDE

/-! ### Section 1: Affine smoothness, surface Jacobians, and half-space trace multiplication -/

section BoundedSmoothExtensions

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Every affine isometry equivalence is `C^∞`. -/
theorem contDiff_affineIsometryEquiv (g : G ≃ᵃⁱ[ℝ] F) : ContDiff ℝ ∞ (⇑g) :=
  g.toAffineIsometry.toContinuousAffineMap.contDiff

/-- The Fréchet derivative of an affine isometry equivalence is its linear part. -/
theorem hasFDerivAt_affineIsometryEquiv (g : G ≃ᵃⁱ[ℝ] F) (x : G) :
    HasFDerivAt (⇑g) g.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap x :=
  g.toAffineIsometry.toContinuousAffineMap.hasFDerivAt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The surface Jacobian `√(1 + ‖a x.snd‖²)` inherits `IsBoundedContDiff m` from `a`. -/
theorem isBoundedContDiff_sqrt_one_add_norm_sq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {m : ℕ} {a : E → E}
    (ha : IsBoundedContDiffVec b m a) :
    IsBoundedContDiff m
      (fun x : WithLp 2 (ℝ × E) => Real.sqrt (1 + ‖a x.snd‖ ^ 2)) :=
  ha.one_add_norm_sq_comp_snd.sqrt_of_pos (c := 1) one_pos fun x => by
    linarith [sq_nonneg ‖a x.snd‖]

/-- Pointwise a.e. value formula for `wkpBoundedSMulL 1` viewed on `W1p volume Ω 2`. -/
theorem value_wkpBoundedSMulL_one_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
    {Ω : Opens H} {ψ : H → ℝ} (hψ : IsBoundedContDiff 1 ψ)
    (u : W1p (volume : Measure H) Ω 2) :
    (W1p.value (wkpBoundedSMulL (Ω := Ω) 1 hψ u) : H → ℝ) =ᵐ[volume.restrict (Ω : Set H)]
      fun x => ψ x * W1p.value u x := by
  let u1 : Wkp (volume : Measure H) Ω 2 1 := u
  have h := value_wkpBoundedSMulL_ae (Ω := Ω) 1 hψ u1
  have hv1 : Wkp.value 1 (wkpBoundedSMulL (Ω := Ω) 1 hψ u1) =
      W1p.value (wkpBoundedSMulL (Ω := Ω) 1 hψ u1) :=
    Wkp.value_one (wkpBoundedSMulL (Ω := Ω) 1 hψ u1)
  have hv2 : Wkp.value 1 u1 = W1p.value u1 := Wkp.value_one u1
  rw [hv1, hv2] at h
  exact h

private theorem denseRange_restrictL_ofTestFunction_halfSpace_aux :
    DenseRange fun φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), ℝ) =>
      W1p.restrictL (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  have hsurj : Function.Surjective
      (W1p.restrictL (p := 2) (mu := volume) (le_top : normalHalfSpace (E := E) 0 ≤ ⊤)) :=
    fun w => ⟨W1p.extendByReflectionL 0 w, W1p.restrictL_extendByReflectionL 0 w⟩
  exact hsurj.denseRange.comp
    (W1p.denseRange_ofTestFunctionₗ_top (p := 2) ENNReal.ofNat_ne_top)
    (W1p.restrictL le_top).continuous

/-- Half-space trace commutes with `wkpBoundedSMulL 1` by evaluating the multiplier at `{0} × E`.
-/
theorem halfSpaceTrace_wkpBoundedSMulL_ae {ψ : WithLp 2 (ℝ × E) → ℝ}
    (hψ : IsBoundedContDiff 1 ψ)
    (u : W1p (volume : Measure (WithLp 2 (ℝ × E))) (normalHalfSpace (E := E) 0) 2) :
    ∀ᵐ y ∂(volume : Measure E),
      W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0
        (wkpBoundedSMulL (Ω := normalHalfSpace (E := E) 0) 1 hψ u) y =
        ψ (WithLp.toLp 2 (0, y)) * W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 u y := by
  let H := normalHalfSpace (E := E) 0
  obtain ⟨M, hM⟩ := hψ.bounded
  let bdy : E → ℝ := fun y => ψ (WithLp.toLp 2 (0, y))
  have hbdy_cont : Continuous bdy :=
    hψ.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hbdy_mem : MemLp bdy ∞ (volume : Measure E) :=
    memLp_top_of_bound hbdy_cont.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hM _)
  let B : Lp ℝ ∞ (volume : Measure E) := hbdy_mem.toLp bdy
  let T : Lp ℝ 2 (volume : Measure E) →L[ℝ] Lp ℝ 2 (volume : Measure E) :=
    (ContinuousLinearMap.lsmul ℝ ℝ).holderL volume ∞ 2 2 B
  have hT (f : Lp ℝ 2 (volume : Measure E)) : T f =ᵐ[volume] fun y => bdy y * f y := by
    filter_upwards [(ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) B f,
      hbdy_mem.coeFn_toLp] with y hy hby
    simpa only [T, ContinuousLinearMap.holderL_apply_apply, B, hby,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul] using hy
  let mulH := wkpBoundedSMulL (Ω := H) 1 hψ
  have htop_meas : (volume : Measure (WithLp 2 (ℝ × E))).restrict
      ((⊤ : Opens (WithLp 2 (ℝ × E))) : Set (WithLp 2 (ℝ × E))) = volume := by
    rw [Opens.coe_top, Measure.restrict_univ]
  have heq : W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 (mulH u) =
      T (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 u) := by
    refine (denseRange_restrictL_ofTestFunction_halfSpace_aux (E := E)).induction_on u
      (isClosed_eq
        ((W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous.comp mulH.continuous)
        (T.continuous.comp
          (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0).continuous)) fun φ => ?_
    let w_φ := W1p.restrictL (le_top : H ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ)
    have hw_ae : (W1p.value w_φ : WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume.restrict (H : Set _)]
        (φ : WithLp 2 (ℝ × E) → ℝ) := by
      have htop : (W1p.value (W1p.ofTestFunctionₗ volume ⊤ 2 φ) :
          WithLp 2 (ℝ × E) → ℝ) =ᵐ[volume] (φ : WithLp 2 (ℝ × E) → ℝ) :=
        (W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ⊤) (p := 2) φ).filter_mono
          (le_of_eq (congrArg ae htop_meas.symm))
      exact (W1p.value_restrictL_ae (le_top : H ≤ ⊤)
        (W1p.ofTestFunctionₗ volume ⊤ 2 φ)).trans (ae_restrict_of_ae htop)
    have hmul_ae : (W1p.value (mulH w_φ) : WithLp 2 (ℝ × E) → ℝ)
        =ᵐ[volume.restrict (H : Set _)] fun x => ψ x * φ x := by
      filter_upwards [value_wkpBoundedSMulL_one_ae (Ω := H) hψ w_φ, hw_ae] with x hx1 hx2
      exact hx1.trans (by rw [hx2])
    have htr1 := W1p.halfSpaceTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top 0
      (hψ.continuous.mul φ.continuous).continuousOn hmul_ae
    have htr2 := W1p.halfSpaceTrace_apply_ae_of_continuousOn (p := 2) ENNReal.ofNat_ne_top 0
      φ.continuous.continuousOn hw_ae
    refine Lp.ext ?_
    filter_upwards [htr1, htr2, hT (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 w_φ)]
      with y h1 h2 h3
    rw [h1, h3, h2]
    rfl
  rw [show wkpBoundedSMulL (Ω := H) 1 hψ u = mulH u from rfl, heq]
  exact hT (W1p.halfSpaceTrace (p := 2) ENNReal.ofNat_ne_top 0 u)

end BoundedSmoothExtensions

/-! ### Section 2: Higher-order affine-isometry transport and zero extension on `W^{k,2}` -/

section AffineIsometryWkp

variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F']
  [MeasurableSpace F'] [BorelSpace F']

theorem hasWeakLineDerivOn_comp_affineIsometryEquiv {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) {u u' : F' → ℝ} {v : F}
    (h : HasWeakLineDerivOn volume V u u' (g.linearIsometryEquiv v)) :
    HasWeakLineDerivOn volume U (fun x => u (g x)) (fun x => u' (g x)) v := by
  have hloc : ∀ {f : F' → ℝ}, LocallyIntegrableOn f V volume →
      LocallyIntegrableOn (fun x => f (g x)) U volume := fun {f} hf => by
    intro x hxU
    have hxV : g x ∈ (V : Set F') := by rwa [hUV] at hxU
    obtain ⟨s, hs, hint⟩ := hf (g x) hxV
    have hpre : g ⁻¹' s ∈ 𝓝[U] x := by
      have hmaps : MapsTo g (U : Set F) (V : Set F') := fun y hy => by rwa [hUV] at hy
      exact g.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps hs
    refine ⟨g ⁻¹' s, hpre, ?_⟩
    have hmp_s : MeasurePreserving g (volume.restrict (g ⁻¹' s)) (volume.restrict s) :=
      g.measurePreserving.restrict_preimage_emb g.toHomeomorph.measurableEmbedding s
    exact (hmp_s.integrable_comp_emb g.toHomeomorph.measurableEmbedding).2 hint
  rw [hasWeakLineDerivOn_iff (hloc h.locallyIntegrableOn) (hloc h.locallyIntegrableOn_deriv)]
  intro φ hφ hφc hφs
  let ψ : F' → ℝ := fun y => φ (g.symm y)
  have hψ_cd : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_affineIsometryEquiv g.symm)
  have hψ_cpt : HasCompactSupport ψ :=
    hφc.comp_homeomorph g.symm.toHomeomorph
  have hψ_supp : tsupport ψ ⊆ V := by
    have hsub : tsupport ψ ⊆ g.symm ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ g.symm.continuous
    refine hsub.trans fun y hy => ?_
    have hU : g.symm y ∈ (U : Set F) := hφs hy
    rw [hUV, Set.mem_preimage, g.apply_symm_apply] at hU
    exact hU
  have hld : ∀ x : F,
      lineDeriv ℝ φ x v = lineDeriv ℝ ψ (g x) (g.linearIsometryEquiv v) := fun x => by
    have hdψ : DifferentiableAt ℝ ψ (g x) := (hψ_cd.differentiable (by simp)).differentiableAt
    have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable (by simp)).differentiableAt
    have hφeq : φ = fun z => ψ (g z) := funext fun z => by simp [ψ]
    rw [hdφ.lineDeriv_eq_fderiv, hdψ.lineDeriv_eq_fderiv]
    have hcomp : HasFDerivAt φ
        ((fderiv ℝ ψ (g x)).comp g.linearIsometryEquiv.toLinearIsometry.toContinuousLinearMap)
        x := by
      rw [hφeq]
      exact hdψ.hasFDerivAt.comp x (hasFDerivAt_affineIsometryEquiv g x)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  have h1 : ∫ x, lineDeriv ℝ φ x v • u (g x) =
      ∫ y, lineDeriv ℝ ψ y (g.linearIsometryEquiv v) • u y := by
    have hfn : (fun x => lineDeriv ℝ φ x v • u (g x)) =
        fun x => lineDeriv ℝ ψ (g x) (g.linearIsometryEquiv v) • u (g x) :=
      funext fun x => by rw [hld x]
    rw [hfn]
    exact g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding
      (fun y => lineDeriv ℝ ψ y (g.linearIsometryEquiv v) • u y)
  have h2 : ∫ x, φ x • u' (g x) = ∫ y, ψ y • u' y := by
    have hfn : (fun x => φ x • u' (g x)) = fun x => ψ (g x) • u' (g x) :=
      funext fun x => by simp [ψ]
    rw [hfn]
    exact g.measurePreserving.integral_comp g.toHomeomorph.measurableEmbedding
      (fun y => ψ y • u' y)
  rw [h1, h2]
  exact h.integral_lineDeriv_smul_eq_neg_integral_smul ⟨ψ, hψ_cd, hψ_cpt, hψ_supp⟩

private theorem exists_wkp_comp_affineIsometryEquiv {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) :
    ∀ (k : ℕ) (u : Wkp volume V 2 k),
      ∃ w : Wkp volume U 2 k,
        Wkp.value k w =ᵐ[volume.restrict (U : Set F)] fun x => Wkp.value k u (g x) := by
  have hmp_UV : MeasurePreserving g (volume.restrict (U : Set F))
      (volume.restrict (V : Set F')) := by
    rw [hUV]
    exact g.measurePreserving.restrict_preimage V.isOpen.measurableSet
  intro k
  induction k with
  | zero =>
    intro u
    let w : Lp ℝ 2 (volume.restrict (U : Set F)) :=
      Lp.compMeasurePreserving g hmp_UV (Wkp.value 0 u)
    refine ⟨w, ?_⟩
    rw [Wkp.value_zero]
    exact Lp.coeFn_compMeasurePreserving (Wkp.value 0 u) hmp_UV
  | succ k ih =>
    intro u
    let valLp : Lp ℝ 2 (volume.restrict (U : Set F)) :=
      Lp.compMeasurePreserving g hmp_UV (Wkp.value (k + 1) u)
    have hval_ae : (valLp : F → ℝ) =ᵐ[volume.restrict (U : Set F)]
        fun x => Wkp.value (k + 1) u (g x) :=
      Lp.coeFn_compMeasurePreserving (Wkp.value (k + 1) u) hmp_UV
    let bF := stdOrthonormalBasis ℝ F
    obtain ⟨w, hw⟩ := Wkp.exists_value_eq_of_forall_hasWeakLineDerivOn bF valLp k fun i => by
      let di := wkpLineDerivL (Ω := V) k (g.linearIsometryEquiv (bF i)) u
      obtain ⟨wi, hwi⟩ := ih di
      refine ⟨wi, ?_⟩
      have hld := hasWeakLineDerivOn_comp_affineIsometryEquiv g hUV
        (hasWeakLineDerivOn_wkpLineDerivL (Ω := V) k (g.linearIsometryEquiv (bF i)) u)
      exact (hld.congr_ae hval_ae.symm).congr_ae_deriv hwi.symm
    exact ⟨w, hw ▸ hval_ae⟩

private def wkpCompAffineRaw {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ) (u : Wkp volume V 2 k) :
    Wkp volume U 2 k :=
  (exists_wkp_comp_affineIsometryEquiv g hUV k u).choose

private theorem value_wkpCompAffineRaw_ae {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ) (u : Wkp volume V 2 k) :
    Wkp.value k (wkpCompAffineRaw g hUV k u) =ᵐ[volume.restrict (U : Set F)]
      fun x => Wkp.value k u (g x) :=
  (exists_wkp_comp_affineIsometryEquiv g hUV k u).choose_spec

private def wkpCompAffineLin {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ) :
    Wkp volume V 2 k →ₗ[ℝ] Wkp volume U 2 k where
  toFun := wkpCompAffineRaw g hUV k
  map_add' u v := by
    have hmp : MeasurePreserving g (volume.restrict (U : Set F))
        (volume.restrict (V : Set F')) :=
      hUV ▸ g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    refine Wkp.ext k (Lp.ext ?_)
    rw [Wkp.value_add]
    filter_upwards [value_wkpCompAffineRaw_ae g hUV k (u + v),
      Lp.coeFn_add (Wkp.value k (wkpCompAffineRaw g hUV k u))
        (Wkp.value k (wkpCompAffineRaw g hUV k v)),
      value_wkpCompAffineRaw_ae g hUV k u, value_wkpCompAffineRaw_ae g hUV k v,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_add (Wkp.value k u) (Wkp.value k v))]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, Wkp.value_add, h5, Pi.add_apply]
  map_smul' c u := by
    have hmp : MeasurePreserving g (volume.restrict (U : Set F))
        (volume.restrict (V : Set F')) :=
      hUV ▸ g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    refine Wkp.ext k (Lp.ext ?_)
    rw [RingHom.id_apply, Wkp.value_smul]
    filter_upwards [value_wkpCompAffineRaw_ae g hUV k (c • u),
      Lp.coeFn_smul c (Wkp.value k (wkpCompAffineRaw g hUV k u)),
      value_wkpCompAffineRaw_ae g hUV k u,
      hmp.quasiMeasurePreserving.ae (Lp.coeFn_smul c (Wkp.value k u))] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, Wkp.value_smul, h4, Pi.smul_apply]

/-- Higher-order rigid-motion transport `W^{k,2}(V) →L[ℝ] W^{k,2}(U)` along an affine isometry
`g : F ≃ᵃⁱ[ℝ] F'` with `U = g ⁻¹' V`. -/
def wkpCompAffineIsometryEquivL {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ) :
    Wkp volume V 2 k →L[ℝ] Wkp volume U 2 k :=
  ContinuousLinearMap.ofSeqClosedGraph (g := wkpCompAffineLin g hUV k) fun u x y hu hy => by
    have hmp : MeasurePreserving g (volume.restrict (U : Set F))
        (volume.restrict (V : Set F')) :=
      hUV ▸ g.measurePreserving.restrict_preimage V.isOpen.measurableSet
    let compLp :=
      (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ g hmp).toContinuousLinearMap
    have hval_u : Tendsto (fun n => compLp (Wkp.value k (u n))) atTop
        (𝓝 (compLp (Wkp.value k x))) := by
      simp_rw [← Wkp.valueL_apply]
      exact (compLp.continuous.comp
        (Wkp.valueL (mu := volume) (Omega := V) (p := 2) k).continuous).tendsto x |>.comp hu
    have hval_y : Tendsto (fun n => Wkp.value k (wkpCompAffineLin g hUV k (u n))) atTop
        (𝓝 (Wkp.value k y)) := by
      simp_rw [← Wkp.valueL_apply]
      exact ((Wkp.valueL (mu := volume) (Omega := U) (p := 2) k).continuous.tendsto y).comp hy
    have hterm : ∀ n, Wkp.value k (wkpCompAffineLin g hUV k (u n)) =
        compLp (Wkp.value k (u n)) := fun n =>
      Lp.ext ((value_wkpCompAffineRaw_ae g hUV k (u n)).trans
        (Lp.coeFn_compMeasurePreserving (Wkp.value k (u n)) hmp).symm)
    simp_rw [hterm] at hval_y
    have heq := tendsto_nhds_unique hval_y hval_u
    refine Wkp.ext k (heq.trans (Lp.ext ?_))
    exact (Lp.coeFn_compMeasurePreserving (Wkp.value k x) hmp).trans
      (value_wkpCompAffineRaw_ae g hUV k x).symm

theorem value_wkpCompAffineIsometryEquivL_ae {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ) (u : Wkp volume V 2 k) :
    Wkp.value k (wkpCompAffineIsometryEquivL g hUV k u) =ᵐ[volume.restrict (U : Set F)]
      fun x => Wkp.value k u (g x) := by
  have heq : wkpCompAffineIsometryEquivL g hUV k u = wkpCompAffineRaw g hUV k u :=
    congrFun (ContinuousLinearMap.coeFn_ofSeqClosedGraph ..) u
  rw [heq]
  exact value_wkpCompAffineRaw_ae g hUV k u

theorem wkpCompAffineIsometryEquivL_lowerOrder {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ)
    (u : Wkp volume V 2 (k + 1)) :
    Wkp.lowerOrder k (wkpCompAffineIsometryEquivL g hUV (k + 1) u) =
      wkpCompAffineIsometryEquivL g hUV k (Wkp.lowerOrder k u) := by
  refine Wkp.ext k (Lp.ext ?_)
  rw [← Wkp.value_succ]
  refine (value_wkpCompAffineIsometryEquivL_ae g hUV (k + 1) u).trans ?_
  filter_upwards [value_wkpCompAffineIsometryEquivL_ae g hUV k (Wkp.lowerOrder k u)] with x hx
  rw [hx, ← Wkp.value_succ]

theorem wkpCompAffineIsometryEquivL_firstOrder {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (k : ℕ)
    (u : Wkp volume V 2 (k + 1)) :
    Wkp.firstOrder k (wkpCompAffineIsometryEquivL g hUV (k + 1) u) =
      W1p.compAffineIsometryEquivL g hUV (Wkp.firstOrder k u) := by
  refine W1p.ext_value (Lp.ext ?_)
  rw [Wkp.value_firstOrder]
  refine (value_wkpCompAffineIsometryEquivL_ae g hUV (k + 1) u).trans ?_
  filter_upwards [W1p.value_compAffineIsometryEquivL_ae g hUV (Wkp.firstOrder k u)] with x hx
  rw [hx, Wkp.value_firstOrder]

@[simp]
theorem wkpCompAffineIsometryEquivL_symm_comp {U : Opens F} {V : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V)
    (hVU : (V : Set F') = g.symm ⁻¹' U) (k : ℕ) (u : Wkp volume V 2 k) :
    wkpCompAffineIsometryEquivL g.symm hVU k (wkpCompAffineIsometryEquivL g hUV k u) = u := by
  have hmp : MeasurePreserving g.symm (volume.restrict (V : Set F'))
      (volume.restrict (U : Set F)) :=
    hVU ▸ g.symm.measurePreserving.restrict_preimage U.isOpen.measurableSet
  refine Wkp.ext k (Lp.ext ?_)
  filter_upwards [value_wkpCompAffineIsometryEquivL_ae g.symm hVU k
      (wkpCompAffineIsometryEquivL g hUV k u),
    hmp.quasiMeasurePreserving.ae (value_wkpCompAffineIsometryEquivL_ae g hUV k u)] with x h1 h2
  rw [h1, h2, g.apply_symm_apply]

theorem wkpCompAffineIsometryEquivL_restrictL {U U' : Opens F} {V V' : Opens F'}
    (g : F ≃ᵃⁱ[ℝ] F') (hUV : (U : Set F) = g ⁻¹' V) (hUV' : (U' : Set F) = g ⁻¹' V')
    (hU : U' ≤ U) (hV : V' ≤ V) (k : ℕ) (u : Wkp volume V 2 k) :
    Wkp.restrictL hU k (wkpCompAffineIsometryEquivL g hUV k u) =
      wkpCompAffineIsometryEquivL g hUV' k (Wkp.restrictL hV k u) := by
  have hmp : MeasurePreserving g (volume.restrict (U' : Set F))
      (volume.restrict (V' : Set F')) :=
    hUV' ▸ g.measurePreserving.restrict_preimage V'.isOpen.measurableSet
  refine Wkp.ext k (Lp.ext ?_)
  filter_upwards [Wkp.value_restrictL_ae hU k (wkpCompAffineIsometryEquivL g hUV k u),
    ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr hU)
      (value_wkpCompAffineIsometryEquivL_ae g hUV k u),
    value_wkpCompAffineIsometryEquivL_ae g hUV' k (Wkp.restrictL hV k u),
    hmp.quasiMeasurePreserving.ae (Wkp.value_restrictL_ae hV k u)] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- Norm-nonincreasing extension by zero across an artificial boundary on `W^{k,2}`. -/
theorem exists_wkp_extendByZero_of_isClosed_norm_le {Ω V : Opens F} {K : Set F}
    (hK : IsClosed K) (hKV : (V : Set F) ∩ K ⊆ Ω) :
    ∀ (k : ℕ) (u : Wkp volume Ω 2 k),
      (∀ᵐ x ∂volume.restrict (Ω : Set F), x ∉ K → Wkp.value k u x = 0) →
      ∃ w : Wkp volume V 2 k,
        Wkp.value k w =ᵐ[volume.restrict (V : Set F)]
          (Ω : Set F).indicator (Wkp.value k u) ∧ ‖w‖ ≤ ‖u‖ := fun k u hu => by
  obtain ⟨w, hw⟩ := Wkp.exists_value_ae_eq_indicator_of_isClosed hK hKV k u hu
  exact ⟨w, hw, Wkp.norm_le_of_value_ae_eq_indicator_of_isClosed hK hKV k hu hw⟩

end AffineIsometryWkp

/-! ### Section 3: Localized $C^{k+2}$ boundary chart profile and higher-order flattening -/

section LocalizedChartFlattening

/-- Localize a $C^{k+2}$ boundary graph profile around the origin so that its gradient oscillation
is globally bounded by `1 / 4`, while keeping global $C^{k+2}$ bounds on derivatives of order
`1 ≤ m ≤ k + 2` and matching the original boundary chart on a shrunken cylinder. -/
theorem exists_localized_profile {d k : ℕ} (hd : 0 < d) {r₀ M : ℝ}
    (hr₀ : 0 < r₀) (hM : 0 < M) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (C : BoundaryGraphChart d) (h0 : C.profile 0 = 0)
    (hcd : ContDiff ℝ (k + 2 : ℕ) C.profile)
    (hmatch : C.MatchesCylinder r₀ M (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let b : OrthonormalBasis (Fin (d - 1)) ℝ E := EuclideanSpace.basisFun (Fin (d - 1)) ℝ
    let g_chart : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
      (AffineIsometryEquiv.constVAdd ℝ _ (-C.center)).trans
        (C.rotation.toAffineIsometryEquiv.trans (euclideanSplitEquiv hd).toAffineIsometryEquiv)
    let e_split : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
      (euclideanSplitEquiv hd).toAffineIsometryEquiv.symm.trans g_chart
    ∃ (ψ_loc : E → ℝ) (δ : ℝ) (K : ℝ≥0) (L_fl : ℝ),
      0 < δ ∧ δ ≤ r₀ / 2 ∧ 0 ≤ L_fl ∧
      (∀ y ∈ Metric.ball (0 : E) δ, ψ_loc y = C.profile y) ∧
      ψ_loc 0 = 0 ∧
      ContDiff ℝ (k + 2 : ℕ) ψ_loc ∧
      LipschitzWith K ψ_loc ∧
      (∀ m, 1 ≤ m → m ≤ k + 2 → ∀ y, ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ L_fl) ∧
      IsBoundedContDiffVec b (k + 1) (fun y => _root_.gradient ψ_loc y) ∧
      (∀ y, ‖_root_.gradient ψ_loc y - _root_.gradient C.profile 0‖ ≤ 1 / 4) ∧
      (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith K g_chart ψ_loc
        ((2 * M + 2) * r₀) δ ∧
      (euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d)))).IsLipschitzChartWith
        K e_split ψ_loc ((2 * M + 2) * r₀) δ := by
  intro E b g_chart e_split
  let L₀ : E →L[ℝ] ℝ := fderiv ℝ C.profile 0
  let u : E → ℝ := fun y => C.profile y - L₀ y
  have hu_cd : ContDiff ℝ (k + 2 : ℕ) u := hcd.sub L₀.contDiff
  have hu_flat : ∀ i ≤ 1, iteratedFDeriv ℝ i u 0 = 0 := by
    intro i hi
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · ext m; simp [iteratedFDeriv_zero_apply, u, h0]
    · rw [← norm_eq_zero, norm_iteratedFDeriv_one, norm_eq_zero]
      have hdC : DifferentiableAt ℝ C.profile 0 :=
        (hcd.differentiable (by simp)).differentiableAt
      have hfd : HasFDerivAt u (L₀ - L₀) 0 := hdC.hasFDerivAt.sub L₀.hasFDerivAt
      rw [hfd.fderiv, sub_self]
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, hχ_ts⟩ :=
    (isCompact_closedBall (0 : E) (1 / 2)).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1))
  have hχ_ts_cb : tsupport χ ⊆ closedBall (0 : E) 1 := hχ_ts.trans ball_subset_closedBall
  obtain ⟨C_flat, hC_flat⟩ := TauCeti.exists_norm_iteratedFDeriv_smul_le_mul
    (r := 1) (hχ_cd.of_le (by simp)) hχ_ts_cb (hu_cd.of_le (by norm_cast; omega)) hu_flat
  let ε : ℝ := min (min 1 r₀) (1 / (4 * (max C_flat 0 + 1)))
  have hε_pos : 0 < ε := by
    have h1 : (0 : ℝ) < min 1 r₀ := lt_min one_pos hr₀
    have h2 : (0 : ℝ) < 1 / (4 * (max C_flat 0 + 1)) := by positivity
    exact lt_min h1 h2
  have hε_le1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_ler₀ : ε ≤ r₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_osc : C_flat * ε ≤ 1 / 4 := by
    have hle : ε ≤ 1 / (4 * (max C_flat 0 + 1)) := min_le_right _ _
    have hpos : 0 < max C_flat 0 + 1 := by positivity
    calc C_flat * ε ≤ (max C_flat 0 + 1) * ε :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left C_flat 0]) hε_pos.le
      _ ≤ (max C_flat 0 + 1) * (1 / (4 * (max C_flat 0 + 1))) :=
          mul_le_mul_of_nonneg_left hle hpos.le
      _ = 1 / 4 := by field_simp
  let w : E → ℝ := fun y => χ (ε⁻¹ • (y - 0)) • u y
  let ψ_loc : E → ℝ := fun y => L₀ y + w y
  have hχ_scale_cd : ContDiff ℝ (k + 2 : ℕ) (fun y : E => χ (ε⁻¹ • (y - 0))) :=
    (hχ_cd.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
  have hw_cd : ContDiff ℝ (k + 2 : ℕ) w := hχ_scale_cd.smul hu_cd
  have hψ_cd : ContDiff ℝ (k + 2 : ℕ) ψ_loc := L₀.contDiff.add hw_cd
  have hw_cpt : HasCompactSupport w := by
    have hts : tsupport (fun y : E => χ (ε⁻¹ • (y - 0))) ⊆ closedBall 0 ε := by
      refine (tsupport_comp_subset_preimage χ
        ((continuous_id.sub continuous_const).const_smul ε⁻¹)).trans fun y hy => ?_
      have h1 : ‖ε⁻¹ • (y - 0)‖ ≤ 1 := mem_closedBall_zero_iff.1 (hχ_ts_cb hy)
      rw [sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hε_pos.le,
        inv_mul_le_iff₀ hε_pos, mul_one] at h1
      exact mem_closedBall_zero_iff.2 h1
    exact (isCompact_closedBall (0 : E) ε).of_isClosed_subset (isClosed_tsupport w)
      ((tsupport_smul_subset_left _ u).trans hts)
  have hψ_eq : ∀ y ∈ Metric.ball (0 : E) (ε / 2), ψ_loc y = C.profile y := fun y hy => by
    have hmem : ε⁻¹ • (y - 0) ∈ closedBall (0 : E) (1 / 2) := by
      rw [mem_closedBall_zero_iff, sub_zero, norm_smul, norm_inv, Real.norm_of_nonneg hε_pos.le]
      rw [mem_ball_zero_iff] at hy
      rw [inv_mul_le_iff₀ hε_pos]
      linarith
    have hχ1 : χ (ε⁻¹ • (y - 0)) = 1 := interior_subset (hχ_one hmem)
    rw [sub_zero] at hχ1
    simp [ψ_loc, w, u, hχ1]
  have hψ0 : ψ_loc 0 = 0 := by
    rw [hψ_eq 0 (mem_ball_self (by positivity)), h0]
  have hosc : ∀ y : E,
      ‖_root_.gradient ψ_loc y - _root_.gradient C.profile 0‖ ≤ 1 / 4 := fun y => by
    have hdw : DifferentiableAt ℝ w y := (hw_cd.differentiable (by simp)).differentiableAt
    have hfd : fderiv ℝ ψ_loc y = L₀ + fderiv ℝ w y :=
      (L₀.hasFDerivAt.add hdw.hasFDerivAt).fderiv
    have hsub : _root_.gradient ψ_loc y - _root_.gradient C.profile 0 =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ w y) := by
      simp only [_root_.gradient, hfd, map_add, L₀]
      exact add_sub_cancel_left _ _
    rw [hsub, LinearIsometryEquiv.norm_map, ← norm_iteratedFDeriv_one]
    exact (hC_flat ε hε_pos hε_le1 1 le_rfl y).trans hε_osc
  have hw_bd : ∀ m ≤ k + 2, ∃ B : ℝ, ∀ y : E, ‖iteratedFDeriv ℝ m w y‖ ≤ B :=
    fun m hm =>
      (hw_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).bounded_above_of_compact_support
        (hw_cpt.iteratedFDeriv m)
  choose Bw hBw using hw_bd
  let Bw' : ℕ → ℝ := fun m => if h : m ≤ k + 2 then max (Bw m h) 0 else 0
  have hBw'_nn : ∀ m, 0 ≤ Bw' m := fun m => by dsimp only [Bw']; split_ifs <;> simp
  let L_fl : ℝ := ‖L₀‖ + ∑ m ∈ Finset.range (k + 3), Bw' m
  have hL_fl_nn : 0 ≤ L_fl := by
    have h1 : 0 ≤ ‖L₀‖ := norm_nonneg _
    have h2 : 0 ≤ ∑ m ∈ Finset.range (k + 3), Bw' m := Finset.sum_nonneg fun m _ => hBw'_nn m
    linarith
  have hψ_bd : ∀ m, 1 ≤ m → m ≤ k + 2 → ∀ y,
      ‖iteratedFDeriv ℝ m ψ_loc y‖ ≤ L_fl :=
    fun m hm1 hm2 y => by
      have hadd : iteratedFDeriv ℝ m ψ_loc y =
          iteratedFDeriv ℝ m L₀ y + iteratedFDeriv ℝ m w y :=
        iteratedFDeriv_add_apply (L₀.contDiff (n := (m : ℕ))).contDiffAt
          (hw_cd.of_le (by exact_mod_cast hm2)).contDiffAt
      rw [hadd]
      have hL0m : ‖iteratedFDeriv ℝ m L₀ y‖ ≤ ‖L₀‖ :=
        L₀.norm_iteratedFDeriv_le_norm hm1 y
      have hwm : ‖iteratedFDeriv ℝ m w y‖ ≤ ∑ j ∈ Finset.range (k + 3), Bw' j := by
        have hmem : m ∈ Finset.range (k + 3) := Finset.mem_range.2 (by omega)
        calc ‖iteratedFDeriv ℝ m w y‖ ≤ Bw' m := by
              simpa only [Bw', dite_eq_left hm2] using (hBw m hm2 y).trans (le_max_left _ _)
          _ ≤ ∑ j ∈ Finset.range (k + 3), Bw' j :=
              Finset.single_le_sum (fun j _ => hBw'_nn j) hmem
      exact (norm_add_le _ _).trans (add_le_add hL0m hwm)
  have hlip : LipschitzWith L_fl.toNNReal ψ_loc := by
    refine LipschitzWith.of_dist_le_mul fun a b' => ?_
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal L_fl hL_fl_nn]
    have hd : ∀ y, DifferentiableAt ℝ ψ_loc y := fun y =>
      (hψ_cd.differentiable (by simp)).differentiableAt
    have hfd : ∀ y, ‖fderiv ℝ ψ_loc y‖ ≤ L_fl := fun y => by
      rw [← norm_iteratedFDeriv_one]; exact hψ_bd 1 le_rfl (by omega) y
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hd y) (fun y _ => hfd y)
        (mem_univ b') (mem_univ a)
  have hgrad_bcd : IsBoundedContDiffVec b (k + 1) (fun y => _root_.gradient ψ_loc y) :=
    (isBoundedContDiffVec_iff b (k + 1) _).2 fun i => by
      have heq : (fun y => ⟪_root_.gradient ψ_loc y, b i⟫_ℝ) =
          fun y => L₀ (b i) + fderiv ℝ w y (b i) := by
        ext y
        have hdw : DifferentiableAt ℝ w y := (hw_cd.differentiable (by simp)).differentiableAt
        have hfd : fderiv ℝ ψ_loc y = L₀ + fderiv ℝ w y :=
          (L₀.hasFDerivAt.add hdw.hasFDerivAt).fderiv
        rw [inner_gradient_left, hfd, add_apply]
      rw [heq]
      have hdw_cd : ContDiff ℝ (k + 1 : ℕ) (fun y => fderiv ℝ w y (b i)) :=
        (hw_cd.fderiv_right (m := (k + 1 : ℕ)) (by norm_cast)).clm_apply contDiff_const
      exact (IsBoundedContDiff.const (k + 1) (L₀ (b i))).add
        (IsBoundedContDiff.of_hasCompactSupport hdw_cd (hw_cpt.fderiv_apply (𝕜 := ℝ) (b i)))
  have hchart_Ω : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzChartWith
      L_fl.toNNReal g_chart ψ_loc ((2 * M + 2) * r₀) (ε / 2) := by
    rw [Set.isLipschitzChartWith_iff]
    refine ⟨by positivity, by positivity, hψ0, hlip, fun z hz => ?_⟩
    rw [TauCeti.mem_normalCylinder] at hz
    have hzsnd : z.snd ∈ Metric.ball (0 : E) (ε / 2) := mem_ball_zero_iff.2 hz.2.2
    rw [hψ_eq z.snd hzsnd]
    let y : EuclideanSpace ℝ (Fin d) := (euclideanSplitEquiv hd).symm z
    have hy_tan : tangentialCoord y = z.snd := by
      simp [y, euclideanSplitEquiv_symm_apply, tangentialCoord_euclideanSplitJoin]
    have hy_ver : verticalCoord y = z.fst := by
      simp [y, euclideanSplitEquiv_symm_apply, verticalCoord_euclideanSplitJoin hd]
    have hy_cyl : y ∈ boundaryCylinder d r₀ M := by
      rw [mem_boundaryCylinder, hy_tan, hy_ver, abs_lt]
      exact ⟨by linarith [hz.2.2, hε_ler₀], hz.1, hz.2.1⟩
    have hg_symm : g_chart.symm z = C.fromCoord y := by
      refine g_chart.symm_apply_eq.mpr ?_
      simp only [g_chart, y, AffineIsometryEquiv.coe_trans, Function.comp_apply,
        AffineIsometryEquiv.coe_constVAdd, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
        BoundaryGraphChart.fromCoord_apply, vadd_eq_add, neg_add_cancel_left,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hg_symm, ← C.mem_image_toCoord]
    have hmem : y ∈ C.toCoord '' (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩
          boundaryCylinder d r₀ M ↔
        y ∈ {v | v ∈ boundaryCylinder d r₀ M ∧
          C.profile (tangentialCoord v) < verticalCoord v} := by
      rw [(BoundaryGraphChart.matchesCylinder_iff.mp hmatch).1]
    simp only [mem_inter_iff, mem_ofPred_eq, hy_tan, hy_ver] at hmem
    exact ⟨fun hΩm => (hmem.mp ⟨hΩm, hy_cyl⟩).2,
      fun hlt => (hmem.mpr ⟨hy_cyl, hlt⟩).1⟩
  have hchart_split :
      (euclideanSplitEquiv hd '' (Ω : Set (EuclideanSpace ℝ (Fin d)))).IsLipschitzChartWith
        L_fl.toNNReal e_split ψ_loc ((2 * M + 2) * r₀) (ε / 2) := by
    rw [Set.isLipschitzChartWith_iff] at hchart_Ω ⊢
    rcases hchart_Ω with ⟨ha, hb, h0', hlip', hiff⟩
    refine ⟨ha, hb, h0', hlip', fun z hz => ?_⟩
    have heq : e_split.symm z = euclideanSplitEquiv hd (g_chart.symm z) := by
      simp [e_split]
    rw [heq, (euclideanSplitEquiv hd).injective.mem_set_image]
    exact hiff z hz
  exact ⟨ψ_loc, ε / 2, L_fl.toNNReal, L_fl, by positivity, by linarith, hL_fl_nn,
    hψ_eq, hψ0, hψ_cd, hlip, hψ_bd, hgrad_bcd, hosc, hchart_Ω, hchart_split⟩

section GraphFlatteningChangeOfVars

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem isChangeOfVariables_graphFlattening {m : ℕ} (hm : 1 ≤ m) {ψ : E → ℝ} {L : ℝ}
    (_hL : 0 ≤ L) (hcd : ContDiff ℝ (m : WithTop ℕ∞) ψ)
    (hbd : ∀ i, 1 ≤ i → i ≤ m → ∀ y : E, ‖iteratedFDeriv ℝ i ψ y‖ ≤ L) :
    Wkp.IsChangeOfVariables m (normalEpigraph ⟨ψ, hcd.continuous⟩)
      (normalHalfSpace (E := E) 0) (graphFlattening ψ hcd.continuous) (1 + L) 1 := by
  refine Wkp.isChangeOfVariables_graphFlattening hm hcd ?_ fun i hi1 him x _ => hbd i hi1 him x.snd
  intro x hx
  rw [SetLike.mem_coe, mem_normalHalfSpace]
  rw [SetLike.mem_coe, mem_normalEpigraph] at hx
  simp only [graphFlattening_apply, WithLp.toLp_fst, sub_pos]
  exact hx

theorem isChangeOfVariables_graphFlattening_symm {m : ℕ} (hm : 1 ≤ m) {ψ : E → ℝ} {L : ℝ}
    (_hL : 0 ≤ L) (hcd : ContDiff ℝ (m : WithTop ℕ∞) ψ)
    (hbd : ∀ i, 1 ≤ i → i ≤ m → ∀ y : E, ‖iteratedFDeriv ℝ i ψ y‖ ≤ L) :
    Wkp.IsChangeOfVariables m (normalHalfSpace (E := E) 0)
      (normalEpigraph ⟨ψ, hcd.continuous⟩)
      (graphFlattening ψ hcd.continuous).symm (1 + L) 1 := by
  refine Wkp.isChangeOfVariables_graphFlattening_symm hm hcd ?_
    fun i hi1 him x _ => hbd i hi1 him x.snd
  intro x hx
  rw [SetLike.mem_coe, mem_normalEpigraph]
  rw [SetLike.mem_coe, mem_normalHalfSpace] at hx
  rw [graphFlattening_symm_apply]
  simp only [ContinuousMap.coe_mk]
  change ψ x.snd < x.fst + ψ x.snd
  have hx' : 0 < x.fst := hx
  linarith

theorem adjoint_fderiv_graphFlattening_eq_shearGrad {ψ : E → ℝ} (hcont : Continuous ψ)
    {x : WithLp 2 (ℝ × E)} (hd : DifferentiableAt ℝ ψ x.snd) (g : WithLp 2 (ℝ × E)) :
    ContinuousLinearMap.adjoint (fderiv ℝ (graphFlattening ψ hcont) x) g =
      shearGrad (_root_.gradient ψ x.snd) g := by
  refine ext_inner_right ℝ fun w => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, fderiv_graphFlattening hcont hd]
  change ⟪g, graphFlatteningL (fderiv ℝ ψ x.snd) w⟫_ℝ =
    ⟪shearGrad (_root_.gradient ψ x.snd) g, w⟫_ℝ
  rw [graphFlatteningL_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪g.fst, w.fst - fderiv ℝ ψ x.snd w.snd⟫_ℝ + ⟪g.snd, w.snd⟫_ℝ =
    ⟪(shearGrad (_root_.gradient ψ x.snd) g).fst, w.fst⟫_ℝ +
      ⟪(shearGrad (_root_.gradient ψ x.snd) g).snd, w.snd⟫_ℝ
  rw [fst_shearGrad, snd_shearGrad, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    inner_sub_right, ← inner_gradient_left]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end GraphFlatteningChangeOfVars

end LocalizedChartFlattening

/-! ### Section 4: Orthogonal frame rotation of vector-valued Stokes fields -/

section RigidStokesRotation

variable {d : ℕ}

/-- Orthonormal frame on `ℝ^d` obtained by pulling back `halfSpaceBasis` along an affine isometry
`g : ℝ^d ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × ℝ^{d-1})`. -/
def chartFrame (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :
    OrthonormalBasis (Option (Fin (d - 1))) ℝ (EuclideanSpace ℝ (Fin d)) :=
  (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ)).map g.linearIsometryEquiv.symm

@[simp]
theorem chartFrame_apply (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (α : Option (Fin (d - 1))) :
    chartFrame g α =
      g.linearIsometryEquiv.symm
        (halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α) := by
  simp [chartFrame]

theorem linearIsometryEquiv_chartFrame (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) (α : Option (Fin (d - 1))) :
    g.linearIsometryEquiv (chartFrame g α) =
      halfSpaceBasis (EuclideanSpace.basisFun (Fin (d - 1)) ℝ) α := by
  simp [chartFrame]

private theorem sum_chartFrame_coord_mul {g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))} (i j : Fin d) :
    ∑ α : Option (Fin (d - 1)), (chartFrame g α i) * (chartFrame g α j) =
      if i = j then 1 else 0 := by
  have h1 : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      ∑ α : Option (Fin (d - 1)),
        ⟪EuclideanSpace.single i (1 : ℝ), chartFrame g α⟫_ℝ *
          ⟪EuclideanSpace.single j (1 : ℝ), chartFrame g α⟫_ℝ := by
    have hrep := (chartFrame g).sum_repr' (EuclideanSpace.single i (1 : ℝ))
    conv_lhs => rw [← hrep]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm (chartFrame g α) _,
      real_inner_comm (chartFrame g α) _]
  have hleft : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      if i = j then 1 else 0 := by
    rw [EuclideanSpace.inner_single_left]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hleft] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp [EuclideanSpace.inner_single_left]

/-- Rotate a vector field in `PiLp 2 (Fin d → X)` into its component along `chartFrame g α`. -/
def rotCompL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (α : Option (Fin (d - 1))) :
    PiLp 2 (fun _ : Fin d => X) →L[ℝ] X :=
  ∑ i : Fin d, (chartFrame g α i) • PiLp.proj 2 (fun _ : Fin d => X) i

@[simp]
theorem rotCompL_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (α : Option (Fin (d - 1))) (u : PiLp 2 (fun _ : Fin d => X)) :
    rotCompL g α u = ∑ i : Fin d, (chartFrame g α i) • u i := by
  simp [rotCompL]

/-- Reconstruct a vector field in `PiLp 2 (Fin d → X)` from components along `chartFrame g`. -/
def unrotVec {X : Type*} [AddCommGroup X] [Module ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w₀ : X) (w' : Fin (d - 1) → X) : PiLp 2 (fun _ : Fin d => X) :=
  WithLp.toLp 2 fun i : Fin d =>
    (chartFrame g none i) • w₀ + ∑ j : Fin (d - 1), (chartFrame g (some j) i) • w' j

@[simp]
theorem unrotVec_apply {X : Type*} [AddCommGroup X] [Module ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w₀ : X) (w' : Fin (d - 1) → X) (i : Fin d) :
    unrotVec g w₀ w' i =
      (chartFrame g none i) • w₀ + ∑ j : Fin (d - 1), (chartFrame g (some j) i) • w' j := by
  simp [unrotVec]

theorem unrotVec_rotCompL {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : PiLp 2 (fun _ : Fin d => X)) :
    unrotVec g (rotCompL g none u) (fun j => rotCompL g (some j) u) = u := by
  refine PiLp.ext fun i => ?_
  rw [unrotVec_apply]
  have hsum : (chartFrame g none i) • rotCompL g none u +
        ∑ j : Fin (d - 1), (chartFrame g (some j) i) • rotCompL g (some j) u =
      ∑ α : Option (Fin (d - 1)), (chartFrame g α i) • rotCompL g α u := by
    rw [Fintype.sum_option]
  rw [hsum]
  simp_rw [rotCompL_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin d,
      (∑ α : Option (Fin (d - 1)), (chartFrame g α i * chartFrame g α k) • u k) =
        if i = k then u k else 0 := fun k => by
    rw [← Finset.sum_smul, sum_chartFrame_coord_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem rotCompL_unrotVec {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w₀ : X) (w' : Fin (d - 1) → X) (α : Option (Fin (d - 1))) :
    rotCompL g α (unrotVec g w₀ w') = Option.elim α w₀ w' := by
  rw [rotCompL_apply]
  have hopt : ∀ i : Fin d, unrotVec g w₀ w' i =
      ∑ β : Option (Fin (d - 1)), (chartFrame g β i) • Option.elim β w₀ w' := fun i => by
    rw [unrotVec_apply, Fintype.sum_option]; rfl
  simp_rw [hopt, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have horth : ∀ β : Option (Fin (d - 1)),
      ∑ i : Fin d, chartFrame g α i * chartFrame g β i = if α = β then 1 else 0 :=
    fun β => by
      have hin : ⟪chartFrame g α, chartFrame g β⟫_ℝ =
          ∑ i : Fin d, chartFrame g α i * chartFrame g β i := by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
      rw [← hin]
      by_cases h : α = β
      · subst h
        simp
      · simp [h]
  have hterm : ∀ β : Option (Fin (d - 1)),
      (∑ i : Fin d, (chartFrame g α i * chartFrame g β i) • Option.elim β w₀ w') =
        if α = β then Option.elim β w₀ w' else 0 := fun β => by
    rw [← Finset.sum_smul, horth β]
    split_ifs <;> simp
  simp_rw [hterm]
  simp

theorem sum_inner_eq_rotCompL {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u v : PiLp 2 (fun _ : Fin d => H)) :
    ⟪u, v⟫_ℝ =
      ⟪rotCompL g none u, rotCompL g none v⟫_ℝ +
        ∑ j : Fin (d - 1), ⟪rotCompL g (some j) u, rotCompL g (some j) v⟫_ℝ := by
  have hopt : ⟪rotCompL g none u, rotCompL g none v⟫_ℝ +
        ∑ j : Fin (d - 1), ⟪rotCompL g (some j) u, rotCompL g (some j) v⟫_ℝ =
      ∑ α : Option (Fin (d - 1)), ⟪rotCompL g α u, rotCompL g α v⟫_ℝ := by
    rw [Fintype.sum_option]
  rw [hopt, PiLp.inner_apply]
  simp_rw [rotCompL_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin d,
      (∑ α : Option (Fin (d - 1)),
        chartFrame g α i * (chartFrame g α k * ⟪u i, v k⟫_ℝ)) =
        if i = k then ⟪u i, v k⟫_ℝ else 0 := fun k => by
    have hmul : (∑ α : Option (Fin (d - 1)),
          chartFrame g α i * (chartFrame g α k * ⟪u i, v k⟫_ℝ)) =
        (∑ α : Option (Fin (d - 1)),
          chartFrame g α i * chartFrame g α k) * ⟪u i, v k⟫_ℝ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [hmul, sum_chartFrame_coord_mul]
    split_ifs <;> simp
  simp_rw [hinner]
  simp

theorem rotCompL_piLpMap {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (T : X →L[ℝ] Y) (α : Option (Fin (d - 1))) (u : PiLp 2 (fun _ : Fin d => X)) :
    T (rotCompL g α u) = rotCompL g α (WithLp.toLp 2 fun i => T (u i)) := by
  simp [rotCompL_apply, map_sum, map_smul]

private theorem sum_inner_w1pPartialDerivL {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (w₁ w₂ : W1p volume Ω 2) :
    ∑ k : Fin d, ⟪w1pPartialDerivL k w₁, w1pPartialDerivL k w₂⟫_ℝ =
      ⟪W1p.gradient w₁, W1p.gradient w₂⟫_ℝ := by
  simp_rw [L2.inner_def]
  have hint : ∀ k : Fin d, Integrable
      (fun x => ⟪w1pPartialDerivL k w₁ x, w1pPartialDerivL k w₂ x⟫_ℝ)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := fun k =>
    L2.integrable_inner (w1pPartialDerivL k w₁) (w1pPartialDerivL k w₂)
  rw [← integral_finsetSum Finset.univ fun k _ => hint k]
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.2 fun k : Fin d => w1pPartialDerivL_apply_ae k w₁,
    ae_all_iff.2 fun k : Fin d => w1pPartialDerivL_apply_ae k w₂] with x h1 h2
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [h1 k, h2 k, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

theorem inner_sobolevGradL_eq_rot {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u v : SobolevH1Vec Ω) :
    ⟪sobolevGradL u, sobolevGradL v⟫_ℝ =
      ⟪W1p.gradient (rotCompL g none u), W1p.gradient (rotCompL g none v)⟫_ℝ +
        ∑ j : Fin (d - 1),
          ⟪W1p.gradient (rotCompL g (some j) u), W1p.gradient (rotCompL g (some j) v)⟫_ℝ := by
  have h1 : ⟪sobolevGradL u, sobolevGradL v⟫_ℝ =
      ∑ i : Fin d, ⟪W1p.gradient (u i), W1p.gradient (v i)⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply]
    have hi : ∀ j : Fin d,
        ⟪(sobolevGradL u).ofLp i |>.ofLp j, (sobolevGradL v).ofLp i |>.ofLp j⟫_ℝ =
        ⟪w1pPartialDerivL j (u i), w1pPartialDerivL j (v i)⟫_ℝ := fun j => by
      rw [sobolevGradL_apply, sobolevGradL_apply]
    simp_rw [hi]
    exact sum_inner_w1pPartialDerivL (u i) (v i)
  have hlin : ∀ (w : SobolevH1Vec Ω) (α : Option (Fin (d - 1))),
      W1p.gradient (rotCompL g α w) =
        ∑ i : Fin d, chartFrame g α i • W1p.gradient (w i) := fun w α => by
    simp only [rotCompL_apply, map_sum, map_smul]
  rw [h1, ← Fintype.sum_option (fun α : Option (Fin (d - 1)) =>
    ⟪W1p.gradient (rotCompL g α u), W1p.gradient (rotCompL g α v)⟫_ℝ)]
  simp_rw [hlin, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have hinner : ∀ k : Fin d,
      (∑ α : Option (Fin (d - 1)),
        chartFrame g α i *
          (chartFrame g α k * ⟪W1p.gradient (u i), W1p.gradient (v k)⟫_ℝ)) =
        if i = k then ⟪W1p.gradient (u i), W1p.gradient (v k)⟫_ℝ else 0 := fun k => by
    have hmul : (∑ α : Option (Fin (d - 1)),
          chartFrame g α i *
            (chartFrame g α k * ⟪W1p.gradient (u i), W1p.gradient (v k)⟫_ℝ)) =
        (∑ α : Option (Fin (d - 1)), chartFrame g α i * chartFrame g α k) *
          ⟪W1p.gradient (u i), W1p.gradient (v k)⟫_ℝ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [hmul, sum_chartFrame_coord_mul]
    split_ifs <;> simp
  simp_rw [hinner]
  simp

theorem sobolevDivL_eq_rot_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (u : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      sobolevDivL u x =
        ⟪W1p.gradient (rotCompL g none u) x, chartFrame g none⟫_ℝ +
          ∑ j : Fin (d - 1),
            ⟪W1p.gradient (rotCompL g (some j) u) x, chartFrame g (some j)⟫_ℝ := by
  have hdiv_sum := Lp.coeFn_finsetSum Finset.univ (fun i : Fin d => w1pPartialDerivL i (u i))
  have hgrad_rot : ∀ α : Option (Fin (d - 1)),
      (W1p.gradient (rotCompL g α u) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        fun x => ∑ i : Fin d, (chartFrame g α i) • W1p.gradient (u i) x := fun α => by
    have hlin : W1p.gradient (rotCompL g α u) =
        ∑ i : Fin d, (chartFrame g α i) • W1p.gradient (u i) := by
      simp only [rotCompL_apply, map_sum, map_smul]
    rw [hlin]
    filter_upwards [Lp.coeFn_finsetSum Finset.univ
        (fun i : Fin d => (chartFrame g α i) • W1p.gradient (u i)),
      ae_all_iff.2 fun i : Fin d => Lp.coeFn_smul (chartFrame g α i) (W1p.gradient (u i))]
      with x h1 h2
    rw [h1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => h2 i
  filter_upwards [hdiv_sum, ae_all_iff.2 fun i : Fin d => w1pPartialDerivL_apply_ae i (u i),
    ae_all_iff.2 hgrad_rot] with x hsum hpd hgr
  rw [sobolevDivL_apply, hsum, Finset.sum_apply]
  have hrhs : ⟪W1p.gradient (rotCompL g none u) x, chartFrame g none⟫_ℝ +
        ∑ j : Fin (d - 1),
          ⟪W1p.gradient (rotCompL g (some j) u) x, chartFrame g (some j)⟫_ℝ =
      ∑ α : Option (Fin (d - 1)),
        ⟪W1p.gradient (rotCompL g α u) x, chartFrame g α⟫_ℝ := by
    rw [Fintype.sum_option]
  rw [hrhs]
  simp_rw [hgr, sum_inner, inner_smul_left, RCLike.conj_to_real]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hpd i]
  have hrep : EuclideanSpace.single i (1 : ℝ) =
      ∑ α : Option (Fin (d - 1)), (chartFrame g α i) • chartFrame g α := by
    have hr := ((chartFrame g).sum_repr' (EuclideanSpace.single i (1 : ℝ))).symm
    refine hr.trans (Finset.sum_congr rfl fun α _ => ?_)
    simp [EuclideanSpace.inner_single_right]
  conv_lhs => rw [hrep]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun α _ => by rw [inner_smul_right]

theorem norm_unrotVec_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
      WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
    (w₀ : X) (w' : Fin (d - 1) → X) :
    ‖unrotVec g w₀ w'‖ ≤ (d : ℝ) * (‖w₀‖ + ∑ j : Fin (d - 1), ‖w' j‖) := by
  have hcomp : ∀ i : Fin d,
      ‖unrotVec g w₀ w' i‖ ≤ ‖w₀‖ + ∑ j : Fin (d - 1), ‖w' j‖ := fun i => by
    rw [unrotVec_apply]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      have hle : |chartFrame g none i| ≤ 1 := by
        calc |chartFrame g none i| = ‖chartFrame g none i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖chartFrame g none‖ := PiLp.norm_apply_le _ i
          _ = 1 := (chartFrame g).orthonormal.1 none
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg w₀)).trans_eq (one_mul _)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      have hle : |chartFrame g (some j) i| ≤ 1 := by
        calc |chartFrame g (some j) i| = ‖chartFrame g (some j) i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖chartFrame g (some j)‖ := PiLp.norm_apply_le _ i
          _ = 1 := (chartFrame g).orthonormal.1 (some j)
      exact (mul_le_mul_of_nonneg_right hle (norm_nonneg (w' j))).trans_eq (one_mul _)
  have hsum : ∑ i : Fin d, ‖unrotVec g w₀ w' i‖ ≤
      (d : ℝ) * (‖w₀‖ + ∑ j : Fin (d - 1), ‖w' j‖) := by
    calc ∑ i : Fin d, ‖unrotVec g w₀ w' i‖
        ≤ ∑ _i : Fin d, (‖w₀‖ + ∑ j : Fin (d - 1), ‖w' j‖) :=
          Finset.sum_le_sum fun i _ => hcomp i
      _ = (d : ℝ) * (‖w₀‖ + ∑ j : Fin (d - 1), ‖w' j‖) := by simp; ring
  refine (le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ => norm_nonneg _)).trans hsum
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

end RigidStokesRotation

end TauCeti.PDE

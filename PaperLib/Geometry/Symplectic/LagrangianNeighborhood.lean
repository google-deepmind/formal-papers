module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Liouville
public import TauCeti.Geometry.Symplectic.Lagrangian.Manifold

import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Normed.Module.Alternating.Bilinear
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Graph
import TauCeti.Geometry.Symplectic.Cotangent.Liouville
import TauCeti.Geometry.Symplectic.Darboux.Relative
import TauCeti.Geometry.Symplectic.WittExtension

/-!
# Weinstein's Lagrangian Neighborhood Theorem and Adapted Symplectic Potentials

For a symplectic manifold $(M, \sigma)$ and a smooth Lagrangian map $i \colon L \to M$ whose
differential at $x_0 \in L$ is injective, **Weinstein's Lagrangian neighborhood theorem** provides
a smooth partial diffeomorphism $\Phi$ from the cotangent bundle $T^* L$ (equipped with its
canonical symplectic form $\omega_{\mathrm{can}} = -d\lambda_{\mathrm{can}}$) to $M$ defined on
an open neighborhood of $(x_0, 0) \in T^* L$, agreeing with $i$ along the zero section near $x_0$,
and pulling $\sigma$ back to $\omega_{\mathrm{can}}$ on its entire domain.

As an immediate consequence, on the open neighborhood $U = \mathrm{target}(\Phi) \subseteq M$ of
$i(x_0)$, pushing forward $-\lambda_{\mathrm{can}}$ along $\Phi$ yields a smooth **adapted
symplectic potential** $\theta \in \Omega^1(U)$ satisfying $d\theta = \sigma|_U$ and vanishing
identically as a covector at $i(x)$ for every $x$ near $x_0$.

## Main declarations

* `SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_cotangentBundle`: Weinstein's
  Lagrangian neighborhood theorem as a symplectic partial diffeomorphism from
  `CotangentBundle J L` to `M`.
* `SmoothTwoForm.IsSymplectic.exists_adapted_symplecticPotential`: existence of a local
  smooth primitive $\theta$ of $\sigma$ on an open neighborhood of $i(x_0)$ vanishing on $i(x)$
  for $x$ near $x_0$ (with `-mextDerivₗ` variant `exists_adapted_symplecticPotential_neg`).
* `SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_and_adapted_symplecticPotential`:
  bundled form yielding both the Weinstein neighborhood chart $\Phi$ and the adapted potential
  $\theta$ on $\mathrm{target}(\Phi)$.
* `SymplecticGeometry.cotangentBundle_real_zeroSection_witness`: concrete base
  case on $T^* \mathbb{R}$ along the zero section with global potential $-\lambda_{\mathrm{can}}$.

## References

* A. Weinstein, *Symplectic manifolds and their Lagrangian submanifolds*, Advances in Mathematics
  6 (1971), 329–346.
* A. Cannas da Silva, *Lectures on Symplectic Geometry*, Lecture Notes in Mathematics 1764,
  Springer, 2001, Section 8.1.
* Alex S. Arvanitakis, *Topological defects as lagrangian correspondences*, arXiv:2301.04143
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace SmoothTwoForm.IsSymplectic

open TauCeti

section PotentialHelpers

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G L : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace L] [ChartedSpace G L] [IsManifold J ∞ L]

/-- Pulling back `-liouvilleForm` along any smooth map `g : U → T*L` into an open `U ⊆ M`
yields a 1-form whose exterior derivative equals the pullback of `symplecticForm`. -/
private lemma mextDerivₗ_neg_mpullback_liouville
    (U : Opens M) (g : U → CotangentBundle J L)
    (hg : ContMDiff I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ g) :
    mextDerivₗ I 1 (-SmoothForm.mpullback g hg (CotangentBundle.liouvilleForm J L)) =
      SmoothForm.mpullback g hg (CotangentBundle.symplecticForm J L) := by
  apply SmoothBundleForm.ext
  intro y v
  have h0 : mextDerivₗ I 1 (-SmoothForm.mpullback g hg (CotangentBundle.liouvilleForm J L)) =
      -SmoothForm.mpullback g hg
        (mextDerivₗ (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 1 (CotangentBundle.liouvilleForm J L)) := by
    rw [map_neg, SmoothForm.mextDerivₗ_mpullback]
  have hc0 := congrArg (fun η ↦ η.val y v) h0
  rw [NegMemClass.coe_neg, Pi.neg_apply, neg_apply,
    SmoothForm.coe_mpullback, mpullback_apply] at hc0
  have hsymp := congrArg (fun η ↦ η.val (g y)
      (fun j ↦ mfderiv I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) g y (v j)))
    (CotangentBundle.symplecticForm_eq_neg_mextDerivₗ (I := J) (M := L))
  rw [NegMemClass.coe_neg, Pi.neg_apply, neg_apply] at hsymp
  rw [hc0, ← hsymp, SmoothForm.coe_mpullback, mpullback_apply]

/-- Pulling back `CotangentBundle.symplecticForm` along `Subtype.val ∘ f.symm` equals the
restriction of `σ` to `Φ.target` whenever `Φ` pulls `σ` back to `symplecticForm`. -/
private lemma mpullback_sourceTarget_symm_symplecticForm
    (σ : SmoothTwoForm I M)
    (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞)
    (hpb : ∀ z ∈ Φ.source,
      TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z =
        (CotangentBundle.symplecticForm J L).val z)
    (S : Opens (CotangentBundle J L)) (U : Opens M)
    (hS : S.carrier = Φ.source)
    (f : S ≃ₘ^∞⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ U)
    (hf : ∀ w : S, (f w : M) = Φ w.val) :
    SmoothForm.mpullback (Subtype.val ∘ f.symm)
        (contMDiff_subtypeVal.comp f.symm.contMDiff) (CotangentBundle.symplecticForm J L) =
      SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ := by
  apply SmoothBundleForm.ext
  intro y v
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  let w : S := f.symm y
  have hw1 : (Subtype.val ∘ f.symm) y = w.val := rfl
  have hw_src : w.val ∈ Φ.source := hS ▸ w.property
  have hΦ_eq : Φ ∘ (Subtype.val ∘ f.symm) = (Subtype.val : U → M) := by
    funext y'
    change Φ (f.symm y').val = y'.val
    exact (hf (f.symm y')).symm.trans (congrArg Subtype.val (f.apply_symm_apply y'))
  have hmdΦ : MDifferentiableAt (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ w.val :=
    (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hw_src)).mdifferentiableAt (by simp)
  have hmdg : MDifferentiableAt I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (Subtype.val ∘ f.symm) y :=
    ((contMDiff_subtypeVal (n := ∞) (U := S)).comp f.symm.contMDiff y).mdifferentiableAt
      (by simp)
  have hcomp : mfderiv I I (Φ ∘ (Subtype.val ∘ f.symm)) y =
      (mfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ w.val).comp
        (mfderiv I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (Subtype.val ∘ f.symm) y) :=
    mfderiv_comp y hmdΦ hmdg
  have hev := (Filter.EventuallyEq.of_eq hΦ_eq.symm).mfderiv_eq (I := I) (I' := I) (x := y)
  have hΦw : Φ w.val = y.val := congrFun hΦ_eq y
  have hpbw := congrArg (fun A ↦ A (fun j ↦
    mfderiv I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (Subtype.val ∘ f.symm) y (v j))) (hpb w.val hw_src)
  rw [mpullback_apply] at hpbw
  rw [hw1, ← hpbw]
  have hcast : ∀ (x z : M) (_ : x = z) (a : Fin 2 → TangentSpace I x)
      (b : Fin 2 → TangentSpace I z), (∀ j, (a j : E) = (b j : E)) →
      σ.val x a = σ.val z b := by
    rintro x _ rfl a b hab
    congr 1
    exact funext hab
  refine hcast (Φ w.val) y.val hΦw _ _ (fun j ↦ ?_)
  have hj := DFunLike.congr_fun hev (v j)
  have hj' := DFunLike.congr_fun hcomp (v j)
  have hj1 : (mfderiv I I (Subtype.val : U → M) y (v j) : E) =
      (mfderiv I I (Φ ∘ (Subtype.val ∘ f.symm)) y (v j) : E) :=
    congrArg (fun u : TangentSpace I y.val ↦ (u : E)) hj
  have hj2 : (mfderiv I I (Φ ∘ (Subtype.val ∘ f.symm)) y (v j) : E) =
      (mfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ w.val
        (mfderiv I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) (Subtype.val ∘ f.symm) y (v j)) : E) :=
    congrArg (fun u : TangentSpace I (Φ w.val) ↦ (u : E)) hj'
  exact (hj1.trans hj2).symm

/-- Constructing an adapted symplectic potential `θ` on `U = Φ.target` from any Weinstein
Lagrangian neighborhood chart `Φ` around `(x₀, 0)` by pushing forward `-liouvilleForm`. -/
private theorem adapted_symplecticPotential_of_partialDiffeomorph
    (σ : SmoothTwoForm I M) {i : L → M} {x₀ : L}
    (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞)
    (hz₀ : TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0 ∈ Φ.source)
    (hfix : ∀ᶠ x in 𝓝 x₀,
      TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source ∧
        Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x)
    (hpb : ∀ z ∈ Φ.source,
      TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z =
        (CotangentBundle.symplecticForm J L).val z) :
    ∃ (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      U.carrier = Φ.target ∧
      mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      (∀ x : L, TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source →
        Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x →
        ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0) ∧
      ∀ᶠ x in 𝓝 x₀, ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 := by
  let S : Opens (CotangentBundle J L) := ⟨Φ.source, Φ.open_source⟩
  let U : Opens M := ⟨Φ.target, Φ.open_target⟩
  let f : S ≃ₘ^∞⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ U := Φ.toDiffeomorphSourceTarget
  let g : U → CotangentBundle J L := Subtype.val ∘ f.symm
  have hg : ContMDiff I (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ g :=
    contMDiff_subtypeVal.comp f.symm.contMDiff
  let θ : SmoothForm I U ℝ 1 := -SmoothForm.mpullback g hg (CotangentBundle.liouvilleForm J L)
  have hpull_U : SmoothForm.mpullback g hg (CotangentBundle.symplecticForm J L) =
      SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ :=
    mpullback_sourceTarget_symm_symplecticForm σ Φ hpb S U rfl f
      (PartialDiffeomorph.toDiffeomorphSourceTarget_apply_coe Φ)
  have hdθ : mextDerivₗ I 1 θ =
      SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ :=
    (mextDerivₗ_neg_mpullback_liouville U g hg).trans hpull_U
  have hvanish : ∀ x : L, TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source →
      Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x →
      ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 := by
    intro x hx_src hx_eq
    have hxU : i x ∈ U := by
      rw [← hx_eq]
      exact Φ.map_source hx_src
    refine ⟨hxU, ?_⟩
    have hg_eq : g ⟨i x, hxU⟩ = TotalSpace.mk' (F →L[ℝ] ℝ) x 0 := by
      change (f.symm ⟨i x, hxU⟩ : CotangentBundle J L) = TotalSpace.mk' (F →L[ℝ] ℝ) x 0
      rw [PartialDiffeomorph.toDiffeomorphSourceTarget_symm_apply_coe]
      change Φ.symm (i x) = TotalSpace.mk' (F →L[ℝ] ℝ) x 0
      rw [← hx_eq]
      exact Φ.left_inv hx_src
    have hzero : ∀ (z : CotangentBundle J L), z = TotalSpace.mk' (F →L[ℝ] ℝ) x 0 →
        ∀ u : TangentSpace J z.proj, z.snd u = 0 := by
      rintro z rfl u
      rfl
    ext v
    rw [NegMemClass.coe_neg, Pi.neg_apply, neg_apply,
      SmoothForm.mpullback_apply, CotangentBundle.liouvilleForm_apply,
      FunLike.coe_zero, Pi.zero_apply]
    rw [hzero (g ⟨i x, hxU⟩) hg_eq _, neg_zero]
  have hx₀_fix : Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0) = i x₀ := hfix.self_of_nhds.2
  obtain ⟨hx₀, hθx₀⟩ := hvanish x₀ hz₀ hx₀_fix
  refine ⟨U, hx₀, θ, rfl, hdθ, hθx₀, hvanish, ?_⟩
  filter_upwards [hfix] with x ⟨hx_src, hx_eq⟩
  exact hvanish x hx_src hx_eq

end PotentialHelpers

section Weinstein

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G L : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace L] [ChartedSpace G L] [IsManifold J ∞ L]

/-- **Weinstein's Lagrangian neighborhood theorem.** Let `(M, σ)` be a finite-dimensional
boundaryless symplectic manifold and let `i : L → M` be a smooth Lagrangian map from a
finite-dimensional boundaryless manifold `L` whose differential at `x₀` is injective. Then there
exists a smooth partial diffeomorphism `Φ` from `CotangentBundle J L` to `M`, defined on an open
neighborhood of `(x₀, 0)` in `CotangentBundle J L`, agreeing with `i` along the zero section near
`x₀`, and pulling `σ` back to the canonical symplectic form `CotangentBundle.symplecticForm J L`
on `Φ.source`. -/
theorem exists_partialDiffeomorph_cotangentBundle
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞,
      TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0 ∈ Φ.source ∧
      (∀ᶠ x in 𝓝 x₀,
        TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source ∧
          Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x) ∧
      ∀ z ∈ Φ.source,
        TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z =
          (CotangentBundle.symplecticForm J L).val z := by
  have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold I ((∞ : WithTop ℕ∞) + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 1 L := IsManifold.of_le (n := ∞) (by simp)
  have : IsManifold J 2 L := IsManifold.of_le (n := ∞) (by simp)
  let z₀ : CotangentBundle J L := TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0
  let φL := extChartAt J x₀
  let φM := extChartAt I (i x₀)
  let φT := extChartAt (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) z₀
  let y₀ : F := φL x₀
  let g : F → E := φM ∘ i ∘ φL.symm
  -- Chart target openness/interiority from boundarylessness.
  have hy₀_int : y₀ ∈ interior φL.target :=
    (ModelWithCorners.isInteriorPoint_iff (I := J)).mp BoundarylessManifold.isInteriorPoint
  have hw₀_int : φM (i x₀) ∈ interior φM.target :=
    (ModelWithCorners.isInteriorPoint_iff (I := I)).mp BoundarylessManifold.isInteriorPoint
  have hz₀_int : φT z₀ ∈ interior φT.target :=
    (ModelWithCorners.isInteriorPoint_iff (I := J.prod 𝓘(ℝ, F →L[ℝ] ℝ))).mp
      BoundarylessManifold.isInteriorPoint
  have hφT_zero (x : L) : φT (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = (φL x, 0) := by
    rw [CotangentBundle.extChartAt_apply]
    ext <;> simp [z₀, φL]
  have hφTz₀ : φT z₀ = (y₀, 0) := hφT_zero x₀
  -- Domain `U_L ⊆ interior φL.target` where `i ∘ φL.symm` lands in `φM.source`.
  have hφL_symm_cont : ContinuousOn φL.symm (interior φL.target) :=
    (continuousOn_extChartAt_symm x₀).mono interior_subset
  let U_L : Set F := interior φL.target ∩ (i ∘ φL.symm) ⁻¹' φM.source
  have hU_L_open : IsOpen U_L :=
    (hi.continuous.comp_continuousOn hφL_symm_cont).isOpen_inter_preimage
      isOpen_interior (isOpen_extChartAt_source (i x₀))
  have hy₀U_L : y₀ ∈ U_L := by
    refine ⟨hy₀_int, ?_⟩
    change i (φL.symm (φL x₀)) ∈ φM.source
    rw [φL.left_inv (mem_extChartAt_source x₀)]
    exact mem_extChartAt_source (i x₀)
  have hg_smooth : ContDiffOn ℝ ∞ g U_L := by
    intro q hq
    have hq_t : q ∈ φL.target := interior_subset hq.1
    have hsymm : ContMDiffWithinAt 𝓘(ℝ, F) J ∞ φL.symm U_L q :=
      (contMDiffOn_extChartAt_symm x₀ q hq_t).mono (fun _ hz ↦ interior_subset hz.1)
    have hid : ContMDiffAt J I ∞ i (φL.symm q) := hi (φL.symm q)
    have hφMc : ContMDiffWithinAt I 𝓘(ℝ, E) ∞ φM φM.source (i (φL.symm q)) := by
      have hq_M : i (φL.symm q) ∈ (chartAt H (i x₀)).source := by
        have hq_M0 : i (φL.symm q) ∈ φM.source := hq.2
        dsimp only [φM] at hq_M0
        rwa [extChartAt_source] at hq_M0
      dsimp only [φM]
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt (I := I) (n := ∞) (x := i x₀) (i (φL.symm q)) hq_M
    exact (hφMc.comp q (hid.comp_contMDiffWithinAt q hsymm) fun _ hz ↦ hz.2).contDiffWithinAt
  have hg_at (q : F) (hq : q ∈ U_L) : ContDiffAt ℝ ∞ g q :=
    hg_smooth.contDiffAt (hU_L_open.mem_nhds hq)
  -- Identify `fderiv ℝ g y₀` with `mfderiv J I i x₀`.
  have hdg₀ : fderiv ℝ g y₀ = (mfderiv J I i x₀ : F →L[ℝ] E) := by
    have hmd : MDifferentiableAt J I i x₀ := (hi x₀).mdifferentiableAt (by simp)
    rw [hmd.mfderiv, fderivWithin_of_mem_nhds
      (mem_of_superset (isOpen_interior.mem_nhds hy₀_int)
        (interior_subset.trans (extChartAt_target_subset_range x₀)))]
    rfl
  have hdg₀_inj : Function.Injective (fderiv ℝ g y₀) := by
    rw [hdg₀]
    exact hinj
  -- Linear symplectomorphism `A : (F × StrongDual ℝ F) ≃L[ℝ] E` extending `fderiv ℝ g y₀`.
  let ωE : SymplecticForm E := hσ.isNondegenerate.symplecticFormAt (i x₀)
  let ωFL : SymplecticForm (F × StrongDual ℝ F) := strongDualCotangentSymplecticForm
  have hdimL : 2 * Module.finrank ℝ F = Module.finrank ℝ E := hL.two_mul_finrank hinj
  have hdim : Module.finrank ℝ (F × StrongDual ℝ F) = Module.finrank ℝ E := by
    rw [Module.finrank_prod, ContinuousLinearMap.dual_finrank_eq, ← two_mul, hdimL]
  let S : Submodule ℝ (F × StrongDual ℝ F) := strongDualCotangentZeroSection
  let fS : S →ₗ[ℝ] E := (fderiv ℝ g y₀).toLinearMap ∘ₗ (LinearMap.fst ℝ F (StrongDual ℝ F)).comp
    S.subtype
  have hfS_inj : Function.Injective fS := by
    intro u v huv
    have huv1 : u.val.1 = v.val.1 := hdg₀_inj huv
    have hu2 : u.val.2 = 0 := (mem_strongDualCotangentZeroSection_iff u.val).mp u.property
    have hv2 : v.val.2 = 0 := (mem_strongDualCotangentZeroSection_iff v.val).mp v.property
    exact Subtype.ext (Prod.ext huv1 (hu2.trans hv2.symm))
  have hfS_iso : ∀ u v : S, ωE (fS u) (fS v) = ωFL u.val v.val := by
    intro u v
    have hu2 : u.val.2 = 0 := (mem_strongDualCotangentZeroSection_iff u.val).mp u.property
    have hv2 : v.val.2 = 0 := (mem_strongDualCotangentZeroSection_iff v.val).mp v.property
    have hR : ωFL u.val v.val = 0 := by
      simp [ωFL, strongDualCotangentSymplecticForm_apply, hu2, hv2]
    have hL0 := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff.mp hL.isIsotropicMap) x₀
      (u.val.1 : TangentSpace J x₀) (v.val.1 : TangentSpace J x₀)
    have hL1 : ωE (fS u) (fS v) = 0 := by
      have hsu : fS u = fderiv ℝ g y₀ u.val.1 := rfl
      have hsv : fS v = fderiv ℝ g y₀ v.val.1 := rfl
      have hgu : fderiv ℝ g y₀ u.val.1 = (mfderiv J I i x₀ : F →L[ℝ] E) u.val.1 :=
        DFunLike.congr_fun hdg₀ u.val.1
      have hgv : fderiv ℝ g y₀ v.val.1 = (mfderiv J I i x₀ : F →L[ℝ] E) v.val.1 :=
        DFunLike.congr_fun hdg₀ v.val.1
      rw [hsu, hsv, hgu, hgv]
      exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply _ (i x₀)
        ((mfderiv J I i x₀) (u.val.1 : TangentSpace J x₀))
        ((mfderiv J I i x₀) (v.val.1 : TangentSpace J x₀))).trans hL0
    exact hL1.trans hR.symm
  obtain ⟨A₀, hA₀_symp, hA₀_ext⟩ := SymplecticForm.exists_isSymplectomorphism_extend
    ωFL ωE hdim fS hfS_inj hfS_iso
  let A : (F × StrongDual ℝ F) ≃L[ℝ] E := A₀.toContinuousLinearEquiv
  have hA_inl (q : F) : A (q, 0) = fderiv ℝ g y₀ q := by
    have hmem : (q, (0 : StrongDual ℝ F)) ∈ S :=
      (mem_strongDualCotangentZeroSection_iff _).mpr rfl
    exact hA₀_ext ⟨(q, 0), hmem⟩
  -- Straightening map `h (q, α) = g q + A (0, α)` and its inverse-function-theorem chart `Θ`.
  let h : F × StrongDual ℝ F → E := fun p ↦ g p.1 + A (0, p.2)
  have hh0 (q : F) : h (q, 0) = g q := by simp [h]
  let A_snd : (F × StrongDual ℝ F) →L[ℝ] E :=
    A.toContinuousLinearMap.comp ((ContinuousLinearMap.inr ℝ F (StrongDual ℝ F)).comp
      (ContinuousLinearMap.snd ℝ F (StrongDual ℝ F)))
  have hh_eq : h = fun p ↦ g p.1 + A_snd p := rfl
  have hh_contDiffOn : ContDiffOn ℝ ∞ h (U_L ×ˢ univ) := by
    rw [hh_eq]
    exact (hg_smooth.comp (contDiff_fst.contDiffOn (s := U_L ×ˢ univ)) fun _ hz ↦ hz.1).add
      A_snd.contDiff.contDiffOn
  have hh_fderiv (p : F × StrongDual ℝ F) (hp : p.1 ∈ U_L) :
      fderiv ℝ h p = (fderiv ℝ g p.1).comp (ContinuousLinearMap.fst ℝ F (StrongDual ℝ F)) +
        A_snd := by
    have hg_d : DifferentiableAt ℝ g p.1 := (hg_at p.1 hp).differentiableAt (by simp)
    exact ((hg_d.hasFDerivAt.comp p hasFDerivAt_fst).add A_snd.hasFDerivAt).fderiv
  let s₀ : Set (F × StrongDual ℝ F) := (U_L ×ˢ univ) ∩ h ⁻¹' interior φM.target
  have hs₀_open : IsOpen s₀ :=
    hh_contDiffOn.continuousOn.isOpen_inter_preimage (hU_L_open.prod isOpen_univ) isOpen_interior
  have hy₀_s₀ : (y₀, (0 : StrongDual ℝ F)) ∈ s₀ := by
    refine ⟨⟨hy₀U_L, trivial⟩, ?_⟩
    rw [mem_preimage, hh0]
    change φM (i (φL.symm (φL x₀))) ∈ interior φM.target
    rw [φL.left_inv (mem_extChartAt_source x₀)]
    exact hw₀_int
  have hh_deriv_y₀ : (A : F × StrongDual ℝ F →L[ℝ] E) = fderiv ℝ h (y₀, 0) := by
    rw [hh_fderiv (y₀, 0) hy₀U_L]
    apply ContinuousLinearMap.ext
    rintro ⟨u, β⟩
    simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.inr_apply, A_snd,
      ContinuousLinearEquiv.coe_coe]
    rw [← hA_inl u, ← ContinuousLinearEquiv.map_add]
    simp
  obtain ⟨Θ, hΘ, hy₀Θ, hΘs₀, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (hh_contDiffOn.mono inter_subset_left) hs₀_open hy₀_s₀ (by simp) hh_deriv_y₀
  have hΘ_src_UL (p : F × StrongDual ℝ F) (hp : p ∈ Θ.source) : p.1 ∈ U_L :=
    (hΘs₀ hp).1.1
  have hΘ_mapsTo : MapsTo Θ Θ.source (interior φM.target) := fun p hp ↦ by
    rw [hΘ]
    exact (hΘs₀ hp).2
  have hΘ_contDiffOn : ContDiffOn ℝ ∞ Θ Θ.source := by
    rw [hΘ]
    exact hh_contDiffOn.mono fun _ hp ↦ (hΘs₀ hp).1
  have hΘ_inl (q : F) (hq : (q, (0 : StrongDual ℝ F)) ∈ Θ.source) :
      (fderiv ℝ Θ (q, 0)).comp (.inl ℝ F (StrongDual ℝ F)) = fderiv ℝ g q := by
    rw [hΘ, hh_fderiv (q, 0) (hΘ_src_UL (q, 0) hq)]
    ext u
    simp [A_snd]
  -- Apply relative Darboux on `Θ.source` between `ω₀` (constant) and `ω₁ = Θ^* η`.
  let ω₀ : F × StrongDual ℝ F → (F × StrongDual ℝ F) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun _ ↦ -extDeriv (cotangentLiouvilleForm (V := F)) 0
  have hω₀_apply (p : F × StrongDual ℝ F) (v : Fin 2 → F × StrongDual ℝ F) :
      ω₀ p v = strongDualCotangentSymplecticForm (v 0) (v 1) :=
    neg_extDeriv_cotangentLiouvilleForm_apply 0 v
  let η : E → E [⋀^Fin 2]→L[ℝ] ℝ := RoughForm.inChartAt σ.val (i x₀)
  have hη : ContDiffOn ℝ (⊤ : ℕ∞) η (interior φM.target) :=
    σ.isSmoothForm.contDiffOn_inChartAt_interior_target (i x₀)
  have hdη : ∀ w ∈ interior φM.target, extDeriv η w = 0 := fun w hw ↦
    hσ.isClosed.extDeriv_inChartAt_eq_zero (i x₀) hw
  let ω₁ : F × StrongDual ℝ F → (F × StrongDual ℝ F) [⋀^Fin 2]→L[ℝ] ℝ :=
    fun p ↦ (η (Θ p)).compContinuousLinearMap (fderiv ℝ Θ p)
  have hω₁_smooth : ContDiffOn ℝ (⊤ : ℕ∞) ω₁ Θ.source := fun p hp ↦
    ((hΘ_contDiffOn.contDiffAt (Θ.open_source.mem_nhds hp)).differentialForm_pullback
      (hη.contDiffAt (isOpen_interior.mem_nhds (hΘ_mapsTo hp)))).contDiffWithinAt
  have hdω₁ : ∀ p ∈ Θ.source, extDeriv ω₁ p = 0 := fun p hp ↦ by
    have hη_at := hη.contDiffAt (isOpen_interior.mem_nhds (hΘ_mapsTo hp))
    have hΘ_at := hΘ_contDiffOn.contDiffAt (Θ.open_source.mem_nhds hp)
    rw [extDeriv_pullback (hη_at.differentiableAt (by simp)) hΘ_at (by simp),
      hdη _ (hΘ_mapsTo hp)]
    ext v
    simp
  have htan : ∀ q : F, (q, (0 : StrongDual ℝ F)) ∈ Θ.source →
      (ω₁ (q, 0)).compContinuousLinearMap (.inl ℝ F (StrongDual ℝ F)) =
        (ω₀ (q, 0)).compContinuousLinearMap (.inl ℝ F (StrongDual ℝ F)) := by
    intro q hq
    have hqUL : q ∈ U_L := hΘ_src_UL (q, 0) hq
    have hix_src : i (φL.symm q) ∈ φM.source := hqUL.2
    have hΘ0 : Θ (q, 0) = φM (i (φL.symm q)) := by
      rw [hΘ, hh0]
      rfl
    ext v
    simp only [ω₁, ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
      hΘ_inl q hq, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def,
      ContinuousLinearMap.inl_apply, hω₀_apply, strongDualCotangentSymplecticForm_apply,
      zero_apply, sub_self]
    have hφL_symm_d : MDifferentiableAt 𝓘(ℝ, F) J φL.symm q :=
      ((contMDiffOn_extChartAt_symm (I := J) (n := ∞) x₀).contMDiffAt
        (mem_of_superset (isOpen_interior.mem_nhds hqUL.1) interior_subset)).mdifferentiableAt
        (by simp)
    have hmd_g : MDifferentiableAt 𝓘(ℝ, F) I (i ∘ φL.symm) q :=
      ((hi (φL.symm q)).mdifferentiableAt (by simp)).comp q hφL_symm_d
    have hflat : (η (Θ (q, 0))).compContinuousLinearMap (fderiv ℝ g q) =
        mpullback 𝓘(ℝ, F) J φL.symm (mpullback J I i σ.val) q := by
      rw [← TauCeti.mpullback_comp_at hφL_symm_d ((hi (φL.symm q)).mdifferentiableAt (by simp)),
        ← mpullbackWithin_univ (I := 𝓘(ℝ, F)) (i ∘ φL.symm) σ.val,
        RoughForm.mpullbackWithin_eq_compContinuousLinearMap (f := i ∘ φL.symm) σ.val (i x₀)
          hix_src hmd_g.mdifferentiableWithinAt uniqueDiffWithinAt_univ,
        fderivWithin_univ, hΘ0]
      rfl
    have hiso : mpullback J I i σ.val = 0 := by
      have h0 := (SmoothTwoForm.IsNondegenerate.isIsotropicMap_iff_mpullback_eq_zero
        hi).mp hL.isIsotropicMap
      simpa only [SmoothForm.coe_mpullback, ZeroMemClass.coe_zero] using congrArg Subtype.val h0
    have hres := congrArg (fun A : F [⋀^Fin 2]→L[ℝ] ℝ ↦ A v) hflat
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, hiso,
      map_zero, Pi.zero_apply] at hres
    have h0v : ((0 : TangentSpace 𝓘(ℝ, F) q [⋀^Fin 2]→L[ℝ] Trivial F ℝ q) v : ℝ) = 0 := rfl
    exact hres.trans h0v
  have hnd₀ : ∀ v, (∀ w, ω₀ (y₀, 0) ![v, w] = 0) → v = 0 := fun v hv ↦
    strongDualCotangentSymplecticForm.nondegenerate.1 v fun w ↦ by
      simpa only [hω₀_apply, Matrix.cons_val_zero, Matrix.cons_val_one] using hv w
  have hnd₁ : ∀ v, (∀ w, ω₁ (y₀, 0) ![v, w] = 0) → v = 0 := by
    have hΘy₀ : Θ (y₀, 0) = φM (i x₀) := by
      rw [hΘ, hh0]
      change φM (i (φL.symm (φL x₀))) = φM (i x₀)
      rw [φL.left_inv (mem_extChartAt_source x₀)]
    have hω₁_eq : ω₁ (y₀, 0) = (η (φM (i x₀))).compContinuousLinearMap
        (A : F × StrongDual ℝ F →L[ℝ] E) := by
      simp only [ω₁, hΘy₀, ← hΘ, hh_deriv_y₀]
    rw [hω₁_eq]
    exact (η (φM (i x₀))).nondegenerate_compContinuousLinearEquiv A
      (σ.inChartAt_extChartAt_self_nondegenerate (x := i x₀)
        (hσ.isNondegenerate.nondegenerate_bilinFormAt (i x₀)))
  -- Apply relative Darboux on `Θ.source`.
  obtain ⟨ψ, hψ_fix, hψ_pb⟩ :=
    exists_diffeomorph_fix_zeroSection_eventually_compContinuousLinearMap_fderiv_eq
      (r := (⊤ : ℕ∞)) le_top Θ.open_source hy₀Θ contDiffOn_const hω₁_smooth
      (fun _ _ ↦ by
        rw [extDeriv, fderiv_const_apply,
          ← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero])
      hdω₁ htan hnd₀ hnd₁
  -- Choose an open neighborhood `O` of `(y₀, 0)` inside `Θ.source ∩ interior φT.target`
  -- mapped by `ψ` into `Θ.source` and satisfying the pullback identity.
  have hψ_y₀ : ψ (y₀, 0) = (y₀, 0) := hψ_fix.self_of_nhds
  have hO_mem : Θ.source ∩ interior φT.target ∩ ψ ⁻¹' Θ.source ∩
      {z | (ω₁ (ψ z)).compContinuousLinearMap (fderiv ℝ ψ z) = ω₀ z} ∈ 𝓝 (y₀, 0) :=
    inter_mem (inter_mem (inter_mem (Θ.open_source.mem_nhds hy₀Θ)
      (isOpen_interior.mem_nhds (hφTz₀ ▸ hz₀_int)))
      (ψ.continuous.continuousAt.preimage_mem_nhds
        (by rw [hψ_y₀]; exact Θ.open_source.mem_nhds hy₀Θ)))
      hψ_pb
  obtain ⟨O, hO_sub, hO_open, hy₀_O⟩ := mem_nhds_iff.1 hO_mem
  let Θd : PartialDiffeomorph 𝓘(ℝ, F × StrongDual ℝ F) 𝓘(ℝ, E) (F × StrongDual ℝ F) E ∞ :=
    PartialDiffeomorph.ofOpenPartialHomeomorph Θ hΘ_contDiffOn hΘsymm
  let Φ_flat : PartialDiffeomorph 𝓘(ℝ, F × StrongDual ℝ F) 𝓘(ℝ, E) (F × StrongDual ℝ F) E ∞ :=
    (ψ.toPartialDiffeomorph.restrOpen O hO_open).trans Θd
  let eT := extChartPartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) ∞ z₀
  let eM := extChartPartialDiffeomorph I ∞ (i x₀)
  let Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞ :=
    eT.trans (Φ_flat.trans eM.symm)
  have hΘd_eq : Θd.toPartialEquiv = Θ.toPartialEquiv :=
    PartialDiffeomorph.ofOpenPartialHomeomorph_toPartialEquiv Θ hΘ_contDiffOn hΘsymm
  have hΘd_coe (p : F × StrongDual ℝ F) : Θd p = Θ p := by
    change Θd.toPartialEquiv p = Θ.toPartialEquiv p
    rw [hΘd_eq]
  have hΘd_src : Θd.source = Θ.source := congrArg PartialEquiv.source hΘd_eq
  have hψ_peq : ψ.toPartialDiffeomorph.toPartialEquiv = ψ.toEquiv.toPartialEquiv :=
    ψ.toPartialDiffeomorph_toPartialEquiv
  have hψ_coe (p : F × StrongDual ℝ F) : ψ.toPartialDiffeomorph p = ψ p := by
    change ψ.toPartialDiffeomorph.toPartialEquiv p = ψ.toEquiv.toPartialEquiv p
    rw [hψ_peq]
  have hψ_src : ψ.toPartialDiffeomorph.source = univ :=
    congrArg PartialEquiv.source hψ_peq
  have hΦ_flat_coe (p : F × StrongDual ℝ F) : Φ_flat p = Θ (ψ p) := by
    dsimp only [Φ_flat]
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, PartialDiffeomorph.coe_restrOpen,
      hψ_coe, hΘd_coe]
  have hΦ_flat_src (p : F × StrongDual ℝ F) :
      p ∈ Φ_flat.source ↔ p ∈ O ∧ ψ p ∈ Θ.source := by
    dsimp only [Φ_flat]
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.restrOpen_source, mem_inter_iff,
      mem_inter_iff, mem_preimage, PartialDiffeomorph.coe_restrOpen, hψ_src, hψ_coe, hΘd_src]
    exact ⟨fun ⟨⟨_, hpO⟩, hpΘ⟩ ↦ ⟨hpO, hpΘ⟩, fun ⟨hpO, hpΘ⟩ ↦ ⟨⟨trivial, hpO⟩, hpΘ⟩⟩
  have hΦ_coe (z : CotangentBundle J L) : Φ z = φM.symm (Θ (ψ (φT z))) := by
    dsimp only [Φ, eT, eM]
    rw [PartialDiffeomorph.coe_trans, Function.comp_apply, PartialDiffeomorph.coe_trans,
      Function.comp_apply, coe_extChartPartialDiffeomorph, hΦ_flat_coe]
    exact extChartPartialDiffeomorph_symm_apply I ∞ (i x₀) (Θ (ψ (φT z)))
  have hΦ_src (z : CotangentBundle J L) : z ∈ Φ.source ↔
      z ∈ φT.source ∧ φT z ∈ O := by
    have heT_coe : eT z = φT z := congrFun (coe_extChartPartialDiffeomorph _ _ _) z
    have heT_src : z ∈ eT.source ↔ z ∈ φT.source ∧ φT z ∈ interior φT.target := by
      rw [extChartPartialDiffeomorph_source]
      rfl
    have heM_src : eM.symm.source = interior φM.target :=
      extChartPartialDiffeomorph_target I ∞ (i x₀)
    dsimp only [Φ]
    rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source, mem_inter_iff,
      mem_preimage, mem_inter_iff, mem_preimage, heT_src, heT_coe, hΦ_flat_src, hΦ_flat_coe,
      heM_src]
    constructor
    · rintro ⟨⟨hzs, _⟩, ⟨hzO, _⟩, _⟩
      exact ⟨hzs, hzO⟩
    · rintro ⟨hzs, hzO⟩
      refine ⟨⟨hzs, (hO_sub hzO).1.1.2⟩, ⟨hzO, (hO_sub hzO).1.2⟩, ?_⟩
      exact hΘ_mapsTo (hO_sub hzO).1.2
  refine ⟨Φ, (hΦ_src z₀).mpr ⟨mem_extChartAt_source z₀, hφTz₀ ▸ hy₀_O⟩, ?_, ?_⟩
  · -- Agreement with `i` along the zero section near `x₀`.
    have hzero_cont : ContinuousAt
        (zeroSection (F →L[ℝ] ℝ) (fun x : L ↦ TangentSpace J x →L[ℝ] ℝ)) x₀ :=
      (contMDiff_zeroSection ℝ (IB := J) (n := ∞) (F := F →L[ℝ] ℝ)
        (E := fun x : L ↦ TangentSpace J x →L[ℝ] ℝ)).continuous.continuousAt
    have hsrc_ev : ∀ᶠ x in 𝓝 x₀,
        TotalSpace.mk' (F →L[ℝ] ℝ) x (0 : TangentSpace J x →L[ℝ] ℝ) ∈ φT.source :=
      hzero_cont.preimage_mem_nhds (extChartAt_source_mem_nhds z₀)
    have hφL_cont : ContinuousAt φL x₀ :=
      (continuousAt_extChartAt x₀)
    have hO_ev : ∀ᶠ x in 𝓝 x₀, (φL x, (0 : StrongDual ℝ F)) ∈ O :=
      ((hφL_cont.prodMk continuousAt_const)).preimage_mem_nhds (hO_open.mem_nhds hy₀_O)
    have hfix_ev : ∀ᶠ x in 𝓝 x₀, ψ (φL x, 0) = (φL x, 0) :=
      hφL_cont.eventually hψ_fix
    have hφL_src_ev : ∀ᶠ x in 𝓝 x₀, x ∈ φL.source := extChartAt_source_mem_nhds x₀
    have hi_src_ev : ∀ᶠ x in 𝓝 x₀, i x ∈ φM.source :=
      (hi x₀).continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (i x₀))
    filter_upwards [hsrc_ev, hO_ev, hfix_ev, hφL_src_ev, hi_src_ev] with
        x hx_src hx_O hx_fix hx_L hx_M
    refine ⟨(hΦ_src _).mpr ⟨hx_src, by rw [hφT_zero]; exact hx_O⟩, ?_⟩
    rw [hΦ_coe, hφT_zero, hx_fix, hΘ, hh0]
    change φM.symm (φM (i (φL.symm (φL x)))) = i x
    rw [φL.left_inv hx_L, φM.left_inv hx_M]
  · -- Symplectic pullback identity on `Φ.source`.
    intro z hz
    obtain ⟨hz_src, hz_O⟩ := (hΦ_src z).1 hz
    let w : F × StrongDual ℝ F := φT z
    have hw_tgt : w ∈ φT.target := φT.map_source hz_src
    have hw_O : w ∈ O := hz_O
    have hΦz_M : Φ z ∈ φM.source := by
      rw [hΦ_coe]
      exact φM.map_target (interior_subset (hΘ_mapsTo (hO_sub hw_O).1.2))
    have hφM_Φz : φM (Φ z) = Φ_flat w := by
      rw [hΦ_coe, hΦ_flat_coe]
      exact φM.right_inv (interior_subset (hΘ_mapsTo (hO_sub hw_O).1.2))
    have hΦ_flat_deriv : fderiv ℝ Φ_flat w =
        (fderiv ℝ Θ (ψ w)).comp (fderiv ℝ ψ w) := by
      have hψ_at : DifferentiableAt ℝ ψ w :=
        mdifferentiableAt_iff_differentiableAt.1 ((ψ.contMDiff w).mdifferentiableAt (by simp))
      have hΘ_at : DifferentiableAt ℝ Θ (ψ w) :=
        (hΘ_contDiffOn.contDiffAt (Θ.open_source.mem_nhds (hO_sub hw_O).1.2)).differentiableAt
          (by simp)
      have hfn : (Φ_flat : F × StrongDual ℝ F → E) = Θ ∘ ψ := funext hΦ_flat_coe
      rw [hfn]
      exact (hΘ_at.hasFDerivAt.comp w hψ_at.hasFDerivAt).fderiv
    have hpb_flat : (η (Φ_flat w)).compContinuousLinearMap (fderiv ℝ Φ_flat w) = ω₀ w := by
      rw [hΦ_flat_deriv,
        ← ContinuousAlternatingMap.compContinuousLinearMap_compContinuousLinearMap,
        hΦ_flat_coe]
      exact (hO_sub hw_O).2
    have hloc : φM ∘ Φ =ᶠ[𝓝 z] Φ_flat ∘ φT := by
      filter_upwards [Φ.open_source.mem_nhds hz] with z' hz'
      obtain ⟨-, hz'_O⟩ := (hΦ_src z').1 hz'
      dsimp only [Function.comp_apply]
      rw [hΦ_coe, hΦ_flat_coe]
      exact φM.right_inv (interior_subset (hΘ_mapsTo (hO_sub hz'_O).1.2))
    have hφMd : MDifferentiableAt I 𝓘(ℝ, E) φM (Φ z) :=
      mdifferentiableAt_extChartAt (by simpa only [φM, extChartAt_source] using hΦz_M)
    have hφTd : MDifferentiableAt (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) 𝓘(ℝ, F × StrongDual ℝ F) φT z :=
      mdifferentiableAt_extChartAt (by simpa only [φT, extChartAt_source] using hz_src)
    have hΦ_flat_d : MDifferentiableAt 𝓘(ℝ, F × StrongDual ℝ F) 𝓘(ℝ, E) Φ_flat w :=
      (Φ_flat.contMDiffOn_toFun.contMDiffAt
        (Φ_flat.open_source.mem_nhds
          ((hΦ_flat_src w).mpr ⟨hw_O, (hO_sub hw_O).1.2⟩))).mdifferentiableAt (by simp)
    have hΦd : MDifferentiableAt (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ z :=
      (Φ.contMDiffOn_toFun.contMDiffAt (Φ.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
    have hchain (u : TangentSpace (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) z) :
        mvfderiv I φM (Φ z) (mfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ z u) =
          fderiv ℝ Φ_flat w (mvfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) φT z u) := by
      rw [← mvfderiv_comp_apply z hφMd hΦd, hloc.mvfderiv_eq]
      exact mvfderiv_comp_apply_of_differentiableAt (I := J.prod 𝓘(ℝ, F →L[ℝ] ℝ))
        (g := φT) (φ := Φ_flat) (mdifferentiableAt_iff_differentiableAt.1 hΦ_flat_d) hφTd u
    ext v
    have h1 : TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z v =
        η (Φ_flat w)
          (fun j ↦ fderiv ℝ Φ_flat w (mvfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) φT z (v j))) := by
      rw [mpullback_apply, RoughForm.apply_eq_inChartAt_mvfderiv σ.val hΦz_M]
      simp only [← hφM_Φz, η, φM, hchain]
    have h2 : (CotangentBundle.symplecticForm J L).val z v =
        ω₀ w (fun j ↦ mvfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) φT z (v j)) := by
      rw [RoughForm.apply_eq_inChartAt_mvfderiv (CotangentBundle.symplecticForm J L).val hz_src]
      rw [CotangentBundle.inChartAt_symplecticForm_apply z₀ hw_tgt, hω₀_apply w]
    have h3 := congrArg (fun A : (F × StrongDual ℝ F) [⋀^Fin 2]→L[ℝ] ℝ ↦
      A (fun j ↦ mvfderiv (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) φT z (v j))) hpb_flat
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply] at h3
    exact h1.trans (h3.trans h2.symm)

/-- **Adapted symplectic potential along a Lagrangian immersion.** Under the hypotheses of
Weinstein's Lagrangian neighborhood theorem, there exist an open neighborhood `U` of `i x₀` in `M`
and a smooth 1-form `θ` on `U` with `dθ = σ|_U` such that `θ` vanishes identically as a covector
at `i x₀` and at `i x` for all `x` in a neighborhood of `x₀`. -/
theorem exists_adapted_symplecticPotential
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      ∀ᶠ x in 𝓝 x₀, ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 := by
  obtain ⟨Φ, hz₀, hfix, hpb⟩ := exists_partialDiffeomorph_cotangentBundle hσ hi hL hinj
  obtain ⟨U, hx₀, θ, -, hdθ, hθ₀, -, hev⟩ :=
    adapted_symplecticPotential_of_partialDiffeomorph σ Φ hz₀ hfix hpb
  exact ⟨U, hx₀, θ, hdθ, hθ₀, hev⟩

/-- Negative-sign variant of `exists_adapted_symplecticPotential`, giving `-dθ = σ|_U` with `θ`
vanishing along `i` near `x₀`. -/
theorem exists_adapted_symplecticPotential_neg
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      -mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      ∀ᶠ x in 𝓝 x₀, ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 := by
  obtain ⟨U, hx₀, θ, hdθ, hθ₀, hev⟩ := exists_adapted_symplecticPotential hσ hi hL hinj
  refine ⟨U, hx₀, -θ, by rw [map_neg, neg_neg, hdθ], ?_, ?_⟩
  · simp [hθ₀]
  · filter_upwards [hev] with x ⟨hx, hθx⟩
    exact ⟨hx, by simp [hθx]⟩

/-- Bundled form of Weinstein's Lagrangian neighborhood theorem together with the induced adapted
symplectic potential `θ` on `U = Φ.target`, vanishing at `i x` whenever `Φ (x, 0) = i x`. -/
theorem exists_partialDiffeomorph_and_adapted_symplecticPotential
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞)
      (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      U.carrier = Φ.target ∧
      TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0 ∈ Φ.source ∧
      (∀ᶠ x in 𝓝 x₀,
        TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source ∧
          Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x) ∧
      (∀ z ∈ Φ.source,
        TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z =
          (CotangentBundle.symplecticForm J L).val z) ∧
      mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      ∀ x : L, TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source →
        Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x →
        ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 := by
  obtain ⟨Φ, hz₀, hfix, hpb⟩ := exists_partialDiffeomorph_cotangentBundle hσ hi hL hinj
  obtain ⟨U, hx₀, θ, hU, hdθ, hθ₀, hvanish, -⟩ :=
    adapted_symplecticPotential_of_partialDiffeomorph σ Φ hz₀ hfix hpb
  exact ⟨Φ, U, hx₀, θ, hU, hz₀, hfix, hpb, hdθ, hθ₀, hvanish⟩

end Weinstein

end SmoothTwoForm.IsSymplectic

namespace SymplecticGeometry

open TauCeti

section Witness

/-- Concrete base case on `CotangentBundle 𝓘(ℝ) ℝ` along the zero section: the canonical
symplectic form `ω = -dλ` is symplectic, the zero section is a smooth Lagrangian immersion at
every `x₀ : ℝ`, and `-CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ` is a global smooth primitive of `ω`
vanishing everywhere along the zero section. -/
theorem cotangentBundle_real_zeroSection_witness (x₀ : ℝ) :
    let i : ℝ → CotangentBundle 𝓘(ℝ) ℝ :=
      zeroSection (ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ)
    let σ := CotangentBundle.symplecticForm 𝓘(ℝ) ℝ
    let θ : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) (CotangentBundle 𝓘(ℝ) ℝ) ℝ 1 :=
      -CotangentBundle.liouvilleForm 𝓘(ℝ) ℝ
    σ.IsSymplectic ∧
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) ∞ i ∧
    (CotangentBundle.isSymplectic_symplecticForm
      (I := 𝓘(ℝ)) (M := ℝ)).isNondegenerate.IsLagrangianMap 𝓘(ℝ) i ∧
    Function.Injective (mfderiv 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) i x₀) ∧
    mextDerivₗ (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 1 θ = σ ∧
    ∀ x : ℝ, θ.val (i x) = 0 := by
  refine ⟨CotangentBundle.isSymplectic_symplecticForm,
    contMDiff_zeroSection ℝ (IB := 𝓘(ℝ)) (F := ℝ →L[ℝ] ℝ)
      (E := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ),
    CotangentBundle.isLagrangianMap_zeroSection, ?_, ?_, ?_⟩
  · exact Bundle.mfderiv_injective_of_proj_comp_eq_id
      ((contMDiff_zeroSection ℝ (IB := 𝓘(ℝ)) (n := ∞) (F := ℝ →L[ℝ] ℝ)
        (E := fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) x₀).mdifferentiableAt (by simp)) rfl
  · rw [map_neg, ← CotangentBundle.symplecticForm_eq_neg_mextDerivₗ]
  · intro x
    ext v
    rw [NegMemClass.coe_neg, Pi.neg_apply, neg_apply,
      CotangentBundle.liouvilleForm_apply, FunLike.coe_zero, Pi.zero_apply]
    have hlhs : (zeroSection (ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) x).snd
        (mfderiv (𝓘(ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)) 𝓘(ℝ) TotalSpace.proj
          (zeroSection (ℝ →L[ℝ] ℝ) (fun x : ℝ ↦ TangentSpace 𝓘(ℝ) x →L[ℝ] ℝ) x) (v 0)) = 0 := rfl
    rw [hlhs, neg_zero]

end Witness

end SymplecticGeometry

section CompatShims

open SmoothTwoForm.IsSymplectic renaming
  exists_partialDiffeomorph_cotangentBundle → canonical_exists_partialDiffeomorph_cotangentBundle,
  exists_adapted_symplecticPotential → canonical_exists_adapted_symplecticPotential,
  exists_adapted_symplecticPotential_neg → canonical_exists_adapted_symplecticPotential_neg,
  exists_partialDiffeomorph_and_adapted_symplecticPotential →
    canonical_exists_partialDiffeomorph_and_adapted_symplecticPotential

namespace TauCeti.SmoothTwoForm.IsSymplectic

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F G L : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G} [J.Boundaryless]
  [TopologicalSpace L] [ChartedSpace G L] [IsManifold J ∞ L]

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_cotangentBundle`. -/
theorem exists_partialDiffeomorph_cotangentBundle
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞,
      TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0 ∈ Φ.source ∧
      (∀ᶠ x in 𝓝 x₀,
        TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source ∧
          Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x) ∧
      ∀ z ∈ Φ.source,
        TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z =
          (CotangentBundle.symplecticForm J L).val z :=
  canonical_exists_partialDiffeomorph_cotangentBundle hσ hi hL hinj

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for `SmoothTwoForm.IsSymplectic.exists_adapted_symplecticPotential`. -/
theorem exists_adapted_symplecticPotential
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      ∀ᶠ x in 𝓝 x₀, ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 :=
  canonical_exists_adapted_symplecticPotential hσ hi hL hinj

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsSymplectic.exists_adapted_symplecticPotential_neg`. -/
theorem exists_adapted_symplecticPotential_neg
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      -mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      ∀ᶠ x in 𝓝 x₀, ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 :=
  canonical_exists_adapted_symplecticPotential_neg hσ hi hL hinj

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
/-- Compatibility alias for
`SmoothTwoForm.IsSymplectic.exists_partialDiffeomorph_and_adapted_symplecticPotential`. -/
theorem exists_partialDiffeomorph_and_adapted_symplecticPotential
    {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
    {i : L → M} (hi : ContMDiff J I ∞ i)
    (hL : hσ.isNondegenerate.IsLagrangianMap J i)
    {x₀ : L} (hinj : Function.Injective (mfderiv J I i x₀)) :
    ∃ (Φ : PartialDiffeomorph (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I (CotangentBundle J L) M ∞)
      (U : Opens M) (hx₀ : i x₀ ∈ U) (θ : SmoothForm I U ℝ 1),
      U.carrier = Φ.target ∧
      TotalSpace.mk' (F →L[ℝ] ℝ) x₀ 0 ∈ Φ.source ∧
      (∀ᶠ x in 𝓝 x₀,
        TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source ∧
          Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x) ∧
      (∀ z ∈ Φ.source,
        TauCeti.mpullback (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) I Φ σ.val z =
          (CotangentBundle.symplecticForm J L).val z) ∧
      mextDerivₗ I 1 θ = SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ ∧
      θ.val ⟨i x₀, hx₀⟩ = 0 ∧
      ∀ x : L, TotalSpace.mk' (F →L[ℝ] ℝ) x 0 ∈ Φ.source →
        Φ (TotalSpace.mk' (F →L[ℝ] ℝ) x 0) = i x →
        ∃ hx : i x ∈ U, θ.val ⟨i x, hx⟩ = 0 :=
  canonical_exists_partialDiffeomorph_and_adapted_symplecticPotential hσ hi hL hinj

end TauCeti.SmoothTwoForm.IsSymplectic

end CompatShims

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles
public import PaperLib.Geometry.PseudoRiemannian.Conformal.WeylCurvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Restriction

import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame
import TauCeti.LinearAlgebra.Matrix.BilinearForm

/-!
# Pseudo-Riemannian Einstein Tensor, Coordinate-Jet Bridges, and Open-Subset Metrics

Indefinite-metric Einstein tensor `G = Ric - (Scal / 2) g` on `ContMDiffNondegenerateMetric`
(without `[RiemannianBundle]`), second-order coordinate-jet formulas (`ricciOfJet`,
`einsteinOfJet`, `riemannLowerOfJet`, `schoutenOfJet`, `weylOfJet`, `lieDerivOfJet`) and chart
bridge theorems for arbitrary Levi-Civita connections of smooth nondegenerate metrics, together with
smooth nondegenerate metric constructors on open subsets of normed spaces and `Fin n → ℝ`.

## Main declarations

- `PseudoRiemannian.ricciOfJet`, `PseudoRiemannian.einsteinOfJet`,
  `PseudoRiemannian.riemannLowerOfJet`, `PseudoRiemannian.schoutenOfJet`,
  `PseudoRiemannian.kulkarniNomizuOfJet`, `PseudoRiemannian.weylOfJet`,
  `PseudoRiemannian.lieDerivOfJet`, and continuity in nondegenerate coordinate jets.
- `PaperLib.PseudoRiemannian.einsteinTensor`,
  `PaperLib.PseudoRiemannian.metricTrace_einsteinTensor`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsMetricCompatible.einsteinTensor_isSymm`,
  `TauCeti.Manifold.ContMDiffNondegenerateMetric.einsteinTensor_eq_zero_iff_ricciTensor_eq_zero`.
- `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsLeviCivitaConnection.ricciTensor_eq_ricciOfJet`,
  `scalarCurvature_eq_scalarCurvatureOfJet`, `einsteinTensor_eq_einsteinOfJet`,
  `riemannTensor_eq_riemannLowerOfJet`, `schoutenTensor_eq_schoutenOfJet`,
  `weylTensor_eq_weylOfJet`, `lieDerivMetric_localFrame_eq_lieDerivOfJet`.
- `TopologicalSpace.Opens.contMDiffNondegenerateMetricOfBilin`,
  `TopologicalSpace.Opens.contMDiffNondegenerateMetricOfMatrix`, and coordinate-jet bridges on
  open coordinate domains.

## References

* Andronikos Paliathanasis, *Exact Anti-Self-Dual four-manifolds with a Killing symmetry by
  similarity transformations*, arXiv:2105.07802 (2021) (source licensed under CC BY 4.0).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Module Set Topology VectorField
open scoped ContDiff Manifold Matrix Topology

noncomputable section

/-! ### 1. Coordinate-Jet Curvature, Weyl, Einstein, and Lie-Derivative Expressions -/

namespace PseudoRiemannian

section CoordinateJets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Ricci curvature coefficients of a coordinate jet** `(g, ∂g, ∂²g)`:
`Ric_{jk} = ∑_i R^i_{ijk}`. -/
@[expose] def ricciOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (j k : ι) : ℝ :=
  ∑ i, TauCeti.Manifold.riemannOfJet g dg ddg i j k i

/-- Unfolding formula for `PseudoRiemannian.ricciOfJet`. -/
theorem ricciOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (j k : ι) :
    ricciOfJet g dg ddg j k = ∑ i, TauCeti.Manifold.riemannOfJet g dg ddg i j k i := by
  rfl

/-- `scalarCurvatureOfJet` equals the inverse-metric trace `∑_{j,k} g^{jk} Ric_{jk}`. -/
theorem scalarCurvatureOfJet_eq_sum_ricciOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) :
    TauCeti.Manifold.scalarCurvatureOfJet g dg ddg =
      ∑ j, ∑ k, g⁻¹ j k * ricciOfJet g dg ddg j k := by
  rw [TauCeti.Manifold.scalarCurvatureOfJet_def]; rfl

/-- **Einstein tensor coefficients of a coordinate jet** `(g, ∂g, ∂²g)`:
`G_{jk} = Ric_{jk} - (Scal / 2) g_{jk}`. -/
@[expose] def einsteinOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (j k : ι) : ℝ :=
  ricciOfJet g dg ddg j k - (TauCeti.Manifold.scalarCurvatureOfJet g dg ddg / 2) * g j k

/-- Unfolding formula for `PseudoRiemannian.einsteinOfJet`. -/
theorem einsteinOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (j k : ι) :
    einsteinOfJet g dg ddg j k =
      ricciOfJet g dg ddg j k - (TauCeti.Manifold.scalarCurvatureOfJet g dg ddg / 2) * g j k := by
  rfl

/-- **Metric-lowered Riemann curvature coefficients of a coordinate jet**:
`Rm_{ijkl} = ∑_m R^m_{ijk} g_{ml}`. -/
@[expose] def riemannLowerOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (i j k l : ι) : ℝ :=
  ∑ m, TauCeti.Manifold.riemannOfJet g dg ddg i j k m * g m l

/-- Unfolding formula for `PseudoRiemannian.riemannLowerOfJet`. -/
theorem riemannLowerOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ)
    (ddg : ι → ι → ι → ι → ℝ) (i j k l : ι) :
    riemannLowerOfJet g dg ddg i j k l =
      ∑ m, TauCeti.Manifold.riemannOfJet g dg ddg i j k m * g m l := by
  rfl

/-- **Schouten tensor coefficients of a coordinate jet**:
`P_{jk} = (n - 2)⁻¹ (Ric_{jk} - (Scal / (2 (n - 1))) g_{jk})` where `n = Fintype.card ι`. -/
@[expose] def schoutenOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (j k : ι) : ℝ :=
  ((Fintype.card ι : ℝ) - 2)⁻¹ *
    (ricciOfJet g dg ddg j k -
      (TauCeti.Manifold.scalarCurvatureOfJet g dg ddg / (2 * ((Fintype.card ι : ℝ) - 1))) *
        g j k)

/-- Unfolding formula for `PseudoRiemannian.schoutenOfJet`. -/
theorem schoutenOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (j k : ι) :
    schoutenOfJet g dg ddg j k =
      ((Fintype.card ι : ℝ) - 2)⁻¹ *
        (ricciOfJet g dg ddg j k -
          (TauCeti.Manifold.scalarCurvatureOfJet g dg ddg / (2 * ((Fintype.card ι : ℝ) - 1))) *
            g j k) := by
  rfl

/-- **Kulkarni–Nomizu product of coordinate bilinear arrays**:
`(P ⊙ g)_{ijkl} = P_{il} g_{jk} + P_{jk} g_{il} - P_{ik} g_{jl} - P_{jl} g_{ik}`. -/
@[expose] def kulkarniNomizuOfJet (P g : ι → ι → ℝ) (i j k l : ι) : ℝ :=
  P i l * g j k + P j k * g i l - P i k * g j l - P j l * g i k

omit [Fintype ι] [DecidableEq ι] in
/-- Unfolding formula for `PseudoRiemannian.kulkarniNomizuOfJet`. -/
theorem kulkarniNomizuOfJet_def (P g : ι → ι → ℝ) (i j k l : ι) :
    kulkarniNomizuOfJet P g i j k l =
      P i l * g j k + P j k * g i l - P i k * g j l - P j l * g i k := by
  rfl

/-- **Lowered `(0, 4)` Weyl curvature coefficients of a coordinate jet**:
`W_{ijkl} = Rm_{ijkl} - (P ⊙ g)_{ijkl}`. -/
@[expose] def weylOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (i j k l : ι) : ℝ :=
  riemannLowerOfJet g dg ddg i j k l - kulkarniNomizuOfJet (schoutenOfJet g dg ddg) g i j k l

/-- Unfolding formula for `PseudoRiemannian.weylOfJet`. -/
theorem weylOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (ddg : ι → ι → ι → ι → ℝ)
    (i j k l : ι) :
    weylOfJet g dg ddg i j k l =
      riemannLowerOfJet g dg ddg i j k l -
        kulkarniNomizuOfJet (schoutenOfJet g dg ddg) g i j k l := by
  rfl

/-- **Coordinate formula for the metric Lie derivative** `(𝓛_X g)_{ij}` for a vector field with
components `X r` and partial derivatives `dX a b = ∂_a X^b`:
`(𝓛_X g)_{ij} = ∑_r X^r ∂_r g_{ij} + ∑_r (g_{rj} ∂_i X^r + g_{ir} ∂_j X^r)`. -/
@[expose] def lieDerivOfJet (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (X : ι → ℝ)
    (dX : ι → ι → ℝ) (i j : ι) : ℝ :=
  ∑ r, X r * dg r i j + ∑ r, (g r j * dX i r + g i r * dX j r)

omit [DecidableEq ι] in
/-- Unfolding formula for `PseudoRiemannian.lieDerivOfJet`. -/
theorem lieDerivOfJet_def (g : Matrix ι ι ℝ) (dg : ι → ι → ι → ℝ) (X : ι → ℝ)
    (dX : ι → ι → ℝ) (i j : ι) :
    lieDerivOfJet g dg X dX i j =
      ∑ r, X r * dg r i j + ∑ r, (g r j * dX i r + g i r * dX j r) := by
  rfl

section JetContinuity

variable {X : Type*} [TopologicalSpace X] {g : X → Matrix ι ι ℝ}
  {dg : X → ι → ι → ι → ℝ} {ddg : X → ι → ι → ι → ι → ℝ} {x : X}

/-- `ricciOfJet` is continuous at every jet whose Gram matrix is invertible. -/
theorem continuousAt_ricciOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) (j k : ι) :
    ContinuousAt (fun y ↦ ricciOfJet (g y) (dg y) (ddg y) j k) x :=
  tendsto_finsetSum _ fun i _ ↦ ContinuousAt.riemannOfJet hg hdet hdg hddg i j k i

/-- `einsteinOfJet` is continuous at every jet whose Gram matrix is invertible. -/
theorem continuousAt_einsteinOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) (j k : ι) :
    ContinuousAt (fun y ↦ einsteinOfJet (g y) (dg y) (ddg y) j k) x := by
  have hgjk : ContinuousAt (fun y ↦ g y j k) x :=
    (by fun_prop : Continuous fun M : Matrix ι ι ℝ ↦ M j k).continuousAt.comp hg
  exact (continuousAt_ricciOfJet hg hdet hdg hddg j k).sub
    (((ContinuousAt.scalarCurvatureOfJet hg hdet hdg hddg).div_const 2).mul hgjk)

/-- `weylOfJet` is continuous at every jet whose Gram matrix is invertible. -/
theorem continuousAt_weylOfJet (hg : ContinuousAt g x) (hdet : (g x).det ≠ 0)
    (hdg : ContinuousAt dg x) (hddg : ContinuousAt ddg x) (i j k l : ι) :
    ContinuousAt (fun y ↦ weylOfJet (g y) (dg y) (ddg y) i j k l) x := by
  have hgm (a b : ι) : ContinuousAt (fun y ↦ g y a b) x :=
    (by fun_prop : Continuous fun M : Matrix ι ι ℝ ↦ M a b).continuousAt.comp hg
  have hR : ContinuousAt (fun y ↦ riemannLowerOfJet (g y) (dg y) (ddg y) i j k l) x :=
    tendsto_finsetSum _ fun m _ ↦
      (ContinuousAt.riemannOfJet hg hdet hdg hddg i j k m).mul (hgm m l)
  have hP (a b : ι) : ContinuousAt (fun y ↦ schoutenOfJet (g y) (dg y) (ddg y) a b) x :=
    continuousAt_const.mul ((continuousAt_ricciOfJet hg hdet hdg hddg a b).sub
      (((ContinuousAt.scalarCurvatureOfJet hg hdet hdg hddg).div_const _).mul (hgm a b)))
  exact hR.sub ((((hP i l).mul (hgm j k)).add ((hP j k).mul (hgm i l))).sub
    ((hP i k).mul (hgm j l)) |>.sub ((hP j l).mul (hgm i k)))

end JetContinuity

end CoordinateJets

end PseudoRiemannian

/-! ### 2. Indefinite Einstein Tensor on `ContMDiffNondegenerateMetric` -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

open PseudoRiemannian

section EinsteinTensor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))
  (cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  [ContMDiffCovariantDerivative cov ∞]

/- Core `PaperLib.PseudoRiemannian.einsteinTensor`, `_def`, `_apply`,
`_eq_zero_of_curvatureTensor_eq_zero`, and `metricTrace_einsteinTensor` are imported from
`PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles`. -/

/-- In dimension `2`, the metric trace of the Einstein tensor vanishes identically. -/
theorem metricTrace_einsteinTensor_of_finrank_eq_two (x : M)
    (hx : Module.finrank ℝ (TangentSpace I x) = 2) :
    (g x).toBilinForm.metricTrace (g.nondegenerate x)
        (PaperLib.PseudoRiemannian.einsteinTensor g cov x) = 0 := by
  rw [PaperLib.PseudoRiemannian.metricTrace_einsteinTensor g cov x, hx]
  norm_num

/-- Away from dimension `2`, the Einstein tensor vanishes at `x` iff the Ricci tensor vanishes at
`x`. -/
theorem einsteinTensor_eq_zero_iff_ricciTensor_eq_zero (x : M)
    (hx : Module.finrank ℝ (TangentSpace I x) ≠ 2) :
    PaperLib.PseudoRiemannian.einsteinTensor g cov x = 0 ↔ cov.ricciTensor x = 0 := by
  refine ⟨fun hG ↦ ?_, fun hR ↦ ?_⟩
  · have htr :
        (1 - (Module.finrank ℝ (TangentSpace I x) : ℝ) / 2) * g.scalarCurvature cov x = 0 := by
      rw [← PaperLib.PseudoRiemannian.metricTrace_einsteinTensor g cov x, hG,
        LinearMap.BilinForm.metricTrace_zero]
    have hcoeff : (1 : ℝ) - (Module.finrank ℝ (TangentSpace I x) : ℝ) / 2 ≠ 0 := by
      intro hc
      apply hx
      have hdim : (Module.finrank ℝ (TangentSpace I x) : ℝ) = 2 := by linarith
      exact_mod_cast hdim
    have hS : g.scalarCurvature cov x = 0 := (mul_eq_zero.mp htr).resolve_left hcoeff
    ext u v
    have hGu := congr($hG u v)
    simp only [PaperLib.PseudoRiemannian.einsteinTensor_apply, hS, zero_div, zero_mul, sub_zero,
      LinearMap.zero_apply] at hGu
    exact hGu
  · have hS : g.scalarCurvature cov x = 0 := by
      rw [g.scalarCurvature_def cov x, hR, LinearMap.BilinForm.metricTrace_zero]
    ext u v
    simp [PaperLib.PseudoRiemannian.einsteinTensor_apply, hR, hS]

/-- Away from dimension `2`, `Ric(x) = 0` follows from `G(x) = 0`. -/
theorem ricciTensor_eq_zero_of_einsteinTensor_eq_zero (x : M)
    (hx : Module.finrank ℝ (TangentSpace I x) ≠ 2)
    (hG : PaperLib.PseudoRiemannian.einsteinTensor g cov x = 0) :
    cov.ricciTensor x = 0 :=
  (g.einsteinTensor_eq_zero_iff_ricciTensor_eq_zero cov x hx).1 hG

section Symm

variable {g cov}

/- `PaperLib.PseudoRiemannian.IsMetricCompatible.einsteinTensor_comm` is imported from
`PaperLib.Geometry.PseudoRiemannian.LorentzianSpacetime.EinsteinBlackHoles`. -/

/-- For a torsion-free metric-compatible connection,
`PaperLib.PseudoRiemannian.einsteinTensor g cov x` is symmetric. -/
theorem IsMetricCompatible.einsteinTensor_isSymm (hcov : g.IsMetricCompatible cov)
    (ht : cov.torsion = 0) (x : M) :
    (PaperLib.PseudoRiemannian.einsteinTensor g cov x).IsSymm :=
  ⟨PaperLib.PseudoRiemannian.IsMetricCompatible.einsteinTensor_comm hcov ht x⟩

/-- Symmetry of the Einstein tensor for a Levi-Civita connection of `g`. -/
theorem IsLeviCivitaConnection.einsteinTensor_comm (hcov : g.IsLeviCivitaConnection cov)
    (x : M) (u v : TangentSpace I x) :
    PaperLib.PseudoRiemannian.einsteinTensor g cov x u v =
      PaperLib.PseudoRiemannian.einsteinTensor g cov x v u :=
  PaperLib.PseudoRiemannian.IsMetricCompatible.einsteinTensor_comm
    hcov.isMetricCompatible hcov.torsion x u v

/-- For a Levi-Civita connection of `g`, `PaperLib.PseudoRiemannian.einsteinTensor g cov x` is a
symmetric bilinear form. -/
theorem IsLeviCivitaConnection.einsteinTensor_isSymm (hcov : g.IsLeviCivitaConnection cov)
    (x : M) : (PaperLib.PseudoRiemannian.einsteinTensor g cov x).IsSymm :=
  ⟨hcov.einsteinTensor_comm x⟩

end Symm

end EinsteinTensor

/-! ### 3. Coordinate-Jet Bridges for Levi-Civita Curvature, Weyl, Einstein, and Lie Derivatives -/

section JetBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
  {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  [ContMDiffCovariantDerivative cov ∞]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E) {x₀ y : M}

private lemma dualBasis_eq_sum_inv_toMatrix₂_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} (hB : B.Nondegenerate) (hS : B.IsSymm)
    (b' : Module.Basis ι ℝ V) (j : ι) :
    B.dualBasis hB b' j = ∑ k, (LinearMap.toMatrix₂ b' b' B)⁻¹ j k • b' k := by
  have hsymM0 : (LinearMap.toMatrix₂ b' b' B).IsSymm := by
    ext p q
    simp [LinearMap.toMatrix₂_apply, hS.eq]
  have hsymM : ((LinearMap.toMatrix₂ b' b' B)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hsymM0.eq]
  conv_lhs => rw [← b'.sum_repr (B.dualBasis hB b' j)]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg (· • b' k) ?_
  rw [LinearMap.BilinForm.Nondegenerate.repr_eq_sum_inv_toMatrix₂_mul_apply hB b' _ k]
  calc ∑ l, (LinearMap.toMatrix₂ b' b' B)⁻¹ k l * B (b' l) (B.dualBasis hB b' j)
      = ∑ l, (LinearMap.toMatrix₂ b' b' B)⁻¹ k l * (if l = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun l _ ↦ congrArg _ ?_
          rw [LinearMap.BilinForm.apply_dualBasis_right hB hS b' l j]
    _ = (LinearMap.toMatrix₂ b' b' B)⁻¹ k j := by simp
    _ = (LinearMap.toMatrix₂ b' b' B)⁻¹ j k := by
          simpa only [Matrix.transpose_apply] using (congr_fun (congr_fun hsymM.eq k) j).symm

/-- **Ricci tensor in a chart**: for any Levi-Civita connection of a smooth nondegenerate metric
`g`, the frame components `Ric(∂_j, ∂_k)` equal `ricciOfJet` of the chart-metric jet. -/
theorem IsLeviCivitaConnection.ricciTensor_eq_ricciOfJet (h : g.IsLeviCivitaConnection cov)
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (j k : ι) :
    cov.ricciTensor y ((trivializationAt E (TangentSpace I) x₀).localFrame b j y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b k y) =
      ricciOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b c)) (extChartAt I x₀ y) (b m))
        j k := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hyb : y ∈ e.baseSet := by simpa [e] using hy
  have _ : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) :=
    h.contMDiffCovariantDerivative (by simp)
  have _ : ContMDiffCovariantDerivativeOn E 1 cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := 1) cov e.open_baseSet
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let B := e.basisAt b hyb
  have hB (a : ι) : B a = e.localFrame b a y := (e.localFrame_apply_of_mem_baseSet b hyb).symm
  have hf (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  rw [← hB j, ← hB k, cov.ricciTensor_eq_sum y B, ricciOfJet_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hB i, hB j, hB k,
    cov.curvatureTensor_apply_of_contMDiffOn y e.open_baseSet hyb (hf i) (hf j) (hf k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hyb]
  exact h.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint i j k i

/-- **Indefinite scalar curvature in a chart**: for any smooth nondegenerate metric `g` (of any
signature) and Levi-Civita connection `cov`, `g.scalarCurvature cov y` equals `scalarCurvatureOfJet`
of the chart-metric jet at `y`. -/
theorem IsLeviCivitaConnection.scalarCurvature_eq_scalarCurvatureOfJet
    (h : g.IsLeviCivitaConnection cov) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) :
    g.scalarCurvature cov y =
      TauCeti.Manifold.scalarCurvatureOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b c)) (extChartAt I x₀ y) (b m)) := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hyb : y ∈ e.baseSet := by simpa [e] using hy
  let B := e.basisAt b hyb
  have hB (a : ι) : B a = e.localFrame b a y := (e.localFrame_apply_of_mem_baseSet b hyb).symm
  let G := LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm
  have hG : G = LinearMap.toMatrix₂ B B (g y).toBilinForm := by
    ext i j
    simp only [G, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
      g.chartMetric_extChartAt_apply_basis b hy, hB, e]
  have hnd : (g y).toBilinForm.Nondegenerate := g.nondegenerate y
  rw [g.scalarCurvature_def cov y,
    LinearMap.BilinForm.metricTrace_eq_sum_dualBasis _ hnd _ B,
    scalarCurvatureOfJet_eq_sum_ricciOfJet]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dualBasis_eq_sum_inv_toMatrix₂_smul hnd (g.symm y) B j, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← hG, hB j, hB k]
  exact congrArg (G⁻¹ j k * ·) (h.ricciTensor_eq_ricciOfJet b hy hint k j) |>.trans (by
    have hsymR : cov.ricciTensor y (e.localFrame b k y) (e.localFrame b j y) =
        cov.ricciTensor y (e.localFrame b j y) (e.localFrame b k y) :=
      h.ricciTensor_comm y _ _
    rw [← h.ricciTensor_eq_ricciOfJet b hy hint k j, hsymR,
      h.ricciTensor_eq_ricciOfJet b hy hint j k])

/-- **Einstein tensor in a chart**: for any Levi-Civita connection of `g`, the frame components
`G(∂_j, ∂_k)` equal `einsteinOfJet` of the chart-metric jet. -/
theorem IsLeviCivitaConnection.einsteinTensor_eq_einsteinOfJet
    (h : g.IsLeviCivitaConnection cov) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (j k : ι) :
    PaperLib.PseudoRiemannian.einsteinTensor g cov y
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b k y) =
      einsteinOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b c)) (extChartAt I x₀ y) (b m))
        j k := by
  rw [PaperLib.PseudoRiemannian.einsteinTensor_apply,
    h.ricciTensor_eq_ricciOfJet b hy hint j k,
    h.scalarCurvature_eq_scalarCurvatureOfJet b hy hint]
  simp only [einsteinOfJet_def, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    g.chartMetric_extChartAt_apply_basis b hy]

/-- **Lowered Riemann tensor in a chart**: for any Levi-Civita connection of `g`, the frame
components `Rm(∂_i, ∂_j, ∂_k, ∂_l)` equal `riemannLowerOfJet` of the chart-metric jet. -/
theorem IsLeviCivitaConnection.riemannTensor_eq_riemannLowerOfJet
    (h : g.IsLeviCivitaConnection cov) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (i j k l : ι) :
    g.riemannTensor cov y
        ((trivializationAt E (TangentSpace I) x₀).localFrame b i y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b k y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b l y) =
      riemannLowerOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b c)) (extChartAt I x₀ y) (b m))
        i j k l := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hyb : y ∈ e.baseSet := by simpa [e] using hy
  have _ : ContMDiffCovariantDerivative cov ((1 : ℕ∞) : ℕ∞ω) :=
    h.contMDiffCovariantDerivative (by simp)
  have _ : ContMDiffCovariantDerivativeOn E 1 cov.toFun e.baseSet :=
    CovariantDerivative.contMDiffCovariantDerivativeOn_of_isOpen (n := 1) cov e.open_baseSet
  have _ : IsManifold I (1 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  have _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let B := e.basisAt b hyb
  have hB (a : ι) : B a = e.localFrame b a y := (e.localFrame_apply_of_mem_baseSet b hyb).symm
  have hf (a : ι) : CMDiff[e.baseSet] ∞ (T% (e.localFrame b a)) :=
    e.contMDiffOn_localFrame_baseSet ∞ b a
  rw [g.riemannTensor_apply cov y,
    ← B.sum_repr (cov.curvatureTensor y (e.localFrame b i y) (e.localFrame b j y)
      (e.localFrame b k y)),
    map_sum, FunLike.coe_sum, Finset.sum_apply, riemannLowerOfJet_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hB m,
    cov.curvatureTensor_apply_of_contMDiffOn y e.open_baseSet hyb (hf i) (hf j) (hf k),
    ← e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hyb,
    h.localFrameCoeff_curvatureOperator_eq_riemannOfJet b hy hint i j k m]
  simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    g.chartMetric_extChartAt_apply_basis b hy, e]

/-- **Schouten tensor in a chart**: for any Levi-Civita connection of `g`, the frame components
`P(∂_j, ∂_k)` equal `schoutenOfJet` of the chart-metric jet. -/
theorem IsLeviCivitaConnection.schoutenTensor_eq_schoutenOfJet
    (h : g.IsLeviCivitaConnection cov) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) (j k : ι) :
    g.schoutenTensor cov y ((trivializationAt E (TangentSpace I) x₀).localFrame b j y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b k y) =
      schoutenOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b c)) (extChartAt I x₀ y) (b m))
        j k := by
  have hcard : Module.finrank ℝ (TangentSpace I y) = Fintype.card ι := by
    rw [TauCeti.finrank_tangentSpace, Module.finrank_eq_card_basis b]
  rw [g.schoutenTensor_apply cov y, hcard, h.ricciTensor_eq_ricciOfJet b hy hint j k,
    h.scalarCurvature_eq_scalarCurvatureOfJet b hy hint]
  simp only [schoutenOfJet_def, LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    g.chartMetric_extChartAt_apply_basis b hy]

/-- **Lowered Weyl tensor in a chart**: for any Levi-Civita connection of `g`, the frame
components `W(∂_i, ∂_j, ∂_k, ∂_l)` equal `weylOfJet` of the chart-metric jet. -/
theorem IsLeviCivitaConnection.weylTensor_eq_weylOfJet (h : g.IsLeviCivitaConnection cov)
    (hy : y ∈ (extChartAt I x₀).source) (hint : extChartAt I x₀ y ∈ interior (range I))
    (i j k l : ι) :
    g.weylTensor cov y
        ((trivializationAt E (TangentSpace I) x₀).localFrame b i y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b k y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b l y) =
      weylOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ
          (fun z' ↦ g.chartMetric x₀ z' (b p) (b q)) z (b c)) (extChartAt I x₀ y) (b m))
        i j k l := by
  rw [g.weylTensor_apply cov y, LinearMap.BilinForm.kulkarniNomizu_apply,
    h.riemannTensor_eq_riemannLowerOfJet b hy hint i j k l,
    h.schoutenTensor_eq_schoutenOfJet b hy hint i l,
    h.schoutenTensor_eq_schoutenOfJet b hy hint j k,
    h.schoutenTensor_eq_schoutenOfJet b hy hint i k,
    h.schoutenTensor_eq_schoutenOfJet b hy hint j l]
  dsimp only [weylOfJet, kulkarniNomizuOfJet]
  simp only [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply,
    g.chartMetric_extChartAt_apply_basis b hy]

omit [Fintype ι] [DecidableEq ι] [T2Space M] in
private lemma mlieBracket_finset_sum_left [IsManifold I (minSmoothness ℝ 2) M]
    (s : Finset ι) (F : ι → Π z : M, TangentSpace I z) (W : Π z : M, TangentSpace I z)
    (y : M) (hF : ∀ r ∈ s, MDiffAt (T% (F r)) y) :
    MDiffAt (T% (∑ r ∈ s, F r)) y ∧
      mlieBracket I (∑ r ∈ s, F r) W y = ∑ r ∈ s, mlieBracket I (F r) W y := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨?_, by simp⟩
    exact (Bundle.mdifferentiableAt_zeroSection ℝ (TangentSpace I)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦
        TotalSpace.ext rfl (by simp only [Pi.zero_apply, Bundle.zeroSection_snd]; exact HEq.rfl))
  | @insert a S ha ih =>
    obtain ⟨hS, ihS⟩ := ih fun r hr ↦ hF r (Finset.mem_insert_of_mem hr)
    have haF := hF a (Finset.mem_insert_self a S)
    rw [Finset.sum_insert ha]
    exact ⟨mdifferentiableAt_add_section haF hS, by
      rw [mlieBracket_add_left haF hS, ihS, Finset.sum_insert ha]⟩

omit [T2Space M] [cov.ContMDiffCovariantDerivative ∞] in
/-- **Metric Lie derivative in a chart**: for any Levi-Civita connection of `g` and differentiable
vector field `V` whose frame coordinates in `e` near `y` are `Vc r`, `(𝓛_V g)_y(∂_i, ∂_j)` equals
`lieDerivOfJet` of the chart metric, its first derivatives, and the coordinate partials of `Vc`. -/
theorem IsLeviCivitaConnection.lieDerivMetric_localFrame_eq_lieDerivOfJet
    (h : g.IsLeviCivitaConnection cov) (hy : y ∈ (extChartAt I x₀).source)
    (hint : extChartAt I x₀ y ∈ interior (range I)) {V : Π z : M, TangentSpace I z}
    (hV : MDiffAt (T% V) y) {Vc : ι → M → ℝ}
    (hVc : ∀ r, MDiffAt (Vc r) y)
    (hVeq : ∀ᶠ z in 𝓝 y,
      V z = ∑ r, Vc r z • (trivializationAt E (TangentSpace I) x₀).localFrame b r z)
    (i j : ι) :
    g.lieDerivMetric cov V y ((trivializationAt E (TangentSpace I) x₀).localFrame b i y)
        ((trivializationAt E (TangentSpace I) x₀).localFrame b j y) =
      lieDerivOfJet
        (LinearMap.toMatrix₂ b b (g.chartMetric x₀ (extChartAt I x₀ y)).toBilinForm)
        (fun c p q ↦ fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b p) (b q)) (extChartAt I x₀ y) (b c))
        (fun r ↦ Vc r y)
        (fun k r ↦ mvfderiv I (Vc r) y ((trivializationAt E (TangentSpace I) x₀).localFrame b k y))
        i j := by
  let e := trivializationAt E (TangentSpace I) x₀
  have hyb : y ∈ e.baseSet := by simpa [e] using hy
  have hU : (extChartAt I x₀).source ∈ 𝓝 y := (isOpen_extChartAt_source x₀).mem_nhds hy
  have hF (a : ι) : MDiffAt (T% (e.localFrame b a)) y :=
    ((e.contMDiffOn_localFrame_baseSet ∞ b a).contMDiffAt
      (e.open_baseSet.mem_nhds hyb)).mdifferentiableAt (by simp)
  have _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  let F : ι → Π z : M, TangentSpace I z := fun r ↦ Vc r • e.localFrame b r
  have hVeq' : ∀ᶠ z in 𝓝 y, V z = (∑ r, F r) z :=
    hVeq.mono fun z hz ↦ by
      rw [hz, Finset.sum_apply]
      rfl
  have hbracket (a : ι) :
      mlieBracket I V (e.localFrame b a) y =
        -∑ r, mvfderiv I (Vc r) y (e.localFrame b a y) • e.localFrame b r y := by
    obtain ⟨U₀, hU₀_sub, hU₀_open, hyU₀⟩ := mem_nhds_iff.mp hVeq'
    have hcongr : mlieBracket I V (e.localFrame b a) y =
        mlieBracket I (∑ r, F r) (e.localFrame b a) y := by
      rw [← mlieBracketWithin_of_isOpen hU₀_open hyU₀,
        ← mlieBracketWithin_of_isOpen hU₀_open hyU₀]
      exact mlieBracketWithin_congr' (fun z hz ↦ hU₀_sub hz) (fun _ _ ↦ rfl) hyU₀
    have hsum_br := (mlieBracket_finset_sum_left Finset.univ F (e.localFrame b a) y
      (fun r _ ↦ (hVc r).smul_section (hF r))).2
    rw [hcongr, hsum_br, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mlieBracket_smul_left (hVc r) (hF r),
      mlieBracket_localFrame_trivializationAt b x₀ hy r a, smul_zero, add_zero, neg_smul]
  have hmetric : mvfderiv I (fun z ↦ g z (e.localFrame b i z) (e.localFrame b j z)) y (V y) =
      ∑ r, Vc r y *
        fderiv ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j)) (extChartAt I x₀ y) (b r) := by
    have heq : (fun z ↦ g z (e.localFrame b i z) (e.localFrame b j z)) =ᶠ[𝓝 y]
        fun z ↦ g.chartMetric x₀ (extChartAt I x₀ z) (b i) (b j) :=
      Filter.eventually_of_mem hU fun z hz ↦ (g.chartMetric_extChartAt_apply_basis b hz i j).symm
    have htarget : (extChartAt I x₀).target ∈ 𝓝 (extChartAt I x₀ y) := by
      rw [← nhdsWithin_eq_nhds.2 (mem_interior_iff_mem_nhds.1 hint)]
      exact extChartAt_target_mem_nhdsWithin' hy
    have hgdiff : DifferentiableAt ℝ (fun z ↦ g.chartMetric x₀ z (b i) (b j)) (extChartAt I x₀ y) :=
      ((((g.contDiffAt_chartMetric hy hint).clm_apply contDiffAt_const).clm_apply
        contDiffAt_const).differentiableAt (by simp))
    have hcomp_eq : ((fun z ↦ g.chartMetric x₀ (extChartAt I x₀ z) (b i) (b j)) ∘
        (extChartAt I x₀).symm) =ᶠ[𝓝 (extChartAt I x₀ y)]
        fun z ↦ g.chartMetric x₀ z (b i) (b j) :=
      Filter.eventually_of_mem htarget fun z hz ↦ by
        simp only [Function.comp_apply, (extChartAt I x₀).right_inv hz]
    have hmf := TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy
      (hgdiff.congr_of_eventuallyEq hcomp_eq)
    have hVsum :
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) y (V y) : E) = ∑ r, Vc r y • b r := by
      rw [hVeq.self_of_nhds, map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_smul, mfderiv_extChartAt_localFrame_trivializationAt b x₀ hy r]
      rfl
    rw [heq.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, hmf,
      NormedSpace.fromTangentSpace_apply]
    refine ((ContinuousLinearMap.comp_apply _ _ _).trans
      (congrArg (fderiv ℝ _ (extChartAt I x₀ y)) hVsum)).trans ?_
    rw [hcomp_eq.fderiv_eq, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  rw [h.lieDerivMetric_eq_mvfderiv hV (hF i) (hF j), hmetric, hbracket i, hbracket j]
  simp only [map_neg, map_sum, map_smul, neg_apply, sum_apply, smul_apply, smul_eq_mul,
    sub_neg_eq_add, lieDerivOfJet_def, LinearMap.toMatrix₂_apply,
    ContinuousLinearMap.toBilinForm_apply, g.chartMetric_extChartAt_apply_basis b hy, e]
  simp only [Finset.sum_add_distrib, g.apply_comm y]
  simp_rw [mul_comm (mvfderiv I (Vc _) y _)]
  rw [add_assoc]

end JetBridges

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 4. Smooth Nondegenerate Metrics on Open Subsets of Normed Spaces -/

namespace TopologicalSpace.Opens

open TauCeti.Manifold

section OpensMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private def tangentBilinOfModel (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ :=
  let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm
  e.arrowCongr (e.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (G y)

omit [FiniteDimensional ℝ E] in
private lemma tangentBilinOfModel_apply (G : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E)
    (v w : TangentSpace 𝓘(ℝ, E) y) :
    tangentBilinOfModel G y v w =
      G y (NormedSpace.fromTangentSpace (𝕜 := ℝ) y v)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) y w) := by
  simp [tangentBilinOfModel]

omit [FiniteDimensional ℝ E] in
private lemma contMDiffAt_tangentBilinOfModel (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (x : U) :
    ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun y : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) y (tangentBilinOfModel G y))
      (x : E) := by
  have hGAt : ContDiffAt ℝ ∞ G (x : E) := hG.contDiffAt (U.isOpen.mem_nhds x.property)
  rw [contMDiffAt_section_iff]
  refine hGAt.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
  have hyb : y ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (x : E)).baseSet := by simp
  ext v w
  dsimp only
  rw [hom_trivializationAt_apply]
  dsimp only
  rw [← tangentBilinFormInCoordinates_def (I := 𝓘(ℝ, E)) (x : E) y (tangentBilinOfModel G y),
    tangentBilinFormInCoordinates_apply (x : E) hyb (tangentBilinOfModel G y) v w,
    ← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (x : E)).symmL_apply (R := ℝ) hyb v,
    ← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (x : E)).symmL_apply (R := ℝ) hyb w,
    TangentBundle.symmL_model_space, tangentBilinOfModel_apply]
  rfl

/-- Construct a smooth symmetric nondegenerate metric on an open subset `U : Opens E` from a
bilinear-form field `G : E → E →L[ℝ] E →L[ℝ] ℝ` that is `C^∞`, symmetric, and nondegenerate on
`U`. -/
def contMDiffNondegenerateMetricOfBilin (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, E)) (M := U) where
  toContMDiffSection :=
    ⟨restrictOpenTangentSpaceBilinear (tangentBilinOfModel G) U, fun x ↦
      contMDiffAt_restrictOpenTangentSpaceBilinear (contMDiffAt_tangentBilinOfModel U G hG x)⟩
  symm x := by
    have key : (restrictOpenTangentSpaceBilinear (tangentBilinOfModel G) U x).toBilinForm.IsSymm :=
      ⟨fun v w ↦ by
        rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
          restrictOpenTangentSpaceBilinear_apply, restrictOpenTangentSpaceBilinear_apply,
          tangentBilinOfModel_apply, tangentBilinOfModel_apply]
        exact (hsym x.val x.property).eq _ _⟩
    exact key
  nondegenerate x := by
    have key :
        (restrictOpenTangentSpaceBilinear (tangentBilinOfModel G) U x).toBilinForm.Nondegenerate :=
      by
      let eT : TangentSpace 𝓘(ℝ, E) x ≃L[ℝ] E :=
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x).trans
          (NormedSpace.fromTangentSpace (𝕜 := ℝ) x.val)
      have heq : (restrictOpenTangentSpaceBilinear (tangentBilinOfModel G) U x).toBilinForm =
          (G x.val).toBilinForm.congr eT.symm.toLinearEquiv := by
        ext v w
        rw [ContinuousLinearMap.toBilinForm_apply, LinearMap.BilinForm.congr_apply,
          restrictOpenTangentSpaceBilinear_apply, tangentBilinOfModel_apply]
        rfl
      rw [heq]
      exact (hnd x.val x.property).congr _
    exact key

omit [FiniteDimensional ℝ E] in
/-- Pointwise evaluation of `contMDiffNondegenerateMetricOfBilin`. -/
@[simp, grind =]
theorem contMDiffNondegenerateMetricOfBilin_apply (U : Opens E) (G : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContDiffOn ℝ ∞ G U) (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x : U)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    contMDiffNondegenerateMetricOfBilin U G hG hsym hnd x v w =
      G (x : E)
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x v))
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : E)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) x w)) := by
  change restrictOpenTangentSpaceBilinear (tangentBilinOfModel G) U x v w = _
  rw [restrictOpenTangentSpaceBilinear_apply, tangentBilinOfModel_apply]

omit [FiniteDimensional ℝ E] in
private lemma tangentSpaceOpenEquiv_trivializationAt_symm (U : Opens E) (x₀ : U) {z : E}
    (hz : z ∈ (U : Set E)) (u : E) :
    NormedSpace.fromTangentSpace (𝕜 := ℝ) ((extChartAt 𝓘(ℝ, E) x₀).symm z : E)
        (tangentSpaceOpenEquiv (I := 𝓘(ℝ, E)) ((extChartAt 𝓘(ℝ, E) x₀).symm z)
          ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm
            ((extChartAt 𝓘(ℝ, E) x₀).symm z) u)) = u := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by rwa [U.extChartAt_opens_target x₀]
  set y : U := (extChartAt 𝓘(ℝ, E) x₀).symm z
  have hy : y ∈ (chartAt E x₀).source := by
    simpa only [extChartAt_source] using (extChartAt 𝓘(ℝ, E) x₀).map_target hz'
  rw [NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply]
  change ((trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symm y u : E) = u
  rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).symmL_apply (R := ℝ)
    (by simpa [TangentBundle.trivializationAt_baseSet] using hy) u,
    TangentBundle.symmL_trivializationAt_eq_core hy, tangentBundleCore_coordChange_achart]
  have heq : (extChartAt 𝓘(ℝ, E) y ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) =ᶠ[𝓝 z] id := by
    filter_upwards [U.isOpen.mem_nhds hz] with w hw
    have hw' : w ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by rwa [U.extChartAt_opens_target x₀]
    have hsym : ((extChartAt 𝓘(ℝ, E) x₀).symm w : E) = w := by
      simpa [extChartAt_model_space_eq_id] using U.coe_extChartAt_symm_apply x₀ hw'
    simp only [Function.comp_apply, id_eq]
    calc
      extChartAt 𝓘(ℝ, E) y ((extChartAt 𝓘(ℝ, E) x₀).symm w)
          = ((extChartAt 𝓘(ℝ, E) x₀).symm w : E) := by
              simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]
      _ = w := hsym
  have hyz : extChartAt 𝓘(ℝ, E) x₀ y = z := (extChartAt 𝓘(ℝ, E) x₀).right_inv hz'
  rw [hyz, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ, heq.fderiv_eq]
  exact congrArg (fun L : E →L[ℝ] E ↦ L u) fderiv_fun_id

omit [FiniteDimensional ℝ E] in
/-- At every point `z ∈ U`, the chart metric of `contMDiffNondegenerateMetricOfBilin` at any
basepoint `x₀ : U` is `G z`. -/
theorem chartMetric_contMDiffNondegenerateMetricOfBilin (U : Opens E)
    (G : E → E →L[ℝ] E →L[ℝ] ℝ) (hG : ContDiffOn ℝ ∞ G U)
    (hsym : ∀ x ∈ U, (G x).toBilinForm.IsSymm)
    (hnd : ∀ x ∈ U, (G x).toBilinForm.Nondegenerate) (x₀ : U) {z : E} (hz : z ∈ (U : Set E)) :
    (contMDiffNondegenerateMetricOfBilin U G hG hsym hnd).chartMetric x₀ z = G z := by
  have hz' : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by rwa [U.extChartAt_opens_target x₀]
  have hzE : ((extChartAt 𝓘(ℝ, E) x₀).symm z : E) = z := by
    simpa [extChartAt_model_space_eq_id] using U.coe_extChartAt_symm_apply x₀ hz'
  ext u v
  rw [(contMDiffNondegenerateMetricOfBilin U G hG hsym hnd).chartMetric_apply hz',
    contMDiffNondegenerateMetricOfBilin_apply]
  simp only [tangentSpaceOpenEquiv_trivializationAt_symm U x₀ hz, hzE]

section MatrixMetric

variable {n : ℕ}

private def matrixToCLMBilin (M : Matrix (Fin n) (Fin n) ℝ) :
    (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, M i j •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).smulRight
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j))

private lemma matrixToCLMBilin_apply (M : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ) :
    matrixToCLMBilin M u v = ∑ i, ∑ j, M i j * u i * v j := by
  simp only [matrixToCLMBilin, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma contDiffOn_matrixToCLMBilin (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U) :
    ContDiffOn ℝ ∞ (fun x ↦ matrixToCLMBilin (M x)) U :=
  ContDiffOn.sum fun i _ ↦ ContDiffOn.sum fun j _ ↦ (hM i j).smul contDiffOn_const

/-- Construct a smooth symmetric nondegenerate metric on an open coordinate domain
`U : Opens (Fin n → ℝ)` from a smooth matrix field `M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ`
that is symmetric and invertible (`det ≠ 0`) everywhere on `U`. -/
def contMDiffNondegenerateMetricOfMatrix (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin n → ℝ)) (M := U) :=
  contMDiffNondegenerateMetricOfBilin U (fun x ↦ matrixToCLMBilin (M x))
    (contDiffOn_matrixToCLMBilin U M hM)
    (fun x hx ↦ ⟨fun u v ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, matrixToCLMBilin_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hsym x hx).apply i j]
      ring⟩)
    (fun x hx ↦ by
      rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (Pi.basisFun ℝ (Fin n))]
      have hmat : LinearMap.BilinForm.toMatrix (Pi.basisFun ℝ (Fin n))
          (matrixToCLMBilin (M x)).toBilinForm = M x := by
        ext i j
        simp [LinearMap.BilinForm.toMatrix_apply, ContinuousLinearMap.toBilinForm_apply,
          matrixToCLMBilin_apply, Pi.basisFun_apply, Pi.single_apply]
      rw [hmat]
      exact hdet x hx)

/-- Pointwise evaluation of `contMDiffNondegenerateMetricOfMatrix`. -/
@[simp, grind =]
theorem contMDiffNondegenerateMetricOfMatrix_apply (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x : U)
    (v w : TangentSpace 𝓘(ℝ, Fin n → ℝ) x) :
    contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x v w =
      ∑ i, ∑ j, M (x : Fin n → ℝ) i j *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x v) i *
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x w) j := by
  rw [contMDiffNondegenerateMetricOfMatrix, contMDiffNondegenerateMetricOfBilin_apply,
    matrixToCLMBilin_apply]

/-- Coordinate-frame evaluation of `contMDiffNondegenerateMetricOfMatrix` on standard basis
vectors. -/
theorem contMDiffNondegenerateMetricOfMatrix_localFrame (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x : U) (i j : Fin n) :
    contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) i x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x) =
      M (x : Fin n → ℝ) i j := by
  have hfr (k : Fin n) :
      NormedSpace.fromTangentSpace (𝕜 := ℝ) (x : Fin n → ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x
            ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
              (Pi.basisFun ℝ (Fin n)) k x)) =
        Pi.basisFun ℝ (Fin n) k := by
    rw [NormedSpace.fromTangentSpace_apply, tangentSpaceOpenEquiv_apply,
      localFrame_trivializationAt_self]
  rw [contMDiffNondegenerateMetricOfMatrix_apply, hfr i, hfr j]
  simp [Pi.basisFun_apply, Pi.single_apply]

/-- At every point `z ∈ U`, the chart metric of `contMDiffNondegenerateMetricOfMatrix` in the
standard basis `Pi.basisFun ℝ (Fin n)` has Gram matrix `M z`. -/
theorem toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ : U) {z : Fin n → ℝ}
    (hz : z ∈ (U : Set (Fin n → ℝ))) :
    LinearMap.toMatrix₂ (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
        ((contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).chartMetric x₀ z).toBilinForm =
      M z := by
  ext i j
  rw [contMDiffNondegenerateMetricOfMatrix,
    chartMetric_contMDiffNondegenerateMetricOfBilin U _ _ _ _ x₀ hz]
  simp [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, matrixToCLMBilin_apply,
    Pi.basisFun_apply, Pi.single_apply]

private lemma chartMetric_contMDiffNondegenerateMetricOfMatrix_basis_eventuallyEq
    (U : Opens (Fin n → ℝ)) (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ x : U) (p q : Fin n) :
    (fun z ↦ (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).chartMetric x₀ z
        (Pi.basisFun ℝ (Fin n) p) (Pi.basisFun ℝ (Fin n) q)) =ᶠ[𝓝 (x : Fin n → ℝ)]
      fun z ↦ M z p q := by
  filter_upwards [U.isOpen.mem_nhds x.property] with z hz
  rw [contMDiffNondegenerateMetricOfMatrix,
    chartMetric_contMDiffNondegenerateMetricOfBilin U _ _ _ _ x₀ hz,
    matrixToCLMBilin_apply]
  simp [Pi.basisFun_apply, Pi.single_apply]

omit [FiniteDimensional ℝ E] in
private lemma extChartAt_opens_mem_source (U : Opens E) (x₀ x : U) :
    x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by
  simp [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

omit [FiniteDimensional ℝ E] in
private lemma extChartAt_opens_mem_interior (U : Opens E) (x₀ x : U) :
    extChartAt 𝓘(ℝ, E) x₀ x ∈ interior (Set.range 𝓘(ℝ, E)) := by
  simp

private lemma fderiv_chartMetric_matrix (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ x : U) :
    (fun c p q ↦ fderiv ℝ (fun z ↦
        (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).chartMetric x₀ z
          (Pi.basisFun ℝ (Fin n) p) (Pi.basisFun ℝ (Fin n) q))
        (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x) (Pi.basisFun ℝ (Fin n) c)) =
      (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1)) := by
  funext c p q
  rw [extChartAt_opens_apply,
    (chartMetric_contMDiffNondegenerateMetricOfMatrix_basis_eventuallyEq U M hM hsym hdet x₀ x p
      q).fderiv_eq, Pi.basisFun_apply]

private lemma fderiv2_chartMetric_matrix (U : Opens (Fin n → ℝ))
    (M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U)
    (hsym : ∀ x ∈ U, (M x).IsSymm) (hdet : ∀ x ∈ U, (M x).det ≠ 0) (x₀ x : U) :
    (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦
        (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).chartMetric x₀ z'
          (Pi.basisFun ℝ (Fin n) p) (Pi.basisFun ℝ (Fin n) q))
        z (Pi.basisFun ℝ (Fin n) c)) (extChartAt 𝓘(ℝ, Fin n → ℝ) x₀ x) (Pi.basisFun ℝ (Fin n) m)) =
      (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
        (x : Fin n → ℝ) (Pi.single m 1)) := by
  funext m c p q
  rw [extChartAt_opens_apply]
  have hinner : (fun z ↦ fderiv ℝ (fun z' ↦
      (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).chartMetric x₀ z'
        (Pi.basisFun ℝ (Fin n) p) (Pi.basisFun ℝ (Fin n) q))
      z (Pi.basisFun ℝ (Fin n) c)) =ᶠ[𝓝 (x : Fin n → ℝ)]
      fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1) := by
    filter_upwards [U.isOpen.mem_nhds x.property] with z hz
    rw [(chartMetric_contMDiffNondegenerateMetricOfMatrix_basis_eventuallyEq U M hM hsym hdet x₀
      ⟨z, hz⟩ p q).fderiv_eq, Pi.basisFun_apply]
  rw [hinner.fderiv_eq, Pi.basisFun_apply]

section MatrixBridges

variable {U : Opens (Fin n → ℝ)} {M : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
  {hM : ∀ i j, ContDiffOn ℝ ∞ (fun x ↦ M x i j) U}
  {hsym : ∀ x ∈ U, (M x).IsSymm} {hdet : ∀ x ∈ U, (M x).det ≠ 0}
  {cov : CovariantDerivative 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)
    (fun x : U ↦ TangentSpace 𝓘(ℝ, Fin n → ℝ) x)}
  [ContMDiffCovariantDerivative cov ∞]

/-- Ricci tensor of `contMDiffNondegenerateMetricOfMatrix` in the standard coordinate frame. -/
theorem ricciTensor_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (j k : Fin n) :
    cov.ricciTensor x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) k x) =
      PseudoRiemannian.ricciOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          (x : Fin n → ℝ) (Pi.single m 1))
        j k := by
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.ricciTensor_eq_ricciOfJet (Pi.basisFun ℝ (Fin n)) hy hint j k,
    fderiv_chartMetric_matrix, fderiv2_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]

/-- Scalar curvature of `contMDiffNondegenerateMetricOfMatrix` at `x : U`. -/
theorem scalarCurvature_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).scalarCurvature cov x =
      scalarCurvatureOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          (x : Fin n → ℝ) (Pi.single m 1)) := by
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.scalarCurvature_eq_scalarCurvatureOfJet (Pi.basisFun ℝ (Fin n)) hy hint,
    fderiv_chartMetric_matrix, fderiv2_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]

/-- Einstein tensor of `contMDiffNondegenerateMetricOfMatrix` in the standard coordinate frame. -/
theorem einsteinTensor_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (j k : Fin n) :
    PaperLib.PseudoRiemannian.einsteinTensor
        (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet) cov x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) k x) =
      PseudoRiemannian.einsteinOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          (x : Fin n → ℝ) (Pi.single m 1))
        j k := by
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.einsteinTensor_eq_einsteinOfJet (Pi.basisFun ℝ (Fin n)) hy hint j k,
    fderiv_chartMetric_matrix, fderiv2_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]

/-- Lowered Riemann tensor of `contMDiffNondegenerateMetricOfMatrix` in the standard coordinate
frame. -/
theorem riemannTensor_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (i j k l : Fin n) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).riemannTensor cov x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) i x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) k x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) l x) =
      PseudoRiemannian.riemannLowerOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          (x : Fin n → ℝ) (Pi.single m 1))
        i j k l := by
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.riemannTensor_eq_riemannLowerOfJet (Pi.basisFun ℝ (Fin n)) hy hint i j k l,
    fderiv_chartMetric_matrix, fderiv2_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]

/-- Schouten tensor of `contMDiffNondegenerateMetricOfMatrix` in the standard coordinate frame. -/
theorem schoutenTensor_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (j k : Fin n) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).schoutenTensor cov x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) k x) =
      PseudoRiemannian.schoutenOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          (x : Fin n → ℝ) (Pi.single m 1))
        j k := by
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.schoutenTensor_eq_schoutenOfJet (Pi.basisFun ℝ (Fin n)) hy hint j k,
    fderiv_chartMetric_matrix, fderiv2_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]

/-- Lowered `(0, 4)` Weyl tensor of `contMDiffNondegenerateMetricOfMatrix` in the standard
coordinate frame. -/
theorem weylTensor_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    (x : U) (i j k l : Fin n) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).weylTensor cov x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) i x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) k x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) l x) =
      PseudoRiemannian.weylOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun m c p q ↦ fderiv ℝ (fun z ↦ fderiv ℝ (fun z' ↦ M z' p q) z (Pi.single c 1))
          (x : Fin n → ℝ) (Pi.single m 1))
        i j k l := by
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.weylTensor_eq_weylOfJet (Pi.basisFun ℝ (Fin n)) hy hint i j k l,
    fderiv_chartMetric_matrix, fderiv2_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]

/-- A vector field on `U : Opens (Fin n → ℝ)` induced by coordinate component functions
`Vc : Fin n → (Fin n → ℝ) → ℝ`. -/
@[expose] def coordVectorField (U : Opens (Fin n → ℝ)) (Vc : Fin n → (Fin n → ℝ) → ℝ) (x : U) :
    TangentSpace 𝓘(ℝ, Fin n → ℝ) x :=
  (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x).symm
    ((NormedSpace.fromTangentSpace (x : Fin n → ℝ)).symm (fun i ↦ Vc i (x : Fin n → ℝ)))

omit [ContMDiffCovariantDerivative cov ∞] in
/-- Metric Lie derivative of `contMDiffNondegenerateMetricOfMatrix` along a differentiable
coordinate vector field `coordVectorField U Vc`. -/
theorem lieDerivMetric_contMDiffNondegenerateMetricOfMatrix
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    {Vc : Fin n → (Fin n → ℝ) → ℝ} (hVc : ∀ r, DifferentiableOn ℝ (Vc r) U) (x : U)
    (i j : Fin n) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).lieDerivMetric cov
        (coordVectorField U Vc) x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) i x)
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame
          (Pi.basisFun ℝ (Fin n)) j x) =
      PseudoRiemannian.lieDerivOfJet (M (x : Fin n → ℝ))
        (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) (x : Fin n → ℝ) (Pi.single c 1))
        (fun r ↦ Vc r (x : Fin n → ℝ))
        (fun k r ↦ fderiv ℝ (Vc r) (x : Fin n → ℝ) (Pi.single k 1))
        i j := by
  let b := Pi.basisFun ℝ (Fin n)
  have hVc_m (r : Fin n) :
      MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ) (fun z : U ↦ Vc r (z : Fin n → ℝ)) x :=
    ((hVc r).differentiableAt (U.isOpen.mem_nhds x.property)).mdifferentiableAt.comp x
      ((contMDiff_subtypeVal (I := 𝓘(ℝ, Fin n → ℝ)) (U := U) (n := ∞)).mdifferentiableAt
        (by simp))
  have hVeq : ∀ z : U, coordVectorField U Vc z =
      ∑ r, Vc r (z : Fin n → ℝ) •
        (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b r z := by
    intro z
    have hzb : z ∈ (trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).baseSet := by
      simpa using extChartAt_opens_mem_source U x z
    apply (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) z).injective
    apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : Fin n → ℝ)).injective
    simp only [coordVectorField, ContinuousLinearEquiv.apply_symm_apply, map_sum, map_smul]
    have hfr (a : Fin n) :
        NormedSpace.fromTangentSpace (𝕜 := ℝ) (z : Fin n → ℝ)
          (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) z
            ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b a z)) =
          b a := by
      have hsymm := tangentSpaceOpenEquiv_trivializationAt_symm U x z.property (b a)
      have hz_inv : (extChartAt 𝓘(ℝ, Fin n → ℝ) x).symm (z : Fin n → ℝ) = z := by
        have hleft := (extChartAt 𝓘(ℝ, Fin n → ℝ) x).left_inv (extChartAt_opens_mem_source U x z)
        rwa [extChartAt_opens_apply U x z] at hleft
      rw [← TauCeti.Manifold.symmL_basis_eq_localFrame b a,
        Bundle.Trivialization.symmL_apply _ hzb]
      rw [hz_inv] at hsymm
      exact hsymm
    simp_rw [hfr]
    ext r
    simp [b, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  have hV_m : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent
      (T% (coordVectorField U Vc)) x := by
    let e := trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x
    have hF (r : Fin n) : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent
        (T% ((fun z : U ↦ Vc r (z : Fin n → ℝ)) • e.localFrame b r)) x :=
      (hVc_m r).smul_section
        (((e.contMDiffOn_localFrame_baseSet ∞ b r).contMDiffAt
          (e.open_baseSet.mem_nhds
            (FiberBundle.mem_baseSet_trivializationAt _ _ x))).mdifferentiableAt (by simp))
    have hsum : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ).tangent
        (T% (fun z : U ↦ ∑ r, ((fun w : U ↦ Vc r (w : Fin n → ℝ)) • e.localFrame b r) z)) x :=
      MDifferentiableAt.sum_section fun r _ ↦ hF r
    exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦
      TotalSpace.ext rfl (by simp only [hVeq z]; rfl))
  have hy := extChartAt_opens_mem_source U x x
  have hint := extChartAt_opens_mem_interior U x x
  rw [hcov.lieDerivMetric_localFrame_eq_lieDerivOfJet b hy hint hV_m hVc_m
    (Filter.Eventually.of_forall hVeq) i j,
    fderiv_chartMetric_matrix, extChartAt_opens_apply U x x,
    toMatrix_chartMetric_contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet x x.property]
  have hdv (k r : Fin n) :
      mvfderiv 𝓘(ℝ, Fin n → ℝ) (fun z : U ↦ Vc r (z : Fin n → ℝ)) x
          ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b k x) =
        fderiv ℝ (Vc r) (x : Fin n → ℝ) (Pi.single k 1) := by
    have hVcd : DifferentiableAt ℝ (Vc r) (x : Fin n → ℝ) :=
      (hVc r).differentiableAt (U.isOpen.mem_nhds x.property)
    have harg : (tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin n → ℝ)) x
        ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x).localFrame b k x) :
          Fin n → ℝ) = Pi.single k 1 := by
      rw [tangentSpaceOpenEquiv_apply, localFrame_trivializationAt_self, Pi.basisFun_apply]
    exact ((mvfderiv_comp_apply x hVcd.mdifferentiableAt
        ((contMDiff_subtypeVal (I := 𝓘(ℝ, Fin n → ℝ)) (U := U) (n := ∞)).mdifferentiableAt
          (by simp)) _).trans
      (by
        rw [TauCeti.mvfderiv_eq_fderiv_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]
      )).trans (congrArg (fderiv ℝ (Vc r) (x : Fin n → ℝ)) harg)
  simp_rw [hdv]

omit [ContMDiffCovariantDerivative cov ∞] in
/-- **Coordinate-jet Killing criterion** on `U : Opens (Fin n → ℝ)`: a differentiable vector field
`coordVectorField U Vc` is a Killing field of `(contMDiffNondegenerateMetricOfMatrix U M ..., cov)`
iff `lieDerivOfJet` vanishes everywhere on `U`. -/
theorem isKillingField_contMDiffNondegenerateMetricOfMatrix_iff
    (hcov : (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsLeviCivitaConnection cov)
    {Vc : Fin n → (Fin n → ℝ) → ℝ} (hVc : ∀ r, DifferentiableOn ℝ (Vc r) U) :
    (contMDiffNondegenerateMetricOfMatrix U M hM hsym hdet).IsKillingField cov
        (coordVectorField U Vc) ↔
      ∀ x ∈ U, ∀ i j : Fin n,
        PseudoRiemannian.lieDerivOfJet (M x)
          (fun c p q ↦ fderiv ℝ (fun z ↦ M z p q) x (Pi.single c 1))
          (fun r ↦ Vc r x) (fun k r ↦ fderiv ℝ (Vc r) x (Pi.single k 1)) i j = 0 := by
  rw [ContMDiffNondegenerateMetric.isKillingField_iff]
  constructor
  · intro hK x hx i j
    let y : U := ⟨x, hx⟩
    have h0 := LinearMap.congr_fun (LinearMap.congr_fun (hK y)
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) y).localFrame
        (Pi.basisFun ℝ (Fin n)) i y))
      ((trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) y).localFrame
        (Pi.basisFun ℝ (Fin n)) j y)
    simp only [LinearMap.zero_apply] at h0
    rw [lieDerivMetric_contMDiffNondegenerateMetricOfMatrix hcov hVc y i j] at h0
    exact h0
  · intro hjet x
    let e := trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x
    have hxb : x ∈ e.baseSet :=
      FiberBundle.mem_baseSet_trivializationAt (Fin n → ℝ) (TangentSpace 𝓘(ℝ, Fin n → ℝ)) x
    let B := e.basisAt (Pi.basisFun ℝ (Fin n)) hxb
    ext u v
    simp only [LinearMap.zero_apply]
    rw [← B.sum_repr u, ← B.sum_repr v]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ ↦ mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    have hi : B i = e.localFrame (Pi.basisFun ℝ (Fin n)) i x :=
      (e.localFrame_apply_of_mem_baseSet (Pi.basisFun ℝ (Fin n)) hxb).symm
    have hj : B j = e.localFrame (Pi.basisFun ℝ (Fin n)) j x :=
      (e.localFrame_apply_of_mem_baseSet (Pi.basisFun ℝ (Fin n)) hxb).symm
    rw [hi, hj, lieDerivMetric_contMDiffNondegenerateMetricOfMatrix hcov hVc x j i,
      hjet x.val x.property j i, mul_zero]

end MatrixBridges

end MatrixMetric

end OpensMetric

end TopologicalSpace.Opens



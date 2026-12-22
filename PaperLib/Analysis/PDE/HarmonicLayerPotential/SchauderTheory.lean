module

public import PaperLib.Analysis.PDE.HarmonicLayerPotential.Defs
public import PaperLib.Analysis.PDE.HarmonicLayerPotential.NonSingularOps
public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

import PaperLib.Analysis.Holder.C1HolderPullback
import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
import PaperLib.Analysis.PDE.SchauderLayerFoundation.AdjointInvertibility
import PaperLib.Analysis.PDE.SchauderLayerFoundation.CkHolderGreen
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DirichletPerturbations
import PaperLib.Analysis.PDE.SchauderLayerFoundation.DoubleLayerSchauder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.ExteriorGreenIdentity
import PaperLib.Analysis.PDE.SchauderLayerFoundation.GreenRepresentation
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerIsomorphism
import PaperLib.Analysis.PDE.SchauderLayerFoundation.SingleLayerSchauder
import PaperLib.Analysis.PDE.SchauderLayerFoundation.WeaklySingularOps
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Schauder Regularity, Jump Relations, Green Identities, and Fredholm Alternative

This module establishes the Schauder mapping, compactness, jump relations, Green representation
and energy identities, and Fredholm alternative for harmonic layer potentials on bounded `C^{1,α}`
domains `Ω ⊆ ℝⁿ` (`n ≥ 3`, `0 < α < 1`), proved strictly under standard Lean axioms via
`PaperLib.Analysis.PDE.SchauderLayerFoundation`, together with explicit ball and disconnected
domain witnesses.

## Main declarations

* Schauder & jump theorems: `HolderPotential.singleLayerPotential_interior_schauder`,
  `HolderPotential.singleLayerPotential_exteriorShell_schauder`,
  `HolderPotential.adjointDoubleLayerOp_bounded`,
  `HolderPotential.singleLayerPotential_normalDeriv_interior_jump`,
  `HolderPotential.singleLayerPotential_normalDeriv_shell_jump`,
  `HolderPotential.singleLayerBoundaryOp_isomorphism`,
  `HolderPotential.doubleLayerBoundaryOp_compact`,
  `HolderPotential.doubleLayerPotential_interior_schauder`,
  `HolderPotential.doubleLayerPotential_exteriorShell_schauder`,
  `HolderPotential.green_representation_ckHolder`,
  `HolderPotential.greenFirstIdentity_interior`,
  `HolderPotential.greenFirstIdentity_exterior_shell`,
  `HolderPotential.adjointDoubleLayer_perturb_isBijective`.
* Layer operators: `HolderPotential.singleLayerPlusCLM`,
  `HolderPotential.singleLayerMinusShellCLM`, `HolderPotential.singleLayerBoundaryCLE`,
  `HolderPotential.adjointDoubleLayerCLM`, `HolderPotential.doubleLayerBoundaryCLM`,
  `HolderPotential.doubleLayerPlusCLM`, `HolderPotential.doubleLayerMinusShellCLM`,
  `HolderPotential.adjointDoubleLayer_perturb_cle`.
* Green identities: `HolderPotential.greenRepresentation_interior`,
  `HolderPotential.greenRepresentation_frontier`, `HolderPotential.greenRepresentation_exterior`,
  `HolderPotential.doubleLayerPlusCLM_const_one`, `HolderPotential.greenFirstIdentity_interior`,
  `HolderPotential.integral_normalDeriv_laplaceFundamentalSolution_eq_one`,
  `HolderPotential.integral_normalDeriv_eq_zero_of_harmonic`,
  `HolderPotential.greenFirstIdentity_exterior_shell`.
* Fredholm & Dirichlet: `HolderPotential.isFredholm_halfId_add_doubleLayerBoundaryCLM`,
  `HolderPotential.isFredholm_negHalfId_add_doubleLayerBoundaryCLM`,
  `HolderPotential.doubleLayerHalfAdd_ker_eq_bot_of_isPreconnected`,
  `HolderPotential.doubleLayerHalfAddCLE`, `HolderPotential.dirichletCLE`,
  `HolderPotential.doubleLayerHalfAdd_ker_perforated`,
  `HolderPotential.doubleLayerHalfSub_ker_eq_const_of_isPreconnected`.
* Witnesses: `HolderPotential.integral_normalDeriv_laplaceFundamentalSolution_ball_eq_one`,
  `HolderPotential.exists_zeroNormalDeriv_nonconstant_on_disconnected_domains`.

## Source correspondence

* C. Miranda, *Sulle proprietà di regolarità di certe trasformazioni integrali*, Atti Accad.
  Naz. Lincei Mem. Cl. Sci. Fis. Mat. Nat. Sez. Ia (8) 7 (1965), 303–336.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* M. Dalla Riva, M. Lanza de Cristoforis, and P. Musolino, *Singularly Perturbed Boundary Value
  Problems: A Functional Analytic Approach*, Springer, Cham, 2021, Chapters 4–6.
* M. Dalla Riva and G. Mishuris, *Existence results for a nonlinear transmission problem*,
  J. Math. Anal. Appl. 430 (2015), no. 2, 718–741, Lemma 3.5.

## References

* Riccardo Molinarolo, *Existence of solutions for a singularly perturbed nonlinear
  non-autonomous transmission problem*, arXiv:2211.12533 (2022) (CC BY 4.0). -/

public section

noncomputable section

namespace HolderPotential

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

section SchauderTheorems

open PaperLib.Analysis.PDE

/-- **Interior Schauder Regularity of the Single-Layer Potential** (Miranda 1965, *Atti Accad. Naz.
Lincei Mem.* 7; Dalla Riva, Lanza de Cristoforis, and Musolino, *Singularly Perturbed Boundary
Value Problems*, Springer, 2021, Ch. 4–5): `v_Ω` maps `C^{0,α}(∂Ω)` boundedly into
`C^{1,α}_{harm}(\overline{Ω})` and defines a globally continuous function harmonic on `(∂Ω)ᶜ` and
at infinity. -/
theorem singleLayerPotential_interior_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ vPlus : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α Ω,
      (∀ μ (z : closure Ω),
        vPlus μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
      ∀ μ : TauCeti.HolderSpace α (frontier Ω) ℝ,
        Continuous (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) ∧
        HarmonicOnNhd (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) (frontier Ω)ᶜ ∧
        IsHarmonicAtInfinity (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) :=
  SchauderLayerFoundation.singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ

/-- **Exterior-Shell Schauder Regularity of the Single-Layer Potential** (Miranda 1965, *Atti
Accad. Naz. Lincei Mem.* 7; Dalla Riva, Lanza de Cristoforis, and Musolino, *Singularly Perturbed
Boundary Value Problems*, Springer, 2021, Ch. 4–5): on every enclosing shell `closure Ω ⊆ ball 0 R`,
`v_Ω` restricts continuously linearly to `C^{1,α}_{harm}(\overline{B_R \ \overline{Ω}})`. -/
theorem singleLayerPotential_exteriorShell_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R) :
    ∃ vMinusShell : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
        HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω),
      ∀ μ (z : closure (Metric.ball 0 R \ closure Ω)),
        vMinusShell μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  SchauderLayerFoundation.singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl

/-- **Schauder Boundedness of the Adjoint Double-Layer Operator** (Miranda 1965, *Atti Accad. Naz.
Lincei Mem.* 7; Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ.
Press, 1995, Ch. 3): `W^*_{∂Ω}` defines a bounded linear operator on `C^{0,α}(∂Ω)`. -/
theorem adjointDoubleLayerOp_bounded {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ Wstar : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ,
      ∀ μ (z : frontier Ω), Wstar μ z =
        doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val :=
  SchauderLayerFoundation.adjointDoubleLayerOp_bounded hn hα₀ hα₁ hΩ

/-- **Interior Normal-Derivative Jump Formula for the Single-Layer Potential** (Miranda 1965, *Atti
Accad. Naz. Lincei Mem.* 7; Folland, *Introduction to Partial Differential Equations*, 2nd ed.,
Princeton Univ. Press, 1995, Ch. 3): `ν_Ω · ∇v^+_Ω[μ] = -1/2 μ + W^*_{∂Ω}[μ]` on `∂Ω`. -/
theorem singleLayerPotential_normalDeriv_interior_jump {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (vPlus : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α Ω)
    (hvPlus : ∀ μ (z : closure Ω),
      vPlus μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ (vPlus μ) z =
      -(2 : ℝ)⁻¹ * μ z +
        doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val :=
  SchauderLayerFoundation.singleLayerPotential_normalDeriv_interior_jump
    hn hα₀ hα₁ hΩ vPlus hvPlus μ z

/-- **Exterior-Shell Normal-Derivative Jump Formula for the Single-Layer Potential** (Miranda 1965,
*Atti Accad. Naz. Lincei Mem.* 7; Folland, *Introduction to Partial Differential Equations*, 2nd
ed., Princeton Univ. Press, 1995, Ch. 3):
`ν_{B_R \ \overline{Ω}} · ∇v^-_Ω[μ] = -(1/2 μ + W^*_{∂Ω}[μ])` on `∂Ω`. -/
theorem singleLayerPotential_normalDeriv_shell_jump {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (vMinusShell : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω))
    (hvMinus : ∀ μ (z : closure (Metric.ball 0 R \ closure Ω)),
      vMinusShell μ z = singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩsh (vMinusShell μ)
        ⟨z.val, (frontier_sdiff_closure_of_isC1Domain
          (TauCeti.PDE.isC1Domain_ball (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) 0 hR)
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property⟩ =
      -((2 : ℝ)⁻¹ * μ z +
        doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val) :=
  SchauderLayerFoundation.singleLayerPotential_normalDeriv_shell_jump
    hn hα₀ hα₁ hΩ hR hcl hΩsh vMinusShell hvMinus μ z

/-- **Single-Layer Boundary Trace Isomorphism** (Miranda 1965, *Atti Accad. Naz. Lincei Mem.* 7;
Dalla Riva, Lanza de Cristoforis, and Musolino, *Singularly Perturbed Boundary Value Problems*,
Springer, 2021, Ch. 6): for `n ≥ 3`, `V_Ω : C^{0,α}(∂Ω) ≃L[ℝ] C^{1,α}(∂Ω)` is a linear
homeomorphism. -/
theorem singleLayerBoundaryOp_isomorphism {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ Vop : TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] BoundaryC1Holder α Ω,
      ∀ μ (z : frontier Ω),
        Vop μ z = singleLayerBoundaryOp Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  SchauderLayerFoundation.singleLayerBoundaryOp_isomorphism hn hα₀ hα₁ hΩ

/-- **Schauder Compactness of the Boundary Double-Layer Operator** (Schauder 1931, *Math. Z.* 33;
Miranda 1965, *Atti Accad. Naz. Lincei Mem.* 7): `W_{∂Ω}` defines a compact continuous linear
operator on `C^{1,α}(∂Ω)`. -/
theorem doubleLayerBoundaryOp_compact {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ Wop : BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω,
      IsCompactOperator Wop ∧
      ∀ μ (z : frontier Ω),
        Wop μ z = doubleLayerBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val :=
  SchauderLayerFoundation.doubleLayerBoundaryOp_compact hn hα₀ hα₁ hΩ

/-- **Interior Schauder Regularity and Jump Formula for the Double-Layer Potential** (Miranda 1965,
*Atti Accad. Naz. Lincei Mem.* 7; Dalla Riva, Lanza de Cristoforis, and Musolino, *Singularly
Perturbed Boundary Value Problems*, Springer, 2021, Ch. 4–5): `w_Ω` maps `C^{1,α}(∂Ω)` boundedly
into `C^{1,α}_{harm}(\overline{Ω})` with trace `1/2 μ + W_{∂Ω}[μ]` and is harmonic away from `∂Ω`
and at infinity. -/
theorem doubleLayerPotential_interior_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    ∃ wPlus : BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α Ω,
      (∀ μ (z : closure Ω),
        (z.val ∈ Ω → wPlus μ z =
          doubleLayerPotential hn₀ Ω (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
        (∀ hx : z.val ∈ frontier Ω, wPlus μ z = (2 : ℝ)⁻¹ * μ ⟨z.val, hx⟩ +
          doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦ μ w) z.val)) ∧
      ∀ μ : BoundaryC1Holder α Ω,
        HarmonicOnNhd (doubleLayerPotential hn₀ Ω (extFrontierFun Ω fun w ↦ μ w))
          (frontier Ω)ᶜ ∧
        IsHarmonicAtInfinity
          (doubleLayerPotential hn₀ Ω (extFrontierFun Ω fun w ↦ μ w)) :=
  SchauderLayerFoundation.doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ

/-- **Exterior-Shell Schauder Regularity and Lyapunov–Tauber Normal-Derivative Continuity for the
Double-Layer Potential** (Miranda 1965, *Atti Accad. Naz. Lincei Mem.* 7; Dalla Riva, Lanza de
Cristoforis, and Musolino, *Singularly Perturbed Boundary Value Problems*, Springer, 2021,
Ch. 4–5): on `B_R \ \overline{Ω}`, `w_Ω` defines a bounded linear operator into
`C^{1,α}_{harm}(\overline{B_R \ \overline{Ω}})` with trace `-1/2 μ + W_{∂Ω}[μ]` and matching normal
derivative across `∂Ω`. -/
theorem doubleLayerPotential_exteriorShell_schauder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (wPlus : BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α Ω)
    (hwPlus : ∀ μ (z : closure Ω), z.val ∈ Ω →
      wPlus μ z = doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun w ↦ μ w) z.val) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    ∃ wMinusShell : BoundaryC1Holder α Ω →L[ℝ]
        HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω),
      ∀ μ : BoundaryC1Holder α Ω,
        (∀ z : closure (Metric.ball 0 R \ closure Ω),
          (z.val ∈ (closure Ω)ᶜ → wMinusShell μ z =
            doubleLayerPotential hn₀ Ω (extFrontierFun Ω fun w ↦ μ w) z.val) ∧
          (∀ hx : z.val ∈ frontier Ω, wMinusShell μ z = -(2 : ℝ)⁻¹ * μ ⟨z.val, hx⟩ +
            doubleLayerBoundaryOp hn₀ Ω (extFrontierFun Ω fun w ↦ μ w) z.val)) ∧
        ∀ z : frontier Ω,
          HarmonicClosureC1Holder.normalDerivCLM hΩ (wPlus μ) z +
          HarmonicClosureC1Holder.normalDerivCLM hΩsh (wMinusShell μ)
            ⟨z.val, (frontier_sdiff_closure_of_isC1Domain
              (TauCeti.PDE.isC1Domain_ball hn₀ 0 hR)
              (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
                Set.mem_union_right _ z.property⟩ = 0 :=
  SchauderLayerFoundation.doubleLayerPotential_exteriorShell_schauder
    hn hα₀ hα₁ hΩ hR hcl hΩsh wPlus hwPlus

/-- **Green Representation Formula on `C^{1,α}` Domains** (Folland, *Introduction to Partial
Differential Equations*, 2nd ed., Princeton Univ. Press, 1995, Ch. 2–3; Gilbarg and Trudinger,
*Elliptic Partial Differential Equations of Second Order*, Springer, 1983, Ch. 2): every
`u ∈ C^{1,α}_{harm}(\overline{Ω})` equals `w_Ω[u|_{∂Ω}] - v_Ω[ν_Ω · ∇u]` in `Ω`, `1/2 u` on `∂Ω`,
and `0` in `(closure Ω)ᶜ`. -/
theorem green_representation_ckHolder {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) (x : EuclideanSpace ℝ (Fin n)) :
    let wv := doubleLayerPotential (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
      singleLayerPotential Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x
    (∀ hx : x ∈ Ω, wv = u ⟨x, subset_closure hx⟩) ∧
    (∀ hx : x ∈ frontier Ω, wv = (2 : ℝ)⁻¹ * u ⟨x, frontier_subset_closure hx⟩) ∧
    (x ∈ (closure Ω)ᶜ → wv = 0) :=
  SchauderLayerFoundation.green_representation_ckHolder hn hα₀ hα₁ hΩ u x

/-- **Invertibility of Adjoint Double-Layer Perturbations** (Dalla Riva and Mishuris, *J. Math.
Anal. Appl.* 430 (2015), no. 2, Lemma 3.5): for `n ≥ 3`, `0 < α < 1`, a bounded `C^{1,α}` domain
`Ω ⊆ ℝⁿ` with connected `Ω` and connected `(closure Ω)ᶜ`, and any `|τ| < 1`, the operator
`1/2 I + τ W^*_{∂Ω}` is a continuous linear automorphism of `C^{0,α}(∂Ω)`. -/
theorem adjointDoubleLayer_perturb_isBijective {n : ℕ} {α : ℝ≥0}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_conn : IsPreconnected Ω) (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ)
    {τ : ℝ} (hτ : |τ| < 1) :
    ∃ T : TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ,
      ∀ μ (z : frontier Ω), T μ z = (2 : ℝ)⁻¹ * μ z +
        τ * doubleLayerAdjointBoundaryOp (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn) Ω
          (extFrontierFun Ω fun w ↦ μ w) z.val :=
  SchauderLayerFoundation.adjointDoubleLayer_perturb_isBijective
    hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ

end SchauderTheorems

section LayerPotentialOperators

variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

/-- Continuous linear interior single-layer potential operator
`v^+_Ω : C^{0,α}(∂Ω) →L[ℝ] C^{1,α}_{harm}(\overline{Ω})`. -/
def singleLayerPlusCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] HarmonicClosureC1Holder α Ω :=
  (singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose

@[simp] theorem singleLayerPlusCLM_apply (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : closure Ω) :
    singleLayerPlusCLM hn hα₀ hα₁ hΩ μ z =
      singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.1 μ z

/-- Global continuity of `v_Ω[μ]` for `μ ∈ C^{0,α}(∂Ω)`. -/
theorem singleLayer_continuous (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    Continuous (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) :=
  ((singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.2 μ).1

/-- Harmonicity of `v_Ω[μ]` away from `∂Ω` for `μ ∈ C^{0,α}(∂Ω)`. -/
theorem singleLayer_harmonicOnNhd (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    HarmonicOnNhd (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) (frontier Ω)ᶜ :=
  ((singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.2 μ).2.1

/-- Harmonicity at infinity of `v_Ω[μ]` for `μ ∈ C^{0,α}(∂Ω)`. -/
theorem singleLayer_isHarmonicAtInfinity (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    IsHarmonicAtInfinity (singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w)) :=
  ((singleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.2 μ).2.2

/-- Continuous linear exterior-shell single-layer potential operator on `ball 0 R \ closure Ω`. -/
def singleLayerMinusShellCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ}
    (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R) : TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ]
      HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω) :=
  (singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl).choose

@[simp] theorem singleLayerMinusShellCLM_apply (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : closure (Metric.ball 0 R \ closure Ω)) :
    singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ z =
      singleLayerPotential Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (singleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl).choose_spec μ z

/-- Continuous linear adjoint double-layer operator `W^*_{∂Ω} : C^{0,α}(∂Ω) →L[ℝ] C^{0,α}(∂Ω)`. -/
def adjointDoubleLayerCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  (adjointDoubleLayerOp_bounded hn hα₀ hα₁ hΩ).choose

@[simp] theorem adjointDoubleLayerCLM_apply (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ z =
      doubleLayerAdjointBoundaryOp (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (adjointDoubleLayerOp_bounded hn hα₀ hα₁ hΩ).choose_spec μ z

/-- Interior normal-derivative jump formula `ν_Ω · ∇v^+_Ω[μ] = -1/2 μ + W^*_{∂Ω}[μ]`. -/
theorem normalDeriv_singleLayerPlusCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ (singleLayerPlusCLM hn hα₀ hα₁ hΩ μ) z =
      -(2 : ℝ)⁻¹ * μ z + adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ z := by
  rw [adjointDoubleLayerCLM_apply]
  exact singleLayerPotential_normalDeriv_interior_jump hn hα₀ hα₁ hΩ
    (singleLayerPlusCLM hn hα₀ hα₁ hΩ) (singleLayerPlusCLM_apply hn hα₀ hα₁ hΩ) μ z

/-- Exterior-shell normal-derivative jump formula
`ν_{B_R \ \overline{Ω}} · ∇v^-_Ω[μ] = -(1/2 μ + W^*_{∂Ω}[μ])`. -/
theorem normalDeriv_singleLayerMinusShellCLM (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩsh (singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ)
        ⟨z.val, (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property⟩ =
      -((2 : ℝ)⁻¹ * μ z + adjointDoubleLayerCLM hn hα₀ hα₁ hΩ μ z) := by
  rw [adjointDoubleLayerCLM_apply]
  exact singleLayerPotential_normalDeriv_shell_jump hn hα₀ hα₁ hΩ hR hcl hΩsh
    (singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl)
    (singleLayerMinusShellCLM_apply hn hα₀ hα₁ hΩ hR hcl) μ z

/-- Sum of interior and shell outward normal derivatives of `v_Ω[μ]` equals `-μ` on `∂Ω`. -/
theorem normalDeriv_singleLayer_jump (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ}
    (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ (singleLayerPlusCLM hn hα₀ hα₁ hΩ μ) z +
      HarmonicClosureC1Holder.normalDerivCLM hΩsh (singleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl μ)
        ⟨z.val, (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property⟩ =
      -μ z := by
  rw [normalDeriv_singleLayerPlusCLM, normalDeriv_singleLayerMinusShellCLM]; ring

/-- Single-layer boundary trace equivalence `V_Ω : C^{0,α}(∂Ω) ≃L[ℝ] C^{1,α}(∂Ω)`. -/
def singleLayerBoundaryCLE (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] BoundaryC1Holder α Ω :=
  (singleLayerBoundaryOp_isomorphism hn hα₀ hα₁ hΩ).choose

@[simp] theorem singleLayerBoundaryCLE_apply (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    singleLayerBoundaryCLE hn hα₀ hα₁ hΩ μ z =
      singleLayerBoundaryOp Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (singleLayerBoundaryOp_isomorphism hn hα₀ hα₁ hΩ).choose_spec μ z

@[simp] theorem boundaryTrace_singleLayerPlusCLM (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) :
    HarmonicClosureC1Holder.boundaryTraceCLM hΩ (singleLayerPlusCLM hn hα₀ hα₁ hΩ μ) =
      singleLayerBoundaryCLE hn hα₀ hα₁ hΩ μ := by
  apply BoundaryC1Holder.ext; intro z
  rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply, singleLayerPlusCLM_apply,
    singleLayerBoundaryCLE_apply, singleLayerBoundaryOp_def]

/-- Compact boundary double-layer operator `W_{∂Ω} : C^{1,α}(∂Ω) →L[ℝ] C^{1,α}(∂Ω)`. -/
def doubleLayerBoundaryCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω :=
  (doubleLayerBoundaryOp_compact hn hα₀ hα₁ hΩ).choose

@[simp] theorem doubleLayerBoundaryCLM_apply (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) (z : frontier Ω) : doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ z =
      doubleLayerBoundaryOp (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (doubleLayerBoundaryOp_compact hn hα₀ hα₁ hΩ).choose_spec.2 μ z

/-- Compactness of `doubleLayerBoundaryCLM` on `BoundaryC1Holder α Ω`. -/
theorem isCompactOperator_doubleLayerBoundaryCLM (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    IsCompactOperator (doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) :=
  (doubleLayerBoundaryOp_compact hn hα₀ hα₁ hΩ).choose_spec.1

/-- Continuous linear interior double-layer potential operator
`w^+_Ω : C^{1,α}(∂Ω) →L[ℝ] C^{1,α}_{harm}(\overline{Ω})`. -/
def doubleLayerPlusCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α Ω :=
  (doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose

theorem doubleLayerPlusCLM_apply_of_mem (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) {z : closure Ω} (hz : z.val ∈ Ω) :
    doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ z =
      doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  ((doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.1 μ z).1 hz

theorem doubleLayerPlusCLM_apply_of_frontier (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) {z : closure Ω} (hz : z.val ∈ frontier Ω) :
    doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ z =
      (2 : ℝ)⁻¹ * μ ⟨z.val, hz⟩ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ ⟨z.val, hz⟩ := by
  rw [doubleLayerBoundaryCLM_apply]
  exact ((doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.1 μ z).2 hz

@[simp] theorem boundaryTrace_doubleLayerPlusCLM (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) :
    HarmonicClosureC1Holder.boundaryTraceCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) =
      (2 : ℝ)⁻¹ • μ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ := by
  apply BoundaryC1Holder.ext; intro z
  rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply,
    doubleLayerPlusCLM_apply_of_frontier hn hα₀ hα₁ hΩ μ z.property,
    BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, smul_eq_mul]

/-- Harmonicity of `w_Ω[μ]` away from `∂Ω` for `μ ∈ C^{1,α}(∂Ω)`. -/
theorem doubleLayer_harmonicOnNhd (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) :
    HarmonicOnNhd (doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w))
      (frontier Ω)ᶜ :=
  ((doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.2 μ).1

/-- Harmonicity at infinity of `w_Ω[μ]` for `μ ∈ C^{1,α}(∂Ω)`. -/
theorem doubleLayer_isHarmonicAtInfinity (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (μ : BoundaryC1Holder α Ω) :
    IsHarmonicAtInfinity (doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)) :=
  ((doubleLayerPotential_interior_schauder hn hα₀ hα₁ hΩ).choose_spec.2 μ).2

/-- Continuous linear exterior-shell double-layer potential operator on `ball 0 R \ closure Ω`. -/
def doubleLayerMinusShellCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ}
    (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω)) :
    BoundaryC1Holder α Ω →L[ℝ] HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω) :=
  (doubleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl hΩsh
    (doubleLayerPlusCLM hn hα₀ hα₁ hΩ)
    (fun μ _ hz ↦ doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hz)).choose

theorem doubleLayerMinusShellCLM_apply_of_compl_closure (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : BoundaryC1Holder α Ω) {z : closure (Metric.ball 0 R \ closure Ω)}
    (hz : z.val ∈ (closure Ω)ᶜ) : doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ z =
      doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (((doubleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl hΩsh
    (doubleLayerPlusCLM hn hα₀ hα₁ hΩ)
    (fun μ _ hz ↦ doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hz)).choose_spec μ).1 z).1 hz

theorem doubleLayerMinusShellCLM_apply_of_frontier (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : BoundaryC1Holder α Ω) {z : closure (Metric.ball 0 R \ closure Ω)}
    (hz : z.val ∈ frontier Ω) : doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ z =
      -(2 : ℝ)⁻¹ * μ ⟨z.val, hz⟩ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ ⟨z.val, hz⟩ := by
  rw [doubleLayerBoundaryCLM_apply]
  exact (((doubleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl hΩsh
    (doubleLayerPlusCLM hn hα₀ hα₁ hΩ)
    (fun μ _ hz ↦ doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hz)).choose_spec μ).1 z).2 hz

/-- Boundary value jump of the double-layer potential `w^+ - w^- = μ` on `∂Ω`. -/
theorem jump_doubleLayer (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ}
    (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : BoundaryC1Holder α Ω) (z : frontier Ω) :
    doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ ⟨z.val, frontier_subset_closure z.property⟩ -
      doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
        ⟨z.val, frontier_subset_closure ((frontier_sdiff_closure_of_isC1Domain
          (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
            Set.mem_union_right _ z.property)⟩ =
      μ z := by
  rw [doubleLayerPlusCLM_apply_of_frontier hn hα₀ hα₁ hΩ μ z.property,
    doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hcl hΩsh μ z.property]; ring

/-- Continuity of the normal derivative of `w_Ω[μ]` across `∂Ω` (expressed via opposite outward
normals on `Ω` and `ball 0 R \ closure Ω`). -/
theorem normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : BoundaryC1Holder α Ω) (z : frontier Ω) :
    HarmonicClosureC1Holder.normalDerivCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) z +
      HarmonicClosureC1Holder.normalDerivCLM hΩsh
        (doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ)
        ⟨z.val, (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
          (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ z.property⟩ =
      0 :=
  ((doubleLayerPotential_exteriorShell_schauder hn hα₀ hα₁ hΩ hR hcl hΩsh
    (doubleLayerPlusCLM hn hα₀ hα₁ hΩ)
    (fun μ _ hz ↦ doubleLayerPlusCLM_apply_of_mem hn hα₀ hα₁ hΩ μ hz)).choose_spec μ).2 z

/-- Continuous linear equivalence `(1/2 I + τ W^*_{∂Ω})` on `C^{0,α}(∂Ω)` for `|τ| < 1`. -/
@[nolint defsWithUnderscore]
def adjointDoubleLayer_perturb_cle (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) {τ : ℝ} (hτ : |τ| < 1) :
    TauCeti.HolderSpace α (frontier Ω) ℝ ≃L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ :=
  (adjointDoubleLayer_perturb_isBijective hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ).choose

@[simp]
theorem adjointDoubleLayer_perturb_cle_apply (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) {τ : ℝ} (hτ : |τ| < 1)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (z : frontier Ω) :
    adjointDoubleLayer_perturb_cle hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ μ z = (2 : ℝ)⁻¹ * μ z +
      τ * doubleLayerAdjointBoundaryOp (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) z.val :=
  (adjointDoubleLayer_perturb_isBijective hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ).choose_spec μ z

theorem adjointDoubleLayer_perturb_cle_eq (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) {τ : ℝ} (hτ : |τ| < 1) :
    (adjointDoubleLayer_perturb_cle hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ :
      TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace α (frontier Ω) ℝ) =
      (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
        τ • adjointDoubleLayerCLM hn hα₀ hα₁ hΩ := by
  ext μ z
  rw [ContinuousLinearEquiv.coe_coe,
    adjointDoubleLayer_perturb_cle_apply hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ μ z,
    add_apply, smul_apply, smul_apply, ContinuousLinearMap.id_apply,
    TauCeti.HolderSpace.add_apply, TauCeti.HolderSpace.smul_apply,
    TauCeti.HolderSpace.smul_apply, smul_eq_mul, smul_eq_mul, adjointDoubleLayerCLM_apply]

/-- Invertibility of `1/2 I + τ W^*_{∂Ω}` on `C^{0,α}(∂Ω)` for `|τ| < 1`. -/
theorem isInvertible_adjointDoubleLayer_perturb (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_conn : IsPreconnected Ω) (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ)
    {τ : ℝ} (hτ : |τ| < 1) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (TauCeti.HolderSpace α (frontier Ω) ℝ) +
      τ • adjointDoubleLayerCLM hn hα₀ hα₁ hΩ).IsInvertible := by
  rw [← adjointDoubleLayer_perturb_cle_eq hn hα₀ hα₁ hΩ hΩ_conn hΩ_ext_conn hτ]
  exact ContinuousLinearMap.isInvertible_equiv

end LayerPotentialOperators

section GreenIdentities

variable {n : ℕ} {α : ℝ≥0} {Ω : Set (EuclideanSpace ℝ (Fin n))}

private lemma surfaceIntegral_congr_frontier {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ y ∈ frontier Ω, f y = g y) :
    ∫ y, f y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) =
      ∫ y, g y ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  integral_congr_ae (by
    rw [EventuallyEq, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ae_restrict_iff' isClosed_frontier.measurableSet]; exact Eventually.of_forall h)

/-- Green representation in the interior `x ∈ Ω` for `u ∈ C^{1,α}_{harm}(\overline{Ω})`. -/
theorem greenRepresentation_interior (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    doubleLayerPotential (by omega) Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
      singleLayerPotential Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x =
      u ⟨x, subset_closure hx⟩ :=
  (green_representation_ckHolder hn hα₀ hα₁ hΩ u x).1 hx

/-- Green representation on `x ∈ ∂Ω` (factor `1/2`) for `u ∈ C^{1,α}_{harm}(\overline{Ω})`. -/
theorem greenRepresentation_frontier (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    doubleLayerPotential (by omega) Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
      singleLayerPotential Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x =
      (2 : ℝ)⁻¹ * u ⟨x, frontier_subset_closure hx⟩ :=
  (green_representation_ckHolder hn hα₀ hα₁ hΩ u x).2.1 hx

/-- Green representation in `(closure Ω)ᶜ` (vanishing) for `u ∈ C^{1,α}_{harm}(\overline{Ω})`. -/
theorem greenRepresentation_exterior (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (closure Ω)ᶜ) :
    doubleLayerPotential (by omega) Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.boundaryTraceCLM hΩ u z) x -
      singleLayerPotential Ω
        (extFrontierFun Ω fun z ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u z) x =
      0 :=
  (green_representation_ckHolder hn hα₀ hα₁ hΩ u x).2.2 hx

private lemma boundaryTraceCLM_constCLM (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (c : ℝ) :
    HarmonicClosureC1Holder.boundaryTraceCLM hΩ (HarmonicClosureC1Holder.constCLM c) =
      BoundaryC1Holder.constCLM c := by
  apply BoundaryC1Holder.ext; intro w; rw [HarmonicClosureC1Holder.boundaryTraceCLM_apply,
    HarmonicClosureC1Holder.constCLM_apply, BoundaryC1Holder.constCLM_apply]

private lemma singleLayer_normalDeriv_constCLM
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    singleLayerPotential Ω (extFrontierFun Ω fun w ↦
      HarmonicClosureC1Holder.normalDerivCLM hΩ (HarmonicClosureC1Holder.constCLM c) w) x = 0 := by
  have hfun : (extFrontierFun Ω fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ
      (HarmonicClosureC1Holder.constCLM c) w) = 0 := by
    simp only [PaperLib.Analysis.PDE.SchauderLayerFoundation.normalDerivCLM_constCLM_eq_zero,
      TauCeti.HolderSpace.zero_apply]
    ext y; by_cases hy : y ∈ frontier Ω <;>
      [simp [hy]; rw [extFrontierFun_of_notMem _ hy, Pi.zero_apply]]
  rw [hfun, singleLayerPotential_zero]

theorem doubleLayerBoundaryCLM_constCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (c : ℝ) :
    doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ (BoundaryC1Holder.constCLM c) =
      (2 : ℝ)⁻¹ • BoundaryC1Holder.constCLM c := by
  apply BoundaryC1Holder.ext; intro z
  have hrep := greenRepresentation_frontier hn hα₀ hα₁ hΩ
    (HarmonicClosureC1Holder.constCLM c) z.property
  rw [boundaryTraceCLM_constCLM, singleLayer_normalDeriv_constCLM, sub_zero,
    HarmonicClosureC1Holder.constCLM_apply] at hrep
  rwa [BoundaryC1Holder.smul_apply, BoundaryC1Holder.constCLM_apply, smul_eq_mul,
    doubleLayerBoundaryCLM_apply, doubleLayerBoundaryOp_def]

theorem doubleLayerPlusCLM_constCLM (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (c : ℝ) :
    doubleLayerPlusCLM hn hα₀ hα₁ hΩ (BoundaryC1Holder.constCLM c) =
      HarmonicClosureC1Holder.constCLM c := by
  apply boundaryTraceCLM_injective hΩ; rw [boundaryTrace_doubleLayerPlusCLM,
    boundaryTraceCLM_constCLM, doubleLayerBoundaryCLM_constCLM, ← add_smul]; norm_num

theorem doubleLayerPlusCLM_const_one (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    doubleLayerPlusCLM hn hα₀ hα₁ hΩ (BoundaryC1Holder.constCLM 1) =
      HarmonicClosureC1Holder.constCLM 1 :=
  doubleLayerPlusCLM_constCLM hn hα₀ hα₁ hΩ 1

/-- Gauss solid-angle integral `∫_{∂Ω} ν_Ω(y) · ∇S_n(y) dσ_y = 1` whenever `0 ∈ Ω` on a
bounded `C^{1,α}` domain `Ω ⊆ ℝⁿ` (`n ≥ 3`). -/
theorem integral_normalDeriv_laplaceFundamentalSolution_eq_one (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ Ω) :
    ∫ y, fderiv ℝ (laplaceFundamentalSolution n) y
        (TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω y)
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 1 := by
  have hrep := greenRepresentation_interior hn hα₀ hα₁ hΩ (HarmonicClosureC1Holder.constCLM 1) h0
  rw [boundaryTraceCLM_constCLM, singleLayer_normalDeriv_constCLM, sub_zero,
    HarmonicClosureC1Holder.constCLM_apply, doubleLayerPotential_def] at hrep
  rw [surfaceIntegral_congr_frontier (g := fun y ↦ -(fderiv ℝ (laplaceFundamentalSolution n) y
      (TauCeti.PDE.c1OutwardNormal (by omega) Ω y))) fun y hy ↦ by
    rw [zero_sub, fderiv_laplaceFundamentalSolution_neg (by omega), neg_apply,
      extFrontierFun_of_mem _ hy, BoundaryC1Holder.constCLM_apply, mul_one],
    integral_neg, neg_neg] at hrep
  exact hrep

/-- **Polarized Interior Green First Identity on `C^{1,α}` Domains** (Folland, *Introduction to
Partial Differential Equations*, 2nd ed., Princeton Univ. Press, 1995, Ch. 2; Gilbarg and
Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 1983, Ch. 2):
`∫_Ω ⟪∇u, ∇v⟫ = ∫_{∂Ω} v (ν_Ω · ∇u) dσ` for `u, v ∈ C^{1,α}_{harm}(\overline{Ω})`. -/
theorem greenFirstIdentity_interior (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u v : HarmonicClosureC1Holder α Ω) :
    (∫ x in Ω, @dite ℝ (x ∈ Ω) (Classical.propDecidable (x ∈ Ω))
      (fun hx ↦ ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
         InnerProductSpace.toDualSymmL (v.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ)
      (fun _ ↦ 0)) =
      ∫ x, extFrontierFun Ω (fun w ↦ v ⟨w.val, frontier_subset_closure w.property⟩) x *
        extFrontierFun Ω (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  let _ := And.intro hn (And.intro hα₀ hα₁)
  PaperLib.Analysis.PDE.SchauderLayerFoundation.greenFirstIdentity_interior hΩ u v

/-- Compatibility condition for the interior Neumann problem: the boundary integral of the
outward normal derivative of any `u ∈ C^{1,α}_{harm}(\overline{Ω})` vanishes. -/
theorem integral_normalDeriv_eq_zero_of_harmonic (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (u : HarmonicClosureC1Holder α Ω) :
    ∫ x, extFrontierFun Ω (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩ u w) x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 :=
  let _ := And.intro hn (And.intro hα₀ hα₁)
  PaperLib.Analysis.PDE.SchauderLayerFoundation.integral_normalDeriv_eq_zero_of_harmonic hΩ u

/-- **Exterior Green First Identity on `(closure Ω)ᶜ`** (Folland, *Introduction to Partial
Differential Equations*, 2nd ed., Princeton Univ. Press, 1995, Ch. 2–3; Dalla Riva, Lanza de
Cristoforis, and Musolino, *Singularly Perturbed Boundary Value Problems*, Springer, 2021, Ch. 4):
for `u` harmonic on `(closure Ω)ᶜ` and at infinity agreeing with `uShell` on `B_R \ \overline{Ω}`,
`‖∇u‖²` is integrable on `(closure Ω)ᶜ` and equals the boundary energy integral on `∂Ω`. -/
theorem greenFirstIdentity_exterior_shell (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ} (hR : 0 < R)
    (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (uShell : HarmonicClosureC1Holder α (Metric.ball 0 R \ closure Ω))
    (hu_harm : HarmonicOnNhd u (closure Ω)ᶜ) (hu_inf : IsHarmonicAtInfinity u)
    (hu_eq : ∀ z : closure (Metric.ball 0 R \ closure Ω), uShell z = u z.val) :
    let hn₀ := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn
    MeasureTheory.IntegrableOn (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) (closure Ω)ᶜ volume ∧
      (∫ x in (closure Ω)ᶜ, ‖fderiv ℝ u x‖ ^ 2) =
        ∫ x, extFrontierFun Ω (fun w ↦ uShell ⟨w.val, frontier_subset_closure
            ((frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball hn₀ 0 hR)
              (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
                Set.mem_union_right _ w.property)⟩) x *
          extFrontierFun Ω (fun w ↦ HarmonicClosureC1Holder.normalDerivCLM hΩsh uShell
            ⟨w.val, (frontier_sdiff_closure_of_isC1Domain
              (TauCeti.PDE.isC1Domain_ball hn₀ 0 hR)
              (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸
                Set.mem_union_right _ w.property⟩) x
        ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  PaperLib.Analysis.PDE.SchauderLayerFoundation.greenFirstIdentity_exterior_shell
    hn hα₀ hα₁ hΩ hR hcl hΩsh u uShell hu_harm hu_inf hu_eq

end GreenIdentities

section FredholmAlternative

variable {n : ℕ} {α : ℝ≥0}

private lemma exists_ball_containing_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ_bdd : Bornology.IsBounded Ω) : ∃ R : ℝ, 0 < R ∧ closure Ω ⊆ Metric.ball 0 R := by
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  exact ⟨max R₀ 0 + 1, by positivity, (closure_minimal hR₀ isClosed_closedBall).trans
    fun _ hx ↦ Metric.mem_ball.mpr
      ((Metric.mem_closedBall.mp hx).trans_lt (by linarith [le_max_left R₀ 0]))⟩

private lemma exists_shell_domain {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ∃ (R : ℝ) (_ : 0 < R) (_ : closure Ω ⊆ Metric.ball 0 R),
      TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω) := by
  obtain ⟨R, hR, hcl⟩ := exists_ball_containing_closure hΩ.isBounded
  exact ⟨R, hR, hcl, isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le hR 0)
    hΩ hcl⟩

private lemma mem_frontier_ball_sdiff {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {R : ℝ} (hR : 0 < R)
    (hcl : closure Ω ⊆ Metric.ball 0 R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) :
    x ∈ frontier (Metric.ball 0 R \ closure Ω) :=
  (frontier_sdiff_closure_of_isC1Domain (TauCeti.PDE.isC1Domain_ball (by omega) 0 hR)
    (isC1Domain_of_isBoundedCkHolderDomain hΩ) hcl).symm ▸ Set.mem_union_right _ hx

private lemma frontier_subset_closure_compl_closure {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    frontier Ω ⊆ closure (closure Ω)ᶜ := fun x hz ↦ by
  have hnot : x ∉ interior (closure Ω) := by
    rw [(isC1Domain_of_isBoundedCkHolderDomain hΩ).interior_closure_eq, ← hΩ.isOpen.interior_eq]
    exact hz.2
  rwa [interior_eq_compl_closure_compl, mem_compl_iff, not_not] at hnot

private lemma surfaceIntegral_mul_eq_zero_of_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (f g : frontier Ω → ℝ) (hg : ∀ w, g w = 0) :
    ∫ x, extFrontierFun Ω f x * extFrontierFun Ω g x
      ∂(TauCeti.PDE.euclideanSurfaceMeasure Ω) = 0 := by
  rw [surfaceIntegral_congr_frontier (g := fun _ ↦ (0 : ℝ)) fun x hx ↦ by
    simp [hx, hg], integral_zero]

private lemma smul_id_add_apply_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} {c : ℝ}
    {K : BoundaryC1Holder α Ω →L[ℝ] BoundaryC1Holder α Ω} {μ : BoundaryC1Holder α Ω}
    (hker : (c • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) + K) μ = 0)
    (z : frontier Ω) : c * μ z + K μ z = 0 := by
  have := congrArg (fun φ : BoundaryC1Holder α Ω ↦ φ z) hker
  simpa [BoundaryC1Holder.add_apply, BoundaryC1Holder.smul_apply, smul_eq_mul] using this

private lemma isFredholm_and_index_smul_id_add {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {c : ℝ} (hc : c ≠ 0) {K : E →L[ℝ] E}
    (hK : IsCompactOperator K) :
    (c • ContinuousLinearMap.id ℝ E + K).IsFredholm ∧
      (c • ContinuousLinearMap.id ℝ E + K).index = 0 := by
  have heq : c • (ContinuousLinearMap.id ℝ E + c⁻¹ • K) = c • ContinuousLinearMap.id ℝ E + K := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h1 := ContinuousLinearMap.index_one_add_eq_zero (K := c⁻¹ • K)
    (by simpa only [FunLike.coe_smul] using hK.smul c⁻¹)
  rw [ContinuousLinearMap.one_def] at h1; rw [← heq]
  exact ⟨(TauCeti.isFredholm_one_add (hK.smul c⁻¹)).smul hc,
    by rw [ContinuousLinearMap.index_smul _ hc, h1]⟩

/-- Fredholmness of `1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)`. -/
theorem isFredholm_halfId_add_doubleLayerBoundaryCLM
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).IsFredholm :=
  (isFredholm_and_index_smul_id_add (inv_ne_zero two_ne_zero)
    (isCompactOperator_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ)).1

/-- Zero Fredholm index of `1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)`. -/
theorem index_halfId_add_doubleLayerBoundaryCLM
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).index = 0 :=
  (isFredholm_and_index_smul_id_add (inv_ne_zero two_ne_zero)
    (isCompactOperator_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ)).2

/-- Fredholmness of `-1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)`. -/
theorem isFredholm_negHalfId_add_doubleLayerBoundaryCLM
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).IsFredholm :=
  (isFredholm_and_index_smul_id_add (neg_ne_zero.mpr (inv_ne_zero two_ne_zero))
    (isCompactOperator_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ)).1

/-- Zero Fredholm index of `-1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)`. -/
theorem index_negHalfId_add_doubleLayerBoundaryCLM
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ).index = 0 :=
  (isFredholm_and_index_smul_id_add (neg_ne_zero.mpr (inv_ne_zero two_ne_zero))
    (isCompactOperator_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ)).2

private lemma isHarmonicAtInfinity_of_eqOn_compl_closedBall
    {u f : EuclideanSpace ℝ (Fin n) → ℝ} {R : ℝ} (hR : 0 < R)
    (hu : IsHarmonicAtInfinity u) (heq : ∀ x, R < ‖x‖ → f x = u x) : IsHarmonicAtInfinity f := by
  obtain ⟨v, hv_harm, hv_eq⟩ := isHarmonicAtInfinity_iff.mp hu
  refine isHarmonicAtInfinity_iff.mpr ⟨v, hv_harm, ?_⟩
  filter_upwards [hv_eq, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hR)),
    self_mem_nhdsWithin] with y hyv hyb hy_ne
  have hy0 : y ≠ 0 := mem_compl_singleton_iff.mp hy_ne; have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hR_lt : R < ‖(‖y‖ ^ 2)⁻¹ • y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hyn.ne', mul_one]
    exact (lt_inv_comm₀ hyn hR).mp (by simpa [Metric.mem_ball, dist_zero_right] using hyb)
  rw [hyv, InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq u hy0,
    InnerProductSpace.kelvinTransform_eq_smul_inv_norm_sq f hy0, heq _ hR_lt]

private lemma eq_zero_of_isConst_of_tendsto_zero {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu_lim : Tendsto u (cocompact _) (𝓝 0))
    (hU_unbdd : ∀ M : ℝ, ∃ y ∈ U, M ≤ ‖y‖) (hconst : ∀ x ∈ U, ∀ y ∈ U, u x = u y) :
    ∀ x ∈ U, u x = 0 := by
  intro x hx; by_contra hne
  obtain ⟨K, hK_comp, hK⟩ := hasBasis_cocompact.eventually_iff.mp
    (Metric.tendsto_nhds.mp hu_lim (|u x| / 2) (half_pos (abs_pos.mpr hne)))
  obtain ⟨M, hM⟩ := hK_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  obtain ⟨y, hyU, hyM⟩ := hU_unbdd (max M 0 + 1)
  have hdist := hK fun hm ↦ by
    have := mem_closedBall_zero_iff.mp (hM hm); linarith [le_max_left M 0]
  rw [Real.dist_eq, sub_zero, ← hconst x hx y hyU] at hdist; linarith [abs_pos.mpr hne]

private lemma exists_mem_compl_closedBall_norm_ge (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_bdd : Bornology.IsBounded Ω) (M : ℝ) :
    ∃ y ∈ (closure Ω)ᶜ, M ≤ ‖y‖ := by
  obtain ⟨R₀, hR₀⟩ := hΩ_bdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let c : ℝ := max (max M R₀) 0 + 1
  let p : EuclideanSpace ℝ (Fin n) := c • EuclideanSpace.single ⟨0, hn⟩ 1
  have hp : ‖p‖ = c := by simp [p, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ c)]
  refine ⟨p, fun hcl ↦ ?_, by rw [hp]; linarith [le_max_left M R₀, le_max_left (max M R₀) 0]⟩
  have hmem := mem_closedBall_zero_iff.mp (closure_minimal hR₀ isClosed_closedBall hcl)
  linarith [hmem, hp, le_max_right M R₀, le_max_left (max M R₀) 0]

private lemma eq_const_on_closure_of_eqOn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V S : Set E} (w : HarmonicClosureC1Holder α V) (hSV : S ⊆ V)
    {c : ℝ} (hw : ∀ y (hy : y ∈ S), w ⟨y, subset_closure (hSV hy)⟩ = c)
    {z : closure V} (hz : z.val ∈ closure S) : w z = c := by
  by_contra hne
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    w.toClosureC1Holder.valHolder.continuous.continuousAt
    |w z - c| (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨y, hyS, hyd⟩ := Metric.mem_closure_iff.mp hz δ hδ
  have hd := hball (x := ⟨y, subset_closure (hSV hyS)⟩)
    (by simpa [Subtype.dist_eq, dist_comm] using hyd)
  simp only [ClosureC1Holder.valHolder_apply,
    HarmonicClosureC1Holder.toClosureC1Holder_apply] at hd
  rw [hw y hyS, Real.dist_eq, abs_sub_comm] at hd; exact (lt_irrefl _ hd).elim

private lemma doubleLayerMinusShell_uExt {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    {R : ℝ} (hR : 0 < R) (hcl : closure Ω ⊆ Metric.ball 0 R)
    (hΩsh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) (Metric.ball 0 R \ closure Ω))
    (μ : BoundaryC1Holder α Ω) :
    let u := doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)
    let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
    let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      by classical exact if x ∈ (closure Ω)ᶜ then u x else wM.toClosureC1Holder.extZero x
    HarmonicOnNhd uExt (closure Ω)ᶜ ∧ IsHarmonicAtInfinity uExt ∧
      ContinuousOn uExt Ωᶜ ∧ ∀ z : closure (Metric.ball 0 R \ closure Ω), wM z = uExt z.val := by
  intro u wM uExt
  have huExt_compl x (hx : x ∈ (closure Ω)ᶜ) : uExt x = u x := by
    dsimp only [uExt]; classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have huExt_cl x (hx : x ∉ (closure Ω)ᶜ) : uExt x = wM.toClosureC1Holder.extZero x := by
    dsimp only [uExt]; classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
  have hu_harm : HarmonicOnNhd uExt (closure Ω)ᶜ := fun x hx ↦
    (harmonicAt_congr_nhds (Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx)
      huExt_compl)).mpr (doubleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ x
        fun hfr ↦ hx (frontier_subset_closure hfr))
  have hu_inf : IsHarmonicAtInfinity uExt := isHarmonicAtInfinity_of_eqOn_compl_closedBall hR
    (doubleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ) fun x hx ↦ huExt_compl x fun hm ↦ by
      have := mem_ball_zero_iff.mp (hcl hm); linarith
  have hu_eq : ∀ z : closure (Metric.ball 0 R \ closure Ω), wM z = uExt z.val := fun z ↦ by
    by_cases hzc : z.val ∈ (closure Ω)ᶜ
    · rw [huExt_compl z.val hzc]
      exact doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hcl hΩsh μ hzc
    · rw [huExt_cl z.val hzc, wM.toClosureC1Holder.extZero_of_mem z.property,
        HarmonicClosureC1Holder.toClosureC1Holder_apply]
  refine ⟨hu_harm, hu_inf, fun x hx ↦ ?_, hu_eq⟩
  by_cases hxc : x ∈ (closure Ω)ᶜ
  · exact (hu_harm x hxc).1.continuousAt.continuousWithinAt
  · have hfr : x ∈ frontier Ω := ⟨not_not.mp hxc, hΩ.isOpen.interior_eq.symm ▸ hx⟩
    have hcont : ContinuousOn uExt (closure (Metric.ball 0 R \ closure Ω)) :=
      continuousOn_iff_continuous_domRestrict.mpr
        (wM.toClosureC1Holder.valHolder.continuous.congr fun q ↦ by
          change wM.toClosureC1Holder.valHolder q = uExt q.val
          rw [ClosureC1Holder.valHolder_apply, HarmonicClosureC1Holder.toClosureC1Holder_apply,
            hu_eq q])
    refine (hcont x (frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl hfr))).mono_left
      (nhdsWithin_le_iff.mpr (Filter.eventually_of_mem
        (inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (hcl (frontier_subset_closure hfr))))
        fun y ⟨hyc, hyb⟩ ↦ by
          by_cases hy_comp : y ∈ (closure Ω)ᶜ
          · exact subset_closure ⟨hyb, hy_comp⟩
          · exact frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl
              ⟨not_not.mp hy_comp, hΩ.isOpen.interior_eq.symm ▸ hyc⟩)))

private lemma fderiv_doubleLayer_eq_zero_of_halfId_add_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) {μ : BoundaryC1Holder α Ω}
    (hker : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0) :
    ∀ x ∈ (closure Ω)ᶜ,
      fderiv ℝ (doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)) x = 0 := by
  have htr :
      HarmonicClosureC1Holder.boundaryTraceCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) = 0 := by
    rw [boundaryTrace_doubleLayerPlusCLM]; exact hker
  have hwplus := harmonicClosureC1Holder_eq_zero_of_boundaryTrace_eq_zero hΩ htr
  obtain ⟨R, hR, hcl, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
  let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  let u := doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w)
  let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    by classical exact if x ∈ (closure Ω)ᶜ then u x else wM.toClosureC1Holder.extZero x
  obtain ⟨hu_harm, hu_inf, _, hu_eq⟩ := doubleLayerMinusShell_uExt hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  obtain ⟨hint, hint_eq⟩ :=
    greenFirstIdentity_exterior_shell hn hα₀ hα₁ hΩ hR hcl hΩsh uExt wM hu_harm hu_inf hu_eq
  have hnd_zero : ∀ w : frontier Ω, HarmonicClosureC1Holder.normalDerivCLM hΩsh wM
      ⟨w.val, mem_frontier_ball_sdiff hn hΩ hR hcl w.property⟩ = 0 := fun w ↦ by
    have hsum := normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩ hR hcl hΩsh μ w
    rwa [hwplus, map_zero, TauCeti.HolderSpace.zero_apply, zero_add] at hsum
  have hae_zero := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hint).mp (by rw [hint_eq]; exact surfaceIntegral_mul_eq_zero_of_eq_zero _ _ hnd_zero)
  have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ uExt x‖ ^ 2) (closure Ω)ᶜ := fun x hx ↦
    (((hu_harm x hx).1.fderiv_right (m := 1)
      (by norm_num)).continuousAt.norm.pow 2).continuousWithinAt
  intro x hx
  have hev : u =ᶠ[𝓝 x] uExt :=
    Filter.eventuallyEq_of_mem (isClosed_closure.isOpen_compl.mem_nhds hx) fun y hy ↦ by
      dsimp only [uExt]; classical exact (ite_eq_left_iff.mpr fun h ↦ absurd hy h).symm
  rw [hev.fderiv_eq]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp
    (Measure.eqOn_open_of_ae_eq hae_zero isClosed_closure.isOpen_compl hcont continuousOn_const hx))

/-- Injectivity of `1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)` whenever `(closure Ω)ᶜ` is preconnected. -/
theorem doubleLayerHalfAdd_ker_eq_bot_of_isPreconnected {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) {μ : BoundaryC1Holder α Ω}
    (hker : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0) : μ = 0 := by
  have hu_zero : ∀ x ∈ (closure Ω)ᶜ,
      doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) x = 0 :=
    eq_zero_of_isConst_of_tendsto_zero
      ((doubleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ).tendsto_zero hn)
      (exists_mem_compl_closedBall_norm_ge (by omega : 0 < n) hΩ.isBounded)
      fun x hx y hy ↦ isClosed_closure.isOpen_compl.is_const_of_fderiv_eq_zero hΩ_ext_conn
        (fun z hz ↦ ((doubleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ z fun hfr ↦
          hz (frontier_subset_closure hfr)).1.differentiableAt
            (by norm_num)).differentiableWithinAt)
        (fderiv_doubleLayer_eq_zero_of_halfId_add_eq_zero hn hα₀ hα₁ hΩ hker) hx hy
  obtain ⟨R, hR, hcl, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
  let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  apply BoundaryC1Holder.ext; intro z
  have hz_sh := frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl z.property)
  have hz_m : wM ⟨z.val, hz_sh⟩ = 0 := eq_const_on_closure_of_eqOn wM Subset.rfl (fun y hy ↦ by
    rw [doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hcl hΩsh μ hy.2]
    exact hu_zero y hy.2) hz_sh
  rw [doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hcl hΩsh μ z.property] at hz_m
  change -(2 : ℝ)⁻¹ * μ z + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ z = 0 at hz_m
  have hz_p := smul_id_add_apply_eq hker z; rw [BoundaryC1Holder.zero_apply]; linarith

/-- Continuous linear automorphism `1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)` when `(closure Ω)ᶜ` is
preconnected. -/
def doubleLayerHalfAddCLE {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) : BoundaryC1Holder α Ω ≃L[ℝ] BoundaryC1Holder α Ω :=
  let T := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
    doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ
  have hinv : T.IsInvertible := (isFredholm_halfId_add_doubleLayerBoundaryCLM hn hα₀ hα₁
      hΩ).isInvertible_of_injective_of_index_eq_zero ((injective_iff_map_eq_zero T).mpr fun _ h ↦
        doubleLayerHalfAdd_ker_eq_bot_of_isPreconnected hn hα₀ hα₁ hΩ hΩ_ext_conn h)
    (index_halfId_add_doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ)
  ContinuousLinearEquiv.ofContinuousLinearMap T T.inverse
    (ContinuousLinearMap.ext hinv.self_apply_inverse)
    (ContinuousLinearMap.ext hinv.inverse_apply_self)

@[simp]
theorem doubleLayerHalfAddCLE_apply {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) (μ : BoundaryC1Holder α Ω) :
    doubleLayerHalfAddCLE hn hα₀ hα₁ hΩ hΩ_ext_conn μ =
      (2 : ℝ)⁻¹ • μ + doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ μ := by
  dsimp only [doubleLayerHalfAddCLE]
  rw [ContinuousLinearEquiv.coe_ofContinuousLinearMap]; rfl

/-- Dirichlet solution operator `BoundaryC1Holder α Ω ≃L[ℝ] HarmonicClosureC1Holder α Ω`,
inverting `HarmonicClosureC1Holder.boundaryTraceCLM hΩ`. -/
def dirichletCLE {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) :
    BoundaryC1Holder α Ω ≃L[ℝ] HarmonicClosureC1Holder α Ω :=
  let S := (singleLayerPlusCLM hn hα₀ hα₁ hΩ).comp
    (singleLayerBoundaryCLE hn hα₀ hα₁ hΩ).symm.toContinuousLinearMap
  let T := HarmonicClosureC1Holder.boundaryTraceCLM (α := α) hΩ
  have hleft : Function.LeftInverse T S := fun φ ↦ by
    dsimp only [S, T]; rw [ContinuousLinearMap.comp_apply, boundaryTrace_singleLayerPlusCLM,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply]
  ContinuousLinearEquiv.ofContinuousLinearMap S T
    (ContinuousLinearMap.ext fun u ↦ boundaryTraceCLM_injective hΩ (hleft (T u)))
    (ContinuousLinearMap.ext hleft)

@[simp]
theorem boundaryTraceCLM_dirichletCLE {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (φ : BoundaryC1Holder α Ω) :
    HarmonicClosureC1Holder.boundaryTraceCLM hΩ (dirichletCLE hn hα₀ hα₁ hΩ φ) = φ :=
  (dirichletCLE hn hα₀ hα₁ hΩ).symm_apply_apply φ

@[simp]
theorem dirichletCLE_symm {Ω : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ))
    (hα₁ : (α : ℝ) < 1) (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (u : HarmonicClosureC1Holder α Ω) :
    (dirichletCLE hn hα₀ hα₁ hΩ).symm u = HarmonicClosureC1Holder.boundaryTraceCLM hΩ u := by
  dsimp only [dirichletCLE]
  rw [ContinuousLinearEquiv.symm_ofContinuousLinearMap,
    ContinuousLinearEquiv.coe_ofContinuousLinearMap]

/-- Representation of `dirichletCLE` via the double-layer potential when `(closure Ω)ᶜ` is
preconnected: `dirichletCLE φ = w^+_Ω[(1/2 I + W_{∂Ω})⁻¹ φ]`. -/
theorem dirichletCLE_eq_doubleLayerPlus_comp_halfAddCLE_symm {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
    (hΩ_ext_conn : IsPreconnected (closure Ω)ᶜ) (φ : BoundaryC1Holder α Ω) :
    dirichletCLE hn hα₀ hα₁ hΩ φ = doubleLayerPlusCLM hn hα₀ hα₁ hΩ
      ((doubleLayerHalfAddCLE hn hα₀ hα₁ hΩ hΩ_ext_conn).symm φ) := by
  apply boundaryTraceCLM_injective hΩ
  rw [boundaryTraceCLM_dirichletCLE, boundaryTrace_doubleLayerPlusCLM,
    ← doubleLayerHalfAddCLE_apply hn hα₀ hα₁ hΩ hΩ_ext_conn]
  exact ((doubleLayerHalfAddCLE hn hα₀ hα₁ hΩ hΩ_ext_conn).apply_symm_apply φ).symm

/-- Kernel of `1/2 I + W_{∂Ω}` on a perforated domain `Ω = Ω_o \ \overline{Ω_h}` when
`(closure Ω_o)ᶜ` and `Ω_h` are preconnected: elements vanish on `∂Ω_o` and are constant on
`∂Ω_h`. -/
theorem doubleLayerHalfAdd_ker_perforated {Ωo Ωh : Set (EuclideanSpace ℝ (Fin n))} (hn : 3 ≤ n)
    (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩo : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωo)
    (hΩh : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ωh) (hcl : closure Ωh ⊆ Ωo)
    (hΩo_ext_conn : IsPreconnected (closure Ωo)ᶜ) (hΩh_conn : IsPreconnected Ωh)
    {μ : BoundaryC1Holder α (Ωo \ closure Ωh)}
    (hker : ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α (Ωo \ closure Ωh)) +
      doubleLayerBoundaryCLM hn hα₀ hα₁
        (isBoundedCkHolderDomain_sdiff_closure hΩo hΩh hcl)) μ = 0) :
    (∀ z : frontier (Ωo \ closure Ωh), z.val ∈ frontier Ωo → μ z = 0) ∧
      ∃ c : ℝ, ∀ z : frontier (Ωo \ closure Ωh), z.val ∈ frontier Ωh → μ z = c := by
  let hΩ := isBoundedCkHolderDomain_sdiff_closure hΩo hΩh hcl
  let u := doubleLayerPotential (by omega) (Ωo \ closure Ωh) (extFrontierFun _ fun w ↦ μ w)
  have hcl_eq : closure (Ωo \ closure Ωh) = closure Ωo \ Ωh := closure_sdiff_closure_of_isC1Domain
    (isC1Domain_of_isBoundedCkHolderDomain hΩo) (isC1Domain_of_isBoundedCkHolderDomain hΩh) hcl
  have hfd := fderiv_doubleLayer_eq_zero_of_halfId_add_eq_zero hn hα₀ hα₁ hΩ hker
  have hsub_ext : (closure Ωo)ᶜ ⊆ (closure (Ωo \ closure Ωh))ᶜ := fun _ hx ho ↦ hx (hcl_eq ▸ ho).1
  have hsub_h : Ωh ⊆ (closure (Ωo \ closure Ωh))ᶜ := fun _ hx ho ↦ (hcl_eq ▸ ho).2 hx
  have hu_harm := doubleLayer_harmonicOnNhd hn hα₀ hα₁ hΩ μ
  have hu_zero_ext : ∀ x ∈ (closure Ωo)ᶜ, u x = 0 := eq_zero_of_isConst_of_tendsto_zero
    ((doubleLayer_isHarmonicAtInfinity hn hα₀ hα₁ hΩ μ).tendsto_zero hn)
    (exists_mem_compl_closedBall_norm_ge (by omega : 0 < n) hΩo.isBounded)
    fun x hx y hy ↦ isClosed_closure.isOpen_compl.is_const_of_fderiv_eq_zero hΩo_ext_conn
      (fun z hz ↦ ((hu_harm z fun hfr ↦ hsub_ext hz
        (frontier_subset_closure hfr)).1.differentiableAt (by norm_num)).differentiableWithinAt)
      (fun z hz ↦ hfd z (hsub_ext hz)) hx hy
  obtain ⟨x₀, hx₀⟩ := hΩh.nonempty
  have hu_const_h : ∀ x ∈ Ωh, u x = u x₀ := fun x hx ↦
    hΩh.isOpen.is_const_of_fderiv_eq_zero hΩh_conn
      (fun z hz ↦ ((hu_harm z fun hfr ↦ hsub_h hz (frontier_subset_closure hfr)).1.differentiableAt
        (by norm_num)).differentiableWithinAt) (fun z hz ↦ hfd z (hsub_h hz)) hx hx₀
  obtain ⟨R, hR, hclR⟩ := exists_ball_containing_closure hΩo.isBounded
  have hclΩR : closure (Ωo \ closure Ωh) ⊆ Metric.ball 0 R := fun x hx ↦ hclR (hcl_eq ▸ hx).1
  have hΩsh := isBoundedCkHolderDomain_sdiff_closure
    (TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le hR 0) hΩ hclΩR
  let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hclΩR hΩsh μ
  have hfr_sh (z : frontier (Ωo \ closure Ωh)) :
      z.val ∈ closure (Metric.ball 0 R \ closure (Ωo \ closure Ωh)) :=
    frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hclΩR z.property)
  have hμ_eq_neg (z : frontier (Ωo \ closure Ωh)) : μ z = -wM ⟨z.val, hfr_sh z⟩ := by
    have hz_m := doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hclΩR hΩsh μ
      (z := ⟨z.val, hfr_sh z⟩) z.property
    have hz_p := smul_id_add_apply_eq hker z; linarith
  refine ⟨fun z hz ↦ ?_, -u x₀, fun z hz ↦ ?_⟩
  · have hz_cl : z.val ∈ closure (Metric.ball 0 R \ closure Ωo) := by
      rw [Metric.mem_closure_iff]; intro δ hδ
      have hRb : ‖z.val‖ < R := mem_ball_zero_iff.mp (hclR (frontier_subset_closure hz))
      obtain ⟨y, hyc, hyd⟩ := Metric.mem_closure_iff.mp
        (frontier_subset_closure_compl_closure hΩo hz)
        (min δ (R - ‖z.val‖)) (lt_min hδ (by linarith))
      refine ⟨y, ⟨mem_ball_zero_iff.mpr ?_, hyc⟩, hyd.trans_le (min_le_left _ _)⟩
      have hadd := norm_add_le (y - z.val) z.val
      rw [sub_add_cancel, ← dist_eq_norm, dist_comm] at hadd
      linarith [hyd.trans_le (min_le_right δ (R - ‖z.val‖))]
    rw [hμ_eq_neg z, eq_const_on_closure_of_eqOn wM (S := Metric.ball 0 R \ closure Ωo)
      (fun _ hx ↦ ⟨hx.1, hsub_ext hx.2⟩) (fun y hy ↦ by
        rw [doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hclΩR hΩsh μ
          (hsub_ext hy.2)]; exact hu_zero_ext y hy.2) hz_cl, neg_zero]
  · rw [hμ_eq_neg z, eq_const_on_closure_of_eqOn wM (S := Ωh)
      (fun _ hx ↦ ⟨hclR (subset_closure (hcl (subset_closure hx))), hsub_h hx⟩) (fun y hy ↦ by
        rw [doubleLayerMinusShellCLM_apply_of_compl_closure hn hα₀ hα₁ hΩ hR hclΩR hΩsh μ
          (hsub_h hy)]; exact hu_const_h y hy) (frontier_subset_closure hz)]

open PaperLib.Analysis.PDE in
/-- Kernel of `-1/2 I + W_{∂Ω}` on `C^{1,α}(∂Ω)` consists solely of constants when `Ω` is
preconnected. -/
theorem doubleLayerHalfSub_ker_eq_const_of_isPreconnected {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1)
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω) (hΩ_conn : IsPreconnected Ω)
    {μ : BoundaryC1Holder α Ω}
    (hker : (-(2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (BoundaryC1Holder α Ω) +
      doubleLayerBoundaryCLM hn hα₀ hα₁ hΩ) μ = 0) : ∃ c : ℝ, ∀ z : frontier Ω, μ z = c := by
  obtain ⟨R, hR, hcl, hΩsh⟩ := exists_shell_domain hn hα₀ hα₁ hΩ
  let wM := doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  let uExt : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ by
    classical exact if x ∈ (closure Ω)ᶜ then
      doubleLayerPotential (by omega) Ω (extFrontierFun Ω fun w ↦ μ w) x
    else wM.toClosureC1Holder.extZero x
  obtain ⟨hu_harm, hu_inf, hu_cont, hu_eq⟩ :=
    doubleLayerMinusShell_uExt hn hα₀ hα₁ hΩ hR hcl hΩsh μ
  have hu_bdry : EqOn uExt 0 (frontier Ω) := fun x hx ↦ by
    have h1 := (hu_eq ⟨x, frontier_subset_closure (mem_frontier_ball_sdiff hn hΩ hR hcl hx)⟩).symm
    change uExt x = wM _ at h1
    rw [h1, doubleLayerMinusShellCLM_apply_of_frontier hn hα₀ hα₁ hΩ hR hcl hΩsh μ hx]
    exact smul_id_add_apply_eq hker ⟨x, hx⟩
  have hu_zero : EqOn uExt (0 : EuclideanSpace ℝ (Fin n) → ℝ) Ωᶜ :=
    eqOn_exterior_of_harmonicOnNhd_isHarmonicAtInfinity hn hΩ.isOpen hΩ.isBounded hu_cont
      continuousOn_const hu_harm (fun _ _ ↦ harmonicAt_const 0) hu_inf
      (isHarmonicAtInfinity_zero n) hu_bdry
  have hwM_zero : wM = 0 := by
    apply HarmonicClosureC1Holder.ext; intro z; rw [HarmonicClosureC1Holder.zero_apply]
    refine eq_const_on_closure_of_eqOn wM Subset.rfl (fun y hy ↦ ?_) z.property
    have h1 := hu_eq ⟨y, subset_closure hy⟩; change wM ⟨y, subset_closure hy⟩ = uExt y at h1
    rw [h1]; exact hu_zero fun ho ↦ hy.2 (subset_closure ho)
  have hnd_p :
      HarmonicClosureC1Holder.normalDerivCLM hΩ (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) = 0 := by
    apply TauCeti.HolderSpace.ext; intro z
    have hsum :=
      normalDeriv_doubleLayerPlus_add_doubleLayerMinusShell hn hα₀ hα₁ hΩ hR hcl hΩsh μ z
    rwa [show doubleLayerMinusShellCLM hn hα₀ hα₁ hΩ hR hcl hΩsh μ = wM from rfl,
      hwM_zero, map_zero, TauCeti.HolderSpace.zero_apply, add_zero] at hsum
  obtain ⟨c, hw_const⟩ :=
    SchauderLayerFoundation.harmonicClosureC1Holder_eq_const_of_normalDeriv_eq_zero
      hΩ hΩ_conn (doubleLayerPlusCLM hn hα₀ hα₁ hΩ μ) hnd_p
  refine ⟨c, fun z ↦ ?_⟩
  have hw_c := hw_const ⟨z.val, frontier_subset_closure z.property⟩
  rw [doubleLayerPlusCLM_apply_of_frontier hn hα₀ hα₁ hΩ μ z.property] at hw_c
  have hz_m := smul_id_add_apply_eq hker z; linarith

end FredholmAlternative

section StandardAxiomWitnesses

/-- Unconditional Gauss solid-angle integral on centered balls under standard Lean axioms: for
`n ≥ 3` and `R > 0`, `∫_{∂B(0, R)} ν · ∇S_n dσ = 1`. -/
theorem integral_normalDeriv_laplaceFundamentalSolution_ball_eq_one {n : ℕ} (hn : 3 ≤ n)
    {R : ℝ} (hR : 0 < R) :
    ∫ y, fderiv ℝ (laplaceFundamentalSolution n) y
        (TauCeti.PDE.c1OutwardNormal (by omega : 0 < n)
          (ball (0 : EuclideanSpace ℝ (Fin n)) R) y)
      ∂(TauCeti.PDE.euclideanSurfaceMeasure (ball (0 : EuclideanSpace ℝ (Fin n)) R)) = 1 := by
  have hw := (layerPotentials_ball_zero_eval hn hR 1).1
  rw [doubleLayerPotential_def, integral_congr_ae (Eventually.of_forall fun y ↦ by
      rw [zero_sub, fderiv_laplaceFundamentalSolution_neg (by omega), neg_apply, mul_one]),
    integral_neg, neg_neg] at hw
  exact hw

private lemma matchesCylinder_of_local_equiv {n : ℕ} {r₀ r₁ M : ℝ}
    (Ω Ω₀ : Set (EuclideanSpace ℝ (Fin n))) (C C₀ : BoundaryGraphChart n)
    (hprof : C.profile = C₀.profile) (hsub : boundaryCylinder n r₀ M ⊆ boundaryCylinder n r₁ M)
    (hmatch : C₀.MatchesCylinder r₁ M Ω₀)
    (h1 : ∀ y ∈ boundaryCylinder n r₀ M, C.fromCoord y ∈ Ω ↔ C₀.fromCoord y ∈ Ω₀)
    (h2 : ∀ y ∈ boundaryCylinder n r₀ M,
      C.fromCoord y ∈ frontier Ω ↔ C₀.fromCoord y ∈ frontier Ω₀) :
    C.MatchesCylinder r₀ M Ω := by
  rw [BoundaryGraphChart.matchesCylinder_iff] at hmatch ⊢
  refine ⟨Set.ext fun y ↦ ?_, Set.ext fun y ↦ ?_⟩ <;>
    simp only [mem_inter_iff, C.mem_image_toCoord, mem_ofPred_eq]
  · have hS := Set.ext_iff.mp hmatch.1 y
    simp only [mem_inter_iff, C₀.mem_image_toCoord, mem_ofPred_eq] at hS
    exact ⟨fun ⟨h, c⟩ ↦ ⟨c, hprof ▸ (hS.mp ⟨(h1 y c).mp h, hsub c⟩).2⟩,
      fun ⟨c, p⟩ ↦ ⟨(h1 y c).mpr (hS.mpr ⟨hsub c, hprof ▸ p⟩).1, c⟩⟩
  · have hS := Set.ext_iff.mp hmatch.2 y
    simp only [mem_inter_iff, C₀.mem_image_toCoord, mem_ofPred_eq] at hS
    exact ⟨fun ⟨h, c⟩ ↦ ⟨c, hprof ▸ (hS.mp ⟨(h2 y c).mp h, hsub c⟩).2⟩,
      fun ⟨c, p⟩ ↦ ⟨(h2 y c).mpr (hS.mpr ⟨hsub c, hprof ▸ p⟩).1, c⟩⟩

/-- Hypothesis-sharpness counterexample for interior Neumann rigidity under standard Lean axioms:
on the disconnected bounded `C^{1,α}` domain `Ω = B(0, 1) ∪ B(4 e₀, 1) ⊆ ℝⁿ` (`n ≥ 3`,
`0 < α < 1`), there exists `u ∈ C^{1,α}_{harm}(\overline{Ω})` with `ν_Ω · ∇u = 0` on `∂Ω` and
zero interior gradient energy that is nonconstant across `Ω`. -/
theorem exists_zeroNormalDeriv_nonconstant_on_disconnected_domains {n : ℕ} {α : ℝ≥0}
    (hn : 3 ≤ n) (hα₀ : 0 < (α : ℝ)) (hα₁ : (α : ℝ) < 1) :
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1 ∪ ball ((4 : ℝ) • e₀) 1
    ∃ (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω)
      (u : HarmonicClosureC1Holder α Ω),
      ¬ IsPreconnected Ω ∧ HarmonicClosureC1Holder.normalDerivCLM hΩ u = 0 ∧
      ((∫ x in Ω, by classical exact if hx : x ∈ Ω then
        ⟪InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩),
         InnerProductSpace.toDualSymmL (u.gradHolder ⟨x, subset_closure hx⟩)⟫_ℝ
      else (0 : ℝ)) = (0 : ℝ)) ∧
      ∃ z₁ z₂ : closure Ω, u z₁ ≠ u z₂ := by
  intro e₀ Ω
  let c₁ : EuclideanSpace ℝ (Fin n) := (4 : ℝ) • e₀
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 1
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball c₁ 1
  have hc₁ : ‖c₁‖ = 4 := by rw [norm_smul, Real.norm_of_nonneg (by positivity)]; simp [e₀]
  have hB₀_norm : ∀ x ∈ closure B₀, ‖x‖ ≤ 1 := fun _ hx ↦
    mem_closedBall_zero_iff.mp ((closure_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero).symm ▸ hx)
  have hB₁_norm : ∀ x ∈ closure B₁, 3 ≤ ‖x‖ := fun x hx ↦ by
    have hx1 : ‖x - c₁‖ ≤ 1 := mem_closedBall_iff_norm.mp ((closure_ball c₁ one_ne_zero).symm ▸ hx)
    have h4 := norm_sub_le x (x - c₁); rw [sub_sub_cancel, hc₁] at h4; linarith
  have hdisj_cl : Disjoint (closure B₀) (closure B₁) :=
    disjoint_left.mpr fun x h0 h1 ↦ by linarith [hB₀_norm x h0, hB₁_norm x h1]
  have hfr_Ω : frontier Ω = frontier B₀ ∪ frontier B₁ := by
    refine Subset.antisymm ((frontier_union_subset _ _).trans (union_subset
      (inter_subset_left.trans subset_union_left)
      (inter_subset_right.trans subset_union_right))) ?_
    rintro x (hx | hx) <;> refine ⟨closure_mono (by first | exact subset_union_left |
        exact subset_union_right) (frontier_subset_closure hx), ?_⟩ <;>
      rw [(isOpen_ball.union isOpen_ball).interior_eq] <;> rintro (h0 | h1)
    · exact hx.2 (by rwa [isOpen_ball.interior_eq])
    · exact hdisj_cl.le_bot ⟨frontier_subset_closure hx, subset_closure h1⟩
    · exact hdisj_cl.le_bot ⟨subset_closure h0, frontier_subset_closure hx⟩
    · exact hx.2 (by rwa [isOpen_ball.interior_eq])
  obtain ⟨r₁, M₁, hB₀_ck⟩ := TauCeti.PDE.exists_hasCkHolderBoundary_ball
    (by omega : 2 ≤ n) le_rfl hα₀.le hα₁.le one_pos (0 : EuclideanSpace ℝ (Fin n))
  rcases hasCkHolderBoundary_iff.mp hB₀_ck with ⟨hn_pos, _, _, _, hr₁, hM₁, _, hcharts⟩
  let r₀ : ℝ := min r₁ (1 / (2 * M₁ + 3))
  have hr₀ : 0 < r₀ := lt_min hr₁ (by positivity)
  have hr₀_r₁ : r₀ ≤ r₁ := min_le_left _ _
  have hr₀_bd : (2 * M₁ + 3) * r₀ ≤ 1 := by
    have hpos : 0 < 2 * M₁ + 3 := by positivity
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le).trans_eq
      (mul_one_div_cancel hpos.ne')
  have hcyl_sub : boundaryCylinder n r₀ M₁ ⊆ boundaryCylinder n r₁ M₁ := fun _ hy ↦
    mem_boundaryCylinder.mpr ⟨(mem_boundaryCylinder.mp hy).1.trans_le hr₀_r₁,
      (mem_boundaryCylinder.mp hy).2.trans_le (mul_le_mul_of_nonneg_left hr₀_r₁ (by positivity))⟩
  have hcyl_norm : ∀ y ∈ boundaryCylinder n r₀ M₁, ‖y‖ < 1 := fun y hy ↦ by
    rcases mem_boundaryCylinder.mp hy with ⟨hy1, hy2⟩
    have hsq := norm_sq_euclideanSplitJoin hn_pos (tangentialCoord y) (verticalCoord y)
    rw [euclideanSplitJoin_tangentialCoord_verticalCoord] at hsq
    have h1 : ‖tangentialCoord y‖ ^ 2 < r₀ ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (tangentialCoord y)]) hy1
    have h2 : (verticalCoord y) ^ 2 < ((2 * M₁ + 2) * r₀) ^ 2 := (sq_abs (verticalCoord y)).symm ▸
      sq_lt_sq' (by linarith [abs_nonneg (verticalCoord y)]) hy2
    have h3 : ((2 * M₁ + 3) * r₀) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) hr₀_bd
    have h4 : 0 ≤ 2 * (2 * M₁ + 2) * r₀ ^ 2 := by positivity
    nlinarith [norm_nonneg y]
  have hΩ_ck : HasCkHolderBoundary 1 (α : ℝ) r₀ M₁ Ω := by
    refine hasCkHolderBoundary_iff.mpr
      ⟨hn_pos, le_rfl, hα₀.le, hα₁.le, hr₀, hM₁, isOpen_ball.union isOpen_ball, fun z hz ↦ ?_⟩
    rcases (hfr_Ω ▸ hz) with hz0 | hz1
    · obtain ⟨C, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts z hz0
      have hmiss : ∀ y ∈ boundaryCylinder n r₀ M₁, C.fromCoord y ∉ closure B₁ := fun y hy hcl ↦ by
        have htri := (norm_add_le z (C.rotation.symm y)).trans_eq (by rw [C.rotation.symm.norm_map])
        have hlt : ‖C.fromCoord y‖ < 2 := by
          rw [BoundaryGraphChart.fromCoord_apply, hcent]
          linarith [hB₀_norm z (frontier_subset_closure hz0), hcyl_norm y hy]
        linarith [hB₁_norm _ hcl]
      exact ⟨C, hcent, h0, hcd, hbd, hhold,
        matchesCylinder_of_local_equiv Ω B₀ C C rfl hcyl_sub hmatch
          (fun y hy ↦ ⟨fun h ↦ h.elim id (fun h1 ↦ absurd (subset_closure h1) (hmiss y hy)),
            Or.inl⟩) (fun y hy ↦ ⟨fun h ↦ (hfr_Ω ▸ h).elim id
            (fun h1 ↦ absurd (frontier_subset_closure h1) (hmiss y hy)), fun h ↦ hfr_Ω ▸ Or.inl h⟩)⟩
    · have hw0 : z - c₁ ∈ frontier B₀ := by
        rw [frontier_ball _ one_ne_zero, mem_sphere, dist_eq_norm] at hz1
        simpa [B₀, frontier_ball _ one_ne_zero, mem_sphere, dist_zero_right] using hz1
      obtain ⟨C₀, hcent, h0, hcd, hbd, hhold, hmatch⟩ := hcharts (z - c₁) hw0
      let C₁ : BoundaryGraphChart n := ⟨z, C₀.rotation, C₀.profile⟩
      have hfrom y : C₁.fromCoord y = C₀.fromCoord y + c₁ := by
        simp only [BoundaryGraphChart.fromCoord_apply, C₁, hcent]; abel
      have hmiss : ∀ y ∈ boundaryCylinder n r₀ M₁, C₁.fromCoord y ∉ closure B₀ := fun y hy hcl ↦ by
        have htri := (norm_add_le (z - c₁) (C₀.rotation.symm y)).trans_eq
          (by rw [C₀.rotation.symm.norm_map])
        have hlt : ‖C₀.fromCoord y‖ < 2 := by
          rw [BoundaryGraphChart.fromCoord_apply, hcent]
          linarith [hB₀_norm _ (frontier_subset_closure hw0), hcyl_norm y hy]
        have h4 := norm_sub_le (C₁.fromCoord y) (C₀.fromCoord y)
        rw [show C₁.fromCoord y - C₀.fromCoord y = c₁ by rw [hfrom]; abel_nf, hc₁] at h4
        linarith [hB₀_norm _ hcl]
      have hmemB₁ y : C₁.fromCoord y ∈ B₁ ↔ C₀.fromCoord y ∈ B₀ := by
        simp only [B₁, B₀, mem_ball, dist_eq_norm, hfrom, add_sub_cancel_right, sub_zero]
      have hmemfrB₁ y : C₁.fromCoord y ∈ frontier B₁ ↔ C₀.fromCoord y ∈ frontier B₀ := by
        simp only [B₁, B₀, frontier_ball _ one_ne_zero, mem_sphere, dist_eq_norm,
          hfrom, add_sub_cancel_right, sub_zero]
      exact ⟨C₁, rfl, h0, hcd, hbd, hhold,
        matchesCylinder_of_local_equiv Ω B₀ C₁ C₀ rfl hcyl_sub hmatch
          (fun y hy ↦ ⟨fun h ↦ h.elim (fun h0 ↦ absurd (subset_closure h0) (hmiss y hy))
            (hmemB₁ y).mp, fun h ↦ Or.inr ((hmemB₁ y).mpr h)⟩)
          (fun y hy ↦ ⟨fun h ↦ (hfr_Ω ▸ h).elim (fun h0 ↦ absurd (frontier_subset_closure h0)
            (hmiss y hy)) (hmemfrB₁ y).mp, fun h ↦ hfr_Ω ▸ Or.inr ((hmemfrB₁ y).mpr h)⟩)⟩
  have hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (α : ℝ) Ω :=
    TauCeti.PDE.isBoundedCkHolderDomain_iff.mpr ⟨by omega, isBounded_ball.union isBounded_ball,
      ⟨0, Or.inl (mem_ball_self one_pos)⟩, r₀, M₁, hΩ_ck⟩
  have hnot_conn : ¬ IsPreconnected Ω := fun hconn ↦ by
    obtain ⟨_, _, hx0, hx1⟩ := hconn B₀ B₁ isOpen_ball isOpen_ball subset_rfl
      ⟨0, Or.inl (mem_ball_self one_pos), mem_ball_self one_pos⟩
      ⟨c₁, Or.inr (mem_ball_self one_pos), mem_ball_self one_pos⟩
    exact hdisj_cl.le_bot ⟨subset_closure hx0, subset_closure hx1⟩
  have hclΩ : closure Ω = closure B₀ ∪ closure B₁ := by
    simp only [Ω, B₀, B₁, c₁, closure_union]
  let f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ by classical exact if x ∈ ball c₁ 2 then 1 else 0
  have hf_loc0 : ∀ x ∈ closure B₀, f =ᶠ[𝓝 x] 0 := fun x hx ↦
    Filter.eventuallyEq_of_mem (ball_mem_nhds x one_pos) fun y hy ↦ by
      have hnot : y ∉ ball c₁ 2 := fun hm ↦ by
        have h4 := norm_sub_le y (y - c₁); rw [sub_sub_cancel, hc₁] at h4
        have htri := norm_add_le (y - x) x; rw [sub_add_cancel] at htri
        rw [mem_ball, dist_eq_norm] at hy hm; linarith [hB₀_norm x hx]
      dsimp only [f]; classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have hf_loc1 : ∀ x ∈ closure B₁, f =ᶠ[𝓝 x] 1 := fun x hx ↦ by
    have hmem : x ∈ ball c₁ 2 := mem_ball.mpr
      ((mem_closedBall.mp ((closure_ball c₁ one_ne_zero).symm ▸ hx)).trans_lt (by norm_num))
    exact Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hmem)
      fun y hy ↦ by dsimp only [f]; classical exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
  have hf_deriv : ∀ x ∈ closure Ω, HasFDerivAt f 0 x := fun x hx ↦ by
    rcases hclΩ ▸ hx with hx0 | hx1
    · exact (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq (hf_loc0 x hx0)
    · exact (hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x).congr_of_eventuallyEq (hf_loc1 x hx1)
  have hf₀ : ∀ x ∈ closure Ω, ‖f x‖ ≤ (1 : ℝ≥0) := fun x _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf₁ : ∀ x ∈ closure Ω, ‖fderiv ℝ f x‖ ≤ (0 : ℝ≥0) := fun x hx ↦ by
    rw [(hf_deriv x hx).fderiv, norm_zero]; rfl
  have hsep_cl : ∀ a ∈ closure B₀, ∀ b ∈ closure B₁, (1 : ℝ) ≤ dist a b := fun a ha b hb ↦ by
    have h1 := norm_add_le (a + (b - a)) (c₁ - b); have h2 := norm_add_le a (b - a)
    rw [show a + (b - a) + (c₁ - b) = c₁ by abel, hc₁, norm_sub_rev c₁ b] at h1
    have hdist : ‖b - a‖ = dist a b := by rw [dist_comm, dist_eq_norm]
    linarith [hB₀_norm a ha, mem_closedBall_iff_norm.mp ((closure_ball c₁ one_ne_zero).symm ▸ hb)]
  have hLip₀ : LipschitzOnWith 1 f (closure Ω) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [NNReal.coe_one, one_mul, hclΩ] at *
      rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
      · simp [(hf_loc0 x hx0).eq_of_nhds, (hf_loc0 y hy0).eq_of_nhds]
      · rw [(hf_loc0 x hx0).eq_of_nhds, (hf_loc1 y hy1).eq_of_nhds]
        simpa using hsep_cl x hx0 y hy1
      · rw [(hf_loc1 x hx1).eq_of_nhds, (hf_loc0 y hy0).eq_of_nhds]
        simpa [dist_comm x y] using hsep_cl y hy0 x hx1
      · simp [(hf_loc1 x hx1).eq_of_nhds, (hf_loc1 y hy1).eq_of_nhds]
  have hLip₁ : LipschitzOnWith 0 (fderiv ℝ f) (closure Ω) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
      rw [(hf_deriv x hx).fderiv, (hf_deriv y hy).fderiv, dist_self]; positivity
  let u₀ : ClosureC1Holder α Ω ℝ := ClosureC1Holder.ofLipschitzFDeriv hα₁.le f hf₀ hf₁ hLip₀ hLip₁
    fun x hx ↦ by
      have hd := hf_deriv x (subset_closure (interior_subset hx)); rw [← hd.fderiv] at hd; exact hd
  have hu_harm : HarmonicOnNhd u₀.extZero (interior Ω) := fun x hx ↦ by
    have hxΩ : x ∈ Ω := hΩ.isOpen.interior_eq ▸ hx
    have hev1 : u₀.extZero =ᶠ[𝓝 x] f := Filter.eventuallyEq_of_mem (hΩ.isOpen.mem_nhds hxΩ)
      fun y hy ↦ by rw [u₀.extZero_of_mem (subset_closure hy),
        ClosureC1Holder.ofLipschitzFDeriv_apply hΩ.isOpen]
    have hev2 : f =ᶠ[𝓝 x] fun _ ↦ f x := by
      rcases hclΩ ▸ subset_closure hxΩ with hx0 | hx1
      · exact (hf_loc0 x hx0).mono fun y hy ↦ by rw [hy, (hf_loc0 x hx0).eq_of_nhds]; rfl
      · exact (hf_loc1 x hx1).mono fun y hy ↦ by rw [hy, (hf_loc1 x hx1).eq_of_nhds]; rfl
    exact (harmonicAt_congr_nhds (hev1.trans hev2)).mpr (harmonicAt_const (f x))
  let u : HarmonicClosureC1Holder α Ω := HarmonicClosureC1Holder.mkOfHarmonic u₀ hu_harm
  have hu_grad : ∀ z : closure Ω, u.gradHolder z = 0 := fun z ↦ by
    dsimp only [u, u₀]; rw [HarmonicClosureC1Holder.gradHolder_mkOfHarmonic,
      ClosureC1Holder.gradHolder_ofLipschitzFDeriv_apply hΩ.isOpen,
      (hf_deriv z.val z.property).fderiv]
  have hu_nd : HarmonicClosureC1Holder.normalDerivCLM hΩ u = 0 := by
    apply TauCeti.HolderSpace.ext; intro z
    rw [HarmonicClosureC1Holder.normalDerivCLM_apply, hu_grad,
      TauCeti.HolderSpace.zero_apply, zero_apply]
  refine ⟨hΩ, u, hnot_conn, hu_nd, setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      classical rw [dite_eq_left hx, hu_grad, map_zero, inner_zero_left],
    ⟨0, subset_closure (Or.inl (mem_ball_self one_pos))⟩,
    ⟨c₁, subset_closure (Or.inr (mem_ball_self one_pos))⟩, by
      simp [u, u₀, HarmonicClosureC1Holder.mkOfHarmonic_apply,
        ClosureC1Holder.ofLipschitzFDeriv_apply hΩ.isOpen,
        (hf_loc0 0 (subset_closure (mem_ball_self one_pos))).eq_of_nhds,
        (hf_loc1 c₁ (subset_closure (mem_ball_self one_pos))).eq_of_nhds]⟩

end StandardAxiomWitnesses

end HolderPotential

end

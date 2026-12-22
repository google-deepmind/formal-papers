module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.BoundaryChart
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.GaussGreen
public import PaperLib.Analysis.LipschitzMaxwellRegularity.DomainGeometry.Slobodeckij
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Geometry.Euclidean.Volume.Measure

/-!
# Interface Cavities, Piecewise Materials, Local Partitions, Right Hexahedra, and Fractional Jets

This module develops the (under standard Lean axioms) geometric, material, transmission-solution,
local-interface,
right-hexahedron, and fractional Sobolev jet layer for three-dimensional Lipschitz Maxwell
regularity:

* Two-subdomain interface cavity bundles `MaxwellInterfaceGeometry` with partition predicate
  `IsMaxwellInterfaceGeometry`, piecewise electromagnetic material parameters
  `PiecewiseMaterialParams` with admissibility `IsAdmissibleMaterialParams` and profiles
  `muProfile`, `invMuProfile`, `epsProfile`, and concentric-ball witnesses
  `concentricBallInterfaceGeometry`.
* Weak $\varepsilon$-elliptic interface transmission solutions `IsWeakEpsTransmissionSolution`
  with smooth-bump positive and constant-source negative witnesses.
* Local interface partitions `LocalInterfacePartition`, predicate `IsLocalInterfacePartition`,
  canonical embedding `MaxwellInterfaceGeometry.toLocalInterfacePartition`, equatorial half-ball
  witness `unitBallEquatorialPartition`, bounded piecewise-$C^{0,1}$ and uniformly elliptic matrix
  predicates `IsBoundedPiecewiseLipschitzMatrix` and `IsPiecewiseLipschitzEllipticMatrix`,
  anisotropic local transmission solutions `IsLocalMatrixTransmissionSolution`, and variational
  flux divergence--jump relations `HasLocalFluxDivJump`.
* Open axis-aligned boxes `rightHexahedronBox3`, rigid right hexahedra `IsRightHexahedron3` with
  openness, nonemptiness, convexity, boundedness, and half-space obstruction, and complex
  fractional Sobolev $(m + \sigma)$-jets `HasComplexFractionalSobolevJetOn` with seminorm
  `complexFractionalJetSeminormSqOn`, norm `complexFractionalSobolevNormOn`, and ball/whole-space
  witnesses.

## Main declarations

* `MeasureTheory.MaxwellInterfaceGeometry`, `MeasureTheory.IsMaxwellInterfaceGeometry`,
  `MeasureTheory.PiecewiseMaterialParams`, `MeasureTheory.IsAdmissibleMaterialParams`,
  `MeasureTheory.PiecewiseMaterialParams.muProfile`,
  `MeasureTheory.PiecewiseMaterialParams.invMuProfile`,
  `MeasureTheory.PiecewiseMaterialParams.epsProfile`,
  `MeasureTheory.concentricBallInterfaceGeometry`,
  `MeasureTheory.isMaxwellInterfaceGeometry_concentricBalls`,
  `MeasureTheory.not_isMaxwellInterfaceGeometry_concentricBalls_of_le`.
* `MeasureTheory.IsWeakEpsTransmissionSolution`,
  `MeasureTheory.exists_not_ae_zero_isWeakEpsTransmissionSolution`,
  `MeasureTheory.not_isWeakEpsTransmissionSolution_zero_const_one`.
* `MeasureTheory.LocalInterfacePartition`, `MeasureTheory.IsLocalInterfacePartition`,
  `MeasureTheory.MaxwellInterfaceGeometry.toLocalInterfacePartition`,
  `MeasureTheory.IsMaxwellInterfaceGeometry.isLocalInterfacePartition`,
  `MeasureTheory.unitBallEquatorialPartition`,
  `MeasureTheory.pos_interfaceMeasure_unitBallEquatorialPartition`,
  `MeasureTheory.isLocalInterfacePartition_unitBallEquatorialPartition`,
  `MeasureTheory.IsBoundedPiecewiseLipschitzMatrix`,
  `MeasureTheory.IsPiecewiseLipschitzEllipticMatrix`,
  `MeasureTheory.IsLocalMatrixTransmissionSolution`, `MeasureTheory.HasLocalFluxDivJump`.
* `MeasureTheory.rightHexahedronBox3`, `MeasureTheory.IsRightHexahedron3`,
  `MeasureTheory.isRightHexahedron3_rightHexahedronBox3`,
  `MeasureTheory.not_isRightHexahedron3_upperHalfSpace`,
  `MeasureTheory.complexFractionalJetSeminormSqOn`,
  `MeasureTheory.complexFractionalSobolevNormOn`,
  `MeasureTheory.HasComplexFractionalSobolevJetOn`,
  `MeasureTheory.exists_not_ae_zero_hasComplexFractionalSobolevJetOn_ball`,
  `MeasureTheory.not_hasComplexFractionalSobolevJetOn_const_one_univ`.
-/

@[expose] public section

namespace MeasureTheory

open Filter Metric Set
open scoped ContDiff ENNReal InnerProductSpace Matrix

section InterfaceGeometryAndMaterials

/-- Two-subdomain Maxwell interface cavity bundle $G = (\Omega, \Omega_1, \Omega_2, \Gamma, \Sigma,
D_1)$ in $\mathbb{R}^3$ packaging the cavity, subdomains, interface, outer boundary, and
Gauss--Green bundle on $\Omega_1$. -/
@[ext] structure MaxwellInterfaceGeometry where
  /-- Ambient cavity domain $\Omega \subseteq \mathbb{R}^3$. -/
  cavity : Set Euclid3
  /-- Inner inclusion subdomain $\Omega_1 \subseteq \Omega$. -/
  innerSubdomain : Set Euclid3
  /-- Outer annular/complement subdomain $\Omega_2 \subseteq \Omega$. -/
  outerSubdomain : Set Euclid3
  /-- Internal material interface $\Gamma \subseteq \Omega$. -/
  interfaceSet : Set Euclid3
  /-- Outer cavity boundary $\Sigma = \partial\Omega$. -/
  outerBoundary : Set Euclid3
  /-- Gauss--Green boundary bundle on $\Omega_1$. -/
  innerGaussDomain : GaussGreenBundle 3

/-- Two-subdomain Maxwell interface geometry predicate: $\Omega$ is a nonempty bounded Lipschitz
domain with $\Sigma = \partial\Omega$, $\Omega_1$ and $\Omega_2$ are nonempty with
$\overline{\Omega_1} \subseteq \Omega$, $\Gamma = \partial\Omega_1$, $\Omega_2 = \Omega \setminus
\overline{\Omega_1}$, $\Omega_1$ has uniformly $C^{2,0}$ boundary, and `innerGaussDomain` is a
Gauss--Green boundary domain structure for $\Omega_1$. -/
def IsMaxwellInterfaceGeometry (G : MaxwellInterfaceGeometry) : Prop :=
  IsBoundedLipschitzDomain G.cavity ∧ G.cavity.Nonempty ∧
  G.outerBoundary = frontier G.cavity ∧ G.innerSubdomain.Nonempty ∧
  G.outerSubdomain.Nonempty ∧ closure G.innerSubdomain ⊆ G.cavity ∧
  G.interfaceSet = frontier G.innerSubdomain ∧
  G.outerSubdomain = G.cavity \ closure G.innerSubdomain ∧
  (∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M G.innerSubdomain) ∧
  IsGaussGreenBoundaryDomain G.innerSubdomain G.innerGaussDomain

/-- Unfolding characterization of `IsMaxwellInterfaceGeometry`. -/
@[simp, grind =] lemma isMaxwellInterfaceGeometry_iff {G : MaxwellInterfaceGeometry} :
    IsMaxwellInterfaceGeometry G ↔
      IsBoundedLipschitzDomain G.cavity ∧ G.cavity.Nonempty ∧
      G.outerBoundary = frontier G.cavity ∧ G.innerSubdomain.Nonempty ∧
      G.outerSubdomain.Nonempty ∧ closure G.innerSubdomain ⊆ G.cavity ∧
      G.interfaceSet = frontier G.innerSubdomain ∧
      G.outerSubdomain = G.cavity \ closure G.innerSubdomain ∧
      (∃ r₀ M : ℝ, HasCkHolderBoundary 2 0 r₀ M G.innerSubdomain) ∧
      IsGaussGreenBoundaryDomain G.innerSubdomain G.innerGaussDomain := Iff.rfl

/-- Partition identity $\Omega_1 \cup \Gamma \cup \Omega_2 = \Omega$. -/
theorem IsMaxwellInterfaceGeometry.union_eq_cavity {G : MaxwellInterfaceGeometry}
    (hG : IsMaxwellInterfaceGeometry G) :
    G.innerSubdomain ∪ G.interfaceSet ∪ G.outerSubdomain = G.cavity := by
  rcases hG with ⟨_, _, _, _, _, hcl, hint, hout, ⟨_, _, hC2⟩, _⟩
  have hcl_eq : G.innerSubdomain ∪ G.interfaceSet = closure G.innerSubdomain := by
    rw [hint, hC2.isOpen.frontier_eq]; exact union_sdiff_cancel subset_closure
  rw [hcl_eq, hout]; exact union_sdiff_cancel hcl

/-- Disjointness of $\Omega_1$ and $\Gamma$ in a Maxwell interface geometry. -/
theorem IsMaxwellInterfaceGeometry.disjoint_inner_interface {G : MaxwellInterfaceGeometry}
    (hG : IsMaxwellInterfaceGeometry G) : Disjoint G.innerSubdomain G.interfaceSet := by
  rcases hG with ⟨_, _, _, _, _, _, hint, _, ⟨_, _, hC2⟩, _⟩
  rw [hint, hC2.isOpen.frontier_eq]; exact disjoint_sdiff_self_right

/-- Disjointness of $\Omega_1$ and $\Omega_2$ in a Maxwell interface geometry. -/
theorem IsMaxwellInterfaceGeometry.disjoint_inner_outer {G : MaxwellInterfaceGeometry}
    (hG : IsMaxwellInterfaceGeometry G) : Disjoint G.innerSubdomain G.outerSubdomain := by
  rw [hG.2.2.2.2.2.2.2.1]; exact disjoint_sdiff_right.mono_left subset_closure

/-- Disjointness of $\Gamma$ and $\Omega_2$ in a Maxwell interface geometry. -/
theorem IsMaxwellInterfaceGeometry.disjoint_interface_outer {G : MaxwellInterfaceGeometry}
    (hG : IsMaxwellInterfaceGeometry G) : Disjoint G.interfaceSet G.outerSubdomain := by
  rw [hG.2.2.2.2.2.2.1, hG.2.2.2.2.2.2.2.1]
  exact disjoint_sdiff_right.mono_left frontier_subset_closure

/-- Piecewise constant electromagnetic material parameters $(\mu_1, \mu_2, \varepsilon_1,
\varepsilon_2, k)$ on a two-subdomain Maxwell interface cavity. -/
@[ext] structure PiecewiseMaterialParams where
  /-- Relative magnetic permeability $\mu_1$ in $\Omega_1$. -/
  mu1 : ℝ
  /-- Relative magnetic permeability $\mu_2$ in $\Omega_2$. -/
  mu2 : ℝ
  /-- Relative electric permittivity $\varepsilon_1$ in $\Omega_1$. -/
  eps1 : ℝ
  /-- Relative electric permittivity $\varepsilon_2$ in $\Omega_2$. -/
  eps2 : ℝ
  /-- Vacuum wavenumber $k$. -/
  wavenumber : ℝ

/-- Admissibility predicate for `PiecewiseMaterialParams`: $\mu_1, \mu_2, \varepsilon_1,
\varepsilon_2, k > 0$. -/
def IsAdmissibleMaterialParams (P : PiecewiseMaterialParams) : Prop :=
  0 < P.mu1 ∧ 0 < P.mu2 ∧ 0 < P.eps1 ∧ 0 < P.eps2 ∧ 0 < P.wavenumber

/-- Unfolding characterization of `IsAdmissibleMaterialParams`. -/
@[simp, grind =] lemma isAdmissibleMaterialParams_iff {P : PiecewiseMaterialParams} :
    IsAdmissibleMaterialParams P ↔
      0 < P.mu1 ∧ 0 < P.mu2 ∧ 0 < P.eps1 ∧ 0 < P.eps2 ∧ 0 < P.wavenumber := Iff.rfl

/-- Piecewise permeability profile $\mu_{P, G}(x) = \mu_1 \mathbf{1}_{\Omega_1}(x) +
\mu_2 \mathbf{1}_{\Omega_1^{\mathrm{c}}}(x)$ on $\mathbb{R}^3$. -/
noncomputable def PiecewiseMaterialParams.muProfile (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) : ℝ := by
  classical exact if x ∈ G.innerSubdomain then P.mu1 else P.mu2

/-- Piecewise reciprocal permeability profile $\mu_{P, G}(x)^{-1}$ on $\mathbb{R}^3$. -/
noncomputable def PiecewiseMaterialParams.invMuProfile (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) : ℝ := (P.muProfile G x)⁻¹

/-- Piecewise permittivity profile $\varepsilon_{P, G}(x) = \varepsilon_1 \mathbf{1}_{\Omega_1}(x)
+ \varepsilon_2 \mathbf{1}_{\Omega_1^{\mathrm{c}}}(x)$ on $\mathbb{R}^3$. -/
noncomputable def PiecewiseMaterialParams.epsProfile (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) : ℝ := by
  classical exact if x ∈ G.innerSubdomain then P.eps1 else P.eps2

/-- Explicit branch formula for `PiecewiseMaterialParams.muProfile`. -/
lemma PiecewiseMaterialParams.muProfile_def (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) [Decidable (x ∈ G.innerSubdomain)] :
    P.muProfile G x = if x ∈ G.innerSubdomain then P.mu1 else P.mu2 := by
  by_cases hx : x ∈ G.innerSubdomain <;> simp [PiecewiseMaterialParams.muProfile, hx]

/-- Explicit reciprocal formula for `PiecewiseMaterialParams.invMuProfile`. -/
lemma PiecewiseMaterialParams.invMuProfile_def (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) : P.invMuProfile G x = (P.muProfile G x)⁻¹ := rfl

/-- Explicit branch formula for `PiecewiseMaterialParams.epsProfile`. -/
lemma PiecewiseMaterialParams.epsProfile_def (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) [Decidable (x ∈ G.innerSubdomain)] :
    P.epsProfile G x = if x ∈ G.innerSubdomain then P.eps1 else P.eps2 := by
  by_cases hx : x ∈ G.innerSubdomain <;> simp [PiecewiseMaterialParams.epsProfile, hx]

/-- Evaluation of `PiecewiseMaterialParams.invMuProfile`. -/
@[simp, grind =] lemma PiecewiseMaterialParams.invMuProfile_apply (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) (x : Euclid3) : P.invMuProfile G x = (P.muProfile G x)⁻¹ := rfl

/-- Inner-subdomain evaluation of `PiecewiseMaterialParams.muProfile`. -/
@[simp, grind =] lemma PiecewiseMaterialParams.muProfile_of_mem_inner (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) {x : Euclid3} (hx : x ∈ G.innerSubdomain) :
    P.muProfile G x = P.mu1 := by classical simp [PiecewiseMaterialParams.muProfile, hx]

/-- Exterior evaluation of `PiecewiseMaterialParams.muProfile`. -/
@[simp, grind =] lemma PiecewiseMaterialParams.muProfile_of_notMem_inner
    (P : PiecewiseMaterialParams) (G : MaxwellInterfaceGeometry) {x : Euclid3}
    (hx : x ∉ G.innerSubdomain) : P.muProfile G x = P.mu2 := by
  classical simp [PiecewiseMaterialParams.muProfile, hx]

/-- Inner-subdomain evaluation of `PiecewiseMaterialParams.epsProfile`. -/
@[simp, grind =] lemma PiecewiseMaterialParams.epsProfile_of_mem_inner (P : PiecewiseMaterialParams)
    (G : MaxwellInterfaceGeometry) {x : Euclid3} (hx : x ∈ G.innerSubdomain) :
    P.epsProfile G x = P.eps1 := by classical simp [PiecewiseMaterialParams.epsProfile, hx]

/-- Exterior evaluation of `PiecewiseMaterialParams.epsProfile`. -/
@[simp, grind =] lemma PiecewiseMaterialParams.epsProfile_of_notMem_inner
    (P : PiecewiseMaterialParams) (G : MaxwellInterfaceGeometry) {x : Euclid3}
    (hx : x ∉ G.innerSubdomain) : P.epsProfile G x = P.eps2 := by
  classical simp [PiecewiseMaterialParams.epsProfile, hx]

/-- Lower bound $\min(\mu_1, \mu_2) \le \mu_{P, G}(x)$ on $\mathbb{R}^3$. -/
theorem min_le_muProfile (P : PiecewiseMaterialParams) (G : MaxwellInterfaceGeometry)
    (x : Euclid3) : min P.mu1 P.mu2 ≤ P.muProfile G x := by
  by_cases hx : x ∈ G.innerSubdomain
  · rw [P.muProfile_of_mem_inner G hx]; exact min_le_left _ _
  · rw [P.muProfile_of_notMem_inner G hx]; exact min_le_right _ _

/-- Upper bound $\mu_{P, G}(x) \le \max(\mu_1, \mu_2)$ on $\mathbb{R}^3$. -/
theorem muProfile_le_max (P : PiecewiseMaterialParams) (G : MaxwellInterfaceGeometry)
    (x : Euclid3) : P.muProfile G x ≤ max P.mu1 P.mu2 := by
  by_cases hx : x ∈ G.innerSubdomain
  · rw [P.muProfile_of_mem_inner G hx]; exact le_max_left _ _
  · rw [P.muProfile_of_notMem_inner G hx]; exact le_max_right _ _

/-- Lower bound $\max(\mu_1, \mu_2)^{-1} \le \mu_{P, G}(x)^{-1}$ for admissible parameters. -/
theorem IsAdmissibleMaterialParams.inv_max_le_invMuProfile {P : PiecewiseMaterialParams}
    (hP : IsAdmissibleMaterialParams P) (G : MaxwellInterfaceGeometry) (x : Euclid3) :
    (max P.mu1 P.mu2)⁻¹ ≤ P.invMuProfile G x := by
  rw [P.invMuProfile_apply]
  by_cases hx : x ∈ G.innerSubdomain
  · rw [P.muProfile_of_mem_inner G hx]; exact inv_anti₀ hP.1 (le_max_left _ _)
  · rw [P.muProfile_of_notMem_inner G hx]; exact inv_anti₀ hP.2.1 (le_max_right _ _)

/-- Upper bound $\mu_{P, G}(x)^{-1} \le \min(\mu_1, \mu_2)^{-1}$ for admissible parameters. -/
theorem IsAdmissibleMaterialParams.invMuProfile_le_inv_min {P : PiecewiseMaterialParams}
    (hP : IsAdmissibleMaterialParams P) (G : MaxwellInterfaceGeometry) (x : Euclid3) :
    P.invMuProfile G x ≤ (min P.mu1 P.mu2)⁻¹ := by
  rw [P.invMuProfile_apply]; exact inv_anti₀ (lt_min hP.1 hP.2.1) (min_le_muProfile P G x)

/-- Lower bound $\min(\varepsilon_1, \varepsilon_2) \le \varepsilon_{P, G}(x)$ on $\mathbb{R}^3$. -/
theorem min_le_epsProfile (P : PiecewiseMaterialParams) (G : MaxwellInterfaceGeometry)
    (x : Euclid3) : min P.eps1 P.eps2 ≤ P.epsProfile G x := by
  by_cases hx : x ∈ G.innerSubdomain
  · rw [P.epsProfile_of_mem_inner G hx]; exact min_le_left _ _
  · rw [P.epsProfile_of_notMem_inner G hx]; exact min_le_right _ _

/-- Upper bound $\varepsilon_{P, G}(x) \le \max(\varepsilon_1, \varepsilon_2)$ on $\mathbb{R}^3$. -/
theorem epsProfile_le_max (P : PiecewiseMaterialParams) (G : MaxwellInterfaceGeometry)
    (x : Euclid3) : P.epsProfile G x ≤ max P.eps1 P.eps2 := by
  by_cases hx : x ∈ G.innerSubdomain
  · rw [P.epsProfile_of_mem_inner G hx]; exact le_max_left _ _
  · rw [P.epsProfile_of_notMem_inner G hx]; exact le_max_right _ _

/-- Positive witness for `IsAdmissibleMaterialParams`. -/
theorem exists_isAdmissibleMaterialParams :
    ∃ P : PiecewiseMaterialParams, IsAdmissibleMaterialParams P := ⟨⟨1, 2, 1, 2, 1⟩, by simp⟩

/-- Negative witness for `IsAdmissibleMaterialParams` when $\mu_1 = 0$. -/
theorem not_isAdmissibleMaterialParams_zero_mu1 :
    ¬ IsAdmissibleMaterialParams ⟨0, 1, 1, 1, 1⟩ := by simp

/-- Concentric-ball interface bundle with inner ball $B(0, r_1)$ and outer cavity $B(0, r_2)$. -/
noncomputable def concentricBallInterfaceGeometry (r₁ r₂ : ℝ) : MaxwellInterfaceGeometry where
  cavity := ball 0 r₂
  innerSubdomain := ball 0 r₁
  outerSubdomain := ball 0 r₂ \ closure (ball 0 r₁)
  interfaceSet := frontier (ball 0 r₁)
  outerBoundary := frontier (ball 0 r₂)
  innerGaussDomain := ballGaussGreenBundle3 0 r₁

/-- Explicit constructor formula for `concentricBallInterfaceGeometry`. -/
lemma concentricBallInterfaceGeometry_def (r₁ r₂ : ℝ) :
    concentricBallInterfaceGeometry r₁ r₂ =
      ⟨ball 0 r₂, ball 0 r₁, ball 0 r₂ \ closure (ball 0 r₁), frontier (ball 0 r₁),
        frontier (ball 0 r₂), ballGaussGreenBundle3 0 r₁⟩ := rfl

/-- Ambient cavity of `concentricBallInterfaceGeometry`. -/
@[simp, grind =] lemma concentricBallInterfaceGeometry_cavity (r₁ r₂ : ℝ) :
    (concentricBallInterfaceGeometry r₁ r₂).cavity = ball 0 r₂ := rfl

/-- Inner subdomain of `concentricBallInterfaceGeometry`. -/
@[simp, grind =] lemma concentricBallInterfaceGeometry_innerSubdomain (r₁ r₂ : ℝ) :
    (concentricBallInterfaceGeometry r₁ r₂).innerSubdomain = ball 0 r₁ := rfl

/-- Outer subdomain of `concentricBallInterfaceGeometry`. -/
@[simp, grind =] lemma concentricBallInterfaceGeometry_outerSubdomain (r₁ r₂ : ℝ) :
    (concentricBallInterfaceGeometry r₁ r₂).outerSubdomain = ball 0 r₂ \ closure (ball 0 r₁) := rfl

/-- Interface set of `concentricBallInterfaceGeometry`. -/
@[simp, grind =] lemma concentricBallInterfaceGeometry_interfaceSet (r₁ r₂ : ℝ) :
    (concentricBallInterfaceGeometry r₁ r₂).interfaceSet = frontier (ball 0 r₁) := rfl

/-- Outer boundary of `concentricBallInterfaceGeometry`. -/
@[simp, grind =] lemma concentricBallInterfaceGeometry_outerBoundary (r₁ r₂ : ℝ) :
    (concentricBallInterfaceGeometry r₁ r₂).outerBoundary = frontier (ball 0 r₂) := rfl

/-- Inner Gauss--Green bundle of `concentricBallInterfaceGeometry`. -/
@[simp, grind =] lemma concentricBallInterfaceGeometry_innerGaussDomain (r₁ r₂ : ℝ) :
    (concentricBallInterfaceGeometry r₁ r₂).innerGaussDomain = ballGaussGreenBundle3 0 r₁ := rfl

/-- Positive witness: `concentricBallInterfaceGeometry r₁ r₂` satisfies
`IsMaxwellInterfaceGeometry` whenever $0 < r_1 < r_2$. -/
theorem isMaxwellInterfaceGeometry_concentricBalls {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    IsMaxwellInterfaceGeometry (concentricBallInterfaceGeometry r₁ r₂) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hne_ann : (ball (0 : Euclid3) r₂ \ closure (ball 0 r₁)).Nonempty := by
    let p : Euclid3 := ((r₁ + r₂) / 2) • EuclideanSpace.single 0 1
    have hp_norm : ‖p‖ = (r₁ + r₂) / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith),
        PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, mul_one]
    refine ⟨p, by rw [mem_ball, dist_zero_right, hp_norm]; linarith,
      by rw [closure_ball 0 hr₁.ne', mem_closedBall, dist_zero_right, hp_norm]; linarith⟩
  refine ⟨isBoundedLipschitzDomain_ball3 0 hr₂, nonempty_ball.mpr hr₂, rfl, nonempty_ball.mpr hr₁,
    hne_ann, ?_, rfl, rfl, exists_hasCkHolderBoundary_ball3 (by omega) le_rfl zero_le_one hr₁ 0,
    isGaussGreenBoundaryDomain_ball3 0 hr₁⟩
  simp only [concentricBallInterfaceGeometry_innerSubdomain, concentricBallInterfaceGeometry_cavity]
  rw [closure_ball (0 : Euclid3) hr₁.ne']; exact closedBall_subset_ball hr₁₂

/-- Negative witness: `concentricBallInterfaceGeometry r₁ r₂` fails `IsMaxwellInterfaceGeometry`
whenever $r_2 \le r_1$. -/
theorem not_isMaxwellInterfaceGeometry_concentricBalls_of_le {r₁ r₂ : ℝ} (hle : r₂ ≤ r₁) :
    ¬ IsMaxwellInterfaceGeometry (concentricBallInterfaceGeometry r₁ r₂) := by
  rintro ⟨_, _, _, _, ⟨x, hx_in, hx_out⟩, -⟩
  exact hx_out (subset_closure (ball_subset_ball hle hx_in))

end InterfaceGeometryAndMaterials

section WeakEpsTransmission

/-- Weak $\varepsilon$-elliptic interface transmission solution $(\varphi, D\varphi)$ on $(G, P)$
with source $f$ and interface flux jump $\eta_\Gamma$. -/
def IsWeakEpsTransmissionSolution (G : MaxwellInterfaceGeometry) (P : PiecewiseMaterialParams)
    (f η_Γ φ : Euclid3 → ℂ) (Dφ : Euclid3 → Vec3C) : Prop :=
  MemComplexSobolevH01On G.cavity φ ∧ HasWeakGradScalarOn G.cavity φ Dφ ∧
  MemLp φ 2 (volume.restrict G.cavity) ∧ MemLp Dφ 2 (volume.restrict G.cavity) ∧
  IntegrableOn η_Γ G.interfaceSet G.innerGaussDomain.boundaryMeasure ∧
  ∀ ψ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn G.cavity ψ →
    ∫ x in G.cavity, ⟪(P.epsProfile G x : ℂ) • Dφ x, classicalGradScalar3C ψ x⟫_ℂ =
      (∫ x in G.cavity, star (f x) * ψ x) +
        ∫ x in G.interfaceSet, star (η_Γ x) * ψ x ∂G.innerGaussDomain.boundaryMeasure

/-- Unfolding characterization of `IsWeakEpsTransmissionSolution`. -/
@[simp, grind =] lemma isWeakEpsTransmissionSolution_iff {G : MaxwellInterfaceGeometry}
    {P : PiecewiseMaterialParams} {f η_Γ φ : Euclid3 → ℂ} {Dφ : Euclid3 → Vec3C} :
    IsWeakEpsTransmissionSolution G P f η_Γ φ Dφ ↔
      MemComplexSobolevH01On G.cavity φ ∧ HasWeakGradScalarOn G.cavity φ Dφ ∧
      MemLp φ 2 (volume.restrict G.cavity) ∧ MemLp Dφ 2 (volume.restrict G.cavity) ∧
      IntegrableOn η_Γ G.interfaceSet G.innerGaussDomain.boundaryMeasure ∧
      ∀ ψ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn G.cavity ψ →
        ∫ x in G.cavity, ⟪(P.epsProfile G x : ℂ) • Dφ x, classicalGradScalar3C ψ x⟫_ℂ =
          (∫ x in G.cavity, star (f x) * ψ x) +
            ∫ x in G.interfaceSet, star (η_Γ x) * ψ x ∂G.innerGaussDomain.boundaryMeasure := Iff.rfl

private lemma not_ae_zero_laplacian_of_smoothBump {Ω : Set Euclid3} {χ : Euclid3 → ℝ}
    (hχ : IsSmoothCompactSupportedOn Ω χ)
    (hd_ne : ∀ k : Fin 3, ¬ (partialDerivReal k χ =ᵐ[volume.restrict Ω] 0))
    {κ : ℝ} (hκ : 0 < κ) :
    ¬ ((fun x ↦ -((κ * ∑ k : Fin 3,
        partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ)) =ᵐ[volume.restrict Ω] 0) := by
  intro hae
  have hint_sq (k : Fin 3) : IntegrableOn (fun x ↦ partialDerivReal k χ x ^ 2) Ω volume := by
    have hd := hχ.partialDerivReal k
    rw [funext fun x ↦ sq (partialDerivReal k χ x)]
    exact ((hd.2.1.continuous.mul hd.2.1.continuous).integrable_of_hasCompactSupport
      hd.1.mul_left).integrableOn
  have hint_dd (k : Fin 3) :
      IntegrableOn (fun x ↦ partialDerivReal k (partialDerivReal k χ) x * χ x) Ω volume :=
    (((contDiff_partialDerivReal k (contDiff_partialDerivReal k hχ.2.1)).continuous.mul
      hχ.2.1.continuous).integrable_of_hasCompactSupport hχ.1.mul_left).integrableOn
  have hibp_self : ∫ x in Ω, (∑ k : Fin 3, partialDerivReal k χ x ^ 2) =
      -∫ x in Ω, (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * χ x := by
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hint_sq k),
      integral_finsetSum Finset.univ (fun k _ ↦ hint_dd k), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [sq]
      exact eq_neg_of_add_eq_zero_right
        (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero k
          ((contDiff_partialDerivReal k hχ.2.1).of_le (by simp)) hχ)
  have hrhs0 :
      ∫ x in Ω, (∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x) * χ x = 0 :=
    integral_eq_zero_of_ae (hae.mono fun x hx ↦ by
      have hre := congrArg Complex.re hx
      simp only [Pi.zero_apply, Complex.neg_re, Complex.ofReal_re, Complex.zero_re,
        neg_eq_zero, mul_eq_zero] at hre
      dsimp only [Pi.zero_apply]; rw [hre.resolve_left hκ.ne', zero_mul])
  rw [hrhs0, neg_zero] at hibp_self
  have h0_sum : (fun x ↦ ∑ k : Fin 3, partialDerivReal k χ x ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integrable_finsetSum Finset.univ fun k _ ↦ hint_sq k)).mp hibp_self
  exact hd_ne 0 (h0_sum.mono fun x hx ↦ by
    have hle : partialDerivReal 0 χ x ^ 2 ≤ ∑ k : Fin 3, partialDerivReal k χ x ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin 3 ↦ partialDerivReal k χ x ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
    change (∑ k : Fin 3, partialDerivReal k χ x ^ 2) = 0 at hx; rw [hx] at hle
    exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))

private lemma setIntegral_partialDerivReal_mul_partialDerivComplex {Ω : Set Euclid3}
    {χ : Euclid3 → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) {ψ : Euclid3 → ℂ}
    (hψ : IsSmoothCompactComplexTestOn Ω ψ) (k : Fin 3) :
    ∫ x in Ω, (partialDerivReal k χ x : ℂ) * partialDerivComplex k ψ x =
      -∫ x in Ω, (partialDerivReal k (partialDerivReal k χ) x : ℂ) * ψ x := by
  let dχ := partialDerivReal k χ; let ddχ := partialDerivReal k dχ
  have hdχ_cd := contDiff_partialDerivReal k hχ_cd
  have hddχ_cd := contDiff_partialDerivReal k hdχ_cd
  have hψ_cd := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hibp_r := eq_neg_of_add_eq_zero_right
    (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero k
      (hdχ_cd.of_le (by simp)) hψ.1)
  have hibp_i := eq_neg_of_add_eq_zero_right
    (setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero k
      (hdχ_cd.of_le (by simp)) hψ.2)
  have hl_eq : (fun x ↦ (dχ x : ℂ) * partialDerivComplex k ψ x) = fun x ↦
      ((dχ x * partialDerivReal k (fun y ↦ (ψ y).re) x : ℝ) : ℂ) +
        Complex.I * ((dχ x * partialDerivReal k (fun y ↦ (ψ y).im) x : ℝ) : ℂ) := by
    ext x; rw [partialDerivComplex_eq_re_add_I_im hψ_cd k x]; push_cast; ring
  have hr_eq : (fun x ↦ (ddχ x : ℂ) * ψ x) = fun x ↦
      ((ddχ x * (ψ x).re : ℝ) : ℂ) + Complex.I * ((ddχ x * (ψ x).im : ℝ) : ℂ) := by
    ext x; nth_rw 1 [← Complex.re_add_im (ψ x)]; push_cast; ring
  have hint_prod {a b : Euclid3 → ℝ} (ha : ContDiff ℝ ∞ a) (hb : IsSmoothCompactSupportedOn Ω b) :
      IntegrableOn (fun x ↦ ((a x * b x : ℝ) : ℂ)) Ω volume :=
    ((Complex.continuous_ofReal.comp (ha.continuous.mul hb.2.1.continuous)
      ).integrable_of_hasCompactSupport (hb.1.mul_left.comp_left Complex.ofReal_zero)).integrableOn
  have ho (g : Euclid3 → ℝ) : (∫ x in Ω, (g x : ℂ)) = ((∫ x in Ω, g x : ℝ) : ℂ) := integral_ofReal
  rw [hl_eq, hr_eq,
    integral_add (hint_prod hdχ_cd (hψ.1.partialDerivReal k))
      ((hint_prod hdχ_cd (hψ.2.partialDerivReal k)).const_mul Complex.I),
    integral_add (hint_prod hddχ_cd hψ.1) ((hint_prod hddχ_cd hψ.2).const_mul Complex.I),
    integral_const_mul, integral_const_mul, ho, ho, ho, ho, hibp_r, hibp_i]; push_cast; ring

/-- Positive non-degenerate witness for `IsWeakEpsTransmissionSolution` on any cavity bundle `G`
with open nonempty cavity and uniform permittivity $\kappa > 0$. -/
theorem exists_not_ae_zero_isWeakEpsTransmissionSolution (G : MaxwellInterfaceGeometry)
    (hΩ : IsOpen G.cavity) (hne : G.cavity.Nonempty) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (f φ : Euclid3 → ℂ) (Dφ : Euclid3 → Vec3C),
      ¬ (φ =ᵐ[volume.restrict G.cavity] 0) ∧ ¬ (f =ᵐ[volume.restrict G.cavity] 0) ∧
      IsWeakEpsTransmissionSolution G ⟨1, 1, κ, κ, 1⟩ f 0 φ Dφ := by
  obtain ⟨χ, hχ, hχ_ne, hd_ne⟩ := exists_smoothBump_partialDeriv_not_ae_zero hΩ hne
  let φ : Euclid3 → ℂ := fun x ↦ (χ x : ℂ)
  let Dφ : Euclid3 → Vec3C := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ (partialDerivReal k χ x : ℂ)
  let f : Euclid3 → ℂ :=
    fun x ↦ -((κ * ∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ)
  have hP_eps : ∀ x, (⟨1, 1, κ, κ, 1⟩ : PiecewiseMaterialParams).epsProfile G x = κ := fun x ↦ by
    by_cases hx : x ∈ G.innerSubdomain <;> simp [hx]
  have hDφ_wd : HasWeakGradScalarOn G.cavity φ Dφ := fun k ↦ by
    have hwd := hasMultiIndexWeakDeriv_of_contDiff (Ω := G.cavity) (unitMultiIndex k) hχ.2.1
    rw [multiIndexPartialDeriv_unitMultiIndex] at hwd
    exact ⟨hwd.congr_ae (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_re _).symm))
        (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_re _).symm)),
      (hasMultiIndexWeakDeriv_zero_fun G.cavity (unitMultiIndex k)).congr_ae
        (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_im _).symm))
        (EventuallyEq.of_eq (funext fun _ ↦ (Complex.ofReal_im _).symm))⟩
  have hφ_lp : MemLp φ 2 (volume.restrict G.cavity) :=
    ((Complex.continuous_ofReal.comp hχ.2.1.continuous).memLp_of_hasCompactSupport
      (hχ.1.comp_left Complex.ofReal_zero)).restrict G.cavity
  have hDφ_lp : MemLp Dφ 2 (volume.restrict G.cavity) := by
    have hc : Continuous Dφ := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      Complex.continuous_ofReal.comp (contDiff_partialDerivReal k hχ.2.1).continuous)
    have hs : HasCompactSupport Dφ := HasCompactSupport.of_support_subset_isCompact hχ.1.isCompact
      fun x hx ↦ by
        rw [Function.mem_support] at hx; by_contra hnot; apply hx; ext k
        have hk0 : partialDerivReal k χ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hnot (tsupport_partialDerivReal_subset k χ hm)
        simp only [Dφ, PiLp.zero_apply, hk0, Complex.ofReal_zero]
    exact (hc.memLp_of_hasCompactSupport hs).restrict G.cavity
  have hφ_ne : ¬ (φ =ᵐ[volume.restrict G.cavity] 0) := fun hae ↦
    hχ_ne (hae.mono fun _ hx ↦ by simpa [φ] using congrArg Complex.re hx)
  refine ⟨f, φ, Dφ, hφ_ne, not_ae_zero_laplacian_of_smoothBump hχ hd_ne hκ,
    memComplexSobolevH01On_of_isSmoothCompactSupportedOn hΩ hχ, hDφ_wd, hφ_lp, hDφ_lp,
    integrableOn_zero, fun ψ hψ ↦ ?_⟩
  simp only [hP_eps, Pi.zero_apply, star_zero, zero_mul, integral_zero, add_zero]
  have hψ_cd := contDiff_of_isSmoothCompactComplexTestOn hψ
  have hψ_supp := hasCompactSupport_of_isSmoothCompactComplexTestOn hψ
  have hl_sum : (fun x ↦ ⟪(κ : ℂ) • Dφ x, classicalGradScalar3C ψ x⟫_ℂ) =
      fun x ↦ (κ : ℂ) * ∑ k : Fin 3, (partialDerivReal k χ x : ℂ) * partialDerivComplex k ψ x := by
    ext x; rw [PiLp.inner_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [Dφ, RCLike.inner_apply]; ring
  have hr_sum : (fun x ↦ star (f x) * ψ x) = fun x ↦
      (κ : ℂ) * ∑ k : Fin 3, -((partialDerivReal k (partialDerivReal k χ) x : ℂ) * ψ x) := by
    ext x
    have hf_s : star (f x) =
        -((κ * ∑ k : Fin 3, partialDerivReal k (partialDerivReal k χ) x : ℝ) : ℂ) := by simp [f]
    rw [hf_s]; push_cast
    rw [neg_mul, mul_assoc, ← mul_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hint_lhs (k : Fin 3) :
      IntegrableOn (fun x ↦ (partialDerivReal k χ x : ℂ) * partialDerivComplex k ψ x)
        G.cavity volume :=
    (((Complex.continuous_ofReal.comp (contDiff_partialDerivReal k hχ.2.1).continuous).mul
      (continuous_partialDerivComplex hψ_cd k)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDerivComplex hψ_supp k).mul_left).integrableOn
  have hint_rhs (k : Fin 3) :
      IntegrableOn (fun x ↦ -((partialDerivReal k (partialDerivReal k χ) x : ℂ) * ψ x))
        G.cavity volume :=
    ((((Complex.continuous_ofReal.comp
      (contDiff_partialDerivReal k (contDiff_partialDerivReal k hχ.2.1)).continuous).mul
      hψ_cd.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left).integrableOn).neg
  rw [hl_sum, hr_sum, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ (fun k _ ↦ hint_lhs k),
    integral_finsetSum Finset.univ (fun k _ ↦ hint_rhs k)]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ by
    rw [integral_neg, setIntegral_partialDerivReal_mul_partialDerivComplex hχ.2.1 hψ k]

/-- Negative witness for `IsWeakEpsTransmissionSolution`: $(0, 0)$ fails for $f \equiv 1$ and
$\eta_\Gamma = 0$ on nonempty open `G.cavity`. -/
theorem not_isWeakEpsTransmissionSolution_zero_const_one (G : MaxwellInterfaceGeometry)
    (hΩ : IsOpen G.cavity) (hne : G.cavity.Nonempty) (P : PiecewiseMaterialParams) :
    ¬ IsWeakEpsTransmissionSolution G P (fun _ ↦ 1) 0 0 0 := by
  rintro ⟨_, _, _, _, _, htest⟩
  obtain ⟨χ, hχ, hpos⟩ := exists_cutoff_pos_integral hΩ hne
  have heq := htest (fun x ↦ (χ x : ℂ))
    ⟨by simpa using hχ, HasCompactSupport.zero, contDiff_const, by simp⟩
  simp only [Pi.zero_apply, smul_zero, inner_zero_left, integral_zero, star_one, one_mul,
    star_zero, zero_mul, add_zero] at heq
  rw [show (∫ x in G.cavity, (χ x : ℂ)) = ((∫ x in G.cavity, χ x : ℝ) : ℂ) from
    integral_ofReal] at heq
  exact (Complex.ofReal_eq_zero.mp heq.symm).not_gt hpos

end WeakEpsTransmission

section LocalInterfacePartitions

/-- Local interface bundle $P_{\mathrm{loc}} = (D, D_1, D_2, \Gamma_D, U_1, \sigma_{\Gamma_D})$ in
$\mathbb{R}^3$ dividing an ambient domain $D$ into two subdomains across $\Gamma_D = D \cap
\partial U_1$. -/
@[ext] structure LocalInterfacePartition where
  /-- Ambient bounded Lipschitz domain $D \subseteq \mathbb{R}^3$. -/
  ambientDomain : Set Euclid3
  /-- First open subdomain $D_1 \subseteq D$. -/
  sub1 : Set Euclid3
  /-- Second open subdomain $D_2 \subseteq D$. -/
  sub2 : Set Euclid3
  /-- Separating interface $\Gamma_D \subseteq D$. -/
  interfaceSurface : Set Euclid3
  /-- Ambient reference open side $U_1 \subseteq \mathbb{R}^3$. -/
  referenceSide : Set Euclid3
  /-- Surface measure $\sigma_{\Gamma_D}$ carried by $\Gamma_D$. -/
  interfaceMeasure : Measure Euclid3

/-- Local interface partition predicate: $D$ is a nonempty bounded Lipschitz domain, $D_1 = D \cap
U_1$ and $D_2 = D \setminus \overline{U_1}$ are nonempty, $\Gamma_D = D \cap \partial U_1$, $U_1$
has uniformly $C^{1,1}$ or $C^{2,0}$ boundary with far-field Gagliardo integrability
$(1 + \|y\|)^{-3} \in L^1(\partial U_1, \sigma_{\partial U_1})$, and $\sigma_{\Gamma_D} =
\mathcal{H}^2 \llcorner \Gamma_D$ is finite and vanishes outside $\Gamma_D$. -/
def IsLocalInterfacePartition (P_loc : LocalInterfacePartition) : Prop :=
  IsBoundedLipschitzDomain P_loc.ambientDomain ∧ P_loc.ambientDomain.Nonempty ∧
  P_loc.sub1.Nonempty ∧ P_loc.sub2.Nonempty ∧
  P_loc.sub1 = P_loc.ambientDomain ∩ P_loc.referenceSide ∧
  P_loc.sub2 = P_loc.ambientDomain \ closure P_loc.referenceSide ∧
  P_loc.interfaceSurface = P_loc.ambientDomain ∩ frontier P_loc.referenceSide ∧
  (∃ r₀ M : ℝ, HasCkHolderBoundary 1 1 r₀ M P_loc.referenceSide ∨
    HasCkHolderBoundary 2 0 r₀ M P_loc.referenceSide) ∧
  P_loc.interfaceMeasure = μH[(2 : ℕ)].restrict P_loc.interfaceSurface ∧
  IsFiniteMeasure P_loc.interfaceMeasure ∧ P_loc.interfaceMeasure P_loc.interfaceSurfaceᶜ = 0 ∧
  Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
    (frontierSurfaceMeasure P_loc.referenceSide)

/-- Unfolding characterization of `IsLocalInterfacePartition`. -/
@[simp, grind =] lemma isLocalInterfacePartition_iff {P_loc : LocalInterfacePartition} :
    IsLocalInterfacePartition P_loc ↔
      IsBoundedLipschitzDomain P_loc.ambientDomain ∧ P_loc.ambientDomain.Nonempty ∧
      P_loc.sub1.Nonempty ∧ P_loc.sub2.Nonempty ∧
      P_loc.sub1 = P_loc.ambientDomain ∩ P_loc.referenceSide ∧
      P_loc.sub2 = P_loc.ambientDomain \ closure P_loc.referenceSide ∧
      P_loc.interfaceSurface = P_loc.ambientDomain ∩ frontier P_loc.referenceSide ∧
      (∃ r₀ M : ℝ, HasCkHolderBoundary 1 1 r₀ M P_loc.referenceSide ∨
        HasCkHolderBoundary 2 0 r₀ M P_loc.referenceSide) ∧
      P_loc.interfaceMeasure = μH[(2 : ℕ)].restrict P_loc.interfaceSurface ∧
      IsFiniteMeasure P_loc.interfaceMeasure ∧
      P_loc.interfaceMeasure P_loc.interfaceSurfaceᶜ = 0 ∧
      Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
        (frontierSurfaceMeasure P_loc.referenceSide) := Iff.rfl

/-- Canonical embedding of a global two-subdomain `MaxwellInterfaceGeometry` into a
`LocalInterfacePartition` with surface measure $\mathcal{H}^2 \llcorner \Gamma$. -/
noncomputable def MaxwellInterfaceGeometry.toLocalInterfacePartition
    (G : MaxwellInterfaceGeometry) : LocalInterfacePartition where
  ambientDomain := G.cavity
  sub1 := G.innerSubdomain
  sub2 := G.outerSubdomain
  interfaceSurface := G.interfaceSet
  referenceSide := G.innerSubdomain
  interfaceMeasure := μH[(2 : ℕ)].restrict G.interfaceSet

/-- Explicit constructor formula for `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_def (G : MaxwellInterfaceGeometry) :
    G.toLocalInterfacePartition =
      ⟨G.cavity, G.innerSubdomain, G.outerSubdomain, G.interfaceSet, G.innerSubdomain,
        μH[(2 : ℕ)].restrict G.interfaceSet⟩ := rfl

/-- Ambient domain of `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
@[simp, grind =] lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_ambientDomain
    (G : MaxwellInterfaceGeometry) : G.toLocalInterfacePartition.ambientDomain = G.cavity := rfl

/-- First subdomain of `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
@[simp, grind =] lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_sub1
    (G : MaxwellInterfaceGeometry) : G.toLocalInterfacePartition.sub1 = G.innerSubdomain := rfl

/-- Second subdomain of `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
@[simp, grind =] lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_sub2
    (G : MaxwellInterfaceGeometry) : G.toLocalInterfacePartition.sub2 = G.outerSubdomain := rfl

/-- Interface surface of `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
@[simp, grind =] lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_interfaceSurface
    (G : MaxwellInterfaceGeometry) :
    G.toLocalInterfacePartition.interfaceSurface = G.interfaceSet := rfl

/-- Reference side of `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
@[simp, grind =] lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_referenceSide
    (G : MaxwellInterfaceGeometry) :
    G.toLocalInterfacePartition.referenceSide = G.innerSubdomain := rfl

/-- Interface surface measure of `MaxwellInterfaceGeometry.toLocalInterfacePartition`. -/
@[simp, grind =] lemma MaxwellInterfaceGeometry.toLocalInterfacePartition_interfaceMeasure
    (G : MaxwellInterfaceGeometry) :
    G.toLocalInterfacePartition.interfaceMeasure = μH[(2 : ℕ)].restrict G.interfaceSet := rfl

/-- Every `IsMaxwellInterfaceGeometry` canonically induces an `IsLocalInterfacePartition`. -/
theorem IsMaxwellInterfaceGeometry.isLocalInterfacePartition {G : MaxwellInterfaceGeometry}
    (hG : IsMaxwellInterfaceGeometry G) :
    IsLocalInterfacePartition G.toLocalInterfacePartition := by
  rcases hG with ⟨hlip, hne, _, hne1, hne2, hcl_sub, hint_eq, hout_eq, ⟨r₀, M, hC2⟩, _⟩
  have hsub1 : G.innerSubdomain ⊆ G.cavity := subset_closure.trans hcl_sub
  have hfr_sub : frontier G.innerSubdomain ⊆ G.cavity := frontier_subset_closure.trans hcl_sub
  have hlip_in : IsBoundedLipschitzDomain G.innerSubdomain :=
    isBoundedLipschitzDomain_iff.mpr
      ⟨(isBoundedLipschitzDomain_iff.mp hlip).1.subset hsub1, r₀, M, hC2.hasLipschitzBoundary⟩
  have hfin : IsFiniteMeasure (μH[(2 : ℕ)].restrict G.interfaceSet) :=
    ⟨by rw [Measure.restrict_apply_univ, hint_eq]
        exact hausdorffMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hlip_in⟩
  have hcompl : (μH[(2 : ℕ)].restrict G.interfaceSet) G.interfaceSetᶜ = 0 := by
    rw [hint_eq, Measure.restrict_apply isClosed_frontier.measurableSet.compl, compl_inter_self,
      measure_empty]
  have htail : Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
      (frontierSurfaceMeasure G.innerSubdomain) := by
    have hfin_fr : IsFiniteMeasure (frontierSurfaceMeasure G.innerSubdomain) := by
      rw [frontierSurfaceMeasure_def, show (3 - 1 : ℕ) = 2 by omega, ← hint_eq]; exact hfin
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
    · exact ((continuous_const.add continuous_norm).rpow continuous_const fun y ↦
        Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (by linarith [norm_nonneg y]) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by norm_num)
  exact ⟨hlip, hne, hne1, hne2, (inter_eq_self_of_subset_right hsub1).symm, hout_eq,
    hint_eq.trans (inter_eq_self_of_subset_right hfr_sub).symm, ⟨r₀, M, Or.inr hC2⟩, rfl, hfin,
    hcompl, htail⟩

/-- Equatorial half-ball partition of $B(0, 1) \subset \mathbb{R}^3$ across $\{x_2 = 0\}$ equipped
with $\mathcal{H}^2 \llcorner (B(0, 1) \cap \partial\mathbb{R}^3_+)$. -/
noncomputable def unitBallEquatorialPartition : LocalInterfacePartition where
  ambientDomain := ball 0 1
  sub1 := ball 0 1 ∩ euclideanUpperHalfSpace 3
  sub2 := ball 0 1 \ closure (euclideanUpperHalfSpace 3)
  interfaceSurface := ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3)
  referenceSide := euclideanUpperHalfSpace 3
  interfaceMeasure := μH[(2 : ℕ)].restrict (ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3))

/-- Explicit constructor formula for `unitBallEquatorialPartition`. -/
lemma unitBallEquatorialPartition_def :
    unitBallEquatorialPartition =
      ⟨ball 0 1, ball 0 1 ∩ euclideanUpperHalfSpace 3,
        ball 0 1 \ closure (euclideanUpperHalfSpace 3),
        ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3), euclideanUpperHalfSpace 3,
        μH[(2 : ℕ)].restrict (ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3))⟩ := rfl

/-- Ambient domain of `unitBallEquatorialPartition`. -/
@[simp, grind =] lemma unitBallEquatorialPartition_ambientDomain :
    unitBallEquatorialPartition.ambientDomain = ball 0 1 := rfl

/-- Upper half-ball subdomain of `unitBallEquatorialPartition`. -/
@[simp, grind =] lemma unitBallEquatorialPartition_sub1 :
    unitBallEquatorialPartition.sub1 = ball 0 1 ∩ euclideanUpperHalfSpace 3 := rfl

/-- Lower half-ball subdomain of `unitBallEquatorialPartition`. -/
@[simp, grind =] lemma unitBallEquatorialPartition_sub2 :
    unitBallEquatorialPartition.sub2 = ball 0 1 \ closure (euclideanUpperHalfSpace 3) := rfl

/-- Equatorial disc interface of `unitBallEquatorialPartition`. -/
@[simp, grind =] lemma unitBallEquatorialPartition_interfaceSurface :
    unitBallEquatorialPartition.interfaceSurface =
      ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3) := rfl

/-- Reference upper half-space of `unitBallEquatorialPartition`. -/
@[simp, grind =] lemma unitBallEquatorialPartition_referenceSide :
    unitBallEquatorialPartition.referenceSide = euclideanUpperHalfSpace 3 := rfl

/-- Interface surface measure of `unitBallEquatorialPartition`. -/
@[simp, grind =] lemma unitBallEquatorialPartition_interfaceMeasure :
    unitBallEquatorialPartition.interfaceMeasure =
      μH[(2 : ℕ)].restrict (ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3)) := rfl

private lemma hausdorffMeasure_unitDisk3_eq :
    μH[(2 : ℕ)] (ball (0 : Euclid3) 1 ∩ frontier (euclideanUpperHalfSpace 3)) =
      μH[(2 : ℕ)] (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have himg : (fun y' : EuclideanSpace ℝ (Fin 2) ↦ @euclideanSplitJoin 3 y' 0) '' ball 0 1 =
      ball (0 : Euclid3) 1 ∩ frontier (euclideanUpperHalfSpace 3) := by
    rw [frontier_euclideanUpperHalfSpace (by omega : 0 < 3)]
    ext x; constructor
    · rintro ⟨y', hy', rfl⟩
      rw [mem_ball, dist_zero_right] at hy'
      refine ⟨?_, verticalCoord_euclideanSplitJoin (by omega : 0 < 3) y' 0⟩
      rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) zero_le_one,
        norm_sq_euclideanSplitJoin (by omega : 0 < 3)]
      nlinarith [norm_nonneg y']
    · rintro ⟨hx_b, hx_v⟩
      have hv0 : verticalCoord x = 0 := hx_v
      refine ⟨tangentialCoord x, ?_, hv0 ▸ euclideanSplitJoin_tangentialCoord_verticalCoord x⟩
      rw [mem_ball, dist_zero_right] at hx_b ⊢; exact (norm_tangentialCoord_le x).trans_lt hx_b
  rw [← himg]
  exact (isometry_euclideanSplitJoin_zero (n := 3)).hausdorffMeasure_image
    (Or.inl (Nat.cast_nonneg 2)) _

private lemma integrable_farField_frontier_upperHalfSpace3 :
    Integrable (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ))
      (frontierSurfaceMeasure (euclideanUpperHalfSpace 3)) := by
  let e : EuclideanSpace ℝ (Fin 2) → Euclid3 := fun y' ↦ @euclideanSplitJoin 3 y' 0
  have he_iso : Isometry e := isometry_euclideanSplitJoin_zero (n := 3)
  have hrange : range e = frontier (euclideanUpperHalfSpace 3) := by
    rw [frontier_euclideanUpperHalfSpace (by omega : 0 < 3)]
    ext x; constructor
    · rintro ⟨y', rfl⟩; exact verticalCoord_euclideanSplitJoin (by omega : 0 < 3) y' 0
    · intro hx
      have hv0 : verticalCoord x = 0 := hx
      exact ⟨tangentialCoord x, by
        dsimp only [e]; rw [← hv0]; exact euclideanSplitJoin_tangentialCoord_verticalCoord x⟩
  have hmap : frontierSurfaceMeasure (euclideanUpperHalfSpace 3) =
      Measure.map e (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) := by
    ext s hs
    rw [frontierSurfaceMeasure_def, show (3 - 1 : ℕ) = 2 by omega, Measure.restrict_apply hs,
      Measure.map_apply he_iso.continuous.measurable hs, ← hrange]
    have hpre : e '' (e ⁻¹' s) = s ∩ range e := image_preimage_eq_inter_range
    rw [← hpre, he_iso.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg 2))]
  rw [hmap]
  have hcont : Continuous (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ)) :=
    (continuous_const.add continuous_norm).rpow continuous_const fun y ↦
      Or.inl (ne_of_gt (by positivity : (0 : ℝ) < 1 + ‖y‖))
  rw [integrable_map_measure hcont.aestronglyMeasurable he_iso.continuous.measurable.aemeasurable]
  have hcomp : (fun y : Euclid3 ↦ (1 + ‖y‖) ^ (-3 : ℝ)) ∘ e =
      fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y'‖) ^ (-3 : ℝ) := by
    ext y'; simp only [Function.comp_apply]
    have hnorm : ‖e y'‖ = ‖y'‖ := by
      have hsq := norm_sq_euclideanSplitJoin (n := 3) (by omega) y' 0
      nlinarith [norm_nonneg (e y'), norm_nonneg y']
    rw [hnorm]
  rw [hcomp]
  have hint_vol : Integrable (fun y' : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y'‖) ^ (-3 : ℝ)) volume :=
    integrable_one_add_norm (E := EuclideanSpace ℝ (Fin 2)) (r := 3) (by norm_num)
  have hvol_eq := EuclideanSpace.volume_eq_smul_hausdorffMeasure 2
  set c : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) / 2 ^ 2
  have hc0 : c ≠ 0 := EuclideanSpace.volume_ball_div_two_pow_ne_zero 2
  have hctop : c ≠ ⊤ := ENNReal.div_ne_top measure_ball_lt_top.ne (by positivity)
  have hH_eq : (μH[(2 : ℕ)] : Measure (EuclideanSpace ℝ (Fin 2))) = c⁻¹ • volume := by
    rw [hvol_eq, smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
  rw [hH_eq]
  exact hint_vol.smul_measure (ENNReal.inv_ne_top.mpr hc0)

/-- Strict positivity of the total interface measure of `unitBallEquatorialPartition`. -/
theorem pos_interfaceMeasure_unitBallEquatorialPartition :
    0 < unitBallEquatorialPartition.interfaceMeasure univ := by
  rw [unitBallEquatorialPartition_interfaceMeasure, Measure.restrict_apply_univ,
    hausdorffMeasure_unitDisk3_eq, pos_iff_ne_zero]
  intro h0
  rw [← Measure.euclideanHausdorffMeasure_eq_zero_iff,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2] at h0
  exact (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) zero_lt_one).ne' h0

/-- Positive witness: `unitBallEquatorialPartition` satisfies `IsLocalInterfacePartition`. -/
theorem isLocalInterfacePartition_unitBallEquatorialPartition :
    IsLocalInterfacePartition unitBallEquatorialPartition := by
  have hne1 : (ball (0 : Euclid3) 1 ∩ euclideanUpperHalfSpace 3).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • EuclideanSpace.single 2 1, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, mul_one]; norm_num
    · rw [mem_euclideanUpperHalfSpace, verticalCoord_apply_of_pos (by omega)]; simp
  have hne2 : (ball (0 : Euclid3) 1 \ closure (euclideanUpperHalfSpace 3)).Nonempty := by
    refine ⟨(-1 / 2 : ℝ) • EuclideanSpace.single 2 1, ?_, ?_⟩
    · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0),
        PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one, mul_one]; norm_num
    · intro hcl
      have hle : 0 ≤ verticalCoord ((-1 / 2 : ℝ) • EuclideanSpace.single 2 1 : Euclid3) :=
        closure_minimal (fun x hx ↦ le_of_lt (mem_euclideanUpperHalfSpace.mp hx))
          (isClosed_le continuous_const (continuous_verticalCoord 3)) hcl
      rw [verticalCoord_apply_of_pos (by omega)] at hle; simp at hle; linarith
  have hfin : IsFiniteMeasure unitBallEquatorialPartition.interfaceMeasure :=
    ⟨by rw [unitBallEquatorialPartition_interfaceMeasure, Measure.restrict_apply_univ,
          hausdorffMeasure_unitDisk3_eq, ← Measure.euclideanHausdorffMeasure_lt_top_iff,
          EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2]
        exact measure_ball_lt_top⟩
  have hmeas_s : MeasurableSet (ball (0 : Euclid3) 1 ∩ frontier (euclideanUpperHalfSpace 3)) :=
    isOpen_ball.measurableSet.inter isClosed_frontier.measurableSet
  have hcompl : unitBallEquatorialPartition.interfaceMeasure
      unitBallEquatorialPartition.interfaceSurfaceᶜ = 0 := by
    rw [unitBallEquatorialPartition_interfaceMeasure, unitBallEquatorialPartition_interfaceSurface,
      Measure.restrict_apply hmeas_s.compl, compl_inter_self, measure_empty]
  exact ⟨isBoundedLipschitzDomain_ball3 0 zero_lt_one, nonempty_ball.mpr zero_lt_one, hne1, hne2,
    rfl, rfl, rfl, ⟨1, 1, Or.inl (hasCkHolderBoundary_euclideanUpperHalfSpace (by omega) le_rfl
      zero_le_one le_rfl zero_lt_one zero_lt_one)⟩, rfl, hfin, hcompl,
    integrable_farField_frontier_upperHalfSpace3⟩

/-- Negative witness: `IsLocalInterfacePartition` fails when `sub1` is empty. -/
theorem not_isLocalInterfacePartition_empty_sub1 (D D₂ Γ U₁ : Set Euclid3) (σ : Measure Euclid3) :
    ¬ IsLocalInterfacePartition ⟨D, ∅, D₂, Γ, U₁, σ⟩ := by
  rintro ⟨_, _, hne1, -⟩; exact Set.not_nonempty_empty hne1

/-- Negative witness: replacing the interface surface measure of `unitBallEquatorialPartition` by
`0` refutes `IsLocalInterfacePartition`. -/
theorem not_isLocalInterfacePartition_zero_measure :
    ¬ IsLocalInterfacePartition
      ⟨ball 0 1, ball 0 1 ∩ euclideanUpperHalfSpace 3,
        ball 0 1 \ closure (euclideanUpperHalfSpace 3),
        ball 0 1 ∩ frontier (euclideanUpperHalfSpace 3), euclideanUpperHalfSpace 3, 0⟩ := by
  rintro ⟨_, _, _, _, _, _, _, _, hmeas_eq, _, _, _⟩
  exact pos_interfaceMeasure_unitBallEquatorialPartition.ne' (congrArg (· univ) hmeas_eq).symm

/-- Bounded piecewise-$C^{0,1}$ real $3 \times 3$ matrix field on `P_loc` with uniform bound
$M_0 \ge 0$ and piecewise Lipschitz constant $L \ge 0$ on $D_1$ and $D_2$. -/
def IsBoundedPiecewiseLipschitzMatrix (P_loc : LocalInterfacePartition) (M₀ L : ℝ)
    (B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i j : Fin 3, Measurable fun x ↦ B x i j) ∧ 0 ≤ M₀ ∧ 0 ≤ L ∧
  ∀ i j : Fin 3, (∀ x ∈ P_loc.sub1, |B x i j| ≤ M₀) ∧ (∀ x ∈ P_loc.sub2, |B x i j| ≤ M₀) ∧
    (∀ x ∈ P_loc.sub1, ∀ y ∈ P_loc.sub1, |B x i j - B y i j| ≤ L * ‖x - y‖) ∧
    (∀ x ∈ P_loc.sub2, ∀ y ∈ P_loc.sub2, |B x i j - B y i j| ≤ L * ‖x - y‖)

/-- Unfolding characterization of `IsBoundedPiecewiseLipschitzMatrix`. -/
@[simp, grind =] lemma isBoundedPiecewiseLipschitzMatrix_iff {P_loc : LocalInterfacePartition}
    {M₀ L : ℝ} {B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} :
    IsBoundedPiecewiseLipschitzMatrix P_loc M₀ L B ↔
      (∀ i j : Fin 3, Measurable fun x ↦ B x i j) ∧ 0 ≤ M₀ ∧ 0 ≤ L ∧
      ∀ i j : Fin 3, (∀ x ∈ P_loc.sub1, |B x i j| ≤ M₀) ∧ (∀ x ∈ P_loc.sub2, |B x i j| ≤ M₀) ∧
        (∀ x ∈ P_loc.sub1, ∀ y ∈ P_loc.sub1, |B x i j - B y i j| ≤ L * ‖x - y‖) ∧
        (∀ x ∈ P_loc.sub2, ∀ y ∈ P_loc.sub2, |B x i j - B y i j| ≤ L * ‖x - y‖) := Iff.rfl

/-- Real symmetric uniformly elliptic piecewise-$C^{0,1}$ matrix field on `P_loc`. -/
def IsPiecewiseLipschitzEllipticMatrix (P_loc : LocalInterfacePartition)
    (B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  (∀ i j : Fin 3, Measurable fun x ↦ B x i j) ∧
  ∃ a_min a_max L : ℝ, 0 < a_min ∧ a_min ≤ a_max ∧ 0 ≤ L ∧
    (∀ x ∈ P_loc.ambientDomain, (B x).IsSymm ∧
      ∀ ξ : Euclid3,
        a_min * ‖ξ‖ ^ 2 ≤ (∑ i : Fin 3, ∑ j : Fin 3, B x i j * ξ i * ξ j) ∧
        (∑ i : Fin 3, ∑ j : Fin 3, B x i j * ξ i * ξ j) ≤ a_max * ‖ξ‖ ^ 2) ∧
    (∀ i j : Fin 3,
      (∀ x ∈ P_loc.sub1, ∀ y ∈ P_loc.sub1, |B x i j - B y i j| ≤ L * ‖x - y‖) ∧
      (∀ x ∈ P_loc.sub2, ∀ y ∈ P_loc.sub2, |B x i j - B y i j| ≤ L * ‖x - y‖))

/-- Unfolding characterization of `IsPiecewiseLipschitzEllipticMatrix`. -/
@[simp, grind =] lemma isPiecewiseLipschitzEllipticMatrix_iff {P_loc : LocalInterfacePartition}
    {B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} :
    IsPiecewiseLipschitzEllipticMatrix P_loc B ↔
      (∀ i j : Fin 3, Measurable fun x ↦ B x i j) ∧
      ∃ a_min a_max L : ℝ, 0 < a_min ∧ a_min ≤ a_max ∧ 0 ≤ L ∧
        (∀ x ∈ P_loc.ambientDomain, (B x).IsSymm ∧
          ∀ ξ : Euclid3,
            a_min * ‖ξ‖ ^ 2 ≤ (∑ i : Fin 3, ∑ j : Fin 3, B x i j * ξ i * ξ j) ∧
            (∑ i : Fin 3, ∑ j : Fin 3, B x i j * ξ i * ξ j) ≤ a_max * ‖ξ‖ ^ 2) ∧
        (∀ i j : Fin 3,
          (∀ x ∈ P_loc.sub1, ∀ y ∈ P_loc.sub1, |B x i j - B y i j| ≤ L * ‖x - y‖) ∧
          (∀ x ∈ P_loc.sub2, ∀ y ∈ P_loc.sub2, |B x i j - B y i j| ≤ L * ‖x - y‖)) := Iff.rfl

/-- Positive witness: $\kappa I_3$ ($\kappa > 0$) satisfies `IsPiecewiseLipschitzEllipticMatrix`. -/
theorem isPiecewiseLipschitzEllipticMatrix_const_scalar (P_loc : LocalInterfacePartition)
    {κ : ℝ} (hκ : 0 < κ) :
    IsPiecewiseLipschitzEllipticMatrix P_loc (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  refine ⟨fun _ _ ↦ measurable_const, κ, κ, 0, hκ, le_rfl, le_rfl, fun _ _ ↦ ⟨?_, fun ξ ↦ ?_⟩,
    fun _ _ ↦ ⟨fun _ _ _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩⟩
  · ext i j; simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
  · have hsum : (∑ i : Fin 3, ∑ j : Fin 3,
        (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j * ξ i * ξ j) = κ * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
        Fin.isValue, ↓reduceIte, Fin.reduceEq, Real.norm_eq_abs, sq_abs]; ring
    rw [hsum]; exact ⟨le_rfl, le_rfl⟩

/-- Negative witness: the zero matrix fails `IsPiecewiseLipschitzEllipticMatrix` on any nonempty
ambient domain. -/
theorem not_isPiecewiseLipschitzEllipticMatrix_zero {P_loc : LocalInterfacePartition}
    (hne : P_loc.ambientDomain.Nonempty) : ¬ IsPiecewiseLipschitzEllipticMatrix P_loc 0 := by
  rintro ⟨_, a_min, _, _, ha_pos, _, _, hell, _⟩
  rcases hne with ⟨x₀, hx₀⟩
  let e₀ : Euclid3 := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hle := ((hell x₀ hx₀).2 e₀).1
  rw [he₀, one_pow, mul_one] at hle
  simp only [Pi.zero_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero] at hle; linarith

/-- Distributional local matrix transmission solution $(\psi, \Psi, D\psi)$ of
$\mathrm{div}(\mathbb{B} \nabla\psi) = f$ in $D_1 \cup D_2$ with interface flux jump $g$ on
$\Gamma_D$. -/
def IsLocalMatrixTransmissionSolution (P_loc : LocalInterfacePartition)
    (B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) (f g ψ : Euclid3 → ℂ)
    (Ψ : multiIndicesLe 3 1 → Euclid3 → ℂ) (Dψ : Euclid3 → Vec3C) : Prop :=
  HasComplexSobolevJetScalarOn P_loc.ambientDomain 1 ψ Ψ ∧
  HasWeakGradScalarOn P_loc.ambientDomain ψ Dψ ∧
  MemLp Dψ 2 (volume.restrict P_loc.ambientDomain) ∧
  IntegrableOn g P_loc.interfaceSurface P_loc.interfaceMeasure ∧
  ∀ φ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn P_loc.ambientDomain φ →
    (∫ x in P_loc.ambientDomain,
      ⟪realMatrixActVec3C (B x) (Dψ x), classicalGradScalar3C φ x⟫_ℂ) +
      (∫ x in P_loc.ambientDomain, star (f x) * φ x) =
      ∫ x in P_loc.interfaceSurface, star (g x) * φ x ∂P_loc.interfaceMeasure

/-- Unfolding characterization of `IsLocalMatrixTransmissionSolution`. -/
@[simp, grind =] lemma isLocalMatrixTransmissionSolution_iff {P_loc : LocalInterfacePartition}
    {B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ} {f g ψ : Euclid3 → ℂ}
    {Ψ : multiIndicesLe 3 1 → Euclid3 → ℂ} {Dψ : Euclid3 → Vec3C} :
    IsLocalMatrixTransmissionSolution P_loc B f g ψ Ψ Dψ ↔
      HasComplexSobolevJetScalarOn P_loc.ambientDomain 1 ψ Ψ ∧
      HasWeakGradScalarOn P_loc.ambientDomain ψ Dψ ∧
      MemLp Dψ 2 (volume.restrict P_loc.ambientDomain) ∧
      IntegrableOn g P_loc.interfaceSurface P_loc.interfaceMeasure ∧
      ∀ φ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn P_loc.ambientDomain φ →
        (∫ x in P_loc.ambientDomain,
          ⟪realMatrixActVec3C (B x) (Dψ x), classicalGradScalar3C φ x⟫_ℂ) +
          (∫ x in P_loc.ambientDomain, star (f x) * φ x) =
          ∫ x in P_loc.interfaceSurface, star (g x) * φ x ∂P_loc.interfaceMeasure := Iff.rfl

/-- Positive non-degenerate witness for `IsLocalMatrixTransmissionSolution` on any bundle with open
nonempty ambient domain for $\mathbb{B} \equiv \kappa I_3$ ($\kappa > 0$). -/
theorem exists_not_ae_zero_isLocalMatrixTransmissionSolution (P_loc : LocalInterfacePartition)
    (hD : IsOpen P_loc.ambientDomain) (hne : P_loc.ambientDomain.Nonempty) {κ : ℝ} (hκ : 0 < κ) :
    ∃ (f ψ : Euclid3 → ℂ) (Ψ : multiIndicesLe 3 1 → Euclid3 → ℂ) (Dψ : Euclid3 → Vec3C),
      ¬ (ψ =ᵐ[volume.restrict P_loc.ambientDomain] 0) ∧
      ¬ (f =ᵐ[volume.restrict P_loc.ambientDomain] 0) ∧
      IsLocalMatrixTransmissionSolution P_loc
        (fun _ ↦ κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) f 0 ψ Ψ Dψ := by
  let G₀ : MaxwellInterfaceGeometry :=
    ⟨P_loc.ambientDomain, P_loc.sub1, P_loc.sub2, P_loc.interfaceSurface,
      frontier P_loc.ambientDomain, ballGaussGreenBundle3 0 1⟩
  obtain ⟨f₀, φ, Dφ, hφ_ne, hf₀_ne, _, hDφ_wd, hφ_lp, hDφ_lp, _, htest⟩ :=
    exists_not_ae_zero_isWeakEpsTransmissionSolution G₀ hD hne hκ
  have hP_eps : ∀ x, (⟨1, 1, κ, κ, 1⟩ : PiecewiseMaterialParams).epsProfile G₀ x = κ := fun x ↦ by
    by_cases hx : x ∈ G₀.innerSubdomain <;> simp [hx]
  let Ψ : multiIndicesLe 3 1 → Euclid3 → ℂ := fun α x ↦
    if α.val = 0 then φ x else if 0 < α.val 0 then Dφ x 0 else if 0 < α.val 1 then Dφ x 1 else Dφ
        x 2
  have hjet : HasComplexSobolevJetScalarOn P_loc.ambientDomain 1 φ Ψ := by
    refine ⟨fun α ↦ ?_, EventuallyEq.of_eq (funext fun x ↦ by simp [Ψ])⟩
    by_cases hα0 : α.val = 0
    · have hΨ0 : Ψ α = φ := funext fun x ↦ by simp [Ψ, hα0]
      rw [hΨ0, hasComplexMultiIndexWeakDeriv_iff, hα0]
      exact ⟨⟨hasMultiIndexWeakDeriv_zero_index (hDφ_wd 0).1.1,
        hasMultiIndexWeakDeriv_zero_index (hDφ_wd 0).2.1⟩, hφ_lp⟩
    · have hsum_le : multiIndexAbs α.val ≤ 1 := mem_multiIndicesLe.mp α.property
      obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin 3, α.val = unitMultiIndex k₀ := by
        obtain ⟨k₀, hk₀_pos⟩ : ∃ k₀ : Fin 3, 0 < α.val k₀ := by
          by_contra hall; push Not at hall
          exact hα0 (funext fun k ↦ Nat.le_zero.mp (hall k))
        refine ⟨k₀, funext fun k ↦ ?_⟩
        by_cases hk : k = k₀
        · subst hk
          have hle1 : α.val k ≤ 1 := (Finset.single_le_sum (f := α.val) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ k)).trans hsum_le
          rw [unitMultiIndex_self]; omega
        · have h2 : α.val k₀ + α.val k ≤ multiIndexAbs α.val := by
            rw [multiIndexAbs_apply]
            exact Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k₀)
              (Finset.mem_univ k) (Ne.symm hk)
          rw [unitMultiIndex_of_ne hk]; omega
      have hΨ_eq : Ψ α = fun x ↦ Dφ x k₀ := by
        have hne_u : unitMultiIndex k₀ ≠ (0 : Fin 3 → ℕ) := fun h0 ↦ by
          have := congrFun h0 k₀; rw [unitMultiIndex_self] at this; exact one_ne_zero this
        ext x; dsimp only [Ψ]; rw [hk₀]; simp only [hne_u, ↓reduceIte]; fin_cases k₀ <;> simp
      rw [hΨ_eq, hk₀]
      exact ⟨hDφ_wd k₀, (EuclideanSpace.proj k₀ : Vec3C →L[ℂ] ℂ).comp_memLp' hDφ_lp⟩
  have hf_ne : ¬ (-f₀ =ᵐ[volume.restrict P_loc.ambientDomain] 0) := fun hae ↦
    hf₀_ne (hae.mono fun _ hx ↦ neg_eq_zero.mp hx)
  refine ⟨-f₀, φ, Ψ, Dφ, hφ_ne, hf_ne, hjet, hDφ_wd, hDφ_lp, integrableOn_zero, fun ψ hψ ↦ ?_⟩
  have hid := htest ψ hψ
  simp only [G₀, hP_eps, Pi.zero_apply, star_zero, zero_mul, integral_zero, add_zero] at hid ⊢
  have hact (x : Euclid3) :
      realMatrixActVec3C (κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (Dφ x) = (κ : ℂ) • Dφ x := by
    ext i; rw [realMatrixActVec3C_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  have hr_neg : (fun x ↦ star ((-f₀) x) * ψ x) = fun x ↦ -(star (f₀ x) * ψ x) := by ext x; simp
  simp_rw [hact, hr_neg]; rw [integral_neg]; exact add_neg_eq_zero.mpr hid

/-- Negative witness for `IsLocalMatrixTransmissionSolution`: $(0, 0, 0)$ fails for $f \equiv 1$
and $g = 0$ on open nonempty ambient domain. -/
theorem not_isLocalMatrixTransmissionSolution_zero_const_one (P_loc : LocalInterfacePartition)
    (hD : IsOpen P_loc.ambientDomain) (hne : P_loc.ambientDomain.Nonempty)
    (B : Euclid3 → Matrix (Fin 3) (Fin 3) ℝ) :
    ¬ IsLocalMatrixTransmissionSolution P_loc B (fun _ ↦ 1) 0 0 0 0 := by
  rintro ⟨_, _, _, _, htest⟩
  obtain ⟨χ, hχ, hpos⟩ := exists_cutoff_pos_integral hD hne
  have heq := htest (fun x ↦ (χ x : ℂ))
    ⟨by simpa using hχ, HasCompactSupport.zero, contDiff_const, by simp⟩
  have hact0 : ∀ x, realMatrixActVec3C (B x) 0 = 0 := fun x ↦ by ext i; simp
  simp only [Pi.zero_apply, hact0, inner_zero_left, integral_zero, zero_add, star_one, one_mul,
    star_zero, zero_mul] at heq
  rw [show (∫ x in P_loc.ambientDomain, (χ x : ℂ)) =
      ((∫ x in P_loc.ambientDomain, χ x : ℝ) : ℂ) from integral_ofReal] at heq
  exact (Complex.ofReal_eq_zero.mp heq).not_gt hpos

/-- Variational local flux divergence--jump relation for a flux $q : \mathbb{R}^3 \to \mathbb{C}^3$
with interior divergence density $f$ and interface jump $g$ on `P_loc`. -/
def HasLocalFluxDivJump (P_loc : LocalInterfacePartition) (q : Euclid3 → Vec3C)
    (f g : Euclid3 → ℂ) : Prop :=
  LocallyIntegrableOn q P_loc.ambientDomain volume ∧
  LocallyIntegrableOn f P_loc.ambientDomain volume ∧
  IntegrableOn g P_loc.interfaceSurface P_loc.interfaceMeasure ∧
  ∀ φ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn P_loc.ambientDomain φ →
    (∫ x in P_loc.ambientDomain, ⟪q x, classicalGradScalar3C φ x⟫_ℂ) +
      (∫ x in P_loc.ambientDomain, star (f x) * φ x) =
      ∫ x in P_loc.interfaceSurface, star (g x) * φ x ∂P_loc.interfaceMeasure

/-- Unfolding characterization of `HasLocalFluxDivJump`. -/
@[simp, grind =] lemma hasLocalFluxDivJump_iff {P_loc : LocalInterfacePartition}
    {q : Euclid3 → Vec3C} {f g : Euclid3 → ℂ} :
    HasLocalFluxDivJump P_loc q f g ↔
      LocallyIntegrableOn q P_loc.ambientDomain volume ∧
      LocallyIntegrableOn f P_loc.ambientDomain volume ∧
      IntegrableOn g P_loc.interfaceSurface P_loc.interfaceMeasure ∧
      ∀ φ : Euclid3 → ℂ, IsSmoothCompactComplexTestOn P_loc.ambientDomain φ →
        (∫ x in P_loc.ambientDomain, ⟪q x, classicalGradScalar3C φ x⟫_ℂ) +
          (∫ x in P_loc.ambientDomain, star (f x) * φ x) =
          ∫ x in P_loc.interfaceSurface, star (g x) * φ x ∂P_loc.interfaceMeasure := Iff.rfl

end LocalInterfacePartitions

section RightHexahedraAndFractionalJets

/-- Open axis-aligned box $\mathcal{R}(a, b) = \prod_{i=0}^2 (a_i, b_i) \subset \mathbb{R}^3$. -/
def rightHexahedronBox3 (a b : Fin 3 → ℝ) : Set Euclid3 :=
  {x : Euclid3 | ∀ i : Fin 3, a i < x i ∧ x i < b i}

/-- Set-level unfolding of `rightHexahedronBox3`. -/
lemma rightHexahedronBox3_def (a b : Fin 3 → ℝ) :
    rightHexahedronBox3 a b = {x : Euclid3 | ∀ i : Fin 3, a i < x i ∧ x i < b i} := rfl

/-- Membership characterization for `rightHexahedronBox3`. -/
@[simp, grind =] lemma mem_rightHexahedronBox3 {a b : Fin 3 → ℝ} {x : Euclid3} :
    x ∈ rightHexahedronBox3 a b ↔ ∀ i : Fin 3, a i < x i ∧ x i < b i := Iff.rfl

/-- Right hexahedron predicate in $\mathbb{R}^3$: $\Omega = z_0 + Q(\mathcal{R}(a, b))$ for an
open box $\mathcal{R}(a, b)$ ($a_i < b_i$), shift $z_0$, and $Q \in \mathrm{O}(3)$. -/
def IsRightHexahedron3 (Ω : Set Euclid3) : Prop :=
  ∃ (a b : Fin 3 → ℝ) (z₀ : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3),
    (∀ i : Fin 3, a i < b i) ∧ Ω = (fun x ↦ z₀ + Q x) '' rightHexahedronBox3 a b

/-- Unfolding characterization of `IsRightHexahedron3`. -/
@[simp, grind =] lemma isRightHexahedron3_iff {Ω : Set Euclid3} :
    IsRightHexahedron3 Ω ↔
      ∃ (a b : Fin 3 → ℝ) (z₀ : Euclid3) (Q : Euclid3 ≃ₗᵢ[ℝ] Euclid3),
        (∀ i : Fin 3, a i < b i) ∧ Ω = (fun x ↦ z₀ + Q x) '' rightHexahedronBox3 a b := Iff.rfl

/-- Positive witness: every non-degenerate axis-aligned box is a right hexahedron. -/
theorem isRightHexahedron3_rightHexahedronBox3 {a b : Fin 3 → ℝ} (hab : ∀ i : Fin 3, a i < b i) :
    IsRightHexahedron3 (rightHexahedronBox3 a b) :=
  ⟨a, b, 0, LinearIsometryEquiv.refl ℝ Euclid3, hab, by simp⟩

/-- Every right hexahedron in $\mathbb{R}^3$ is open. -/
theorem IsRightHexahedron3.isOpen {Ω : Set Euclid3} (hΩ : IsRightHexahedron3 Ω) : IsOpen Ω := by
  rcases hΩ with ⟨a, b, z₀, Q, _, rfl⟩
  have hbox_open : IsOpen (rightHexahedronBox3 a b) := by
    have heq : rightHexahedronBox3 a b =
        ⋂ i : Fin 3, {x : Euclid3 | a i < x i} ∩ {x : Euclid3 | x i < b i} := by
      ext x; simp [rightHexahedronBox3_def]
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ i) continuous_const)
  exact (Q.toHomeomorph.trans (Homeomorph.addLeft z₀)).isOpenMap _ hbox_open

/-- Every right hexahedron in $\mathbb{R}^3$ is nonempty. -/
theorem IsRightHexahedron3.nonempty {Ω : Set Euclid3} (hΩ : IsRightHexahedron3 Ω) :
    Ω.Nonempty := by
  rcases hΩ with ⟨a, b, z₀, Q, hab, rfl⟩
  refine Set.Nonempty.image _ ⟨WithLp.toLp 2 fun i ↦ (a i + b i) / 2, fun i ↦ ?_⟩
  have hi := hab i; change a i < (a i + b i) / 2 ∧ (a i + b i) / 2 < b i; constructor <;> linarith

/-- Every right hexahedron in $\mathbb{R}^3$ is convex over $\mathbb{R}$. -/
theorem IsRightHexahedron3.convex {Ω : Set Euclid3} (hΩ : IsRightHexahedron3 Ω) : Convex ℝ Ω := by
  rcases hΩ with ⟨a, b, z₀, Q, _, rfl⟩
  have hbox_cvx : Convex ℝ (rightHexahedronBox3 a b) := by
    intro x hx y hy s t hs ht hst i
    rcases le_iff_eq_or_lt.mp hs with rfl | hs_pos
    · simp only [zero_smul, zero_add] at hst ⊢; rw [hst, one_smul]; exact hy i
    · have hxi := hx i; have hyi := hy i
      change a i < s * x i + t * y i ∧ s * x i + t * y i < b i
      refine ⟨?_, ?_⟩
      · calc a i = (s + t) * a i := by rw [hst, one_mul]
          _ = s * a i + t * a i := add_mul s t (a i)
          _ < s * x i + t * y i := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.1 hs_pos)
                (mul_le_mul_of_nonneg_left hyi.1.le ht)
      · calc s * x i + t * y i
          _ < s * b i + t * b i := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxi.2 hs_pos)
                (mul_le_mul_of_nonneg_left hyi.2.le ht)
          _ = (s + t) * b i := (add_mul s t (b i)).symm
          _ = b i := by rw [hst, one_mul]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s t hs ht hst
  refine ⟨s • x + t • y, hbox_cvx hx hy hs ht hst, ?_⟩
  have hz : s • z₀ + t • z₀ = z₀ := by rw [← add_smul, hst, one_smul]
  dsimp only; rw [map_add, map_smul, map_smul, smul_add, smul_add]
  calc z₀ + (s • Q x + t • Q y)
    _ = (s • z₀ + t • z₀) + (s • Q x + t • Q y) := by rw [hz]
    _ = (s • z₀ + s • Q x) + (t • z₀ + t • Q y) := by abel

/-- Every right hexahedron in $\mathbb{R}^3$ is bounded. -/
theorem IsRightHexahedron3.isBounded {Ω : Set Euclid3} (hΩ : IsRightHexahedron3 Ω) :
    Bornology.IsBounded Ω := by
  rcases hΩ with ⟨a, b, z₀, Q, _, rfl⟩
  let R : ℝ := ∑ i : Fin 3, max |a i| |b i|
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ by positivity
  refine (isBounded_closedBall (x := (0 : Euclid3)) (r := ‖z₀‖ + R)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedBall, dist_zero_right]
  have hx_le : ‖x‖ ≤ R := by
    have hcoord : ∀ i : Fin 3, |x i| ≤ max |a i| |b i| := fun i ↦ by
      have hi := hx i; rw [abs_le]
      exact ⟨by linarith [neg_abs_le (a i), le_max_left |a i| |b i|, hi.1],
        by linarith [le_abs_self (b i), le_max_right |a i| |b i|, hi.2]⟩
    rw [← sq_le_sq₀ (norm_nonneg x) hR_nn, EuclideanSpace.norm_sq_eq]
    calc (∑ i : Fin 3, ‖x i‖ ^ 2)
      _ ≤ ∑ i : Fin 3, (max |a i| |b i|) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]; exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hcoord i)
      _ ≤ (∑ i : Fin 3, max |a i| |b i|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
  exact (norm_add_le z₀ (Q x)).trans (by rw [Q.norm_map]; linarith)

/-- Negative witness: $\mathbb{R}^3_+$ is not a right hexahedron. -/
theorem not_isRightHexahedron3_upperHalfSpace :
    ¬ IsRightHexahedron3 (euclideanUpperHalfSpace 3) :=
  fun h ↦ not_isBounded_euclideanUpperHalfSpace (by omega) h.isBounded

/-- Squared top-order fractional Gagliardo seminorm of a complex $m$-jet $U$ at parameter $\sigma$
on $\Omega \subseteq \mathbb{R}^3$ (vanishing when $\sigma = 0$). -/
noncomputable def complexFractionalJetSeminormSqOn (Ω : Set Euclid3) (m : ℕ) (σ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → ℂ) : ℝ :=
  if σ = 0 then 0
  else ∑ α : multiIndicesEq 3 m,
    ((gagliardoSeminorm 3 σ 2 Ω volume
        (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).re)
        ).toReal ^ 2 +
     (gagliardoSeminorm 3 σ 2 Ω volume
        (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).im)
        ).toReal ^ 2)

/-- Explicit branch formula for `complexFractionalJetSeminormSqOn`. -/
lemma complexFractionalJetSeminormSqOn_def (Ω : Set Euclid3) (m : ℕ) (σ : ℝ)
    (U : multiIndicesLe 3 m → Euclid3 → ℂ) :
    complexFractionalJetSeminormSqOn Ω m σ U =
      if σ = 0 then 0
      else ∑ α : multiIndicesEq 3 m,
        ((gagliardoSeminorm 3 σ 2 Ω volume
            (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).re)
            ).toReal ^ 2 +
         (gagliardoSeminorm 3 σ 2 Ω volume
            (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).im)
            ).toReal ^ 2) := rfl

/-- Vanishing of `complexFractionalJetSeminormSqOn` at $\sigma = 0$. -/
@[simp, grind =] lemma complexFractionalJetSeminormSqOn_zero_sigma (Ω : Set Euclid3) (m : ℕ)
    (U : multiIndicesLe 3 m → Euclid3 → ℂ) : complexFractionalJetSeminormSqOn Ω m 0 U = 0 := by
  simp [complexFractionalJetSeminormSqOn]

/-- Nonzero-$\sigma$ sum evaluation of `complexFractionalJetSeminormSqOn`. -/
@[simp, grind =] lemma complexFractionalJetSeminormSqOn_of_ne_zero (Ω : Set Euclid3) (m : ℕ)
    {σ : ℝ} (hσ : σ ≠ 0) (U : multiIndicesLe 3 m → Euclid3 → ℂ) :
    complexFractionalJetSeminormSqOn Ω m σ U =
      ∑ α : multiIndicesEq 3 m,
        ((gagliardoSeminorm 3 σ 2 Ω volume
            (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).re)
            ).toReal ^ 2 +
         (gagliardoSeminorm 3 σ 2 Ω volume
            (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).im)
            ).toReal ^ 2) := by simp [complexFractionalJetSeminormSqOn, hσ]

/-- Combined fractional Sobolev--Slobodeckij norm $\|U\|_{H^s(\Omega)}$ for $s \in \mathbb{R}$. -/
noncomputable def complexFractionalSobolevNormOn (Ω : Set Euclid3) (s : ℝ)
    (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ) : ℝ :=
  Real.sqrt (sobolevHmNormSqOn Ω ⌊s⌋₊ U + complexFractionalJetSeminormSqOn Ω ⌊s⌋₊ (s - ⌊s⌋₊) U)

/-- Explicit square-root formula for `complexFractionalSobolevNormOn`. -/
lemma complexFractionalSobolevNormOn_def (Ω : Set Euclid3) (s : ℝ)
    (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ) :
    complexFractionalSobolevNormOn Ω s U =
      Real.sqrt (sobolevHmNormSqOn Ω ⌊s⌋₊ U +
        complexFractionalJetSeminormSqOn Ω ⌊s⌋₊ (s - ⌊s⌋₊) U) := rfl

/-- Evaluation of `complexFractionalSobolevNormOn`. -/
@[simp, grind =] lemma complexFractionalSobolevNormOn_apply (Ω : Set Euclid3) (s : ℝ)
    (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ) :
    complexFractionalSobolevNormOn Ω s U =
      Real.sqrt (sobolevHmNormSqOn Ω ⌊s⌋₊ U +
        complexFractionalJetSeminormSqOn Ω ⌊s⌋₊ (s - ⌊s⌋₊) U) := rfl

/-- Nonnegativity of `complexFractionalSobolevNormOn`. -/
lemma complexFractionalSobolevNormOn_nonneg (Ω : Set Euclid3) (s : ℝ)
    (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ) : 0 ≤ complexFractionalSobolevNormOn Ω s U :=
  Real.sqrt_nonneg _

/-- Complex fractional Sobolev--Slobodeckij jet membership on $\Omega \subseteq \mathbb{R}^3$ at
real order $s \in \mathbb{R}$. -/
def HasComplexFractionalSobolevJetOn (Ω : Set Euclid3) (s : ℝ) (u : Euclid3 → ℂ)
    (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ) : Prop :=
  HasComplexSobolevJetScalarOn Ω ⌊s⌋₊ u U ∧
  (0 < s - ⌊s⌋₊ → ∀ α : multiIndicesEq 3 ⌊s⌋₊,
    MemSlobodeckij 3 (s - ⌊s⌋₊) 2 Ω volume
      (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).re) ∧
    MemSlobodeckij 3 (s - ⌊s⌋₊) 2 Ω volume
      (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).im))

/-- Unfolding characterization of `HasComplexFractionalSobolevJetOn`. -/
@[simp, grind =] lemma hasComplexFractionalSobolevJetOn_iff {Ω : Set Euclid3} {s : ℝ}
    {u : Euclid3 → ℂ} {U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ} :
    HasComplexFractionalSobolevJetOn Ω s u U ↔
      HasComplexSobolevJetScalarOn Ω ⌊s⌋₊ u U ∧
      (0 < s - ⌊s⌋₊ → ∀ α : multiIndicesEq 3 ⌊s⌋₊,
        MemSlobodeckij 3 (s - ⌊s⌋₊) 2 Ω volume
          (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr (mem_multiIndicesEq.mp α.property).le⟩ x).re) ∧
        MemSlobodeckij 3 (s - ⌊s⌋₊) 2 Ω volume
          (fun x ↦ (U ⟨α.val, mem_multiIndicesLe.mpr
              (mem_multiIndicesEq.mp α.property).le⟩ x).im)) :=
  Iff.rfl

/-- Positive non-degenerate witness for `HasComplexFractionalSobolevJetOn` on $B(0, 1)$. -/
theorem exists_not_ae_zero_hasComplexFractionalSobolevJetOn_ball (s : ℝ) :
    ∃ (u : Euclid3 → ℂ) (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ),
      ¬ (u =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) ∧
      HasComplexFractionalSobolevJetOn (ball 0 1) s u U := by
  have : IsFiniteMeasure (volume.restrict (ball (0 : Euclid3) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let u : Euclid3 → ℂ := fun _ ↦ 1
  let U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ := fun α _ ↦ if α.val = 0 then 1 else 0
  have hu_ne : ¬ (u =ᵐ[volume.restrict (ball (0 : Euclid3) 1)] 0) := fun hae ↦
    one_ne_zero (Measure.eqOn_open_of_ae_eq hae isOpen_ball continuousOn_const
      continuousOn_const (mem_ball_self zero_lt_one))
  have hjet : HasComplexSobolevJetScalarOn (ball 0 1) ⌊s⌋₊ u U := by
    refine ⟨fun α ↦ ⟨?_, by by_cases hα : α.val = 0 <;> simp [U, hα, memLp_const]⟩,
      EventuallyEq.of_eq (funext fun _ ↦ by simp [U, u])⟩
    by_cases hα : α.val = 0
    · simp only [U, hα, ↓reduceIte, hasComplexMultiIndexWeakDeriv_iff]
      exact ⟨hasMultiIndexWeakDeriv_zero_index (locallyIntegrableOn_const _),
        hasMultiIndexWeakDeriv_zero_index (locallyIntegrableOn_const _)⟩
    · have hre_z : (fun x : Euclid3 ↦ (U α x).re) = fun _ ↦ 0 := by ext x; simp [U, hα]
      have him_z : (fun x : Euclid3 ↦ (U α x).im) = fun _ ↦ 0 := by ext x; simp [U, hα]
      rw [hasComplexMultiIndexWeakDeriv_iff, hre_z, him_z]
      exact ⟨hasMultiIndexWeakDeriv_const_zero_of_ne hα 1,
        hasMultiIndexWeakDeriv_const_zero_of_ne hα 0⟩
  refine ⟨u, U, hu_ne, hjet, fun _ α ↦ ?_⟩
  have hconst_slob (c : ℝ) :
      MemSlobodeckij 3 (s - ⌊s⌋₊) 2 (ball (0 : Euclid3) 1) volume (fun _ ↦ c) := by
    rw [memSlobodeckij_iff, gagliardoSeminorm_const 3 _ zero_lt_two]
    exact ⟨memLp_const c, ENNReal.zero_lt_top⟩
  by_cases hα : α.val = 0
  · exact ⟨by simpa [U, hα] using hconst_slob 1, by simp [U, hα]⟩
  · exact ⟨by simp [U, hα], by simp [U, hα]⟩

/-- Negative witness: constant $1$ admits no fractional Sobolev jet on $\mathbb{R}^3$. -/
theorem not_hasComplexFractionalSobolevJetOn_const_one_univ (s : ℝ)
    (U : multiIndicesLe 3 ⌊s⌋₊ → Euclid3 → ℂ) :
    ¬ HasComplexFractionalSobolevJetOn univ s (fun _ ↦ 1) U :=
  fun h ↦ not_hasComplexSobolevJetScalarOn_const_one_univ ⌊s⌋₊ U h.1

end RightHexahedraAndFractionalJets

end MeasureTheory

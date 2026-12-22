module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic

import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Regular Exterior Domains and Retarded and Helmholtz Single-Layer Potentials in `ℝ³`

Foundational carriers, differential operators, boundary integral potentials, and radiation
conditions for three-dimensional time-domain acoustic and frequency-domain Helmholtz exterior
scattering on Lipschitz, `C²`, and `C^∞` domains.

## Main declarations

* `Set.IsContDiffDomain`: open subsets whose frontier admits local tangent `C^n` epigraph boundary
  charts in rigid coordinates (`n = 2` for `C²` domains, `n = ∞` for smooth domains), complementing
  `Set.IsLipschitzDomain`.
* `TauCeti.newtonianBoundaryIntegral`: weakly singular Newtonian single-layer integral
  `∫ y in S, (4 * π * ‖x - y‖)⁻¹ ∂μHE[2]` on `ℝ³`.
* `TauCeti.acousticWaveOp`, `TauCeti.SatisfiesClassicalWaveEq`: three-dimensional acoustic wave
  operator `c⁻¹ ^ 2 * ∂_{tt} u - Δ_x u` and classical `C²` wave equation predicate.
* `TauCeti.retardedSingleLayerPotential`, `TauCeti.SolvesRetardedSingleLayerBIE`,
  `TauCeti.IsCausalExteriorWaveSolution`: Kirchhoff retarded single-layer potential on `frontier D`,
  retarded boundary integral equation, and causal classical exterior Dirichlet wave solution with
  finite local `L²` energy up to `frontier D`.
* `TauCeti.outgoingHelmholtzKernel`, `TauCeti.helmholtzSingleLayerOn`,
  `TauCeti.helmholtzSingleLayerPotential`, `TauCeti.SatisfiesOutgoingSommerfeld`: outgoing 3D
  Helmholtz fundamental solution `exp (-i (ξ / c) ‖x - y‖) / (4 * π * ‖x - y‖)`, Helmholtz
  single-layer potential, and outgoing Sommerfeld radiation condition.
-/

public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### Smooth (`C^n`, `C²`, `C^∞`) epigraph boundary domains -/

namespace Set

section ContDiffDomain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An open set `Ω ⊆ F` is a **`C^n` domain** modeled on tangential space `E` if every boundary
point `x₀ ∈ frontier Ω` admits an affine isometry `e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)` with `e x₀ = 0`,
a local boundary function `φ : E → ℝ` of class `C^n` at `0` satisfying `φ 0 = 0` and
`fderiv ℝ φ 0 = 0`, and positive cylinder radii `a, b > 0` such that inside `normalCylinder a b`,
`Ω` is the strict epigraph `{z | φ z.snd < z.fst}`. -/
def IsContDiffDomain (n : WithTop ℕ∞) (Ω : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω,
    ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
      e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ n φ 0 ∧ fderiv ℝ φ 0 = 0 ∧
        ∀ z ∈ TauCeti.normalCylinder a b, e.symm z ∈ Ω ↔ φ z.snd < z.fst

/-- Definitional unfolding of `Set.IsContDiffDomain`. -/
theorem isContDiffDomain_def (n : WithTop ℕ∞) (Ω : Set F) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Ω.IsContDiffDomain n E =
      (IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω,
        ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
          e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ n φ 0 ∧ fderiv ℝ φ 0 = 0 ∧
            ∀ z ∈ TauCeti.normalCylinder a b, e.symm z ∈ Ω ↔ φ z.snd < z.fst) := by
  rw [IsContDiffDomain]

@[simp, grind =]
theorem isContDiffDomain_iff {n : WithTop ℕ∞} {Ω : Set F} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Ω.IsContDiffDomain n E ↔
      IsOpen Ω ∧ ∀ x₀ ∈ frontier Ω,
        ∃ (e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ) (a b : ℝ),
          e x₀ = 0 ∧ 0 < a ∧ 0 < b ∧ φ 0 = 0 ∧ ContDiffAt ℝ n φ 0 ∧ fderiv ℝ φ 0 = 0 ∧
            ∀ z ∈ TauCeti.normalCylinder a b, e.symm z ∈ Ω ↔ φ z.snd < z.fst := by
  rw [IsContDiffDomain]

/-- Openness projection from `Set.IsContDiffDomain`. -/
theorem IsContDiffDomain.isOpen {n : WithTop ℕ∞} {Ω : Set F} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (h : Ω.IsContDiffDomain n E) : IsOpen Ω :=
  h.1

/-- Monotonicity of `Set.IsContDiffDomain` in the smoothness order `n`. -/
theorem IsContDiffDomain.mono {m n : WithTop ℕ∞} {Ω : Set F} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Ω.IsContDiffDomain n E) (hmn : m ≤ n) : Ω.IsContDiffDomain m E := by
  refine ⟨h.1, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ := h.2 x₀ hx₀
  exact ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ.of_le hmn, hdφ, hgraph⟩

/-- Affine isometries preserve `Set.IsContDiffDomain`. -/
theorem IsContDiffDomain.image_affineIsometryEquiv {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {n : WithTop ℕ∞} {Ω : Set F} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Ω.IsContDiffDomain n E) (g : F ≃ᵃⁱ[ℝ] G) :
    (g '' Ω).IsContDiffDomain n E := by
  refine ⟨g.toHomeomorph.isOpenMap _ h.1, fun y₀ hy₀ ↦ ?_⟩
  rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_frontier Ω, g.coe_toHomeomorph] at hy₀
  obtain ⟨x₀, hx₀, rfl⟩ := hy₀
  obtain ⟨e, φ, a, b, hex, ha, hb, hφ0, hφ, hdφ, hgraph⟩ := h.2 x₀ hx₀
  refine ⟨g.symm.trans e, φ, a, b, by simp [hex], ha, hb, hφ0, hφ, hdφ, fun z hz ↦ ?_⟩
  simpa [g.injective.mem_set_image] using hgraph z hz

end ContDiffDomain

end Set

namespace TauCeti

/-! ### Newtonian boundary integral in `ℝ³` -/

section NewtonianBoundary

/-- Weakly singular Newtonian single-layer integral
`E_S(x) = ∫ y in S, (4 * π * ‖x - y‖)⁻¹ ∂μHE[2]` over a subset `S ⊆ ℝ³`. -/
def newtonianBoundaryIntegral (S : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y in S, (4 * Real.pi * ‖x - y‖)⁻¹ ∂μHE[2]

/-- Definitional unfolding of `TauCeti.newtonianBoundaryIntegral`. -/
theorem newtonianBoundaryIntegral_def (S : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianBoundaryIntegral S x = ∫ y in S, (4 * Real.pi * ‖x - y‖)⁻¹ ∂μHE[2] := by
  rw [newtonianBoundaryIntegral]

@[simp, grind =]
theorem newtonianBoundaryIntegral_empty (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianBoundaryIntegral ∅ x = 0 := by
  simp [newtonianBoundaryIntegral_def]

/-- `newtonianBoundaryIntegral` agrees with integrating `TauCeti.newtonianKernel 3 (x - y)` against
`μHE[2]`. -/
theorem newtonianBoundaryIntegral_eq_integral_newtonianKernel
    (S : Set (EuclideanSpace ℝ (Fin 3))) (x : EuclideanSpace ℝ (Fin 3)) :
    newtonianBoundaryIntegral S x = ∫ y in S, newtonianKernel 3 (x - y) ∂μHE[2] := by
  simp_rw [newtonianBoundaryIntegral_def, newtonianKernel_three]

/-- Nonnegativity of `newtonianBoundaryIntegral`. -/
theorem newtonianBoundaryIntegral_nonneg (S : Set (EuclideanSpace ℝ (Fin 3)))
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ newtonianBoundaryIntegral S x :=
  integral_nonneg fun _ ↦ by positivity

/-- Every nonempty bounded open set in a nontrivial finite-dimensional real normed space has a
nonempty compact frontier. -/
theorem isCompact_and_nonempty_frontier_of_nonempty_isBounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {D : Set E} (hD_ne : D.Nonempty) (hD_open : IsOpen D) (hD_bdd : Bornology.IsBounded D) :
    IsCompact (frontier D) ∧ (frontier D).Nonempty := by
  refine ⟨(hD_bdd.isCompact_closure).of_isClosed_subset isClosed_frontier frontier_subset_closure,
    ?_⟩
  by_contra hempty
  rw [not_nonempty_iff_eq_empty, frontier, hD_open.interior_eq, sdiff_eq_empty] at hempty
  have hclosed : IsClosed D :=
    closure_eq_iff_isClosed.mp (Subset.antisymm hempty subset_closure)
  have huniv : D = univ := (isClopen_iff.mp ⟨hclosed, hD_open⟩).resolve_left hD_ne.ne_empty
  obtain ⟨R, hR⟩ := (huniv ▸ hD_bdd).subset_ball (0 : E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hc_pos : 0 < (max R 0 + 1) / ‖v‖ := div_pos (by positivity) hv_pos
  have hx : ‖((max R 0 + 1) / ‖v‖) • v‖ < R := mem_ball_zero_iff.mp (hR (mem_univ _))
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le, div_mul_cancel₀ _ hv_pos.ne'] at hx
  linarith [le_max_left R 0]

/-- Strictly positive distance to `frontier D` for any point outside `frontier D` when `frontier D`
is nonempty. -/
theorem infDist_frontier_pos_of_notMem {E : Type*} [NormedAddCommGroup E] {D : Set E} {x : E}
    (hne : (frontier D).Nonempty) (hx : x ∉ frontier D) :
    0 < infDist x (frontier D) :=
  (isClosed_frontier.notMem_iff_infDist_pos hne).mp hx

/-- Pointwise upper bound `(4 * π * ‖x - y‖)⁻¹ ≤ (4 * π * infDist x (frontier D))⁻¹` for every
`y ∈ frontier D` and `x ∉ frontier D`. -/
theorem newtonianKernel_le_of_notMem_frontier {D : Set (EuclideanSpace ℝ (Fin 3))}
    {x y : EuclideanSpace ℝ (Fin 3)} (hne : (frontier D).Nonempty)
    (hx : x ∉ frontier D) (hy : y ∈ frontier D) :
    (4 * Real.pi * ‖x - y‖)⁻¹ ≤ (4 * Real.pi * infDist x (frontier D))⁻¹ := by
  have hd_pos : 0 < infDist x (frontier D) := infDist_frontier_pos_of_notMem hne hx
  have hd_le : infDist x (frontier D) ≤ ‖x - y‖ := by
    simpa only [dist_eq_norm] using infDist_le_dist_of_mem hy
  exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hd_le (by positivity))

end NewtonianBoundary

/-! ### Acoustic wave operator and classical exterior Dirichlet wave solutions -/

section WaveOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Three-dimensional (and general finite-dimensional Euclidean) acoustic wave operator
`□_c u(x, t) = c⁻¹ ^ 2 * ∂_{tt} u(x, t) - Δ_x u(x, t)`. -/
def acousticWaveOp (c : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) : ℝ :=
  c⁻¹ ^ 2 * iteratedDeriv 2 (u x) t - Δ (fun y ↦ u y t) x

/-- Definitional unfolding of `TauCeti.acousticWaveOp`. -/
theorem acousticWaveOp_def (c : ℝ) (u : E → ℝ → ℝ) (x : E) (t : ℝ) :
    acousticWaveOp c u x t = c⁻¹ ^ 2 * iteratedDeriv 2 (u x) t - Δ (fun y ↦ u y t) x := by
  rw [acousticWaveOp]

@[simp, grind =]
theorem acousticWaveOp_zero (c : ℝ) (x : E) (t : ℝ) :
    acousticWaveOp c (fun _ _ ↦ (0 : ℝ)) x t = 0 := by
  simp [acousticWaveOp_def]

/-- Constant fields are annihilated by `acousticWaveOp`. -/
theorem acousticWaveOp_const (c a : ℝ) (x : E) (t : ℝ) :
    acousticWaveOp c (fun _ _ ↦ a) x t = 0 := by
  simp [acousticWaveOp_def, InnerProductSpace.laplacian_const, iteratedDeriv_const]

/-- Classical homogeneous acoustic wave equation `□_c u = 0` on `Ω × ℝ`, requiring `c > 0` and
joint `C²` regularity on `Ω × ℝ`. -/
def SatisfiesClassicalWaveEq (c : ℝ) (u : E → ℝ → ℝ) (Ω : Set E) : Prop :=
  0 < c ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ univ) ∧
    ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOp c u x t = 0

/-- Definitional unfolding of `TauCeti.SatisfiesClassicalWaveEq`. -/
theorem satisfiesClassicalWaveEq_def (c : ℝ) (u : E → ℝ → ℝ) (Ω : Set E) :
    SatisfiesClassicalWaveEq c u Ω =
      (0 < c ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ univ) ∧
        ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOp c u x t = 0) := by
  rw [SatisfiesClassicalWaveEq]

@[simp, grind =]
theorem satisfiesClassicalWaveEq_iff {c : ℝ} {u : E → ℝ → ℝ} {Ω : Set E} :
    SatisfiesClassicalWaveEq c u Ω ↔
      0 < c ∧ ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ univ) ∧
        ∀ x ∈ Ω, ∀ t : ℝ, acousticWaveOp c u x t = 0 := by
  rw [SatisfiesClassicalWaveEq]

/-- Restriction of `SatisfiesClassicalWaveEq` to a smaller spatial domain. -/
theorem SatisfiesClassicalWaveEq.mono {c : ℝ} {u : E → ℝ → ℝ} {Ω₁ Ω₂ : Set E}
    (h : SatisfiesClassicalWaveEq c u Ω₂) (hsub : Ω₁ ⊆ Ω₂) :
    SatisfiesClassicalWaveEq c u Ω₁ :=
  ⟨h.1, h.2.1.mono (prod_mono_left hsub), fun x hx t ↦ h.2.2 x (hsub hx) t⟩

/-- Constant fields satisfy `SatisfiesClassicalWaveEq` for any `c > 0`. -/
theorem satisfiesClassicalWaveEq_const {c : ℝ} (hc : 0 < c) (a : ℝ) (Ω : Set E) :
    SatisfiesClassicalWaveEq c (fun _ _ ↦ a) Ω :=
  ⟨hc, contDiffOn_const, fun x _ t ↦ acousticWaveOp_const c a x t⟩

/-- On an open spatial domain `Ω`, `SatisfiesClassicalWaveEq` yields temporal `C²` regularity at
every `(x, t) ∈ Ω × ℝ`. -/
theorem SatisfiesClassicalWaveEq.contDiffAt_time {c : ℝ} {u : E → ℝ → ℝ} {Ω : Set E}
    (h : SatisfiesClassicalWaveEq c u Ω) (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    ContDiffAt ℝ 2 (u x) t := by
  have hcd : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) :=
    h.2.1.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  exact hcd.comp t (contDiffAt_const.prodMk contDiffAt_id)

/-- On an open spatial domain `Ω`, `SatisfiesClassicalWaveEq` yields spatial `C²` regularity at
every `(x, t) ∈ Ω × ℝ`. -/
theorem SatisfiesClassicalWaveEq.contDiffAt_space {c : ℝ} {u : E → ℝ → ℝ} {Ω : Set E}
    (h : SatisfiesClassicalWaveEq c u Ω) (hΩ : IsOpen Ω) {x : E} (hx : x ∈ Ω) (t : ℝ) :
    ContDiffAt ℝ 2 (fun y ↦ u y t) x := by
  have hcd : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) :=
    h.2.1.contDiffAt ((hΩ.prod isOpen_univ).mem_nhds ⟨hx, trivial⟩)
  exact hcd.comp x (contDiffAt_id.prodMk contDiffAt_const)

end WaveOperator

/-! ### Retarded single-layer potential, BIE, and causal exterior wave solutions in `ℝ³` -/

section RetardedPotential

/-- Kirchhoff retarded single-layer potential
`(𝒮_D g)(x, t) = ∫ y in frontier D, g (t - c⁻¹ * ‖x - y‖) y / (4 * π * ‖x - y‖) ∂μHE[2]` on
`frontier D ⊆ ℝ³`. -/
def retardedSingleLayerPotential (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∫ y in frontier D, g (t - c⁻¹ * ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) ∂μHE[2]

/-- Definitional unfolding of `TauCeti.retardedSingleLayerPotential`. -/
theorem retardedSingleLayerPotential_def (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    retardedSingleLayerPotential D c g x t =
      ∫ y in frontier D, g (t - c⁻¹ * ‖x - y‖) y / (4 * Real.pi * ‖x - y‖) ∂μHE[2] := by
  rw [retardedSingleLayerPotential]

@[simp, grind =]
theorem retardedSingleLayerPotential_zero (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    retardedSingleLayerPotential D c (fun _ _ ↦ 0) x t = 0 := by
  simp [retardedSingleLayerPotential_def]

/-- Predicate asserting that `g` solves the sound-soft retarded single-layer boundary integral
equation `(𝒮_D g)(x, t) = -uInc x t` for all `x ∈ frontier D` and `t ∈ ℝ`. -/
def SolvesRetardedSingleLayerBIE (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ∀ x ∈ frontier D, ∀ t : ℝ, retardedSingleLayerPotential D c g x t = -uInc x t

/-- Definitional unfolding of `TauCeti.SolvesRetardedSingleLayerBIE`. -/
theorem solvesRetardedSingleLayerBIE_def (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ) (uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    SolvesRetardedSingleLayerBIE D c g uInc =
      (∀ x ∈ frontier D, ∀ t : ℝ, retardedSingleLayerPotential D c g x t = -uInc x t) := by
  rw [SolvesRetardedSingleLayerBIE]

@[simp, grind =]
theorem solvesRetardedSingleLayerBIE_iff {D : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    {g : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} {uInc : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} :
    SolvesRetardedSingleLayerBIE D c g uInc ↔
      ∀ x ∈ frontier D, ∀ t : ℝ, retardedSingleLayerPotential D c g x t = -uInc x t := by
  rw [SolvesRetardedSingleLayerBIE]

/-- Causal classical exterior Dirichlet wave solution `u : ℝ³ → ℝ → ℝ` for `(D, c, uInc)`:
1. `(x, t) ↦ u x t` is jointly continuous on `(interior D)ᶜ × ℝ`;
2. `u` satisfies the classical `C²` wave equation `□_c u = 0` on `(closure D)ᶜ × ℝ`;
3. `u x t = -uInc x t` for all `x ∈ frontier D` and `t ∈ ℝ`;
4. `u` is causal (`∃ t₀, ∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0`);
5. `u` has finite local `L²` energy up to `frontier D` on `(ball 0 R \ closure D) × (-∞, T]` for
   every `R > 0` and `T ∈ ℝ`. -/
def IsCausalExteriorWaveSolution (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) ((interior D)ᶜ ×ˢ univ) ∧
  SatisfiesClassicalWaveEq c u (closure D)ᶜ ∧
  (∀ x ∈ frontier D, ∀ t : ℝ, u x t = -uInc x t) ∧
  (∃ t₀ : ℝ, ∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
  (∀ (R : ℝ), 0 < R → ∀ T : ℝ,
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) 2
      (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)) ∧
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) 2
      (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)))

/-- Definitional unfolding of `TauCeti.IsCausalExteriorWaveSolution`. -/
theorem isCausalExteriorWaveSolution_def (D : Set (EuclideanSpace ℝ (Fin 3))) (c : ℝ)
    (uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) :
    IsCausalExteriorWaveSolution D c uInc u =
      (ContinuousOn (Function.uncurry u) ((interior D)ᶜ ×ˢ univ) ∧
        SatisfiesClassicalWaveEq c u (closure D)ᶜ ∧
        (∀ x ∈ frontier D, ∀ t : ℝ, u x t = -uInc x t) ∧
        (∃ t₀ : ℝ, ∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
        (∀ (R : ℝ), 0 < R → ∀ T : ℝ,
          MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) 2
            (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)) ∧
          MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) 2
            (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)))) := by
  rw [IsCausalExteriorWaveSolution]

@[simp, grind =]
theorem isCausalExteriorWaveSolution_iff {D : Set (EuclideanSpace ℝ (Fin 3))} {c : ℝ}
    {uInc u : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} :
    IsCausalExteriorWaveSolution D c uInc u ↔
      ContinuousOn (Function.uncurry u) ((interior D)ᶜ ×ˢ univ) ∧
        SatisfiesClassicalWaveEq c u (closure D)ᶜ ∧
        (∀ x ∈ frontier D, ∀ t : ℝ, u x t = -uInc x t) ∧
        (∃ t₀ : ℝ, ∀ x ∈ (interior D)ᶜ, ∀ t ≤ t₀, u x t = 0) ∧
        (∀ (R : ℝ), 0 < R → ∀ T : ℝ,
          MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ fderiv ℝ (fun y ↦ u y p.2) p.1) 2
            (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T)) ∧
          MemLp (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ deriv (u p.1) p.2) 2
            (volume.restrict ((ball 0 R \ closure D) ×ˢ Iic T))) := by
  rw [IsCausalExteriorWaveSolution]

/-- Zero field is a causal classical exterior wave solution for zero incident data when `c > 0`. -/
theorem isCausalExteriorWaveSolution_zero (D : Set (EuclideanSpace ℝ (Fin 3))) {c : ℝ}
    (hc : 0 < c) :
    IsCausalExteriorWaveSolution D c (fun _ _ ↦ 0) (fun _ _ ↦ 0) :=
  ⟨continuousOn_const, satisfiesClassicalWaveEq_const hc 0 _, fun _ _ _ ↦ by simp,
    ⟨0, fun _ _ _ _ ↦ rfl⟩, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩

end RetardedPotential

/-! ### Outgoing 3D Helmholtz kernel, single-layer potential, and Sommerfeld radiation -/

section HelmholtzAndSommerfeld

/-- Outgoing three-dimensional Helmholtz fundamental solution
`Ĝ_c(x, y; ξ) = exp (-i * (ξ / c) * ‖x - y‖) / (4 * π * ‖x - y‖)` (equal to `0` on `x = y`). -/
def outgoingHelmholtzKernel (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) : ℂ :=
  Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ)) /
    ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ)

/-- Definitional unfolding of `TauCeti.outgoingHelmholtzKernel`. -/
theorem outgoingHelmholtzKernel_def (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    outgoingHelmholtzKernel c x y ξ =
      Complex.exp (-Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ)) /
        ((4 * Real.pi * ‖x - y‖ : ℝ) : ℂ) := by
  rw [outgoingHelmholtzKernel]

@[simp, grind =]
theorem outgoingHelmholtzKernel_self (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    outgoingHelmholtzKernel c x x ξ = 0 := by
  simp [outgoingHelmholtzKernel_def]

/-- Symmetry of `outgoingHelmholtzKernel` in `x` and `y`. -/
theorem outgoingHelmholtzKernel_comm (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    outgoingHelmholtzKernel c x y ξ = outgoingHelmholtzKernel c y x ξ := by
  simp only [outgoingHelmholtzKernel_def, norm_sub_rev]

/-- Pointwise modulus `‖Ĝ_c(x, y; ξ)‖ = (4 * π * ‖x - y‖)⁻¹`. -/
@[simp, grind =]
theorem norm_outgoingHelmholtzKernel (c : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) (ξ : ℝ) :
    ‖outgoingHelmholtzKernel c x y ξ‖ = (4 * Real.pi * ‖x - y‖)⁻¹ := by
  rw [outgoingHelmholtzKernel_def, norm_div,
    show -Complex.I * ((ξ / c : ℝ) : ℂ) * (‖x - y‖ : ℂ) =
      ((-(ξ / c * ‖x - y‖) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_div]

/-- Helmholtz single-layer potential over a subset `S ⊆ ℝ³` with respect to `μHE[2]`:
`∫ y in S, outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]`. -/
def helmholtzSingleLayerOn (S : Set (EuclideanSpace ℝ (Fin 3))) (c ξ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ∫ y in S, outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]

/-- Definitional unfolding of `TauCeti.helmholtzSingleLayerOn`. -/
theorem helmholtzSingleLayerOn_def (S : Set (EuclideanSpace ℝ (Fin 3))) (c ξ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    helmholtzSingleLayerOn S c ξ φ x =
      ∫ y in S, outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2] := by
  rw [helmholtzSingleLayerOn]

@[simp, grind =]
theorem helmholtzSingleLayerOn_zero (S : Set (EuclideanSpace ℝ (Fin 3))) (c ξ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    helmholtzSingleLayerOn S c ξ (fun _ ↦ 0) x = 0 := by
  simp [helmholtzSingleLayerOn_def]

/-- Boundary Helmholtz single-layer potential on `frontier D ⊆ ℝ³`:
`(Ŝ_{D, c, ξ} φ)(x) = ∫ y in frontier D, outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2]`. -/
def helmholtzSingleLayerPotential (D : Set (EuclideanSpace ℝ (Fin 3))) (c ξ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  helmholtzSingleLayerOn (frontier D) c ξ φ x

/-- Definitional unfolding of `TauCeti.helmholtzSingleLayerPotential`. -/
theorem helmholtzSingleLayerPotential_def (D : Set (EuclideanSpace ℝ (Fin 3))) (c ξ : ℝ)
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    helmholtzSingleLayerPotential D c ξ φ x =
      ∫ y in frontier D, outgoingHelmholtzKernel c x y ξ * φ y ∂μHE[2] := by
  rw [helmholtzSingleLayerPotential, helmholtzSingleLayerOn]

@[simp, grind =]
theorem helmholtzSingleLayerPotential_zero (D : Set (EuclideanSpace ℝ (Fin 3))) (c ξ : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    helmholtzSingleLayerPotential D c ξ (fun _ ↦ 0) x = 0 := by
  simp [helmholtzSingleLayerPotential_def]

/-- Outgoing Sommerfeld radiation condition in `ℝ³` (for the `e^{-i ξ t}` Fourier convention at
wavenumber `k = ξ / c`), guarded by eventual `ℝ`-differentiability outside a compact set:
`lim_{‖x‖ → ∞} ‖x‖ * ‖D_ℝ v(x)(x / ‖x‖) + i (ξ / c) v(x)‖ = 0`. -/
def SatisfiesOutgoingSommerfeld (c ξ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℂ) : Prop :=
  (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ v x) ∧
    Tendsto
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * v x‖)
      (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0)

/-- Definitional unfolding of `TauCeti.SatisfiesOutgoingSommerfeld`. -/
theorem satisfiesOutgoingSommerfeld_def (c ξ : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℂ) :
    SatisfiesOutgoingSommerfeld c ξ v =
      ((∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ v x) ∧
        Tendsto
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * v x‖)
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0)) := by
  rw [SatisfiesOutgoingSommerfeld]

@[simp, grind =]
theorem satisfiesOutgoingSommerfeld_iff {c ξ : ℝ} {v : EuclideanSpace ℝ (Fin 3) → ℂ} :
    SatisfiesOutgoingSommerfeld c ξ v ↔
      (∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 3)), DifferentiableAt ℝ v x) ∧
        Tendsto
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ‖x‖ * ‖fderiv ℝ v x (‖x‖⁻¹ • x) + Complex.I * ((ξ / c : ℝ) : ℂ) * v x‖)
          (cocompact (EuclideanSpace ℝ (Fin 3))) (𝓝 0) := by
  rw [SatisfiesOutgoingSommerfeld]

/-- Zero field satisfies `SatisfiesOutgoingSommerfeld`. -/
theorem satisfiesOutgoingSommerfeld_zero (c ξ : ℝ) :
    SatisfiesOutgoingSommerfeld c ξ (fun _ ↦ 0) :=
  ⟨Eventually.of_forall fun _ ↦ differentiableAt_const 0, by simp⟩

end HelmholtzAndSommerfeld

end TauCeti

end

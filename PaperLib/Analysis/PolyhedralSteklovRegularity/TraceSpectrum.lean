/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.TraceCompactness
public import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc
import TauCeti.Analysis.InnerProductSpace.Schmidt
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Order.Northcott.Enumeration

/-!
# Robin--Steklov Coercivity, Harmonic Splitting, and the Discrete Steklov Eigenbasis

This module develops the variational spectral theory of the classical Steklov eigenvalue problem
`-\Delta u = 0` in `\Omega`, `\partial_\nu u = \sigma u` on `\partial\Omega` on bounded Lipschitz
domains `\Omega \subset \mathbb{R} \times E` equipped with `TauCeti.W1p.frontierTrace` into
`L^2(\partial\Omega, \mu_{\partial\Omega})`:

1. Bundled Dirichlet gradient form `TauCeti.dirichletGradFormL`, `\beta`-shifted Robin--Steklov
   bilinear form `TauCeti.robinSteklovFormL`, weak harmonicity `TauCeti.IsWeaklyHarmonicH1` and its
   closed subspace `TauCeti.weakHarmonicSubmodule`, Dirichlet-to-Neumann quadratic energy
   `TauCeti.dirichletToNeumannEnergy`, and variational Steklov eigenfunctions and eigenvalues.
2. Friedrichs--Maz'ya Robin coercivity `TauCeti.isCoercive_robinSteklovFormL` for `\beta > 0` on
   nonempty bounded preconnected Lipschitz domains via Peetre's compact-error estimate, and unique
   `\mathcal{E}_\Omega`-orthogonal harmonic trace splitting
   `TauCeti.existsUnique_harmonicTraceSplitting` minimizing Dirichlet energy at prescribed trace.
3. Spectral nonnegativity, Robin shift equivalence, simplicity of `\sigma_0 = 0` on preconnected
   domains, existence of a complete orthonormal Steklov eigenbasis in
   `L^2(\partial\Omega, \mu_{\partial\Omega})` with
   `0 = \sigma_0 < \sigma_1 \le \cdots \to +\infty`,
   sharp boundary Poincar\'e--Wirtinger inequality, and concrete positive and negative witnesses on
   the planar Euclidean unit disc `TauCeti.unitDisc`.

## Main declarations

* `TauCeti.dirichletGradFormL`, `TauCeti.robinSteklovFormL`: bundled Dirichlet and `\beta`-shifted
  Robin--Steklov continuous symmetric bilinear forms on `H^1(\Omega)`.
* `TauCeti.IsWeaklyHarmonicH1`, `TauCeti.weakHarmonicSubmodule`, `TauCeti.dirichletToNeumannEnergy`:
  weak harmonicity in `H^1(\Omega)`, its closed subspace `\mathcal{H}(\Omega)`, and DtN energy.
* `TauCeti.IsSteklovEigenfunction`, `TauCeti.IsSteklovEigenvalue`: variational Steklov
  eigenfunctions and eigenvalues.
* `TauCeti.isCoercive_robinSteklovFormL`: Friedrichs--Maz'ya coercivity of `robinSteklovFormL` for
  `\beta > 0` on nonempty bounded preconnected Lipschitz domains.
* `TauCeti.existsUnique_harmonicTraceSplitting`: unique orthogonal decomposition
  `u = u_0 + u_{\mathrm{harm}}` in `H_0^1(\Omega) \oplus \mathcal{H}(\Omega)` and Dirichlet energy
  minimization over prescribed boundary trace.
* `TauCeti.IsSteklovEigenfunction.isWeaklyHarmonicH1`, `TauCeti.nonneg_of_isSteklovEigenvalue`,
  `TauCeti.isSteklovEigenvalue_iff_robinSteklovFormL`, `TauCeti.isSteklovEigenvalue_zero`,
  `TauCeti.isSteklovEigenfunction_zero_iff`: weak harmonicity, spectral nonnegativity, Robin shift
  characterization, and constant ground state at `\sigma_0 = 0`.
* `TauCeti.exists_hilbertBasis_nat_isSteklovEigenvalue`: complete orthonormal Steklov eigenbasis in
  `L^2(\partial\Omega, \mu_{\partial\Omega})` and sharp boundary Poincar\'e--Wirtinger inequality.
* `TauCeti.unitDisc_isSteklovEigenvalue_zero`, `TauCeti.unitDisc_exists_pos_isSteklovEigenvalue`,
  `TauCeti.unitDisc_not_isSteklovEigenvalue_neg_one`,
  `TauCeti.unitDisc_exists_isWeaklyHarmonicH1_and_not`,
  `TauCeti.unitDisc_exists_isSteklovEigenfunction_and_not`: concrete `[Nontrivial]` witnesses on
  `TauCeti.unitDisc`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

namespace TauCeti

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Robin-shifted Dirichlet forms, weak harmonicity, and Steklov eigenvalues -/

section VariationalDefinitions

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Dirichlet gradient bilinear form**
`\mathcal{E}_\Omega(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)}`
bundled as a continuous bilinear map on `H^1(\Omega)`. -/
def dirichletGradFormL (Ω : Opens X) : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.toSesqForm (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))).comp
    (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))

/-- Definitional formula for `dirichletGradFormL`. -/
theorem dirichletGradFormL_def (Ω : Opens X) :
    dirichletGradFormL Ω =
      (ContinuousLinearMap.toSesqForm (W1p.gradient (mu := volume) (Omega := Ω) (p := 2))).comp
        (W1p.gradient (mu := volume) (Omega := Ω) (p := 2)) := by rfl

/-- Evaluation of `dirichletGradFormL` as the `L^2(\Omega)` inner product of weak gradients. -/
@[simp, grind =]
theorem dirichletGradFormL_apply (Ω : Opens X) (u v : W1p volume Ω 2) :
    dirichletGradFormL Ω u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by simp [dirichletGradFormL]

/-- Symmetry of the Dirichlet gradient bilinear form on `H^1(\Omega)`. -/
theorem dirichletGradFormL_symm (Ω : Opens X) (u v : W1p volume Ω 2) :
    dirichletGradFormL Ω u v = dirichletGradFormL Ω v u := by simp [real_inner_comm]

/-- Diagonal evaluation of `dirichletGradFormL` as the squared `L^2(\Omega)` gradient norm. -/
theorem dirichletGradFormL_self_eq_norm_sq (Ω : Opens X) (u : W1p volume Ω 2) :
    dirichletGradFormL Ω u u = ‖W1p.gradient u‖ ^ 2 := by
  rw [dirichletGradFormL_apply, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `dirichletGradFormL` along the diagonal on `H^1(\Omega)`. -/
theorem dirichletGradFormL_self_nonneg (Ω : Opens X) (u : W1p volume Ω 2) :
    0 ≤ dirichletGradFormL Ω u u := by rw [dirichletGradFormL_self_eq_norm_sq]; exact sq_nonneg _

/-- **Weak harmonicity in `H^1(\Omega)`**: `u \in H^1(\Omega)` is weakly harmonic if its weak
gradient is `L^2(\Omega)`-orthogonal to `\nabla w` for every `w \in H_0^1(\Omega)`. -/
def IsWeaklyHarmonicH1 {Ω : Opens X} (u : W1p volume Ω 2) : Prop :=
  ∀ w : W1p0 volume Ω 2, ⟪W1p.gradient u, W1p.gradient (w : W1p volume Ω 2)⟫_ℝ = 0

/-- Definitional unfolding of `IsWeaklyHarmonicH1`. -/
@[simp, grind =]
theorem isWeaklyHarmonicH1_iff {Ω : Opens X} (u : W1p volume Ω 2) :
    IsWeaklyHarmonicH1 u ↔
      ∀ w : W1p0 volume Ω 2, ⟪W1p.gradient u, W1p.gradient (w : W1p volume Ω 2)⟫_ℝ = 0 := Iff.rfl

/-- **Submodule of weakly harmonic `H^1(\Omega)` functions** `\mathcal{H}(\Omega)`. -/
def weakHarmonicSubmodule (Ω : Opens X) : Submodule ℝ (W1p volume Ω 2) :=
  ⨅ w : W1p0 volume Ω 2,
    LinearMap.ker ((dirichletGradFormL Ω).flip (w : W1p volume Ω 2)).toLinearMap

/-- Definitional formula for `weakHarmonicSubmodule`. -/
theorem weakHarmonicSubmodule_def (Ω : Opens X) :
    weakHarmonicSubmodule Ω =
      ⨅ w : W1p0 volume Ω 2,
        LinearMap.ker ((dirichletGradFormL Ω).flip (w : W1p volume Ω 2)).toLinearMap := by rfl

/-- Membership in `weakHarmonicSubmodule` is equivalent to `IsWeaklyHarmonicH1`. -/
@[simp, grind =]
theorem mem_weakHarmonicSubmodule_iff {Ω : Opens X} (u : W1p volume Ω 2) :
    u ∈ weakHarmonicSubmodule Ω ↔ IsWeaklyHarmonicH1 u := by
  simp [weakHarmonicSubmodule, IsWeaklyHarmonicH1]

/-- The weakly harmonic subspace `\mathcal{H}(\Omega)` is closed in `H^1(\Omega)`. -/
theorem isClosed_weakHarmonicSubmodule (Ω : Opens X) :
    IsClosed (weakHarmonicSubmodule Ω : Set (W1p volume Ω 2)) := by
  rw [weakHarmonicSubmodule_def, Submodule.coe_iInf]
  exact isClosed_iInter fun w ↦ ((dirichletGradFormL Ω).flip (w : W1p volume Ω 2)).isClosed_ker

/-- **Dirichlet-to-Neumann quadratic energy**
`\mathcal{Q}_{\mathrm{DtN}}(u) = \mathcal{E}_\Omega(u, u)` of `u \in H^1(\Omega)`. -/
def dirichletToNeumannEnergy {Ω : Opens X} (u : W1p volume Ω 2) : ℝ := dirichletGradFormL Ω u u

/-- Definitional formula for `dirichletToNeumannEnergy`. -/
theorem dirichletToNeumannEnergy_def {Ω : Opens X} (u : W1p volume Ω 2) :
    dirichletToNeumannEnergy u = dirichletGradFormL Ω u u := by rfl

/-- Evaluation of `dirichletToNeumannEnergy` as the squared `L^2(\Omega)` gradient norm. -/
@[simp, grind =]
theorem dirichletToNeumannEnergy_apply {Ω : Opens X} (u : W1p volume Ω 2) :
    dirichletToNeumannEnergy u = ‖W1p.gradient u‖ ^ 2 := dirichletGradFormL_self_eq_norm_sq Ω u

/-- Nonnegativity of the Dirichlet-to-Neumann quadratic energy on `H^1(\Omega)`. -/
theorem dirichletToNeumannEnergy_nonneg {Ω : Opens X} (u : W1p volume Ω 2) :
    0 ≤ dirichletToNeumannEnergy u := dirichletGradFormL_self_nonneg Ω u

end VariationalDefinitions

section RobinSteklovDefinitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

/-- **`\beta`-shifted Robin--Steklov bilinear form**
`B_{\Omega, \beta}(u, v) = \langle \nabla u, \nabla v \rangle_{L^2(\Omega)} +
\beta \langle \gamma_\Omega u, \gamma_\Omega v \rangle_{L^2(\partial\Omega)}`
bundled as a continuous bilinear map on `H^1(\Omega)` for a bounded Lipschitz domain `\Omega`. -/
def robinSteklovFormL
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (β : ℝ) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 →L[ℝ] ℝ :=
  let G := Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E))))
  let H := Lp ℝ 2 ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E)))))
  let Bprod : WithLp 2 (G × H) →L[ℝ] WithLp 2 (G × H) →L[ℝ] ℝ :=
    ((ContinuousLinearMap.toSesqForm (WithLp.fstL 2 ℝ G H)).comp (WithLp.fstL 2 ℝ G H) :
      WithLp 2 (G × H) →L[ℝ] WithLp 2 (G × H) →L[ℝ] ℝ) +
    β • (((ContinuousLinearMap.toSesqForm (WithLp.sndL 2 ℝ G H)).comp (WithLp.sndL 2 ℝ G H)) :
      WithLp 2 (G × H) →L[ℝ] WithLp 2 (G × H) →L[ℝ] ℝ)
  let J : W1p volume Ω 2 →L[ℝ] WithLp 2 (G × H) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ G H).symm.toContinuousLinearMap.comp
      ((W1p.gradient (mu := volume) (Omega := Ω) (p := 2)).prod
        (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb))
  Bprod.bilinearComp J J

/-- Pointwise evaluation of `robinSteklovFormL` in terms of gradient and frontier-trace inner
products. -/
@[simp, grind =]
theorem robinSteklovFormL_apply
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (β : ℝ) (u v : W1p volume Ω 2) :
    robinSteklovFormL hΩ hb β u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ +
      β * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by
  simp [robinSteklovFormL]

/-- Expansion of `robinSteklovFormL` via `dirichletGradFormL` and the boundary trace inner
product. -/
theorem robinSteklovFormL_def
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (β : ℝ) (u v : W1p volume Ω 2) :
    robinSteklovFormL hΩ hb β u v = dirichletGradFormL Ω u v +
      β * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by simp

/-- Symmetry of the `\beta`-shifted Robin--Steklov bilinear form on `H^1(\Omega)`. -/
theorem robinSteklovFormL_symm
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (β : ℝ) (u v : W1p volume Ω 2) :
    robinSteklovFormL hΩ hb β u v = robinSteklovFormL hΩ hb β v u := by simp [real_inner_comm]

/-- Diagonal evaluation of `robinSteklovFormL` in terms of `L^2` gradient and trace norms. -/
theorem robinSteklovFormL_self_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (β : ℝ) (u : W1p volume Ω 2) :
    robinSteklovFormL hΩ hb β u u = ‖W1p.gradient u‖ ^ 2 +
      β * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 := by
  rw [robinSteklovFormL_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Nonnegativity of `robinSteklovFormL` along the diagonal when `\beta \ge 0`. -/
theorem robinSteklovFormL_self_nonneg
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {β : ℝ} (hβ : 0 ≤ β) (u : W1p volume Ω 2) :
    0 ≤ robinSteklovFormL hΩ hb β u u := by
  rw [robinSteklovFormL_self_eq]; exact add_nonneg (sq_nonneg _) (mul_nonneg hβ (sq_nonneg _))

/-- Two weakly harmonic functions in `\mathcal{H}(\Omega)` sharing the same frontier trace have the
same Dirichlet-to-Neumann quadratic energy. -/
theorem dirichletToNeumannEnergy_eq_of_frontierTrace_eq
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) {u v : W1p volume Ω 2}
    (hu : IsWeaklyHarmonicH1 u) (hv : IsWeaklyHarmonicH1 v)
    (htr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u =
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v) :
    dirichletToNeumannEnergy u = dirichletToNeumannEnergy v := by
  have hsub0 : u - v ∈ w1p0Submodule volume Ω 2 := by
    rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top hΩ hb,
      map_sub, htr, sub_self]
  let w : W1p0 volume Ω 2 := ⟨u - v, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hsub0⟩
  have h1 : ⟪W1p.gradient u, W1p.gradient (u - v)⟫_ℝ = 0 := hu w
  have h2 : ⟪W1p.gradient v, W1p.gradient (u - v)⟫_ℝ = 0 := hv w
  have hdiff : ⟪W1p.gradient (u - v), W1p.gradient (u - v)⟫_ℝ = 0 := by
    rw [map_sub, inner_sub_left, ← map_sub]
    exact sub_eq_zero.2 (h1.trans h2.symm)
  simp [sub_eq_zero.1 (map_sub W1p.gradient u v ▸ inner_self_eq_zero.1 hdiff)]

/-- **Variational Steklov eigenfunction**: a nonzero `u \in H^1(\Omega)` satisfying
`\langle \nabla u, \nabla v \rangle_{L^2(\Omega)} =
\sigma \langle \gamma_\Omega u, \gamma_\Omega v \rangle_{L^2(\partial\Omega)}`
for every `v \in H^1(\Omega)`. -/
def IsSteklovEigenfunction
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (σ : ℝ) (u : W1p volume Ω 2) : Prop :=
  u ≠ 0 ∧ ∀ v : W1p volume Ω 2, ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
    σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ

/-- Definitional unfolding of `IsSteklovEigenfunction`. -/
@[simp, grind =]
theorem isSteklovEigenfunction_iff
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (σ : ℝ) (u : W1p volume Ω 2) :
    IsSteklovEigenfunction hΩ hb σ u ↔ u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := Iff.rfl

/-- **Variational Steklov eigenvalue**: a real number `\sigma` admitting a Steklov eigenfunction on
`\Omega`. -/
def IsSteklovEigenvalue
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (σ : ℝ) : Prop :=
  ∃ u : W1p volume Ω 2, IsSteklovEigenfunction hΩ hb σ u

/-- Definitional formula for `IsSteklovEigenvalue`. -/
theorem isSteklovEigenvalue_def
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (σ : ℝ) :
    IsSteklovEigenvalue hΩ hb σ = ∃ u : W1p volume Ω 2, IsSteklovEigenfunction hΩ hb σ u := by rfl

/-- Definitional unfolding of `IsSteklovEigenvalue`. -/
@[simp, grind =]
theorem isSteklovEigenvalue_iff
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (σ : ℝ) :
    IsSteklovEigenvalue hΩ hb σ ↔ ∃ u : W1p volume Ω 2, u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
      ⟪W1p.gradient u, W1p.gradient v⟫_ℝ =
        σ * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := Iff.rfl

end RobinSteklovDefinitions

/-! ### Robin coercivity, harmonic trace splitting, and discrete Steklov spectrum -/

section DiscreteSteklovSpectrum

private lemma exists_pos_mul_norm_sq_le_of_compact_error
    {V F₁ F₂ G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [SeminormedAddCommGroup G] [NormedSpace ℝ G]
    (T₁ : V →L[ℝ] F₁) (T₂ : V →L[ℝ] F₂) {K : V →L[ℝ] G} (hK : IsCompactOperator K)
    (hbound : ∀ x : V, ‖x‖ ≤ ‖T₁ x‖ + ‖K x‖)
    (hker : ∀ x : V, T₁ x = 0 → T₂ x = 0 → x = 0) :
    ∃ c > 0, ∀ x : V, c * ‖x‖ ^ 2 ≤ ‖T₁ x‖ ^ 2 + ‖T₂ x‖ ^ 2 := by
  let T := T₁.prod T₂
  have hb (x : V) : ‖x‖ ≤ 1 * ‖T x‖ + ‖K x‖ := by
    have h1 : ‖T₁ x‖ ≤ ‖T x‖ := norm_fst_le (T₁ x, T₂ x)
    linarith [hbound x]
  have hd : Disjoint T.ker (⊤ : Submodule ℝ V) := by
    rw [disjoint_top, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      Prod.mk_eq_zero] at hx
    exact hker x hx.1 hx.2
  obtain ⟨c, hc, hcM⟩ := T.exists_pos_mul_norm_le_of_compact_estimate hK hb isClosed_univ hd
  refine ⟨c ^ 2, sq_pos_of_pos hc, fun x ↦ ?_⟩
  have hx : c ^ 2 * ‖x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (hcM x Submodule.mem_top) 2
  refine hx.trans ?_
  change max ‖T₁ x‖ ‖T₂ x‖ ^ 2 ≤ _
  rcases le_total ‖T₁ x‖ ‖T₂ x‖ with h | h
  · rw [max_eq_right h]; linarith [sq_nonneg ‖T₁ x‖]
  · rw [max_eq_left h]; linarith [sq_nonneg ‖T₂ x‖]

private lemma exists_nat_basis_variational
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (hnot_fd : ¬ FiniteDimensional ℝ H)
    {B : V →L[ℝ] V →L[ℝ] ℝ} (hB : IsCoercive B) {J : V →L[ℝ] H}
    (hJ_cpt : IsCompactOperator J) (hJ_dense : DenseRange J)
    (hsymm : ∀ u v : V, B u v = B v u) :
    ∃ (basis : HilbertBasis ℕ ℝ H) (kappa : ℕ → ℝ) (u : ℕ → V),
      (∀ k, 0 < kappa k) ∧ Monotone kappa ∧ Tendsto kappa atTop atTop ∧
      (∀ k, u k ≠ 0) ∧ (∀ k, J (u k) = basis k) ∧
      (∀ (k : ℕ) (v : V), B (u k) v = kappa k * ⟪basis k, J v⟫_ℝ) ∧
      ∀ κ : ℝ, (∃ w : V, w ≠ 0 ∧ ∀ v : V, B w v = κ * ⟪J w, J v⟫_ℝ) ↔ ∃ k, kappa k = κ := by
  obtain ⟨s, b, kappa_s, u_s, hb_coe, hkappa_pos, hu_ne, hJu, heq_B, hsum⟩ :=
    hB.exists_hilbertBasis_forall_apply_eq_smul_inner hJ_cpt hJ_dense hsymm
  have hS (g : s) : hB.formSolutionOperator J (b g) = (kappa_s g)⁻¹ • b g := by
    classical
    refine (hsum (b g)).unique ?_
    convert hasSum_single (f := fun g' ↦ (kappa_s g')⁻¹ • b.repr (b g) g' • b g') g
      (fun g' hg' ↦ by simp [b.repr_self, hg']) using 1
    simp [b.repr_self]
  have hfin (R : ℝ) : {g : s | kappa_s g ≤ R}.Finite := by
    rcases le_or_gt R 0 with hR | hR
    · exact finite_empty.subset fun g hg ↦ absurd ((hkappa_pos g).trans_le hg) hR.not_gt
    refine (b.orthonormal.finite_setOf_le_norm_apply
      (hB.isCompactOperator_formSolutionOperator hJ_cpt) (inv_pos.2 hR)).subset
      fun g (hg : kappa_s g ≤ R) ↦ ?_
    rw [mem_ofPred_eq, hS, norm_smul, b.orthonormal.1 g, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.2 (hkappa_pos g))]
    exact inv_anti₀ (hkappa_pos g) hg
  have : Infinite s := by
    rw [← not_finite_iff_infinite]; intro hs
    have := Fintype.ofFinite s
    exact hnot_fd (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le kappa_s hfin
  let basis : HilbertBasis ℕ ℝ H :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective)
      (by rw [e.surjective.range_comp, b.dense_span])
  have hbasis (k : ℕ) : basis k = b (e k) := by
    simp only [basis, HilbertBasis.coe_mk, Function.comp_apply]
  have hiff (κ : ℝ) :
      (∃ w : V, w ≠ 0 ∧ ∀ v : V, B w v = κ * ⟪J w, J v⟫_ℝ) ↔ ∃ k, (kappa_s ∘ e) k = κ := by
    refine ⟨fun ⟨w, hw_ne, hweq⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨u_s (e k), hu_ne (e k), fun v ↦ ?_⟩⟩
    · by_contra! hne
      have hJw_ne : J w ≠ 0 := hB.apply_ne_zero_of_forall_apply_eq_smul_inner J hw_ne hweq
      have horth (k : ℕ) : ⟪basis k, J w⟫_ℝ = 0 := by
        have hsym := hsymm w (u_s (e k))
        rw [hweq (u_s (e k)), heq_B (e k) w, hJu (e k), ← hb_coe, ← hbasis k,
          real_inner_comm (J w) (basis k)] at hsym
        rw [real_inner_comm]
        exact (mul_eq_mul_right_iff.1 hsym.symm).resolve_left (hne k)
      exact hJw_ne <| norm_eq_zero.1 <| sq_eq_zero_iff.1 <|
        (basis.hasSum_norm_inner_sq (J w)).unique <| by simp [horth]
    · rw [← hk, Function.comp_apply, heq_B (e k) v]
  refine ⟨basis, kappa_s ∘ e, u_s ∘ e, fun k ↦ hkappa_pos (e k), he_mono,
    tendsto_comp_atTop_of_finite_setOf_le hfin e.injective,
    fun k ↦ hu_ne (e k), fun k ↦ by rw [Function.comp_apply, hJu (e k), ← hb_coe, hbasis],
    fun k v ↦ ?_, hiff⟩
  rw [Function.comp_apply, Function.comp_apply, heq_B (e k) v, hJu (e k), ← hb_coe, hbasis]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}

private lemma w1p_eq_zero_of_value_eq_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {u : W1p volume Ω 2} (h : W1p.value u = 0) : u = 0 :=
  W1p.ext_value <| h.trans (map_zero (W1p.value (mu := volume) (Omega := Ω) (p := 2))).symm

private lemma w1p_eq_zero_of_value_ae_eq_zero {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {u : W1p volume Ω 2}
    (h : W1p.value u =ᵐ[volume.restrict (Ω : Set X)] fun _ ↦ (0 : ℝ)) : u = 0 :=
  w1p_eq_zero_of_value_eq_zero <| Lp.ext <| by
    filter_upwards [h, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set X))] with _ h1 h2
    exact h1.trans h2.symm

private lemma eq_zero_of_ae_eq_const_of_lp_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs : 0 < μ s) {f : Lp ℝ 2 (μ.restrict s)} (hf : f = 0)
    {c : ℝ} (hc : (f : α → ℝ) =ᵐ[μ.restrict s] fun _ ↦ c) : c = 0 := by
  by_contra hne
  have hae : ∀ᵐ _x ∂(μ.restrict s), False := by
    filter_upwards [hc.symm, (Lp.ext_iff.1 hf).trans (Lp.coeFn_zero ℝ 2 _)] with _ h1 h2
    exact hne (h1.trans h2)
  have hbot : μ.restrict s univ = 0 := measure_mono_null (fun _ _ ↦ not_false) (ae_iff.1 hae)
  rw [Measure.restrict_apply_univ] at hbot
  exact hs.ne' hbot

/-- **Friedrichs--Maz'ya Robin coercivity**: for every nonempty bounded preconnected Lipschitz
domain `\Omega \subset \mathbb{R} \times E` and every `\beta > 0`, `robinSteklovFormL hΩ hb β` is
coercive on `H^1(\Omega)`. -/
theorem isCoercive_robinSteklovFormL
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    {β : ℝ} (hβ : 0 < β) :
    IsCoercive (robinSteklovFormL hΩ hb β) := by
  have hpos := (frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).2
  let T₁ := W1p.gradient (mu := volume) (Omega := Ω) (p := 2)
  let T₂ := Real.sqrt β • W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
  have hK := W1p.isCompactOperator_value_of_isLipschitzDomainWith (p := 2) hΩ hb
  have hbound (u : W1p volume Ω 2) : ‖u‖ ≤ ‖T₁ u‖ + ‖W1p.value u‖ := by
    rw [add_comm]
    exact W1p.norm_le_norm_value_add_norm_gradient u
  obtain ⟨c, hc, hcM⟩ := exists_pos_mul_norm_sq_le_of_compact_error (V := W1p volume Ω 2)
    T₁ T₂ hK hbound fun u hgrad0 htr_smul0 ↦ by
      have htr0 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u = 0 :=
        (smul_eq_zero.1 htr_smul0).resolve_left (Real.sqrt_pos.2 hβ).ne'
      obtain ⟨k, hk⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
      have htr_k := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
        (continuousOn_const (c := k)) hk
      have hk0 : k = 0 := eq_zero_of_ae_eq_const_of_lp_eq_zero hpos htr0 htr_k
      exact w1p_eq_zero_of_value_ae_eq_zero (hk0 ▸ hk)
  refine ⟨c, hc, fun u ↦ ?_⟩
  have h1 : c * ‖u‖ * ‖u‖ ≤ ‖T₁ u‖ ^ 2 + ‖T₂ u‖ ^ 2 := by
    have hmul : c * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 := by rw [mul_assoc, ← sq]
    exact hmul.trans_le (hcM u)
  have h2 : ‖T₁ u‖ ^ 2 + ‖T₂ u‖ ^ 2 = robinSteklovFormL hΩ hb β u u := by
    have hT1 : ‖T₁ u‖ ^ 2 = ‖W1p.gradient u‖ ^ 2 := rfl
    have hT2 : ‖T₂ u‖ ^ 2 =
        β * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 := by
      change ‖Real.sqrt β • W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 = _
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg β), mul_pow, Real.sq_sqrt hβ.le]
    exact (congrArg₂ (· + ·) hT1 hT2).trans (robinSteklovFormL_self_eq hΩ hb β u).symm
  exact h1.trans_eq h2

private lemma norm_value_le_mul_norm_gradient_w1p0
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∃ C > 0, ∀ w : W1p0 volume Ω 2,
      ‖W1p.value (w : W1p volume Ω 2)‖ ≤ C * ‖W1p.gradient (w : W1p volume Ω 2)‖ := by
  have hd : finrank ℝ (WithLp 2 (ℝ × E)) = finrank ℝ E + 1 := by
    rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
      Module.finrank_prod, Module.finrank_self, add_comm]
  let e : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E + 1)) :=
    ((stdOrthonormalBasis ℝ (WithLp 2 (ℝ × E))).reindex (finCongr hd)).repr
  let ea := e.toAffineIsometryEquiv
  let U : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) :=
    ⟨ea.symm ⁻¹' (Ω : Set _), Ω.isOpen.preimage ea.symm.continuous⟩
  have hU : (U : Set _) = ea.symm ⁻¹' (Ω : Set _) := rfl
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : WithLp 2 (ℝ × E))
  set r := max R 1
  have hr : 0 < r := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hUball : (U : Set _) ⊆ ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ E + 1))) r := fun y hy ↦ by
    have hx : ea.symm y ∈ ball (0 : WithLp 2 (ℝ × E)) r :=
      ball_subset_ball (le_max_left R 1) (hR hy)
    rw [mem_ball, dist_zero_right] at hx ⊢
    rwa [← LinearIsometryEquiv.norm_map e.symm y]
  refine ⟨2 * r, by positivity, fun w ↦ ?_⟩
  let uU := W1p.compAffineIsometryEquivL ea.symm hU (w : W1p volume Ω 2)
  have huU0 : uU ∈ w1p0Submodule volume U 2 := W1p.compAffineIsometryEquivL_mem_w1p0Submodule
    ea.symm hU ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)
  have hpoinc := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hUball huU0
  have hmp : MeasurePreserving ea.symm
      (volume.restrict (U : Set _)) (volume.restrict (Ω : Set _)) :=
    hU ▸ ea.symm.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hval_norm : ‖W1p.value (w : W1p volume Ω 2)‖ = ‖W1p.value uU‖ := by
    rw [← Lp.norm_compMeasurePreserving (W1p.value (w : W1p volume Ω 2)) hmp]
    exact congrArg norm <| Lp.ext <|
      (Lp.coeFn_compMeasurePreserving (W1p.value (w : W1p volume Ω 2)) hmp).trans
        (W1p.value_compAffineIsometryEquivL_ae ea.symm hU (w : W1p volume Ω 2)).symm
  have hgrad_norm : ‖W1p.gradient uU‖ = ‖W1p.gradient (w : W1p volume Ω 2)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hcongr : ∫ y in (U : Set _), ‖W1p.gradient uU y‖ ^ 2 =
        ∫ y in (U : Set _), ‖W1p.gradient (w : W1p volume Ω 2) (ea.symm y)‖ ^ 2 :=
      integral_congr_ae <| (W1p.gradient_compAffineIsometryEquivL_ae ea.symm hU _).mono
        fun _ hy ↦ by dsimp only [uU]; rw [hy, LinearIsometryEquiv.norm_map]
    rw [hcongr]
    exact hmp.integral_comp ea.symm.toHomeomorph.isClosedEmbedding.measurableEmbedding
      (fun x ↦ ‖W1p.gradient (w : W1p volume Ω 2) x‖ ^ 2)
  rwa [hval_norm, ← hgrad_norm]

private lemma eq_zero_of_gradient_eq_zero_w1p0
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {w : W1p0 volume Ω 2} (hgw : W1p.gradient (w : W1p volume Ω 2) = 0) : w = 0 := by
  obtain ⟨C, _, hC⟩ := norm_value_le_mul_norm_gradient_w1p0 hb
  have hle := hC w; rw [hgw, norm_zero, mul_zero] at hle
  exact Subtype.ext (w1p_eq_zero_of_value_eq_zero (norm_le_zero_iff.mp hle))

private def w1p0GradFormL (Ω : Opens (WithLp 2 (ℝ × E))) :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  (dirichletGradFormL Ω).bilinearComp (W1p0 volume Ω 2).subtypeL (W1p0 volume Ω 2).subtypeL

private lemma isCoercive_w1p0GradFormL (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    IsCoercive (w1p0GradFormL Ω) := by
  obtain ⟨C, _, hpoinc⟩ := norm_value_le_mul_norm_gradient_w1p0 hb
  have hden : 0 < C ^ 2 + 1 := by positivity
  refine ⟨(C ^ 2 + 1)⁻¹, inv_pos.2 hden, fun w ↦ ?_⟩
  have hnorm : ‖w‖ ^ 2 ≤ (C ^ 2 + 1) * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe, W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
    have hval_sq : ‖W1p.value (w : W1p volume Ω 2)‖ ^ 2 ≤
        C ^ 2 * ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hpoinc w) 2
    linarith
  have happly : w1p0GradFormL Ω w w = ‖W1p.gradient (w : W1p volume Ω 2)‖ ^ 2 := by
    simp only [w1p0GradFormL, ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
      dirichletGradFormL_apply, real_inner_self_eq_norm_sq]
  rwa [happly, mul_assoc, ← sq, inv_mul_le_iff₀ hden]

/-- **Orthogonal harmonic trace splitting and Dirichlet energy minimization**: on a bounded
Lipschitz domain `\Omega`, every `u \in H^1(\Omega)` decomposes uniquely as
`u = u_0 + u_{\mathrm{harm}}` with `u_0 \in H_0^1(\Omega)` and
`u_{\mathrm{harm}} \in \mathcal{H}(\Omega)`, orthogonal in Dirichlet energy, preserving the
frontier trace, and minimizing `\mathcal{E}_\Omega` among functions sharing
`\gamma_\Omega w = \gamma_\Omega u`. -/
theorem existsUnique_harmonicTraceSplitting
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (u : W1p volume Ω 2) :
    ∃! p : W1p volume Ω 2 × W1p volume Ω 2,
      p.1 ∈ w1p0Submodule volume Ω 2 ∧
      p.2 ∈ weakHarmonicSubmodule Ω ∧
      u = p.1 + p.2 ∧
      ⟪W1p.gradient p.1, W1p.gradient p.2⟫_ℝ = 0 ∧
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb p.2 =
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u ∧
      ∀ w : W1p volume Ω 2,
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w =
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u →
        ‖W1p.gradient p.2‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 := by
  have hB0 : IsCoercive (w1p0GradFormL Ω) := isCoercive_w1p0GradFormL hb
  let ℓ : StrongDual ℝ (W1p0 volume Ω 2) :=
    ((dirichletGradFormL Ω) u).comp (W1p0 volume Ω 2).subtypeL
  let w0 : W1p0 volume Ω 2 := hB0.solutionOfFunctional ℓ
  have hw0_eq (v : W1p0 volume Ω 2) :
      ⟪W1p.gradient (w0 : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ =
        ⟪W1p.gradient u, W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
    simpa only [w0, w1p0GradFormL, ℓ, ContinuousLinearMap.bilinearComp_apply,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, dirichletGradFormL_apply]
      using hB0.apply_solutionOfFunctional_eq ℓ v
  let u0 : W1p volume Ω 2 := (w0 : W1p volume Ω 2)
  let uh : W1p volume Ω 2 := u - u0
  have hu0_mem : u0 ∈ w1p0Submodule volume Ω 2 :=
      (ClosedSubmodule.mem_toSubmodule_iff _ _).1 w0.property
  have huh_mem : uh ∈ weakHarmonicSubmodule Ω := by
    rw [mem_weakHarmonicSubmodule_iff]; intro v
    rw [map_sub, inner_sub_left, sub_eq_zero]; exact (hw0_eq v).symm
  have hsum : u = u0 + uh := (add_sub_cancel u0 u).symm
  have horth : ⟪W1p.gradient u0, W1p.gradient uh⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact (mem_weakHarmonicSubmodule_iff uh).1 huh_mem w0
  have htr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb uh =
      W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u := by
    rw [map_sub, (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top
      hΩ hb u0).1 hu0_mem, sub_zero]
  have hmin (w : W1p volume Ω 2)
      (hw : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb w =
        W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u) :
      ‖W1p.gradient uh‖ ^ 2 ≤ ‖W1p.gradient w‖ ^ 2 := by
    have hdiff0 : w - uh ∈ w1p0Submodule volume Ω 2 := by
      rw [W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top hΩ hb,
        map_sub, hw, htr, sub_self]
    let d : W1p0 volume Ω 2 := ⟨w - uh, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hdiff0⟩
    have horth_d : ⟪W1p.gradient uh, W1p.gradient (w - uh)⟫_ℝ = 0 :=
      (mem_weakHarmonicSubmodule_iff uh).1 huh_mem d
    have hw_split : W1p.gradient w = W1p.gradient uh + W1p.gradient (w - uh) := by
      rw [← map_add, add_sub_cancel]
    rw [hw_split, norm_add_sq_real, horth_d, mul_zero, add_zero]
    exact le_add_of_nonneg_right (sq_nonneg _)
  refine ⟨(u0, uh), ⟨hu0_mem, huh_mem, hsum, horth, htr, hmin⟩, ?_⟩
  rintro ⟨q1, q2⟩ ⟨hq1, hq2, hqsum, _, _, _⟩
  dsimp only at hq1 hq2 hqsum
  let z : W1p0 volume Ω 2 :=
    ⟨q1 - u0, (ClosedSubmodule.mem_toSubmodule_iff _ _).2
      ((w1p0Submodule volume Ω 2).sub_mem hq1 hu0_mem)⟩
  have hq2_eq : q2 - uh = -(q1 - u0) :=
    (sub_eq_sub_iff_add_eq_add.2 ((add_comm q2 q1).trans (hqsum.symm.trans hsum))).trans
      (neg_sub q1 u0).symm
  have hz_orth : ⟪W1p.gradient (q2 - uh), W1p.gradient (z : W1p volume Ω 2)⟫_ℝ = 0 := by
    rw [map_sub, inner_sub_left, (mem_weakHarmonicSubmodule_iff q2).1 hq2 z,
      (mem_weakHarmonicSubmodule_iff uh).1 huh_mem z, sub_zero]
  have hz_grad0 : W1p.gradient (z : W1p volume Ω 2) = 0 := by
    have hgz : W1p.gradient (q2 - uh) = -W1p.gradient (z : W1p volume Ω 2) :=
      (congrArg W1p.gradient hq2_eq).trans (map_neg W1p.gradient (z : W1p volume Ω 2))
    have hz_neg : ⟪-W1p.gradient (z : W1p volume Ω 2), W1p.gradient (z : W1p volume Ω 2)⟫_ℝ = 0 :=
      (congrArg (fun g ↦ ⟪g, W1p.gradient (z : W1p volume Ω 2)⟫_ℝ) hgz.symm).trans hz_orth
    rw [inner_neg_left, neg_eq_zero] at hz_neg
    exact inner_self_eq_zero.1 hz_neg
  have hz0 : z = 0 := eq_zero_of_gradient_eq_zero_w1p0 hb hz_grad0
  have hq1_eq : q1 = u0 := sub_eq_zero.1 (congrArg Subtype.val hz0)
  exact Prod.ext hq1_eq (add_left_cancel ((hq1_eq ▸ hqsum).symm.trans hsum))

/-- Every variational Steklov eigenfunction is weakly harmonic in `\Omega`. -/
theorem IsSteklovEigenfunction.isWeaklyHarmonicH1
    {hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L}
    {hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))} {σ : ℝ} {u : W1p volume Ω 2}
    (hu : IsSteklovEigenfunction hΩ hb σ u) : IsWeaklyHarmonicH1 u := fun w ↦ by
  have hw0 : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (w : W1p volume Ω 2) = 0 :=
    (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top hΩ hb _).1
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)
  rw [hu.2 (w : W1p volume Ω 2), hw0, inner_zero_right, mul_zero]

/-- Every Steklov eigenfunction has nonzero frontier trace in
`L^2(\partial\Omega, \mu_{\partial\Omega})`. -/
theorem IsSteklovEigenfunction.frontierTrace_ne_zero
    {hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L}
    {hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))} {σ : ℝ} {u : W1p volume Ω 2}
    (hu : IsSteklovEigenfunction hΩ hb σ u) :
    W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u ≠ 0 := fun htr0 ↦ by
  have hu0_mem : u ∈ w1p0Submodule volume Ω 2 :=
    (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top hΩ hb u).2 htr0
  let w : W1p0 volume Ω 2 := ⟨u, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 hu0_mem⟩
  exact hu.1 (congrArg Subtype.val
    (eq_zero_of_gradient_eq_zero_w1p0 hb (inner_self_eq_zero.1 (hu.isWeaklyHarmonicH1 w))))

/-- Every variational Steklov eigenvalue on a bounded Lipschitz domain satisfies `\sigma \ge 0`. -/
theorem nonneg_of_isSteklovEigenvalue
    {hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L}
    {hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))} {σ : ℝ}
    (hσ : IsSteklovEigenvalue hΩ hb σ) : 0 ≤ σ := by
  obtain ⟨u, hu⟩ := hσ
  have htr_pos : 0 < ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr hu.frontierTrace_ne_zero)
  have heq := hu.2 u
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at heq
  nlinarith [sq_nonneg ‖W1p.gradient u‖]

/-- **Spectral shift equivalence**: for every `\beta \in \mathbb{R}`, `\sigma` is a variational
Steklov eigenvalue of `\Omega` if and only if `\sigma + \beta` is a variational eigenvalue of
`(robinSteklovFormL hΩ hb β, W1p.frontierTrace)`. -/
theorem isSteklovEigenvalue_iff_robinSteklovFormL
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) (β σ : ℝ) :
    IsSteklovEigenvalue hΩ hb σ ↔
      ∃ u : W1p volume Ω 2, u ≠ 0 ∧ ∀ v : W1p volume Ω 2,
        robinSteklovFormL hΩ hb β u v =
          (σ + β) * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
            W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ := by
  constructor
  · rintro ⟨u, hu_ne, hu_eq⟩
    refine ⟨u, hu_ne, fun v ↦ ?_⟩
    exact (robinSteklovFormL_apply hΩ hb β u v).trans <|
      (congrArg (· + β * ⟪W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb u,
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ) (hu_eq v)).trans
        (add_mul σ β _).symm
  · rintro ⟨u, hu_ne, hu_eq⟩
    refine ⟨u, hu_ne, fun v ↦ ?_⟩
    have h := (robinSteklovFormL_apply hΩ hb β u v).symm.trans (hu_eq v)
    rw [add_mul] at h
    exact add_right_cancel h

/-- On a nonempty bounded Lipschitz domain `\Omega`, `\sigma_0 = 0` is a Steklov eigenvalue. -/
theorem isSteklovEigenvalue_zero
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) : IsSteklovEigenvalue hΩ hb 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let μΩ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
  let u1 : W1p volume Ω 2 := W1p.const (mu := volume) (Omega := Ω) (p := 2) 1
  have hu1_val : W1p.value u1 =ᵐ[μΩ] fun _ ↦ (1 : ℝ) := by
    rw [show u1 = W1p.const (mu := volume) (Omega := Ω) (p := 2) 1 from rfl, W1p.value_const]
    exact Lp.coeFn_const 2 μΩ (1 : ℝ)
  have hpos := (frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).2
  have hu1_tr := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
    continuousOn_const hu1_val
  refine ⟨u1, fun hz ↦ (one_ne_zero : (1 : ℝ) ≠ 0) ?_,
    fun v ↦ by dsimp only [u1]; rw [W1p.gradient_const, inner_zero_left, zero_mul]⟩
  exact eq_zero_of_ae_eq_const_of_lp_eq_zero hpos (by rw [hz, map_zero]) hu1_tr

/-- **Simplicity of `\sigma_0 = 0` on preconnected domains**: on a nonempty bounded preconnected
Lipschitz domain `\Omega`, `u \in H^1(\Omega)` is a Steklov eigenfunction at `\sigma = 0` if and
only if `u` agrees almost everywhere on `\Omega` with a nonzero constant `c \in \mathbb{R}`. -/
theorem isSteklovEigenfunction_zero_iff
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) (u : W1p volume Ω 2) :
    IsSteklovEigenfunction hΩ hb 0 u ↔
      ∃ c : ℝ, c ≠ 0 ∧
        W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] fun _ ↦ c := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  refine ⟨fun ⟨hu_ne, hu_eq⟩ ↦ ?_, fun ⟨c, hc_ne, hc_ae⟩ ↦ ?_⟩
  · have hgrad0 : W1p.gradient u = 0 := by
      have h := hu_eq u; rwa [zero_mul, inner_self_eq_zero] at h
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hgrad0
    exact ⟨c, fun h0 ↦ hu_ne (w1p_eq_zero_of_value_ae_eq_zero (h0 ▸ hc)), hc⟩
  · let μΩ := volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))
    have hu_eq_const : u = W1p.const (mu := volume) (Omega := Ω) (p := 2) c := by
      apply W1p.ext_value; rw [W1p.value_const]
      exact Lp.ext (hc_ae.trans (Lp.coeFn_const 2 μΩ c).symm)
    refine ⟨fun hz ↦ hc_ne ?_,
      fun v ↦ by rw [hu_eq_const, W1p.gradient_const, inner_zero_left, zero_mul]⟩
    have hv0 : W1p.value u = 0 := by rw [hz, map_zero]
    exact eq_zero_of_ae_eq_const_of_lp_eq_zero (Ω.isOpen.measure_pos volume hne) hv0 hc_ae

private lemma boundary_poincare_of_eigenbasis
    {μ : Measure (WithLp 2 (ℝ × E))}
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)) {σ : ℕ → ℝ} (hσ_mono : Monotone σ)
    (G : ℕ → Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))))
    (J : W1p volume Ω 2 →L[ℝ] Lp ℝ 2 μ)
    (hG_eq : ∀ (k : ℕ) (v : W1p volume Ω 2), ⟪G k, W1p.gradient v⟫_ℝ = σ k * ⟪basis k, J v⟫_ℝ)
    (hG_orth : ∀ j k : ℕ, ⟪G j, G k⟫_ℝ = if j = k then σ j else 0)
    {c0 : ℝ} (hbasis0_ae : (basis 0 : _ → ℝ) =ᵐ[μ] fun _ ↦ c0)
    (v : W1p volume Ω 2) (hv_int : ∫ x, J v x ∂μ = 0) :
    σ 1 * ‖J v‖ ^ 2 ≤ ‖W1p.gradient v‖ ^ 2 := by
  have horth_v0 : ⟪basis 0, J v⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hcongr : ∫ x, ⟪basis 0 x, J v x⟫_ℝ ∂μ = c0 * ∫ x, J v x ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (hbasis0_ae.mono fun x h0x ↦ ?_)
      dsimp only at h0x ⊢
      rw [h0x, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hcongr, hv_int, mul_zero]
  let c : ℕ → ℝ := fun k ↦ ⟪basis k, J v⟫_ℝ
  have hpartial (N : ℕ) : σ 1 * (∑ k ∈ Finset.range N, (c k) ^ 2) ≤ ‖W1p.gradient v‖ ^ 2 := by
    let S : Lp (WithLp 2 (ℝ × E)) 2 (volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))) :=
      ∑ k ∈ Finset.range N, c k • G k
    have hinner_v : ⟪W1p.gradient v, S⟫_ℝ = ∑ k ∈ Finset.range N, σ k * (c k) ^ 2 := by
      dsimp only [S]; rw [inner_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, real_inner_comm, hG_eq k v]
      change c k * (σ k * c k) = σ k * (c k) ^ 2; ring
    have hnorm_S : ‖S‖ ^ 2 = ∑ k ∈ Finset.range N, σ k * (c k) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; dsimp only [S]; rw [sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [inner_smul_left, RCLike.conj_to_real, inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_right, hG_orth j j]; simp only [↓reduceIte]; ring
      · intro k _ hkj
        rw [inner_smul_right, hG_orth j k]
        simp only [hkj.symm, ↓reduceIte, mul_zero]
      · intro hj'; exact absurd hj hj'
    have hnonneg : 0 ≤ ‖W1p.gradient v - S‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, hinner_v, hnorm_S] at hnonneg
    refine le_trans ?_ (by linarith : ∑ k ∈ Finset.range N, σ k * (c k) ^ 2 ≤ ‖W1p.gradient v‖ ^ 2)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0'
    · rw [show c 0 = 0 from horth_v0, zero_pow two_ne_zero, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hσ_mono (Nat.one_le_iff_ne_zero.2 hk0')) (sq_nonneg _)
  have hparseval : HasSum (fun k ↦ (c k) ^ 2) (‖J v‖ ^ 2) :=
    (basis.hasSum_norm_inner_sq (J v)).congr_fun fun _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto' ((hparseval.tendsto_sum_nat).const_mul (σ 1)) hpartial

private lemma steklov_ground_gap_of_eigenbasis
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty)
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E)))))))
    {σ : ℕ → ℝ} (hσ_mono : Monotone σ) (hσ_nonneg : ∀ k, 0 ≤ σ k)
    {u : ℕ → W1p volume Ω 2} (hu_eig : ∀ k, IsSteklovEigenfunction hΩ hb (σ k) (u k))
    (hJu : ∀ k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (u k) = basis k)
    (h0_mem : ∃ k, σ k = 0) :
    σ 0 = 0 ∧ 0 < σ 1 ∧ ∃ c0 : ℝ,
      (basis 0 : _ → ℝ) =ᵐ[(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier (Ω : Set (WithLp 2 (ℝ × E))))] fun _ ↦ c0 := by
  let μF := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
    (frontier (Ω : Set (WithLp 2 (ℝ × E))))
  obtain ⟨k0, hk0⟩ := h0_mem
  have hσ0 : σ 0 = 0 := le_antisymm (hk0 ▸ hσ_mono (Nat.zero_le k0)) (hσ_nonneg 0)
  have hu0_zero : IsSteklovEigenfunction hΩ hb 0 (u 0) := by have h := hu_eig 0; rwa [hσ0] at h
  obtain ⟨c0, hc0_ne, hc0_val⟩ := (isSteklovEigenfunction_zero_iff hΩ hb hconn hne (u 0)).1 hu0_zero
  have hbasis0_ae : (basis 0 : _ → ℝ) =ᵐ[μF] fun _ ↦ c0 := by
    have h := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
      continuousOn_const hc0_val
    rwa [hJu 0] at h
  have hfin_meas := frontier_euclideanHausdorffMeasure_lt_top hΩ hb
  have hpos_meas := (frontier_nonempty_and_euclideanHausdorffMeasure_pos hΩ hb hne).2
  refine ⟨hσ0, lt_of_le_of_ne (hσ_nonneg 1) fun h01 ↦ ?_, c0, hbasis0_ae⟩
  have hu1_zero : IsSteklovEigenfunction hΩ hb 0 (u 1) := by have h := hu_eig 1; rwa [← h01] at h
  obtain ⟨c1, hc1_ne, hc1_val⟩ := (isSteklovEigenfunction_zero_iff hΩ hb hconn hne (u 1)).1 hu1_zero
  have hbasis1_ae : (basis 1 : _ → ℝ) =ᵐ[μF] fun _ ↦ c1 := by
    have h := W1p.frontierTrace_ae_eq_of_continuousOn (p := 2) ENNReal.ofNat_ne_top hΩ hb
      continuousOn_const hc1_val
    rwa [hJu 1] at h
  have horth01 : ⟪basis 0, basis 1⟫_ℝ = 0 := basis.orthonormal.2 (by decide)
  rw [L2.inner_def] at horth01
  have hcongr : ∫ x, ⟪basis 0 x, basis 1 x⟫_ℝ ∂μF = ∫ _x, c1 * c0 ∂μF := by
    refine integral_congr_ae ?_
    filter_upwards [hbasis0_ae, hbasis1_ae] with x h0x h1x
    rw [h0x, h1x, RCLike.inner_apply, RCLike.conj_to_real]
  rw [hcongr, integral_const, smul_eq_mul] at horth01
  have hreal_pos : 0 < μF.real univ := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos hpos_meas.ne' hfin_meas.ne
  exact (mul_eq_zero.1 horth01).elim hreal_pos.ne' (mul_ne_zero hc1_ne hc0_ne)

/-- **Discrete Steklov eigenbasis and sharp boundary Poincaré--Wirtinger inequality**: on a
nonempty bounded preconnected Lipschitz domain `\Omega \subset \mathbb{R} \times E` with
`\dim E \ge 1`, there exist an orthonormal Hilbert basis `(e_k)_{k \in \mathbb{N}}` of
`L^2(\partial\Omega, \mu_{\partial\Omega})`, a nondecreasing sequence
`0 = \sigma_0 < \sigma_1 \le \sigma_2 \le \cdots \to +\infty`, and weakly harmonic Steklov
eigenfunctions `(u_k)_{k \in \mathbb{N}}` in `\mathcal{H}(\Omega)` with `\gamma_\Omega u_k = e_k`,
`\mathcal{E}_\Omega(u_k, v) = \sigma_k \langle e_k, \gamma_\Omega v \rangle_{L^2(\partial\Omega)}`,
exhausting all Steklov eigenvalues of `\Omega`, such that `\sigma_1 > 0` satisfies the sharp
boundary Poincaré--Wirtinger inequality for boundary-mean-zero functions in `H^1(\Omega)`. -/
theorem exists_hilbertBasis_nat_isSteklovEigenvalue [Nontrivial E]
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hconn : IsPreconnected (Ω : Set (WithLp 2 (ℝ × E))))
    (hne : (Ω : Set (WithLp 2 (ℝ × E))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2
        ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
          (frontier (Ω : Set (WithLp 2 (ℝ × E)))))))
      (σ : ℕ → ℝ) (u : ℕ → W1p volume Ω 2),
      σ 0 = 0 ∧ 0 < σ 1 ∧ Monotone σ ∧ Tendsto σ atTop atTop ∧
      (∀ k, IsWeaklyHarmonicH1 (u k)) ∧
      (∀ k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (u k) = basis k) ∧
      (∀ (k : ℕ) (v : W1p volume Ω 2),
        ⟪W1p.gradient (u k), W1p.gradient v⟫_ℝ =
          σ k * ⟪basis k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ) ∧
      (∀ s : ℝ, IsSteklovEigenvalue hΩ hb s ↔ ∃ k, σ k = s) ∧
      ∀ v : W1p volume Ω 2,
        ∫ x in frontier (Ω : Set (WithLp 2 (ℝ × E))),
          W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v x ∂μHE[finrank ℝ E] = 0 →
        σ 1 * ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v‖ ^ 2 ≤
          ‖W1p.gradient v‖ ^ 2 := by
  have hB1 : IsCoercive (robinSteklovFormL hΩ hb 1) :=
    isCoercive_robinSteklovFormL hΩ hb hconn hne one_pos
  refine (exists_nat_basis_variational (V := W1p volume Ω 2)
    (not_finiteDimensional_lp_frontier hΩ hb hne) hB1
    (W1p.isCompactOperator_frontierTrace hΩ hb) (W1p.denseRange_frontierTrace hΩ hb)
    (robinSteklovFormL_symm hΩ hb 1)).elim fun basis h ↦ h.elim fun kappa h ↦ h.elim fun u h ↦ ?_
  rcases h with ⟨_, hkappa_mono, hkappa_tendsto, hu_ne, hJu, heq_B1, hiff_B1⟩
  have hsub_mul {a b c : ℝ} (habc : a + 1 * b = c * b) : a = (c - 1) * b := by linarith
  have hu_eq (k : ℕ) (v : W1p volume Ω 2) :
      ⟪W1p.gradient (u k), W1p.gradient v⟫_ℝ =
        (kappa k - 1) * ⟪basis k, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ :=
    hsub_mul <| (congrArg (⟪W1p.gradient (u k), W1p.gradient v⟫_ℝ + 1 * ·)
      (congrArg (⟪·, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ)
        (hJu k).symm)).trans ((robinSteklovFormL_apply hΩ hb 1 (u k) v).symm.trans (heq_B1 k v))
  have hu_eig (k : ℕ) : IsSteklovEigenfunction hΩ hb (kappa k - 1) (u k) :=
    ⟨hu_ne k, fun v ↦ (hu_eq k v).trans <| congrArg ((kappa k - 1) * ·) <|
      congrArg (⟪·, W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb v⟫_ℝ) (hJu k).symm⟩
  have hσ_nonneg (k : ℕ) : 0 ≤ kappa k - 1 := nonneg_of_isSteklovEigenvalue ⟨u k, hu_eig k⟩
  have hσ_mono : Monotone (fun k ↦ kappa k - 1) :=
    fun _ _ hij ↦ sub_le_sub_right (hkappa_mono hij) 1
  have hiff (s : ℝ) : IsSteklovEigenvalue hΩ hb s ↔ ∃ k, kappa k - 1 = s :=
    (isSteklovEigenvalue_iff_robinSteklovFormL hΩ hb 1 s).trans <|
      (hiff_B1 (s + 1)).trans ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩
  obtain ⟨hσ0, hσ1_pos, c0, hbasis0_ae⟩ := steklov_ground_gap_of_eigenbasis hΩ hb hconn hne
    basis hσ_mono hσ_nonneg hu_eig hJu ((hiff 0).1 (isSteklovEigenvalue_zero hΩ hb hne))
  have hgrad_orth (j k : ℕ) :
      ⟪W1p.gradient (u j), W1p.gradient (u k)⟫_ℝ = if j = k then kappa j - 1 else 0 := by
    refine (hu_eq j (u k)).trans ((congrArg ((kappa j - 1) * ·)
      (congrArg (⟪basis j, ·⟫_ℝ) (hJu k))).trans ?_)
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, basis.orthonormal.1 j, one_pow, mul_one]
    · simp only [hjk, ↓reduceIte, basis.orthonormal.inner_eq_zero hjk, mul_zero]
  exact ⟨basis, fun k ↦ kappa k - 1, u, hσ0, hσ1_pos, hσ_mono,
    tendsto_atTop_add_const_right atTop (-1) hkappa_tendsto,
    fun k ↦ (hu_eig k).isWeaklyHarmonicH1, hJu, hu_eq, hiff,
    fun v hv_int ↦ boundary_poincare_of_eigenbasis basis hσ_mono
      (fun k ↦ W1p.gradient (u k)) (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb)
      hu_eq hgrad_orth hbasis0_ae v hv_int⟩

end DiscreteSteklovSpectrum

/-! ### Concrete non-vacuity and non-tautology witnesses on the Euclidean unit disc -/

section UnitDiscWitnesses

private lemma nonempty_unitDisc : (unitDisc : Set (WithLp 2 (ℝ × ℝ))).Nonempty := ⟨0, by simp⟩

private lemma isPreconnected_unitDisc : IsPreconnected (unitDisc : Set (WithLp 2 (ℝ × ℝ))) :=
  coe_unitDisc ▸ (convex_ball (0 : WithLp 2 (ℝ × ℝ)) 1).isPreconnected

/-- On the planar Euclidean unit disc `unitDisc`, `0` is a variational Steklov eigenvalue. -/
theorem unitDisc_isSteklovEigenvalue_zero :
    IsSteklovEigenvalue (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
      isBounded_unitDisc 0 :=
  isSteklovEigenvalue_zero (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
    isBounded_unitDisc nonempty_unitDisc

/-- On the planar Euclidean unit disc `unitDisc`, there exists a strictly positive variational
Steklov eigenvalue `\sigma_1 > 0`. -/
theorem unitDisc_exists_pos_isSteklovEigenvalue :
    ∃ s > 0, IsSteklovEigenvalue (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
      isBounded_unitDisc s := by
  obtain ⟨_, σ, _, _, hσ1, _, _, _, _, _, hiff, _⟩ :=
    exists_hilbertBasis_nat_isSteklovEigenvalue
      (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
      isBounded_unitDisc isPreconnected_unitDisc nonempty_unitDisc
  exact ⟨σ 1, hσ1, (hiff (σ 1)).2 ⟨1, rfl⟩⟩

/-- Negative real numbers such as `-1` are not Steklov eigenvalues of `unitDisc`. -/
theorem unitDisc_not_isSteklovEigenvalue_neg_one :
    ¬ IsSteklovEigenvalue (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
      isBounded_unitDisc (-1) := fun hneg ↦ by
  linarith [nonneg_of_isSteklovEigenvalue hneg]

/-- Non-vacuity and non-tautology witness for `IsWeaklyHarmonicH1` on `H^1(unitDisc)`: there exist
both a nonzero weakly harmonic function and a function in `H^1(unitDisc)` that is not weakly
harmonic. -/
theorem unitDisc_exists_isWeaklyHarmonicH1_and_not :
    (∃ u : W1p volume unitDisc 2, u ≠ 0 ∧ IsWeaklyHarmonicH1 u) ∧
      (∃ v : W1p volume unitDisc 2, ¬ IsWeaklyHarmonicH1 v) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu⟩ := unitDisc_isSteklovEigenvalue_zero
    exact ⟨u, hu.1, hu.isWeaklyHarmonicH1⟩
  · obtain ⟨w, hw_val⟩ :=
      W1p0.exists_value_ne_zero (mu := volume) (Omega := unitDisc) (p := 2) nonempty_unitDisc
    refine ⟨(w : W1p volume unitDisc 2), fun hharm ↦ ?_⟩
    have hw0 : w = 0 :=
      eq_zero_of_gradient_eq_zero_w1p0 isBounded_unitDisc (inner_self_eq_zero.1 (hharm w))
    exact hw_val (by rw [hw0, Submodule.coe_zero, map_zero])

/-- Non-vacuity and non-degenerate negative separation witness for `IsSteklovEigenfunction` on
`unitDisc`: there exist both a Steklov eigenfunction (at `\sigma = 0`) and a nonzero
`u \in H^1(unitDisc)` that is not a Steklov eigenfunction for any `\sigma \in \mathbb{R}`. -/
theorem unitDisc_exists_isSteklovEigenfunction_and_not :
    (∃ u : W1p volume unitDisc 2,
      IsSteklovEigenfunction (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
        isBounded_unitDisc 0 u) ∧
      (∃ u : W1p volume unitDisc 2, u ≠ 0 ∧ ∀ σ : ℝ,
        ¬ IsSteklovEigenfunction (isLipschitzDomainWith_unitDisc (L := 1) one_pos)
          isBounded_unitDisc σ u) := by
  refine ⟨unitDisc_isSteklovEigenvalue_zero, ?_⟩
  obtain ⟨w, hw_val⟩ :=
    W1p0.exists_value_ne_zero (mu := volume) (Omega := unitDisc) (p := 2) nonempty_unitDisc
  have hw_ne : (w : W1p volume unitDisc 2) ≠ 0 := fun h0 ↦
    hw_val (by rw [h0, map_zero])
  refine ⟨(w : W1p volume unitDisc 2), hw_ne, fun σ hσ ↦ ?_⟩
  have htr : W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top
      (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc
      (w : W1p volume unitDisc 2) = 0 :=
    (W1p.mem_w1p0Submodule_iff_frontierTrace_eq_zero (p := 2) ENNReal.ofNat_ne_top
      (isLipschitzDomainWith_unitDisc (L := 1) one_pos) isBounded_unitDisc _).1
      ((ClosedSubmodule.mem_toSubmodule_iff _ _).1 w.property)
  exact hσ.frontierTrace_ne_zero htr

end UnitDiscWitnesses

end TauCeti

end

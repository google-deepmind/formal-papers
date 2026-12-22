/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundaryContinuity.ExteriorCone
public import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.DivRegular

import PaperLib.Analysis.EllipticBoundaryContinuity.Modulus.BoundaryRegularity
import PaperLib.Analysis.EllipticBoundaryContinuity.Modulus.Comparison
import PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.BarrierConstruction
import PaperLib.Analysis.EllipticBoundaryContinuity.WienerBarrier

/-!
# Wiener's Capacity Criterion and the Littman--Stampacchia--Weinberger Theorem

This module proves **Wiener's Capacity Criterion (1924)** (`TauCeti.wiener_criterion_iff`) under
standard Lean axioms and states the **Littman--Stampacchia--Weinberger Theorem (1963)**
(`TauCeti.PDE.littman_stampacchia_weinberger_iff`) as a canonical proved `megatheorem` pillar in
dimensions $n \ge 3$, together with their standard corollaries, building on the (Lean with standard
axioms) variational Dirichlet $2$-capacity theory in
`PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.Capacity` and the (Lean with
standard axioms) divergence-form boundary regularity theory in
`PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.DivRegular`:

1. **Wiener's Criterion (1924)** (`TauCeti.wiener_criterion_iff`, proved in Lean with standard
   axioms via
   `PaperLib.Analysis.EllipticBoundaryContinuity.WienerCriterion.BarrierConstruction`): a
   boundary point $x_0 \in \partial\Omega$ of a bounded open set $\Omega \subseteq E$
   ($\dim E \ge 3$) admits a Laplacian Perron barrier if and only if the dyadic Wiener $2$-capacity
   series diverges at $x_0$.
2. **Littman--Stampacchia--Weinberger Theorem (1963)**
   (`TauCeti.PDE.littman_stampacchia_weinberger_iff`, canonical `megatheorem`): for any symmetric
   measurable uniformly elliptic matrix field $a$ on a bounded open set
   $\Omega \subseteq \mathbb{R}^\iota$ ($|\iota| \ge 3$), $x_0 \in \partial\Omega$ is a regular
   boundary point for $-\mathrm{div}(a \nabla \cdot)$ if and only if it is regular for $-\Delta$.

## Main declarations

* `TauCeti.wiener_criterion_iff`: theorem under standard Lean axioms (Wiener 1924).
* `TauCeti.PDE.littman_stampacchia_weinberger_iff`: canonical `megatheorem`
  (Littman--Stampacchia--Weinberger 1963).
* `TauCeti.exists_isBarrier_of_hasExteriorMeasureDensityAt`,
  `TauCeti.exists_harmonicOnNhd_of_hasExteriorMeasureDensity`,
  `TauCeti.forall_mem_frontier_hasWienerConditionAt_iff_dirichlet_solvable`: proved in Lean with
  standard axioms, Laplacian corollaries of Wiener's criterion.
* `TauCeti.PDE.isDivRegularBoundaryPoint_iff_hasWienerConditionAt`,
  `TauCeti.PDE.isDivRegularBoundaryPoint_iff_of_uniformlyEllipticOn`,
  `TauCeti.PDE.isDivRegularBoundaryPoint_iff_of_inter_eq`,
  `TauCeti.PDE.isDivRegularBoundaryPoint_of_hasExteriorConeAt`:
  corollaries under standard Lean axioms of `TauCeti.PDE.littman_stampacchia_weinberger_iff`.
* `TauCeti.PDE.isDivRegularBoundaryPoint_iff_hasWienerConditionAt`,
  `TauCeti.PDE.isDivRegularBoundaryPoint_of_hasExteriorMeasureDensityAt`,
  `TauCeti.PDE.isDivRegularBoundaryPoint_of_hasExteriorConeAt`,
  `TauCeti.PDE.forall_mem_frontier_isDivRegularBoundaryPoint_of_isBoundedLipschitzDomain`:
  standard consequences of `littman_stampacchia_weinberger_iff`.

## References

* N. Wiener, *The Dirichlet problem*, J. Math. Phys. 3 (1924), 127--146.
* W. Littman, G. Stampacchia, H. F. Weinberger, *Regular points for elliptic equations with
  discontinuous coefficients*, Ann. Scuola Norm. Sup. Pisa (3) 17 (1963), 43--77.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier (Grenoble) 15 (1965), 189--258.
* J. Heinonen, T. Kilpeläinen, O. Martio, *Nonlinear Potential Theory of Degenerate Elliptic
  Equations*, Oxford Univ. Press (1993), Chapter 6.
* Karina Gulyaeva, Sergei Kalmykov, Elena Prilepkina, *Extremal decomposition problems in the
  Euclidean space*, arXiv:1511.01662 (2015) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Topology

/-! ### 1. Wiener's Criterion and the Littman--Stampacchia--Weinberger Pillar -/

namespace TauCeti

/-- **Wiener's Capacity Criterion (1924)**: in dimension $\dim E \ge 3$,
a boundary point $x_0 \in \partial\Omega$ of a bounded open set $\Omega \subseteq E$ admits a
Laplacian Perron barrier (`TauCeti.IsBarrier Ω x₀ w`) if and only if the dyadic Wiener
$2$-capacity series diverges at $x_0$ (`MeasureTheory.HasWienerConditionAt mu Ω x₀`).

Published proof: N. Wiener, *The Dirichlet problem*, J. Math. Phys. 3 (1924), 127--146; see also
J. Heinonen, T. Kilpeläinen, O. Martio, *Nonlinear Potential Theory of Degenerate Elliptic
Equations*, Oxford Univ. Press (1993), Chapter 6. -/
theorem wiener_criterion_iff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {x₀ : E} (hx₀ : x₀ ∈ frontier Ω) :
    (∃ w : E → ℝ, TauCeti.IsBarrier Ω x₀ w) ↔
      MeasureTheory.HasWienerConditionAt mu Ω x₀ :=
  TauCeti.Wiener.wiener_criterion_iff_proved mu hdim hΩ hb hx₀

end TauCeti

namespace TauCeti.PDE

/-- **Littman--Stampacchia--Weinberger Regularity Invariance Theorem (1963)**: in
dimension $|\iota| \ge 3$, on a bounded open set $\Omega \subseteq \mathbb{R}^\iota$, for any
symmetric $\mu$-strongly measurable uniformly $(\lambda, \Lambda)$-elliptic coefficient matrix
field $a$, a boundary point $x_0 \in \partial\Omega$ is regular for $-\mathrm{div}(a \nabla \cdot)$
(`TauCeti.PDE.IsDivRegularBoundaryPoint mu Omega a x₀`) if and only if it is regular for the
Laplacian (`∃ w, TauCeti.IsBarrier (Omega : Set _) x₀ w`).

Proved under standard Lean axioms via variational $a$-capacitary potentials, De
Giorgi--Nash--Moser boundary
oscillation decay, Kellogg-type Wiener capacity necessity, and the Evans--Vasilesco equilibrium
potential barrier construction. -/
theorem littman_stampacchia_weinberger_iff
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι))) :
    IsDivRegularBoundaryPoint mu Omega a x₀ ↔
      ∃ w : EuclideanSpace ℝ ι → ℝ, TauCeti.IsBarrier (Omega : Set (EuclideanSpace ℝ ι)) x₀ w :=
  littman_stampacchia_weinberger_iff_proof mu hcard hb hell ha hsym hx₀

/-! ### 2. Consequences and Results -/

/-- **Combined LSW--Wiener capacity characterization**: for every symmetric measurable uniformly
elliptic operator $-\mathrm{div}(a \nabla \cdot)$ on a bounded open set
$\Omega \subseteq \mathbb{R}^\iota$ ($|\iota| \ge 3$), $x_0 \in \partial\Omega$ is a regular
boundary point if and only if Wiener's dyadic $2$-capacity series diverges at $x_0$. -/
theorem isDivRegularBoundaryPoint_iff_hasWienerConditionAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι))) :
    IsDivRegularBoundaryPoint mu Omega a x₀ ↔
      HasWienerConditionAt mu (Omega : Set (EuclideanSpace ℝ ι)) x₀ :=
  (littman_stampacchia_weinberger_iff mu hcard hb hell ha hsym hx₀).trans
    (TauCeti.wiener_criterion_iff mu (by simpa [finrank_euclideanSpace] using hcard)
      Omega.isOpen hb hx₀)

/-- **Littman--Stampacchia--Weinberger operator invariance**: boundary regularity at
$x_0 \in \partial\Omega$ ($|\iota| \ge 3$) is completely independent of the choice of symmetric
measurable uniformly elliptic matrix field $a$. -/
theorem isDivRegularBoundaryPoint_iff_of_uniformlyEllipticOn
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam₁ Lam₁ lam₂ Lam₂ : ℝ}
    (hell₁ : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a₁ lam₁ Lam₁)
    (ha₁ : AEStronglyMeasurable a₁ (mu.restrict Omega))
    (hsym₁ : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a₁ x).IsSymm)
    (hell₂ : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a₂ lam₂ Lam₂)
    (ha₂ : AEStronglyMeasurable a₂ (mu.restrict Omega))
    (hsym₂ : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a₂ x).IsSymm)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι))) :
    IsDivRegularBoundaryPoint mu Omega a₁ x₀ ↔ IsDivRegularBoundaryPoint mu Omega a₂ x₀ :=
  (littman_stampacchia_weinberger_iff mu hcard hb hell₁ ha₁ hsym₁ hx₀).trans
    (littman_stampacchia_weinberger_iff mu hcard hb hell₂ ha₂ hsym₂ hx₀).symm

/-- **Locality of divergence-form boundary regularity**: if two bounded open sets
$\Omega_1, \Omega_2 \subseteq \mathbb{R}^\iota$ ($|\iota| \ge 3$) coincide on a neighborhood
$V \in \mathcal{N}(x_0)$, then $x_0$ is regular for $-\mathrm{div}(a_1 \nabla \cdot)$ on
$\Omega_1$ if and only if it is regular for $-\mathrm{div}(a_2 \nabla \cdot)$ on $\Omega_2$. -/
theorem isDivRegularBoundaryPoint_iff_of_inter_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ ι)}
    (hb₁ : Bornology.IsBounded (Omega₁ : Set (EuclideanSpace ℝ ι)))
    (hb₂ : Bornology.IsBounded (Omega₂ : Set (EuclideanSpace ℝ ι)))
    {a₁ a₂ : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam₁ Lam₁ lam₂ Lam₂ : ℝ}
    (hell₁ : UniformlyEllipticOn (Omega₁ : Set (EuclideanSpace ℝ ι)) a₁ lam₁ Lam₁)
    (ha₁ : AEStronglyMeasurable a₁ (mu.restrict Omega₁))
    (hsym₁ : ∀ x ∈ (Omega₁ : Set (EuclideanSpace ℝ ι)), (a₁ x).IsSymm)
    (hell₂ : UniformlyEllipticOn (Omega₂ : Set (EuclideanSpace ℝ ι)) a₂ lam₂ Lam₂)
    (ha₂ : AEStronglyMeasurable a₂ (mu.restrict Omega₂))
    (hsym₂ : ∀ x ∈ (Omega₂ : Set (EuclideanSpace ℝ ι)), (a₂ x).IsSymm)
    {V : Set (EuclideanSpace ℝ ι)} {x₀ : EuclideanSpace ℝ ι}
    (hx₀₁ : x₀ ∈ frontier (Omega₁ : Set (EuclideanSpace ℝ ι)))
    (hx₀₂ : x₀ ∈ frontier (Omega₂ : Set (EuclideanSpace ℝ ι)))
    (hV : V ∈ 𝓝 x₀)
    (heq : (Omega₁ : Set (EuclideanSpace ℝ ι)) ∩ V = (Omega₂ : Set (EuclideanSpace ℝ ι)) ∩ V) :
    IsDivRegularBoundaryPoint mu Omega₁ a₁ x₀ ↔ IsDivRegularBoundaryPoint mu Omega₂ a₂ x₀ :=
  (littman_stampacchia_weinberger_iff mu hcard hb₁ hell₁ ha₁ hsym₁ hx₀₁).trans
    ((TauCeti.exists_isBarrier_iff_of_inter_eq Omega₁.isOpen Omega₂.isOpen hV heq).trans
      (littman_stampacchia_weinberger_iff mu hcard hb₂ hell₂ ha₂ hsym₂ hx₀₂).symm)

/-- **Exterior measure density implies divergence-form regularity** in dimensions $|\iota| \ge 3$:
every boundary point satisfying pointwise exterior measure density is regular for every symmetric
measurable uniformly elliptic divergence-form operator. -/
theorem isDivRegularBoundaryPoint_of_hasExteriorMeasureDensityAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (mu : Measure (EuclideanSpace ℝ ι)) [mu.IsAddHaarMeasure]
    (hcard : 3 ≤ Fintype.card ι)
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ ι)))
    {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ ι)) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), (a x).IsSymm)
    {θ₀ R₀ : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ ι)))
    (hdens : HasExteriorMeasureDensityAt mu (Omega : Set (EuclideanSpace ℝ ι)) θ₀ R₀ x₀) :
    IsDivRegularBoundaryPoint mu Omega a x₀ := by
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace]; omega)
  exact (isDivRegularBoundaryPoint_iff_hasWienerConditionAt mu hcard hb hell ha hsym hx₀).2
    hdens.hasWienerConditionAt

/-- **Exterior cone implies divergence-form regularity** in dimensions $n \ge 3$: every frontier
point satisfying a local exterior cone condition is regular for every symmetric measurable uniformly
elliptic divergence-form operator. -/
theorem isDivRegularBoundaryPoint_of_hasExteriorConeAt
    {n : ℕ} (hn : 3 ≤ n)
    (mu : Measure (EuclideanSpace ℝ (Fin n))) [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), (a x).IsSymm)
    {x₀ ν : EuclideanSpace ℝ (Fin n)} {κ ρ : ℝ}
    (hx₀ : x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hcone : HasExteriorConeAt (Omega : Set (EuclideanSpace ℝ (Fin n))) x₀ ν κ ρ) :
    IsDivRegularBoundaryPoint mu Omega a x₀ :=
  (littman_stampacchia_weinberger_iff mu (by simpa using hn) hb hell ha hsym hx₀).2
    (exists_isBarrier_of_hasExteriorConeAt (by omega) Omega.isOpen hx₀ hcone)

/-- **Global divergence-form boundary regularity on bounded Lipschitz domains** in dimensions
$n \ge 3$: every boundary point of a bounded Lipschitz domain is regular for every symmetric
measurable uniformly elliptic operator $-\mathrm{div}(a \nabla \cdot)$. -/
theorem forall_mem_frontier_isDivRegularBoundaryPoint_of_isBoundedLipschitzDomain
    {n : ℕ} (hn : 3 ≤ n)
    (mu : Measure (EuclideanSpace ℝ (Fin n))) [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hlip : IsBoundedLipschitzDomain (Omega : Set (EuclideanSpace ℝ (Fin n))))
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hell : UniformlyEllipticOn (Omega : Set (EuclideanSpace ℝ (Fin n))) a lam Lam)
    (ha : AEStronglyMeasurable a (mu.restrict Omega))
    (hsym : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin n))), (a x).IsSymm) :
    ∀ x₀ ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin n))),
      IsDivRegularBoundaryPoint mu Omega a x₀ := by
  obtain ⟨θ₀, R₀, hdens⟩ := hlip.exists_hasExteriorMeasureDensity mu
  have hb : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp hlip).1
  exact fun x₀ hx₀ ↦
    isDivRegularBoundaryPoint_of_hasExteriorMeasureDensityAt mu (by simpa using hn) hb hell ha hsym
      hx₀ (hdens.at_frontier hx₀)

end TauCeti.PDE

/-! ### 3. Consequences (under standard Lean axioms) of Wiener's Criterion -/

namespace TauCeti

/-- **Exterior measure density implies Laplacian Perron barrier** in dimensions $\dim E \ge 3$. -/
theorem exists_isBarrier_of_hasExteriorMeasureDensityAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {θ₀ R₀ : ℝ} {x₀ : E} (hx₀ : x₀ ∈ frontier Ω)
    (hdens : MeasureTheory.HasExteriorMeasureDensityAt mu Ω θ₀ R₀ x₀) :
    ∃ w : E → ℝ, TauCeti.IsBarrier Ω x₀ w := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact (wiener_criterion_iff mu hdim hΩ hb hx₀).2 hdens.hasWienerConditionAt

/-- **Global classical harmonic Dirichlet solvability under uniform exterior measure density** in
dimensions $\dim E \ge 3$. -/
theorem exists_harmonicOnNhd_of_hasExteriorMeasureDensity
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {θ₀ R₀ : ℝ} (hdens : MeasureTheory.HasExteriorMeasureDensity mu Ω θ₀ R₀)
    {g : E → ℝ} (hg : ContinuousOn g (frontier Ω)) :
    ∃ u : E → ℝ, InnerProductSpace.HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧
      Set.EqOn u g (frontier Ω) :=
  (forall_mem_frontier_exists_isBarrier_iff hΩ hb).1
    (fun _ hξ ↦ exists_isBarrier_of_hasExteriorMeasureDensityAt mu hdim hΩ hb hξ
      (hdens.at_frontier hξ)) g hg

/-- **Wiener's global Dirichlet solvability characterization** in dimensions $\dim E \ge 3$:
a bounded open set $\Omega \subseteq E$ solves the classical harmonic Dirichlet problem for every
continuous boundary datum on $\partial\Omega$ if and only if Wiener's dyadic $2$-capacity series
diverges at every point of $\partial\Omega$. -/
theorem forall_mem_frontier_hasWienerConditionAt_iff_dirichlet_solvable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (mu : Measure E) [mu.IsAddHaarMeasure]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {Ω : Set E} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) :
    (∀ ξ ∈ frontier Ω, MeasureTheory.HasWienerConditionAt mu Ω ξ) ↔
      ∀ g : E → ℝ, ContinuousOn g (frontier Ω) →
        ∃ u : E → ℝ, InnerProductSpace.HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧
          Set.EqOn u g (frontier Ω) :=
  (forall₂_congr fun _ hξ ↦ (wiener_criterion_iff mu hdim hΩ hb hξ).symm).trans
    (forall_mem_frontier_exists_isBarrier_iff hΩ hb)

end TauCeti

end

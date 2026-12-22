module

public import PaperLib.Dynamics.Flow.CoupledOscillator.Kuramoto
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Kuramoto Network Dynamics, Degree-Normalized Coupling, and Star-Graph Locking

This module develops finite-network Kuramoto coupled oscillator dynamics on simple graphs:

1. **Network Kuramoto vector field and co-rotating frame**: the graph-coupled sinusoidal phase
   velocity `PaperLib.Dynamics.kuramotoNetworkRHS`, neighbor-sum representation
   (`PaperLib.Dynamics.kuramotoNetworkRHS_eq_sum_adj`), zero-coupling and synchronized-state
   evaluation, uniform phase-translation invariance
   (`PaperLib.Dynamics.kuramotoNetworkRHS_add_const`), total frequency conservation for symmetric
   coupling (`PaperLib.Dynamics.sum_kuramotoNetworkRHS_eq`), and co-rotating frame differentiation
   (`PaperLib.Dynamics.hasDerivAt_kuramoto_coRotating_iff`).
2. **Co-rotating equilibria**: `PaperLib.Dynamics.IsCoRotatingEquilibrium` and exact identification
   of the collective synchronization frequency with the ensemble mean natural frequency
   (`PaperLib.Dynamics.coRotatingEquilibrium_freq_eq_mean`).
3. **Degree-normalized coupling**: linear degree normalization
   `PaperLib.Dynamics.linearDegreeCoupling` ($\sigma_{ij} = s / d_i$) and quadratic degree
   normalization `PaperLib.Dynamics.quadraticDegreeCoupling` ($\sigma_{ij} = s / (d_i d_j)$), with
   explicit evaluations on complete graphs $K_N$ and star graphs.
4. **Complete-graph mean-field reduction**: exact reduction of the all-to-all Kuramoto vector field
   on $K_N$ ($N \ge 2$) to the complex Kuramoto mean field and scalar order parameter
   (`PaperLib.Dynamics.kuramotoNetworkRHS_completeGraph_eq_orderParam`).
5. **Star-graph synchronization threshold**: exact necessary and sufficient frequency-deviation
   conditions for co-rotating equilibria on star graphs under both uniform coupling
   (`PaperLib.Dynamics.exists_coRotatingEquilibrium_starGraph_iff`) and quadratic degree-normalized
   coupling (`PaperLib.Dynamics.exists_coRotatingEquilibrium_starGraph_quadratic_iff`).

## Main definitions

- `PaperLib.Dynamics.kuramotoNetworkRHS`: sinusoidal phase-velocity vector field on a finite simple
  graph.
- `PaperLib.Dynamics.IsCoRotatingEquilibrium`: predicate for a phase-locked configuration with
  collective frequency $\Omega$.
- `PaperLib.Dynamics.linearDegreeCoupling`: linear degree-normalized coupling
  $\sigma_{ij} = s / d_i$.
- `PaperLib.Dynamics.quadraticDegreeCoupling`: symmetric quadratic degree-normalized coupling
  $\sigma_{ij} = s / (d_i d_j)$.

## Main results

- `PaperLib.Dynamics.kuramotoNetworkRHS_def`, `PaperLib.Dynamics.kuramotoNetworkRHS_eq_sum_adj`,
  `PaperLib.Dynamics.kuramotoNetworkRHS_zero_coupling`,
  `PaperLib.Dynamics.kuramotoNetworkRHS_add_const`, `PaperLib.Dynamics.kuramotoNetworkRHS_const`,
  `PaperLib.Dynamics.sum_kuramotoNetworkRHS_eq`,
  `PaperLib.Dynamics.hasDerivAt_kuramoto_coRotating_iff`.
- `PaperLib.Dynamics.isCoRotatingEquilibrium_iff`,
  `PaperLib.Dynamics.coRotatingEquilibrium_freq_eq_mean`.
- `PaperLib.Dynamics.linearDegreeCoupling_def`,
  `PaperLib.Dynamics.linearDegreeCoupling_completeGraph`,
  `PaperLib.Dynamics.sum_linearDegreeCoupling_completeGraph`,
  `PaperLib.Dynamics.kuramotoNetworkRHS_completeGraph_linearDegree`.
- `PaperLib.Dynamics.quadraticDegreeCoupling_def`, `PaperLib.Dynamics.quadraticDegreeCoupling_symm`,
  `PaperLib.Dynamics.quadraticDegreeCoupling_completeGraph`,
  `PaperLib.Dynamics.quadraticDegreeCoupling_starGraph`.
- `PaperLib.Dynamics.kuramotoNetworkRHS_completeGraph_eq_orderParam`.
- `PaperLib.Dynamics.exists_coRotatingEquilibrium_starGraph_iff`,
  `PaperLib.Dynamics.exists_coRotatingEquilibrium_starGraph_quadratic_iff`.

## References

- Y. Kuramoto, *Chemical Oscillations, Waves, and Turbulence*, Springer, 1984,
  doi:10.1007/978-3-642-69689-3.
- S. Watanabe and S. H. Strogatz, *Constants of motion for superconducting Josephson arrays*,
  Physica D: Nonlinear Phenomena, 1994, doi:10.1016/0167-2789(94)90196-1.
- S. H. Strogatz, *From Kuramoto to Crawford: exploring the onset of synchronization in
  populations of coupled oscillators*, Physica D: Nonlinear Phenomena, 2000,
  doi:10.1016/s0167-2789(00)00094-4.
- F. A. Rodrigues, T. K. DM. Peron, P. Ji, and J. Kurths, *The Kuramoto model in complex
  networks*, Physics Reports, 2015, doi:10.1016/j.physrep.2015.10.008.
- S. H. Strogatz, *Nonlinear Dynamics and Chaos*, CRC Press, 2018,
  doi:10.1201/9780429492563.
* Alexander Kalloniatis, Timothy McLennan-Smith, *Calibrating Coupling for Collaboration with
  Kuramoto*, arXiv:2311.15228 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

/-! ### Network Kuramoto vector field and co-rotating frame -/

section NetworkVectorField

/-- Right-hand side $\omega_i - \sum_{j \in V} \sigma_{ij} A_{ij} \sin(\theta_i - \theta_j)$ of
the Kuramoto coupled oscillator network on a finite simple graph $G$, unified onto
`PaperLib.Dynamics.weightedKuramotoVectorField`. -/
noncomputable def kuramotoNetworkRHS {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (θ : V → ℝ) (i : V) : ℝ :=
  let _ := ‹DecidableRel G.Adj›
  PaperLib.Dynamics.weightedKuramotoVectorField G σ ω θ i

/-- Definitional unfolding of `PaperLib.Dynamics.kuramotoNetworkRHS`. -/
theorem kuramotoNetworkRHS_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (θ : V → ℝ) (i : V) :
    kuramotoNetworkRHS G ω σ θ i =
      ω i - ∑ j : V, σ i j * G.adjMatrix ℝ i j * Real.sin (θ i - θ j) := by
  classical
  rw [kuramotoNetworkRHS, PaperLib.Dynamics.weightedKuramotoVectorField_apply,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [SimpleGraph.adjMatrix_apply]
  have hsin : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
    rw [← Real.sin_neg, neg_sub]
  by_cases h : G.Adj i j <;> simp [h, hsin]

/-- Rewrites `PaperLib.Dynamics.kuramotoNetworkRHS` as a sum over the neighbor finset
`G.neighborFinset i`. -/
theorem kuramotoNetworkRHS_eq_sum_adj {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (θ : V → ℝ) (i : V) :
    kuramotoNetworkRHS G ω σ θ i =
      ω i - ∑ j ∈ G.neighborFinset i, σ i j * Real.sin (θ i - θ j) := by
  rw [kuramotoNetworkRHS, PaperLib.Dynamics.weightedKuramotoVectorField_apply_neighborFinset,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsin : Real.sin (θ j - θ i) = -Real.sin (θ i - θ j) := by
    rw [← Real.sin_neg, neg_sub]
  rw [hsin, mul_neg]

/-- When all coupling weights vanish, `PaperLib.Dynamics.kuramotoNetworkRHS` reduces to the natural
frequency $\omega_i$. -/
@[simp]
theorem kuramotoNetworkRHS_zero_coupling {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (θ : V → ℝ) (i : V) :
    kuramotoNetworkRHS G ω (fun _ _ ↦ 0) θ i = ω i := by
  simp [kuramotoNetworkRHS]

/-- Uniform phase translations $\theta_j \mapsto \theta_j + c$ leave
`PaperLib.Dynamics.kuramotoNetworkRHS` invariant. -/
@[simp]
theorem kuramotoNetworkRHS_add_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (θ : V → ℝ) (c : ℝ) (i : V) :
    kuramotoNetworkRHS G ω σ (fun j ↦ θ j + c) i = kuramotoNetworkRHS G ω σ θ i := by
  simp [kuramotoNetworkRHS]

/-- On a phase-synchronized configuration $\theta_j = c$, `PaperLib.Dynamics.kuramotoNetworkRHS`
evaluates to $\omega_i$. -/
@[simp]
theorem kuramotoNetworkRHS_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (c : ℝ) (i : V) :
    kuramotoNetworkRHS G ω σ (fun _ ↦ c) i = ω i := by
  simp [kuramotoNetworkRHS]

/-- Total frequency conservation: for symmetric coupling ($\sigma_{ij} = \sigma_{ji}$), the sum
of `PaperLib.Dynamics.kuramotoNetworkRHS` over all vertices equals the sum of natural frequencies
$\sum_{i \in V} \omega_i$. -/
theorem sum_kuramotoNetworkRHS_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (hσ : ∀ i j, σ i j = σ j i) (θ : V → ℝ) :
    ∑ i : V, kuramotoNetworkRHS G ω σ θ i = ∑ i : V, ω i := by
  simpa [kuramotoNetworkRHS] using
    PaperLib.Dynamics.sum_weightedKuramotoVectorField G hσ ω θ

private lemma kuramotoNetworkRHS_sub_freq_sub_const {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (θ : V → ℝ) (Ω c : ℝ) (i : V) :
    kuramotoNetworkRHS G (fun j ↦ ω j - Ω) σ (fun j ↦ θ j - c) i =
      kuramotoNetworkRHS G ω σ θ i - Ω := by
  have hadd : kuramotoNetworkRHS G (fun j ↦ ω j - Ω) σ (fun j ↦ θ j + -c) i =
      kuramotoNetworkRHS G (fun j ↦ ω j - Ω) σ θ i :=
    kuramotoNetworkRHS_add_const G (fun j ↦ ω j - Ω) σ θ (-c) i
  simp only [sub_eq_add_neg] at hadd ⊢
  rw [hadd, kuramotoNetworkRHS, kuramotoNetworkRHS,
    PaperLib.Dynamics.weightedKuramotoVectorField_apply,
    PaperLib.Dynamics.weightedKuramotoVectorField_apply]
  ring

/-- Co-rotating frame transformation: for a phase trajectory
$\theta : \mathbb{R} \to V \to \mathbb{R}$ and rotating-frame frequency $\Omega$, the shifted
trajectory $s \mapsto \theta_i(s) - \Omega s$ satisfies the Kuramoto equation with detuned
frequencies $\omega_j - \Omega$ at time $t$ if and only if $\theta_i$ satisfies the Kuramoto
equation with frequencies $\omega_j$ at time $t$. -/
theorem hasDerivAt_kuramoto_coRotating_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (θ : ℝ → V → ℝ) (Ω t : ℝ) (i : V) :
    HasDerivAt (fun s ↦ θ s i - Ω * s)
      (kuramotoNetworkRHS G (fun j ↦ ω j - Ω) σ (fun j ↦ θ t j - Ω * t) i) t ↔
      HasDerivAt (fun s ↦ θ s i) (kuramotoNetworkRHS G ω σ (θ t) i) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul Ω
  rw [kuramotoNetworkRHS_sub_freq_sub_const G ω σ (θ t) Ω (Ω * t) i]
  constructor
  · intro hsub
    refine ((hsub.add hlin).congr_of_eventuallyEq (.of_forall fun s ↦ by simp)).congr_deriv
      (by ring)
  · intro hθ
    exact hθ.sub hlin

end NetworkVectorField

/-! ### Co-rotating equilibria -/

section CoRotatingEquilibrium

/-- A phase configuration $\phi : V \to \mathbb{R}$ is a co-rotating equilibrium with collective
frequency $\Omega \in \mathbb{R}$ if every oscillator has instantaneous phase velocity
`PaperLib.Dynamics.kuramotoNetworkRHS G ω σ ϕ i = Ω`. -/
def IsCoRotatingEquilibrium {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (Ω : ℝ) (ϕ : V → ℝ) : Prop :=
  ∀ i : V, kuramotoNetworkRHS G ω σ ϕ i = Ω

/-- Characterization of `PaperLib.Dynamics.IsCoRotatingEquilibrium`. -/
theorem isCoRotatingEquilibrium_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : V → ℝ) (σ : V → V → ℝ) (Ω : ℝ) (ϕ : V → ℝ) :
    IsCoRotatingEquilibrium G ω σ Ω ϕ ↔
      ∀ i : V, kuramotoNetworkRHS G ω σ ϕ i = Ω :=
  Iff.rfl

/-- For any nonempty oscillator network with symmetric coupling ($\sigma_{ij} = \sigma_{ji}$), the
collective frequency $\Omega$ of any co-rotating equilibrium equals the arithmetic mean
$|V|^{-1} \sum_{i \in V} \omega_i$ of the natural frequencies. -/
theorem coRotatingEquilibrium_freq_eq_mean {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {ω : V → ℝ} {σ : V → V → ℝ} {Ω : ℝ} {ϕ : V → ℝ}
    (hσ : ∀ i j, σ i j = σ j i) (heq : IsCoRotatingEquilibrium G ω σ Ω ϕ) :
    Ω = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ω i := by
  have hsum : ∑ i : V, kuramotoNetworkRHS G ω σ ϕ i = ∑ _i : V, Ω :=
    Finset.sum_congr rfl fun i _ ↦ heq i
  rw [sum_kuramotoNetworkRHS_eq G ω σ hσ ϕ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [hsum, inv_mul_cancel_left₀ hcard]

end CoRotatingEquilibrium

/-! ### Degree-normalized network coupling -/

section DegreeCoupling

/-- Linear degree-normalized coupling $\sigma_{ij} = s / d_i$ along edges $i \sim j$ of a finite
simple graph $G$, and $0$ otherwise (totalized to $0$ if $d_i = 0$). -/
noncomputable def linearDegreeCoupling {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (i j : V) : ℝ :=
  if G.Adj i j then s / (G.degree i : ℝ) else 0

/-- Definitional unfolding of `PaperLib.Dynamics.linearDegreeCoupling`. -/
theorem linearDegreeCoupling_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (i j : V) :
    linearDegreeCoupling G s i j = if G.Adj i j then s / (G.degree i : ℝ) else 0 := by
  rfl

private lemma degree_completeGraph {N : ℕ} (hN : 2 ≤ N) (i : Fin N) :
    ((⊤ : SimpleGraph (Fin N)).degree i : ℝ) = (N - 1 : ℝ) := by
  have hdeg : (⊤ : SimpleGraph (Fin N)).degree i = N - 1 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_top,
      Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  rw [hdeg, Nat.cast_sub (by omega), Nat.cast_one]

/-- On the complete graph $K_N$ with $N \ge 2$, linear degree-normalized coupling assigns weight
$s / (N - 1)$ to every distinct pair $i \neq j$ and $0$ on the diagonal. -/
theorem linearDegreeCoupling_completeGraph {N : ℕ} (hN : 2 ≤ N) (s : ℝ) (i j : Fin N) :
    linearDegreeCoupling (⊤ : SimpleGraph (Fin N)) s i j =
      if i ≠ j then s / (N - 1 : ℝ) else 0 := by
  simp only [linearDegreeCoupling_def, SimpleGraph.top_adj, degree_completeGraph hN i]

/-- On the complete graph $K_N$ with $N \ge 2$, the total linear-degree coupling weight incident to
each node equals $s$ independently of $N$. -/
theorem sum_linearDegreeCoupling_completeGraph {N : ℕ} (hN : 2 ≤ N) (s : ℝ) (i : Fin N) :
    ∑ j : Fin N, linearDegreeCoupling (⊤ : SimpleGraph (Fin N)) s i j *
      (⊤ : SimpleGraph (Fin N)).adjMatrix ℝ i j = s := by
  have hterm : ∀ j : Fin N,
      linearDegreeCoupling (⊤ : SimpleGraph (Fin N)) s i j *
        (⊤ : SimpleGraph (Fin N)).adjMatrix ℝ i j =
        if j ∈ ({i}ᶜ : Finset (Fin N)) then s / (N - 1 : ℝ) else 0 := by
    intro j
    simp only [linearDegreeCoupling_completeGraph hN, SimpleGraph.adjMatrix_apply,
      SimpleGraph.top_adj]
    by_cases hij : i = j
    · subst hij
      simp
    · have hj : j ∈ ({i}ᶜ : Finset (Fin N)) :=
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (Ne.symm hij))
      simp [hij, hj]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hne : (N - 1 : ℝ) ≠ 0 := by
    have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  exact mul_div_cancel₀ s hne

/-- Evaluation of `PaperLib.Dynamics.kuramotoNetworkRHS` on the complete graph $K_N$ ($N \ge 2$)
under linear degree-normalized coupling, where the per-node coupling weight sums to $s$
independently of $N$. -/
theorem kuramotoNetworkRHS_completeGraph_linearDegree {N : ℕ} (hN : 2 ≤ N)
    (ω : Fin N → ℝ) (s : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N)) ω
      (linearDegreeCoupling (⊤ : SimpleGraph (Fin N)) s) θ i =
      ω i - (s / (N - 1 : ℝ)) * ∑ j : Fin N, Real.sin (θ i - θ j) := by
  rw [kuramotoNetworkRHS_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [linearDegreeCoupling_completeGraph hN, SimpleGraph.adjMatrix_apply,
    SimpleGraph.top_adj]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Quadratic degree-normalized coupling $\sigma_{ij} = s / (d_i d_j)$ along edges $i \sim j$ of a
finite simple graph $G$, and $0$ otherwise. -/
noncomputable def quadraticDegreeCoupling {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (i j : V) : ℝ :=
  if G.Adj i j then s / ((G.degree i : ℝ) * (G.degree j : ℝ)) else 0

/-- Definitional unfolding of `PaperLib.Dynamics.quadraticDegreeCoupling`. -/
theorem quadraticDegreeCoupling_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (i j : V) :
    quadraticDegreeCoupling G s i j =
      if G.Adj i j then s / ((G.degree i : ℝ) * (G.degree j : ℝ)) else 0 := by
  rfl

/-- Quadratic degree-normalized coupling is symmetric: $\sigma_{ij} = \sigma_{ji}$. -/
theorem quadraticDegreeCoupling_symm {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : ℝ) (i j : V) :
    quadraticDegreeCoupling G s i j = quadraticDegreeCoupling G s j i := by
  simp only [quadraticDegreeCoupling_def, G.adj_comm i j, mul_comm (G.degree i : ℝ)]

/-- On the complete graph $K_N$ with $N \ge 2$, quadratic degree-normalized coupling equals
$s / (N - 1)^2$ on off-diagonal pairs and $0$ on the diagonal. -/
theorem quadraticDegreeCoupling_completeGraph {N : ℕ} (hN : 2 ≤ N) (s : ℝ) (i j : Fin N) :
    quadraticDegreeCoupling (⊤ : SimpleGraph (Fin N)) s i j =
      if i ≠ j then s / ((N - 1 : ℝ) ^ 2) else 0 := by
  simp only [quadraticDegreeCoupling_def, SimpleGraph.top_adj, degree_completeGraph hN i,
    degree_completeGraph hN j, sq]

/-- On the star graph centered at $r$ with $|V| \ge 2$, quadratic degree-normalized coupling equals
$s / (|V| - 1)$ on every edge and $0$ otherwise. -/
theorem quadraticDegreeCoupling_starGraph {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (r : V) (s : ℝ) (i j : V) :
    quadraticDegreeCoupling (SimpleGraph.starGraph r) s i j =
      if (SimpleGraph.starGraph r).Adj i j then s / (Fintype.card V - 1 : ℝ) else 0 := by
  rw [quadraticDegreeCoupling_def]
  split_ifs with hadj
  · obtain ⟨hne, hir | hjr⟩ := SimpleGraph.starGraph_adj.mp hadj
    · subst hir
      rw [SimpleGraph.degree_starGraph_center,
        SimpleGraph.degree_starGraph_of_ne_center hne.symm, Nat.cast_sub (by omega)]
      simp
    · subst hjr
      rw [SimpleGraph.degree_starGraph_of_ne_center hne,
        SimpleGraph.degree_starGraph_center, Nat.cast_sub (by omega)]
      simp
  · rfl

end DegreeCoupling

/-! ### Complete-graph mean-field reduction -/

section CompleteGraphMeanField

open _root_.Dynamics

private lemma im_exp_ofReal_mul_I (x : ℝ) :
    (Complex.exp ((x : ℝ) * Complex.I)).im = Real.sin x := by
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, mul_one, mul_zero, add_zero, zero_add]

/-- On the complete graph $K_N$ ($N \ge 2$) with uniform coupling $K$, the Kuramoto vector field
reduces to the mean-field form
$\omega_i - K N R(\theta) \sin(\theta_i - \arg(Z(\theta)))$,
where $Z(\theta)$ is `Dynamics.kuramotoMeanField N θ` and $R(\theta)$ is
`Dynamics.kuramotoOrderParam N θ`. -/
theorem kuramotoNetworkRHS_completeGraph_eq_orderParam {N : ℕ} (hN : 2 ≤ N)
    (ω : Fin N → ℝ) (K : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    kuramotoNetworkRHS (⊤ : SimpleGraph (Fin N)) ω (fun _ _ ↦ K) θ i =
      ω i - K * (N : ℝ) * kuramotoOrderParam N θ *
        Real.sin (θ i - Complex.arg (kuramotoMeanField N θ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let z : ℂ := kuramotoMeanField N θ
  let R : ℝ := kuramotoOrderParam N θ
  let ψ : ℝ := Complex.arg z
  have hpolar : (R : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) = z := by
    change (kuramotoOrderParam N θ : ℂ) * Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z
    rw [kuramotoOrderParam_def]
    exact Complex.norm_mul_exp_arg_mul_I z
  have hmul :
      (R : ℂ) * Complex.exp (((ψ - θ i : ℝ) : ℂ) * Complex.I) =
        (((N : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin N, Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) := by
    calc
      (R : ℂ) * Complex.exp (((ψ - θ i : ℝ) : ℂ) * Complex.I)
          = (R : ℂ) * (Complex.exp ((ψ : ℂ) * Complex.I) *
              Complex.exp (-((θ i : ℂ) * Complex.I))) := by
            congr 1
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
      _ = z * Complex.exp (-((θ i : ℂ) * Complex.I)) := by
            rw [← mul_assoc, hpolar]
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) *
            ((∑ j : Fin N, Complex.exp (Complex.I * (θ j : ℂ))) *
              Complex.exp (-((θ i : ℂ) * Complex.I))) := by
            change kuramotoMeanField N θ * Complex.exp (-((θ i : ℂ) * Complex.I)) = _
            rw [kuramotoMeanField_def, Complex.ofReal_inv, mul_assoc]
      _ = (((N : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ j : Fin N, Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I) := by
            congr 1
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
  have him := congrArg Complex.im hmul
  have him_lhs :
      ((R : ℂ) * Complex.exp (((ψ - θ i : ℝ) : ℂ) * Complex.I)).im = R * Real.sin (ψ - θ i) := by
    rw [Complex.im_ofReal_mul, im_exp_ofReal_mul_I]
  have him_rhs :
      ((((N : ℝ)⁻¹ : ℝ) : ℂ) *
          ∑ j : Fin N, Complex.exp (((θ j - θ i : ℝ) : ℂ) * Complex.I)).im =
        (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (θ j - θ i) := by
    rw [Complex.im_ofReal_mul, Complex.im_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ im_exp_ofReal_mul_I (θ j - θ i)
  rw [him_lhs, him_rhs] at him
  have him_neg :
      (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (θ j - θ i) =
        -((N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (θ i - θ j)) := by
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Real.sin_neg, neg_sub]
  have hsin_psi : Real.sin (ψ - θ i) = -Real.sin (θ i - ψ) := by
    rw [← Real.sin_neg, neg_sub]
  rw [hsin_psi, him_neg] at him
  have hsum_sin :
      ∑ j : Fin N, Real.sin (θ i - θ j) = (N : ℝ) * R * Real.sin (θ i - ψ) := by
    have him' : R * Real.sin (θ i - ψ) = (N : ℝ)⁻¹ * ∑ j : Fin N, Real.sin (θ i - θ j) := by
      linarith
    rw [mul_assoc, him', mul_inv_cancel_left₀ hN_ne]
  rw [kuramotoNetworkRHS_def]
  have hrhs_sum :
      (∑ j : Fin N, K * (⊤ : SimpleGraph (Fin N)).adjMatrix ℝ i j * Real.sin (θ i - θ j)) =
        K * ∑ j : Fin N, Real.sin (θ i - θ j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.top_adj]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [hrhs_sum, hsum_sin]
  change ω i - K * ((N : ℝ) * R * Real.sin (θ i - ψ)) =
    ω i - K * (N : ℝ) * R * Real.sin (θ i - ψ)
  ring

end CompleteGraphMeanField

/-! ### Star-graph synchronization threshold -/

section StarGraphEquilibrium

private lemma kuramotoNetworkRHS_starGraph_ne {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (ω : V → ℝ) (σ : V → V → ℝ) (ϕ : V → ℝ) {v : V} (hv : v ≠ r) :
    kuramotoNetworkRHS (SimpleGraph.starGraph r) ω σ ϕ v =
      ω v - σ v r * Real.sin (ϕ v - ϕ r) := by
  rw [kuramotoNetworkRHS_def]
  congr 1
  have hsingle :
      (∑ j : V, σ v j * (SimpleGraph.starGraph r).adjMatrix ℝ v j * Real.sin (ϕ v - ϕ j)) =
        ∑ j : V, if j = r then σ v j * Real.sin (ϕ v - ϕ j) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
    by_cases hjr : j = r
    · subst hjr
      simp [hv]
    · simp [hv, hjr]
  rw [hsingle, Finset.sum_ite_eq' Finset.univ r (fun j ↦ σ v j * Real.sin (ϕ v - ϕ j))]
  simp

private lemma kuramotoNetworkRHS_starGraph_center {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (ω : V → ℝ) (σ : V → V → ℝ) (ϕ : V → ℝ) :
    kuramotoNetworkRHS (SimpleGraph.starGraph r) ω σ ϕ r =
      ω r + ∑ v ∈ ({r}ᶜ : Finset V), σ r v * Real.sin (ϕ v - ϕ r) := by
  rw [kuramotoNetworkRHS_def, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  have hterm : ∀ j : V,
      -(σ r j * (SimpleGraph.starGraph r).adjMatrix ℝ r j * Real.sin (ϕ r - ϕ j)) =
        if j ∈ ({r}ᶜ : Finset V) then σ r j * Real.sin (ϕ j - ϕ r) else 0 := by
    intro j
    simp only [SimpleGraph.adjMatrix_apply, SimpleGraph.starGraph_adj]
    by_cases hjr : j = r
    · subst hjr
      simp
    · have hjmem : j ∈ ({r}ᶜ : Finset V) :=
        Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hjr)
      have hsin : -Real.sin (ϕ r - ϕ j) = Real.sin (ϕ j - ϕ r) := by
        rw [← Real.sin_neg, neg_sub]
      simp [Ne.symm hjr, hjmem, ← hsin]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma exists_coRotatingEquilibrium_starGraph_of_edge_const
    {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) (σ : V → V → ℝ)
    (hσ_symm : ∀ i j, σ i j = σ j i)
    {K : ℝ} (hK : 0 < K) (hσ_edge : ∀ v : V, v ≠ r → σ v r = K) :
    let ωBar := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ω i
    (∃ Ω ϕ, IsCoRotatingEquilibrium (SimpleGraph.starGraph r) ω σ Ω ϕ) ↔
      ∀ v : V, v ≠ r → |ω v - ωBar| ≤ K := by
  intro ωBar
  have hcard_pos : 0 < Fintype.card V := by omega
  have : Nonempty V := Fintype.card_pos_iff.mp hcard_pos
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  constructor
  · rintro ⟨Ω, ϕ, heq⟩ v hv
    have hΩ : Ω = ωBar := coRotatingEquilibrium_freq_eq_mean hσ_symm heq
    have heqv := heq v
    rw [kuramotoNetworkRHS_starGraph_ne r ω σ ϕ hv, hσ_edge v hv, hΩ] at heqv
    have hdiff : ω v - ωBar = K * Real.sin (ϕ v - ϕ r) := by linarith
    rw [hdiff, abs_mul, abs_of_pos hK]
    exact mul_le_of_le_one_right hK.le (Real.abs_sin_le_one (ϕ v - ϕ r))
  · intro hbound
    refine ⟨ωBar, fun v ↦ if v = r then 0 else Real.arcsin ((ω v - ωBar) / K), ?_⟩
    set ϕ : V → ℝ := fun v ↦ if v = r then 0 else Real.arcsin ((ω v - ωBar) / K)
    have hϕr : ϕ r = 0 := by simp [ϕ]
    have hleaf_sin : ∀ v : V, v ≠ r → K * Real.sin (ϕ v - ϕ r) = ω v - ωBar := by
      intro v hv
      have hdiv : |(ω v - ωBar) / K| ≤ 1 := by
        rw [abs_div, abs_of_pos hK]
        exact (div_le_one hK).mpr (hbound v hv)
      obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
      have hϕv : ϕ v = Real.arcsin ((ω v - ωBar) / K) := by simp [ϕ, hv]
      rw [hϕv, hϕr, sub_zero, Real.sin_arcsin hlo hhi, mul_div_cancel₀ _ hK.ne']
    intro i
    by_cases hir : i = r
    · subst hir
      rw [kuramotoNetworkRHS_starGraph_center i ω σ ϕ]
      have hsum_leaf :
          (∑ v ∈ ({i}ᶜ : Finset V), σ i v * Real.sin (ϕ v - ϕ i)) =
            ∑ v ∈ ({i}ᶜ : Finset V), (ω v - ωBar) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvi : v ≠ i := Finset.notMem_singleton.mp (Finset.mem_compl.mp hv)
        rw [← hσ_symm v i, hσ_edge v hvi, hleaf_sin v hvi]
      rw [hsum_leaf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_compl,
        Finset.card_singleton, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
      have hsplit : ω i + ∑ v ∈ ({i}ᶜ : Finset V), ω v = ∑ v : V, ω v := by
        have h := Finset.sum_add_sum_compl ({i} : Finset V) ω
        simpa only [Finset.sum_singleton] using h
      have htotal : ∑ v : V, ω v = (Fintype.card V : ℝ) * ωBar := by
        rw [← mul_inv_cancel_left₀ hcard_ne (∑ v : V, ω v)]
      linarith
    · rw [kuramotoNetworkRHS_starGraph_ne r ω σ ϕ hir, hσ_edge i hir, hleaf_sin i hir]
      ring

/-- Exact synchronization threshold on a star graph under uniform coupling $K > 0$: a co-rotating
equilibrium exists if and only if every leaf natural frequency $\omega_v$ ($v \neq r$) lies within
$K$ of the ensemble mean frequency $\bar{\omega}$. -/
theorem exists_coRotatingEquilibrium_starGraph_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {K : ℝ} (hK : 0 < K) :
    let ωBar := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ω i
    (∃ Ω ϕ, IsCoRotatingEquilibrium (SimpleGraph.starGraph r) ω (fun _ _ ↦ K) Ω ϕ) ↔
      ∀ v : V, v ≠ r → |ω v - ωBar| ≤ K :=
  exists_coRotatingEquilibrium_starGraph_of_edge_const r hcard ω (fun _ _ ↦ K)
    (fun _ _ ↦ rfl) hK (fun _ _ ↦ rfl)

/-- Exact synchronization threshold on a star graph under quadratic degree-normalized coupling
($s > 0$): a co-rotating equilibrium exists if and only if every leaf natural frequency $\omega_v$
($v \neq r$) lies within $s / (|V| - 1)$ of the ensemble mean frequency $\bar{\omega}$. -/
theorem exists_coRotatingEquilibrium_starGraph_quadratic_iff
    {V : Type*} [Fintype V] [DecidableEq V]
    (r : V) (hcard : 2 ≤ Fintype.card V) (ω : V → ℝ) {s : ℝ} (hs : 0 < s) :
    let ωBar := (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ω i
    (∃ Ω ϕ, IsCoRotatingEquilibrium (SimpleGraph.starGraph r) ω
      (quadraticDegreeCoupling (SimpleGraph.starGraph r) s) Ω ϕ) ↔
      ∀ v : V, v ≠ r → |ω v - ωBar| ≤ s / (Fintype.card V - 1 : ℝ) := by
  have hdenom : (0 : ℝ) < (Fintype.card V - 1 : ℝ) := by
    have h2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  refine exists_coRotatingEquilibrium_starGraph_of_edge_const r hcard ω
    (quadraticDegreeCoupling (SimpleGraph.starGraph r) s)
    (quadraticDegreeCoupling_symm (SimpleGraph.starGraph r) s)
    (div_pos hs hdenom) fun v hv ↦ ?_
  rw [quadraticDegreeCoupling_starGraph hcard r s v r]
  split_ifs with hadj
  · rfl
  · exact False.elim (hadj (SimpleGraph.starGraph_center_adj' hv.symm))

/-- Intended-domain synchronization witness on the 4-node star graph: for heterogeneous frequencies
$\omega = (3, 1, 0, 0)$ (mean $\bar{\omega} = 1$ and leaf deviations $\le 1$), both uniform
coupling $K = 1$ and quadratic degree-normalized coupling $s = 3$ admit co-rotating equilibria. -/
private theorem exists_coRotatingEquilibrium_starGraph_witness :
    ∃ (ω : Fin 4 → ℝ) (Ω₁ : ℝ) (ϕ₁ : Fin 4 → ℝ) (Ω₂ : ℝ) (ϕ₂ : Fin 4 → ℝ),
      IsCoRotatingEquilibrium (SimpleGraph.starGraph (0 : Fin 4)) ω (fun _ _ ↦ 1) Ω₁ ϕ₁ ∧
        IsCoRotatingEquilibrium (SimpleGraph.starGraph (0 : Fin 4)) ω
          (quadraticDegreeCoupling (SimpleGraph.starGraph (0 : Fin 4)) 3) Ω₂ ϕ₂ := by
  let ω : Fin 4 → ℝ := ![3, 1, 0, 0]
  have hcard : 2 ≤ Fintype.card (Fin 4) := by decide
  have hmean : (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i : Fin 4, ω i = 1 := by
    rw [Fintype.card_fin, Fin.sum_univ_four]
    norm_num [ω]
  have hbound : ∀ v : Fin 4, v ≠ 0 →
      |ω v - (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i : Fin 4, ω i| ≤ 1 := by
    intro v hv
    rw [hmean]
    fin_cases v <;> simp_all [ω]
  obtain ⟨Ω₁, ϕ₁, h₁⟩ :=
    (exists_coRotatingEquilibrium_starGraph_iff (0 : Fin 4) hcard ω (by norm_num)).mpr hbound
  have hbound₂ : ∀ v : Fin 4, v ≠ 0 →
      |ω v - (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i : Fin 4, ω i| ≤
        3 / (Fintype.card (Fin 4) - 1 : ℝ) := by
    intro v hv
    have h1 := hbound v hv
    rw [hmean] at h1 ⊢
    rw [Fintype.card_fin]
    norm_num
    exact h1
  obtain ⟨Ω₂, ϕ₂, h₂⟩ :=
    (exists_coRotatingEquilibrium_starGraph_quadratic_iff (0 : Fin 4) hcard ω
      (by norm_num)).mpr hbound₂
  exact ⟨ω, Ω₁, ϕ₁, Ω₂, ϕ₂, h₁, h₂⟩

/-- Breakdown counterexample on the 4-node star graph: for heterogeneous frequencies
$\omega = (3, 1, 0, 0)$ (mean $\bar{\omega} = 1$, maximum leaf deviation $1$), subcritical
coupling ($K = 1/2$ uniform or $s = 2$ quadratic degree-normalized) admits no co-rotating
equilibrium. -/
private theorem not_coRotatingEquilibrium_starGraph_witness :
    let ω : Fin 4 → ℝ := ![3, 1, 0, 0]
    (¬ ∃ Ω ϕ, IsCoRotatingEquilibrium (SimpleGraph.starGraph (0 : Fin 4))
      ω (fun _ _ ↦ 1 / 2) Ω ϕ) ∧
      (¬ ∃ Ω ϕ, IsCoRotatingEquilibrium (SimpleGraph.starGraph (0 : Fin 4)) ω
        (quadraticDegreeCoupling (SimpleGraph.starGraph (0 : Fin 4)) 2) Ω ϕ) := by
  intro ω
  have hcard : 2 ≤ Fintype.card (Fin 4) := by decide
  have hmean : (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i : Fin 4, ω i = 1 := by
    rw [Fintype.card_fin, Fin.sum_univ_four]
    norm_num [ω]
  have hdev : |ω 2 - (Fintype.card (Fin 4) : ℝ)⁻¹ * ∑ i : Fin 4, ω i| = 1 := by
    rw [hmean]
    norm_num [ω]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hle := (exists_coRotatingEquilibrium_starGraph_iff
      (0 : Fin 4) hcard ω (by norm_num)).mp h 2 (by decide)
    linarith
  · have hle := (exists_coRotatingEquilibrium_starGraph_quadratic_iff
      (0 : Fin 4) hcard ω (by norm_num)).mp h 2 (by decide)
    rw [hmean] at hdev hle
    rw [Fintype.card_fin] at hle
    norm_num at hle
    linarith

end StarGraphEquilibrium

end PaperLib.Dynamics

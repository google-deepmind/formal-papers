module

public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hopfield Neural Networks, Graph-Minor Capacity Bounds, and Lyapunov Energy Dynamics

Foundational theory of deterministic Hopfield neural networks on an arbitrary neuron index set `ι`
over `ℝ`, connecting discrete bipolar (`{-1, +1}`) threshold dynamics to quadratic unconstrained
binary optimization (QUBO), Ising spin Hamiltonians, continuous Euclidean energy gradients, and
bounded-degree hardware minor-embedding limits.

## Main declarations

- **Network architecture**: `HopfieldNet`, `HopfieldNet.zero`, `HopfieldNet.IsSymmetric`,
  `HopfieldNet.IsHollow`, `HopfieldNet.IsWellFormed`, `HopfieldNet.isWellFormed_zero`.
- **Interaction topology and hardware minor bound**: `HopfieldNet.interactionGraph`,
  `HopfieldNet.interactionGraph_le_completeGraph`,
  `HopfieldNet.interactionGraph_eq_completeGraph_iff`, `card_completeMinor_le`.
- **Energy, QUBO/Ising equivalence, local fields, and gradients**: `HopfieldNet.energy`,
  `HopfieldNet.energy_eq_sum`, `HopfieldNet.energy_eq_quboObj`,
  `HopfieldNet.energy_eq_isingHamiltonian`, `HopfieldNet.energyGrad`, `HopfieldNet.localField`,
  `HopfieldNet.localField_eq_neg_energyGrad`, `HopfieldNet.energyGrad_eq_neg_localField`,
  `HopfieldNet.euclideanEnergy`, `HopfieldNet.hasFDerivAt_euclideanEnergy_general`,
  `HopfieldNet.hasGradientAt_euclideanEnergy_general`, `HopfieldNet.differentiable_euclideanEnergy`,
  `HopfieldNet.hasGradientAt_euclideanEnergy`, `HopfieldNet.hasFDerivAt_euclideanEnergy`,
  `HopfieldNet.gradient_euclideanEnergy`, `HopfieldNet.gradient_euclideanEnergy_ofLp`.
- **Bipolar sign and state update operators**: `bipolarSign`, `HopfieldNet.setCoord`,
  `HopfieldNet.updateNeuron`, `HopfieldNet.updateAll`, `HopfieldNet.updateSubset`.
- **Lyapunov energy monotonicity**: `HopfieldNet.energy_setCoord_sub_general`,
  `HopfieldNet.energy_setCoord_sub`, `HopfieldNet.energy_update_sub`,
  `HopfieldNet.energy_updateNeuron_sub`, `HopfieldNet.energy_updateNeuron_sub_of_ne`,
  `HopfieldNet.energy_updateNeuron_le`, `HopfieldNet.energy_updateNeuron_lt`,
  `HopfieldNet.energy_updateSubset_le_of_pairwise_zero`.

## References

* David Biesner, Thore Gerlach, Christian Bauckhage, Bernd Kliem, Rafet Sifa, *Solving Subset
  Sum Problems using Quantum Inspired Optimization Algorithms with Applications in Auditing and
  Financial Data Analysis*, arXiv:2211.02653 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace NeuralNetwork

/-! ### Hopfield network structure and architectural predicates -/

section Architecture

/-- A deterministic Hopfield neural network on neuron index set `ι` with real synaptic weight
matrix `weights` and firing threshold vector `threshold`. -/
@[ext]
structure HopfieldNet (ι : Type*) where
  /-- Synaptic coupling matrix between neurons. -/
  weights : Matrix ι ι ℝ
  /-- Firing threshold vector at each neuron. -/
  threshold : ι → ℝ

/-- The trivial Hopfield network with zero synaptic weights and zero thresholds. -/
@[expose] def HopfieldNet.zero (ι : Type*) : HopfieldNet ι where
  weights := 0
  threshold := 0

/-- Definitional unfolding for `HopfieldNet.zero`. -/
theorem HopfieldNet.zero_def (ι : Type*) :
    HopfieldNet.zero ι = { weights := 0, threshold := 0 } := rfl

/-- The weight matrix of `HopfieldNet.zero` is `0`. -/
@[simp, grind =]
theorem HopfieldNet.zero_weights (ι : Type*) : (HopfieldNet.zero ι).weights = 0 := rfl

/-- The threshold vector of `HopfieldNet.zero` is `0`. -/
@[simp, grind =]
theorem HopfieldNet.zero_threshold (ι : Type*) : (HopfieldNet.zero ι).threshold = 0 := rfl

/-- A Hopfield network is symmetric if its synaptic weight matrix satisfies `Wᵀ = W`. -/
@[expose] def HopfieldNet.IsSymmetric {ι : Type*} (net : HopfieldNet ι) : Prop :=
  net.weights.IsSymm

/-- Definitional unfolding for `HopfieldNet.IsSymmetric`. -/
theorem HopfieldNet.isSymmetric_def {ι : Type*} (net : HopfieldNet ι) :
    net.IsSymmetric = net.weights.IsSymm := rfl

/-- Characterization of `HopfieldNet.IsSymmetric` as matrix symmetry. -/
@[simp, grind =]
theorem HopfieldNet.isSymmetric_iff {ι : Type*} (net : HopfieldNet ι) :
    net.IsSymmetric ↔ net.weights.IsSymm := Iff.rfl

/-- Symmetry yields equality of reciprocal synaptic weights `W i j = W j i`. -/
theorem HopfieldNet.IsSymmetric.weights_apply {ι : Type*} {net : HopfieldNet ι}
    (h : net.IsSymmetric) (i j : ι) : net.weights i j = net.weights j i :=
  Matrix.IsSymm.apply h j i

/-- A Hopfield network is hollow if every neuron has zero self-coupling (`W i i = 0`). -/
@[expose] def HopfieldNet.IsHollow {ι : Type*} (net : HopfieldNet ι) : Prop :=
  ∀ i : ι, net.weights i i = 0

/-- Definitional unfolding for `HopfieldNet.IsHollow`. -/
theorem HopfieldNet.isHollow_def {ι : Type*} (net : HopfieldNet ι) :
    net.IsHollow = ∀ i : ι, net.weights i i = 0 := rfl

/-- Characterization of `HopfieldNet.IsHollow` as vanishing diagonal entries. -/
theorem HopfieldNet.isHollow_iff {ι : Type*} (net : HopfieldNet ι) :
    net.IsHollow ↔ ∀ i : ι, net.weights i i = 0 := Iff.rfl

/-- Hollowness yields `W i i = 0` at every neuron `i`. -/
theorem HopfieldNet.IsHollow.diag_zero {ι : Type*} {net : HopfieldNet ι}
    (h : net.IsHollow) (i : ι) : net.weights i i = 0 := h i

/-- A Hopfield network is well-formed if its synaptic weight matrix is symmetric and hollow. -/
@[expose] def HopfieldNet.IsWellFormed {ι : Type*} (net : HopfieldNet ι) : Prop :=
  net.IsSymmetric ∧ net.IsHollow

/-- Definitional unfolding for `HopfieldNet.IsWellFormed`. -/
theorem HopfieldNet.isWellFormed_def {ι : Type*} (net : HopfieldNet ι) :
    net.IsWellFormed = (net.IsSymmetric ∧ net.IsHollow) := rfl

/-- Characterization of `HopfieldNet.IsWellFormed` as symmetry and hollowness. -/
@[simp, grind =]
theorem HopfieldNet.isWellFormed_iff {ι : Type*} (net : HopfieldNet ι) :
    net.IsWellFormed ↔ net.IsSymmetric ∧ net.IsHollow := Iff.rfl

/-- Projection from `HopfieldNet.IsWellFormed` to `HopfieldNet.IsSymmetric`. -/
theorem HopfieldNet.IsWellFormed.isSymmetric {ι : Type*} {net : HopfieldNet ι}
    (h : net.IsWellFormed) : net.IsSymmetric := h.1

/-- Projection from `HopfieldNet.IsWellFormed` to `HopfieldNet.IsHollow`. -/
theorem HopfieldNet.IsWellFormed.isHollow {ι : Type*} {net : HopfieldNet ι}
    (h : net.IsWellFormed) : net.IsHollow := h.2

/-- The zero Hopfield network is well-formed. -/
theorem HopfieldNet.isWellFormed_zero (ι : Type*) : (HopfieldNet.zero ι).IsWellFormed :=
  ⟨Matrix.isSymm_zero, fun _ ↦ rfl⟩

end Architecture

/-! ### Interaction graph and bounded-degree complete-minor bound -/

section GraphTopology

/-- Undirected interaction graph of a Hopfield network on `ι`, joining distinct neurons `i ≠ j`
whenever at least one directed synaptic weight `W i j` or `W j i` is nonzero. -/
@[expose] def HopfieldNet.interactionGraph {ι : Type*} (net : HopfieldNet ι) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ (net.weights i j ≠ 0 ∨ net.weights j i ≠ 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding for `HopfieldNet.interactionGraph`. -/
theorem HopfieldNet.interactionGraph_def {ι : Type*} (net : HopfieldNet ι) :
    net.interactionGraph =
      { Adj := fun i j ↦ i ≠ j ∧ (net.weights i j ≠ 0 ∨ net.weights j i ≠ 0)
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `HopfieldNet.interactionGraph`. -/
@[simp, grind =]
theorem HopfieldNet.interactionGraph_adj {ι : Type*} (net : HopfieldNet ι) (i j : ι) :
    net.interactionGraph.Adj i j ↔ i ≠ j ∧ (net.weights i j ≠ 0 ∨ net.weights j i ≠ 0) :=
  Iff.rfl

/-- The interaction graph is a subgraph of the complete graph `⊤` on `ι`. -/
theorem HopfieldNet.interactionGraph_le_completeGraph {ι : Type*} (net : HopfieldNet ι) :
    net.interactionGraph ≤ ⊤ :=
  fun _ _ h ↦ h.1

/-- The interaction graph equals the complete graph `⊤` iff every off-diagonal pair has at least
one nonzero synaptic weight. -/
theorem HopfieldNet.interactionGraph_eq_completeGraph_iff {ι : Type*} (net : HopfieldNet ι) :
    net.interactionGraph = ⊤ ↔ ∀ i j : ι, i ≠ j → net.weights i j ≠ 0 ∨ net.weights j i ≠ 0 := by
  constructor
  · intro h i j hij
    have hadj : net.interactionGraph.Adj i j := by
      rw [h]
      exact hij
    exact hadj.2
  · intro h
    ext i j
    simp only [interactionGraph_adj, SimpleGraph.top_adj]
    exact ⟨fun hij ↦ hij.1, fun hij ↦ ⟨hij, h i j hij⟩⟩

/-- Minor-embedding capacity bound: if a simple graph `G` with maximum degree at most `Δ` contains
`n` pairwise disjoint vertex subsets `C 0, ..., C (n - 1)` (not necessarily inducing connected
subgraphs) with an edge between every distinct pair, then `n * (n - 1) ≤ Δ * Fintype.card V`. -/
theorem card_completeMinor_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ n : ℕ) (hdeg : ∀ v, G.degree v ≤ Δ)
    (C : Fin n → Finset V) (hdisj : Pairwise fun i j ↦ Disjoint (C i) (C j))
    (hadj : ∀ i j, i ≠ j → ∃ u ∈ C i, ∃ v ∈ C j, G.Adj u v) :
    n * (n - 1) ≤ Δ * Fintype.card V := by
  classical
  by_cases hV : Nonempty V
  · have : Nonempty V := hV
    let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    have hS_choose : S.card = n.choose 2 := by
      have hbij : S.card = (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
        refine Finset.card_bij
          (fun p (_ : p ∈ S) ↦ ({p.1, p.2} : Finset (Fin n)))
          (fun p hp ↦ ?_)
          (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
          (fun t ht ↦ ?_)
        · rw [Finset.mem_filter] at hp
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hp.2)⟩
        · rw [Finset.mem_filter] at hp₁ hp₂
          have hmem₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have hmem₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
          have h1 : p₁.1.val < p₁.2.val := hp₁.2
          have h2 : p₂.1.val < p₂.2.val := hp₂.2
          rcases hmem₁ with ha | ha <;> rcases hmem₂ with hb | hb
          · exfalso; rw [ha, hb] at h1; omega
          · exact Prod.ext ha hb
          · exfalso; rw [ha, hb] at h1; omega
          · exfalso; rw [ha, hb] at h1; omega
        · rw [Finset.mem_powersetCard] at ht
          rcases Finset.card_eq_two.mp ht.2 with ⟨a, b, hab, rfl⟩
          rcases lt_or_gt_of_ne hab with hlt | hgt
          · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
      rw [hbij, Finset.card_powersetCard, Finset.card_fin]
    have hchoose_two : n * (n - 1) = 2 * S.card := by
      rw [hS_choose, Nat.choose_two_right]
      exact (Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd).symm
    have hex : ∀ p : Fin n × Fin n,
        ∃ e : Sym2 V, p ∈ S → e ∈ G.edgeFinset ∧ ∃ u ∈ C p.1, ∃ v ∈ C p.2, e = s(u, v) := by
      intro p
      by_cases hp : p ∈ S
      · have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        rcases hadj p.1 p.2 (ne_of_lt hp') with ⟨u, hu, v, hv, huv⟩
        exact ⟨s(u, v), fun _ ↦ ⟨SimpleGraph.mem_edgeFinset.mpr huv, u, hu, v, hv, rfl⟩⟩
      · exact ⟨s(Classical.arbitrary V, Classical.arbitrary V), fun h ↦ absurd h hp⟩
    choose f hf using hex
    have hinj : Set.InjOn f S := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases hf p₁ hp₁ with ⟨_, u₁, hu₁, v₁, hv₁, hf₁⟩
      rcases hf p₂ hp₂ with ⟨_, u₂, hu₂, v₂, hv₂, hf₂⟩
      rw [hf₁, hf₂, Sym2.eq_iff] at heq
      have hp₁' : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hp₂' : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      rcases heq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
      · have hi : p₁.1 = p₂.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hu₁ (hu_eq ▸ hu₂)
        have hj : p₁.2 = p₂.2 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hv₁ (hv_eq ▸ hv₂)
        exact Prod.ext hi hj
      · have hi : p₁.1 = p₂.2 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hu₁ (hu_eq ▸ hv₂)
        have hj : p₁.2 = p₂.1 := by
          by_contra hne
          exact Finset.disjoint_left.mp (hdisj hne) hv₁ (hv_eq ▸ hu₂)
        exfalso
        exact lt_asymm hp₁' (hi ▸ hj ▸ hp₂')
    have hcard_le : S.card ≤ G.edgeFinset.card :=
      Finset.card_le_card_of_injOn f (fun p hp ↦ (hf p hp).1) hinj
    have hsum_deg : ∑ w : V, G.degree w = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have hsum_le : ∑ w : V, G.degree w ≤ Δ * Fintype.card V := by
      calc
        ∑ w : V, G.degree w ≤ ∑ _w : V, Δ := Finset.sum_le_sum fun w _ ↦ hdeg w
        _ = Δ * Fintype.card V := by simp [Nat.mul_comm]
    linarith
  · have hemp : IsEmpty V := not_nonempty_iff.mp hV
    have hcard0 : Fintype.card V = 0 := Fintype.card_eq_zero
    rw [hcard0, Nat.mul_zero]
    rcases le_or_gt n 1 with hn1 | hn2
    · have : n - 1 = 0 := Nat.sub_eq_zero_of_le hn1
      simp [this]
    · exfalso
      have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rcases hadj ⟨0, by omega⟩ ⟨1, by omega⟩ h01 with ⟨u, _, _, _, _⟩
      exact hemp.false u

end GraphTopology

/-! ### Energy function, QUBO/Ising equivalences, local fields, and gradients -/

section EnergyAndGradient

/-- Hopfield energy function `E(s) = -(1/2) sᵀ W s + θᵀ s` on state vectors `s : ι → ℝ`. -/
@[expose] noncomputable def HopfieldNet.energy {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (s ⬝ᵥ net.weights *ᵥ s) + net.threshold ⬝ᵥ s

/-- Definitional unfolding for `HopfieldNet.energy`. -/
theorem HopfieldNet.energy_def {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.energy s = -(1 / 2 : ℝ) * (s ⬝ᵥ net.weights *ᵥ s) + net.threshold ⬝ᵥ s := rfl

/-- Application lemma for `HopfieldNet.energy`. -/
@[simp, grind =]
theorem HopfieldNet.energy_apply {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.energy s = -(1 / 2 : ℝ) * (s ⬝ᵥ net.weights *ᵥ s) + net.threshold ⬝ᵥ s := rfl

/-- Explicit double-sum expansion of `HopfieldNet.energy`. -/
theorem HopfieldNet.energy_eq_sum {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.energy s =
      -(1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, net.weights i j * s i * s j) +
        ∑ i : ι, net.threshold i * s i := by
  simp only [energy_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Identification of `HopfieldNet.energy` with `Optimization.Qubo.quboObj` at quadratic matrix
`-(1/2) • net.weights`, linear vector `net.threshold`, and zero constant offset. -/
theorem HopfieldNet.energy_eq_quboObj {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.energy s = Optimization.Qubo.quboObj ((-(1 / 2 : ℝ)) • net.weights) net.threshold 0 s := by
  simp only [energy_apply, Optimization.Qubo.quboObj_apply, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, add_zero]

/-- Identification of the Ising spin Hamiltonian `isingHamiltonian net.weights (-net.threshold) ω`
with `net.energy` evaluated on `fun i ↦ isingSpin (ω i)`. -/
theorem HopfieldNet.energy_eq_isingHamiltonian {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (ω : ι → Bool) :
    ProbabilityTheory.isingHamiltonian net.weights (-net.threshold) ω =
      net.energy (fun i ↦ ProbabilityTheory.isingSpin (ω i)) := by
  rw [ProbabilityTheory.isingHamiltonian_def, net.energy_eq_sum]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]

/-- Euclidean coordinate gradient of `HopfieldNet.energy` for an arbitrary weight matrix:
`(∇E(s))_i = -(1/2) ((W s)_i + (Wᵀ s)_i) + θ_i`. -/
@[expose] noncomputable def HopfieldNet.energyGrad {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ -(1 / 2 : ℝ) * ((net.weights *ᵥ s) i + (net.weightsᵀ *ᵥ s) i) + net.threshold i

/-- Definitional unfolding for `HopfieldNet.energyGrad`. -/
theorem HopfieldNet.energyGrad_def {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.energyGrad s =
      fun i ↦ -(1 / 2 : ℝ) * ((net.weights *ᵥ s) i + (net.weightsᵀ *ᵥ s) i) + net.threshold i :=
  rfl

/-- Coordinatewise application lemma for `HopfieldNet.energyGrad`. -/
@[simp, grind =]
theorem HopfieldNet.energyGrad_apply {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.energyGrad s i =
      -(1 / 2 : ℝ) * ((net.weights *ᵥ s) i + (net.weightsᵀ *ᵥ s) i) + net.threshold i :=
  rfl

/-- Local post-synaptic field `h_i(s) = (W s)_i - θ_i` at neuron `i`. -/
@[expose] noncomputable def HopfieldNet.localField {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ (net.weights *ᵥ s) i - net.threshold i

/-- Definitional unfolding for `HopfieldNet.localField`. -/
theorem HopfieldNet.localField_def {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.localField s = fun i ↦ (net.weights *ᵥ s) i - net.threshold i := rfl

/-- Coordinatewise application lemma for `HopfieldNet.localField`. -/
@[simp, grind =]
theorem HopfieldNet.localField_apply {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.localField s i = (net.weights *ᵥ s) i - net.threshold i := rfl

/-- Explicit sum expansion of the local field `net.localField s i`. -/
theorem HopfieldNet.localField_eq_sum {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.localField s i = (∑ j : ι, net.weights i j * s j) - net.threshold i := rfl

/-- For a symmetric Hopfield network, the local field equals the negative energy gradient. -/
theorem HopfieldNet.localField_eq_neg_energyGrad {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (s : ι → ℝ) :
    net.localField s = -net.energyGrad s := by
  ext i
  have hT : net.weightsᵀ = net.weights := h
  simp only [localField_apply, Pi.neg_apply, energyGrad_apply, hT]
  ring

/-- For a symmetric Hopfield network, the energy gradient equals the negative local field. -/
theorem HopfieldNet.energyGrad_eq_neg_localField {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (s : ι → ℝ) :
    net.energyGrad s = -net.localField s := by
  rw [net.localField_eq_neg_energyGrad h, neg_neg]

/-- Continuous Hopfield energy functional on `EuclideanSpace ℝ ι`. -/
@[expose] noncomputable def HopfieldNet.euclideanEnergy {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  net.energy x.ofLp

/-- Definitional unfolding for `HopfieldNet.euclideanEnergy`. -/
theorem HopfieldNet.euclideanEnergy_def {ι : Type*} [Fintype ι] (net : HopfieldNet ι) :
    net.euclideanEnergy = fun x ↦ net.energy x.ofLp := rfl

/-- Application lemma for `HopfieldNet.euclideanEnergy`. -/
@[simp, grind =]
theorem HopfieldNet.euclideanEnergy_apply {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (x : EuclideanSpace ℝ ι) :
    net.euclideanEnergy x = net.energy x.ofLp := rfl

/-- General Fréchet derivative of `HopfieldNet.euclideanEnergy` at `x : EuclideanSpace ℝ ι`. -/
theorem HopfieldNet.hasFDerivAt_euclideanEnergy_general {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt net.euclideanEnergy
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (net.energyGrad x.ofLp))) x := by
  let projCLM (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toContinuousLinearMap
  have hcoord (i : ι) : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i) (projCLM i) x :=
    (projCLM i).hasFDerivAt
  let L : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
    -(1 / 2 : ℝ) • ∑ i : ι, ∑ j : ι,
      net.weights i j • (x.ofLp i • projCLM j + x.ofLp j • projCLM i) +
      ∑ i : ι, net.threshold i • projCLM i
  have hL : HasFDerivAt net.euclideanEnergy L x := by
    have hfun : net.euclideanEnergy = fun y : EuclideanSpace ℝ ι ↦
        -(1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, net.weights i j * y.ofLp i * y.ofLp j) +
          ∑ i : ι, net.threshold i * y.ofLp i := by
      ext y
      exact net.energy_eq_sum y.ofLp
    rw [hfun]
    have hquad : HasFDerivAt
        (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, ∑ j : ι, net.weights i j * y.ofLp i * y.ofLp j)
        (∑ i : ι, ∑ j : ι,
          net.weights i j • (x.ofLp i • projCLM j + x.ofLp j • projCLM i)) x := by
      refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
      have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y.ofLp i * y.ofLp j)
          (x.ofLp i • projCLM j + x.ofLp j • projCLM i) x :=
        (hcoord i).mul (hcoord j)
      simpa only [mul_assoc] using hmul.const_mul (net.weights i j)
    have hlin : HasFDerivAt
        (fun y : EuclideanSpace ℝ ι ↦ ∑ i : ι, net.threshold i * y.ofLp i)
        (∑ i : ι, net.threshold i • projCLM i) x :=
      HasFDerivAt.fun_sum fun i _ ↦ (hcoord i).const_mul (net.threshold i)
    exact (hquad.const_mul (-(1 / 2 : ℝ))).add hlin
  have hL_eq : L =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (WithLp.toLp 2 (net.energyGrad x.ofLp)) := by
    ext v
    have hL_v : L v =
        -(1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι,
          net.weights i j * (x.ofLp i * v.ofLp j + x.ofLp j * v.ofLp i) +
        ∑ i : ι, net.threshold i * v.ofLp i := by
      have hproj : ∀ i : ι, projCLM i v = v.ofLp i := fun _ ↦ rfl
      simp only [L, add_apply, smul_apply, sum_apply, smul_eq_mul, hproj, Finset.mul_sum]
    have hR_v :
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
          (WithLp.toLp 2 (net.energyGrad x.ofLp))) v =
          ∑ i : ι, v.ofLp i *
            (-(1 / 2 : ℝ) * ((∑ j : ι, net.weights i j * x.ofLp j) +
              ∑ j : ι, net.weights j i * x.ofLp j) + net.threshold i) := by
      rw [InnerProductSpace.toDual_apply_apply]
      simp [PiLp.inner_apply, energyGrad_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    rw [hL_v, hR_v]
    have hswap :
        ∑ i : ι, ∑ j : ι, net.weights i j * (x.ofLp i * v.ofLp j + x.ofLp j * v.ofLp i) =
          ∑ i : ι, ((∑ j : ι, net.weights i j * x.ofLp j) +
            ∑ j : ι, net.weights j i * x.ofLp j) * v.ofLp i := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i j ↦ net.weights i j * (x.ofLp i * v.ofLp j))]
      simp_rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hswap, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rwa [hL_eq] at hL

/-- General Euclidean gradient `WithLp.toLp 2 (net.energyGrad x.ofLp)` of
`HopfieldNet.euclideanEnergy` at `x : EuclideanSpace ℝ ι`. -/
theorem HopfieldNet.hasGradientAt_euclideanEnergy_general {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (x : EuclideanSpace ℝ ι) :
    HasGradientAt net.euclideanEnergy (WithLp.toLp 2 (net.energyGrad x.ofLp)) x :=
  net.hasFDerivAt_euclideanEnergy_general x

/-- `HopfieldNet.euclideanEnergy` is everywhere Fréchet differentiable on `EuclideanSpace ℝ ι`. -/
theorem HopfieldNet.differentiable_euclideanEnergy {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) : Differentiable ℝ net.euclideanEnergy :=
  fun x ↦ (net.hasFDerivAt_euclideanEnergy_general x).differentiableAt

/-- For a symmetric Hopfield network, the Euclidean gradient of `euclideanEnergy` at `x` is
`WithLp.toLp 2 (-net.localField x.ofLp)`. -/
theorem HopfieldNet.hasGradientAt_euclideanEnergy {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (x : EuclideanSpace ℝ ι) :
    HasGradientAt net.euclideanEnergy (WithLp.toLp 2 (-net.localField x.ofLp)) x := by
  rw [← net.energyGrad_eq_neg_localField h]
  exact net.hasGradientAt_euclideanEnergy_general x

/-- For a symmetric Hopfield network, the Fréchet derivative of `euclideanEnergy` at `x` is dual
to `WithLp.toLp 2 (-net.localField x.ofLp)`. -/
theorem HopfieldNet.hasFDerivAt_euclideanEnergy {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (x : EuclideanSpace ℝ ι) :
    HasFDerivAt net.euclideanEnergy
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (-net.localField x.ofLp))) x :=
  net.hasGradientAt_euclideanEnergy h x

/-- Formula for `gradient net.euclideanEnergy x` on a symmetric Hopfield network. -/
theorem HopfieldNet.gradient_euclideanEnergy {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (x : EuclideanSpace ℝ ι) :
    gradient net.euclideanEnergy x = WithLp.toLp 2 (-net.localField x.ofLp) :=
  (net.hasGradientAt_euclideanEnergy h x).gradient

/-- Underlying coordinate formula `(gradient net.euclideanEnergy x).ofLp = -net.localField x.ofLp`
for a symmetric Hopfield network. -/
@[simp]
theorem HopfieldNet.gradient_euclideanEnergy_ofLp {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (x : EuclideanSpace ℝ ι) :
    (gradient net.euclideanEnergy x).ofLp = -net.localField x.ofLp := by
  rw [net.gradient_euclideanEnergy h]

end EnergyAndGradient

/-! ### Bipolar threshold activation and state update operators -/

section Dynamics

/-- Deterministic bipolar threshold activation returning `1` when `0 ≤ x` and `-1` when `x < 0`. -/
@[expose] noncomputable def bipolarSign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Definitional unfolding for `bipolarSign`. -/
theorem bipolarSign_def (x : ℝ) : bipolarSign x = if 0 ≤ x then 1 else -1 := rfl

/-- Application lemma for `bipolarSign`. -/
@[simp, grind =]
theorem bipolarSign_apply (x : ℝ) : bipolarSign x = if 0 ≤ x then 1 else -1 := rfl

/-- `bipolarSign x = 1` whenever `0 ≤ x`. -/
theorem bipolarSign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : bipolarSign x = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- `bipolarSign x = 1` whenever `0 < x`. -/
theorem bipolarSign_of_pos {x : ℝ} (hx : 0 < x) : bipolarSign x = 1 :=
  bipolarSign_of_nonneg (le_of_lt hx)

/-- `bipolarSign x = -1` whenever `x < 0`. -/
theorem bipolarSign_of_neg {x : ℝ} (hx : x < 0) : bipolarSign x = -1 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

/-- Every value of `bipolarSign` lies in `{1, -1}`. -/
theorem bipolarSign_mem (x : ℝ) : bipolarSign x ∈ ({1, -1} : Set ℝ) := by
  simp only [bipolarSign_apply, Set.mem_insert_iff, Set.mem_singleton_iff]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Every value of `bipolarSign` squares to `1`. -/
theorem bipolarSign_sq (x : ℝ) : bipolarSign x ^ 2 = 1 := by
  rcases bipolarSign_mem x with h1 | hm1
  · rw [h1, one_pow]
  · rw [Set.mem_singleton_iff.mp hm1]
    norm_num

/-- Multiplying `x` by `bipolarSign x` yields `|x|`. -/
theorem mul_bipolarSign_eq_abs (x : ℝ) : x * bipolarSign x = |x| := by
  by_cases hx : 0 ≤ x
  · rw [bipolarSign_of_nonneg hx, mul_one, abs_of_nonneg hx]
  · have hlt : x < 0 := not_le.mp hx
    rw [bipolarSign_of_neg hlt, mul_neg_one, abs_of_neg hlt]

/-- The product `x * bipolarSign x` is always nonnegative. -/
theorem mul_bipolarSign_nonneg (x : ℝ) : 0 ≤ x * bipolarSign x := by
  rw [mul_bipolarSign_eq_abs]
  exact abs_nonneg x

/-- Single-coordinate override `s[i ↦ v]` replacing coordinate `i` of `s` with `v`. -/
@[expose] def HopfieldNet.setCoord {ι : Type*} [DecidableEq ι]
    (_net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) : ι → ℝ :=
  Function.update s i v

/-- Definitional unfolding for `HopfieldNet.setCoord`. -/
theorem HopfieldNet.setCoord_def {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.setCoord s i v = Function.update s i v := rfl

/-- Application lemma for `HopfieldNet.setCoord`. -/
@[simp, grind =]
theorem HopfieldNet.setCoord_apply {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) (j : ι) :
    net.setCoord s i v j = Function.update s i v j := rfl

/-- Reading coordinate `i` after `net.setCoord s i v` returns `v`. -/
theorem HopfieldNet.setCoord_same {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.setCoord s i v i = v := by
  simp [setCoord_apply]

/-- Reading a coordinate `j ≠ i` after `net.setCoord s i v` returns `s j`. -/
theorem HopfieldNet.setCoord_ne {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) {i j : ι} (h : j ≠ i) (v : ℝ) :
    net.setCoord s i v j = s j := by
  simp [setCoord_apply, h]

/-- Conditional expression for `net.setCoord s i v j`. -/
theorem HopfieldNet.setCoord_apply_eq_ite {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) (j : ι) :
    net.setCoord s i v j = if j = i then v else s j := by
  simp [setCoord_apply, Function.update_apply]

/-- Identification of `net.setCoord s i v` with `Function.update s i v`. -/
theorem HopfieldNet.setCoord_eq_update {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.setCoord s i v = Function.update s i v := rfl

/-- Setting coordinate `i` to its existing value `s i` leaves `s` unchanged. -/
@[simp]
theorem HopfieldNet.setCoord_self {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.setCoord s i (s i) = s :=
  Function.update_eq_self i s

/-- `net.setCoord s i v = s` if and only if `v = s i`. -/
theorem HopfieldNet.setCoord_eq_self_iff {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.setCoord s i v = s ↔ v = s i :=
  Function.update_eq_self_iff

/-- Overriding a coordinate of an Ising spin vector with `1` or `-1` preserves `IsIsingSpinVec`. -/
theorem HopfieldNet.isIsingSpinVec_setCoord {ι : Type*} [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s)
    (i : ι) {v : ℝ} (hv : v = 1 ∨ v = -1) :
    Optimization.Qubo.IsIsingSpinVec (net.setCoord s i v) := by
  intro j
  by_cases hji : j = i
  · subst hji
    simpa using hv
  · rw [net.setCoord_ne s hji v]
    exact hs j

/-- Asynchronous single-neuron Hopfield update setting coordinate `i` to
`bipolarSign (net.localField s i)`. -/
@[expose] noncomputable def HopfieldNet.updateNeuron {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) : ι → ℝ :=
  net.setCoord s i (bipolarSign (net.localField s i))

/-- Definitional unfolding for `HopfieldNet.updateNeuron`. -/
theorem HopfieldNet.updateNeuron_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.updateNeuron s i = net.setCoord s i (bipolarSign (net.localField s i)) := rfl

/-- Application lemma for `HopfieldNet.updateNeuron`. -/
@[simp, grind =]
theorem HopfieldNet.updateNeuron_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i j : ι) :
    net.updateNeuron s i j = if j = i then bipolarSign (net.localField s i) else s j := by
  simp [updateNeuron_def, setCoord_apply, Function.update_apply]

/-- Updated coordinate value at neuron `i` under `net.updateNeuron s i`. -/
theorem HopfieldNet.updateNeuron_same {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.updateNeuron s i i = bipolarSign (net.localField s i) :=
  net.setCoord_same s i _

/-- Unchanged coordinate value at neuron `j ≠ i` under `net.updateNeuron s i`. -/
theorem HopfieldNet.updateNeuron_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) {i j : ι} (h : j ≠ i) :
    net.updateNeuron s i j = s j :=
  net.setCoord_ne s h _

/-- Conditional expression for `net.updateNeuron s i j`. -/
theorem HopfieldNet.updateNeuron_apply_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i j : ι) :
    net.updateNeuron s i j = if j = i then bipolarSign (net.localField s i) else s j :=
  net.updateNeuron_apply s i j

/-- On a symmetric Hopfield network, `updateNeuron` sets coordinate `i` to
`bipolarSign (-net.energyGrad s i)`. -/
theorem HopfieldNet.updateNeuron_eq_bipolarSign_neg_energyGrad {ι : Type*} [Fintype ι]
    [DecidableEq ι] {net : HopfieldNet ι} (h : net.IsSymmetric) (s : ι → ℝ) (i : ι) :
    net.updateNeuron s i = net.setCoord s i (bipolarSign (-net.energyGrad s i)) := by
  rw [updateNeuron_def, net.localField_eq_neg_energyGrad h]
  rfl

/-- Neuron `i` is fixed by `net.updateNeuron s i` iff `bipolarSign (net.localField s i) = s i`. -/
theorem HopfieldNet.updateNeuron_eq_self_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.updateNeuron s i = s ↔ bipolarSign (net.localField s i) = s i :=
  net.setCoord_eq_self_iff s i _

/-- `HopfieldNet.updateNeuron` preserves `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.isIsingSpinVec_updateNeuron {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) (i : ι) :
    Optimization.Qubo.IsIsingSpinVec (net.updateNeuron s i) := by
  refine net.isIsingSpinVec_setCoord hs i ?_
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using bipolarSign_mem (net.localField s i)

/-- Synchronous parallel Hopfield update updating every neuron simultaneously via `bipolarSign`. -/
@[expose] noncomputable def HopfieldNet.updateAll {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ bipolarSign (net.localField s i)

/-- Definitional unfolding for `HopfieldNet.updateAll`. -/
theorem HopfieldNet.updateAll_def {ι : Type*} [Fintype ι] (net : HopfieldNet ι) (s : ι → ℝ) :
    net.updateAll s = fun i ↦ bipolarSign (net.localField s i) := rfl

/-- Coordinatewise application lemma for `HopfieldNet.updateAll`. -/
@[simp, grind =]
theorem HopfieldNet.updateAll_apply {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) :
    net.updateAll s i = bipolarSign (net.localField s i) := rfl

/-- On a symmetric Hopfield network, `updateAll` acts coordinatewise via
`bipolarSign (-net.energyGrad s i)`. -/
theorem HopfieldNet.updateAll_eq_bipolarSign_neg_energyGrad {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric) (s : ι → ℝ) :
    net.updateAll s = fun i ↦ bipolarSign (-net.energyGrad s i) := by
  ext i
  rw [updateAll_apply, net.localField_eq_neg_energyGrad h]
  rfl

/-- The output of `HopfieldNet.updateAll` is always an Ising spin vector. -/
theorem HopfieldNet.isIsingSpinVec_updateAll {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    Optimization.Qubo.IsIsingSpinVec (net.updateAll s) := by
  intro i
  simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using bipolarSign_mem (net.localField s i)

/-- Block-asynchronous Hopfield update simultaneously updating coordinates in `U : Set ι` while
leaving coordinates outside `U` unchanged. -/
@[expose] noncomputable def HopfieldNet.updateSubset {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (U : Set ι) (s : ι → ℝ) : ι → ℝ :=
  fun i ↦ @ite ℝ (i ∈ U) (Classical.propDecidable (i ∈ U)) (bipolarSign (net.localField s i)) (s i)

/-- Definitional unfolding for `HopfieldNet.updateSubset`. -/
theorem HopfieldNet.updateSubset_def {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (U : Set ι) (s : ι → ℝ) :
    net.updateSubset U s =
      fun i ↦ @ite ℝ (i ∈ U) (Classical.propDecidable (i ∈ U))
        (bipolarSign (net.localField s i)) (s i) :=
  rfl

/-- Coordinatewise application lemma for `HopfieldNet.updateSubset`. -/
@[simp, grind =]
theorem HopfieldNet.updateSubset_apply {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (U : Set ι) (s : ι → ℝ) (i : ι) :
    net.updateSubset U s i =
      @ite ℝ (i ∈ U) (Classical.propDecidable (i ∈ U))
        (bipolarSign (net.localField s i)) (s i) :=
  rfl

/-- Evaluation of `net.updateSubset U s` at a coordinate `i ∈ U`. -/
theorem HopfieldNet.updateSubset_apply_of_mem {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) {U : Set ι} {i : ι} (hi : i ∈ U) (s : ι → ℝ) :
    net.updateSubset U s i = bipolarSign (net.localField s i) := by
  classical
  simp [updateSubset_apply, hi]

/-- Evaluation of `net.updateSubset U s` at a coordinate `i ∉ U`. -/
theorem HopfieldNet.updateSubset_apply_of_notMem {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) {U : Set ι} {i : ι} (hi : i ∉ U) (s : ι → ℝ) :
    net.updateSubset U s i = s i := by
  classical
  simp [updateSubset_apply, hi]

/-- Updating the empty subset leaves `s` unchanged. -/
@[simp]
theorem HopfieldNet.updateSubset_empty {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.updateSubset ∅ s = s := by
  ext i
  exact net.updateSubset_apply_of_notMem (Set.notMem_empty i) s

/-- Updating `Set.univ` coincides with synchronous `updateAll`. -/
@[simp]
theorem HopfieldNet.updateSubset_univ {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) (s : ι → ℝ) :
    net.updateSubset Set.univ s = net.updateAll s := by
  ext i
  exact net.updateSubset_apply_of_mem (Set.mem_univ i) s

/-- Updating a singleton `{i}` coincides with asynchronous `updateNeuron s i`. -/
@[simp]
theorem HopfieldNet.updateSubset_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (i : ι) (s : ι → ℝ) :
    net.updateSubset {i} s = net.updateNeuron s i := by
  ext j
  by_cases hji : j = i
  · subst hji
    rw [net.updateSubset_apply_of_mem (Set.mem_singleton j) s, net.updateNeuron_same]
  · rw [net.updateSubset_apply_of_notMem (Set.mem_singleton_iff.not.mpr hji) s,
      net.updateNeuron_ne s hji]

/-- `HopfieldNet.updateSubset` preserves `Optimization.Qubo.IsIsingSpinVec`. -/
theorem HopfieldNet.isIsingSpinVec_updateSubset {ι : Type*} [Fintype ι]
    (net : HopfieldNet ι) {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) (U : Set ι) :
    Optimization.Qubo.IsIsingSpinVec (net.updateSubset U s) := by
  intro i
  by_cases hi : i ∈ U
  · rw [net.updateSubset_apply_of_mem hi s]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using bipolarSign_mem (net.localField s i)
  · rw [net.updateSubset_apply_of_notMem hi s]
    exact hs i

end Dynamics

/-! ### Lyapunov energy identities and monotonicity -/

section Lyapunov

/-- General single-coordinate energy difference identity for an arbitrary Hopfield network. -/
theorem HopfieldNet.energy_setCoord_sub_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (net : HopfieldNet ι) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.energy (net.setCoord s i v) - net.energy s =
      -(v - s i) * ((1 / 2 : ℝ) *
        (∑ j ∈ Finset.univ.erase i, (net.weights i j + net.weights j i) * s j) -
        net.threshold i) - (1 / 2 : ℝ) * net.weights i i * (v ^ 2 - s i ^ 2) := by
  let s' : ι → ℝ := net.setCoord s i v
  have hs'_self : s' i = v := net.setCoord_same s i v
  have hs'_ne : ∀ j ∈ Finset.univ.erase i, s' j = s j := fun j hj ↦
    net.setCoord_ne s (Finset.ne_of_mem_erase hj) v
  have hquad_split (x : ι → ℝ) :
      (∑ a : ι, ∑ b : ι, net.weights a b * x a * x b) =
        net.weights i i * x i ^ 2 +
          (∑ j ∈ Finset.univ.erase i, (net.weights i j + net.weights j i) * x j) * x i +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, net.weights a b * x a * x b := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    have hrow : ∑ b ∈ Finset.univ.erase i, net.weights i b * x i * x b =
        (∑ j ∈ Finset.univ.erase i, net.weights i j * x j) * x i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hcol : ∑ a ∈ Finset.univ.erase i, ∑ b : ι, net.weights a b * x a * x b =
        (∑ j ∈ Finset.univ.erase i, net.weights j i * x j) * x i +
          ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, net.weights a b * x a * x b := by
      have hinner : ∀ a ∈ Finset.univ.erase i,
          ∑ b : ι, net.weights a b * x a * x b =
            net.weights a i * x a * x i +
              ∑ b ∈ Finset.univ.erase i, net.weights a b * x a * x b := fun a _ ↦ by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, Finset.sum_mul]
    rw [hrow, hcol]
    simp_rw [add_mul, Finset.sum_add_distrib]
    ring
  have hlin_split (x : ι → ℝ) :
      (∑ a : ι, net.threshold a * x a) =
        net.threshold i * x i + ∑ a ∈ Finset.univ.erase i, net.threshold a * x a := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsum_erase_eq :
      ∑ j ∈ Finset.univ.erase i, (net.weights i j + net.weights j i) * s' j =
        ∑ j ∈ Finset.univ.erase i, (net.weights i j + net.weights j i) * s j :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hs'_ne j hj]
  have hdouble_erase_eq :
      ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, net.weights a b * s' a * s' b =
        ∑ a ∈ Finset.univ.erase i, ∑ b ∈ Finset.univ.erase i, net.weights a b * s a * s b :=
    Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ by
      rw [hs'_ne a ha, hs'_ne b hb]
  have hlin_erase_eq :
      ∑ a ∈ Finset.univ.erase i, net.threshold a * s' a =
        ∑ a ∈ Finset.univ.erase i, net.threshold a * s a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [hs'_ne a ha]
  change net.energy s' - net.energy s = _
  rw [net.energy_eq_sum s', net.energy_eq_sum s, hquad_split s', hquad_split s,
    hlin_split s', hlin_split s, hs'_self, hsum_erase_eq, hdouble_erase_eq, hlin_erase_eq]
  ring

/-- On a well-formed Hopfield network, changing coordinate `i` from `s i` to `v` changes the energy
by `-(v - s i) * net.localField s i`. -/
theorem HopfieldNet.energy_setCoord_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.energy (net.setCoord s i v) - net.energy s = -(v - s i) * net.localField s i := by
  rw [net.energy_setCoord_sub_general s i v, h.isHollow.diag_zero i]
  have hsym : ∑ j ∈ Finset.univ.erase i, (net.weights i j + net.weights j i) * s j =
      2 * ∑ j : ι, net.weights i j * s j := by
    have h1 : ∑ j ∈ Finset.univ.erase i, (net.weights i j + net.weights j i) * s j =
        2 * ∑ j ∈ Finset.univ.erase i, net.weights i j * s j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [h.isSymmetric.weights_apply i j]
      ring
    rw [h1]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), h.isHollow.diag_zero i]
    ring
  rw [hsym, net.localField_eq_sum s i]
  ring

/-- Equivalent energy difference identity formulated directly with `Function.update`. -/
theorem HopfieldNet.energy_update_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed) (s : ι → ℝ) (i : ι) (v : ℝ) :
    net.energy (Function.update s i v) - net.energy s = -(v - s i) * net.localField s i :=
  net.energy_setCoord_sub h s i v

/-- Energy change under an asynchronous single-neuron Hopfield update `net.updateNeuron s i`. -/
theorem HopfieldNet.energy_updateNeuron_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed) (s : ι → ℝ) (i : ι) :
    net.energy (net.updateNeuron s i) - net.energy s =
      -(bipolarSign (net.localField s i) - s i) * net.localField s i :=
  net.energy_setCoord_sub h s i (bipolarSign (net.localField s i))

/-- Whenever an asynchronous update at neuron `i` strictly changes a bipolar state `s`, the energy
drops by `2 * |net.localField s i|`. -/
theorem HopfieldNet.energy_updateNeuron_sub_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s)
    {i : ι} (hne : net.updateNeuron s i ≠ s) :
    net.energy (net.updateNeuron s i) - net.energy s = -2 * |net.localField s i| := by
  have hdiff : bipolarSign (net.localField s i) ≠ s i := fun heq ↦
    hne ((net.updateNeuron_eq_self_iff s i).mpr heq)
  have hsub : bipolarSign (net.localField s i) - s i = 2 * bipolarSign (net.localField s i) := by
    have hb := bipolarSign_mem (net.localField s i)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with hb1 | hbm1 <;> rcases hs i with hs1 | hsm1
    · exfalso; exact hdiff (hb1.trans hs1.symm)
    · rw [hb1, hsm1]; norm_num
    · rw [hbm1, hs1]; norm_num
    · exfalso; exact hdiff (hbm1.trans hsm1.symm)
  rw [net.energy_updateNeuron_sub h s i, hsub]
  calc
    -(2 * bipolarSign (net.localField s i)) * net.localField s i =
        -2 * (net.localField s i * bipolarSign (net.localField s i)) := by ring
    _ = -2 * |net.localField s i| := by rw [mul_bipolarSign_eq_abs]

/-- Lyapunov energy monotonicity: asynchronous single-neuron updates never increase energy on
bipolar states of a well-formed Hopfield network. -/
theorem HopfieldNet.energy_updateNeuron_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) (i : ι) :
    net.energy (net.updateNeuron s i) ≤ net.energy s := by
  by_cases hne : net.updateNeuron s i = s
  · rw [hne]
  · have hsub := net.energy_updateNeuron_sub_of_ne h hs hne
    have habs : 0 ≤ |net.localField s i| := abs_nonneg _
    linarith

/-- Strict Lyapunov energy decrease whenever an asynchronous update flips neuron `i` under a
nonzero local field. -/
theorem HopfieldNet.energy_updateNeuron_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {net : HopfieldNet ι} (h : net.IsWellFormed)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s)
    {i : ι} (hne : net.updateNeuron s i ≠ s) (hfield : net.localField s i ≠ 0) :
    net.energy (net.updateNeuron s i) < net.energy s := by
  have hsub := net.energy_updateNeuron_sub_of_ne h hs hne
  have habs : 0 < |net.localField s i| := abs_pos.mpr hfield
  linarith

/-- Block-asynchronous Lyapunov monotonicity: updating any subset `U : Set ι` of mutually
non-interacting neurons (`∀ i ∈ U, ∀ j ∈ U, W i j = 0`) never increases the energy of a bipolar
state `s` on a symmetric Hopfield network. -/
theorem HopfieldNet.energy_updateSubset_le_of_pairwise_zero {ι : Type*} [Fintype ι]
    {net : HopfieldNet ι} (h : net.IsSymmetric)
    {U : Set ι} (hU : ∀ i ∈ U, ∀ j ∈ U, net.weights i j = 0)
    {s : ι → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    net.energy (net.updateSubset U s) ≤ net.energy s := by
  let s' : ι → ℝ := net.updateSubset U s
  let d : ι → ℝ := fun i ↦ s' i - s i
  have hd_zero_of_notMem : ∀ i, i ∉ U → d i = 0 := fun i hi ↦ by
    simp only [d, s', net.updateSubset_apply_of_notMem hi s, sub_self]
  have hquad_zero : ∀ i j : ι, net.weights i j * d i * d j = 0 := by
    intro i j
    by_cases hi : i ∈ U
    · by_cases hj : j ∈ U
      · rw [hU i hi j hj, zero_mul, zero_mul]
      · rw [hd_zero_of_notMem j hj, mul_zero]
    · rw [hd_zero_of_notMem i hi, mul_zero, zero_mul]
  have hquad_diff :
      (∑ i : ι, ∑ j : ι, net.weights i j * s' i * s' j) -
        (∑ i : ι, ∑ j : ι, net.weights i j * s i * s j) =
        2 * ∑ i : ι, d i * ∑ j : ι, net.weights i j * s j := by
    have hterm : ∀ i j : ι,
        net.weights i j * s' i * s' j - net.weights i j * s i * s j =
          d i * (net.weights i j * s j) + d j * (net.weights j i * s i) +
            net.weights i j * d i * d j := by
      intro i j
      have hsym : net.weights j i = net.weights i j := h.weights_apply j i
      simp only [d, hsym]
      ring
    calc
      (∑ i : ι, ∑ j : ι, net.weights i j * s' i * s' j) -
          (∑ i : ι, ∑ j : ι, net.weights i j * s i * s j) =
          ∑ i : ι, ∑ j : ι, (net.weights i j * s' i * s' j - net.weights i j * s i * s j) := by
        simp_rw [← Finset.sum_sub_distrib]
      _ = ∑ i : ι, ∑ j : ι,
            (d i * (net.weights i j * s j) + d j * (net.weights j i * s i) +
              net.weights i j * d i * d j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm i j
      _ = (∑ i : ι, ∑ j : ι, d i * (net.weights i j * s j)) +
            (∑ i : ι, ∑ j : ι, d j * (net.weights j i * s i)) +
            ∑ i : ι, ∑ j : ι, net.weights i j * d i * d j := by
        simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ i : ι, d i * ∑ j : ι, net.weights i j * s j := by
        have hswap : ∑ i : ι, ∑ j : ι, d j * (net.weights j i * s i) =
            ∑ i : ι, ∑ j : ι, d i * (net.weights i j * s j) :=
          Finset.sum_comm
        have hz : ∑ i : ι, ∑ j : ι, net.weights i j * d i * d j = 0 := by
          simp [hquad_zero]
        rw [hswap, hz, add_zero]
        simp_rw [← Finset.mul_sum]
        ring
  have hlin_diff :
      (∑ i : ι, net.threshold i * s' i) - (∑ i : ι, net.threshold i * s i) =
        ∑ i : ι, d i * net.threshold i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [d]
    ring
  have henergy_diff : net.energy s' - net.energy s = -∑ i : ι, d i * net.localField s i := by
    rw [net.energy_eq_sum s', net.energy_eq_sum s]
    have hrew :
        (-(1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, net.weights i j * s' i * s' j) +
            ∑ i : ι, net.threshold i * s' i) -
          (-(1 / 2 : ℝ) * (∑ i : ι, ∑ j : ι, net.weights i j * s i * s j) +
            ∑ i : ι, net.threshold i * s i) =
          -(1 / 2 : ℝ) * ((∑ i : ι, ∑ j : ι, net.weights i j * s' i * s' j) -
            (∑ i : ι, ∑ j : ι, net.weights i j * s i * s j)) +
            ((∑ i : ι, net.threshold i * s' i) - (∑ i : ι, net.threshold i * s i)) := by
      ring
    rw [hrew, hquad_diff, hlin_diff]
    simp_rw [net.localField_eq_sum s, mul_sub, Finset.sum_sub_distrib]
    ring
  have hterm_nonneg : ∀ i : ι, 0 ≤ d i * net.localField s i := by
    intro i
    by_cases hi : i ∈ U
    · have hsi : s' i = bipolarSign (net.localField s i) := net.updateSubset_apply_of_mem hi s
      simp only [d, hsi]
      rcases hs i with hs1 | hsm1
      · rw [hs1]
        by_cases hf : 0 ≤ net.localField s i
        · rw [bipolarSign_of_nonneg hf]; norm_num
        · have hlt : net.localField s i < 0 := not_le.mp hf
          rw [bipolarSign_of_neg hlt]
          nlinarith
      · rw [hsm1]
        by_cases hf : 0 ≤ net.localField s i
        · rw [bipolarSign_of_nonneg hf]
          nlinarith
        · have hlt : net.localField s i < 0 := not_le.mp hf
          rw [bipolarSign_of_neg hlt]; norm_num
    · rw [hd_zero_of_notMem i hi, zero_mul]
  have hsum_nonneg : 0 ≤ ∑ i : ι, d i * net.localField s i :=
    Finset.sum_nonneg fun i _ ↦ hterm_nonneg i
  change net.energy s' ≤ net.energy s
  linarith

end Lyapunov

end NeuralNetwork

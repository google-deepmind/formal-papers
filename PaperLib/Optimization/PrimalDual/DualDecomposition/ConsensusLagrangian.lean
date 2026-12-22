module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Analysis.Convex.FiniteMean

import Mathlib.Tactic.FinCases

/-!
# Consensus Lagrangian Weak Duality and Balanced Dual Multiplier Invariance

Foundational consensus-constrained dual decomposition theory for multi-block optimization over a
finite index type `Ω` and real inner product space `H`:

1. **Balanced dual multipliers and consensus feasibility**: the zero-sum dual subspace predicate
   `PaperLib.Optimization.IsBalancedDual` (`∑ ω, lam ω = 0`) and consensus-coupled feasible set
   `PaperLib.Optimization.consensusFeasibleSet`.
2. **Consensus Lagrangian and weak duality**: `PaperLib.Optimization.consensusLagrangian`, collapse
   on consensus tuples (`PaperLib.Optimization.consensusLagrangian_eq_sum_of_consensus`), local
   subproblem duals (`PaperLib.Optimization.consensusSubproblemDual`,
   `PaperLib.Optimization.consensusSubproblemDualEReal`), global dual lower bounds
   (`PaperLib.Optimization.consensusDualLB`, `PaperLib.Optimization.consensusDualLBEReal`), and weak
   duality in both real (`PaperLib.Optimization.consensusDualLB_le_sum_of_feasible`,
   `PaperLib.Optimization.consensusDualLB_le_sInf_primal`) and unconditional extended-real form.
3. **Mean-centered dual update invariance**: mean-centered update
   `PaperLib.Optimization.centeredDualStep`, sequence `PaperLib.Optimization.centeredDualSeq`, and
   inductive preservation of dual balance (`PaperLib.Optimization.isBalancedDual_centeredDualStep`,
   `PaperLib.Optimization.isBalancedDual_seq`) via `TauCeti.finiteMean` and
   `TauCeti.sum_sub_finiteMean`.
4. **Sharpness and non-vacuity witnesses**: binary-choice `Fin 2` consensus gap/closure witness
   (`PaperLib.Optimization.exists_consensusDualLB_gap_and_zero_gap_fin_two`) and unbalanced
   counterexample (`PaperLib.Optimization.exists_consensusDualLB_gt_primal_of_not_isBalancedDual`).

All results rely solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.IsBalancedDual`, `PaperLib.Optimization.consensusFeasibleSet`.
- `PaperLib.Optimization.consensusLagrangian`, `PaperLib.Optimization.consensusSubproblemDual`,
  `PaperLib.Optimization.consensusSubproblemDualEReal`, `PaperLib.Optimization.consensusDualLB`,
  `PaperLib.Optimization.consensusDualLBEReal`.
- `PaperLib.Optimization.centeredDualStep`, `PaperLib.Optimization.centeredDualSeq`.

## Main results

- `PaperLib.Optimization.isBalancedDual_zero`, `PaperLib.Optimization.isBalancedDual_neg`,
  `PaperLib.Optimization.isBalancedDual_add`, `PaperLib.Optimization.isBalancedDual_sub`,
  `PaperLib.Optimization.isBalancedDual_smul`.
- `PaperLib.Optimization.consensusLagrangian_zero_lam`,
  `PaperLib.Optimization.consensusLagrangian_eq_sum_of_consensus`,
  `PaperLib.Optimization.consensusDualLB_le_sum_of_feasible`,
  `PaperLib.Optimization.consensusDualLB_le_sInf_primal`,
  `PaperLib.Optimization.consensusDualLBEReal_le_sum_of_feasible`,
  `PaperLib.Optimization.consensusDualLBEReal_le_iInf_primal`.
- `PaperLib.Optimization.isBalancedDual_centeredDualStep`,
  `PaperLib.Optimization.isBalancedDual_seq`,
  `PaperLib.Optimization.isBalancedDual_centeredDualSeq`,
  `PaperLib.Optimization.isBalancedDual_centeredDualSeq_zero`.
- `PaperLib.Optimization.exists_consensusDualLB_gap_and_zero_gap_fin_two`,
  `PaperLib.Optimization.exists_consensusDualLB_gt_primal_of_not_isBalancedDual`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, Princeton, NJ, 1970,
  doi:10.1515/9781400873173.
- C. C. Carøe and R. Schultz, *Dual decomposition in stochastic integer programming*, Operations
  Research Letters **24** (1999), 37–45, doi:10.1016/s0167-6377(98)00050-9.
- P. Giselsson, M. D. Doan, T. Keviczky, B. De Schutter, and A. Rantzer, *Accelerated gradient
  methods and dual decomposition in distributed model predictive control*, Automatica **49** (2013),
  829–833, doi:10.1016/j.automatica.2013.01.009.
- Q. Shi and M. Hong, *Penalty Dual Decomposition Method for Nonsmooth Nonconvex
  Optimization—Part I: Algorithms and Convergence Analysis*, IEEE Transactions on Signal Processing
  **68** (2020), 4108–4122, doi:10.1109/tsp.2020.3001906.
* Luca Santosuosso, Sonja Wogrin, *Distributed Stochastic Model Predictive Control with Temporal
  Aggregation for the Joint Dispatch of Cascaded Hydropower and Renewables*, arXiv:2510.11998
  (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace

namespace PaperLib.Optimization

/-! ### 1. Balanced Dual Multipliers and Consensus Feasibility -/

section BalancedDual

variable {Ω H : Type*} [Fintype Ω]

/-- Dual multiplier tuple `lam : Ω → H` is balanced when its block sum vanishes:
`∑ ω : Ω, lam ω = 0`. -/
def IsBalancedDual [AddCommMonoid H] (lam : Ω → H) : Prop :=
  ∑ ω : Ω, lam ω = 0

lemma isBalancedDual_def [AddCommMonoid H] (lam : Ω → H) :
    IsBalancedDual lam = (∑ ω : Ω, lam ω = 0) := by rfl

@[grind =] lemma isBalancedDual_iff [AddCommMonoid H] {lam : Ω → H} :
    IsBalancedDual lam ↔ ∑ ω : Ω, lam ω = 0 := Iff.rfl

/-- The identically zero dual multiplier tuple is balanced. -/
theorem isBalancedDual_zero [AddCommMonoid H] : IsBalancedDual (0 : Ω → H) := by
  simp [isBalancedDual_iff]

/-- Negation preserves dual balance. -/
theorem isBalancedDual_neg [AddCommGroup H] {lam : Ω → H}
    (h : IsBalancedDual lam) : IsBalancedDual (-lam) := by
  rw [isBalancedDual_iff] at h ⊢; simp [h]

/-- Addition preserves dual balance. -/
theorem isBalancedDual_add [AddCommMonoid H] {lam₁ lam₂ : Ω → H}
    (h₁ : IsBalancedDual lam₁) (h₂ : IsBalancedDual lam₂) : IsBalancedDual (lam₁ + lam₂) := by
  rw [isBalancedDual_iff] at h₁ h₂ ⊢; simp [Finset.sum_add_distrib, h₁, h₂]

/-- Subtraction preserves dual balance. -/
theorem isBalancedDual_sub [AddCommGroup H] {lam₁ lam₂ : Ω → H}
    (h₁ : IsBalancedDual lam₁) (h₂ : IsBalancedDual lam₂) : IsBalancedDual (lam₁ - lam₂) := by
  rw [isBalancedDual_iff] at h₁ h₂ ⊢; simp [Finset.sum_sub_distrib, h₁, h₂]

/-- Real scalar multiplication preserves dual balance. -/
theorem isBalancedDual_smul [AddCommMonoid H] [Module ℝ H] (c : ℝ) {lam : Ω → H}
    (h : IsBalancedDual lam) : IsBalancedDual (c • lam) := by
  rw [isBalancedDual_iff] at h ⊢; simp only [Pi.smul_apply, ← Finset.smul_sum, h, smul_zero]

end BalancedDual

section ConsensusFeasible

variable {Ω H : Type*} {X : Ω → Type*}

/-- Consensus-coupled feasible set: blockwise tuples `x` satisfying `x ω ∈ Γ ω` for every `ω`
and global consensus `∃ u : H, ∀ ω, Φ ω (x ω) = u`. -/
def consensusFeasibleSet (Γ : ∀ ω, Set (X ω)) (Φ : ∀ ω, X ω → H) : Set (∀ ω, X ω) :=
  {x | (∀ ω, x ω ∈ Γ ω) ∧ ∃ u : H, ∀ ω, Φ ω (x ω) = u}

lemma consensusFeasibleSet_def (Γ : ∀ ω, Set (X ω)) (Φ : ∀ ω, X ω → H) :
    consensusFeasibleSet Γ Φ = {x | (∀ ω, x ω ∈ Γ ω) ∧ ∃ u : H, ∀ ω, Φ ω (x ω) = u} := by rfl

@[grind =] lemma mem_consensusFeasibleSet_iff
    {Γ : ∀ ω, Set (X ω)} {Φ : ∀ ω, X ω → H} {x : ∀ ω, X ω} :
    x ∈ consensusFeasibleSet Γ Φ ↔ (∀ ω, x ω ∈ Γ ω) ∧ ∃ u : H, ∀ ω, Φ ω (x ω) = u := Iff.rfl

end ConsensusFeasible

/-! ### 2. Consensus Lagrangian, Subproblem Duals, and Weak Duality -/

section ConsensusLagrangian

variable {Ω H : Type*} [Fintype Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X : Ω → Type*}

/-- Consensus Lagrangian `∑ ω, (f ω (x ω) + ⟪lam ω, Φ ω (x ω)⟫_ℝ)` pairing block objectives and
consensus features with dual multipliers `lam : Ω → H`. -/
def consensusLagrangian (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (x : ∀ ω, X ω) (lam : Ω → H) : ℝ :=
  ∑ ω : Ω, (f ω (x ω) + ⟪lam ω, Φ ω (x ω)⟫_ℝ)

lemma consensusLagrangian_def (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (x : ∀ ω, X ω) (lam : Ω → H) :
    consensusLagrangian f Φ x lam = ∑ ω : Ω, (f ω (x ω) + ⟪lam ω, Φ ω (x ω)⟫_ℝ) := by rfl

@[grind =] lemma consensusLagrangian_apply (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (x : ∀ ω, X ω) (lam : Ω → H) :
    consensusLagrangian f Φ x lam = ∑ ω : Ω, (f ω (x ω) + ⟪lam ω, Φ ω (x ω)⟫_ℝ) := by rfl

/-- At `lam = 0`, the consensus Lagrangian reduces to the objective sum `∑ ω, f ω (x ω)`. -/
theorem consensusLagrangian_zero_lam (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H) (x : ∀ ω, X ω) :
    consensusLagrangian f Φ x 0 = ∑ ω : Ω, f ω (x ω) := by
  simp [consensusLagrangian_apply]

/-- For a balanced dual multiplier tuple `lam` and any consensus-satisfying `x`, the consensus
Lagrangian collapses to the primal objective sum `∑ ω, f ω (x ω)`. -/
theorem consensusLagrangian_eq_sum_of_consensus
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {x : ∀ ω, X ω} {lam : Ω → H}
    (hBal : IsBalancedDual lam) (hCons : ∃ u : H, ∀ ω, Φ ω (x ω) = u) :
    consensusLagrangian f Φ x lam = ∑ ω : Ω, f ω (x ω) := by
  obtain ⟨u, hu⟩ := hCons
  rw [consensusLagrangian_apply, Finset.sum_add_distrib]
  have hInner : ∑ ω : Ω, ⟪lam ω, Φ ω (x ω)⟫_ℝ = 0 := by
    calc
      ∑ ω : Ω, ⟪lam ω, Φ ω (x ω)⟫_ℝ = ∑ ω : Ω, ⟪lam ω, u⟫_ℝ :=
        Finset.sum_congr rfl fun ω _ ↦ by rw [hu ω]
      _ = ⟪∑ ω : Ω, lam ω, u⟫_ℝ := (sum_inner Finset.univ lam u).symm
      _ = ⟪(0 : H), u⟫_ℝ := by rw [isBalancedDual_iff.mp hBal]
      _ = 0 := inner_zero_left u
  rw [hInner, add_zero]

end ConsensusLagrangian

section SubproblemDual

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : Ω → Type*}

/-- Real-valued dual value of the `ω`-th decoupled subproblem at multiplier `lamω : H`. -/
noncomputable def consensusSubproblemDual (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (ω : Ω) (lamω : H) : ℝ :=
  sInf ((fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' Γ ω)

lemma consensusSubproblemDual_def (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (ω : Ω) (lamω : H) :
    consensusSubproblemDual f Φ Γ ω lamω =
      sInf ((fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' Γ ω) := by rfl

@[grind =] lemma consensusSubproblemDual_apply (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (ω : Ω) (lamω : H) :
    consensusSubproblemDual f Φ Γ ω lamω =
      sInf ((fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' Γ ω) := by rfl

/-- Pointwise lower bound property of `consensusSubproblemDual` on `Γ ω`. -/
theorem consensusSubproblemDual_le_of_mem
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {ω : Ω} {lamω : H}
    (hBdd : BddBelow ((fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' Γ ω))
    {z : X ω} (hz : z ∈ Γ ω) :
    consensusSubproblemDual f Φ Γ ω lamω ≤ f ω z + ⟪lamω, Φ ω z⟫_ℝ := by
  rw [consensusSubproblemDual_apply]; exact csInf_le hBdd ⟨z, hz, rfl⟩

/-- Extended-real dual value of the `ω`-th decoupled subproblem, requiring no boundedness-below
or nonemptiness assumptions. -/
noncomputable def consensusSubproblemDualEReal (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (ω : Ω) (lamω : H) : EReal :=
  ⨅ z ∈ Γ ω, ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal)

lemma consensusSubproblemDualEReal_def (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (ω : Ω) (lamω : H) :
    consensusSubproblemDualEReal f Φ Γ ω lamω =
      ⨅ z ∈ Γ ω, ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal) := by rfl

@[grind =] lemma consensusSubproblemDualEReal_apply (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (ω : Ω) (lamω : H) :
    consensusSubproblemDualEReal f Φ Γ ω lamω =
      ⨅ z ∈ Γ ω, ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal) := by rfl

/-- Unconditional pointwise lower bound property of `consensusSubproblemDualEReal` on `Γ ω`. -/
theorem consensusSubproblemDualEReal_le_of_mem
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {ω : Ω} {lamω : H}
    {z : X ω} (hz : z ∈ Γ ω) :
    consensusSubproblemDualEReal f Φ Γ ω lamω ≤
      ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal) := by
  rw [consensusSubproblemDualEReal_apply]; exact iInf₂_le z hz

/-- Agreement between real and extended-real subproblem dual values when `Γ ω` is nonempty and the
subproblem Lagrangian is bounded below on `Γ ω`. -/
theorem coe_consensusSubproblemDual_eq_EReal
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {ω : Ω} {lamω : H}
    (hNe : (Γ ω).Nonempty) (hBdd : BddBelow ((fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' Γ ω)) :
    (consensusSubproblemDual f Φ Γ ω lamω : EReal) =
      consensusSubproblemDualEReal f Φ Γ ω lamω := by
  rw [consensusSubproblemDual_apply, consensusSubproblemDualEReal_apply]
  refine le_antisymm ?_ ?_
  · exact le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr (csInf_le hBdd ⟨z, hz, rfl⟩)
  · obtain ⟨z₀, hz₀⟩ := hNe
    have hNotBot : (⨅ z ∈ Γ ω, ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal)) ≠ ⊥ := by
      obtain ⟨m, hm⟩ := hBdd
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot m)
        (le_iInf fun z ↦ le_iInf fun hz ↦ EReal.coe_le_coe_iff.mpr (hm ⟨z, hz, rfl⟩))
    have hNotTop : (⨅ z ∈ Γ ω, ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf₂_le z₀ hz₀)
    lift ⨅ z ∈ Γ ω, ((f ω z + ⟪lamω, Φ ω z⟫_ℝ : ℝ) : EReal) to ℝ
      using ⟨hNotTop, hNotBot⟩ with r hr
    rw [EReal.coe_le_coe_iff]
    refine le_csInf ⟨_, z₀, hz₀, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact EReal.coe_le_coe_iff.mp (hr ▸ iInf₂_le z hz)

end SubproblemDual

section DualLBAndWeakDuality

variable {Ω H : Type*} [Fintype Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {X : Ω → Type*}

/-- Separable real-valued consensus dual lower bound
`∑ ω, consensusSubproblemDual f Φ Γ ω (lam ω)`. -/
noncomputable def consensusDualLB (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (lam : Ω → H) : ℝ :=
  ∑ ω : Ω, consensusSubproblemDual f Φ Γ ω (lam ω)

lemma consensusDualLB_def (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (lam : Ω → H) :
    consensusDualLB f Φ Γ lam = ∑ ω : Ω, consensusSubproblemDual f Φ Γ ω (lam ω) := by rfl

@[grind =] lemma consensusDualLB_apply (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (lam : Ω → H) :
    consensusDualLB f Φ Γ lam = ∑ ω : Ω, consensusSubproblemDual f Φ Γ ω (lam ω) := by rfl

/-- The separable dual lower bound lies below `consensusLagrangian f Φ x lam` for every blockwise
feasible tuple `x` whenever each subproblem is bounded below. -/
theorem consensusDualLB_le_consensusLagrangian
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    (hBdd : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lam ω, Φ ω z⟫_ℝ) '' Γ ω))
    {x : ∀ ω, X ω} (hx : ∀ ω, x ω ∈ Γ ω) :
    consensusDualLB f Φ Γ lam ≤ consensusLagrangian f Φ x lam := by
  rw [consensusDualLB_apply, consensusLagrangian_apply]
  exact Finset.sum_le_sum fun ω _ ↦ consensusSubproblemDual_le_of_mem (hBdd ω) (hx ω)

/-- Weak duality at a single consensus-feasible point `x ∈ consensusFeasibleSet Γ Φ` under a
balanced multiplier tuple `lam`. -/
theorem consensusDualLB_le_sum_of_feasible
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    (hBal : IsBalancedDual lam)
    (hBdd : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lam ω, Φ ω z⟫_ℝ) '' Γ ω))
    {x : ∀ ω, X ω} (hx : x ∈ consensusFeasibleSet Γ Φ) :
    consensusDualLB f Φ Γ lam ≤ ∑ ω : Ω, f ω (x ω) := by
  obtain ⟨hxΓ, hCons⟩ := mem_consensusFeasibleSet_iff.mp hx
  calc
    consensusDualLB f Φ Γ lam ≤ consensusLagrangian f Φ x lam :=
      consensusDualLB_le_consensusLagrangian hBdd hxΓ
    _ = ∑ ω : Ω, f ω (x ω) := consensusLagrangian_eq_sum_of_consensus hBal hCons

/-- Weak duality against the primal infimal value over a nonempty `consensusFeasibleSet Γ Φ`
under a balanced multiplier tuple `lam`. -/
theorem consensusDualLB_le_sInf_primal
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    (hBal : IsBalancedDual lam)
    (hBdd : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lam ω, Φ ω z⟫_ℝ) '' Γ ω))
    (hNe : (consensusFeasibleSet Γ Φ).Nonempty) :
    consensusDualLB f Φ Γ lam ≤
      sInf ((fun x ↦ ∑ ω : Ω, f ω (x ω)) '' consensusFeasibleSet Γ Φ) := by
  refine le_csInf (hNe.image _) ?_; rintro _ ⟨x, hx, rfl⟩
  exact consensusDualLB_le_sum_of_feasible hBal hBdd hx

/-- Separable extended-real consensus dual lower bound
`∑ ω, consensusSubproblemDualEReal f Φ Γ ω (lam ω)`. -/
noncomputable def consensusDualLBEReal (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (lam : Ω → H) : EReal :=
  ∑ ω : Ω, consensusSubproblemDualEReal f Φ Γ ω (lam ω)

lemma consensusDualLBEReal_def (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (lam : Ω → H) :
    consensusDualLBEReal f Φ Γ lam =
      ∑ ω : Ω, consensusSubproblemDualEReal f Φ Γ ω (lam ω) := by rfl

@[grind =] lemma consensusDualLBEReal_apply (f : ∀ ω, X ω → ℝ) (Φ : ∀ ω, X ω → H)
    (Γ : ∀ ω, Set (X ω)) (lam : Ω → H) :
    consensusDualLBEReal f Φ Γ lam =
      ∑ ω : Ω, consensusSubproblemDualEReal f Φ Γ ω (lam ω) := by rfl

/-- Unconditional extended-real lower bound against the consensus Lagrangian on blockwise
feasible tuples `x`. -/
theorem consensusDualLBEReal_le_consensusLagrangian
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    {x : ∀ ω, X ω} (hx : ∀ ω, x ω ∈ Γ ω) :
    consensusDualLBEReal f Φ Γ lam ≤ (consensusLagrangian f Φ x lam : EReal) := by
  rw [consensusDualLBEReal_apply, consensusLagrangian_apply, EReal.coe_finsetSum]
  exact Finset.sum_le_sum fun ω _ ↦ consensusSubproblemDualEReal_le_of_mem (hx ω)

/-- Unconditional extended-real weak duality at a consensus-feasible point `x` under a balanced
multiplier tuple `lam`, requiring no boundedness-below or nonemptiness assumptions. -/
theorem consensusDualLBEReal_le_sum_of_feasible
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    (hBal : IsBalancedDual lam) {x : ∀ ω, X ω} (hx : x ∈ consensusFeasibleSet Γ Φ) :
    consensusDualLBEReal f Φ Γ lam ≤ ((∑ ω : Ω, f ω (x ω) : ℝ) : EReal) := by
  obtain ⟨hxΓ, hCons⟩ := mem_consensusFeasibleSet_iff.mp hx
  calc
    consensusDualLBEReal f Φ Γ lam ≤ (consensusLagrangian f Φ x lam : EReal) :=
      consensusDualLBEReal_le_consensusLagrangian hxΓ
    _ = ((∑ ω : Ω, f ω (x ω) : ℝ) : EReal) := by
      rw [consensusLagrangian_eq_sum_of_consensus hBal hCons]

/-- Unconditional extended-real weak duality against the primal extended-real infimum over
`consensusFeasibleSet Γ Φ`. -/
theorem consensusDualLBEReal_le_iInf_primal
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    (hBal : IsBalancedDual lam) :
    consensusDualLBEReal f Φ Γ lam ≤
      ⨅ x ∈ consensusFeasibleSet Γ Φ, ((∑ ω : Ω, f ω (x ω) : ℝ) : EReal) :=
  le_iInf fun _ ↦ le_iInf fun hx ↦ consensusDualLBEReal_le_sum_of_feasible hBal hx

/-- Agreement between real and extended-real global dual lower bounds when every `Γ ω` is nonempty
and every subproblem is bounded below. -/
theorem coe_consensusDualLB_eq_EReal
    {f : ∀ ω, X ω → ℝ} {Φ : ∀ ω, X ω → H} {Γ : ∀ ω, Set (X ω)} {lam : Ω → H}
    (hNe : ∀ ω, (Γ ω).Nonempty)
    (hBdd : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lam ω, Φ ω z⟫_ℝ) '' Γ ω)) :
    (consensusDualLB f Φ Γ lam : EReal) = consensusDualLBEReal f Φ Γ lam := by
  rw [consensusDualLB_apply, consensusDualLBEReal_apply, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun ω _ ↦ coe_consensusSubproblemDual_eq_EReal (hNe ω) (hBdd ω)

end DualLBAndWeakDuality

/-! ### 3. Mean-Centered Dual Multiplier Updates and Balance Invariance -/

section MeanCenteredDual

variable {Ω H : Type*} [Fintype Ω]

/-- Centered dual update `ω ↦ lam ω + ρ • (x ω - TauCeti.finiteMean ℝ x)` used in progressive
hedging and consensus dual decomposition. -/
noncomputable def centeredDualStep [AddCommGroup H] [Module ℝ H]
    (lam x : Ω → H) (ρ : ℝ) : Ω → H :=
  fun ω ↦ lam ω + ρ • (x ω - TauCeti.finiteMean ℝ x)

lemma centeredDualStep_def [AddCommGroup H] [Module ℝ H] (lam x : Ω → H) (ρ : ℝ) :
    centeredDualStep lam x ρ = fun ω ↦ lam ω + ρ • (x ω - TauCeti.finiteMean ℝ x) := by rfl

@[grind =] lemma centeredDualStep_apply [AddCommGroup H] [Module ℝ H]
    (lam x : Ω → H) (ρ : ℝ) (ω : Ω) :
    centeredDualStep lam x ρ ω = lam ω + ρ • (x ω - TauCeti.finiteMean ℝ x) := by rfl

/-- Sequence of mean-centered dual updates starting from `lam₀` with step weights `ρ : ℕ → ℝ`
and block iterates `x : ℕ → Ω → H`. -/
noncomputable def centeredDualSeq [AddCommGroup H] [Module ℝ H]
    (lam₀ : Ω → H) (ρ : ℕ → ℝ) (x : ℕ → Ω → H) : ℕ → Ω → H
  | 0 => lam₀
  | k + 1 => centeredDualStep (centeredDualSeq lam₀ ρ x k) (x k) (ρ k)

lemma centeredDualSeq_def [AddCommGroup H] [Module ℝ H]
    (lam₀ : Ω → H) (ρ : ℕ → ℝ) (x : ℕ → Ω → H) (k : ℕ) :
    centeredDualSeq lam₀ ρ x k = match k with
      | 0 => lam₀
      | m + 1 => centeredDualStep (centeredDualSeq lam₀ ρ x m) (x m) (ρ m) := by
  cases k <;> rfl

@[simp, grind =] lemma centeredDualSeq_zero [AddCommGroup H] [Module ℝ H]
    (lam₀ : Ω → H) (ρ : ℕ → ℝ) (x : ℕ → Ω → H) :
    centeredDualSeq lam₀ ρ x 0 = lam₀ := by rfl

@[simp, grind =] lemma centeredDualSeq_succ [AddCommGroup H] [Module ℝ H]
    (lam₀ : Ω → H) (ρ : ℕ → ℝ) (x : ℕ → Ω → H) (k : ℕ) :
    centeredDualSeq lam₀ ρ x (k + 1) =
      centeredDualStep (centeredDualSeq lam₀ ρ x k) (x k) (ρ k) := by rfl

/-- A single mean-centered dual step preserves dual balance. -/
theorem isBalancedDual_centeredDualStep [AddCommGroup H] [Module ℝ H]
    {lam x : Ω → H} {ρ : ℝ} (hBal : IsBalancedDual lam) :
    IsBalancedDual (centeredDualStep lam x ρ) := by
  rw [isBalancedDual_iff] at hBal ⊢
  simp only [centeredDualStep_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    TauCeti.sum_sub_finiteMean, smul_zero, add_zero, hBal]

/-- Inductive preservation of dual balance along any sequence generated by mean-centered dual
updates from a balanced initialization `lam 0`. -/
theorem isBalancedDual_seq [AddCommGroup H] [Module ℝ H]
    {lam x : ℕ → Ω → H} {ρ : ℕ → ℝ} (h0 : IsBalancedDual (lam 0))
    (hStep : ∀ k, lam (k + 1) = centeredDualStep (lam k) (x k) (ρ k)) (k : ℕ) :
    IsBalancedDual (lam k) := by
  induction k with
  | zero => exact h0
  | succ k ih => rw [hStep k]; exact isBalancedDual_centeredDualStep ih

/-- Dual balance holds at every iterate of `centeredDualSeq lam₀ ρ x` whenever `lam₀` is
balanced. -/
theorem isBalancedDual_centeredDualSeq [AddCommGroup H] [Module ℝ H]
    (lam₀ : Ω → H) (ρ : ℕ → ℝ) (x : ℕ → Ω → H) (h0 : IsBalancedDual lam₀) (k : ℕ) :
    IsBalancedDual (centeredDualSeq lam₀ ρ x k) :=
  isBalancedDual_seq h0 (fun _ ↦ rfl) k

/-- Dual balance holds unconditionally at every iterate of `centeredDualSeq 0 ρ x`. -/
theorem isBalancedDual_centeredDualSeq_zero [AddCommGroup H] [Module ℝ H]
    (ρ : ℕ → ℝ) (x : ℕ → Ω → H) (k : ℕ) :
    IsBalancedDual (centeredDualSeq 0 ρ x k) :=
  isBalancedDual_centeredDualSeq 0 ρ x isBalancedDual_zero k

end MeanCenteredDual

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma image_pair_eq {α β : Type*} (g : α → β) (a b : α) :
    g '' ({a, b} : Set α) = {g a, g b} := by
  ext y; simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨z, rfl | rfl, rfl⟩; exacts [Or.inl rfl, Or.inr rfl],
    by rintro (rfl | rfl); exacts [⟨a, Or.inl rfl, rfl⟩, ⟨b, Or.inr rfl, rfl⟩]⟩

private lemma binary_feasible_set_eq (c : ℝ) :
    consensusFeasibleSet (fun _ : Fin 2 ↦ ({0, 1} : Set ℝ)) (fun _ z ↦ z + c) =
      {fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)} := by
  ext x; rw [mem_consensusFeasibleSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hxΓ, u, hu⟩
    have hx0 : x 0 = 0 ∨ x 0 = 1 := by simpa using hxΓ 0
    have h01 : x 0 = x 1 := by linarith [hu 0, hu 1]
    rcases hx0 with hx0 | hx0
    · left; ext ω; fin_cases ω <;> simp [hx0, ← h01]
    · right; ext ω; fin_cases ω <;> simp [hx0, ← h01]
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ by simp, c, fun _ ↦ by ring⟩
    · exact ⟨fun _ ↦ by simp, 1 + c, fun _ ↦ by ring⟩

private lemma binary_primal_sInf_eq (c : ℝ) :
    sInf ((fun x ↦ ∑ ω : Fin 2, (if ω = 0 then x ω else 1 - x ω)) ''
      consensusFeasibleSet (fun _ : Fin 2 ↦ ({0, 1} : Set ℝ)) (fun _ z ↦ z + c)) = 1 := by
  rw [binary_feasible_set_eq c, image_pair_eq]
  have hVal0 : (∑ ω : Fin 2, (if ω = 0 then (0 : ℝ) else 1 - 0)) = 1 := by simp
  have hVal1 : (∑ ω : Fin 2, (if ω = 0 then (1 : ℝ) else 1 - 1)) = 1 := by simp
  rw [hVal0, hVal1, Set.pair_eq_singleton, csInf_singleton]

private lemma subproblemDual_pair_eq (f Φ : Fin 2 → ℝ → ℝ) (ω : Fin 2) (lamω a b : ℝ)
    (ha : f ω 0 + ⟪lamω, Φ ω 0⟫_ℝ = a) (hb : f ω 1 + ⟪lamω, Φ ω 1⟫_ℝ = b) :
    consensusSubproblemDual f Φ (fun _ ↦ ({0, 1} : Set ℝ)) ω lamω = min a b ∧
      BddBelow ((fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' ({0, 1} : Set ℝ)) := by
  have hImg : (fun z ↦ f ω z + ⟪lamω, Φ ω z⟫_ℝ) '' ({0, 1} : Set ℝ) = {a, b} := by
    rw [image_pair_eq, ha, hb]
  refine ⟨by rw [consensusSubproblemDual_apply, hImg, sInf_pair], ?_⟩
  rw [hImg]
  exact ⟨min a b, by rintro _ (rfl | rfl); exacts [min_le_left _ _, min_le_right _ _]⟩

/-- Binary-choice two-block consensus witness on `Γ₀ = Γ₁ = {0, 1}` with `Φ ω z = z`,
`f₀ z = z`, and `f₁ z = 1 - z`: the primal consensus minimum equals `1`, the dual lower bound
has strict gap `0 < 1` at `lam = 0`, and balanced multiplier `lam = ![-1, 1]` closes the gap. -/
theorem exists_consensusDualLB_gap_and_zero_gap_fin_two :
    let Γ : ∀ _ : Fin 2, Set ℝ := fun _ ↦ ({0, 1} : Set ℝ)
    let Φ : ∀ _ : Fin 2, ℝ → ℝ := fun _ z ↦ z
    let f : ∀ _ : Fin 2, ℝ → ℝ := fun ω z ↦ if ω = 0 then z else 1 - z
    let lamStar : Fin 2 → ℝ := ![-1, 1]
    consensusFeasibleSet Γ Φ = {fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)} ∧
      sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) = 1 ∧
      (∀ ω, BddBelow ((fun z ↦ f ω z + ⟪(0 : Fin 2 → ℝ) ω, Φ ω z⟫_ℝ) '' Γ ω)) ∧
      consensusDualLB f Φ Γ 0 = 0 ∧
      consensusDualLB f Φ Γ 0 <
        sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) ∧
      IsBalancedDual lamStar ∧
      (∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lamStar ω, Φ ω z⟫_ℝ) '' Γ ω)) ∧
      consensusDualLB f Φ Γ lamStar = 1 ∧
      consensusDualLB f Φ Γ lamStar =
        sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) := by
  intro Γ Φ f lamStar
  have hFeas : consensusFeasibleSet Γ Φ = {fun _ ↦ (0 : ℝ), fun _ ↦ (1 : ℝ)} := by
    simpa [Γ, Φ] using binary_feasible_set_eq 0
  have hPrimal : sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) = 1 := by
    simpa [Γ, Φ, f] using binary_primal_sInf_eq 0
  have hSub0Zero := subproblemDual_pair_eq f Φ 0 0 0 1 (by simp [f]) (by simp [f])
  have hSub1Zero := subproblemDual_pair_eq f Φ 1 0 1 0 (by simp [f]) (by simp [f])
  have hBddZero : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪(0 : Fin 2 → ℝ) ω, Φ ω z⟫_ℝ) '' Γ ω) := by
    intro ω; fin_cases ω <;> [exact hSub0Zero.2; exact hSub1Zero.2]
  have hDualZero : consensusDualLB f Φ Γ 0 = 0 := by
    rw [consensusDualLB_apply, Fin.sum_univ_two]; simp only [Pi.zero_apply]
    rw [hSub0Zero.1, hSub1Zero.1]; norm_num
  have hBalStar : IsBalancedDual lamStar := by
    rw [isBalancedDual_iff, Fin.sum_univ_two]; simp [lamStar]
  have hSub0Star := subproblemDual_pair_eq f Φ 0 (lamStar 0) 0 0
    (by simp [f, Φ, lamStar]) (by simp [f, Φ, lamStar])
  have hSub1Star := subproblemDual_pair_eq f Φ 1 (lamStar 1) 1 1
    (by simp [f, Φ, lamStar]) (by simp [f, Φ, lamStar])
  have hBddStar : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lamStar ω, Φ ω z⟫_ℝ) '' Γ ω) := by
    intro ω; fin_cases ω <;> [exact hSub0Star.2; exact hSub1Star.2]
  have hDualStar : consensusDualLB f Φ Γ lamStar = 1 := by
    rw [consensusDualLB_apply, Fin.sum_univ_two, hSub0Star.1, hSub1Star.1]; norm_num
  refine ⟨hFeas, hPrimal, hBddZero, hDualZero, ?_, hBalStar, hBddStar, hDualStar, ?_⟩ <;> linarith

/-- Counterexample showing weak duality fails without `IsBalancedDual lam`: on `Γ₀ = Γ₁ = {0, 1}`
with `Φ ω z = z + 1`, `f₀ z = z`, `f₁ z = 1 - z`, and unbalanced `lam = ![1, 1]`, the dual lower
bound is `3 > 1`, strictly exceeding the primal minimum and the objective at feasible `(0, 0)`. -/
theorem exists_consensusDualLB_gt_primal_of_not_isBalancedDual :
    let Γ : ∀ _ : Fin 2, Set ℝ := fun _ ↦ ({0, 1} : Set ℝ)
    let Φ : ∀ _ : Fin 2, ℝ → ℝ := fun _ z ↦ z + 1
    let f : ∀ _ : Fin 2, ℝ → ℝ := fun ω z ↦ if ω = 0 then z else 1 - z
    let lam : Fin 2 → ℝ := ![1, 1]
    let x0 : Fin 2 → ℝ := fun _ ↦ 0
    ¬ IsBalancedDual lam ∧
      x0 ∈ consensusFeasibleSet Γ Φ ∧
      (∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lam ω, Φ ω z⟫_ℝ) '' Γ ω)) ∧
      sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) = 1 ∧
      consensusDualLB f Φ Γ lam = 3 ∧
      ∑ ω : Fin 2, f ω (x0 ω) < consensusDualLB f Φ Γ lam ∧
      sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) <
        consensusDualLB f Φ Γ lam := by
  intro Γ Φ f lam x0
  have hNotBal : ¬ IsBalancedDual lam := by
    rw [isBalancedDual_iff, Fin.sum_univ_two]; simp [lam]
  have hx0Mem : x0 ∈ consensusFeasibleSet Γ Φ :=
    mem_consensusFeasibleSet_iff.mpr ⟨fun _ ↦ by simp [Γ, x0], 1, fun _ ↦ by simp [Φ, x0]⟩
  have hPrimal : sInf ((fun x ↦ ∑ ω : Fin 2, f ω (x ω)) '' consensusFeasibleSet Γ Φ) = 1 :=
    binary_primal_sInf_eq 1
  have hSub0 := subproblemDual_pair_eq f Φ 0 (lam 0) 1 3
    (by simp [f, Φ, lam]) (by simp [f, Φ, lam]; norm_num)
  have hSub1 := subproblemDual_pair_eq f Φ 1 (lam 1) 2 2
    (by simp [f, Φ, lam]; norm_num) (by simp [f, Φ, lam]; norm_num)
  have hBdd : ∀ ω, BddBelow ((fun z ↦ f ω z + ⟪lam ω, Φ ω z⟫_ℝ) '' Γ ω) := by
    intro ω; fin_cases ω <;> [exact hSub0.2; exact hSub1.2]
  have hDual : consensusDualLB f Φ Γ lam = 3 := by
    rw [consensusDualLB_apply, Fin.sum_univ_two, hSub0.1, hSub1.1]; norm_num
  have hObj0 : ∑ ω : Fin 2, f ω (x0 ω) = 1 := by simp [f, x0]
  refine ⟨hNotBal, hx0Mem, hBdd, hPrimal, hDual, ?_, ?_⟩ <;> linarith

end Witnesses

end PaperLib.Optimization

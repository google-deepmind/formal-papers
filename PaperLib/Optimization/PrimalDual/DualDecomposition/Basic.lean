module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
public import TauCeti.Analysis.Convex.Subdifferential.Intrinsic
public import TauCeti.Analysis.Convex.Subdifferential.MaxFormula
public import TauCeti.Analysis.Convex.Subdifferential.Nonempty
public import TauCeti.Analysis.Convex.Subdifferential.Quadratic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Constraint-Coupled Dual Decomposition, Supergradient Ascent, and Consensus

Foundational Lagrangian dual decomposition theory for constraint-coupled optimization over an
arbitrary real inner product space `H`:

1. **Constraint-coupled Lagrangian, dual functions, and supergradients**: local block Lagrangians
   `PaperLib.Optimization.localLagrangian`, global coupled Lagrangians
   `PaperLib.Optimization.lagrangian`, primal coupled feasible sets
   `PaperLib.Optimization.coupledFeasibleSet`, local and global dual functions
   `PaperLib.Optimization.localDualFun` and `PaperLib.Optimization.dualFun`, and concave
   supergradients `PaperLib.Optimization.IsSupergradient` bridged to `TauCeti.subdifferential`.
2. **Separability, weak duality, concavity, and distributed supergradients**: boundedness-below
   inheritance, exact blockwise separability
   `PaperLib.Optimization.dualFun_eq_sum_localDualFun_sub`, weak duality
   (`PaperLib.Optimization.dualFun_le_sum_of_feasible`,
   `PaperLib.Optimization.dualFun_le_sInf_primal`), concavity of `dualFun` and convexity of
   `-dualFun`, and distributed supergradients from local block minimizers
   (`PaperLib.Optimization.isSupergradient_dualFun_of_isMinOn`).
3. **Supergradient ascent telescoping and diminishing step-size rate**: one-step update
   `PaperLib.Optimization.supergradientAscentStep`, recurrence
   `PaperLib.Optimization.supergradientAscentSeq`, square-root decay schedule
   `PaperLib.Optimization.sqrtDecayStep`, one-step distance inequality
   `PaperLib.Optimization.norm_supergradientAscentStep_sub_sq_le`, telescoping bound
   `PaperLib.Optimization.two_mul_sum_step_sub_dualFun_le`, harmonic logarithmic bound
   `PaperLib.Optimization.sum_inv_succ_le_one_add_log`, and best-iterate rate
   `PaperLib.Optimization.exists_lt_dual_gap_le_of_sqrtDecayStep`.
4. **Graph consensus and path-topology difference operator**: connected-graph consensus equivalence
   `PaperLib.Optimization.connected_consensus_iff_const`, path-difference operator
   `PaperLib.Optimization.pathConsensusDiff`, and bidiagonal block-matrix formulation
   `PaperLib.Optimization.pathConsensusBlock`,
   `PaperLib.Optimization.sum_pathConsensusBlock_mulVec_eq`,
   `PaperLib.Optimization.sum_pathConsensusBlock_mulVec_eq_zero_iff`.
5. **Sharpness and non-vacuity witnesses**: strict duality gap for a two-block nonconvex coupling
   program (`PaperLib.Optimization.exists_dualFun_strict_gap_fin_two`), unbounded-below dual
   without coercivity (`exists_dualFun_unbounded_below_witness`, proved as a `private` witness),
   and disconnected consensus failure
   (`PaperLib.Optimization.exists_disconnected_consensus_failure`).

All results rely only on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.Optimization.localLagrangian`, `PaperLib.Optimization.lagrangian`,
  `PaperLib.Optimization.coupledFeasibleSet`, `PaperLib.Optimization.localDualFun`,
  `PaperLib.Optimization.dualFun`, `PaperLib.Optimization.IsSupergradient`.
- `PaperLib.Optimization.supergradientAscentStep`,
  `PaperLib.Optimization.supergradientAscentSeq`, `PaperLib.Optimization.sqrtDecayStep`.
- `PaperLib.Optimization.pathConsensusDiff`, `PaperLib.Optimization.pathConsensusBlock`.

## Main results

- `PaperLib.Optimization.lagrangian_eq_sum_add_inner_sub`,
  `PaperLib.Optimization.isSupergradient_iff_neg_mem_subdifferential`.
- `PaperLib.Optimization.bddBelow_lagrangian_of_forall_bddBelow`,
  `PaperLib.Optimization.dualFun_eq_sum_localDualFun_sub`,
  `PaperLib.Optimization.dualFun_le_sum_of_feasible`,
  `PaperLib.Optimization.dualFun_le_sInf_primal`, `PaperLib.Optimization.concaveOn_dualFun`,
  `PaperLib.Optimization.convexOn_neg_dualFun`,
  `PaperLib.Optimization.isMinOn_lagrangian_of_forall_isMinOn`,
  `PaperLib.Optimization.dualFun_eq_of_forall_isMinOn`,
  `PaperLib.Optimization.isSupergradient_dualFun_of_isMinOn`.
- `PaperLib.Optimization.norm_supergradientAscentStep_sub_sq_le`,
  `PaperLib.Optimization.two_mul_sum_step_sub_dualFun_le`,
  `PaperLib.Optimization.sum_inv_succ_le_one_add_log`,
  `PaperLib.Optimization.exists_lt_dual_gap_le_of_sqrtDecayStep`.
- `PaperLib.Optimization.connected_consensus_iff_const`,
  `PaperLib.Optimization.pathConsensusDiff_eq_zero_iff`,
  `PaperLib.Optimization.sum_pathConsensusBlock_mulVec_eq`,
  `PaperLib.Optimization.sum_pathConsensusBlock_mulVec_eq_zero_iff`.
- `PaperLib.Optimization.exists_dualFun_strict_gap_fin_two`,
  `PaperLib.Optimization.exists_disconnected_consensus_failure`.

## References

- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `doi:10.1017/cbo9780511804441`.
- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970,
  `doi:10.1515/9781400873173`.
- C. C. Carøe and R. Schultz, *Dual decomposition in stochastic integer programming*,
  Operations Research Letters, 1999, `doi:10.1016/s0167-6377(98)00050-9`.
- P. Giselsson, M. D. Doan, T. Keviczky, B. De Schutter, and A. Rantzer, *Accelerated gradient
  methods and dual decomposition in distributed model predictive control*, Automatica, 2013,
  `doi:10.1016/j.automatica.2013.01.009`.
- Q. Shi and M. Hong, *Penalty Dual Decomposition Method for Nonsmooth Nonconvex
  Optimization—Part I: Algorithms and Convergence Analysis*, IEEE Transactions on Signal
  Processing, 2020, `doi:10.1109/tsp.2020.3001906`.
* Vassilios Yfantis, Achim Wagner, Martin Ruskowski, *Federated K-Means Clustering via Dual
  Decomposition-based Distributed Optimization*, arXiv:2307.13267 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace PaperLib.Optimization

/-! ### 1. Lagrangians, Dual Functions, and Supergradients -/

section LocalLagrangian

variable {H X_i : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Local Lagrangian `f_i x_i + ⟪lam, g_i x_i⟫_ℝ` for a single block variable `x_i : X_i` and
Lagrange multiplier `lam : H`. -/
def localLagrangian (f_i : X_i → ℝ) (g_i : X_i → H) (x_i : X_i) (lam : H) : ℝ :=
  f_i x_i + ⟪lam, g_i x_i⟫_ℝ

lemma localLagrangian_def (f_i : X_i → ℝ) (g_i : X_i → H) (x_i : X_i) (lam : H) :
    localLagrangian f_i g_i x_i lam = f_i x_i + ⟪lam, g_i x_i⟫_ℝ := by rfl

@[grind =] lemma localLagrangian_apply (f_i : X_i → ℝ) (g_i : X_i → H) (x_i : X_i)
    (lam : H) :
    localLagrangian f_i g_i x_i lam = f_i x_i + ⟪lam, g_i x_i⟫_ℝ := by rfl

end LocalLagrangian

section LocalDual

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {X : ι → Type*}

/-- Local Lagrange dual function `sInf ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i)`
of block `i`. -/
noncomputable def localDualFun (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H)
    (S : ∀ i, Set (X i)) (i : ι) (lam : H) : ℝ :=
  sInf ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i)

lemma localDualFun_def (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H)
    (S : ∀ i, Set (X i)) (i : ι) (lam : H) :
    localDualFun f g S i lam =
      sInf ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i) := by rfl

@[grind =] lemma localDualFun_apply (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H)
    (S : ∀ i, Set (X i)) (i : ι) (lam : H) :
    localDualFun f g S i lam =
      sInf ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i) := by rfl

end LocalDual

section CoupledFeasibleSet

variable {H ι : Type*} [AddCommMonoid H] [Fintype ι] {X : ι → Type*}

/-- Feasible set of the constraint-coupled program: blockwise tuples `x ∈ Set.pi Set.univ S`
satisfying the global coupling equality `∑ i, g i (x i) = b`. -/
def coupledFeasibleSet (g : ∀ i, X i → H) (b : H) (S : ∀ i, Set (X i)) : Set (∀ i, X i) :=
  {x ∈ Set.pi Set.univ S | ∑ i, g i (x i) = b}

lemma coupledFeasibleSet_def (g : ∀ i, X i → H) (b : H) (S : ∀ i, Set (X i)) :
    coupledFeasibleSet g b S = {x ∈ Set.pi Set.univ S | ∑ i, g i (x i) = b} := by rfl

@[grind =] lemma mem_coupledFeasibleSet_iff {g : ∀ i, X i → H} {b : H}
    {S : ∀ i, Set (X i)} {x : ∀ i, X i} :
    x ∈ coupledFeasibleSet g b S ↔ (∀ i, x i ∈ S i) ∧ ∑ i, g i (x i) = b := by
  simp [coupledFeasibleSet]

end CoupledFeasibleSet

section GlobalLagrangianAndDual

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
  {X : ι → Type*}

/-- Global Lagrangian `(∑ i, localLagrangian (f i) (g i) (x i) lam) - ⟪lam, b⟫_ℝ` for the
constraint-coupled program. -/
def lagrangian (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (x : ∀ i, X i) (lam : H) : ℝ :=
  (∑ i, localLagrangian (f i) (g i) (x i) lam) - ⟪lam, b⟫_ℝ

lemma lagrangian_def (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (x : ∀ i, X i) (lam : H) :
    lagrangian f g b x lam = (∑ i, localLagrangian (f i) (g i) (x i) lam) - ⟪lam, b⟫_ℝ := by rfl

@[grind =] lemma lagrangian_apply (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (x : ∀ i, X i) (lam : H) :
    lagrangian f g b x lam = (∑ i, localLagrangian (f i) (g i) (x i) lam) - ⟪lam, b⟫_ℝ := by rfl

/-- Equivalent residual form of the global Lagrangian:
`lagrangian f g b x lam = (∑ i, f i (x i)) + ⟪lam, (∑ i, g i (x i)) - b⟫_ℝ`. -/
theorem lagrangian_eq_sum_add_inner_sub (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (x : ∀ i, X i) (lam : H) :
    lagrangian f g b x lam = (∑ i, f i (x i)) + ⟪lam, (∑ i, g i (x i)) - b⟫_ℝ := by
  simp only [lagrangian_apply, localLagrangian_apply, Finset.sum_add_distrib, ← inner_sum,
    inner_sub_right]
  ring

/-- Global Lagrange dual function `sInf ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S)`. -/
noncomputable def dualFun (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (S : ∀ i, Set (X i)) (lam : H) : ℝ :=
  sInf ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S)

lemma dualFun_def (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (S : ∀ i, Set (X i)) (lam : H) :
    dualFun f g b S lam = sInf ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S) := by rfl

@[grind =] lemma dualFun_apply (f : ∀ i, X i → ℝ) (g : ∀ i, X i → H) (b : H)
    (S : ∀ i, Set (X i)) (lam : H) :
    dualFun f g b S lam = sInf ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S) := by rfl

end GlobalLagrangianAndDual

section Supergradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Concave supergradient predicate: `ξ` is a supergradient of `φ : H → ℝ` at `χ₀` if
`φ χ ≤ φ χ₀ + ⟪ξ, χ - χ₀⟫_ℝ` for all `χ : H`. -/
def IsSupergradient (φ : H → ℝ) (χ₀ ξ : H) : Prop :=
  ∀ χ : H, φ χ ≤ φ χ₀ + ⟪ξ, χ - χ₀⟫_ℝ

lemma isSupergradient_def (φ : H → ℝ) (χ₀ ξ : H) :
    IsSupergradient φ χ₀ ξ = (∀ χ : H, φ χ ≤ φ χ₀ + ⟪ξ, χ - χ₀⟫_ℝ) := by rfl

@[grind =] lemma isSupergradient_iff {φ : H → ℝ} {χ₀ ξ : H} :
    IsSupergradient φ χ₀ ξ ↔ ∀ χ : H, φ χ ≤ φ χ₀ + ⟪ξ, χ - χ₀⟫_ℝ := Iff.rfl

/-- Bridge to convex subdifferentials: `ξ` is a supergradient of `φ` at `χ₀` if and only if
`-ξ` belongs to the convex subdifferential `TauCeti.subdifferential (innerₗ H)` of `-φ` at
`χ₀`. -/
theorem isSupergradient_iff_neg_mem_subdifferential (φ : H → ℝ) (χ₀ ξ : H) :
    IsSupergradient φ χ₀ ξ ↔
      -ξ ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (-φ z : EReal)) χ₀ := by
  rw [isSupergradient_iff]
  simp only [← EReal.coe_neg]
  rw [TauCeti.mem_subdifferential_coe_iff]
  refine forall_congr' fun χ ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm (χ - χ₀) ξ]
  constructor <;> intro h <;> linarith

end Supergradient

/-! ### 2. Separability, Weak Duality, Concavity, and Distributed Supergradients -/

section DualityAndConcavity

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
  {X : ι → Type*}

/-- If every block Lagrangian `localLagrangian (f i) (g i) · lam` is bounded below on `S i`, then
the global Lagrangian `lagrangian f g b · lam` is bounded below on `Set.pi Set.univ S`. -/
theorem bddBelow_lagrangian_of_forall_bddBelow
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)} {lam : H}
    (hBdd : ∀ i, BddBelow ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i)) :
    BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S) := by
  choose m hm using hBdd
  refine ⟨(∑ i, m i) - ⟪lam, b⟫_ℝ, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [lagrangian_apply]
  refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  exact hm i ⟨x i, hx i (Set.mem_univ i), rfl⟩

/-- Blockwise separability of the global Lagrange dual function when each `S i` is nonempty and
each local Lagrangian is bounded below on `S i`. -/
theorem dualFun_eq_sum_localDualFun_sub
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)} {lam : H}
    (hS : ∀ i, (S i).Nonempty)
    (hBdd : ∀ i, BddBelow ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i)) :
    dualFun f g b S lam = (∑ i, localDualFun f g S i lam) - ⟪lam, b⟫_ℝ := by
  have hPiNe : (Set.pi Set.univ S).Nonempty := by
    choose x₀ hx₀ using hS
    exact ⟨x₀, fun i _ ↦ hx₀ i⟩
  have hBddGlob := bddBelow_lagrangian_of_forall_bddBelow (b := b) hBdd
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hChoice : ∀ i, ∃ x_i ∈ S i,
        localLagrangian (f i) (g i) x_i lam < localDualFun f g S i lam + δ := by
      intro i
      obtain ⟨_, ⟨x_i, hx_i, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt ((hS i).image _) (lt_add_of_pos_right _ hδ)
      exact ⟨x_i, hx_i, hlt⟩
    choose x hxMem hxLt using hChoice
    have hxPi : x ∈ Set.pi Set.univ S := fun i _ ↦ hxMem i
    have hInfLe : dualFun f g b S lam ≤ lagrangian f g b x lam :=
      csInf_le hBddGlob ⟨x, hxPi, rfl⟩
    have hSumLe : ∑ i, localLagrangian (f i) (g i) (x i) lam ≤
        ∑ i, (localDualFun f g S i lam + δ) :=
      Finset.sum_le_sum fun i _ ↦ (hxLt i).le
    have hCardδ : ∑ _i : ι, δ ≤ ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
      calc
        (Fintype.card ι : ℝ) * (ε / ((Fintype.card ι : ℝ) + 1))
            = ε * ((Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + 1)) := by ring
        _ ≤ ε * 1 := by
          gcongr
          exact (div_le_one hpos).2 (by linarith)
        _ = ε := mul_one ε
    rw [lagrangian_apply] at hInfLe
    rw [Finset.sum_add_distrib] at hSumLe
    linarith
  · refine le_csInf (hPiNe.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [lagrangian_apply]
    refine sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ ?_) _
    exact csInf_le (hBdd i) ⟨x i, hx i (Set.mem_univ i), rfl⟩

/-- Weak duality at a single primal-feasible point `x ∈ coupledFeasibleSet g b S`, guarded by
boundedness below of the global Lagrangian on `Set.pi Set.univ S`. -/
theorem dualFun_le_sum_of_feasible
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)} {lam : H}
    (hBdd : BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S))
    {x : ∀ i, X i} (hx : x ∈ coupledFeasibleSet g b S) :
    dualFun f g b S lam ≤ ∑ i, f i (x i) := by
  have hxPi : x ∈ Set.pi Set.univ S := fun i _ ↦ (mem_coupledFeasibleSet_iff.mp hx).1 i
  have hxEq : ∑ i, g i (x i) = b := (mem_coupledFeasibleSet_iff.mp hx).2
  have hLe := csInf_le hBdd ⟨x, hxPi, rfl⟩
  dsimp only at hLe
  rw [lagrangian_eq_sum_add_inner_sub, hxEq, sub_self, inner_zero_right, add_zero] at hLe
  exact hLe

/-- Weak duality against the primal infimal value over a nonempty `coupledFeasibleSet g b S`,
guarded by boundedness below of the global Lagrangian on `Set.pi Set.univ S`. -/
theorem dualFun_le_sInf_primal
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)} {lam : H}
    (hBdd : BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S))
    (hFeas : (coupledFeasibleSet g b S).Nonempty) :
    dualFun f g b S lam ≤ sInf ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S) := by
  refine le_csInf (hFeas.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact dualFun_le_sum_of_feasible hBdd hx

/-- Concavity of the global Lagrange dual function `dualFun f g b S` on any convex domain `Ω ⊆ H`
where the global Lagrangian is bounded below on `Set.pi Set.univ S`, provided every `S i` is
nonempty. -/
theorem concaveOn_dualFun
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)}
    (hS : ∀ i, (S i).Nonempty) {Ω : Set H} (hΩ : Convex ℝ Ω)
    (hBdd : ∀ lam ∈ Ω, BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S)) :
    ConcaveOn ℝ Ω (dualFun f g b S) := by
  have hPiNe : (Set.pi Set.univ S).Nonempty := by
    choose x₀ hx₀ using hS
    exact ⟨x₀, fun i _ ↦ hx₀ i⟩
  refine ⟨hΩ, fun lam₁ h₁ lam₂ h₂ a c ha hc hac ↦ ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf (hPiNe.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hLe₁ : dualFun f g b S lam₁ ≤ lagrangian f g b x lam₁ :=
    csInf_le (hBdd lam₁ h₁) ⟨x, hx, rfl⟩
  have hLe₂ : dualFun f g b S lam₂ ≤ lagrangian f g b x lam₂ :=
    csInf_le (hBdd lam₂ h₂) ⟨x, hx, rfl⟩
  have hAff :
      lagrangian f g b x (a • lam₁ + c • lam₂) =
        a * lagrangian f g b x lam₁ + c * lagrangian f g b x lam₂ := by
    rw [lagrangian_eq_sum_add_inner_sub, lagrangian_eq_sum_add_inner_sub,
      lagrangian_eq_sum_add_inner_sub, inner_add_left, real_inner_smul_left,
      real_inner_smul_left]
    have hF : (∑ i, f i (x i)) = a * (∑ i, f i (x i)) + c * (∑ i, f i (x i)) := by
      rw [← add_mul, hac, one_mul]
    calc
      (∑ i, f i (x i)) +
          (a * ⟪lam₁, (∑ i, g i (x i)) - b⟫_ℝ + c * ⟪lam₂, (∑ i, g i (x i)) - b⟫_ℝ)
          = (a * (∑ i, f i (x i)) + c * (∑ i, f i (x i))) +
              (a * ⟪lam₁, (∑ i, g i (x i)) - b⟫_ℝ + c * ⟪lam₂, (∑ i, g i (x i)) - b⟫_ℝ) := by
            rw [← hF]
      _ = a * ((∑ i, f i (x i)) + ⟪lam₁, (∑ i, g i (x i)) - b⟫_ℝ) +
            c * ((∑ i, f i (x i)) + ⟪lam₂, (∑ i, g i (x i)) - b⟫_ℝ) := by ring
  dsimp only
  rw [hAff]
  exact add_le_add (mul_le_mul_of_nonneg_left hLe₁ ha) (mul_le_mul_of_nonneg_left hLe₂ hc)

/-- Convexity of `-dualFun f g b S` on any convex domain `Ω ⊆ H` where the global Lagrangian is
bounded below on `Set.pi Set.univ S`, provided every `S i` is nonempty. -/
theorem convexOn_neg_dualFun
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)}
    (hS : ∀ i, (S i).Nonempty) {Ω : Set H} (hΩ : Convex ℝ Ω)
    (hBdd : ∀ lam ∈ Ω, BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S)) :
    ConvexOn ℝ Ω (fun lam ↦ -dualFun f g b S lam) :=
  (concaveOn_dualFun hS hΩ hBdd).neg

/-- Blockwise optimality implies global Lagrangian optimality on `Set.pi Set.univ S`. -/
theorem isMinOn_lagrangian_of_forall_isMinOn
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)}
    {xStar : ∀ i, X i} {lam0 : H}
    (hxStar : ∀ i, IsMinOn (fun x_i ↦ localLagrangian (f i) (g i) x_i lam0) (S i) (xStar i)) :
    IsMinOn (fun x ↦ lagrangian f g b x lam0) (Set.pi Set.univ S) xStar := by
  intro x hx
  simp only [lagrangian_apply]
  exact sub_le_sub_right (Finset.sum_le_sum fun i _ ↦ hxStar i (hx i (Set.mem_univ i))) _

/-- Evaluation of the dual function at `lam0` from blockwise minimizers `xStar i ∈ S i`. -/
theorem dualFun_eq_of_forall_isMinOn
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)}
    {xStar : ∀ i, X i} {lam0 : H}
    (hxMem : ∀ i, xStar i ∈ S i)
    (hxStar : ∀ i, IsMinOn (fun x_i ↦ localLagrangian (f i) (g i) x_i lam0) (S i) (xStar i)) :
    dualFun f g b S lam0 = (∑ i, localLagrangian (f i) (g i) (xStar i) lam0) - ⟪lam0, b⟫_ℝ := by
  have hMin := isMinOn_lagrangian_of_forall_isMinOn (f := f) (g := g) (b := b) hxStar
  have hxPi : xStar ∈ Set.pi Set.univ S := fun i _ ↦ hxMem i
  refine le_antisymm ?_ ?_
  · have hBdd : BddBelow ((fun x ↦ lagrangian f g b x lam0) '' Set.pi Set.univ S) :=
      ⟨lagrangian f g b xStar lam0, by rintro _ ⟨x, hx, rfl⟩; exact hMin hx⟩
    exact csInf_le hBdd ⟨xStar, hxPi, rfl⟩
  · refine le_csInf ⟨lagrangian f g b xStar lam0, xStar, hxPi, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hMin hx

/-- Distributed supergradient theorem: if each `xStar i ∈ S i` minimizes the local Lagrangian at
`lam0`, and the global Lagrangian is bounded below on `Set.pi Set.univ S` for all `lam : H`, then
the coupling residual `(∑ i, g i (xStar i)) - b` is a supergradient of `dualFun f g b S` at
`lam0`. -/
theorem isSupergradient_dualFun_of_isMinOn
    {f : ∀ i, X i → ℝ} {g : ∀ i, X i → H} {b : H} {S : ∀ i, Set (X i)}
    {xStar : ∀ i, X i} {lam0 : H}
    (hxMem : ∀ i, xStar i ∈ S i)
    (hxStar : ∀ i, IsMinOn (fun x_i ↦ localLagrangian (f i) (g i) x_i lam0) (S i) (xStar i))
    (hBdd : ∀ lam, BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S)) :
    IsSupergradient (dualFun f g b S) lam0 ((∑ i, g i (xStar i)) - b) := by
  intro lam
  have hxPi : xStar ∈ Set.pi Set.univ S := fun i _ ↦ hxMem i
  have hLe : dualFun f g b S lam ≤ lagrangian f g b xStar lam :=
    csInf_le (hBdd lam) ⟨xStar, hxPi, rfl⟩
  have hEq0 : dualFun f g b S lam0 = lagrangian f g b xStar lam0 :=
    dualFun_eq_of_forall_isMinOn hxMem hxStar
  have hAff :
      lagrangian f g b xStar lam =
        lagrangian f g b xStar lam0 + ⟪(∑ i, g i (xStar i)) - b, lam - lam0⟫_ℝ := by
    rw [lagrangian_eq_sum_add_inner_sub, lagrangian_eq_sum_add_inner_sub]
    have hIn : ⟪lam, (∑ i, g i (xStar i)) - b⟫_ℝ =
        ⟪lam0, (∑ i, g i (xStar i)) - b⟫_ℝ + ⟪lam - lam0, (∑ i, g i (xStar i)) - b⟫_ℝ := by
      rw [← inner_add_left, add_sub_cancel]
    rw [hIn, real_inner_comm (lam - lam0)]
    ring
  linarith

end DualityAndConcavity

/-! ### 3. Supergradient Ascent Telescoping and Best-Iterate Rate -/

section SupergradientAscent

section Recurrence

variable {H : Type*} [Add H] [SMul ℝ H]

/-- Single supergradient ascent update `lam + α • s`. -/
def supergradientAscentStep (lam : H) (α : ℝ) (s : H) : H :=
  lam + α • s

lemma supergradientAscentStep_def (lam : H) (α : ℝ) (s : H) :
    supergradientAscentStep lam α s = lam + α • s := by rfl

@[grind =] lemma supergradientAscentStep_apply (lam : H) (α : ℝ) (s : H) :
    supergradientAscentStep lam α s = lam + α • s := by rfl

/-- Supergradient ascent sequence starting at `lam₀` with step sizes `α : ℕ → ℝ` and
directions `s : ℕ → H`. -/
def supergradientAscentSeq (lam₀ : H) (α : ℕ → ℝ) (s : ℕ → H) : ℕ → H
  | 0 => lam₀
  | t + 1 => supergradientAscentStep (supergradientAscentSeq lam₀ α s t) (α t) (s t)

lemma supergradientAscentSeq_def (lam₀ : H) (α : ℕ → ℝ) (s : ℕ → H) (t : ℕ) :
    supergradientAscentSeq lam₀ α s t = match t with
      | 0 => lam₀
      | k + 1 => supergradientAscentStep (supergradientAscentSeq lam₀ α s k) (α k) (s k) := by
  cases t <;> rfl

@[simp, grind =] lemma supergradientAscentSeq_zero (lam₀ : H) (α : ℕ → ℝ) (s : ℕ → H) :
    supergradientAscentSeq lam₀ α s 0 = lam₀ := by rfl

@[simp, grind =] lemma supergradientAscentSeq_succ (lam₀ : H) (α : ℕ → ℝ) (s : ℕ → H) (t : ℕ) :
    supergradientAscentSeq lam₀ α s (t + 1) =
      supergradientAscentStep (supergradientAscentSeq lam₀ α s t) (α t) (s t) := by rfl

end Recurrence

/-- Diminishing step-size schedule `α₀ / Real.sqrt (t + 1)`. -/
noncomputable def sqrtDecayStep (α₀ : ℝ) (t : ℕ) : ℝ :=
  α₀ / Real.sqrt ((t : ℝ) + 1)

lemma sqrtDecayStep_def (α₀ : ℝ) (t : ℕ) :
    sqrtDecayStep α₀ t = α₀ / Real.sqrt ((t : ℝ) + 1) := by rfl

@[grind =] lemma sqrtDecayStep_apply (α₀ : ℝ) (t : ℕ) :
    sqrtDecayStep α₀ t = α₀ / Real.sqrt ((t : ℝ) + 1) := by rfl

section AscentConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-step squared distance inequality for supergradient ascent when `0 ≤ α` and `s` is a
supergradient of `φ` at `lam`. -/
theorem norm_supergradientAscentStep_sub_sq_le
    {φ : H → ℝ} {lam lamStar s : H} {α : ℝ}
    (hα : 0 ≤ α) (hSup : IsSupergradient φ lam s) :
    ‖supergradientAscentStep lam α s - lamStar‖ ^ 2 ≤
      ‖lam - lamStar‖ ^ 2 - 2 * α * (φ lamStar - φ lam) + α ^ 2 * ‖s‖ ^ 2 := by
  have hDiff : supergradientAscentStep lam α s - lamStar = (lam - lamStar) + α • s := by
    rw [supergradientAscentStep_apply, add_sub_right_comm]
  rw [hDiff, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right, real_inner_comm s (lam - lamStar)]
  have hGap : φ lamStar - φ lam ≤ ⟪s, lamStar - lam⟫_ℝ := by
    have h0 := hSup lamStar
    linarith
  have hNeg : -⟪s, lam - lamStar⟫_ℝ = ⟪s, lamStar - lam⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hMul : α * (φ lamStar - φ lam) ≤ - (α * ⟪s, lam - lamStar⟫_ℝ) := by
    rw [← mul_neg, hNeg]
    exact mul_le_mul_of_nonneg_left hGap hα
  linarith

private theorem norm_sq_add_two_mul_sum_step_sub_le
    {φ : H → ℝ} {lam₀ lamStar : H} {α : ℕ → ℝ} {s : ℕ → H}
    (hα : ∀ t, 0 ≤ α t)
    (hSup : ∀ t, IsSupergradient φ (supergradientAscentSeq lam₀ α s t) (s t))
    (T : ℕ) :
    ‖supergradientAscentSeq lam₀ α s T - lamStar‖ ^ 2 +
      2 * ∑ t ∈ Finset.range T, α t * (φ lamStar - φ (supergradientAscentSeq lam₀ α s t)) ≤
        ‖lam₀ - lamStar‖ ^ 2 + ∑ t ∈ Finset.range T, α t ^ 2 * ‖s t‖ ^ 2 := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, supergradientAscentSeq_succ]
    have hStep := norm_supergradientAscentStep_sub_sq_le (lamStar := lamStar) (hα T) (hSup T)
    linarith

/-- Telescoping dual-gap sum bound for supergradient ascent over `T` steps. -/
theorem two_mul_sum_step_sub_dualFun_le
    {φ : H → ℝ} {lam₀ lamStar : H} {α : ℕ → ℝ} {s : ℕ → H}
    (hα : ∀ t, 0 ≤ α t)
    (hSup : ∀ t, IsSupergradient φ (supergradientAscentSeq lam₀ α s t) (s t))
    (T : ℕ) :
    2 * ∑ t ∈ Finset.range T, α t * (φ lamStar - φ (supergradientAscentSeq lam₀ α s t)) ≤
      ‖lam₀ - lamStar‖ ^ 2 + ∑ t ∈ Finset.range T, α t ^ 2 * ‖s t‖ ^ 2 := by
  have hTel := norm_sq_add_two_mul_sum_step_sub_le (lamStar := lamStar) hα hSup T
  have hSq : 0 ≤ ‖supergradientAscentSeq lam₀ α s T - lamStar‖ ^ 2 := sq_nonneg _
  linarith

/-- Harmonic-sum logarithmic upper bound `∑ t ∈ Finset.range T, 1 / (t + 1) ≤ 1 + Real.log T` for
all `T ≥ 1`. -/
theorem sum_inv_succ_le_one_add_log {T : ℕ} (hT : 1 ≤ T) :
    ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log (T : ℝ) := by
  have hEqIcc :
      ∑ t ∈ Finset.range T, (1 : ℝ) / ((t : ℝ) + 1) = ∑ d ∈ Finset.Icc 1 T, (d : ℝ)⁻¹ := by
    simp_rw [one_div]
    rw [Finset.range_eq_Ico]
    have hShift := Finset.sum_Ico_add' (fun d : ℕ ↦ (d : ℝ)⁻¹) 0 T 1
    simpa [Nat.cast_add, Nat.cast_one, Finset.Ico_add_one_right_eq_Icc] using hShift
  rw [hEqIcc, ← Finset.sum_erase_add (Finset.Icc 1 T) _ (Finset.left_mem_Icc.mpr hT),
    add_comm, Nat.cast_one, inv_one]
  gcongr
  rw [Finset.Icc_erase_left]
  calc
    ∑ d ∈ Finset.Ico 2 (T + 1), (d : ℝ)⁻¹
        = ∑ d ∈ Finset.Ico 2 (T + 1), (((d + 1 : ℕ) : ℝ) - 1)⁻¹ := by
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    _ ≤ ∫ x in (2 : ℝ)..((T + 1 : ℕ) : ℝ), (x - 1)⁻¹ := by
          exact @AntitoneOn.sum_le_integral_Ico 2 (T + 1) (fun x : ℝ ↦ (x - 1)⁻¹)
            (by omega) (sub_inv_antitoneOn_Icc_right (by norm_num))
    _ = ∫ x in (1 : ℝ)..(T : ℝ), x⁻¹ := by
          rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x⁻¹) 1]
          norm_num [Nat.cast_add, Nat.cast_one]
    _ = Real.log (T : ℝ) := by
          rw [integral_inv_of_pos (by norm_num) (by positivity), div_one]

/-- Best-iterate convergence rate under the diminishing `α₀ / Real.sqrt (t + 1)` step-size
schedule: for every horizon `T ≥ 1`, some iterate `t < T` satisfies the `O((1 + log T) / sqrt T)`
dual-gap bound. -/
theorem exists_lt_dual_gap_le_of_sqrtDecayStep
    {φ : H → ℝ} {lam₀ lamStar : H} {α₀ G : ℝ} {s : ℕ → H}
    (hα₀ : 0 < α₀)
    (hSup : ∀ t, IsSupergradient φ (supergradientAscentSeq lam₀ (sqrtDecayStep α₀) s t) (s t))
    (hBound : ∀ t, ‖s t‖ ≤ G)
    (hMax : ∀ t, φ (supergradientAscentSeq lam₀ (sqrtDecayStep α₀) s t) ≤ φ lamStar)
    {T : ℕ} (hT : 1 ≤ T) :
    ∃ t < T,
      φ lamStar - φ (supergradientAscentSeq lam₀ (sqrtDecayStep α₀) s t) ≤
        (‖lam₀ - lamStar‖ ^ 2 +
            α₀ ^ 2 * G ^ 2 * ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1)) /
          (2 * α₀ * Real.sqrt (T : ℝ)) := by
  let lam := supergradientAscentSeq lam₀ (sqrtDecayStep α₀) s
  have hNe : (Finset.range T).Nonempty := ⟨0, Finset.mem_range.mpr hT⟩
  obtain ⟨tStar, htStarMem, htStarMin⟩ :=
    Finset.exists_min_image (Finset.range T) (fun t ↦ φ lamStar - φ (lam t)) hNe
  refine ⟨tStar, Finset.mem_range.mp htStarMem, ?_⟩
  let Δ : ℝ := φ lamStar - φ (lam tStar)
  have hΔnonneg : 0 ≤ Δ := sub_nonneg.mpr (hMax tStar)
  have hαNonneg : ∀ t, 0 ≤ sqrtDecayStep α₀ t := fun t ↦
    div_nonneg hα₀.le (Real.sqrt_nonneg _)
  have hSqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hSumStep :
      (T : ℝ) * (α₀ / Real.sqrt (T : ℝ)) * Δ ≤
        ∑ t ∈ Finset.range T, sqrtDecayStep α₀ t * (φ lamStar - φ (lam t)) := by
    have hTerm : ∀ t ∈ Finset.range T,
        (α₀ / Real.sqrt (T : ℝ)) * Δ ≤ sqrtDecayStep α₀ t * (φ lamStar - φ (lam t)) := by
      intro t ht
      have htLt : t < T := Finset.mem_range.mp ht
      have hSqrtLe : Real.sqrt ((t : ℝ) + 1) ≤ Real.sqrt (T : ℝ) := by
        apply Real.sqrt_le_sqrt
        exact_mod_cast (by omega : t + 1 ≤ T)
      have hSqrtPos : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hAlphaGe : α₀ / Real.sqrt (T : ℝ) ≤ sqrtDecayStep α₀ t :=
        div_le_div_of_nonneg_left hα₀.le hSqrtPos hSqrtLe
      calc
        (α₀ / Real.sqrt (T : ℝ)) * Δ
            ≤ sqrtDecayStep α₀ t * Δ := mul_le_mul_of_nonneg_right hAlphaGe hΔnonneg
        _ ≤ sqrtDecayStep α₀ t * (φ lamStar - φ (lam t)) :=
            mul_le_mul_of_nonneg_left (htStarMin t ht) (hαNonneg t)
    calc
      (T : ℝ) * (α₀ / Real.sqrt (T : ℝ)) * Δ
          = ∑ _t ∈ Finset.range T, (α₀ / Real.sqrt (T : ℝ)) * Δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ∑ t ∈ Finset.range T, sqrtDecayStep α₀ t * (φ lamStar - φ (lam t)) :=
            Finset.sum_le_sum hTerm
  have hTel := two_mul_sum_step_sub_dualFun_le (lamStar := lamStar) hαNonneg hSup T
  have hStepSqBound :
      ∑ t ∈ Finset.range T, (sqrtDecayStep α₀ t) ^ 2 * ‖s t‖ ^ 2 ≤
        α₀ ^ 2 * G ^ 2 * ∑ k ∈ Finset.range T, (1 : ℝ) / ((k : ℝ) + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hNormSq : ‖s t‖ ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hBound t) 2
    have hSqrtSq : (Real.sqrt ((t : ℝ) + 1)) ^ 2 = (t : ℝ) + 1 :=
      Real.sq_sqrt (by positivity)
    rw [sqrtDecayStep_apply, div_pow, hSqrtSq]
    have hEq : α₀ ^ 2 * G ^ 2 * ((1 : ℝ) / ((t : ℝ) + 1)) =
        (α₀ ^ 2 / ((t : ℝ) + 1)) * G ^ 2 := by ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hNormSq (div_nonneg (sq_nonneg _) (by positivity))
  have hTmul : (T : ℝ) / Real.sqrt (T : ℝ) = Real.sqrt (T : ℝ) := by
    rw [div_eq_iff hSqrtT.ne', ← sq, Real.sq_sqrt (Nat.cast_nonneg T)]
  have hLhsEq : 2 * ((T : ℝ) * (α₀ / Real.sqrt (T : ℝ)) * Δ) =
      (2 * α₀ * Real.sqrt (T : ℝ)) * Δ := by
    calc
      2 * ((T : ℝ) * (α₀ / Real.sqrt (T : ℝ)) * Δ)
          = 2 * α₀ * ((T : ℝ) / Real.sqrt (T : ℝ)) * Δ := by ring
      _ = (2 * α₀ * Real.sqrt (T : ℝ)) * Δ := by rw [hTmul]
  have hDenPos : 0 < 2 * α₀ * Real.sqrt (T : ℝ) := by positivity
  rw [le_div_iff₀ hDenPos, mul_comm Δ]
  change (2 * α₀ * Real.sqrt (T : ℝ)) * Δ ≤ _
  linarith [hSumStep, hTel, hStepSqBound]

end AscentConvergence

end SupergradientAscent

/-! ### 4. Graph Consensus and Path-Topology Difference Matrix -/

section Consensus

/-- On a connected simple graph, equality across all edges is equivalent to being constant on
all vertices. -/
theorem connected_consensus_iff_const {ι V : Type*} {G : SimpleGraph ι} (hG : G.Connected)
    (m : ι → V) :
    (∀ u v, G.Adj u v → m u = m v) ↔ ∀ u v, m u = m v := by
  refine ⟨fun hAdj u v ↦ ?_, fun hConst u v _ ↦ hConst u v⟩
  obtain ⟨w⟩ := hG u v
  induction w with
  | nil => rfl
  | cons hEdge _ ih => exact (hAdj _ _ hEdge).trans ih

/-- Discrete path-topology forward difference `(m r - m (r + 1))` for `r : Fin (N - 1)`. -/
def pathConsensusDiff {V : Type*} [Sub V] (N : ℕ) (m : Fin N → V) (r : Fin (N - 1)) : V :=
  m ⟨r.val, by omega⟩ - m ⟨r.val + 1, by omega⟩

lemma pathConsensusDiff_def {V : Type*} [Sub V] (N : ℕ) (m : Fin N → V) (r : Fin (N - 1)) :
    pathConsensusDiff N m r = m ⟨r.val, by omega⟩ - m ⟨r.val + 1, by omega⟩ := by rfl

@[grind =] lemma pathConsensusDiff_apply {V : Type*} [Sub V] (N : ℕ) (m : Fin N → V)
    (r : Fin (N - 1)) :
    pathConsensusDiff N m r = m ⟨r.val, by omega⟩ - m ⟨r.val + 1, by omega⟩ := by rfl

private theorem path_eq_add_of_diff_zero {V : Type*} [AddGroup V] (N : ℕ) {m : Fin N → V}
    (h : pathConsensusDiff N m = 0) :
    ∀ k a : ℕ, (ha : a + k < N) → m ⟨a, by omega⟩ = m ⟨a + k, ha⟩ := by
  intro k
  induction k with
  | zero => intro a ha; rfl
  | succ k ih =>
    intro a ha
    have ha1 : a + k < N := by omega
    have hr : a + k < N - 1 := by omega
    have hDiff : pathConsensusDiff N m ⟨a + k, hr⟩ = 0 := congrFun h ⟨a + k, hr⟩
    rw [pathConsensusDiff_apply, sub_eq_zero] at hDiff
    exact (ih a ha1).trans hDiff

/-- Vanishing of `pathConsensusDiff N m` is equivalent to global consensus `∀ i j, m i = m j`. -/
theorem pathConsensusDiff_eq_zero_iff {V : Type*} [AddGroup V] (N : ℕ) (m : Fin N → V) :
    pathConsensusDiff N m = 0 ↔ ∀ i j : Fin N, m i = m j := by
  refine ⟨fun h i j ↦ ?_, fun hConst ↦ ?_⟩
  · by_cases hij : i.val ≤ j.val
    · have hEq := path_eq_add_of_diff_zero N h (j.val - i.val) i.val (by omega)
      have hj : (⟨i.val + (j.val - i.val), by omega⟩ : Fin N) = j := Fin.ext (by simp; omega)
      simpa [hj] using hEq
    · have hEq := path_eq_add_of_diff_zero N h (i.val - j.val) j.val (by omega)
      have hi : (⟨j.val + (i.val - j.val), by omega⟩ : Fin N) = i := Fin.ext (by simp; omega)
      exact (by simpa [hi] using hEq : m j = m i).symm
  · ext r
    simp [pathConsensusDiff_apply, hConst ⟨r.val, by omega⟩ ⟨r.val + 1, by omega⟩]

/-- Bidiagonal path-consensus block column `A_i` of size `(Fin (N - 1) × M) × M` with `+I_M` in
row block `i` (when `i < N - 1`) and `-I_M` in row block `i - 1` (when `i > 0`). -/
def pathConsensusBlock (N : ℕ) (M : Type*) [DecidableEq M] (i : Fin N) :
    Matrix (Fin (N - 1) × M) M ℝ :=
  Matrix.of fun (r, p) q ↦
    if p = q then
      if (r : ℕ) = (i : ℕ) then 1
      else if (r : ℕ) + 1 = (i : ℕ) then -1
      else 0
    else 0

lemma pathConsensusBlock_def (N : ℕ) (M : Type*) [DecidableEq M] (i : Fin N) :
    pathConsensusBlock N M i =
      Matrix.of fun (r, p) q ↦
        if p = q then
          if (r : ℕ) = (i : ℕ) then 1
          else if (r : ℕ) + 1 = (i : ℕ) then -1
          else 0
        else 0 := by rfl

@[grind =] lemma pathConsensusBlock_apply (N : ℕ) (M : Type*) [DecidableEq M]
    (i : Fin N) (r : Fin (N - 1)) (p q : M) :
    pathConsensusBlock N M i (r, p) q =
      if p = q then
        if (r : ℕ) = (i : ℕ) then 1
        else if (r : ℕ) + 1 = (i : ℕ) then -1
        else 0
      else 0 := by rfl

/-- Multiplying the block columns `pathConsensusBlock N M i` by `m i` and summing over `i`
recovers the path-topology difference operator `pathConsensusDiff N m`. -/
theorem sum_pathConsensusBlock_mulVec_eq (N : ℕ) {M : Type*} [Fintype M] [DecidableEq M]
    (m : Fin N → M → ℝ) :
    ∑ i : Fin N, pathConsensusBlock N M i *ᵥ m i = fun rp ↦ pathConsensusDiff N m rp.1 rp.2 := by
  ext ⟨r, p⟩
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, pathConsensusBlock_apply]
  have hInner : ∀ i : Fin N,
      (∑ q : M,
        (if p = q then
          if (r : ℕ) = (i : ℕ) then (1 : ℝ)
          else if (r : ℕ) + 1 = (i : ℕ) then -1
          else 0
        else 0) * m i q) =
        (if (r : ℕ) = (i : ℕ) then (1 : ℝ)
        else if (r : ℕ) + 1 = (i : ℕ) then -1
        else 0) * m i p := by
    intro i
    simp [ite_mul, Finset.sum_ite_eq, Finset.mem_univ]
  simp_rw [hInner]
  let i₀ : Fin N := ⟨r.val, by omega⟩
  let i₁ : Fin N := ⟨r.val + 1, by omega⟩
  have hNe : i₀ ≠ i₁ := by
    intro hEq
    have hVal := congrArg Fin.val hEq
    simp [i₀, i₁] at hVal
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hNe.symm, Finset.mem_univ i₁⟩)]
  have hZero :
      ∑ i ∈ (Finset.univ.erase i₀).erase i₁,
        (if (r : ℕ) = (i : ℕ) then (1 : ℝ)
        else if (r : ℕ) + 1 = (i : ℕ) then -1
        else 0) * m i p = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    have hi0 : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    have hNe0 : (r : ℕ) ≠ (i : ℕ) := fun hEq ↦ hi0 (Fin.ext hEq.symm)
    have hNe1 : (r : ℕ) + 1 ≠ (i : ℕ) := fun hEq ↦ hi1 (Fin.ext hEq.symm)
    simp [hNe0, hNe1]
  rw [hZero, add_zero]
  simp [i₀, i₁, pathConsensusDiff_apply]
  ring

/-- Global consensus on the path topology characterized by the linear kernel condition
`∑ i, pathConsensusBlock N M i *ᵥ m i = 0`. -/
theorem sum_pathConsensusBlock_mulVec_eq_zero_iff (N : ℕ) {M : Type*} [Fintype M] [DecidableEq M]
    (m : Fin N → M → ℝ) :
    (∑ i : Fin N, pathConsensusBlock N M i *ᵥ m i = 0) ↔ ∀ i j : Fin N, m i = m j := by
  rw [sum_pathConsensusBlock_mulVec_eq, ← pathConsensusDiff_eq_zero_iff N m]
  simp only [funext_iff, Prod.forall, Pi.zero_apply]

end Consensus

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-zero duality gap witness for a discrete two-block coupling program on `S₀ = S₁ = {0, 1}`
with `f₀ x = 0`, `f₁ x = x`, and coupling `2 x₀ - x₁ = 1`: the unique primal-feasible point is
`(1, 1)` with primal value `1`, while `dualFun f g b S lam = min 0 (2 * lam) + min 0 (1 - lam) -
lam ≤ 0 < 1` for every `lam : ℝ`. -/
theorem exists_dualFun_strict_gap_fin_two :
    let S : ∀ _ : Fin 2, Set ℝ := fun _ ↦ ({0, 1} : Set ℝ)
    let f : ∀ _ : Fin 2, ℝ → ℝ := fun i x ↦ if i = 0 then 0 else x
    let g : ∀ _ : Fin 2, ℝ → ℝ := fun i x ↦ if i = 0 then 2 * x else -x
    let b : ℝ := 1
    coupledFeasibleSet g b S = {fun _ ↦ 1} ∧
      sInf ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S) = 1 ∧
      (∀ lam : ℝ, BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S)) ∧
      (∀ lam : ℝ, dualFun f g b S lam = min 0 (2 * lam) + min 0 (1 - lam) - lam) ∧
      (∀ lam : ℝ, dualFun f g b S lam ≤ 0 ∧
        dualFun f g b S lam < sInf ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S)) := by
  intro S f g b
  have hFeas : coupledFeasibleSet g b S = {fun _ ↦ (1 : ℝ)} := by
    ext x
    rw [mem_coupledFeasibleSet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hxS, hSum⟩
      have hx0 : x 0 = 0 ∨ x 0 = 1 := by simpa [S] using hxS 0
      have hx1 : x 1 = 0 ∨ x 1 = 1 := by simpa [S] using hxS 1
      simp only [Fin.sum_univ_two, g, b] at hSum
      norm_num at hSum
      have hBoth : x 0 = 1 ∧ x 1 = 1 := by
        rcases hx0 with hx0 | hx0 <;> rcases hx1 with hx1 | hx1 <;>
          simp only [hx0, hx1] at hSum <;> norm_num at hSum; exact ⟨hx0, hx1⟩
      ext i
      fin_cases i <;> simp [hBoth.1, hBoth.2]
    · rintro rfl
      refine ⟨fun _ ↦ by simp [S], ?_⟩
      simp [Fin.sum_univ_two, g, b]
      norm_num
  have hPrimal : sInf ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S) = 1 := by
    rw [hFeas, Set.image_singleton, csInf_singleton]
    simp [Fin.sum_univ_two, f]
  have hS : ∀ i, (S i).Nonempty := fun _ ↦ ⟨0, by simp [S]⟩
  have hLoc0 : ∀ lam : ℝ,
      localDualFun f g S 0 lam = min 0 (2 * lam) ∧
        BddBelow ((fun x_i ↦ localLagrangian (f 0) (g 0) x_i lam) '' S 0) := by
    intro lam
    have hImg :
        (fun x_i ↦ localLagrangian (f 0) (g 0) x_i lam) '' S 0 = {0, 2 * lam} := by
      ext y
      simp only [S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        localLagrangian_apply, f, g, ite_true, RCLike.inner_apply, conj_trivial]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · left; ring
        · right; ring
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by ring⟩
        · exact ⟨1, Or.inr rfl, by ring⟩
    have hBdd0 : BddBelow ((fun x_i ↦ localLagrangian (f 0) (g 0) x_i lam) '' S 0) := by
      rw [hImg]
      refine ⟨min 0 (2 * lam), ?_⟩
      rintro _ (rfl | rfl)
      · exact min_le_left _ _
      · exact min_le_right _ _
    refine ⟨?_, hBdd0⟩
    rw [localDualFun_apply, hImg, sInf_pair]
  have hLoc1 : ∀ lam : ℝ,
      localDualFun f g S 1 lam = min 0 (1 - lam) ∧
        BddBelow ((fun x_i ↦ localLagrangian (f 1) (g 1) x_i lam) '' S 1) := by
    intro lam
    have hImg :
        (fun x_i ↦ localLagrangian (f 1) (g 1) x_i lam) '' S 1 = {0, 1 - lam} := by
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      ext y
      simp only [S, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        localLagrangian_apply, f, g, h10, ite_false, RCLike.inner_apply, conj_trivial]
      constructor
      · rintro ⟨x, rfl | rfl, rfl⟩
        · left; ring
        · right; ring
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by ring⟩
        · exact ⟨1, Or.inr rfl, by ring⟩
    have hBdd1 : BddBelow ((fun x_i ↦ localLagrangian (f 1) (g 1) x_i lam) '' S 1) := by
      rw [hImg]
      refine ⟨min 0 (1 - lam), ?_⟩
      rintro _ (rfl | rfl)
      · exact min_le_left _ _
      · exact min_le_right _ _
    refine ⟨?_, hBdd1⟩
    rw [localDualFun_apply, hImg, sInf_pair]
  have hBddAll : ∀ lam : ℝ, BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S) := by
    intro lam
    refine bddBelow_lagrangian_of_forall_bddBelow fun i ↦ ?_
    fin_cases i
    · exact (hLoc0 lam).2
    · exact (hLoc1 lam).2
  have hDualFormula :
      ∀ lam : ℝ, dualFun f g b S lam = min 0 (2 * lam) + min 0 (1 - lam) - lam := by
    intro lam
    have hLocBdd : ∀ i, BddBelow ((fun x_i ↦ localLagrangian (f i) (g i) x_i lam) '' S i) := by
      intro i
      fin_cases i
      · exact (hLoc0 lam).2
      · exact (hLoc1 lam).2
    rw [dualFun_eq_sum_localDualFun_sub hS hLocBdd, Fin.sum_univ_two, (hLoc0 lam).1,
      (hLoc1 lam).1]
    simp [b, RCLike.inner_apply]
  refine ⟨hFeas, hPrimal, hBddAll, hDualFormula, fun lam ↦ ?_⟩
  rw [hDualFormula lam, hPrimal]
  have hNonpos : min 0 (2 * lam) + min 0 (1 - lam) - lam ≤ 0 := by
    by_cases hLam : lam ≤ 0
    · linarith [min_le_right (0 : ℝ) (2 * lam), min_le_left (0 : ℝ) (1 - lam)]
    · linarith [min_le_left (0 : ℝ) (2 * lam), min_le_left (0 : ℝ) (1 - lam)]
  exact ⟨hNonpos, by linarith⟩

/-- Unbounded-below dual witness without coercivity: on a single-block linear program `S₀ = ℝ`,
`f₀ x = 0`, `g₀ x = x`, `b = 0`, the primal optimal value is `0`, yet at `lam = 1` the Lagrangian
is unbounded below on `Set.pi Set.univ S`. -/
private theorem exists_dualFun_unbounded_below_witness :
    let S : ∀ _ : Fin 1, Set ℝ := fun _ ↦ Set.univ
    let f : ∀ _ : Fin 1, ℝ → ℝ := fun _ _ ↦ 0
    let g : ∀ _ : Fin 1, ℝ → ℝ := fun _ x ↦ x
    let b : ℝ := 0
    (coupledFeasibleSet g b S).Nonempty ∧
      sInf ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S) = 0 ∧
      ∃ lam : ℝ, ¬ BddBelow ((fun x ↦ lagrangian f g b x lam) '' Set.pi Set.univ S) := by
  intro S f g b
  have hFeas : (coupledFeasibleSet g b S).Nonempty :=
    ⟨fun _ ↦ 0, mem_coupledFeasibleSet_iff.mpr ⟨fun _ ↦ Set.mem_univ _, by simp [g, b]⟩⟩
  have hPrimal : sInf ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S) = 0 := by
    have hImg : ((fun x ↦ ∑ i, f i (x i)) '' coupledFeasibleSet g b S) = {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_singleton_iff, f, Finset.sum_const_zero]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨fun _ ↦ 0, mem_coupledFeasibleSet_iff.mpr
          ⟨fun _ ↦ Set.mem_univ _, by simp [g, b]⟩, rfl⟩
    rw [hImg, csInf_singleton]
  refine ⟨hFeas, hPrimal, 1, ?_⟩
  rintro ⟨M, hM⟩
  have hMem : lagrangian f g b (fun _ ↦ M - 1) 1 ∈
      ((fun x ↦ lagrangian f g b x 1) '' Set.pi Set.univ S) :=
    ⟨fun _ ↦ M - 1, fun _ _ ↦ Set.mem_univ _, rfl⟩
  have hLe := hM hMem
  simp only [lagrangian_apply, Fin.sum_univ_one, localLagrangian_apply, f, g, b,
    RCLike.inner_apply, conj_trivial, zero_add, sub_zero, mul_one] at hLe
  linarith

/-- Disconnected-graph consensus counterexample: on the edgeless two-vertex graph `⊥`, neighbor
equality holds vacuously for a non-constant assignment `m`. -/
theorem exists_disconnected_consensus_failure :
    ∃ (G : SimpleGraph (Fin 2)) (m : Fin 2 → ℝ),
      ¬ G.Connected ∧ (∀ u v, G.Adj u v → m u = m v) ∧ ¬ (∀ u v, m u = m v) := by
  refine ⟨(⊥ : SimpleGraph (Fin 2)), fun i ↦ (i : ℝ), SimpleGraph.not_connected_bot, ?_, ?_⟩
  · intro u v hAdj
    simp at hAdj
  · intro hConst
    have h01 := hConst 0 1
    norm_num at h01

end Witnesses

end PaperLib.Optimization

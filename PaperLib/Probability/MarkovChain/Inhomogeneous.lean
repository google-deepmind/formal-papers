module

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.Analysis.PSeries
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Inhomogeneous Markov Chains, Time-Dependent Doeblin Annealing, and Boltzmann Stability

This module develops discrete-time inhomogeneous Markov chains on arbitrary measurable spaces
together with time-dependent Doeblin total-variation tracking bounds and Gibbs/Boltzmann
temperature-perturbation stability:

1. **Inhomogeneous trajectory laws and marginal recursion**: the Ionescu–Tulcea path measure
   `ProbabilityTheory.inhomMarkovChainLaw` and recursive marginal sequence
   `ProbabilityTheory.inhomMarginal`, together with the one-step Markov joint law
   `inhomMarkovChainLaw_map_pair_succ`, marginal identification `inhomMarkovChainLaw_map_eval`, and
   exact reduction to `TauCeti.Probability.markovChainLaw` for constant kernel sequences.
2. **Time-dependent Doeblin annealing ergodicity**: the one-step contraction and tracking
   recursion `tvDist_inhomMarginal_succ_le`, summable-drift convergence
   `tendsto_tvDist_inhomMarginal_of_summable`, and ratio-vanishing slow-annealing convergence
   `tendsto_tvDist_inhomMarginal_of_tendsto_div` covering non-summable equilibrium drift.
3. **Boltzmann/Gibbs temperature-perturbation Lipschitz bound**:
   `tvDist_normalizedDensityMeasure_exp_neg_le` and
   `tvDist_normalizedDensityMeasure_exp_neg_le_of_bounds`, bounding the total variation distance
   between normalized Gibbs measures at distinct inverse temperatures `β₁, β₂ ≥ 0` by
   `2 * |β₂ - β₁| * Δ`.
4. **Sharpness witnesses on `Bool`**: a positive alternating-target witness with diverging drift
   series (`exists_bool_tendsto_tvDist_inhomMarginal_not_summable_drift`) and a negative
   summable-minorization witness (`exists_bool_not_tendsto_tvDist_inhomMarginal_of_summable`).

## Main declarations

* `ProbabilityTheory.inhomMarkovStep`, `ProbabilityTheory.inhomMarkovStep_def`,
  `ProbabilityTheory.inhomMarkovStep_apply`, `ProbabilityTheory.inhomMarkovChainLaw`,
  `ProbabilityTheory.inhomMarkovChainLaw_def`, `ProbabilityTheory.inhomMarginal`,
  `ProbabilityTheory.inhomMarginal_zero`, `ProbabilityTheory.inhomMarginal_succ`,
  `ProbabilityTheory.inhomMarkovChainLaw_map_eval_zero`,
  `ProbabilityTheory.inhomMarkovChainLaw_map_pair_succ`,
  `ProbabilityTheory.inhomMarkovChainLaw_map_eval`,
  `ProbabilityTheory.inhomMarkovChainLaw_const`, `ProbabilityTheory.inhomMarginal_const`.
* `ProbabilityTheory.tvDist_inhomMarginal_sub_invariant_le`,
  `ProbabilityTheory.tvDist_inhomMarginal_succ_le`,
  `ProbabilityTheory.tendsto_tvDist_inhomMarginal_of_summable`,
  `ProbabilityTheory.tendsto_tvDist_inhomMarginal_of_tendsto_div`,
  `ProbabilityTheory.tendsto_tvDist_inhomMarginal_succ_of_tendsto_div`.
* `ProbabilityTheory.isProbabilityMeasure_normalizedDensityMeasure_exp_neg`,
  `ProbabilityTheory.tvDist_normalizedDensityMeasure_exp_neg_le`,
  `ProbabilityTheory.tvDist_normalizedDensityMeasure_exp_neg_le_of_bounds`.
* `ProbabilityTheory.exists_bool_tendsto_tvDist_inhomMarginal_not_summable_drift`,
  `ProbabilityTheory.exists_bool_not_tendsto_tvDist_inhomMarginal_of_summable`.

## References

* Helder Rojas, Nilton Rojas, Espinoza J. B., Luis Huamanchumo, *A simple algorithm for output
  range analysis for deep neural networks*, arXiv:2407.02700 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Inhomogeneous Trajectory Laws and Marginal Recursion -/

section InhomogeneousChain

variable {X : Type*} [MeasurableSpace X]

/-- One-step inhomogeneous Ionescu–Tulcea kernel pulling back `κ n` along evaluation at time `n`
on trajectories restricted to `Finset.Iic n`. -/
def inhomMarkovStep (κ : ℕ → Kernel X X) (n : ℕ) :
    Kernel ((_ : ↥(Finset.Iic n)) → X) X :=
  (κ n).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

/-- Definitional unfolding of `ProbabilityTheory.inhomMarkovStep`. -/
theorem inhomMarkovStep_def (κ : ℕ → Kernel X X) (n : ℕ) :
    inhomMarkovStep κ n =
      (κ n).comap (fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _) :=
  rfl

/-- Evaluation of `ProbabilityTheory.inhomMarkovStep` at a prefix trajectory `u`. -/
@[simp, grind =]
theorem inhomMarkovStep_apply (κ : ℕ → Kernel X X) (n : ℕ)
    (u : (_ : ↥(Finset.Iic n)) → X) :
    inhomMarkovStep κ n u = κ n (u ⟨n, Finset.mem_Iic.2 le_rfl⟩) :=
  Kernel.comap_apply (κ n) _ u

/-- Each `ProbabilityTheory.inhomMarkovStep` is a Markov kernel whenever `κ n` is. -/
instance instIsMarkovKernelInhomMarkovStep (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) : IsMarkovKernel (inhomMarkovStep κ n) :=
  inferInstanceAs (IsMarkovKernel ((κ n).comap _ _))

/-- The canonical Ionescu–Tulcea path law on `ℕ → X` of the time-inhomogeneous Markov chain
with initial distribution `μ₀` and time-indexed Markov transition kernels `κ : ℕ → Kernel X X`. -/
noncomputable def inhomMarkovChainLaw (μ₀ : Measure X) (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] : Measure (ℕ → X) :=
  Kernel.trajMeasure (X := fun _ ↦ X) μ₀ (inhomMarkovStep κ)

/-- Definitional unfolding of `ProbabilityTheory.inhomMarkovChainLaw`. -/
theorem inhomMarkovChainLaw_def (μ₀ : Measure X) (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] :
    inhomMarkovChainLaw μ₀ κ = Kernel.trajMeasure (X := fun _ ↦ X) μ₀ (inhomMarkovStep κ) :=
  rfl

/-- An s-finite initial law induces an s-finite inhomogeneous trajectory measure. -/
instance instSFiniteInhomMarkovChainLaw (μ₀ : Measure X) [SFinite μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] :
    SFinite (inhomMarkovChainLaw μ₀ κ) := by
  rw [inhomMarkovChainLaw_def]
  infer_instance

/-- A finite initial law induces a finite inhomogeneous trajectory measure. -/
instance instIsFiniteMeasureInhomMarkovChainLaw (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] :
    IsFiniteMeasure (inhomMarkovChainLaw μ₀ κ) := by
  rw [inhomMarkovChainLaw_def]
  infer_instance

/-- A probability initial law induces a probability inhomogeneous trajectory measure. -/
instance instIsProbabilityMeasureInhomMarkovChainLaw (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] :
    IsProbabilityMeasure (inhomMarkovChainLaw μ₀ κ) := by
  rw [inhomMarkovChainLaw_def]
  infer_instance

/-- The recursive time-`n` marginal measure `μ_n` defined by `μ_0 = μ₀` and
`μ_{n + 1} = κ n ∘ₘ μ_n`. -/
noncomputable def inhomMarginal (μ₀ : Measure X) (κ : ℕ → Kernel X X) : ℕ → Measure X
  | 0 => μ₀
  | n + 1 => κ n ∘ₘ inhomMarginal μ₀ κ n

/-- At time `0`, `ProbabilityTheory.inhomMarginal` equals the initial measure `μ₀`. -/
@[simp, grind =]
theorem inhomMarginal_zero (μ₀ : Measure X) (κ : ℕ → Kernel X X) :
    inhomMarginal μ₀ κ 0 = μ₀ :=
  rfl

/-- One-step recursion `inhomMarginal μ₀ κ (n + 1) = κ n ∘ₘ inhomMarginal μ₀ κ n`. -/
@[simp, grind =]
theorem inhomMarginal_succ (μ₀ : Measure X) (κ : ℕ → Kernel X X) (n : ℕ) :
    inhomMarginal μ₀ κ (n + 1) = κ n ∘ₘ inhomMarginal μ₀ κ n :=
  rfl

/-- An s-finite initial law yields s-finite inhomogeneous marginals for every Markov family `κ`. -/
instance instSFiniteInhomMarginal (μ₀ : Measure X) [SFinite μ₀] (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] (n : ℕ) : SFinite (inhomMarginal μ₀ κ n) := by
  induction n with
  | zero => exact ‹SFinite μ₀›
  | succ n ih => rw [inhomMarginal_succ]; infer_instance

/-- A finite initial law yields finite inhomogeneous marginals for every Markov family `κ`. -/
instance instIsFiniteMeasureInhomMarginal (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsFiniteMeasure (inhomMarginal μ₀ κ n) := by
  induction n with
  | zero => exact ‹IsFiniteMeasure μ₀›
  | succ n ih => rw [inhomMarginal_succ]; infer_instance

/-- A probability initial law yields probability inhomogeneous marginals for every Markov family
`κ`. -/
instance instIsProbabilityMeasureInhomMarginal (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsProbabilityMeasure (inhomMarginal μ₀ κ n) := by
  induction n with
  | zero => exact ‹IsProbabilityMeasure μ₀›
  | succ n ih => rw [inhomMarginal_succ]; infer_instance

private theorem inhomMarkovChainLaw_map_frestrictLe_zero (μ₀ : Measure X)
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] :
    (inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ X).symm := by
  rw [inhomMarkovChainLaw_def, Kernel.trajMeasure,
    Measure.map_comp _ _ (Preorder.measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]

/-- Pushing forward `ProbabilityTheory.inhomMarkovChainLaw μ₀ κ` along time `0` recovers `μ₀`. -/
@[simp]
theorem inhomMarkovChainLaw_map_eval_zero (μ₀ : Measure X) (κ : ℕ → Kernel X X)
    [∀ n, IsMarkovKernel (κ n)] :
    (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ ω 0) = μ₀ := by
  have hcomp : (fun ω : ℕ → X ↦ ω 0) =
      (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → X) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  have hid : (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → X) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ X).symm = id := by
    funext a
    simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ ω 0)
      = (inhomMarkovChainLaw μ₀ κ).map
          ((fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → X) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
            Preorder.frestrictLe 0) := by rw [hcomp]
    _ = ((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe 0)).map
          (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → X) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
        (Measure.map_map (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0)).symm
    _ = μ₀ := by
        rw [inhomMarkovChainLaw_map_frestrictLe_zero,
          Measure.map_map (by fun_prop) (MeasurableEquiv.measurable _), hid, Measure.map_id]

/-- **One-step inhomogeneous Markov joint law**: for an s-finite initial law `μ₀`, the pair
`(ω n, ω (n + 1))` under `inhomMarkovChainLaw μ₀ κ` has law
`((inhomMarkovChainLaw μ₀ κ).map fun ω ↦ ω n) ⊗ₘ κ n`. -/
theorem inhomMarkovChainLaw_map_pair_succ (μ₀ : Measure X) [SFinite μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ (ω n, ω (n + 1))) =
      ((inhomMarkovChainLaw μ₀ κ).map fun ω ↦ ω n) ⊗ₘ κ n := by
  let evalN : ((_ : ↥(Finset.Iic n)) → X) → X := fun u ↦ u ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have hevalN : Measurable evalN := measurable_pi_apply _
  have hmap : Measurable (Prod.map evalN (id : X → X)) := hevalN.prodMap measurable_id
  have hcomp_lhs : (fun ω : ℕ → X ↦ (ω n, ω (n + 1))) =
      Prod.map evalN (id : X → X) ∘ (fun ω : ℕ → X ↦ (Preorder.frestrictLe n ω, ω (n + 1))) :=
    rfl
  calc (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ (ω n, ω (n + 1)))
      = ((inhomMarkovChainLaw μ₀ κ).map
          (fun ω : ℕ → X ↦ (Preorder.frestrictLe n ω, ω (n + 1)))).map
          (Prod.map evalN (id : X → X)) := by
        rw [hcomp_lhs, Measure.map_map hmap (by fun_prop)]
    _ = (((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe n)) ⊗ₘ
          inhomMarkovStep κ n).map (Prod.map evalN (id : X → X)) := by
        rw [inhomMarkovChainLaw_def,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((inhomMarkovChainLaw μ₀ κ).map (Preorder.frestrictLe n)).map evalN ⊗ₘ κ n := by
        exact Measure.map_prodMap_compProd_comap _ (κ n) hevalN
    _ = ((inhomMarkovChainLaw μ₀ κ).map fun ω ↦ ω n) ⊗ₘ κ n := by
        rw [Measure.map_map hevalN (Preorder.measurable_frestrictLe n)]
        rfl

/-- One-step marginal recursion along `inhomMarkovChainLaw μ₀ κ`. -/
theorem inhomMarkovChainLaw_map_eval_succ (μ₀ : Measure X) [SFinite μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ ω (n + 1)) =
      κ n ∘ₘ ((inhomMarkovChainLaw μ₀ κ).map fun ω ↦ ω n) := by
  rw [← Measure.snd_compProd, ← inhomMarkovChainLaw_map_pair_succ, Measure.snd_map_prodMk₀]
  exacts [(measurable_pi_apply n).aemeasurable, (measurable_pi_apply (n + 1)).aemeasurable]

/-- **Time-`n` marginal identification**: for an s-finite initial law `μ₀`, the state at time `n`
under `ProbabilityTheory.inhomMarkovChainLaw μ₀ κ` has law
`ProbabilityTheory.inhomMarginal μ₀ κ n`. -/
@[simp]
theorem inhomMarkovChainLaw_map_eval (μ₀ : Measure X) [SFinite μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    (inhomMarkovChainLaw μ₀ κ).map (fun ω ↦ ω n) = inhomMarginal μ₀ κ n := by
  induction n with
  | zero => exact inhomMarkovChainLaw_map_eval_zero μ₀ κ
  | succ n ih =>
    rw [inhomMarkovChainLaw_map_eval_succ, ih, inhomMarginal_succ]

private theorem inhomMarkovChainLaw_const_of_isFinite (μ₀ : Measure X) [IsFiniteMeasure μ₀]
    (κ₀ : Kernel X X) [IsMarkovKernel κ₀] :
    inhomMarkovChainLaw μ₀ (fun _ ↦ κ₀) = TauCeti.Probability.markovChainLaw μ₀ κ₀ := by
  refine MeasureTheory.Measure.eq_markovChainLaw μ₀ κ₀ (inhomMarkovChainLaw_map_eval_zero _ _) ?_
  intro n
  let f : ((_ : ↥(Finset.Iic n)) → X) → Fin (n + 1) → X :=
    fun u i ↦ u ⟨i.val, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.isLt)⟩
  have hf : Measurable f := by fun_prop
  have hlast : Measurable fun w : Fin (n + 1) → X ↦ w (Fin.last n) :=
    measurable_pi_apply (Fin.last n)
  have hstep : inhomMarkovStep (fun _ ↦ κ₀) n =
      (κ₀.comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast).comap f hf := by
    ext u s _
    simp [inhomMarkovStep_def, Kernel.comap_apply, f]
  have hmap : Measurable (Prod.map f (id : X → X)) := hf.prodMap measurable_id
  have hcomp_lhs : (fun x : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1))) =
      Prod.map f (id : X → X) ∘ (fun x : ℕ → X ↦ (Preorder.frestrictLe n x, x (n + 1))) := rfl
  calc (inhomMarkovChainLaw μ₀ fun _ ↦ κ₀).map
        (fun x : ℕ → X ↦ ((fun i : Fin (n + 1) ↦ x i.val), x (n + 1)))
      = ((inhomMarkovChainLaw μ₀ fun _ ↦ κ₀).map
          (fun x : ℕ → X ↦ (Preorder.frestrictLe n x, x (n + 1)))).map
          (Prod.map f (id : X → X)) := by
        rw [hcomp_lhs, Measure.map_map hmap (by fun_prop)]
    _ = (((inhomMarkovChainLaw μ₀ fun _ ↦ κ₀).map (Preorder.frestrictLe n)) ⊗ₘ
          inhomMarkovStep (fun _ ↦ κ₀) n).map (Prod.map f (id : X → X)) := by
        rw [inhomMarkovChainLaw_def,
          Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite]
    _ = ((inhomMarkovChainLaw μ₀ fun _ ↦ κ₀).map (Preorder.frestrictLe n)).map f ⊗ₘ
          κ₀.comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast := by
        rw [hstep]
        exact Measure.map_prodMap_compProd_comap _ _ hf
    _ = ((inhomMarkovChainLaw μ₀ fun _ ↦ κ₀).map fun x (i : Fin (n + 1)) ↦ x i.val) ⊗ₘ
          κ₀.comap (fun w : Fin (n + 1) → X ↦ w (Fin.last n)) hlast := by
        rw [Measure.map_map hf (Preorder.measurable_frestrictLe n)]
        rfl

/-- For a constant kernel sequence `fun _ ↦ κ₀` and arbitrary initial measure `μ₀`,
`ProbabilityTheory.inhomMarkovChainLaw` coincides with `TauCeti.Probability.markovChainLaw`. -/
@[simp]
theorem inhomMarkovChainLaw_const (μ₀ : Measure X) (κ₀ : Kernel X X) [IsMarkovKernel κ₀] :
    inhomMarkovChainLaw μ₀ (fun _ ↦ κ₀) = TauCeti.Probability.markovChainLaw μ₀ κ₀ := by
  let e : X ≃ᵐ ((_ : ↥(Finset.Iic (0 : ℕ))) → X) :=
    (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ X).symm
  have he_map : μ₀.map e = μ₀.bind ⇑(Kernel.deterministic e e.measurable) :=
    (Measure.deterministic_comp_eq_map e.measurable).symm
  have hker : (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun _ ↦ κ₀)) 0).comp
      (Kernel.deterministic e e.measurable) = κ₀.markovChainKernel := by
    ext1 x
    have htraj_dirac :
        (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun _ ↦ κ₀)) 0) (e x) =
          inhomMarkovChainLaw (Measure.dirac x) (fun _ ↦ κ₀) := by
      rw [inhomMarkovChainLaw_def, Kernel.trajMeasure]
      change (Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun _ ↦ κ₀)) 0) (e x) =
        (Measure.map (⇑e) (Measure.dirac x)).bind
          ⇑(Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun _ ↦ κ₀)) 0)
      rw [Measure.map_dirac' e.measurable, Measure.dirac_bind (Kernel.measurable _)]
    rw [Kernel.comp_apply, Kernel.deterministic_apply, Measure.dirac_bind (Kernel.measurable _),
      htraj_dirac, Kernel.markovChainKernel_apply]
    exact inhomMarkovChainLaw_const_of_isFinite (Measure.dirac x) κ₀
  rw [Measure.markovChainLaw_eq_comp, inhomMarkovChainLaw_def, Kernel.trajMeasure]
  change (μ₀.map e).bind ⇑(Kernel.traj (X := fun _ ↦ X) (inhomMarkovStep (fun _ ↦ κ₀)) 0) = _
  rw [he_map, Measure.comp_assoc, hker]

/-- For a constant kernel sequence `fun _ ↦ κ₀`, `ProbabilityTheory.inhomMarginal μ₀ _ n` equals
`(κ₀ ^ n) ∘ₘ μ₀`. -/
@[simp]
theorem inhomMarginal_const (μ₀ : Measure X) (κ₀ : Kernel X X) (n : ℕ) :
    inhomMarginal μ₀ (fun _ ↦ κ₀) n = (κ₀ ^ n : Kernel X X) ∘ₘ μ₀ := by
  induction n with
  | zero =>
    rw [inhomMarginal_zero, pow_zero]
    exact (Measure.id_comp (μ := μ₀)).symm
  | succ n ih =>
    rw [inhomMarginal_succ, ih, Measure.comp_assoc, Nat.add_comm n 1, Kernel.pow_add, pow_one]

end InhomogeneousChain

/-! ### 2. Time-Dependent Doeblin Annealing Contraction and Ergodicity -/

section InhomogeneousDoeblin

variable {X : Type*} [MeasurableSpace X]

/-- **One-step Doeblin contraction toward the instantaneous stationary law**: if `κ n` is
globally Doeblin minorized with `(α n, ν)` and leaves `π` invariant, then pushing the time-`n`
marginal through `κ n` contracts the total variation distance to `π` by at least `1 - α n`. -/
theorem tvDist_inhomMarginal_sub_invariant_le (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    {π ν : Measure X} [IsProbabilityMeasure π] {ε : ℝ} {n : ℕ}
    (hdoeb : IsDoeblinMinorized (κ n) ε ν) (hinv : (κ n).Invariant π) :
    tvDist (inhomMarginal μ₀ κ (n + 1)) π ≤ (1 - ε) * tvDist (inhomMarginal μ₀ κ n) π := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  rw [inhomMarginal_succ]
  calc
    tvDist (κ n ∘ₘ inhomMarginal μ₀ κ n) π
      = tvDist (κ n ∘ₘ inhomMarginal μ₀ κ n) (κ n ∘ₘ π) := by rw [hinv.def]
    _ ≤ dobrushinCoeff (κ n) * tvDist (inhomMarginal μ₀ κ n) π :=
        tvDist_comp_le_mul_dobrushinCoeff (κ n) (by simp)
    _ ≤ (1 - ε) * tvDist (inhomMarginal μ₀ κ n) π :=
        mul_le_mul_of_nonneg_right hdoeb.dobrushinCoeff_le tvDist_nonneg

/-- **Time-inhomogeneous Doeblin tracking inequality**: under instantaneous invariance
`(κ n).Invariant (π n)` and global Doeblin minorization with parameter `α n`,
`tvDist (μ (n + 1)) (π (n + 1)) ≤ (1 - α n) * tvDist (μ n) (π n) + tvDist (π n) (π (n + 1))`. -/
theorem tvDist_inhomMarginal_succ_le (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (π : ℕ → Measure X) [∀ n, IsProbabilityMeasure (π n)]
    {α : ℕ → ℝ} (hinv : ∀ n, (κ n).Invariant (π n))
    (hdoeb : ∀ n, ∃ ν : Measure X, IsDoeblinMinorized (κ n) (α n) ν) (n : ℕ) :
    tvDist (inhomMarginal μ₀ κ (n + 1)) (π (n + 1)) ≤
      (1 - α n) * tvDist (inhomMarginal μ₀ κ n) (π n) + tvDist (π n) (π (n + 1)) := by
  obtain ⟨ν, hdoeb_n⟩ := hdoeb n
  calc
    tvDist (inhomMarginal μ₀ κ (n + 1)) (π (n + 1))
      ≤ tvDist (inhomMarginal μ₀ κ (n + 1)) (π n) + tvDist (π n) (π (n + 1)) :=
        tvDist_triangle _ _ _
    _ ≤ (1 - α n) * tvDist (inhomMarginal μ₀ κ n) (π n) + tvDist (π n) (π (n + 1)) :=
        add_le_add_left (tvDist_inhomMarginal_sub_invariant_le μ₀ κ hdoeb_n (hinv n)) _

/-- **Inhomogeneous Doeblin ergodicity under summable equilibrium drift**: if
`∑ α n = ∞` and `∑ tvDist (π n) (π (n + 1)) < ∞`, then
`tvDist (inhomMarginal μ₀ κ n) (π n) → 0`. -/
theorem tendsto_tvDist_inhomMarginal_of_summable (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (π : ℕ → Measure X) [∀ n, IsProbabilityMeasure (π n)]
    {α : ℕ → ℝ} (hinv : ∀ n, (κ n).Invariant (π n))
    (hdoeb : ∀ n, ∃ ν : Measure X, IsDoeblinMinorized (κ n) (α n) ν)
    (hα_ns : ¬ Summable α)
    (hπ_sum : Summable (fun n ↦ tvDist (π n) (π (n + 1)))) :
    Tendsto (fun n ↦ tvDist (inhomMarginal μ₀ κ n) (π n)) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  refine tendsto_zero_of_contraction_perturbation
    (u := fun n ↦ tvDist (inhomMarginal μ₀ κ n) (π n))
    (α := α) (β := fun _ ↦ 0) (γ := fun n ↦ tvDist (π n) (π (n + 1)))
    (fun _ ↦ tvDist_nonneg)
    (fun n ↦ let ⟨_, h⟩ := hdoeb n; h.eps_nonneg)
    (fun _ ↦ tvDist_nonneg)
    hα_ns
    (Eventually.of_forall fun n ↦ let ⟨_, h⟩ := hdoeb n; h.eps_le_one)
    tendsto_const_nhds
    hπ_sum
    (Eventually.of_forall fun n ↦ ?_)
  simpa only [mul_zero, add_zero] using tvDist_inhomMarginal_succ_le μ₀ κ π hinv hdoeb n

/-- **Inhomogeneous Doeblin annealing theorem under vanishing drift-to-minorization ratio**:
if `α n > 0` eventually, `∑ α n = ∞`, and `tvDist (π n) (π (n + 1)) / α n → 0`, then
`tvDist (inhomMarginal μ₀ κ n) (π n) → 0` even when `tvDist (π n) (π (n + 1))` is not summable.
-/
theorem tendsto_tvDist_inhomMarginal_of_tendsto_div (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (π : ℕ → Measure X) [∀ n, IsProbabilityMeasure (π n)]
    {α : ℕ → ℝ} (hinv : ∀ n, (κ n).Invariant (π n))
    (hdoeb : ∀ n, ∃ ν : Measure X, IsDoeblinMinorized (κ n) (α n) ν)
    (hα_pos : ∀ᶠ n in atTop, 0 < α n) (hα_ns : ¬ Summable α)
    (hdiv : Tendsto (fun n ↦ tvDist (π n) (π (n + 1)) / α n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (inhomMarginal μ₀ κ n) (π n)) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  refine tendsto_zero_of_contraction_perturbation
    (u := fun n ↦ tvDist (inhomMarginal μ₀ κ n) (π n))
    (α := α) (β := fun n ↦ tvDist (π n) (π (n + 1)) / α n) (γ := fun _ ↦ 0)
    (fun _ ↦ tvDist_nonneg)
    (fun n ↦ let ⟨_, h⟩ := hdoeb n; h.eps_nonneg)
    (fun _ ↦ le_rfl)
    hα_ns
    (Eventually.of_forall fun n ↦ let ⟨_, h⟩ := hdoeb n; h.eps_le_one)
    hdiv
    summable_zero ?_
  filter_upwards [hα_pos] with n hn
  have hrec := tvDist_inhomMarginal_succ_le μ₀ κ π hinv hdoeb n
  rwa [mul_div_cancel₀ _ hn.ne', add_zero]

/-- Companion shifted convergence `tvDist (inhomMarginal μ₀ κ (n + 1)) (π n) → 0` under the
hypotheses of `ProbabilityTheory.tendsto_tvDist_inhomMarginal_of_tendsto_div`. -/
theorem tendsto_tvDist_inhomMarginal_succ_of_tendsto_div (μ₀ : Measure X) [IsProbabilityMeasure μ₀]
    (κ : ℕ → Kernel X X) [∀ n, IsMarkovKernel (κ n)]
    (π : ℕ → Measure X) [∀ n, IsProbabilityMeasure (π n)]
    {α : ℕ → ℝ} (hinv : ∀ n, (κ n).Invariant (π n))
    (hdoeb : ∀ n, ∃ ν : Measure X, IsDoeblinMinorized (κ n) (α n) ν)
    (hα_pos : ∀ᶠ n in atTop, 0 < α n) (hα_ns : ¬ Summable α)
    (hdiv : Tendsto (fun n ↦ tvDist (π n) (π (n + 1)) / α n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tvDist (inhomMarginal μ₀ κ (n + 1)) (π n)) atTop (𝓝 0) := by
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ₀
  have hmain :=
    tendsto_tvDist_inhomMarginal_of_tendsto_div μ₀ κ π hinv hdoeb hα_pos hα_ns hdiv
  have hnext : Tendsto (fun n ↦ tvDist (inhomMarginal μ₀ κ (n + 1)) (π (n + 1))) atTop (𝓝 0) :=
    hmain.comp (tendsto_add_atTop_nat 1)
  have hdrift_le : ∀ᶠ n in atTop,
      tvDist (π n) (π (n + 1)) ≤ tvDist (π n) (π (n + 1)) / α n := by
    filter_upwards [hα_pos] with n hn
    obtain ⟨_, hdoeb_n⟩ := hdoeb n
    have hα1 : α n ≤ 1 := hdoeb_n.eps_le_one
    calc
      tvDist (π n) (π (n + 1))
        = α n * (tvDist (π n) (π (n + 1)) / α n) := (mul_div_cancel₀ _ hn.ne').symm
      _ ≤ 1 * (tvDist (π n) (π (n + 1)) / α n) :=
          mul_le_mul_of_nonneg_right hα1 (div_nonneg tvDist_nonneg hn.le)
      _ = tvDist (π n) (π (n + 1)) / α n := one_mul _
  have hdrift : Tendsto (fun n ↦ tvDist (π n) (π (n + 1))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
      (Eventually.of_forall fun _ ↦ tvDist_nonneg) hdrift_le
  have hsum : Tendsto (fun n ↦
      tvDist (inhomMarginal μ₀ κ (n + 1)) (π (n + 1)) + tvDist (π (n + 1)) (π n)) atTop (𝓝 0) := by
    have hdrift' : Tendsto (fun n ↦ tvDist (π (n + 1)) (π n)) atTop (𝓝 0) :=
      hdrift.congr fun n ↦ tvDist_comm (π n) (π (n + 1))
    simpa only [add_zero] using hnext.add hdrift'
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ tvDist_triangle _ _ _) hsum

end InhomogeneousDoeblin

/-! ### 3. Boltzmann / Gibbs Temperature-Perturbation Stability -/

section BoltzmannStability

variable {X : Type*} [MeasurableSpace X]

private lemma lintegral_exp_neg_pos_lt_top {ν : Measure X} [IsFiniteMeasure ν]
    (hν : 0 < ν Set.univ) {g : X → ℝ} {m M : ℝ}
    (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) (β : ℝ) :
    0 < (∫⁻ x, ENNReal.ofReal (Real.exp (-β * g x)) ∂ν) ∧
      (∫⁻ x, ENNReal.ofReal (Real.exp (-β * g x)) ∂ν) ≠ ⊤ := by
  let B : ℝ := |β| * max |m| |M|
  have hbound : ∀ x : X, Real.exp (-B) ≤ Real.exp (-β * g x) ∧ Real.exp (-β * g x) ≤ Real.exp B :=
    fun x ↦ by
      have hg_abs : |g x| ≤ max |m| |M| :=
        abs_le.mpr ⟨by linarith [neg_abs_le m, hm x, le_max_left |m| |M|],
          by linarith [le_abs_self M, hM x, le_max_right |m| |M|]⟩
      have hprod : |(-β * g x)| ≤ B := by
        rw [abs_mul, abs_neg]
        exact mul_le_mul_of_nonneg_left hg_abs (abs_nonneg β)
      have habs := abs_le.mp hprod
      exact ⟨Real.exp_le_exp.mpr habs.1, Real.exp_le_exp.mpr habs.2⟩
  refine ⟨?_, ?_⟩
  · have hpos : ENNReal.ofReal (Real.exp (-B)) * ν Set.univ ≤
        ∫⁻ x, ENNReal.ofReal (Real.exp (-β * g x)) ∂ν := by
      calc
        ENNReal.ofReal (Real.exp (-B)) * ν Set.univ
          = ∫⁻ _, ENNReal.ofReal (Real.exp (-B)) ∂ν := (lintegral_const _).symm
        _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (-β * g x)) ∂ν :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hbound x).1
    exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos (-B))).ne' hν.ne')
      hpos
  · have htop : ∫⁻ x, ENNReal.ofReal (Real.exp (-β * g x)) ∂ν ≤
        ENNReal.ofReal (Real.exp B) * ν Set.univ := by
      calc
        ∫⁻ x, ENNReal.ofReal (Real.exp (-β * g x)) ∂ν
          ≤ ∫⁻ _, ENNReal.ofReal (Real.exp B) ∂ν :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (hbound x).2
        _ = ENNReal.ofReal (Real.exp B) * ν Set.univ := lintegral_const _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν _)) htop

/-- For a finite nonzero reference measure `ν` and a bounded energy `g : X → ℝ`, the normalized
Boltzmann/Gibbs measure `normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β * g x)))`
is a probability measure for every inverse temperature `β : ℝ`. -/
theorem isProbabilityMeasure_normalizedDensityMeasure_exp_neg {ν : Measure X} [IsFiniteMeasure ν]
    (hν : 0 < ν Set.univ) {g : X → ℝ} {m M : ℝ}
    (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) (β : ℝ) :
    IsProbabilityMeasure
      (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β * g x)))) :=
  have ⟨hpos, htop⟩ := lintegral_exp_neg_pos_lt_top hν hm hM β
  isProbabilityMeasure_normalizedDensityMeasure hpos htop

private lemma tvDist_normalizedDensityMeasure_exp_neg_le_of_le {ν : Measure X} [IsFiniteMeasure ν]
    (hν : 0 < ν Set.univ) {g : X → ℝ} (hg : Measurable g) {Δ : ℝ}
    (hgnn : ∀ x, 0 ≤ g x) (hgΔ : ∀ x, g x ≤ Δ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    tvDist (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β₁ * g x))))
      (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β₂ * g x)))) ≤
      2 * (β₂ - β₁) * Δ := by
  let p₁ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-β₁ * g x))
  let p₂ : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-β₂ * g x))
  have hβ₂ : 0 ≤ β₂ := hβ₁.trans hβ
  have hΔ : 0 ≤ Δ := by
    have hne : Nonempty X := by
      by_contra h
      have : IsEmpty X := not_nonempty_iff.mp h
      have h0 : ν = 0 := Subsingleton.elim _ _
      simp [h0] at hν
    obtain ⟨x₀⟩ := hne
    exact (hgnn x₀).trans (hgΔ x₀)
  have : IsProbabilityMeasure (normalizedDensityMeasure ν p₁) :=
    isProbabilityMeasure_normalizedDensityMeasure_exp_neg hν hgnn hgΔ β₁
  have : IsProbabilityMeasure (normalizedDensityMeasure ν p₂) :=
    isProbabilityMeasure_normalizedDensityMeasure_exp_neg hν hgnn hgΔ β₂
  have hu : 0 ≤ (β₂ - β₁) * Δ := mul_nonneg (sub_nonneg.mpr hβ) hΔ
  have hZ_le : ∫⁻ x, p₂ x ∂ν ≤ ∫⁻ x, p₁ x ∂ν := by
    refine lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    nlinarith [hgnn x, hβ]
  have hZinv_le : (∫⁻ x, p₁ x ∂ν)⁻¹ ≤ (∫⁻ x, p₂ x ∂ν)⁻¹ := ENNReal.inv_le_inv.mpr hZ_le
  have hetv : etvDist (normalizedDensityMeasure ν p₁) (normalizedDensityMeasure ν p₂) ≤
      2 * ENNReal.ofReal ((β₂ - β₁) * Δ) := by
    rw [etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)]
    intro A hA
    let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-((β₂ - β₁) * Δ)))
    have hc1 : c ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
    have hp_lower : ∀ x : X, c * p₁ x ≤ p₂ x := fun x ↦ by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      nlinarith [hgΔ x, sub_nonneg.mpr hβ]
    have hmeasure_lower : c * normalizedDensityMeasure ν p₁ A ≤
        normalizedDensityMeasure ν p₂ A := by
      rw [normalizedDensityMeasure_apply ν p₁ hA, normalizedDensityMeasure_apply ν p₂ hA]
      calc
        c * ((∫⁻ x, p₁ x ∂ν)⁻¹ * ∫⁻ x in A, p₁ x ∂ν)
          = (∫⁻ x, p₁ x ∂ν)⁻¹ * ∫⁻ x in A, c * p₁ x ∂ν := by
            rw [mul_left_comm, ← lintegral_const_mul c (hg.const_mul _ |>.exp.ennreal_ofReal)]
        _ ≤ (∫⁻ x, p₂ x ∂ν)⁻¹ * ∫⁻ x in A, p₂ x ∂ν := by
            gcongr with x
            exact hp_lower x
    have hsub_le : 1 - c ≤ ENNReal.ofReal ((β₂ - β₁) * Δ) := by
      have h1 : 1 - Real.exp (-((β₂ - β₁) * Δ)) ≤ (β₂ - β₁) * Δ := by
        linarith [Real.add_one_le_exp (-((β₂ - β₁) * Δ))]
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal h1
    calc
      normalizedDensityMeasure ν p₁ A
        = c * normalizedDensityMeasure ν p₁ A + (1 - c) * normalizedDensityMeasure ν p₁ A := by
          rw [← add_mul, add_tsub_cancel_of_le hc1, one_mul]
      _ ≤ normalizedDensityMeasure ν p₂ A + (1 - c) * 1 := by
          gcongr
          exact prob_le_one
      _ ≤ normalizedDensityMeasure ν p₂ A + ENNReal.ofReal ((β₂ - β₁) * Δ) := by
          rw [mul_one]
          exact add_le_add le_rfl hsub_le
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hu, ← tvDist,
    ← mul_assoc] at htr

/-- **Boltzmann/Gibbs inverse-temperature total-variation Lipschitz bound**: for a finite nonzero
reference measure `ν`, measurable `g : X → ℝ` with `0 ≤ g x ≤ Δ` everywhere, and `β₁, β₂ ≥ 0`,
`tvDist π_{β₁} π_{β₂} ≤ 2 * |β₂ - β₁| * Δ`. -/
theorem tvDist_normalizedDensityMeasure_exp_neg_le {ν : Measure X} [IsFiniteMeasure ν]
    (hν : 0 < ν Set.univ) {g : X → ℝ} (hg : Measurable g) {Δ : ℝ}
    (hgnn : ∀ x, 0 ≤ g x) (hgΔ : ∀ x, g x ≤ Δ) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    tvDist (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β₁ * g x))))
      (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β₂ * g x)))) ≤
      2 * |β₂ - β₁| * Δ := by
  rcases le_total β₁ β₂ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact tvDist_normalizedDensityMeasure_exp_neg_le_of_le hν hg hgnn hgΔ hβ₁ h
  · rw [tvDist_comm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact tvDist_normalizedDensityMeasure_exp_neg_le_of_le hν hg hgnn hgΔ hβ₂ h

private lemma normalizedDensityMeasure_const_mul {ν : Measure X} {c : ℝ≥0∞} (hc₀ : c ≠ 0)
    (hc_top : c ≠ ⊤) {p : X → ℝ≥0∞} (hp : Measurable p) :
    normalizedDensityMeasure ν (fun x ↦ c * p x) = normalizedDensityMeasure ν p := by
  ext s hs
  rw [normalizedDensityMeasure_apply ν _ hs, normalizedDensityMeasure_apply ν p hs,
    lintegral_const_mul c hp, lintegral_const_mul (μ := ν.restrict s) c hp,
    ENNReal.mul_inv (Or.inl hc₀) (Or.inl hc_top), mul_mul_mul_comm,
    ENNReal.inv_mul_cancel hc₀ hc_top, one_mul]

/-- General bounded-energy form of `ProbabilityTheory.tvDist_normalizedDensityMeasure_exp_neg_le`
assuming `m ≤ g x ≤ M` for all `x : X`. -/
theorem tvDist_normalizedDensityMeasure_exp_neg_le_of_bounds {ν : Measure X} [IsFiniteMeasure ν]
    (hν : 0 < ν Set.univ) {g : X → ℝ} (hg : Measurable g) {m M : ℝ}
    (hm : ∀ x, m ≤ g x) (hM : ∀ x, g x ≤ M) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) :
    tvDist (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β₁ * g x))))
      (normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β₂ * g x)))) ≤
      2 * |β₂ - β₁| * (M - m) := by
  have hshift (β : ℝ) :
      normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β * g x))) =
        normalizedDensityMeasure ν (fun x ↦ ENNReal.ofReal (Real.exp (-β * (g x - m)))) := by
    have heq : (fun x ↦ ENNReal.ofReal (Real.exp (-β * g x))) =
        fun x ↦ ENNReal.ofReal (Real.exp (-β * m)) *
          ENNReal.ofReal (Real.exp (-β * (g x - m))) := by
      ext x
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact normalizedDensityMeasure_const_mul (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top ((hg.sub measurable_const).const_mul (-β) |>.exp.ennreal_ofReal)
  rw [hshift β₁, hshift β₂]
  exact tvDist_normalizedDensityMeasure_exp_neg_le hν (hg.sub measurable_const)
    (fun x ↦ sub_nonneg.mpr (hm x)) (fun x ↦ sub_le_sub_right (hM x) m) hβ₁ hβ₂

end BoltzmannStability

/-! ### 4. Positive and Negative Witnesses on `Bool` -/

section BoolWitnesses

private noncomputable def boolAltTarget (n : ℕ) : Measure Bool :=
  if n % 2 = 0 then
    ENNReal.ofReal (1 - ((n / 2 : ℕ) + 2 : ℝ)⁻¹) • Measure.dirac true +
      ENNReal.ofReal (((n / 2 : ℕ) + 2 : ℝ)⁻¹) • Measure.dirac false
  else Measure.dirac true

private lemma isProbabilityMeasure_boolAltTarget (n : ℕ) :
    IsProbabilityMeasure (boolAltTarget n) := by
  by_cases hn : n % 2 = 0
  · refine ⟨?_⟩
    have hpos : (0 : ℝ) ≤ ((n / 2 : ℕ) + 2 : ℝ)⁻¹ := by positivity
    have hle : ((n / 2 : ℕ) + 2 : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ (by positivity)]
      linarith [show (0 : ℝ) ≤ (n / 2 : ℕ) by positivity]
    rw [boolAltTarget]
    simp only [hn, ↓reduceIte, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hle) hpos, sub_add_cancel, ENNReal.ofReal_one]
  · rw [boolAltTarget, ite_eq_right_iff.mpr fun h ↦ absurd h hn]
    infer_instance

private lemma boolAltTarget_two_mul (k : ℕ) :
    boolAltTarget (2 * k) =
      ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) • Measure.dirac true +
        ENNReal.ofReal (((k : ℝ) + 2)⁻¹) • Measure.dirac false := by
  simp [boolAltTarget, Nat.mul_div_right k two_pos]

private lemma boolAltTarget_two_mul_add_one (k : ℕ) :
    boolAltTarget (2 * k + 1) = Measure.dirac true := by
  simp [boolAltTarget]

private lemma tvDist_boolAltTarget_two_mul (k : ℕ) :
    tvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1)) = 2 * ((k : ℝ) + 2)⁻¹ := by
  have : IsProbabilityMeasure (boolAltTarget (2 * k)) := isProbabilityMeasure_boolAltTarget _
  have : IsProbabilityMeasure (boolAltTarget (2 * k + 1)) := isProbabilityMeasure_boolAltTarget _
  have hk2 : (0 : ℝ) ≤ ((k : ℝ) + 2)⁻¹ := by positivity
  have he : boolAltTarget (2 * k) {false} = ENNReal.ofReal (((k : ℝ) + 2)⁻¹) := by
    rw [boolAltTarget_two_mul]
    simp [add_apply, smul_apply, smul_eq_mul]
  have ho : boolAltTarget (2 * k + 1) {false} = 0 := by
    rw [boolAltTarget_two_mul_add_one]
    simp
  have he_le : ∀ A : Set Bool, MeasurableSet A →
      boolAltTarget (2 * k) A ≤ boolAltTarget (2 * k + 1) A + ENNReal.ofReal (((k : ℝ) + 2)⁻¹) := by
    intro A _
    have hcases : A = ∅ ∨ A = {true} ∨ A = {false} ∨ A = Set.univ := by
      by_cases ht : true ∈ A <;> by_cases hf : false ∈ A
      · right; right; right; ext x; cases x <;> simp [ht, hf]
      · right; left; ext x; cases x <;> simp [ht, hf]
      · right; right; left; ext x; cases x <;> simp [ht, hf]
      · left; ext x; cases x <;> simp [ht, hf]
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · have hev : boolAltTarget (2 * k) {true} = ENNReal.ofReal (1 - ((k : ℝ) + 2)⁻¹) := by
        rw [boolAltTarget_two_mul]
        simp [add_apply, smul_apply, smul_eq_mul]
      have hodd : boolAltTarget (2 * k + 1) {true} = 1 := by
        rw [boolAltTarget_two_mul_add_one]
        simp
      rw [hev, hodd]
      exact le_add_of_le_of_nonneg (ENNReal.ofReal_le_one.mpr (by linarith [hk2])) bot_le
    · rw [he, ho, zero_add]
    · rw [measure_univ, measure_univ]
      exact le_add_of_le_of_nonneg le_rfl bot_le
  have hup : tvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1)) ≤
      2 * ((k : ℝ) + 2)⁻¹ := by
    have hetv : etvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1)) ≤
        2 * ENNReal.ofReal (((k : ℝ) + 2)⁻¹) :=
      (etvDist_le_two_mul_iff (measure_univ.trans measure_univ.symm)).mpr he_le
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top) hetv
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hk2, ← tvDist] at htr
  have hlow : 2 * ((k : ℝ) + 2)⁻¹ ≤
      tvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1)) := by
    have h2 : 2 * ENNReal.ofReal (((k : ℝ) + 2)⁻¹) ≤
        etvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1)) := by
      rw [etvDist_eq_two_mul_iSup_sub (measure_univ.trans measure_univ.symm)]
      gcongr
      calc ENNReal.ofReal (((k : ℝ) + 2)⁻¹)
        _ = boolAltTarget (2 * k) {false} - boolAltTarget (2 * k + 1) {false} := by
            rw [he, ho, tsub_zero]
        _ ≤ ⨆ (A : Set Bool) (_ : MeasurableSet A),
              boolAltTarget (2 * k) A - boolAltTarget (2 * k + 1) A :=
            le_iSup₂_of_le {false} (measurableSet_singleton false) le_rfl
    have htr2 := ENNReal.toReal_mono (etvDist_ne_top _ _) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hk2, ← tvDist] at htr2
  exact le_antisymm hup hlow

/-- **Positive `Bool` witness with non-summable equilibrium drift**: there exist an initial law
`μ₀`, Markov kernels `κ`, and instantaneous invariant laws `π` on `Bool` such that the drift
`∑ n, tvDist (π n) (π (n + 1))` diverges while `tvDist (inhomMarginal μ₀ κ n) (π n) → 0`. -/
theorem exists_bool_tendsto_tvDist_inhomMarginal_not_summable_drift :
    ∃ (μ₀ : Measure Bool) (_ : IsProbabilityMeasure μ₀)
      (κ : ℕ → Kernel Bool Bool) (_ : ∀ n, IsMarkovKernel (κ n))
      (π : ℕ → Measure Bool) (_ : ∀ n, IsProbabilityMeasure (π n)),
      (∀ n, (κ n).Invariant (π n)) ∧
        ¬ Summable (fun n ↦ tvDist (π n) (π (n + 1))) ∧
        Tendsto (fun n ↦ tvDist (inhomMarginal μ₀ κ n) (π n)) atTop (𝓝 0) := by
  let κ : ℕ → Kernel Bool Bool := fun n ↦ resetMixtureKernel (1 / 2 : ℝ) (boolAltTarget n)
  have : ∀ n, IsProbabilityMeasure (boolAltTarget n) := isProbabilityMeasure_boolAltTarget
  have : ∀ n, IsMarkovKernel (κ n) := fun n ↦
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) (boolAltTarget n)
  refine ⟨Measure.dirac false, inferInstance, κ, inferInstance, boolAltTarget, inferInstance,
    fun n ↦ invariant_resetMixtureKernel (by norm_num) (by norm_num) (boolAltTarget n), ?_, ?_⟩
  · intro hsum
    have hsub : Summable (fun k : ℕ ↦ tvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1))) :=
      hsum.comp_injective fun a b hab ↦ by omega
    have hharm : Summable (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) := by
      have hdiv : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) *
          tvDist (boolAltTarget (2 * k)) (boolAltTarget (2 * k + 1))) := hsub.mul_left _
      refine hdiv.congr fun k ↦ ?_
      rw [tvDist_boolAltTarget_two_mul k]
      ring
    have hnat : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹) := by
      rw [← summable_nat_add_iff 2]
      exact hharm.congr fun k ↦ by push_cast; rfl
    exact Real.not_summable_natCast_inv hnat
  · refine tendsto_tvDist_inhomMarginal_of_tendsto_div (Measure.dirac false) κ boolAltTarget
      (fun n ↦ invariant_resetMixtureKernel (by norm_num) (by norm_num) (boolAltTarget n))
      (fun n ↦ ⟨boolAltTarget n, isDoeblinMinorized_resetMixtureKernel (by norm_num) _⟩)
      (Eventually.of_forall fun _ ↦ by norm_num)
      (fun h ↦ by
        have hzero : Tendsto (fun _ : ℕ ↦ (1 / 2 : ℝ)) atTop (𝓝 0) := h.tendsto_atTop_zero
        linarith [tendsto_nhds_unique hzero tendsto_const_nhds])
      ?_
    have hdrift_le : ∀ n : ℕ, tvDist (boolAltTarget n) (boolAltTarget (n + 1)) / (1 / 2 : ℝ) ≤
        4 * (((n / 2 : ℕ) : ℝ) + 2)⁻¹ := fun n ↦ by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [tvDist_boolAltTarget_two_mul k, Nat.mul_div_right k two_pos]
        linarith
      · have hodd_eq : boolAltTarget (2 * k + 1) = boolAltTarget (2 * (k + 1) + 1) := by
          rw [boolAltTarget_two_mul_add_one, boolAltTarget_two_mul_add_one]
        rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, tvDist_comm, hodd_eq,
          tvDist_boolAltTarget_two_mul (k + 1), show (2 * k + 1) / 2 = k by omega]
        have hmono : (((k + 1 : ℕ) : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ := by
          gcongr; omega
        linarith
    have hlim_rhs : Tendsto (fun n : ℕ ↦ 4 * (((n / 2 : ℕ) : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
      have hdiv_top : Tendsto (fun n : ℕ ↦ (n / 2 : ℕ)) atTop atTop :=
        tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
      have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [Function.comp_apply, mul_zero] using (hinv.comp hdiv_top).const_mul 4
    exact squeeze_zero (fun n ↦ div_nonneg tvDist_nonneg (by norm_num)) hdrift_le hlim_rhs

/-- **Negative `Bool` witness for summable minorization weights**: if `α n = 2 ^ (-(n + 2))`
(so `∑ α n < ∞`) and `κ n = resetMixtureKernel (α n) (Measure.dirac true)` starting at
`Measure.dirac false`, then `tvDist (inhomMarginal μ₀ κ n) (Measure.dirac true) ≥ 1` for all `n`.
-/
theorem exists_bool_not_tendsto_tvDist_inhomMarginal_of_summable :
    ∃ (μ₀ : Measure Bool) (_ : IsProbabilityMeasure μ₀)
      (κ : ℕ → Kernel Bool Bool) (_ : ∀ n, IsMarkovKernel (κ n))
      (π : Measure Bool) (_ : IsProbabilityMeasure π) (α : ℕ → ℝ),
      Summable α ∧ (∀ n, 0 < α n) ∧
        (∀ n, (κ n).Invariant π) ∧
        (∀ n, IsDoeblinMinorized (κ n) (α n) π) ∧
        ∀ n, 1 ≤ tvDist (inhomMarginal μ₀ κ n) π := by
  let α : ℕ → ℝ := fun n ↦ ((2 : ℝ) ^ (n + 2))⁻¹
  let κ : ℕ → Kernel Bool Bool := fun n ↦ resetMixtureKernel (α n) (Measure.dirac true)
  have hα_pos : ∀ n, 0 < α n := fun n ↦ by dsimp [α]; positivity
  have hα_le : ∀ n, α n ≤ 1 / 4 := fun n ↦ by
    dsimp [α]
    rw [one_div, inv_le_inv₀ (by positivity) (by norm_num)]
    calc (4 : ℝ) = 2 ^ (0 + 2) := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hα_sum : Summable α := by
    have hgeom : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun a b hab ↦ by omega)
    exact hgeom.congr fun n ↦ by dsimp [α]; rw [one_div, inv_pow]
  have : ∀ n, IsMarkovKernel (κ n) := fun n ↦
    isMarkovKernel_resetMixtureKernel (hα_pos n).le ((hα_le n).trans (by norm_num)) _
  refine ⟨Measure.dirac false, inferInstance, κ, inferInstance, Measure.dirac true, inferInstance,
    α, hα_sum, hα_pos,
    fun n ↦ invariant_resetMixtureKernel (hα_pos n).le ((hα_le n).trans (by norm_num)) _,
    fun n ↦ isDoeblinMinorized_resetMixtureKernel (hα_pos n).le _, fun n ↦ ?_⟩
  have hmass_ge : ∀ n : ℕ,
      1 - ∑ k ∈ Finset.range n, α k ≤ (inhomMarginal (Measure.dirac false) κ n).real {false} := by
    intro n
    induction n with
    | zero => simp [Measure.real]
    | succ n ih =>
      rw [inhomMarginal_succ, resetMixtureKernel_comp]
      have hfalse : (ENNReal.ofReal (1 - α n) • inhomMarginal (Measure.dirac false) κ n +
          (ENNReal.ofReal (α n) * inhomMarginal (Measure.dirac false) κ n Set.univ) •
            Measure.dirac true).real {false} =
          (1 - α n) * (inhomMarginal (Measure.dirac false) κ n).real {false} := by
        rw [Measure.real, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.dirac_apply' true (measurableSet_singleton false),
          Set.indicator_of_notMem (by simp), mul_zero, add_zero, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr ((hα_le n).trans (by norm_num))), Measure.real]
      rw [hfalse, Finset.sum_range_succ]
      have h1α : 0 ≤ 1 - α n := sub_nonneg.mpr ((hα_le n).trans (by norm_num))
      have ih_prod := mul_le_mul_of_nonneg_left ih h1α
      have hs_nonneg : 0 ≤ ∑ k ∈ Finset.range n, α k :=
        Finset.sum_nonneg fun k _ ↦ (hα_pos k).le
      have hmul_nn : 0 ≤ α n * ∑ k ∈ Finset.range n, α k := mul_nonneg (hα_pos n).le hs_nonneg
      nlinarith
  have hsum_le_half : ∑ k ∈ Finset.range n, α k ≤ 1 / 2 := by
    calc ∑ k ∈ Finset.range n, α k
      _ = (1 / 4 : ℝ) * ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [α]
          rw [pow_add, mul_inv, show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num, ← inv_pow, one_div]
          ring
      _ ≤ (1 / 4 : ℝ) * 2 := by
          gcongr
          have hgs :=
            (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).summable
          calc ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k
            _ ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k :=
                hgs.sum_le_tsum (Finset.range n) fun _ _ ↦ by positivity
            _ = (1 - (1 / 2 : ℝ))⁻¹ := tsum_geometric_of_lt_one (by norm_num) (by norm_num)
            _ = 2 := by norm_num
      _ = 1 / 2 := by norm_num
  have hreal_half : (1 / 2 : ℝ) ≤ (inhomMarginal (Measure.dirac false) κ n).real {false} :=
    by linarith [hmass_ge n]
  have htv_eq : tvDist (inhomMarginal (Measure.dirac false) κ n) (Measure.dirac true) =
      2 * (1 - (inhomMarginal (Measure.dirac false) κ n).real {true}) := by
    rw [tvDist_comm, tvDist_dirac_left]
  have hcomp_sum : (inhomMarginal (Measure.dirac false) κ n).real {true} +
      (inhomMarginal (Measure.dirac false) κ n).real {false} = 1 := by
    have hdisj : Disjoint ({true} : Set Bool) {false} := by simp
    have hunion : ({true} : Set Bool) ∪ {false} = Set.univ := by ext x; cases x <;> simp
    rw [← measureReal_union hdisj (measurableSet_singleton false), hunion, probReal_univ]
  linarith

end BoolWitnesses

end ProbabilityTheory

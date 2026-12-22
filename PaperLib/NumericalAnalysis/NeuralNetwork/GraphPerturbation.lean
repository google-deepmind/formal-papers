module

public import PaperLib.NumericalAnalysis.NeuralNetwork.CompGraph
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Downstream-Lipschitz Telescoping Perturbation Bounds on Computational Graphs

This module establishes mapped and identity-readout topological telescoping perturbation bounds for
typed acyclic computational graphs (`NumericalAnalysis.CompGraph`), together with concrete
nonlinear and product-space witnesses demonstrating joint non-vacuity, equality attainment, and
sharpness:

1. **Mapped output telescoping bounds (`norm_map_perturbedEval_sub_eval_le`,
   `norm_map_perturbedEval_sub_eval_le_of_lipschitzWith`,
   `norm_map_perturbedEval_sub_eval_le_of_stepJump_le`, `norm_comp_perturbedEval_sub_eval_le`,
   `norm_comp_perturbedEval_sub_eval_le_of_lipschitzWith`)**: for any normed target group `E` and
   readout map `φ : G.Space q → E`, if `z ↦ φ (G.downstreamEval opTilde P p z q)` is
   `L p`-Lipschitz on a set `U p` containing both hybrid endpoints at every `p ∈ P`, then
   `‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖` is bounded by
   `∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖`.
2. **Identity-readout specializations (`norm_perturbedEval_sub_eval_le`,
   `norm_perturbedEval_sub_eval_le_of_lipschitzWith`,
   `norm_perturbedEval_sub_eval_le_of_stepJump_le`)**: obtained directly by specializing `φ = id`,
   bounding `‖G.perturbedEval opTilde P q - G.eval q‖` in `G.Space q`.
3. **Three-node nonlinear ReLU and product-projection witnesses (`witnessGraph`,
   `witnessPerturbedSet`, `witnessOpTilde`, `projWitnessGraph`)**: explicit verification of
   `RespectsPreds`, exact nominal/perturbed outputs and step jumps, equality attainment in
   `norm_perturbedEval_sub_eval_le`, strict failure of the unweighted jump sum when downstream
   amplification is omitted, and strict improvement of the mapped bound over naive state-norm
   Lipschitz composition when a readout map annihilates orthogonal nuisance coordinates.

## Main declarations

- `NumericalAnalysis.CompGraph.norm_map_perturbedEval_sub_eval_le`,
  `NumericalAnalysis.CompGraph.norm_map_perturbedEval_sub_eval_le_of_lipschitzWith`,
  `NumericalAnalysis.CompGraph.norm_map_perturbedEval_sub_eval_le_of_stepJump_le`,
  `NumericalAnalysis.CompGraph.norm_comp_perturbedEval_sub_eval_le`,
  `NumericalAnalysis.CompGraph.norm_comp_perturbedEval_sub_eval_le_of_lipschitzWith`.
- `NumericalAnalysis.CompGraph.norm_perturbedEval_sub_eval_le`,
  `NumericalAnalysis.CompGraph.norm_perturbedEval_sub_eval_le_of_lipschitzWith`,
  `NumericalAnalysis.CompGraph.norm_perturbedEval_sub_eval_le_of_stepJump_le`.
- `NumericalAnalysis.CompGraph.witnessGraph`, `NumericalAnalysis.CompGraph.witnessPerturbedSet`,
  `NumericalAnalysis.CompGraph.witnessPerturbedSet_def`,
  `NumericalAnalysis.CompGraph.mem_witnessPerturbedSet`,
  `NumericalAnalysis.CompGraph.witnessOpTilde`,
  `NumericalAnalysis.CompGraph.respectsPreds_witnessGraph`,
  `NumericalAnalysis.CompGraph.witnessGraph_eval`,
  `NumericalAnalysis.CompGraph.witnessGraph_perturbedEval`,
  `NumericalAnalysis.CompGraph.witnessGraph_stepJump`,
  `NumericalAnalysis.CompGraph.witnessGraph_norm_bound`,
  `NumericalAnalysis.CompGraph.witnessGraph_norm_bound_eq`,
  `NumericalAnalysis.CompGraph.witnessGraph_sharpness_unweighted_lt`.
- `NumericalAnalysis.CompGraph.projWitnessGraph`,
  `NumericalAnalysis.CompGraph.projWitnessOpTilde`,
  `NumericalAnalysis.CompGraph.projWitnessGraph_map_snd_bound`,
  `NumericalAnalysis.CompGraph.projWitnessGraph_sharpness_lt_state_norm`.

## References

* Xinye Chen, *Automated Numerical Stability Analysis of Deep Learning Operators*,
  arXiv:2607.25494 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal

namespace NumericalAnalysis.CompGraph

/-! ### Mapped Output Telescoping Perturbation Bounds -/

section MappedTelescoping

variable {n : ℕ}

/-- **Mapped telescoping DAG perturbation theorem**: for a readout map `φ : G.Space q → E` into a
normed additive commutative group `E`, if at every perturbed vertex `p ∈ P` the composite
downstream map `z ↦ φ (G.downstreamEval opTilde P p z q)` is `L p`-Lipschitz on a set `U p`
containing both `G.hybridEval opTilde P p.1 p` and `G.hybridEval opTilde P (p.1 + 1) p`, then
`‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖` is bounded by
`∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖`. -/
theorem norm_map_perturbedEval_sub_eval_le {E : Type*} [NormedAddCommGroup E] (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (φ : G.Space q → E) (L : Fin n → ℝ≥0)
    (U : (p : Fin n) → Set (G.Space p))
    (hmem₀ : ∀ p ∈ P, G.hybridEval opTilde P p.val p ∈ U p)
    (hmem₁ : ∀ p ∈ P, G.hybridEval opTilde P (p.val + 1) p ∈ U p)
    (hLip :
      ∀ p ∈ P, LipschitzOnWith (L p) (fun z ↦ φ (G.downstreamEval opTilde P p z q)) (U p)) :
    ‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖ ≤
      ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
  have hdiff :
      φ (G.perturbedEval opTilde P q) - φ (G.eval q) =
        ∑ k ∈ Finset.range n,
          (φ (G.hybridEval opTilde P (k + 1) q) - φ (G.hybridEval opTilde P k q)) := by
    rw [Finset.sum_range_sub (fun k ↦ φ (G.hybridEval opTilde P k q)) n]
    rw [G.hybridEval_of_ge opTilde P le_rfl, G.hybridEval_zero opTilde P]
  let term : ℕ → ℝ := fun k ↦
    if hk : k < n then
      if (⟨k, hk⟩ : Fin n) ∈ P then
        (L ⟨k, hk⟩ : ℝ) * ‖G.stepJump opTilde P ⟨k, hk⟩‖
      else 0
    else 0
  have hstep : ∀ k ∈ Finset.range n,
      ‖φ (G.hybridEval opTilde P (k + 1) q) - φ (G.hybridEval opTilde P k q)‖ ≤ term k := by
    intro k hk
    have hkn : k < n := Finset.mem_range.mp hk
    let p : Fin n := ⟨k, hkn⟩
    by_cases hp : p ∈ P
    · have hterm : term k = (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
        simp [term, hkn, p, hp]
      rw [hterm]
      have hsucc : G.hybridEval opTilde P (k + 1) q =
          G.downstreamEval opTilde P p (G.hybridEval opTilde P (p.val + 1) p) q := by
        simpa [p] using congrFun (G.hybridEval_succ_eq_downstreamEval opTilde P p) q
      have hcur : G.hybridEval opTilde P k q =
          G.downstreamEval opTilde P p (G.hybridEval opTilde P p.val p) q := by
        simpa [p] using congrFun (G.hybridEval_eq_downstreamEval opTilde P p) q
      rw [hsucc, hcur, ← dist_eq_norm]
      calc dist (φ (G.downstreamEval opTilde P p (G.hybridEval opTilde P (p.val + 1) p) q))
            (φ (G.downstreamEval opTilde P p (G.hybridEval opTilde P p.val p) q))
          ≤ (L p : ℝ) * dist (G.hybridEval opTilde P (p.val + 1) p)
              (G.hybridEval opTilde P p.val p) :=
            (hLip p hp).dist_le_mul _ (hmem₁ p hp) _ (hmem₀ p hp)
        _ = (L p : ℝ) * ‖G.hybridEval opTilde P (p.val +
            1) p - G.hybridEval opTilde P p.val p‖ := by
            rw [dist_eq_norm]
        _ = (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
            rw [G.hybridEval_succ_apply_self_sub opTilde P hp]
    · have hterm : term k = 0 := by
        simp [term, hkn, p, hp]
      rw [hterm, G.hybridEval_succ_of_not_mem opTilde P hkn hp, sub_self, norm_zero]
  calc ‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖
      = ‖∑ k ∈ Finset.range n,
          (φ (G.hybridEval opTilde P (k + 1) q) - φ (G.hybridEval opTilde P k q))‖ := by
        rw [hdiff]
    _ ≤ ∑ k ∈ Finset.range n,
          ‖φ (G.hybridEval opTilde P (k + 1) q) - φ (G.hybridEval opTilde P k q)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range n, term k := Finset.sum_le_sum hstep
    _ = ∑ p : Fin n,
          (if p ∈ P then (L p : ℝ) * ‖G.stepJump opTilde P p‖ else 0) := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [term, p.isLt]
    _ = ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Global `LipschitzWith` specialization of `norm_map_perturbedEval_sub_eval_le` over `Set.univ`.
-/
theorem norm_map_perturbedEval_sub_eval_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (φ : G.Space q → E) (L : Fin n → ℝ≥0)
    (hLip : ∀ p ∈ P, LipschitzWith (L p) (fun z ↦ φ (G.downstreamEval opTilde P p z q))) :
    ‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖ ≤
      ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
  exact G.norm_map_perturbedEval_sub_eval_le opTilde P q φ L (fun _ ↦ Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    fun p hp ↦ (hLip p hp).lipschitzOnWith

/-- Mapped telescoping perturbation bound combined with vertexwise step-jump upper bounds
`‖G.stepJump opTilde P p‖ ≤ ε p`. -/
theorem norm_map_perturbedEval_sub_eval_le_of_stepJump_le {E : Type*} [NormedAddCommGroup E]
    (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (φ : G.Space q → E) (L : Fin n → ℝ≥0) (ε : Fin n → ℝ)
    (U : (p : Fin n) → Set (G.Space p))
    (hmem₀ : ∀ p ∈ P, G.hybridEval opTilde P p.val p ∈ U p)
    (hmem₁ : ∀ p ∈ P, G.hybridEval opTilde P (p.val + 1) p ∈ U p)
    (hLip :
      ∀ p ∈ P, LipschitzOnWith (L p) (fun z ↦ φ (G.downstreamEval opTilde P p z q)) (U p))
    (hjump : ∀ p ∈ P, ‖G.stepJump opTilde P p‖ ≤ ε p) :
    ‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖ ≤
      ∑ p ∈ P, (L p : ℝ) * ε p := by
  refine (G.norm_map_perturbedEval_sub_eval_le opTilde P q φ L U hmem₀ hmem₁ hLip).trans ?_
  exact Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hjump p hp) (L p).coe_nonneg

/-- Factored telescoping perturbation bound when `φ : G.Space q → E` is `K`-Lipschitz on a target
region `V` containing the downstream image of `U p` for every `p ∈ P`. -/
theorem norm_comp_perturbedEval_sub_eval_le {E : Type*} [NormedAddCommGroup E]
    (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (φ : G.Space q → E) (K : ℝ≥0) (V : Set (G.Space q))
    (L : Fin n → ℝ≥0) (U : (p : Fin n) → Set (G.Space p))
    (hφ : LipschitzOnWith K φ V)
    (hmaps : ∀ p ∈ P, Set.MapsTo (fun z ↦ G.downstreamEval opTilde P p z q) (U p) V)
    (hmem₀ : ∀ p ∈ P, G.hybridEval opTilde P p.val p ∈ U p)
    (hmem₁ : ∀ p ∈ P, G.hybridEval opTilde P (p.val + 1) p ∈ U p)
    (hLip : ∀ p ∈ P, LipschitzOnWith (L p) (fun z ↦ G.downstreamEval opTilde P p z q) (U p)) :
    ‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖ ≤
      (K : ℝ) * ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
  have hcomp : ∀ p ∈ P,
      LipschitzOnWith (K * L p) (fun z ↦ φ (G.downstreamEval opTilde P p z q)) (U p) := by
    intro p hp
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    calc dist (φ (G.downstreamEval opTilde P p x q)) (φ (G.downstreamEval opTilde P p y q))
        ≤ (K : ℝ) *
            dist (G.downstreamEval opTilde P p x q) (G.downstreamEval opTilde P p y q) :=
          hφ.dist_le_mul _ (hmaps p hp hx) _ (hmaps p hp hy)
      _ ≤ (K : ℝ) * ((L p : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left ((hLip p hp).dist_le_mul x hx y hy) K.coe_nonneg
      _ = ((K * L p : ℝ≥0) : ℝ) * dist x y := by
          push_cast
          ring
  refine (G.norm_map_perturbedEval_sub_eval_le opTilde P q φ (fun p ↦ K * L p) U hmem₀ hmem₁
    hcomp).trans_eq ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  push_cast
  ring

/-- Factored telescoping bound for a globally `K`-Lipschitz readout map `φ : G.Space q → E`. -/
theorem norm_comp_perturbedEval_sub_eval_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (φ : G.Space q → E) (K : ℝ≥0) (L : Fin n → ℝ≥0)
    (U : (p : Fin n) → Set (G.Space p))
    (hφ : LipschitzWith K φ)
    (hmem₀ : ∀ p ∈ P, G.hybridEval opTilde P p.val p ∈ U p)
    (hmem₁ : ∀ p ∈ P, G.hybridEval opTilde P (p.val + 1) p ∈ U p)
    (hLip : ∀ p ∈ P, LipschitzOnWith (L p) (fun z ↦ G.downstreamEval opTilde P p z q) (U p)) :
    ‖φ (G.perturbedEval opTilde P q) - φ (G.eval q)‖ ≤
      (K : ℝ) * ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
  exact G.norm_comp_perturbedEval_sub_eval_le opTilde P q φ K Set.univ L U hφ.lipschitzOnWith
    (fun _ _ _ _ ↦ Set.mem_univ _) hmem₀ hmem₁ hLip

end MappedTelescoping

/-! ### Identity-Readout Telescoping Specializations -/

section IdentityTelescoping

variable {n : ℕ}

/-- **Telescoping DAG perturbation theorem**: if for every perturbed vertex `p ∈ P`, the
downstream continuation `z ↦ G.downstreamEval opTilde P p z q` is `L p`-Lipschitz on a set `U p`
containing both `G.hybridEval opTilde P p.1 p` and `G.hybridEval opTilde P (p.1 + 1) p`, then
`‖G.perturbedEval opTilde P q - G.eval q‖ ≤ ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖`. -/
theorem norm_perturbedEval_sub_eval_le (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (L : Fin n → ℝ≥0) (U : (p : Fin n) → Set (G.Space p))
    (hmem₀ : ∀ p ∈ P, G.hybridEval opTilde P p.val p ∈ U p)
    (hmem₁ : ∀ p ∈ P, G.hybridEval opTilde P (p.val + 1) p ∈ U p)
    (hLip : ∀ p ∈ P, LipschitzOnWith (L p) (fun z ↦ G.downstreamEval opTilde P p z q) (U p)) :
    ‖G.perturbedEval opTilde P q - G.eval q‖ ≤
      ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
  exact G.norm_map_perturbedEval_sub_eval_le opTilde P q id L U hmem₀ hmem₁ hLip

/-- Global `LipschitzWith` specialization of `norm_perturbedEval_sub_eval_le` over `Set.univ`. -/
theorem norm_perturbedEval_sub_eval_le_of_lipschitzWith (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (L : Fin n → ℝ≥0)
    (hLip : ∀ p ∈ P, LipschitzWith (L p) (fun z ↦ G.downstreamEval opTilde P p z q)) :
    ‖G.perturbedEval opTilde P q - G.eval q‖ ≤
      ∑ p ∈ P, (L p : ℝ) * ‖G.stepJump opTilde P p‖ := by
  exact G.norm_map_perturbedEval_sub_eval_le_of_lipschitzWith opTilde P q id L hLip

/-- Identity-readout telescoping bound combined with vertexwise step-jump upper bounds
`‖G.stepJump opTilde P p‖ ≤ ε p`. -/
theorem norm_perturbedEval_sub_eval_le_of_stepJump_le (G : CompGraph n)
    (opTilde : (v : Fin n) → ((u : {u : Fin n // u < v}) → G.Space u.val) → G.State v → G.Space v)
    (P : Finset (Fin n)) (q : Fin n) (L : Fin n → ℝ≥0) (ε : Fin n → ℝ)
    (U : (p : Fin n) → Set (G.Space p))
    (hmem₀ : ∀ p ∈ P, G.hybridEval opTilde P p.val p ∈ U p)
    (hmem₁ : ∀ p ∈ P, G.hybridEval opTilde P (p.val + 1) p ∈ U p)
    (hLip : ∀ p ∈ P, LipschitzOnWith (L p) (fun z ↦ G.downstreamEval opTilde P p z q) (U p))
    (hjump : ∀ p ∈ P, ‖G.stepJump opTilde P p‖ ≤ ε p) :
    ‖G.perturbedEval opTilde P q - G.eval q‖ ≤
      ∑ p ∈ P, (L p : ℝ) * ε p := by
  exact G.norm_map_perturbedEval_sub_eval_le_of_stepJump_le opTilde P q id L ε U hmem₀ hmem₁
    hLip hjump

end IdentityTelescoping

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Explicit 3-node nonlinear ReLU computational graph witnessing joint non-vacuity and sharpness:
- vertex `0`: `2 * θ_0` with `preds 0 = ∅` and `θ_0 = 1`;
- vertex `1`: `max 0 (5 * x_0)` with `preds 1 = {0}` and `θ_1 = 0`;
- vertex `2`: `x_1 + θ_2` with `preds 2 = {1}` and `θ_2 = 1`. -/
@[expose]
def witnessGraph : CompGraph 3 where
  Space := ![ℝ, ℝ, ℝ]
  instNorm := fun v ↦ match v with
    | ⟨0, _⟩ => inferInstanceAs (NormedAddCommGroup ℝ)
    | ⟨1, _⟩ => inferInstanceAs (NormedAddCommGroup ℝ)
    | ⟨2, _⟩ => inferInstanceAs (NormedAddCommGroup ℝ)
  State := ![ℝ, ℝ, ℝ]
  preds := fun v ↦ match v with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {⟨0, Nat.zero_lt_succ 0⟩}
    | ⟨2, _⟩ => {⟨1, Nat.lt_succ_self 1⟩}
  theta := fun v ↦ match v with
    | ⟨0, _⟩ => (1 : ℝ)
    | ⟨1, _⟩ => (0 : ℝ)
    | ⟨2, _⟩ => (1 : ℝ)
  op := fun v ↦ match v with
    | ⟨0, _⟩ => fun _ θ ↦
      let t : ℝ := θ
      (2 * t : ℝ)
    | ⟨1, _⟩ => fun x _ ↦
      let x₀ : ℝ := x ⟨0, Nat.zero_lt_succ 0⟩
      (max 0 (5 * x₀) : ℝ)
    | ⟨2, _⟩ => fun x θ ↦
      let x₁ : ℝ := x ⟨1, Nat.lt_succ_self 1⟩
      let t : ℝ := θ
      (x₁ + t : ℝ)

/-- Target perturbed vertex subset `{0, 2}` for `witnessGraph`. -/
def witnessPerturbedSet : Finset (Fin 3) := {0, 2}

/-- Definitional expansion of `witnessPerturbedSet`. -/
theorem witnessPerturbedSet_def : witnessPerturbedSet = ({0, 2} : Finset (Fin 3)) := by rfl

/-- Membership characterization for `witnessPerturbedSet`. -/
@[simp, grind =]
theorem mem_witnessPerturbedSet (v : Fin 3) : v ∈ witnessPerturbedSet ↔ v = 0 ∨ v = 2 := by
  simp [witnessPerturbedSet]

/-- Perturbed local operators on `witnessGraph`, shifting vertices `0` and `2` by `+1` while
leaving the ReLU amplification node `1` exact. -/
def witnessOpTilde :
    (v : Fin 3) →
      ((u : {u : Fin 3 // u < v}) → witnessGraph.Space u.val) →
      witnessGraph.State v → witnessGraph.Space v :=
  fun v ↦ match v with
    | ⟨0, _⟩ => fun _ θ ↦
      let t : ℝ := θ
      (2 * t + 1 : ℝ)
    | ⟨1, _⟩ => fun x _ ↦
      let x₀ : ℝ := x ⟨0, Nat.zero_lt_succ 0⟩
      (max 0 (5 * x₀) : ℝ)
    | ⟨2, _⟩ => fun x θ ↦
      let x₁ : ℝ := x ⟨1, Nat.lt_succ_self 1⟩
      let t : ℝ := θ
      (x₁ + t + 1 : ℝ)

/-- The 3-node nonlinear witness graph satisfies `CompGraph.RespectsPreds`. -/
theorem respectsPreds_witnessGraph : witnessGraph.RespectsPreds := by
  rw [respectsPreds_iff]
  intro v θ x y hxy
  fin_cases v
  · rfl
  · have h0 := hxy ⟨0, Nat.zero_lt_succ 0⟩ (by simp [witnessGraph])
    dsimp [witnessGraph]
    rw [h0]
  · have h1 := hxy ⟨1, Nat.lt_succ_self 1⟩ (by simp [witnessGraph])
    dsimp [witnessGraph]
    rw [h1]

private lemma witnessGraph_theta_zero : witnessGraph.theta 0 = (1 : ℝ) := rfl

private lemma witnessGraph_theta_two : witnessGraph.theta 2 = (1 : ℝ) := rfl

private lemma witnessGraph_op_zero (x) (θ : witnessGraph.State 0) :
    witnessGraph.op 0 x θ = (2 : ℝ) * (show ℝ from θ) := rfl

private lemma witnessGraph_op_one (x) (θ : witnessGraph.State 1) :
    witnessGraph.op 1 x θ = max (0 : ℝ) (5 * (show ℝ from x ⟨0, Nat.zero_lt_succ 0⟩)) := rfl

private lemma witnessGraph_op_two (x) (θ : witnessGraph.State 2) :
    witnessGraph.op 2 x θ =
      (show ℝ from x ⟨1, Nat.lt_succ_self 1⟩) + (show ℝ from θ) := rfl

private lemma witnessOpTilde_zero (x) (θ : witnessGraph.State 0) :
    witnessOpTilde 0 x θ = ((2 : ℝ) * (show ℝ from θ) + 1 : ℝ) := rfl

private lemma witnessOpTilde_two (x) (θ : witnessGraph.State 2) :
    witnessOpTilde 2 x θ =
      ((show ℝ from x ⟨1, Nat.lt_succ_self 1⟩) + (show ℝ from θ) + 1 : ℝ) := rfl

/-- Exact nominal outputs of `witnessGraph`: `(2, 10, 11)`. -/
theorem witnessGraph_eval :
    witnessGraph.eval 0 = (2 : ℝ) ∧
      witnessGraph.eval 1 = (10 : ℝ) ∧
      witnessGraph.eval 2 = (11 : ℝ) := by
  have h0 : witnessGraph.eval 0 = (2 : ℝ) := by
    rw [eval_eq, witnessGraph_op_zero, witnessGraph_theta_zero]
    norm_num
    rfl
  have h1 : witnessGraph.eval 1 = (10 : ℝ) := by
    rw [eval_eq, witnessGraph_op_one]
    rw [show witnessGraph.eval (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 3 // u < 1}).val = (2 : ℝ)
      from h0]
    norm_num
    rfl
  have h2 : witnessGraph.eval 2 = (11 : ℝ) := by
    rw [eval_eq, witnessGraph_op_two, witnessGraph_theta_two]
    rw [show witnessGraph.eval (⟨1, Nat.lt_succ_self 1⟩ : {u : Fin 3 // u < 2}).val = (10 : ℝ)
      from h1]
    norm_num
    rfl
  exact ⟨h0, h1, h2⟩

/-- Exact perturbed outputs of `witnessGraph` on `witnessPerturbedSet`: `(3, 15, 17)`. -/
theorem witnessGraph_perturbedEval :
    witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 0 = (3 : ℝ) ∧
      witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 1 = (15 : ℝ) ∧
      witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 2 = (17 : ℝ) := by
  have h0 : witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 0 = (3 : ℝ) := by
    have h0m : (0 : Fin 3) ∈ witnessPerturbedSet := by decide
    rw [witnessGraph.perturbedEval_of_mem witnessOpTilde h0m, witnessOpTilde_zero,
      witnessGraph_theta_zero]
    norm_num
    rfl
  have h1 : witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 1 = (15 : ℝ) := by
    have h1n : (1 : Fin 3) ∉ witnessPerturbedSet := by decide
    rw [witnessGraph.perturbedEval_of_not_mem witnessOpTilde h1n, witnessGraph_op_one]
    rw [show witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet
      (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 3 // u < 1}).val = (3 : ℝ) from h0]
    norm_num
    rfl
  have h2 : witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 2 = (17 : ℝ) := by
    have h2m : (2 : Fin 3) ∈ witnessPerturbedSet := by decide
    rw [witnessGraph.perturbedEval_of_mem witnessOpTilde h2m, witnessOpTilde_two,
      witnessGraph_theta_two]
    rw [show witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet
      (⟨1, Nat.lt_succ_self 1⟩ : {u : Fin 3 // u < 2}).val = (15 : ℝ) from h1]
    norm_num
    rfl
  exact ⟨h0, h1, h2⟩

/-- Exact local step jumps at the perturbed nodes `0` and `2` of `witnessGraph`: both equal `1`. -/
theorem witnessGraph_stepJump :
    witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 0 = (1 : ℝ) ∧
      witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 2 = (1 : ℝ) := by
  have h0 : witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 0 = (1 : ℝ) := by
    rw [stepJump_eq_perturbedEval, witnessOpTilde_zero, witnessGraph_op_zero,
      witnessGraph_theta_zero]
    change ((2 : ℝ) * 1 + 1) - ((2 : ℝ) * 1) = 1
    norm_num
  have h2 : witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 2 = (1 : ℝ) := by
    rw [stepJump_eq_perturbedEval, witnessOpTilde_two, witnessGraph_op_two, witnessGraph_theta_two]
    rw [show witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet
      (⟨1, Nat.lt_succ_self 1⟩ : {u : Fin 3 // u < 2}).val = (15 : ℝ)
      from witnessGraph_perturbedEval.2.1]
    change ((15 : ℝ) + 1 + 1) - ((15 : ℝ) + 1) = 1
    norm_num
  exact ⟨h0, h2⟩

private lemma witnessGraph_downstream_zero (z : ℝ) :
    witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 z 2 =
      (max 0 (5 * z) + 1 : ℝ) := by
  have hz0 : witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 z 0 = z :=
    witnessGraph.downstreamEval_self witnessOpTilde witnessPerturbedSet 0 z
  have hz1 :
      witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 z 1 = max 0 (5 * z) := by
    rw [witnessGraph.downstreamEval_of_gt witnessOpTilde witnessPerturbedSet 0 z (by decide)]
    rw [witnessGraph_op_one]
    rw [show witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 z
      (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 3 // u < 1}).val = z from hz0]
  rw [witnessGraph.downstreamEval_of_gt witnessOpTilde witnessPerturbedSet 0 z (by decide)]
  rw [witnessGraph_op_two, witnessGraph_theta_two]
  rw [show witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 z
    (⟨1, Nat.lt_succ_self 1⟩ : {u : Fin 3 // u < 2}).val = max 0 (5 * z) from hz1]

/-- Application of `norm_perturbedEval_sub_eval_le` on `witnessGraph` with downstream Lipschitz
constants `L 0 = 5` and `L 2 = 1`. -/
theorem witnessGraph_norm_bound :
    ‖witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 2 - witnessGraph.eval 2‖ ≤
      ∑ p ∈ witnessPerturbedSet,
        ((![(5 : ℝ≥0), 0, 1] p : ℝ≥0) : ℝ) *
          ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet p‖ := by
  refine witnessGraph.norm_perturbedEval_sub_eval_le witnessOpTilde witnessPerturbedSet
    2 ![(5 : ℝ≥0), 0, 1] (fun _ ↦ Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) ?_
  intro p hp
  have hp_cases : p = 0 ∨ p = 2 := by simpa [witnessPerturbedSet] using hp
  rcases hp_cases with rfl | rfl
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    let x' : ℝ := x
    let y' : ℝ := y
    change dist
      (witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 x' 2 : ℝ)
      (witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 0 y' 2 : ℝ) ≤
      ((5 : ℝ≥0) : ℝ) * dist x' y'
    rw [witnessGraph_downstream_zero x', witnessGraph_downstream_zero y']
    change dist (max 0 (5 * x') + 1) (max 0 (5 * y') + 1) ≤ ((5 : ℝ≥0) : ℝ) * dist x' y'
    rw [Real.dist_eq, Real.dist_eq]
    have hsub :
        max 0 (5 * x') + 1 - (max 0 (5 * y') + 1) = max 0 (5 * x') - max 0 (5 * y') := by
      ring
    rw [hsub]
    have hmax : |max 0 (5 * x') - max 0 (5 * y')| ≤ |5 * x' - 5 * y'| := by
      rcases le_total 0 (5 * x') with hx | hx <;> rcases le_total 0 (5 * y') with hy | hy
      · rw [max_eq_right hx, max_eq_right hy]
      · rw [max_eq_right hx, max_eq_left hy, sub_zero, abs_of_nonneg hx,
          abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_right hy, zero_sub, abs_neg, abs_of_nonneg hy,
          abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hx, max_eq_left hy, sub_self, abs_zero]
        exact abs_nonneg _
    have hmul : |5 * x' - 5 * y'| = (5 : ℝ) * |x' - y'| := by
      rw [show 5 * x' - 5 * y' = 5 * (x' - y') by ring, abs_mul, abs_of_nonneg (by norm_num)]
    simpa [hmul] using hmax
  · refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    change dist
      (witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 2 x 2 : ℝ)
      (witnessGraph.downstreamEval witnessOpTilde witnessPerturbedSet 2 y 2 : ℝ) ≤
      ((1 : ℝ≥0) : ℝ) * dist (x : ℝ) (y : ℝ)
    rw [witnessGraph.downstreamEval_self, witnessGraph.downstreamEval_self]
    simp

/-- Exact equality attainment in `witnessGraph_norm_bound`: both sides equal `6`. -/
theorem witnessGraph_norm_bound_eq :
    ‖witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 2 - witnessGraph.eval 2‖ = 6 ∧
      ∑ p ∈ witnessPerturbedSet,
        ((![(5 : ℝ≥0), 0, 1] p : ℝ≥0) : ℝ) *
          ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet p‖ = 6 := by
  have heval := witnessGraph_eval.2.2
  have hpert := witnessGraph_perturbedEval.2.2
  have hj0 := witnessGraph_stepJump.1
  have hj2 := witnessGraph_stepJump.2
  constructor
  · rw [hpert, heval]
    change ‖(17 : ℝ) - 11‖ = 6
    rw [Real.norm_eq_abs]
    norm_num
  · have hpair :
        ∑ p ∈ witnessPerturbedSet,
          ((![(5 : ℝ≥0), 0, 1] p : ℝ≥0) : ℝ) *
            ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet p‖ =
          ((![(5 : ℝ≥0), 0, 1] 0 : ℝ≥0) : ℝ) *
            ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 0‖ +
            ((![(5 : ℝ≥0), 0, 1] 2 : ℝ≥0) : ℝ) *
              ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 2‖ := by
      nth_rw 1 [witnessPerturbedSet]
      exact Finset.sum_pair (by decide)
    rw [hpair, hj0, hj2]
    change ((5 : ℝ≥0) : ℝ) * ‖(1 : ℝ)‖ + ((1 : ℝ≥0) : ℝ) * ‖(1 : ℝ)‖ = 6
    rw [Real.norm_eq_abs]
    norm_num

/-- Sharpness witness: omitting the downstream amplification factor `L 0 = 5` makes the
unweighted jump sum strictly smaller (`2 < 6`) than the true output perturbation. -/
theorem witnessGraph_sharpness_unweighted_lt :
    ∑ p ∈ witnessPerturbedSet, ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet p‖ <
      ‖witnessGraph.perturbedEval witnessOpTilde witnessPerturbedSet 2 - witnessGraph.eval 2‖ := by
  have hsum :
      ∑ p ∈ witnessPerturbedSet,
        ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet p‖ = 2 := by
    have hpair :
        ∑ p ∈ witnessPerturbedSet, ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet p‖ =
          ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 0‖ +
            ‖witnessGraph.stepJump witnessOpTilde witnessPerturbedSet 2‖ := by
      nth_rw 1 [witnessPerturbedSet]
      exact Finset.sum_pair (by decide)
    rw [hpair, witnessGraph_stepJump.1, witnessGraph_stepJump.2]
    change ‖(1 : ℝ)‖ + ‖(1 : ℝ)‖ = 2
    rw [Real.norm_eq_abs]
    norm_num
  rw [hsum, witnessGraph_norm_bound_eq.1]
  norm_num

/-- Two-node product-space computational graph witnessing the strict improvement of
`norm_map_perturbedEval_sub_eval_le` over post-composing `norm_perturbedEval_sub_eval_le` with a
1-Lipschitz readout map:
- vertex `0` in `ℝ`: outputs `θ_0 = 0`;
- vertex `1` in `ℝ × ℝ`: pairs the upstream value `x_0` in the first coordinate with `θ_1 = 0` in
  the second coordinate. -/
@[expose]
def projWitnessGraph : CompGraph 2 where
  Space := fun v ↦ match v with
    | ⟨0, _⟩ => ℝ
    | ⟨1, _⟩ => ℝ × ℝ
  instNorm := fun v ↦ match v with
    | ⟨0, _⟩ => inferInstanceAs (NormedAddCommGroup ℝ)
    | ⟨1, _⟩ => inferInstanceAs (NormedAddCommGroup (ℝ × ℝ))
  State := fun _ ↦ ℝ
  preds := fun v ↦ match v with
    | ⟨0, _⟩ => ∅
    | ⟨1, _⟩ => {⟨0, Nat.zero_lt_succ 0⟩}
  theta := fun _ ↦ (0 : ℝ)
  op := fun v ↦ match v with
    | ⟨0, _⟩ => fun _ θ ↦ θ
    | ⟨1, _⟩ => fun x θ ↦
      let x₀ : ℝ := x ⟨0, Nat.zero_lt_succ 0⟩
      let t : ℝ := θ
      (x₀, t)

/-- Perturbed operators on `projWitnessGraph`, injecting jump `10` into the first coordinate via
vertex `0` and jump `1` into the second coordinate at vertex `1`. -/
def projWitnessOpTilde :
    (v : Fin 2) →
      ((u : {u : Fin 2 // u < v}) → projWitnessGraph.Space u.val) →
      projWitnessGraph.State v → projWitnessGraph.Space v :=
  fun v ↦ match v with
    | ⟨0, _⟩ => fun _ θ ↦
      let t : ℝ := θ
      (t + 10 : ℝ)
    | ⟨1, _⟩ => fun x θ ↦
      let x₀ : ℝ := x ⟨0, Nat.zero_lt_succ 0⟩
      let t : ℝ := θ
      (x₀, t + 1)

private lemma projWitnessGraph_theta_zero : projWitnessGraph.theta 0 = (0 : ℝ) := rfl

private lemma projWitnessGraph_theta_one : projWitnessGraph.theta 1 = (0 : ℝ) := rfl

private lemma projWitnessGraph_op_zero (x) (θ : projWitnessGraph.State 0) :
    projWitnessGraph.op 0 x θ = (show ℝ from θ) := rfl

private lemma projWitnessGraph_op_one (x) (θ : projWitnessGraph.State 1) :
    projWitnessGraph.op 1 x θ =
      ((show ℝ from x ⟨0, Nat.zero_lt_succ 0⟩), (show ℝ from θ)) := rfl

private lemma projWitnessOpTilde_zero (x) (θ : projWitnessGraph.State 0) :
    projWitnessOpTilde 0 x θ = ((show ℝ from θ) + 10 : ℝ) := rfl

private lemma projWitnessOpTilde_one (x) (θ : projWitnessGraph.State 1) :
    projWitnessOpTilde 1 x θ =
      ((show ℝ from x ⟨0, Nat.zero_lt_succ 0⟩), (show ℝ from θ) + 1) := rfl

private lemma projWitnessGraph_downstream_zero_snd (z : ℝ) :
    Prod.snd (projWitnessGraph.downstreamEval projWitnessOpTilde Finset.univ 0 z 1) = (0 : ℝ) := by
  rw [projWitnessGraph.downstreamEval_of_gt projWitnessOpTilde Finset.univ 0 z (by decide)]
  rw [projWitnessGraph_op_one, projWitnessGraph_theta_one]

/-- Under `φ = Prod.snd`, the composite downstream sensitivity to vertex `0` vanishes (`L 0 = 0`),
so `norm_map_perturbedEval_sub_eval_le_of_lipschitzWith` yields the exact bound `1` despite the
large jump at vertex `0`. -/
theorem projWitnessGraph_map_snd_bound :
    ‖Prod.snd (projWitnessGraph.perturbedEval projWitnessOpTilde Finset.univ 1) -
        Prod.snd (projWitnessGraph.eval 1)‖ ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 2)),
        ((![(0 : ℝ≥0), 1] p : ℝ≥0) : ℝ) *
          ‖projWitnessGraph.stepJump projWitnessOpTilde Finset.univ p‖ := by
  refine projWitnessGraph.norm_map_perturbedEval_sub_eval_le_of_lipschitzWith
    projWitnessOpTilde Finset.univ 1 Prod.snd ![(0 : ℝ≥0), 1] ?_
  intro p _
  fin_cases p
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    let x' : ℝ := x
    let y' : ℝ := y
    change dist
      (Prod.snd (projWitnessGraph.downstreamEval projWitnessOpTilde Finset.univ 0 x' 1))
      (Prod.snd (projWitnessGraph.downstreamEval projWitnessOpTilde Finset.univ 0 y' 1)) ≤
      ((0 : ℝ≥0) : ℝ) * dist x' y'
    rw [projWitnessGraph_downstream_zero_snd x', projWitnessGraph_downstream_zero_snd y']
    simp
  · refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    let x' : ℝ × ℝ := x
    let y' : ℝ × ℝ := y
    change dist
      (Prod.snd (projWitnessGraph.downstreamEval projWitnessOpTilde Finset.univ 1 x' 1))
      (Prod.snd (projWitnessGraph.downstreamEval projWitnessOpTilde Finset.univ 1 y' 1)) ≤
      ((1 : ℝ≥0) : ℝ) * dist x' y'
    rw [projWitnessGraph.downstreamEval_self, projWitnessGraph.downstreamEval_self]
    simpa using LipschitzWith.prod_snd.dist_le_mul x' y'

/-- Strict projection sharpness: the mapped telescoping bound at `Prod.snd` equals `1`, whereas
the unprojected terminal state perturbation norm at vertex `1` equals `10`. -/
theorem projWitnessGraph_sharpness_lt_state_norm :
    ∑ p ∈ (Finset.univ : Finset (Fin 2)),
        ((![(0 : ℝ≥0), 1] p : ℝ≥0) : ℝ) *
          ‖projWitnessGraph.stepJump projWitnessOpTilde Finset.univ p‖ = 1 ∧
      ‖projWitnessGraph.perturbedEval projWitnessOpTilde Finset.univ 1 -
          projWitnessGraph.eval 1‖ = 10 := by
  have heval0 : projWitnessGraph.eval 0 = (0 : ℝ) := by
    rw [eval_eq, projWitnessGraph_op_zero, projWitnessGraph_theta_zero]
  have heval1 : projWitnessGraph.eval 1 = ((0 : ℝ), (0 : ℝ)) := by
    rw [eval_eq, projWitnessGraph_op_one, projWitnessGraph_theta_one]
    rw [show projWitnessGraph.eval (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 2 // u < 1}).val = (0 : ℝ)
      from heval0]
  have hpert0 : projWitnessGraph.perturbedEval projWitnessOpTilde Finset.univ 0 = (10 : ℝ) := by
    rw [projWitnessGraph.perturbedEval_of_mem projWitnessOpTilde (Finset.mem_univ 0),
      projWitnessOpTilde_zero, projWitnessGraph_theta_zero]
    norm_num
    rfl
  have hpert1 :
      projWitnessGraph.perturbedEval projWitnessOpTilde Finset.univ 1 = ((10 : ℝ), (1 : ℝ)) := by
    rw [projWitnessGraph.perturbedEval_of_mem projWitnessOpTilde (Finset.mem_univ 1),
      projWitnessOpTilde_one, projWitnessGraph_theta_one]
    rw [show projWitnessGraph.perturbedEval projWitnessOpTilde Finset.univ
      (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 2 // u < 1}).val = (10 : ℝ) from hpert0]
    norm_num
    rfl
  have hj1 :
      projWitnessGraph.stepJump projWitnessOpTilde Finset.univ 1 = ((0 : ℝ), (1 : ℝ)) := by
    rw [stepJump_eq_perturbedEval, projWitnessOpTilde_one, projWitnessGraph_op_one,
      projWitnessGraph_theta_one]
    rw [show projWitnessGraph.perturbedEval projWitnessOpTilde Finset.univ
      (⟨0, Nat.zero_lt_succ 0⟩ : {u : Fin 2 // u < 1}).val = (10 : ℝ) from hpert0]
    change (((10 : ℝ), (0 : ℝ) + 1) : ℝ × ℝ) - ((10 : ℝ), (0 : ℝ)) = ((0 : ℝ), (1 : ℝ))
    ext <;> norm_num
  constructor
  · rw [Fin.sum_univ_two, hj1]
    change (0 : ℝ) * ‖projWitnessGraph.stepJump projWitnessOpTilde Finset.univ 0‖ +
      (1 : ℝ) * ‖((0 : ℝ), (1 : ℝ))‖ = 1
    rw [zero_mul, zero_add, one_mul, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
  · rw [hpert1, heval1]
    change ‖(((10 : ℝ), (1 : ℝ)) - ((0 : ℝ), (0 : ℝ)) : ℝ × ℝ)‖ = 10
    have hsub :
        (((10 : ℝ), (1 : ℝ)) - ((0 : ℝ), (0 : ℝ)) : ℝ × ℝ) = ((10 : ℝ), (1 : ℝ)) := by
      ext <;> norm_num
    rw [hsub, Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num

end Witnesses

end NumericalAnalysis.CompGraph

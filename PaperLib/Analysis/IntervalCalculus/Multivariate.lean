module

public import PaperLib.Analysis.IntervalCalculus.MarkovDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Multivariate Interval Calculus and Segment Mean-Value Inclusions

This module extends one-dimensional Markov calculus
(`PaperLib.Analysis.IntervalCalculus.MarkovDeriv`) to normed vector spaces and Euclidean spaces
`EuclideanSpace ℝ (Fin n)`:

1. **Directional and partial Markov derivatives** (`HasMarkovLineDerivAt`,
   `HasIntervalPartialDerivAt`, `IntervalPartialDifferentiableAt`, `intervalPartialDeriv`,
   `intervalGrad`): directional differentiation along `t ↦ F (x + t • v)` at `0`, coordinate
   partial derivatives along `EuclideanSpace.single i 1`, and the interval gradient vector.
2. **Endpoint differentiability vs. metric Markov--Fr\'echet differentiability**
   (`IsEndpointDiffAt`, `IsEndpointDiffOn`, `IsEndpointC1On`, `HasMarkovFDerivAt`,
   `ContMarkovDiffOn`): proves that endpoint differentiability yields
   `∂ᵢ F(x) = [∂ᵢ F̲(x) ∨ ∂ᵢ F̅(x)]` and preserves continuity of partial derivatives under `C¹`
   endpoints, while metric Markov--Fr\'echet differentiability controls the full box-sum linear
   approximation `dist (F (x + h) ⊖ₘ F x) (∑ i, h i • g i) = o(‖h‖)`.
3. **Multivariate segment Mean-Value Inclusions**: establishes the line-segment inclusion
   `F v ⊖ₘ F u ⊆ ⋃ c ∈ segment ℝ u v, ∑ i, (v i - u i) • ∂ᵢ F(c)` under **both** metric
   Markov--Fr\'echet differentiability (`markovSub_subset_iUnion_lineSegment_of_hasMarkovFDerivAt`)
   and endpoint differentiability (`markovSub_subset_iUnion_lineSegment_of_isEndpointDiffOn`).
4. **Directional vs. box-sum separation witness**: on `EuclideanSpace ℝ (Fin 2)`, the smooth
   endpoint-differentiable function `F(x₁, x₂) = [0, (x₁ - x₂)² + 1]` has a strict directional
   derivative inclusion `0 ⊂ [-2, 2]` along `(1, 1)` at `(1, 0)` and is not metric
   Markov--Fr\'echet differentiable (`not_hasMarkovFDerivAt_quadraticGap`).

## Main declarations

* `NonemptyInterval.HasMarkovLineDerivAt`, `NonemptyInterval.HasIntervalPartialDerivAt`,
  `NonemptyInterval.IntervalPartialDifferentiableAt`, `NonemptyInterval.intervalPartialDeriv`,
  `NonemptyInterval.intervalGrad`.
* `NonemptyInterval.IsEndpointDiffAt`, `NonemptyInterval.IsEndpointDiffOn`,
  `NonemptyInterval.IsEndpointC1On`,
  `NonemptyInterval.IsEndpointDiffAt.hasIntervalPartialDerivAt`,
  `NonemptyInterval.IsEndpointC1On.continuousOn_intervalPartialDeriv`.
* `NonemptyInterval.HasMarkovFDerivAt`, `NonemptyInterval.ContMarkovDiffOn`,
  `NonemptyInterval.HasMarkovFDerivAt.hasMarkovLineDerivAt`.
* `NonemptyInterval.markovSub_subset_iUnion_lineSegment_of_hasMarkovFDerivAt`,
  `NonemptyInterval.markovSub_subset_iUnion_lineSegment_of_isEndpointDiffOn`.
* `NonemptyInterval.not_hasMarkovFDerivAt_quadraticGap`.

## References

* Priyanka Roy, Geetanjali Panda, *On Critical Point for Functions with Bounded Parameters*,
  arXiv:1907.09940 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Topology

namespace NonemptyInterval

/-! ### Directional and partial Markov derivatives -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `F : E → NonemptyInterval ℝ` has directional Markov derivative `L` at `x` along `v` if
`t ↦ F (x + t • v)` has one-dimensional Markov derivative `L` at `0`. -/
def HasMarkovLineDerivAt (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x v : E) : Prop :=
  HasMarkovDerivAt (fun t : ℝ ↦ F (x + t • v)) L 0

theorem hasMarkovLineDerivAt_def (F : E → NonemptyInterval ℝ) (L : NonemptyInterval ℝ)
    (x v : E) :
    HasMarkovLineDerivAt F L x v ↔ HasMarkovDerivAt (fun t : ℝ ↦ F (x + t • v)) L 0 := Iff.rfl

theorem HasMarkovLineDerivAt.unique {F : E → NonemptyInterval ℝ}
    {L₁ L₂ : NonemptyInterval ℝ} {x v : E}
    (h₁ : HasMarkovLineDerivAt F L₁ x v) (h₂ : HasMarkovLineDerivAt F L₂ x v) : L₁ = L₂ :=
  HasMarkovDerivAt.unique h₁ h₂

/-- `F : E → NonemptyInterval ℝ` is endpoint differentiable at `x` if both real endpoint
functions `y ↦ (F y).fst` and `y ↦ (F y).snd` are Fr\'echet differentiable at `x`. -/
def IsEndpointDiffAt (F : E → NonemptyInterval ℝ) (x : E) : Prop :=
  DifferentiableAt ℝ (fun y ↦ (F y).fst) x ∧ DifferentiableAt ℝ (fun y ↦ (F y).snd) x

/-- `F : E → NonemptyInterval ℝ` is endpoint differentiable on `s` if it is endpoint
differentiable at every `x ∈ s`. -/
def IsEndpointDiffOn (F : E → NonemptyInterval ℝ) (s : Set E) : Prop :=
  ∀ x ∈ s, IsEndpointDiffAt F x

/-- `F : E → NonemptyInterval ℝ` is endpoint `C¹` on `s` if it is endpoint differentiable on `s`
and both endpoint Fr\'echet derivatives are continuous on `s`. -/
def IsEndpointC1On (F : E → NonemptyInterval ℝ) (s : Set E) : Prop :=
  IsEndpointDiffOn F s ∧
    ContinuousOn (fderiv ℝ (fun y ↦ (F y).fst)) s ∧
    ContinuousOn (fderiv ℝ (fun y ↦ (F y).snd)) s

theorem isEndpointDiffAt_def (F : E → NonemptyInterval ℝ) (x : E) :
    IsEndpointDiffAt F x ↔
      DifferentiableAt ℝ (fun y ↦ (F y).fst) x ∧ DifferentiableAt ℝ (fun y ↦ (F y).snd) x :=
  Iff.rfl

theorem isEndpointDiffOn_def (F : E → NonemptyInterval ℝ) (s : Set E) :
    IsEndpointDiffOn F s ↔ ∀ x ∈ s, IsEndpointDiffAt F x := Iff.rfl

theorem IsEndpointDiffAt.continuousAt {F : E → NonemptyInterval ℝ} {x : E}
    (h : IsEndpointDiffAt F x) : ContinuousAt F x := by
  rw [ContinuousAt, tendsto_iff_endpoints]
  exact ⟨h.1.continuousAt, h.2.continuousAt⟩

theorem IsEndpointDiffAt.hasMarkovLineDerivAt {F : E → NonemptyInterval ℝ} {x : E}
    (h : IsEndpointDiffAt F x) (v : E) :
    HasMarkovLineDerivAt F
      (unordered (fderiv ℝ (fun y ↦ (F y).fst) x v) (fderiv ℝ (fun y ↦ (F y).snd) x v)) x v := by
  have hline : HasFDerivAt (fun t : ℝ ↦ x + t • v)
      (ContinuousLinearMap.toSpanSingleton ℝ v) 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt.const_add x
  have hfst_at : HasFDerivAt (fun y ↦ (F y).fst)
      (fderiv ℝ (fun y ↦ (F y).fst) x) (x + (0 : ℝ) • v) := by
    simpa using h.1.hasFDerivAt
  have hsnd_at : HasFDerivAt (fun y ↦ (F y).snd)
      (fderiv ℝ (fun y ↦ (F y).snd) x) (x + (0 : ℝ) • v) := by
    simpa using h.2.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ (F (x + t • v)).fst)
      (fderiv ℝ (fun y ↦ (F y).fst) x v) 0 := by
    simpa [Function.comp_def] using (hfst_at.comp (0 : ℝ) hline).hasDerivAt
  have h2 : HasDerivAt (fun t : ℝ ↦ (F (x + t • v)).snd)
      (fderiv ℝ (fun y ↦ (F y).snd) x v) 0 := by
    simpa [Function.comp_def] using (hsnd_at.comp (0 : ℝ) hline).hasDerivAt
  exact HasMarkovDerivAt.of_endpoints h1 h2

@[simp]
theorem hasMarkovLineDerivAt_zero_iff (F : E → NonemptyInterval ℝ)
    (L : NonemptyInterval ℝ) (x : E) :
    HasMarkovLineDerivAt F L x 0 ↔ L = 0 := by
  simp [HasMarkovLineDerivAt, _root_.smul_zero]

@[simp]
theorem isEndpointDiffAt_const (c : NonemptyInterval ℝ) (x : E) :
    IsEndpointDiffAt (fun _ ↦ c) x :=
  ⟨differentiableAt_const _, differentiableAt_const _⟩

end Normed

section Euclidean

variable {n : ℕ}

/-- `F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ` has `i`-th partial derivative `g` at
`x` if its directional Markov derivative along `EuclideanSpace.single i 1` is `g`. -/
def HasIntervalPartialDerivAt (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (g : NonemptyInterval ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  HasMarkovLineDerivAt F g x (EuclideanSpace.single i 1)

/-- `F` is partially Markov differentiable in coordinate `i` at `x`. -/
def IntervalPartialDifferentiableAt (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ g, HasIntervalPartialDerivAt F g i x

/-- The `i`-th partial Markov derivative of `F` at `x`. -/
noncomputable def intervalPartialDeriv (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : NonemptyInterval ℝ :=
  markovDeriv (fun t : ℝ ↦ F (x + t • EuclideanSpace.single i 1)) 0

/-- The interval gradient `∇F(x)` as a vector in `(Fin n → NonemptyInterval ℝ)`. -/
noncomputable def intervalGrad (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Fin n → NonemptyInterval ℝ :=
  fun i ↦ intervalPartialDeriv F i x

@[simp]
theorem intervalGrad_apply (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    intervalGrad F x i = intervalPartialDeriv F i x := rfl

@[simp]
theorem intervalPartialDeriv_const (c : NonemptyInterval ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    intervalPartialDeriv (fun _ ↦ c) i x = 0 :=
  (hasMarkovDerivAt_const c 0).markovDeriv

theorem hasIntervalPartialDerivAt_def (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (g : NonemptyInterval ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasIntervalPartialDerivAt F g i x ↔
      HasMarkovLineDerivAt F g x (EuclideanSpace.single i 1) := Iff.rfl

theorem HasIntervalPartialDerivAt.unique
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {g₁ g₂ : NonemptyInterval ℝ}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (h₁ : HasIntervalPartialDerivAt F g₁ i x) (h₂ : HasIntervalPartialDerivAt F g₂ i x) :
    g₁ = g₂ :=
  HasMarkovLineDerivAt.unique h₁ h₂

theorem HasIntervalPartialDerivAt.intervalPartialDeriv
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {g : NonemptyInterval ℝ}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)} (h : HasIntervalPartialDerivAt F g i x) :
    intervalPartialDeriv F i x = g :=
  HasMarkovDerivAt.markovDeriv h

theorem IntervalPartialDifferentiableAt.hasIntervalPartialDerivAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {i : Fin n} {x : EuclideanSpace ℝ (Fin n)}
    (h : IntervalPartialDifferentiableAt F i x) :
    HasIntervalPartialDerivAt F (intervalPartialDeriv F i x) i x :=
  MarkovDifferentiableAt.hasMarkovDerivAt h

theorem IsEndpointDiffAt.hasIntervalPartialDerivAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEndpointDiffAt F x) (i : Fin n) :
    HasIntervalPartialDerivAt F
      (unordered (fderiv ℝ (fun y ↦ (F y).fst) x (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x (EuclideanSpace.single i 1))) i x :=
  h.hasMarkovLineDerivAt (EuclideanSpace.single i 1)

theorem IsEndpointDiffAt.intervalPartialDeriv_eq
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (h : IsEndpointDiffAt F x) (i : Fin n) :
    intervalPartialDeriv F i x =
      unordered (fderiv ℝ (fun y ↦ (F y).fst) x (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x (EuclideanSpace.single i 1)) :=
  (h.hasIntervalPartialDerivAt i).intervalPartialDeriv

theorem IsEndpointC1On.continuousOn_intervalPartialDeriv
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsEndpointC1On F s) (i : Fin n) :
    ContinuousOn (fun x ↦ intervalPartialDeriv F i x) s := by
  have hfst : ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ (F y).fst) x (EuclideanSpace.single i 1)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn h.2.1
  have hsnd : ContinuousOn
      (fun x ↦ fderiv ℝ (fun y ↦ (F y).snd) x (EuclideanSpace.single i 1)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp_continuousOn h.2.2
  have hun : ContinuousOn
      (fun x ↦ unordered (fderiv ℝ (fun y ↦ (F y).fst) x (EuclideanSpace.single i 1))
        (fderiv ℝ (fun y ↦ (F y).snd) x (EuclideanSpace.single i 1))) s :=
    continuous_unordered.comp_continuousOn (hfst.prodMk hsnd)
  exact hun.congr fun x hx ↦ (h.1 x hx).intervalPartialDeriv_eq i

/-- Metric Markov--Fr\'echet differentiability of `F` at `x` with interval gradient `g`:
every partial derivative equals `g i` and the box-sum linear remainder satisfies
`dist (F (x + h) ⊖ₘ F x) (∑ i, h i • g i) = o(‖h‖)`. -/
def HasMarkovFDerivAt (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (g : Fin n → NonemptyInterval ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, HasIntervalPartialDerivAt F (g i) i x) ∧
    Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
        ‖h‖⁻¹ * dist (markovSub (F (x + h)) (F x)) (∑ i : Fin n, h i • g i))
      (𝓝[≠] 0) (𝓝 0)

/-- Continuous metric Markov--Fr\'echet differentiability on `s`: `HasMarkovFDerivAt` holds at
every point of `s` with continuous partial derivatives on `s`. -/
def ContMarkovDiffOn (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  (∀ x ∈ s, HasMarkovFDerivAt F (intervalGrad F x) x) ∧
    ∀ i, ContinuousOn (fun x ↦ intervalPartialDeriv F i x) s

theorem hasMarkovFDerivAt_def (F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ)
    (g : Fin n → NonemptyInterval ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    HasMarkovFDerivAt F g x ↔
      (∀ i, HasIntervalPartialDerivAt F (g i) i x) ∧
        Tendsto (fun h : EuclideanSpace ℝ (Fin n) ↦
            ‖h‖⁻¹ * dist (markovSub (F (x + h)) (F x)) (∑ i : Fin n, h i • g i))
          (𝓝[≠] 0) (𝓝 0) := Iff.rfl

theorem HasMarkovFDerivAt.hasIntervalPartialDerivAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : Fin n → NonemptyInterval ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasMarkovFDerivAt F g x) (i : Fin n) :
    HasIntervalPartialDerivAt F (g i) i x :=
  h.1 i

theorem HasMarkovFDerivAt.intervalGrad_eq
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : Fin n → NonemptyInterval ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasMarkovFDerivAt F g x) : intervalGrad F x = g :=
  funext fun i ↦ (h.1 i).intervalPartialDeriv

theorem HasMarkovFDerivAt.hasMarkovLineDerivAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : Fin n → NonemptyInterval ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : HasMarkovFDerivAt F g x) (v : EuclideanSpace ℝ (Fin n)) :
    HasMarkovLineDerivAt F (∑ i : Fin n, v i • g i) x v := by
  rw [hasMarkovLineDerivAt_def, hasMarkovDerivAt_iff_tendsto_dist]
  simp only [zero_add, _root_.zero_smul, add_zero]
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvnorm : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hmap : Tendsto (fun t : ℝ ↦ t • v) (𝓝[≠] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(continuous_id.smul continuous_const |>.tendsto 0).congr'
        (Eventually.of_forall fun _ ↦ rfl) |>.mono_left nhdsWithin_le_nhds |>.trans
        (by simp), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      exact smul_ne_zero ht hv
    have hcomp := (h.2.comp hmap).const_mul ‖v‖
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    dsimp only [Function.comp_def]
    have hsum : ∑ i : Fin n, (t • v) i • g i = t • ∑ i : Fin n, v i • g i := by
      rw [smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.smul_apply, smul_eq_mul, mul_smul_real]
    rw [hsum, _root_.norm_smul, Real.norm_eq_abs, ← mul_assoc]
    congr 1
    rw [mul_inv, mul_left_comm, mul_inv_cancel₀ hvnorm.ne', mul_one]

private lemma line_deriv_subset_box_of_isEndpointDiffAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (h : IsEndpointDiffAt F x) (v : EuclideanSpace ℝ (Fin n)) :
    ((unordered (fderiv ℝ (fun y ↦ (F y).fst) x v)
        (fderiv ℝ (fun y ↦ (F y).snd) x v) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ((∑ i : Fin n, v i • intervalPartialDeriv F i x : NonemptyInterval ℝ) : Set ℝ) := by
  have hv_eq : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    have hrep := (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr] using hrep.symm
  have hmem_sum : ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, DifferentiableAt ℝ f x →
      (∀ i, fderiv ℝ f x (EuclideanSpace.single i 1) ∈ intervalPartialDeriv F i x) →
      fderiv ℝ f x v ∈ ∑ i : Fin n, v i • intervalPartialDeriv F i x := by
    intro f hf hcoord
    rw [show fderiv ℝ f x v = fderiv ℝ f x (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ))
      from congrArg _ hv_eq]
    rw [map_sum]
    have heq : ∑ i : Fin n, fderiv ℝ f x (v i • EuclideanSpace.single i 1) =
        ∑ i : Fin n, v i * fderiv ℝ f x (EuclideanSpace.single i 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [heq]
    clear heq
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact ⟨le_rfl, le_rfl⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have h1 := smul_mem_smul (c := v i) (hcoord i)
      exact ⟨add_le_add h1.1 ih.1, add_le_add h1.2 ih.2⟩
  have hmem1 : fderiv ℝ (fun y ↦ (F y).fst) x v ∈ ∑ i : Fin n, v i • intervalPartialDeriv F i x :=
    hmem_sum _ h.1 fun i ↦ by
      rw [h.intervalPartialDeriv_eq i]
      exact left_mem_unordered _ _
  have hmem2 : fderiv ℝ (fun y ↦ (F y).snd) x v ∈ ∑ i : Fin n, v i • intervalPartialDeriv F i x :=
    hmem_sum _ h.2 fun i ↦ by
      rw [h.intervalPartialDeriv_eq i]
      exact right_mem_unordered _ _
  exact coe_subset_coe.mpr (unordered_subset_iff.mpr ⟨hmem1, hmem2⟩)

/-! ### Multivariate segment Mean-Value Inclusions -/

/-- **Multivariate Inclusion Mean-Value Theorem** (metric Markov--Fr\'echet differentiable form):
if `Ω` is convex (or `segment ℝ u v ⊆ Ω`), `u ∈ Ω`, `v ∈ Ω`, and `F` satisfies
`HasMarkovFDerivAt F (g c) c` at every `c ∈ Ω`, then
`F v ⊖ₘ F u ⊆ ⋃ c ∈ segment ℝ u v, ∑ i, (v i - u i) • g c i`. -/
theorem markovSub_subset_iUnion_lineSegment_of_hasMarkovFDerivAt
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Fin n → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω) (hv : v ∈ Ω)
    (hd : ∀ c ∈ Ω, HasMarkovFDerivAt F (g c) c) :
    ((markovSub (F v) (F u) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ c ∈ segment ℝ u v,
        (((∑ i : Fin n, (v i - u i) • g c i : NonemptyInterval ℝ) : Set ℝ)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ u + t • (v - u)
  let φ : ℝ → NonemptyInterval ℝ := fun t ↦ F (γ t)
  let φ' : ℝ → NonemptyInterval ℝ := fun t ↦ ∑ i : Fin n, (v i - u i) • g (γ t) i
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦ by
    have hmem : γ t ∈ segment ℝ u v := by
      refine ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, ?_⟩
      dsimp only [γ]
      rw [sub_smul, one_smul, smul_sub]
      abel
    exact hconv.segment_subset hu hv hmem
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasMarkovDerivAt φ (φ' t) t := by
    intro t ht
    have hline := (hd (γ t) (hseg t ht)).hasMarkovLineDerivAt (v - u)
    rw [hasMarkovLineDerivAt_def, hasMarkovDerivAt_iff_tendsto_add_zero] at hline
    rw [hasMarkovDerivAt_iff_tendsto_add_zero]
    refine hline.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    have hγ : γ (t + s) = γ t + s • (v - u) := by
      dsimp only [γ]
      rw [add_smul]
      abel
    simp only [φ, zero_add, hγ, _root_.zero_smul, add_zero]
  have hmvt := markovSub_subset_iUnion_smul_markovDeriv_Icc zero_le_one hderiv
  intro z hz
  have hz_φ : z ∈ markovSub (φ 1) (φ 0) := by
    have h1 : γ 1 = v := by simp [γ]
    have h0 : γ 0 = u := by simp [γ]
    simpa [φ, h1, h0] using hz
  obtain ⟨ξ, hξ, hzξ⟩ := mem_iUnion₂.mp (hmvt hz_φ)
  rw [sub_zero, one_smul] at hzξ
  refine mem_iUnion₂.mpr ⟨γ ξ, ?_, hzξ⟩
  exact ⟨1 - ξ, ξ, sub_nonneg.mpr hξ.2, hξ.1, sub_add_cancel 1 ξ, by
    dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel⟩

/-- **Multivariate Inclusion Mean-Value Theorem** (endpoint-differentiable form):
if `Ω` is convex, `u ∈ Ω`, `v ∈ Ω`, and `F` is endpoint differentiable on `Ω`, then
`F v ⊖ₘ F u ⊆ ⋃ c ∈ segment ℝ u v, ∑ i, (v i - u i) • intervalPartialDeriv F i c`. -/
theorem markovSub_subset_iUnion_lineSegment_of_isEndpointDiffOn
    {F : EuclideanSpace ℝ (Fin n) → NonemptyInterval ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hconv : Convex ℝ Ω)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Ω) (hv : v ∈ Ω)
    (hd : IsEndpointDiffOn F Ω) :
    ((markovSub (F v) (F u) : NonemptyInterval ℝ) : Set ℝ) ⊆
      ⋃ c ∈ segment ℝ u v,
        (((∑ i : Fin n, (v i - u i) • intervalPartialDeriv F i c : NonemptyInterval ℝ) :
          Set ℝ)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ u + t • (v - u)
  let φ : ℝ → NonemptyInterval ℝ := fun t ↦ F (γ t)
  let φ' : ℝ → NonemptyInterval ℝ := fun t ↦
    unordered (fderiv ℝ (fun y ↦ (F y).fst) (γ t) (v - u))
      (fderiv ℝ (fun y ↦ (F y).snd) (γ t) (v - u))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ht ↦
    hconv.segment_subset hu hv ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel⟩
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasMarkovDerivAt φ (φ' t) t := by
    intro t ht
    have hline := (hd (γ t) (hseg t ht)).hasMarkovLineDerivAt (v - u)
    rw [hasMarkovLineDerivAt_def, hasMarkovDerivAt_iff_tendsto_add_zero] at hline
    rw [hasMarkovDerivAt_iff_tendsto_add_zero]
    refine hline.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    have hγ : γ (t + s) = γ t + s • (v - u) := by
      dsimp only [γ]; rw [add_smul]; abel
    simp only [φ, zero_add, hγ, _root_.zero_smul, add_zero]
  have hmvt := markovSub_subset_iUnion_smul_markovDeriv_Icc zero_le_one hderiv
  intro z hz
  have hz_φ : z ∈ markovSub (φ 1) (φ 0) := by
    have h1 : γ 1 = v := by simp [γ]
    have h0 : γ 0 = u := by simp [γ]
    simpa [φ, h1, h0] using hz
  obtain ⟨ξ, hξ, hzξ⟩ := mem_iUnion₂.mp (hmvt hz_φ)
  rw [sub_zero, one_smul] at hzξ
  have hsub := line_deriv_subset_box_of_isEndpointDiffAt (hd (γ ξ) (hseg ξ hξ)) (v - u)
  have hγξ_seg : γ ξ ∈ segment ℝ u v :=
    ⟨1 - ξ, ξ, sub_nonneg.mpr hξ.2, hξ.1, sub_add_cancel 1 ξ, by
      dsimp only [γ]; rw [sub_smul, one_smul, smul_sub]; abel⟩
  refine mem_iUnion₂.mpr ⟨γ ξ, hγξ_seg, hsub ?_⟩
  simpa [φ', PiLp.sub_apply] using hzξ

/-! ### Directional vs. box-sum separation witness -/

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)`: the smooth endpoint-differentiable interval
function `F(x₁, x₂) = [0, (x₁ - x₂)² + 1]` has `IsEndpointC1On F univ`, directional derivative
`0` strictly contained in `∑ i, vᵢ • ∂ᵢ F(x₀) = [-2, 2]` along `v = (1, 1)` at `x₀ = (1, 0)`,
and fails metric Markov--Fr\'echet differentiability at `(1, 0)`. -/
theorem not_hasMarkovFDerivAt_quadraticGap :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ)
      (x₀ v : EuclideanSpace ℝ (Fin 2)),
      IsEndpointC1On F univ ∧
      HasMarkovLineDerivAt F 0 x₀ v ∧
      (0 : NonemptyInterval ℝ) < ∑ i : Fin 2, v i • intervalPartialDeriv F i x₀ ∧
      ¬ ∃ g, HasMarkovFDerivAt F g x₀ := by
  let F : EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ :=
    fun x ↦ ⟨(0, (x 0 - x 1) ^ 2 + 1), by positivity⟩
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  let v : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 1]
  let hcoord : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun i ↦ EuclideanSpace.proj i
  let df2 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun x ↦ (2 * (x 0 - x 1)) • (hcoord 0 - hcoord 1)
  have hfderiv1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y ↦ (F y).fst) (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) x :=
    fun x ↦ hasFDerivAt_const (0 : ℝ) x
  have hfderiv2 : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun y ↦ (F y).snd) (df2 x) x := by
    intro x
    have heq_lin : (⇑(hcoord 0 - hcoord 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =
        fun y ↦ y 0 - y 1 := by
      ext y; simp [hcoord]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1)
        (hcoord 0 - hcoord 1) x :=
      heq_lin ▸ (hcoord 0 - hcoord 1).hasFDerivAt
    have heq_prod : ((fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1) *
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - y 1)) =
        fun y ↦ (y 0 - y 1) ^ 2 := by
      ext y; simp [sq]
    have heq_df : (x 0 - x 1) • (hcoord 0 - hcoord 1) +
        (x 0 - x 1) • (hcoord 0 - hcoord 1) = df2 x := by
      simp [df2, two_mul, add_smul]
    have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2)
        (df2 x) x :=
      heq_df ▸ heq_prod ▸ hd.mul hd
    have heq_F : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - y 1) ^ 2 + 1) =
        fun y ↦ (F y).snd := rfl
    exact heq_F ▸ hsq.add_const (1 : ℝ)
  have hC1 : IsEndpointC1On F univ := by
    refine ⟨fun x _ ↦ ⟨(hfderiv1 x).differentiableAt, (hfderiv2 x).differentiableAt⟩, ?_, ?_⟩
    · have : fderiv ℝ (fun y ↦ (F y).fst) = 0 := funext fun x ↦ (hfderiv1 x).fderiv
      rw [this]
      exact continuous_zero.continuousOn
    · have heq : fderiv ℝ (fun y ↦ (F y).snd) = df2 := funext fun x ↦ (hfderiv2 x).fderiv
      rw [heq]
      have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ 2 * (x 0 - x 1)) :=
        continuous_const.mul ((hcoord 0).continuous.sub (hcoord 1).continuous)
      exact (hc.smul continuous_const).continuousOn
  have hline0 : HasMarkovLineDerivAt F 0 x₀ v := by
    have hconst : (fun t : ℝ ↦ F (x₀ + t • v)) = fun _ ↦ ⟨(0, 2), by norm_num⟩ := by
      ext t
      · simp [F]
      · simp [F, x₀, v]
        ring
    rw [hasMarkovLineDerivAt_def, hconst]
    exact hasMarkovDerivAt_const _ 0
  have h00 : hcoord 0 (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by simp [hcoord]
  have h10 : hcoord 1 (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by simp [hcoord]
  have h01 : hcoord 0 (EuclideanSpace.single 1 (1 : ℝ)) = 0 := by simp [hcoord]
  have h11 : hcoord 1 (EuclideanSpace.single 1 (1 : ℝ)) = 1 := by simp [hcoord]
  have hp0 : intervalPartialDeriv F 0 x₀ = ⟨(0, 2), by norm_num⟩ := by
    rw [(hC1.1 x₀ (mem_univ x₀)).intervalPartialDeriv_eq 0, (hfderiv1 x₀).fderiv,
      (hfderiv2 x₀).fderiv]
    simp [df2, h00, h10, x₀]
  have hp1 : intervalPartialDeriv F 1 x₀ = ⟨(-2, 0), by norm_num⟩ := by
    rw [(hC1.1 x₀ (mem_univ x₀)).intervalPartialDeriv_eq 1, (hfderiv1 x₀).fderiv,
      (hfderiv2 x₀).fderiv]
    simp [df2, h01, h11, x₀]
  have hsum_box : ∑ i : Fin 2, v i • intervalPartialDeriv F i x₀ = ⟨(-2, 2), by norm_num⟩ := by
    rw [Fin.sum_univ_two, hp0, hp1]
    have hv0 : v 0 = 1 := by simp [v]
    have hv1 : v 1 = 1 := by simp [v]
    rw [hv0, hv1, one_smul, one_smul]
    ext <;> norm_num
  have hlt : (0 : NonemptyInterval ℝ) < ∑ i : Fin 2, v i • intervalPartialDeriv F i x₀ := by
    rw [hsum_box]
    refine lt_of_le_of_ne ⟨by norm_num, by norm_num⟩ ?_
    intro heq
    have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) heq
    norm_num at hfst
  refine ⟨F, x₀, v, hC1, hline0, hlt, ?_⟩
  rintro ⟨g, hg⟩
  have hline_g := hg.hasMarkovLineDerivAt v
  have hg_eq : g = intervalGrad F x₀ := hg.intervalGrad_eq.symm
  rw [hg_eq] at hline_g
  have heq0 := hline0.unique hline_g
  simp only [intervalGrad_apply] at heq0
  rw [hsum_box] at heq0
  have hfst := congrArg (fun a : NonemptyInterval ℝ ↦ a.fst) heq0
  norm_num at hfst

end Euclidean

end NonemptyInterval

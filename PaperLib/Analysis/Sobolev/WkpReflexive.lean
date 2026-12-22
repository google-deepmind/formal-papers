module

public import PaperLib.Analysis.Sobolev.Duality.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero
public import TauCeti.MeasureTheory.Function.Lp.UniformConvex

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Reflexivity, Weak Compactness, and Separability of Higher-Order Sobolev Spaces

This module proves functional-analytic structure theorems for higher-order real Sobolev spaces
`TauCeti.Wkp` and `TauCeti.Wkp0`:

* For `1 < p < ∞`, `W^{0,p}(Ω, μ)`, `W^{1,p}(Ω, μ)`, `W^{0,p}_0(Ω, μ)`, and `W^{1,p}_0(Ω, μ)` are
  uniformly convex in their canonical norms.
* For every order `k : ℕ` and `1 < p < ∞`, both `W^{k,p}(Ω, μ)` and `W^{k,p}_0(Ω, μ)` are reflexive
  Banach spaces, hence norm-bounded sets have weakly compact closure and norm-bounded sequences
  admit weakly convergent subsequences. (For `k ≥ 2`, `IteratedGradient E j` carries the operator
  norm rather than an inner-product norm, so uniform convexity fails in general when `dim E ≥ 2`,
  while reflexivity follows from continuous linear equivalence with a Euclidean Hilbert space and
  closed-subspace inheritance across weak-derivative graph steps.)
* For every order `k : ℕ` and `1 ≤ p < ∞`, `W^{k,p}(Ω, μ)` and `W^{k,p}_0(Ω, μ)` are
  second-countable and separable.

## Main declarations

* `Prod.surjective_inclusionInDoubleDual`: reflexivity of binary products.
* `TauCeti.Wkp.uniformConvexSpace_zero`, `TauCeti.Wkp.uniformConvexSpace_one`,
  `TauCeti.Wkp0.uniformConvexSpace_zero`, `TauCeti.Wkp0.uniformConvexSpace_one`: uniform convexity
  of `Wkp` and `Wkp0` at orders `0` and `1`.
* `TauCeti.Wkp.surjective_inclusionInDoubleDual`, `TauCeti.Wkp0.surjective_inclusionInDoubleDual`,
  `TauCeti.Wkp.isCompact_closure_toWeakSpace`, `TauCeti.Wkp0.isCompact_closure_toWeakSpace`,
  `TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace`,
  `TauCeti.Wkp0.exists_subseq_tendsto_toWeakSpace`: reflexivity, weak compactness, and weak
  sequential compactness for all `k : ℕ`, `1 < p < ∞`.
* `TauCeti.Wkp.secondCountableTopology`, `TauCeti.Wkp0.secondCountableTopology`,
  `TauCeti.Wkp.separableSpace`, `TauCeti.Wkp0.separableSpace`: second-countability and separability
  for all `k : ℕ`, `1 ≤ p < ∞`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Reflexivity of binary products -/

section ReflexivityHelpers

/-- The binary product of two reflexive seminormed spaces over a nontrivially normed field is
reflexive. -/
theorem Prod.surjective_inclusionInDoubleDual {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (hY : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 Y)) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 (X × Y)) := by
  intro Φ
  obtain ⟨x, hx⟩ := hX (Φ.comp ((ContinuousLinearMap.fst 𝕜 X Y).precomp 𝕜))
  obtain ⟨y, hy⟩ := hY (Φ.comp ((ContinuousLinearMap.snd 𝕜 X Y).precomp 𝕜))
  refine ⟨(x, y), ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hf : f = (f.comp (ContinuousLinearMap.inl 𝕜 X Y)).comp (ContinuousLinearMap.fst 𝕜 X Y) +
      (f.comp (ContinuousLinearMap.inr 𝕜 X Y)).comp (ContinuousLinearMap.snd 𝕜 X Y) :=
    ContinuousLinearMap.ext fun ⟨u, v⟩ ↦ by simp [← map_add]
  have h1 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inl 𝕜 X Y))) hx
  have h2 := congrArg (fun Ψ ↦ Ψ (f.comp (ContinuousLinearMap.inr 𝕜 X Y))) hy
  simp only [NormedSpace.dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.precomp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply] at h1 h2
  rw [NormedSpace.dual_def]
  conv_rhs => rw [hf]
  rw [map_add, ← h1, ← h2, ← map_add]
  simp

end ReflexivityHelpers

namespace TauCeti

/-! ### Uniform convexity (orders `0, 1`), reflexivity, weak compactness, and separability -/

section WkpReflexive

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E}

/-- For `1 < p < ∞`, `W^{0,p}(Ω, μ) = L^p(Ω, μ)` is uniformly convex. -/
theorem Wkp.uniformConvexSpace_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) : UniformConvexSpace (Wkp mu Omega p 0) :=
  MeasureTheory.Lp.uniformConvexSpace hp hp_top

/-- For `1 < p < ∞`, `W^{1,p}(Ω, μ) = W1p mu Omega p` is uniformly convex. -/
theorem Wkp.uniformConvexSpace_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) : UniformConvexSpace (Wkp mu Omega p 1) :=
  W1p.uniformConvexSpace hp hp_top

/-- For `1 < p < ∞`, `W^{0,p}_0(Ω, μ)` is uniformly convex. -/
theorem Wkp0.uniformConvexSpace_zero {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) : UniformConvexSpace (Wkp0 mu Omega p 0) := by
  have : UniformConvexSpace (Wkp mu Omega p 0) := Wkp.uniformConvexSpace_zero hp hp_top
  exact Submodule.uniformConvexSpace _

/-- For `1 < p < ∞`, `W^{1,p}_0(Ω, μ)` is uniformly convex. -/
theorem Wkp0.uniformConvexSpace_one {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) : UniformConvexSpace (Wkp0 mu Omega p 1) := by
  have : UniformConvexSpace (Wkp mu Omega p 1) := Wkp.uniformConvexSpace_one hp hp_top
  exact Submodule.uniformConvexSpace _

/-- Reflexivity of `W^{k,p}(Ω, μ)` for every order `k : ℕ` and `1 < p < ∞`: the canonical
evaluation map into the continuous bidual is surjective. -/
theorem Wkp.surjective_inclusionInDoubleDual {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Wkp mu Omega p k)) := by
  induction k with
  | zero => exact MeasureTheory.Lp.surjective_inclusionInDoubleDual hp hp_top
  | succ k ih =>
    cases k with
    | zero => exact W1p.surjective_inclusionInDoubleDual hp hp_top
    | succ k =>
      have hderiv : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
          (Lp (IteratedGradient E (k + 1)) p (mu.restrict Omega))) :=
        MeasureTheory.Lp.surjective_inclusionInDoubleDual_of_finiteDimensional hp hp_top
      have hprod : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ
          (WeakDerivStepJetLp mu Omega p (Wkp mu Omega p (k + 1)) (IteratedGradient E k))) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp mu Omega p (k + 1))
          (Lp (IteratedGradient E (k + 1)) p
            (mu.restrict Omega))).surjective_inclusionInDoubleDual_iff.mpr
            (Prod.surjective_inclusionInDoubleDual ih hderiv)
      exact (weakDerivStepSubmodule mu Omega p
        (sobolevStage (mu := mu) (Omega := Omega)
          (p := p) k).iteratedGradientL).toSubmodule.surjective_inclusionInDoubleDual
          (weakDerivStepSubmodule mu Omega p _).isClosed hprod

/-- Reflexivity of `W^{k,p}_0(Ω, μ)` for every order `k : ℕ` and `1 < p < ∞`. -/
theorem Wkp0.surjective_inclusionInDoubleDual {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Wkp0 mu Omega p k)) :=
  (wkp0Submodule mu Omega p k).toSubmodule.surjective_inclusionInDoubleDual
    (wkp0Submodule mu Omega p k).isClosed (Wkp.surjective_inclusionInDoubleDual hp hp_top k)

/-- Every norm-bounded subset of `W^{k,p}(Ω, μ)` (`1 < p < ∞`) has weakly compact closure. -/
theorem Wkp.isCompact_closure_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) {s : Set (Wkp mu Omega p k)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (Wkp mu Omega p k) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (Wkp.surjective_inclusionInDoubleDual hp hp_top k) hs

/-- Every norm-bounded subset of `W^{k,p}_0(Ω, μ)` (`1 < p < ∞`) has weakly compact closure. -/
theorem Wkp0.isCompact_closure_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) {s : Set (Wkp0 mu Omega p k)} (hs : IsBounded s) :
    IsCompact (closure (toWeakSpace ℝ (Wkp0 mu Omega p k) '' s)) :=
  TauCeti.isCompact_closure_toWeakSpace_of_isBounded
    (Wkp0.surjective_inclusionInDoubleDual hp hp_top k) hs

/-- Weak sequential compactness of `W^{k,p}(Ω, μ)` (`1 < p < ∞`). -/
theorem Wkp.exists_subseq_tendsto_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) {u : ℕ → Wkp mu Omega p k}
    (hu : IsBounded (range u)) :
    ∃ x : Wkp mu Omega p k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Wkp mu Omega p k) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (Wkp mu Omega p k) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := Wkp mu Omega p k)
    (Wkp.isCompact_closure_toWeakSpace hp hp_top k hu) (fun n ↦ mem_range_self n)

/-- Weak sequential compactness of `W^{k,p}_0(Ω, μ)` (`1 < p < ∞`). -/
theorem Wkp0.exists_subseq_tendsto_toWeakSpace {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ⊤) (k : ℕ) {u : ℕ → Wkp0 mu Omega p k}
    (hu : IsBounded (range u)) :
    ∃ x : Wkp0 mu Omega p k, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n ↦ toWeakSpace ℝ (Wkp0 mu Omega p k) (u (φ n)))
        atTop (𝓝 (toWeakSpace ℝ (Wkp0 mu Omega p k) x)) :=
  TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure (𝕜 := ℝ) (E := Wkp0 mu Omega p k)
    (Wkp0.isCompact_closure_toWeakSpace hp hp_top k hu) (fun n ↦ mem_range_self n)

/-- For `1 ≤ p < ∞`, `W^{k,p}(Ω, μ)` has a second-countable topology for every `k : ℕ`. -/
theorem Wkp.secondCountableTopology {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (k : ℕ) : SecondCountableTopology (Wkp mu Omega p k) := by
  let hp_fact : Fact (p ≠ ⊤) := ⟨hp_top⟩
  induction k with
  | zero => exact (inferInstance : SecondCountableTopology (Lp ℝ p (mu.restrict Omega)))
  | succ k ih =>
    cases k with
    | zero => exact W1p.secondCountableTopology hp_top
    | succ k =>
      have : SecondCountableTopology (Wkp mu Omega p (k + 1)) := ih
      have : SecondCountableTopology
          (WeakDerivStepJetLp mu Omega p (Wkp mu Omega p (k + 1)) (IteratedGradient E k)) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ (Wkp mu Omega p (k + 1))
          (Lp (IteratedGradient E (k + 1)) p
            (mu.restrict Omega))).toHomeomorph.secondCountableTopology
      exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For `1 ≤ p < ∞`, `W^{k,p}_0(Ω, μ)` has a second-countable topology for every `k : ℕ`. -/
theorem Wkp0.secondCountableTopology {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ⊤) (k : ℕ) : SecondCountableTopology (Wkp0 mu Omega p k) := by
  have : SecondCountableTopology (Wkp mu Omega p k) := Wkp.secondCountableTopology hp_top k
  exact Topology.IsInducing.subtypeVal.secondCountableTopology

/-- For `1 ≤ p < ∞`, `W^{k,p}(Ω, μ)` is separable for every `k : ℕ`. -/
theorem Wkp.separableSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (k : ℕ) :
    SeparableSpace (Wkp mu Omega p k) := by
  have : SecondCountableTopology (Wkp mu Omega p k) := Wkp.secondCountableTopology hp_top k
  infer_instance

/-- For `1 ≤ p < ∞`, `W^{k,p}_0(Ω, μ)` is separable for every `k : ℕ`. -/
theorem Wkp0.separableSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ⊤) (k : ℕ) :
    SeparableSpace (Wkp0 mu Omega p k) := by
  have : SecondCountableTopology (Wkp0 mu Omega p k) := Wkp0.secondCountableTopology hp_top k
  infer_instance

end WkpReflexive

end TauCeti

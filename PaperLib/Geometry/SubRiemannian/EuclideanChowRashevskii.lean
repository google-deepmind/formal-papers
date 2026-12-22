module

public import PaperLib.Geometry.SubRiemannian.ChowRashevsky
public import Mathlib.Analysis.Calculus.VectorField
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Calculus.ParametricPullback
import TauCeti.Analysis.ODE.InitialCondition
import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Euclidean Orbit Theorem, Chow–Rashevskii Reachability, and Constant-Speed Steering

Geometric control theory for smooth vector fields on finite-dimensional real normed spaces and
Euclidean spaces `EuclideanSpace ℝ (Fin n)` under standard Lean axioms (`namespace VectorField`):
iterated Lie bracket closures, Jacobi reduction to right-nested brackets, and the Hörmander
bracket-generating condition; global diffeomorphism flows of uniformly derivative-bounded and
globally Lipschitz vector fields together with parametric pullback differentiation; Sussmann's
orbit openness theorem and the global Chow–Rashevskii reachability theorem; Carathéodory global
well-posedness of control-linear differential equations driven by integrable and `L²` controls;
unit-interval constant-speed steering; and concrete step-two Heisenberg and hypothesis-sharpness
benchmarks.

## Main declarations

- `VectorField.InLieClosure`, `VectorField.iteratedLieBracketSet`,
  `VectorField.lieAlgebraSubmodule`, `VectorField.iteratedLieSpan`, `VectorField.lieAlgebraSpanAt`,
  `VectorField.IsLieBracketGenerating`, `VectorField.iteratedLieSpan_eq_lieAlgebraSubmodule`,
  `VectorField.lieBracket_mem_lieAlgebraSubmodule`: Lie-bracket closure and Jacobi reduction.
- `VectorField.vectorFieldFlow`, `VectorField.contDiff_vectorFieldFlow`,
  `VectorField.vectorFieldFlowFDerivEquiv`, `VectorField.hasDerivAt_pullback_vectorFieldFlow_zero`,
  `VectorField.flowWord`, `VectorField.controlOrbit`: flows, pullbacks, words, and orbits.
- `VectorField.isOpen_controlOrbit`, `VectorField.isClosed_controlOrbit`,
  `VectorField.controlOrbit_eq_univ`, `VectorField.exists_flowWord_eq`: Sussmann orbit openness and
  Chow–Rashevskii global reachability.
- `VectorField.IsControlLinearTrajectory`, `VectorField.exists_isControlLinearTrajectory`,
  `VectorField.isControlLinearTrajectory_eqOn`, `VectorField.exists_const_norm_control_steering`,
  `VectorField.exists_const_norm_control_steering_euclidean`: Carathéodory well-posedness and
  unit-interval constant-speed steering.
- `VectorField.heisenbergControlField`, `VectorField.isLieBracketGenerating_heisenbergControlField`,
  `VectorField.planarRankOneField`, `VectorField.not_isLieBracketGenerating_planarRankOneField`,
  `VectorField.not_exists_pos_norm_control_fin_zero`: Heisenberg and sharpness witnesses.

## References

* Clara Leparoux, Riccardo Bonalli, Bruno Hérissé, Frédéric Jean, *Statistical Linearization for
  Robust Motion Planning*, arXiv:2303.01288 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff NNReal Topology

noncomputable section

namespace VectorField

/-! ### 1. Iterated Lie brackets and the Hörmander bracket-generating condition -/

section LieClosure
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Inductive membership in the Lie-bracket closure of `S` under `VectorField.lieBracket ℝ`. -/
inductive InLieClosure (S : Set (E → E)) : (E → E) → Prop
  | base {V : E → E} : V ∈ S → InLieClosure S V
  | bracket {U V : E → E} :
      InLieClosure S U → InLieClosure S V → InLieClosure S (VectorField.lieBracket ℝ U V)
/-- Monotonicity of `VectorField.InLieClosure` with respect to the generating set. -/
theorem InLieClosure.mono {S T : Set (E → E)} (hST : S ⊆ T) {W : E → E}
    (hW : InLieClosure S W) : InLieClosure T W := by
  induction hW with
  | base hV => exact .base (hST hV)
  | bracket _ _ ihU ihV => exact .bracket ihU ihV
/-- Every vector field in the Lie-bracket closure of `C^∞` vector fields is `C^∞`. -/
theorem InLieClosure.contDiff {S : Set (E → E)} (hS : ∀ V ∈ S, ContDiff ℝ ∞ V)
    {W : E → E} (hW : InLieClosure S W) : ContDiff ℝ ∞ W := by
  induction hW with
  | base hV => exact hS _ hV
  | bracket _ _ ihU ihV => exact ihU.lieBracket_vectorField ihV (by simp)
private theorem contDiff_of_inLieClosure_range {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {W : E → E} (hW : InLieClosure (Set.range f) W) :
    ContDiff ℝ ∞ W := by refine hW.contDiff ?_; rintro _ ⟨i, rfl⟩; exact hf i

/-- Right-nested iterated Lie-bracket layers of `f : ι → E → E`: layer `0` is `Set.range f`, and
layer `m + 1` adjoins `[f i, V]` for `V` in layer `m`. -/
def iteratedLieBracketSet (f : ι → E → E) : ℕ → Set (E → E)
  | 0 => Set.range f
  | m + 1 => iteratedLieBracketSet f m ∪
      {W | ∃ i : ι, ∃ V ∈ iteratedLieBracketSet f m, W = VectorField.lieBracket ℝ (f i) V}
/-- Definitional base layer `iteratedLieBracketSet f 0 = Set.range f`. -/
@[simp, grind =] theorem iteratedLieBracketSet_zero (f : ι → E → E) :
    iteratedLieBracketSet f 0 = Set.range f := by rfl
/-- Definitional successor formula for `VectorField.iteratedLieBracketSet`. -/
@[simp, grind =] theorem iteratedLieBracketSet_succ (f : ι → E → E) (m : ℕ) :
    iteratedLieBracketSet f (m + 1) = iteratedLieBracketSet f m ∪
      {W | ∃ i : ι, ∃ V ∈ iteratedLieBracketSet f m, W = VectorField.lieBracket ℝ (f i) V} := by
  rfl
/-- Right-nested Lie-bracket layers are cumulative in the layer index. -/
theorem iteratedLieBracketSet_mono (f : ι → E → E) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    iteratedLieBracketSet f m₁ ⊆ iteratedLieBracketSet f m₂ := by
  induction h with | refl => exact Subset.rfl | step _ ih => exact ih.trans subset_union_left
/-- Every right-nested Lie-bracket layer is contained in `InLieClosure (Set.range f)`. -/
theorem mem_inLieClosure_of_mem_iteratedLieBracketSet {f : ι → E → E} {m : ℕ} {W : E → E}
    (hW : W ∈ iteratedLieBracketSet f m) : InLieClosure (Set.range f) W := by
  induction m generalizing W with
  | zero => exact .base hW
  | succ m ih =>
    rcases hW with hW | ⟨i, V, hV, rfl⟩
    · exact ih hW
    · exact .bracket (.base ⟨i, rfl⟩) (ih hV)

/-- The `ℝ`-submodule of vector fields on `E` spanned by `InLieClosure (Set.range f)`. -/
def lieAlgebraSubmodule (f : ι → E → E) : Submodule ℝ (E → E) :=
  Submodule.span ℝ {W : E → E | InLieClosure (Set.range f) W}
/-- Definitional unfolding of `VectorField.lieAlgebraSubmodule`. -/
theorem lieAlgebraSubmodule_def (f : ι → E → E) :
    lieAlgebraSubmodule f = Submodule.span ℝ {W : E → E | InLieClosure (Set.range f) W} := by rfl
/-- The `ℝ`-submodule of vector fields on `E` spanned by right-nested iterated Lie brackets. -/
def iteratedLieSpan (f : ι → E → E) : Submodule ℝ (E → E) :=
  Submodule.span ℝ (⋃ m : ℕ, iteratedLieBracketSet f m)
/-- Definitional unfolding of `VectorField.iteratedLieSpan`. -/
theorem iteratedLieSpan_def (f : ι → E → E) :
    iteratedLieSpan f = Submodule.span ℝ (⋃ m : ℕ, iteratedLieBracketSet f m) := by rfl
/-- Pointwise evaluation `Lie(f)(x) ⊆ E` of the Lie algebra generated by `f` at `x : E`. -/
def lieAlgebraSpanAt (f : ι → E → E) (x : E) : Submodule ℝ E :=
  Submodule.span ℝ {w : E | ∃ W, InLieClosure (Set.range f) W ∧ W x = w}
/-- Definitional unfolding of `VectorField.lieAlgebraSpanAt`. -/
theorem lieAlgebraSpanAt_def (f : ι → E → E) (x : E) : lieAlgebraSpanAt f x =
    Submodule.span ℝ {w : E | ∃ W, InLieClosure (Set.range f) W ∧ W x = w} := by rfl
/-- `lieAlgebraSpanAt f x` is the image of `lieAlgebraSubmodule f` under evaluation at `x`. -/
theorem lieAlgebraSpanAt_eq_map (f : ι → E → E) (x : E) : lieAlgebraSpanAt f x =
    Submodule.map (LinearMap.proj x : (E → E) →ₗ[ℝ] E) (lieAlgebraSubmodule f) := by
  rw [lieAlgebraSpanAt_def, lieAlgebraSubmodule_def, Submodule.map_span]; rfl
/-- Every generator `f i x` belongs to `lieAlgebraSpanAt f x`. -/
theorem apply_mem_lieAlgebraSpanAt (f : ι → E → E) (i : ι) (x : E) :
    f i x ∈ lieAlgebraSpanAt f x := Submodule.subset_span ⟨f i, .base ⟨i, rfl⟩, rfl⟩
/-- Hörmander Lie-bracket-generating condition `∀ x : E, lieAlgebraSpanAt f x = ⊤`. -/
def IsLieBracketGenerating (f : ι → E → E) : Prop := ∀ x : E, lieAlgebraSpanAt f x = ⊤
/-- Definitional unfolding of `VectorField.IsLieBracketGenerating`. -/
theorem isLieBracketGenerating_def (f : ι → E → E) :
    IsLieBracketGenerating f = ∀ x : E, lieAlgebraSpanAt f x = ⊤ := by rfl
/-- Pointwise characterization of `VectorField.IsLieBracketGenerating`. -/
@[simp, grind =] theorem isLieBracketGenerating_iff {f : ι → E → E} :
    IsLieBracketGenerating f ↔ ∀ x : E, lieAlgebraSpanAt f x = ⊤ := by rfl
/-- Every vector field in `lieAlgebraSubmodule f` is `C^∞` when all `f i` are `C^∞`. -/
theorem contDiff_of_mem_lieAlgebraSubmodule {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {W : E → E} (hW : W ∈ lieAlgebraSubmodule f) :
    ContDiff ℝ ∞ W := by
  induction hW using Submodule.span_induction with
  | mem _ hV => exact contDiff_of_inLieClosure_range hf hV
  | zero => exact contDiff_const
  | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
  | smul _ _ _ h₁ => exact contDiff_const.smul h₁
private theorem contDiff_and_lieBracket_gen_mem_iteratedLieSpan {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (i : ι) {V : E → E} (hV : V ∈ iteratedLieSpan f) :
    ContDiff ℝ ∞ V ∧ VectorField.lieBracket ℝ (f i) V ∈ iteratedLieSpan f := by
  induction hV using Submodule.span_induction with
  | mem W hW =>
    rcases mem_iUnion.mp hW with ⟨m, hm⟩
    exact ⟨contDiff_of_inLieClosure_range hf (mem_inLieClosure_of_mem_iteratedLieBracketSet hm),
      Submodule.subset_span (mem_iUnion.mpr ⟨m + 1, Or.inr ⟨i, W, hm, rfl⟩⟩)⟩
  | zero => exact ⟨contDiff_const, by simp⟩
  | add W₁ W₂ _ _ ih₁ ih₂ =>
    refine ⟨ih₁.1.add ih₂.1, ?_⟩
    have heq : VectorField.lieBracket ℝ (f i) (W₁ + W₂) =
        VectorField.lieBracket ℝ (f i) W₁ + VectorField.lieBracket ℝ (f i) W₂ := funext fun x ↦
      lieBracket_add_right ((ih₁.1.contDiffAt (x := x)).differentiableAt (by simp))
        ((ih₂.1.contDiffAt (x := x)).differentiableAt (by simp))
    rw [heq]; exact add_mem ih₁.2 ih₂.2
  | smul c W _ ih =>
    refine ⟨contDiff_const.smul ih.1, ?_⟩
    have heq : VectorField.lieBracket ℝ (f i) (c • W) =
        c • VectorField.lieBracket ℝ (f i) W := funext fun x ↦
      lieBracket_const_smul_right ((ih.1.contDiffAt (x := x)).differentiableAt (by simp))
    rw [heq]; exact Submodule.smul_mem _ c ih.2
private theorem lieBracket_inLieClosure_mem_iteratedLieSpan {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {U : E → E} (hU : InLieClosure (Set.range f) U) :
    ∀ {V : E → E}, V ∈ iteratedLieSpan f → VectorField.lieBracket ℝ U V ∈ iteratedLieSpan f := by
  induction hU with
  | base hU₀ =>
    rcases hU₀ with ⟨i, rfl⟩
    exact fun hV ↦ (contDiff_and_lieBracket_gen_mem_iteratedLieSpan hf i hV).2
  | @bracket A B hA hB ihA ihB =>
    intro V hV
    have hCA := contDiff_of_inLieClosure_range hf hA
    have hCB := contDiff_of_inLieClosure_range hf hB
    have hCV : ContDiff ℝ ∞ V := by
      induction hV using Submodule.span_induction with
      | mem _ hW =>
        rcases mem_iUnion.mp hW with ⟨m, hm⟩
        exact contDiff_of_inLieClosure_range hf (mem_inLieClosure_of_mem_iteratedLieBracketSet hm)
      | zero => exact contDiff_const
      | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
      | smul _ _ _ h₁ => exact contDiff_const.smul h₁
    have heq : VectorField.lieBracket ℝ (VectorField.lieBracket ℝ A B) V =
        VectorField.lieBracket ℝ A (VectorField.lieBracket ℝ B V) -
          VectorField.lieBracket ℝ B (VectorField.lieBracket ℝ A V) := funext fun x ↦
      eq_sub_of_add_eq (leibniz_identity_lieBracket (𝕜 := ℝ) (n := ∞) (by simp)
        hCA.contDiffAt hCB.contDiffAt hCV.contDiffAt (x := x)).symm
    rw [heq]; exact sub_mem (ihA (ihB hV)) (ihB (ihA hV))
/-- Jacobi reduction: for smooth generators `f i`, the `ℝ`-linear span of right-nested Lie
brackets coincides with `lieAlgebraSubmodule f`. -/
theorem iteratedLieSpan_eq_lieAlgebraSubmodule {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) : iteratedLieSpan f = lieAlgebraSubmodule f := by
  apply le_antisymm
  · refine Submodule.span_mono fun W hW ↦ ?_
    rcases mem_iUnion.mp hW with ⟨m, hm⟩; exact mem_inLieClosure_of_mem_iteratedLieBracketSet hm
  · rw [lieAlgebraSubmodule_def, Submodule.span_le]; intro U hU; induction hU with
    | base hU₀ => exact Submodule.subset_span (mem_iUnion.mpr ⟨0, hU₀⟩)
    | @bracket A B hA _ _ ihB => exact lieBracket_inLieClosure_mem_iteratedLieSpan hf hA ihB
/-- For smooth generators `f i`, `lieAlgebraSubmodule f` is closed under `lieBracket ℝ`. -/
theorem lieBracket_mem_lieAlgebraSubmodule {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) {U V : E → E}
    (hU : U ∈ lieAlgebraSubmodule f) (hV : V ∈ lieAlgebraSubmodule f) :
    VectorField.lieBracket ℝ U V ∈ lieAlgebraSubmodule f := by
  have hV_iter : V ∈ iteratedLieSpan f := by rwa [iteratedLieSpan_eq_lieAlgebraSubmodule hf]
  induction hU using Submodule.span_induction with
  | mem W hW =>
    rw [← iteratedLieSpan_eq_lieAlgebraSubmodule hf]
    exact lieBracket_inLieClosure_mem_iteratedLieSpan hf hW hV_iter
  | zero => simp
  | add W₁ W₂ hW₁ hW₂ ih₁ ih₂ =>
    have hC₁ := contDiff_of_mem_lieAlgebraSubmodule hf hW₁
    have hC₂ := contDiff_of_mem_lieAlgebraSubmodule hf hW₂
    have heq : VectorField.lieBracket ℝ (W₁ + W₂) V =
        VectorField.lieBracket ℝ W₁ V + VectorField.lieBracket ℝ W₂ V := funext fun x ↦
      lieBracket_add_left ((hC₁.contDiffAt (x := x)).differentiableAt (by simp))
        ((hC₂.contDiffAt (x := x)).differentiableAt (by simp))
    rw [heq]; exact add_mem ih₁ ih₂
  | smul c W hW ih =>
    have hC := contDiff_of_mem_lieAlgebraSubmodule hf hW
    have heq : VectorField.lieBracket ℝ (c • W) V =
        c • VectorField.lieBracket ℝ W V := funext fun x ↦
      lieBracket_const_smul_left ((hC.contDiffAt (x := x)).differentiableAt (by simp))
    rw [heq]; exact Submodule.smul_mem _ c ih
/-- Pointwise right-nested bracket span formula for `lieAlgebraSpanAt f x`. -/
theorem lieAlgebraSpanAt_eq_iterated_span {f : ι → E → E}
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (x : E) : lieAlgebraSpanAt f x =
    Submodule.span ℝ {w : E | ∃ m : ℕ, ∃ W ∈ iteratedLieBracketSet f m, W x = w} := by
  rw [lieAlgebraSpanAt_eq_map, ← iteratedLieSpan_eq_lieAlgebraSubmodule hf, iteratedLieSpan_def,
    Submodule.map_span]
  congr 1; ext w; constructor
  · rintro ⟨W, hW, rfl⟩; rcases Set.mem_iUnion.mp hW with ⟨m, hm⟩; exact ⟨m, W, hm, rfl⟩
  · rintro ⟨m, W, hm, rfl⟩; exact ⟨W, Set.mem_iUnion.mpr ⟨m, hm⟩, rfl⟩
/-- Equivalence between `IsLieBracketGenerating f` and pointwise spanning by right-nested brackets.
-/
theorem isLieBracketGenerating_iff_iterated {f : ι → E → E} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    IsLieBracketGenerating f ↔ ∀ x : E, Submodule.span ℝ
      {w : E | ∃ m : ℕ, ∃ W ∈ iteratedLieBracketSet f m, W x = w} = ⊤ := by
  simp_rw [isLieBracketGenerating_iff, lieAlgebraSpanAt_eq_iterated_span hf]
private theorem not_inLieClosure_empty {W : E → E} : ¬ InLieClosure (∅ : Set (E → E)) W := by
  intro h; induction h with | base hV => exact hV | bracket _ _ ihU _ => exact ihU
/-- On a nontrivial real normed space `E`, any Lie-bracket-generating family has a nonempty index
type. -/
theorem IsLieBracketGenerating.nonempty_index [Nontrivial E] {f : ι → E → E}
    (hf : IsLieBracketGenerating f) : Nonempty ι := by
  by_contra h_empty; rw [not_nonempty_iff] at h_empty
  have hrange : Set.range f = ∅ := Set.range_eq_empty f
  have hset : {w : E | ∃ W, InLieClosure (Set.range f) W ∧ W 0 = w} = ∅ := by
    ext w; simp [hrange, not_inLieClosure_empty]
  have h0 := hf 0; rw [lieAlgebraSpanAt_def, hset, Submodule.span_empty] at h0
  exact bot_ne_top h0

section
open scoped Manifold

private theorem mlieBracket_model_space (V W : E → E) :
    let V' : Π x : E, TangentSpace 𝓘(ℝ, E) x := V
    let W' : Π x : E, TangentSpace 𝓘(ℝ, E) x := W
    VectorField.mlieBracket 𝓘(ℝ, E) V' W' = VectorField.lieBracket ℝ V W :=
  VectorField.mlieBracket_eq_lieBracket

/-- Every vector field in `VectorField.InLieClosure S` belongs to the manifold Lie-bracket closure
`Manifold.InBracketClosure 𝓘(ℝ, E) S`. -/
theorem InLieClosure.inBracketClosure {S : Set (E → E)} {W : E → E} (hW : InLieClosure S W) :
    Manifold.InBracketClosure 𝓘(ℝ, E) S W := by
  induction hW with
  | base hV => exact .of_mem hV
  | bracket _ _ ihU ihV => rw [← mlieBracket_model_space]; exact .bracket ihU ihV

/-- A Lie-bracket-generating family `f` on `E` satisfies `Manifold.IsBracketGeneratingFamily`
for `Set.range f` on the model manifold `𝓘(ℝ, E)`. -/
theorem IsLieBracketGenerating.isBracketGeneratingFamily {f : ι → E → E}
    (hf : IsLieBracketGenerating f) :
    Manifold.IsBracketGeneratingFamily 𝓘(ℝ, E) (Set.range f) := by
  intro q
  refine top_unique fun (w : E) _ ↦ ?_
  have hw : w ∈ lieAlgebraSpanAt f q := by rw [hf q]; exact Submodule.mem_top
  let ℱ : Set (Π x : E, TangentSpace 𝓘(ℝ, E) x) := Set.range f
  have hsub : {v : E | ∃ W, InLieClosure (Set.range f) W ∧ W q = v} ⊆
      {v : E | ∃ W, Manifold.InBracketClosure 𝓘(ℝ, E) ℱ W ∧ W q = v} :=
    fun _ ⟨W, hW, hWq⟩ ↦ ⟨W, hW.inBracketClosure, hWq⟩
  exact Submodule.span_mono hsub hw
end
end LieClosure

/-! ### 2. Global diffeomorphism flows, finite flow words, and reachable orbits -/

section GlobalFlows
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global flow `vectorFieldFlow v t x` of `v : E → E` at time `t` from `x`, coinciding with
`ODE.globalSolution` whenever `v` is globally Lipschitz and defaulting to `x` otherwise. -/
def vectorFieldFlow (v : E → E) (t : ℝ) (x : E) : E := by
  classical
  exact if h : ∃ K : ℝ≥0, LipschitzWith K v then ODE.globalSolution v h.choose_spec x t else x
/-- Definitional unfolding of `VectorField.vectorFieldFlow`. -/
theorem vectorFieldFlow_def (v : E → E) (t : ℝ) (x : E) :
    vectorFieldFlow v t x =
      have := Classical.propDecidable (∃ K : ℝ≥0, LipschitzWith K v)
      if h : ∃ K : ℝ≥0, LipschitzWith K v then ODE.globalSolution v h.choose_spec x t else x := by
  rfl
/-- Agreement of `vectorFieldFlow` with `ODE.globalSolution` for any Lipschitz witness `hv`. -/
theorem vectorFieldFlow_eq_globalSolution {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) (x : E) : vectorFieldFlow v t x = ODE.globalSolution v hv x t := by
  classical
  have hex : ∃ K' : ℝ≥0, LipschitzWith K' v := ⟨K, hv⟩
  rw [vectorFieldFlow_def]; simp only [hex, ↓reduceDIte]
  exact congrFun (ODE.globalSolution_congr v hex.choose_spec hv x) t
/-- At time `0`, `vectorFieldFlow v 0 x = x` unconditionally. -/
@[simp, grind =] theorem vectorFieldFlow_zero (v : E → E) (x : E) :
    vectorFieldFlow v 0 x = x := by
  classical
  rw [vectorFieldFlow_def]; split_ifs with h
  · exact ODE.globalSolution_zero v h.choose_spec x
  · rfl
/-- Time-derivative ODE law for `vectorFieldFlow`. -/
theorem hasDerivAt_vectorFieldFlow {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (x : E) (t : ℝ) : HasDerivAt (fun s ↦ vectorFieldFlow v s x) (v (vectorFieldFlow v t x)) t := by
  simp_rw [vectorFieldFlow_eq_globalSolution hv]
  exact ODE.hasDerivAt_globalSolution v hv x t
/-- One-parameter group law for `vectorFieldFlow`. -/
theorem vectorFieldFlow_add {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (t s : ℝ) (x : E) :
    vectorFieldFlow v (t + s) x = vectorFieldFlow v t (vectorFieldFlow v s x) := by
  simp_rw [vectorFieldFlow_eq_globalSolution hv]
  rw [add_comm t s]; exact ODE.globalSolution_add v hv x s t
/-- Flowing forward by `t` and backward by `-t` returns to `x`. -/
theorem vectorFieldFlow_neg_apply_self {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) (x : E) : vectorFieldFlow v (-t) (vectorFieldFlow v t x) = x := by
  rw [← vectorFieldFlow_add hv, neg_add_cancel, vectorFieldFlow_zero]
/-- Flowing backward by `-t` and forward by `t` returns to `x`. -/
theorem vectorFieldFlow_apply_neg_self {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) (x : E) : vectorFieldFlow v t (vectorFieldFlow v (-t) x) = x := by
  rw [← vectorFieldFlow_add hv, add_neg_cancel, vectorFieldFlow_zero]
/-- Flowing along `-v` for time `t` coincides with flowing along `v` for time `-t`. -/
theorem vectorFieldFlow_neg_field {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (t : ℝ) (x : E) :
    vectorFieldFlow (-v) t x = vectorFieldFlow v (-t) x := by
  rw [vectorFieldFlow_eq_globalSolution hv.neg, vectorFieldFlow_eq_globalSolution hv]
  exact (ODE.globalSolution_neg v hv x t).symm
/-- Joint `C^∞` smoothness of `(t, x) ↦ vectorFieldFlow v t x` for a globally Lipschitz `C^∞`
vector field `v`. -/
theorem contDiff_vectorFieldFlow {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (fun p : ℝ × E ↦ vectorFieldFlow v p.1 p.2) := by
  have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ∞ := by
    rw [← WithTop.coe_one, ← WithTop.coe_add, top_add]
  have hvs' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) v := by rwa [htop]
  have hsol := ODE.contDiff_globalSolution (n := (⊤ : ℕ∞)) v hv hvs'
  rw [htop] at hsol
  have hcomp : ContDiff ℝ ∞ (fun p : ℝ × E ↦ ODE.globalSolution v hv p.2 p.1) :=
    hsol.comp (contDiff_snd.prodMk contDiff_fst)
  have heq : (fun p : ℝ × E ↦ ODE.globalSolution v hv p.2 p.1) =
      fun p : ℝ × E ↦ vectorFieldFlow v p.1 p.2 :=
    funext fun p ↦ (vectorFieldFlow_eq_globalSolution hv p.1 p.2).symm
  rwa [heq] at hcomp
/-- Spatial `C^∞` smoothness of `x ↦ vectorFieldFlow v t x` at any fixed time `t`. -/
theorem contDiff_vectorFieldFlow_apply {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ ∞ v) (t : ℝ) : ContDiff ℝ ∞ (vectorFieldFlow v t) :=
  (contDiff_vectorFieldFlow hv hvs).comp (contDiff_const.prodMk contDiff_id)
/-- Continuity of `x ↦ vectorFieldFlow v t x` for any globally Lipschitz vector field `v`. -/
theorem continuous_vectorFieldFlow_apply {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) : Continuous (vectorFieldFlow v t) :=
  ((ODE.continuous_globalSolution v hv).comp (continuous_const.prodMk continuous_id)).congr
    fun x ↦ (vectorFieldFlow_eq_globalSolution hv t x).symm
/-- Spatial Fréchet derivative of `vectorFieldFlow v t` at `x` as a continuous linear equivalence
`E ≃L[ℝ] E`, with inverse `fderiv ℝ (vectorFieldFlow v (-t)) (vectorFieldFlow v t x)`. -/
def vectorFieldFlowFDerivEquiv {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ ∞ v) (t : ℝ) (x : E) : E ≃L[ℝ] E :=
  ContinuousLinearEquiv.ofContinuousLinearMap
    (fderiv ℝ (vectorFieldFlow v t) x) (fderiv ℝ (vectorFieldFlow v (-t)) (vectorFieldFlow v t x))
    (by
      set y := vectorFieldFlow v t x
      have hy : vectorFieldFlow v (-t) y = x := vectorFieldFlow_neg_apply_self hv t x
      have hd₁ : DifferentiableAt ℝ (vectorFieldFlow v (-t)) y :=
        ((contDiff_vectorFieldFlow_apply hv hvs (-t)).contDiffAt (x := y)).differentiableAt
          (by simp)
      have hd₂ : DifferentiableAt ℝ (vectorFieldFlow v t) (vectorFieldFlow v (-t) y) := by
        rw [hy]
        exact ((contDiff_vectorFieldFlow_apply hv hvs t).contDiffAt (x := x)).differentiableAt
          (by simp)
      have hcomp := hd₂.hasFDerivAt.comp y hd₁.hasFDerivAt
      have hid : vectorFieldFlow v t ∘ vectorFieldFlow v (-t) = fun z ↦ z :=
        funext fun z ↦ vectorFieldFlow_apply_neg_self hv t z
      rw [hid, hy] at hcomp
      exact hcomp.unique (hasFDerivAt_id y))
    (by
      have hd₁ : DifferentiableAt ℝ (vectorFieldFlow v t) x :=
        ((contDiff_vectorFieldFlow_apply hv hvs t).contDiffAt (x := x)).differentiableAt (by simp)
      have hd₂ : DifferentiableAt ℝ (vectorFieldFlow v (-t)) (vectorFieldFlow v t x) :=
        ((contDiff_vectorFieldFlow_apply hv hvs (-t)).contDiffAt
          (x := vectorFieldFlow v t x)).differentiableAt (by simp)
      have hcomp := hd₂.hasFDerivAt.comp x hd₁.hasFDerivAt
      have hid : vectorFieldFlow v (-t) ∘ vectorFieldFlow v t = fun z ↦ z :=
        funext fun z ↦ vectorFieldFlow_neg_apply_self hv t z
      rw [hid] at hcomp
      exact hcomp.unique (hasFDerivAt_id x))
/-- Forward coercion of `vectorFieldFlowFDerivEquiv` is `fderiv ℝ (vectorFieldFlow v t) x`. -/
@[simp] theorem coe_vectorFieldFlowFDerivEquiv {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ ∞ v) (t : ℝ) (x : E) :
    (vectorFieldFlowFDerivEquiv hv hvs t x : E →L[ℝ] E) = fderiv ℝ (vectorFieldFlow v t) x := by rfl
/-- Inverse coercion of `vectorFieldFlowFDerivEquiv` is
`fderiv ℝ (vectorFieldFlow v (-t)) (vectorFieldFlow v t x)`. -/
@[simp] theorem coe_vectorFieldFlowFDerivEquiv_symm {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ ∞ v) (t : ℝ) (x : E) :
    ((vectorFieldFlowFDerivEquiv hv hvs t x).symm : E →L[ℝ] E) =
      fderiv ℝ (vectorFieldFlow v (-t)) (vectorFieldFlow v t x) := by rfl
/-- Differentiating the pullback `(vectorFieldFlow v τ)^* W` at `τ = 0` yields the Lie bracket
`VectorField.lieBracket ℝ v W x`. -/
theorem hasDerivAt_pullback_vectorFieldFlow_zero {v W : E → E} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ ∞ v) {x : E} (hW : DifferentiableAt ℝ W x) :
    HasDerivAt (fun τ ↦ VectorField.pullback ℝ (vectorFieldFlow v τ) W x)
      (VectorField.lieBracket ℝ v W x) 0 := by
  let F : ℝ × E → E := fun p ↦ vectorFieldFlow v p.1 p.2
  have hF_smooth : ContDiff ℝ ∞ F := contDiff_vectorFieldFlow hv hvs
  have hF : ContDiffAt ℝ (minSmoothness ℝ 2) F (0, x) := hF_smooth.contDiffAt.of_le (by simp)
  have hA0 : spatialFDeriv (𝕜 := ℝ) F x 0 = ContinuousLinearMap.id ℝ E := by
    have hdiff : DifferentiableAt ℝ F (0, x) :=
      (hF_smooth.contDiffAt (x := (0, x))).differentiableAt (by simp)
    rw [← fderiv_timeSlice hdiff]
    have hslice : (fun y : E ↦ F (0, y)) = fun y ↦ y := funext fun y ↦ vectorFieldFlow_zero v y
    rw [hslice, fderiv_fun_id]
  have htime : timeFDeriv F 0 = v := funext fun y ↦ by
    have hdiff : DifferentiableAt ℝ F (0, y) :=
      (hF_smooth.contDiffAt (x := (0, y))).differentiableAt (by simp)
    have hd₂ : HasDerivAt (fun s : ℝ ↦ F (s, y)) (v y) 0 := by
      simpa [F, vectorFieldFlow_zero] using hasDerivAt_vectorFieldFlow hv y 0
    exact (hasDerivAt_parameterCurve hdiff).unique hd₂
  have hpull := VectorField.hasDerivAt_parametric_pullback_of_completeSpace
    hF (vectorFieldFlow_zero v x) hA0 hW
  rwa [htime] at hpull

/-- Finite flow-word map `(Φ_{f(idx 0)}^{t 0} ∘ ⋯ ∘ Φ_{f(idx(m-1))}^{t(m-1)}) x₀` of length `m`. -/
def flowWord (f : ι → E → E) : ∀ (m : ℕ), (Fin m → ι) → (Fin m → ℝ) → E → E
  | 0, _, _, x₀ => x₀
  | m + 1, idx, t, x₀ =>
      vectorFieldFlow (f (idx 0)) (t 0) (flowWord f m (idx ∘ Fin.succ) (t ∘ Fin.succ) x₀)
/-- Empty flow word (`m = 0`) is the identity map. -/
@[simp, grind =] theorem flowWord_zero (f : ι → E → E) (idx : Fin 0 → ι) (t : Fin 0 → ℝ)
    (x₀ : E) : flowWord f 0 idx t x₀ = x₀ := by rfl
/-- Successor unfolding of `VectorField.flowWord`. -/
@[simp, grind =] theorem flowWord_succ (f : ι → E → E) (m : ℕ) (idx : Fin (m + 1) → ι)
    (t : Fin (m + 1) → ℝ) (x₀ : E) : flowWord f (m + 1) idx t x₀ =
      vectorFieldFlow (f (idx 0)) (t 0) (flowWord f m (idx ∘ Fin.succ) (t ∘ Fin.succ) x₀) := by rfl
/-- Prepending a single flow step `(i, τ)` via `Fin.cons` applies `vectorFieldFlow (f i) τ`. -/
theorem flowWord_cons (f : ι → E → E) (m : ℕ) (i : ι) (idx : Fin m → ι)
    (τ : ℝ) (t : Fin m → ℝ) (x₀ : E) :
    flowWord f (m + 1) (Fin.cons i idx) (Fin.cons τ t) x₀ =
      vectorFieldFlow (f i) τ (flowWord f m idx t x₀) := by rfl

/-- Reachable control orbit of `x₀` under arbitrary finite forward/backward flow words of `f`. -/
def controlOrbit (f : ι → E → E) (x₀ : E) : Set E :=
  {y : E | ∃ (m : ℕ) (idx : Fin m → ι) (t : Fin m → ℝ), flowWord f m idx t x₀ = y}
/-- Definitional unfolding of `VectorField.controlOrbit`. -/
theorem controlOrbit_def (f : ι → E → E) (x₀ : E) : controlOrbit f x₀ =
    {y : E | ∃ (m : ℕ) (idx : Fin m → ι) (t : Fin m → ℝ), flowWord f m idx t x₀ = y} := by rfl
/-- Membership characterization for `VectorField.controlOrbit`. -/
@[simp, grind =] theorem mem_controlOrbit_iff {f : ι → E → E} {x₀ y : E} :
    y ∈ controlOrbit f x₀ ↔
      ∃ (m : ℕ) (idx : Fin m → ι) (t : Fin m → ℝ), flowWord f m idx t x₀ = y := by rfl
/-- Every point belongs to its own control orbit (`m = 0`). -/
theorem self_mem_controlOrbit (f : ι → E → E) (x₀ : E) : x₀ ∈ controlOrbit f x₀ :=
  ⟨0, Fin.elim0, Fin.elim0, rfl⟩
/-- Composition of two flow words produces a single flow word. -/
theorem exists_flowWord_comp (f : ι → E → E) (m₁ m₂ : ℕ)
    (idx₁ : Fin m₁ → ι) (t₁ : Fin m₁ → ℝ) (idx₂ : Fin m₂ → ι) (t₂ : Fin m₂ → ℝ) :
    ∃ (m : ℕ) (idx : Fin m → ι) (t : Fin m → ℝ),
      ∀ x₀ : E, flowWord f m idx t x₀ =
        flowWord f m₁ idx₁ t₁ (flowWord f m₂ idx₂ t₂ x₀) := by
  induction m₁ with
  | zero => exact ⟨m₂, idx₂, t₂, fun _ ↦ rfl⟩
  | succ m₁ ih =>
    obtain ⟨m', idx', t', h'⟩ := ih (idx₁ ∘ Fin.succ) (t₁ ∘ Fin.succ)
    exact ⟨m' + 1, Fin.cons (idx₁ 0) idx', Fin.cons (t₁ 0) t', fun x₀ ↦ by simp [h' x₀]⟩
/-- Transitivity of control-orbit membership. -/
theorem controlOrbit_trans {f : ι → E → E} {x y z : E}
    (hy : y ∈ controlOrbit f x) (hz : z ∈ controlOrbit f y) : z ∈ controlOrbit f x := by
  rcases hy with ⟨m₂, idx₂, t₂, rfl⟩; rcases hz with ⟨m₁, idx₁, t₁, rfl⟩
  obtain ⟨m, idx, t, h⟩ := exists_flowWord_comp f m₁ m₂ idx₁ t₁ idx₂ t₂
  exact ⟨m, idx, t, h x⟩
/-- Symmetry of control-orbit membership for globally Lipschitz vector fields. -/
theorem controlOrbit_symm {f : ι → E → E}
    (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) {x y : E}
    (hy : y ∈ controlOrbit f x) : x ∈ controlOrbit f y := by
  rcases hy with ⟨m, idx, t, rfl⟩
  induction m generalizing x with
  | zero => exact self_mem_controlOrbit f x
  | succ m ih =>
    set z := flowWord f m (idx ∘ Fin.succ) (t ∘ Fin.succ) x
    obtain ⟨K, hK⟩ := hf_lip (idx 0)
    have hyz : z ∈ controlOrbit f (vectorFieldFlow (f (idx 0)) (t 0) z) :=
      ⟨1, fun _ ↦ idx 0, fun _ ↦ -(t 0), by simp [vectorFieldFlow_neg_apply_self hK]⟩
    exact controlOrbit_trans hyz (ih (idx ∘ Fin.succ) (t ∘ Fin.succ))
/-- Two control orbits coincide whenever one point belongs to the other's orbit. -/
theorem controlOrbit_eq_of_mem {f : ι → E → E}
    (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) {x y : E}
    (hy : y ∈ controlOrbit f x) : controlOrbit f y = controlOrbit f x :=
  Set.ext fun _ ↦ ⟨fun hz ↦ controlOrbit_trans hy hz,
    fun hz ↦ controlOrbit_trans (controlOrbit_symm hf_lip hy) hz⟩
/-- Parameter smoothness `t ↦ flowWord f m idx t x₀` for smooth globally Lipschitz generators. -/
theorem contDiff_flowWord {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (m : ℕ) (idx : Fin m → ι) (x₀ : E) :
    ContDiff ℝ ∞ (fun t : Fin m → ℝ ↦ flowWord f m idx t x₀) := by
  induction m with
  | zero => exact contDiff_const
  | succ m ih =>
    obtain ⟨K, hK⟩ := hf_lip (idx 0)
    have hhead : ContDiff ℝ ∞ (fun t : Fin (m + 1) → ℝ ↦ t 0) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) 0).contDiff
    have htail_lin : ContDiff ℝ ∞ (fun t : Fin (m + 1) → ℝ ↦ t ∘ Fin.succ) :=
      contDiff_pi.mpr fun j ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) ↦ ℝ) j.succ).contDiff
    exact (contDiff_vectorFieldFlow hK (hf_smooth (idx 0))).comp
      (hhead.prodMk ((ih (idx ∘ Fin.succ)).comp htail_lin))
/-- Spatial continuity `x ↦ flowWord f m idx t x` for globally Lipschitz generators. -/
theorem continuous_flowWord_apply {f : ι → E → E}
    (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) (m : ℕ) (idx : Fin m → ι) (t : Fin m → ℝ) :
    Continuous (fun x : E ↦ flowWord f m idx t x) := by
  induction m with
  | zero => exact continuous_id
  | succ m ih =>
    obtain ⟨K, hK⟩ := hf_lip (idx 0)
    exact (continuous_vectorFieldFlow_apply hK (t 0)).comp (ih (idx ∘ Fin.succ) (t ∘ Fin.succ))

end GlobalFlows

/-! ### 3. Sussmann orbit openness and global Chow–Rashevskii reachability -/

section OrbitAndChowRashevskii
open scoped Manifold

private lemma isMIntegralCurve_vectorFieldFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) (x : E) :
    IsMIntegralCurve (I := 𝓘(ℝ, E)) (fun t ↦ vectorFieldFlow v t x)
      (v : Π y : E, TangentSpace 𝓘(ℝ, E) y) := by
  intro t
  exact (hasDerivAt_vectorFieldFlow hv x t).hasFDerivAt.hasMFDerivAt

private lemma mem_flowDomain_of_lipschitzWith {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) (x : E) :
    let v' : Π y : E, TangentSpace 𝓘(ℝ, E) y := v
    (t, x) ∈ TauCeti.flowDomain (I := 𝓘(ℝ, E)) v' := by
  intro v'
  rw [TauCeti.mem_flowDomain (v := v'),
    (isMIntegralCurve_vectorFieldFlow hv x).maximalIntegralCurveInterval_eq_univ
      (vectorFieldFlow_zero v x)]
  exact Set.mem_univ t

private lemma flowOf_eq_vectorFieldFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ ∞ v) (t : ℝ) (x : E) :
    TauCeti.flowOf (I := 𝓘(ℝ, E)) (v : Π y : E, TangentSpace 𝓘(ℝ, E) y) t x =
      vectorFieldFlow v t x := by
  let v' : Π y : E, TangentSpace 𝓘(ℝ, E) y := v
  have hv1 : CMDiff 1 (T% v') :=
    ((contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := v')).2 hvs).of_le (by simp)
  simpa [v', vectorFieldFlow_zero] using
    TauCeti.flowOf_eq_of_isMIntegralCurve (I := 𝓘(ℝ, E)) hv1
      (isMIntegralCurve_vectorFieldFlow hv x) t

/-- For `C^∞`, globally Lipschitz generators `f`, the Euclidean `controlOrbit f x₀` coincides
with the manifold `Manifold.flowOrbit 𝓘(ℝ, E) (Set.range f) x₀`. -/
theorem controlOrbit_eq_flowOrbit {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (x₀ : E) : controlOrbit f x₀ = Manifold.flowOrbit 𝓘(ℝ, E) (Set.range f) x₀ := by
  ext y
  rw [mem_controlOrbit_iff, Manifold.mem_flowOrbit]
  constructor
  · rintro ⟨m, idx, t, rfl⟩
    induction m with
    | zero => exact Manifold.FlowReachable.refl x₀
    | succ m ih =>
      obtain ⟨K, hK⟩ := hf_lip (idx 0)
      have hf0 : (f (idx 0) : Π z : E, TangentSpace 𝓘(ℝ, E) z) ∈
          (Set.range f : Set (Π z : E, TangentSpace 𝓘(ℝ, E) z)) := ⟨idx 0, rfl⟩
      have hstep := Manifold.FlowReachable.single (I := 𝓘(ℝ, E)) hf0
        (mem_flowDomain_of_lipschitzWith hK (t 0) (flowWord f m (idx ∘ Fin.succ) (t ∘ Fin.succ) x₀))
      rw [flowOf_eq_vectorFieldFlow hK (hf_smooth (idx 0))] at hstep
      exact (ih (idx ∘ Fin.succ) (t ∘ Fin.succ)).trans hstep
  · intro hy
    induction hy with
    | refl => exact self_mem_controlOrbit f x₀
    | @tail b c _ hstep ih =>
      rcases hstep with ⟨X, ⟨i, rfl⟩, t, _, rfl⟩
      obtain ⟨K, hK⟩ := hf_lip i
      have hstep' : TauCeti.flowOf (I := 𝓘(ℝ, E))
          (f i : Π z : E, TangentSpace 𝓘(ℝ, E) z) t b ∈ controlOrbit f b :=
        ⟨1, fun _ ↦ i, fun _ ↦ t, by
          simp [flowWord_succ, flowOf_eq_vectorFieldFlow hK (hf_smooth i)]⟩
      exact controlOrbit_trans ih hstep'

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem isClopen_controlOrbit {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ : E) : IsClopen (controlOrbit f x₀) := by
  have hcomplete : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rw [controlOrbit_eq_flowOrbit hf_smooth hf_lip x₀]
  refine Manifold.isClopen_flowOrbit (I := 𝓘(ℝ, E)) (fun X hX ↦ ?_)
    hf_gen.isBracketGeneratingFamily x₀
  rcases hX with ⟨i, rfl⟩
  exact (contMDiff_vectorSpace_iff_contDiff (n := ∞) (V := f i)).2 (hf_smooth i)

/-- **Euclidean Sussmann Orbit Openness Theorem**: if a family `f` of `C^∞`, globally Lipschitz
vector fields on a finite-dimensional real normed space `E` satisfies `IsLieBracketGenerating f`,
then every reachable orbit `controlOrbit f x₀` is open in `E`. -/
theorem isOpen_controlOrbit {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ : E) : IsOpen (controlOrbit f x₀) :=
  (isClopen_controlOrbit hf_smooth hf_lip hf_gen x₀).isOpen

/-- Every control orbit `controlOrbit f x₀` of a smooth, globally Lipschitz, Lie-bracket-generating
family on a finite-dimensional real normed space is closed. -/
theorem isClosed_controlOrbit {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ : E) : IsClosed (controlOrbit f x₀) :=
  (isClopen_controlOrbit hf_smooth hf_lip hf_gen x₀).isClosed

/-- **Euclidean Chow–Rashevskii Global Reachability Theorem**: if `f` is a family of `C^∞`,
globally Lipschitz vector fields on a finite-dimensional real normed space `E` satisfying
`IsLieBracketGenerating f`, then `controlOrbit f x₀ = Set.univ` for every `x₀ : E`. -/
theorem controlOrbit_eq_univ {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ : E) : controlOrbit f x₀ = Set.univ :=
  (isClopen_controlOrbit hf_smooth hf_lip hf_gen x₀).eq_univ ⟨x₀, self_mem_controlOrbit f x₀⟩
/-- Explicit finite flow-word reachability between any two points `x₀, x_f : E`. -/
theorem exists_flowWord_eq {f : ι → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ x_f : E) :
    ∃ (m : ℕ) (idx : Fin m → ι) (t : Fin m → ℝ), flowWord f m idx t x₀ = x_f := by
  have hmem : x_f ∈ controlOrbit f x₀ := by
    rw [controlOrbit_eq_univ hf_smooth hf_lip hf_gen x₀]; exact Set.mem_univ x_f
  exact hmem
/-- Global Chow–Rashevskii reachability under a uniform derivative bound `‖fderiv ℝ (f i) x‖ ≤ L`.
-/
theorem controlOrbit_eq_univ_of_fderiv_le {f : ι → E → E} {L : ℝ}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hL : 0 ≤ L)
    (hf_bound : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ L)
    (hf_gen : IsLieBracketGenerating f) (x₀ : E) : controlOrbit f x₀ = Set.univ :=
  controlOrbit_eq_univ hf_smooth
    (fun i ↦ ⟨Real.toNNReal L,
      lipschitzWith_of_nnNorm_fderiv_le ((hf_smooth i).differentiable (by simp)) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL]; exact hf_bound i x⟩)
    hf_gen x₀
end OrbitAndChowRashevskii

/-! ### 4. Control-linear Carathéodory ODEs and unit-interval constant-speed steering -/

section ControlLinearODE
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Carathéodory trajectory on `[0, T]` of `m'(t) = ∑ i, u_i(t) f_i(m(t))` starting at `x₀`. -/
def IsControlLinearTrajectory {k : ℕ} (f : Fin k → E → E)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (T : ℝ) (x₀ : E) (m : ℝ → E) : Prop :=
  ContinuousOn m (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T, m t = x₀ + ∫ s in (0 : ℝ)..t, ∑ i : Fin k, u s i • f i (m s)
/-- Definitional unfolding of `VectorField.IsControlLinearTrajectory`. -/
theorem isControlLinearTrajectory_def {k : ℕ} (f : Fin k → E → E)
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (T : ℝ) (x₀ : E) (m : ℝ → E) :
    IsControlLinearTrajectory f u T x₀ m = (ContinuousOn m (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, m t = x₀ + ∫ s in (0 : ℝ)..t, ∑ i : Fin k, u s i • f i (m s)) := by rfl
/-- Equivalence unfolding of `VectorField.IsControlLinearTrajectory`. -/
@[simp, grind =] theorem isControlLinearTrajectory_iff {k : ℕ} {f : Fin k → E → E}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {T : ℝ} {x₀ : E} {m : ℝ → E} :
    IsControlLinearTrajectory f u T x₀ m ↔ ContinuousOn m (Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T, m t = x₀ + ∫ s in (0 : ℝ)..t, ∑ i : Fin k, u s i • f i (m s) := by rfl
/-- Initial-value identity `m 0 = x₀` for any control-linear trajectory on `[0, T]` (`0 ≤ T`). -/
theorem IsControlLinearTrajectory.init {k : ℕ} {f : Fin k → E → E}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {T : ℝ} {x₀ : E} {m : ℝ → E}
    (hm : IsControlLinearTrajectory f u T x₀ m) (hT : 0 ≤ T) : m 0 = x₀ := by
  simpa using hm.2 0 ⟨le_rfl, hT⟩
private theorem norm_coord_le {k : ℕ} (w : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    |w i| ≤ ‖w‖ := by simpa using (PiLp.norm_apply_le w i)
omit [NormedSpace ℝ E] in
private theorem continuousOn_Icc_if_le {a b : ℝ}
    {g₁ g₂ : ℝ → E} (hg₁ : ContinuousOn g₁ (Set.Icc 0 a))
    (hg₂ : ContinuousOn g₂ (Set.Icc a b)) (h_eq : g₁ a = g₂ a) :
    ContinuousOn (fun t ↦ if t ≤ a then g₁ t else g₂ t) (Set.Icc 0 b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hf₁ : ContinuousOn (fun x : Set.Icc 0 b ↦ g₁ x.val) {x : Set.Icc 0 b | x.val ≤ a} :=
    hg₁.comp continuous_subtypeVal.continuousOn fun x hx ↦ ⟨x.property.1, hx⟩
  have hf₂ : ContinuousOn (fun x : Set.Icc 0 b ↦ g₂ x.val) {x : Set.Icc 0 b | a ≤ x.val} :=
    hg₂.comp continuous_subtypeVal.continuousOn fun x hx ↦ ⟨hx, x.property.2⟩
  exact continuous_if_le continuous_subtypeVal continuous_const hf₁ hf₂
    fun x hx ↦ by rw [hx, h_eq]
omit [NormedSpace ℝ E] in
private theorem integrableOn_finset_sum_pt {ι' : Type*} (S : Finset ι') {a b : ℝ}
    {g : ι' → ℝ → E} (hg : ∀ i ∈ S, IntegrableOn (g i) (Set.Icc a b) volume) :
    IntegrableOn (fun s ↦ ∑ i ∈ S, g i s) (Set.Icc a b) volume := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hg i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
private theorem integrableOn_controlRHS {k : ℕ} {f : Fin k → E → E}
    (hf_cont : ∀ i, Continuous (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {a b : ℝ} (hu : IntegrableOn u (Set.Icc a b) volume)
    {m : ℝ → E} (hm : ContinuousOn m (Set.Icc a b)) :
    IntegrableOn (fun s ↦ ∑ i : Fin k, u s i • f i (m s)) (Set.Icc a b) volume := by
  refine integrableOn_finset_sum_pt Finset.univ fun i _ ↦ ?_
  have hui : AEStronglyMeasurable (fun s ↦ u s i) (volume.restrict (Set.Icc a b)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin k ↦ ℝ) i).comp_aestronglyMeasurable
      hu.aestronglyMeasurable
  have hfi : AEStronglyMeasurable (fun s ↦ f i (m s)) (volume.restrict (Set.Icc a b)) :=
    ((hf_cont i).comp_continuousOn hm).aestronglyMeasurable measurableSet_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn ((hf_cont i).comp_continuousOn hm)
  refine (hu.norm.const_mul (max B 0)).mono' (hui.smul hfi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul ((hB s hs).trans (le_max_left _ _)) (norm_coord_le (u s) i)
    (abs_nonneg _) (le_max_right _ _)
private theorem glue_controlLinearTrajectory_at {k : ℕ} {f : Fin k → E → E}
    (hf_cont : ∀ i, Continuous (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hu : IntegrableOn u (Set.Icc 0 b) volume)
    {x₀ : E} {m₁ g : ℝ → E} (hm₁ : IsControlLinearTrajectory f u a x₀ m₁)
    (hg_cont : ContinuousOn g (Set.Icc a b)) (hga : g a = m₁ a)
    (hg_eq : ∀ t ∈ Set.Icc a b, g t = m₁ a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (g s)) :
    IsControlLinearTrajectory f u b x₀ (fun t ↦ if t ≤ a then m₁ t else g t) := by
  let m : ℝ → E := fun t ↦ if t ≤ a then m₁ t else g t
  have hm_cont : ContinuousOn m (Set.Icc 0 b) := continuousOn_Icc_if_le hm₁.1 hg_cont hga.symm
  have hm_int := integrableOn_controlRHS hf_cont hu hm_cont
  refine ⟨hm_cont, fun t ht ↦ ?_⟩
  by_cases hta : t ≤ a
  · have hcongr : (∫ s in (0 : ℝ)..t, ∑ i : Fin k, u s i • f i (m s)) =
        ∫ s in (0 : ℝ)..t, ∑ i : Fin k, u s i • f i (m₁ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; have hsa : s ≤ a := hs.2.trans hta
      simp only [m, hsa, ↓reduceIte]
    simp only [m, hta, ↓reduceIte, hcongr]; exact hm₁.2 t ⟨ht.1, hta⟩
  · have hat : a < t := lt_of_not_ge hta
    have h0a : IntervalIntegrable (fun s ↦ ∑ i : Fin k, u s i • f i (m s)) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha).2
        (hm_int.mono_set (Icc_subset_Icc_right hab))
    have hat_i : IntervalIntegrable (fun s ↦ ∑ i : Fin k, u s i • f i (m s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hat.le).2
        (hm_int.mono_set (Icc_subset_Icc ha ht.2))
    have hp1 : (∫ s in (0 : ℝ)..a, ∑ i : Fin k, u s i • f i (m s)) =
        ∫ s in (0 : ℝ)..a, ∑ i : Fin k, u s i • f i (m₁ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ha] at hs; simp only [m, hs.2, ↓reduceIte]
    have hp2 : (∫ s in a..t, ∑ i : Fin k, u s i • f i (m s)) =
        ∫ s in a..t, ∑ i : Fin k, u s i • f i (g s) := by
      rw [intervalIntegral.integral_of_le hat.le, intervalIntegral.integral_of_le hat.le]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hnsa : ¬ s ≤ a := not_le.mpr hs.1; simp only [m, hnsa, ↓reduceIte]
    simp only [hta, ↓reduceIte]
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a hat_i, hp1, hp2,
      ← add_assoc, ← hm₁.2 a ⟨ha, le_rfl⟩]
    exact hg_eq t ⟨hat.le, ht.2⟩
private noncomputable def shortPicardOp {k : ℕ} {f : Fin k → E → E} {K : ℝ≥0}
    (hf_lip : ∀ i, LipschitzWith K (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {a b : ℝ} (hab : a ≤ b) (hu : IntegrableOn u (Set.Icc a b) volume)
    (x_a : E) (y : C(Set.Icc a b, E)) : C(Set.Icc a b, E) where
  toFun t := x_a + ∫ s in a..t.val, ∑ i : Fin k, u s i • f i (IccExtend hab y s)
  continuous_toFun := by
    have hI : IntegrableOn (fun s ↦ ∑ i : Fin k, u s i • f i (IccExtend hab y s))
        (uIcc a b) volume := by
      rw [uIcc_of_le hab]
      exact integrableOn_controlRHS (fun i ↦ (hf_lip i).continuous) hu
        y.continuous.Icc_extend'.continuousOn
    have hprim := intervalIntegral.continuousOn_primitive_interval hI
    rw [uIcc_of_le hab] at hprim
    exact (continuousOn_const.add hprim).comp_continuous continuous_subtypeVal Subtype.prop
private theorem contractingWith_shortPicardOp {k : ℕ} {f : Fin k → E → E}
    {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {a b : ℝ} (hab : a ≤ b) (hu : IntegrableOn u (Set.Icc a b) volume)
    (hsmall : ((k : ℝ) * (K : ℝ)) * ∫ s in a..b, ‖u s‖ ≤ 1 / 2) (x_a : E) :
    ContractingWith (1 / 2 : ℝ≥0) (shortPicardOp hf_lip hab hu x_a) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_⟩
  have hcast : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hcast, ContinuousMap.dist_le (by positivity)]; intro t
  have hint : ∀ y : C(Set.Icc a b, E), IntervalIntegrable
      (fun s ↦ ∑ i : Fin k, u s i • f i (IccExtend hab y s)) volume a t.val := fun y ↦
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.property.1).2
      ((integrableOn_controlRHS (fun i ↦ (hf_lip i).continuous) hu
        y.continuous.Icc_extend'.continuousOn).mono_set (Icc_subset_Icc_right t.property.2))
  have hunorm_at : IntervalIntegrable (fun s ↦ ‖u s‖) volume a t.val :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.property.1).2
      ((hu.mono_set (Icc_subset_Icc_right t.property.2)).norm)
  have hunorm_int_ab : IntervalIntegrable (fun s ↦ ‖u s‖) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hu.norm
  rw [dist_eq_norm]
  change ‖(x_a + ∫ s in a..t.val, ∑ i : Fin k, u s i • f i (IccExtend hab y₁ s)) -
      (x_a + ∫ s in a..t.val, ∑ i : Fin k, u s i • f i (IccExtend hab y₂ s))‖ ≤ _
  rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hint y₁) (hint y₂)]
  calc ‖∫ s in a..t.val, (∑ i : Fin k, u s i • f i (IccExtend hab y₁ s) -
          ∑ i : Fin k, u s i • f i (IccExtend hab y₂ s))‖
      ≤ ∫ s in a..t.val, ((k : ℝ) * (K : ℝ) * dist y₁ y₂) * ‖u s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le t.property.1 ?_ (hunorm_at.const_mul _)
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        have hs' : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.trans t.property.2⟩
        rw [← Finset.sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin k,
            ‖u s i • f i (IccExtend hab y₁ s) - u s i • f i (IccExtend hab y₂ s)‖ ≤
              (K : ℝ) * dist y₁ y₂ * ‖u s‖ := fun i ↦ by
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, IccExtend_of_mem hab _ hs',
            IccExtend_of_mem hab _ hs']
          have hlip := (hf_lip i).norm_sub_le (y₁ ⟨s, hs'⟩) (y₂ ⟨s, hs'⟩)
          have hyd : ‖y₁ ⟨s, hs'⟩ - y₂ ⟨s, hs'⟩‖ ≤ dist y₁ y₂ := by
            rw [← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist (f := y₁) (g := y₂) ⟨s, hs'⟩
          calc |u s i| * ‖f i (y₁ ⟨s, hs'⟩) - f i (y₂ ⟨s, hs'⟩)‖
              ≤ ‖u s‖ * ((K : ℝ) * dist y₁ y₂) :=
                mul_le_mul (norm_coord_le (u s) i)
                  (hlip.trans (mul_le_mul_of_nonneg_left hyd K.coe_nonneg))
                  (norm_nonneg _) (norm_nonneg _)
            _ = (K : ℝ) * dist y₁ y₂ * ‖u s‖ := by ring
        calc ∑ i : Fin k, ‖u s i • f i (IccExtend hab y₁ s) - u s i • f i (IccExtend hab y₂ s)‖
            ≤ ∑ _i : Fin k, ((K : ℝ) * dist y₁ y₂ * ‖u s‖) := Finset.sum_le_sum fun i _ ↦ hterm i
          _ = ((k : ℝ) * (K : ℝ) * dist y₁ y₂) * ‖u s‖ := by simp [mul_assoc]
    _ = (((k : ℝ) * (K : ℝ)) * ∫ s in a..t.val, ‖u s‖) * dist y₁ y₂ := by
        rw [intervalIntegral.integral_const_mul]; ring
    _ ≤ (((k : ℝ) * (K : ℝ)) * ∫ s in a..b, ‖u s‖) * dist y₁ y₂ := by
        have hint_mono : ∫ s in a..t.val, ‖u s‖ ≤ ∫ s in a..b, ‖u s‖ :=
          intervalIntegral.integral_mono_interval le_rfl t.property.1 t.property.2
            (Filter.Eventually.of_forall fun s ↦ norm_nonneg _) hunorm_int_ab
        gcongr
    _ ≤ 1 / 2 * dist y₁ y₂ := mul_le_mul_of_nonneg_right hsmall dist_nonneg
private theorem exists_short_controlLinear [CompleteSpace E] {k : ℕ} {f : Fin k → E → E}
    {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {a b : ℝ} (hab : a ≤ b) (hu : IntegrableOn u (Set.Icc a b) volume)
    (hsmall : ((k : ℝ) * (K : ℝ)) * ∫ s in a..b, ‖u s‖ ≤ 1 / 2) (x_a : E) :
    ∃ g : ℝ → E, ContinuousOn g (Set.Icc a b) ∧ g a = x_a ∧
      ∀ t ∈ Set.Icc a b, g t = x_a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (g s) := by
  let hc := contractingWith_shortPicardOp hf_lip hab hu hsmall x_a
  let y := ContractingWith.fixedPoint _ hc
  have hfix : shortPicardOp hf_lip hab hu x_a y = y := ContractingWith.fixedPoint_isFixedPt _
  have hsol : ∀ t ∈ Set.Icc a b,
      IccExtend hab y t = x_a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (IccExtend hab y s) := by
    intro t ht; rw [IccExtend_of_mem hab _ ht]
    exact (congrArg (fun w : C(Set.Icc a b, E) ↦ w ⟨t, ht⟩) hfix).symm
  exact ⟨IccExtend hab y, y.continuous.Icc_extend'.continuousOn,
    by simpa using hsol a ⟨le_rfl, hab⟩, hsol⟩
private theorem unique_short_controlLinear {k : ℕ} {f : Fin k → E → E}
    {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {a b : ℝ} (hab : a ≤ b) (hu : IntegrableOn u (Set.Icc a b) volume)
    (hsmall : ((k : ℝ) * (K : ℝ)) * ∫ s in a..b, ‖u s‖ ≤ 1 / 2) (x_a : E)
    {g₁ g₂ : ℝ → E} (hg₁ : ContinuousOn g₁ (Set.Icc a b)) (hg₂ : ContinuousOn g₂ (Set.Icc a b))
    (h₁ : ∀ t ∈ Set.Icc a b, g₁ t = x_a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (g₁ s))
    (h₂ : ∀ t ∈ Set.Icc a b, g₂ t = x_a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (g₂ s)) :
    Set.EqOn g₁ g₂ (Set.Icc a b) := by
  let hc := contractingWith_shortPicardOp hf_lip hab hu hsmall x_a
  have hfp : ∀ {g : ℝ → E} (hg : ContinuousOn g (Set.Icc a b)),
      (∀ t ∈ Set.Icc a b, g t = x_a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (g s)) →
      Function.IsFixedPt (shortPicardOp hf_lip hab hu x_a)
        (ContinuousMap.mk ((Set.Icc a b).domRestrict g) hg.domRestrict) := by
    intro g hg hsol; ext t
    let y_g : C(Set.Icc a b, E) := ContinuousMap.mk ((Set.Icc a b).domRestrict g) hg.domRestrict
    change x_a + ∫ s in a..t.val, ∑ i : Fin k, u s i • f i (IccExtend hab y_g s) = g t.val
    rw [hsol t.val t.property]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc a b := uIcc_subset_Icc ⟨le_rfl, hab⟩ t.property hs
    simp [y_g, IccExtend_of_mem hab _ hs']
  have heq := hc.fixedPoint_unique' (hfp hg₁ h₁) (hfp hg₂ h₂)
  exact fun t ht ↦ congrArg (fun w : C(Set.Icc a b, E) ↦ w ⟨t, ht⟩) heq

private theorem exists_mesh_small {k : ℕ} {K : ℝ≥0} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {T : ℝ} (hT : 0 ≤ T) (hu : IntegrableOn u (Set.Icc 0 T) volume) :
    ∃ N : ℕ, 0 < N ∧ ∀ j : ℕ, j < N → ((k : ℝ) * (K : ℝ)) *
      ∫ s in ((j : ℝ) / N * T)..((((j + 1 : ℕ) : ℝ) / N * T)), ‖u s‖ ≤ 1 / 2 := by
  let A : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ‖u s‖
  have hI : IntegrableOn (fun s ↦ ‖u s‖) (uIcc 0 T) volume := by rw [uIcc_of_le hT]; exact hu.norm
  have hA_cont : ContinuousOn A (Set.Icc 0 T) := by
    have h := intervalIntegral.continuousOn_primitive_interval hI; rwa [uIcc_of_le hT] at h
  have hA_unif := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hA_cont)
  set M : ℝ := (k : ℝ) * (K : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ, hmod⟩ := hA_unif (1 / (2 * M)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
  let N := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  refine ⟨N, hN_pos, fun j hj ↦ ?_⟩
  set a := (j : ℝ) / N * T; set b := ((j + 1 : ℕ) : ℝ) / N * T
  have hab : a ≤ b := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN_real.le) hT
  have ha_mem : a ∈ Set.Icc 0 T := ⟨by positivity,
    mul_le_of_le_one_left hT ((div_le_one hN_real).mpr (by exact_mod_cast hj.le))⟩
  have hb_mem : b ∈ Set.Icc 0 T := ⟨by positivity,
    mul_le_of_le_one_left hT ((div_le_one hN_real).mpr (by exact_mod_cast hj))⟩
  have hba_lt : dist a b < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    have hdiff : b - a = T / N := by dsimp [a, b]; push_cast; ring
    rw [hdiff, div_lt_iff₀ hN_real]
    have hlt : T / δ < (N : ℝ) := hN₀.trans (by dsimp [N]; push_cast; linarith)
    linarith [(div_lt_iff₀ hδ).mp hlt]
  have hA_diff : A b - A a = ∫ s in a..b, ‖u s‖ := by
    have h0a : IntervalIntegrable (fun s ↦ ‖u s‖) volume 0 a :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ha_mem.1).2
        ((hu.mono_set (Icc_subset_Icc_right ha_mem.2)).norm)
    have hab_int : IntervalIntegrable (fun s ↦ ‖u s‖) volume a b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
        ((hu.mono_set (Icc_subset_Icc ha_mem.1 hb_mem.2)).norm)
    dsimp [A]; rw [← intervalIntegral.integral_add_adjacent_intervals h0a hab_int]; ring
  have hAb_Aa := hmod b hb_mem a ha_mem (by rwa [dist_comm])
  rw [Real.dist_eq] at hAb_Aa
  have hint_nonneg : 0 ≤ ∫ s in a..b, ‖u s‖ :=
    intervalIntegral.integral_nonneg hab fun s _ ↦ norm_nonneg _
  have hint_lt : ∫ s in a..b, ‖u s‖ < 1 / (2 * M) := by linarith [le_abs_self (A b - A a)]
  calc ((k : ℝ) * (K : ℝ)) * ∫ s in a..b, ‖u s‖
      ≤ M * (1 / (2 * M)) := mul_le_mul (by dsimp [M]; linarith) hint_lt.le hint_nonneg hM_pos.le
    _ = 1 / 2 := by field_simp
private theorem exists_and_eqOn_controlLinearTrajectory [CompleteSpace E] {k : ℕ}
    {f : Fin k → E → E} {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i))
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {T : ℝ} (hT : 0 ≤ T)
    (hu : IntegrableOn u (Set.Icc 0 T) volume) (x₀ : E) :
    (∃ m : ℝ → E, IsControlLinearTrajectory f u T x₀ m) ∧
      ∀ (m₁ m₂ : ℝ → E), IsControlLinearTrajectory f u T x₀ m₁ →
        IsControlLinearTrajectory f u T x₀ m₂ → Set.EqOn m₁ m₂ (Set.Icc 0 T) := by
  obtain ⟨N, hN_pos, hmesh⟩ := exists_mesh_small (k := k) (K := K) hT hu
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let meshPt (j : ℕ) : ℝ := (j : ℝ) / N * T
  have hstep : ∀ j : ℕ, j ≤ N → (∃ m : ℝ → E, IsControlLinearTrajectory f u (meshPt j) x₀ m) ∧
      ∀ (m₁ m₂ : ℝ → E), IsControlLinearTrajectory f u T x₀ m₁ →
        IsControlLinearTrajectory f u T x₀ m₂ → Set.EqOn m₁ m₂ (Set.Icc 0 (meshPt j)) := by
    intro j hj; induction j with
    | zero =>
      refine ⟨⟨fun _ ↦ x₀, continuousOn_const, fun t ht ↦ ?_⟩, fun m₁ m₂ hm₁ hm₂ t ht ↦ ?_⟩
      · have ht0 : t = 0 := le_antisymm (by simpa [meshPt] using ht.2) ht.1; subst ht0; simp
      · have ht0 : t = 0 := le_antisymm (by simpa [meshPt] using ht.2) ht.1
        subst ht0; rw [hm₁.init hT, hm₂.init hT]
    | succ j ih =>
      obtain ⟨⟨m_prev, hm_prev⟩, heq_prev_all⟩ := ih (Nat.le_of_succ_le hj)
      set a := meshPt j; set b := meshPt (j + 1)
      have ha_nonneg : 0 ≤ a := by dsimp [a, meshPt]; positivity
      have hab : a ≤ b := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN_real.le) hT
      have hb_le_T : b ≤ T :=
        mul_le_of_le_one_left hT ((div_le_one hN_real).mpr (by exact_mod_cast hj))
      obtain ⟨g, hg_cont, hga, hg_eq⟩ := exists_short_controlLinear hf_lip hab
        (hu.mono_set (Icc_subset_Icc ha_nonneg hb_le_T))
        (hmesh j (Nat.lt_of_succ_le hj)) (m_prev a)
      refine ⟨⟨_, glue_controlLinearTrajectory_at (fun i ↦ (hf_lip i).continuous) ha_nonneg hab
        (hu.mono_set (Icc_subset_Icc_right hb_le_T)) hm_prev hg_cont hga hg_eq⟩,
        fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
      have heq_prev := heq_prev_all m₁ m₂ hm₁ hm₂
      have hma : m₁ a = m₂ a := heq_prev ⟨ha_nonneg, le_rfl⟩
      have hsub : ∀ {m : ℝ → E}, IsControlLinearTrajectory f u T x₀ m →
          ∀ t ∈ Set.Icc a b, m t = m a + ∫ s in a..t, ∑ i : Fin k, u s i • f i (m s) := by
        intro m hm t ht
        have hm_int := integrableOn_controlRHS (fun i ↦ (hf_lip i).continuous) hu hm.1
        have h0a : IntervalIntegrable (fun s ↦ ∑ i : Fin k, u s i • f i (m s)) volume 0 a :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ha_nonneg).2
            (hm_int.mono_set (Icc_subset_Icc_right (hab.trans hb_le_T)))
        have hat : IntervalIntegrable (fun s ↦ ∑ i : Fin k, u s i • f i (m s)) volume a t :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).2
            (hm_int.mono_set (Icc_subset_Icc ha_nonneg (ht.2.trans hb_le_T)))
        rw [hm.2 t ⟨ha_nonneg.trans ht.1, ht.2.trans hb_le_T⟩,
          hm.2 a ⟨ha_nonneg, hab.trans hb_le_T⟩,
          ← intervalIntegral.integral_add_adjacent_intervals h0a hat, add_assoc]
      have heq_ab : Set.EqOn m₁ m₂ (Set.Icc a b) :=
        unique_short_controlLinear hf_lip hab (hu.mono_set (Icc_subset_Icc ha_nonneg hb_le_T))
          (hmesh j (Nat.lt_of_succ_le hj)) (m₁ a)
          (hm₁.1.mono (Icc_subset_Icc ha_nonneg hb_le_T))
          (hm₂.1.mono (Icc_subset_Icc ha_nonneg hb_le_T))
          (hsub hm₁) (fun t ht ↦ hma ▸ hsub hm₂ t ht)
      exact fun t ht ↦ if hta : t ≤ a then heq_prev ⟨ht.1, hta⟩ else
        heq_ab ⟨le_of_not_ge hta, ht.2⟩
  obtain ⟨⟨m, hm⟩, heqN⟩ := hstep N le_rfl
  have hmeshN : meshPt N = T := by dsimp [meshPt]; field_simp
  exact ⟨⟨m, hmeshN ▸ hm⟩, fun m₁ m₂ hm₁ hm₂ ↦ hmeshN ▸ heqN m₁ m₂ hm₁ hm₂⟩
/-- **Carathéodory global existence** for the control-linear ODE on `[0, T]` with globally
`K`-Lipschitz vector fields and Bochner-integrable control `u`. -/
theorem exists_isControlLinearTrajectory [CompleteSpace E] {k : ℕ} {f : Fin k → E → E}
    {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {T : ℝ} (hT : 0 ≤ T) (hu : IntegrableOn u (Set.Icc 0 T) volume) (x₀ : E) :
    ∃ m : ℝ → E, IsControlLinearTrajectory f u T x₀ m :=
  (exists_and_eqOn_controlLinearTrajectory hf_lip hT hu x₀).1
/-- **Carathéodory global existence** for `u ∈ L²([0, T], ℝ^k)`. -/
theorem exists_isControlLinearTrajectory_of_memLp [CompleteSpace E] {k : ℕ}
    {f : Fin k → E → E} {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i))
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {T : ℝ} (hT : 0 ≤ T)
    (hu : MemLp u 2 (volume.restrict (Set.Icc 0 T))) (x₀ : E) :
    ∃ m : ℝ → E, IsControlLinearTrajectory f u T x₀ m :=
  exists_isControlLinearTrajectory hf_lip hT (hu.integrable one_le_two) x₀
/-- **Carathéodory uniqueness**: any two trajectories of the control-linear ODE on `[0, T]` with
globally `K`-Lipschitz vector fields and Bochner-integrable control `u` agree on `Set.Icc 0 T`. -/
theorem isControlLinearTrajectory_eqOn [CompleteSpace E] {k : ℕ} {f : Fin k → E → E}
    {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i)) {u : ℝ → EuclideanSpace ℝ (Fin k)}
    {T : ℝ} (hT : 0 ≤ T) (hu : IntegrableOn u (Set.Icc 0 T) volume) {x₀ : E}
    {m₁ m₂ : ℝ → E} (hm₁ : IsControlLinearTrajectory f u T x₀ m₁)
    (hm₂ : IsControlLinearTrajectory f u T x₀ m₂) : Set.EqOn m₁ m₂ (Set.Icc 0 T) :=
  (exists_and_eqOn_controlLinearTrajectory hf_lip hT hu x₀).2 m₁ m₂ hm₁ hm₂
/-- **Carathéodory uniqueness** specialized to `u ∈ L²([0, T], ℝ^k)`. -/
theorem isControlLinearTrajectory_eqOn_of_memLp [CompleteSpace E] {k : ℕ}
    {f : Fin k → E → E} {K : ℝ≥0} (hf_lip : ∀ i, LipschitzWith K (f i))
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {T : ℝ} (hT : 0 ≤ T)
    (hu : MemLp u 2 (volume.restrict (Set.Icc 0 T))) {x₀ : E}
    {m₁ m₂ : ℝ → E} (hm₁ : IsControlLinearTrajectory f u T x₀ m₁)
    (hm₂ : IsControlLinearTrajectory f u T x₀ m₂) : Set.EqOn m₁ m₂ (Set.Icc 0 T) :=
  isControlLinearTrajectory_eqOn hf_lip hT (hu.integrable one_le_two) hm₁ hm₂

/-! ### 5. Unit-speed step concatenation and unit-interval constant-speed steering -/

section ConstantSpeedSteering
private theorem flowWord_eq_foldl [CompleteSpace E] {k : ℕ} (f : Fin k → E → E) :
    ∀ (m : ℕ) (idx : Fin m → Fin k) (t : Fin m → ℝ), ∃ L : List (Fin k × ℝ),
      ∀ x₀ : E, L.foldl (fun x p ↦ vectorFieldFlow (f p.1) p.2 x) x₀ = flowWord f m idx t x₀
  | 0, _, _ => ⟨[], fun _ ↦ rfl⟩
  | m + 1, idx, t => by
      obtain ⟨L_tail, htail⟩ := flowWord_eq_foldl f m (idx ∘ Fin.succ) (t ∘ Fin.succ)
      refine ⟨L_tail ++ [(idx 0, t 0)], fun x₀ ↦ ?_⟩
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, htail x₀, flowWord_succ]
private theorem foldl_filter_ne_zero [CompleteSpace E] {k : ℕ} (f : Fin k → E → E) :
    ∀ (L : List (Fin k × ℝ)) (x₀ : E),
      (L.filter (fun p ↦ decide (p.2 ≠ 0))).foldl (fun x p ↦ vectorFieldFlow (f p.1) p.2 x) x₀ =
        L.foldl (fun x p ↦ vectorFieldFlow (f p.1) p.2 x) x₀
  | [], _ => rfl
  | (i, τ) :: rest, x₀ => by
      by_cases hτ : τ = 0
      · subst hτ; simpa using foldl_filter_ne_zero f rest x₀
      · simpa [hτ] using foldl_filter_ne_zero f rest (vectorFieldFlow (f i) τ x₀)
private theorem single_step_unit_steering [CompleteSpace E] {k : ℕ} {f : Fin k → E → E}
    (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) (i : Fin k) (τ : ℝ) (x₀ : E) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → E), StronglyMeasurable u ∧ (∀ t : ℝ, ‖u t‖ = 1) ∧
      IsControlLinearTrajectory f u |τ| x₀ m ∧ m |τ| = vectorFieldFlow (f i) τ x₀ := by
  obtain ⟨K, hK⟩ := hf_lip i
  set sgn : ℝ := if 0 ≤ τ then 1 else -1
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_mul : sgn * |τ| = τ := by
    dsimp [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let v₀ : EuclideanSpace ℝ (Fin k) := sgn • EuclideanSpace.single i (1 : ℝ)
  have hv₀_norm : ‖v₀‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hsgn_abs, one_mul,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin k)).1 i]
  let u : ℝ → EuclideanSpace ℝ (Fin k) := fun _ ↦ v₀
  let m : ℝ → E := fun t ↦ vectorFieldFlow (f i) (sgn * t) x₀
  have hm_deriv : ∀ s : ℝ, HasDerivAt m (sgn • f i (m s)) s := fun s ↦ by
    simpa [m, Function.comp_def, mul_comm] using
      (hasDerivAt_vectorFieldFlow hK x₀ (sgn * s)).scomp s ((hasDerivAt_id s).const_mul sgn)
  have hm_cont : Continuous m := continuous_iff_continuousAt.mpr fun s ↦ (hm_deriv s).continuousAt
  have hsum_eq : ∀ s : ℝ, (∑ j : Fin k, u s j • f j (m s)) = sgn • f i (m s) := fun s ↦ by
    have hcoord : ∀ j : Fin k, u s j = if j = i then sgn else 0 := fun j ↦ by
      simp [u, v₀, PiLp.single_apply, mul_ite]
    simp_rw [hcoord, ite_smul, zero_smul]; simp
  refine ⟨u, m, stronglyMeasurable_const, fun _ ↦ hv₀_norm,
    ⟨hm_cont.continuousOn, fun t _ ↦ ?_⟩, by simp [m, hsgn_mul]⟩
  simp_rw [hsum_eq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hm_deriv s)
    ((continuous_const.smul (hK.continuous.comp hm_cont)).intervalIntegrable 0 t)]
  have hm0 : m 0 = x₀ := by simp [m]
  rw [hm0, add_sub_cancel]
private theorem append_unit_steering {k : ℕ} {f : Fin k → E → E}
    (hf_cont : ∀ i, Continuous (f i)) {T₁ T₂ : ℝ} (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) {x₀ x₁ x₂ : E}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin k)} {m₁ m₂ : ℝ → E}
    (hu₁_meas : StronglyMeasurable u₁) (hu₁_norm : ∀ t : ℝ, ‖u₁ t‖ = 1)
    (hm₁ : IsControlLinearTrajectory f u₁ T₁ x₀ m₁) (hm₁_end : m₁ T₁ = x₁)
    (hu₂_meas : StronglyMeasurable u₂) (hu₂_norm : ∀ t : ℝ, ‖u₂ t‖ = 1)
    (hm₂ : IsControlLinearTrajectory f u₂ T₂ x₁ m₂) (hm₂_end : m₂ T₂ = x₂) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → E), StronglyMeasurable u ∧ (∀ t : ℝ, ‖u t‖ = 1) ∧
      IsControlLinearTrajectory f u (T₁ + T₂) x₀ m ∧ m (T₁ + T₂) = x₂ := by
  let u : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ if t ≤ T₁ then u₁ t else u₂ (t - T₁)
  let g : ℝ → E := fun t ↦ m₂ (t - T₁)
  have hu_meas : StronglyMeasurable u := StronglyMeasurable.ite measurableSet_Iic hu₁_meas
    (hu₂_meas.comp_measurable (measurable_id.sub_const T₁))
  have hu_norm : ∀ t : ℝ, ‖u t‖ = 1 := fun t ↦ by dsimp [u]; split_ifs <;> simp [hu₁_norm, hu₂_norm]
  have hu_int : IntegrableOn u (Set.Icc 0 (T₁ + T₂)) volume :=
    (MemLp.of_bound hu_meas.aestronglyMeasurable 1
      (.of_forall fun t ↦ (hu_norm t).le)).integrable le_rfl
  have hm₁_u : IsControlLinearTrajectory f u T₁ x₀ m₁ := ⟨hm₁.1, fun t ht ↦ by
    have hc : (∫ s in (0 : ℝ)..t, ∑ j : Fin k, u s j • f j (m₁ s)) =
        ∫ s in (0 : ℝ)..t, ∑ j : Fin k, u₁ s j • f j (m₁ s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht.1] at hs; have hsT₁ : s ≤ T₁ := hs.2.trans ht.2
      simp only [u, hsT₁, ↓reduceIte]
    rw [hc]; exact hm₁.2 t ht⟩
  have hg_cont : ContinuousOn g (Set.Icc T₁ (T₁ + T₂)) :=
    hm₂.1.comp (continuous_id.sub continuous_const).continuousOn
      fun _ ht ↦ ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  have hg_eq : ∀ t ∈ Set.Icc T₁ (T₁ + T₂),
      g t = m₁ T₁ + ∫ s in T₁..t, ∑ j : Fin k, u s j • f j (g s) := by
    intro t ht
    have hp2 : (∫ s in T₁..t, ∑ j : Fin k, u s j • f j (g s)) =
        ∫ r in (0 : ℝ)..(t - T₁), ∑ j : Fin k, u₂ r j • f j (m₂ r) := by
      have hp2a : (∫ s in T₁..t, ∑ j : Fin k, u s j • f j (g s)) =
          ∫ s in T₁..t, ∑ j : Fin k, u₂ (s - T₁) j • f j (m₂ (s - T₁)) := by
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hns : ¬ s ≤ T₁ := not_le.mpr hs.1; simp only [u, g, hns, ↓reduceIte]
      rw [hp2a, intervalIntegral.integral_comp_sub_right
        (fun r ↦ ∑ j : Fin k, u₂ r j • f j (m₂ r)) T₁, sub_self]
    rw [hp2, hm₁_end]
    exact hm₂.2 (t - T₁) ⟨sub_nonneg.mpr ht.1, sub_le_iff_le_add'.mpr ht.2⟩
  refine ⟨u, _, hu_meas, hu_norm,
    glue_controlLinearTrajectory_at hf_cont hT₁.le (by linarith) hu_int hm₁_u hg_cont
      (by simp [g, hm₁_end, hm₂.init hT₂.le]) hg_eq, ?_⟩
  have hn : ¬ T₁ + T₂ ≤ T₁ := by linarith
  simp only [g, hn, ↓reduceIte, add_sub_cancel_left, hm₂_end]
private theorem list_unit_steering [CompleteSpace E] {k : ℕ} {f : Fin k → E → E}
    (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i)) :
    ∀ (steps : List (Fin k × ℝ)), steps ≠ [] → (∀ p ∈ steps, p.2 ≠ 0) → ∀ x₀ : E,
      ∃ (C : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → E),
        0 < C ∧ StronglyMeasurable u ∧ (∀ t : ℝ, ‖u t‖ = 1) ∧
          IsControlLinearTrajectory f u C x₀ m ∧
          m C = steps.foldl (fun x p ↦ vectorFieldFlow (f p.1) p.2 x) x₀
  | [], hne, _, _ => absurd rfl hne
  | [(i, τ)], _, hnz, x₀ => by
      have hτ : τ ≠ 0 := hnz (i, τ) (List.mem_singleton.mpr rfl)
      obtain ⟨u, m, hu_meas, hu_norm, hm, hm_end⟩ := single_step_unit_steering hf_lip i τ x₀
      exact ⟨|τ|, u, m, abs_pos.mpr hτ, hu_meas, hu_norm, hm, hm_end⟩
  | (i, τ) :: p₂ :: rest, _, hnz, x₀ => by
      have hτ : τ ≠ 0 := hnz (i, τ) (List.mem_cons_self ..)
      obtain ⟨u₁, m₁, hu₁_meas, hu₁_norm, hm₁, hm₁_end⟩ := single_step_unit_steering hf_lip i τ x₀
      obtain ⟨C₂, u₂, m₂, hC₂_pos, hu₂_meas, hu₂_norm, hm₂, hm₂_end⟩ :=
        list_unit_steering hf_lip (p₂ :: rest) (List.cons_ne_nil p₂ rest)
          (fun q hq ↦ hnz q (List.mem_cons_of_mem _ hq)) (vectorFieldFlow (f i) τ x₀)
      obtain ⟨u, m, hu_meas, hu_norm, hm, hm_end⟩ :=
        append_unit_steering (fun j ↦ (hf_lip j).choose_spec.continuous) (abs_pos.mpr hτ) hC₂_pos
          hu₁_meas hu₁_norm hm₁ hm₁_end hu₂_meas hu₂_norm hm₂ hm₂_end
      exact ⟨|τ| + C₂, u, m, add_pos (abs_pos.mpr hτ) hC₂_pos, hu_meas, hu_norm, hm, hm_end⟩
/-- **Unit-Interval Constant-Speed Control-Linear Steering**: if `f : Fin k → E → E` (`0 < k`) is a
family of `C^∞`, globally Lipschitz, Lie-bracket-generating vector fields on a finite-dimensional
real normed space `E`, then for any `x₀, x_f : E` there exist a strongly measurable control
`u : ℝ → EuclideanSpace ℝ (Fin k)`, a trajectory `m : ℝ → E`, and `C > 0` such that
`u ∈ L²([0, 1], ℝ^k)`, `‖u t‖ = C` on `[0, 1]`, `IsControlLinearTrajectory f u 1 x₀ m`,
`m 0 = x₀`, and `m 1 = x_f`. -/
theorem exists_const_norm_control_steering [FiniteDimensional ℝ E] {k : ℕ} (hk : 0 < k)
    {f : Fin k → E → E} (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i))
    (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ x_f : E) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → E) (C : ℝ),
      0 < C ∧ StronglyMeasurable u ∧ MemLp u 2 (volume.restrict (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = C) ∧
      IsControlLinearTrajectory f u 1 x₀ m ∧ m 0 = x₀ ∧ m 1 = x_f := by
  obtain ⟨m_len, idx, t_word, hword⟩ := exists_flowWord_eq hf_smooth hf_lip hf_gen x₀ x_f
  obtain ⟨L_raw, hL_raw⟩ := flowWord_eq_foldl f m_len idx t_word
  let L_filt := L_raw.filter (fun p ↦ decide (p.2 ≠ 0))
  have hfilt_eq : L_filt.foldl (fun x p ↦ vectorFieldFlow (f p.1) p.2 x) x₀ = x_f := by
    rw [foldl_filter_ne_zero f L_raw x₀, hL_raw x₀, hword]
  let i₀ : Fin k := ⟨0, hk⟩
  let steps : List (Fin k × ℝ) :=
    if L_filt = [] then [(i₀, (1 / 2 : ℝ)), (i₀, -(1 / 2 : ℝ))] else L_filt
  have hsteps_ne : steps ≠ [] := by dsimp [steps]; split_ifs with h <;> simp [h]
  have hsteps_nz : ∀ p ∈ steps, p.2 ≠ 0 := by
    dsimp [steps]; split_ifs with h
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> norm_num
    · intro p hp; simpa [L_filt] using (List.mem_filter.mp hp).2
  have hsteps_end : steps.foldl (fun x p ↦ vectorFieldFlow (f p.1) p.2 x) x₀ = x_f := by
    dsimp [steps]; split_ifs with h
    · have hx_eq : x₀ = x_f := by simpa [h] using hfilt_eq
      obtain ⟨K₀, hK₀⟩ := hf_lip i₀; simp [hx_eq, vectorFieldFlow_neg_apply_self hK₀]
    · exact hfilt_eq
  obtain ⟨C, u₀, m₀, hC_pos, hu₀_meas, hu₀_norm, hm₀, hm₀_end⟩ :=
    list_unit_steering hf_lip steps hsteps_ne hsteps_nz x₀
  rw [hsteps_end] at hm₀_end
  let u : ℝ → EuclideanSpace ℝ (Fin k) := fun t ↦ C • u₀ (C * t)
  let m : ℝ → E := fun t ↦ m₀ (C * t)
  have hu_meas : StronglyMeasurable u :=
    (hu₀_meas.comp_measurable (measurable_const.mul measurable_id)).const_smul C
  have hu_norm_all : ∀ t : ℝ, ‖u t‖ = C := fun t ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hC_pos, hu₀_norm (C * t), mul_one]
  have hu_memLp : MemLp u 2 (volume.restrict (Set.Icc 0 1)) :=
    MemLp.of_bound hu_meas.aestronglyMeasurable C (.of_forall fun t ↦ (hu_norm_all t).le)
  have hm_cont : ContinuousOn m (Set.Icc 0 1) :=
    hm₀.1.comp (continuous_const.mul continuous_id).continuousOn
      fun _ ht ↦ ⟨mul_nonneg hC_pos.le ht.1, mul_le_of_le_one_right hC_pos.le ht.2⟩
  have hm_traj : IsControlLinearTrajectory f u 1 x₀ m := ⟨hm_cont, fun t ht ↦ by
    have hsmul : (fun s : ℝ ↦ ∑ j : Fin k, u s j • f j (m s)) =
        fun s : ℝ ↦ C • (∑ j : Fin k, u₀ (C * s) j • f j (m₀ (C * s))) := funext fun s ↦ by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [u, m, smul_smul]
    rw [hsmul, intervalIntegral.integral_smul,
      intervalIntegral.integral_comp_mul_left
        (fun r ↦ ∑ j : Fin k, u₀ r j • f j (m₀ r)) hC_pos.ne',
      mul_zero, smul_inv_smul₀ hC_pos.ne']
    exact hm₀.2 (C * t) ⟨mul_nonneg hC_pos.le ht.1, mul_le_of_le_one_right hC_pos.le ht.2⟩⟩
  exact ⟨u, m, C, hC_pos, hu_meas, hu_memLp, fun t _ ↦ hu_norm_all t, hm_traj,
    by simp [m, hm₀.init hC_pos.le], by simp [m, hm₀_end]⟩
/-- Variant of `exists_const_norm_control_steering` when `0 < Module.finrank ℝ E`: `0 < k` is
derived automatically from `IsLieBracketGenerating f`. -/
theorem exists_const_norm_control_steering_of_finrank_pos [FiniteDimensional ℝ E]
    (hdim : 0 < Module.finrank ℝ E) {k : ℕ} {f : Fin k → E → E}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hf_lip : ∀ i, ∃ K : ℝ≥0, LipschitzWith K (f i))
    (hf_gen : IsLieBracketGenerating f) (x₀ x_f : E) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → E) (C : ℝ),
      0 < C ∧ StronglyMeasurable u ∧ MemLp u 2 (volume.restrict (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = C) ∧
      IsControlLinearTrajectory f u 1 x₀ m ∧ m 0 = x₀ ∧ m 1 = x_f := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hdim
  obtain ⟨i₀⟩ := hf_gen.nonempty_index
  exact exists_const_norm_control_steering (Nat.pos_of_ne_zero (Fin.pos i₀).ne')
    hf_smooth hf_lip hf_gen x₀ x_f
/-- Euclidean specialization of `exists_const_norm_control_steering` on `EuclideanSpace ℝ (Fin n)`
under a uniform Fréchet derivative bound `‖fderiv ℝ (f i) x‖ ≤ L`. -/
theorem exists_const_norm_control_steering_euclidean {n k : ℕ} (hk : 0 < k)
    {f : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ}
    (hf_smooth : ∀ i, ContDiff ℝ ∞ (f i)) (hL : 0 ≤ L)
    (hf_bound : ∀ i x, ‖fderiv ℝ (f i) x‖ ≤ L) (hf_gen : IsLieBracketGenerating f)
    (x₀ x_f : EuclideanSpace ℝ (Fin n)) :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin k)) (m : ℝ → EuclideanSpace ℝ (Fin n)) (C : ℝ),
      0 < C ∧ StronglyMeasurable u ∧ MemLp u 2 (volume.restrict (Set.Icc 0 1)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖u t‖ = C) ∧
      IsControlLinearTrajectory f u 1 x₀ m ∧ m 0 = x₀ ∧ m 1 = x_f :=
  exists_const_norm_control_steering hk hf_smooth
    (fun i ↦ ⟨Real.toNNReal L,
      lipschitzWith_of_nnNorm_fderiv_le ((hf_smooth i).differentiable (by simp)) fun x ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal L hL]; exact hf_bound i x⟩)
    hf_gen x₀ x_f
end ConstantSpeedSteering
end ControlLinearODE

/-! ### 6. Step-two Heisenberg benchmark and hypothesis-sharpness witnesses -/

section Benchmarks
private def heisenbergLinear0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ !₂[0, 0, -(p 1) / 2]
      map_add' := fun p q ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c p ↦ by ext j; fin_cases j <;> simp; ring }
private def heisenbergLinear1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p ↦ !₂[0, 0, p 0 / 2]
      map_add' := fun p q ↦ by ext j; fin_cases j <;> simp; ring
      map_smul' := fun c p ↦ by ext j; fin_cases j <;> simp; ring }
/-- Two-input affine Heisenberg control vector fields on `EuclideanSpace ℝ (Fin 3)`:
`X₀(x, y, z) = (1, 0, -y/2)` and `X₁(x, y, z) = (0, 1, x/2)`. -/
def heisenbergControlField : Fin 2 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun p ↦ (!₂[(1 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) + heisenbergLinear0 p
  | 1 => fun p ↦ (!₂[(0 : ℝ), 1, 0] : EuclideanSpace ℝ (Fin 3)) + heisenbergLinear1 p
/-- Coordinate formula for `heisenbergControlField 0`. -/
@[simp, grind =] theorem heisenbergControlField_zero_apply (p : EuclideanSpace ℝ (Fin 3)) :
    heisenbergControlField 0 p = !₂[(1 : ℝ), 0, -(p 1) / 2] := by
  ext j; fin_cases j <;> simp [heisenbergControlField, heisenbergLinear0]
/-- Coordinate formula for `heisenbergControlField 1`. -/
@[simp, grind =] theorem heisenbergControlField_one_apply (p : EuclideanSpace ℝ (Fin 3)) :
    heisenbergControlField 1 p = !₂[(0 : ℝ), 1, p 0 / 2] := by
  ext j; fin_cases j <;> simp [heisenbergControlField, heisenbergLinear1]
/-- Both Heisenberg control vector fields are `C^∞` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_heisenbergControlField (i : Fin 2) : ContDiff ℝ ∞ (heisenbergControlField i) := by
  fin_cases i
  · exact contDiff_const.add heisenbergLinear0.contDiff
  · exact contDiff_const.add heisenbergLinear1.contDiff
private theorem fderiv_heisenbergControlField_zero (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (heisenbergControlField 0) p = heisenbergLinear0 := by
  have h : HasFDerivAt (heisenbergControlField 0) heisenbergLinear0 p :=
    (heisenbergLinear0.hasFDerivAt (x := p)).const_add (!₂[(1 : ℝ), 0, 0])
  exact h.fderiv
private theorem fderiv_heisenbergControlField_one (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (heisenbergControlField 1) p = heisenbergLinear1 := by
  have h : HasFDerivAt (heisenbergControlField 1) heisenbergLinear1 p :=
    (heisenbergLinear1.hasFDerivAt (x := p)).const_add (!₂[(0 : ℝ), 1, 0])
  exact h.fderiv
/-- Uniform derivative bound `‖fderiv ℝ (heisenbergControlField i) p‖ ≤ 1` on `ℝ³`. -/
theorem norm_fderiv_heisenbergControlField_le (i : Fin 2) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖fderiv ℝ (heisenbergControlField i) p‖ ≤ 1 := by
  fin_cases i
  · change ‖fderiv ℝ (heisenbergControlField 0) p‖ ≤ 1; rw [fderiv_heisenbergControlField_zero]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    have hw : ‖heisenbergLinear0 w‖ = |-(w 1) / 2| := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, heisenbergLinear0, Real.sqrt_sq_eq_abs]
    rw [hw, abs_div, abs_neg, Nat.abs_ofNat, one_mul]; linarith [norm_coord_le w 1, norm_nonneg w]
  · change ‖fderiv ℝ (heisenbergControlField 1) p‖ ≤ 1; rw [fderiv_heisenbergControlField_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
    have hw : ‖heisenbergLinear1 w‖ = |w 0 / 2| := by
      rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
      simp [Fin.sum_univ_three, heisenbergLinear1, Real.sqrt_sq_eq_abs]
    rw [hw, abs_div, Nat.abs_ofNat, one_mul]; linarith [norm_coord_le w 0, norm_nonneg w]
/-- The Lie bracket `[X₀, X₁]` of the Heisenberg control vector fields is identically `(0, 0, 1)`.
-/
@[simp] theorem lieBracket_heisenbergControlField (p : EuclideanSpace ℝ (Fin 3)) :
    VectorField.lieBracket ℝ (heisenbergControlField 0) (heisenbergControlField 1) p =
      !₂[(0 : ℝ), 0, 1] := by
  rw [VectorField.lieBracket, fderiv_heisenbergControlField_zero,
    fderiv_heisenbergControlField_one]
  ext j; fin_cases j <;> simp [heisenbergLinear0, heisenbergLinear1]; norm_num
/-- At `0`, the horizontal span of `heisenbergControlField` is strictly smaller than `ℝ³`. -/
theorem span_heisenbergControlField_zero_ne_top :
    Submodule.span ℝ (Set.range fun i : Fin 2 ↦ heisenbergControlField i 0) ≠ ⊤ := by
  intro htop
  let Pz : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (2 : Fin 3)).toLinearMap
  have hle : Submodule.span ℝ (Set.range fun i : Fin 2 ↦ heisenbergControlField i 0) ≤ Pz := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> simp [Pz]
  rw [htop] at hle
  have hz : (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈ Pz := hle Submodule.mem_top
  simp [Pz] at hz
/-- The two-input Heisenberg control system satisfies `IsLieBracketGenerating` on `ℝ³`. -/
theorem isLieBracketGenerating_heisenbergControlField :
    IsLieBracketGenerating heisenbergControlField := by
  intro p; rw [eq_top_iff]; intro w _
  have hX0 := apply_mem_lieAlgebraSpanAt heisenbergControlField 0 p
  have hX1 := apply_mem_lieAlgebraSpanAt heisenbergControlField 1 p
  have hZ : (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) ∈
      lieAlgebraSpanAt heisenbergControlField p :=
    Submodule.subset_span ⟨_, .bracket (.base ⟨0, rfl⟩) (.base ⟨1, rfl⟩),
      lieBracket_heisenbergControlField p⟩
  have hdecomp : w = w 0 • heisenbergControlField 0 p + w 1 • heisenbergControlField 1 p +
      (w 2 + (w 0 * p 1 - w 1 * p 0) / 2) • (!₂[(0 : ℝ), 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
    ext j; fin_cases j <;> simp; ring
  rw [hdecomp]
  exact add_mem (add_mem (Submodule.smul_mem _ _ hX0) (Submodule.smul_mem _ _ hX1))
    (Submodule.smul_mem _ _ hZ)
/-- Rank-one constant vector field `Y(x, y) = (1, 0)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRankOneField : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0 => fun _ ↦ (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))
/-- Coordinate formula for `planarRankOneField 0`. -/
@[simp, grind =] theorem planarRankOneField_zero_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planarRankOneField 0 p = !₂[(1 : ℝ), 0] := by rfl
private theorem inLieClosure_planarRankOneField_const {W : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)} (hW : InLieClosure (Set.range planarRankOneField) W) :
    ∃ c : ℝ, W = fun _ ↦ !₂[c, 0] := by
  induction hW with
  | base hV => rcases hV with ⟨i, rfl⟩; fin_cases i; exact ⟨1, rfl⟩
  | bracket _ _ ihU ihV =>
    rcases ihU with ⟨c₁, rfl⟩; rcases ihV with ⟨c₂, rfl⟩
    refine ⟨0, ?_⟩; ext p j; fin_cases j <;> simp [VectorField.lieBracket]
/-- `planarRankOneField` does not satisfy `IsLieBracketGenerating` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_isLieBracketGenerating_planarRankOneField :
    ¬ IsLieBracketGenerating planarRankOneField := by
  intro hgen
  let Py : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
    LinearMap.ker (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  have hle : lieAlgebraSpanAt planarRankOneField 0 ≤ Py := by
    rw [lieAlgebraSpanAt_def, Submodule.span_le]; rintro w ⟨W, hW, rfl⟩
    obtain ⟨c, rfl⟩ := inLieClosure_planarRankOneField_const hW; simp [Py]
  rw [hgen 0] at hle
  have hy : (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∈ Py := hle Submodule.mem_top
  simp [Py] at hy
/-- Sharpness of `IsLieBracketGenerating`: `(0, 1)` is unreachable from `0` under
`planarRankOneField`. -/
theorem not_mem_controlOrbit_planarRankOneField :
    (!₂[(0 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) ∉ controlOrbit planarRankOneField 0 := by
  have hflow : ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
      vectorFieldFlow (planarRankOneField 0) t x = x + !₂[t, 0] := by
    intro t x
    have hlip : LipschitzWith 0 (planarRankOneField 0) := LipschitzWith.const _
    rw [vectorFieldFlow_eq_globalSolution hlip]
    let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ x + id s • e₀
    have hγ : ∀ s : ℝ, HasDerivAt γ (planarRankOneField 0 (γ s)) s := fun s ↦ by
      have hd : HasDerivAt γ ((1 : ℝ) • e₀) s := ((hasDerivAt_id s).smul_const e₀).const_add x
      simpa only [one_smul, planarRankOneField_zero_apply] using hd
    have heq := congrFun (ODE.eq_globalSolution (planarRankOneField 0) hlip hγ) t
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0] at heq; rw [← heq]; ext j; fin_cases j <;> simp [γ, e₀]
  have hword_snd : ∀ (m : ℕ) (idx : Fin m → Fin 1) (t : Fin m → ℝ)
      (x : EuclideanSpace ℝ (Fin 2)), (flowWord planarRankOneField m idx t x) 1 = x 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      intro idx t x; have hi : idx 0 = 0 := Subsingleton.elim _ _
      simp [flowWord_succ, hi, hflow, ih]
  rintro ⟨m, idx, t, h_eq⟩
  have := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) h_eq
  rw [hword_snd] at this; norm_num at this
/-- On `EuclideanSpace ℝ (Fin 0)` with `k = 0`, `IsLieBracketGenerating` holds vacuously. -/
theorem isLieBracketGenerating_fin_zero
    (f : Fin 0 → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) :
    IsLieBracketGenerating f := fun _ ↦ Subsingleton.elim _ _
/-- Sharpness of `0 < k` in `exists_const_norm_control_steering`: when `k = 0`, no control
`u : ℝ → EuclideanSpace ℝ (Fin 0)` can achieve `0 < C = ‖u 0‖`. -/
theorem not_exists_pos_norm_control_fin_zero :
    ¬ ∃ (u : ℝ → EuclideanSpace ℝ (Fin 0)) (C : ℝ), 0 < C ∧ ‖u 0‖ = C := by
  rintro ⟨u, C, hC, hnorm⟩
  have hu0 : u 0 = 0 := Subsingleton.elim _ _
  rw [hu0, norm_zero] at hnorm; linarith
end Benchmarks
end VectorField

module

public import PaperLib.SetTheory.Descriptive.EffrosWijsman

import Mathlib.Analysis.Normed.Operator.NormedSpace
import TauCeti.MeasureTheory.MeasurableSpace.Selection
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Subspace Lifting, Cantor Closed Spans, Castaing Selectors, and Bossard's Theorem

This module develops subspace lifting, Cantor-parameterized closed linear spans, Castaing dense
Borel-measurable selector sequences via Kuratowski–Ryll-Nardzewski selection
(`TauCeti.exists_measurable_forall_mem`), and Bossard's theorem on the analyticity of continuous
linear isomorphism on `ClosedSubmodule 𝕜 X`:
1. **Subspace lifting and Cantor closed spans**: `ClosedSubmodule.liftSubmodule`, its order
   embedding `ClosedSubmodule.liftSubmoduleOrderEmbedding`, Effros Borel measurable embedding
   `ClosedSubmodule.measurableEmbedding_liftSubmodule`, linear isometric equivalence
   `ClosedSubmodule.liftSubmoduleLinearIsometryEquiv`, and Borel measurability of
   `ClosedSubmodule.closedSpanCantor`.
2. **Castaing dense selectors and Bossard's theorem**: Borel-measurable dense selector sequences
   `ClosedSubmodule.denseSelectorSeq`, the continuous linear isomorphism relation
   `ClosedSubmodule.IsomorphicRel`, and Bossard's theorem establishing that `IsomorphicRel` is the
   projection of a Borel subset of a standard Borel product and is `MeasureTheory.AnalyticSet` in
   `(ClosedSubmodule 𝕜 X, wijsmanTopology 𝕜 X)²` as well as along any Borel subspace coding such as
   `closedSpanCantor`.

## Main declarations

- `ClosedSubmodule.liftSubmodule`, `ClosedSubmodule.liftSubmoduleOrderEmbedding`,
  `ClosedSubmodule.measurableEmbedding_liftSubmodule`,
  `ClosedSubmodule.liftSubmoduleLinearIsometryEquiv`: subspace lifting and Effros/isometric
  embeddings.
- `ClosedSubmodule.closedSpanSeq`, `ClosedSubmodule.closedSpanCantor`,
  `ClosedSubmodule.measurable_closedSpanCantor`: Borel measurability of Cantor-indexed closed
  linear spans.
- `ClosedSubmodule.denseSelectorSeq`, `ClosedSubmodule.measurable_denseSelectorSeq`,
  `ClosedSubmodule.denseSelectorSeq_mem`, `ClosedSubmodule.closure_range_denseSelectorSeq_eq`:
  Castaing dense Borel selector sequences via `TauCeti.exists_measurable_forall_mem`.
- `ClosedSubmodule.IsomorphicRel`,
  `ClosedSubmodule.exists_measurableSet_fst_image_eq_isomorphicRel`,
  `ClosedSubmodule.analyticSet_wijsmanTopology_isomorphicRel`,
  `ClosedSubmodule.analyticSet_preimage_isomorphicRel_of_measurable`,
  `ClosedSubmodule.analyticSet_closedSpanCantor_isomorphicRel`: Bossard's theorem on analyticity of
  closed-subspace isomorphism.

## References

* Tomasz Kania, Jarosław Swaczyna, *The $π$-property of a Banach space along a filter*,
  arXiv:2508.21242 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Function TopologicalSpace Filter MeasureTheory
open scoped Topology NNReal

namespace ClosedSubmodule

/-! ### Subspace lifting and Cantor-parameterized closed linear spans -/

section SubspaceLifting
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X]

/-- Pushforward of `Z : ClosedSubmodule 𝕜 W` (`W : ClosedSubmodule 𝕜 X`) to a closed submodule of
the ambient topological module `X`. -/
@[expose]
def liftSubmodule (W : ClosedSubmodule 𝕜 X) (Z : ClosedSubmodule 𝕜 W) : ClosedSubmodule 𝕜 X where
  toSubmodule := Z.toSubmodule.map W.toSubmodule.subtype
  isClosed' := by
    rw [Submodule.carrier_eq_coe]
    exact (Topology.IsClosedEmbedding.subtypeVal W.isClosed).isClosedMap _ Z.isClosed

theorem liftSubmodule_def (W : ClosedSubmodule 𝕜 X) (Z : ClosedSubmodule 𝕜 W) :
    liftSubmodule W Z =
      { toSubmodule := Z.toSubmodule.map W.toSubmodule.subtype
        isClosed' := by
          rw [Submodule.carrier_eq_coe]
          exact (Topology.IsClosedEmbedding.subtypeVal W.isClosed).isClosedMap _ Z.isClosed } := rfl

@[simp, grind =] theorem coe_liftSubmodule (W : ClosedSubmodule 𝕜 X) (Z : ClosedSubmodule 𝕜 W) :
    (liftSubmodule W Z : Set X) = Subtype.val '' (Z : Set W) := rfl

@[simp, grind =] theorem toSubmodule_liftSubmodule (W : ClosedSubmodule 𝕜 X)
    (Z : ClosedSubmodule 𝕜 W) :
    (liftSubmodule W Z).toSubmodule = Z.toSubmodule.map W.toSubmodule.subtype := rfl

@[simp, grind =] theorem mem_liftSubmodule_iff {W : ClosedSubmodule 𝕜 X} {Z : ClosedSubmodule 𝕜 W}
    {x : X} : x ∈ liftSubmodule W Z ↔ ∃ hx : x ∈ W, (⟨x, hx⟩ : W) ∈ Z :=
  ⟨by rintro ⟨⟨_, hyW⟩, hyZ, rfl⟩; exact ⟨hyW, hyZ⟩, fun ⟨hxW, hxZ⟩ ↦ ⟨⟨x, hxW⟩, hxZ, rfl⟩⟩

@[simp, grind =] theorem liftSubmodule_bot [T1Space X] (W : ClosedSubmodule 𝕜 X) :
    liftSubmodule W ⊥ = ⊥ := by ext x; simp

@[simp, grind =] theorem liftSubmodule_top (W : ClosedSubmodule 𝕜 X) :
    liftSubmodule W ⊤ = W := by ext x; simp

/-- Every lifted submodule `liftSubmodule W Z` is contained in `W`. -/
theorem liftSubmodule_le (W : ClosedSubmodule 𝕜 X) (Z : ClosedSubmodule 𝕜 W) :
    liftSubmodule W Z ≤ W := by rintro _ ⟨y, -, rfl⟩; exact y.property

/-- Order embedding `ClosedSubmodule 𝕜 W ↪o ClosedSubmodule 𝕜 X` induced by `liftSubmodule W`. -/
@[expose]
def liftSubmoduleOrderEmbedding (W : ClosedSubmodule 𝕜 X) :
    ClosedSubmodule 𝕜 W ↪o ClosedSubmodule 𝕜 X where
  toFun := liftSubmodule W
  inj' Z₁ Z₂ h := by
    ext ⟨x, hx⟩; simpa [mem_liftSubmodule_iff, hx] using SetLike.ext_iff.mp h x
  map_rel_iff' {Z₁ Z₂} :=
    ⟨fun h y hy ↦ by
      have hmem : (y : X) ∈ liftSubmodule W Z₂ := h ⟨y, hy, rfl⟩
      simpa [mem_liftSubmodule_iff, y.property] using hmem,
     by rintro h _ ⟨y, hy, rfl⟩; exact ⟨y, h hy, rfl⟩⟩

theorem toFun_liftSubmoduleOrderEmbedding (W : ClosedSubmodule 𝕜 X) :
    (liftSubmoduleOrderEmbedding W : ClosedSubmodule 𝕜 W → ClosedSubmodule 𝕜 X) =
      liftSubmodule W := rfl

@[simp, grind =] theorem liftSubmoduleOrderEmbedding_apply (W : ClosedSubmodule 𝕜 X)
    (Z : ClosedSubmodule 𝕜 W) :
    liftSubmoduleOrderEmbedding W Z = liftSubmodule W Z := rfl

@[simp, grind =] theorem range_liftSubmodule (W : ClosedSubmodule 𝕜 X) :
    range (liftSubmodule W) = Iic W := by
  ext V; simp only [mem_range, mem_Iic]
  refine ⟨by rintro ⟨Z, rfl⟩; exact liftSubmodule_le W Z, fun hVW ↦ ⟨V.comap W.toSubmodule.subtypeL,
    SetLike.ext fun x ↦ ?_⟩⟩
  rw [mem_liftSubmodule_iff]; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hVW hx, hx⟩⟩

/-- The Effros Borel $\sigma$-algebra on `ClosedSubmodule 𝕜 W` equals the pullback of the ambient
Effros Borel $\sigma$-algebra along `liftSubmodule W`. -/
theorem effrosMeasurableSpace_comap_liftSubmodule (W : ClosedSubmodule 𝕜 X) :
    (inferInstance : MeasurableSpace (ClosedSubmodule 𝕜 W)) =
      MeasurableSpace.comap (liftSubmodule W) inferInstance := by
  have hW : (inferInstance : MeasurableSpace (ClosedSubmodule 𝕜 W)) =
      effrosMeasurableSpace 𝕜 W := rfl
  have hX : (inferInstance : MeasurableSpace (ClosedSubmodule 𝕜 X)) =
      effrosMeasurableSpace 𝕜 X := rfl
  rw [hW, hX, effrosMeasurableSpace_def, effrosMeasurableSpace_def,
    MeasurableSpace.comap_generateFrom]
  congr 1
  have hpre (U : Set X) : liftSubmodule W ⁻¹' effrosLowerSet 𝕜 U =
      effrosLowerSet 𝕜 ((Subtype.val : W → X) ⁻¹' U) := by
    ext Z; simp only [mem_preimage, mem_effrosLowerSet_iff, Set.Nonempty, mem_inter_iff,
      SetLike.mem_coe, mem_liftSubmodule_iff]
    exact ⟨fun ⟨x, ⟨hxW, hxZ⟩, hxU⟩ ↦ ⟨⟨x, hxW⟩, hxZ, hxU⟩,
      fun ⟨⟨x, hxW⟩, hxZ, hxU⟩ ↦ ⟨x, ⟨hxW, hxZ⟩, hxU⟩⟩
  ext S; simp only [mem_ofPred_eq, mem_image]
  exact ⟨by rintro ⟨V, hV, rfl⟩; rcases isOpen_induced_iff.mp hV with ⟨U, hU, rfl⟩
            exact ⟨effrosLowerSet 𝕜 U, ⟨U, hU, rfl⟩, hpre U⟩,
    by rintro ⟨_, ⟨U, hU, rfl⟩, rfl⟩
       exact ⟨(Subtype.val : W → X) ⁻¹' U, hU.preimage continuous_subtypeVal, hpre U⟩⟩

/-- For every `W : ClosedSubmodule 𝕜 X`, `liftSubmodule W` is a `MeasurableEmbedding` for the
Effros Borel $\sigma$-algebras. -/
theorem measurableEmbedding_liftSubmodule (W : ClosedSubmodule 𝕜 X) :
    MeasurableEmbedding (liftSubmodule W) where
  injective := (liftSubmoduleOrderEmbedding W).injective
  measurable := by rw [measurable_iff_comap_le, ← effrosMeasurableSpace_comap_liftSubmodule W]
  measurableSet_image' {S} hS := by
    have hcomap : @MeasurableSet (ClosedSubmodule 𝕜 W)
        (MeasurableSpace.comap (liftSubmodule W) inferInstance) S :=
      effrosMeasurableSpace_comap_liftSubmodule W ▸ hS
    rcases hcomap with ⟨T, hT, rfl⟩
    rw [image_preimage_eq_inter_range, range_liftSubmodule]
    exact hT.inter (measurableSet_Iic W)

/-- Effros measurability of `liftSubmodule W`. -/
@[fun_prop] theorem measurable_liftSubmodule (W : ClosedSubmodule 𝕜 X) :
    Measurable (liftSubmodule W) := (measurableEmbedding_liftSubmodule W).measurable

end SubspaceLifting

section ContinuousLinearSpan
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X]
  [ContinuousAdd X] [ContinuousConstSMul 𝕜 X]

variable (𝕜) in
/-- Closed linear span `(Submodule.span 𝕜 (e '' A)).closure` in `ClosedSubmodule 𝕜 X` of `e : ℕ → X`
over `A : Set ℕ`. -/
@[expose]
def closedSpanSeq (e : ℕ → X) (A : Set ℕ) : ClosedSubmodule 𝕜 X :=
  (Submodule.span 𝕜 (e '' A)).closure

theorem closedSpanSeq_def (e : ℕ → X) (A : Set ℕ) :
    closedSpanSeq 𝕜 e A = (Submodule.span 𝕜 (e '' A)).closure := rfl

@[simp, grind =] theorem coe_closedSpanSeq (e : ℕ → X) (A : Set ℕ) :
    (closedSpanSeq 𝕜 e A : Set X) = closure (Submodule.span 𝕜 (e '' A) : Set X) := rfl

@[simp, grind =] theorem toSubmodule_closedSpanSeq (e : ℕ → X) (A : Set ℕ) :
    (closedSpanSeq 𝕜 e A).toSubmodule = (Submodule.span 𝕜 (e '' A)).topologicalClosure := rfl

/-- Generator membership `e n ∈ closedSpanSeq 𝕜 e A` for `n ∈ A`. -/
theorem mem_closedSpanSeq_of_mem (e : ℕ → X) {A : Set ℕ} {n : ℕ} (hn : n ∈ A) :
    e n ∈ closedSpanSeq 𝕜 e A := subset_closure (Submodule.subset_span ⟨n, hn, rfl⟩)

/-- Monotonicity of `closedSpanSeq 𝕜 e` in `A : Set ℕ`. -/
theorem closedSpanSeq_mono (e : ℕ → X) {A B : Set ℕ} (hAB : A ⊆ B) :
    closedSpanSeq 𝕜 e A ≤ closedSpanSeq 𝕜 e B := closure_mono (Submodule.span_mono (image_mono hAB))

variable (𝕜) in
/-- Closed linear span `[e_n ∣ x n = true]` parameterized by Cantor space `x : ℕ → Bool`. -/
@[expose]
def closedSpanCantor (e : ℕ → X) (x : ℕ → Bool) : ClosedSubmodule 𝕜 X :=
  closedSpanSeq 𝕜 e {n : ℕ | x n = true}

theorem closedSpanCantor_def (e : ℕ → X) :
    closedSpanCantor 𝕜 e = fun x ↦ closedSpanSeq 𝕜 e {n : ℕ | x n = true} := rfl

@[simp, grind =] theorem closedSpanCantor_apply (e : ℕ → X) (x : ℕ → Bool) :
    closedSpanCantor 𝕜 e x = closedSpanSeq 𝕜 e {n : ℕ | x n = true} := rfl

/-- For every open `U : Set X`, `closedSpanCantor 𝕜 e ⁻¹' effrosLowerSet 𝕜 U` is open in
`ℕ → Bool`. -/
theorem isOpen_preimage_closedSpanCantor_effrosLowerSet (e : ℕ → X) {U : Set X} (hU : IsOpen U) :
    IsOpen (closedSpanCantor 𝕜 e ⁻¹' effrosLowerSet 𝕜 U) := by
  rw [isOpen_iff_forall_mem_open]; intro x hx
  simp only [mem_preimage, closedSpanCantor_apply, mem_effrosLowerSet_iff, coe_closedSpanSeq] at hx
  rcases hx with ⟨u, huClos, huU⟩
  rcases mem_closure_iff.mp huClos U hU huU with ⟨v, hvU, hvSpan⟩
  rw [SetLike.mem_coe, Finsupp.mem_span_image_iff_linearCombination] at hvSpan
  rcases hvSpan with ⟨l, hl, rfl⟩
  refine ⟨{y : ℕ → Bool | ∀ n ∈ l.support, y n = true}, fun y hy ↦ ?_, ?_,
    fun n hn ↦ (Finsupp.mem_supported 𝕜 l).mp hl hn⟩
  · simp only [mem_preimage, closedSpanCantor_apply, mem_effrosLowerSet_iff, coe_closedSpanSeq]
    refine ⟨Finsupp.linearCombination 𝕜 e l, subset_closure ?_, hvU⟩
    rw [SetLike.mem_coe, Finsupp.mem_span_image_iff_linearCombination]
    exact ⟨l, (Finsupp.mem_supported 𝕜 l).mpr fun n hn ↦ hy n hn, rfl⟩
  · have hEq : {y : ℕ → Bool | ∀ n ∈ l.support, y n = true} =
        ⋂ n ∈ (l.support : Set ℕ), (fun y : ℕ → Bool ↦ y n) ⁻¹' {true} := by ext y; simp
    exact hEq ▸ l.support.finite_toSet.isOpen_biInter fun n _ ↦
      (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n)

/-- Borel measurability of `closedSpanCantor 𝕜 e : (ℕ → Bool) → ClosedSubmodule 𝕜 X`. -/
@[fun_prop] theorem measurable_closedSpanCantor (e : ℕ → X) :
    Measurable (closedSpanCantor 𝕜 e) := by
  refine measurable_generateFrom ?_; rintro _ ⟨U, hU, rfl⟩
  exact (isOpen_preimage_closedSpanCantor_effrosLowerSet e hU).measurableSet

end ContinuousLinearSpan

section NormedSubspaceLift
variable {𝕜 X : Type*} [NormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Linear isometric equivalence between `Z : ClosedSubmodule 𝕜 W` and `liftSubmodule W Z`. -/
@[expose]
def liftSubmoduleLinearIsometryEquiv (W : ClosedSubmodule 𝕜 X) (Z : ClosedSubmodule 𝕜 W) :
    Z ≃ₗᵢ[𝕜] liftSubmodule W Z where
  toFun z := ⟨(z.val : X), mem_liftSubmodule_iff.mpr ⟨z.val.property, z.property⟩⟩
  invFun x := ⟨⟨x.val, (mem_liftSubmodule_iff.mp x.property).1⟩,
    (mem_liftSubmodule_iff.mp x.property).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext; rfl
  right_inv x := by ext; rfl
  norm_map' _ := rfl

@[simp, grind =] theorem coe_liftSubmoduleLinearIsometryEquiv_apply (W : ClosedSubmodule 𝕜 X)
    (Z : ClosedSubmodule 𝕜 W) (z : Z) :
    ((liftSubmoduleLinearIsometryEquiv W Z z : liftSubmodule W Z) : X) = (z.val : X) := rfl

@[simp, grind =] theorem coe_liftSubmoduleLinearIsometryEquiv_symm_apply (W : ClosedSubmodule 𝕜 X)
    (Z : ClosedSubmodule 𝕜 W) (x : liftSubmodule W Z) :
    (((liftSubmoduleLinearIsometryEquiv W Z).symm x : Z).val : X) = (x : X) := rfl

end NormedSubspaceLift

/-! ### Continuous linear isomorphism and Castaing dense Borel selectors -/

section IsomorphicRelBasic
variable {𝕜 X : Type*} [Semiring 𝕜] [AddCommMonoid X] [TopologicalSpace X] [Module 𝕜 X]

/-- Two closed submodules `Y, Z : ClosedSubmodule 𝕜 X` satisfy `IsomorphicRel Y Z` if there exists
a continuous `𝕜`-linear equivalence `Y ≃L[𝕜] Z`. -/
@[expose]
def IsomorphicRel (Y Z : ClosedSubmodule 𝕜 X) : Prop := Nonempty (Y ≃L[𝕜] Z)

theorem isomorphicRel_def (Y Z : ClosedSubmodule 𝕜 X) :
    IsomorphicRel Y Z = Nonempty (Y ≃L[𝕜] Z) := rfl

@[simp, grind =] theorem isomorphicRel_iff {Y Z : ClosedSubmodule 𝕜 X} :
    IsomorphicRel Y Z ↔ Nonempty (Y ≃L[𝕜] Z) := Iff.rfl

@[refl] theorem isomorphicRel_refl (Y : ClosedSubmodule 𝕜 X) : IsomorphicRel Y Y :=
  ⟨ContinuousLinearEquiv.refl 𝕜 Y⟩

@[symm] theorem isomorphicRel_symm {Y Z : ClosedSubmodule 𝕜 X} (h : IsomorphicRel Y Z) :
    IsomorphicRel Z Y := let ⟨T⟩ := h; ⟨T.symm⟩

@[trans] theorem isomorphicRel_trans {Y Z W : ClosedSubmodule 𝕜 X}
    (h₁ : IsomorphicRel Y Z) (h₂ : IsomorphicRel Z W) : IsomorphicRel Y W :=
  let ⟨T₁⟩ := h₁; let ⟨T₂⟩ := h₂; ⟨T₁.trans T₂⟩

/-- `IsomorphicRel` is an equivalence relation on `ClosedSubmodule 𝕜 X`. -/
theorem equivalence_isomorphicRel : Equivalence (@IsomorphicRel 𝕜 X _ _ _ _) :=
  ⟨isomorphicRel_refl, isomorphicRel_symm, isomorphicRel_trans⟩

end IsomorphicRelBasic

section CastaingSelectors
variable {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeparableSpace X] [CompleteSpace X]

private noncomputable def castaingBallSet (n : ℕ) (Y : ClosedSubmodule 𝕜 X) : Set X :=
  have _ : Nonempty X := ⟨0⟩
  let B := Metric.ball (denseSeq X (Nat.unpair n).1) (1 / (((Nat.unpair n).2 : ℝ) + 1))
  @ite _ (((Y : Set X) ∩ B).Nonempty) (Classical.propDecidable _) (closure ((Y : Set X) ∩ B)) Y

private lemma exists_castaingBallSelector (n : ℕ) :
    ∃ f : ClosedSubmodule 𝕜 X → X,
      @Measurable (ClosedSubmodule 𝕜 X) X inferInstance (borel X) f ∧
        ∀ Y, f Y ∈ castaingBallSet n Y := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  have _ : Nonempty X := ⟨0⟩
  let B := Metric.ball (denseSeq X (Nat.unpair n).1) (1 / (((Nat.unpair n).2 : ℝ) + 1))
  refine TauCeti.exists_measurable_forall_mem (M := castaingBallSet n)
    (fun Y ↦ by dsimp [castaingBallSet]; split_ifs <;> [exact isClosed_closure; exact Y.isClosed])
    (fun Y ↦ by
      dsimp [castaingBallSet]; split_ifs with hne
      · exact hne.closure
      · exact Y.coe_nonempty)
    (fun U hU ↦ ?_)
  have hEq : {Y : ClosedSubmodule 𝕜 X | (castaingBallSet n Y ∩ U).Nonempty} =
      (effrosLowerSet 𝕜 B ∩ effrosLowerSet 𝕜 (B ∩ U)) ∪
        ((effrosLowerSet 𝕜 B)ᶜ ∩ effrosLowerSet 𝕜 U) := by
    ext Y
    simp only [castaingBallSet, mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff,
      mem_effrosLowerSet_iff]
    by_cases hYB : ((Y : Set X) ∩ B).Nonempty
    · simp only [B, hYB, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false,
        closure_inter_open_nonempty_iff hU, inter_assoc]
    · simp only [B, hYB, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]
  rw [hEq]
  exact ((measurableSet_effrosLowerSet Metric.isOpen_ball).inter
    (measurableSet_effrosLowerSet (Metric.isOpen_ball.inter hU))).union
    ((measurableSet_effrosLowerSet Metric.isOpen_ball).compl.inter
      (measurableSet_effrosLowerSet hU))

variable (𝕜 X) in
/-- Sequence of Effros-Borel measurable Castaing selectors
`denseSelectorSeq 𝕜 X : ℕ → ClosedSubmodule 𝕜 X → X` extracted via
`TauCeti.exists_measurable_forall_mem` so that `{denseSelectorSeq 𝕜 X n Y | n : ℕ}` is dense in `Y`
for every `Y : ClosedSubmodule 𝕜 X`. -/
noncomputable def denseSelectorSeq (n : ℕ) : ClosedSubmodule 𝕜 X → X :=
  (exists_castaingBallSelector (𝕜 := 𝕜) (X := X) n).choose

/-- Each Castaing selector `denseSelectorSeq 𝕜 X n` is Borel measurable from `ClosedSubmodule 𝕜 X`
to `X`. -/
theorem measurable_denseSelectorSeq [MeasurableSpace X] [BorelSpace X] (n : ℕ) :
    Measurable (denseSelectorSeq 𝕜 X n) := by
  borelize X
  exact (exists_castaingBallSelector (𝕜 := 𝕜) (X := X) n).choose_spec.1

private lemma denseSelectorSeq_mem_castaingBallSet (n : ℕ) (Y : ClosedSubmodule 𝕜 X) :
    denseSelectorSeq 𝕜 X n Y ∈ castaingBallSet n Y :=
  (exists_castaingBallSelector (𝕜 := 𝕜) (X := X) n).choose_spec.2 Y

/-- For every `n : ℕ` and `Y : ClosedSubmodule 𝕜 X`, `denseSelectorSeq 𝕜 X n Y ∈ Y`. -/
theorem denseSelectorSeq_mem (n : ℕ) (Y : ClosedSubmodule 𝕜 X) :
    denseSelectorSeq 𝕜 X n Y ∈ Y := by
  have hmem := denseSelectorSeq_mem_castaingBallSet n Y
  dsimp only [castaingBallSet] at hmem
  split_ifs at hmem with hne
  · exact closure_minimal inter_subset_left Y.isClosed hmem
  · exact hmem

/-- For every `Y : ClosedSubmodule 𝕜 X`, `closure (range fun n ↦ denseSelectorSeq 𝕜 X n Y) = Y`. -/
theorem closure_range_denseSelectorSeq_eq (Y : ClosedSubmodule 𝕜 X) :
    closure (range fun n : ℕ ↦ denseSelectorSeq 𝕜 X n Y) = (Y : Set X) := by
  have _ : Nonempty X := ⟨0⟩
  refine Subset.antisymm
    (closure_minimal (by rintro _ ⟨n, rfl⟩; exact denseSelectorSeq_mem n Y) Y.isClosed)
    fun y hy ↦ Metric.mem_closure_range_iff.mpr fun ε hε ↦ ?_
  rcases exists_nat_one_div_lt (half_pos hε) with ⟨m, hm⟩
  have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  rcases (denseRange_denseSeq X).exists_dist_lt y hr with ⟨i, hi⟩
  let n := Nat.pair i m
  have hmem : denseSelectorSeq 𝕜 X n Y ∈ castaingBallSet (Nat.pair i m) Y :=
    denseSelectorSeq_mem_castaingBallSet n Y
  have hne : ((Y : Set X) ∩ Metric.ball (denseSeq X i) (1 / ((m : ℝ) + 1))).Nonempty :=
    ⟨y, hy, Metric.mem_ball.mpr hi⟩
  simp only [castaingBallSet, Nat.unpair_pair, hne, ↓reduceIte] at hmem
  have hcb : denseSelectorSeq 𝕜 X n Y ∈ Metric.closedBall (denseSeq X i) (1 / ((m : ℝ) + 1)) :=
    (closure_mono inter_subset_right).trans Metric.closure_ball_subset_closedBall hmem
  rw [Metric.mem_closedBall, dist_comm] at hcb
  refine ⟨n, ?_⟩
  have htri := dist_triangle y (denseSeq X i) (denseSelectorSeq 𝕜 X n Y)
  linarith

@[simp, grind =] theorem denseSelectorSeq_bot (n : ℕ) : denseSelectorSeq 𝕜 X n ⊥ = 0 :=
  mem_bot.mp (denseSelectorSeq_mem n ⊥)

end CastaingSelectors

/-! ### Dense Lipschitz extension and Bossard's analyticity theorem -/

section DenseLipschitzAndBossard

private lemma eq_of_lipschitz_dense_approx {A B : Type*}
    [NormedAddCommGroup A] [NormedAddCommGroup B]
    {s : ℕ → A} (hs : DenseRange s) {v : ℕ → B} {F : A → B} {C : ℝ}
    (hFs : ∀ p : ℕ, F (s p) = v p) (hFlip : ∀ a₁ a₂ : A, ‖F a₁ - F a₂‖ ≤ C * ‖a₁ - a₂‖)
    (hC : 0 ≤ C) {a : A} {b : B} (hb : ∀ p : ℕ, ‖b - v p‖ ≤ C * ‖a - s p‖) :
    F a = b := by
  refine eq_of_sub_eq_zero (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_))
  rw [zero_add]
  have hC1 : 0 < C + 1 := by positivity
  rcases hs.exists_dist_lt a (div_pos hε (mul_pos zero_lt_two hC1)) with ⟨p, hp⟩
  rw [dist_eq_norm] at hp
  have hp1 : ‖F a - v p‖ ≤ C * ‖a - s p‖ := hFs p ▸ hFlip a (s p)
  have hp2 : ‖v p - b‖ ≤ C * ‖a - s p‖ := norm_sub_rev b (v p) ▸ hb p
  have htri := norm_sub_le_norm_sub_add_norm_sub (F a) (v p) b
  calc ‖F a - b‖ ≤ 2 * (C * ‖a - s p‖) := by linarith
    _ ≤ 2 * ((C + 1) * ‖a - s p‖) := by nlinarith [norm_nonneg (a - s p)]
    _ ≤ 2 * ((C + 1) * (ε / (2 * (C + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.le hC1.le) zero_le_two
    _ = ε := by field_simp

private lemma exists_lipschitz_extension_of_dense {Y Z : Type*}
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] [CompleteSpace Z]
    {u : ℕ → Y} (hu : DenseRange u) {z : ℕ → Z} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ m n : ℕ, ‖z m - z n‖ ≤ C * ‖u m - u n‖) :
    ∃ T : Y → Z, (∀ n : ℕ, T (u n) = z n) ∧ ∀ y₁ y₂ : Y, ‖T y₁ - T y₂‖ ≤ C * ‖y₁ - y₂‖ := by
  choose idx hidx using fun (y : Y) (k : ℕ) ↦
    hu.exists_dist_lt y (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))
  have hcauchy : ∀ y : Y, CauchySeq (fun k ↦ z (idx y k)) := fun y ↦ by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hC1 : 0 < C + 1 := by positivity
    rcases exists_nat_one_div_lt (div_pos hε (mul_pos zero_lt_two hC1)) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    have h1 : ‖u (idx y m) - u (idx y n)‖ < 2 * (1 / ((N : ℝ) + 1)) := by
      rw [← dist_eq_norm]
      have hd1 := (hidx y m).trans_le hm'; have hd2 := (hidx y n).trans_le hn'
      have htri := dist_comm (u (idx y m)) y ▸ dist_triangle (u (idx y m)) y (u (idx y n))
      linarith
    calc ‖z (idx y m) - z (idx y n)‖
        ≤ C * ‖u (idx y m) - u (idx y n)‖ := hlip _ _
      _ ≤ (C + 1) * ‖u (idx y m) - u (idx y n)‖ := by
          nlinarith [norm_nonneg (u (idx y m) - u (idx y n))]
      _ < (C + 1) * (2 * (1 / ((N : ℝ) + 1))) := mul_lt_mul_of_pos_left h1 hC1
      _ < (C + 1) * (2 * (ε / (2 * (C + 1)))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hN zero_lt_two) hC1
      _ = ε := by field_simp
  choose T hT using fun y ↦ cauchySeq_tendsto_of_complete (hcauchy y)
  have hTu : ∀ n : ℕ, T (u n) = z n := fun n ↦
    tendsto_nhds_unique (hT (u n)) (Metric.tendsto_atTop.mpr fun ε hε ↦ by
      have hC1 : 0 < C + 1 := by positivity
      rcases exists_nat_one_div_lt (div_pos hε hC1) with ⟨N, hN⟩
      refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hu_lt : ‖u (idx (u n) k) - u n‖ < ε / (C + 1) := by
        rw [← dist_eq_norm, dist_comm]; exact ((hidx (u n) k).trans_le hk').trans hN
      calc ‖z (idx (u n) k) - z n‖ ≤ C * ‖u (idx (u n) k) - u n‖ := hlip _ _
        _ ≤ (C + 1) * ‖u (idx (u n) k) - u n‖ := by
            nlinarith [norm_nonneg (u (idx (u n) k) - u n)]
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left hu_lt hC1
        _ = ε := mul_div_cancel₀ ε hC1.ne')
  have hu_tend : ∀ y : Y, Tendsto (fun k ↦ u (idx y k)) atTop (𝓝 y) := fun y ↦
    Metric.tendsto_atTop.mpr fun ε hε ↦ by
      rcases exists_nat_one_div_lt hε with ⟨N, hN⟩
      refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_comm]
      have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      exact ((hidx y k).trans_le hk').trans hN
  exact ⟨T, hTu, fun y₁ y₂ ↦ le_of_tendsto_of_tendsto (((hT y₁).sub (hT y₂)).norm)
    ((((hu_tend y₁).sub (hu_tend y₂)).norm).const_mul C)
    (Eventually.of_forall fun _ ↦ hlip _ _)⟩

section BossardCore
variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [SeparableSpace X] [CompleteSpace X]

private noncomputable def bossardWitnessSet (κ : ℕ → 𝕜) :
    Set ((ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X) × (ℕ × (ℕ → X) × (ℕ → X))) :=
  let u := denseSelectorSeq 𝕜 X
  {ω | (1 : ℝ) ≤ (ω.2.1 : ℝ)} ∩
  (⋂ (n : ℕ) (m : ℕ), ⋃ k : ℕ, {ω | dist (ω.2.2.1 n) (u k ω.1.2) < 1 / ((m : ℝ) + 1)}) ∩
  (⋂ (n : ℕ) (m : ℕ), ⋃ k : ℕ, {ω | dist (ω.2.2.2 n) (u k ω.1.1) < 1 / ((m : ℝ) + 1)}) ∩
  (⋂ (m : ℕ) (n : ℕ),
    {ω | ‖ω.2.2.1 m - ω.2.2.1 n‖ ≤ (ω.2.1 : ℝ) * ‖u m ω.1.1 - u n ω.1.1‖}) ∩
  (⋂ (m : ℕ) (n : ℕ),
    {ω | ‖ω.2.2.2 m - ω.2.2.2 n‖ ≤ (ω.2.1 : ℝ) * ‖u m ω.1.2 - u n ω.1.2‖}) ∩
  (⋂ (i : ℕ) (j : ℕ) (p : ℕ),
    {ω | ‖(ω.2.2.1 i + ω.2.2.1 j) - ω.2.2.1 p‖ ≤
      (ω.2.1 : ℝ) * ‖(u i ω.1.1 + u j ω.1.1) - u p ω.1.1‖}) ∩
  (⋂ (l : ℕ) (i : ℕ) (p : ℕ),
    {ω | ‖κ l • ω.2.2.1 i - ω.2.2.1 p‖ ≤ (ω.2.1 : ℝ) * ‖κ l • u i ω.1.1 - u p ω.1.1‖}) ∩
  (⋂ (i : ℕ) (q : ℕ),
    {ω | ‖u i ω.1.1 - ω.2.2.2 q‖ ≤ (ω.2.1 : ℝ) * ‖ω.2.2.1 i - u q ω.1.2‖}) ∩
  (⋂ (j : ℕ) (p : ℕ),
    {ω | ‖u j ω.1.2 - ω.2.2.1 p‖ ≤ (ω.2.1 : ℝ) * ‖ω.2.2.2 j - u p ω.1.1‖})

private lemma measurableSet_bossardWitnessSet [MeasurableSpace X] [BorelSpace X] (κ : ℕ → 𝕜) :
    MeasurableSet (bossardWitnessSet (X := X) κ) := by
  let Ω := (ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X) × (ℕ × (ℕ → X) × (ℕ → X))
  have hyOf : ∀ n : ℕ, Measurable (fun ω : Ω ↦ denseSelectorSeq 𝕜 X n ω.1.1) :=
    fun n ↦ (measurable_denseSelectorSeq n).comp (measurable_fst.comp measurable_fst)
  have hzSel : ∀ n : ℕ, Measurable (fun ω : Ω ↦ denseSelectorSeq 𝕜 X n ω.1.2) :=
    fun n ↦ (measurable_denseSelectorSeq n).comp (measurable_snd.comp measurable_fst)
  have hcOf : Measurable (fun ω : Ω ↦ (ω.2.1 : ℝ)) :=
    (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (measurable_fst.comp measurable_snd)
  have hzOf : ∀ n : ℕ, Measurable (fun ω : Ω ↦ ω.2.2.1 n) :=
    fun n ↦ (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hwOf : ∀ n : ℕ, Measurable (fun ω : Ω ↦ ω.2.2.2 n) :=
    fun n ↦ (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hpos : MeasurableSet {ω : Ω | (1 : ℝ) ≤ (ω.2.1 : ℝ)} :=
    measurableSet_le measurable_const hcOf
  have hmZ := MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m : ℕ ↦
    MeasurableSet.iUnion fun k ↦
      measurableSet_lt ((hzOf n).dist (hzSel k)) (measurable_const (a := 1 / ((m : ℝ) + 1)))
  have hmY := MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun m : ℕ ↦
    MeasurableSet.iUnion fun k ↦
      measurableSet_lt ((hwOf n).dist (hyOf k)) (measurable_const (a := 1 / ((m : ℝ) + 1)))
  have hlZ := MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
    measurableSet_le ((hzOf m).sub (hzOf n)).norm (hcOf.mul ((hyOf m).sub (hyOf n)).norm)
  have hlW := MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun n ↦
    measurableSet_le ((hwOf m).sub (hwOf n)).norm (hcOf.mul ((hzSel m).sub (hzSel n)).norm)
  have hadd := MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
    MeasurableSet.iInter fun p ↦ measurableSet_le (((hzOf i).add (hzOf j)).sub (hzOf p)).norm
      (hcOf.mul (((hyOf i).add (hyOf j)).sub (hyOf p)).norm)
  have hsmul := MeasurableSet.iInter fun l ↦ MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun p ↦
      measurableSet_le (((hzOf i).const_smul (κ l)).sub (hzOf p)).norm
        (hcOf.mul (((hyOf i).const_smul (κ l)).sub (hyOf p)).norm)
  have hiL := MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun q ↦
    measurableSet_le ((hyOf i).sub (hwOf q)).norm (hcOf.mul ((hzOf i).sub (hzSel q)).norm)
  have hiR := MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun p ↦
    measurableSet_le ((hzSel j).sub (hzOf p)).norm (hcOf.mul ((hwOf j).sub (hyOf p)).norm)
  exact ((((((((hpos.inter hmZ).inter hmY).inter hlZ).inter hlW).inter hadd).inter hsmul).inter
    hiL).inter hiR)

private lemma exists_mem_bossardWitnessSet_of_isomorphicRel (κ : ℕ → 𝕜)
    {Y Z : ClosedSubmodule 𝕜 X} (hYZ : IsomorphicRel Y Z) :
    ∃ (C : ℕ) (z w : ℕ → X), ((Y, Z), (C, z, w)) ∈ bossardWitnessSet κ := by
  rcases hYZ with ⟨T⟩
  let u := denseSelectorSeq 𝕜 X
  obtain ⟨C, hC_gt⟩ := exists_nat_gt (max (max ‖(T : Y →L[𝕜] Z)‖ ‖(T.symm : Z →L[𝕜] Y)‖) 1)
  have hC1 : (1 : ℝ) ≤ (C : ℝ) := (le_max_right _ 1).trans hC_gt.le
  have hTC : ‖(T : Y →L[𝕜] Z)‖ ≤ (C : ℝ) :=
    ((le_max_left _ _).trans (le_max_left _ 1)).trans hC_gt.le
  have hSC : ‖(T.symm : Z →L[𝕜] Y)‖ ≤ (C : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ 1)).trans hC_gt.le
  let z : ℕ → X := fun n ↦ (T ⟨u n Y, denseSelectorSeq_mem n Y⟩ : X)
  let w : ℕ → X := fun n ↦ (T.symm ⟨u n Z, denseSelectorSeq_mem n Z⟩ : X)
  refine ⟨C, z, w, ⟨⟨⟨⟨⟨⟨⟨⟨hC1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
  · refine mem_iInter.mpr fun n ↦ mem_iInter.mpr fun m ↦ mem_iUnion.mpr ?_
    have hz_cl : z n ∈ closure (range fun k ↦ u k Z) := by
      rw [closure_range_denseSelectorSeq_eq]; exact (T ⟨u n Y, denseSelectorSeq_mem n Y⟩).property
    exact Metric.mem_closure_range_iff.mp hz_cl (1 / ((m : ℝ) + 1)) (by positivity)
  · refine mem_iInter.mpr fun n ↦ mem_iInter.mpr fun m ↦ mem_iUnion.mpr ?_
    have hw_cl : w n ∈ closure (range fun k ↦ u k Y) := by
      rw [closure_range_denseSelectorSeq_eq]; exact (T.symm ⟨u n Z,
        denseSelectorSeq_mem n Z⟩).property
    exact Metric.mem_closure_range_iff.mp hw_cl (1 / ((m : ℝ) + 1)) (by positivity)
  · refine mem_iInter.mpr fun m ↦ mem_iInter.mpr fun n ↦ ?_
    let ym : Y := ⟨u m Y, denseSelectorSeq_mem m Y⟩; let yn : Y := ⟨u n Y, denseSelectorSeq_mem n Y⟩
    change ‖T ym - T yn‖ ≤ (C : ℝ) * ‖ym - yn‖; rw [← map_sub]
    exact ((T : Y →L[𝕜] Z).le_opNorm (ym - yn)).trans
      (mul_le_mul_of_nonneg_right hTC (norm_nonneg (ym - yn)))
  · refine mem_iInter.mpr fun m ↦ mem_iInter.mpr fun n ↦ ?_
    let zm : Z := ⟨u m Z, denseSelectorSeq_mem m Z⟩; let zn : Z := ⟨u n Z, denseSelectorSeq_mem n Z⟩
    change ‖T.symm zm - T.symm zn‖ ≤ (C : ℝ) * ‖zm - zn‖; rw [← map_sub]
    exact ((T.symm : Z →L[𝕜] Y).le_opNorm (zm - zn)).trans
      (mul_le_mul_of_nonneg_right hSC (norm_nonneg (zm - zn)))
  · refine mem_iInter.mpr fun i ↦ mem_iInter.mpr fun j ↦ mem_iInter.mpr fun p ↦ ?_
    let yi : Y := ⟨u i Y, denseSelectorSeq_mem i Y⟩; let yj : Y := ⟨u j Y, denseSelectorSeq_mem j Y⟩
    let yp : Y := ⟨u p Y, denseSelectorSeq_mem p Y⟩
    change ‖(T yi + T yj) - T yp‖ ≤ (C : ℝ) * ‖(yi + yj) - yp‖; rw [← map_add, ← map_sub]
    exact ((T : Y →L[𝕜] Z).le_opNorm ((yi + yj) - yp)).trans
      (mul_le_mul_of_nonneg_right hTC (norm_nonneg ((yi + yj) - yp)))
  · refine mem_iInter.mpr fun l ↦ mem_iInter.mpr fun i ↦ mem_iInter.mpr fun p ↦ ?_
    let yi : Y := ⟨u i Y, denseSelectorSeq_mem i Y⟩; let yp : Y := ⟨u p Y, denseSelectorSeq_mem p Y⟩
    change ‖κ l • T yi - T yp‖ ≤ (C : ℝ) * ‖κ l • yi - yp‖; rw [← map_smul, ← map_sub]
    exact ((T : Y →L[𝕜] Z).le_opNorm (κ l • yi - yp)).trans
      (mul_le_mul_of_nonneg_right hTC (norm_nonneg (κ l • yi - yp)))
  · refine mem_iInter.mpr fun i ↦ mem_iInter.mpr fun q ↦ ?_
    let yi : Y := ⟨u i Y, denseSelectorSeq_mem i Y⟩; let zq : Z := ⟨u q Z, denseSelectorSeq_mem q Z⟩
    change ‖yi - T.symm zq‖ ≤ (C : ℝ) * ‖T yi - zq‖
    conv_lhs => rw [(T.symm_apply_apply yi).symm]
    rw [← map_sub]
    exact ((T.symm : Z →L[𝕜] Y).le_opNorm (T yi - zq)).trans
      (mul_le_mul_of_nonneg_right hSC (norm_nonneg (T yi - zq)))
  · refine mem_iInter.mpr fun j ↦ mem_iInter.mpr fun p ↦ ?_
    let zj : Z := ⟨u j Z, denseSelectorSeq_mem j Z⟩; let yp : Y := ⟨u p Y, denseSelectorSeq_mem p Y⟩
    change ‖zj - T yp‖ ≤ (C : ℝ) * ‖T.symm zj - yp‖
    conv_lhs => rw [(T.apply_symm_apply zj).symm]
    rw [← map_sub]
    exact ((T : Y →L[𝕜] Z).le_opNorm (T.symm zj - yp)).trans
      (mul_le_mul_of_nonneg_right hTC (norm_nonneg (T.symm zj - yp)))

private lemma isomorphicRel_of_mem_bossardWitnessSet {κ : ℕ → 𝕜} (hκ : DenseRange κ)
    {Y Z : ClosedSubmodule 𝕜 X} {C : ℕ} {z w : ℕ → X}
    (hB : ((Y, Z), (C, z, w)) ∈ bossardWitnessSet κ) :
    IsomorphicRel Y Z := by
  let u := denseSelectorSeq 𝕜 X
  rcases hB with ⟨⟨⟨⟨⟨⟨⟨⟨_, hmZ⟩, hmY⟩, hlZ⟩, hlW⟩, hadd⟩, hsmul⟩, hiL⟩, hiR⟩
  have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hz_mem : ∀ n : ℕ, z n ∈ Z := fun n ↦ by
    rw [← SetLike.mem_coe, ← closure_range_denseSelectorSeq_eq (𝕜 := 𝕜) Z,
      Metric.mem_closure_range_iff]
    intro ε hε; rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
    rcases mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hmZ n) m) with ⟨k, hk⟩
    exact ⟨k, hk.trans hm⟩
  have hw_mem : ∀ n : ℕ, w n ∈ Y := fun n ↦ by
    rw [← SetLike.mem_coe, ← closure_range_denseSelectorSeq_eq (𝕜 := 𝕜) Y,
      Metric.mem_closure_range_iff]
    intro ε hε; rcases exists_nat_one_div_lt hε with ⟨m, hm⟩
    rcases mem_iUnion.mp (mem_iInter.mp (mem_iInter.mp hmY n) m) with ⟨k, hk⟩
    exact ⟨k, hk.trans hm⟩
  let uY : ℕ → Y := fun n ↦ ⟨u n Y, denseSelectorSeq_mem n Y⟩
  let uZ : ℕ → Z := fun n ↦ ⟨u n Z, denseSelectorSeq_mem n Z⟩
  have huY_dense : DenseRange uY := Metric.denseRange_iff.mpr fun y ε hε ↦ by
    have hy : (y : X) ∈ closure (range fun n ↦ u n Y) := by
      rw [closure_range_denseSelectorSeq_eq]; exact y.property
    exact Metric.mem_closure_range_iff.mp hy ε hε
  have huZ_dense : DenseRange uZ := Metric.denseRange_iff.mpr fun z₀ ε hε ↦ by
    have hz₀ : (z₀ : X) ∈ closure (range fun n ↦ u n Z) := by
      rw [closure_range_denseSelectorSeq_eq]; exact z₀.property
    exact Metric.mem_closure_range_iff.mp hz₀ ε hε
  let zSub : ℕ → Z := fun n ↦ ⟨z n, hz_mem n⟩
  let wSub : ℕ → Y := fun n ↦ ⟨w n, hw_mem n⟩
  obtain ⟨T, hTu, hTlip⟩ := exists_lipschitz_extension_of_dense huY_dense hC0
    (z := zSub) fun m n ↦ by simpa [zSub, uY, u] using mem_iInter.mp (mem_iInter.mp hlZ m) n
  obtain ⟨S, hSu, hSlip⟩ := exists_lipschitz_extension_of_dense huZ_dense hC0
    (z := wSub) fun m n ↦ by simpa [wSub, uZ, u] using mem_iInter.mp (mem_iInter.mp hlW m) n
  have hT_cont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := (C : ℝ≥0)) fun y₁ y₂ ↦ by
      simpa [dist_eq_norm] using hTlip y₁ y₂).continuous
  have hS_cont : Continuous S :=
    (LipschitzWith.of_dist_le_mul (K := (C : ℝ≥0)) fun z₁ z₂ ↦ by
      simpa [dist_eq_norm] using hSlip z₁ z₂).continuous
  have hT_add : ∀ y₁ y₂ : Y, T (y₁ + y₂) = T y₁ + T y₂ := by
    have hT_add_dense : ∀ i j : ℕ, T (uY i + uY j) = T (uY i) + T (uY j) := fun i j ↦ by
      rw [hTu i, hTu j]
      exact eq_of_lipschitz_dense_approx huY_dense hTu hTlip hC0 fun p ↦ by
        simpa [zSub, uY, u] using mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hadd i) j) p
    have heq := (huY_dense.prodMap huY_dense).equalizer (hT_cont.comp continuous_add)
      ((hT_cont.comp continuous_fst).add (hT_cont.comp continuous_snd))
      (funext fun ⟨i, j⟩ ↦ hT_add_dense i j)
    exact fun y₁ y₂ ↦ congr_fun heq (y₁, y₂)
  have hT_smul : ∀ (c : 𝕜) (y : Y), T (c • y) = c • T y := by
    have hT_smul_dense : ∀ l i : ℕ, T (κ l • uY i) = κ l • T (uY i) := fun l i ↦ by
      rw [hTu i]
      exact eq_of_lipschitz_dense_approx huY_dense hTu hTlip hC0 fun p ↦ by
        simpa [zSub, uY, u] using mem_iInter.mp (mem_iInter.mp (mem_iInter.mp hsmul l) i) p
    have heq := (hκ.prodMap huY_dense).equalizer (hT_cont.comp continuous_smul)
      (continuous_fst.smul (hT_cont.comp continuous_snd))
      (funext fun ⟨l, i⟩ ↦ hT_smul_dense l i)
    exact fun c y ↦ congr_fun heq (c, y)
  have hST : ∀ y : Y, S (T y) = y := by
    have hST_dense : ∀ i : ℕ, S (T (uY i)) = uY i := fun i ↦ by
      rw [hTu i]
      exact eq_of_lipschitz_dense_approx huZ_dense hSu hSlip hC0 fun q ↦ by
        simpa [uY, wSub, zSub, uZ, u] using mem_iInter.mp (mem_iInter.mp hiL i) q
    exact fun y ↦ congr_fun (huY_dense.equalizer (hS_cont.comp hT_cont) continuous_id
      (funext hST_dense)) y
  have hTS : ∀ z₀ : Z, T (S z₀) = z₀ := by
    have hTS_dense : ∀ j : ℕ, T (S (uZ j)) = uZ j := fun j ↦ by
      rw [hSu j]
      exact eq_of_lipschitz_dense_approx huY_dense hTu hTlip hC0 fun p ↦ by
        simpa [uZ, zSub, wSub, uY, u] using mem_iInter.mp (mem_iInter.mp hiR j) p
    exact fun z₀ ↦ congr_fun (huZ_dense.equalizer (hT_cont.comp hS_cont) continuous_id
      (funext hTS_dense)) z₀
  exact ⟨{ toFun := T, invFun := S, map_add' := hT_add, map_smul' := hT_smul,
           left_inv := hST, right_inv := hTS, continuous_toFun := hT_cont,
           continuous_invFun := hS_cont }⟩

/-- **Bossard's Borel-projection theorem**: on any separable Banach space `X` over a separable
nontrivially normed field `𝕜` equipped with `[MeasurableSpace X] [BorelSpace X]`, `{p |
IsomorphicRel p.1 p.2}` is the first projection of a Borel subset of
`(ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X) × (ℕ × (ℕ → X) × (ℕ → X))`. -/
theorem exists_measurableSet_fst_image_eq_isomorphicRel [SeparableSpace 𝕜]
    [MeasurableSpace X] [BorelSpace X] :
    ∃ B : Set ((ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X) × (ℕ × (ℕ → X) × (ℕ → X))),
      MeasurableSet B ∧
      Prod.fst '' B = {p : ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X | IsomorphicRel p.1 p.2} := by
  have _ : Nonempty 𝕜 := ⟨0⟩
  refine ⟨bossardWitnessSet (denseSeq 𝕜), measurableSet_bossardWitnessSet (denseSeq 𝕜), ?_⟩
  ext ⟨Y, Z⟩; simp only [mem_image, Prod.exists, mem_ofPred_eq]
  exact ⟨fun ⟨_, _, _, _, _, hB, hEq⟩ ↦
      let ⟨rfl, rfl⟩ := Prod.mk.inj hEq.symm
      isomorphicRel_of_mem_bossardWitnessSet (denseRange_denseSeq 𝕜) hB,
    fun hYZ ↦
      let ⟨C, z, w, hB⟩ := exists_mem_bossardWitnessSet_of_isomorphicRel (denseSeq 𝕜) hYZ
      ⟨Y, Z, C, z, w, hB, rfl⟩⟩

/-- Pullback of Bossard's theorem along any Borel-measurable subspace coding
`f : Ω → ClosedSubmodule 𝕜 X` from a Polish space `Ω`: `{(a, b) | IsomorphicRel (f a) (f b)}` is
`MeasureTheory.AnalyticSet` in `Ω × Ω`. -/
theorem analyticSet_preimage_isomorphicRel_of_measurable [SeparableSpace 𝕜]
    {Ω : Type*} [TopologicalSpace Ω] [PolishSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {f : Ω → ClosedSubmodule 𝕜 X} (hf : Measurable f) :
    AnalyticSet {q : Ω × Ω | IsomorphicRel (f q.1) (f q.2)} := by
  let _ : MeasurableSpace X := borel X
  have _ : BorelSpace X := ⟨rfl⟩
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 X) := wijsmanTopology 𝕜 X
  have _ : PolishSpace (ClosedSubmodule 𝕜 X) := polishSpace_wijsmanTopology
  have _ : BorelSpace (ClosedSubmodule 𝕜 X) := borelSpace_wijsmanTopology
  let _ : TopologicalSpace ℕ := ⊥
  have _ : DiscreteTopology ℕ := ⟨rfl⟩
  have _ : BorelSpace ℕ := ⟨borel_eq_top_of_discrete.symm⟩
  obtain ⟨B, hB_meas, hB_proj⟩ := exists_measurableSet_fst_image_eq_isomorphicRel (𝕜 := 𝕜) (X := X)
  let B' : Set ((Ω × Ω) × (ℕ × (ℕ → X) × (ℕ → X))) := Prod.map (Prod.map f f) id ⁻¹' B
  have hB'_meas : MeasurableSet B' := hB_meas.preimage ((hf.prodMap hf).prodMap measurable_id)
  have hEq : Prod.fst '' B' = {q : Ω × Ω | IsomorphicRel (f q.1) (f q.2)} := by
    ext ⟨a, b⟩; simpa [B', Prod.exists] using Set.ext_iff.mp hB_proj (f a, f b)
  exact hEq ▸ hB'_meas.analyticSet.image_of_continuous continuous_fst

/-- **Bossard's theorem**: on a separable Banach space `X` over a separable nontrivially normed
field `𝕜`, `IsomorphicRel` is `MeasureTheory.AnalyticSet` in
`(ClosedSubmodule 𝕜 X, wijsmanTopology 𝕜 X) × (ClosedSubmodule 𝕜 X, wijsmanTopology 𝕜 X)`. -/
theorem analyticSet_wijsmanTopology_isomorphicRel [SeparableSpace 𝕜] :
    @AnalyticSet (ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X)
      (@instTopologicalSpaceProd _ _ (wijsmanTopology 𝕜 X) (wijsmanTopology 𝕜 X))
      {p : ClosedSubmodule 𝕜 X × ClosedSubmodule 𝕜 X | IsomorphicRel p.1 p.2} := by
  let _ : TopologicalSpace (ClosedSubmodule 𝕜 X) := wijsmanTopology 𝕜 X
  have _ : PolishSpace (ClosedSubmodule 𝕜 X) := polishSpace_wijsmanTopology
  have _ : BorelSpace (ClosedSubmodule 𝕜 X) := borelSpace_wijsmanTopology
  exact analyticSet_preimage_isomorphicRel_of_measurable measurable_id

/-- Cantor-coded specialization of Bossard's theorem: for any `e : ℕ → X`, the pair set
`{q : (ℕ → Bool)² | IsomorphicRel (closedSpanCantor 𝕜 e q.1) (closedSpanCantor 𝕜 e q.2)}`
is `MeasureTheory.AnalyticSet`. -/
theorem analyticSet_closedSpanCantor_isomorphicRel [SeparableSpace 𝕜] (e : ℕ → X) :
    AnalyticSet {q : (ℕ → Bool) × (ℕ → Bool) |
      IsomorphicRel (closedSpanCantor 𝕜 e q.1) (closedSpanCantor 𝕜 e q.2)} :=
  analyticSet_preimage_isomorphicRel_of_measurable (measurable_closedSpanCantor e)

end BossardCore

end DenseLipschitzAndBossard

/-! ### Non-vacuity and separation witnesses on `ℝ × ℝ` and `ℝ` -/

section Witnesses

/-- Positive non-trivial witness on `ℝ × ℝ`: the two distinct coordinate axes `xAxisSubmodule` and
its coordinate-swapped image satisfy `Y₁ ≠ Y₂ ∧ IsomorphicRel Y₁ Y₂`. -/
theorem exists_ne_isomorphicRel_real_prod :
    ∃ Y₁ Y₂ : ClosedSubmodule ℝ (ℝ × ℝ), Y₁ ≠ Y₂ ∧ IsomorphicRel Y₁ Y₂ := by
  let Y₁ : ClosedSubmodule ℝ (ℝ × ℝ) := xAxisSubmodule
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv := LinearEquiv.prodComm ℝ ℝ ℝ
      continuous_toFun := continuous_swap
      continuous_invFun := continuous_swap }
  let Y₂ : ClosedSubmodule ℝ (ℝ × ℝ) := Y₁.mapEquiv e
  refine ⟨Y₁, Y₂, fun h ↦ ?_, ?_⟩
  · have hmem : ((1 : ℝ), (0 : ℝ)) ∈ Y₁ := mem_xAxisSubmodule_iff.mpr rfl
    rw [h] at hmem
    have hswap : e.symm (1, 0) ∈ xAxisSubmodule := (mem_mapEquiv_iff e Y₁ (1, 0)).mp hmem
    have he : e.symm (1, 0) = (0, 1) := e.injective (by ext <;> rfl)
    rw [he] at hswap
    exact one_ne_zero (mem_xAxisSubmodule_iff.mp hswap)
  · exact ⟨{ toFun := fun y ↦ ⟨e y.val, (mem_mapEquiv_iff' e Y₁ y.val).mpr y.property⟩
             invFun := fun z ↦ ⟨e.symm z.val, (mem_mapEquiv_iff e Y₁ z.val).mp z.property⟩
             map_add' := fun _ _ ↦ Subtype.ext (map_add e _ _)
             map_smul' := fun c _ ↦ Subtype.ext (map_smul e c _)
             left_inv := fun y ↦ Subtype.ext (e.symm_apply_apply y.val)
             right_inv := fun z ↦ Subtype.ext (e.apply_symm_apply z.val)
             continuous_toFun := (e.continuous.comp continuous_subtypeVal).subtype_mk _
             continuous_invFun := (e.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }⟩

/-- Negative witness on `[Nontrivial]` `ClosedSubmodule ℝ ℝ`: `¬ IsomorphicRel ⊥ ⊤`. -/
theorem not_isomorphicRel_bot_top_real :
    ¬ IsomorphicRel (⊥ : ClosedSubmodule ℝ ℝ) (⊤ : ClosedSubmodule ℝ ℝ) := by
  rintro ⟨T⟩
  have h1 : (T.symm ⟨1, mem_top⟩ : (⊥ : ClosedSubmodule ℝ ℝ)) = 0 :=
    Subtype.ext (mem_bot.mp (T.symm ⟨1, mem_top⟩).property)
  have h2 : (⟨1, mem_top⟩ : (⊤ : ClosedSubmodule ℝ ℝ)) = 0 := by
    rw [← T.apply_symm_apply ⟨1, mem_top⟩, h1, map_zero]
  exact one_ne_zero (congrArg Subtype.val h2)

end Witnesses

end ClosedSubmodule

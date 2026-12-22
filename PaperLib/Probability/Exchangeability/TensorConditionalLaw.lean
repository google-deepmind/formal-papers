module

public import Mathlib.Probability.Kernel.Condexp
public import TauCeti.Algebra.GroupAction.FiniteSupportPerm
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Process.FiniteDimensionalLaws
import TauCeti.Data.Finset.Basic
import TauCeti.Probability.Independence.Map
import TauCeti.Probability.Kernel.Invariant
import TauCeti.Probability.Martingale.Convergence

/-!
# Corner-Tail Disintegration for Higher-Arity Exchangeable Tensors

Generalization of 2D corner-tail conditioning (`TauCeti`) to infinite `d`-ary tensors
`(Fin d → ℕ) → α` (`StandardBorelSpace α`): conditioning a jointly exchangeable law `ρ` on
`tensorTail` yields regular conditional distributions (`condExpKernel`) that are almost surely
jointly exchangeable and jointly dissociated, inherit conull structural loci (`IsSymmetricTensor`,
`IsVanishingDiagTensor`), and induce finite-window Markov disintegrations on `(Fin d → Fin N) → α`.

## Main declarations

- `ProbabilityTheory.tensorReindex`, `ProbabilityTheory.tensorFinRestrict`,
  `ProbabilityTheory.tensorAxisPerm`, `ProbabilityTheory.IsSymmetricTensor`,
  `ProbabilityTheory.IsVanishingDiagTensor`,
  `ProbabilityTheory.measurableSet_setOf_isSymmetricTensor`,
  `ProbabilityTheory.measurableSet_setOf_isVanishingDiagTensor`.
- `ProbabilityTheory.JointlyExchangeableTensor`,
  `ProbabilityTheory.jointlyExchangeableTensor_iff_map_tensorReindex_finitary`,
  `ProbabilityTheory.jointlyExchangeableTensor_iff_forall_finitaryPerm`,
  `ProbabilityTheory.JointlyDissociatedTensor`,
  `ProbabilityTheory.jointlyDissociatedTensor_iff_indepFun_restrict`.
- `ProbabilityTheory.tensorTailFamily`, `ProbabilityTheory.tensorTail`,
  `ProbabilityTheory.preimage_tensorReindex_eq_self_of_measurableSet_tensorTail`.
- `JointlyExchangeableTensor.ae_jointlyExchangeableTensor_condExpKernel_tensorTail`,
  `JointlyExchangeableTensor.ae_jointlyDissociatedTensor_condExpKernel_tensorTail`,
  `ProbabilityTheory.ae_condExpKernel_tensorTail_compl_eq_zero`,
  `ProbabilityTheory.comp_map_tensorFinRestrict_condExpKernel_tensorTail`,
  `JointlyExchangeableTensor.ae_map_tensorFinRestrict_condExpKernel_tensorTail`,
  `JointlyExchangeableTensor.ae_map_tensorFinRestrict_condExpKernel_tensorTail_zero`.
- `ProbabilityTheory.offDiagConstTensor`,
  `ProbabilityTheory.exists_jointlyExchangeableTensor_and_jointlyDissociatedTensor`,
  `ProbabilityTheory.exists_jointlyExchangeableTensor_and_not_jointlyDissociatedTensor`.

## References

* Pandelis Dodos, Konstantinos Tyros, *Anticoncentration and Berry–Esseen bounds for random
  tensors*, arXiv:2205.00708 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory
/-! ## Reindexing, Axis Permutations, Symmetry, and Vanishing Diagonal -/
section TensorMaps
variable {d : ℕ} {ι ι₁ ι₂ ι₃ α : Type*}

/-- Contravariant diagonal vertex reindexing of `x : (Fin d → ι₂) → α` along `σ : ι₁ → ι₂`. -/
def tensorReindex (σ : ι₁ → ι₂) (x : (Fin d → ι₂) → α) (i : Fin d → ι₁) : α := x (σ ∘ i)

/-- Explicit function-level formula for `ProbabilityTheory.tensorReindex`. -/
theorem tensorReindex_def (σ : ι₁ → ι₂) :
    tensorReindex (d := d) (α := α) σ = fun x i ↦ x (σ ∘ i) := rfl

@[simp, grind =] lemma tensorReindex_apply (σ : ι₁ → ι₂) (x : (Fin d → ι₂) → α) (i : Fin d → ι₁) :
    tensorReindex σ x i = x (σ ∘ i) := rfl

@[simp] lemma tensorReindex_id : tensorReindex (d := d) (α := α) (id : ι → ι) = id := rfl

@[simp] lemma tensorReindex_comp (σ : ι₁ → ι₂) (τ : ι₂ → ι₃) :
    tensorReindex (d := d) (α := α) σ ∘ tensorReindex τ = tensorReindex (τ ∘ σ) := rfl

/-- Restriction of an infinite `d`-ary tensor `x : (Fin d → ℕ) → α` to `Fin d → Fin N`. -/
def tensorFinRestrict (N : ℕ) (x : (Fin d → ℕ) → α) (i : Fin d → Fin N) : α := x (fun r ↦ (i r : ℕ))

/-- Explicit function-level formula for `ProbabilityTheory.tensorFinRestrict`. -/
theorem tensorFinRestrict_def (N : ℕ) :
    tensorFinRestrict (d := d) (α := α) N = fun x i ↦ x (fun r ↦ (i r : ℕ)) := rfl

@[simp, grind =] lemma tensorFinRestrict_apply (N : ℕ) (x : (Fin d → ℕ) → α) (i : Fin d → Fin N) :
    tensorFinRestrict N x i = x (fun r ↦ (i r : ℕ)) := rfl

/-- `ProbabilityTheory.tensorFinRestrict` agrees with `tensorReindex` along `Fin.val`. -/
theorem tensorFinRestrict_eq_tensorReindex (N : ℕ) :
    tensorFinRestrict (d := d) (α := α) N = tensorReindex (Fin.val : Fin N → ℕ) := rfl

/-- Reindexing of `x : (Fin d → ι) → α` by permuting its `d` axes via `τ : Equiv.Perm (Fin d)`. -/
def tensorAxisPerm (τ : Equiv.Perm (Fin d)) (x : (Fin d → ι) → α) (i : Fin d → ι) : α := x (i ∘ τ)

/-- Explicit function-level formula for `ProbabilityTheory.tensorAxisPerm`. -/
theorem tensorAxisPerm_def (τ : Equiv.Perm (Fin d)) :
    tensorAxisPerm (ι := ι) (α := α) τ = fun x i ↦ x (i ∘ τ) := rfl

@[simp, grind =] lemma tensorAxisPerm_apply (τ : Equiv.Perm (Fin d)) (x : (Fin d → ι) → α)
    (i : Fin d → ι) : tensorAxisPerm τ x i = x (i ∘ τ) := rfl

/-- A `d`-ary tensor `x : (Fin d → ι) → α` is **symmetric** if `x (i ∘ τ) = x i` for all `i` and
`τ : Equiv.Perm (Fin d)`. -/
def IsSymmetricTensor (x : (Fin d → ι) → α) : Prop :=
  ∀ (i : Fin d → ι) (τ : Equiv.Perm (Fin d)), x (i ∘ τ) = x i

/-- Explicit unfolding of `ProbabilityTheory.IsSymmetricTensor`. -/
theorem isSymmetricTensor_def (x : (Fin d → ι) → α) :
    IsSymmetricTensor x = ∀ (i : Fin d → ι) (τ : Equiv.Perm (Fin d)), x (i ∘ τ) = x i := rfl

@[simp, grind =] lemma isSymmetricTensor_iff {x : (Fin d → ι) → α} :
    IsSymmetricTensor x ↔ ∀ (i : Fin d → ι) (τ : Equiv.Perm (Fin d)), x (i ∘ τ) = x i := Iff.rfl

/-- Vertex reindexing preserves axis symmetry of `d`-ary tensors. -/
theorem IsSymmetricTensor.tensorReindex {x : (Fin d → ι₂) → α} (hx : IsSymmetricTensor x)
    (σ : ι₁ → ι₂) : IsSymmetricTensor (ProbabilityTheory.tensorReindex σ x) :=
  fun i τ ↦ hx (σ ∘ i) τ

/-- Finite-window restriction preserves axis symmetry of `d`-ary tensors. -/
theorem IsSymmetricTensor.tensorFinRestrict {x : (Fin d → ℕ) → α} (hx : IsSymmetricTensor x)
    (N : ℕ) : IsSymmetricTensor (ProbabilityTheory.tensorFinRestrict N x) :=
  hx.tensorReindex Fin.val

/-- A `d`-ary tensor `x : (Fin d → ι) → α` has **vanishing diagonal** if `x i = 0` at every
non-injective multi-index `i : Fin d → ι`. -/
def IsVanishingDiagTensor [Zero α] (x : (Fin d → ι) → α) : Prop :=
  ∀ i : Fin d → ι, ¬Function.Injective i → x i = 0

/-- Explicit unfolding of `ProbabilityTheory.IsVanishingDiagTensor`. -/
theorem isVanishingDiagTensor_def [Zero α] (x : (Fin d → ι) → α) :
    IsVanishingDiagTensor x = ∀ i : Fin d → ι, ¬Function.Injective i → x i = 0 := rfl

@[simp, grind =] lemma isVanishingDiagTensor_iff [Zero α] {x : (Fin d → ι) → α} :
    IsVanishingDiagTensor x ↔ ∀ i : Fin d → ι, ¬Function.Injective i → x i = 0 := Iff.rfl

/-- Vertex reindexing preserves the vanishing-diagonal property of `d`-ary tensors. -/
theorem IsVanishingDiagTensor.tensorReindex [Zero α] {x : (Fin d → ι₂) → α}
    (hx : IsVanishingDiagTensor x) (σ : ι₁ → ι₂) :
    IsVanishingDiagTensor (ProbabilityTheory.tensorReindex σ x) :=
  fun i hi ↦ hx (σ ∘ i) (fun hcomp ↦ hi (Function.Injective.of_comp hcomp))

/-- Finite-window restriction preserves the vanishing-diagonal property of `d`-ary tensors. -/
theorem IsVanishingDiagTensor.tensorFinRestrict [Zero α] {x : (Fin d → ℕ) → α}
    (hx : IsVanishingDiagTensor x) (N : ℕ) :
    IsVanishingDiagTensor (ProbabilityTheory.tensorFinRestrict N x) := hx.tensorReindex Fin.val

variable [MeasurableSpace α]
/-- Contravariant vertex reindexing of `d`-ary tensors is product-measurable. -/
@[fun_prop] theorem measurable_tensorReindex (σ : ι₁ → ι₂) :
    Measurable (tensorReindex (d := d) (α := α) σ) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Finite-window restriction of `d`-ary tensors is product-measurable. -/
@[fun_prop] theorem measurable_tensorFinRestrict (N : ℕ) :
    Measurable (tensorFinRestrict (d := d) (α := α) N) := measurable_tensorReindex Fin.val

/-- Axis permutation of `d`-ary tensors is product-measurable. -/
@[fun_prop] theorem measurable_tensorAxisPerm (τ : Equiv.Perm (Fin d)) :
    Measurable (tensorAxisPerm (ι := ι) (α := α) τ) :=
  Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- Over countable `ι` and `MeasurableEq α`, the set of axis-symmetric `d`-ary tensors is
measurable. -/
@[measurability] theorem measurableSet_setOf_isSymmetricTensor [Countable ι] [MeasurableEq α] :
    MeasurableSet {x : (Fin d → ι) → α | IsSymmetricTensor x} := by
  have hEq : {x : (Fin d → ι) → α | IsSymmetricTensor x} =
      ⋂ (i : Fin d → ι) (τ : Equiv.Perm (Fin d)), {x | x (i ∘ τ) = x i} := by
    ext x; simp [IsSymmetricTensor]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun τ ↦
    measurableSet_eq_fun (measurable_pi_apply (i ∘ τ)) (measurable_pi_apply i)

/-- Over countable `ι` and `MeasurableSingletonClass α`, the set of vanishing-diagonal `d`-ary
tensors is measurable. -/
@[measurability] theorem measurableSet_setOf_isVanishingDiagTensor [Countable ι] [Zero α]
    [MeasurableSingletonClass α] :
    MeasurableSet {x : (Fin d → ι) → α | IsVanishingDiagTensor x} := by
  have hEq : {x : (Fin d → ι) → α | IsVanishingDiagTensor x} =
      ⋂ (i : Fin d → ι) (_ : ¬Function.Injective i), {x | x i = 0} := by
    ext x; simp [IsVanishingDiagTensor]
  rw [hEq]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_singleton (0 : α)).preimage (measurable_pi_apply i)
end TensorMaps

/-! ## Joint Exchangeability and Joint Dissociation for Infinite Tensors -/
section ExchangeabilityAndDissociation
variable {d : ℕ} {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]

/-- An infinite `d`-ary tensor `X : (Fin d → ℕ) → Ω → α` is **jointly exchangeable** under `μ` if
vertex relabeling by any `σ : Equiv.Perm ℕ` preserves its law on `(Fin d → ℕ) → α`. -/
def JointlyExchangeableTensor (μ : Measure Ω) (X : (Fin d → ℕ) → Ω → α) : Prop :=
  ∀ σ : Equiv.Perm ℕ,
    μ.map (fun ω (i : Fin d → ℕ) ↦ X (σ ∘ i) ω) = μ.map (fun ω (i : Fin d → ℕ) ↦ X i ω)

/-- Explicit unfolding of `ProbabilityTheory.JointlyExchangeableTensor`. -/
theorem jointlyExchangeableTensor_def (μ : Measure Ω) (X : (Fin d → ℕ) → Ω → α) :
    JointlyExchangeableTensor μ X = ∀ σ : Equiv.Perm ℕ,
      μ.map (fun ω (i : Fin d → ℕ) ↦ X (σ ∘ i) ω) = μ.map (fun ω (i : Fin d → ℕ) ↦ X i ω) := rfl

@[simp, grind =] lemma jointlyExchangeableTensor_iff {μ : Measure Ω} {X : (Fin d → ℕ) → Ω → α} :
    JointlyExchangeableTensor μ X ↔ ∀ σ : Equiv.Perm ℕ,
      μ.map (fun ω (i : Fin d → ℕ) ↦ X (σ ∘ i) ω) = μ.map (fun ω (i : Fin d → ℕ) ↦ X i ω) :=
  Iff.rfl

/-- A jointly exchangeable law `ρ` on `(Fin d → ℕ) → α` is invariant under `tensorReindex σ`. -/
theorem JointlyExchangeableTensor.map_tensorReindex {ρ : Measure ((Fin d → ℕ) → α)}
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) (σ : Equiv.Perm ℕ) :
    ρ.map (tensorReindex σ) = ρ := by simpa only [← tensorReindex_def, Measure.map_id'] using hρ σ

/-- Every `σ : Equiv.Perm ℕ` is measure-preserving for a jointly exchangeable tensor path law. -/
theorem JointlyExchangeableTensor.measurePreserving_tensorReindex {ρ : Measure ((Fin d → ℕ) → α)}
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) (σ : Equiv.Perm ℕ) :
    MeasurePreserving (tensorReindex σ) ρ ρ := ⟨measurable_tensorReindex σ, hρ.map_tensorReindex σ⟩

/-- Joint exchangeability of an a.e.-measurable tensor `X` is equivalent to joint exchangeability
of its pushforward law on `(Fin d → ℕ) → α`. -/
theorem jointlyExchangeableTensor_map_iff {μ : Measure Ω} {X : (Fin d → ℕ) → Ω → α}
    (hX : ∀ i, AEMeasurable (X i) μ) :
    JointlyExchangeableTensor (μ.map fun ω i ↦ X i ω) (fun i x ↦ x i) ↔
      JointlyExchangeableTensor μ X :=
  forall_congr' fun σ ↦ by
    rw [← tensorReindex_def, AEMeasurable.map_map_of_aemeasurable
      (measurable_tensorReindex σ).aemeasurable (AEMeasurable.of_eval hX), Measure.map_id']
    rfl

/-- Finitary permutation invariance of a finite law on `(Fin d → ℕ) → α` implies full joint
exchangeability. -/
theorem jointlyExchangeableTensor_of_map_tensorReindex_finitary
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ]
    (h : ∀ σ : Equiv.Perm ℕ, (MulAction.fixedBy ℕ σ)ᶜ.Finite → ρ.map (tensorReindex σ) = ρ) :
    JointlyExchangeableTensor ρ (fun i x ↦ x i) := by
  rw [jointlyExchangeableTensor_iff]; intro σ
  have hmeas (π : Equiv.Perm ℕ) :
      AEMeasurable (fun (x : (Fin d → ℕ) → α) (i : Fin d → ℕ) ↦ x (π ∘ i)) ρ :=
    (measurable_tensorReindex π).aemeasurable
  have hid : AEMeasurable (fun (x : (Fin d → ℕ) → α) (i : Fin d → ℕ) ↦ x i) ρ :=
    (Measurable.of_eval fun i ↦ measurable_pi_apply i).aemeasurable
  rw [map_eq_iff_forall_finset_map_restrict_eq (hmeas σ) hid]; intro F
  classical
  obtain ⟨π, hπfin, hπ⟩ := Equiv.Perm.exists_finite_compl_fixedBy_apply_eq_on_finset σ
    (F.biUnion fun i ↦ Finset.univ.image i)
  have hπ_law : (ρ.map fun (x : (Fin d → ℕ) → α) (i : Fin d → ℕ) ↦ x (π ∘ i)) =
      ρ.map fun x i ↦ x i := by simpa only [← tensorReindex_def, Measure.map_id'] using h π hπfin
  have hres := (map_eq_iff_forall_finset_map_restrict_eq (hmeas π) hid).mp hπ_law F
  have heq : (fun x : (Fin d → ℕ) → α ↦ F.restrict fun i ↦ x (π ∘ i)) =
      fun x : (Fin d → ℕ) → α ↦ F.restrict fun i ↦ x (σ ∘ i) := by
    funext x ⟨i, hi⟩
    exact congrArg x (funext fun r ↦ hπ (i r)
      (Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_image_of_mem i (Finset.mem_univ r)⟩))
  rwa [heq] at hres

/-- Joint exchangeability of a finite law on `(Fin d → ℕ) → α` is equivalent to invariance under
all finitely supported permutations of `ℕ`. -/
theorem jointlyExchangeableTensor_iff_map_tensorReindex_finitary
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ] :
    JointlyExchangeableTensor ρ (fun i x ↦ x i) ↔
      ∀ σ : Equiv.Perm ℕ, (MulAction.fixedBy ℕ σ)ᶜ.Finite → ρ.map (tensorReindex σ) = ρ :=
  ⟨fun h σ _ ↦ h.map_tensorReindex σ, jointlyExchangeableTensor_of_map_tensorReindex_finitary⟩

/-- Joint exchangeability of a finite law on `(Fin d → ℕ) → α` is equivalent to invariance under
the countable finitary symmetric group `TauCeti.FinitaryPerm`. -/
theorem jointlyExchangeableTensor_iff_forall_finitaryPerm
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ] :
    JointlyExchangeableTensor ρ (fun i x ↦ x i) ↔
      ∀ g : TauCeti.FinitaryPerm,
        ρ.map (tensorReindex (TauCeti.FinitaryPerm.toPerm g)) = ρ := by
  rw [jointlyExchangeableTensor_iff_map_tensorReindex_finitary]
  refine ⟨fun h g ↦ h _ (TauCeti.FinitaryPerm.finite_compl_fixedBy_toPerm g), fun h σ hσ ↦ ?_⟩
  simpa only [TauCeti.FinitaryPerm.toPerm_ofPerm] using h (TauCeti.FinitaryPerm.ofPerm σ hσ)

/-- An infinite `d`-ary tensor `X : (Fin d → ℕ) → Ω → α` is **jointly dissociated** under `μ` if
for all disjoint `I, J : Set ℕ`, the sub-tensors on `I^d` and `J^d` generate independent block
$\sigma$-algebras under `μ`. -/
def JointlyDissociatedTensor (μ : Measure Ω) (X : (Fin d → ℕ) → Ω → α) : Prop :=
  ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
    Indep (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ I})
      (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ J}) μ

/-- Explicit unfolding of `ProbabilityTheory.JointlyDissociatedTensor`. -/
theorem jointlyDissociatedTensor_def (μ : Measure Ω) (X : (Fin d → ℕ) → Ω → α) :
    JointlyDissociatedTensor μ X = ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
      Indep (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ I})
        (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ J}) μ := rfl

@[simp, grind =] lemma jointlyDissociatedTensor_iff {μ : Measure Ω} {X : (Fin d → ℕ) → Ω → α} :
    JointlyDissociatedTensor μ X ↔ ∀ ⦃I J : Set ℕ⦄, Disjoint I J →
      Indep (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ I})
        (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ J}) μ := Iff.rfl

private lemma coe_piFinset_const (I : Finset ℕ) :
    (↑(Fintype.piFinset fun _ : Fin d ↦ I) : Set (Fin d → ℕ)) =
      {i : Fin d → ℕ | ∀ r, i r ∈ (I : Set ℕ)} := by ext i; simp

/-- Finitary characterization of `ProbabilityTheory.JointlyDissociatedTensor`: for coordinatewise
measurable `X` under a zero-or-probability measure `μ`, joint dissociation is equivalent to
independence of the finite cube restrictions across all disjoint `I, J : Finset ℕ`. -/
theorem jointlyDissociatedTensor_iff_indepFun_restrict {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] {X : (Fin d → ℕ) → Ω → α} (hX : ∀ i, Measurable (X i)) :
    JointlyDissociatedTensor μ X ↔
      ∀ I J : Finset ℕ, Disjoint I J →
        IndepFun (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ I).restrict (fun i ↦ X i ω))
          (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ J).restrict (fun i ↦ X i ω)) μ := by
  have hfin_iff (I J : Finset ℕ) :
      IndepFun (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ I).restrict (fun i ↦ X i ω))
        (fun ω ↦ (Fintype.piFinset fun _ : Fin d ↦ J).restrict (fun i ↦ X i ω)) μ ↔
        Indep (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ (I : Set ℕ)})
          (TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ (J : Set ℕ)}) μ := by
    rw [IndepFun_iff_Indep, ← coe_piFinset_const I, ← coe_piFinset_const J,
      TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict,
      TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict]
  refine ⟨fun h I J hIJ ↦ (hfin_iff I J).2 (h (Finset.disjoint_coe.2 hIJ)), fun h I J hd ↦ ?_⟩
  classical
  let M : Set ℕ → ℕ → MeasurableSpace Ω := fun S n ↦
    TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ S ∩ Set.Iio n}
  have hM_le (S : Set ℕ) (n : ℕ) : M S n ≤ ‹MeasurableSpace Ω› :=
    TauCeti.Probability.blockSigma_le _ fun i _ ↦ hX i
  have hM_mono (S : Set ℕ) : Monotone (M S) := fun _ _ hab ↦
    TauCeti.Probability.blockSigma_mono fun _ hi r ↦ ⟨(hi r).1, lt_of_lt_of_le (hi r).2 hab⟩
  have hexhaust (S : Set ℕ) :
      TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r, i r ∈ S} ≤ ⨆ n, M S n :=
    TauCeti.Probability.blockSigma_le_iff.2 fun i hi ↦
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := X)
        (S := {j : Fin d → ℕ | ∀ r, j r ∈ S ∩ Set.Iio (Finset.univ.sup i + 1)})
        (fun r ↦ ⟨hi r, Nat.lt_succ_of_le (Finset.le_sup (f := i) (Finset.mem_univ r))⟩)).mono
        (le_iSup (M S) (Finset.univ.sup i + 1)) le_rfl
  have hindep_sup : Indep (⨆ n, M I n) (⨆ m, M J m) μ := by
    refine indep_iSup_of_monotone (fun n ↦ ?_) (hM_le I) (iSup_le (hM_le J)) (hM_mono I)
    refine (indep_iSup_of_monotone (fun m ↦ ?_) (hM_le J) (hM_le I n) (hM_mono J)).symm
    let In := ((Set.finite_Iio n).inter_of_right I).toFinset
    let Jm := ((Set.finite_Iio m).inter_of_right J).toFinset
    have hIn : (In : Set ℕ) = I ∩ Set.Iio n := Set.Finite.coe_toFinset _
    have hJm : (Jm : Set ℕ) = J ∩ Set.Iio m := Set.Finite.coe_toFinset _
    have hIJnm := (hfin_iff In Jm).1 (h In Jm <| by
      rw [← Finset.disjoint_coe, hIn, hJm]
      exact hd.mono Set.inter_subset_left Set.inter_subset_left)
    rw [hIn, hJm] at hIJnm; exact hIJnm.symm
  exact indep_of_indep_of_le hindep_sup (hexhaust I) (hexhaust J)

private lemma map_tensorReindex_perm_finRestrict_eq
    {ν : Measure ((Fin d → ℕ) → α)} (hν : JointlyExchangeableTensor ν (fun i y ↦ y i))
    {N : ℕ} (π : Equiv.Perm (Fin N)) :
    (ν.map (tensorFinRestrict N)).map (tensorReindex π) = ν.map (tensorFinRestrict N) := by
  let σ : Equiv.Perm ℕ := Equiv.Perm.viaFintypeEmbedding π Fin.valEmbedding
  have hcomm : (tensorReindex π : ((Fin d → Fin N) → α) → ((Fin d → Fin N) → α)) ∘
      tensorFinRestrict N = tensorFinRestrict N ∘ tensorReindex σ := by
    funext y i; exact congrArg y (funext fun r ↦ by
      simpa [σ] using (Equiv.Perm.viaFintypeEmbedding_apply_image π Fin.valEmbedding (i r)).symm)
  rw [Measure.map_map (measurable_tensorReindex π) (measurable_tensorFinRestrict N), hcomm,
    ← Measure.map_map (measurable_tensorFinRestrict N) (measurable_tensorReindex σ),
    hν.map_tensorReindex σ]

private lemma indepFun_restrict_map_tensorFinRestrict
    {ν : Measure ((Fin d → ℕ) → α)} [IsZeroOrProbabilityMeasure ν]
    (hν : JointlyDissociatedTensor ν (fun i y ↦ y i))
    {N : ℕ} {K L : Finset (Fin N)} (hKL : Disjoint K L) :
    IndepFun (fun y : (Fin d → Fin N) → α ↦ (Fintype.piFinset fun _ : Fin d ↦ K).restrict y)
      (fun y : (Fin d → Fin N) → α ↦ (Fintype.piFinset fun _ : Fin d ↦ L).restrict y)
      (ν.map (tensorFinRestrict N)) := by
  have hind := (jointlyDissociatedTensor_iff_indepFun_restrict (fun i ↦ measurable_pi_apply i)).1
    hν (K.map Fin.valEmbedding) (L.map Fin.valEmbedding) ((Finset.disjoint_map _).2 hKL)
  let liftCube (S : Finset (Fin N)) :
      (↥(Fintype.piFinset fun _ : Fin d ↦ S.map Fin.valEmbedding) → α) →
        (↥(Fintype.piFinset fun _ : Fin d ↦ S) → α) :=
    fun z q ↦ z ⟨fun r ↦ (q.val r : ℕ), Fintype.mem_piFinset.2 fun r ↦
      Finset.mem_map_of_mem Fin.valEmbedding (Fintype.mem_piFinset.1 q.property r)⟩
  rw [indepFun_map_iff_comp (measurable_tensorFinRestrict N).aemeasurable
    (Finset.measurable_restrict _).aemeasurable (Finset.measurable_restrict _).aemeasurable]
  exact hind.comp (φ := liftCube K) (ψ := liftCube L)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
end ExchangeabilityAndDissociation
/-! ## Corner-Tail $\sigma$-Algebra for Tensors -/
section TensorTail
variable {d : ℕ} {Ω α : Type*} [MeasurableSpace α]

/-- The `n`-th **corner-tail $\sigma$-algebra** of `X : (Fin d → ℕ) → Ω → α`, generated by all
entries `X i` with `n ≤ i r` for every `r : Fin d`. -/
@[implicit_reducible] def tensorTailFamily (X : (Fin d → ℕ) → Ω → α) (n : ℕ) : MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r : Fin d, n ≤ i r}

/-- The **corner-tail $\sigma$-algebra** `⨅ n, tensorTailFamily X n` of `X`. -/
@[implicit_reducible] def tensorTail (X : (Fin d → ℕ) → Ω → α) : MeasurableSpace Ω :=
  ⨅ n : ℕ, tensorTailFamily X n

/-- Explicit unfolding of `ProbabilityTheory.tensorTailFamily`. -/
theorem tensorTailFamily_def (X : (Fin d → ℕ) → Ω → α) (n : ℕ) :
    tensorTailFamily X n =
      TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r : Fin d, n ≤ i r} := rfl

@[simp, grind =] lemma tensorTailFamily_eq_blockSigma (X : (Fin d → ℕ) → Ω → α) (n : ℕ) :
    tensorTailFamily X n =
      TauCeti.Probability.blockSigma X {i : Fin d → ℕ | ∀ r : Fin d, n ≤ i r} := rfl

/-- Explicit unfolding of `ProbabilityTheory.tensorTail`. -/
theorem tensorTail_def (X : (Fin d → ℕ) → Ω → α) :
    tensorTail X = ⨅ n : ℕ, tensorTailFamily X n := rfl

@[simp, grind =] lemma tensorTail_eq_iInf_tensorTailFamily (X : (Fin d → ℕ) → Ω → α) :
    tensorTail X = ⨅ n : ℕ, tensorTailFamily X n := rfl

/-- Any coordinate `X i` with `n ≤ i r` for all `r : Fin d` is `tensorTailFamily X n` measurable. -/
theorem measurable_tensorTailFamily_of_le {X : (Fin d → ℕ) → Ω → α} {n : ℕ} {i : Fin d → ℕ}
    (hi : ∀ r : Fin d, n ≤ i r) : Measurable[tensorTailFamily X n] (X i) :=
  TauCeti.Probability.measurable_blockSigma_of_mem hi

/-- Universal property of `ProbabilityTheory.tensorTailFamily`. -/
theorem tensorTailFamily_le_iff {X : (Fin d → ℕ) → Ω → α} {n : ℕ} {m : MeasurableSpace Ω} :
    tensorTailFamily X n ≤ m ↔ ∀ i : Fin d → ℕ, (∀ r : Fin d, n ≤ i r) → Measurable[m] (X i) :=
  TauCeti.Probability.blockSigma_le_iff

/-- The corner-tail filtration `n ↦ tensorTailFamily X n` is antitone. -/
theorem tensorTailFamily_antitone (X : (Fin d → ℕ) → Ω → α) : Antitone (tensorTailFamily X) :=
  fun _ _ hnm ↦ TauCeti.Probability.blockSigma_mono fun _ hi r ↦ le_trans hnm (hi r)

/-- The corner-tail $\sigma$-algebra sits inside every level `tensorTailFamily X n`. -/
theorem tensorTail_le_tensorTailFamily (X : (Fin d → ℕ) → Ω → α) (n : ℕ) :
    tensorTail X ≤ tensorTailFamily X n := iInf_le (tensorTailFamily X) n

@[simp] lemma measurableSet_tensorTail_iff {X : (Fin d → ℕ) → Ω → α} {s : Set Ω} :
    MeasurableSet[tensorTail X] s ↔ ∀ n : ℕ, MeasurableSet[tensorTailFamily X n] s :=
  MeasurableSpace.measurableSet_iInf

/-- `tensorTailFamily X n` lies below the ambient $\sigma$-algebra when corner entries are
measurable. -/
theorem tensorTailFamily_le_ambient [MeasurableSpace Ω] {X : (Fin d → ℕ) → Ω → α} (n : ℕ)
    (hX : ∀ i : Fin d → ℕ, (∀ r : Fin d, n ≤ i r) → Measurable (X i)) :
    tensorTailFamily X n ≤ (inferInstance : MeasurableSpace Ω) := tensorTailFamily_le_iff.2 hX

/-- `tensorTail X` lies below the ambient $\sigma$-algebra when entries past `n` are measurable. -/
theorem tensorTail_le_ambient [MeasurableSpace Ω] {X : (Fin d → ℕ) → Ω → α} (n : ℕ)
    (hX : ∀ i : Fin d → ℕ, (∀ r : Fin d, n ≤ i r) → Measurable (X i)) :
    tensorTail X ≤ (inferInstance : MeasurableSpace Ω) :=
  (tensorTail_le_tensorTailFamily X n).trans (tensorTailFamily_le_ambient n hX)

private lemma preimage_tensorReindex_eq_of_measurableSet_tensorTailFamily
    {s : Set ((Fin d → ℕ) → α)} {σ : Equiv.Perm ℕ} {N : ℕ}
    (hs : MeasurableSet[tensorTailFamily (fun i (y : (Fin d → ℕ) → α) ↦ y i) N] s)
    (hσ : ∀ k, N ≤ k → σ k = k) : tensorReindex σ ⁻¹' s = s := by
  rw [tensorTailFamily_eq_blockSigma, TauCeti.Probability.blockSigma_def,
    MeasurableSpace.measurableSet_iSup] at hs
  induction hs with
  | basic u hu =>
      rcases hu with ⟨i, hu⟩; rw [MeasurableSpace.measurableSet_iSup] at hu
      induction hu with
      | basic u hu =>
          rcases hu with ⟨hi, v, _, rfl⟩
          have hfix : σ ∘ i = i := funext fun r ↦ hσ (i r) (hi r)
          ext x; simp [Set.mem_preimage, tensorReindex_apply, hfix]
      | empty => simp
      | compl t _ hpre => rw [Set.preimage_compl, hpre]
      | iUnion f _ hf => rw [Set.preimage_iUnion]; simp [hf]
  | empty => simp
  | compl t _ hpre => rw [Set.preimage_compl, hpre]
  | iUnion f _ hf => rw [Set.preimage_iUnion]; simp [hf]

/-- Every corner-tail measurable event on `(Fin d → ℕ) → α` is **exactly invariant** under
`tensorReindex σ` for every finitely supported permutation `σ : Equiv.Perm ℕ`. -/
theorem preimage_tensorReindex_eq_self_of_measurableSet_tensorTail {s : Set ((Fin d → ℕ) → α)}
    (hs : MeasurableSet[tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)] s)
    {σ : Equiv.Perm ℕ} (hσ : (MulAction.fixedBy ℕ σ)ᶜ.Finite) : tensorReindex σ ⁻¹' s = s := by
  obtain ⟨N, hN⟩ := TauCeti.eventually_eq_self_of_finite_compl_fixedBy hσ
  exact preimage_tensorReindex_eq_of_measurableSet_tensorTailFamily
    ((measurableSet_tensorTail_iff.mp hs) N) hN
end TensorTail

/-! ## Corner-Tail Disintegration and Finite-Window Mixtures -/

section Disintegration

variable {d : ℕ} {α : Type*} [MeasurableSpace α] [StandardBorelSpace α]

/-- Almost every regular conditional law of a jointly exchangeable finite tensor law `ρ` on
`(Fin d → ℕ) → α`, given its corner-tail $\sigma$-algebra, is again jointly exchangeable. -/
theorem JointlyExchangeableTensor.ae_jointlyExchangeableTensor_condExpKernel_tensorTail
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ]
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) :
    ∀ᵐ x ∂ρ, JointlyExchangeableTensor
      (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x) (fun i y ↦ y i) := by
  have hinv (g : TauCeti.FinitaryPerm) :
      ∀ᵐ x ∂ρ, (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x).map
          (tensorReindex (TauCeti.FinitaryPerm.toPerm g)) =
        condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x :=
    TauCeti.Probability.map_condExpKernel_ae_eq_of_invariant
      (hρ.measurePreserving_tensorReindex (TauCeti.FinitaryPerm.toPerm g)) (fun _ hs ↦ by
        rw [preimage_tensorReindex_eq_self_of_measurableSet_tensorTail hs
          (TauCeti.FinitaryPerm.finite_compl_fixedBy_toPerm g)])
  filter_upwards [ae_all_iff.2 hinv] with x hx
  exact jointlyExchangeableTensor_iff_forall_finitaryPerm.2 hx

private abbrev coordTail : MeasurableSpace ((Fin d → ℕ) → α) :=
  tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)

private theorem JointlyExchangeableTensor.condExp_preimage_tensorReindex_tensorTail
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ]
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) (σ : Equiv.Perm ℕ)
    {S : Set ((Fin d → ℕ) → α)} (hS : MeasurableSet S) :
    ρ⟦tensorReindex σ ⁻¹' S | coordTail⟧ =ᵐ[ρ] ρ⟦S | coordTail⟧ := by
  have hm := tensorTail_le_ambient (X := fun i (y : (Fin d → ℕ) → α) ↦ y i) 0
    (fun i _ ↦ measurable_pi_apply i)
  have hT : Measurable (tensorReindex (d := d) (α := α) σ) := measurable_tensorReindex σ
  refine (condExpKernel_ae_eq_condExp hm (hT hS)).symm.trans (EventuallyEq.trans ?_
    (condExpKernel_ae_eq_condExp hm hS))
  filter_upwards [hρ.ae_jointlyExchangeableTensor_condExpKernel_tensorTail] with x hx
  rw [measureReal_def, measureReal_def, ← Measure.map_apply hT hS, hx.map_tensorReindex σ]

private theorem JointlyExchangeableTensor.condExp_restrict_inter_tensorTail
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ]
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) {I J : Finset ℕ} (hIJ : Disjoint I J)
    {s : Set (↥(Fintype.piFinset fun _ : Fin d ↦ I) → α)}
    {t : Set (↥(Fintype.piFinset fun _ : Fin d ↦ J) → α)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    ρ⟦((Fintype.piFinset fun _ : Fin d ↦ I).restrict : ((Fin d → ℕ) → α) → _) ⁻¹' s ∩
        ((Fintype.piFinset fun _ : Fin d ↦ J).restrict : ((Fin d → ℕ) → α) → _) ⁻¹' t |
      coordTail⟧ =ᵐ[ρ]
      ρ⟦((Fintype.piFinset fun _ : Fin d ↦ I).restrict : ((Fin d → ℕ) → α) → _) ⁻¹' s |
        coordTail⟧ *
      ρ⟦((Fintype.piFinset fun _ : Fin d ↦ J).restrict : ((Fin d → ℕ) → α) → _) ⁻¹' t |
        coordTail⟧ := by
  classical
  choose σ hσI hσJ using fun n ↦ I.exists_perm_eqOn_le_apply J hIJ n
  let rI : ((Fin d → ℕ) → α) → (↥(Fintype.piFinset fun _ : Fin d ↦ I) → α) :=
    (Fintype.piFinset fun _ : Fin d ↦ I).restrict
  let rJ : ((Fin d → ℕ) → α) → (↥(Fintype.piFinset fun _ : Fin d ↦ J) → α) :=
    (Fintype.piFinset fun _ : Fin d ↦ J).restrict
  have hIT (n : ℕ) : rI ⁻¹' s ∩ tensorReindex (σ n) ⁻¹' (rJ ⁻¹' t) =
      tensorReindex (σ n) ⁻¹' (rI ⁻¹' s ∩ rJ ⁻¹' t) := by
    rw [Set.preimage_inter]; congr 1; ext y; simp only [Set.mem_preimage]; congr! 1; ext ⟨i, hi⟩
    have hfix : σ n ∘ i = i := funext fun r ↦ hσI n (i r) (Fintype.mem_piFinset.mp hi r)
    simp [rI, tensorReindex_apply, hfix]
  have hBn (n : ℕ) : MeasurableSet[tensorTailFamily (fun i (y : (Fin d → ℕ) → α) ↦ y i) n]
      (tensorReindex (σ n) ⁻¹' (rJ ⁻¹' t)) := by
    let : MeasurableSpace ((Fin d → ℕ) → α) :=
      tensorTailFamily (fun i (y : (Fin d → ℕ) → α) ↦ y i) n
    exact (Measurable.of_eval fun q ↦ measurable_tensorTailFamily_of_le
      (X := fun i (y : (Fin d → ℕ) → α) ↦ y i)
      (fun r ↦ hσJ n (q.val r) (Fintype.mem_piFinset.mp q.property r)) :
      Measurable fun y : (Fin d → ℕ) → α ↦ rJ (tensorReindex (σ n) y)) ht
  have key := MeasureTheory.condExp_inter_ae_eq_mul_iInf (μ := ρ)
    (tensorTailFamily_antitone (fun i (y : (Fin d → ℕ) → α) ↦ y i))
    (tensorTailFamily_le_ambient 0 fun i _ ↦ measurable_pi_apply i)
    ((Finset.measurable_restrict _) hs) hBn (B := rJ ⁻¹' t)
    (fun n ↦ by
      rw [← tensorTail_eq_iInf_tensorTailFamily]
      exact hρ.condExp_preimage_tensorReindex_tensorTail (σ n) ((Finset.measurable_restrict _) ht))
    (fun n ↦ by
      rw [← tensorTail_eq_iInf_tensorTailFamily, hIT n]
      exact hρ.condExp_preimage_tensorReindex_tensorTail (σ n)
        (((Finset.measurable_restrict _) hs).inter ((Finset.measurable_restrict _) ht)))
  rwa [← tensorTail_eq_iInf_tensorTailFamily] at key

/-- Almost every regular conditional law of a jointly exchangeable finite tensor law `ρ` on
`(Fin d → ℕ) → α`, given its corner-tail $\sigma$-algebra, is jointly dissociated. -/
theorem JointlyExchangeableTensor.ae_jointlyDissociatedTensor_condExpKernel_tensorTail
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ]
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) :
    ∀ᵐ x ∂ρ, JointlyDissociatedTensor
      (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x) (fun i y ↦ y i) := by
  have hm := tensorTail_le_ambient (X := fun i (y : (Fin d → ℕ) → α) ↦ y i) 0
    (fun i _ ↦ measurable_pi_apply i)
  have hfin (I J : Finset ℕ) (hIJ : Disjoint I J) : ∀ᵐ x ∂ρ,
      IndepFun (fun y : (Fin d → ℕ) → α ↦ (Fintype.piFinset fun _ : Fin d ↦ I).restrict y)
        (fun y : (Fin d → ℕ) → α ↦ (Fintype.piFinset fun _ : Fin d ↦ J).restrict y)
        (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x) := by
    have hcond := (condIndepFun_iff_condExp_inter_preimage_eq_mul (hm' := hm) (μ := ρ)
      (Finset.measurable_restrict _) (Finset.measurable_restrict _)).2
      fun s t hs ht ↦ hρ.condExp_restrict_inter_tensorTail hIJ hs ht
    rw [condIndepFun_iff_map_prod_eq_prod_map_map (Finset.measurable_restrict _)
      (Finset.measurable_restrict _)] at hcond
    filter_upwards [ae_of_ae_trim hm hcond] with x hx
    rw [indepFun_iff_map_prod_eq_prod_map_map (Finset.measurable_restrict _).aemeasurable
      (Finset.measurable_restrict _).aemeasurable]
    rwa [Kernel.map_apply _ (by fun_prop), Kernel.prod_apply,
      Kernel.map_apply _ (Finset.measurable_restrict _),
      Kernel.map_apply _ (Finset.measurable_restrict _)] at hx
  have hall : ∀ᵐ x ∂ρ, ∀ I J : Finset ℕ, Disjoint I J →
      IndepFun (fun y : (Fin d → ℕ) → α ↦ (Fintype.piFinset fun _ : Fin d ↦ I).restrict y)
        (fun y : (Fin d → ℕ) → α ↦ (Fintype.piFinset fun _ : Fin d ↦ J).restrict y)
        (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x) := by
    simp only [ae_all_iff, Filter.eventually_imp_distrib_left]; exact hfin
  filter_upwards [hall] with x hx
  exact (jointlyDissociatedTensor_iff_indepFun_restrict fun i ↦ measurable_pi_apply i).2 hx

/-- Composing `condExpKernel` for `tensorTail` with the ambient measure `ρ` recovers `ρ`. -/
theorem comp_condExpKernel_tensorTail (ρ : Measure ((Fin d → ℕ) → α)) [IsFiniteMeasure ρ] :
    condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) ∘ₘ ρ = ρ := by
  have hm := tensorTail_le_ambient (X := fun i (y : (Fin d → ℕ) → α) ↦ y i) 0
    (fun i _ ↦ measurable_pi_apply i)
  let K := condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))
  ext s hs
  rw [Measure.bind_apply hs (K.measurable.mono hm le_rfl).aemeasurable,
    ← lintegral_trim hm (measurable_condExpKernel hs),
    ← Measure.bind_apply hs K.aemeasurable, condExpKernel_comp_trim hm]

/-- **Conull support inheritance for corner-tail conditional laws.** For any measurable set `S`
with `ρ Sᶜ = 0`, almost every corner-tail conditional law assigns zero mass to `Sᶜ`. -/
theorem ae_condExpKernel_tensorTail_compl_eq_zero {ρ : Measure ((Fin d → ℕ) → α)}
    [IsFiniteMeasure ρ] {S : Set ((Fin d → ℕ) → α)} (hS : MeasurableSet S) (hρS : ρ Sᶜ = 0) :
    ∀ᵐ x ∂ρ, (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i)) x) Sᶜ = 0 := by
  have hm := tensorTail_le_ambient (X := fun i (y : (Fin d → ℕ) → α) ↦ y i) 0
    (fun i _ ↦ measurable_pi_apply i)
  let K := condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))
  have hbind : ∫⁻ x, K x Sᶜ ∂ρ = 0 := by
    rw [← Measure.bind_apply hS.compl (K.measurable.mono hm le_rfl).aemeasurable,
      comp_condExpKernel_tensorTail ρ, hρS]
  exact (lintegral_eq_zero_iff' ((measurable_condExpKernel hS.compl).mono hm le_rfl).aemeasurable).1
    hbind

/-- Pushing `condExpKernel` for `tensorTail` forward along `tensorFinRestrict N` and composing with
`ρ` recovers the finite-window marginal `ρ.map (tensorFinRestrict N)`. -/
theorem comp_map_tensorFinRestrict_condExpKernel_tensorTail
    (ρ : Measure ((Fin d → ℕ) → α)) [IsFiniteMeasure ρ] (N : ℕ) :
    ((condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))).map
        (tensorFinRestrict N)) ∘ₘ ρ = ρ.map (tensorFinRestrict N) := by
  have hm := tensorTail_le_ambient (X := fun i (y : (Fin d → ℕ) → α) ↦ y i) 0
    (fun i _ ↦ measurable_pi_apply i)
  let K := condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))
  have hK : Measurable ⇑K := K.measurable.mono hm le_rfl
  have hKN : Measurable ⇑(K.map (tensorFinRestrict N)) :=
    (K.map (tensorFinRestrict N)).measurable.mono hm le_rfl
  ext s hs
  calc ((K.map (tensorFinRestrict N)) ∘ₘ ρ) s
      = ∫⁻ x, (K.map (tensorFinRestrict N)) x s ∂ρ := Measure.bind_apply hs hKN.aemeasurable
    _ = ∫⁻ x, K x (tensorFinRestrict N ⁻¹' s) ∂ρ :=
        lintegral_congr fun x ↦ Kernel.map_apply' _ (measurable_tensorFinRestrict N) x hs
    _ = (K ∘ₘ ρ) (tensorFinRestrict N ⁻¹' s) :=
        (Measure.bind_apply ((measurable_tensorFinRestrict N) hs) hK.aemeasurable).symm
    _ = (ρ.map (tensorFinRestrict N)) s := by
        rw [comp_condExpKernel_tensorTail ρ, Measure.map_apply (measurable_tensorFinRestrict N) hs]

private lemma ae_map_finRestrict_condExpKernel_compl_eq_zero
    {ρ : Measure ((Fin d → ℕ) → α)} [IsFiniteMeasure ρ] {N : ℕ}
    {S : Set ((Fin d → ℕ) → α)} {T : Set ((Fin d → Fin N) → α)}
    (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hsub : ∀ y : (Fin d → ℕ) → α, y ∈ S → tensorFinRestrict N y ∈ T) :
    ∀ᵐ x ∂ρ, ρ Sᶜ = 0 →
      (((condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))).map
        (tensorFinRestrict N)) x) Tᶜ = 0 := by
  by_cases h0 : ρ Sᶜ = 0
  · filter_upwards [ae_condExpKernel_tensorTail_compl_eq_zero hS h0] with x hx _
    rw [Kernel.map_apply' _ (measurable_tensorFinRestrict N) x hT.compl]
    exact measure_mono_null (t := Sᶜ) (fun y hy hys ↦ hy (hsub y hys)) hx
  · exact Eventually.of_forall fun _ h ↦ (h0 h).elim

/-- **Finite-window corner-tail disintegration** (general value space `α`). Almost every fiber of
`(condExpKernel ρ (tensorTail ...)).map (tensorFinRestrict N)` on `(Fin d → Fin N) → α` is a
probability measure, is `Equiv.Perm (Fin N)`-invariant, makes sub-cubes on disjoint subsets of
`Fin N` independent, and inherits `IsSymmetricTensor` support from `ρ`. -/
theorem JointlyExchangeableTensor.ae_map_tensorFinRestrict_condExpKernel_tensorTail
    {ρ : Measure ((Fin d → ℕ) → α)} [IsProbabilityMeasure ρ]
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) (N : ℕ) :
    let κ_N := (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))).map
      (tensorFinRestrict N)
    ∀ᵐ x ∂ρ, IsProbabilityMeasure (κ_N x) ∧
      (∀ π : Equiv.Perm (Fin N), (κ_N x).map (tensorReindex π) = κ_N x) ∧
      (∀ K L : Finset (Fin N), Disjoint K L →
        IndepFun (fun y ↦ (Fintype.piFinset fun _ : Fin d ↦ K).restrict y)
          (fun y ↦ (Fintype.piFinset fun _ : Fin d ↦ L).restrict y) (κ_N x)) ∧
      (ρ {x | ¬IsSymmetricTensor x} = 0 → (κ_N x) {y | ¬IsSymmetricTensor y} = 0) := by
  dsimp only
  let K := condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))
  have hsymm_ae := ae_map_finRestrict_condExpKernel_compl_eq_zero (ρ := ρ) (N := N)
    measurableSet_setOf_isSymmetricTensor measurableSet_setOf_isSymmetricTensor
    fun _ hy ↦ hy.tensorFinRestrict N
  filter_upwards [hρ.ae_jointlyExchangeableTensor_condExpKernel_tensorTail,
    hρ.ae_jointlyDissociatedTensor_condExpKernel_tensorTail, hsymm_ae] with x hexch hdiss hsymm
  have hmap_eq : (K.map (tensorFinRestrict N)) x = (K x).map (tensorFinRestrict N) :=
    Kernel.map_apply K (measurable_tensorFinRestrict N) x
  have hprob : IsProbabilityMeasure ((K x).map (tensorFinRestrict N)) :=
    ⟨by simp [Measure.map_apply (measurable_tensorFinRestrict N) .univ]⟩
  exact ⟨hmap_eq ▸ hprob, fun π ↦ hmap_eq ▸ map_tensorReindex_perm_finRestrict_eq hexch π,
    fun K' L' hKL ↦ hmap_eq ▸ indepFun_restrict_map_tensorFinRestrict hdiss hKL, hsymm⟩

/-- **Finite-window corner-tail disintegration with vanishing-diagonal inheritance.** When `α`
carries a zero element, almost every fiber of `(condExpKernel ρ (tensorTail ...)).map
(tensorFinRestrict N)` also inherits `IsVanishingDiagTensor` support from `ρ`. -/
theorem JointlyExchangeableTensor.ae_map_tensorFinRestrict_condExpKernel_tensorTail_zero
    [Zero α] {ρ : Measure ((Fin d → ℕ) → α)} [IsProbabilityMeasure ρ]
    (hρ : JointlyExchangeableTensor ρ (fun i x ↦ x i)) (N : ℕ) :
    let κ_N := (condExpKernel ρ (tensorTail (fun i (y : (Fin d → ℕ) → α) ↦ y i))).map
      (tensorFinRestrict N)
    ∀ᵐ x ∂ρ, IsProbabilityMeasure (κ_N x) ∧
      (∀ π : Equiv.Perm (Fin N), (κ_N x).map (tensorReindex π) = κ_N x) ∧
      (∀ K L : Finset (Fin N), Disjoint K L →
        IndepFun (fun y ↦ (Fintype.piFinset fun _ : Fin d ↦ K).restrict y)
          (fun y ↦ (Fintype.piFinset fun _ : Fin d ↦ L).restrict y) (κ_N x)) ∧
      (ρ {x | ¬IsSymmetricTensor x} = 0 → (κ_N x) {y | ¬IsSymmetricTensor y} = 0) ∧
      (ρ {x | ¬IsVanishingDiagTensor x} = 0 → (κ_N x) {y | ¬IsVanishingDiagTensor y} = 0) := by
  dsimp only
  have hdiag_ae := ae_map_finRestrict_condExpKernel_compl_eq_zero (ρ := ρ) (N := N)
    measurableSet_setOf_isVanishingDiagTensor measurableSet_setOf_isVanishingDiagTensor
    fun _ hy ↦ hy.tensorFinRestrict N
  filter_upwards [hρ.ae_map_tensorFinRestrict_condExpKernel_tensorTail N, hdiag_ae]
    with x ⟨hprob, hperm, hind, hsymm⟩ hdiag
  exact ⟨hprob, hperm, hind, hsymm, hdiag⟩
end Disintegration
/-! ## Non-Vacuity and Separation Witnesses -/
section Witnesses
/-- Deterministic `d`-ary tensor equal to `c` at injective multi-indices and `0` on the generalized
diagonal where two coordinates coincide. -/
noncomputable def offDiagConstTensor {d : ℕ} {ι α : Type*} [Zero α] (c : α)
    (i : Fin d → ι) : α :=
  Set.indicator {j : Fin d → ι | Function.Injective j} (fun _ ↦ c) i

/-- Explicit unfolding of `ProbabilityTheory.offDiagConstTensor`. -/
theorem offDiagConstTensor_def {d : ℕ} {ι α : Type*} [Zero α] (c : α) (i : Fin d → ι) :
    offDiagConstTensor c i =
      Set.indicator {j : Fin d → ι | Function.Injective j} (fun _ ↦ c) i := rfl

@[simp, grind =] lemma offDiagConstTensor_apply_of_injective {d : ℕ} {ι α : Type*} [Zero α] (c : α)
    {i : Fin d → ι} (hi : Function.Injective i) : offDiagConstTensor c i = c :=
  Set.indicator_of_mem hi _

@[simp, grind =] lemma offDiagConstTensor_apply_of_not_injective {d : ℕ} {ι α : Type*} [Zero α]
    (c : α) {i : Fin d → ι} (hi : ¬Function.Injective i) : offDiagConstTensor c i = 0 :=
  Set.indicator_of_notMem hi _

/-- Every `offDiagConstTensor` is axis-symmetric. -/
theorem isSymmetricTensor_offDiagConstTensor {d : ℕ} {ι α : Type*} [Zero α] (c : α) :
    IsSymmetricTensor (offDiagConstTensor (d := d) (ι := ι) c) := by
  intro i τ
  have hinj : Function.Injective (i ∘ τ) ↔ Function.Injective i :=
    ⟨fun h a b hab ↦ τ.symm.injective (h (by simp [Function.comp_apply, hab])),
      fun h ↦ h.comp τ.injective⟩
  by_cases hi : Function.Injective i <;> simp [hinj.2, hinj.1.mt, hi]

/-- Every `offDiagConstTensor` has vanishing generalized diagonal. -/
theorem isVanishingDiagTensor_offDiagConstTensor {d : ℕ} {ι α : Type*} [Zero α] (c : α) :
    IsVanishingDiagTensor (offDiagConstTensor (d := d) (ι := ι) c) :=
  fun _ hi ↦ offDiagConstTensor_apply_of_not_injective c hi

/-- Reindexing `offDiagConstTensor c` by any bijection `σ : Equiv.Perm ι` fixes it pointwise. -/
@[simp] theorem tensorReindex_perm_offDiagConstTensor {d : ℕ} {ι α : Type*} [Zero α] (c : α)
    (σ : Equiv.Perm ι) :
    tensorReindex σ (offDiagConstTensor (d := d) (ι := ι) c) = offDiagConstTensor c := by
  funext i; by_cases hi : Function.Injective i
  · simp [σ.injective.comp hi, hi]
  · simp [show ¬Function.Injective (σ ∘ i) from fun h ↦ hi ((σ.injective.of_comp_iff i).1 h), hi]

@[simp] private lemma injective_vecTwo_iff {α : Type*} {a b : α} :
    Function.Injective (![a, b] : Fin 2 → α) ↔ a ≠ b :=
  ⟨fun h hab ↦ Fin.zero_ne_one (h (by simpa using hab)), fun hab r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp [hab, hab.symm] at hrs ⊢⟩

/-- Non-vacuity witness for `IsSymmetricTensor` and `IsVanishingDiagTensor` on `(Fin 2 → ℕ) → ℝ`. -/
theorem exists_isSymmetricTensor_and_isVanishingDiagTensor :
    ∃ x : (Fin 2 → ℕ) → ℝ, x ≠ 0 ∧ IsSymmetricTensor x ∧ IsVanishingDiagTensor x := by
  refine ⟨offDiagConstTensor (1 : ℝ), fun h0 ↦ ?_, isSymmetricTensor_offDiagConstTensor 1,
    isVanishingDiagTensor_offDiagConstTensor 1⟩
  have h1 : offDiagConstTensor (1 : ℝ) (![0, 1] : Fin 2 → ℕ) = 0 := congrFun h0 ![0, 1]
  simp at h1

/-- Non-tautology witness for `IsSymmetricTensor` and `IsVanishingDiagTensor`. -/
theorem exists_not_isSymmetricTensor_and_exists_not_isVanishingDiagTensor :
    (∃ x : (Fin 2 → ℕ) → ℝ, ¬IsSymmetricTensor x) ∧
      (∃ y : (Fin 2 → ℕ) → ℝ, ¬IsVanishingDiagTensor y) := by
  refine ⟨⟨fun i ↦ (i 0 : ℝ), fun hsymm ↦ ?_⟩, ⟨fun _ ↦ (1 : ℝ), fun hdiag ↦ ?_⟩⟩
  · have h := hsymm ![0, 1] (Equiv.swap 0 1); norm_num at h
  · exact one_ne_zero (hdiag ![0, 0] (by simp))

/-- Positive witness for `JointlyExchangeableTensor` and `JointlyDissociatedTensor`: the i.i.d.
standard Gaussian law on `(Fin 2 → ℕ) → ℝ` is both jointly exchangeable and jointly dissociated. -/
theorem exists_jointlyExchangeableTensor_and_jointlyDissociatedTensor :
    ∃ (ρ : Measure ((Fin 2 → ℕ) → ℝ)) (_ : IsProbabilityMeasure ρ),
      JointlyExchangeableTensor ρ (fun i x ↦ x i) ∧
        JointlyDissociatedTensor ρ (fun i x ↦ x i) := by
  let μ : (Fin 2 → ℕ) → Measure ℝ := fun _ ↦ gaussianReal 0 1
  refine ⟨Measure.infinitePi μ, inferInstance, ?_, ?_⟩
  · rw [jointlyExchangeableTensor_iff]; intro σ
    have hinj : Function.Injective (fun i : Fin 2 → ℕ ↦ σ ∘ i) :=
      fun i j hij ↦ funext fun r ↦ σ.injective (congrFun hij r)
    simpa only [Measure.map_id'] using Measure.map_infinitePi_infinitePi_of_inj (P := μ) hinj
  · rw [jointlyDissociatedTensor_iff]; intro I J hIJ
    exact TauCeti.Probability.indep_blockSigma_of_disjoint
      (iIndepFun_infinitePi (P := μ) (X := fun _ (u : ℝ) ↦ u) (fun _ ↦ measurable_id))
      (fun i ↦ measurable_pi_apply i)
      (Set.disjoint_left.2 fun i hiI hiJ ↦ Set.disjoint_left.1 hIJ (hiI 0) (hiJ 0))

/-- Non-tautology witness for `JointlyExchangeableTensor` on `(Fin 2 → ℕ) → ℝ`. -/
theorem exists_not_jointlyExchangeableTensor :
    ∃ (ρ : Measure ((Fin 2 → ℕ) → ℝ)) (_ : IsProbabilityMeasure ρ),
      ¬JointlyExchangeableTensor ρ (fun i x ↦ x i) := by
  let x₀ : (Fin 2 → ℕ) → ℝ := fun i ↦ if i 0 = 0 ∧ i 1 = 1 then 1 else 0
  refine ⟨Measure.dirac x₀, inferInstance, fun hexch ↦ ?_⟩
  have hmap := hexch.map_tensorReindex (Equiv.swap 0 1)
  rw [Measure.map_dirac' (measurable_tensorReindex (Equiv.swap 0 1)) x₀] at hmap
  refine dirac_ne_dirac (fun hEq ↦ ?_) hmap
  have hval := congrFun hEq ![0, 1]; simp [x₀, tensorReindex_apply] at hval

/-- **Nontrivial mixture witness separating `JointlyExchangeableTensor` from
`JointlyDissociatedTensor`.** On `(Fin 2 → ℕ) → ℝ`, the equal mixture of `offDiagConstTensor 1` and
`offDiagConstTensor 2` is supported on symmetric vanishing-diagonal tensors and is jointly
exchangeable yet **not** jointly dissociated, while almost every corner-tail conditional law is
both jointly exchangeable and jointly dissociated. -/
theorem exists_jointlyExchangeableTensor_and_not_jointlyDissociatedTensor :
    ∃ (ρ : Measure ((Fin 2 → ℕ) → ℝ)) (_ : IsProbabilityMeasure ρ),
      ρ {x | ¬IsSymmetricTensor x} = 0 ∧ ρ {x | ¬IsVanishingDiagTensor x} = 0 ∧
      JointlyExchangeableTensor ρ (fun i x ↦ x i) ∧
      ¬JointlyDissociatedTensor ρ (fun i x ↦ x i) ∧
      (∀ᵐ x ∂ρ,
        JointlyExchangeableTensor
          (condExpKernel ρ (tensorTail (fun i (y : (Fin 2 → ℕ) → ℝ) ↦ y i)) x) (fun i y ↦ y i) ∧
        JointlyDissociatedTensor
          (condExpKernel ρ (tensorTail (fun i (y : (Fin 2 → ℕ) → ℝ) ↦ y i)) x)
            (fun i y ↦ y i)) := by
  let t₁ : (Fin 2 → ℕ) → ℝ := offDiagConstTensor 1
  let t₂ : (Fin 2 → ℕ) → ℝ := offDiagConstTensor 2
  let ρ : Measure ((Fin 2 → ℕ) → ℝ) :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac t₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac t₂
  have hprob : IsProbabilityMeasure ρ := ⟨by simp [ρ, ENNReal.inv_two_add_inv_two]⟩
  have hsymm : ρ {x | ¬IsSymmetricTensor x} = 0 := by
    suffices IsSymmetricTensor t₁ ∧ IsSymmetricTensor t₂ by simpa [ρ] using this
    exact ⟨isSymmetricTensor_offDiagConstTensor 1, isSymmetricTensor_offDiagConstTensor 2⟩
  have hdiag : ρ {x | ¬IsVanishingDiagTensor x} = 0 := by
    suffices IsVanishingDiagTensor t₁ ∧ IsVanishingDiagTensor t₂ by simpa [ρ] using this
    exact ⟨isVanishingDiagTensor_offDiagConstTensor 1, isVanishingDiagTensor_offDiagConstTensor 2⟩
  have hexch : JointlyExchangeableTensor ρ (fun i x ↦ x i) := by
    rw [jointlyExchangeableTensor_iff]; intro σ
    have hmap : ρ.map (tensorReindex σ) = ρ := by
      dsimp only [ρ]
      rw [Measure.map_add _ _ (measurable_tensorReindex σ), Measure.map_smul, Measure.map_smul,
        Measure.map_dirac' (measurable_tensorReindex σ) t₁,
        Measure.map_dirac' (measurable_tensorReindex σ) t₂]
      · simp [t₁, t₂, tensorReindex_perm_offDiagConstTensor]
      all_goals exact (measurable_tensorReindex σ).aemeasurable
    simpa only [← tensorReindex_def, Measure.map_id'] using hmap
  have hnot_diss : ¬JointlyDissociatedTensor ρ (fun i x ↦ x i) := by
    intro hdiss
    let I : Set ℕ := {0, 1}; let J : Set ℕ := {2, 3}
    have hIJ : Disjoint I J := by
      rw [Set.disjoint_left]; rintro k (rfl | rfl) (hk | hk) <;> cases hk
    have hpI : (![0, 1] : Fin 2 → ℕ) ∈ {i : Fin 2 → ℕ | ∀ r, i r ∈ I} :=
      Fin.forall_fin_two.2 ⟨by simp [I], by simp [I]⟩
    have hqJ : (![2, 3] : Fin 2 → ℕ) ∈ {i : Fin 2 → ℕ | ∀ r, i r ∈ J} :=
      Fin.forall_fin_two.2 ⟨by simp [J], by simp [J]⟩
    let A : Set ((Fin 2 → ℕ) → ℝ) := (fun x ↦ x ![0, 1]) ⁻¹' {(1 : ℝ)}
    let B : Set ((Fin 2 → ℕ) → ℝ) := (fun x ↦ x ![2, 3]) ⁻¹' {(1 : ℝ)}
    have hfactor := (Indep_iff _ _ ρ).1 (hdiss hIJ) A B
      ((TauCeti.Probability.measurable_blockSigma_of_mem hpI) (measurableSet_singleton 1))
      ((TauCeti.Probability.measurable_blockSigma_of_mem hqJ) (measurableSet_singleton 1))
    have hA_m : MeasurableSet A := (measurableSet_singleton 1).preimage (measurable_pi_apply _)
    have hB_m : MeasurableSet B := (measurableSet_singleton 1).preimage (measurable_pi_apply _)
    have hρA : ρ A = 2⁻¹ := by simp [ρ, A, t₁, t₂, Measure.dirac_apply' _ hA_m]
    have hρB : ρ B = 2⁻¹ := by simp [ρ, B, t₁, t₂, Measure.dirac_apply' _ hB_m]
    have hρAB : ρ (A ∩ B) = 2⁻¹ := by
      simp [ρ, A, B, t₁, t₂, Measure.dirac_apply' _ (hA_m.inter hB_m)]
    rw [hρAB, hρA, hρB] at hfactor
    have hreal := congrArg ENNReal.toReal hfactor
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hreal; norm_num at hreal
  refine ⟨ρ, hprob, hsymm, hdiag, hexch, hnot_diss, ?_⟩
  filter_upwards [hexch.ae_jointlyExchangeableTensor_condExpKernel_tensorTail,
    hexch.ae_jointlyDissociatedTensor_condExpKernel_tensorTail] with x hx₁ hx₂
  exact ⟨hx₁, hx₂⟩

end Witnesses
end ProbabilityTheory

module

public import PaperLib.Dynamics.HyperbolicMarkovCoding.FlowBasicSet
public import PaperLib.Dynamics.HyperbolicMarkovCoding.HolderPotential
public import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Pinsker

/-!
# One-Sided Markov Branch Entropy, Rokhlin's Formula, and Single-Step Pinsker Inequality

One-sided symbolic atom partitions, generating cylinder π-systems, measurable inverse branches,
branch transfer operators, Radon–Nikodym branch conditional probabilities, Rokhlin's entropy
formula, the Rokhlin–Ruelle KL free-energy identity, variational nonpositivity with equality
characterization, and the single-step branch Pinsker inequality.

## Main declarations
- `oneSidedAtomPartition`, `oneSidedAtomSet`, `oneSidedCylinder`, `oneSidedCylinders`,
  `isPiSystem_oneSidedCylinders`, `generateFrom_oneSidedAtomPartition`,
  `generateFrom_oneSidedCylinders`, `isOneSidedGenerator_oneSidedAtomPartition`.
- `oneSidedBranchDomain`, `oneSidedInverseBranch`, `branchWeight`, `sftBranchTransferOp`,
  `branchCondProb`, `setIntegral_branchCondProb`, `integral_branchCondProb_mul`,
  `sum_branchCondProb_ae_eq_one`, `branchCondProb_ae_le_one`,
  `branchCondProb_ae_eq_zero_of_notMem_domain`, `integrable_branchCondProb`.
- `kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog`, `branchKLTerm`, `branchKLDiv`,
  `measureFreeEnergy_log_eq_neg_integral_branchKLDiv`, `measureFreeEnergy_log_nonpos`,
  `measureFreeEnergy_log_eq_zero_iff`, `abs_integral_sub_sftBranchTransferOp_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### One-Sided Atom Partition, Generator Theorem, and Prefix Cylinders -/

section BasicSetsAndCylinders
variable {ι : Type*}
/-- Zero-coordinate cylinder atom `{x ∈ Σ_T^+ | x_0 = a}` for a symbol `a : ι`. -/
def oneSidedAtomSet (T : ι → ι → Prop) (a : ι) : Set (OneSidedMarkovSpace T) := {x | x.val 0 = a}

lemma oneSidedAtomSet_def (T : ι → ι → Prop) (a : ι) :
    oneSidedAtomSet T a = {x | x.val 0 = a} := rfl

@[simp, grind =] lemma mem_oneSidedAtomSet_iff {T : ι → ι → Prop} {a : ι}
    {x : OneSidedMarkovSpace T} : x ∈ oneSidedAtomSet T a ↔ x.val 0 = a := Iff.rfl

/-- Finite prefix cylinder `{x ∈ Σ_T^+ | ∀ j : Fin n, x_j = w_j}` determined by a word `w`. -/
def oneSidedCylinder (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) : Set (OneSidedMarkovSpace T) :=
  {x | ∀ j : Fin n, x.val j.val = w j}

lemma oneSidedCylinder_def (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) :
    oneSidedCylinder T w = {x | ∀ j : Fin n, x.val j.val = w j} := rfl

@[simp, grind =] lemma mem_oneSidedCylinder_iff {T : ι → ι → Prop} {n : ℕ} {w : Fin n → ι}
    {x : OneSidedMarkovSpace T} : x ∈ oneSidedCylinder T w ↔ ∀ j : Fin n, x.val j.val = w j :=
        Iff.rfl

/-- The collection of all finite prefix cylinders in `Dynamics.OneSidedMarkovSpace T`. -/
def oneSidedCylinders (T : ι → ι → Prop) : Set (Set (OneSidedMarkovSpace T)) :=
  {s | ∃ (n : ℕ) (w : Fin n → ι), s = oneSidedCylinder T w}

lemma oneSidedCylinders_def (T : ι → ι → Prop) :
    oneSidedCylinders T = {s | ∃ (n : ℕ) (w : Fin n → ι), s = oneSidedCylinder T w} := rfl

@[simp, grind =] lemma mem_oneSidedCylinders_iff {T : ι → ι → Prop}
    {s : Set (OneSidedMarkovSpace T)} :
    s ∈ oneSidedCylinders T ↔ ∃ (n : ℕ) (w : Fin n → ι), s = oneSidedCylinder T w := Iff.rfl

/-- The family of finite prefix cylinders on `Dynamics.OneSidedMarkovSpace T` is a π-system. -/
theorem isPiSystem_oneSidedCylinders (T : ι → ι → Prop) : IsPiSystem (oneSidedCylinders T) := by
  rintro _ ⟨n₁, w₁, rfl⟩ _ ⟨n₂, w₂, rfl⟩ ⟨x, hx₁, hx₂⟩
  refine ⟨max n₁ n₂, fun j ↦ x.val j.val, ?_⟩
  ext y; simp only [Set.mem_inter_iff, mem_oneSidedCylinder_iff]
  refine ⟨fun ⟨hy₁, hy₂⟩ j ↦ if h : j.val < n₁ then (hy₁ ⟨j.val, h⟩).trans (hx₁ ⟨j.val, h⟩).symm
      else (hy₂ ⟨j.val, by omega⟩).trans (hx₂ ⟨j.val, by omega⟩).symm,
    fun hy ↦ ⟨fun j ↦ (hy ⟨j.val, lt_of_lt_of_le j.isLt (le_max_left _ _)⟩).trans (hx₁ j),
      fun j ↦ (hy ⟨j.val, lt_of_lt_of_le j.isLt (le_max_right _ _)⟩).trans (hx₂ j)⟩⟩

/-- Every zero-coordinate atom set `Dynamics.oneSidedAtomSet T a` is measurable. -/
theorem measurableSet_oneSidedAtomSet [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (T : ι → ι → Prop) (a : ι) : MeasurableSet (oneSidedAtomSet T a) :=
  (measurableSet_singleton a).preimage (measurable_val_apply_oneSided T 0)

/-- Every finite prefix cylinder `Dynamics.oneSidedCylinder T w` is measurable. -/
theorem measurableSet_oneSidedCylinder [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (T : ι → ι → Prop) {n : ℕ} (w : Fin n → ι) : MeasurableSet (oneSidedCylinder T w) := by
  rw [show oneSidedCylinder T w =
      ⋂ j : Fin n, (fun x : OneSidedMarkovSpace T ↦ x.val j.val) ⁻¹' {w j}
    by ext x; simp [oneSidedCylinder_def]]
  exact MeasurableSet.iInter fun j ↦
    (measurableSet_singleton (w j)).preimage (measurable_val_apply_oneSided T j.val)
end BasicSetsAndCylinders

section AtomPartitionAndGenerator
variable {ι : Type*} [Finite ι]

/-- Zero-coordinate atom partition of `Dynamics.OneSidedMarkovSpace T` into symbol fibers. -/
noncomputable def oneSidedAtomPartition (T : ι → ι → Prop) :
    Finpartition (Set.univ : Set (OneSidedMarkovSpace T)) :=
  Finpartition.ofFibers fun x : OneSidedMarkovSpace T ↦ x.val 0

lemma oneSidedAtomPartition_def (T : ι → ι → Prop) :
    oneSidedAtomPartition T = Finpartition.ofFibers (fun x : OneSidedMarkovSpace T ↦ x.val 0) := rfl

private lemma preimage_oneSidedAtomPartition_iterate (T : ι → ι → Prop) (j : ℕ) :
    (oneSidedAtomPartition T).preimage ((oneSidedMarkovShift T)^[j]) =
      Finpartition.ofFibers (fun x : OneSidedMarkovSpace T ↦ x.val j) := by
  ext B; simp only [Finpartition.mem_parts_preimage_iff, oneSidedAtomPartition_def,
    Finpartition.mem_ofFibers_parts]
  refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hx ▸ rfl⟩,
    _, ⟨(oneSidedMarkovShift T)^[j] x, rfl⟩, by rw [← hx]; ext z; simp⟩⟩
  rintro ⟨hB, -, ⟨_, rfl⟩, rfl⟩; obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp hB
  exact ⟨x, by ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff,
    oneSidedMarkovShift_iterate_val_apply, zero_add] at hx ⊢; rw [hx]⟩

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
private lemma measurableSet_of_finite_singleton (S : Set ι) : MeasurableSet S :=
  Set.biUnion_of_singleton S ▸ S.toFinite.measurableSet_biUnion fun a _ ↦ measurableSet_singleton a

/-- Every part of `Dynamics.oneSidedAtomPartition T` is measurable. -/
theorem measurableSet_of_mem_oneSidedAtomPartition (T : ι → ι → Prop)
    {A : Set (OneSidedMarkovSpace T)} (hA : A ∈ (oneSidedAtomPartition T).parts) :
    MeasurableSet A :=
  Finpartition.measurableSet_of_mem_ofFibers (measurable_val_apply_oneSided T 0) hA

/-- The shifted atom partitions generate the σ-algebra of `Dynamics.OneSidedMarkovSpace T`. -/
theorem generateFrom_oneSidedAtomPartition {T : ι → ι → Prop} :
    (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom (⋃ j : ℕ,
        (((oneSidedAtomPartition T).preimage ((oneSidedMarkovShift T)^[j])).parts :
          Set (Set (OneSidedMarkovSpace T)))) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun B hB ↦ ?_)
  · change MeasurableSpace.comap Subtype.val MeasurableSpace.pi ≤ _
    set m := MeasurableSpace.generateFrom (⋃ j : ℕ,
      (((oneSidedAtomPartition T).preimage ((oneSidedMarkovShift T)^[j])).parts :
        Set (Set (OneSidedMarkovSpace T))))
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]; refine iSup_le fun j ↦ ?_
    rw [MeasurableSpace.comap_comp]; rintro _ ⟨S, -, rfl⟩
    change MeasurableSet[m] ((fun x : OneSidedMarkovSpace T ↦ x.val j) ⁻¹' S)
    rw [show (fun x : OneSidedMarkovSpace T ↦ x.val j) ⁻¹' S =
      ⋃ a ∈ S, {x : OneSidedMarkovSpace T | x.val j = a} by ext x; simp]
    refine @MeasurableSet.biUnion _ _ m _ _ S.toFinite.countable fun a _ ↦ ?_
    by_cases hne : ({x : OneSidedMarkovSpace T | x.val j = a}).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      refine MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.mpr ⟨j, ?_⟩)
      rw [preimage_oneSidedAtomPartition_iterate, mem_coe, Finpartition.mem_ofFibers_parts]
      exact ⟨x₀, by ext z; simp [show x₀.val j = a from hx₀]⟩
    · exact Set.not_nonempty_iff_eq_empty.mp hne ▸ @MeasurableSet.empty _ m
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB; rw [preimage_oneSidedAtomPartition_iterate] at hj
    exact Finpartition.measurableSet_of_mem_ofFibers (measurable_val_apply_oneSided T j) hj

/-- `Dynamics.oneSidedAtomPartition T` is a one-sided generator for any finite measure. -/
theorem isOneSidedGenerator_oneSidedAtomPartition {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} [IsFiniteMeasure μ] :
    MeasureTheory.IsOneSidedGenerator (oneSidedMarkovShift T) μ (oneSidedAtomPartition T) :=
  MeasureTheory.IsOneSidedGenerator.of_generateFrom_eq generateFrom_oneSidedAtomPartition

/-- KS entropy of `oneSidedMarkovShift T` equals dynamical entropy of `oneSidedAtomPartition T`. -/
theorem kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ =
      ENNReal.ofReal (MeasureTheory.dynamicalPartitionEntropy (oneSidedMarkovShift T) μ
        (oneSidedAtomPartition T)) :=
  hμ.kolmogorovSinaiEntropy_eq_of_generateFrom_eq generateFrom_oneSidedAtomPartition

/-- Every shift-invariant probability measure on a finite-alphabet one-sided shift has finite
KS entropy. -/
theorem kolmogorovSinaiEntropy_oneSidedMarkovShift_lt_top {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ < ⊤ :=
  hμ.kolmogorovSinaiEntropy_lt_top_of_generateFrom_eq generateFrom_oneSidedAtomPartition

/-- Finite prefix cylinders generate the σ-algebra of `Dynamics.OneSidedMarkovSpace T`. -/
theorem generateFrom_oneSidedCylinders {T : ι → ι → Prop} :
    (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) =
      MeasurableSpace.generateFrom (oneSidedCylinders T) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun _ ⟨_, _, hr⟩ ↦
    hr ▸ measurableSet_oneSidedCylinder T _)
  rw [generateFrom_oneSidedAtomPartition]; refine MeasurableSpace.generateFrom_le fun B hB ↦ ?_
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
  rw [preimage_oneSidedAtomPartition_iterate, mem_coe, Finpartition.mem_ofFibers_parts] at hj
  obtain ⟨x₀, rfl⟩ := hj
  rw [show (fun x : OneSidedMarkovSpace T ↦ x.val j) ⁻¹' {x₀.val j} =
      ⋃ (w : Fin (j + 1) → ι) (_ : w ⟨j, Nat.lt_succ_self j⟩ = x₀.val j), oneSidedCylinder T w by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion,
      mem_oneSidedCylinder_iff]
    exact ⟨fun hx ↦ ⟨fun k ↦ x.val k.val, hx, fun _ ↦ rfl⟩,
      fun ⟨w, hw, hxw⟩ ↦ (hxw ⟨j, Nat.lt_succ_self j⟩).trans hw⟩]
  exact MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSpace.measurableSet_generateFrom ⟨j + 1, w, rfl⟩
end AtomPartitionAndGenerator

/-! ### Inverse Branches, Branch Transfer Operators, and Branch Conditional Probabilities -/

section InverseBranchesBasic
variable {ι : Type*}
/-- Admissible follower domain `{x ∈ Σ_T^+ | T(a, x_0)}` on which symbol `a` can be prepended. -/
def oneSidedBranchDomain (T : ι → ι → Prop) (a : ι) : Set (OneSidedMarkovSpace T) :=
  {x | T a (x.val 0)}

lemma oneSidedBranchDomain_def (T : ι → ι → Prop) (a : ι) :
    oneSidedBranchDomain T a = {x | T a (x.val 0)} := rfl

/-- Totalized inverse branch prepending `a` on `oneSidedBranchDomain T a` and `id` outside it. -/
noncomputable def oneSidedInverseBranch (T : ι → ι → Prop) (a : ι) (x : OneSidedMarkovSpace T) :
    OneSidedMarkovSpace T := by
  classical exact if h : T a (x.val 0) then oneSidedMarkovCons a x h else x

lemma oneSidedInverseBranch_def (T : ι → ι → Prop) (a : ι) (x : OneSidedMarkovSpace T) :
    oneSidedInverseBranch T a x =
      (by classical exact if h : T a (x.val 0) then oneSidedMarkovCons a x h else x) := rfl

/-- Branch weight `1_{T(a, x_0)} · g(a · x)` attached to a potential weight `g` on symbol `a`. -/
noncomputable def branchWeight (T : ι → ι → Prop) (g : OneSidedMarkovSpace T → ℝ) (a : ι)
    (x : OneSidedMarkovSpace T) : ℝ :=
  (oneSidedBranchDomain T a).indicator (fun z ↦ g (oneSidedInverseBranch T a z)) x

lemma branchWeight_def (T : ι → ι → Prop) (g : OneSidedMarkovSpace T → ℝ) (a : ι)
    (x : OneSidedMarkovSpace T) :
    branchWeight T g a x =
      (oneSidedBranchDomain T a).indicator (fun z ↦ g (oneSidedInverseBranch T a z)) x := rfl

/-- Branch transfer operator `(L_g φ)(x) = ∑_a branchWeight T g a x * φ(a · x)`. -/
noncomputable def sftBranchTransferOp [Fintype ι] (T : ι → ι → Prop)
    (g φ : OneSidedMarkovSpace T → ℝ) (x : OneSidedMarkovSpace T) : ℝ :=
  ∑ a : ι, branchWeight T g a x * φ (oneSidedInverseBranch T a x)

lemma sftBranchTransferOp_def [Fintype ι] (T : ι → ι → Prop) (g φ : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) :
    sftBranchTransferOp T g φ x =
      ∑ a : ι, branchWeight T g a x * φ (oneSidedInverseBranch T a x) := rfl

variable {T : ι → ι → Prop} {g : OneSidedMarkovSpace T → ℝ} {a : ι} {x : OneSidedMarkovSpace T}
@[simp, grind =] lemma mem_oneSidedBranchDomain_iff :
    x ∈ oneSidedBranchDomain T a ↔ T a (x.val 0) := Iff.rfl

/-- On `oneSidedBranchDomain T a`, `oneSidedInverseBranch T a` agrees with `oneSidedMarkovCons`. -/
theorem oneSidedInverseBranch_of_mem (hx : x ∈ oneSidedBranchDomain T a) :
    oneSidedInverseBranch T a x = oneSidedMarkovCons a x (mem_oneSidedBranchDomain_iff.mp hx) := by
  classical exact dite_eq_left (mem_oneSidedBranchDomain_iff.mp hx)

/-- Outside `oneSidedBranchDomain T a`, `oneSidedInverseBranch T a` defaults to the identity. -/
theorem oneSidedInverseBranch_of_notMem (hx : x ∉ oneSidedBranchDomain T a) :
    oneSidedInverseBranch T a x = x := by
  classical exact dite_eq_right fun h ↦ hx (mem_oneSidedBranchDomain_iff.mpr h)

/-- `oneSidedInverseBranch T a` is a right inverse to `oneSidedMarkovShift T` on its domain. -/
@[simp] theorem oneSidedMarkovShift_oneSidedInverseBranch (hx : x ∈ oneSidedBranchDomain T a) :
    oneSidedMarkovShift T (oneSidedInverseBranch T a x) = x := by
  rw [oneSidedInverseBranch_of_mem hx, oneSidedMarkovShift_oneSidedMarkovCons]

/-- Prepending `x_0` to `σ_T^+(x)` recovers `x`. -/
@[simp] theorem oneSidedInverseBranch_oneSidedMarkovShift (x : OneSidedMarkovSpace T) :
    oneSidedInverseBranch T (x.val 0) (oneSidedMarkovShift T x) = x := by
  rw [oneSidedInverseBranch_of_mem (x.property 0), oneSidedMarkovCons_oneSidedMarkovShift]

/-- On `oneSidedAtomSet T a`, `oneSidedInverseBranch T a ∘ oneSidedMarkovShift T = id`. -/
theorem oneSidedInverseBranch_oneSidedMarkovShift_of_mem (hx : x ∈ oneSidedAtomSet T a) :
    oneSidedInverseBranch T a (oneSidedMarkovShift T x) = x := by
  rw [← mem_oneSidedAtomSet_iff.mp hx, oneSidedInverseBranch_oneSidedMarkovShift]

@[simp] lemma branchWeight_of_mem (hx : x ∈ oneSidedBranchDomain T a) :
    branchWeight T g a x = g (oneSidedInverseBranch T a x) := Set.indicator_of_mem hx _

@[simp] lemma branchWeight_of_notMem (hx : x ∉ oneSidedBranchDomain T a) :
    branchWeight T g a x = 0 := Set.indicator_of_notMem hx _

/-- Nonnegativity of `Dynamics.branchWeight` for a nonnegative weight `g`. -/
theorem branchWeight_nonneg (hg : ∀ y, 0 ≤ g y) (a : ι) (x : OneSidedMarkovSpace T) :
    0 ≤ branchWeight T g a x := Set.indicator_nonneg (fun _ _ ↦ hg _) x
end InverseBranchesBasic

section InverseBranchesMeasurable
variable {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
/-- Every inverse-branch domain `Dynamics.oneSidedBranchDomain T a` is measurable. -/
theorem measurableSet_oneSidedBranchDomain (T : ι → ι → Prop) (a : ι) :
    MeasurableSet (oneSidedBranchDomain T a) :=
  (measurableSet_of_finite_singleton {b : ι | T a b}).preimage (measurable_val_apply_oneSided T 0)

/-- Every totalized inverse branch `Dynamics.oneSidedInverseBranch T a` is measurable. -/
theorem measurable_oneSidedInverseBranch (T : ι → ι → Prop) (a : ι) :
    Measurable (oneSidedInverseBranch T a) := by
  classical
  refine Measurable.subtype_mk (Measurable.of_eval fun n ↦ ?_)
  have hite {f : OneSidedMarkovSpace T → ι} (hf : Measurable f)
      (h : ∀ x ∈ oneSidedBranchDomain T a, (oneSidedInverseBranch T a x).val n = f x) :
      Measurable fun x : OneSidedMarkovSpace T ↦ (oneSidedInverseBranch T a x).val n :=
    (show (fun x ↦ (oneSidedInverseBranch T a x).val n) = fun x ↦
      if x ∈ oneSidedBranchDomain T a then f x else x.val n from funext fun x ↦ by
        by_cases hx : x ∈ oneSidedBranchDomain T a
        · rw [ite_eq_left hx, h x hx]
        · rw [ite_eq_right hx, oneSidedInverseBranch_of_notMem hx]).symm ▸
      Measurable.ite (measurableSet_oneSidedBranchDomain T a) hf (measurable_val_apply_oneSided T n)
  cases n with
  | zero => exact hite measurable_const fun _ hx ↦
      (by rw [oneSidedInverseBranch_of_mem hx, oneSidedMarkovCons_val_zero])
  | succ k => exact hite (measurable_val_apply_oneSided T k) fun _ hx ↦
      (by rw [oneSidedInverseBranch_of_mem hx, oneSidedMarkovCons_val_succ])

/-- Measurability of `Dynamics.branchWeight T g a` for measurable `g`. -/
theorem measurable_branchWeight {T : ι → ι → Prop} {g : OneSidedMarkovSpace T → ℝ}
    (hg : Measurable g) (a : ι) : Measurable (branchWeight T g a) :=
  (hg.comp (measurable_oneSidedInverseBranch T a)).indicator
    (measurableSet_oneSidedBranchDomain T a)
end InverseBranchesMeasurable

/-- Measurability of `Dynamics.sftBranchTransferOp T g φ` for measurable `g` and `φ`. -/
theorem measurable_sftBranchTransferOp {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {T : ι → ι → Prop} {g φ : OneSidedMarkovSpace T → ℝ}
    (hg : Measurable g) (hφ : Measurable φ) : Measurable (sftBranchTransferOp T g φ) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    (measurable_branchWeight hg a).mul (hφ.comp (measurable_oneSidedInverseBranch T a))

section BranchCondProbAPI
variable {ι : Type*} [MeasurableSpace ι]
/-- Radon–Nikodym branch conditional probability `q_a(x) = d((μ|_{C_a}) ∘ σ⁻¹)/dμ (x)`. -/
noncomputable def branchCondProb (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    (a : ι) (x : OneSidedMarkovSpace T) : ℝ :=
  (((μ.restrict (oneSidedAtomSet T a)).map (oneSidedMarkovShift T)).rnDeriv μ x).toReal

lemma branchCondProb_def (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    (a : ι) (x : OneSidedMarkovSpace T) :
    branchCondProb T μ a x =
      (((μ.restrict (oneSidedAtomSet T a)).map (oneSidedMarkovShift T)).rnDeriv μ x).toReal := rfl

/-- Measurability of `Dynamics.branchCondProb T μ a`. -/
theorem measurable_branchCondProb (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    (a : ι) : Measurable (branchCondProb T μ a) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal

/-- Nonnegativity of `Dynamics.branchCondProb T μ a`. -/
theorem branchCondProb_nonneg (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    (a : ι) (x : OneSidedMarkovSpace T) : 0 ≤ branchCondProb T μ a x := ENNReal.toReal_nonneg

variable {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
private lemma map_restrict_oneSidedAtomSet_le (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (a : ι) : (μ.restrict (oneSidedAtomSet T a)).map (oneSidedMarkovShift T) ≤ μ :=
  Measure.le_iff.mpr fun s hs ↦ by
    rw [Measure.map_apply (measurable_oneSidedMarkovShift T) hs,
      Measure.restrict_apply ((measurable_oneSidedMarkovShift T) hs)]
    exact (measure_mono Set.inter_subset_left).trans_eq (hμ.measure_preimage hs.nullMeasurableSet)

private lemma sum_measureReal_atom_inter [Fintype ι] [MeasurableSingletonClass ι]
    [IsFiniteMeasure μ] {E : Set (OneSidedMarkovSpace T)} (hE : MeasurableSet E) :
    ∑ a : ι, μ.real (oneSidedAtomSet T a ∩ E) = μ.real E := by
  rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun a ↦ oneSidedAtomSet T a ∩ E)
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1))
      (fun a _ ↦ (measurableSet_oneSidedAtomSet T a).inter hE),
    show (⋃ a ∈ (Finset.univ : Finset ι), oneSidedAtomSet T a ∩ E) = E by
      ext x; simp [oneSidedAtomSet_def]]

private lemma integral_eq_sum_oneSidedAtomSet [Fintype ι] [MeasurableSingletonClass ι]
    {f : OneSidedMarkovSpace T → ℝ} (hf : Integrable f μ) :
    ∫ y, f y ∂μ = ∑ a : ι, ∫ y in oneSidedAtomSet T a, f y ∂μ := by
  rw [← setIntegral_univ, ← show (⋃ a ∈ (Finset.univ : Finset ι), oneSidedAtomSet T a) = Set.univ
      by ext x; simp [oneSidedAtomSet_def],
    MeasureTheory.integral_biUnion_finset Finset.univ (fun a _ ↦ measurableSet_oneSidedAtomSet T a)
      (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂))
      (fun _ _ ↦ hf.integrableOn)]

variable [IsProbabilityMeasure μ]
/-- Set-integral identity `∫ x in s, branchCondProb T μ a x ∂μ = μ.real (C_a ∩ σ⁻¹ s)`. -/
theorem setIntegral_branchCondProb (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (a : ι)
    {s : Set (OneSidedMarkovSpace T)} (hs : MeasurableSet s) :
    ∫ x in s, branchCondProb T μ a x ∂μ =
      μ.real (oneSidedAtomSet T a ∩ oneSidedMarkovShift T ⁻¹' s) := by
  have hle := map_restrict_oneSidedAtomSet_le hμ a; have _ := isFiniteMeasure_of_le μ hle
  rw [show ∫ x in s, branchCondProb T μ a x ∂μ = ∫ x in s, (((μ.restrict (oneSidedAtomSet T a)).map
        (oneSidedMarkovShift T)).rnDeriv μ x).toReal * (1 : ℝ) ∂μ by simp [branchCondProb_def],
    setIntegral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hle) hs, setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, Measure.map_apply (measurable_oneSidedMarkovShift T) hs,
    Measure.restrict_apply ((measurable_oneSidedMarkovShift T) hs), Set.inter_comm]; rfl

/-- Change-of-variables `∫ x, branchCondProb T μ a x * f x ∂μ = ∫ y in C_a, f (σ_T^+ y) ∂μ`. -/
theorem integral_branchCondProb_mul (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (a : ι)
    {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) :
    ∫ x, branchCondProb T μ a x * f x ∂μ =
      ∫ y in oneSidedAtomSet T a, f (oneSidedMarkovShift T y) ∂μ := by
  have hle := map_restrict_oneSidedAtomSet_le hμ a; have _ := isFiniteMeasure_of_le μ hle
  exact (integral_toReal_rnDeriv_mul (Measure.absolutelyContinuous_of_le hle)).trans
    (integral_map (measurable_oneSidedMarkovShift T).aemeasurable hf.aestronglyMeasurable)

private lemma integrable_branchCondProb_mul_iff (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (a : ι) {f : OneSidedMarkovSpace T → ℝ} (hf : Measurable f) :
    Integrable (fun x ↦ branchCondProb T μ a x * f x) μ ↔
      Integrable (fun y ↦ f (oneSidedMarkovShift T y)) (μ.restrict (oneSidedAtomSet T a)) := by
  have hle := map_restrict_oneSidedAtomSet_le hμ a; have _ := isFiniteMeasure_of_le μ hle
  exact (integrable_toReal_rnDeriv_mul_iff (Measure.absolutelyContinuous_of_le hle)).trans
    (integrable_map_measure hf.aestronglyMeasurable (measurable_oneSidedMarkovShift T).aemeasurable)

/-- Almost-everywhere upper bound `branchCondProb T μ a x ≤ 1`. -/
theorem branchCondProb_ae_le_one (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (a : ι) :
    ∀ᵐ x ∂μ, branchCondProb T μ a x ≤ 1 := by
  have hle := map_restrict_oneSidedAtomSet_le hμ a; have _ := isFiniteMeasure_of_le μ hle
  exact (ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun s hs _ ↦ by
      rw [← withDensity_apply _ hs,
        Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le hle)]
      simpa using hle s).mono fun _ hx ↦
    (ENNReal.toReal_mono ENNReal.one_ne_top hx).trans_eq ENNReal.toReal_one

/-- Every branch conditional probability `Dynamics.branchCondProb T μ a` is `μ`-integrable. -/
theorem integrable_branchCondProb (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (a : ι) :
    Integrable (branchCondProb T μ a) μ :=
  Integrable.of_bound (measurable_branchCondProb T μ a).aestronglyMeasurable 1 <|
    (branchCondProb_ae_le_one hμ a).mono fun x hx ↦ by
      rwa [Real.norm_eq_abs, abs_of_nonneg (branchCondProb_nonneg T μ a x)]

/-- `Dynamics.branchCondProb T μ a` vanishes `μ`-a.e. outside `oneSidedBranchDomain T a`. -/
theorem branchCondProb_ae_eq_zero_of_notMem_domain [Finite ι] [MeasurableSingletonClass ι]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (a : ι) :
    ∀ᵐ x ∂μ, x ∉ oneSidedBranchDomain T a → branchCondProb T μ a x = 0 := by
  have hs := (measurableSet_oneSidedBranchDomain T a).compl
  exact (ae_restrict_iff' hs).mp <| (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ branchCondProb_nonneg T μ a x)
    (integrable_branchCondProb hμ a).integrableOn).mp <| by
      rw [setIntegral_branchCondProb hμ a hs,
        show oneSidedAtomSet T a ∩ oneSidedMarkovShift T ⁻¹' (oneSidedBranchDomain T a)ᶜ = ∅ by
          ext y; simp only [Set.mem_inter_iff, mem_oneSidedAtomSet_iff, Set.mem_preimage,
            Set.mem_compl_iff, mem_oneSidedBranchDomain_iff, oneSidedMarkovShift_val_apply,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]; exact fun hy ↦ hy ▸ y.property 0,
        measureReal_empty]

/-- The branch conditional probabilities sum to `1` almost everywhere. -/
theorem sum_branchCondProb_ae_eq_one [Fintype ι] [MeasurableSingletonClass ι]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    ∀ᵐ x ∂μ, ∑ a : ι, branchCondProb T μ a x = 1 := by
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := μ)
    (fun _ _ _ ↦ (integrable_finsetSum Finset.univ fun a _ ↦
      integrable_branchCondProb hμ a).integrableOn)
    (fun _ _ _ ↦ (integrable_const 1).integrableOn) fun s hs _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun a _ ↦ (integrable_branchCondProb hμ a).integrableOn]
  simp_rw [setIntegral_branchCondProb hμ _ hs]
  rw [sum_measureReal_atom_inter (measurable_oneSidedMarkovShift T hs), setIntegral_const,
    smul_eq_mul, mul_one, Measure.real, Measure.real, hμ.measure_preimage hs.nullMeasurableSet]
end BranchCondProbAPI

/-! ### Rokhlin's Formula, KL Free-Energy Identity, Variational Nonpositivity, and Pinsker -/

section RokhlinHelpers
variable {X : Type*}
private lemma abs_negMulLog_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |Real.negMulLog t| ≤ 1 := by
  rw [abs_of_nonneg (Real.negMulLog_nonneg ht0 ht1)]; linarith [Real.negMulLog_le_one_sub_self ht0]

private noncomputable def avgPartition [MeasurableSpace X] (μ : Measure X)
    (Q : Finpartition (Set.univ : Set X)) (f : X → ℝ) (x : X) : ℝ :=
  ∑ B ∈ Q.parts, B.indicator (fun _ ↦ (∫ z in B, f z ∂μ) / μ.real B) x

private lemma avgPartition_eq_on [MeasurableSpace X] (μ : Measure X)
    (Q : Finpartition (Set.univ : Set X)) (f : X → ℝ) {B : Set X} (hB : B ∈ Q.parts) {x : X}
    (hx : x ∈ B) : avgPartition μ Q f x = (∫ z in B, f z ∂μ) / μ.real B := by
  rw [avgPartition]
  exact (Finset.sum_eq_single B (fun C hC hCB ↦ Set.indicator_of_notMem
    (Set.disjoint_right.mp (Q.disjoint hC hB hCB) hx) _) (fun h ↦ absurd hB h)).trans
    (Set.indicator_of_mem hx _)

private lemma eq_biUnion_filter_subset {Q : Finpartition (Set.univ : Set X)} {s : Set X}
    [DecidablePred (· ⊆ s)] (hs : ∀ B ∈ Q.parts, B ⊆ s ∨ Disjoint B s) :
    s = ⋃ B ∈ Q.parts.filter (· ⊆ s), B := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_filter, exists_prop]
  refine ⟨fun hxs ↦ ?_, fun ⟨_, ⟨_, hBs⟩, hxB⟩ ↦ hBs hxB⟩
  obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp
    ((by simpa [Finset.sup_id_set_eq_sUnion] using Q.sup_parts : (⋃ B ∈ Q.parts, B) = Set.univ) ▸
      Set.mem_univ x)
  exact ⟨B, ⟨hB, (hs B hB).resolve_right fun h ↦ Set.disjoint_left.mp h hxB hxs⟩, hxB⟩

private lemma subset_or_disjoint_of_measurableSet_generateFrom {P : Finpartition (Set.univ : Set X)}
    {A : Set X} (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    ∀ C ∈ P.parts, C ⊆ A ∨ Disjoint C A := by
  induction hA with
  | basic D hD =>
    exact fun C hC ↦ if h : C = D then Or.inl (h ▸ subset_rfl) else Or.inr (P.disjoint hC hD h)
  | empty => exact fun C _ ↦ Or.inr (Set.disjoint_empty C)
  | compl _ _ ih =>
    exact fun C hC ↦ (ih C hC).elim (fun h ↦ Or.inr (Set.disjoint_compl_right_iff_subset.mpr h))
      (fun h ↦ Or.inl (Set.disjoint_left.mp h))
  | iUnion f _ ih =>
    intro C hC; by_cases hex : ∃ i, C ⊆ f i
    · obtain ⟨i, hi⟩ := hex; exact Or.inl (hi.trans (Set.subset_iUnion f i))
    · push Not at hex
      exact Or.inr (Set.disjoint_iUnion_right.mpr fun i ↦ (ih i C hC).resolve_left (hex i))

private lemma generateFrom_parts_mono_of_le {P Q : Finpartition (Set.univ : Set X)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) := by
  classical
  refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
  rw [eq_biUnion_filter_subset (Q := Q) (s := A) fun B hB ↦ by
    obtain ⟨C, hCP, hBC⟩ := hQP hB
    exact if h : C = A then Or.inl (h ▸ hBC) else Or.inr ((P.disjoint hCP hA h).mono_left hBC)]
  exact @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom (Q.parts : Set (Set X))) _ _
    (Q.parts.filter (· ⊆ A)).countable_toSet fun B hB ↦
      MeasurableSpace.measurableSet_generateFrom (Finset.mem_filter.mp hB).1

private lemma stronglyMeasurable_sum_indicator_generateFrom (S : Finset (Set X)) (c : Set X → ℝ) :
    StronglyMeasurable[MeasurableSpace.generateFrom (S : Set (Set X))]
      fun x ↦ ∑ B ∈ S, B.indicator (fun _ ↦ c B) x := by
  let _ : MeasurableSpace X := MeasurableSpace.generateFrom (S : Set (Set X))
  exact (Finset.measurable_sum S fun B hB ↦
    measurable_const.indicator (MeasurableSpace.measurableSet_generateFrom hB)).stronglyMeasurable

private lemma avgPartition_ae_eq_condExp [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {Q : Finpartition (Set.univ : Set X)}
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) {f : X → ℝ} (hf : Integrable f μ) :
    avgPartition μ Q f =ᵐ[μ] μ[f | MeasurableSpace.generateFrom (Q.parts : Set (Set X))] := by
  classical
  have havg_int : Integrable (avgPartition μ Q f) μ :=
    integrable_finsetSum Q.parts fun B hB ↦ (integrable_const _).indicator (hQ B hB)
  refine ae_eq_condExp_of_forall_setIntegral_eq (MeasurableSpace.generateFrom_le hQ) hf
    (fun _ _ _ ↦ havg_int.integrableOn) (fun s hs _ ↦ ?_)
    (stronglyMeasurable_sum_indicator_generateFrom Q.parts _).aestronglyMeasurable
  have hdisj : (↑(Q.parts.filter (· ⊆ s)) : Set (Set X)).PairwiseDisjoint id :=
    fun _ h₁ _ h₂ hne ↦ Q.disjoint (Finset.mem_filter.mp h₁).1 (Finset.mem_filter.mp h₂).1 hne
  rw [eq_biUnion_filter_subset (subset_or_disjoint_of_measurableSet_generateFrom hs),
    MeasureTheory.integral_biUnion_finset _ (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1) hdisj
      (fun _ _ ↦ havg_int.integrableOn),
    MeasureTheory.integral_biUnion_finset _ (fun B hB ↦ hQ B (Finset.mem_filter.mp hB).1) hdisj
      (fun _ _ ↦ hf.integrableOn)]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  have hBp := (Finset.mem_filter.mp hB).1
  rw [setIntegral_congr_fun (hQ B hBp) fun x hx ↦ avgPartition_eq_on μ Q f hBp hx,
    setIntegral_const, smul_eq_mul]
  by_cases hB0 : μ.real B = 0
  · rw [hB0, zero_mul, setIntegral_measure_zero _
      (((ENNReal.toReal_eq_zero_iff _).mp hB0).resolve_right (measure_ne_top μ B))]
  · exact mul_div_cancel₀ _ hB0

private lemma dynamicalRefinement_le_preimage_iterate_local (P : Finpartition (Set.univ : Set X))
    (f : X → X) (j : ℕ) : P.dynamicalRefinement f (j + 1) ≤ P.preimage (f^[j]) := by
  induction j with
  | zero => simp
  | succ k ih =>
    rw [Finpartition.dynamicalRefinement_succ, Function.iterate_succ, Finpartition.preimage_comp]
    exact inf_le_right.trans (Finpartition.preimage_mono ih f)
end RokhlinHelpers

section RokhlinFormula
section RokhlinAtomHelpers
variable {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
private lemma measurableSet_of_mem_atomRefinement (T : ι → ι → Prop) (n : ℕ)
    {B : Set (OneSidedMarkovSpace T)}
    (hB : B ∈ ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n).parts) :
    MeasurableSet B :=
  (oneSidedAtomPartition T).measurableSet_of_mem_dynamicalRefinement
    (fun _ ↦ measurableSet_of_mem_oneSidedAtomPartition T) (measurable_oneSidedMarkovShift T) n hB

private lemma avgPartition_branchCondProb_mem_Icc {T : ι → ι → Prop}
    {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (n : ℕ) (a : ι)
    (x : OneSidedMarkovSpace T) :
    avgPartition μ ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n)
      (branchCondProb T μ a) x ∈ Set.Icc (0 : ℝ) 1 := by
  set Qn := (oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n
  obtain ⟨B, hB, hxB⟩ := Set.mem_iUnion₂.mp
    ((by simpa [Finset.sup_id_set_eq_sUnion] using Qn.sup_parts : (⋃ B ∈ Qn.parts, B) = Set.univ) ▸
      Set.mem_univ x)
  have hBm := measurableSet_of_mem_atomRefinement T n hB
  rw [avgPartition_eq_on μ Qn _ hB hxB, setIntegral_branchCondProb hμ a hBm]
  exact ⟨div_nonneg measureReal_nonneg measureReal_nonneg, div_le_one_of_le₀
    ((measureReal_mono Set.inter_subset_right).trans_eq
      (by rw [Measure.real, Measure.real, hμ.measure_preimage hBm.nullMeasurableSet]))
    measureReal_nonneg⟩
end RokhlinAtomHelpers

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)} [IsProbabilityMeasure μ]
private lemma partitionEntropy_dynamicalRefinement_succ_sub
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (n : ℕ) :
    partitionEntropy μ ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T)
        (n + 1)) -
      partitionEntropy μ ((oneSidedAtomPartition T).dynamicalRefinement (oneSidedMarkovShift T) n) =
      ∑ a : ι, ∫ x, Real.negMulLog (avgPartition μ ((oneSidedAtomPartition T).dynamicalRefinement
        (oneSidedMarkovShift T) n) (branchCondProb T μ a) x) ∂μ := by
  classical
  set σ := oneSidedMarkovShift T; set Qn := (oneSidedAtomPartition T).dynamicalRefinement σ n
  set C := oneSidedAtomSet T
  have hQn_m : ∀ B ∈ Qn.parts, MeasurableSet B := fun _ ↦ measurableSet_of_mem_atomRefinement T n
  have hsum_Qn1 : partitionEntropy μ ((oneSidedAtomPartition T).dynamicalRefinement σ (n + 1)) =
      ∑ B ∈ Qn.parts, ∑ a : ι, Real.negMulLog (μ.real (C a ∩ σ ⁻¹' B)) := by
    rw [Finpartition.dynamicalRefinement_succ, partitionEntropy_def, Finpartition.parts_inf,
      Set.bot_eq_empty]
    let φ : ι × Set (OneSidedMarkovSpace T) → Set (OneSidedMarkovSpace T) :=
      fun p ↦ C p.1 ∩ σ ⁻¹' p.2
    have hparts_eq : (((oneSidedAtomPartition T).parts ×ˢ (Qn.preimage σ).parts).image
        (fun p ↦ p.1 ∩ p.2)).erase ∅ =
        ((Finset.univ ×ˢ Qn.parts).filter (fun p ↦ φ p ≠ ∅)).image φ := by
      ext A; simp only [mem_erase, Finset.mem_image, mem_product, mem_filter, Finset.mem_univ,
        true_and, Prod.exists, oneSidedAtomPartition_def, Finpartition.mem_ofFibers_parts,
        Finpartition.mem_parts_preimage_iff, φ, C]
      refine ⟨fun ⟨hA, _, _, ⟨⟨x, rfl⟩, ⟨_, B, hB, rfl⟩⟩, h⟩ ↦ ⟨x.val 0, B, ⟨hB, h ▸ hA⟩, h⟩, ?_⟩
      rintro ⟨a, B, ⟨hB, hne⟩, rfl⟩; obtain ⟨x, hxA, hxB⟩ := Set.ne_empty_iff_nonempty.mp hne
      exact ⟨hne, oneSidedAtomSet T a, σ ⁻¹' B,
        ⟨⟨x, by ext z; simp [oneSidedAtomSet_def, mem_oneSidedAtomSet_iff.mp hxA]⟩,
          ⟨Set.ne_empty_iff_nonempty.mpr ⟨x, hxB⟩, B, hB, rfl⟩⟩, rfl⟩
    have hinj : Set.InjOn φ ↑((Finset.univ ×ˢ Qn.parts).filter fun p ↦ φ p ≠ ∅) := by
      rintro ⟨a₁, B₁⟩ h₁ ⟨a₂, B₂⟩ h₂ h12
      simp only [mem_coe, mem_filter, mem_product, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨x, hx₁⟩ := Set.ne_empty_iff_nonempty.mp h₁.2; have hx₂ : x ∈ φ (a₂, B₂) := h12 ▸ hx₁
      exact Prod.ext (hx₁.1.symm.trans hx₂.1) (by_contra fun hne ↦
        Set.disjoint_left.mp (Qn.disjoint h₁.1 h₂.1 hne) hx₁.2 hx₂.2)
    have htot : ∑ p ∈ Finset.univ ×ˢ Qn.parts, Real.negMulLog (μ.real (φ p)) =
        ∑ p ∈ (Finset.univ ×ˢ Qn.parts).filter fun p ↦ φ p ≠ ∅, Real.negMulLog (μ.real (φ p)) := by
      rw [← sum_filter_add_sum_filter_not (Finset.univ ×ˢ Qn.parts) (fun p ↦ φ p ≠ ∅),
        sum_eq_zero (s := (Finset.univ ×ˢ Qn.parts).filter fun p ↦ ¬φ p ≠ ∅) fun p hp ↦ by
          rw [Classical.not_not.mp (mem_filter.mp hp).2, measureReal_empty, Real.negMulLog_zero],
        add_zero]
    rw [hparts_eq, sum_image hinj, ← htot, sum_product_right]
  have hterm (B : Set (OneSidedMarkovSpace T)) (hB : B ∈ Qn.parts) :
      ∑ a : ι, Real.negMulLog (μ.real (C a ∩ σ ⁻¹' B)) = Real.negMulLog (μ.real B) +
        ∑ a : ι, μ.real B * Real.negMulLog (μ.real (C a ∩ σ ⁻¹' B) / μ.real B) := by
    have hpre : μ.real (σ ⁻¹' B) = μ.real B := by
      rw [Measure.real, Measure.real, hμ.measure_preimage (hQn_m B hB).nullMeasurableSet]
    by_cases hB0 : μ.real B = 0
    · have h0 (a : ι) : μ.real (C a ∩ σ ⁻¹' B) = 0 := le_antisymm
        ((measureReal_mono Set.inter_subset_right).trans_eq (hpre.trans hB0)) measureReal_nonneg
      simp [hB0, h0]
    · have hsum_a := (sum_measureReal_atom_inter (μ := μ)
        (measurable_oneSidedMarkovShift T (hQn_m B hB))).trans hpre
      have hexp (a : ι) : Real.negMulLog (μ.real (C a ∩ σ ⁻¹' B)) =
          (μ.real (C a ∩ σ ⁻¹' B) / μ.real B) * Real.negMulLog (μ.real B) +
          μ.real B * Real.negMulLog (μ.real (C a ∩ σ ⁻¹' B) / μ.real B) := by
        conv_lhs => rw [← mul_div_cancel₀ (μ.real (C a ∩ σ ⁻¹' B)) hB0]
        exact Real.negMulLog_mul _ _
      rw [sum_congr rfl fun a _ ↦ hexp a, sum_add_distrib, ← sum_mul, ← sum_div, hsum_a,
        div_self hB0, one_mul]
  rw [hsum_Qn1, sum_congr rfl hterm, sum_add_distrib, ← partitionEntropy_def, add_sub_cancel_left,
    sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  have hint : Integrable (fun x ↦ Real.negMulLog (avgPartition μ Qn (branchCondProb T μ a) x)) μ :=
    Integrable.of_bound (Real.continuous_negMulLog.measurable.comp (measurable_sum Qn.parts
      fun B hB ↦ measurable_const.indicator (hQn_m B hB))).aestronglyMeasurable 1 <|
      Eventually.of_forall fun x ↦ by
        have hx := avgPartition_branchCondProb_mem_Icc hμ n a x
        exact Real.norm_eq_abs _ ▸ abs_negMulLog_le_one hx.1 hx.2
  conv_rhs => rw [← setIntegral_univ, ← (by simpa [sup_id_set_eq_sUnion] using Qn.sup_parts :
      (⋃ B ∈ Qn.parts, B) = Set.univ)]
  rw [integral_biUnion_finset Qn.parts hQn_m (fun _ h₁ _ h₂ hne ↦ Qn.disjoint h₁ h₂ hne)
      (fun _ _ ↦ hint.integrableOn)]
  exact sum_congr rfl fun B hB ↦ by
    rw [setIntegral_congr_fun (hQn_m B hB) fun x hx ↦ by
        rw [avgPartition_eq_on μ Qn _ hB hx, setIntegral_branchCondProb hμ a (hQn_m B hB)],
      setIntegral_const, smul_eq_mul]

/-- **Rokhlin's entropy formula**:
`h_μ(σ_T^+).toReal = ∑ a : ι, ∫ x, Real.negMulLog (branchCondProb T μ a x) ∂μ`. -/
theorem kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) :
    (MeasureTheory.kolmogorovSinaiEntropy (oneSidedMarkovShift T) μ).toReal =
      ∑ a : ι, ∫ x, Real.negMulLog (branchCondProb T μ a x) ∂μ := by
  set P := oneSidedAtomPartition T; set σ := oneSidedMarkovShift T
  set Q := fun n ↦ P.dynamicalRefinement σ n
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) :=
    { seq := fun n ↦ MeasurableSpace.generateFrom ((Q n).parts : Set (Set (OneSidedMarkovSpace T)))
      mono' := fun _ _ hnm ↦ generateFrom_parts_mono_of_le (antitone_nat_of_succ_le (fun k ↦ by
        dsimp only [Q]; rw [P.dynamicalRefinement_add σ k 1, P.dynamicalRefinement_one]
        exact inf_le_left) hnm)
      le' := fun n ↦
        MeasurableSpace.generateFrom_le (fun _ ↦ measurableSet_of_mem_atomRefinement T n) }
  have hsup : ⨆ n, ℱ n = (inferInstance : MeasurableSpace (OneSidedMarkovSpace T)) :=
    le_antisymm (iSup_le ℱ.le) <| by
      conv_lhs => rw [generateFrom_oneSidedAtomPartition]
      refine MeasurableSpace.generateFrom_le fun B hB ↦ ?_
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hB
      exact le_iSup ℱ (j + 1) B <| generateFrom_parts_mono_of_le
        (dynamicalRefinement_le_preimage_iterate_local P σ j) B
        (MeasurableSpace.measurableSet_generateFrom hj)
  let d (n : ℕ) : ℝ := partitionEntropy μ (Q (n + 1)) - partitionEntropy μ (Q n)
  have hd_tend :
      Tendsto d atTop (𝓝 (∑ a : ι, ∫ x, Real.negMulLog (branchCondProb T μ a x) ∂μ)) := by
    rw [show d = fun n ↦ ∑ a : ι, ∫ x, Real.negMulLog
      (avgPartition μ (Q n) (branchCondProb T μ a) x) ∂μ from
      funext fun n ↦ partitionEntropy_dynamicalRefinement_succ_sub hμ n]
    refine tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Real.continuous_negMulLog.measurable.comp (measurable_sum (Q n).parts
          fun B hB ↦ measurable_const.indicator
            (measurableSet_of_mem_atomRefinement T n hB))).aestronglyMeasurable)
        (integrable_const 1) (fun n ↦ Eventually.of_forall fun x ↦ by
          have hx := avgPartition_branchCondProb_mem_Icc hμ n a x
          exact Real.norm_eq_abs _ ▸ abs_negMulLog_le_one hx.1 hx.2) ?_
    filter_upwards [ae_all_iff.mpr fun n ↦ avgPartition_ae_eq_condExp
        (fun _ ↦ measurableSet_of_mem_atomRefinement T n) (integrable_branchCondProb hμ a),
      (integrable_branchCondProb hμ a).tendsto_ae_condExp (ℱ := ℱ)
        (hsup.symm ▸ (measurable_branchCondProb T μ a).stronglyMeasurable)] with x hxeq hxt
    exact (Real.continuous_negMulLog.continuousAt.tendsto.comp hxt).congr fun n ↦
      congrArg Real.negMulLog (hxeq n).symm
  have htel (n : ℕ) : (∑ k ∈ range n, d k) = partitionEntropy μ (Q n) := by
    induction n with | zero => simp [Q] | succ n ih => rw [sum_range_succ, ih]; simp [d]
  rw [kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_dynamical hμ,
    ENNReal.toReal_ofReal (dynamicalPartitionEntropy_nonneg _ _)]
  exact tendsto_nhds_unique (hμ.tendsto_partitionEntropy_div
      fun _ ↦ measurableSet_of_mem_oneSidedAtomPartition T)
    (by simpa only [div_eq_inv_mul, htel] using hd_tend.cesaro)
end RokhlinFormula

section BranchKLDefinitions
/-- Single-branch Kullback–Leibler term `q * log (q / p)` with convention `0 * log(0 / p) = 0`. -/
noncomputable def branchKLTerm (q p : ℝ) : ℝ := if q = 0 then 0 else q * Real.log (q / p)

lemma branchKLTerm_def (q p : ℝ) :
    branchKLTerm q p = if q = 0 then 0 else q * Real.log (q / p) := rfl

@[simp, grind =] lemma branchKLTerm_zero_left (p : ℝ) : branchKLTerm 0 p = 0 := ite_eq_left rfl

lemma branchKLTerm_of_ne_zero {q p : ℝ} (hq : q ≠ 0) :
    branchKLTerm q p = q * Real.log (q / p) := ite_eq_right hq

/-- Pointwise branch KL divergence `∑ a, branchKLTerm (q_a x) (p_a x)`. -/
noncomputable def branchKLDiv {ι : Type*} [Fintype ι] [MeasurableSpace ι] (T : ι → ι → Prop)
    (μ : Measure (OneSidedMarkovSpace T)) (g : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) : ℝ :=
  ∑ a : ι, branchKLTerm (branchCondProb T μ a x) (branchWeight T g a x)

lemma branchKLDiv_def {ι : Type*} [Fintype ι] [MeasurableSpace ι] (T : ι → ι → Prop)
    (μ : Measure (OneSidedMarkovSpace T)) (g : OneSidedMarkovSpace T → ℝ)
    (x : OneSidedMarkovSpace T) :
    branchKLDiv T μ g x =
      ∑ a : ι, branchKLTerm (branchCondProb T μ a x) (branchWeight T g a x) := rfl

private lemma branchKLTerm_ge_and_eq_iff {q p : ℝ} (hq : 0 ≤ q) (hp : 0 ≤ p) (hac : p = 0 → q = 0) :
    q - p ≤ branchKLTerm q p ∧ (branchKLTerm q p = q - p ↔ q = p) := by
  by_cases hq0 : q = 0
  · subst hq0; rw [branchKLTerm_zero_left]
    exact ⟨by linarith, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
  · have hqp : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    have hpp : 0 < p := lt_of_le_of_ne hp fun h ↦ hq0 (hac h.symm)
    rw [branchKLTerm_of_ne_zero hq0, Real.log_div hqp.ne' hpp.ne']
    have hlog := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hpp hqp)) hqp.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0, Real.log_div hpp.ne' hqp.ne'] at hlog
    refine ⟨by linarith, ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ by subst h; simp⟩⟩
    have hlt := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos hpp hqp)
      fun h ↦ hne ((div_eq_one_iff_eq hq0).mp h).symm) hqp
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hq0, Real.log_div hpp.ne' hqp.ne'] at hlt; linarith

private lemma sum_branchKLTerm_nonneg_and_eq_zero_iff {ι : Type*} [Fintype ι] {q p : ι → ℝ}
    (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a) (hq1 : ∑ a, q a = 1) (hp1 : ∑ a, p a = 1)
    (hac : ∀ a, p a = 0 → q a = 0) :
    0 ≤ ∑ a, branchKLTerm (q a) (p a) ∧ (∑ a, branchKLTerm (q a) (p a) = 0 ↔ ∀ a, q a = p a) := by
  have hge (a : ι) : 0 ≤ branchKLTerm (q a) (p a) - (q a - p a) :=
    sub_nonneg.mpr (branchKLTerm_ge_and_eq_iff (hq a) (hp a) (hac a)).1
  have hsum : ∑ a, branchKLTerm (q a) (p a) = ∑ a, (branchKLTerm (q a) (p a) - (q a - p a)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hq1, hp1, sub_self, sub_zero]
  refine ⟨hsum ▸ Finset.sum_nonneg fun a _ ↦ hge a, ?_⟩
  rw [hsum, Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hge a]
  simpa [sub_eq_zero] using
    forall_congr' fun a ↦ (branchKLTerm_ge_and_eq_iff (hq a) (hp a) (hac a)).2
end BranchKLDefinitions

section VariationalFiniteHelpers
variable {ι : Type*} [Finite ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)} {g : OneSidedMarkovSpace T → ℝ}
  [IsProbabilityMeasure μ]
private lemma branchCondProb_ae_ac_branchWeight
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (hg_pos : ∀ y, 0 < g y) :
    ∀ᵐ x ∂μ, ∀ a : ι, branchWeight T g a x = 0 → branchCondProb T μ a x = 0 := by
  filter_upwards [ae_all_iff.mpr fun a ↦ branchCondProb_ae_eq_zero_of_notMem_domain hμ a]
    with x hdom a hp0
  exact hdom a fun hx ↦ (hg_pos _).ne' (by rwa [branchWeight_of_mem hx] at hp0)

private lemma integrable_branchKLTerm (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ) (a : ι) :
    Integrable (fun x ↦ branchKLTerm (branchCondProb T μ a x) (branchWeight T g a x)) μ ∧
      ∫ x, branchKLTerm (branchCondProb T μ a x) (branchWeight T g a x) ∂μ =
        -(∫ x, Real.negMulLog (branchCondProb T μ a x) ∂μ) -
        ∫ y in oneSidedAtomSet T a, Real.log (g y) ∂μ := by
  have hlog_inv : Measurable (fun x ↦ Real.log (g (oneSidedInverseBranch T a x))) :=
    Real.measurable_log.comp (hg_meas.comp (measurable_oneSidedInverseBranch T a))
  have hqlog := (integrable_branchCondProb_mul_iff hμ a hlog_inv).mpr <|
    hlog_int.integrableOn.congr <| (ae_restrict_mem (measurableSet_oneSidedAtomSet T a)).mono
      fun y hy ↦ by dsimp only; rw [oneSidedInverseBranch_oneSidedMarkovShift_of_mem hy]
  have hneg : Integrable (fun x ↦ -Real.negMulLog (branchCondProb T μ a x)) μ :=
    (Integrable.of_bound (Real.continuous_negMulLog.measurable.comp
      (measurable_branchCondProb T μ a)).aestronglyMeasurable 1 <|
      (branchCondProb_ae_le_one hμ a).mono fun x hx ↦
        Real.norm_eq_abs _ ▸ abs_negMulLog_le_one (branchCondProb_nonneg T μ a x) hx).neg
  have hae : (fun x ↦ branchKLTerm (branchCondProb T μ a x) (branchWeight T g a x)) =ᵐ[μ]
      fun x ↦ -Real.negMulLog (branchCondProb T μ a x) -
        branchCondProb T μ a x * Real.log (g (oneSidedInverseBranch T a x)) := by
    filter_upwards [branchCondProb_ae_eq_zero_of_notMem_domain hμ a] with x hdom
    by_cases hq0 : branchCondProb T μ a x = 0
    · simp [hq0]
    · rw [branchKLTerm_of_ne_zero hq0, branchWeight_of_mem (by_contra fun h ↦ hq0 (hdom h)),
        Real.log_div hq0 (hg_pos _).ne', Real.negMulLog]; ring
  refine ⟨(hneg.sub hqlog).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_sub hneg hqlog, integral_neg,
    integral_branchCondProb_mul hμ a hlog_inv]
  congr 1; exact setIntegral_congr_fun (measurableSet_oneSidedAtomSet T a) fun y hy ↦ by
    rw [oneSidedInverseBranch_oneSidedMarkovShift_of_mem hy]
end VariationalFiniteHelpers

section VariationalAndPinsker
variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
/-- Measurability of `Dynamics.branchKLDiv T μ g` for measurable `g`. -/
theorem measurable_branchKLDiv (T : ι → ι → Prop) (μ : Measure (OneSidedMarkovSpace T))
    {g : OneSidedMarkovSpace T → ℝ} (hg : Measurable g) : Measurable (branchKLDiv T μ g) :=
  Finset.measurable_sum Finset.univ fun a _ ↦
    Measurable.ite (measurableSet_eq_fun (measurable_branchCondProb T μ a) measurable_const)
      measurable_const ((measurable_branchCondProb T μ a).mul
        (Real.measurable_log.comp ((measurable_branchCondProb T μ a).div
          (measurable_branchWeight hg a))))

private lemma discrete_pinsker {q p : ι → ℝ} (hq : ∀ a, 0 ≤ q a) (hp : ∀ a, 0 ≤ p a)
    (hq1 : ∑ a, q a = 1) (hp1 : ∑ a, p a = 1) (hac : ∀ a, p a = 0 → q a = 0) :
    (∑ a : ι, |q a - p a|) ^ 2 ≤ 2 * ∑ a : ι, branchKLTerm (q a) (p a) := by
  classical
  let mkM (f : ι → ℝ) : Measure ι := Measure.sum fun a : ι ↦ ENNReal.ofReal (f a) • Measure.dirac a
  have hsing (f : ι → ℝ) (a : ι) : mkM f {a} = ENNReal.ofReal (f a) := by
    rw [Measure.sum_apply _ (measurableSet_singleton a), tsum_fintype,
      Finset.sum_eq_single a (fun _ _ h ↦ by simp [Measure.dirac_apply', h.symm])
        (fun h ↦ absurd (Finset.mem_univ a) h)]; simp
  have hreal (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) (a : ι) : (mkM f).real {a} = f a := by
    rw [Measure.real, hsing, ENNReal.toReal_ofReal (hf a)]
  have hprob (f : ι → ℝ) (hf : ∀ a, 0 ≤ f a) (hf1 : ∑ a, f a = 1) : IsProbabilityMeasure (mkM f) :=
    ⟨by rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
        simp [← ENNReal.ofReal_sum_of_nonneg fun a _ ↦ hf a, hf1]⟩
  have _ := hprob q hq hq1; have _ := hprob p hp hp1
  have hμ_ac : mkM q ≪ mkM p := Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
    rw [← Set.Finite.coe_toFinset (Set.toFinite s), ← sum_measure_singleton]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [hsing, hac a (by rw [← hreal p hp a, Measure.real, measure_mono_null
      (Set.singleton_subset_iff.mpr ((Set.toFinite s).mem_toFinset.mp ha)) hs]; simp),
      ENNReal.ofReal_zero]
  have hkl : InformationTheory.klDiv (mkM q) (mkM p) =
      ENNReal.ofReal (∑ a : ι, branchKLTerm (q a) (p a)) := by
    rw [InformationTheory.klDiv_of_ac_of_integrable hμ_ac Integrable.of_finite,
      integral_fintype (f := MeasureTheory.llr (mkM q) (mkM p)) (μ := mkM q) Integrable.of_finite,
      probReal_univ, probReal_univ, add_sub_cancel_right]
    congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hreal q hq a, smul_eq_mul]
    by_cases hpa : p a = 0
    · simp [hac a hpa]
    · have hne : mkM p {a} ≠ 0 := fun h ↦ hpa (by rw [← hreal p hp a, Measure.real, h]; simp)
      rw [MeasureTheory.Measure.llr_eq_log_real_div_real_singleton (mkM q) (mkM p) a hne
        (measure_ne_top (mkM p) _), hreal q hq a, hreal p hp a]
      by_cases hqa : q a = 0 <;> simp [hqa, branchKLTerm_def]
  let S : Set ι := {a | p a ≤ q a}
  have hsub : (mkM q).real S - (mkM p).real S =
      ∑ a ∈ Finset.univ.filter (fun a ↦ p a ≤ q a), (q a - p a) := by
    rw [← show (Finset.univ.filter (fun a ↦ p a ≤ q a) : Set ι) = S by ext a; simp [S],
      ← sum_measureReal_singleton, ← sum_measureReal_singleton, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hreal q hq a, hreal p hp a]
  have htv : ∑ a : ι, |q a - p a| = 2 * ((mkM q).real S - (mkM p).real S) := by
    have h0 : ∑ a : ι, (q a - p a) = 0 := by rw [Finset.sum_sub_distrib, hq1, hp1, sub_self]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ p a ≤ q a)] at h0 ⊢
    rw [Finset.sum_congr rfl fun _ ha ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2),
      Finset.sum_congr rfl fun _ ha ↦
        abs_of_neg (sub_neg.mpr (not_le.mp (Finset.mem_filter.mp ha).2)),
      Finset.sum_neg_distrib, hsub]; linarith
  have hle := (ENNReal.ofReal_le_ofReal_iff
    (sum_branchKLTerm_nonneg_and_eq_zero_iff hq hp hq1 hp1 hac).1).mp <|
      hkl ▸ TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := mkM q) (ν := mkM p)
        (measurableSet_of_finite_singleton S)
  rw [htv]; linarith

variable {T : ι → ι → Prop} {μ : Measure (OneSidedMarkovSpace T)}
  {g φ : OneSidedMarkovSpace T → ℝ} [IsProbabilityMeasure μ]
/-- Under normalized positive branch weights, `Dynamics.branchKLDiv T μ g` is `μ`-a.e. nonneg. -/
theorem branchKLDiv_ae_nonneg (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hg_pos : ∀ y, 0 < g y) (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeight T g a x = 1) :
    ∀ᵐ x ∂μ, 0 ≤ branchKLDiv T μ g x := by
  filter_upwards [sum_branchCondProb_ae_eq_one hμ, hsum_w,
    branchCondProb_ae_ac_branchWeight hμ hg_pos] with x hq1 hp1 hac
  exact (sum_branchKLTerm_nonneg_and_eq_zero_iff (fun a ↦ branchCondProb_nonneg T μ a x)
    (fun a ↦ branchWeight_nonneg (fun y ↦ (hg_pos y).le) a x) hq1 hp1 hac).1

/-- Integrability of `Dynamics.branchKLDiv T μ g` when `log ∘ g` is `μ`-integrable. -/
theorem integrable_branchKLDiv (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ) : Integrable (branchKLDiv T μ g) μ :=
  integrable_finsetSum Finset.univ fun a _ ↦
    (integrable_branchKLTerm hμ hg_meas hg_pos hlog_int a).1

/-- **Rokhlin–Ruelle KL free-energy identity**:
`measureFreeEnergy σ_T^+ (log ∘ g) μ = -∫ x, branchKLDiv T μ g x ∂μ`. -/
theorem measureFreeEnergy_log_eq_neg_integral_branchKLDiv
    (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ) (hg_meas : Measurable g)
    (hg_pos : ∀ y, 0 < g y) (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ) :
    measureFreeEnergy (oneSidedMarkovShift T) (fun y ↦ Real.log (g y)) μ =
      -∫ x, branchKLDiv T μ g x ∂μ := by
  simp_rw [branchKLDiv_def]
  rw [measureFreeEnergy_def, kolmogorovSinaiEntropy_oneSidedMarkovShift_eq_integral_negMulLog hμ,
    integral_finsetSum Finset.univ fun a _ ↦
      (integrable_branchKLTerm hμ hg_meas hg_pos hlog_int a).1,
    Finset.sum_congr rfl fun a _ ↦ (integrable_branchKLTerm hμ hg_meas hg_pos hlog_int a).2,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← integral_eq_sum_oneSidedAtomSet hlog_int]
  ring

/-- **Variational nonpositivity**: `measureFreeEnergy σ_T^+ (log ∘ g) μ ≤ 0` for normalized `g`. -/
theorem measureFreeEnergy_log_nonpos (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeight T g a x = 1) :
    measureFreeEnergy (oneSidedMarkovShift T) (fun y ↦ Real.log (g y)) μ ≤ 0 := by
  rw [measureFreeEnergy_log_eq_neg_integral_branchKLDiv hμ hg_meas hg_pos hlog_int, neg_nonpos]
  exact integral_nonneg_of_ae (branchKLDiv_ae_nonneg hμ hg_pos hsum_w)

/-- **Variational equality characterization**: `measureFreeEnergy σ_T^+ (log ∘ g) μ = 0` iff
`branchCondProb T μ a =ᵐ[μ] branchWeight T g a` for every symbol `a`. -/
theorem measureFreeEnergy_log_eq_zero_iff (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeight T g a x = 1) :
    measureFreeEnergy (oneSidedMarkovShift T) (fun y ↦ Real.log (g y)) μ = 0 ↔
      ∀ a : ι, branchCondProb T μ a =ᵐ[μ] branchWeight T g a := by
  rw [measureFreeEnergy_log_eq_neg_integral_branchKLDiv hμ hg_meas hg_pos hlog_int, neg_eq_zero,
    integral_eq_zero_iff_of_nonneg_ae (branchKLDiv_ae_nonneg hμ hg_pos hsum_w)
      (integrable_branchKLDiv hμ hg_meas hg_pos hlog_int)]
  simp only [Filter.EventuallyEq, Pi.zero_apply]; rw [← ae_all_iff]
  have hiff : ∀ᵐ x ∂μ, branchKLDiv T μ g x = 0 ↔
      ∀ a : ι, branchCondProb T μ a x = branchWeight T g a x := by
    filter_upwards [sum_branchCondProb_ae_eq_one hμ, hsum_w,
      branchCondProb_ae_ac_branchWeight hμ hg_pos] with x hq1 hp1 hac
    exact (sum_branchKLTerm_nonneg_and_eq_zero_iff (fun a ↦ branchCondProb_nonneg T μ a x)
      (fun a ↦ branchWeight_nonneg (fun y ↦ (hg_pos y).le) a x) hq1 hp1 hac).2
  exact ⟨fun h0 ↦ h0.and hiff |>.mono fun _ h ↦ h.2.mp h.1,
    fun heq ↦ heq.and hiff |>.mono fun _ h ↦ h.2.mpr h.1⟩

/-- **Single-step branch Pinsker inequality**: for normalized positive measurable weights `g` and
bounded measurable `φ` with `|φ| ≤ B`,
`|∫ φ dμ - ∫ L_g φ dμ| ≤ B · √(2 · (-measureFreeEnergy σ_T^+ (log ∘ g) μ))`. -/
theorem abs_integral_sub_sftBranchTransferOp_le (hμ : MeasurePreserving (oneSidedMarkovShift T) μ μ)
    (hg_meas : Measurable g) (hg_pos : ∀ y, 0 < g y)
    (hlog_int : Integrable (fun y ↦ Real.log (g y)) μ)
    (hsum_w : ∀ᵐ x ∂μ, ∑ a : ι, branchWeight T g a x = 1)
    (hφ_meas : Measurable φ) {B : ℝ} (hB : 0 ≤ B) (hφ_bdd : ∀ x, |φ x| ≤ B) :
    |∫ x, φ x ∂μ - ∫ x, sftBranchTransferOp T g φ x ∂μ| ≤
      B * Real.sqrt (2 * (-measureFreeEnergy (oneSidedMarkovShift T)
        (fun y ↦ Real.log (g y)) μ)) := by
  set q := branchCondProb T μ; set p := branchWeight T g; set b := oneSidedInverseBranch T
  have hqnn (a : ι) (x : OneSidedMarkovSpace T) : 0 ≤ q a x := branchCondProb_nonneg T μ a x
  have hpnn (a : ι) (x : OneSidedMarkovSpace T) : 0 ≤ p a x :=
    branchWeight_nonneg (fun y ↦ (hg_pos y).le) a x
  have hqφ_int (a : ι) : Integrable (fun x ↦ q a x * φ (b a x)) μ :=
    Integrable.of_bound ((measurable_branchCondProb T μ a).mul
      (hφ_meas.comp (measurable_oneSidedInverseBranch T a))).aestronglyMeasurable B <|
      (branchCondProb_ae_le_one hμ a).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hqnn a x)]
        exact (mul_le_mul hx (hφ_bdd _) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
  have hLφ_int : Integrable (sftBranchTransferOp T g φ) μ :=
    Integrable.of_bound (measurable_sftBranchTransferOp hg_meas hφ_meas).aestronglyMeasurable B <|
      hsum_w.mono fun x hx ↦ Real.norm_eq_abs _ ▸ (abs_sum_le_sum_abs _ _).trans <|
        (sum_le_sum (g := fun a ↦ p a x * B) fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg (hpnn a x)]
          exact mul_le_mul_of_nonneg_left (hφ_bdd _) (hpnn a x)).trans_eq
          (by rw [← sum_mul, hx, one_mul])
  have hφ_eq : ∫ x, φ x ∂μ = ∫ x, (∑ a : ι, q a x * φ (b a x)) ∂μ := by
    rw [integral_finsetSum Finset.univ fun a _ ↦ hqφ_int a, integral_eq_sum_oneSidedAtomSet <|
      Integrable.of_bound hφ_meas.aestronglyMeasurable B
        (Eventually.of_forall fun x ↦ Real.norm_eq_abs _ ▸ hφ_bdd x)]
    exact sum_congr rfl fun a _ ↦ by
      rw [integral_branchCondProb_mul hμ a (f := fun x ↦ φ (b a x))
        (hφ_meas.comp (measurable_oneSidedInverseBranch T a))]
      exact setIntegral_congr_fun (measurableSet_oneSidedAtomSet T a) fun y hy ↦
        congrArg φ (oneSidedInverseBranch_oneSidedMarkovShift_of_mem hy).symm
  let D (x : OneSidedMarkovSpace T) : ℝ := ∑ a : ι, |q a x - p a x|
  have hD_m : Measurable D := measurable_sum Finset.univ fun a _ ↦ continuous_abs.measurable.comp
    ((measurable_branchCondProb T μ a).sub (measurable_branchWeight hg_meas a))
  have hD_nn (x : OneSidedMarkovSpace T) : 0 ≤ D x := sum_nonneg fun _ _ ↦ abs_nonneg _
  have hD_le2 : ∀ᵐ x ∂μ, D x ≤ 2 := by
    filter_upwards [sum_branchCondProb_ae_eq_one hμ, hsum_w] with x hq1 hp1
    exact (sum_le_sum fun a _ ↦ (abs_sub _ _).trans_eq
      (by rw [abs_of_nonneg (hqnn a x), abs_of_nonneg (hpnn a x)])).trans_eq
      (by rw [sum_add_distrib, hq1, hp1]; norm_num)
  have hD_int : Integrable D μ := Integrable.of_bound hD_m.aestronglyMeasurable 2 <|
    hD_le2.mono fun x hx ↦ by rwa [Real.norm_eq_abs, abs_of_nonneg (hD_nn x)]
  have hD2_int : Integrable (fun x ↦ D x ^ 2) μ :=
    Integrable.of_bound (hD_m.pow_const 2).aestronglyMeasurable 4 <| hD_le2.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hD_nn x]
  have hstep1 : |∫ x, φ x ∂μ - ∫ x, sftBranchTransferOp T g φ x ∂μ| ≤ B * ∫ x, D x ∂μ := by
    rw [hφ_eq, ← integral_sub (integrable_finsetSum _ fun a _ ↦ hqφ_int a) hLφ_int]
    exact abs_integral_le_integral_abs.trans <|
      (integral_mono ((integrable_finsetSum _ fun a _ ↦ hqφ_int a).sub hLφ_int).abs
        (hD_int.const_mul B) fun x ↦ by
          dsimp only [Pi.sub_apply]; rw [sftBranchTransferOp_def, ← sum_sub_distrib, mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ ↦ by
            rw [← sub_mul, abs_mul, mul_comm B]
            exact mul_le_mul_of_nonneg_left (hφ_bdd _) (abs_nonneg _))).trans_eq
        (integral_const_mul B D)
  have hvar : (∫ x, D x ∂μ) ^ 2 ≤ ∫ x, D x ^ 2 ∂μ := by
    set m := ∫ x, D x ∂μ
    have hnn : 0 ≤ ∫ x, (D x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun x ↦ D x ^ 2 - 2 * m * D x) μ := hD2_int.sub (hD_int.const_mul _)
    rw [show (fun x ↦ (D x - m) ^ 2) = fun x ↦ (D x ^ 2 - 2 * m * D x) + m ^ 2 from
        funext fun _ ↦ by ring,
      integral_add h1 (integrable_const _), integral_sub hD2_int (hD_int.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul] at hnn
    dsimp only [m] at hnn ⊢; nlinarith
  have hsq_le : (∫ x, D x ∂μ) ^ 2 ≤
      2 * (-measureFreeEnergy (oneSidedMarkovShift T) (fun y ↦ Real.log (g y)) μ) := by
    rw [measureFreeEnergy_log_eq_neg_integral_branchKLDiv hμ hg_meas hg_pos hlog_int, neg_neg]
    exact hvar.trans ((integral_mono_ae hD2_int
      ((integrable_branchKLDiv hμ hg_meas hg_pos hlog_int).const_mul 2) <| by
        filter_upwards [sum_branchCondProb_ae_eq_one hμ, hsum_w,
          branchCondProb_ae_ac_branchWeight hμ hg_pos] with x hq1 hp1 hac
        exact discrete_pinsker (fun a ↦ hqnn a x) (fun a ↦ hpnn a x) hq1 hp1 hac).trans_eq
      (integral_const_mul 2 _))
  exact hstep1.trans (mul_le_mul_of_nonneg_left
    ((Real.sqrt_sq (integral_nonneg hD_nn)).symm ▸ Real.sqrt_le_sqrt hsq_le) hB)
end VariationalAndPinsker

end Dynamics

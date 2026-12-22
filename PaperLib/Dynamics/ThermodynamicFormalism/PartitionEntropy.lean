module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Subadditive
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Process.PathLaw.Basic

/-!
# Finite Measurable Partitions and Kolmogorov–Sinai Entropy

Finite measurable partitions, refinements, dynamical joins, static and conditional Shannon
partition entropies, strong subadditivity, Fekete convergence of dynamical partition entropy rates,
iterate power laws, measurable conjugacy invariance, and periodic vs. Bernoulli shift witnesses.

## Main declarations

* `IsMeasurablePartition`, `IsPartitionRefinement`, `partitionJoin`, `partitionPreimage`,
  `dynPartition`, `setFamilyEntropy`, `condSetFamilyEntropy`, `dynPartitionEntropy`, `ksEntropy`.
* `setFamilyEntropy_join`, `condSetFamilyEntropy_anti_right`,
  `setFamilyEntropy_strong_subadditivity`, `ksEntropy_iterate`, `ksEntropy_congr`,
  `dynPartitionEntropy_bernoulli_eq_log_two`.
-/

@[expose] public section

open Filter Function ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Finite measurable partitions, refinements, and dynamical joins -/

section MeasurablePartition
variable {X : Type*} [MeasurableSpace X]

/-- `P` is a *finite measurable partition* if atoms are measurable, disjoint, and cover `univ`. -/
def IsMeasurablePartition (P : Finset (Set X)) : Prop :=
  (∀ A ∈ P, MeasurableSet A) ∧ (P : Set (Set X)).PairwiseDisjoint id ∧ ⋃ A ∈ P, A = Set.univ

/-- Definitional unfolding of `IsMeasurablePartition`. -/
lemma isMeasurablePartition_def (P : Finset (Set X)) :
    IsMeasurablePartition P = ((∀ A ∈ P, MeasurableSet A) ∧
      (P : Set (Set X)).PairwiseDisjoint id ∧ ⋃ A ∈ P, A = Set.univ) := rfl

/-- Characterization of a finite measurable partition. -/
@[simp, grind =] lemma isMeasurablePartition_iff {P : Finset (Set X)} :
    IsMeasurablePartition P ↔ (∀ A ∈ P, MeasurableSet A) ∧
      (P : Set (Set X)).PairwiseDisjoint id ∧ ⋃ A ∈ P, A = Set.univ := Iff.rfl

/-- Every atom of a finite measurable partition is measurable. -/
lemma IsMeasurablePartition.measurableSet {P : Finset (Set X)} (hP : IsMeasurablePartition P)
    {A : Set X} (hA : A ∈ P) : MeasurableSet A := hP.1 A hA

/-- Distinct atoms of a finite measurable partition are pairwise disjoint. -/
lemma IsMeasurablePartition.pairwiseDisjoint {P : Finset (Set X)} (hP : IsMeasurablePartition P) :
    (P : Set (Set X)).PairwiseDisjoint id := hP.2.1

/-- The union of all atoms of a finite measurable partition is `Set.univ`. -/
lemma IsMeasurablePartition.biUnion_eq_univ {P : Finset (Set X)} (hP : IsMeasurablePartition P) :
    ⋃ A ∈ P, A = Set.univ := hP.2.2

/-- Every point `x : X` belongs to some atom of a finite measurable partition. -/
lemma IsMeasurablePartition.exists_mem {P : Finset (Set X)} (hP : IsMeasurablePartition P)
    (x : X) : ∃ A ∈ P, x ∈ A := by
  simpa only [mem_iUnion, exists_prop] using (hP.biUnion_eq_univ.symm ▸ mem_univ x : x ∈ ⋃ A ∈ P, A)

private lemma IsMeasurablePartition.eq_of_mem_of_mem {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) {A₁ A₂ : Set X} (hA₁ : A₁ ∈ P) (hA₂ : A₂ ∈ P) {x : X}
    (hx₁ : x ∈ A₁) (hx₂ : x ∈ A₂) : A₁ = A₂ := by
  by_contra hne; exact Set.disjoint_left.mp (hP.pairwiseDisjoint hA₁ hA₂ hne) hx₁ hx₂

/-- The trivial singleton partition `{Set.univ}` is a finite measurable partition of `X`. -/
theorem isMeasurablePartition_singleton_univ :
    IsMeasurablePartition ({Set.univ} : Finset (Set X)) := ⟨by simp, by simp, by simp⟩

/-- On a nonempty measurable space `X`, every finite measurable partition is nonempty. -/
theorem IsMeasurablePartition.nonempty [Nonempty X] {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) : P.Nonempty :=
  let ⟨A, hA, _⟩ := hP.exists_mem (Classical.arbitrary X); ⟨A, hA⟩
end MeasurablePartition
/-- On any nontrivial measurable space, both partitions and non-partitions exist. -/
theorem exists_isMeasurablePartition_and_not_isMeasurablePartition (X : Type*) [MeasurableSpace X]
    [Nontrivial X] :
    ∃ P Q : Finset (Set X), IsMeasurablePartition P ∧ ¬ IsMeasurablePartition Q := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨{Set.univ}, {{x}, Set.univ}, isMeasurablePartition_singleton_univ, fun hQ ↦ ?_⟩
  have hne : ({x} : Set X) ≠ Set.univ := fun heq ↦
    hxy.symm (mem_singleton_iff.mp (heq.symm ▸ mem_univ y))
  exact Set.disjoint_left.mp (hQ.pairwiseDisjoint (by simp) (by simp) hne)
    (mem_singleton x) (mem_univ x)

section PartitionAlgebra
variable {X Y Z : Type*}

/-- `IsPartitionRefinement P Q` means `P` refines `Q`: every `A ∈ P` lies in some `B ∈ Q`. -/
def IsPartitionRefinement (P Q : Finset (Set X)) : Prop := ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B

/-- Definitional unfolding of `IsPartitionRefinement`. -/
lemma isPartitionRefinement_def (P Q : Finset (Set X)) :
    IsPartitionRefinement P Q = (∀ A ∈ P, ∃ B ∈ Q, A ⊆ B) := rfl

/-- Characterization of partition refinement `IsPartitionRefinement`. -/
@[simp, grind =] lemma isPartitionRefinement_iff {P Q : Finset (Set X)} :
    IsPartitionRefinement P Q ↔ ∀ A ∈ P, ∃ B ∈ Q, A ⊆ B := Iff.rfl

/-- Partition refinement is reflexive. -/
theorem IsPartitionRefinement.refl (P : Finset (Set X)) : IsPartitionRefinement P P :=
  fun A hA ↦ ⟨A, hA, Subset.rfl⟩

/-- Partition refinement is transitive. -/
theorem IsPartitionRefinement.trans {P Q R : Finset (Set X)} (hPQ : IsPartitionRefinement P Q)
    (hQR : IsPartitionRefinement Q R) : IsPartitionRefinement P R := fun A hA ↦
  let ⟨B, hB, hAB⟩ := hPQ A hA; let ⟨C, hC, hBC⟩ := hQR B hB; ⟨C, hC, hAB.trans hBC⟩

/-- Every finite family `P` refines `{Set.univ}`. -/
theorem isPartitionRefinement_singleton_univ (P : Finset (Set X)) :
    IsPartitionRefinement P {Set.univ} :=
  fun A _ ↦ ⟨Set.univ, Finset.mem_singleton_self _, subset_univ A⟩

/-- On any nontrivial type `X`, there exist finite partitions with `P` strictly refining `Q`. -/
theorem exists_isPartitionRefinement_and_not_isPartitionRefinement (X : Type*) [Nontrivial X] :
    ∃ P Q : Finset (Set X), IsPartitionRefinement P Q ∧ ¬ IsPartitionRefinement Q P := by
  classical
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨{{x}, {x}ᶜ}, {Set.univ}, isPartitionRefinement_singleton_univ _, fun h ↦ ?_⟩
  obtain ⟨B, hB, hsub⟩ := h Set.univ (Finset.mem_singleton_self _)
  rcases Finset.mem_insert.mp hB with rfl | hB'
  · exact hxy (mem_singleton_iff.mp (hsub (mem_univ y))).symm
  · exact (Finset.mem_singleton.mp hB' ▸ hsub) (mem_univ x) (mem_singleton x)

/-- Common refinement (join) `P ∨ Q := {A ∩ B | A ∈ P, B ∈ Q}` of two finite subset families. -/
noncomputable def partitionJoin (P Q : Finset (Set X)) : Finset (Set X) :=
  @Finset.image _ _ (Classical.decEq (Set X)) (fun p ↦ p.1 ∩ p.2) (P ×ˢ Q)

/-- Definitional unfolding of `partitionJoin`. -/
lemma partitionJoin_def (P Q : Finset (Set X)) : partitionJoin P Q =
    @Finset.image _ _ (Classical.decEq (Set X)) (fun p ↦ p.1 ∩ p.2) (P ×ˢ Q) := rfl

/-- Membership characterization for `partitionJoin P Q`. -/
@[simp, grind =] lemma mem_partitionJoin {P Q : Finset (Set X)} {C : Set X} :
    C ∈ partitionJoin P Q ↔ ∃ A ∈ P, ∃ B ∈ Q, A ∩ B = C := by
  simp only [partitionJoin, @Finset.mem_image _ _ (Classical.decEq (Set X)), Finset.mem_product,
    Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, h⟩ ↦ ⟨A, hA, B, hB, h⟩, fun ⟨A, hA, B, hB, h⟩ ↦ ⟨A, B, ⟨hA, hB⟩, h⟩⟩

private lemma partitionJoin_eq_image [DecidableEq (Set X)] (P Q : Finset (Set X)) :
    partitionJoin P Q = (P ×ˢ Q).image fun p ↦ p.1 ∩ p.2 := by
  ext C; simp only [mem_partitionJoin, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨A, hA, B, hB, h⟩ ↦ ⟨A, B, ⟨hA, hB⟩, h⟩, fun ⟨A, B, ⟨hA, hB⟩, h⟩ ↦ ⟨A, hA, B, hB, h⟩⟩

/-- Commutativity of common refinement `partitionJoin`. -/
theorem partitionJoin_comm (P Q : Finset (Set X)) : partitionJoin P Q = partitionJoin Q P := by
  ext C; simp only [mem_partitionJoin]
  exact ⟨fun ⟨A, hA, B, hB, h⟩ ↦ ⟨B, hB, A, hA, inter_comm B A ▸ h⟩,
    fun ⟨B, hB, A, hA, h⟩ ↦ ⟨A, hA, B, hB, inter_comm A B ▸ h⟩⟩

/-- Associativity of common refinement `partitionJoin`. -/
theorem partitionJoin_assoc (P Q R : Finset (Set X)) :
    partitionJoin (partitionJoin P Q) R = partitionJoin P (partitionJoin Q R) := by
  ext D; simp only [mem_partitionJoin]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, C, hC, rfl⟩
    exact ⟨A, hA, B ∩ C, ⟨B, hB, C, hC, rfl⟩, (inter_assoc A B C).symm⟩
  · rintro ⟨A, hA, _, ⟨B, hB, C, hC, rfl⟩, rfl⟩
    exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, C, hC, inter_assoc A B C⟩

/-- Joining `P` on the right with the trivial family `{Set.univ}` leaves `P` unchanged. -/
@[simp] lemma partitionJoin_singleton_univ_right (P : Finset (Set X)) :
    partitionJoin P {Set.univ} = P := by ext A; simp

/-- Joining `{Set.univ}` on the left with `P` leaves `P` unchanged. -/
@[simp] lemma partitionJoin_singleton_univ_left (P : Finset (Set X)) :
    partitionJoin {Set.univ} P = P := by rw [partitionJoin_comm, partitionJoin_singleton_univ_right]

/-- `partitionJoin P Q` refines `P`. -/
theorem isPartitionRefinement_partitionJoin_left (P Q : Finset (Set X)) :
    IsPartitionRefinement (partitionJoin P Q) P := by
  intro C hC; obtain ⟨A, hA, _, -, rfl⟩ := mem_partitionJoin.mp hC; exact ⟨A, hA, inter_subset_left⟩

/-- `partitionJoin P Q` refines `Q`. -/
theorem isPartitionRefinement_partitionJoin_right (P Q : Finset (Set X)) :
    IsPartitionRefinement (partitionJoin P Q) Q := by
  intro C hC; obtain ⟨_, -, B, hB, rfl⟩ := mem_partitionJoin.mp hC
  exact ⟨B, hB, inter_subset_right⟩

/-- Universal property of `partitionJoin`: `R` refines `partitionJoin P Q` iff `R` refines both. -/
theorem isPartitionRefinement_partitionJoin_iff {P Q R : Finset (Set X)} :
    IsPartitionRefinement R (partitionJoin P Q) ↔
      IsPartitionRefinement R P ∧ IsPartitionRefinement R Q :=
  ⟨fun h ↦ ⟨h.trans (isPartitionRefinement_partitionJoin_left P Q),
      h.trans (isPartitionRefinement_partitionJoin_right P Q)⟩,
    fun ⟨hP, hQ⟩ C hC ↦ let ⟨A, hA, hCA⟩ := hP C hC; let ⟨B, hB, hCB⟩ := hQ C hC
      ⟨A ∩ B, mem_partitionJoin.mpr ⟨A, hA, B, hB, rfl⟩, subset_inter hCA hCB⟩⟩

/-- Preimage family `f⁻¹ P := {f ⁻¹' A | A ∈ P}` of a finite subset family under `f : X → Y`. -/
noncomputable def partitionPreimage (f : X → Y) (P : Finset (Set Y)) : Finset (Set X) :=
  @Finset.image _ _ (Classical.decEq (Set X)) (fun A ↦ f ⁻¹' A) P

/-- Definitional unfolding of `partitionPreimage`. -/
lemma partitionPreimage_def (f : X → Y) (P : Finset (Set Y)) :
    partitionPreimage f P = @Finset.image _ _ (Classical.decEq (Set X)) (fun A ↦ f ⁻¹' A) P := rfl

/-- Membership characterization for `partitionPreimage f P`. -/
@[simp, grind =] lemma mem_partitionPreimage {f : X → Y} {P : Finset (Set Y)} {C : Set X} :
    C ∈ partitionPreimage f P ↔ ∃ A ∈ P, f ⁻¹' A = C := by
  simp only [partitionPreimage, @Finset.mem_image _ _ (Classical.decEq (Set X))]

private lemma partitionPreimage_eq_image [DecidableEq (Set X)] (f : X → Y) (P : Finset (Set Y)) :
    partitionPreimage f P = P.image fun A ↦ f ⁻¹' A := by ext C; simp

/-- The preimage of the trivial family `{Set.univ}` under any map is `{Set.univ}`. -/
@[simp] lemma partitionPreimage_singleton_univ (f : X → Y) :
    partitionPreimage f ({Set.univ} : Finset (Set Y)) = {Set.univ} := by ext C; simp [eq_comm]

/-- The preimage of a finite subset family under `id` is itself. -/
@[simp] lemma partitionPreimage_id (P : Finset (Set X)) : partitionPreimage (id : X → X) P = P := by
  ext A; simp

/-- Contravariant functoriality of `partitionPreimage` under map composition. -/
theorem partitionPreimage_comp (g : Y → Z) (f : X → Y) (P : Finset (Set Z)) :
    partitionPreimage (g ∘ f) P = partitionPreimage f (partitionPreimage g P) := by
  ext C; simp [preimage_comp]

/-- `partitionPreimage` distributes over `partitionJoin`. -/
theorem partitionPreimage_partitionJoin (f : X → Y) (P Q : Finset (Set Y)) :
    partitionPreimage f (partitionJoin P Q) =
      partitionJoin (partitionPreimage f P) (partitionPreimage f Q) := by
  ext C; simp only [mem_partitionPreimage, mem_partitionJoin]; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨A, hA, B, hB, rfl⟩, rfl⟩; exact ⟨f ⁻¹' A, ⟨A, hA, rfl⟩, f ⁻¹' B, ⟨B, hB, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨A, hA, rfl⟩, _, ⟨B, hB, rfl⟩, rfl⟩; exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, rfl⟩

/-- `partitionPreimage` preserves `IsPartitionRefinement`. -/
theorem IsPartitionRefinement.partitionPreimage (f : X → Y) {P Q : Finset (Set Y)}
    (h : IsPartitionRefinement P Q) : IsPartitionRefinement (MeasureTheory.partitionPreimage f P)
      (MeasureTheory.partitionPreimage f Q) := by
  intro C hC; obtain ⟨A, hA, rfl⟩ := mem_partitionPreimage.mp hC; obtain ⟨B, hB, hAB⟩ := h A hA
  exact ⟨f ⁻¹' B, mem_partitionPreimage.mpr ⟨B, hB, rfl⟩, preimage_mono hAB⟩

/-- The `n`-step dynamical partition `P_T^(n)`, `{univ}` at `0` and `P ∨ T⁻¹ P_T^(n)` at `n + 1`. -/
noncomputable def dynPartition (T : X → X) (P : Finset (Set X)) : ℕ → Finset (Set X)
  | 0 => {Set.univ}
  | n + 1 => partitionJoin P (partitionPreimage T (dynPartition T P n))

/-- Definitional unfolding of `dynPartition`. -/
lemma dynPartition_def (T : X → X) (P : Finset (Set X)) (n : ℕ) : dynPartition T P n = match n with
      | 0 => {Set.univ}
      | m + 1 => partitionJoin P (partitionPreimage T (dynPartition T P m)) := by cases n <;> rfl

/-- At horizon `0`, `dynPartition T P 0` is the trivial partition `{Set.univ}`. -/
@[simp, grind =] lemma dynPartition_zero (T : X → X) (P : Finset (Set X)) :
    dynPartition T P 0 = {Set.univ} := rfl

/-- Recursive step of `dynPartition` at `n + 1`. -/
@[simp, grind =] lemma dynPartition_succ (T : X → X) (P : Finset (Set X)) (n : ℕ) :
    dynPartition T P (n + 1) = partitionJoin P (partitionPreimage T (dynPartition T P n)) := rfl

/-- At horizon `n = 1`, `dynPartition T P 1` equals `P`. -/
theorem dynPartition_one (T : X → X) (P : Finset (Set X)) : dynPartition T P 1 = P := by simp

/-- `dynPartition T P 1` refines `P`. -/
theorem dynPartition_one_refines (T : X → X) (P : Finset (Set X)) :
    IsPartitionRefinement (dynPartition T P 1) P := by
  rw [dynPartition_one]; exact IsPartitionRefinement.refl P

/-- `P` refines `dynPartition T P 1`. -/
theorem refines_dynPartition_one (T : X → X) (P : Finset (Set X)) :
    IsPartitionRefinement P (dynPartition T P 1) := by
  rw [dynPartition_one]; exact IsPartitionRefinement.refl P

/-- For every `n ≥ 1`, `dynPartition T P n` refines `P`. -/
theorem dynPartition_refines_of_one_le (T : X → X) (P : Finset (Set X)) {n : ℕ} (hn : 1 ≤ n) :
    IsPartitionRefinement (dynPartition T P n) P := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; exact isPartitionRefinement_partitionJoin_left P _

/-- Exact cocycle identity `P_T^(m + n) = P_T^(m) ∨ T^(-m) P_T^(n)`. -/
theorem dynPartition_add (T : X → X) (P : Finset (Set X)) (m n : ℕ) : dynPartition T P (m + n) =
      partitionJoin (dynPartition T P m) (partitionPreimage (T^[m]) (dynPartition T P n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, dynPartition_succ, ih, partitionPreimage_partitionJoin,
      ← partitionPreimage_comp, ← Function.iterate_succ T m, ← partitionJoin_assoc,
      ← dynPartition_succ]

/-- Exact iterate identity `(P_T^(k))_(T^k)^(m) = P_T^(k * m)`. -/
theorem dynPartition_iterate (T : X → X) (P : Finset (Set X)) (k m : ℕ) :
    dynPartition (T^[k]) (dynPartition T P k) m = dynPartition T P (k * m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [dynPartition_succ, ih, ← dynPartition_add, Nat.mul_succ, Nat.add_comm]

/-- Equivariance of `dynPartition` under preimage along a semiconjugacy `Semiconj f T S`. -/
theorem dynPartition_preimage_semiconj {f : X → Y} {T : X → X} {S : Y → Y}
    (hconj : Semiconj f T S) (Q : Finset (Set Y)) (n : ℕ) :
    dynPartition T (partitionPreimage f Q) n = partitionPreimage f (dynPartition S Q n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [dynPartition_succ, ih, ← partitionPreimage_comp, hconj.comp_eq, partitionPreimage_comp,
      ← partitionPreimage_partitionJoin, ← dynPartition_succ]
end PartitionAlgebra
/-! ### 2. Shannon partition entropy, conditional entropy, and Kolmogorov–Sinai entropy -/

section EntropyDefs
variable {X : Type*} [MeasurableSpace X]

/-- Static Shannon entropy `H_μ(P) := ∑ A ∈ P, -μ.real A * log (μ.real A)`. -/
noncomputable def setFamilyEntropy (μ : Measure X) (P : Finset (Set X)) : ℝ :=
  ∑ A ∈ P, Real.negMulLog (μ.real A)

/-- Definitional unfolding of `setFamilyEntropy`. -/
lemma setFamilyEntropy_def (μ : Measure X) (P : Finset (Set X)) :
    setFamilyEntropy μ P = ∑ A ∈ P, Real.negMulLog (μ.real A) := rfl

/-- The Shannon entropy of the empty family is `0`. -/
@[simp, grind =] lemma setFamilyEntropy_empty (μ : Measure X) : setFamilyEntropy μ ∅ = 0 := by
  simp [setFamilyEntropy]

/-- On a probability space, the Shannon entropy of `{Set.univ}` is `0`. -/
@[simp] lemma setFamilyEntropy_singleton_univ (μ : Measure X) [IsProbabilityMeasure μ] :
    setFamilyEntropy μ {Set.univ} = 0 := by simp [setFamilyEntropy]

/-- Conditional Shannon entropy `H_μ(P | Q)` of `P` given `Q` with respect to `μ.real`. -/
noncomputable def condSetFamilyEntropy (μ : Measure X) (P Q : Finset (Set X)) : ℝ :=
  ∑ B ∈ Q, μ.real B * ∑ A ∈ P, Real.negMulLog (μ.real (A ∩ B) / μ.real B)

/-- Definitional unfolding of `condSetFamilyEntropy`. -/
lemma condSetFamilyEntropy_def (μ : Measure X) (P Q : Finset (Set X)) : condSetFamilyEntropy μ P Q =
    ∑ B ∈ Q, μ.real B * ∑ A ∈ P, Real.negMulLog (μ.real (A ∩ B) / μ.real B) := rfl

/-- Conditional entropy with an empty left family is `0`. -/
@[simp, grind =] lemma condSetFamilyEntropy_empty_left (μ : Measure X) (Q : Finset (Set X)) :
    condSetFamilyEntropy μ ∅ Q = 0 := by simp [condSetFamilyEntropy]

/-- Conditional entropy with an empty conditioning family is `0`. -/
@[simp, grind =] lemma condSetFamilyEntropy_empty_right (μ : Measure X) (P : Finset (Set X)) :
    condSetFamilyEntropy μ P ∅ = 0 := by simp [condSetFamilyEntropy]

/-- On a probability space, conditioning on `{Set.univ}` recovers `setFamilyEntropy`. -/
@[simp] lemma condSetFamilyEntropy_singleton_univ_right (μ : Measure X) [IsProbabilityMeasure μ]
    (P : Finset (Set X)) : condSetFamilyEntropy μ P {Set.univ} = setFamilyEntropy μ P := by
  simp [condSetFamilyEntropy, setFamilyEntropy]

/-- Dynamical partition entropy rate `h_μ(T, P) := inf_{n ≥ 1} H_μ(P_T^(n)) / n`. -/
noncomputable def dynPartitionEntropy (μ : Measure X) (T : X → X) (P : Finset (Set X)) : ℝ :=
  sInf ((fun n : ℕ ↦ setFamilyEntropy μ (dynPartition T P n) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional unfolding of `dynPartitionEntropy`. -/
lemma dynPartitionEntropy_def (μ : Measure X) (T : X → X) (P : Finset (Set X)) :
    dynPartitionEntropy μ T P =
      sInf ((fun n : ℕ ↦ setFamilyEntropy μ (dynPartition T P n) / (n : ℝ)) '' Set.Ici 1) := rfl

/-- Kolmogorov–Sinai entropy `h_μ(T)` as the supremum of `ENNReal.ofReal (h_μ(T, P))`. -/
noncomputable def ksEntropy (μ : Measure X) (T : X → X) : ℝ≥0∞ :=
  ⨆ (P : Finset (Set X)) (_ : IsMeasurablePartition P), ENNReal.ofReal (dynPartitionEntropy μ T P)

/-- Definitional unfolding of `ksEntropy`. -/
lemma ksEntropy_def (μ : Measure X) (T : X → X) : ksEntropy μ T =
    ⨆ (P : Finset (Set X)) (_ : IsMeasurablePartition P),
      ENNReal.ofReal (dynPartitionEntropy μ T P) := rfl

/-- Any finite measurable partition `P` bounds `ksEntropy μ T` below by `ofReal (h_μ(T, P))`. -/
theorem le_ksEntropy_of_isMeasurablePartition {μ : Measure X} {T : X → X} {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) : ENNReal.ofReal (dynPartitionEntropy μ T P) ≤ ksEntropy μ T :=
  le_iSup₂ (f := fun P (_ : IsMeasurablePartition P) ↦ ENNReal.ofReal (dynPartitionEntropy μ T P))
    P hP

/-- `ksEntropy μ T ≤ c` iff every finite measurable partition satisfies `ofReal (h_μ(T, P)) ≤ c`. -/
theorem ksEntropy_le_iff {μ : Measure X} {T : X → X} {c : ℝ≥0∞} :
    ksEntropy μ T ≤ c ↔ ∀ P : Finset (Set X), IsMeasurablePartition P →
      ENNReal.ofReal (dynPartitionEntropy μ T P) ≤ c := iSup₂_le_iff
end EntropyDefs
/-! ### 3. Partition closure, chain rule, conditioning inequality, and strong subadditivity -/
private lemma sum_image_of_ne_imp_eq_zero {α β : Type*} [DecidableEq β] {s : Finset α}
    {g : α → β} {f : β → ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g x = g y → f (g x) = 0) :
    ∑ b ∈ s.image g, f b = ∑ x ∈ s, f (g x) := by
  classical
  refine (Finset.sum_congr rfl fun b hb ↦ ?_).trans
    (Finset.sum_fiberwise_of_maps_to (fun x hx ↦ Finset.mem_image_of_mem g hx) (fun x ↦ f (g x)))
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hb
  by_cases huniq : ∀ x ∈ s, g x = g x₀ → x = x₀
  · have hfib : s.filter (fun x ↦ g x = g x₀) = {x₀} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hxs, hgx⟩ ↦ huniq x hxs hgx, fun hx ↦ by subst hx; exact ⟨hx₀, rfl⟩⟩
    rw [hfib, Finset.sum_singleton]
  · push Not at huniq; obtain ⟨y, hys, hgy, hyx⟩ := huniq
    have hz : f (g x₀) = 0 := h x₀ hx₀ y hys hyx.symm hgy.symm
    rw [hz, Finset.sum_eq_zero]; intro x hx; rw [(Finset.mem_filter.mp hx).2, hz]

private lemma negMulLog_eq_zero_iff_of_nonneg {t : ℝ} (ht0 : 0 ≤ t) :
    Real.negMulLog t = 0 ↔ t = 0 ∨ t = 1 := by
  dsimp only [Real.negMulLog_def]; rw [neg_mul, neg_eq_zero, mul_eq_zero, Real.log_eq_zero]
  refine ⟨?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  rintro (rfl | rfl | rfl | hneg) <;>
    [exact Or.inl rfl; exact Or.inl rfl; exact Or.inr rfl; linarith]

private lemma preimage_eq_empty_of_preimage_eq {X Y : Type*} [MeasurableSpace Y] {f : X → Y}
    {P : Finset (Set Y)} (hP : IsMeasurablePartition P) {A₁ A₂ : Set Y} (hA₁ : A₁ ∈ P)
    (hA₂ : A₂ ∈ P) (hne : A₁ ≠ A₂) (hpre : f ⁻¹' A₁ = f ⁻¹' A₂) : f ⁻¹' A₁ = ∅ := by
  have hdisj : A₁ ∩ A₂ = ∅ := disjoint_iff_inter_eq_empty.mp (hP.pairwiseDisjoint hA₁ hA₂ hne)
  calc f ⁻¹' A₁ = f ⁻¹' A₁ ∩ f ⁻¹' A₂ := by rw [hpre, inter_self]
    _ = f ⁻¹' (A₁ ∩ A₂) := rfl
    _ = ∅ := by rw [hdisj, preimage_empty]

section PartitionClosure
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- `partitionJoin P Q` of two finite measurable partitions is a finite measurable partition. -/
theorem IsMeasurablePartition.partitionJoin {P Q : Finset (Set X)} (hP : IsMeasurablePartition P)
    (hQ : IsMeasurablePartition Q) : IsMeasurablePartition (MeasureTheory.partitionJoin P Q) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
  · obtain ⟨A, hA, B, hB, rfl⟩ := mem_partitionJoin.mp hC
    exact (hP.measurableSet hA).inter (hQ.measurableSet hB)
  · obtain ⟨A₁, hA₁, B₁, hB₁, rfl⟩ := mem_partitionJoin.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨A₂, hA₂, B₂, hB₂, rfl⟩ := mem_partitionJoin.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]; rintro x ⟨hxA₁, hxB₁⟩ ⟨hxA₂, hxB₂⟩
    exact hne (by rw [hP.eq_of_mem_of_mem hA₁ hA₂ hxA₁ hxA₂, hQ.eq_of_mem_of_mem hB₁ hB₂ hxB₁ hxB₂])
  · ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true, mem_partitionJoin]
    obtain ⟨A, hA, hxA⟩ := hP.exists_mem x; obtain ⟨B, hB, hxB⟩ := hQ.exists_mem x
    exact ⟨A ∩ B, ⟨A, hA, B, hB, rfl⟩, hxA, hxB⟩

/-- Pulling back a finite measurable partition along a measurable map gives a partition. -/
theorem IsMeasurablePartition.partitionPreimage {f : X → Y} (hf : Measurable f)
    {P : Finset (Set Y)} (hP : IsMeasurablePartition P) :
    IsMeasurablePartition (MeasureTheory.partitionPreimage f P) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_partitionPreimage.mp hC; exact (hP.measurableSet hA).preimage hf
  · obtain ⟨A₁, hA₁, rfl⟩ := mem_partitionPreimage.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨A₂, hA₂, rfl⟩ := mem_partitionPreimage.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hne (by rw [hP.eq_of_mem_of_mem hA₁ hA₂ hx₁ hx₂])
  · ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true, mem_partitionPreimage]
    obtain ⟨A, hA, hxA⟩ := hP.exists_mem (f x); exact ⟨f ⁻¹' A, ⟨A, hA, rfl⟩, hxA⟩

/-- For measurable `T : X → X`, `dynPartition T P n` is a finite measurable partition of `X`. -/
theorem IsMeasurablePartition.dynPartition {T : X → X} (hT : Measurable T) {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) (n : ℕ) :
    IsMeasurablePartition (MeasureTheory.dynPartition T P n) := by
  induction n with
  | zero => exact isMeasurablePartition_singleton_univ
  | succ n ih => exact hP.partitionJoin (ih.partitionPreimage hT)

/-- Finite additivity of `μ.real` across `A ∩ B` over `A ∈ P` for a finite measurable partition. -/
theorem IsMeasurablePartition.sum_measureReal_inter_eq {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) (μ : Measure X) [IsFiniteMeasure μ] {B : Set X}
    (hB : MeasurableSet B) : ∑ A ∈ P, μ.real (A ∩ B) = μ.real B := by
  have hdisj : (P : Set (Set X)).PairwiseDisjoint (fun A ↦ A ∩ B) := fun A₁ hA₁ A₂ hA₂ hne ↦
    (hP.pairwiseDisjoint hA₁ hA₂ hne).mono inter_subset_left inter_subset_left
  have hunion : (⋃ A ∈ P, A ∩ B) = B := by
    ext x; simp only [mem_iUnion, mem_inter_iff, exists_prop]
    exact ⟨fun ⟨_, _, _, hxB⟩ ↦ hxB, fun hxB ↦
      let ⟨A, hA, hxA⟩ := hP.exists_mem x; ⟨A, hA, hxA, hxB⟩⟩
  rw [← measureReal_biUnion_finset hdisj (fun A hA ↦ (hP.measurableSet hA).inter hB), hunion]

/-- Under a probability measure `μ`, the real atom measures of a measurable partition sum to `1`. -/
theorem IsMeasurablePartition.sum_measureReal_eq_one {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) (μ : Measure X) [IsProbabilityMeasure μ] :
    ∑ A ∈ P, μ.real A = 1 := by
  simpa only [inter_univ, probReal_univ] using hP.sum_measureReal_inter_eq μ MeasurableSet.univ
end PartitionClosure
section EntropyCalculus
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- Under a probability measure `μ`, `setFamilyEntropy μ P` is nonnegative. -/
theorem setFamilyEntropy_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (P : Finset (Set X)) :
    0 ≤ setFamilyEntropy μ P :=
  Finset.sum_nonneg fun A _ ↦ Real.negMulLog_nonneg measureReal_nonneg
    ((measureReal_mono (subset_univ A)).trans_eq probReal_univ)

/-- `condSetFamilyEntropy μ P Q` is unconditionally nonnegative for every measure `μ`. -/
theorem condSetFamilyEntropy_nonneg (μ : Measure X) (P Q : Finset (Set X)) :
    0 ≤ condSetFamilyEntropy μ P Q := by
  refine Finset.sum_nonneg fun B _ ↦ mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun A _ ↦ ?_)
  by_cases hB : μ B = ⊤
  · simp [measureReal_def, hB]
  · exact Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (ENNReal.toReal_mono hB (measure_mono inter_subset_right))
        measureReal_nonneg)

/-- On a probability space, `H_μ(P) = 0` iff every `A ∈ P` has `μ.real A = 0 ∨ μ.real A = 1`. -/
theorem setFamilyEntropy_eq_zero_iff (μ : Measure X) [IsProbabilityMeasure μ] {P : Finset (Set X)} :
    setFamilyEntropy μ P = 0 ↔ ∀ A ∈ P, μ.real A = 0 ∨ μ.real A = 1 := by
  rw [setFamilyEntropy_def, Finset.sum_eq_zero_iff_of_nonneg fun A _ ↦
    Real.negMulLog_nonneg measureReal_nonneg
      ((measureReal_mono (subset_univ A)).trans_eq probReal_univ)]
  exact forall₂_congr fun _ _ ↦ negMulLog_eq_zero_iff_of_nonneg measureReal_nonneg

/-- Cardinality upper bound `H_μ(P) ≤ log (#P)` for a finite measurable partition `P`. -/
theorem setFamilyEntropy_le_log_card (μ : Measure X) [IsProbabilityMeasure μ] {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) : setFamilyEntropy μ P ≤ Real.log P.card := by
  have : Nonempty X := by
    by_contra! h; exact one_ne_zero (measure_univ (μ := μ) ▸
      (eq_empty_of_forall_notMem fun x _ ↦ h.false x) ▸ measure_empty)
  have hc : (0 : ℝ) < P.card := Nat.cast_pos.mpr hP.nonempty.card_pos
  have hj := Real.concaveOn_negMulLog.le_map_sum (fun _ _ ↦ inv_nonneg.mpr hc.le)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne'])
    (fun A _ ↦ Set.mem_Ici.mpr (measureReal_nonneg (μ := μ) (s := A)))
  have hrhs : Real.negMulLog ((P.card : ℝ)⁻¹) = (P.card : ℝ)⁻¹ * Real.log P.card := by
    dsimp only [Real.negMulLog_def]; rw [Real.log_inv, mul_neg, neg_mul, neg_neg]
  simp only [smul_eq_mul, ← Finset.mul_sum, hP.sum_measureReal_eq_one μ, mul_one, hrhs] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hc.le
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne',
    one_mul] at hmul
  simpa only [setFamilyEntropy_def] using hmul

/-- **Exact chain rule for Shannon partition entropy**: `H_μ(P ∨ Q) = H_μ(Q) + H_μ(P | Q)`. -/
theorem setFamilyEntropy_join (μ : Measure X) [IsFiniteMeasure μ] {P Q : Finset (Set X)}
    (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q) :
    setFamilyEntropy μ (partitionJoin P Q) = setFamilyEntropy μ Q + condSetFamilyEntropy μ P Q := by
  classical
  have hjoin_sum : setFamilyEntropy μ (partitionJoin P Q) =
      ∑ B ∈ Q, ∑ A ∈ P, Real.negMulLog (μ.real (A ∩ B)) := by
    rw [setFamilyEntropy_def, partitionJoin_eq_image, sum_image_of_ne_imp_eq_zero]
    · rw [Finset.sum_product_right]
    · rintro ⟨A₁, B₁⟩ h₁ ⟨A₂, B₂⟩ h₂ hne hinter
      obtain ⟨hA₁, hB₁⟩ := Finset.mem_product.mp h₁; obtain ⟨hA₂, hB₂⟩ := Finset.mem_product.mp h₂
      have hempty : A₁ ∩ B₁ = ∅ := by
        ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
        intro hxA₁ hxB₁; have hx₂ : x ∈ A₂ ∩ B₂ := hinter ▸ ⟨hxA₁, hxB₁⟩
        exact hne (Prod.ext (hP.eq_of_mem_of_mem hA₁ hA₂ hxA₁ hx₂.1)
          (hQ.eq_of_mem_of_mem hB₁ hB₂ hxB₁ hx₂.2))
      simp [hempty]
  rw [hjoin_sum, setFamilyEntropy_def, condSetFamilyEntropy_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  by_cases hB0 : μ.real B = 0
  · have hμB : μ B = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ B)).mp hB0
    rw [hB0, Real.negMulLog_zero, zero_mul, add_zero]
    exact Finset.sum_eq_zero fun A _ ↦ by
      rw [measureReal_def, measure_mono_null inter_subset_right hμB, ENNReal.toReal_zero,
        Real.negMulLog_zero]
  · have hterm : ∀ A ∈ P, Real.negMulLog (μ.real (A ∩ B)) =
        (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
          μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := fun A _ ↦ by
      conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
        (mul_div_cancel₀ _ hB0).symm]
      exact Real.negMulLog_mul _ _
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      hP.sum_measureReal_inter_eq μ (hQ.measurableSet hB), div_self hB0, one_mul, ← Finset.mul_sum]

/-- If `P` refines a finite measurable partition `Q`, then `H_μ(Q | P) = 0`. -/
theorem condSetFamilyEntropy_eq_zero_of_isPartitionRefinement (μ : Measure X)
    {P Q : Finset (Set X)} (hQ : IsMeasurablePartition Q) (href : IsPartitionRefinement P Q) :
    condSetFamilyEntropy μ Q P = 0 := by
  rw [condSetFamilyEntropy_def]; refine Finset.sum_eq_zero fun A hA ↦ ?_
  by_cases hA0 : μ.real A = 0
  · rw [hA0, zero_mul]
  · obtain ⟨B₀, hB₀, hAB₀⟩ := href A hA
    refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun B hB ↦ ?_))
    by_cases hBB₀ : B = B₀
    · rw [hBB₀, inter_eq_right.mpr hAB₀, div_self hA0, Real.negMulLog_one]
    · have hempty : B ∩ A = ∅ :=
        disjoint_iff_inter_eq_empty.mp ((hQ.pairwiseDisjoint hB hB₀ hBB₀).mono_right hAB₀)
      rw [hempty, measureReal_empty, zero_div, Real.negMulLog_zero]

/-- **Refinement monotonicity**: if `P` refines `Q`, then `H_μ(Q) ≤ H_μ(P)`. -/
theorem setFamilyEntropy_mono_of_isPartitionRefinement (μ : Measure X) [IsFiniteMeasure μ]
    {P Q : Finset (Set X)} (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q)
    (href : IsPartitionRefinement P Q) : setFamilyEntropy μ Q ≤ setFamilyEntropy μ P := by
  have h1 := setFamilyEntropy_join μ hP hQ; have h2 := setFamilyEntropy_join μ hQ hP
  rw [condSetFamilyEntropy_eq_zero_of_isPartitionRefinement μ hQ href, add_zero,
    partitionJoin_comm] at h2
  linarith [condSetFamilyEntropy_nonneg μ P Q]

/-- **Conditioning anti-monotonicity**: if `R` refines `Q`, then `H_μ(P | R) ≤ H_μ(P | Q)`. -/
theorem condSetFamilyEntropy_anti_right (μ : Measure X) [IsFiniteMeasure μ]
    {P Q R : Finset (Set X)} (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q)
    (hR : IsMeasurablePartition R) (href : IsPartitionRefinement R Q) :
    condSetFamilyEntropy μ P R ≤ condSetFamilyEntropy μ P Q := by
  classical
  have hswap (S : Finset (Set X)) : condSetFamilyEntropy μ P S =
      ∑ A ∈ P, ∑ D ∈ S, μ.real D * Real.negMulLog (μ.real (A ∩ D) / μ.real D) := by
    rw [condSetFamilyEntropy_def]; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap R, hswap Q]; refine Finset.sum_le_sum fun A hA ↦ ?_
  have hA_meas : MeasurableSet A := hP.measurableSet hA
  have hR_split : ∑ C ∈ R, μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) =
      ∑ B ∈ Q, ∑ C ∈ R with C ⊆ B, μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun C hC ↦ ?_
    by_cases hC0 : μ.real C = 0
    · simp [hC0]
    · have hCne : C.Nonempty := by
        by_contra hne; exact hC0 (Set.not_nonempty_iff_eq_empty.mp hne ▸ measureReal_empty)
      obtain ⟨x, hxC⟩ := hCne; obtain ⟨B₀, hB₀, hCB₀⟩ := href C hC
      have hfib : Q.filter (fun B ↦ C ⊆ B) = {B₀} := by
        ext B; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun ⟨hBQ, hCB⟩ ↦ hQ.eq_of_mem_of_mem hBQ hB₀ (hCB hxC) (hCB₀ hxC),
          fun h ↦ h ▸ ⟨hB₀, hCB₀⟩⟩
      rw [hfib, Finset.sum_singleton]
  rw [hR_split]; refine Finset.sum_le_sum fun B hB ↦ ?_
  let RB : Finset (Set X) := R.filter fun C ↦ C ⊆ B
  have hRB_union : (⋃ C ∈ RB, C) = B := by
    ext x; simp only [RB, Finset.mem_filter, mem_iUnion, exists_prop]
    refine ⟨fun ⟨C, ⟨_, hCB⟩, hxC⟩ ↦ hCB hxC, fun hxB ↦ ?_⟩
    obtain ⟨C, hCR, hxC⟩ := hR.exists_mem x; obtain ⟨B', hB'Q, hCB'⟩ := href C hCR
    exact ⟨C, ⟨hCR, hQ.eq_of_mem_of_mem hB'Q hB (hCB' hxC) hxB ▸ hCB'⟩, hxC⟩
  have hRB_disj : (RB : Set (Set X)).PairwiseDisjoint id :=
    hR.pairwiseDisjoint.subset fun C hC ↦ (Finset.mem_filter.mp hC).1
  have hRB_meas : ∀ C ∈ RB, MeasurableSet C :=
    fun C hC ↦ hR.measurableSet (Finset.mem_filter.mp hC).1
  by_cases hB0 : μ.real B = 0
  · have hμB : μ B = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ B)).mp hB0
    have hsum0 : ∑ C ∈ RB, μ.real C * Real.negMulLog (μ.real (A ∩ C) / μ.real C) = 0 :=
      Finset.sum_eq_zero fun C hC ↦ by
        rw [measureReal_def, measure_mono_null (Finset.mem_filter.mp hC).2 hμB,
          ENNReal.toReal_zero, zero_mul]
    rw [hsum0, hB0, zero_mul]
  · have hBpos : 0 < μ.real B := lt_of_le_of_ne measureReal_nonneg (Ne.symm hB0)
    have hsum_RB : ∑ C ∈ RB, μ.real C = μ.real B := by
      simpa only [id_eq, hRB_union] using
        (measureReal_biUnion_finset (μ := μ) hRB_disj hRB_meas).symm
    have hRB_inter_disj : (RB : Set (Set X)).PairwiseDisjoint (fun C ↦ A ∩ C) :=
      fun C₁ hC₁ C₂ hC₂ hne ↦ (hRB_disj hC₁ hC₂ hne).mono inter_subset_right inter_subset_right
    have hsum_AB : ∑ C ∈ RB, μ.real (A ∩ C) = μ.real (A ∩ B) := by
      have hunion_AB : (⋃ C ∈ RB, A ∩ C) = A ∩ B := by rw [← hRB_union]; ext x; simp
      simpa only [hunion_AB] using (measureReal_biUnion_finset (μ := μ) hRB_inter_disj
        fun C hC ↦ hA_meas.inter (hRB_meas C hC)).symm
    have hp_mem : ∀ C ∈ RB, μ.real (A ∩ C) / μ.real C ∈ Set.Ici (0 : ℝ) :=
      fun _ _ ↦ Set.mem_Ici.mpr (div_nonneg measureReal_nonneg measureReal_nonneg)
    have hjensen := Real.concaveOn_negMulLog.le_map_sum
      (fun _ _ ↦ div_nonneg measureReal_nonneg hBpos.le)
      (by rw [← Finset.sum_div, hsum_RB, div_self hB0]) hp_mem
    have harg : ∑ C ∈ RB, (μ.real C / μ.real B) • (μ.real (A ∩ C) / μ.real C) =
        μ.real (A ∩ B) / μ.real B := by
      simp only [smul_eq_mul]
      have hterm : ∀ C ∈ RB,
          (μ.real C / μ.real B) * (μ.real (A ∩ C) / μ.real C) = μ.real (A ∩ C) / μ.real B := by
        intro C _; by_cases hC0 : μ.real C = 0
        · have hμC : μ C = 0 := (measureReal_eq_zero_iff (h := measure_ne_top μ C)).mp hC0
          have hAC0 : μ.real (A ∩ C) = 0 := by
            rw [measureReal_def, measure_mono_null inter_subset_right hμC, ENNReal.toReal_zero]
          simp [hC0, hAC0]
        · exact div_mul_div_cancel₀' hC0 _ _
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, hsum_AB]
    rw [harg] at hjensen; have hmul := mul_le_mul_of_nonneg_left hjensen hBpos.le
    rw [Finset.mul_sum] at hmul; refine (Finset.sum_congr rfl fun C _ ↦ ?_).trans_le hmul
    simp only [smul_eq_mul, ← mul_assoc, mul_div_cancel₀ _ hB0]

/-- **Conditioning reduces entropy**: `H_μ(P | Q) ≤ H_μ(P)` on any probability space. -/
theorem condSetFamilyEntropy_le_setFamilyEntropy (μ : Measure X) [IsProbabilityMeasure μ]
    {P Q : Finset (Set X)} (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q) :
    condSetFamilyEntropy μ P Q ≤ setFamilyEntropy μ P := by
  rw [← condSetFamilyEntropy_singleton_univ_right μ P]
  exact condSetFamilyEntropy_anti_right μ hP isMeasurablePartition_singleton_univ hQ
    (isPartitionRefinement_singleton_univ Q)

/-- **Subadditivity of Shannon partition entropy**: `H_μ(P ∨ Q) ≤ H_μ(P) + H_μ(Q)`. -/
theorem setFamilyEntropy_join_le (μ : Measure X) [IsProbabilityMeasure μ] {P Q : Finset (Set X)}
    (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q) :
    setFamilyEntropy μ (partitionJoin P Q) ≤ setFamilyEntropy μ P + setFamilyEntropy μ Q := by
  rw [setFamilyEntropy_join μ hP hQ]; linarith [condSetFamilyEntropy_le_setFamilyEntropy μ hP hQ]

private lemma condSetFamilyEntropy_join_left (μ : Measure X) [IsFiniteMeasure μ]
    {P Q R : Finset (Set X)} (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q)
    (hR : IsMeasurablePartition R) : condSetFamilyEntropy μ (partitionJoin P Q) R =
      condSetFamilyEntropy μ Q R + condSetFamilyEntropy μ P (partitionJoin Q R) := by
  have h1 := setFamilyEntropy_join μ (hP.partitionJoin hQ) hR
  have h2 := setFamilyEntropy_join μ hP (hQ.partitionJoin hR)
  have h3 := setFamilyEntropy_join μ hQ hR; rw [partitionJoin_assoc] at h1; linarith

private lemma condSetFamilyEntropy_join_left_le (μ : Measure X) [IsFiniteMeasure μ]
    {P Q R : Finset (Set X)} (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q)
    (hR : IsMeasurablePartition R) : condSetFamilyEntropy μ (partitionJoin P Q) R ≤
      condSetFamilyEntropy μ P R + condSetFamilyEntropy μ Q R := by
  rw [condSetFamilyEntropy_join_left μ hP hQ hR]
  linarith [condSetFamilyEntropy_anti_right μ hP hR (hQ.partitionJoin hR)
    (isPartitionRefinement_partitionJoin_right Q R)]

/-- **Strong subadditivity**: `H_μ(P ∨ Q ∨ R) + H_μ(Q) ≤ H_μ(P ∨ Q) + H_μ(Q ∨ R)`. -/
theorem setFamilyEntropy_strong_subadditivity (μ : Measure X) [IsFiniteMeasure μ]
    {P Q R : Finset (Set X)} (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q)
    (hR : IsMeasurablePartition R) :
    setFamilyEntropy μ (partitionJoin (partitionJoin P Q) R) + setFamilyEntropy μ Q ≤
      setFamilyEntropy μ (partitionJoin P Q) + setFamilyEntropy μ (partitionJoin Q R) := by
  rw [partitionJoin_assoc, setFamilyEntropy_join μ hP (hQ.partitionJoin hR),
    setFamilyEntropy_join μ hP hQ]
  linarith [condSetFamilyEntropy_anti_right μ hP hQ (hQ.partitionJoin hR)
    (isPartitionRefinement_partitionJoin_left Q R)]

/-- **Measure-preserving invariance of static partition entropy**: `H_μ(f⁻¹ P) = H_ν(P)`. -/
theorem setFamilyEntropy_preimage {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {P : Finset (Set Y)} (hP : IsMeasurablePartition P) :
    setFamilyEntropy μ (partitionPreimage f P) = setFamilyEntropy ν P := by
  classical
  rw [setFamilyEntropy_def, partitionPreimage_eq_image, sum_image_of_ne_imp_eq_zero]
  · rw [setFamilyEntropy_def]
    exact Finset.sum_congr rfl fun A hA ↦ by
      rw [hf.measureReal_preimage (hP.measurableSet hA).nullMeasurableSet]
  · intro A₁ hA₁ A₂ hA₂ hne hpre; simp [preimage_eq_empty_of_preimage_eq hP hA₁ hA₂ hne hpre]

/-- **Measure-preserving invariance of conditional entropy**: `H_μ(f⁻¹ P | f⁻¹ Q) = H_ν(P | Q)`. -/
theorem condSetFamilyEntropy_preimage {μ : Measure X} {ν : Measure Y} {f : X → Y}
    (hf : MeasurePreserving f μ ν) {P Q : Finset (Set Y)} (hP : IsMeasurablePartition P)
    (hQ : IsMeasurablePartition Q) :
    condSetFamilyEntropy μ (partitionPreimage f P) (partitionPreimage f Q) =
      condSetFamilyEntropy ν P Q := by
  classical
  rw [condSetFamilyEntropy_def, partitionPreimage_eq_image f Q, sum_image_of_ne_imp_eq_zero]
  · rw [condSetFamilyEntropy_def]; refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hB_eq := hf.measureReal_preimage (hQ.measurableSet hB).nullMeasurableSet
    rw [hB_eq, partitionPreimage_eq_image f P, sum_image_of_ne_imp_eq_zero]
    · refine congrArg (ν.real B * ·) (Finset.sum_congr rfl fun A hA ↦ ?_)
      have hAB := ((hP.measurableSet hA).inter (hQ.measurableSet hB)).nullMeasurableSet (μ := ν)
      rw [← preimage_inter, hf.measureReal_preimage hAB]
    · intro A₁ hA₁ A₂ hA₂ hne hpre; simp [preimage_eq_empty_of_preimage_eq hP hA₁ hA₂ hne hpre]
  · intro B₁ hB₁ B₂ hB₂ hne hpre; simp [preimage_eq_empty_of_preimage_eq hQ hB₁ hB₂ hne hpre]
end EntropyCalculus
/-! ### 4. Dynamical subadditivity, Fekete limit, power law, and conjugacy invariance -/

section DynamicalEntropy
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
/-- **Dynamical subadditivity**: `n ↦ H_μ(P_T^(n))` is subadditive for measure-preserving `T`. -/
theorem subadditive_setFamilyEntropy_dynPartition {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P : Finset (Set X)} (hP : IsMeasurablePartition P) :
    Subadditive fun n ↦ setFamilyEntropy μ (dynPartition T P n) := by
  intro m n; dsimp only; rw [dynPartition_add]
  have hPm := hP.dynPartition hT.measurable m; have hPn := hP.dynPartition hT.measurable n
  exact (setFamilyEntropy_join_le μ hPm (hPn.partitionPreimage (hT.iterate m).measurable)).trans_eq
    (by rw [setFamilyEntropy_preimage (hT.iterate m) hPn])

/-- Under a probability measure `μ`, `dynPartitionEntropy μ T P` is nonnegative. -/
theorem dynPartitionEntropy_nonneg (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (P : Finset (Set X)) : 0 ≤ dynPartitionEntropy μ T P := by
  rw [dynPartitionEntropy_def]; refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
  rintro _ ⟨n, -, rfl⟩; exact div_nonneg (setFamilyEntropy_nonneg μ _) (Nat.cast_nonneg n)

/-- For every `n ≥ 1`, `dynPartitionEntropy μ T P ≤ H_μ(P_T^(n)) / n` on a probability space. -/
theorem dynPartitionEntropy_le_div (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    (P : Finset (Set X)) {n : ℕ} (hn : 1 ≤ n) :
    dynPartitionEntropy μ T P ≤ setFamilyEntropy μ (dynPartition T P n) / (n : ℝ) := by
  rw [dynPartitionEntropy_def]; refine csInf_le ⟨0, ?_⟩ ⟨n, hn, rfl⟩
  rintro _ ⟨m, -, rfl⟩; exact div_nonneg (setFamilyEntropy_nonneg μ _) (Nat.cast_nonneg m)

/-- `dynPartitionEntropy μ T P ≤ setFamilyEntropy μ P` on a probability space. -/
theorem dynPartitionEntropy_le_setFamilyEntropy (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (P : Finset (Set X)) : dynPartitionEntropy μ T P ≤ setFamilyEntropy μ P := by
  simpa only [dynPartition_one, Nat.cast_one, div_one] using dynPartitionEntropy_le_div μ T P le_rfl

/-- Cardinality upper bound `h_μ(T, P) ≤ log (#P)` on a probability space. -/
theorem dynPartitionEntropy_le_log_card (μ : Measure X) [IsProbabilityMeasure μ] (T : X → X)
    {P : Finset (Set X)} (hP : IsMeasurablePartition P) :
    dynPartitionEntropy μ T P ≤ Real.log P.card :=
  (dynPartitionEntropy_le_setFamilyEntropy μ T P).trans (setFamilyEntropy_le_log_card μ hP)

/-- **Fekete limit convergence**: `H_μ(P_T^(n)) / n → h_μ(T, P)` as `n → ∞`. -/
theorem tendsto_setFamilyEntropy_dynPartition_div {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P : Finset (Set X)} (hP : IsMeasurablePartition P) :
    Tendsto (fun n : ℕ ↦ setFamilyEntropy μ (dynPartition T P n) / (n : ℝ)) atTop
      (𝓝 (dynPartitionEntropy μ T P)) := by
  have hsub := subadditive_setFamilyEntropy_dynPartition hT hP
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ setFamilyEntropy μ (dynPartition T P n) / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (setFamilyEntropy_nonneg μ _) (Nat.cast_nonneg n)⟩
  have hlim := hsub.tendsto_lim hbdd
  have heq : hsub.lim = dynPartitionEntropy μ T P := by
    refine le_antisymm ?_ (ge_of_tendsto hlim
      ((eventually_ge_atTop 1).mono fun n hn ↦ dynPartitionEntropy_le_div μ T P hn))
    rw [dynPartitionEntropy_def]; refine le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨n, hn, rfl⟩; exact hsub.lim_le_div hbdd (Nat.one_le_iff_ne_zero.mp hn)
  rwa [← heq]

private lemma condSetFamilyEntropy_dynPartition_le {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P Q : Finset (Set X)}
    (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q) (n : ℕ) :
    condSetFamilyEntropy μ (dynPartition T P n) (dynPartition T Q n) ≤
      (n : ℝ) * condSetFamilyEntropy μ P Q := by
  induction n with
  | zero => simp [condSetFamilyEntropy_singleton_univ_right]
  | succ n ih =>
    have hPn := hP.dynPartition hT.measurable n; have hQn := hQ.dynPartition hT.measurable n
    have hTPn := hPn.partitionPreimage hT.measurable
    have hQsucc := hQ.partitionJoin (hQn.partitionPreimage hT.measurable)
    rw [dynPartition_succ, dynPartition_succ]
    have h2 := (condSetFamilyEntropy_anti_right μ hTPn (hQn.partitionPreimage hT.measurable) hQsucc
      (isPartitionRefinement_partitionJoin_right Q _)).trans_eq
      (condSetFamilyEntropy_preimage hT hPn hQn)
    linarith [condSetFamilyEntropy_join_left_le μ hP hTPn hQsucc,
      condSetFamilyEntropy_anti_right μ hP hQ hQsucc (isPartitionRefinement_partitionJoin_left Q _),
      show ((n + 1 : ℕ) : ℝ) * condSetFamilyEntropy μ P Q =
        condSetFamilyEntropy μ P Q + (n : ℝ) * condSetFamilyEntropy μ P Q by push_cast; ring]

/-- **Conditional-entropy Lipschitz bound**: `h_μ(T, P) ≤ h_μ(T, Q) + H_μ(P | Q)`. -/
theorem dynPartitionEntropy_le_add_condSetFamilyEntropy {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P Q : Finset (Set X)}
    (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q) :
    dynPartitionEntropy μ T P ≤ dynPartitionEntropy μ T Q + condSetFamilyEntropy μ P Q := by
  have hlim := (tendsto_setFamilyEntropy_dynPartition_div hT hQ).add_const
    (condSetFamilyEntropy μ P Q)
  refine ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hPn := hP.dynPartition hT.measurable n; have hQn := hQ.dynPartition hT.measurable n
  have hstep : setFamilyEntropy μ (dynPartition T P n) ≤
      setFamilyEntropy μ (dynPartition T Q n) + (n : ℝ) * condSetFamilyEntropy μ P Q := by
    have hmono := setFamilyEntropy_mono_of_isPartitionRefinement μ (hPn.partitionJoin hQn) hPn
      (isPartitionRefinement_partitionJoin_left _ _)
    rw [setFamilyEntropy_join μ hPn hQn] at hmono
    linarith [condSetFamilyEntropy_dynPartition_le hT hP hQ n]
  refine (dynPartitionEntropy_le_div μ T P hn).trans ((div_le_div_of_nonneg_right hstep
    hn_pos.le).trans_eq ?_)
  rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne']

/-- **Refinement monotonicity**: if `P` refines `Q`, then `h_μ(T, Q) ≤ h_μ(T, P)`. -/
theorem dynPartitionEntropy_mono_of_isPartitionRefinement {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P Q : Finset (Set X)}
    (hP : IsMeasurablePartition P) (hQ : IsMeasurablePartition Q)
    (href : IsPartitionRefinement P Q) : dynPartitionEntropy μ T Q ≤ dynPartitionEntropy μ T P := by
  simpa only [condSetFamilyEntropy_eq_zero_of_isPartitionRefinement μ hQ href, add_zero] using
    dynPartitionEntropy_le_add_condSetFamilyEntropy hT hQ hP

/-- **Iterate power identity**: for `k ≥ 1`, `h_μ(T^[k], P_T^(k)) = k * h_μ(T, P)`. -/
theorem dynPartitionEntropy_iterate_dynPartition {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} (hT : MeasurePreserving T μ μ) {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) {k : ℕ} (hk : 1 ≤ k) :
    dynPartitionEntropy μ (T^[k]) (dynPartition T P k) = (k : ℝ) * dynPartitionEntropy μ T P := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hk)
  have hlim1 := tendsto_setFamilyEntropy_dynPartition_div (hT.iterate k)
    (hP.dynPartition hT.measurable k)
  have hmul_atTop : Tendsto (fun m : ℕ ↦ k * m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_left m hk) tendsto_id
  have hlim2 := ((tendsto_setFamilyEntropy_dynPartition_div hT hP).comp hmul_atTop).const_mul
    (k : ℝ)
  have hev : (fun m : ℕ ↦ setFamilyEntropy μ (dynPartition (T^[k]) (dynPartition T P k) m) /
        (m : ℝ)) =ᶠ[atTop] fun m : ℕ ↦
      (k : ℝ) * (setFamilyEntropy μ (dynPartition T P (k * m)) / ((k * m : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with m _
    rw [dynPartition_iterate, Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hk_ne]
  exact tendsto_nhds_unique hlim1 (hlim2.congr' hev.symm)

private lemma dynPartition_id_subset_insert_empty {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) : ∀ {n : ℕ}, 1 ≤ n → (∀ A ∈ P, A ∈ dynPartition id P n) ∧
      ∀ C ∈ dynPartition id P n, C ∈ P ∨ C = ∅ := by
  intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => rw [Nat.add_zero, dynPartition_one]; exact ⟨fun A hA ↦ hA, fun C hC ↦ Or.inl hC⟩
  | succ m ih =>
    obtain ⟨hmem, hsub⟩ := ih le_add_self; refine ⟨fun A hA ↦ ?_, fun C hC ↦ ?_⟩
    · rw [Nat.add_succ, dynPartition_succ, partitionPreimage_id]
      exact mem_partitionJoin.mpr ⟨A, hA, A, hmem A hA, inter_self A⟩
    · rw [Nat.add_succ, dynPartition_succ, partitionPreimage_id, mem_partitionJoin] at hC
      obtain ⟨A, hA, B, hB, rfl⟩ := hC
      rcases hsub B hB with hBP | rfl
      · by_cases hAB : A = B
        · rw [hAB, inter_self]; exact Or.inl hBP
        · exact Or.inr (disjoint_iff_inter_eq_empty.mp (hP.pairwiseDisjoint hA hBP hAB))
      · exact Or.inr (inter_empty A)

private lemma setFamilyEntropy_dynPartition_id (μ : Measure X) {P : Finset (Set X)}
    (hP : IsMeasurablePartition P) {n : ℕ} (hn : 1 ≤ n) :
    setFamilyEntropy μ (dynPartition id P n) = setFamilyEntropy μ P := by
  classical
  obtain ⟨hmem, hsub⟩ := dynPartition_id_subset_insert_empty hP hn
  have hsub_sum (Q : Finset (Set X)) (hm : ∀ A ∈ P, A ∈ Q) (hs : ∀ C ∈ Q, C ∈ P ∨ C = ∅) :
      setFamilyEntropy μ Q = ∑ A ∈ insert (∅ : Set X) P, Real.negMulLog (μ.real A) :=
    Finset.sum_subset (fun C hC ↦ (hs C hC).elim Finset.mem_insert_of_mem
        fun h0 ↦ h0 ▸ Finset.mem_insert_self _ _)
      fun C hC hnot ↦ (Finset.mem_insert.mp hC).elim (fun h0 ↦ by simp [h0])
        fun hCP ↦ absurd (hm C hCP) hnot
  exact (hsub_sum _ hmem hsub).trans (hsub_sum P (fun _ h ↦ h) fun _ h ↦ Or.inl h).symm

/-- The Kolmogorov–Sinai entropy of the identity map vanishes for every measure `μ`. -/
@[simp] theorem ksEntropy_id (μ : Measure X) : ksEntropy μ (id : X → X) = 0 := by
  rw [← nonpos_iff_eq_zero, ksEntropy_le_iff]; intro P hP
  rw [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  have heq_img : ((fun n : ℕ ↦ setFamilyEntropy μ (dynPartition id P n) / (n : ℝ)) '' Set.Ici 1) =
      (fun n : ℕ ↦ setFamilyEntropy μ P / (n : ℝ)) '' Set.Ici 1 :=
    Set.image_congr fun n hn ↦ by rw [setFamilyEntropy_dynPartition_id μ hP hn]
  rw [dynPartitionEntropy_def, heq_img]
  by_cases hc : setFamilyEntropy μ P ≤ 0
  · have hbdd : BddBelow ((fun n : ℕ ↦ setFamilyEntropy μ P / (n : ℝ)) '' Set.Ici 1) := by
      refine ⟨setFamilyEntropy μ P, ?_⟩; rintro _ ⟨n, hn, rfl⟩
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      exact (le_div_iff₀ (zero_lt_one.trans_le hn1)).mpr (by nlinarith)
    exact (csInf_le hbdd ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩).trans (by simpa using hc)
  · push Not at hc
    have hbdd : BddBelow ((fun n : ℕ ↦ setFamilyEntropy μ P / (n : ℝ)) '' Set.Ici 1) :=
      ⟨0, by rintro _ ⟨n, -, rfl⟩; exact div_nonneg hc.le (Nat.cast_nonneg n)⟩
    have hlim : Tendsto (fun n : ℕ ↦ setFamilyEntropy μ P / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono fun n hn ↦ csInf_le hbdd ⟨n, hn, rfl⟩)

/-- **Iterate power law for Kolmogorov–Sinai entropy**: `h_μ(T^[k]) = k * h_μ(T)` (`k : ℕ`). -/
theorem ksEntropy_iterate {μ : Measure X} [IsProbabilityMeasure μ] {T : X → X}
    (hT : MeasurePreserving T μ μ) (k : ℕ) : ksEntropy μ (T^[k]) = (k : ℝ≥0∞) * ksEntropy μ T := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine le_antisymm (ksEntropy_le_iff.mpr fun Q hQ ↦ ?_) ?_
    · have hmono := dynPartitionEntropy_mono_of_isPartitionRefinement (hT.iterate k)
        (hQ.dynPartition hT.measurable k) hQ (dynPartition_refines_of_one_le T Q hk)
      rw [dynPartitionEntropy_iterate_dynPartition hT hQ hk] at hmono
      refine (ENNReal.ofReal_le_ofReal hmono).trans ?_
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
      exact mul_le_mul_right (le_ksEntropy_of_isMeasurablePartition hQ) _
    · rw [ksEntropy_def, ENNReal.mul_iSup]; refine iSup_le fun P ↦ ?_
      rw [ENNReal.mul_iSup]; refine iSup_le fun hP ↦ ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
        ← dynPartitionEntropy_iterate_dynPartition hT hP hk]
      exact le_ksEntropy_of_isMeasurablePartition (hP.dynPartition hT.measurable k)

/-- Pullback invariance of `dynPartitionEntropy` along a measure-preserving conjugacy `e`. -/
theorem dynPartitionEntropy_preimage_equiv {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (hconj : Semiconj e T S) (Q : Finset (Set Y)) :
    dynPartitionEntropy μ T (partitionPreimage e Q) = dynPartitionEntropy ν S Q := by
  have hstep (n : ℕ) : setFamilyEntropy μ (dynPartition T (partitionPreimage e Q) n) =
      setFamilyEntropy ν (dynPartition S Q n) := by
    classical
    rw [dynPartition_preimage_semiconj hconj Q n, setFamilyEntropy_def, partitionPreimage_eq_image,
      Finset.sum_image (fun A _ B _ hAB ↦ e.surjective.preimage_injective hAB),
      setFamilyEntropy_def]
    exact Finset.sum_congr rfl fun A _ ↦ by simp only [measureReal_def, he.measure_preimage_equiv A]
  simp only [dynPartitionEntropy_def, hstep]

private lemma ksEntropy_le_of_equiv {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (hconj : Semiconj e T S) :
    ksEntropy ν S ≤ ksEntropy μ T := by
  refine ksEntropy_le_iff.mpr fun Q hQ ↦ ?_
  rw [← dynPartitionEntropy_preimage_equiv e he hconj Q]
  exact le_ksEntropy_of_isMeasurablePartition (hQ.partitionPreimage e.measurable)

/-- **Measurable conjugacy invariance**: `ksEntropy μ T = ksEntropy ν S` along `e : X ≃ᵐ Y`. -/
theorem ksEntropy_congr {μ : Measure X} {ν : Measure Y} {T : X → X} {S : Y → Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) (hconj : Semiconj e T S) :
    ksEntropy μ T = ksEntropy ν S := by
  have hconj_symm : Semiconj e.symm S T := fun y ↦ by
    simpa only [e.apply_symm_apply, e.symm_apply_apply] using
      congrArg e.symm (hconj (e.symm y)).symm
  exact le_antisymm (ksEntropy_le_of_equiv e.symm (he.symm e) hconj_symm)
    (ksEntropy_le_of_equiv e he hconj)
end DynamicalEntropy
/-! ### 5. Deterministic periodic rigidity vs. Bernoulli shift witnesses -/

section Witnesses
open TauCeti.Probability

/-- **Periodic zero-entropy rigidity**: if `T^[m] = id` (`m ≥ 1`), then `ksEntropy μ T = 0`. -/
theorem ksEntropy_eq_zero_of_iterate_eq_id {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : X → X} (hT : MeasurePreserving T μ μ) {m : ℕ} (hm : 1 ≤ m)
    (hiter : T^[m] = id) : ksEntropy μ T = 0 := by
  have hpow := ksEntropy_iterate hT m
  rw [hiter, ksEntropy_id, eq_comm, mul_eq_zero] at hpow
  exact hpow.resolve_left (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hm))

/-- The time-zero coordinate partition `P₀ := {{x : ℕ → α | x 0 = a} | a ∈ α}` of `ℕ → α`. -/
noncomputable def coordZeroPartition (α : Type*) [Fintype α] : Finset (Set (ℕ → α)) :=
  @Finset.image _ _ (Classical.decEq (Set (ℕ → α)))
    (fun a : α ↦ {x : ℕ → α | x 0 = a}) Finset.univ

/-- Definitional unfolding of `coordZeroPartition`. -/
lemma coordZeroPartition_def (α : Type*) [Fintype α] :
    coordZeroPartition α = @Finset.image _ _ (Classical.decEq (Set (ℕ → α)))
      (fun a : α ↦ {x : ℕ → α | x 0 = a}) Finset.univ := rfl

/-- Membership characterization for `coordZeroPartition α`. -/
@[simp, grind =] lemma mem_coordZeroPartition {α : Type*} [Fintype α] {C : Set (ℕ → α)} :
    C ∈ coordZeroPartition α ↔ ∃ a : α, {x : ℕ → α | x 0 = a} = C := by
  simp only [coordZeroPartition, @Finset.mem_image _ _ (Classical.decEq (Set (ℕ → α))),
    Finset.mem_univ, true_and]

/-- For finite `α` with measurable singletons, `coordZeroPartition α` partitions `ℕ → α`. -/
theorem isMeasurablePartition_coordZeroPartition (α : Type*) [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] : IsMeasurablePartition (coordZeroPartition α) := by
  refine ⟨fun C hC ↦ ?_, fun C₁ hC₁ C₂ hC₂ hne ↦ ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := mem_coordZeroPartition.mp hC
    exact (measurableSet_singleton a).preimage (measurable_pi_apply 0)
  · obtain ⟨a₁, rfl⟩ := mem_coordZeroPartition.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨a₂, rfl⟩ := mem_coordZeroPartition.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    exact fun x hx₁ hx₂ ↦ hne (by rw [← hx₁, ← hx₂])
  · ext x; simp only [mem_iUnion, exists_prop, mem_univ, iff_true, mem_coordZeroPartition]
    exact ⟨{y | y 0 = x 0}, ⟨x 0, rfl⟩, rfl⟩

/-- The one-sided shift `shift α` preserves `Measure.infinitePi fun _ ↦ ν`. -/
theorem measurePreserving_shift_infinitePi_const {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] : MeasurePreserving (shift α)
      (Measure.infinitePi fun _ : ℕ ↦ ν) (Measure.infinitePi fun _ : ℕ ↦ ν) := by
  refine ⟨measurable_shift, Measure.eq_infinitePi (fun _ : ℕ ↦ ν) fun s t ht ↦ ?_⟩
  rw [Measure.map_apply measurable_shift
    (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi)]
  have hpre : (shift α) ⁻¹' Set.pi s t = Set.pi (s.map ⟨(· + 1), add_left_injective 1⟩)
        (fun j ↦ if j = 0 then Set.univ else t (j - 1)) := by
    ext x; simp [shift_apply]
  rw [hpre, Measure.infinitePi_pi _ (fun j hj ↦ by
      split_ifs with h0
      · exact .univ
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        simpa using ht i hi),
    Finset.prod_map]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private def wordCylinder {α : Type*} {n : ℕ} (w : Fin n → α) : Set (ℕ → α) :=
  {x : ℕ → α | ∀ k : Fin n, x k = w k}

private lemma wordCylinder_injective {α : Type*} [Nonempty α] (n : ℕ) :
    Function.Injective (wordCylinder (α := α) (n := n)) := by
  intro w₁ w₂ heq
  let x : ℕ → α := fun k ↦ if hk : k < n then w₁ ⟨k, hk⟩ else Classical.arbitrary α
  have hx₁ : x ∈ wordCylinder w₁ := fun k ↦ by simp [x, k.isLt]
  have hx₂ : x ∈ wordCylinder w₂ := heq ▸ hx₁
  funext k; simpa [x, k.isLt] using hx₂ k

private lemma inter_shift_wordCylinder {α : Type*} {n : ℕ} (a : α) (v : Fin n → α) :
    {x : ℕ → α | x 0 = a} ∩ shift α ⁻¹' wordCylinder v =
      wordCylinder (Fin.cons a v : Fin (n + 1) → α) := by
  ext x
  change (x 0 = a ∧ ∀ k : Fin n, x (k + 1) = v k) ↔
    ∀ k : Fin (n + 1), x k = (Fin.cons a v : Fin (n + 1) → α) k
  exact ⟨fun ⟨hx0, hxv⟩ k ↦ Fin.cases hx0 (fun j ↦ hxv j) k, fun hxw ↦ ⟨hxw 0, fun j ↦ hxw j.succ⟩⟩

private lemma dynPartition_shift_coordZeroPartition (α : Type*) [Fintype α]
    [DecidableEq (Set (ℕ → α))] (n : ℕ) : dynPartition (shift α) (coordZeroPartition α) n =
      (Finset.univ : Finset (Fin n → α)).image wordCylinder := by
  induction n with
  | zero =>
    ext C; simp only [dynPartition_zero, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ ⟨Fin.elim0, by ext x; simp [h, wordCylinder]⟩,
      fun ⟨w, hw⟩ ↦ by subst hw; ext x; simp [wordCylinder]⟩
  | succ n ih =>
    ext C; simp only [dynPartition_succ, mem_partitionJoin, mem_coordZeroPartition,
      mem_partitionPreimage, ih, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, rfl⟩, _, ⟨_, ⟨v, rfl⟩, rfl⟩, rfl⟩
      exact ⟨Fin.cons a v, (inter_shift_wordCylinder a v).symm⟩
    · rintro ⟨w, rfl⟩
      refine ⟨{x | x 0 = w 0}, ⟨w 0, rfl⟩, shift α ⁻¹' wordCylinder (Fin.tail w),
        ⟨wordCylinder (Fin.tail w), ⟨Fin.tail w, rfl⟩, rfl⟩, ?_⟩
      rw [inter_shift_wordCylinder, Fin.cons_self_tail]

private lemma infinitePi_uniformOn_wordCylinder {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {n : ℕ} (w : Fin n → α) :
    (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α)).real
        (wordCylinder w) = ((Fintype.card α : ℝ)⁻¹) ^ n := by
  have hpi : wordCylinder w =
      Set.pi (Finset.range n) (fun k ↦ if hk : k < n then {w ⟨k, hk⟩} else Set.univ) := by
    ext x; simp only [wordCylinder, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by simp [hk, h ⟨k, hk⟩], fun h k ↦ by simpa [k.isLt] using h k.val k.isLt⟩
  have hmeas : ∀ k ∈ Finset.range n,
      MeasurableSet (if hk : k < n then ({w ⟨k, hk⟩} : Set α) else Set.univ) := fun k hk ↦ by
    simp only [Finset.mem_range.mp hk, ↓reduceDIte]; exact measurableSet_singleton _
  have hval : (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α))
      (wordCylinder w) = ((Fintype.card α : ℝ≥0∞)⁻¹) ^ n := by
    rw [hpi, Measure.infinitePi_pi _ hmeas]
    have hcongr : ∀ k ∈ Finset.range n, uniformOn (Set.univ : Set α)
          (if hk : k < n then {w ⟨k, hk⟩} else Set.univ) = (Fintype.card α : ℝ≥0∞)⁻¹ := by
      intro k hk; simp only [Finset.mem_range.mp hk, ↓reduceDIte]
      rw [uniformOn_univ, Measure.count_singleton, ENNReal.div_eq_inv_mul, mul_one]
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const, Finset.card_range]
  rw [measureReal_def, hval, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Under uniform i.i.d. measure on `ℕ → α`, `H(P₀^(n)) = n * log (Fintype.card α)`. -/
theorem setFamilyEntropy_dynPartition_uniform_eq_mul_log_card (α : Type*) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (n : ℕ) : setFamilyEntropy
        (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set α))
        (dynPartition (shift α) (coordZeroPartition α) n) =
      (n : ℝ) * Real.log (Fintype.card α) := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : (Fintype.card α : ℝ) ^ n * ((Fintype.card α : ℝ)⁻¹) ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hcard_pos.ne', one_pow]
  rw [setFamilyEntropy_def, dynPartition_shift_coordZeroPartition α n,
    Finset.sum_image fun w₁ _ w₂ _ h ↦ wordCylinder_injective n h]
  simp_rw [infinitePi_uniformOn_wordCylinder]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow]
  dsimp only [Real.negMulLog_def]; rw [Real.log_pow, Real.log_inv]
  linear_combination ((n : ℝ) * Real.log (Fintype.card α)) * hpow

/-- Exact `n * log 2` entropy formula for the `n`-step fair Bernoulli partition on `ℕ → Bool`. -/
theorem setFamilyEntropy_dynPartition_bernoulli_eq_mul_log_two (n : ℕ) :
    setFamilyEntropy (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
      (dynPartition (shift Bool) (coordZeroPartition Bool) n) = (n : ℝ) * Real.log 2 := by
  simpa using setFamilyEntropy_dynPartition_uniform_eq_mul_log_card Bool n

/-- The fair one-sided Bernoulli shift on `ℕ → Bool` has partition entropy rate `log 2`. -/
theorem dynPartitionEntropy_bernoulli_eq_log_two :
    dynPartitionEntropy (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
      (shift Bool) (coordZeroPartition Bool) = Real.log 2 := by
  rw [dynPartitionEntropy_def, show ((fun n : ℕ ↦ setFamilyEntropy
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool))
      (dynPartition (shift Bool) (coordZeroPartition Bool) n) / (n : ℝ)) '' Set.Ici 1) =
    {Real.log 2} by
      ext r; simp only [Set.mem_image, Set.mem_Ici, Set.mem_singleton_iff,
        setFamilyEntropy_dynPartition_bernoulli_eq_mul_log_two]
      exact ⟨fun ⟨n, hn, h⟩ ↦ h ▸ mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        fun hr ↦ ⟨1, le_rfl, by simp [hr]⟩⟩, csInf_singleton]

/-- Lower bound `ENNReal.ofReal (Real.log 2) ≤ ksEntropy` for the fair Bernoulli shift. -/
theorem log_two_le_ksEntropy_bernoulli : ENNReal.ofReal (Real.log 2) ≤
      ksEntropy (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) (shift Bool) := by
  rw [← dynPartitionEntropy_bernoulli_eq_log_two]
  exact le_ksEntropy_of_isMeasurablePartition (isMeasurablePartition_coordZeroPartition Bool)

/-- Strictly positive Kolmogorov–Sinai entropy `0 < ksEntropy` of the fair Bernoulli shift. -/
theorem ksEntropy_bernoulli_pos : 0 < ksEntropy
        (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool)) (shift Bool) :=
  (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).trans_le log_two_le_ksEntropy_bernoulli

/-- Separation witness on `ℕ → Bool` exhibiting both `ksEntropy = 0` and `0 < ksEntropy`. -/
theorem exists_ksEntropy_eq_zero_and_pos :
    ∃ (μ : Measure (ℕ → Bool)) (T₀ T₁ : (ℕ → Bool) → (ℕ → Bool)),
      Nontrivial (ℕ → Bool) ∧ IsProbabilityMeasure μ ∧
        MeasurePreserving T₀ μ μ ∧ MeasurePreserving T₁ μ μ ∧
        ksEntropy μ T₀ = 0 ∧ 0 < ksEntropy μ T₁ :=
  ⟨Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set Bool),
    id, shift Bool, inferInstance, inferInstance,
    MeasurePreserving.id _, measurePreserving_shift_infinitePi_const _,
    ksEntropy_id _, ksEntropy_bernoulli_pos⟩
end Witnesses
end MeasureTheory

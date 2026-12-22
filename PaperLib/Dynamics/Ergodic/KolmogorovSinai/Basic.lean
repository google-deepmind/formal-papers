module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Subadditive
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Algebra.BigOperators.Field
import Mathlib.MeasureTheory.Measure.MeasuredSets
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Measurable Partition Entropy and Kolmogorov–Sinai Dynamical Entropy

Finite-partition pullbacks, forward dynamical refinements, Shannon and conditional partition
entropy, Fekete convergence, Kolmogorov–Sinai metric entropy, conjugacy invariance, Abramov's
forward power law, and Sinai's one-sided generator theorem.

## Main declarations
- `Finpartition.preimage`, `Finpartition.dynamicalRefinement`: partition pullbacks and `n`-step
  forward dynamical refinements.
- `MeasureTheory.partitionEntropy`, `MeasureTheory.condPartitionEntropy`,
  `MeasureTheory.dynamicalPartitionEntropy`, `MeasureTheory.kolmogorovSinaiEntropy`.
- `MeasureTheory.partitionEntropy_le_log_card`, `MeasureTheory.condPartitionEntropy_mono_right`,
  `MeasureTheory.condPartitionEntropy_inf_le_add`,
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_congr_equiv`.
- `MeasureTheory.MeasurePreserving.tendsto_partitionEntropy_div`,
  `MeasureTheory.IsOneSidedGenerator`,
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_iterate`,
  `MeasureTheory.MeasurePreserving.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator`.

## References

* Émilie Charlier, Célia Cisternino, Karma Dajani, *Dynamical behavior of alternate base
  expansions*, arXiv:2102.08627 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section
open Filter Finset Function
open scoped ENNReal MeasureTheory Topology symmDiff

private lemma sum_erase_empty_image {α X M : Type*} [AddCommMonoid M] (s : Finset α)
    (φ : α → Set X) (hdisj : (s : Set α).PairwiseDisjoint φ) (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (s.image φ).erase ∅, g B = ∑ a ∈ s, g (φ a) := by
  classical
  have heq : (s.image φ).erase ∅ = (s.filter fun a ↦ φ a ≠ ∅).image φ := by
    ext B; simp only [mem_erase, Finset.mem_image, mem_filter]
    exact ⟨fun ⟨hB, a, ha, h⟩ ↦ ⟨a, ⟨ha, h ▸ hB⟩, h⟩, fun ⟨a, ⟨ha, hne⟩, h⟩ ↦ ⟨h ▸ hne, a, ha, h⟩⟩
  have hinj : Set.InjOn φ ↑(s.filter fun a ↦ φ a ≠ ∅) := fun a₁ h₁ a₂ h₂ h12 ↦ by
    simp only [mem_coe, mem_filter] at h₁ h₂; by_contra hne
    have hd : Disjoint (φ a₁) (φ a₂) := hdisj h₁.1 h₂.1 hne
    exact h₁.2 (Set.bot_eq_empty ▸ disjoint_self.mp (h12 ▸ hd))
  rw [heq, sum_image hinj, ← sum_filter_add_sum_filter_not s (fun a ↦ φ a ≠ ∅),
    sum_eq_zero (s := s.filter fun a ↦ ¬φ a ≠ ∅) fun a ha ↦ by
      rw [Classical.not_not.mp (mem_filter.mp ha).2, hg], add_zero]

namespace Finpartition
section Preimage
variable {X Y Z : Type*} (P Q : Finpartition (Set.univ : Set Y)) (f : X → Y)
/-- Preimages of the parts of a finite partition of `Set.univ` are supremum-independent. -/
theorem supIndep_image_preimage : (P.parts.image fun A ↦ f ⁻¹' A).SupIndep id := by
  refine supIndep_iff_pairwiseDisjoint.mpr fun s hs t ht hst ↦ ?_
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (mem_coe.mp hs)
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp (mem_coe.mp ht)
  exact (P.disjoint hA hB fun hAB ↦ hst (by rw [hAB])).preimage f

/-- Pullback of a finite partition of `Set.univ` along `f : X → Y`. -/
noncomputable def preimage : Finpartition (Set.univ : Set X) := ofErase (P.parts.image (f ⁻¹' ·))
  (P.supIndep_image_preimage f) ((sup_image _ _ _).trans (P.sup_parts_apply (fun _ _ ↦ rfl) rfl))

/-- Definitional equality unfolding `Finpartition.preimage`. -/
lemma preimage_def : P.preimage f = ofErase (P.parts.image (f ⁻¹' ·)) (P.supIndep_image_preimage f)
    ((sup_image _ _ _).trans (P.sup_parts_apply (fun _ _ ↦ rfl) rfl)) := rfl

/-- The parts of `P.preimage f` are the nonempty preimages of the parts of `P`. -/
@[simp, grind =]
lemma parts_preimage : (P.preimage f).parts = (P.parts.image fun A ↦ f ⁻¹' A).erase ∅ := rfl

/-- Membership characterization for parts of `P.preimage f`. -/
lemma mem_parts_preimage_iff {P : Finpartition (Set.univ : Set Y)} {f : X → Y} {B : Set X} :
    B ∈ (P.preimage f).parts ↔ B ≠ ∅ ∧ ∃ A ∈ P.parts, f ⁻¹' A = B := by
  rw [parts_preimage, mem_erase, Finset.mem_image]

/-- Every part of the pullback of a measurable partition along a measurable map is measurable. -/
theorem measurableSet_of_mem_preimage [MeasurableSpace X] [MeasurableSpace Y]
    {P : Finpartition (Set.univ : Set Y)} (hP : ∀ A ∈ P.parts, MeasurableSet A) {f : X → Y}
    (hf : Measurable f) {B : Set X} (hB : B ∈ (P.preimage f).parts) : MeasurableSet B :=
  let ⟨_, A, hA, hAB⟩ := mem_parts_preimage_iff.mp hB; hAB ▸ hf (hP A hA)

/-- Pulling back a finite partition along the identity map leaves it unchanged. -/
@[simp] lemma preimage_id (P : Finpartition (Set.univ : Set X)) : P.preimage id = P := by
  ext A; simp only [mem_parts_preimage_iff, Set.preimage_id_eq, id_eq, exists_eq_right]
  exact ⟨And.right, fun hA ↦ ⟨P.ne_bot hA, hA⟩⟩

/-- Contravariant composition law `(g ∘ f)⁻¹ P = f⁻¹ (g⁻¹ P)` for partition pullbacks. -/
theorem preimage_comp (P : Finpartition (Set.univ : Set Z)) (g : Y → Z) (f : X → Y) :
    P.preimage (g ∘ f) = (P.preimage g).preimage f := by
  ext C; simp only [mem_parts_preimage_iff, Set.preimage_comp]
  exact ⟨fun ⟨hC, A, hA, h⟩ ↦ ⟨hC, g ⁻¹' A, ⟨fun he ↦ hC (by simp [← h, he]), A, hA, rfl⟩, h⟩,
    fun ⟨hC, _, ⟨_, A, hA, rfl⟩, h⟩ ↦ ⟨hC, A, hA, h⟩⟩

/-- Pulling back the indiscrete top partition along any map yields the indiscrete top partition. -/
@[simp] lemma preimage_top : (⊤ : Finpartition (Set.univ : Set Y)).preimage f = ⊤ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have huniv : (Set.univ : Set X) = ⊥ := Set.eq_empty_of_isEmpty Set.univ
    exact (@Subsingleton.elim _ (huniv ▸ inferInstance)) _ _
  · obtain ⟨x₀⟩ := hX; have hY : (Set.univ : Set Y) ≠ ⊥ :=
      Set.ne_empty_iff_nonempty.mpr ⟨f x₀, Set.mem_univ _⟩
    have hX' : (Set.univ : Set X) ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨x₀, Set.mem_univ _⟩
    ext B; rw [parts_preimage, parts_top hY, parts_top hX', Finset.image_singleton,
      Set.preimage_univ, erase_eq_of_notMem (notMem_singleton.mpr (by simpa using hX'.symm))]

/-- Partition pullback commutes with common refinement `⊓`. -/
theorem preimage_inf : (P ⊓ Q).preimage f = P.preimage f ⊓ Q.preimage f := by
  ext C; simp only [mem_parts_preimage_iff, parts_inf, mem_erase, Set.bot_eq_empty,
    Finset.mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨hC, _, ⟨_, A, B, ⟨hA, hB⟩, hAB⟩, h⟩ ↦ by
      subst hAB; exact ⟨hC, f ⁻¹' A, f ⁻¹' B, ⟨⟨fun he ↦ hC (by simp [← h, he]), A, hA, rfl⟩,
        ⟨fun he ↦ hC (by simp [← h, he]), B, hB, rfl⟩⟩, (h.symm.trans Set.preimage_inter).symm⟩,
    fun ⟨hC, _, _, ⟨⟨_, A, hA, rfl⟩, ⟨_, B, hB, rfl⟩⟩, h⟩ ↦
      ⟨hC, A ∩ B, ⟨fun he ↦ hC (by simp [← h, ← Set.preimage_inter, he]), A, B, ⟨hA, hB⟩, rfl⟩,
        Set.preimage_inter.trans h⟩⟩

/-- Partition pullback preserves the refinement order. -/
@[gcongr] theorem preimage_mono {P Q : Finpartition (Set.univ : Set Y)} (hPQ : P ≤ Q) (f : X → Y) :
    P.preimage f ≤ Q.preimage f := fun _ hB ↦ by
  obtain ⟨hBne, A, hA, rfl⟩ := mem_parts_preimage_iff.mp hB; obtain ⟨C, hC, hAC⟩ := hPQ hA
  exact ⟨f ⁻¹' C, mem_parts_preimage_iff.mpr ⟨Set.ne_empty_iff_nonempty.mpr
    ((Set.ne_empty_iff_nonempty.mp hBne).mono (Set.preimage_mono hAC)), C, hC, rfl⟩,
    Set.preimage_mono hAC⟩

private lemma sum_parts_preimage {M : Type*} [AddCommMonoid M] (g : Set X → M) (hg : g ∅ = 0) :
    ∑ B ∈ (P.preimage f).parts, g B = ∑ A ∈ P.parts, g (f ⁻¹' A) :=
  sum_erase_empty_image P.parts (f ⁻¹' ·)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).preimage f) g hg

private lemma sum_parts_inf {M : Type*} [AddCommMonoid M] (P Q : Finpartition (Set.univ : Set X))
    (g : Set X → M) (hg : g ∅ = 0) : ∑ C ∈ (P ⊓ Q).parts, g C =
      ∑ A ∈ P.parts, ∑ B ∈ Q.parts, g (A ∩ B) := by
  rw [parts_inf, Set.bot_eq_empty, sum_erase_empty_image (P.parts ×ˢ Q.parts)
    (fun bc ↦ bc.1 ∩ bc.2) (fun bc₁ h₁ bc₂ h₂ hne ↦ ?_) g hg, ← sum_product']
  rcases ne_or_eq bc₁.1 bc₂.1 with h1 | h1
  · exact (P.disjoint (mem_product.mp h₁).1 (mem_product.mp h₂).1 h1).mono
      Set.inter_subset_left Set.inter_subset_left
  · exact (Q.disjoint (mem_product.mp h₁).2 (mem_product.mp h₂).2
      fun h2 ↦ hne (Prod.ext h1 h2)).mono Set.inter_subset_right Set.inter_subset_right
end Preimage
section DynamicalRefinement
variable {X Y : Type*} (P : Finpartition (Set.univ : Set X)) (T : X → X)
/-- The `n`-step forward dynamical refinement `P_T^{(n)} = ⨅_{j < n} T^{-j} P` under `T : X → X`. -/
noncomputable def dynamicalRefinement : ℕ → Finpartition (Set.univ : Set X)
  | 0 => ⊤
  | n + 1 => P ⊓ (dynamicalRefinement n).preimage T

/-- The `0`-step dynamical refinement of any partition is the indiscrete top partition `⊤`. -/
@[simp, grind =] lemma dynamicalRefinement_zero : P.dynamicalRefinement T 0 = ⊤ := rfl

/-- Recursive step for `Finpartition.dynamicalRefinement`:
`P_T^{(n + 1)} = P ⊓ (P_T^{(n)}).preimage T`. -/
@[simp, grind =] lemma dynamicalRefinement_succ (n : ℕ) :
    P.dynamicalRefinement T (n + 1) = P ⊓ (P.dynamicalRefinement T n).preimage T := rfl

/-- The `1`-step dynamical refinement of a partition `P` is `P` itself. -/
lemma dynamicalRefinement_one : P.dynamicalRefinement T 1 = P := by
  rw [dynamicalRefinement_succ, dynamicalRefinement_zero, preimage_top, inf_top_eq]

/-- Addition identity `P_T^{(m + n)} = P_T^{(m)} ⊓ (P_T^{(n)}).preimage (T^[m])`. -/
theorem dynamicalRefinement_add (m n : ℕ) : P.dynamicalRefinement T (m + n) =
    P.dynamicalRefinement T m ⊓ (P.dynamicalRefinement T n).preimage (T^[m]) := by induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, dynamicalRefinement_succ, ih, preimage_inf, ← inf_assoc,
      ← dynamicalRefinement_succ, ← preimage_comp, ← Function.iterate_succ]

private lemma dynamicalRefinement_succ' (n : ℕ) :
    P.dynamicalRefinement T (n + 1) = P.dynamicalRefinement T n ⊓ P.preimage (T^[n]) := by
  rw [dynamicalRefinement_add, dynamicalRefinement_one]

private lemma dynamicalRefinement_antitone : Antitone (P.dynamicalRefinement T) :=
  antitone_nat_of_succ_le fun n ↦ by rw [dynamicalRefinement_succ']; exact inf_le_left

private lemma dynamicalRefinement_le_preimage_iterate {j n : ℕ} (hjn : j < n) :
    P.dynamicalRefinement T n ≤ P.preimage (T^[j]) :=
  (P.dynamicalRefinement_antitone T (Nat.succ_le_of_lt hjn)).trans
    (by rw [dynamicalRefinement_succ']; exact inf_le_right)

/-- Every part of `P.dynamicalRefinement T n` is measurable whenever `P` and `T` are measurable. -/
theorem measurableSet_of_mem_dynamicalRefinement [MeasurableSpace X]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) {T : X → X}
    (hT : Measurable T) (n : ℕ) {B : Set X} (hB : B ∈ (P.dynamicalRefinement T n).parts) :
    MeasurableSet B := by induction n generalizing B with
  | zero => exact (mem_singleton.mp (parts_top_subset Set.univ hB)) ▸ .univ
  | succ n ih =>
    exact measurableSet_of_mem_inf hP (fun _ ↦ measurableSet_of_mem_preimage (fun _ ↦ ih) hT) hB

/-- Under `id`, every positive-step dynamical refinement of `P` equals `P`. -/
theorem dynamicalRefinement_id {n : ℕ} (hn : 1 ≤ n) : P.dynamicalRefinement id n = P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction k with
  | zero => exact P.dynamicalRefinement_one id
  | succ k ih => rw [Nat.succ_add, dynamicalRefinement_succ, ih (Nat.le_add_left 1 k),
      preimage_id, inf_idem]

private lemma preimage_dynamicalRefinement_of_semiconj {π : X → Y} {T : X → X} {S : Y → Y}
    (hconj : Function.Semiconj π T S) (Q : Finpartition (Set.univ : Set Y)) (n : ℕ) :
    (Q.preimage π).dynamicalRefinement T n = (Q.dynamicalRefinement S n).preimage π := by
  induction n with
  | zero => simp
  | succ n ih => rw [dynamicalRefinement_succ, ih, ← preimage_comp, hconj.comp_eq, preimage_comp,
      ← preimage_inf, dynamicalRefinement_succ]

private lemma dynamicalRefinement_dynamicalRefinement {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (P.dynamicalRefinement T m).dynamicalRefinement T n = P.dynamicalRefinement T (m + n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; induction k with
  | zero => rw [dynamicalRefinement_one, Nat.add_sub_cancel]
  | succ k ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [Nat.succ_add, dynamicalRefinement_succ, ih (Nat.le_add_left 1 k), dynamicalRefinement_succ,
      inf_assoc, inf_of_le_right (preimage_mono (P.dynamicalRefinement_antitone T
        (a := m') (b := m' + 1 + (k + 1) - 1) (by omega)) T), ← dynamicalRefinement_succ]
    exact congrArg (P.dynamicalRefinement T) (by omega)

private lemma dynamicalRefinement_iterate_mul (k n : ℕ) :
    (P.dynamicalRefinement T k).dynamicalRefinement (T^[k]) n =
      P.dynamicalRefinement T (n * k) := by induction n with
  | zero => simp
  | succ n ih => rw [dynamicalRefinement_succ, ih, ← dynamicalRefinement_add, Nat.succ_mul,
      Nat.add_comm]

private lemma dynamicalRefinement_mul_le_iterate {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    P.dynamicalRefinement T (n * k) ≤ P.dynamicalRefinement (T^[k]) n := by induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Nat.add_comm, dynamicalRefinement_add, dynamicalRefinement_succ]
    exact inf_le_inf ((P.dynamicalRefinement_antitone T hk).trans_eq (P.dynamicalRefinement_one T))
      (preimage_mono ih (T^[k]))

private lemma generateFrom_parts_mono_of_le {P Q : Finpartition (Set.univ : Set X)} (hQP : Q ≤ P) :
    MeasurableSpace.generateFrom (P.parts : Set (Set X)) ≤
      MeasurableSpace.generateFrom (Q.parts : Set (Set X)) :=
  MeasurableSpace.generateFrom_le fun A hA ↦
    @measurableSet_of_mem_of_le X (MeasurableSpace.generateFrom (Q.parts : Set (Set X)))
      Set.univ P Q (fun _ hB ↦ MeasurableSpace.measurableSet_generateFrom hB) hQP A hA

private lemma le_splitPartition_of_measurableSet_generateFrom {P : Finpartition (Set.univ : Set X)}
    {A : Set X} (hA : MeasurableSet[MeasurableSpace.generateFrom (P.parts : Set (Set X))] A) :
    P ≤ splitPartition Set.univ A := by
  rw [← comap_indexedPartition_index_top] at hA; obtain ⟨S, -, rfl⟩ := hA
  rw [le_splitPartition_iff]; intro C hC
  have hidx (x : X) (hx : x ∈ C) : P.indexedPartition.index x = ⟨C, hC⟩ :=
    P.indexedPartition.mem_iff_index_eq.mp hx
  by_cases hmem : (⟨C, hC⟩ : P.parts) ∈ S
  · exact Or.inl fun x hx ↦ by simpa [hidx x hx] using hmem
  · exact Or.inr (Set.disjoint_left.mpr fun x hx ↦ by simpa [hidx x hx] using hmem)
end DynamicalRefinement
end Finpartition

namespace MeasureTheory
section Defs
variable {X : Type*} [MeasurableSpace X] (T : X → X) (μ : Measure X)
  (P Q : Finpartition (Set.univ : Set X))
/-- Shannon entropy `H_μ(P) = ∑_{A ∈ P} -μ(A) log μ(A)` of a finite partition `P` of `Set.univ`. -/
noncomputable def partitionEntropy : ℝ := ∑ A ∈ P.parts, Real.negMulLog (μ.real A)

/-- Definitional equality unfolding `MeasureTheory.partitionEntropy`. -/
lemma partitionEntropy_def : partitionEntropy μ P = ∑ A ∈ P.parts, Real.negMulLog (μ.real A) := rfl

/-- Conditional Shannon partition entropy `H_μ(P | Q) = H_μ(P ⊓ Q) - H_μ(Q)` of `P` given `Q`. -/
noncomputable def condPartitionEntropy : ℝ := partitionEntropy μ (P ⊓ Q) - partitionEntropy μ Q

/-- Definitional equality unfolding `MeasureTheory.condPartitionEntropy`. -/
lemma condPartitionEntropy_def :
    condPartitionEntropy μ P Q = partitionEntropy μ (P ⊓ Q) - partitionEntropy μ Q := rfl

/-- Dynamical partition entropy `h_μ(T, P) = inf_{n ≥ 1} H_μ(P_T^{(n)}) / n` of `T` on `P`. -/
noncomputable def dynamicalPartitionEntropy : ℝ :=
  sInf ((fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1)

/-- Definitional equality unfolding `MeasureTheory.dynamicalPartitionEntropy`. -/
lemma dynamicalPartitionEntropy_def : dynamicalPartitionEntropy T μ P = sInf
    ((fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) '' Set.Ici 1) := rfl

/-- Kolmogorov–Sinai metric entropy `h_μ(T) ∈ ℝ≥0∞` of `(X, μ, T)`. -/
noncomputable def kolmogorovSinaiEntropy (T : X → X) (μ : Measure X := by volume_tac) : ℝ≥0∞ :=
  ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
    ENNReal.ofReal (dynamicalPartitionEntropy T μ P)

/-- Definitional equality unfolding `MeasureTheory.kolmogorovSinaiEntropy`. -/
lemma kolmogorovSinaiEntropy_def : kolmogorovSinaiEntropy T μ =
    ⨆ (P : Finpartition (Set.univ : Set X)) (_ : ∀ A ∈ P.parts, MeasurableSet A),
      ENNReal.ofReal (dynamicalPartitionEntropy T μ P) := rfl
end Defs
section PartitionEntropyLaws
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X}
  {P Q R : Finpartition (Set.univ : Set X)}
private lemma univ_ne_bot_of_isProbabilityMeasure (μ : Measure X) [IsProbabilityMeasure μ] :
    (Set.univ : Set X) ≠ ⊥ := fun h ↦
  one_ne_zero ((measure_univ (μ := μ)).symm.trans (by rw [h, Set.bot_eq_empty, measure_empty]))

private lemma measureReal_le_one_of_prob [IsProbabilityMeasure μ] (A : Set X) : μ.real A ≤ 1 :=
  (measureReal_mono (μ := μ) (Set.subset_univ A)).trans_eq (by simp [Measure.real])

private lemma sum_measureReal_inter_parts [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {B : Set X} (hB : MeasurableSet B) :
    ∑ A ∈ P.parts, μ.real (A ∩ B) = μ.real B := by
  have hsup : (⋃ A ∈ P.parts, A) = Set.univ := by simpa [sup_id_set_eq_sUnion] using P.sup_parts
  have hunion : (⋃ A ∈ P.parts, A ∩ B) = B := Set.Subset.antisymm (Set.iUnion₂_subset fun _ _ ↦
    Set.inter_subset_right) fun x hxB ↦
    let ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.mp (hsup.symm ▸ Set.mem_univ x)
    Set.mem_iUnion₂.mpr ⟨A, hA, hxA, hxB⟩
  conv_rhs => rw [← hunion]
  exact (measureReal_biUnion_finset (μ := μ) (f := fun A ↦ A ∩ B)
    (fun _ h₁ _ h₂ hne ↦ (P.disjoint h₁ h₂ hne).mono Set.inter_subset_left Set.inter_subset_left)
    (fun A hA ↦ (hP A hA).inter hB)).symm

private noncomputable def condPartTerm (μ : Measure X) (A : Set X)
    (Q : Finpartition (Set.univ : Set X)) : ℝ :=
  ∑ B ∈ Q.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B)

private lemma condPartitionEntropy_eq_sum_condPartTerm [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ P Q = ∑ A ∈ P.parts, condPartTerm μ A Q := by
  rw [condPartitionEntropy_def, partitionEntropy_def, partitionEntropy_def,
    Finpartition.sum_parts_inf P Q _ (by simp), sum_comm]
  have hterm (B : Set X) (hB : B ∈ Q.parts) : ∑ A ∈ P.parts, Real.negMulLog (μ.real (A ∩ B)) =
      Real.negMulLog (μ.real B) +
        ∑ A ∈ P.parts, μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
    by_cases hB0 : μ.real B = 0
    · have hAB0 (A : Set X) : μ.real (A ∩ B) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hB0) measureReal_nonneg
      rw [sum_eq_zero fun A _ ↦ by rw [hAB0 A, Real.negMulLog_zero], hB0, Real.negMulLog_zero,
        zero_add, sum_eq_zero fun _ _ ↦ by simp]
    · have hexp (A : Set X) (_ : A ∈ P.parts) : Real.negMulLog (μ.real (A ∩ B)) =
          (μ.real (A ∩ B) / μ.real B) * Real.negMulLog (μ.real B) +
            μ.real B * Real.negMulLog (μ.real (A ∩ B) / μ.real B) := by
        conv_lhs => rw [show μ.real (A ∩ B) = μ.real B * (μ.real (A ∩ B) / μ.real B) from
          (mul_div_cancel₀ _ hB0).symm]; exact Real.negMulLog_mul _ _
      rw [sum_congr rfl hexp, sum_add_distrib, ← sum_mul, ← sum_div,
        sum_measureReal_inter_parts hP (hQ B hB), div_self hB0, one_mul]
  rw [sum_congr rfl hterm, sum_add_distrib, add_sub_cancel_left, sum_comm]; rfl

private lemma condPartTerm_mono [IsFiniteMeasure μ] {A : Set X} (hA : MeasurableSet A)
    (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    condPartTerm μ A R ≤ condPartTerm μ A Q := by
  classical
  have hbi : R.parts = Q.parts.biUnion fun B ↦ R.parts.filter (· ⊆ B) :=
    Finset.Subset.antisymm (fun C hC ↦ let ⟨B, hB, hCB⟩ := hRQ hC
      mem_biUnion.mpr ⟨B, hB, mem_filter.mpr ⟨hC, hCB⟩⟩) (biUnion_subset.mpr fun _ _ ↦
        filter_subset _ _)
  have hdisj : (Q.parts : Set (Set X)).PairwiseDisjoint fun B ↦ R.parts.filter (· ⊆ B) :=
    fun B₁ h₁ B₂ h₂ hne ↦ disjoint_left.mpr fun C hC₁ hC₂ ↦ R.ne_bot
      (mem_filter.mp hC₁).1 (Set.bot_eq_empty ▸ disjoint_self.mp ((Q.disjoint h₁ h₂ hne).mono
        (mem_filter.mp hC₁).2 (mem_filter.mp hC₂).2))
  dsimp only [condPartTerm]
  nth_rw 1 [hbi]; rw [sum_biUnion hdisj]; refine sum_le_sum fun B hB ↦ ?_
  let S := R.parts.filter (· ⊆ B); have hBM := Finpartition.measurableSet_of_mem_of_le hR hRQ hB
  have hsumD (D : Set X) (hD : MeasurableSet D) : ∑ C ∈ S, μ.real (D ∩ C) = μ.real (D ∩ B) := by
    have hrest : ∑ C ∈ R.parts.filter (fun C ↦ ¬C ⊆ B), μ.real (C ∩ (D ∩ B)) = 0 :=
      sum_eq_zero fun C hC ↦ by
        rcases Finpartition.inter_part_eq_self_or_eq_empty_of_le hRQ (mem_filter.mp hC).1 hB with
          hCB | hCB
        · exact absurd (Set.inter_eq_left.mp hCB) (mem_filter.mp hC).2
        · rw [show C ∩ (D ∩ B) = D ∩ (C ∩ B) by ac_rfl, hCB, Set.inter_empty, measureReal_empty]
    rw [← sum_measureReal_inter_parts (μ := μ) hR (hD.inter hBM),
      ← sum_filter_add_sum_filter_not R.parts (· ⊆ B), hrest, add_zero]
    exact sum_congr rfl fun C hC ↦ by
      rw [Set.inter_left_comm, Set.inter_eq_left.mpr (mem_filter.mp hC).2]
  by_cases hB0 : μ.real B = 0
  · rw [sum_eq_zero fun C hC ↦ by rw [le_antisymm ((measureReal_mono (μ := μ)
      (mem_filter.mp hC).2).trans_eq hB0) measureReal_nonneg, zero_mul], hB0, zero_mul]
  · have hw1 : ∑ C ∈ S, μ.real C / μ.real B = 1 := by
      rw [← sum_div, show ∑ C ∈ S, μ.real C = μ.real B by simpa using hsumD Set.univ .univ,
        div_self hB0]
    have hj := Real.concaveOn_negMulLog.le_map_sum (p := fun C ↦ μ.real (A ∩ C) / μ.real C)
      (fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg) hw1
      fun _ _ ↦ div_nonneg measureReal_nonneg measureReal_nonneg
    have hpt (C : Set X) (_ : C ∈ S) : (μ.real C / μ.real B) • (μ.real (A ∩ C) / μ.real C) =
        μ.real (A ∩ C) / μ.real B := by
      simp only [smul_eq_mul]; by_cases hC0 : μ.real C = 0
      · simp [hC0, le_antisymm ((measureReal_mono (μ := μ) Set.inter_subset_right).trans_eq hC0)
          measureReal_nonneg]
      · exact div_mul_div_cancel₀' hC0 _ _
    rw [sum_congr rfl hpt, ← sum_div, hsumD A hA] at hj
    have hmul := mul_le_mul_of_nonneg_left hj (measureReal_nonneg (μ := μ) (s := B))
    rw [mul_sum] at hmul; exact (sum_congr rfl fun C _ ↦ by
      simp only [smul_eq_mul]; rw [← mul_assoc, mul_div_cancel₀ _ hB0]).le.trans hmul

/-- Shannon partition entropy is nonnegative on any probability space. -/
theorem partitionEntropy_nonneg [IsProbabilityMeasure μ] (P : Finpartition (Set.univ : Set X)) :
    0 ≤ partitionEntropy μ P :=
  sum_nonneg fun A _ ↦ Real.negMulLog_nonneg measureReal_nonneg (measureReal_le_one_of_prob A)

/-- Concavity upper bound `H_μ(P) ≤ log |P|` for a measurable partition on a probability space. -/
theorem partitionEntropy_le_log_card [IsProbabilityMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) : partitionEntropy μ P ≤ Real.log P.parts.card := by
  have hcard_pos : 0 < (P.parts.card : ℝ) :=
    Nat.cast_pos.mpr (P.parts_nonempty (univ_ne_bot_of_isProbabilityMeasure μ)).card_pos
  have hj := Real.concaveOn_negMulLog.le_map_sum (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le)
    (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
    fun A _ ↦ (measureReal_nonneg : μ.real A ∈ Set.Ici (0 : ℝ))
  have hsum1 : ∑ A ∈ P.parts, μ.real A = 1 := by
    simpa [Measure.real] using sum_measureReal_inter_parts (μ := μ) hP MeasurableSet.univ
  simp only [smul_eq_mul, ← mul_sum, hsum1, mul_one] at hj
  rw [← partitionEntropy_def, Real.negMulLog, Real.log_inv, mul_neg, neg_mul, neg_neg] at hj
  exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hcard_pos)).mp hj

/-- The indiscrete top partition has zero Shannon entropy on any probability space. -/
@[simp] theorem partitionEntropy_top [IsProbabilityMeasure μ] :
    partitionEntropy μ (⊤ : Finpartition (Set.univ : Set X)) = 0 := by
  simp [partitionEntropy_def, Finpartition.parts_top (univ_ne_bot_of_isProbabilityMeasure μ),
    Measure.real]

/-- Chain rule `H_μ(P ⊓ Q) = H_μ(Q) + H_μ(P | Q)` for joint Shannon partition entropy. -/
theorem partitionEntropy_inf_eq_add_condPartitionEntropy (μ : Measure X)
    (P Q : Finpartition (Set.univ : Set X)) :
    partitionEntropy μ (P ⊓ Q) = partitionEntropy μ Q + condPartitionEntropy μ P Q := by
  simp [condPartitionEntropy_def]

/-- Conditional Shannon entropy of measurable partitions is nonnegative on finite measure spaces. -/
theorem condPartitionEntropy_nonneg [IsFiniteMeasure μ] (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) : 0 ≤ condPartitionEntropy μ P Q :=
  condPartitionEntropy_eq_sum_condPartTerm (μ := μ) hP hQ ▸ sum_nonneg fun _ _ ↦
    sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (Real.negMulLog_nonneg
      (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))

/-- If `Q` refines `P` (`Q ≤ P`), then `H_μ(P | Q) = 0`. -/
theorem condPartitionEntropy_eq_zero_of_le (μ : Measure X) (hQP : Q ≤ P) :
    condPartitionEntropy μ P Q = 0 := by simp [condPartitionEntropy_def, inf_of_le_right hQP]

/-- Refinement monotonicity on finite measure spaces: measurable `Q ≤ P` gives `H_μ(P) ≤ H_μ(Q)`. -/
theorem partitionEntropy_anti [IsFiniteMeasure μ] (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (hQP : Q ≤ P) : partitionEntropy μ P ≤ partitionEntropy μ Q := by
  have hnn := condPartitionEntropy_nonneg (μ := μ) hQ
    (fun _ hA ↦ Finpartition.measurableSet_of_mem_of_le hQ hQP hA)
  rwa [condPartitionEntropy_def, inf_of_le_left hQP, sub_nonneg] at hnn

/-- Conditioning monotonicity on a finite measure space: `R ≤ Q` gives `H_μ(P | R) ≤ H_μ(P | Q)`. -/
theorem condPartitionEntropy_mono_right [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) (hRQ : R ≤ Q) :
    condPartitionEntropy μ P R ≤ condPartitionEntropy μ P Q := by
  rw [condPartitionEntropy_eq_sum_condPartTerm hP hR, condPartitionEntropy_eq_sum_condPartTerm hP
    (fun _ hB ↦ Finpartition.measurableSet_of_mem_of_le hR hRQ hB)]
  exact sum_le_sum fun A hA ↦ condPartTerm_mono (hP A hA) hR hRQ

/-- Conditioning reduces entropy: `H_μ(P | R) ≤ H_μ(P)` on any probability space. -/
theorem condPartitionEntropy_le_partitionEntropy [IsProbabilityMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) :
    condPartitionEntropy μ P R ≤ partitionEntropy μ P :=
  (condPartitionEntropy_mono_right hP hR le_top).trans_eq (by simp [condPartitionEntropy_def])

/-- Subadditivity of Shannon partition entropy: `H_μ(P ⊓ R) ≤ H_μ(P) + H_μ(R)`. -/
theorem partitionEntropy_inf_le_add [IsProbabilityMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hR : ∀ C ∈ R.parts, MeasurableSet C) :
    partitionEntropy μ (P ⊓ R) ≤ partitionEntropy μ P + partitionEntropy μ R := by
  rw [partitionEntropy_inf_eq_add_condPartitionEntropy, add_comm (partitionEntropy μ P)]
  exact add_le_add_right (condPartitionEntropy_le_partitionEntropy (μ := μ) hP hR) _

/-- Strong subadditivity on finite measure spaces: `H_μ(P ⊓ Q | R) ≤ H_μ(P | R) + H_μ(Q | R)`. -/
theorem condPartitionEntropy_inf_le_add [IsFiniteMeasure μ]
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B)
    (hR : ∀ C ∈ R.parts, MeasurableSet C) :
    condPartitionEntropy μ (P ⊓ Q) R ≤ condPartitionEntropy μ P R + condPartitionEntropy μ Q R := by
  have hchain : condPartitionEntropy μ (P ⊓ Q) R =
      condPartitionEntropy μ P R + condPartitionEntropy μ Q (P ⊓ R) := by
    simp only [condPartitionEntropy_def]; rw [show (P ⊓ Q) ⊓ R = Q ⊓ (P ⊓ R) by ac_rfl]; ring
  exact hchain ▸ add_le_add_right (condPartitionEntropy_mono_right (μ := μ) hQ
    (fun _ hD ↦ Finpartition.measurableSet_of_mem_inf hP hR hD) inf_le_right) _

/-- Measure-preserving maps preserve Shannon partition entropy under pullback. -/
theorem MeasurePreserving.partitionEntropy_preimage {f : X → Y} {ν : Measure Y}
    (hf : MeasurePreserving f μ ν) {P : Finpartition (Set.univ : Set Y)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    partitionEntropy μ (P.preimage f) = partitionEntropy ν P :=
  (Finpartition.sum_parts_preimage P f _ (by simp)).trans <| sum_congr rfl fun A hA ↦ by
    rw [Measure.real, Measure.real, hf.measure_preimage (hP A hA).nullMeasurableSet]

private lemma MeasurePreserving.condPartitionEntropy_preimage {f : X → Y} {ν : Measure Y}
    (hf : MeasurePreserving f μ ν) {P Q : Finpartition (Set.univ : Set Y)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    condPartitionEntropy μ (P.preimage f) (Q.preimage f) = condPartitionEntropy ν P Q := by
  rw [condPartitionEntropy_def, condPartitionEntropy_def, ← Finpartition.preimage_inf,
    hf.partitionEntropy_preimage (fun _ hC ↦ Finpartition.measurableSet_of_mem_inf hP hQ hC),
    hf.partitionEntropy_preimage hQ]

/-- Subadditivity of `n ↦ H_μ(P_T^{(n)})` for a measure-preserving probability transformation. -/
theorem MeasurePreserving.subadditive_partitionEntropy
    {T : X → X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Subadditive fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) := fun m n ↦ by
  dsimp only; rw [P.dynamicalRefinement_add T m n]
  have hn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n
  exact (partitionEntropy_inf_le_add
    (fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m)
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hn (hT.iterate m).measurable).trans_eq
    (by rw [(hT.iterate m).partitionEntropy_preimage hn])

/-- Dynamical partition entropy is nonnegative on any probability space. -/
theorem dynamicalPartitionEntropy_nonneg [IsProbabilityMeasure μ] (T : X → X)
    (P : Finpartition _) : 0 ≤ dynamicalPartitionEntropy T μ P :=
  le_csInf ⟨_, ⟨1, Set.mem_Ici.mpr le_rfl, rfl⟩⟩ fun _ ⟨n, _, h⟩ ↦
    h ▸ div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)

private lemma bddBelow_range_partitionEntropy_div [IsProbabilityMeasure μ] (T : X → X)
    (P : Finpartition (Set.univ : Set X)) :
    BddBelow (Set.range fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ)) :=
  ⟨0, by rintro _ ⟨n, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg n)⟩

/-- Fekete convergence `lim_{n → ∞} H_μ(P_T^{(n)}) / n = h_μ(T, P)`. -/
theorem MeasurePreserving.tendsto_partitionEntropy_div
    {T : X → X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement T n) / (n : ℝ))
      atTop (𝓝 (dynamicalPartitionEntropy T μ P)) := by
  have ht := (hT.subadditive_partitionEntropy hP).tendsto_lim
    (bddBelow_range_partitionEntropy_div T P)
  rwa [Subadditive.lim, ← dynamicalPartitionEntropy_def] at ht

/-- Single-step Fekete bound `h_μ(T, P) ≤ H_μ(P)`. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_le_partitionEntropy
    {T : X → X} [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ)
    (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    dynamicalPartitionEntropy T μ P ≤ partitionEntropy μ P := by
  have hle := (hT.subadditive_partitionEntropy hP).lim_le_div
    (bddBelow_range_partitionEntropy_div T P) one_ne_zero
  rwa [Subadditive.lim, ← dynamicalPartitionEntropy_def, Nat.cast_one, div_one,
    Finpartition.dynamicalRefinement_one] at hle
end PartitionEntropyLaws
section InvarianceAndGenerator
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
  {T : X → X} {S : Y → Y} {P Q : Finpartition (Set.univ : Set X)}
private lemma le_kolmogorovSinaiEntropy (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    ENNReal.ofReal (dynamicalPartitionEntropy T μ P) ≤ kolmogorovSinaiEntropy T μ :=
  le_iSup₂ (f := fun (P₁ : Finpartition (Set.univ : Set X))
    (_ : ∀ A ∈ P₁.parts, MeasurableSet A) ↦ ENNReal.ofReal (dynamicalPartitionEntropy T μ P₁)) P hP

/-- Under a measure-preserving factor map `π` intertwining `T` and `S`,
`h_ν(S, Q) = h_μ(T, Q.preimage π)` for every finite measurable partition `Q` of `Y`. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_semiconj (hS : MeasurePreserving S ν ν)
    {π : X → Y} (hπ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π T S)
    {Q : Finpartition (Set.univ : Set Y)} (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    dynamicalPartitionEntropy S ν Q = dynamicalPartitionEntropy T μ (Q.preimage π) := by
  rw [dynamicalPartitionEntropy_def, dynamicalPartitionEntropy_def]; congr 1; ext
  simp only [Set.mem_image]; exact exists_congr fun n ↦ and_congr_right fun _ ↦ by
    rw [Finpartition.preimage_dynamicalRefinement_of_semiconj hconj, hπ.partitionEntropy_preimage
      (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hS.measurable n)]

/-- Factor monotonicity of Kolmogorov–Sinai entropy: `h_ν(S) ≤ h_μ(T)`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_le_of_semiconj (hS : MeasurePreserving S ν ν)
    {π : X → Y} (hπ : MeasurePreserving π μ ν) (hconj : Function.Semiconj π T S) :
    kolmogorovSinaiEntropy S ν ≤ kolmogorovSinaiEntropy T μ :=
  iSup₂_le fun _ hQ ↦ (hS.dynamicalPartitionEntropy_semiconj hπ hconj hQ) ▸
    le_kolmogorovSinaiEntropy fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ hπ.measurable

/-- Measurable-conjugacy invariance of Kolmogorov–Sinai entropy. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_congr_equiv (hT : MeasurePreserving T μ μ)
    (hS : MeasurePreserving S ν ν) {e : X ≃ᵐ Y} (he : MeasurePreserving e μ ν)
    (hconj : Function.Semiconj e T S) : kolmogorovSinaiEntropy T μ = kolmogorovSinaiEntropy S ν :=
  le_antisymm (hT.kolmogorovSinaiEntropy_le_of_semiconj (he.symm e) fun _ ↦
      e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply]))
    (hS.kolmogorovSinaiEntropy_le_of_semiconj he hconj)

/-- Every finite partition has zero dynamical partition entropy under the identity map on a
probability space. -/
@[simp] lemma dynamicalPartitionEntropy_id [IsProbabilityMeasure μ]
    (P : Finpartition (Set.univ : Set X)) : dynamicalPartitionEntropy (id : X → X) μ P = 0 := by
  refine le_antisymm ?_ (dynamicalPartitionEntropy_nonneg id P)
  have ht : Tendsto (fun n : ℕ ↦ partitionEntropy μ P / (n : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ge_of_tendsto ht ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hmem : partitionEntropy μ (P.dynamicalRefinement id n) / (n : ℝ) ∈
      (fun m : ℕ ↦ partitionEntropy μ (P.dynamicalRefinement id m) / (m : ℝ)) '' Set.Ici 1 :=
    ⟨n, Set.mem_Ici.mpr hn, rfl⟩
  exact (csInf_le ((bddBelow_range_partitionEntropy_div id P).mono (Set.image_subset_range _ _))
    hmem).trans_eq (by rw [P.dynamicalRefinement_id hn])

/-- The identity transformation on a probability space has zero Kolmogorov–Sinai entropy. -/
@[simp] theorem kolmogorovSinaiEntropy_id [IsProbabilityMeasure μ] :
    kolmogorovSinaiEntropy (id : X → X) μ = 0 := by simp [kolmogorovSinaiEntropy_def]

/-- Abramov's forward power law `h_μ(T^[k]) = k • h_μ(T)` for all `k : ℕ`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_iterate [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (k : ℕ) :
    kolmogorovSinaiEntropy (T^[k]) μ = k • kolmogorovSinaiEntropy T μ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk; · simp
  have hmul_top : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n hk) tendsto_id
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hpart_le {R : Finpartition (Set.univ : Set X)} (hR : ∀ A ∈ R.parts, MeasurableSet A) :
      dynamicalPartitionEntropy (T^[k]) μ R ≤ (k : ℝ) * dynamicalPartitionEntropy T μ R := by
    refine le_of_tendsto_of_tendsto ((hT.iterate k).tendsto_partitionEntropy_div
      hR) (((hT.tendsto_partitionEntropy_div hR).comp hmul_top).const_mul
        (k : ℝ)) ((eventually_ge_atTop 1).mono fun n _ ↦ ?_)
    dsimp only [Function.comp_apply]
    refine (div_le_div_of_nonneg_right (partitionEntropy_anti (μ := μ)
      (fun _ ↦ R.measurableSet_of_mem_dynamicalRefinement hR hT.measurable (n * k))
      (R.dynamicalRefinement_mul_le_iterate T hk n)) (Nat.cast_nonneg n)).trans_eq ?_
    rw [Nat.cast_mul, ← div_div, mul_div_cancel₀ _ hk_ne]
  have hpart_eq {R : Finpartition (Set.univ : Set X)} (hR : ∀ A ∈ R.parts, MeasurableSet A) :
      dynamicalPartitionEntropy (T^[k]) μ (R.dynamicalRefinement T k) =
        (k : ℝ) * dynamicalPartitionEntropy T μ R := by
    refine tendsto_nhds_unique ((hT.iterate k).tendsto_partitionEntropy_div
      fun _ ↦ R.measurableSet_of_mem_dynamicalRefinement hR hT.measurable k)
      ((((hT.tendsto_partitionEntropy_div hR).comp hmul_top).const_mul
        (k : ℝ)).congr' ((eventually_ge_atTop 1).mono fun n _ ↦ ?_))
    dsimp only [Function.comp_apply]; rw [R.dynamicalRefinement_iterate_mul T k n,
      Nat.cast_mul, ← div_div, mul_div_cancel₀ _ hk_ne]
  rw [nsmul_eq_mul]; refine le_antisymm (iSup₂_le fun _ hR ↦ ?_) ?_
  · exact (ENNReal.ofReal_le_ofReal (hpart_le hR)).trans (by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
      exact mul_le_mul_right (le_kolmogorovSinaiEntropy hR) _)
  · rw [kolmogorovSinaiEntropy_def, ENNReal.mul_iSup]; refine iSup_le fun R ↦ ?_
    by_cases hR : ∀ A ∈ R.parts, MeasurableSet A
    · rw [ENNReal.mul_iSup]; refine iSup_le fun _ ↦ ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), ← hpart_eq hR]
      exact le_kolmogorovSinaiEntropy fun _ ↦
        R.measurableSet_of_mem_dynamicalRefinement hR hT.measurable k
    · simp [hR]

/-- Any periodic measure-preserving transformation (`T^[p] = id`, `p ≥ 1`) has zero entropy. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_eq_zero_of_iterate_eq_id [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {p : ℕ} (hp : 1 ≤ p) (hTp : T^[p] = id) :
    kolmogorovSinaiEntropy T μ = 0 := by
  have h := hT.kolmogorovSinaiEntropy_iterate p
  rw [hTp, kolmogorovSinaiEntropy_id, nsmul_eq_mul, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- Rokhlin–Sinai conditional refinement inequality `h_μ(T, Q) ≤ h_μ(T, P) + H_μ(Q | P)`. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_le_add
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hQ : ∀ B ∈ Q.parts, MeasurableSet B) :
    dynamicalPartitionEntropy T μ Q ≤
      dynamicalPartitionEntropy T μ P + condPartitionEntropy μ Q P := by
  have hstep {R : Finpartition (Set.univ : Set X)} (hR : ∀ C ∈ R.parts, MeasurableSet C) (m : ℕ)
      (hm : ∀ j < m, R ≤ P.preimage (T^[j])) : condPartitionEntropy μ (Q.dynamicalRefinement T m) R
        ≤ (m : ℝ) * condPartitionEntropy μ Q P := by induction m with
    | zero => simp [condPartitionEntropy_eq_zero_of_le μ le_top]
    | succ m ih =>
      rw [Q.dynamicalRefinement_succ' T m, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact (condPartitionEntropy_inf_le_add
        (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable m)
        (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ (hT.iterate m).measurable) hR).trans
        (add_le_add (ih fun j hj ↦ hm j (Nat.lt_succ_of_lt hj))
          ((condPartitionEntropy_mono_right
            (fun _ ↦ Finpartition.measurableSet_of_mem_preimage hQ (hT.iterate m).measurable) hR
            (hm m (Nat.lt_succ_self m))).trans_eq
            ((hT.iterate m).condPartitionEntropy_preimage hQ hP)))
  refine le_of_tendsto_of_tendsto (hT.tendsto_partitionEntropy_div hQ)
    ((hT.tendsto_partitionEntropy_div hP).add_const _)
    ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hPn : ∀ A ∈ (P.dynamicalRefinement T n).parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable n
  have hPQ : partitionEntropy μ (Q.dynamicalRefinement T n) ≤
      partitionEntropy μ (P.dynamicalRefinement T n) + (n : ℝ) * condPartitionEntropy μ Q P :=
    (partitionEntropy_anti (fun _ ↦ Finpartition.measurableSet_of_mem_inf
      (fun _ ↦ Q.measurableSet_of_mem_dynamicalRefinement hQ hT.measurable n) hPn)
      inf_le_left).trans ((partitionEntropy_inf_eq_add_condPartitionEntropy _ _ _).trans_le
        (add_le_add_right
          (hstep hPn n fun _ hj ↦ P.dynamicalRefinement_le_preimage_iterate T hj) _))
  exact (div_le_div_of_nonneg_right hPQ hn_pos.le).trans_eq
    (by rw [add_div, mul_div_cancel_left₀ _ hn_pos.ne'])

/-- Finite-block invariance `h_μ(T, P_T^{(m)}) = h_μ(T, P)` for every `m ≥ 1`. -/
theorem MeasurePreserving.dynamicalPartitionEntropy_dynamicalRefinement [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hP : ∀ A ∈ P.parts, MeasurableSet A) {m : ℕ} (hm : 1 ≤ m) :
    dynamicalPartitionEntropy T μ (P.dynamicalRefinement T m) =
      dynamicalPartitionEntropy T μ P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hratio : Tendsto (fun n : ℕ ↦ ((n + k : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + (k : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0; refine h0.congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    dsimp only; rw [Nat.cast_add, add_div, div_self (Nat.cast_ne_zero.mpr hn)]
  have ht2 : Tendsto (fun n : ℕ ↦ (((n + k : ℕ) : ℝ) / (n : ℝ)) *
      (partitionEntropy μ (P.dynamicalRefinement T (n + k)) / ((n + k : ℕ) : ℝ)))
      atTop (𝓝 (dynamicalPartitionEntropy T μ P)) := by
    simpa [one_mul] using hratio.mul
      ((hT.tendsto_partitionEntropy_div hP).comp (tendsto_add_atTop_nat k))
  refine tendsto_nhds_unique (hT.tendsto_partitionEntropy_div
    fun _ ↦ P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable (k + 1))
    (ht2.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  dsimp only; rw [P.dynamicalRefinement_dynamicalRefinement T (Nat.le_add_left 1 k) hn,
    show k + 1 + n - 1 = n + k by omega, div_mul_div_cancel₀' (Nat.cast_ne_zero.mpr (by omega))]

/-- A finite partition `P` is a one-sided measurable generator for `(X, μ, T)` if every measurable
set can be approximated in symmetric-difference measure from some `P.dynamicalRefinement T m`. -/
def IsOneSidedGenerator (T : X → X) (μ : Measure X) (P : Finpartition (Set.univ : Set X)) : Prop :=
  ∀ ⦃B : Set X⦄, MeasurableSet B → ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε → ∃ m ≥ 1, ∃ A : Set X,
    MeasurableSet[MeasurableSpace.generateFrom ((P.dynamicalRefinement T m).parts : Set (Set X))] A
      ∧ μ (B ∆ A) < ε

/-- Definitional equality unfolding `MeasureTheory.IsOneSidedGenerator`. -/
lemma isOneSidedGenerator_def (T : X → X) (μ : Measure X) (P : Finpartition (Set.univ : Set X)) :
    IsOneSidedGenerator T μ P = (∀ ⦃B : Set X⦄, MeasurableSet B → ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε →
      ∃ m ≥ 1, ∃ A : Set X, MeasurableSet[MeasurableSpace.generateFrom
        ((P.dynamicalRefinement T m).parts : Set (Set X))] A ∧ μ (B ∆ A) < ε) := rfl

/-- Logical characterization of `MeasureTheory.IsOneSidedGenerator`. -/
@[simp, grind =] lemma isOneSidedGenerator_iff :
    IsOneSidedGenerator T μ P ↔ ∀ ⦃B : Set X⦄, MeasurableSet B → ∀ ⦃ε : ℝ≥0∞⦄, 0 < ε →
      ∃ m ≥ 1, ∃ A : Set X, MeasurableSet[MeasurableSpace.generateFrom
        ((P.dynamicalRefinement T m).parts : Set (Set X))] A ∧ μ (B ∆ A) < ε := Iff.rfl

/-- Carathéodory set-ring approximation: if `⋃ j : ℕ, (T^[j])⁻¹ P` generates the ambient σ-algebra
on a finite measure space, then `P` is a one-sided measurable generator. -/
theorem IsOneSidedGenerator.of_generateFrom_eq [IsFiniteMeasure μ] (hmX : ‹MeasurableSpace X› =
    MeasurableSpace.generateFrom (⋃ j : ℕ, ((P.preimage (T^[j])).parts : Set (Set X)))) :
    IsOneSidedGenerator T μ P := by
  let mGen (m : ℕ) := MeasurableSpace.generateFrom ((P.dynamicalRefinement T m).parts : Set (Set X))
  have hm_mono : Monotone mGen := fun _ _ hm ↦
    Finpartition.generateFrom_parts_mono_of_le (P.dynamicalRefinement_antitone T hm)
  let C : Set (Set X) := ⋃ m ∈ Set.Ici 1, {A : Set X | MeasurableSet[mGen m] A}
  have hop {op : Set X → Set X → Set X}
      (h : ∀ m s t, MeasurableSet[mGen m] s → MeasurableSet[mGen m] t →
        MeasurableSet[mGen m] (op s t)) ⦃s t : Set X⦄ (hs : s ∈ C) (ht : t ∈ C) : op s t ∈ C := by
    obtain ⟨m₁, hm₁, hs₁⟩ := Set.mem_iUnion₂.mp hs; obtain ⟨m₂, _, ht₂⟩ := Set.mem_iUnion₂.mp ht
    exact Set.mem_iUnion₂.mpr ⟨max m₁ m₂, Set.mem_Ici.mpr (hm₁.trans (le_max_left _ _)),
      h _ _ _ (hm_mono (le_max_left m₁ m₂) s hs₁) (hm_mono (le_max_right m₁ m₂) t ht₂)⟩
  have hC_ring : IsSetRing C :=
    { empty_mem := Set.mem_iUnion₂.mpr ⟨1, Set.mem_Ici.mpr le_rfl, @MeasurableSet.empty X (mGen 1)⟩
      union_mem := hop fun m _ _ ↦ @MeasurableSet.union X (mGen m) _ _
      sdiff_mem := hop fun m _ _ ↦ @MeasurableSet.diff X (mGen m) _ _ }
  have hC_cov : ∃ D : Set (Set X), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      (Set.mem_iUnion₂.mpr ⟨1, Set.mem_Ici.mpr le_rfl, @MeasurableSet.univ X (mGen 1)⟩), by simp⟩
  have hdyn_meas (m : ℕ) : ∀ B ∈ (P.dynamicalRefinement T m).parts, MeasurableSet B := by
    induction m with
    | zero => exact fun _ hB ↦ mem_singleton.mp (Finpartition.parts_top_subset Set.univ hB) ▸ .univ
    | succ m ih => intro B hB; rw [Finpartition.dynamicalRefinement_succ'] at hB
                   exact Finpartition.measurableSet_of_mem_inf ih (fun D hD ↦
                     hmX ▸ MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.2 ⟨m, hD⟩)) hB
  have hmX_C : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le fun A hA ↦ ?_)
    · rw [hmX]; refine MeasurableSpace.generateFrom_le fun A hA ↦ ?_
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hA
      exact MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion₂.mpr ⟨j + 1,
        Set.mem_Ici.mpr (Nat.le_add_left 1 j), Finpartition.generateFrom_parts_mono_of_le
          (P.dynamicalRefinement_le_preimage_iterate T (Nat.lt_succ_self j)) A
          (MeasurableSpace.measurableSet_generateFrom hj)⟩)
    · obtain ⟨m, -, hAm⟩ := Set.mem_iUnion₂.mp hA
      exact (MeasurableSpace.generateFrom_le (hdyn_meas m)) A hAm
  intro B hB ε hε; obtain ⟨A, hAC, hAB⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing hC_ring hC_cov hmX_C hB hε
  obtain ⟨m, hm, hAm⟩ := Set.mem_iUnion₂.mp hAC
  exact ⟨m, Set.mem_Ici.mp hm, A, hAm, by rwa [symmDiff_comm]⟩

private lemma condPartTerm_splitPartition_le [IsProbabilityMeasure μ] {B A : Set X}
    (hB : MeasurableSet B) : condPartTerm μ B (Finpartition.splitPartition Set.univ A) ≤
      μ.real (B ∆ A) + Real.negMulLog (μ.real (B \ A)) := by
  let f (E : Set X) : ℝ := μ.real E * Real.negMulLog (μ.real (B ∩ E) / μ.real E)
  have hf_nn (E : Set X) : 0 ≤ f E := mul_nonneg measureReal_nonneg
    (Real.negMulLog_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg)
      (div_le_one_of_le₀ (measureReal_mono (μ := μ) Set.inter_subset_right) measureReal_nonneg))
  have hsum_le : condPartTerm μ B (Finpartition.splitPartition Set.univ A) ≤ f A + f Aᶜ := by
    dsimp only [condPartTerm]
    have hparts : (Finpartition.splitPartition Set.univ A).parts ⊆ {A, Aᶜ} := by
      rw [Finpartition.parts_splitPartition, Set.univ_inter, ← Set.compl_eq_univ_sdiff]
      exact erase_subset _ _
    refine (sum_le_sum_of_subset_of_nonneg hparts fun E _ _ ↦ hf_nn E).trans ?_
    by_cases hAA : A = Aᶜ <;> [simp [← hAA, hf_nn A]; rw [sum_pair hAA]]
  have hfA : f A ≤ μ.real (B ∆ A) := by
    by_cases hA0 : μ.real A = 0; · simp [f, hA0]
    have hq_nn : 0 ≤ μ.real (B ∩ A) / μ.real A := div_nonneg measureReal_nonneg measureReal_nonneg
    have h1 := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hq_nn)
      (measureReal_nonneg (μ := μ) (s := A))
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hA0, show μ.real A - μ.real (B ∩ A) = μ.real (A \ B) by
      rw [← measureReal_inter_add_sdiff (μ := μ) hB (s := A), Set.inter_comm, add_sub_cancel_left]]
      at h1; exact h1.trans (measureReal_mono (μ := μ) (fun _ hx ↦ Or.inr hx : A \ B ⊆ B ∆ A))
  have hfAc : f Aᶜ ≤ Real.negMulLog (μ.real (B \ A)) := by
    by_cases hAc0 : μ.real Aᶜ = 0
    · have hBA0 : μ.real (B \ A) = 0 := le_antisymm
        ((measureReal_mono (μ := μ) (s₁ := B \ A) (s₂ := Aᶜ) fun _ hx ↦ hx.2).trans_eq hAc0)
        measureReal_nonneg; simp [f, hAc0, hBA0]
    · have hexp : Real.negMulLog (μ.real (B \ A)) =
          (μ.real (B \ A) / μ.real Aᶜ) * Real.negMulLog (μ.real Aᶜ) + f Aᶜ := by
        dsimp only [f]; rw [show B ∩ Aᶜ = B \ A from rfl]
        conv_lhs => rw [show μ.real (B \ A) = μ.real Aᶜ * (μ.real (B \ A) / μ.real Aᶜ) from
          (mul_div_cancel₀ _ hAc0).symm]; exact Real.negMulLog_mul _ _
      linarith [mul_nonneg (div_nonneg (measureReal_nonneg (μ := μ) (s := B \ A))
        (measureReal_nonneg (μ := μ) (s := Aᶜ))) (Real.negMulLog_nonneg measureReal_nonneg
          (measureReal_le_one_of_prob (μ := μ) Aᶜ))]
  linarith

/-- Kolmogorov–Sinai generator theorem: if `P` is a measurable one-sided generator for `(X, μ, T)`,
then `h_μ(T) = ENNReal.ofReal (h_μ(T, P))`. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hgen : IsOneSidedGenerator T μ P) :
    kolmogorovSinaiEntropy T μ = ENNReal.ofReal (dynamicalPartitionEntropy T μ P) := by
  refine le_antisymm (iSup₂_le fun R hR ↦ ENNReal.ofReal_le_ofReal
    (le_of_forall_pos_lt_add fun ε hε ↦ ?_)) (le_kolmogorovSinaiEntropy hP)
  have huniv_ne := univ_ne_bot_of_isProbabilityMeasure μ
  have hcard_pos : 0 < (R.parts.card : ℝ) := Nat.cast_pos.mpr (R.parts_nonempty huniv_ne).card_pos
  let ε' : ℝ := ε / (R.parts.card : ℝ); have hε' : 0 < ε' := div_pos hε hcard_pos
  obtain ⟨δ₁, hδ₁, hη⟩ := Metric.continuousAt_iff.mp
    (Real.continuous_negMulLog.continuousAt (x := 0)) (ε' / 2) (half_pos hε')
  let δ : ℝ := min (ε' / 2) δ₁; choose mB _ AB hAB_meas hAB_lt using fun B : R.parts ↦
    hgen (hR B.val B.property) (ENNReal.ofReal_pos.mpr (lt_min (half_pos hε') hδ₁))
  let m : ℕ := Finset.univ.sup mB ⊔ 1
  have hPm : ∀ A ∈ (P.dynamicalRefinement T m).parts, MeasurableSet A := fun _ ↦
    P.measurableSet_of_mem_dynamicalRefinement hP hT.measurable m
  have hlt_each (B : R.parts) : condPartTerm μ B.val (P.dynamicalRefinement T m) < ε' := by
    have href : P.dynamicalRefinement T m ≤ Finpartition.splitPartition Set.univ (AB B) :=
      (P.dynamicalRefinement_antitone T ((Finset.le_sup (mem_univ B)).trans
        (le_sup_left : _ ≤ m))).trans
        (Finpartition.le_splitPartition_of_measurableSet_generateFrom (hAB_meas B))
    have hterm_le := (condPartTerm_mono (μ := μ) (hR B.val B.property) hPm href).trans
      (condPartTerm_splitPartition_le (hR B.val B.property))
    have hreal_lt : μ.real (B.val ∆ AB B) < δ := ENNReal.toReal_lt_of_lt_ofReal (hAB_lt B)
    have hd := hη (x := μ.real (B.val \ AB B)) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
      exact ((measureReal_mono (μ := μ) (s₁ := B.val \ AB B) (s₂ := B.val ∆ AB B)
        fun _ hx ↦ Or.inl hx).trans_lt hreal_lt).trans_le (min_le_right _ _))
    rw [Real.dist_eq, Real.negMulLog_zero, sub_zero] at hd
    linarith [(le_abs_self _).trans_lt hd, hreal_lt.trans_le (min_le_left (ε' / 2) δ₁)]
  have hcond_lt : condPartitionEntropy μ R (P.dynamicalRefinement T m) < ε := by
    rw [condPartitionEntropy_eq_sum_condPartTerm hR hPm, ← sum_coe_sort R.parts]
    let _ : Nonempty R.parts := Finset.Nonempty.coe_sort (R.parts_nonempty huniv_ne)
    refine (sum_lt_sum_of_nonempty univ_nonempty fun B _ ↦ hlt_each B).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul, mul_div_cancel₀ _ hcard_pos.ne']
  linarith [hT.dynamicalPartitionEntropy_le_add hPm hR,
    hT.dynamicalPartitionEntropy_dynamicalRefinement hP (le_sup_right : 1 ≤ m)]

/-- Any system admitting a one-sided finite measurable generator has finite entropy. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_lt_top_of_generator
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (hgen : IsOneSidedGenerator T μ P) : kolmogorovSinaiEntropy T μ < ⊤ :=
  hT.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator hP hgen ▸ ENNReal.ofReal_lt_top

/-- Kolmogorov–Sinai generator theorem in σ-algebra form. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_eq_of_generateFrom_eq [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hmX : ‹MeasurableSpace X› =
      MeasurableSpace.generateFrom (⋃ j : ℕ, ((P.preimage (T^[j])).parts : Set (Set X)))) :
    kolmogorovSinaiEntropy T μ = ENNReal.ofReal (dynamicalPartitionEntropy T μ P) :=
  hT.kolmogorovSinaiEntropy_eq_of_isOneSidedGenerator (fun _ hA ↦
    hmX ▸ MeasurableSpace.measurableSet_generateFrom (Set.mem_iUnion.2 ⟨0, by simpa⟩))
    (IsOneSidedGenerator.of_generateFrom_eq hmX)

/-- Any system with a σ-algebra-generating finite partition has finite entropy. -/
theorem MeasurePreserving.kolmogorovSinaiEntropy_lt_top_of_generateFrom_eq [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) (hmX : ‹MeasurableSpace X› =
      MeasurableSpace.generateFrom (⋃ j : ℕ, ((P.preimage (T^[j])).parts : Set (Set X)))) :
    kolmogorovSinaiEntropy T μ < ⊤ :=
  hT.kolmogorovSinaiEntropy_eq_of_generateFrom_eq hmX ▸ ENNReal.ofReal_lt_top
end InvarianceAndGenerator
end MeasureTheory

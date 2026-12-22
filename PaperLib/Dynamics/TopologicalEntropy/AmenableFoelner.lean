module

public import PaperLib.Dynamics.OrnsteinWeiss.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import TauCeti.GroupTheory.Amenable.Foelner
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import TauCeti.GroupTheory.Amenable.Sequence
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Shearer's Inequality and Følner Invariance of Dynamical Partition Entropy

Finite-tuple common refinements, product partitions, Shearer's entropy inequality, finite-block
invariance, Følner convergence of amenable dynamical partition entropy, and sequential Følner
extraction:

1. `Finpartition.infFin` and `Finpartition.piFin`: finite-tuple common refinements and product
   partitions with measurability, infimum, pullback, and group-refinement commutation laws.
2. `MeasureTheory.partitionEntropy_infFin_eq_sum` and `MeasureTheory.shearer_partitionEntropy_le`:
   telescoping chain rule and Shearer's inequality for finite measurable partitions on probability
   spaces.
3. `MeasureTheory.amenablePartitionEntropy_groupRefinement` and
   `MeasureTheory.tendsto_partitionEntropy_div_of_isFoelner`: finite-block invariance
   `h_μ(G, P^H) = h_μ(G, P)` when `1 ∈ H` and convergence `H_μ(P^{F n}) / |F n| → h_μ(G, P)`
   along any Følner sequence when `G` admits Følner sets.
4. `TauCeti.HasFoelnerSets.exists_isFoelner_seq`: extraction of an explicit sequential Følner
   sequence `F : ℕ → Finset G` on any countable group with Følner sets.

## Main declarations

- `Finpartition.infFin`, `Finpartition.piFin`: finite-tuple common refinements and product
  partitions.
- `MeasureTheory.partitionEntropy_infFin_eq_sum`, `MeasureTheory.shearer_partitionEntropy_le`:
  chain rule and Shearer's inequality for finite measurable partitions.
- `MeasureTheory.amenablePartitionEntropy_groupRefinement`,
  `MeasureTheory.tendsto_partitionEntropy_div_of_isFoelner`: Følner invariance and convergence of
  amenable dynamical partition entropy.
- `TauCeti.HasFoelnerSets.exists_isFoelner_seq`: sequential Følner sequence extraction.

## References

* Junhao Chen, Jie Zou, *The Borel Distinguishing Number of Schreier Graphs*, arXiv:2609.15003
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set
open scoped ENNReal Pointwise symmDiff Topology

namespace Finpartition

section InfFin

variable {X : Type*}

/-- Common refinement `⨅ i : Fin n, P i` of a finite tuple of partitions of `Set.univ`. -/
noncomputable def infFin (n : ℕ) (P : Fin n → Finpartition (Set.univ : Set X)) :
    Finpartition (Set.univ : Set X) :=
  (Finset.univ : Finset (Fin n)).inf P

/-- Definitional unfolding of `Finpartition.infFin`. -/
lemma infFin_def (n : ℕ) (P : Fin n → Finpartition (Set.univ : Set X)) :
    infFin n P = (Finset.univ : Finset (Fin n)).inf P := rfl

/-- At `n = 0`, `Finpartition.infFin 0 P` is the indiscrete partition `⊤`. -/
@[simp, grind =]
lemma infFin_zero (P : Fin 0 → Finpartition (Set.univ : Set X)) : infFin 0 P = ⊤ := by
  rw [infFin_def, Finset.univ_eq_empty, Finset.inf_empty]

/-- Inductive step for `Finpartition.infFin`. -/
@[simp, grind =]
lemma infFin_succ (n : ℕ) (P : Fin (n + 1) → Finpartition (Set.univ : Set X)) :
    infFin (n + 1) P =
      infFin n (fun j : Fin n ↦ P j.castSucc) ⊓ P ⟨n, Nat.lt_succ_self n⟩ := by
  classical
  rw [infFin_def, infFin_def]
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert ⟨n, Nat.lt_succ_self n⟩ ((Finset.univ : Finset (Fin n)).image Fin.castSucc) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp i.isLt) with hi | hi
    · exact Or.inr ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · exact Or.inl (Fin.ext hi)
  rw [huniv, Finset.inf_insert, Finset.inf_image, inf_comm]
  rfl

/-- Every atom of `Finpartition.infFin n P` is measurable when every `P i` has measurable parts. -/
theorem measurableSet_of_mem_infFin [MeasurableSpace X] {n : ℕ}
    {P : Fin n → Finpartition (Set.univ : Set X)}
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) {B : Set X}
    (hB : B ∈ (infFin n P).parts) : MeasurableSet B := by
  induction n generalizing B with
  | zero =>
    rw [infFin_zero] at hB
    exact (Finset.mem_singleton.mp (parts_top_subset Set.univ hB)) ▸ MeasurableSet.univ
  | succ n ih =>
    rw [infFin_succ] at hB
    exact measurableSet_of_mem_inf
      (fun _ ↦ ih fun j _ ↦ hP j.castSucc _)
      (fun _ ↦ hP ⟨n, Nat.lt_succ_self n⟩ _) hB

end InfFin

section PiFin

variable {X : Type*}

/-- Canonical `m`-fold product partition of `Set.univ : Set (Fin m → X)` induced by `P`. -/
noncomputable def piFin (m : ℕ) (P : Finpartition (Set.univ : Set X)) :
    Finpartition (Set.univ : Set (Fin m → X)) :=
  ofFibers (fun x : Fin m → X ↦ fun i : Fin m ↦ P.indexedPartition.index (x i))

/-- Definitional unfolding of `Finpartition.piFin`. -/
lemma piFin_def (m : ℕ) (P : Finpartition (Set.univ : Set X)) :
    piFin m P =
      ofFibers (fun x : Fin m → X ↦ fun i : Fin m ↦ P.indexedPartition.index (x i)) := rfl

/-- Characterization of parts of `Finpartition.piFin m P`. -/
@[simp, grind =]
lemma mem_parts_piFin_iff (m : ℕ) (P : Finpartition (Set.univ : Set X))
    (C : Set (Fin m → X)) :
    C ∈ (piFin m P).parts ↔
      ∃ f : Fin m → P.parts, C = {x : Fin m → X | ∀ i : Fin m, x i ∈ (f i).val} := by
  rw [piFin_def, mem_ofFibers_parts]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun i ↦ P.indexedPartition.index (x i), ?_⟩, ?_⟩
  · ext y
    simp only [← hx, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    refine forall_congr' fun i ↦ ?_
    rw [P.indexedPartition.mem_iff_index_eq]
  · rintro ⟨f, rfl⟩
    choose x₀ hx₀ using fun i : Fin m ↦ Set.ne_empty_iff_nonempty.mp (P.ne_bot (f i).property)
    refine ⟨x₀, ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
    refine forall_congr' fun i ↦ ?_
    have hidx : P.indexedPartition.index (x₀ i) = f i :=
      (P.indexedPartition.mem_iff_index_eq).mp (hx₀ i)
    rw [hidx, P.indexedPartition.mem_iff_index_eq]

/-- Every atom of `Finpartition.piFin m P` is measurable when `P` has measurable parts. -/
theorem measurableSet_of_mem_piFin [MeasurableSpace X] (m : ℕ)
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    {C : Set (Fin m → X)} (hC : C ∈ (piFin m P).parts) : MeasurableSet C := by
  obtain ⟨f, rfl⟩ := (mem_parts_piFin_iff m P C).mp hC
  have hset : {x : Fin m → X | ∀ i : Fin m, x i ∈ (f i).val} =
      Set.univ.pi (fun i : Fin m ↦ (f i).val) := by ext x; simp
  rw [hset]
  exact MeasurableSet.univ_pi fun i ↦ hP _ (f i).property

/-- At `⊤`, `Finpartition.piFin m ⊤ = ⊤`. -/
@[simp]
lemma piFin_top (m : ℕ) : piFin m (⊤ : Finpartition (Set.univ : Set X)) = ⊤ := by
  ext C
  rw [mem_parts_piFin_iff]
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · have huniv : (Set.univ : Set (Fin 0 → X)) ≠ ⊥ :=
        Set.ne_empty_iff_nonempty.mpr ⟨fun i ↦ Fin.elim0 i, Set.mem_univ _⟩
      rw [parts_top huniv, Finset.mem_singleton]
      refine ⟨fun ⟨_, hC⟩ ↦ by subst hC; ext x; simp, fun hC ↦ ⟨fun i ↦ Fin.elim0 i, ?_⟩⟩
      subst hC; ext x; simp
    · have instEmpty : IsEmpty (Fin m → X) := ⟨fun f ↦ hX.false (f ⟨0, hm⟩)⟩
      have huniv : (Set.univ : Set (Fin m → X)) = ⊥ :=
        Set.eq_empty_of_isEmpty (Set.univ : Set (Fin m → X))
      have hparts : (⊤ : Finpartition (Set.univ : Set (Fin m → X))).parts = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦ Finpartition.ne_bot _ hB
          ((Finset.mem_singleton.mp (parts_top_subset _ hB)).trans huniv)
      rw [hparts]
      simp only [Finset.notMem_empty, iff_false, not_exists]
      intro f _
      exact hX.false (Set.ne_empty_iff_nonempty.mp
        ((⊤ : Finpartition (Set.univ : Set X)).ne_bot (f ⟨0, hm⟩).property)).some
  · have hunivX : (Set.univ : Set X) ≠ ⊥ := Set.ne_empty_iff_nonempty.mpr ⟨x₀, Set.mem_univ _⟩
    have hunivM : (Set.univ : Set (Fin m → X)) ≠ ⊥ :=
      Set.ne_empty_iff_nonempty.mpr ⟨fun _ ↦ x₀, Set.mem_univ _⟩
    rw [parts_top hunivM, Finset.mem_singleton]
    refine ⟨fun ⟨f, hC⟩ ↦ ?_, fun hC ↦
      ⟨fun _ ↦ ⟨Set.univ, (parts_top hunivX).symm ▸ Finset.mem_singleton_self _⟩, ?_⟩⟩
    · subst hC; ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro i
      rw [Finset.mem_singleton.mp (Eq.subset (parts_top hunivX) (f i).property)]
      trivial
    · subst hC; ext x; simp

/-- `Finpartition.piFin m` commutes with binary infimum `⊓`. -/
theorem piFin_inf (m : ℕ) (P Q : Finpartition (Set.univ : Set X)) :
    piFin m (P ⊓ Q) = piFin m P ⊓ piFin m Q := by
  ext C
  simp only [mem_parts_piFin_iff, parts_inf, Set.bot_eq_empty, mem_erase, Finset.mem_image,
    mem_product, Prod.exists]
  constructor
  · rintro ⟨f, rfl⟩
    have hmem (i : Fin m) : ∃ ab ∈ P.parts ×ˢ Q.parts, ab.1 ∩ ab.2 = (f i).val :=
      Finset.mem_image.mp (Finset.mem_of_mem_erase (f i).property)
    choose ab hab hfi using hmem
    have hne : {x : Fin m → X | ∀ i : Fin m, x i ∈ (f i).val} ≠ ∅ := by
      choose x₀ hx₀ using fun i : Fin m ↦ Set.ne_empty_iff_nonempty.mp ((P ⊓ Q).ne_bot
          (f i).property)
      exact Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀⟩
    refine ⟨hne, {x | ∀ i, x i ∈ (ab i).1}, {x | ∀ i, x i ∈ (ab i).2},
      ⟨⟨fun i ↦ ⟨(ab i).1, (mem_product.mp (hab i)).1⟩, rfl⟩,
       ⟨fun i ↦ ⟨(ab i).2, (mem_product.mp (hab i)).2⟩, rfl⟩⟩, ?_⟩
    ext x; simp [← hfi, forall_and]
  · rintro ⟨hCne, _, _, ⟨⟨f, rfl⟩, ⟨g, rfl⟩⟩, rfl⟩
    have hne_i : ∀ i : Fin m, (f i).val ∩ (g i).val ≠ ∅ := fun i he ↦ by
      apply hCne; ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_and, not_forall]
      exact fun hf ↦ ⟨i, fun hg ↦ Set.notMem_empty (x i) (he ▸ ⟨hf i, hg⟩)⟩
    refine ⟨fun i ↦ ⟨(f i).val ∩ (g i).val, mem_erase.mpr
      ⟨hne_i i, Finset.mem_image.mpr ⟨((f i).val, (g i).val), mem_product.mpr ⟨(f i).property,
          (g i).property⟩,
        rfl⟩⟩⟩, ?_⟩
    ext x; simp [forall_and]

/-- Pullback of `Finpartition.piFin m P` along coordinatewise application of `φ : X → X`. -/
theorem piFin_preimage (m : ℕ) (P : Finpartition (Set.univ : Set X)) (φ : X → X) :
    (piFin m P).preimage (fun x i ↦ φ (x i)) = piFin m (P.preimage φ) := by
  ext C
  simp only [mem_parts_preimage_iff, mem_parts_piFin_iff]
  constructor
  · rintro ⟨hCne, _, ⟨f, rfl⟩, rfl⟩
    have hne : ∀ i : Fin m, φ ⁻¹' (f i).val ≠ ∅ := fun i he ↦ by
      apply hCne; ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall]
      exact ⟨i, fun (hmem : x i ∈ φ ⁻¹' (f i).val) ↦ (he ▸ hmem : x i ∈ (∅ : Set X))⟩
    refine ⟨fun i ↦ ⟨φ ⁻¹' (f i).val, mem_parts_preimage_iff.mpr ⟨hne i, (f i).val,
        (f i).property, rfl⟩⟩,
      rfl⟩
  · rintro ⟨g, rfl⟩
    choose A hA hpre using fun i : Fin m ↦ (mem_parts_preimage_iff.mp (g i).property).2
    choose x₀ hx₀ using fun i : Fin m ↦
      Set.ne_empty_iff_nonempty.mp ((P.preimage φ).ne_bot (g i).property)
    refine ⟨Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀⟩, {y | ∀ i : Fin m, y i ∈ A i},
      ⟨fun i ↦ ⟨A i, hA i⟩, rfl⟩, ?_⟩
    ext x; simp [← hpre]

/-- Group refinement commutes with `Finpartition.piFin m`. -/
theorem piFin_groupRefinement {G : Type*} [Group G] [MulAction G X] (m : ℕ)
    (P : Finpartition (Set.univ : Set X)) (E : Finset G) :
    (piFin m P).groupRefinement E = piFin m (P.groupRefinement E) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert g E _ ih =>
    rw [groupRefinement_insert, groupRefinement_insert, ih, piFin_inf, ← piFin_preimage]
    rfl

end PiFin

end Finpartition

namespace MeasureTheory

section ShearerAndFoelner

private lemma partitionEntropy_infFin_aux {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] :
    ∀ (n : ℕ) (P : Fin n → Finpartition (Set.univ : Set X)),
      partitionEntropy μ (Finpartition.infFin n P) =
        ∑ i : Fin n, condPartitionEntropy μ (P i)
          (Finpartition.infFin i.val fun j : Fin i.val ↦ P (Fin.castLT j (lt_trans j.isLt i.isLt)))
  | 0, P => by simp
  | n + 1, P => by
    rw [Finpartition.infFin_succ, inf_comm, partitionEntropy_inf_eq_add_condPartitionEntropy,
      Fin.sum_univ_castSucc, partitionEntropy_infFin_aux (μ := μ) n fun j : Fin n ↦ P j.castSucc]
    congr 1

/-- Telescoping chain rule for `Finpartition.infFin`. -/
theorem partitionEntropy_infFin_eq_sum {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ)
    (P : Fin n → Finpartition (Set.univ : Set X)) :
    partitionEntropy μ (Finpartition.infFin n P) =
      ∑ i : Fin n, condPartitionEntropy μ (P i)
        (Finpartition.infFin i.val fun j : Fin i.val ↦ P (Fin.castLT j (lt_trans j.isLt i.isLt))) :=
  partitionEntropy_infFin_aux n P

private lemma sum_condPartitionEntropy_subset_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ)
    (P : Fin n → Finpartition (Set.univ : Set X))
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A) (F : Finset (Fin n)) :
    ∑ i ∈ F, condPartitionEntropy μ (P i)
        (Finpartition.infFin i.val fun j : Fin i.val ↦ P (Fin.castLT j (lt_trans j.isLt i.isLt))) ≤
      partitionEntropy μ (F.inf P) := by
  classical
  let k : ℕ := F.card
  let e : Fin k ↪o Fin n := F.orderEmbOfFin rfl
  have hF_eq : F = Finset.univ.image e := by ext x; simp [e]
  have hinf_eq : F.inf P = Finpartition.infFin k (fun a : Fin k ↦ P (e a)) := by
    rw [hF_eq, Finset.inf_image, Finpartition.infFin_def]
    rfl
  rw [hinf_eq, partitionEntropy_infFin_eq_sum k (fun a : Fin k ↦ P (e a)), hF_eq,
    Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.sum_le_sum fun a _ ↦ condPartitionEntropy_mono_right (hP (e a))
    (fun _ ↦ Finpartition.measurableSet_of_mem_infFin fun j _ ↦ hP _ _) ?_
  refine Finset.le_inf fun b _ ↦ ?_
  have hlt : (e (Fin.castLT b (lt_trans b.isLt a.isLt))).val < (e a).val := e.strictMono b.isLt
  exact Finset.inf_le (f := fun j : Fin (e a).val ↦ P (Fin.castLT j (lt_trans j.isLt (e a).isLt)))
    (Finset.mem_univ ⟨(e (Fin.castLT b (lt_trans b.isLt a.isLt))).val, hlt⟩)

/-- **Shearer's inequality** for finite measurable partitions on a probability space: if every
index `i : Fin n` belongs to at least `k` of the subsets `F s` (`s ∈ S`), then
`k * H_μ(⨅ i, P i) ≤ ∑ s ∈ S, H_μ(⨅ i ∈ F s, P i)`. -/
theorem shearer_partitionEntropy_le {X ι : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] (n : ℕ)
    (P : Fin n → Finpartition (Set.univ : Set X))
    (hP : ∀ i, ∀ A ∈ (P i).parts, MeasurableSet A)
    (S : Finset ι) (F : ι → Finset (Fin n)) (k : ℕ)
    (hk : ∀ i : Fin n, k ≤ (S.filter fun s ↦ i ∈ F s).card) :
    (k : ℝ) * partitionEntropy μ (Finpartition.infFin n P) ≤
      ∑ s ∈ S, partitionEntropy μ ((F s).inf P) := by
  classical
  let R (i : Fin n) : Finpartition (Set.univ : Set X) :=
    Finpartition.infFin i.val fun j : Fin i.val ↦ P (Fin.castLT j (lt_trans j.isLt i.isLt))
  have hR_meas (i : Fin n) : ∀ B ∈ (R i).parts, MeasurableSet B :=
    fun _ ↦ Finpartition.measurableSet_of_mem_infFin fun j _ ↦ hP _ _
  have hcond_nn (i : Fin n) : 0 ≤ condPartitionEntropy μ (P i) (R i) :=
    condPartitionEntropy_nonneg (hP i) (hR_meas i)
  calc (k : ℝ) * partitionEntropy μ (Finpartition.infFin n P)
      = ∑ i : Fin n, (k : ℝ) * condPartitionEntropy μ (P i) (R i) := by
          rw [partitionEntropy_infFin_eq_sum, Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ((S.filter fun s ↦ i ∈ F s).card : ℝ) *
          condPartitionEntropy μ (P i) (R i) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hk i)) (hcond_nn i)
    _ = ∑ i : Fin n, ∑ _s ∈ S.filter (fun s ↦ i ∈ F s), condPartitionEntropy μ (P i) (R i) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ s ∈ S, ∑ i ∈ F s, condPartitionEntropy μ (P i) (R i) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_ite_mem, Finset.univ_inter]
    _ ≤ ∑ s ∈ S, partitionEntropy μ ((F s).inf P) :=
        Finset.sum_le_sum fun s _ ↦ sum_condPartitionEntropy_subset_le n P hP (F s)

private lemma groupRefinement_image_mul_right {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq G] (P : Finpartition (Set.univ : Set X)) (K : Finset G) (g : G) :
    P.groupRefinement (K.image (· * g)) = (P.groupRefinement K).preimage (g • ·) := by
  induction K using Finset.induction_on with
  | empty => simp
  | insert k K _ ih =>
    rw [Finset.image_insert, Finpartition.groupRefinement_insert,
      Finpartition.groupRefinement_insert, Finpartition.preimage_inf, ih,
      ← Finpartition.preimage_comp]
    congr 1
    have hcomp : ((k • ·) ∘ (g • ·) : X → X) = ((k * g) • ·) :=
      funext fun x ↦ (mul_smul k g x).symm
    rw [hcomp]

private lemma card_inv_mul_finset_le {G : Type*} [Group G] [DecidableEq G]
    (K E : Finset G) (k₀ : G) :
    (K.image Inv.inv * E).card ≤ E.card + ∑ k ∈ K, (((k₀ * k⁻¹) • E) ∆ E).card := by
  have hsub : K.image Inv.inv * E ⊆
      (k₀⁻¹ • E) ∪ K.biUnion (fun k ↦ (k⁻¹ • E) \ (k₀⁻¹ • E)) := by
    intro x hx
    obtain ⟨u, hu, e, he, rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu
    by_cases hmem : k⁻¹ * e ∈ k₀⁻¹ • E
    · exact Finset.mem_union_left _ hmem
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk,
        Finset.mem_sdiff.mpr ⟨Finset.mem_smul_finset.mpr ⟨e, he, rfl⟩, hmem⟩⟩)
  have hcard_k₀ : (k₀⁻¹ • E).card = E.card := Finset.card_smul_finset k₀⁻¹ E
  have hcard_diff (k : G) : ((k⁻¹ • E) \ (k₀⁻¹ • E)).card ≤ (((k₀ * k⁻¹) • E) ∆ E).card := by
    have himg : (k⁻¹ • E) \ (k₀⁻¹ • E) = k₀⁻¹ • (((k₀ * k⁻¹) • E) \ E) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_smul_finset, smul_eq_mul]
      constructor
      · rintro ⟨⟨e, he, rfl⟩, hnot⟩
        refine ⟨k₀ * (k⁻¹ * e),
          ⟨⟨e, he, by group⟩, fun he' ↦ hnot ⟨k₀ * (k⁻¹ * e), he', by group⟩⟩, by group⟩
      · rintro ⟨y, ⟨⟨e, he, hy⟩, hyE⟩, rfl⟩
        have hye : y = k₀ * (k⁻¹ * e) := by rw [← hy]; group
        subst hye
        exact ⟨⟨e, he, by group⟩, fun ⟨e', he', heq⟩ ↦ hyE (by
          have : k₀ * (k⁻¹ * e) = e' := by simpa [mul_assoc] using (congr_arg (k₀ * ·) heq).symm
          rwa [this])⟩
    rw [himg, Finset.card_smul_finset]
    exact Finset.card_le_card fun _ hx ↦
      Finset.mem_symmDiff.mpr (Or.inl ⟨(Finset.mem_sdiff.mp hx).1, (Finset.mem_sdiff.mp hx).2⟩)
  calc (K.image Inv.inv * E).card
      ≤ ((k₀⁻¹ • E) ∪ K.biUnion (fun k ↦ (k⁻¹ • E) \ (k₀⁻¹ • E))).card :=
          Finset.card_le_card hsub
    _ ≤ (k₀⁻¹ • E).card + (K.biUnion (fun k ↦ (k⁻¹ • E) \ (k₀⁻¹ • E))).card :=
          Finset.card_union_le _ _
    _ ≤ E.card + ∑ k ∈ K, ((k⁻¹ • E) \ (k₀⁻¹ • E)).card := by
          rw [hcard_k₀]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ E.card + ∑ k ∈ K, (((k₀ * k⁻¹) • E) ∆ E).card :=
          Nat.add_le_add_left (Finset.sum_le_sum fun k _ ↦ hcard_diff k) _

private lemma partitionEntropy_groupRefinement_shearer_le {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq G] [MeasurableSpace X] [MeasurableConstSMul G X] {μ : Measure X}
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ] {P : Finpartition (Set.univ : Set X)}
    (hP : ∀ A ∈ P.parts, MeasurableSet A) {K : Finset G} {k₀ : G} (hk₀ : k₀ ∈ K)
    {E : Finset G} (hEne : E.Nonempty) :
    partitionEntropy μ (P.groupRefinement E) / (E.card : ℝ) ≤
      (1 + ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) / (E.card : ℝ)) *
        (partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ)) := by
  let eE : E ≃ Fin E.card := Fintype.equivFinOfCardEq (Fintype.card_coe E)
  let Q : Fin E.card → Finpartition (Set.univ : Set X) :=
    fun i ↦ P.preimage (((eE.symm i : E) : G) • ·)
  have hQ_meas (i : Fin E.card) : ∀ A ∈ (Q i).parts, MeasurableSet A :=
    fun _ ↦ Finpartition.measurableSet_of_mem_preimage hP (measurable_const_smul _)
  have hinf_eq : Finpartition.infFin E.card Q = P.groupRefinement E := by
    rw [Finpartition.infFin_def, Finpartition.groupRefinement_def]
    refine le_antisymm
      (Finset.le_inf fun e he ↦ (Finset.inf_le (Finset.mem_univ (eE ⟨e, he⟩))).trans_eq
        (by simp [Q]))
      (Finset.le_inf fun i _ ↦ Finset.inf_le (eE.symm i).property)
  let S : Finset G := K.image Inv.inv * E
  let F : G → Finset (Fin E.card) :=
    fun g ↦ ((K.image (· * g)) ∩ E).attach.image fun e ↦ eE ⟨e.val,
        (Finset.mem_inter.mp e.property).2⟩
  have hk_cov : ∀ i : Fin E.card, K.card ≤ (S.filter fun g ↦ i ∈ F g).card := fun i ↦ by
    let e : G := ((eE.symm i : E) : G)
    have heE : e ∈ E := (eE.symm i).property
    let φ : K → G := fun k ↦ (k : G)⁻¹ * e
    have hφ_inj : Function.Injective φ := fun k₁ k₂ h ↦ Subtype.ext <|
      inv_injective (mul_right_cancel (b := e) h)
    have hφ_mem : ∀ k : K, φ k ∈ S.filter fun g ↦ i ∈ F g := fun k ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.mem_mul.mpr
        ⟨(k : G)⁻¹, Finset.mem_image_of_mem Inv.inv k.property, e, heE, rfl⟩, ?_⟩
      have he_mem : e ∈ (K.image (· * φ k)) ∩ E := Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨k.val, k.property, by simp [φ]⟩, heE⟩
      refine Finset.mem_image.mpr ⟨⟨e, he_mem⟩, Finset.mem_attach _ _, ?_⟩
      simp [e]
    calc K.card = Fintype.card K := (Fintype.card_coe K).symm
      _ ≤ Fintype.card (S.filter fun g ↦ i ∈ F g) :=
          Fintype.card_le_of_injective (fun k ↦ ⟨φ k, hφ_mem k⟩) fun k₁ k₂ h ↦
            hφ_inj (congrArg Subtype.val h)
      _ = (S.filter fun g ↦ i ∈ F g).card := Fintype.card_coe _
  have hterm_le (g : G) :
      partitionEntropy μ ((F g).inf Q) ≤ partitionEntropy μ (P.groupRefinement K) := by
    have hFg_eq : (F g).inf Q = P.groupRefinement ((K.image (· * g)) ∩ E) := by
      rw [Finpartition.groupRefinement_def]
      refine le_antisymm
        (Finset.le_inf fun e he ↦ (Finset.inf_le (Finset.mem_image.mpr
          ⟨⟨e, he⟩, Finset.mem_attach _ _, rfl⟩)).trans_eq (by simp [Q]))
        (Finset.le_inf fun i hi ↦ by
          obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hi
          exact (Finset.inf_le he).trans_eq (by simp [Q]))
    have hPK_meas : ∀ A ∈ (P.groupRefinement K).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP K
    calc partitionEntropy μ ((F g).inf Q)
        = partitionEntropy μ (P.groupRefinement ((K.image (· * g)) ∩ E)) := by rw [hFg_eq]
      _ ≤ partitionEntropy μ (P.groupRefinement (K.image (· * g))) :=
          partitionEntropy_anti
            (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP _)
            (P.groupRefinement_anti_subset Finset.inter_subset_left)
      _ = partitionEntropy μ ((P.groupRefinement K).preimage (g • ·)) := by
          rw [groupRefinement_image_mul_right]
      _ = partitionEntropy μ (P.groupRefinement K) :=
          (measurePreserving_smul g μ).partitionEntropy_preimage hPK_meas
  have hshearer : (K.card : ℝ) * partitionEntropy μ (P.groupRefinement E) ≤
      (S.card : ℝ) * partitionEntropy μ (P.groupRefinement K) := by
    rw [← hinf_eq]
    refine (shearer_partitionEntropy_le E.card Q hQ_meas S F K.card hk_cov).trans ?_
    exact (Finset.sum_le_sum fun g _ ↦ hterm_le g).trans_eq (by simp [nsmul_eq_mul])
  have hS_real :
      (S.card : ℝ) ≤ (E.card : ℝ) + ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) := by
    exact_mod_cast card_inv_mul_finset_le K E k₀
  have hK_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨k₀, hk₀⟩)
  have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hEne.card_pos
  have hPK_nn : 0 ≤ partitionEntropy μ (P.groupRefinement K) := partitionEntropy_nonneg _
  have hmul_le : (K.card : ℝ) * partitionEntropy μ (P.groupRefinement E) ≤
      ((E.card : ℝ) + ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ)) *
        partitionEntropy μ (P.groupRefinement K) :=
    hshearer.trans (mul_le_mul_of_nonneg_right hS_real hPK_nn)
  rw [div_le_iff₀ hE_pos]
  calc partitionEntropy μ (P.groupRefinement E)
      ≤ (((E.card : ℝ) + ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ)) *
          partitionEntropy μ (P.groupRefinement K)) / (K.card : ℝ) :=
          (le_div_iff₀' hK_pos).mpr hmul_le
    _ = (E.card : ℝ) * (partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ)) +
          ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) *
            (partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ)) := by
          rw [add_mul, add_div, mul_div_assoc, mul_div_assoc, Finset.sum_mul]
    _ = (1 + ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) / (E.card : ℝ)) *
          (partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ)) * (E.card : ℝ) := by
          rw [add_mul, one_mul, Finset.sum_mul, add_mul, Finset.sum_mul]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun k _ ↦ ?_
            field_simp [hE_pos.ne']

/-- **Finite-block invariance of amenable dynamical partition entropy**: if `G` possesses Følner
sets and `1 ∈ H`, then `h_μ(G, P^H) = h_μ(G, P)`. -/
theorem amenablePartitionEntropy_groupRefinement {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] (hG : TauCeti.HasFoelnerSets G)
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A)
    (H : Finset G) (h1 : (1 : G) ∈ H) :
    amenablePartitionEntropy G μ (P.groupRefinement H) = amenablePartitionEntropy G μ P := by
  classical
  refine le_antisymm ?_ (le_amenablePartitionEntropy_iff.mpr fun F hF ↦ ?_)
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlt : amenablePartitionEntropy G μ P < amenablePartitionEntropy G μ P + ε / 2 := by
      linarith
    have hbdd : BddBelow
        ((fun E : Finset G ↦ partitionEntropy μ (P.groupRefinement E) / (E.card : ℝ)) ''
          {E : Finset G | E.Nonempty}) :=
      ⟨0, by rintro _ ⟨E, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)⟩
    obtain ⟨_, ⟨K, hKne, rfl⟩, hK_lt⟩ :=
      (csInf_lt_iff hbdd ⟨_, ⟨{1}, Finset.singleton_nonempty 1, rfl⟩⟩).mp hlt
    obtain ⟨k₀, hk₀⟩ := hKne
    obtain ⟨H₀, hH₀_eq⟩ : ∃ H₀ : ℝ, H₀ = partitionEntropy μ P := ⟨_, rfl⟩
    have hH₀_nn : 0 ≤ H₀ := hH₀_eq ▸ partitionEntropy_nonneg P
    obtain ⟨qK, hqK_eq⟩ : ∃ qK : ℝ, qK = partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ) :=
      ⟨_, rfl⟩
    have hK_nn : 0 ≤ qK := hqK_eq ▸ div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)
    let T : Finset G := (K.image fun k ↦ k₀ * k⁻¹) ∪ H
    have hden_pos : 0 < (K.card : ℝ) * (qK + 1) + (H.card : ℝ) * (H₀ + 1) + 1 := by positivity
    let δ : ℝ := (ε / 2) / ((K.card : ℝ) * (qK + 1) + (H.card : ℝ) * (H₀ + 1) + 1)
    have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
    obtain ⟨E, hEne, hFoel⟩ := (TauCeti.hasFoelnerSets_iff.mp hG) T δ hδ_pos
    have hE_pos : (0 : ℝ) < E.card := Nat.cast_pos.mpr hEne.card_pos
    have hE_sub : E ⊆ H * E := fun e he ↦ Finset.mem_mul.mpr ⟨1, h1, e, he, one_mul e⟩
    have hHE_eq : H * E = E ∪ ((H * E) \ E) := (Finset.union_sdiff_of_subset hE_sub).symm
    have hdiff_sub : (H * E) \ E ⊆ H.biUnion fun h ↦ (h • E) ∆ E := fun x hx ↦ by
      obtain ⟨hxHE, hxE⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨h, hhH, e, heE, rfl⟩ := Finset.mem_mul.mp hxHE
      exact Finset.mem_biUnion.mpr ⟨h, hhH, Finset.mem_symmDiff.mpr
        (Or.inl ⟨Finset.mem_smul_finset.mpr ⟨e, heE, rfl⟩, hxE⟩)⟩
    have hdiff_real : (((H * E) \ E).card : ℝ) ≤ (H.card : ℝ) * (δ * (E.card : ℝ)) := by
      have hnat : ((H * E) \ E).card ≤ ∑ h ∈ H, ((h • E) ∆ E).card :=
        (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
      exact ((Nat.cast_le.mpr hnat).trans (by
        push_cast
        exact Finset.sum_le_sum fun h hh ↦
          (hFoel h (Finset.mem_union_right _ hh)).le)).trans_eq (by simp [nsmul_eq_mul])
    have hPE_meas : ∀ A ∈ (P.groupRefinement E).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP E
    have hPdiff_meas : ∀ A ∈ (P.groupRefinement ((H * E) \ E)).parts, MeasurableSet A :=
      fun _ ↦ P.measurableSet_of_mem_groupRefinement hP ((H * E) \ E)
    have hPdiff_le : partitionEntropy μ (P.groupRefinement ((H * E) \ E)) ≤
        (((H * E) \ E).card : ℝ) * H₀ := by
      have h1' := partitionEntropy_groupRefinement_le_add (G := G) (μ := μ)
        (P := ⊤) (Q := P) (fun _ hA ↦
          (Finset.mem_singleton.mp (Finpartition.parts_top_subset _ hA)) ▸ MeasurableSet.univ)
        hP ((H * E) \ E)
      have hcond_top : condPartitionEntropy μ P (⊤ : Finpartition (Set.univ : Set X)) = H₀ := by
        rw [condPartitionEntropy_def, inf_top_eq, partitionEntropy_top, sub_zero, hH₀_eq]
      have htop_eq : (⊤ : Finpartition (Set.univ : Set X)).groupRefinement ((H * E) \ E) = ⊤ := by
        rw [Finpartition.groupRefinement_def]
        exact le_antisymm le_top (Finset.le_inf fun g _ ↦ by simp)
      rw [htop_eq, partitionEntropy_top, zero_add, hcond_top] at h1'
      exact h1'
    have hunion_eq :
        P.groupRefinement (H * E) = P.groupRefinement E ⊓ P.groupRefinement ((H * E) \ E) := by
      conv_lhs => rw [hHE_eq, Finpartition.groupRefinement_union]
    have hPHE_le : partitionEntropy μ ((P.groupRefinement H).groupRefinement E) ≤
        partitionEntropy μ (P.groupRefinement E) + (((H * E) \ E).card : ℝ) * H₀ := by
      calc partitionEntropy μ ((P.groupRefinement H).groupRefinement E)
          ≤ partitionEntropy μ (P.groupRefinement (H * E)) :=
              partitionEntropy_anti (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP (H * E))
                (P.groupRefinement_mul_le H E)
        _ = partitionEntropy μ (P.groupRefinement E ⊓ P.groupRefinement ((H * E) \ E)) := by
              rw [hunion_eq]
        _ ≤ partitionEntropy μ (P.groupRefinement E) +
              partitionEntropy μ (P.groupRefinement ((H * E) \ E)) :=
              partitionEntropy_inf_le_add hPE_meas hPdiff_meas
        _ ≤ partitionEntropy μ (P.groupRefinement E) + (((H * E) \ E).card : ℝ) * H₀ :=
              add_le_add le_rfl hPdiff_le
    have hshearer := partitionEntropy_groupRefinement_shearer_le (G := G) (μ := μ) hP hk₀ hEne
    have hsum_foel : ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) / (E.card : ℝ) ≤
        (K.card : ℝ) * δ := by
      calc ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) / (E.card : ℝ)
          ≤ ∑ _k ∈ K, δ := Finset.sum_le_sum fun k hk ↦ (div_le_iff₀ hE_pos).mpr
              (hFoel (k₀ * k⁻¹) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))).le
        _ = (K.card : ℝ) * δ := by simp [nsmul_eq_mul]
    have hdiv_le : partitionEntropy μ ((P.groupRefinement H).groupRefinement E) / (E.card : ℝ) ≤
        qK + δ * ((K.card : ℝ) * (qK + 1) + (H.card : ℝ) * (H₀ + 1) + 1) := by
      have hdiff_div : (((H * E) \ E).card : ℝ) * H₀ / (E.card : ℝ) ≤ (H.card : ℝ) * δ * H₀ := by
        rw [div_le_iff₀ hE_pos]
        exact (mul_le_mul_of_nonneg_right hdiff_real hH₀_nn).trans_eq (by ring)
      have h1'' : partitionEntropy μ ((P.groupRefinement H).groupRefinement E) / (E.card : ℝ) ≤
          (1 + (K.card : ℝ) * δ) * qK + (H.card : ℝ) * δ * H₀ := by
        calc partitionEntropy μ ((P.groupRefinement H).groupRefinement E) / (E.card : ℝ)
            ≤ (partitionEntropy μ (P.groupRefinement E) +
                (((H * E) \ E).card : ℝ) * H₀) / (E.card : ℝ) :=
                div_le_div_of_nonneg_right hPHE_le hE_pos.le
          _ = partitionEntropy μ (P.groupRefinement E) / (E.card : ℝ) +
                (((H * E) \ E).card : ℝ) * H₀ / (E.card : ℝ) := add_div _ _ _
          _ ≤ (1 + ∑ k ∈ K, ((((k₀ * k⁻¹) • E) ∆ E).card : ℝ) / (E.card : ℝ)) * qK +
                (H.card : ℝ) * δ * H₀ := add_le_add (hqK_eq ▸ hshearer) hdiff_div
          _ ≤ (1 + (K.card : ℝ) * δ) * qK + (H.card : ℝ) * δ * H₀ :=
                add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum_foel) hK_nn) le_rfl
      have hK_nat_nn : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
      have hH_nat_nn : (0 : ℝ) ≤ H.card := Nat.cast_nonneg _
      nlinarith
    have hδ_eq : δ * ((K.card : ℝ) * (qK + 1) + (H.card : ℝ) * (H₀ + 1) + 1) = ε / 2 := by
      dsimp only [δ]; exact div_mul_cancel₀ _ hden_pos.ne'
    have hinf_le := amenablePartitionEntropy_le_div (G := G) (μ := μ) (P.groupRefinement H) hEne
    linarith
  · have hPH_le_P : P.groupRefinement H ≤ P :=
      (P.groupRefinement_le_preimage h1).trans_eq (by simp)
    have hle : partitionEntropy μ (P.groupRefinement F) ≤
        partitionEntropy μ ((P.groupRefinement H).groupRefinement F) :=
      partitionEntropy_anti
        (fun _ ↦ (P.groupRefinement H).measurableSet_of_mem_groupRefinement
          (fun _ ↦ P.measurableSet_of_mem_groupRefinement hP H) F)
        (Finpartition.groupRefinement_mono hPH_le_P F)
    exact (amenablePartitionEntropy_le_div (G := G) (μ := μ) P hF).trans
      (div_le_div_of_nonneg_right hle (Nat.cast_nonneg _))

/-- Along any Følner sequence `F : ℕ → Finset G`, `H_μ(P^{F n}) / |F n|` converges to
`amenablePartitionEntropy G μ P`. -/
theorem tendsto_partitionEntropy_div_of_isFoelner {G X : Type*} [Group G] [MulAction G X]
    [MeasurableSpace X] [MeasurableConstSMul G X] [MeasurableSpace G]
    [MeasurableSingletonClass G] {F : ℕ → Finset G} (hFne : ∀ n, (F n).Nonempty)
    (hFoel : IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)))
    {μ : Measure X} [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]
    {P : Finpartition (Set.univ : Set X)} (hP : ∀ A ∈ P.parts, MeasurableSet A) :
    Tendsto (fun n : ℕ ↦ partitionEntropy μ (P.groupRefinement (F n)) / ((F n).card : ℝ))
      atTop (𝓝 (amenablePartitionEntropy G μ P)) := by
  classical
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlt : amenablePartitionEntropy G μ P < amenablePartitionEntropy G μ P + ε / 2 := by
    linarith
  have hbdd : BddBelow
      ((fun E : Finset G ↦ partitionEntropy μ (P.groupRefinement E) / (E.card : ℝ)) ''
        {E : Finset G | E.Nonempty}) :=
    ⟨0, by rintro _ ⟨E, _, rfl⟩; exact div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)⟩
  obtain ⟨_, ⟨K, hKne, rfl⟩, hK_lt⟩ :=
    (csInf_lt_iff hbdd ⟨_, ⟨{1}, Finset.singleton_nonempty 1, rfl⟩⟩).mp hlt
  obtain ⟨k₀, hk₀⟩ := hKne
  obtain ⟨qK, hqK_eq⟩ : ∃ qK : ℝ, qK = partitionEntropy μ (P.groupRefinement K) / (K.card : ℝ) :=
    ⟨_, rfl⟩
  have hqK_nn : 0 ≤ qK := hqK_eq ▸ div_nonneg (partitionEntropy_nonneg _) (Nat.cast_nonneg _)
  have hK_pos : (0 : ℝ) < K.card := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨k₀, hk₀⟩)
  have hden_pos : 0 < (K.card : ℝ) * (qK + 1) := by positivity
  let δ : ℝ := (ε / 2) / ((K.card : ℝ) * (qK + 1))
  have hδ_pos : 0 < δ := div_pos (half_pos hε) hden_pos
  have hev : ∀ᶠ n in atTop, ∀ k ∈ K,
      ((((k₀ * k⁻¹) • F n) ∆ F n).card : ℝ) < δ * ((F n).card : ℝ) :=
    (eventually_all_finset K).mpr fun k _ ↦
      ((hFoel.tendsto_card_smul_symmDiff_div_card (k₀ * k⁻¹)).eventually
        (gt_mem_nhds hδ_pos)).mono fun n hn ↦
          (div_lt_iff₀ (Nat.cast_pos.mpr (hFne n).card_pos)).mp hn
  filter_upwards [hev] with n hn
  have hFn_pos : (0 : ℝ) < (F n).card := Nat.cast_pos.mpr (hFne n).card_pos
  have hlb : amenablePartitionEntropy G μ P ≤
      partitionEntropy μ (P.groupRefinement (F n)) / ((F n).card : ℝ) :=
    amenablePartitionEntropy_le_div (G := G) (μ := μ) P (hFne n)
  have hsh := partitionEntropy_groupRefinement_shearer_le (G := G) (μ := μ) hP hk₀ (hFne n)
  have hsum_le : ∑ k ∈ K, ((((k₀ * k⁻¹) • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ) ≤
      (K.card : ℝ) * δ :=
    (Finset.sum_le_sum fun k hk ↦ (div_le_iff₀ hFn_pos).mpr (hn k hk).le).trans_eq
      (by simp [nsmul_eq_mul])
  have hub : partitionEntropy μ (P.groupRefinement (F n)) / ((F n).card : ℝ) ≤
      qK + (ε / 2) := by
    calc partitionEntropy μ (P.groupRefinement (F n)) / ((F n).card : ℝ)
        ≤ (1 + ∑ k ∈ K, ((((k₀ * k⁻¹) • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) * qK :=
            hqK_eq ▸ hsh
      _ ≤ (1 + (K.card : ℝ) * δ) * qK :=
          mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum_le) hqK_nn
      _ = qK + ((K.card : ℝ) * δ) * qK := by ring
      _ ≤ qK + ε / 2 := add_le_add le_rfl (by
          dsimp only [δ]
          rw [show (K.card : ℝ) * ((ε / 2) / ((K.card : ℝ) * (qK + 1))) * qK =
              (ε / 2) * (qK / (qK + 1)) by field_simp [hK_pos.ne']]
          exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr
            (by linarith)))
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end ShearerAndFoelner

end MeasureTheory

namespace TauCeti.HasFoelnerSets

/-- Every countable group possessing Følner sets admits an explicit sequential Følner sequence of
finite nonempty subsets `F : ℕ → Finset G`. -/
theorem exists_isFoelner_seq {G : Type*} [Group G] [Countable G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (hG : TauCeti.HasFoelnerSets G) :
    ∃ F : ℕ → Finset G, (∀ n, (F n).Nonempty) ∧
      IsFoelner G (Measure.count : Measure G) atTop (fun n ↦ (F n : Set G)) := by
  classical
  obtain ⟨F, hFne, hFoel⟩ := TauCeti.hasFoelnerSets_iff_exists_seq.mp hG
  refine ⟨F, hFne, Eventually.of_forall fun n ↦ (F n).measurableSet,
    Eventually.of_forall fun n ↦ by simp [Measure.count_apply_finset, (hFne n).ne_empty],
    Eventually.of_forall fun n ↦ by simp [Measure.count_apply_finset], fun g ↦ ?_⟩
  have hcoe : (fun n : ℕ ↦ (Measure.count : Measure G) ((g • (F n : Set G)) ∆ (F n : Set G)) /
      (Measure.count : Measure G) (F n : Set G)) =
      fun n : ℕ ↦ ENNReal.ofReal ((((g • F n) ∆ F n).card : ℝ) / ((F n).card : ℝ)) := by
    ext n
    rw [← Finset.coe_smul_finset, ← Finset.coe_symmDiff, Measure.count_apply_finset,
      Measure.count_apply_finset, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (hFne n).card_pos),
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcoe, ← ENNReal.ofReal_zero]
  exact ENNReal.tendsto_ofReal (hFoel g)

end TauCeti.HasFoelnerSets

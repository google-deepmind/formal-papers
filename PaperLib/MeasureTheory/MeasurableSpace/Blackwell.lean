/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountable

import PaperLib.MeasureTheory.MeasurableSpace.CountableCocountableReal

/-!
# Blackwell's Atom Theorem and Countably Generated Sub-$\sigma$-Algebras

This module develops the measurable-atom theory of countably generated sub-$\sigma$-algebras and
proves Blackwell's theorem (Blackwell 1956, Cor. 1) on standard Borel spaces together with
measure-relative variants, all under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `MeasurableSpace.IsCountablyGeneratedUnder`: a $\sigma$-algebra $m$ on $\alpha$ is countably
  generated under a measure $\mu$ if there exists an $m$-measurable full-measure subset
  $C \subseteq \alpha$ ($\mu(C^c) = 0$) whose trace $\sigma$-algebra $m|_C$ is countably generated.
- `MeasurableSpace.IsCountablyPartitionGeneratedUnder`: a $\sigma$-algebra $m$ on $\alpha$ is
  countably partition-generated under $\mu$ if there exists an $m$-measurable full-measure subset
  $C \subseteq \alpha$ partitioned into a countable pairwise disjoint $m$-measurable family whose
  trace generates $m|_C$.

## Main results

- **Measurable atoms and traces**: `MeasurableSpace.measurableAtom_eq_iff_forall_measurableSet`,
  `MeasurableSpace.measurableAtom_anti`, `MeasurableSpace.measurableAtom_comap`,
  `MeasurableSpace.measurableAtom_comap_subtypeVal`,
  `MeasurableSpace.measurableAtom_image_comap_subtypeVal_eq`,
  `MeasurableSpace.measurableSet_measurableAtom_of_countablyGenerated_comap`,
  `MeasurableSpace.comap_val_le_iff_inter_eq`, `MeasurableSpace.comap_val_eq_iff_inter_eq`,
  `MeasurableSpace.measurableAtom_generateFrom_partition`,
  `MeasurableSpace.measurableAtom_countableCocountable`.
- **Blackwell's equality and refinement theorems**:
  `MeasurableSpace.measurableSpace_eq_of_forall_measurableAtom_eq`,
  `MeasurableSpace.measurableSpace_comap_val_eq_of_forall_measurableAtom_eq`,
  `MeasurableSpace.measurableSpace_comap_val_eq_of_forall_measurableAtom_inter_eq`,
  `MeasurableSpace.measurableSpace_le_of_forall_measurableAtom_subset`,
  `MeasurableSpace.measurableSpace_comap_val_le_of_forall_measurableAtom_subset`.
- **Measure-relative countable and partition generation**:
  `MeasurableSpace.isCountablyGeneratedUnder_iff_prob`,
  `MeasurableSpace.IsCountablyGeneratedUnder.exists_measure_eq_one`,
  `MeasurableSpace.IsCountablyGeneratedUnder.of_countablyGenerated`,
  `MeasurableSpace.isCountablyGeneratedUnder_congr_measure`,
  `MeasurableSpace.isCountablyGeneratedUnder_congr_comap_val`,
  `MeasurableSpace.IsCountablyGeneratedUnder.ae_measurableSet_measurableAtom`,
  `MeasurableSpace.IsCountablyPartitionGeneratedUnder.isCountablyGeneratedUnder`,
  `MeasurableSpace.isCountablyPartitionGeneratedUnder_iff_prob`,
  `MeasurableSpace.isCountablyPartitionGeneratedUnder_congr_measure`,
  `MeasurableSpace.isCountablyPartitionGeneratedUnder_congr_comap_val`,
  `MeasurableSpace.IsCountablyPartitionGeneratedUnder.restrict_subset`,
  `MeasurableSpace.not_isCountablyPartitionGeneratedUnder_of_nullSingletonClass`.
- **Almost-everywhere Blackwell theorems**:
  `MeasurableSpace.exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder`,
  `MeasurableSpace.eventuallyMeasurableSpace_eq_of_isCountablyGeneratedUnder`.
- **Real-line positive and sharpness results**:
  `MeasurableSpace.generateFrom_Ioo_rat_eq_borel`,
  `MeasurableSpace.exists_same_measurableAtom_ne_of_not_countablyGenerated`,
  `MeasurableSpace.exists_isCountablyGeneratedUnder_not_countablyGenerated`.

## References

- D. Blackwell, *On a class of probability spaces*, in *Proceedings of the Third Berkeley Symposium
  on Mathematical Statistics and Probability, Vol. II* (1956), University of California Press,
  pp. 1–6, doi:10.1525/9780520350670-004.
- G. W. Mackey, *Borel structure in groups and their duals*, Transactions of the American
  Mathematical Society **85** (1957), no. 1, 134–165, doi:10.1090/s0002-9947-1957-0089999-2.
- A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics **156**,
  Springer-Verlag, New York (1995), doi:10.1007/978-1-4612-4190-4, ISBN 0-387-94374-9.
- S. M. Srivastava, *A Course on Borel Sets*, Graduate Texts in Mathematics **180**,
  Springer-Verlag, New York (1998), doi:10.1007/b98956.
- V. I. Bogachev, *Measure Theory*, Springer-Verlag, Berlin (2007),
  doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* Hristo Sariev, *On some properties of probability kernels*, arXiv:2503.20489 (2025) (source
  licensed under CC BY 4.0).

## Tags

Blackwell theorem, measurable atom, standard Borel space, countably generated sigma-algebra,
trace sigma-algebra, countable partition
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace MeasurableSpace

/-! ### Measurable atoms, traces, and countable partitions -/

section AtomsAndTraces

variable {α β : Type*}

/-- Two points $x, y \in \alpha$ have identical $m$-measurable atoms if and only if every
$m$-measurable set either contains both or contains neither. -/
theorem measurableAtom_eq_iff_forall_measurableSet {m : MeasurableSpace α} {x y : α} :
    @measurableAtom α m x = @measurableAtom α m y ↔
      ∀ s, MeasurableSet[m] s → (x ∈ s ↔ y ∈ s) := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · constructor
    · intro hxs
      have hy : y ∈ @measurableAtom α m x := h ▸ @mem_measurableAtom_self α m y
      exact @mem_of_mem_measurableAtom α m x y hy s hs hxs
    · intro hys
      have hx : x ∈ @measurableAtom α m y := h.symm ▸ @mem_measurableAtom_self α m x
      exact @mem_of_mem_measurableAtom α m y x hx s hs hys
  · refine @measurableAtom_eq_of_mem α m x y ?_
    simp only [measurableAtom, mem_iInter]
    intro s hys hs
    exact (h s hs).mpr hys

/-- Measurable atoms are antitone with respect to $\sigma$-algebra inclusion: refining $m_1 \le m_2$
shrinks every atom. -/
theorem measurableAtom_anti {m₁ m₂ : MeasurableSpace α} (hm : m₁ ≤ m₂) (x : α) :
    @measurableAtom α m₂ x ⊆ @measurableAtom α m₁ x := by
  intro y hy
  simp only [measurableAtom, mem_iInter]
  intro s hxs hs
  exact @mem_of_mem_measurableAtom α m₂ x y hy s (hm s hs) hxs

/-- The measurable atom of $x$ in a pullback $\sigma$-algebra `m.comap f` is the preimage under $f$
of the $m$-measurable atom of $f(x)$. -/
theorem measurableAtom_comap {m : MeasurableSpace β} (f : α → β) (x : α) :
    @measurableAtom α (m.comap f) x = f ⁻¹' (@measurableAtom β m (f x)) := by
  ext y
  constructor
  · intro hy
    simp only [mem_preimage, measurableAtom, mem_iInter]
    intro s hfx hs
    have hpre : MeasurableSet[m.comap f] (f ⁻¹' s) :=
      measurableSet_comap.mpr ⟨s, hs, rfl⟩
    exact @mem_of_mem_measurableAtom α (m.comap f) x y hy (f ⁻¹' s) hpre hfx
  · intro hy
    simp only [measurableAtom, mem_iInter]
    intro u hxu hu
    obtain ⟨s, hs, rfl⟩ := measurableSet_comap.mp hu
    exact @mem_of_mem_measurableAtom β m (f x) (f y) hy s hs hxu

/-- The measurable atom of $x \in C$ in the trace $\sigma$-algebra `m.comap (Subtype.val : C → α)`
is the preimage in $C$ of `@measurableAtom α m x.1`. -/
theorem measurableAtom_comap_subtypeVal {m : MeasurableSpace α} (C : Set α) (x : C) :
    @measurableAtom C (m.comap (Subtype.val : C → α)) x =
      (Subtype.val : C → α) ⁻¹' (@measurableAtom α m x.val) :=
  measurableAtom_comap Subtype.val x

/-- If $C \subseteq \alpha$ is $m$-measurable and $x \in C$, then the subtype image of the trace
atom of $\langle x, hx \rangle$ in $m|_C$ equals `@measurableAtom α m x`. -/
theorem measurableAtom_image_comap_subtypeVal_eq {m : MeasurableSpace α} {C : Set α}
    (hC : MeasurableSet[m] C) {x : α} (hx : x ∈ C) :
    (Subtype.val : C → α) '' @measurableAtom C (m.comap (Subtype.val : C → α)) ⟨x, hx⟩ =
      @measurableAtom α m x := by
  rw [measurableAtom_comap_subtypeVal, Subtype.image_preimage_coe]
  exact inter_eq_right.mpr (@measurableAtom_subset α m C x hC hx)

/-- If $C \subseteq \alpha$ is $m$-measurable and the trace $\sigma$-algebra
`m.comap (Subtype.val : C → α)` is countably generated, then `@measurableAtom α m x` is
$m$-measurable (and contained in $C$) for every $x \in C$. -/
theorem measurableSet_measurableAtom_of_countablyGenerated_comap {m : MeasurableSpace α}
    {C : Set α} (hC : MeasurableSet[m] C)
    (hcg : @CountablyGenerated C (m.comap (Subtype.val : C → α))) {x : α} (hx : x ∈ C) :
    MeasurableSet[m] (@measurableAtom α m x) := by
  rw [← measurableAtom_image_comap_subtypeVal_eq hC hx]
  exact @MeasurableSet.subtype_image α m C _ hC
    (@measurableSet_measurableAtom C (m.comap (Subtype.val : C → α)) hcg ⟨x, hx⟩)

/-- Trace inclusion `m₁.comap Subtype.val ≤ m₂.comap Subtype.val` on $C \subseteq \alpha$ holds if
and only if every $m_1$-measurable set agrees on $C$ with some $m_2$-measurable set. -/
theorem comap_val_le_iff_inter_eq {m₁ m₂ : MeasurableSpace α} {C : Set α} :
    m₁.comap (Subtype.val : C → α) ≤ m₂.comap (Subtype.val : C → α) ↔
      ∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet[m₂] t ∧ s ∩ C = t ∩ C := by
  constructor
  · intro hle s hs
    have hsC : MeasurableSet[m₂.comap (Subtype.val : C → α)] ((Subtype.val : C → α) ⁻¹' s) :=
      hle _ (measurableSet_comap.mpr ⟨s, hs, rfl⟩)
    obtain ⟨t, ht, hpre⟩ := measurableSet_comap.mp hsC
    refine ⟨t, ht, ?_⟩
    have him := congrArg ((Subtype.val : C → α) '' ·) hpre.symm
    rw [Subtype.image_preimage_coe, Subtype.image_preimage_coe, inter_comm C s,
      inter_comm C t] at him
    exact him
  · intro h u hu
    obtain ⟨s, hs, rfl⟩ := measurableSet_comap.mp hu
    obtain ⟨t, ht, hinter⟩ := h s hs
    refine measurableSet_comap.mpr ⟨t, ht, ?_⟩
    have hpre := congrArg ((Subtype.val : C → α) ⁻¹' ·) hinter.symm
    simpa only [preimage_inter, Subtype.coe_preimage_self, inter_univ] using hpre

/-- Two $\sigma$-algebras $m_1, m_2$ on $\alpha$ have the same trace on $C \subseteq \alpha$ if and
only if every $m_1$-measurable set agrees with an $m_2$-measurable set on $C$ and vice versa. -/
theorem comap_val_eq_iff_inter_eq {m₁ m₂ : MeasurableSpace α} {C : Set α} :
    m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α) ↔
      (∀ s, MeasurableSet[m₁] s → ∃ t, MeasurableSet[m₂] t ∧ s ∩ C = t ∩ C) ∧
        (∀ t, MeasurableSet[m₂] t → ∃ s, MeasurableSet[m₁] s ∧ t ∩ C = s ∩ C) := by
  rw [le_antisymm_iff, comap_val_le_iff_inter_eq, comap_val_le_iff_inter_eq]

/-- In the $\sigma$-algebra generated by a pairwise disjoint sequence
$D : \mathbb{N} \to \mathrm{Set}\;\alpha$, the measurable atom of any $x \in D(n)$ equals $D(n)$.
-/
theorem measurableAtom_generateFrom_partition {D : ℕ → Set α}
    (hdisj : Pairwise (Function.onFun Disjoint D)) {n : ℕ} {x : α} (hx : x ∈ D n) :
    @measurableAtom α (generateFrom (Set.range D)) x = D n := by
  let m := generateFrom (Set.range D)
  refine Subset.antisymm
    (@measurableAtom_subset α m (D n) x (measurableSet_generateFrom ⟨n, rfl⟩) hx) fun y hy ↦ ?_
  have hrel : ∀ s, MeasurableSet[m] s → (x ∈ s ↔ y ∈ s) := by
    rw [forall_generateFrom_mem_iff_mem_iff]
    rintro _ ⟨k, rfl⟩
    rcases eq_or_ne k n with rfl | hne
    · exact iff_of_true hx hy
    · have hd : Disjoint (D n) (D k) := hdisj hne.symm
      exact iff_of_false (hd.notMem_of_mem_left hx) (hd.notMem_of_mem_left hy)
  simp only [measurableAtom, mem_iInter]
  intro s hxs hs
  exact (hrel s hs).mp hxs

/-- Every measurable atom in `MeasurableSpace.countableCocountable α` is a singleton `{x}`. -/
theorem measurableAtom_countableCocountable (α : Type*) (x : α) :
    @measurableAtom α (countableCocountable α) x = {x} := by
  let _ : MeasurableSpace α := countableCocountable α
  have _ : MeasurableSingletonClass α := measurableSingletonClass_countableCocountable α
  exact measurableAtom_of_measurableSingletonClass x

end AtomsAndTraces

/-! ### Blackwell's theorem on standard Borel spaces -/

section BlackwellTheorem

variable {α : Type*}

/-- Every set measurable in a sub-$\sigma$-algebra $m$ whose measurability equivalence relation
agrees with the setoid $s$ is $s$-saturated. -/
private lemma saturated_preimage_image_of_equiv {s : Setoid α} {m : MeasurableSpace α}
    (hm : ∀ x y : α, s.r x y ↔ ∀ t, MeasurableSet[m] t → (x ∈ t ↔ y ∈ t))
    {E : Set α} (hE : MeasurableSet[m] E) :
    Quotient.mk s ⁻¹' (Quotient.mk s '' E) = E := by
  ext y
  refine ⟨?_, fun hy ↦ subset_preimage_image (Quotient.mk s) E hy⟩
  rintro ⟨x, hxE, hxy⟩
  exact ((hm x y).mp (Quotient.exact hxy) E hE).mp hxE

/-- If $m$ is countably generated and its measurable sets are saturated with respect to $s$, then
`m.map (Quotient.mk s)` is countably separated and pulls back to $m$. -/
private lemma countablySeparated_map_quotient_and_comap_map {s : Setoid α} {m : MeasurableSpace α}
    (hcg : @CountablyGenerated α m)
    (hm : ∀ x y : α, s.r x y ↔ ∀ t, MeasurableSet[m] t → (x ∈ t ↔ y ∈ t)) :
    @CountablySeparated (Quotient s) (m.map (Quotient.mk s)) ∧
      (m.map (Quotient.mk s)).comap (Quotient.mk s) = m := by
  let q := Quotient.mk s
  let A : ℕ → Set α := @natGeneratingSequence α m hcg
  have hAm : ∀ n, MeasurableSet[m] (A n) := @measurableSet_natGeneratingSequence α m hcg
  have hAgen : generateFrom (Set.range A) = m := @generateFrom_natGeneratingSequence α m hcg
  let mq := m.map q
  have hsep : @CountablySeparated (Quotient s) mq := by
    refine (@countablySeparated_def (Quotient s) mq).mpr ?_
    refine ⟨Set.range (fun n ↦ q '' A n), countable_range _, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      change MeasurableSet[m] (q ⁻¹' (q '' A n))
      rw [saturated_preimage_image_of_equiv hm (hAm n)]
      exact hAm n
    · intro u _ v _ huv
      induction u using Quotient.inductionOn with | h x =>
      induction v using Quotient.inductionOn with | h y =>
      apply Quotient.sound
      change s.r x y
      rw [hm x y, ← hAgen, forall_generateFrom_mem_iff_mem_iff]
      rintro _ ⟨n, rfl⟩
      have hxy := huv (q '' A n) ⟨n, rfl⟩
      have hsat := saturated_preimage_image_of_equiv hm (hAm n)
      have hx_iff : q x ∈ q '' A n ↔ x ∈ A n := by
        rw [← mem_preimage, hsat]
      have hy_iff : q y ∈ q '' A n ↔ y ∈ A n := by
        rw [← mem_preimage, hsat]
      exact hx_iff.symm.trans (hxy.trans hy_iff)
  have hcomap : mq.comap q = m := by
    refine le_antisymm (comap_map_le) fun E hE ↦ ?_
    refine measurableSet_comap.mpr ⟨q '' E, ?_, saturated_preimage_image_of_equiv hm hE⟩
    change MeasurableSet[m] (q ⁻¹' (q '' E))
    rw [saturated_preimage_image_of_equiv hm hE]
    exact hE
  exact ⟨hsep, hcomap⟩

/-- **Blackwell's Atom Theorem (Blackwell 1956, Cor. 1)**: on a standard Borel space
$(\alpha, m_\alpha)$, any two countably generated sub-$\sigma$-algebras $m_1, m_2 \le m_\alpha$ with
identical measurable atoms coincide. -/
theorem measurableSpace_eq_of_forall_measurableAtom_eq
    [mα : MeasurableSpace α] [StandardBorelSpace α]
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (hcg₁ : @CountablyGenerated α m₁) (hcg₂ : @CountablyGenerated α m₂)
    (hatom : ∀ x : α, @measurableAtom α m₁ x = @measurableAtom α m₂ x) :
    m₁ = m₂ := by
  let r : α → α → Prop := fun x y ↦ ∀ t, MeasurableSet[m₁] t → (x ∈ t ↔ y ∈ t)
  let s : Setoid α :=
    { r := r
      iseqv :=
        { refl := fun _ _ _ ↦ Iff.rfl
          symm := fun h t ht ↦ (h t ht).symm
          trans := fun hxy hyz t ht ↦ (hxy t ht).trans (hyz t ht) } }
  have hm₁_rel : ∀ x y : α, s.r x y ↔ ∀ t, MeasurableSet[m₁] t → (x ∈ t ↔ y ∈ t) :=
    fun _ _ ↦ Iff.rfl
  have hm₂_rel : ∀ x y : α, s.r x y ↔ ∀ t, MeasurableSet[m₂] t → (x ∈ t ↔ y ∈ t) := by
    intro x y
    rw [hm₁_rel x y, ← measurableAtom_eq_iff_forall_measurableSet,
      ← measurableAtom_eq_iff_forall_measurableSet, hatom x, hatom y]
  obtain ⟨hsep₁, hcomap₁⟩ := countablySeparated_map_quotient_and_comap_map hcg₁ hm₁_rel
  obtain ⟨hsep₂, hcomap₂⟩ := countablySeparated_map_quotient_and_comap_map hcg₂ hm₂_rel
  let q : α → Quotient s := Quotient.mk s
  have hq₁ : @Measurable α (Quotient s) mα (m₁.map q) q := fun _ ht ↦ hm₁ _ ht
  have hq₂ : @Measurable α (Quotient s) mα (m₂.map q) q := fun _ ht ↦ hm₂ _ ht
  have heq₁ : mα.map q = m₁.map q :=
    @Measurable.map_measurableSpace_eq α (Quotient s) mα inferInstance (m₁.map q) hsep₁ q hq₁
      Quotient.mk_surjective
  have heq₂ : mα.map q = m₂.map q :=
    @Measurable.map_measurableSpace_eq α (Quotient s) mα inferInstance (m₂.map q) hsep₂ q hq₂
      Quotient.mk_surjective
  calc
    m₁ = (m₁.map q).comap q := hcomap₁.symm
    _ = (mα.map q).comap q := by rw [heq₁]
    _ = (m₂.map q).comap q := by rw [heq₂]
    _ = m₂ := hcomap₂

/-- **Subspace Blackwell Theorem (trace-atom form)**: on a measurable subset $C$ of a standard Borel
space $(\alpha, m_\alpha)$, two sub-$\sigma$-algebras $m_1, m_2 \le m_\alpha$ whose traces on $C$
are countably generated and have identical trace atoms satisfy $m_1|_C = m_2|_C$. -/
theorem measurableSpace_comap_val_eq_of_forall_measurableAtom_eq
    [mα : MeasurableSpace α] [StandardBorelSpace α]
    {C : Set α} (hC : MeasurableSet[mα] C)
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (hcg₁ : @CountablyGenerated C (m₁.comap (Subtype.val : C → α)))
    (hcg₂ : @CountablyGenerated C (m₂.comap (Subtype.val : C → α)))
    (hatom : ∀ x : C,
      @measurableAtom C (m₁.comap (Subtype.val : C → α)) x =
        @measurableAtom C (m₂.comap (Subtype.val : C → α)) x) :
    m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α) := by
  have hsb : @StandardBorelSpace C (mα.comap Subtype.val) :=
    @MeasurableSet.standardBorel α mα _ C hC
  exact @measurableSpace_eq_of_forall_measurableAtom_eq C (mα.comap Subtype.val) hsb
    (m₁.comap Subtype.val) (m₂.comap Subtype.val) (comap_mono hm₁) (comap_mono hm₂)
    hcg₁ hcg₂ hatom

/-- **Subspace Blackwell Theorem (intersection-atom form)**: on a measurable subset $C$ of a
standard Borel space $(\alpha, m_\alpha)$, if $m_1, m_2 \le m_\alpha$ have countably generated
traces on $C$ and `@measurableAtom α m₁ x ∩ C = @measurableAtom α m₂ x ∩ C` for all $x \in C$,
then $m_1|_C = m_2|_C$. -/
theorem measurableSpace_comap_val_eq_of_forall_measurableAtom_inter_eq
    [mα : MeasurableSpace α] [StandardBorelSpace α]
    {C : Set α} (hC : MeasurableSet[mα] C)
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (hcg₁ : @CountablyGenerated C (m₁.comap (Subtype.val : C → α)))
    (hcg₂ : @CountablyGenerated C (m₂.comap (Subtype.val : C → α)))
    (hatom : ∀ x ∈ C, @measurableAtom α m₁ x ∩ C = @measurableAtom α m₂ x ∩ C) :
    m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α) := by
  refine @measurableSpace_comap_val_eq_of_forall_measurableAtom_eq α mα _ C hC m₁ m₂ hm₁ hm₂
    hcg₁ hcg₂ fun x ↦ ?_
  rw [measurableAtom_comap_subtypeVal, measurableAtom_comap_subtypeVal]
  ext y
  have hmem := congrArg (y.val ∈ ·) (hatom x.val x.property)
  simpa only [mem_preimage, mem_inter_iff, y.property, and_true, eq_iff_iff] using hmem

private lemma measurableAtom_sup {m₁ m₂ : MeasurableSpace α} (x : α) :
    @measurableAtom α (m₁ ⊔ m₂) x = @measurableAtom α m₁ x ∩ @measurableAtom α m₂ x := by
  refine Subset.antisymm (subset_inter (measurableAtom_anti le_sup_left x)
    (measurableAtom_anti le_sup_right x)) fun y ⟨hy₁, hy₂⟩ ↦ ?_
  have hrel : ∀ s, MeasurableSet[m₁ ⊔ m₂] s → (x ∈ s ↔ y ∈ s) := by
    change ∀ s, MeasurableSet[generateFrom {s | MeasurableSet[m₁] s ∨ MeasurableSet[m₂] s}] s → _
    rw [forall_generateFrom_mem_iff_mem_iff]
    rintro s (hs | hs)
    · exact (measurableAtom_eq_iff_forall_measurableSet.mp
        (@measurableAtom_eq_of_mem α m₁ y x hy₁) s hs).symm
    · exact (measurableAtom_eq_iff_forall_measurableSet.mp
        (@measurableAtom_eq_of_mem α m₂ y x hy₂) s hs).symm
  simp only [measurableAtom, mem_iInter]
  intro s hxs hs
  exact (hrel s hs).mp hxs

/-- **Blackwell's Atom Refinement Theorem**: on a standard Borel space $(\alpha, m_\alpha)$, if two
countably generated sub-$\sigma$-algebras $m_1, m_2 \le m_\alpha$ satisfy
`@measurableAtom α m₁ x ⊆ @measurableAtom α m₂ x` for every $x \in \alpha$, then $m_2 \le m_1$. -/
theorem measurableSpace_le_of_forall_measurableAtom_subset
    [mα : MeasurableSpace α] [StandardBorelSpace α]
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (hcg₁ : @CountablyGenerated α m₁) (hcg₂ : @CountablyGenerated α m₂)
    (hatom : ∀ x : α, @measurableAtom α m₁ x ⊆ @measurableAtom α m₂ x) :
    m₂ ≤ m₁ := by
  have heq : m₁ = m₁ ⊔ m₂ := by
    refine @measurableSpace_eq_of_forall_measurableAtom_eq α mα _ m₁ (m₁ ⊔ m₂) hm₁ (sup_le hm₁ hm₂)
      hcg₁ (CountablyGenerated.sup hcg₁ hcg₂) fun x ↦ ?_
    rw [@measurableAtom_sup α m₁ m₂ x, inter_eq_left.mpr (hatom x)]
  exact heq ▸ le_sup_right

/-- **Subspace Blackwell Refinement Theorem**: on a measurable subset $C$ of a standard Borel space
$(\alpha, m_\alpha)$, if $m_1, m_2 \le m_\alpha$ have countably generated traces on $C$ and
`@measurableAtom C (m₁.comap Subtype.val) x ⊆ @measurableAtom C (m₂.comap Subtype.val) x` for all
$x \in C$, then $m_2|_C \le m_1|_C$. -/
theorem measurableSpace_comap_val_le_of_forall_measurableAtom_subset
    [mα : MeasurableSpace α] [StandardBorelSpace α]
    {C : Set α} (hC : MeasurableSet[mα] C)
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (hcg₁ : @CountablyGenerated C (m₁.comap (Subtype.val : C → α)))
    (hcg₂ : @CountablyGenerated C (m₂.comap (Subtype.val : C → α)))
    (hatom : ∀ x : C,
      @measurableAtom C (m₁.comap (Subtype.val : C → α)) x ⊆
        @measurableAtom C (m₂.comap (Subtype.val : C → α)) x) :
    m₂.comap (Subtype.val : C → α) ≤ m₁.comap (Subtype.val : C → α) := by
  have hsb : @StandardBorelSpace C (mα.comap Subtype.val) :=
    @MeasurableSet.standardBorel α mα _ C hC
  exact @measurableSpace_le_of_forall_measurableAtom_subset C (mα.comap Subtype.val) hsb
    (m₁.comap Subtype.val) (m₂.comap Subtype.val) (comap_mono hm₁) (comap_mono hm₂)
    hcg₁ hcg₂ hatom

end BlackwellTheorem

/-! ### Countably generated and partition-generated sub-$\sigma$-algebras under a measure -/

section UnderMeasure

variable {α : Type*}

private lemma measurableSpace_eq_of_subsingleton [Subsingleton α] (m₁ m₂ : MeasurableSpace α) :
    m₁ = m₂ := by
  ext s
  rcases Subsingleton.set_cases (p := fun u ↦ MeasurableSet[m₁] u ↔ MeasurableSet[m₂] u)
    (by simp) (by simp) s with h
  exact h

private lemma comap_subtypeVal_eq_of_subset {m₁ m₂ : MeasurableSpace α} {C C' : Set α}
    (hsub : C' ⊆ C) (hEq : m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α)) :
    m₁.comap (Subtype.val : C' → α) = m₂.comap (Subtype.val : C' → α) := by
  have h : (Subtype.val : C' → α) = (Subtype.val : C → α) ∘ Set.inclusion hsub := rfl
  rw [h, ← comap_comp, ← comap_comp, hEq]

private lemma countablyGenerated_comap_subtypeVal_of_subset {m : MeasurableSpace α}
    {C C' : Set α} (hsub : C' ⊆ C) (hcg : @CountablyGenerated C (m.comap Subtype.val)) :
    @CountablyGenerated C' (m.comap Subtype.val) := by
  have h : (Subtype.val : C' → α) = (Subtype.val : C → α) ∘ Set.inclusion hsub := rfl
  rw [h, ← comap_comp]
  exact @CountablyGenerated.comap C' C (m.comap Subtype.val) hcg (Set.inclusion hsub)

private lemma pairwise_disjoint_ite_zero (S : Set α) :
    Pairwise (Function.onFun Disjoint fun n : ℕ ↦ if n = 0 then S else ∅) := by
  intro i j hij
  dsimp only [Function.onFun]
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · exact (hij (hi.trans hj.symm)).elim
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

/-- A $\sigma$-algebra $m$ on $\alpha$ is *countably generated under a measure $\mu$* if there
exists an $m$-measurable full-measure subset $C \subseteq \alpha$ ($\mu(C^c) = 0$) whose trace
$\sigma$-algebra $m|_C$ is countably generated. -/
@[expose]
def IsCountablyGeneratedUnder (m : MeasurableSpace α) {m₀ : MeasurableSpace α}
    (μ : @Measure α m₀) : Prop :=
  ∃ C : Set α, MeasurableSet[m] C ∧ μ Cᶜ = 0 ∧
    @CountablyGenerated C (m.comap (Subtype.val : C → α))

/-- Definitional unfolding of `MeasurableSpace.IsCountablyGeneratedUnder`. -/
theorem isCountablyGeneratedUnder_def (m : MeasurableSpace α) {m₀ : MeasurableSpace α}
    (μ : @Measure α m₀) :
    m.IsCountablyGeneratedUnder μ ↔
      ∃ C : Set α, MeasurableSet[m] C ∧ μ Cᶜ = 0 ∧
        @CountablyGenerated C (m.comap (Subtype.val : C → α)) :=
  Iff.rfl

/-- Under a probability measure $\mu$ on $(\alpha, m_0)$ with $m \le m_0$,
`m.IsCountablyGeneratedUnder μ` is equivalent to existence of an $m$-measurable set $C$ with
$\mu(C) = 1$ on which $m|_C$ is countably generated. -/
theorem isCountablyGeneratedUnder_iff_prob {m m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} [@IsProbabilityMeasure α m₀ μ] (hm : m ≤ m₀) :
    m.IsCountablyGeneratedUnder μ ↔
      ∃ C : Set α, MeasurableSet[m] C ∧ μ C = 1 ∧
        @CountablyGenerated C (m.comap (Subtype.val : C → α)) := by
  refine exists_congr fun C ↦ and_congr_right fun hCm ↦ and_congr_left fun _ ↦ ?_
  exact prob_compl_eq_zero_iff (hm C hCm)

/-- Under any probability measure $\mu$, `m.IsCountablyGeneratedUnder μ` yields an $m$-measurable
set $C$ of outer measure $\mu(C) = 1$ on which $m|_C$ is countably generated. -/
theorem IsCountablyGeneratedUnder.exists_measure_eq_one {m m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} [@IsProbabilityMeasure α m₀ μ] (h : m.IsCountablyGeneratedUnder μ) :
    ∃ C : Set α, MeasurableSet[m] C ∧ μ C = 1 ∧
      @CountablyGenerated C (m.comap (Subtype.val : C → α)) := by
  obtain ⟨C, hCm, hCnull, hcg⟩ := h
  refine ⟨C, hCm, le_antisymm (@prob_le_one α m₀ μ _ C) ?_, hcg⟩
  have h1 : (1 : ℝ≥0∞) = μ Set.univ := @measure_univ α m₀ μ _ |>.symm
  have h2 : μ Set.univ ≤ μ C + μ Cᶜ :=
    (measure_mono (union_compl_self C).ge).trans (measure_union_le C Cᶜ)
  simpa only [hCnull, add_zero, h1] using h2

/-- Every globally countably generated $\sigma$-algebra $m$ is countably generated under every
measure $\mu$ (taking $C = \mathrm{univ}$). -/
theorem IsCountablyGeneratedUnder.of_countablyGenerated {m m₀ : MeasurableSpace α}
    (μ : @Measure α m₀) (hcg : @CountablyGenerated α m) :
    m.IsCountablyGeneratedUnder μ :=
  ⟨Set.univ, @MeasurableSet.univ α m, by simp, @CountablyGenerated.comap _ α m hcg Subtype.val⟩

/-- Every $\sigma$-algebra is countably generated under the zero measure. -/
@[simp]
theorem isCountablyGeneratedUnder_zero (m : MeasurableSpace α) [m₀ : MeasurableSpace α] :
    m.IsCountablyGeneratedUnder (0 : @Measure α m₀) := by
  refine ⟨∅, @MeasurableSet.empty α m, rfl, ?_⟩
  exact @CountablyGenerated.mk (∅ : Set α) (m.comap Subtype.val)
    ⟨∅, countable_empty, (measurableSpace_eq_of_subsingleton _ ⊥).trans generateFrom_empty.symm⟩

/-- The trivial $\sigma$-algebra $\perp$ is countably generated under every measure $\mu$. -/
@[simp]
theorem isCountablyGeneratedUnder_bot [m₀ : MeasurableSpace α] (μ : @Measure α m₀) :
    (⊥ : MeasurableSpace α).IsCountablyGeneratedUnder μ :=
  IsCountablyGeneratedUnder.of_countablyGenerated μ
    (@CountablyGenerated.mk α ⊥ ⟨∅, countable_empty, generateFrom_empty.symm⟩)

/-- If $\{x_0\}$ is measurable in both $m$ and the ambient $\sigma$-algebra, then $m$ is countably
generated under `Measure.dirac x₀`. -/
theorem IsCountablyGeneratedUnder.of_dirac {m m₀ : MeasurableSpace α}
    {x₀ : α} (hm : MeasurableSet[m] ({x₀} : Set α)) (hm₀ : MeasurableSet[m₀] ({x₀} : Set α)) :
    m.IsCountablyGeneratedUnder (@Measure.dirac α m₀ x₀) := by
  refine ⟨{x₀}, hm, ?_, ?_⟩
  · rw [@Measure.dirac_apply' α m₀ {x₀}ᶜ x₀ hm₀.compl]
    simp
  · exact @CountablyGenerated.mk ({x₀} : Set α) (m.comap Subtype.val)
      ⟨∅, countable_empty, (measurableSpace_eq_of_subsingleton _ ⊥).trans generateFrom_empty.symm⟩

/-- `IsCountablyGeneratedUnder` is preserved downward under absolute continuity of measures. -/
theorem IsCountablyGeneratedUnder.of_absolutelyContinuous {m m₀ : MeasurableSpace α}
    {μ ν : @Measure α m₀} (hνμ : ν ≪ μ) (h : m.IsCountablyGeneratedUnder μ) :
    m.IsCountablyGeneratedUnder ν := by
  obtain ⟨C, hCm, hCnull, hcg⟩ := h
  exact ⟨C, hCm, hνμ hCnull, hcg⟩

/-- Mutually absolutely continuous measures have the same countably generated $\sigma$-algebras. -/
theorem isCountablyGeneratedUnder_congr_measure {m m₀ : MeasurableSpace α}
    {μ ν : @Measure α m₀} (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    m.IsCountablyGeneratedUnder μ ↔ m.IsCountablyGeneratedUnder ν :=
  ⟨.of_absolutelyContinuous hνμ, .of_absolutelyContinuous hμν⟩

/-- If $m_1$ and $m_2$ agree on an ambient full-measure set $C$ that is measurable in both $m_1$
and $m_2$, then `m₁.IsCountablyGeneratedUnder μ ↔ m₂.IsCountablyGeneratedUnder μ`. -/
theorem isCountablyGeneratedUnder_congr_comap_val {m₁ m₂ m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} {C : Set α} (hC₁ : MeasurableSet[m₁] C) (hC₂ : MeasurableSet[m₂] C)
    (hCnull : μ Cᶜ = 0)
    (hEq : m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α)) :
    m₁.IsCountablyGeneratedUnder μ ↔ m₂.IsCountablyGeneratedUnder μ := by
  suffices aux : ∀ {n₁ n₂ : MeasurableSpace α},
      MeasurableSet[n₁] C → MeasurableSet[n₂] C →
      n₁.comap (Subtype.val : C → α) = n₂.comap (Subtype.val : C → α) →
      n₁.IsCountablyGeneratedUnder μ → n₂.IsCountablyGeneratedUnder μ from
    ⟨aux hC₁ hC₂ hEq, aux hC₂ hC₁ hEq.symm⟩
  intro n₁ n₂ hn₁ hn₂ htr ⟨C₁, hC₁m, hC₁null, hcg₁⟩
  refine ⟨C₁ ∩ C, ?_, ?_, ?_⟩
  · obtain ⟨t, ht, hinter⟩ := (comap_val_eq_iff_inter_eq.mp htr).1 C₁ hC₁m
    rw [hinter]
    exact @MeasurableSet.inter α n₂ _ _ ht hn₂
  · rw [compl_inter]
    exact measure_union_null hC₁null hCnull
  · rw [comap_subtypeVal_eq_of_subset inter_subset_right htr.symm]
    exact countablyGenerated_comap_subtypeVal_of_subset inter_subset_left hcg₁

/-- If $m$ is countably generated under $\mu$, then $\mu$-almost every point $x$ has an
$m$-measurable atom `@measurableAtom α m x`. -/
theorem IsCountablyGeneratedUnder.ae_measurableSet_measurableAtom {m m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} (h : m.IsCountablyGeneratedUnder μ) :
    ∀ᵐ x ∂μ, MeasurableSet[m] (@measurableAtom α m x) := by
  obtain ⟨C, hCm, hCnull, hcg⟩ := h
  rw [ae_iff]
  refine measure_mono_null ?_ hCnull
  intro x hx hxC
  exact hx (measurableSet_measurableAtom_of_countablyGenerated_comap hCm hcg hxC)

/-- A $\sigma$-algebra $m$ on $\alpha$ is *countably partition-generated under $\mu$* if there
exists an $m$-measurable full-measure set $C \subseteq \alpha$ ($\mu(C^c) = 0$) and a countable
pairwise disjoint $m$-measurable partition $(D_n)_{n \in \mathbb{N}}$ of $C$ whose trace on $C$
generates $m|_C$. -/
@[expose]
def IsCountablyPartitionGeneratedUnder (m : MeasurableSpace α) {m₀ : MeasurableSpace α}
    (μ : @Measure α m₀) : Prop :=
  ∃ C : Set α, MeasurableSet[m] C ∧ μ Cᶜ = 0 ∧
    ∃ D : ℕ → Set α, (∀ n, MeasurableSet[m] (D n)) ∧
      Pairwise (Function.onFun Disjoint D) ∧
      ⋃ n, D n = C ∧
      m.comap (Subtype.val : C → α) =
        generateFrom (Set.range fun n ↦ (Subtype.val : C → α) ⁻¹' D n)

/-- Definitional unfolding of `MeasurableSpace.IsCountablyPartitionGeneratedUnder`. -/
theorem isCountablyPartitionGeneratedUnder_def (m : MeasurableSpace α) {m₀ : MeasurableSpace α}
    (μ : @Measure α m₀) :
    m.IsCountablyPartitionGeneratedUnder μ ↔
      ∃ C : Set α, MeasurableSet[m] C ∧ μ Cᶜ = 0 ∧
        ∃ D : ℕ → Set α, (∀ n, MeasurableSet[m] (D n)) ∧
          Pairwise (Function.onFun Disjoint D) ∧
          ⋃ n, D n = C ∧
          m.comap (Subtype.val : C → α) =
            generateFrom (Set.range fun n ↦ (Subtype.val : C → α) ⁻¹' D n) :=
  Iff.rfl

/-- Every $\sigma$-algebra that is countably partition-generated under $\mu$ is countably generated
under $\mu$. -/
theorem IsCountablyPartitionGeneratedUnder.isCountablyGeneratedUnder {m m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} (h : m.IsCountablyPartitionGeneratedUnder μ) :
    m.IsCountablyGeneratedUnder μ := by
  obtain ⟨C, hCm, hCnull, _, -, -, -, hgen⟩ := h
  exact ⟨C, hCm, hCnull,
    @CountablyGenerated.mk C (m.comap Subtype.val) ⟨_, countable_range _, hgen⟩⟩

/-- Under a probability measure $\mu$ on $(\alpha, m_0)$ with $m \le m_0$,
`m.IsCountablyPartitionGeneratedUnder μ` is equivalent to replacing $\mu(C^c) = 0$ by
$\mu(C) = 1$. -/
theorem isCountablyPartitionGeneratedUnder_iff_prob {m m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} [@IsProbabilityMeasure α m₀ μ] (hm : m ≤ m₀) :
    m.IsCountablyPartitionGeneratedUnder μ ↔
      ∃ C : Set α, MeasurableSet[m] C ∧ μ C = 1 ∧
        ∃ D : ℕ → Set α, (∀ n, MeasurableSet[m] (D n)) ∧
          Pairwise (Function.onFun Disjoint D) ∧
          ⋃ n, D n = C ∧
          m.comap (Subtype.val : C → α) =
            generateFrom (Set.range fun n ↦ (Subtype.val : C → α) ⁻¹' D n) := by
  refine exists_congr fun C ↦ and_congr_right fun hCm ↦ and_congr_left fun _ ↦ ?_
  exact prob_compl_eq_zero_iff (hm C hCm)

/-- Every $\sigma$-algebra is countably partition-generated under the zero measure. -/
@[simp]
theorem isCountablyPartitionGeneratedUnder_zero (m : MeasurableSpace α) [m₀ : MeasurableSpace α] :
    m.IsCountablyPartitionGeneratedUnder (0 : @Measure α m₀) :=
  ⟨∅, @MeasurableSet.empty α m, rfl, fun _ ↦ ∅,
    fun _ ↦ @MeasurableSet.empty α m, fun _ _ _ ↦ disjoint_empty _, by simp,
    measurableSpace_eq_of_subsingleton _ _⟩

/-- The trivial $\sigma$-algebra $\perp$ is countably partition-generated under every measure $\mu$.
-/
@[simp]
theorem isCountablyPartitionGeneratedUnder_bot [m₀ : MeasurableSpace α] (μ : @Measure α m₀) :
    (⊥ : MeasurableSpace α).IsCountablyPartitionGeneratedUnder μ := by
  refine ⟨Set.univ, @MeasurableSet.univ α ⊥, by simp,
    fun n ↦ if n = 0 then Set.univ else ∅, ?_, pairwise_disjoint_ite_zero Set.univ, ?_, ?_⟩
  · intro n
    dsimp only
    split_ifs
    · exact @MeasurableSet.univ α ⊥
    · exact @MeasurableSet.empty α ⊥
  · refine Subset.antisymm (subset_univ _) fun x _ ↦ mem_iUnion.mpr ⟨0, by simp⟩
  · refine le_antisymm ?_ (generateFrom_le ?_)
    · rw [comap_bot]
      exact bot_le
    · rintro _ ⟨n, rfl⟩
      rw [comap_bot]
      dsimp only
      split_ifs
      · exact @MeasurableSet.univ _ ⊥
      · exact @MeasurableSet.empty _ ⊥

/-- If $\{x_0\}$ is measurable in both $m$ and the ambient $\sigma$-algebra, then $m$ is countably
partition-generated under `Measure.dirac x₀`. -/
theorem IsCountablyPartitionGeneratedUnder.of_dirac {m m₀ : MeasurableSpace α}
    {x₀ : α} (hm : MeasurableSet[m] ({x₀} : Set α)) (hm₀ : MeasurableSet[m₀] ({x₀} : Set α)) :
    m.IsCountablyPartitionGeneratedUnder (@Measure.dirac α m₀ x₀) := by
  refine ⟨{x₀}, hm, ?_, fun n ↦ if n = 0 then {x₀} else ∅, ?_,
    pairwise_disjoint_ite_zero {x₀}, ?_, ?_⟩
  · rw [@Measure.dirac_apply' α m₀ {x₀}ᶜ x₀ hm₀.compl]
    simp
  · intro n
    dsimp only
    split_ifs
    · exact hm
    · exact @MeasurableSet.empty α m
  · refine Subset.antisymm (iUnion_subset fun n ↦ by split_ifs <;> simp) ?_
    exact subset_iUnion (fun n ↦ if n = 0 then ({x₀} : Set α) else ∅) 0 |>.trans' (by simp)
  · exact measurableSpace_eq_of_subsingleton _ _

/-- `IsCountablyPartitionGeneratedUnder` is preserved downward under absolute continuity of
measures. -/
theorem IsCountablyPartitionGeneratedUnder.of_absolutelyContinuous {m m₀ : MeasurableSpace α}
    {μ ν : @Measure α m₀} (hνμ : ν ≪ μ)
    (h : m.IsCountablyPartitionGeneratedUnder μ) :
    m.IsCountablyPartitionGeneratedUnder ν := by
  obtain ⟨C, hCm, hCnull, D, hDm, hDdisj, hDiUnion, hgen⟩ := h
  exact ⟨C, hCm, hνμ hCnull, D, hDm, hDdisj, hDiUnion, hgen⟩

/-- Mutually absolutely continuous measures have the same countably partition-generated
$\sigma$-algebras. -/
theorem isCountablyPartitionGeneratedUnder_congr_measure {m m₀ : MeasurableSpace α}
    {μ ν : @Measure α m₀} (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    m.IsCountablyPartitionGeneratedUnder μ ↔ m.IsCountablyPartitionGeneratedUnder ν :=
  ⟨.of_absolutelyContinuous hνμ, .of_absolutelyContinuous hμν⟩

/-- If $C' \subseteq C$ is an $m$-measurable subset inside a partition-generated trace witness $C$,
then restricting the partition via $D'_n := D_n \cap C'$ yields a countable partition witness for
$m|_{C'}$. -/
theorem IsCountablyPartitionGeneratedUnder.restrict_subset {m : MeasurableSpace α}
    {C C' : Set α} (hCsub : C' ⊆ C) (hC'm : MeasurableSet[m] C')
    (D : ℕ → Set α) (hDm : ∀ n, MeasurableSet[m] (D n))
    (hDdisj : Pairwise (Function.onFun Disjoint D)) (hDiUnion : ⋃ n, D n = C)
    (hgen : m.comap (Subtype.val : C → α) =
      generateFrom (Set.range fun n ↦ (Subtype.val : C → α) ⁻¹' D n)) :
    ∃ D' : ℕ → Set α, (∀ n, MeasurableSet[m] (D' n)) ∧
      Pairwise (Function.onFun Disjoint D') ∧ ⋃ n, D' n = C' ∧
      m.comap (Subtype.val : C' → α) =
        generateFrom (Set.range fun n ↦ (Subtype.val : C' → α) ⁻¹' D' n) := by
  refine ⟨fun n ↦ D n ∩ C', fun n ↦ @MeasurableSet.inter α m _ _ (hDm n) hC'm, ?_, ?_, ?_⟩
  · exact fun _ _ hij ↦ (hDdisj hij).mono inter_subset_left inter_subset_left
  · rw [← iUnion_inter, hDiUnion, inter_eq_right.mpr hCsub]
  · have hsub : (Subtype.val : C' → α) = (Subtype.val : C → α) ∘ Set.inclusion hCsub := rfl
    conv_lhs => rw [hsub, ← comap_comp, hgen, comap_generateFrom]
    congr 1
    ext u
    simp only [mem_image, mem_range, exists_exists_eq_and]
    refine exists_congr fun n ↦ ?_
    have hpre : Set.inclusion hCsub ⁻¹' ((Subtype.val : C → α) ⁻¹' D n) =
        (Subtype.val : C' → α) ⁻¹' (D n ∩ C') := by
      ext ⟨x, hx⟩
      simp
    rw [hpre]

/-- If $m_1$ and $m_2$ agree on an ambient full-measure set $C$ that is measurable in both $m_1$
and $m_2$, then
`m₁.IsCountablyPartitionGeneratedUnder μ ↔ m₂.IsCountablyPartitionGeneratedUnder μ`. -/
theorem isCountablyPartitionGeneratedUnder_congr_comap_val {m₁ m₂ m₀ : MeasurableSpace α}
    {μ : @Measure α m₀} {C : Set α} (hC₁ : MeasurableSet[m₁] C)
    (hC₂ : MeasurableSet[m₂] C) (hCnull : μ Cᶜ = 0)
    (hEq : m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α)) :
    m₁.IsCountablyPartitionGeneratedUnder μ ↔ m₂.IsCountablyPartitionGeneratedUnder μ := by
  suffices aux : ∀ {n₁ n₂ : MeasurableSpace α},
      MeasurableSet[n₁] C → MeasurableSet[n₂] C →
      n₁.comap (Subtype.val : C → α) = n₂.comap (Subtype.val : C → α) →
      n₁.IsCountablyPartitionGeneratedUnder μ → n₂.IsCountablyPartitionGeneratedUnder μ from
    ⟨aux hC₁ hC₂ hEq, aux hC₂ hC₁ hEq.symm⟩
  intro n₁ n₂ hn₁ hn₂ htr ⟨C₁, hC₁m, hC₁null, D, hDm, hDdisj, hDiUnion, hgen⟩
  have hC'null : μ (C₁ ∩ C)ᶜ = 0 := by
    rw [compl_inter]
    exact measure_union_null hC₁null hCnull
  have hC'm₁ : MeasurableSet[n₁] (C₁ ∩ C) := @MeasurableSet.inter α n₁ _ _ hC₁m hn₁
  obtain ⟨tC, htC, hinterC⟩ := (comap_val_eq_iff_inter_eq.mp htr).1 C₁ hC₁m
  have hC'm₂ : MeasurableSet[n₂] (C₁ ∩ C) := hinterC ▸ @MeasurableSet.inter α n₂ _ _ htC hn₂
  obtain ⟨D', hD'm, hD'disj, hD'iUnion, hD'gen⟩ :=
    IsCountablyPartitionGeneratedUnder.restrict_subset inter_subset_left hC'm₁
      D hDm hDdisj hDiUnion hgen
  refine ⟨C₁ ∩ C, hC'm₂, hC'null, D', fun n ↦ ?_, hD'disj, hD'iUnion, ?_⟩
  · obtain ⟨t, ht, hinter⟩ := (comap_val_eq_iff_inter_eq.mp htr).1 (D' n) (hD'm n)
    have hD'sub : D' n ⊆ C := by
      have hsub : D' n ⊆ C₁ ∩ C := hD'iUnion ▸ subset_iUnion D' n
      exact hsub.trans inter_subset_right
    rw [← inter_eq_left.mpr hD'sub, hinter]
    exact @MeasurableSet.inter α n₂ _ _ ht hn₂
  · exact (comap_subtypeVal_eq_of_subset inter_subset_right htr.symm).trans hD'gen

/-- If $\mu \neq 0$ vanishes on all singletons (`MeasureTheory.NullSingletonClass μ`) and every
$m$-measurable atom is a singleton, then $m$ cannot be countably partition-generated under $\mu$.
-/
theorem not_isCountablyPartitionGeneratedUnder_of_nullSingletonClass
    {m m₀ : MeasurableSpace α} {μ : @Measure α m₀}
    [@NullSingletonClass α m₀ μ] [NeZero μ]
    (hm_sing : ∀ x : α, @measurableAtom α m x = {x}) :
    ¬ m.IsCountablyPartitionGeneratedUnder μ := by
  rintro ⟨C, -, hCnull, D, -, hDdisj, hDiUnion, hgen⟩
  have hD_null : ∀ n, μ (D n) = 0 := by
    intro n
    have hDsub : (D n).Subsingleton := by
      intro x hx y hy
      have hxC : x ∈ C := hDiUnion ▸ mem_iUnion.mpr ⟨n, hx⟩
      have hyC : y ∈ C := hDiUnion ▸ mem_iUnion.mpr ⟨n, hy⟩
      have hdisj' : Pairwise (Function.onFun Disjoint
          fun k ↦ (Subtype.val : C → α) ⁻¹' D k) :=
        fun i j hij ↦ (hDdisj hij).preimage Subtype.val
      have hat := measurableAtom_generateFrom_partition hdisj' (n := n) (x := ⟨x, hxC⟩) hx
      rw [← hgen, measurableAtom_comap_subtypeVal, hm_sing x] at hat
      have hy_mem : (⟨y, hyC⟩ : C) ∈ (Subtype.val : C → α) ⁻¹' D n := hy
      rw [← hat, mem_preimage, mem_singleton_iff] at hy_mem
      exact hy_mem.symm
    exact @Set.Subsingleton.measure_zero α m₀ (D n) hDsub μ _
  have hC_zero : μ C = 0 := by
    rw [← hDiUnion]
    exact measure_iUnion_null hD_null
  have huniv_zero : μ Set.univ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      μ Set.univ ≤ μ C + μ Cᶜ :=
        (measure_mono (union_compl_self C).ge).trans (measure_union_le C Cᶜ)
      _ = 0 := by rw [hC_zero, hCnull, add_zero]
  exact (@MeasureTheory.Measure.measure_univ_ne_zero α m₀ μ).mpr (NeZero.ne μ) huniv_zero

/-- **Almost-everywhere Blackwell Theorem (trace form)**: on a standard Borel space
$(\alpha, m_\alpha)$ equipped with a measure $\mu$, if $m_1, m_2 \le m_\alpha$ are both countably
generated under $\mu$ and have equal measurable atoms $\mu$-almost everywhere, then there exists an
ambient-measurable full-measure set $C$ ($\mu(C^c) = 0$) on which $m_1|_C = m_2|_C$. -/
theorem exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder
    [mα : MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (h₁ : m₁.IsCountablyGeneratedUnder μ) (h₂ : m₂.IsCountablyGeneratedUnder μ)
    (hatom : ∀ᵐ x ∂μ, @measurableAtom α m₁ x = @measurableAtom α m₂ x) :
    ∃ C : Set α, MeasurableSet[mα] C ∧ μ Cᶜ = 0 ∧
      m₁.comap (Subtype.val : C → α) = m₂.comap (Subtype.val : C → α) := by
  obtain ⟨C₁, hC₁m, hC₁null, hcg₁⟩ := h₁
  obtain ⟨C₂, hC₂m, hC₂null, hcg₂⟩ := h₂
  obtain ⟨N, hsubN, hNm, hNnull⟩ :=
    @exists_measurable_superset_of_null α mα μ _ (ae_iff.mp hatom)
  let C := (C₁ ∩ C₂) ∩ Nᶜ
  have hCm : MeasurableSet[mα] C := ((hm₁ _ hC₁m).inter (hm₂ _ hC₂m)).inter hNm.compl
  have hCnull : μ Cᶜ = 0 := by
    change μ ((C₁ ∩ C₂) ∩ Nᶜ)ᶜ = 0
    rw [compl_inter, compl_inter, compl_compl]
    exact measure_union_null (measure_union_null hC₁null hC₂null) hNnull
  have hcgC₁ : @CountablyGenerated C (m₁.comap (Subtype.val : C → α)) :=
    countablyGenerated_comap_subtypeVal_of_subset (inter_subset_left.trans inter_subset_left) hcg₁
  have hcgC₂ : @CountablyGenerated C (m₂.comap (Subtype.val : C → α)) :=
    countablyGenerated_comap_subtypeVal_of_subset (inter_subset_left.trans inter_subset_right) hcg₂
  refine ⟨C, hCm, hCnull, @measurableSpace_comap_val_eq_of_forall_measurableAtom_inter_eq
    α mα _ C hCm m₁ m₂ hm₁ hm₂ hcgC₁ hcgC₂ fun x hx ↦ ?_⟩
  have hxN : x ∉ N := hx.2
  have heq : @measurableAtom α m₁ x = @measurableAtom α m₂ x := by
    by_contra hne
    exact hxN (hsubN hne)
  rw [heq]

/-- **Almost-everywhere Blackwell Theorem (eventual $\sigma$-algebra form)**: under the hypotheses
of `exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder`, $m_1$ and $m_2$ have the same
$\mu$-eventual $\sigma$-algebra
`eventuallyMeasurableSpace m₁ (ae μ) = eventuallyMeasurableSpace m₂ (ae μ)`. -/
theorem eventuallyMeasurableSpace_eq_of_isCountablyGeneratedUnder
    [mα : MeasurableSpace α] [StandardBorelSpace α] {μ : Measure α}
    {m₁ m₂ : MeasurableSpace α} (hm₁ : m₁ ≤ mα) (hm₂ : m₂ ≤ mα)
    (h₁ : m₁.IsCountablyGeneratedUnder μ) (h₂ : m₂.IsCountablyGeneratedUnder μ)
    (hatom : ∀ᵐ x ∂μ, @measurableAtom α m₁ x = @measurableAtom α m₂ x) :
    eventuallyMeasurableSpace m₁ (ae μ) = eventuallyMeasurableSpace m₂ (ae μ) := by
  obtain ⟨C, -, hCnull, htr⟩ :=
    @exists_measurableSet_comap_val_eq_of_isCountablyGeneratedUnder α mα _ μ m₁ m₂ hm₁ hm₂
      h₁ h₂ hatom
  suffices aux : ∀ {n₁ n₂ : MeasurableSpace α},
      n₁.comap (Subtype.val : C → α) ≤ n₂.comap (Subtype.val : C → α) →
      eventuallyMeasurableSpace n₁ (ae μ) ≤ eventuallyMeasurableSpace n₂ (ae μ) from
    le_antisymm (aux htr.le) (aux htr.ge)
  intro n₁ n₂ hle s ⟨t₁, ht₁, hst⟩
  obtain ⟨t₂, ht₂, hinter⟩ := comap_val_le_iff_inter_eq.mp hle t₁ ht₁
  refine ⟨t₂, ht₂, hst.trans ?_⟩
  rw [Filter.eventuallyEqSet_iff, ae_iff]
  refine measure_mono_null ?_ hCnull
  intro x hx hxC
  have hmem : x ∈ t₁ ∩ C ↔ x ∈ t₂ ∩ C := by rw [hinter]
  exact hx (by simpa only [mem_inter_iff, hxC, and_true] using hmem)

end UnderMeasure

/-! ### Real-line positive and sharpness witnesses -/

section Witnesses

@[instance_reducible]
private def ratIooSigma : MeasurableSpace ℝ :=
  generateFrom (Set.range fun p : ℚ × ℚ ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ))

private lemma ratIooSigma_le_borel : ratIooSigma ≤ borel ℝ := by
  refine generateFrom_le ?_
  rintro _ ⟨p, rfl⟩
  exact isOpen_Ioo.measurableSet

/-- Every measurable atom in the $\sigma$-algebra generated by open rational intervals `(p.1, p.2)`
on $\mathbb{R}$ is a singleton `{x}`. -/
theorem measurableAtom_generateFrom_Ioo_rat (x : ℝ) :
    @measurableAtom ℝ (generateFrom (Set.range fun p : ℚ × ℚ ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ))) x =
      {x} := by
  refine Subset.antisymm (fun y hy ↦ ?_) (by simp)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hyx | hxy
  · obtain ⟨p, hyp, hpx⟩ := exists_rat_btwn hyx
    obtain ⟨q, hxq⟩ := exists_rat_gt x
    have hs : MeasurableSet[ratIooSigma] (Set.Ioo (p : ℝ) (q : ℝ)) :=
      measurableSet_generateFrom ⟨(p, q), rfl⟩
    have hy_mem := @mem_of_mem_measurableAtom ℝ ratIooSigma x y hy _ hs ⟨hpx, hxq⟩
    exact hyp.not_ge hy_mem.1.le
  · obtain ⟨p, hpx⟩ := exists_rat_lt x
    obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
    have hs : MeasurableSet[ratIooSigma] (Set.Ioo (p : ℝ) (q : ℝ)) :=
      measurableSet_generateFrom ⟨(p, q), rfl⟩
    have hy_mem := @mem_of_mem_measurableAtom ℝ ratIooSigma x y hy _ hs ⟨hpx, hxq⟩
    exact hqy.not_ge hy_mem.2.le

/-- **Positive Blackwell witness on $\mathbb{R}$**: the $\sigma$-algebra generated by countable open
rational intervals `(p.1, p.2)` has singleton atoms matching `borel ℝ` and therefore coincides with
`borel ℝ` by `MeasurableSpace.measurableSpace_eq_of_forall_measurableAtom_eq`. -/
theorem generateFrom_Ioo_rat_eq_borel :
    generateFrom (Set.range fun p : ℚ × ℚ ↦ Set.Ioo (p.1 : ℝ) (p.2 : ℝ)) = borel ℝ := by
  have hcgQ : @CountablyGenerated ℝ ratIooSigma :=
    @CountablyGenerated.mk ℝ ratIooSigma ⟨_, countable_range _, rfl⟩
  have hcgB : @CountablyGenerated ℝ (borel ℝ) := inferInstance
  refine @measurableSpace_eq_of_forall_measurableAtom_eq ℝ Real.measurableSpace inferInstance
    ratIooSigma (borel ℝ) ratIooSigma_le_borel le_rfl hcgQ hcgB fun x ↦ ?_
  rw [ratIooSigma, measurableAtom_generateFrom_Ioo_rat, measurableAtom_of_measurableSingletonClass]

/-- Every measurable atom in `borel ℝ` is a singleton `{x}`. -/
theorem measurableAtom_borel_real (x : ℝ) :
    @measurableAtom ℝ (borel ℝ) x = {x} :=
  measurableAtom_of_measurableSingletonClass x

/-- `MeasurableSpace.countableCocountable ℝ` and `borel ℝ` have identical measurable atoms at every
point $x \in \mathbb{R}$. -/
theorem forall_measurableAtom_countableCocountable_eq_borel_real (x : ℝ) :
    @measurableAtom ℝ (countableCocountable ℝ) x = @measurableAtom ℝ (borel ℝ) x := by
  rw [measurableAtom_countableCocountable, measurableAtom_borel_real]

/-- **Sharpness of `[CountablyGenerated]` in Blackwell's theorem**: on the standard Borel space
$\mathbb{R}$, `countableCocountable ℝ` and `borel ℝ` are sub-$\sigma$-algebras of `borel ℝ` with
identical singleton measurable atoms everywhere, yet `countableCocountable ℝ < borel ℝ` because
`countableCocountable ℝ` is not countably generated. -/
theorem exists_same_measurableAtom_ne_of_not_countablyGenerated :
    ∃ m₁ m₂ : MeasurableSpace ℝ,
      m₁ ≤ borel ℝ ∧ m₂ ≤ borel ℝ ∧ @CountablyGenerated ℝ m₂ ∧ ¬ @CountablyGenerated ℝ m₁ ∧
        (∀ x : ℝ, @measurableAtom ℝ m₁ x = @measurableAtom ℝ m₂ x) ∧ m₁ < m₂ :=
  ⟨countableCocountable ℝ, borel ℝ, countableCocountable_le_borel ℝ, le_rfl, inferInstance,
    not_countablyGenerated_countableCocountable_real,
    forall_measurableAtom_countableCocountable_eq_borel_real, countableCocountable_real_lt_borel⟩

/-- **Separation witness (`IsCountablyGeneratedUnder` vs `CountablyGenerated`)**: on $\mathbb{R}$,
`countableCocountable ℝ` is countably generated under the Dirac probability measure
`Measure.dirac (0 : ℝ)` (with full-measure witness $C = \{0\}$). -/
theorem isCountablyGeneratedUnder_countableCocountable_dirac_real :
    (countableCocountable ℝ).IsCountablyGeneratedUnder (Measure.dirac (0 : ℝ)) :=
  IsCountablyGeneratedUnder.of_dirac
    (measurableSet_countableCocountable_of_finite (finite_singleton (0 : ℝ)))
    (measurableSet_singleton (0 : ℝ))

/-- On $\mathbb{R}$, `countableCocountable ℝ` is in fact countably partition-generated under
`Measure.dirac (0 : ℝ)`. -/
theorem isCountablyPartitionGeneratedUnder_countableCocountable_dirac_real :
    (countableCocountable ℝ).IsCountablyPartitionGeneratedUnder (Measure.dirac (0 : ℝ)) :=
  IsCountablyPartitionGeneratedUnder.of_dirac
    (measurableSet_countableCocountable_of_finite (finite_singleton (0 : ℝ)))
    (measurableSet_singleton (0 : ℝ))

/-- Packaged separation witness on $\mathbb{R}$ exhibiting a probability measure $\mu$ and a
sub-$\sigma$-algebra $m \le \mathrm{borel}\;\mathbb{R}$ such that `m.IsCountablyGeneratedUnder μ`
holds while `¬ @CountablyGenerated ℝ m`. -/
theorem exists_isCountablyGeneratedUnder_not_countablyGenerated :
    ∃ (μ : Measure ℝ) (m : MeasurableSpace ℝ),
      IsProbabilityMeasure μ ∧ m ≤ borel ℝ ∧ m.IsCountablyGeneratedUnder μ ∧
        ¬ @CountablyGenerated ℝ m :=
  ⟨Measure.dirac (0 : ℝ), countableCocountable ℝ, ⟨Measure.dirac_apply_of_mem (mem_univ _)⟩,
    countableCocountable_le_borel ℝ,
    isCountablyGeneratedUnder_countableCocountable_dirac_real,
    not_countablyGenerated_countableCocountable_real⟩

end Witnesses

end MeasurableSpace

module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card
import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# The Bergeron–Hohlweg–Zabrocki Partial Order on Coxeter Groups

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. Every element `w : W` factors uniquely along `cs.parabolic J` as `w = w^J * w_J`, where
`w^J = cs.minimalCosetRep J w` has minimal length in its left coset and
`w_J = cs.rightParabolicPart J w` lies in `cs.parabolic J`, with additive lengths.

This module develops the API for `cs.rightParabolicPart`, nested parabolic and support
compatibilities, and restriction to `cs.parabolicSystem J`; defines the
**Bergeron–Hohlweg–Zabrocki (BHZ) partial order** `cs.BhzLE u v` (`v_{S(u)} = u`) and bundled
poset `cs.BhzPoset`; characterizes maximal elements and principal upper ideals; proves
unconditionally the closed-form Möbius function formula on `cs.BhzPoset` for finite Coxeter
groups; and provides concrete witnesses on `TauCeti.permCoxeterSystem 3`.

## Main declarations

* `CoxeterSystem.rightParabolicPart`, `CoxeterSystem.isMinimalCosetRep_mul_of_subset`,
  `CoxeterSystem.rightParabolicPart_rightParabolicPart_of_subset`,
  `CoxeterSystem.minimalCosetRep_eq_mul_of_subset`: right parabolic decomposition and nested
  compatibility for `I ⊆ K`.
* `CoxeterSystem.support_mul_of_length_add`,
  `CoxeterSystem.support_eq_union_minimalCosetRep_rightParabolicPart`: support additivity.
* `CoxeterSystem.parabolicSystem_support`, `CoxeterSystem.parabolicSystem_minimalCosetRep`,
  `CoxeterSystem.parabolicSystem_rightParabolicPart`: restriction to `cs.parabolicSystem J`.
* `CoxeterSystem.BhzLE`, `CoxeterSystem.BhzPoset`, `CoxeterSystem.isMax_bhzPoset_iff`,
  `CoxeterSystem.bhzIciEquiv`, `CoxeterSystem.bhzFixedSupportEquiv`: BHZ poset structure,
  maximal elements, and upper-ideal bijections.
* `CoxeterSystem.mu_bhzPoset`: exact Möbius function formula on `cs.BhzPoset`.
* `CoxeterSystem.exists_bhzOrder_witnesses_permCoxeterSystem`: concrete witnesses on `S₃`.

## References

* N. Bergeron, C. Hohlweg, and M. Zabrocki, *Posets related to the connectivity set of Coxeter
  groups*, J. Algebra 303 (2006), 831–846.
* P. Baumann, F. Chapoton, C. Hohlweg, and H. Thomas, *Bialgebras on Coxeter groups*, preprint.
-/

public section

namespace CoxeterSystem

/-! ### Support of length-additive products and right parabolic projection -/

section RightParabolicPart

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Parabolic support distributes over length-additive products. -/
theorem support_mul_of_length_add {u v : W}
    (h : cs.length (u * v) = cs.length u + cs.length v) :
    cs.support (u * v) = cs.support u ∪ cs.support v := by
  obtain ⟨ω₁, hω₁, rfl⟩ := cs.exists_isReduced u
  obtain ⟨ω₂, hω₂, rfl⟩ := cs.exists_isReduced v
  have hred : cs.IsReduced (ω₁ ++ ω₂) := by
    rw [IsReduced, cs.wordProd_append, h, hω₁.eq, hω₂.eq, List.length_append]
  rw [← cs.wordProd_append, cs.support_eq_setOf_mem_of_isReduced hred,
    cs.support_eq_setOf_mem_of_isReduced hω₁, cs.support_eq_setOf_mem_of_isReduced hω₂]
  ext i; simp

/-- Every right descent of `w` lies in `cs.support w`. -/
theorem mem_support_of_isRightDescent {w : W} {i : B} (h : cs.IsRightDescent w i) :
    i ∈ cs.support w := by
  have hlen : cs.length ((w * cs.simple i) * cs.simple i) =
      cs.length (w * cs.simple i) + cs.length (cs.simple i) := by
    rw [cs.simple_mul_simple_cancel_right, cs.length_simple]
    exact (cs.isRightDescent_iff.mp h).symm
  have hsupp := cs.support_mul_of_length_add hlen
  rw [cs.simple_mul_simple_cancel_right, cs.support_simple] at hsupp
  exact hsupp ▸ Set.mem_union_right _ (Set.mem_singleton i)

/-- Every left descent of `w` lies in `cs.support w`. -/
theorem mem_support_of_isLeftDescent {w : W} {i : B} (h : cs.IsLeftDescent w i) :
    i ∈ cs.support w :=
  cs.support_inv w ▸ cs.mem_support_of_isRightDescent (cs.isRightDescent_inv_iff.mpr h)

/-- The **right parabolic part** of `w` modulo `J`: the unique factor `w_J ∈ cs.parabolic J` in
the canonical decomposition `w = w^J * w_J`. -/
noncomputable def rightParabolicPart (J : Set B) (w : W) : W :=
  (cs.minimalCosetRep J w)⁻¹ * w

/-- Definitional unfolding of `CoxeterSystem.rightParabolicPart`. -/
theorem rightParabolicPart_def (J : Set B) (w : W) :
    cs.rightParabolicPart J w = (cs.minimalCosetRep J w)⁻¹ * w := (rfl)

/-- The right parabolic part `cs.rightParabolicPart J w` lies in `cs.parabolic J`. -/
theorem rightParabolicPart_mem (J : Set B) (w : W) :
    cs.rightParabolicPart J w ∈ cs.parabolic J := by
  rw [rightParabolicPart]
  simpa [mul_assoc] using inv_mem (cs.inv_mul_minimalCosetRep_mem J w)

/-- Multiplying the minimal coset representative by the right parabolic part recovers `w`. -/
@[simp] theorem minimalCosetRep_mul_rightParabolicPart (J : Set B) (w : W) :
    cs.minimalCosetRep J w * cs.rightParabolicPart J w = w :=
  mul_inv_cancel_left (cs.minimalCosetRep J w) w

/-- Lengths add across the canonical decomposition `w = w^J * w_J`. -/
theorem length_minimalCosetRep_add_length_rightParabolicPart (J : Set B) (w : W) :
    cs.length (cs.minimalCosetRep J w) + cs.length (cs.rightParabolicPart J w) = cs.length w := by
  have h := cs.length_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_minimalCosetRep J w)
    (cs.rightParabolicPart_mem J w)
  rwa [cs.minimalCosetRep_mul_rightParabolicPart, eq_comm] at h

/-- Every element lies above its right parabolic part in the left weak order. -/
theorem rightParabolicPart_leftWeakLE (J : Set B) (w : W) :
    cs.LeftWeakLE (cs.rightParabolicPart J w) w := by
  rw [cs.leftWeakLE_iff, rightParabolicPart, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel,
    one_mul]
  exact cs.length_minimalCosetRep_add_length_rightParabolicPart J w

/-- Every element lies above its minimal coset representative in the right weak order. -/
theorem minimalCosetRep_rightWeakLE (J : Set B) (w : W) :
    cs.RightWeakLE (cs.minimalCosetRep J w) w :=
  cs.rightWeakLE_iff.mpr (cs.length_minimalCosetRep_add_length_rightParabolicPart J w)

/-- The minimal coset representative of `u * x` with `u ∈ W^J` and `x ∈ W_J` is `u`. -/
theorem minimalCosetRep_mul_of_isMinimalCosetRep {J : Set B} {u x : W}
    (hu : cs.IsMinimalCosetRep J u) (hx : x ∈ cs.parabolic J) :
    cs.minimalCosetRep J (u * x) = u :=
  (cs.eq_minimalCosetRep_iff.mpr ⟨hu, by simpa [mul_assoc] using inv_mem hx⟩).symm

/-- The right parabolic part of `u * x` with `u ∈ W^J` and `x ∈ W_J` is `x`. -/
theorem rightParabolicPart_mul_of_isMinimalCosetRep {J : Set B} {u x : W}
    (hu : cs.IsMinimalCosetRep J u) (hx : x ∈ cs.parabolic J) :
    cs.rightParabolicPart J (u * x) = x := by
  rw [rightParabolicPart, cs.minimalCosetRep_mul_of_isMinimalCosetRep hu hx, inv_mul_cancel_left]

/-- Characterization of `cs.rightParabolicPart J w` as the unique `x ∈ cs.parabolic J` with
`w * x⁻¹` minimal modulo `cs.parabolic J`. -/
theorem eq_rightParabolicPart_iff {J : Set B} {x w : W} :
    x = cs.rightParabolicPart J w ↔ x ∈ cs.parabolic J ∧ cs.IsMinimalCosetRep J (w * x⁻¹) := by
  refine ⟨?_, fun ⟨hx, hm⟩ ↦ ?_⟩
  · rintro rfl
    refine ⟨cs.rightParabolicPart_mem J w, ?_⟩
    have hmul : w * (cs.rightParabolicPart J w)⁻¹ = cs.minimalCosetRep J w := by
      rw [rightParabolicPart, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    exact hmul ▸ cs.isMinimalCosetRep_minimalCosetRep J w
  · have h := cs.rightParabolicPart_mul_of_isMinimalCosetRep hm hx
    rwa [inv_mul_cancel_right, eq_comm] at h

/-- Elements of `cs.parabolic J` are fixed by `cs.rightParabolicPart J`. -/
theorem rightParabolicPart_eq_self_of_mem {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    cs.rightParabolicPart J w = w := by
  simpa using cs.rightParabolicPart_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_one J) hw

/-- Elements of `cs.parabolic J` have trivial minimal coset representative modulo `J`. -/
theorem minimalCosetRep_eq_one_of_mem {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    cs.minimalCosetRep J w = 1 := by
  have h := cs.minimalCosetRep_mul_rightParabolicPart J w
  rw [cs.rightParabolicPart_eq_self_of_mem hw] at h
  exact mul_right_cancel (h.trans (one_mul w).symm)

/-- The minimal coset representative of `1` is `1`. -/
@[simp] theorem minimalCosetRep_one (J : Set B) : cs.minimalCosetRep J 1 = 1 :=
  cs.minimalCosetRep_eq_one_of_mem (one_mem _)

/-- The right parabolic part of `1` is `1`. -/
@[simp] theorem rightParabolicPart_one (J : Set B) : cs.rightParabolicPart J 1 = 1 :=
  cs.rightParabolicPart_eq_self_of_mem (one_mem _)

/-- `cs.rightParabolicPart J` is idempotent. -/
@[simp] theorem rightParabolicPart_idem (J : Set B) (w : W) :
    cs.rightParabolicPart J (cs.rightParabolicPart J w) = cs.rightParabolicPart J w :=
  cs.rightParabolicPart_eq_self_of_mem (cs.rightParabolicPart_mem J w)

/-- Modulo `∅`, the right parabolic part is `1`. -/
@[simp] theorem rightParabolicPart_empty (w : W) : cs.rightParabolicPart ∅ w = 1 := by
  have h := cs.rightParabolicPart_mem ∅ w
  rwa [cs.parabolic_empty, Subgroup.mem_bot] at h

/-- Modulo `∅`, the minimal coset representative is `w`. -/
@[simp] theorem minimalCosetRep_empty (w : W) : cs.minimalCosetRep ∅ w = w := by
  have h := cs.minimalCosetRep_mul_rightParabolicPart ∅ w
  rwa [cs.rightParabolicPart_empty, mul_one] at h

/-- Modulo `Set.univ`, the minimal coset representative is `1`. -/
@[simp] theorem minimalCosetRep_univ (w : W) : cs.minimalCosetRep Set.univ w = 1 :=
  cs.minimalCosetRep_eq_one_of_mem (cs.parabolic_univ ▸ Subgroup.mem_top w)

/-- Modulo `Set.univ`, the right parabolic part is `w`. -/
@[simp] theorem rightParabolicPart_univ (w : W) : cs.rightParabolicPart Set.univ w = w :=
  cs.rightParabolicPart_eq_self_of_mem (cs.parabolic_univ ▸ Subgroup.mem_top w)

/-- For `I ⊆ K`, the minimal coset representative modulo `I` of an element of `cs.parabolic K`
lies in `cs.parabolic K`. -/
theorem minimalCosetRep_mem_parabolic_of_subset {I K : Set B} (hIK : I ⊆ K) {w : W}
    (hw : w ∈ cs.parabolic K) : cs.minimalCosetRep I w ∈ cs.parabolic K := by
  have heq : cs.minimalCosetRep I w = w * (cs.rightParabolicPart I w)⁻¹ := by
    rw [rightParabolicPart, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact heq ▸ mul_mem hw (inv_mem (cs.parabolic_mono hIK (cs.rightParabolicPart_mem I w)))

/-- **Nested minimal coset representatives.** For `I ⊆ K`, if `u ∈ W^K` and `v ∈ W_K ∩ W^I`,
then `u * v ∈ W^I`. -/
theorem isMinimalCosetRep_mul_of_subset {I K : Set B} (hIK : I ⊆ K) {u v : W}
    (hu : cs.IsMinimalCosetRep K u) (hvK : v ∈ cs.parabolic K) (hvI : cs.IsMinimalCosetRep I v) :
    cs.IsMinimalCosetRep I (u * v) :=
  cs.isMinimalCosetRep_iff.mpr fun i hi ↦
    cs.not_isRightDescent_mul_of_isMinimalCosetRep hu hvK
      (cs.simple_mem_parabolic (hIK hi)) (cs.isMinimalCosetRep_iff.mp hvI i hi)

private lemma nested_decomposition_data {I K : Set B} (hIK : I ⊆ K) (w : W) :
    cs.IsMinimalCosetRep I
        (cs.minimalCosetRep K w * cs.minimalCosetRep I (cs.rightParabolicPart K w)) ∧
      (cs.minimalCosetRep K w * cs.minimalCosetRep I (cs.rightParabolicPart K w)) *
        cs.rightParabolicPart I (cs.rightParabolicPart K w) = w :=
  ⟨cs.isMinimalCosetRep_mul_of_subset hIK (cs.isMinimalCosetRep_minimalCosetRep K w)
    (cs.minimalCosetRep_mem_parabolic_of_subset hIK (cs.rightParabolicPart_mem K w))
    (cs.isMinimalCosetRep_minimalCosetRep I _), by
    rw [mul_assoc, cs.minimalCosetRep_mul_rightParabolicPart,
      cs.minimalCosetRep_mul_rightParabolicPart]⟩

/-- **Nested parabolic projection compatibility.** For `I ⊆ K`, `(w_K)_I = w_I`. -/
theorem rightParabolicPart_rightParabolicPart_of_subset {I K : Set B} (hIK : I ⊆ K) (w : W) :
    cs.rightParabolicPart I (cs.rightParabolicPart K w) = cs.rightParabolicPart I w := by
  obtain ⟨hmin, hprod⟩ := nested_decomposition_data cs hIK w
  have h := cs.rightParabolicPart_mul_of_isMinimalCosetRep hmin
    (cs.rightParabolicPart_mem I (cs.rightParabolicPart K w))
  exact (hprod ▸ h).symm

/-- **Nested minimal coset representative factorization.** For `I ⊆ K`, `w^I = w^K * (w_K)^I`. -/
theorem minimalCosetRep_eq_mul_of_subset {I K : Set B} (hIK : I ⊆ K) (w : W) :
    cs.minimalCosetRep I w =
      cs.minimalCosetRep K w * cs.minimalCosetRep I (cs.rightParabolicPart K w) := by
  obtain ⟨hmin, hprod⟩ := nested_decomposition_data cs hIK w
  have h := cs.minimalCosetRep_mul_of_isMinimalCosetRep hmin
    (cs.rightParabolicPart_mem I (cs.rightParabolicPart K w))
  rwa [hprod] at h

/-- Length additivity for the nested factorization `w^I = w^K * (w_K)^I` when `I ⊆ K`. -/
theorem length_minimalCosetRep_of_subset {I K : Set B} (hIK : I ⊆ K) (w : W) :
    cs.length (cs.minimalCosetRep I w) =
      cs.length (cs.minimalCosetRep K w) +
        cs.length (cs.minimalCosetRep I (cs.rightParabolicPart K w)) := by
  rw [cs.minimalCosetRep_eq_mul_of_subset hIK w]
  exact cs.length_mul_of_isMinimalCosetRep (cs.isMinimalCosetRep_minimalCosetRep K w)
    (cs.minimalCosetRep_mem_parabolic_of_subset hIK (cs.rightParabolicPart_mem K w))

/-- Parabolic support decomposes as `cs.support w = cs.support w^J ∪ cs.support w_J`. -/
theorem support_eq_union_minimalCosetRep_rightParabolicPart (J : Set B) (w : W) :
    cs.support w =
      cs.support (cs.minimalCosetRep J w) ∪ cs.support (cs.rightParabolicPart J w) := by
  have hlen : cs.length (cs.minimalCosetRep J w * cs.rightParabolicPart J w) =
      cs.length (cs.minimalCosetRep J w) + cs.length (cs.rightParabolicPart J w) := by
    rw [cs.minimalCosetRep_mul_rightParabolicPart]
    exact (cs.length_minimalCosetRep_add_length_rightParabolicPart J w).symm
  have h := cs.support_mul_of_length_add hlen
  rwa [cs.minimalCosetRep_mul_rightParabolicPart] at h

/-- The support of `w^J` is contained in `cs.support w`. -/
theorem support_minimalCosetRep_subset (J : Set B) (w : W) :
    cs.support (cs.minimalCosetRep J w) ⊆ cs.support w :=
  (cs.support_eq_union_minimalCosetRep_rightParabolicPart J w).symm ▸ Set.subset_union_left

/-- The support of `w_J` is contained in `cs.support w ∩ J`. -/
theorem support_rightParabolicPart_subset (J : Set B) (w : W) :
    cs.support (cs.rightParabolicPart J w) ⊆ cs.support w ∩ J :=
  Set.subset_inter
    ((cs.support_eq_union_minimalCosetRep_rightParabolicPart J w).symm ▸ Set.subset_union_right)
    (cs.mem_parabolic_iff_support_subset.mp (cs.rightParabolicPart_mem J w))

end RightParabolicPart

/-! ### Restriction of support and parabolic factorizations to `cs.parabolicSystem J` -/

section ParabolicSystemCompat

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma exists_list_map_subtype_val {J : Set B} {I : Set J} :
    ∀ {σ : List B}, (∀ b ∈ σ, b ∈ Subtype.val '' I) →
      ∃ ω : List J, (∀ i ∈ ω, i ∈ I) ∧ ω.map Subtype.val = σ
  | [], _ => ⟨[], by simp, rfl⟩
  | b :: σ, hσ => by
    obtain ⟨i, hiI, rfl⟩ := hσ b List.mem_cons_self
    obtain ⟨ω, hω, hmap⟩ :=
      exists_list_map_subtype_val fun c hc ↦ hσ c (List.mem_cons_of_mem i.val hc)
    exact ⟨i :: ω, fun j hj ↦ (List.mem_cons.mp hj).elim (· ▸ hiI) (hω j), by simp [hmap]⟩

/-- Standard parabolic subgroups of `cs.parabolicSystem J` agree with ambient parabolic
subgroups. -/
theorem parabolicSystem_mem_parabolic_iff (J : Set B) (I : Set J) (x : cs.parabolic J) :
    x ∈ (cs.parabolicSystem J).parabolic I ↔ x.val ∈ cs.parabolic (Subtype.val '' I) := by
  rw [mem_parabolic_iff_exists_wordProd_eq, mem_parabolic_iff_exists_wordProd_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨ω, hω, rfl⟩
    refine ⟨ω.map Subtype.val, fun b hb ↦ ?_, (cs.parabolicSystem_wordProd J ω).symm⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb; exact ⟨i, hω i hi, rfl⟩
  · rintro ⟨σ, hσ, hprod⟩
    obtain ⟨ω, hω, rfl⟩ := exists_list_map_subtype_val hσ
    exact ⟨ω, hω, Subtype.ext (by rw [cs.parabolicSystem_wordProd, hprod])⟩

/-- Right descents in `cs.parabolicSystem J` agree with ambient right descents. -/
@[simp] theorem parabolicSystem_isRightDescent_iff (J : Set B) (w : cs.parabolic J) (i : J) :
    (cs.parabolicSystem J).IsRightDescent w i ↔ cs.IsRightDescent w.val i.val := by
  rw [IsRightDescent, IsRightDescent, cs.parabolicSystem_length, cs.parabolicSystem_length,
    Subgroup.coe_mul, cs.parabolicSystem_simple]

/-- Minimal coset representatives in `cs.parabolicSystem J` agree with ambient ones modulo
`Subtype.val '' I`. -/
theorem parabolicSystem_isMinimalCosetRep_iff (J : Set B) (I : Set J) (w : cs.parabolic J) :
    (cs.parabolicSystem J).IsMinimalCosetRep I w ↔
        cs.IsMinimalCosetRep (Subtype.val '' I) w.val := by
  rw [isMinimalCosetRep_iff, isMinimalCosetRep_iff]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    cs.parabolicSystem_isRightDescent_iff]

/-- The image of the parabolic support in `cs.parabolicSystem J` under `Subtype.val` equals the
ambient parabolic support. -/
@[simp] theorem parabolicSystem_support (J : Set B) (w : cs.parabolic J) :
    Subtype.val '' (cs.parabolicSystem J).support w = cs.support w.val := by
  obtain ⟨ω, hω, rfl⟩ := (cs.parabolicSystem J).exists_isReduced w
  have hred : cs.IsReduced (ω.map Subtype.val) := (cs.parabolicSystem_isReduced_iff J ω).mp hω
  rw [cs.parabolicSystem_wordProd, cs.support_eq_setOf_mem_of_isReduced hred,
    (cs.parabolicSystem J).support_eq_setOf_mem_of_isReduced hω]
  ext b; simp

/-- The parabolic support in `cs.parabolicSystem J` is the preimage of `cs.support w.1`. -/
theorem parabolicSystem_support_eq_preimage (J : Set B) (w : cs.parabolic J) :
    (cs.parabolicSystem J).support w = Subtype.val ⁻¹' cs.support w.val := by
  rw [← cs.parabolicSystem_support J w, Set.preimage_image_eq _ Subtype.val_injective]

/-- Minimal coset representatives in `cs.parabolicSystem J` coerce to ambient ones modulo
`Subtype.val '' I`. -/
@[simp] theorem parabolicSystem_minimalCosetRep (J : Set B) (I : Set J) (w : cs.parabolic J) :
    ((cs.parabolicSystem J).minimalCosetRep I w : W) =
      cs.minimalCosetRep (Subtype.val '' I) w.val :=
  cs.eq_minimalCosetRep_iff.mpr
    ⟨(cs.parabolicSystem_isMinimalCosetRep_iff J I _).mp
      ((cs.parabolicSystem J).isMinimalCosetRep_minimalCosetRep I w),
     (cs.parabolicSystem_mem_parabolic_iff J I _).mp
      ((cs.parabolicSystem J).inv_mul_minimalCosetRep_mem I w)⟩

/-- Right parabolic parts in `cs.parabolicSystem J` coerce to ambient ones modulo
`Subtype.val '' I`. -/
@[simp] theorem parabolicSystem_rightParabolicPart (J : Set B) (I : Set J) (w : cs.parabolic J) :
    ((cs.parabolicSystem J).rightParabolicPart I w : W) =
      cs.rightParabolicPart (Subtype.val '' I) w.val := by
  rw [rightParabolicPart, rightParabolicPart, Subgroup.coe_mul, Subgroup.coe_inv,
    cs.parabolicSystem_minimalCosetRep]

end ParabolicSystemCompat

/-! ### The Bergeron–Hohlweg–Zabrocki partial order -/

section BhzOrder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **Bergeron–Hohlweg–Zabrocki (BHZ) partial order** relation on `W`: `u` precedes `v` when
the right parabolic part of `v` modulo `cs.support u` equals `u`. -/
def BhzLE (u v : W) : Prop := cs.rightParabolicPart (cs.support u) v = u

/-- Definitional unfolding of `CoxeterSystem.BhzLE`. -/
theorem bhzLE_def (u v : W) :
    cs.BhzLE u v = (cs.rightParabolicPart (cs.support u) v = u) := (rfl)

/-- Characterization of `cs.BhzLE u v` via `cs.rightParabolicPart`. -/
@[grind =] theorem bhzLE_iff {u v : W} :
    cs.BhzLE u v ↔ cs.rightParabolicPart (cs.support u) v = u := Iff.rfl

/-- `cs.BhzLE u v` holds iff `v * u⁻¹` is a minimal coset representative modulo `cs.support u`. -/
theorem bhzLE_iff_isMinimalCosetRep {u v : W} :
    cs.BhzLE u v ↔ cs.IsMinimalCosetRep (cs.support u) (v * u⁻¹) := by
  rw [bhzLE_iff, eq_comm, cs.eq_rightParabolicPart_iff, and_iff_right (cs.mem_parabolic_support u)]

/-- Reflexivity of the BHZ partial order. -/
@[refl] theorem bhzLE_refl (u : W) : cs.BhzLE u u :=
  cs.rightParabolicPart_eq_self_of_mem (cs.mem_parabolic_support u)

section BhzDot

variable {cs}

/-- Reflexivity of the BHZ partial order in dot notation. -/
theorem BhzLE.refl (u : W) : cs.BhzLE u u := cs.bhzLE_refl u

/-- The BHZ order implies inclusion of parabolic supports. -/
theorem BhzLE.support_subset {u v : W} (h : cs.BhzLE u v) : cs.support u ⊆ cs.support v := by
  have hsub := cs.support_rightParabolicPart_subset (cs.support u) v
  rw [h] at hsub
  exact hsub.trans Set.inter_subset_left

/-- Transitivity of the BHZ partial order. -/
theorem BhzLE.trans {u v w : W} (huv : cs.BhzLE u v) (hvw : cs.BhzLE v w) : cs.BhzLE u w := by
  rw [cs.bhzLE_iff, ← cs.rightParabolicPart_rightParabolicPart_of_subset huv.support_subset w,
    hvw, huv]

/-- Antisymmetry of the BHZ partial order. -/
theorem BhzLE.antisymm {u v : W} (huv : cs.BhzLE u v) (hvu : cs.BhzLE v u) : u = v := by
  have hv : v ∈ cs.parabolic (cs.support u) :=
    Set.Subset.antisymm huv.support_subset hvu.support_subset ▸ cs.mem_parabolic_support v
  rw [cs.bhzLE_iff, cs.rightParabolicPart_eq_self_of_mem hv] at huv
  exact huv.symm

/-- Strict BHZ comparisons strictly enlarge parabolic support. -/
theorem BhzLE.support_ssubset_of_ne {u v : W} (huv : cs.BhzLE u v) (hne : u ≠ v) :
    cs.support u ⊂ cs.support v :=
  huv.support_subset.ssubset_of_ne fun heq ↦ by
    have hv : v ∈ cs.parabolic (cs.support u) := heq ▸ cs.mem_parabolic_support v
    rw [cs.bhzLE_iff, cs.rightParabolicPart_eq_self_of_mem hv] at huv
    exact hne huv.symm

/-- Monotonicity of support cardinality along the BHZ order. -/
theorem BhzLE.ncard_support_le {u v : W} (huv : cs.BhzLE u v) :
    (cs.support u).ncard ≤ (cs.support v).ncard :=
  Set.ncard_le_ncard huv.support_subset (cs.finite_support v)

/-- Strict monotonicity of support cardinality along strict BHZ comparisons. -/
theorem BhzLE.ncard_support_lt_of_ne {u v : W} (huv : cs.BhzLE u v) (hne : u ≠ v) :
    (cs.support u).ncard < (cs.support v).ncard :=
  Set.ncard_lt_ncard (huv.support_ssubset_of_ne hne) (cs.finite_support v)

/-- The BHZ order refines the left weak order. -/
theorem BhzLE.leftWeakLE {u v : W} (huv : cs.BhzLE u v) : cs.LeftWeakLE u v := by
  have h := cs.rightParabolicPart_leftWeakLE (cs.support u) v; rwa [huv] at h

/-- When `cs.BhzLE u v`, `v^{S(u)} * u = v`. -/
theorem BhzLE.minimalCosetRep_mul_eq {u v : W} (huv : cs.BhzLE u v) :
    cs.minimalCosetRep (cs.support u) v * u = v := by
  have h := cs.minimalCosetRep_mul_rightParabolicPart (cs.support u) v; rwa [huv] at h

/-- When `cs.BhzLE u v`, lengths add across `v = v^{S(u)} * u`. -/
theorem BhzLE.length_minimalCosetRep_add {u v : W} (huv : cs.BhzLE u v) :
    cs.length (cs.minimalCosetRep (cs.support u) v) + cs.length u = cs.length v := by
  have h := cs.length_minimalCosetRep_add_length_rightParabolicPart (cs.support u) v
  rwa [huv] at h

end BhzDot

/-- The identity `1` is the least element in the BHZ partial order. -/
@[simp] theorem one_bhzLE (v : W) : cs.BhzLE 1 v := by simp [BhzLE]

/-- An element precedes `1` in the BHZ order if and only if it equals `1`. -/
@[simp] theorem bhzLE_one_iff {u : W} : cs.BhzLE u 1 ↔ u = 1 :=
  ⟨fun h ↦ h.antisymm (cs.one_bhzLE u), fun h ↦ h ▸ cs.bhzLE_refl 1⟩

/-- Left multiplication of `u` by a minimal coset representative modulo `cs.support u` lies above
`u` in the BHZ order. -/
theorem bhzLE_mul_left_of_isMinimalCosetRep {u w : W}
    (hw : cs.IsMinimalCosetRep (cs.support u) w) : cs.BhzLE u (w * u) :=
  cs.rightParabolicPart_mul_of_isMinimalCosetRep hw (cs.mem_parabolic_support u)

/-- Every right parabolic part `cs.rightParabolicPart J v` precedes `v` in the BHZ order. -/
theorem rightParabolicPart_bhzLE (J : Set B) (v : W) :
    cs.BhzLE (cs.rightParabolicPart J v) v := by
  have hsub : cs.support (cs.rightParabolicPart J v) ⊆ J :=
    (cs.support_rightParabolicPart_subset J v).trans Set.inter_subset_right
  rw [cs.bhzLE_iff, ← cs.rightParabolicPart_rightParabolicPart_of_subset hsub v]
  exact cs.rightParabolicPart_eq_self_of_mem (cs.mem_parabolic_support _)

/-- The BHZ order on `cs.parabolicSystem J` is the restriction of the ambient BHZ order. -/
theorem bhzLE_parabolicSystem_iff {J : Set B} {u v : cs.parabolic J} :
    (cs.parabolicSystem J).BhzLE u v ↔ cs.BhzLE u.val v.val := by
  rw [BhzLE, BhzLE, Subtype.ext_iff, cs.parabolicSystem_rightParabolicPart,
    cs.parabolicSystem_support]

end BhzOrder

/-! ### Bundled BHZ poset carrier, maximality, and upper ideals -/

section BundledBhz

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Bundled type wrapper equipping `W` with the Bergeron–Hohlweg–Zabrocki partial order of `cs`. -/
structure BhzPoset (cs : CoxeterSystem M W) where
  /-- The underlying element of `W`. -/
  elem : W

namespace BhzPoset

/-- Wrap an element `w : W` as an element of `cs.BhzPoset`. -/
def ofElem (cs : CoxeterSystem M W) (w : W) : cs.BhzPoset := ⟨w⟩

variable {cs : CoxeterSystem M W}

/-- Two elements of `cs.BhzPoset` are equal if their underlying group elements agree. -/
@[ext (iff := false)] theorem ext {x y : cs.BhzPoset} (h : x.elem = y.elem) : x = y := by
  cases x; cases y; congr

/-- Extensionality characterization of equality in `cs.BhzPoset`. -/
theorem ext_iff {x y : cs.BhzPoset} : x = y ↔ x.elem = y.elem := ⟨congrArg elem, ext⟩

/-- Unwrapping `BhzPoset.ofElem cs w` returns `w`. -/
@[simp] theorem elem_ofElem (w : W) : (ofElem cs w).elem = w := (rfl)

/-- Re-wrapping `a.elem` via `BhzPoset.ofElem cs` recovers `a`. -/
@[simp] theorem ofElem_elem (a : cs.BhzPoset) : ofElem cs a.elem = a := (rfl)

/-- Canonical equivalence between `cs.BhzPoset` and the underlying group `W`. -/
def equiv : cs.BhzPoset ≃ W where
  toFun := elem
  invFun := ofElem cs
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `BhzPoset.equiv` returns the underlying group element. -/
@[simp] theorem equiv_apply (a : cs.BhzPoset) : equiv a = a.elem := (rfl)

/-- Evaluation of `BhzPoset.equiv.symm` wraps a group element in `cs.BhzPoset`. -/
@[simp] theorem equiv_symm_apply (w : W) : (equiv (cs := cs)).symm w = ofElem cs w := (rfl)

/-- Partial order instance on `cs.BhzPoset` induced by `cs.BhzLE`. -/
instance instPartialOrder : PartialOrder cs.BhzPoset where
  le a b := cs.BhzLE a.elem b.elem
  le_refl a := cs.bhzLE_refl a.elem
  le_trans _ _ _ := BhzLE.trans
  le_antisymm _ _ h₁ h₂ := BhzPoset.ext (h₁.antisymm h₂)

/-- Comparison `a ≤ b` in `cs.BhzPoset` is equivalent to `cs.BhzLE a.elem b.elem`. -/
@[simp, grind =] theorem le_iff {a b : cs.BhzPoset} : a ≤ b ↔ cs.BhzLE a.elem b.elem := Iff.rfl

/-- Strict comparison `a < b` in `cs.BhzPoset` is `cs.BhzLE a.elem b.elem ∧ a.elem ≠ b.elem`. -/
@[simp] theorem lt_iff {a b : cs.BhzPoset} :
    a < b ↔ cs.BhzLE a.elem b.elem ∧ a.elem ≠ b.elem := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, BhzPoset.ext_iff]

/-- Bottom element instance on `cs.BhzPoset`, given by the group identity `1`. -/
instance instOrderBot : OrderBot cs.BhzPoset where
  bot := ofElem cs 1
  bot_le a := BhzPoset.le_iff.mpr (by simp [elem_ofElem])

/-- The underlying group element of `⊥ : cs.BhzPoset` is `1`. -/
@[simp] theorem bot_elem : (⊥ : cs.BhzPoset).elem = 1 := (rfl)

/-- Decidable equality on `cs.BhzPoset` transported from `W`. -/
instance instDecidableEq [DecidableEq W] : DecidableEq cs.BhzPoset := BhzPoset.equiv.decidableEq

/-- `Fintype` instance on `cs.BhzPoset` transported from `W`. -/
instance instFintype [Fintype W] : Fintype cs.BhzPoset := Fintype.ofEquiv W BhzPoset.equiv.symm

/-- `LocallyFiniteOrder` instance on `cs.BhzPoset` when `W` is finite. -/
noncomputable instance instLocallyFiniteOrder [Fintype W] : LocallyFiniteOrder cs.BhzPoset :=
  let _ : DecidableRel (· ≤ · : cs.BhzPoset → cs.BhzPoset → Prop) := Classical.decRel _
  let _ : DecidableRel (· < · : cs.BhzPoset → cs.BhzPoset → Prop) := Classical.decRel _
  Fintype.toLocallyFiniteOrder

end BhzPoset

variable (cs : CoxeterSystem M W)

/-- An element is maximal in `cs.BhzPoset` if and only if its parabolic support is all of `B`. -/
theorem isMax_bhzPoset_iff (u : W) :
    IsMax (BhzPoset.ofElem cs u) ↔ cs.support u = Set.univ := by
  refine ⟨fun hmax ↦ Set.eq_univ_iff_forall.mpr fun i ↦ ?_, fun hsupp a ha ↦ ?_⟩
  · by_contra hi
    have hmin : cs.IsMinimalCosetRep (cs.support u) (cs.simple i) := by
      refine cs.isMinimalCosetRep_iff.mpr fun j hj hd ↦ ?_
      have hlen : cs.length (cs.simple i * cs.simple j) = 0 := by
        have := cs.isRightDescent_iff.mp hd; rw [cs.length_simple] at this; omega
      have hij : i = j := cs.simple_injective
        ((mul_eq_one_iff_eq_inv.mp (cs.length_eq_zero_iff.mp hlen)).trans (cs.inv_simple j))
      exact hi (hij ▸ hj)
    have hle : BhzPoset.ofElem cs u ≤ BhzPoset.ofElem cs (cs.simple i * u) :=
      cs.bhzLE_mul_left_of_isMinimalCosetRep hmin
    have heq : cs.simple i * u = u := congrArg BhzPoset.elem (le_antisymm (hmax hle) hle)
    have := congrArg cs.length (mul_right_cancel (heq.trans (one_mul u).symm))
    simp at this
  · have hbhz : cs.BhzLE u a.elem := ha
    rw [cs.bhzLE_iff, hsupp, cs.rightParabolicPart_univ] at hbhz
    exact BhzPoset.le_iff.mpr (hbhz ▸ cs.bhzLE_refl u)

/-- **Principal upper ideal bijection in `cs.BhzPoset`.** The upper interval above `u` is in
canonical bijection with the minimal coset representatives modulo `cs.support u`, via
`v ↦ v^{S(u)}` and `w ↦ w * u`. -/
noncomputable def bhzIciEquiv (u : W) :
    Set.Ici (BhzPoset.ofElem cs u) ≃ {w : W // cs.IsMinimalCosetRep (cs.support u) w} where
  toFun v := ⟨cs.minimalCosetRep (cs.support u) v.val.elem,
    cs.isMinimalCosetRep_minimalCosetRep (cs.support u) v.val.elem⟩
  invFun w := ⟨BhzPoset.ofElem cs (w.val * u), cs.bhzLE_mul_left_of_isMinimalCosetRep w.property⟩
  left_inv v := Subtype.ext (BhzPoset.ext (BhzPoset.le_iff.mp v.property).minimalCosetRep_mul_eq)
  right_inv w := Subtype.ext
    (cs.minimalCosetRep_mul_of_isMinimalCosetRep w.property (cs.mem_parabolic_support u))

/-- Evaluation of `cs.bhzIciEquiv u` returns `v^{S(u)}`. -/
@[simp] theorem bhzIciEquiv_apply (u : W) (v : Set.Ici (BhzPoset.ofElem cs u)) :
    (cs.bhzIciEquiv u v : W) = cs.minimalCosetRep (cs.support u) v.val.elem := (rfl)

/-- Evaluation of `(cs.bhzIciEquiv u).symm` multiplies on the right by `u`. -/
@[simp] theorem bhzIciEquiv_symm_apply (u : W)
    (w : {w : W // cs.IsMinimalCosetRep (cs.support u) w}) :
    ((cs.bhzIciEquiv u).symm w).val = BhzPoset.ofElem cs (w.val * u) := (rfl)

/-- **Fixed-support upper-ideal bijection.** Elements `v` with `cs.BhzLE u v` and `cs.support v = J`
correspond bijectively to minimal coset representatives `w` modulo `cs.support u` with
`cs.support w ∪ cs.support u = J`. -/
noncomputable def bhzFixedSupportEquiv (u : W) (J : Set B) :
    {v : W // cs.BhzLE u v ∧ cs.support v = J} ≃
      {w : W // cs.IsMinimalCosetRep (cs.support u) w ∧ cs.support w ∪ cs.support u = J} where
  toFun v := ⟨cs.minimalCosetRep (cs.support u) v.val,
    cs.isMinimalCosetRep_minimalCosetRep (cs.support u) v.val, by
      have h := cs.support_eq_union_minimalCosetRep_rightParabolicPart (cs.support u) v.val
      rw [v.property.1] at h; exact h.symm.trans v.property.2⟩
  invFun w := ⟨w.val * u, cs.bhzLE_mul_left_of_isMinimalCosetRep w.property.1, by
    rw [cs.support_mul_of_length_add
      (cs.length_mul_of_isMinimalCosetRep w.property.1 (cs.mem_parabolic_support u)), w.property.2]⟩
  left_inv v := Subtype.ext v.property.1.minimalCosetRep_mul_eq
  right_inv w := Subtype.ext
    (cs.minimalCosetRep_mul_of_isMinimalCosetRep w.property.1 (cs.mem_parabolic_support u))

/-- Evaluation of `cs.bhzFixedSupportEquiv u J` returns `v^{S(u)}`. -/
@[simp] theorem bhzFixedSupportEquiv_apply (u : W) (J : Set B)
    (v : {v : W // cs.BhzLE u v ∧ cs.support v = J}) :
    (cs.bhzFixedSupportEquiv u J v : W) = cs.minimalCosetRep (cs.support u) v.val := (rfl)

/-- Evaluation of `(cs.bhzFixedSupportEquiv u J).symm` multiplies on the right by `u`. -/
@[simp] theorem bhzFixedSupportEquiv_symm_apply (u : W) (J : Set B)
    (w : {w : W // cs.IsMinimalCosetRep (cs.support u) w ∧ cs.support w ∪ cs.support u = J}) :
    ((cs.bhzFixedSupportEquiv u J).symm w : W) = w.val * u := (rfl)

end BundledBhz

/-! ### Möbius function of the BHZ poset -/

section Mobius

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Right descents inside a nested parabolic subgroup.** For `I ⊆ K` and `j ∈ K`, `j` is a right
descent of `v^I` if and only if `j` is a right descent of `(v_K)^I`. -/
theorem isRightDescent_minimalCosetRep_iff_of_subset {I K : Set B} (hIK : I ⊆ K) (v : W)
    {j : B} (hj : j ∈ K) :
    cs.IsRightDescent (cs.minimalCosetRep I v) j ↔
      cs.IsRightDescent (cs.minimalCosetRep I (cs.rightParabolicPart K v)) j := by
  rw [cs.minimalCosetRep_eq_mul_of_subset hIK v]
  have hu := cs.isMinimalCosetRep_minimalCosetRep K v
  have hyK := cs.minimalCosetRep_mem_parabolic_of_subset hIK (cs.rightParabolicPart_mem K v)
  refine ⟨fun hdesc ↦ by_contra fun hnot ↦ cs.not_isRightDescent_mul_of_isMinimalCosetRep hu hyK
      (cs.simple_mem_parabolic hj) hnot hdesc, fun hdesc ↦ cs.isRightDescent_iff.mpr ?_⟩
  rw [mul_assoc, cs.length_mul_of_isMinimalCosetRep hu (mul_mem hyK (cs.simple_mem_parabolic hj)),
    cs.length_mul_of_isMinimalCosetRep hu hyK, ← cs.isRightDescent_iff.mp hdesc, add_assoc]

private lemma sum_powerset_neg_one_pow_card_eq_zero {α : Type*} {s : Finset α} (hs : s.Nonempty) :
    ∑ A ∈ s.powerset, (-1 : ℤ) ^ A.card = 0 := by
  classical
  obtain ⟨a, ha⟩ := hs
  let t := s.erase a
  have hat : a ∉ t := Finset.notMem_erase a s
  have hnotA : ∀ {A : Finset α}, A ∈ t.powerset → a ∉ A :=
    fun hA h ↦ hat (Finset.mem_powerset.mp hA h)
  rw [← Finset.insert_erase ha, Finset.powerset_insert, Finset.sum_union]
  · rw [Finset.sum_image, ← Finset.sum_add_distrib]
    · refine Finset.sum_eq_zero fun A hA ↦ ?_
      rw [Finset.card_insert_of_notMem (hnotA hA), pow_succ]; ring
    · intro A hA B hB hAB
      simpa [Finset.erase_insert (hnotA hA), Finset.erase_insert (hnotA hB)] using
        congrArg (fun S ↦ S.erase a) hAB
  · exact Finset.disjoint_left.mpr fun A hAt hAim ↦ by
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hAim
      exact hnotA hAt (Finset.mem_insert_self a B)

private lemma bhz_interval_sum_eq_zero [Fintype W] {a b : cs.BhzPoset}
    (hle : a ≤ b) (hab : a ≠ b) :
    let I := cs.support a.elem
    let _ : DecidablePred (fun x : cs.BhzPoset ↦
      I = cs.support x.elem \ {i : B | cs.IsRightDescent (cs.minimalCosetRep I x.elem) i}) :=
      Classical.decPred _
    ∑ x ∈ (Finset.Icc a b).filter (fun x ↦
      I = cs.support x.elem \ {i : B | cs.IsRightDescent (cs.minimalCosetRep I x.elem) i}),
      (-1 : ℤ) ^ ((cs.support x.elem).ncard - I.ncard) = 0 := by
  classical
  intro I
  set u' := a.elem; set v' := b.elem
  have hle' : cs.BhzLE u' v' := hle
  set D : Set B := {i : B | cs.IsRightDescent (cs.minimalCosetRep I v') i}
  have hD_fin : D.Finite := (cs.finite_support _).subset fun _ hi ↦
    cs.mem_support_of_isRightDescent hi
  set D_fin : Finset B := hD_fin.toFinset
  have hD_disj : Disjoint I D := Set.disjoint_left.mpr fun i hiI hiD ↦
    cs.isMinimalCosetRep_iff.mp (cs.isMinimalCosetRep_minimalCosetRep I v') i hiI hiD
  have hD_ne : D_fin.Nonempty := by
    have hv1 : cs.minimalCosetRep I v' ≠ 1 := fun h1 ↦ hab <| BhzPoset.ext <| by
      have := hle'.minimalCosetRep_mul_eq; rwa [h1, one_mul] at this
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one hv1
    exact ⟨i, hD_fin.mem_toFinset.mpr hi⟩
  have hsubD : ∀ {A : Finset B}, A ∈ D_fin.powerset → (A : Set B) ⊆ D :=
    fun hA _ hi ↦ hD_fin.mem_toFinset.mp (Finset.mem_powerset.mp hA hi)
  let φ : Finset B → cs.BhzPoset :=
    fun A ↦ BhzPoset.ofElem cs (cs.rightParabolicPart (I ∪ (A : Set B)) v')
  have hφ_prop : ∀ A ∈ D_fin.powerset,
      cs.BhzLE u' (φ A).elem ∧ cs.BhzLE (φ A).elem v' ∧ cs.support (φ A).elem = I ∪ (A : Set B) ∧
        {i : B | cs.IsRightDescent (cs.minimalCosetRep I (φ A).elem) i} = (A : Set B) := by
    intro A hA
    have hux : cs.BhzLE u' (φ A).elem := by
      rw [cs.bhzLE_iff]
      simpa [φ, I, u'] using
        (cs.rightParabolicPart_rightParabolicPart_of_subset Set.subset_union_left v').trans hle'
    have hA_desc : ∀ j ∈ (A : Set B), cs.IsRightDescent (cs.minimalCosetRep I (φ A).elem) j :=
      fun j hj ↦ (cs.isRightDescent_minimalCosetRep_iff_of_subset Set.subset_union_left v'
        (Set.mem_union_right I hj)).mp (hsubD hA hj)
    have hsupp : cs.support (φ A).elem = I ∪ (A : Set B) :=
      Set.Subset.antisymm ((cs.support_rightParabolicPart_subset _ v').trans Set.inter_subset_right)
        (Set.union_subset hux.support_subset fun j hj ↦
          cs.support_minimalCosetRep_subset I _ (cs.mem_support_of_isRightDescent (hA_desc j hj)))
    have hdesc : {i : B | cs.IsRightDescent (cs.minimalCosetRep I (φ A).elem) i} =
        (A : Set B) :=
      Set.Subset.antisymm (fun j hj ↦
        (hsupp ▸ cs.support_minimalCosetRep_subset I _
          (cs.mem_support_of_isRightDescent hj)).resolve_left fun hjI ↦
            cs.isMinimalCosetRep_iff.mp (cs.isMinimalCosetRep_minimalCosetRep I _) j hjI hj) hA_desc
    exact ⟨hux, cs.rightParabolicPart_bhzLE _ v', hsupp, hdesc⟩
  have hbij : ∑ A ∈ D_fin.powerset, (-1 : ℤ) ^ A.card =
      ∑ x ∈ (Finset.Icc a b).filter (fun x ↦
        I = cs.support x.elem \ {i : B | cs.IsRightDescent (cs.minimalCosetRep I x.elem) i}),
        (-1 : ℤ) ^ ((cs.support x.elem).ncard - I.ncard) := by
    refine Finset.sum_bij (fun A _ ↦ φ A) ?_ ?_ ?_ ?_
    · intro A hA
      obtain ⟨hux, hxv, hsupp, hdesc⟩ := hφ_prop A hA
      have hdisj : Disjoint I (A : Set B) := hD_disj.mono_right (hsubD hA)
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hux, hxv⟩, ?_⟩
      rw [hsupp, hdesc]
      ext i; simp only [Set.mem_sdiff, Set.mem_union]
      exact ⟨fun hiI ↦ ⟨Or.inl hiI, fun hiA ↦ hdisj.le_bot ⟨hiI, hiA⟩⟩,
        fun ⟨h, hnotA⟩ ↦ h.resolve_right hnotA⟩
    · intro A₁ hA₁ A₂ hA₂ heq
      have h1 := (hφ_prop A₁ hA₁).2.2.2; rw [heq] at h1
      exact Finset.coe_injective (h1.symm.trans (hφ_prop A₂ hA₂).2.2.2)
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨hux, hxv⟩, hdiff⟩ := hx
      have hux' : cs.BhzLE u' x.elem := hux
      have hxv' : cs.BhzLE x.elem v' := hxv
      set Dx : Set B := {i : B | cs.IsRightDescent (cs.minimalCosetRep I x.elem) i}
      have hDx_sub_supp : Dx ⊆ cs.support x.elem := fun _ hi ↦
        cs.support_minimalCosetRep_subset I x.elem (cs.mem_support_of_isRightDescent hi)
      have hDx_sub_D : Dx ⊆ D := fun j hj ↦ by
        have hj_supp := hDx_sub_supp hj
        change cs.IsRightDescent (cs.minimalCosetRep I x.elem) j at hj
        have hxeq : x.elem = cs.rightParabolicPart (cs.support x.elem) v' := hxv'.symm
        rw [hxeq] at hj
        exact (cs.isRightDescent_minimalCosetRep_iff_of_subset
          hux'.support_subset v' hj_supp).mpr hj
      have hDx_fin : Dx.Finite := hD_fin.subset hDx_sub_D
      refine ⟨hDx_fin.toFinset, Finset.mem_powerset.mpr fun i hi ↦
        hD_fin.mem_toFinset.mpr (hDx_sub_D (hDx_fin.mem_toFinset.mp hi)), ?_⟩
      have hsupp_eq : I ∪ (hDx_fin.toFinset : Set B) = cs.support x.elem := by
        rw [hDx_fin.coe_toFinset, hdiff, Set.sdiff_union_of_subset hDx_sub_supp]
      exact BhzPoset.ext (by simp only [φ, BhzPoset.elem_ofElem, hsupp_eq]; exact hxv')
    · intro A hA
      rw [(hφ_prop A hA).2.2.1,
        Set.ncard_union_eq (hD_disj.mono_right (hsubD hA)) (cs.finite_support u') A.finite_toSet,
        Nat.add_sub_cancel_left, Set.ncard_coe_finset]
  exact hbij.symm.trans (sum_powerset_neg_one_pow_card_eq_zero hD_ne)

/-- **Möbius function of the Bergeron–Hohlweg–Zabrocki poset.** For any finite Coxeter group `W`
and `u ≤ v` in the BHZ order, `μ(u, v) = (-1)^(|S(v)| - |S(u)|)` if `S(u)` equals `S(v)` minus
the right descent set of `v^{S(u)}`, and `0` otherwise. -/
theorem mu_bhzPoset [Fintype W] [DecidableEq W] (u v : W) (huv : cs.BhzLE u v) :
    IncidenceAlgebra.mu ℤ (BhzPoset.ofElem cs u) (BhzPoset.ofElem cs v) =
      if cs.support u =
          cs.support v \ {i : B | cs.IsRightDescent (cs.minimalCosetRep (cs.support u) v) i}
      then (-1 : ℤ) ^ ((cs.support v).ncard - (cs.support u).ncard)
      else 0 := by
  let _ : DecidableLE cs.BhzPoset := Classical.decRel _
  let g : IncidenceAlgebra ℤ cs.BhzPoset :=
    { toFun := fun a b ↦
        if cs.BhzLE a.elem b.elem then
          if cs.support a.elem =
              cs.support b.elem \
                {i : B | cs.IsRightDescent (cs.minimalCosetRep (cs.support a.elem) b.elem) i}
          then (-1 : ℤ) ^ ((cs.support b.elem).ncard - (cs.support a.elem).ncard)
          else 0
        else 0
      eq_zero_of_not_le' := fun a b hab ↦ ite_eq_right hab }
  have hgz : g * IncidenceAlgebra.zeta ℤ = 1 := by
    ext a b
    rw [IncidenceAlgebra.mul_apply, IncidenceAlgebra.one_apply]
    by_cases hab : a = b
    · subst hab
      have hdesc :
          {i : B | cs.IsRightDescent (cs.minimalCosetRep (cs.support a.elem) a.elem) i} = ∅ := by
        rw [cs.minimalCosetRep_eq_one_of_mem (cs.mem_parabolic_support a.elem)]
        exact Set.eq_empty_iff_forall_notMem.mpr fun i hi ↦ cs.not_isRightDescent_one i hi
      simp [g, hdesc, cs.bhzLE_refl]
    · rw [ite_eq_right hab]
      by_cases hle : a ≤ b
      · classical
        have hsum_eq : ∑ x ∈ Finset.Icc a b, g a x * IncidenceAlgebra.zeta ℤ x b =
            ∑ x ∈ (Finset.Icc a b).filter (fun x ↦
              cs.support a.elem = cs.support x.elem \
                {i : B | cs.IsRightDescent (cs.minimalCosetRep (cs.support a.elem) x.elem) i}),
              (-1 : ℤ) ^ ((cs.support x.elem).ncard - (cs.support a.elem).ncard) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [IncidenceAlgebra.zeta_of_le (Finset.mem_Icc.mp hx).2, mul_one]
          simp only [g, IncidenceAlgebra.coe_mk, BhzPoset.le_iff.mp (Finset.mem_Icc.mp hx).1,
            ↓reduceIte]
        exact hsum_eq.trans (bhz_interval_sum_eq_zero cs hle hab)
      · rw [Finset.Icc_eq_empty hle, Finset.sum_empty]
  have hmu : g = IncidenceAlgebra.mu ℤ :=
    left_inv_eq_right_inv hgz IncidenceAlgebra.zeta_mul_mu
  have hval := congrFun (congrFun (congrArg DFunLike.coe hmu) (BhzPoset.ofElem cs u))
    (BhzPoset.ofElem cs v)
  simpa [g, huv] using hval.symm

end Mobius

/-! ### Non-vacuity, maximality, and Möbius function witnesses on `Equiv.Perm (Fin 3)` -/

section NonVacuity

/-- On the nontrivial symmetric group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`, concrete elements witness positive and negative BHZ comparisons
(`s₀ ≤ s₁ * s₀`, `¬ (s₀ ≤ s₀ * s₁)`), a maximal element `s₀ * s₁`, and both nonzero and zero
values of the BHZ Möbius function (`μ(1, s₀ * s₁ * s₀) = 1`, `μ(1, s₀ * s₁) = 0`). -/
theorem exists_bhzOrder_witnesses_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    let s0 := cs.simple 0
    let s1 := cs.simple 1
    let w0 := s0 * s1 * s0
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    cs.BhzLE s0 (s1 * s0) ∧
    ¬ cs.BhzLE s0 (s0 * s1) ∧
    IsMax (BhzPoset.ofElem cs (s0 * s1)) ∧
    IncidenceAlgebra.mu ℤ (BhzPoset.ofElem cs 1) (BhzPoset.ofElem cs w0) = 1 ∧
    IncidenceAlgebra.mu ℤ (BhzPoset.ofElem cs 1) (BhzPoset.ofElem cs (s0 * s1)) = 0 := by
  let cs := TauCeti.permCoxeterSystem 3
  let s0 := cs.simple 0; let s1 := cs.simple 1; let w0 := s0 * s1 * s0
  have hnot_s1_0 : ¬ cs.IsRightDescent s1 0 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
    simp [s1, cs, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
  have hnot_s01_0 : ¬ cs.IsRightDescent (s0 * s1) 0 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
    simp [s0, s1, cs, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
  have hw0_desc0 : cs.IsRightDescent w0 0 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
    simp [w0, s0, s1, cs, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
  have hw0_desc1 : cs.IsRightDescent w0 1 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
    simp [w0, s0, s1, cs, Fin.lt_def, TauCeti.BraidGroup.val_transposition_apply,
      TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc]
  have hs01_len : cs.length (s0 * s1) = 2 := by
    have hne : s0 * s1 ≠ 1 := fun hw ↦ (by decide : (0 : Fin 2) ≠ 1)
      (cs.simple_injective ((mul_eq_one_iff_eq_inv.mp hw).trans (cs.inv_simple 1)))
    have hle : cs.length (s0 * s1) ≤ 2 := by
      simpa [s0, s1, cs.wordProd_cons] using cs.length_wordProd_le [0, 1]
    have hmod : cs.length (s0 * s1) % 2 = 0 := by simp [s0, s1, cs.length_mul_mod_two]
    have hne0 : cs.length (s0 * s1) ≠ 0 := mt cs.length_eq_zero_iff.mp hne
    omega
  have hs01_supp : cs.support (s0 * s1) = Set.univ := by
    have h := cs.support_eq_setOf_mem_of_isReduced
      (show cs.IsReduced ([0, 1] : List (Fin 2)) by
        simpa [IsReduced, cs.wordProd_cons, s0, s1] using hs01_len)
    rw [cs.wordProd_cons, cs.wordProd_singleton] at h
    rw [h]; ext i; fin_cases i <;> simp
  have hw0_desc_univ : {i : Fin 2 | cs.IsRightDescent w0 i} = Set.univ := by
    ext i; fin_cases i <;> simpa using ‹_›
  have hw0_supp : cs.support w0 = Set.univ := by
    ext i; fin_cases i
    · simpa using cs.mem_support_of_isRightDescent hw0_desc0
    · simpa using cs.mem_support_of_isRightDescent hw0_desc1
  refine ⟨inferInstance, ?_, fun h ↦
      hnot_s01_0 (cs.simple_leftWeakLE_iff_isRightDescent.mp h.leftWeakLE),
    (cs.isMax_bhzPoset_iff (s0 * s1)).mpr hs01_supp, ?_, ?_⟩
  · refine cs.bhzLE_mul_left_of_isMinimalCosetRep ?_
    rw [cs.isMinimalCosetRep_iff, cs.support_simple]; rintro i rfl; exact hnot_s1_0
  · rw [cs.mu_bhzPoset 1 w0 (cs.one_bhzLE w0), cs.support_one, cs.minimalCosetRep_empty,
      hw0_supp, hw0_desc_univ, Set.sdiff_self, ite_eq_left rfl]
    norm_num [Set.ncard_univ]
  · rw [cs.mu_bhzPoset 1 (s0 * s1) (cs.one_bhzLE (s0 * s1)), cs.support_one,
      cs.minimalCosetRep_empty, hs01_supp, ite_eq_right]
    intro hemp
    have h0 : (0 : Fin 2) ∈
        (Set.univ : Set (Fin 2)) \ {i : Fin 2 | cs.IsRightDescent (s0 * s1) i} :=
      ⟨Set.mem_univ 0, hnot_s01_0⟩
    rwa [← hemp] at h0

end NonVacuity

end CoxeterSystem

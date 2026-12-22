module

public import PaperLib.LinearAlgebra.Matrix.KolmogorovMatrix

import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Block Upper-Triangular Frobenius Normal Form of Kolmogorov Matrices

This module defines the bundled block upper-triangular Frobenius normal form
`Matrix.KolmogorovNormalForm` of a Kolmogorov matrix on a finite state space, proves its existence
via finite DAG topological sorting of strongly connected transition classes, constructs its
explicit block-reindexing permutation `Matrix.KolmogorovNormalForm.equiv`, and establishes the
structural and spectral properties of the closed and transient diagonal blocks.

## Main declarations

* `Matrix.KolmogorovNormalForm`, `Matrix.IsKolmogorov.exists_normalForm`.
* `Matrix.KolmogorovNormalForm.closedBlock`, `Matrix.KolmogorovNormalForm.transientBlock`,
  `Matrix.KolmogorovNormalForm.closedBlock_apply`,
  `Matrix.KolmogorovNormalForm.transientBlock_apply`.
* `Matrix.KolmogorovNormalForm.apply_eq_zero_of_notMem_closedSet`,
  `Matrix.KolmogorovNormalForm.isKolmogorov_closedBlock`,
  `Matrix.KolmogorovNormalForm.isBlockIrreducible_closedBlock`,
  `Matrix.KolmogorovNormalForm.isMetzler_transientBlock`,
  `Matrix.KolmogorovNormalForm.isBlockIrreducible_transientBlock`,
  `Matrix.KolmogorovNormalForm.spectralBound_transientBlock_lt_zero`,
  `Matrix.KolmogorovNormalForm.isUnit_transientBlock`.
* `Matrix.KolmogorovNormalForm.equiv`, `Matrix.KolmogorovNormalForm.equiv_apply_inl`,
  `Matrix.KolmogorovNormalForm.equiv_apply_inr`, `Matrix.KolmogorovNormalForm.equiv_symm_closed`,
  `Matrix.KolmogorovNormalForm.equiv_symm_transient`.
* `Matrix.KolmogorovNormalForm.apply_eq_zero_closed_of_ne`,
  `Matrix.KolmogorovNormalForm.apply_eq_zero_transient_of_closed`,
  `Matrix.KolmogorovNormalForm.exists_pos_outgoing_of_transient`,
  `Matrix.KolmogorovNormalForm.numTransient_pos_of_reducible_not_isBlockDiagonal`.

## References

* Amartya Goswami, *Multidimensional population modeling with transition structures*,
  arXiv:2209.12514 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix BigOperators

namespace Matrix

/-! ### 1. Block upper-triangular Frobenius normal form of a Kolmogorov matrix -/

section NormalForm

/-- Bundled **Frobenius normal form** of a Kolmogorov matrix `C : Matrix ι ι ℝ` on a nonempty
finite state space `ι`: partitions `ι` into `numClosed ≥ 1` closed strongly connected components
`closedSet a` (`a : Fin numClosed`) and `numTransient` transient strongly connected components
`transientSet b` (`b : Fin numTransient`) ordered so that all closed components precede all
transient components and the transient components are topologically ordered (`C i j = 0` whenever
`j` lies in an earlier block than `i`, giving block upper-triangular form). -/
structure KolmogorovNormalForm {ι : Type*} [Fintype ι] (C : Matrix ι ι ℝ) where
  /-- Number of closed strongly connected components (`≥ 1` when `ι` is nonempty). -/
  numClosed : ℕ
  /-- Positivity of the number of closed components. -/
  numClosed_pos : 0 < numClosed
  /-- Number of transient strongly connected components. -/
  numTransient : ℕ
  /-- The `a`-th closed transition class (`a : Fin numClosed`). -/
  closedSet : Fin numClosed → Finset ι
  /-- The `b`-th transient transition class (`b : Fin numTransient`). -/
  transientSet : Fin numTransient → Finset ι
  /-- Every `closedSet a` is the transition class of a closed state of `C`. -/
  isClosed_closedSet : ∀ a : Fin numClosed,
    ∃ x : ι, IsClosedState C x ∧ closedSet a = transitionClass C x
  /-- Distinct indices in `Fin numClosed` give disjoint closed classes. -/
  pairwise_disjoint_closedSet : Pairwise fun a₁ a₂ ↦ Disjoint (closedSet a₁) (closedSet a₂)
  /-- Every `transientSet b` is the transition class of a transient state of `C`. -/
  isTransient_transientSet : ∀ b : Fin numTransient,
    ∃ y : ι, IsTransientState C y ∧ transientSet b = transitionClass C y
  /-- Distinct indices in `Fin numTransient` give disjoint transient classes. -/
  pairwise_disjoint_transientSet :
    Pairwise fun b₁ b₂ ↦ Disjoint (transientSet b₁) (transientSet b₂)
  /-- Closed states are precisely the union of `closedSet a`. -/
  mem_closedSet_iff : ∀ x : ι, (∃ a, x ∈ closedSet a) ↔ IsClosedState C x
  /-- Transient states are precisely the union of `transientSet b`. -/
  mem_transientSet_iff : ∀ x : ι, (∃ b, x ∈ transientSet b) ↔ IsTransientState C x
  /-- Block-upper-triangularity on transient blocks: if `b < b'`, then `C i j = 0` for all
  `i ∈ transientSet b'` and `j ∈ transientSet b` (no transition from `transientSet b` to a
  later transient block `transientSet b'`). -/
  transient_upperTriangular : ∀ ⦃b b' : Fin numTransient⦄, b < b' →
    ∀ i ∈ transientSet b', ∀ j ∈ transientSet b, C i j = 0

section ConstructNormalForm

private lemma exists_closedState_reachable {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}
    (hC : C.IsMetzler) (j : ι) :
    ∃ x : ι, TransitionReaches C j x ∧ IsClosedState C x := by
  classical
  let reach : ι → Finset ι := fun u ↦ Finset.univ.filter fun v ↦ TransitionReaches C u v
  have hself : ∀ u, u ∈ reach u := fun u ↦ by
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
    exact TransitionReaches.refl C u
  obtain ⟨x, hx_mem, hmin⟩ :=
    Finset.exists_min_image (reach j) (fun u ↦ (reach u).card) ⟨j, hself j⟩
  have hjx : TransitionReaches C j x := by simpa [reach] using hx_mem
  refine ⟨x, hjx, (hC.isClosedState_iff_forall_reaches x).mpr fun y hxy ↦ ?_⟩
  have hy_in : y ∈ reach j := by simpa [reach] using hjx.trans hxy
  have hsub : reach y ⊆ reach x := fun z hz ↦ by
    have hyz : TransitionReaches C y z := by simpa [reach] using hz
    simpa [reach] using hxy.trans hyz
  have heq : reach y = reach x := Finset.eq_of_subset_of_card_le hsub (hmin y hy_in)
  have hx_in_y : x ∈ reach y := heq ▸ hself x
  simpa [reach] using hx_in_y

/-- Finite DAG topological sort: for any finite set `S : Finset α` and transitive irreflexive
relation `R` on `α`, there is an enumeration `f : Fin S.card ≃ ↥S` such that `R (f a).1 (f b).1`
implies `a < b`. -/
private lemma exists_topological_equiv_of_irrefl_trans {α : Type*}
    (R : α → α → Prop) (hirrefl : ∀ x, ¬ R x x) (htrans : ∀ ⦃x y z⦄, R x y → R y z → R x z) :
    ∀ (k : ℕ) (S : Finset α), S.card = k →
      ∃ f : Fin k ≃ ↥S, ∀ a b : Fin k, R (f a).val (f b).val → a < b := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp hcard
    subst hS
    exact ⟨Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset α), fun a ↦ Fin.elim0 a⟩
  | succ k ih =>
    intro S hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let preds : α → Finset α := fun u ↦ S.filter fun v ↦ R v u
    obtain ⟨u, huS, hmin⟩ := Finset.exists_min_image S (fun u ↦ (preds u).card) hSne
    have hno_pred : ∀ v ∈ S, ¬ R v u := by
      intro v hv hvu
      have hsub : insert v (preds v) ⊆ preds u := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw'
        · simp [preds, hv, hvu]
        · have hmem : w ∈ S ∧ R w v := by simpa [preds] using hw'
          simp [preds, hmem.1, htrans hmem.2 hvu]
      have hnotmem : v ∉ preds v := by simp [preds, hirrefl v]
      have hlt : (preds v).card < (preds u).card := by
        calc (preds v).card < (insert v (preds v)).card := by simp [hnotmem]
          _ ≤ (preds u).card := Finset.card_le_card hsub
      exact not_le_of_gt hlt (hmin v hv)
    let S' : Finset α := S.erase u
    have hcard' : S'.card = k := by
      rw [Finset.card_erase_of_mem huS, hcard]
      rfl
    obtain ⟨f', hf'⟩ := ih S' hcard'
    let toS : Fin (k + 1) → ↥S :=
      Fin.cases ⟨u, huS⟩ fun a ↦ ⟨(f' a).val, Finset.mem_of_mem_erase (f' a).property⟩
    have hinj : Function.Injective toS := by
      intro a b hab
      revert hab
      refine Fin.cases ?_ (fun a' ↦ ?_) a
      · refine Fin.cases (fun _ ↦ rfl) (fun b' hab0 ↦ ?_) b
        have heq : u = (f' b').val := congrArg (Subtype.val : ↥S → α) hab0
        exact absurd heq.symm (Finset.ne_of_mem_erase (f' b').property)
      · refine Fin.cases (fun hab' ↦ ?_) (fun b' hab' ↦ ?_) b
        · have heq : (f' a').val = u := congrArg (Subtype.val : ↥S → α) hab'
          exact absurd heq (Finset.ne_of_mem_erase (f' a').property)
        · have heq_val : (f' a').val = (f' b').val := congrArg (Subtype.val : ↥S → α) hab'
          exact congrArg Fin.succ (f'.injective (Subtype.ext heq_val))
    have hsurj : Function.Surjective toS := by
      rintro ⟨x, hx⟩
      by_cases hxu : x = u
      · subst hxu
        exact ⟨0, rfl⟩
      · obtain ⟨a', ha'⟩ := f'.surjective ⟨x, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
        refine ⟨a'.succ, Subtype.ext ?_⟩
        simpa [toS] using congrArg Subtype.val ha'
    refine ⟨Equiv.ofBijective toS ⟨hinj, hsurj⟩, fun a b hR ↦ ?_⟩
    change R (toS a).val (toS b).val at hR
    revert hR
    refine Fin.cases ?_ (fun b' ↦ ?_) b
    · intro hR0
      exact absurd hR0 (hno_pred (toS a).val (toS a).property)
    · refine Fin.cases (fun _ ↦ Fin.succ_pos b') (fun a' hR' ↦ ?_) a
      exact Fin.succ_lt_succ_iff.mpr (hf' a' b' hR')

/-- **Existence of the Frobenius normal form**: every Kolmogorov matrix `C` on a nonempty finite
state space `ι` admits a `KolmogorovNormalForm C`. -/
theorem IsKolmogorov.exists_normalForm {ι : Type*} [Fintype ι] [Nonempty ι] {C : Matrix ι ι ℝ}
    (hC : C.IsKolmogorov) : Nonempty (KolmogorovNormalForm C) := by
  classical
  let closedClasses : Finset (Finset ι) :=
    (Finset.univ.filter fun x : ι ↦ IsClosedState C x).image (transitionClass C)
  let transientClasses : Finset (Finset ι) :=
    (Finset.univ.filter fun y : ι ↦ IsTransientState C y).image (transitionClass C)
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨x₀, _, hx₀_closed⟩ := exists_closedState_reachable hC.isMetzler j₀
  have hclosed_ne : closedClasses.Nonempty :=
    ⟨transitionClass C x₀,
      Finset.mem_image.mpr ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀_closed⟩, rfl⟩⟩
  have hm_pos : 0 < closedClasses.card := Finset.card_pos.mpr hclosed_ne
  let eC : Fin closedClasses.card ≃ ↥closedClasses := (closedClasses.equivFin).symm
  let R : Finset ι → Finset ι → Prop := fun L₁ L₂ ↦
    (∃ u, L₁ = transitionClass C u) ∧ (∃ v, L₂ = transitionClass C v) ∧
      L₁ ≠ L₂ ∧ ∃ i ∈ L₁, ∃ j ∈ L₂, TransitionReaches C j i
  have hirrefl : ∀ L, ¬ R L L := fun _ h ↦ h.2.2.1 rfl
  have htrans : ∀ ⦃L₁ L₂ L₃⦄, R L₁ L₂ → R L₂ L₃ → R L₁ L₃ := by
    rintro L₁ L₂ L₃ ⟨⟨u₁, rfl⟩, ⟨u₂, rfl⟩, hne₁₂, i₁, hi₁, j₂, hj₂, h₂₁⟩
      ⟨_, ⟨u₃, rfl⟩, _, i₂, hi₂, j₃, hj₃, h₃₂⟩
    have hsame₂ : TransitionSameClass C i₂ j₂ :=
      ((mem_transitionClass_iff C u₂ i₂).mp hi₂).symm.trans
        ((mem_transitionClass_iff C u₂ j₂).mp hj₂)
    have hpath : TransitionReaches C j₃ i₁ := (h₃₂.trans hsame₂.1).trans h₂₁
    refine ⟨⟨u₁, rfl⟩, ⟨u₃, rfl⟩, fun heq ↦ ?_, i₁, hi₁, j₃, hj₃, hpath⟩
    have hsame₁₃ : TransitionSameClass C i₁ j₃ := by
      have hi₁' : i₁ ∈ transitionClass C u₃ := heq ▸ hi₁
      exact ((mem_transitionClass_iff C u₃ i₁).mp hi₁').symm.trans
        ((mem_transitionClass_iff C u₃ j₃).mp hj₃)
    have hj₂_u₁ : TransitionSameClass C u₁ j₂ := by
      have hu₁_i₁ := (mem_transitionClass_iff C u₁ i₁).mp hi₁
      exact ⟨hu₁_i₁.1.trans ((hsame₁₃.1.trans h₃₂).trans hsame₂.1), h₂₁.trans hu₁_i₁.2⟩
    have hu₁_u₂ : TransitionSameClass C u₁ u₂ :=
      hj₂_u₁.trans ((mem_transitionClass_iff C u₂ j₂).mp hj₂).symm
    exact hne₁₂ (transitionClass_eq_iff.mpr hu₁_u₂)
  obtain ⟨eT, heT⟩ :=
    exists_topological_equiv_of_irrefl_trans R hirrefl htrans
      transientClasses.card transientClasses rfl
  refine ⟨{
    numClosed := closedClasses.card
    numClosed_pos := hm_pos
    numTransient := transientClasses.card
    closedSet := fun a ↦ (eC a).val
    transientSet := fun b ↦ (eT b).val
    isClosed_closedSet := fun a ↦ by
      rcases Finset.mem_image.mp (eC a).property with ⟨x, hx, heq⟩
      exact ⟨x, (Finset.mem_filter.mp hx).2, heq.symm⟩
    pairwise_disjoint_closedSet := fun a₁ a₂ hne ↦ by
      rcases Finset.mem_image.mp (eC a₁).property with ⟨x₁, _, h₁⟩
      rcases Finset.mem_image.mp (eC a₂).property with ⟨x₂, _, h₂⟩
      exact disjoint_transitionClass_of_ne ⟨x₁, h₁.symm⟩ ⟨x₂, h₂.symm⟩
        (fun heq ↦ hne (eC.injective (Subtype.ext heq)))
    isTransient_transientSet := fun b ↦ by
      rcases Finset.mem_image.mp (eT b).property with ⟨y, hy, heq⟩
      exact ⟨y, (Finset.mem_filter.mp hy).2, heq.symm⟩
    pairwise_disjoint_transientSet := fun b₁ b₂ hne ↦ by
      rcases Finset.mem_image.mp (eT b₁).property with ⟨y₁, _, h₁⟩
      rcases Finset.mem_image.mp (eT b₂).property with ⟨y₂, _, h₂⟩
      exact disjoint_transitionClass_of_ne ⟨y₁, h₁.symm⟩ ⟨y₂, h₂.symm⟩
        (fun heq ↦ hne (eT.injective (Subtype.ext heq)))
    mem_closedSet_iff := fun x ↦ by
      constructor
      · rintro ⟨a, hxa⟩
        rcases Finset.mem_image.mp (eC a).property with ⟨u, hu, heq⟩
        have hux : TransitionSameClass C u x :=
          (mem_transitionClass_iff C u x).mp (heq ▸ hxa)
        exact ((Finset.mem_filter.mp hu).2).of_transitionSameClass hux
      · intro hx
        have hmem : transitionClass C x ∈ closedClasses :=
          Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩
        obtain ⟨a, ha⟩ := eC.surjective ⟨transitionClass C x, hmem⟩
        exact ⟨a, by rw [congrArg Subtype.val ha]; exact self_mem_transitionClass C x⟩
    mem_transientSet_iff := fun y ↦ by
      constructor
      · rintro ⟨b, hyb⟩
        rcases Finset.mem_image.mp (eT b).property with ⟨v, hv, heq⟩
        have hvy : TransitionSameClass C v y :=
          (mem_transitionClass_iff C v y).mp (heq ▸ hyb)
        exact ((Finset.mem_filter.mp hv).2).of_transitionSameClass hvy
      · intro hy
        have hmem : transitionClass C y ∈ transientClasses :=
          Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩, rfl⟩
        obtain ⟨b, hb⟩ := eT.surjective ⟨transitionClass C y, hmem⟩
        exact ⟨b, by rw [congrArg Subtype.val hb]; exact self_mem_transitionClass C y⟩
    transient_upperTriangular := fun b b' hlt i hi j hj ↦ by
      have hne_set : (eT b').val ≠ (eT b).val := fun heq ↦
        (ne_of_gt hlt) (eT.injective (Subtype.ext heq))
      have hij : i ≠ j := fun heq ↦ by
        rcases Finset.mem_image.mp (eT b').property with ⟨y', _, h'⟩
        rcases Finset.mem_image.mp (eT b).property with ⟨y, _, h⟩
        have hdisj := disjoint_transitionClass_of_ne ⟨y', h'.symm⟩ ⟨y, h.symm⟩ hne_set
        exact Finset.disjoint_left.mp hdisj hi (heq ▸ hj)
      by_contra hne0
      have hpos : 0 < C i j := lt_of_le_of_ne (hC.isMetzler i j hij) (Ne.symm hne0)
      rcases Finset.mem_image.mp (eT b').property with ⟨y', _, h'⟩
      rcases Finset.mem_image.mp (eT b).property with ⟨y, _, h⟩
      have hR : R (eT b').val (eT b).val :=
        ⟨⟨y', h'.symm⟩, ⟨y, h.symm⟩, hne_set, i, hi, j, hj, .single hij hpos⟩
      exact lt_asymm hlt (heT b' b hR)
  }⟩

end ConstructNormalForm

section NormalFormAPI

variable {ι : Type*} [Fintype ι] {C : Matrix ι ι ℝ}

/-- Principal submatrix `C[closedSet a, closedSet a]` of the `a`-th closed component in a
`KolmogorovNormalForm`. -/
def KolmogorovNormalForm.closedBlock (nf : KolmogorovNormalForm C) (a : Fin nf.numClosed) :
    Matrix ↥(nf.closedSet a) ↥(nf.closedSet a) ℝ :=
  C.submatrix (Subtype.val : ↥(nf.closedSet a) → ι) (Subtype.val : ↥(nf.closedSet a) → ι)

/-- Definitional expansion of `Matrix.KolmogorovNormalForm.closedBlock`. -/
theorem KolmogorovNormalForm.closedBlock_def (nf : KolmogorovNormalForm C)
    (a : Fin nf.numClosed) :
    nf.closedBlock a =
      C.submatrix (Subtype.val : ↥(nf.closedSet a) → ι) (Subtype.val : ↥(nf.closedSet a) → ι) :=
  rfl

/-- Principal submatrix `C[transientSet b, transientSet b]` of the `b`-th transient component in a
`KolmogorovNormalForm`. -/
def KolmogorovNormalForm.transientBlock (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    Matrix ↥(nf.transientSet b) ↥(nf.transientSet b) ℝ :=
  C.submatrix (Subtype.val : ↥(nf.transientSet b) → ι) (Subtype.val : ↥(nf.transientSet b) → ι)

/-- Definitional expansion of `Matrix.KolmogorovNormalForm.transientBlock`. -/
theorem KolmogorovNormalForm.transientBlock_def (nf : KolmogorovNormalForm C)
    (b : Fin nf.numTransient) :
    nf.transientBlock b =
      C.submatrix (Subtype.val : ↥(nf.transientSet b) → ι)
        (Subtype.val : ↥(nf.transientSet b) → ι) := rfl

@[simp, grind =]
theorem KolmogorovNormalForm.closedBlock_apply (nf : KolmogorovNormalForm C)
    (a : Fin nf.numClosed) (i j : ↥(nf.closedSet a)) :
    nf.closedBlock a i j = C i.val j.val := rfl

@[simp, grind =]
theorem KolmogorovNormalForm.transientBlock_apply (nf : KolmogorovNormalForm C)
    (b : Fin nf.numTransient) (i j : ↥(nf.transientSet b)) :
    nf.transientBlock b i j = C i.val j.val := rfl

/-- No transition leaves `nf.closedSet a`: `C i j = 0` for all `i ∉ nf.closedSet a` and
`j ∈ nf.closedSet a`. -/
theorem KolmogorovNormalForm.apply_eq_zero_of_notMem_closedSet (nf : KolmogorovNormalForm C)
    (a : Fin nf.numClosed) {i j : ι} (hi : i ∉ nf.closedSet a) (hj : j ∈ nf.closedSet a) :
    C i j = 0 := by
  obtain ⟨x, hx, heq⟩ := nf.isClosed_closedSet a
  rw [heq] at hi hj
  exact hx i hi j hj

/-- Every closed diagonal block `nf.closedBlock a` is a Kolmogorov matrix. -/
theorem KolmogorovNormalForm.isKolmogorov_closedBlock (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (a : Fin nf.numClosed) :
    (nf.closedBlock a).IsKolmogorov := by
  obtain ⟨x, hx, heq⟩ := nf.isClosed_closedSet a
  let e : ↥(nf.closedSet a) ≃ ↥(transitionClass C x) :=
    Equiv.subtypeEquivRight fun z ↦ by rw [heq]
  have hsub : nf.closedBlock a =
      (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι) Subtype.val).submatrix e e := by
    ext i j; rfl
  rw [hsub]
  exact (hC.isKolmogorov_submatrix_closedClass hx).1.submatrix_equiv e

/-- Every closed diagonal block `nf.closedBlock a` is block-irreducible. -/
theorem KolmogorovNormalForm.isBlockIrreducible_closedBlock (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (a : Fin nf.numClosed) :
    (nf.closedBlock a).IsBlockIrreducible := by
  obtain ⟨x, hx, heq⟩ := nf.isClosed_closedSet a
  let e : ↥(nf.closedSet a) ≃ ↥(transitionClass C x) :=
    Equiv.subtypeEquivRight fun z ↦ by rw [heq]
  have hsub : nf.closedBlock a =
      (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι) Subtype.val).submatrix e e := by
    ext i j; rfl
  rw [hsub, Matrix.isBlockIrreducible_submatrix_equiv_iff]
  exact (hC.isKolmogorov_submatrix_closedClass hx).2

/-- Every transient diagonal block `nf.transientBlock b` is Metzler. -/
theorem KolmogorovNormalForm.isMetzler_transientBlock (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    (nf.transientBlock b).IsMetzler :=
  fun i j hij ↦ hC.isMetzler i.val j.val (fun heq ↦ hij (Subtype.ext heq))

private lemma exists_transientBlock_eq_submatrix
    (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    ∃ (y : ι) (e : ↥(nf.transientSet b) ≃ ↥(transitionClass C y)),
      IsTransientState C y ∧
        nf.transientBlock b =
          (C.submatrix (Subtype.val : ↥(transitionClass C y) → ι) Subtype.val).submatrix e e := by
  obtain ⟨y, hy, heq⟩ := nf.isTransient_transientSet b
  let e : ↥(nf.transientSet b) ≃ ↥(transitionClass C y) :=
    Equiv.subtypeEquivRight fun z ↦ by rw [heq]
  exact ⟨y, e, hy, by ext i j; rfl⟩

/-- Every transient diagonal block `nf.transientBlock b` is block-irreducible. -/
theorem KolmogorovNormalForm.isBlockIrreducible_transientBlock (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    (nf.transientBlock b).IsBlockIrreducible := by
  obtain ⟨y, e, _, hsub⟩ := exists_transientBlock_eq_submatrix nf b
  rw [hsub, Matrix.isBlockIrreducible_submatrix_equiv_iff]
  exact (hC.isMetzler.isBlockIrreducible_submatrix_transitionClass y).1

/-- Every transient diagonal block `nf.transientBlock b` has strictly negative spectral bound
`spectralBound (nf.transientBlock b) < 0` and all eigenvalues in `{Re λ < 0}`. -/
theorem KolmogorovNormalForm.spectralBound_transientBlock_lt_zero [DecidableEq ι]
    (hC : C.IsKolmogorov) (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    spectralBound (nf.transientBlock b) < 0 ∧
      ∀ μ ∈ spectrum ℂ ((nf.transientBlock b).map Complex.ofReal), μ.re < 0 := by
  obtain ⟨y, e, hy, hsub⟩ := exists_transientBlock_eq_submatrix nf b
  obtain ⟨hsb, _, _⟩ := hC.spectralBound_submatrix_transientClass_lt_zero hy
  have hsb' : spectralBound (nf.transientBlock b) < 0 := by
    rw [hsub, spectralBound_submatrix_equiv]
    exact hsb
  refine ⟨hsb', fun μ hμ ↦ ?_⟩
  exact (re_le_spectralBound hμ).trans_lt hsb'

/-- Every transient diagonal block `nf.transientBlock b` is invertible (`IsUnit`). -/
theorem KolmogorovNormalForm.isUnit_transientBlock [DecidableEq ι] (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    IsUnit (nf.transientBlock b) := by
  obtain ⟨y, e, hy, hsub⟩ := exists_transientBlock_eq_submatrix nf b
  rw [hsub, Matrix.isUnit_submatrix_equiv]
  exact (hC.spectralBound_submatrix_transientClass_lt_zero hy).2.1


/-- Explicit bijection between the disjoint union of closed components and transient components of
`nf : KolmogorovNormalForm C` and the finite state space `ι`. -/
noncomputable def KolmogorovNormalForm.equiv (nf : KolmogorovNormalForm C) :
    (Σ a : Fin nf.numClosed, ↥(nf.closedSet a)) ⊕
      (Σ b : Fin nf.numTransient, ↥(nf.transientSet b)) ≃ ι where
  toFun := Sum.elim (fun p ↦ p.2.val) (fun p ↦ p.2.val)
  invFun x :=
    @dite _ (IsClosedState C x) (Classical.propDecidable _)
      (fun hcl ↦
        let a := Classical.choose ((nf.mem_closedSet_iff x).mpr hcl)
        let ha := Classical.choose_spec ((nf.mem_closedSet_iff x).mpr hcl)
        Sum.inl ⟨a, ⟨x, ha⟩⟩)
      (fun htr ↦
        let b := Classical.choose ((nf.mem_transientSet_iff x).mpr htr)
        let hb := Classical.choose_spec ((nf.mem_transientSet_iff x).mpr htr)
        Sum.inr ⟨b, ⟨x, hb⟩⟩)
  left_inv z := by
    classical
    have hsigClosed : ∀ {a₁ a₂ : Fin nf.numClosed} {x : ι}
        (h₁ : x ∈ nf.closedSet a₁) (h₂ : x ∈ nf.closedSet a₂), a₁ = a₂ →
        (⟨a₁, ⟨x, h₁⟩⟩ : Σ a : Fin nf.numClosed, ↥(nf.closedSet a)) = ⟨a₂, ⟨x, h₂⟩⟩ := by
      rintro a₁ _ x h₁ h₂ rfl; rfl
    have hsigTrans : ∀ {b₁ b₂ : Fin nf.numTransient} {x : ι}
        (h₁ : x ∈ nf.transientSet b₁) (h₂ : x ∈ nf.transientSet b₂), b₁ = b₂ →
        (⟨b₁, ⟨x, h₁⟩⟩ : Σ b : Fin nf.numTransient, ↥(nf.transientSet b)) = ⟨b₂, ⟨x, h₂⟩⟩ := by
      rintro b₁ _ x h₁ h₂ rfl; rfl
    rcases z with ⟨a, ⟨x, hx⟩⟩ | ⟨b, ⟨x, hx⟩⟩
    · have hcl : IsClosedState C x := (nf.mem_closedSet_iff x).mp ⟨a, hx⟩
      dsimp only [Sum.elim]
      rw [dite_eq_left hcl]
      have heq : Classical.choose ((nf.mem_closedSet_iff x).mpr hcl) = a := by
        have ha' := Classical.choose_spec ((nf.mem_closedSet_iff x).mpr hcl)
        by_contra hne
        exact Finset.disjoint_left.mp (nf.pairwise_disjoint_closedSet hne) ha' hx
      exact congrArg Sum.inl (hsigClosed _ _ heq)
    · have htr : IsTransientState C x := (nf.mem_transientSet_iff x).mp ⟨b, hx⟩
      have hncl : ¬ IsClosedState C x := htr
      dsimp only [Sum.elim]
      rw [dite_eq_right hncl]
      have heq : Classical.choose ((nf.mem_transientSet_iff x).mpr hncl) = b := by
        have hb' := Classical.choose_spec ((nf.mem_transientSet_iff x).mpr hncl)
        by_contra hne
        exact Finset.disjoint_left.mp (nf.pairwise_disjoint_transientSet hne) hb' hx
      exact congrArg Sum.inr (hsigTrans _ _ heq)
  right_inv x := by
    dsimp only [Sum.elim]
    by_cases hcl : IsClosedState C x
    · rw [dite_eq_left hcl]
    · rw [dite_eq_right hcl]

@[simp, grind =]
theorem KolmogorovNormalForm.equiv_apply_inl (nf : KolmogorovNormalForm C)
    (p : Σ a : Fin nf.numClosed, ↥(nf.closedSet a)) :
    nf.equiv (Sum.inl p) = p.2.val := rfl

@[simp, grind =]
theorem KolmogorovNormalForm.equiv_apply_inr (nf : KolmogorovNormalForm C)
    (q : Σ b : Fin nf.numTransient, ↥(nf.transientSet b)) :
    nf.equiv (Sum.inr q) = q.2.val := rfl

/-- On any closed component `nf.closedSet a`, `nf.equiv.symm` sends `x` to `Sum.inl ⟨a, ⟨x, hx⟩⟩`.
-/
theorem KolmogorovNormalForm.equiv_symm_closed (nf : KolmogorovNormalForm C)
    {a : Fin nf.numClosed} {x : ι} (hx : x ∈ nf.closedSet a) :
    nf.equiv.symm x = Sum.inl ⟨a, ⟨x, hx⟩⟩ :=
  nf.equiv.symm_apply_eq.mpr rfl

/-- On any transient component `nf.transientSet b`, `nf.equiv.symm` sends `x` to
`Sum.inr ⟨b, ⟨x, hx⟩⟩`. -/
theorem KolmogorovNormalForm.equiv_symm_transient (nf : KolmogorovNormalForm C)
    {b : Fin nf.numTransient} {x : ι} (hx : x ∈ nf.transientSet b) :
    nf.equiv.symm x = Sum.inr ⟨b, ⟨x, hx⟩⟩ :=
  nf.equiv.symm_apply_eq.mpr rfl

/-- No transition occurs between distinct closed components. -/
theorem KolmogorovNormalForm.apply_eq_zero_closed_of_ne (nf : KolmogorovNormalForm C)
    {a₁ a₂ : Fin nf.numClosed} (hne : a₁ ≠ a₂) {i j : ι}
    (hi : i ∈ nf.closedSet a₁) (hj : j ∈ nf.closedSet a₂) : C i j = 0 :=
  nf.apply_eq_zero_of_notMem_closedSet a₂
    (Finset.disjoint_left.mp (nf.pairwise_disjoint_closedSet hne) hi) hj

/-- No transition goes from a closed component to a transient component. -/
theorem KolmogorovNormalForm.apply_eq_zero_transient_of_closed (nf : KolmogorovNormalForm C)
    (a : Fin nf.numClosed) (b : Fin nf.numTransient) {i j : ι}
    (hi : i ∈ nf.transientSet b) (hj : j ∈ nf.closedSet a) : C i j = 0 := by
  have hi_not : i ∉ nf.closedSet a := fun hic ↦
    ((nf.mem_transientSet_iff i).mp ⟨b, hi⟩) ((nf.mem_closedSet_iff i).mp ⟨a, hic⟩)
  exact nf.apply_eq_zero_of_notMem_closedSet a hi_not hj


/-- Every transient component `nf.transientSet b` has at least one strictly positive outgoing
transition `0 < C i j` with `j ∈ nf.transientSet b` and `i` lying strictly above `b` in the normal
form (either in a closed component `nf.closedSet a` or in an earlier transient component
`nf.transientSet b'` with `b' < b`). -/
theorem KolmogorovNormalForm.exists_pos_outgoing_of_transient (hC : C.IsKolmogorov)
    (nf : KolmogorovNormalForm C) (b : Fin nf.numTransient) :
    ∃ j ∈ nf.transientSet b, ∃ i ∉ nf.transientSet b, 0 < C i j ∧
      ((∃ a : Fin nf.numClosed, i ∈ nf.closedSet a) ∨
        ∃ b' : Fin nf.numTransient, b' < b ∧ i ∈ nf.transientSet b') := by
  classical
  obtain ⟨y, hy_tr, heq⟩ := nf.isTransient_transientSet b
  rw [isTransientState_def, isClosedState_def] at hy_tr
  push Not at hy_tr
  rcases hy_tr with ⟨i, hi_not, j, hj_mem, hne⟩
  rw [← heq] at hi_not hj_mem
  have hij : i ≠ j := fun h ↦ hi_not (h ▸ hj_mem)
  have hpos : 0 < C i j := lt_of_le_of_ne (hC.isMetzler i j hij) (Ne.symm hne)
  refine ⟨j, hj_mem, i, hi_not, hpos, ?_⟩
  rcases isClosedState_or_isTransientState C i with hcl | htr
  · exact Or.inl ((nf.mem_closedSet_iff i).mpr hcl)
  · obtain ⟨b', hb'⟩ := (nf.mem_transientSet_iff i).mpr htr
    have hbb' : b' ≠ b := fun h ↦ hi_not (h ▸ hb')
    rcases lt_or_gt_of_ne hbb' with hlt | hgt
    · exact Or.inr ⟨b', hlt, hb'⟩
    · exfalso
      exact hpos.ne' (nf.transient_upperTriangular hgt i hb' j hj_mem)

/-- Every block-reducible, non-block-diagonal Kolmogorov matrix admits at least one transient
transition class (`0 < nf.numTransient`). -/
theorem KolmogorovNormalForm.numTransient_pos_of_reducible_not_isBlockDiagonal
    (hC : C.IsKolmogorov) (hred : C.IsBlockReducible)
    (hnbd : ¬ C.IsBlockDiagonal) (nf : KolmogorovNormalForm C) :
    0 < nf.numTransient := by
  classical
  by_contra hzero
  have hnt0 : nf.numTransient = 0 := Nat.eq_zero_of_not_pos hzero
  have hno_tr : ∀ x : ι, ¬ IsTransientState C x := fun x htr ↦ by
    obtain ⟨b, _⟩ := (nf.mem_transientSet_iff x).mpr htr
    exact absurd b.isLt (by omega)
  have hall_cl : ∀ x : ι, IsClosedState C x := fun x ↦
    (isClosedState_or_isTransientState C x).resolve_right (hno_tr x)
  rcases Nat.lt_trichotomy nf.numClosed 1 with hlt | heq | hgt
  · exact absurd nf.numClosed_pos (by omega)
  · -- A single closed class covering `ι` makes `C` block-irreducible, contradicting `hred`.
    let a₀ : Fin nf.numClosed := ⟨0, nf.numClosed_pos⟩
    have huniv : nf.closedSet a₀ = Finset.univ := by
      ext x
      simp only [Finset.mem_univ, iff_true]
      obtain ⟨a, ha⟩ := (nf.mem_closedSet_iff x).mpr (hall_cl x)
      have ha_eq : a = a₀ := Fin.ext (by have ha_lt := a.isLt; omega)
      rw [← ha_eq]
      exact ha
    have hirr : C.IsBlockIrreducible := by
      obtain ⟨x, _, heq_x⟩ := nf.isClosed_closedSet a₀
      have hK_univ : transitionClass C x = Finset.univ := heq_x.symm.trans huniv
      have hirr_sub := (hC.isMetzler.isBlockIrreducible_submatrix_transitionClass x).1
      let e : ↥(transitionClass C x) ≃ ι :=
        { toFun := Subtype.val
          invFun := fun z ↦ ⟨z, hK_univ ▸ Finset.mem_univ z⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub :
          (C.submatrix (Subtype.val : ↥(transitionClass C x) → ι) Subtype.val) =
            C.submatrix e e := by
        ext i j; rfl
      rw [hsub, Matrix.isBlockIrreducible_submatrix_equiv_iff] at hirr_sub
      exact hirr_sub
    exact hirr.not_isBlockReducible hred
  · -- At least two closed classes with no transient states make `C` block-diagonal.
    let a₀ : Fin nf.numClosed := ⟨0, nf.numClosed_pos⟩
    let a₁ : Fin nf.numClosed := ⟨1, hgt⟩
    let s : Finset ι := nf.closedSet a₀
    obtain ⟨x₀, _, hx₀⟩ := nf.isClosed_closedSet a₀
    obtain ⟨x₁, _, hx₁⟩ := nf.isClosed_closedSet a₁
    have hs_ne : s.Nonempty := ⟨x₀, by
      change x₀ ∈ nf.closedSet a₀
      rw [hx₀]
      exact self_mem_transitionClass C x₀⟩
    have hdisj : Disjoint s (nf.closedSet a₁) :=
      nf.pairwise_disjoint_closedSet
        (by intro h; have := congrArg Fin.val h; simp [a₀, a₁] at this)
    have hs_nu : s ≠ Finset.univ := fun huniv ↦ by
      have hx₁_mem : x₁ ∈ nf.closedSet a₁ := by
        rw [hx₁]; exact self_mem_transitionClass C x₁
      exact Finset.disjoint_left.mp hdisj (huniv ▸ Finset.mem_univ x₁) hx₁_mem
    have hcut1 : ∀ i ∉ s, ∀ j ∈ s, C i j = 0 := fun i hi j hj ↦
      nf.apply_eq_zero_of_notMem_closedSet a₀ hi hj
    have hcut2 : ∀ i ∈ s, ∀ j ∉ s, C i j = 0 := fun i hi j hj ↦ by
      obtain ⟨a', ha'⟩ := (nf.mem_closedSet_iff j).mpr (hall_cl j)
      have hne : a' ≠ a₀ := fun heq ↦ hj (by change j ∈ nf.closedSet a₀; rw [← heq]; exact ha')
      have hi_not : i ∉ nf.closedSet a' :=
        Finset.disjoint_left.mp (nf.pairwise_disjoint_closedSet hne.symm) hi
      exact nf.apply_eq_zero_of_notMem_closedSet a' hi_not ha'
    exact hnbd ⟨s, hs_ne, hs_nu, hcut1, hcut2⟩


end NormalFormAPI

end NormalForm

end Matrix

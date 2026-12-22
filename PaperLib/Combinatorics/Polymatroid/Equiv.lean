module

public import PaperLib.Combinatorics.Polymatroid.Slice
public import PaperLib.Combinatorics.Polymatroid.Tutte

import Mathlib.Order.Prod.Lex.Basic

/-!
# Greedy Bases, Chain Tightness, and Ground-Set Bijection Pullbacks for Base Polymatroids

This module develops Edmonds' `<`-greedy integer base, simultaneous tightness along arbitrary-length
monotone chains of subsets, and ground-set bijection pullbacks `BasePolymatroid.comapOn` for signed
integer base polymatroids without requiring a global equivalence between ambient types:

* **Edmonds' `<`-greedy base and chain tightness**: `BasePolymatroid.greedyBase`, downward-closed
  and prefix-filter tightness, zero internal inactivity characterization, and arbitrary-length
  monotone chain tightness `BasePolymatroid.exists_isBase_forall_isTight_chain`.
* **Ground-set bijection pullbacks**: `BasePolymatroid.comapVec`, `BasePolymatroid.comapImage`, and
  `BasePolymatroid.comapOn` transporting `P : BasePolymatroid β` along `w : ↥E' ≃ ↥P.E` onto
  `E' : Finset α`, together with rank, base-set, and Tutte/interior/exterior polynomial invariance
  (`comapOn_tuttePoly`, `comapOn_interiorPoly`, `comapOn_exteriorPoly`).
* **Isomorphism bridge and witnesses**: Tutte/interior/exterior invariance under `Polymatroid.Iso`
  and `Polymatroid.IsIso`, plus `[Nontrivial]` separating witnesses.

## Main declarations

* `BasePolymatroid.greedyBase`, `BasePolymatroid.isBase_greedyBase`,
  `BasePolymatroid.isTight_greedyBase_of_downward`, `BasePolymatroid.isTight_greedyBase_filter_le`,
  `BasePolymatroid.isTight_greedyBase_filter_lt`, `BasePolymatroid.intInact_greedyBase`,
  `BasePolymatroid.exists_isBase_forall_isTight_chain`.
* `BasePolymatroid.comapVec`, `BasePolymatroid.comapImage`, `BasePolymatroid.comapOn`,
  `BasePolymatroid.comapOn_E`, `BasePolymatroid.comapOn_rk_of_subset`,
  `BasePolymatroid.isBase_comapOn_iff`, `BasePolymatroid.isBase_comapOn_iff_exists`,
  `BasePolymatroid.comapOn_basesFinset`, `BasePolymatroid.comapOn_tuttePoly`,
  `BasePolymatroid.comapOn_interiorPoly`, `BasePolymatroid.comapOn_exteriorPoly`.
* `Polymatroid.Iso.toBasePolymatroid_tuttePoly_eq`,
  `Polymatroid.IsIso.toBasePolymatroid_tuttePoly_eq`,
  `BasePolymatroid.exists_greedyBase_ne_and_chain_isTight`,
  `BasePolymatroid.exists_comapOn_ne_and_tuttePoly_eq`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace BasePolymatroid

/-! ### 1. Edmonds' `<`-Greedy Base and Arbitrary-Length Chain Tightness -/

section GreedyAndChains
variable {α : Type*}

/-- Edmonds' `<`-greedy integer vector of `P : BasePolymatroid α` with respect to `[LinearOrder α]`,
assigning `P.rk (P.E.filter (· ≤ x)) - P.rk (P.E.filter (· < x))` to `x ∈ P.E` and `0` outside
`P.E`. -/
def greedyBase [LinearOrder α] (P : BasePolymatroid α) (x : α) : ℤ :=
  if x ∈ P.E then P.rk (P.E.filter (· ≤ x)) - P.rk (P.E.filter (· < x)) else 0

/-- Definitional unfolding of `BasePolymatroid.greedyBase`. -/
theorem greedyBase_def [LinearOrder α] (P : BasePolymatroid α) (x : α) :
    P.greedyBase x =
      if x ∈ P.E then P.rk (P.E.filter (· ≤ x)) - P.rk (P.E.filter (· < x)) else 0 := rfl

/-- Evaluation of `P.greedyBase` on elements of `P.E`. -/
@[simp, grind =] theorem greedyBase_apply_of_mem [LinearOrder α] (P : BasePolymatroid α) {x : α}
    (hx : x ∈ P.E) : P.greedyBase x = P.rk (P.E.filter (· ≤ x)) - P.rk (P.E.filter (· < x)) := by
  simp [greedyBase_def, hx]

/-- `P.greedyBase` vanishes outside `P.E`. -/
@[simp, grind =] theorem greedyBase_apply_of_notMem [LinearOrder α] (P : BasePolymatroid α) {x : α}
    (hx : x ∉ P.E) : P.greedyBase x = 0 := by
  simp [greedyBase_def, hx]

private lemma sum_greedyBase_of_downward [LinearOrder α] (P : BasePolymatroid α) :
    ∀ (n : ℕ) (D : Finset α), D.card = n → D ⊆ P.E →
      (∀ u ∈ D, ∀ v ∈ P.E, v ≤ u → v ∈ D) → ∑ e ∈ D, P.greedyBase e = P.rk D
  | 0, D, hcard, _, _ => by rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, P.rk_empty]
  | n + 1, D, hcard, hDE, hdown => by
    let m := D.max' (Finset.card_pos.mp (by omega))
    have hmD : m ∈ D := Finset.max'_mem D _
    have hD_eq : D = P.E.filter (· ≤ m) := Finset.ext fun x ↦ by
      simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨hDE hx, Finset.le_max' D x hx⟩, fun ⟨hxE, hxm⟩ ↦ hdown m hmD x hxE hxm⟩
    have hDe_eq : D.erase m = P.E.filter (· < m) := Finset.ext fun x ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hxm, hxD⟩ ↦ ⟨hDE hxD, lt_of_le_of_ne (Finset.le_max' D x hxD) hxm⟩,
        fun ⟨hxE, hxm⟩ ↦ ⟨hxm.ne, hdown m hmD x hxE hxm.le⟩⟩
    have hdown' : ∀ u ∈ D.erase m, ∀ v ∈ P.E, v ≤ u → v ∈ D.erase m := by
      rw [hDe_eq]; intro u hu v hvE hvu
      exact Finset.mem_filter.mpr ⟨hvE, lt_of_le_of_lt hvu (Finset.mem_filter.mp hu).2⟩
    have hcard' : (D.erase m).card = n := by have := Finset.card_erase_of_mem hmD; omega
    rw [← Finset.add_sum_erase D _ hmD, sum_greedyBase_of_downward P n (D.erase m) hcard'
      ((Finset.erase_subset m D).trans hDE) hdown', P.greedyBase_apply_of_mem (hDE hmD),
      hDe_eq, ← hD_eq]
    omega

private lemma sum_greedyBase_le_rk [LinearOrder α] (P : BasePolymatroid α) :
    ∀ (n : ℕ) (I : Finset α), I.card = n → I ⊆ P.E → ∑ e ∈ I, P.greedyBase e ≤ P.rk I
  | 0, I, hcard, _ => by rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, P.rk_empty]
  | n + 1, I, hcard, hIE => by
    let m := I.max' (Finset.card_pos.mp (by omega))
    have hmI : m ∈ I := Finset.max'_mem I _
    have hcard' : (I.erase m).card = n := by have := Finset.card_erase_of_mem hmI; omega
    have hInt : I ∩ P.E.filter (· < m) = I.erase m := Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hxI, _, hxm⟩ ↦ ⟨hxm.ne, hxI⟩,
        fun ⟨hxm, hxI⟩ ↦ ⟨hxI, hIE hxI, lt_of_le_of_ne (Finset.le_max' I x hxI) hxm⟩⟩
    have hU : I ∪ P.E.filter (· < m) = P.E.filter (· ≤ m) := Finset.ext fun x ↦ by
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun hxI ↦ ⟨hIE hxI, Finset.le_max' I x hxI⟩)
        (fun ⟨hxE, hxm⟩ ↦ ⟨hxE, hxm.le⟩), fun ⟨hxE, hxm⟩ ↦
          (eq_or_lt_of_le hxm).elim (fun h ↦ Or.inl (h ▸ hmI)) fun hlt ↦ Or.inr ⟨hxE, hlt⟩⟩
    have hsub := P.rk_submod I (P.E.filter (· < m)); rw [hInt, hU] at hsub
    have hih := sum_greedyBase_le_rk P n (I.erase m) hcard' ((Finset.erase_subset m I).trans hIE)
    rw [← Finset.add_sum_erase I _ hmI, P.greedyBase_apply_of_mem (hIE hmI)]; omega

/-- Edmonds' `<`-greedy vector `P.greedyBase` is an integer base of `P`. -/
theorem isBase_greedyBase [LinearOrder α] (P : BasePolymatroid α) : P.IsBase P.greedyBase :=
  (P.isBase_def _).mpr ⟨fun _ he ↦ P.greedyBase_apply_of_notMem he,
    fun I hI ↦ sum_greedyBase_le_rk P I.card I rfl hI,
    sum_greedyBase_of_downward P P.E.card P.E rfl Finset.Subset.rfl fun _ _ _ hv _ ↦ hv⟩

/-- Every downward-closed subset `D ⊆ P.E` is tight for `P.greedyBase`. -/
theorem isTight_greedyBase_of_downward [LinearOrder α] (P : BasePolymatroid α) {D : Finset α}
    (hDE : D ⊆ P.E) (hdown : ∀ u ∈ D, ∀ v ∈ P.E, v ≤ u → v ∈ D) :
    P.IsTight P.greedyBase D :=
  (P.isTight_def _ _).mpr ⟨hDE, sum_greedyBase_of_downward P D.card D rfl hDE hdown⟩

/-- Closed initial segments `P.E.filter (· ≤ x)` are tight for `P.greedyBase`. -/
theorem isTight_greedyBase_filter_le [LinearOrder α] (P : BasePolymatroid α) (x : α) :
    P.IsTight P.greedyBase (P.E.filter (· ≤ x)) :=
  P.isTight_greedyBase_of_downward (Finset.filter_subset _ P.E) fun _ hu _ hvE hvu ↦
    Finset.mem_filter.mpr ⟨hvE, hvu.trans (Finset.mem_filter.mp hu).2⟩

/-- Strict initial segments `P.E.filter (· < x)` are tight for `P.greedyBase`. -/
theorem isTight_greedyBase_filter_lt [LinearOrder α] (P : BasePolymatroid α) (x : α) :
    P.IsTight P.greedyBase (P.E.filter (· < x)) :=
  P.isTight_greedyBase_of_downward (Finset.filter_subset _ P.E) fun _ hu _ hvE hvu ↦
    Finset.mem_filter.mpr ⟨hvE, lt_of_le_of_lt hvu (Finset.mem_filter.mp hu).2⟩

/-- `P.greedyBase` has zero internal inactivity (`P.intInact P.greedyBase = 0`). -/
@[simp, grind =] theorem intInact_greedyBase [LinearOrder α] (P : BasePolymatroid α) :
    P.intInact P.greedyBase = 0 := by
  have hall : P.intActFinset P.greedyBase = P.E :=
    Finset.Subset.antisymm (P.intActFinset_subset_E _) fun i hiE ↦
      mem_intActFinset_iff.mpr (isInternallyActive_iff.mpr ⟨hiE, fun j hjE hji hstep ↦ hji.not_ge
        (Finset.mem_filter.mp ((isBase_elemStep_iff P.isBase_greedyBase hiE hjE).mp hstep _
          (P.isTight_greedyBase_filter_le j) (Finset.mem_filter.mpr ⟨hjE, le_rfl⟩))).2⟩)
  rw [intInact_def, intAct_def, hall, Nat.sub_self]

/-- `P.greedyBase` is the unique integer base of `P` with zero internal inactivity. -/
theorem eq_greedyBase_of_isBase_of_intInact_eq_zero [LinearOrder α] {P : BasePolymatroid α}
    {a : α → ℤ} (ha : P.IsBase a) (h0 : P.intInact a = 0) : a = P.greedyBase :=
  P.existsUnique_isBase_intInact_eq_zero.unique
    ⟨ha, h0⟩ ⟨P.isBase_greedyBase, P.intInact_greedyBase⟩

/-- **Simultaneous Chain Tightness**: for any monotone chain `S : Fin m → Finset α` of subsets of
`P.E`, there exists an integer base `a ∈ P.basesFinset` for which every `S r` is `a`-tight. -/
theorem exists_isBase_forall_isTight_chain (P : BasePolymatroid α) {m : ℕ} (S : Fin m → Finset α)
    (hmono : Monotone S) (hSE : ∀ r, S r ⊆ P.E) :
    ∃ a ∈ P.basesFinset, ∀ r, P.IsTight a (S r) := by
  classical
  let omitCount (x : α) : ℕ := (Finset.univ.filter (fun q : Fin m ↦ x ∉ S q)).card
  have homit_lt : ∀ {r : Fin m} {u v : α}, u ∈ S r → v ∉ S r → omitCount u < omitCount v :=
    fun {r u v} hu hvNot ↦ Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
      ⟨fun q hq ↦ by
        have huNot : u ∉ S q := (Finset.mem_filter.mp hq).2
        have hqr : q ≤ r := le_of_not_gt fun hrq ↦ huNot (hmono hrq.le hu)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, fun hvq ↦ hvNot (hmono hqr hvq)⟩,
       fun heq ↦ by
        have hr_mem : r ∈ Finset.univ.filter (fun q : Fin m ↦ v ∉ S q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ r, hvNot⟩
        rw [← heq] at hr_mem
        exact (Finset.mem_filter.mp hr_mem).2 hu⟩
  let l₀ : LinearOrder α := @linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)
  let emb : α → ℕ ×ₗ α := fun x ↦ toLex (omitCount x, x)
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ congrArg (Prod.snd ∘ ofLex) h
  let l : LinearOrder α := @LinearOrder.lift' α (ℕ ×ₗ α)
    (@Prod.Lex.instLinearOrder ℕ α inferInstance l₀) emb hemb_inj
  refine ⟨@greedyBase α l P, mem_basesFinset_iff.mpr (@isBase_greedyBase α l P), fun r ↦ ?_⟩
  refine @isTight_greedyBase_of_downward α l P (S r) (hSE r) fun u hu v _ hvu ↦ ?_
  by_contra hvNot
  have hlt_card := homit_lt hu hvNot
  have hle_lex : @LE.le (ℕ ×ₗ α) (@Prod.Lex.instLinearOrder ℕ α inferInstance l₀).toLE
      (emb v) (emb u) := hvu
  have hle_card : omitCount v ≤ omitCount u := by
    rcases (@Prod.Lex.le_iff ℕ α inferInstance l₀.toLE (emb v) (emb u)).mp hle_lex with hlt | ⟨h, _⟩
    · exact hlt.le
    · exact h.le
  omega

end GreedyAndChains

/-! ### 2. Ground-Set Bijection Pullback `comapOn` and Invariance -/

section ComapOn
variable {α β γ : Type*}

/-- Pull back a vector `a : β → ℤ` along `w : ↥E' ≃ ↥E`, extending by `0` outside `E'`. -/
noncomputable def comapVec {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) (a : β → ℤ) (x : α) : ℤ :=
  @dite ℤ (x ∈ E') (Classical.dec _) (fun hx ↦ a (w ⟨x, hx⟩).val) (fun _ ↦ 0)

/-- Definitional unfolding of `BasePolymatroid.comapVec`. -/
theorem comapVec_def {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) (a : β → ℤ) (x : α) :
    comapVec w a x =
      @dite ℤ (x ∈ E') (Classical.dec _) (fun hx ↦ a (w ⟨x, hx⟩).val) (fun _ ↦ 0) := rfl

/-- Evaluation of `comapVec w a` on `x ∈ E'`. -/
@[simp, grind =] theorem comapVec_apply_of_mem {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E)
    (a : β → ℤ) {x : α} (hx : x ∈ E') : comapVec w a x = a (w ⟨x, hx⟩).val := by
  simp [comapVec_def, hx]

/-- `comapVec w a` vanishes outside `E'`. -/
@[simp, grind =] theorem comapVec_apply_of_notMem {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E)
    (a : β → ℤ) {x : α} (hx : x ∉ E') : comapVec w a x = 0 := by
  simp [comapVec_def, hx]

@[simp] private lemma comapVec_symm_comapVec {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E)
    {a : β → ℤ} (ha : ∀ y ∉ E, a y = 0) : comapVec w.symm (comapVec w a) = a := by
  ext y
  by_cases hy : y ∈ E
  · rw [comapVec_apply_of_mem w.symm _ hy, comapVec_apply_of_mem w _ (w.symm ⟨y, hy⟩).property,
      w.apply_symm_apply]
  · rw [comapVec_apply_of_notMem w.symm _ hy, ha y hy]

@[simp] private lemma comapVec_comapVec_symm {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E)
    {b : α → ℤ} (hb : ∀ x ∉ E', b x = 0) : comapVec w (comapVec w.symm b) = b :=
  comapVec_symm_comapVec w.symm hb

/-- Image in `Finset β` of `X ∩ E'` under `w : ↥E' ≃ ↥E`, defined without `[DecidableEq]`. -/
noncomputable def comapImage {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) (X : Finset α) :
    Finset β :=
  (@Finset.filter ↥E' (fun x ↦ x.val ∈ X) (Classical.decPred _) E'.attach).map
    ⟨fun x ↦ (w x).val, fun _ _ h ↦ w.injective (Subtype.ext h)⟩

/-- Definitional unfolding of `BasePolymatroid.comapImage`. -/
theorem comapImage_def {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) (X : Finset α) :
    comapImage w X =
      (@Finset.filter ↥E' (fun x ↦ x.val ∈ X) (Classical.decPred _) E'.attach).map
        ⟨fun x ↦ (w x).val, fun _ _ h ↦ w.injective (Subtype.ext h)⟩ := rfl

/-- Membership characterization for `comapImage w X`. -/
@[simp, grind =] theorem mem_comapImage_iff {E' : Finset α} {E : Finset β} {w : ↥E' ≃ ↥E}
    {X : Finset α} {y : β} :
    y ∈ comapImage w X ↔ ∃ hy : y ∈ E, (w.symm ⟨y, hy⟩).val ∈ X := by
  simp only [comapImage_def, Finset.mem_map, @Finset.mem_filter _ _ (Classical.decPred _),
    Finset.mem_attach, true_and]
  refine ⟨fun ⟨x, hxX, hwx⟩ ↦ ⟨hwx ▸ (w x).property, ?_⟩,
    fun ⟨hy, hxX⟩ ↦ ⟨w.symm ⟨y, hy⟩, hxX, ?_⟩⟩
  · have hsymm : w.symm ⟨y, hwx ▸ (w x).property⟩ = x :=
      w.symm_apply_eq.mpr (Subtype.ext hwx.symm)
    rwa [hsymm]
  · exact congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)

private lemma comapImage_subset {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) (X : Finset α) :
    comapImage w X ⊆ E := fun _ h ↦ (mem_comapImage_iff.mp h).1

@[simp] private lemma comapImage_empty {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) :
    comapImage w ∅ = ∅ := by
  ext y; simp

@[simp] private lemma comapImage_ground {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) :
    comapImage w E' = E := by
  ext y
  simp only [mem_comapImage_iff]
  exact ⟨fun ⟨hy, _⟩ ↦ hy, fun hy ↦ ⟨hy, (w.symm _).property⟩⟩

private lemma comapImage_eq_attach_map {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E)
    {I' : Finset α} (hI' : I' ⊆ E') :
    comapImage w I' =
      I'.attach.map ⟨fun (x : ↥I') ↦ (w ⟨x.val, hI' x.property⟩).val,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (w.injective (Subtype.ext h)))⟩ := by
  ext y
  simp only [mem_comapImage_iff, Finset.mem_map, Finset.mem_attach, true_and]
  refine ⟨fun ⟨hy, hx⟩ ↦ ⟨⟨(w.symm ⟨y, hy⟩).val, hx⟩, ?_⟩,
    fun ⟨x, hwx⟩ ↦ ⟨hwx ▸ (w _).property, ?_⟩⟩
  · exact congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)
  · have hsymm : w.symm ⟨y, hwx ▸ (w ⟨x.val, hI' x.property⟩).property⟩ = ⟨x.val, hI' x.property⟩ :=
      w.symm_apply_eq.mpr (Subtype.ext hwx.symm)
    simp [hsymm]

private lemma sum_comapImage_comapVec_symm {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E)
    (b : α → ℤ) {I' : Finset α} (hI' : I' ⊆ E') :
    ∑ y ∈ comapImage w I', comapVec w.symm b y = ∑ x ∈ I', b x := by
  rw [comapImage_eq_attach_map w hI', Finset.sum_map, ← Finset.sum_attach I']
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  change comapVec w.symm b (w ⟨x.val, hI' x.property⟩).val = b x.val
  rw [comapVec_apply_of_mem w.symm b (w ⟨x.val, hI' x.property⟩).property,
    Subtype.coe_eta, w.symm_apply_apply]

/-- Pull back `P : BasePolymatroid β` along a ground-set bijection `w : ↥E' ≃ ↥P.E` onto
`E' : Finset α`, with integer bases `{a ∘ w | a ∈ P}` extended by `0` outside `E'`. -/
noncomputable def comapOn (P : BasePolymatroid β) (E' : Finset α) (w : ↥E' ≃ ↥P.E) :
    BasePolymatroid α where
  E := E'
  rk X := P.rk (comapImage w X)
  rk_empty := by rw [comapImage_empty, P.rk_empty]
  rk_eq_of_inter_eq {X Y} h := by
    congr 1; ext y; simp only [mem_comapImage_iff]
    exact exists_congr fun hy ↦ h _ (w.symm ⟨y, hy⟩).property
  rk_submod' {X Y I U} _ _ hI hU := by
    classical
    have hInt : comapImage w I = comapImage w X ∩ comapImage w Y := by
      ext y; simp only [mem_comapImage_iff, Finset.mem_inter]
      exact ⟨fun ⟨hy, hm⟩ ↦ ⟨⟨hy, ((hI _).mp hm).1⟩, ⟨hy, ((hI _).mp hm).2⟩⟩,
        fun ⟨⟨hy, hx⟩, ⟨_, hy'⟩⟩ ↦ ⟨hy, (hI _).mpr ⟨hx, hy'⟩⟩⟩
    have hUni : comapImage w U = comapImage w X ∪ comapImage w Y := by
      ext y; simp only [mem_comapImage_iff, Finset.mem_union]
      exact ⟨fun ⟨hy, hm⟩ ↦ ((hU _).mp hm).elim (fun hx ↦ Or.inl ⟨hy, hx⟩)
          fun hy' ↦ Or.inr ⟨hy, hy'⟩,
        fun h ↦ h.elim (fun ⟨hy, hx⟩ ↦ ⟨hy, (hU _).mpr (Or.inl hx)⟩)
          fun ⟨hy, hy'⟩ ↦ ⟨hy, (hU _).mpr (Or.inr hy')⟩⟩
    rw [hInt, hUni]
    exact P.rk_submod _ _

/-- Ground set of `P.comapOn E' w`. -/
@[simp, grind =] theorem comapOn_E (P : BasePolymatroid β) (E' : Finset α) (w : ↥E' ≃ ↥P.E) :
    (P.comapOn E' w).E = E' := rfl

/-- Rank formula for `P.comapOn E' w` on arbitrary `X : Finset α`. -/
@[simp, grind =] theorem comapOn_rk (P : BasePolymatroid β) (E' : Finset α) (w : ↥E' ≃ ↥P.E)
    (X : Finset α) : (P.comapOn E' w).rk X = P.rk (comapImage w X) := rfl

/-- Rank of `P.comapOn E' w` on subsets `I' ⊆ E'` (`f_{w(P)}(I') = f(w(I'))`). -/
theorem comapOn_rk_of_subset (P : BasePolymatroid β) (E' : Finset α) (w : ↥E' ≃ ↥P.E)
    {I' : Finset α} (hI' : I' ⊆ E') :
    (P.comapOn E' w).rk I' = P.rk (I'.attach.map ⟨fun (x : ↥I') ↦ (w ⟨x.val, hI' x.property⟩).val,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (w.injective (Subtype.ext h)))⟩) := by
  rw [comapOn_rk, comapImage_eq_attach_map w hI']

/-- Total ground-set rank of `P.comapOn E' w`. -/
@[grind =] theorem comapOn_rk_ground (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).rk E' = P.rk P.E := by
  rw [comapOn_rk, comapImage_ground]

/-- Base characterization for `P.comapOn E' w` via pushforward along `w.symm`. -/
@[simp, grind =] theorem isBase_comapOn_iff {P : BasePolymatroid β} {E' : Finset α}
    {w : ↥E' ≃ ↥P.E} {b : α → ℤ} :
    (P.comapOn E' w).IsBase b ↔ (∀ x ∉ E', b x = 0) ∧ P.IsBase (comapVec w.symm b) := by
  rw [isBase_def, isBase_def, comapOn_E, comapOn_rk_ground]
  refine ⟨fun ⟨h0, hle, htot⟩ ↦ ⟨h0, fun _ hy ↦ comapVec_apply_of_notMem w.symm b hy,
      fun J hJ ↦ ?_, ?_⟩,
    fun ⟨h0, _, hle, htot⟩ ↦ ⟨h0, fun I' hI' ↦ ?_, ?_⟩⟩
  · have hJI : comapImage w (comapImage w.symm J) = J := by
      ext y; simp only [mem_comapImage_iff]
      refine ⟨fun ⟨hy, hm⟩ ↦ ?_, fun hyJ ↦ ⟨hJ hyJ, ?_⟩⟩
      · obtain ⟨hx, hwx⟩ := hm
        simpa [Subtype.coe_eta] using hwx
      · exact ⟨(w.symm ⟨y, hJ hyJ⟩).property, by simp [Subtype.coe_eta, hyJ]⟩
    have hsub := hle (comapImage w.symm J) (comapImage_subset w.symm J)
    rw [comapOn_rk, ← sum_comapImage_comapVec_symm w b (comapImage_subset w.symm J), hJI] at hsub
    exact hsub
  · have hsum := sum_comapImage_comapVec_symm w b Finset.Subset.rfl
    rwa [comapImage_ground w, htot] at hsum
  · rw [comapOn_rk, ← sum_comapImage_comapVec_symm w b hI']
    exact hle (comapImage w I') (comapImage_subset w I')
  · rw [← sum_comapImage_comapVec_symm w b Finset.Subset.rfl, comapImage_ground w, htot]

/-- Pulling back any base `a` of `P` along `w` yields a base of `P.comapOn E' w`. -/
theorem IsBase.comapOn {P : BasePolymatroid β} {E' : Finset α} (w : ↥E' ≃ ↥P.E) {a : β → ℤ}
    (ha : P.IsBase a) : (P.comapOn E' w).IsBase (comapVec w a) :=
  isBase_comapOn_iff.mpr ⟨fun _ hx ↦ comapVec_apply_of_notMem w a hx,
    by rwa [comapVec_symm_comapVec w fun _ hy ↦ ha.apply_eq_zero_of_notMem hy]⟩

/-- Existential base characterization `w(P) = {a ∘ w | a ∈ P}` for `P.comapOn E' w`. -/
theorem isBase_comapOn_iff_exists {P : BasePolymatroid β} {E' : Finset α} {w : ↥E' ≃ ↥P.E}
    {b : α → ℤ} :
    (P.comapOn E' w).IsBase b ↔ ∃ a, P.IsBase a ∧ b = comapVec w a :=
  ⟨fun hb ↦ by
    obtain ⟨h0, hbP⟩ := isBase_comapOn_iff.mp hb
    exact ⟨comapVec w.symm b, hbP, (comapVec_comapVec_symm w h0).symm⟩,
   fun ⟨_, ha, hb⟩ ↦ hb ▸ ha.comapOn w⟩

/-- Explicit description of `(P.comapOn E' w).basesFinset` as the injective image of
`P.basesFinset.attach` under `comapVec w`. -/
theorem comapOn_basesFinset (P : BasePolymatroid β) (E' : Finset α) (w : ↥E' ≃ ↥P.E) :
    (P.comapOn E' w).basesFinset =
      P.basesFinset.attach.map ⟨fun a ↦ comapVec w a.val, fun a₁ a₂ h ↦ Subtype.ext <| by
        dsimp only at h
        have h₁ : ∀ y ∉ P.E, a₁.val y = 0 := fun _ hy ↦
          (mem_basesFinset_iff.mp a₁.property).apply_eq_zero_of_notMem hy
        have h₂ : ∀ y ∉ P.E, a₂.val y = 0 := fun _ hy ↦
          (mem_basesFinset_iff.mp a₂.property).apply_eq_zero_of_notMem hy
        rw [← comapVec_symm_comapVec w h₁, ← comapVec_symm_comapVec w h₂, h]⟩ := by
  refine Finset.ext fun b ↦ ?_
  simp only [mem_basesFinset_iff, isBase_comapOn_iff_exists, Finset.mem_map, Finset.mem_attach,
    true_and, Subtype.exists]
  exact ⟨fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, hb.symm⟩, fun ⟨a, ha, hb⟩ ↦ ⟨a, ha, hb.symm⟩⟩

/-- `comapOn` preserves the cardinality of `basesFinset`. -/
@[simp, grind =] theorem card_comapOn_basesFinset (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).basesFinset.card = P.basesFinset.card := by
  rw [comapOn_basesFinset, Finset.card_map, Finset.card_attach]

private lemma elemStep_comapVec {E' : Finset α} {E : Finset β} (w : ↥E' ≃ ↥E) (a : β → ℤ)
    (i j : ↥E') :
    elemStep (comapVec w a) i.val j.val = comapVec w (elemStep a (w i).val (w j).val) := by
  classical
  ext x
  by_cases hx : x ∈ E'
  · have hxi : (x = i.val) ↔ ((w ⟨x, hx⟩).val = (w i).val) :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ congrArg Subtype.val (w.injective (Subtype.ext h))⟩
    have hxj : (x = j.val) ↔ ((w ⟨x, hx⟩).val = (w j).val) :=
      ⟨fun h ↦ by subst h; rfl, fun h ↦ congrArg Subtype.val (w.injective (Subtype.ext h))⟩
    rw [comapVec_apply_of_mem w _ hx, elemStep_apply, elemStep_apply,
      comapVec_apply_of_mem w a hx]
    simp only [hxi, hxj]
  · have hxi : x ≠ i.val := fun h ↦ hx (h ▸ i.property)
    have hxj : x ≠ j.val := fun h ↦ hx (h ▸ j.property)
    rw [comapVec_apply_of_notMem w _ hx, elemStep_apply, comapVec_apply_of_notMem w a hx]
    simp [hxi, hxj]

private lemma isBase_comapOn_elemStep_iff {P : BasePolymatroid β} {E' : Finset α} (w : ↥E' ≃ ↥P.E)
    {a : β → ℤ} (ha : P.IsBase a) (i j : ↥E') :
    (P.comapOn E' w).IsBase (elemStep (comapVec w a) i.val j.val) ↔
      P.IsBase (elemStep a (w i).val (w j).val) := by
  rw [elemStep_comapVec w a i j]
  refine ⟨fun hb ↦ ?_, fun hb ↦ hb.comapOn w⟩
  have he0 : ∀ z ∉ P.E, elemStep a (w i).val (w j).val z = 0 := fun z hz ↦ by
    classical
    have hzi : z ≠ (w i).val := fun h ↦ hz (h ▸ (w i).property)
    have hzj : z ≠ (w j).val := fun h ↦ hz (h ▸ (w j).property)
    rw [elemStep_apply, ha.apply_eq_zero_of_notMem hz]; simp [hzi, hzj]
  simpa [comapVec_symm_comapVec w he0] using (isBase_comapOn_iff.mp hb).2

/-- Ordered Tutte polynomial invariance under an order-preserving ground-set bijection
`w : ↥E' ≃ ↥P.E` between linearly ordered ground sets. -/
theorem comapOn_tuttePolyOrd [LinearOrder α] [LinearOrder β] (P : BasePolymatroid β)
    (E' : Finset α) (w : ↥E' ≃ ↥P.E)
    (hw : ∀ x y : ↥E', x.val < y.val ↔ (w x).val < (w y).val) :
    (P.comapOn E' w).tuttePolyOrd = P.tuttePolyOrd := by
  let Q := P.comapOn E' w
  rw [tuttePolyOrd_def, tuttePolyOrd_def, comapOn_basesFinset, Finset.sum_map,
    ← Finset.sum_attach P.basesFinset]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have haB : P.IsBase a.val := mem_basesFinset_iff.mp a.property
  have hint : ∀ x : ↥E', Q.IsInternallyActive (comapVec w a.val) x.val ↔
      P.IsInternallyActive a.val (w x).val := fun x ↦ by
    rw [isInternallyActive_iff, isInternallyActive_iff, comapOn_E, and_iff_right x.property,
      and_iff_right (w x).property]
    refine ⟨fun h y hy hlt ↦ ?_, fun h j hj hlt ↦ ?_⟩
    · let j := w.symm ⟨y, hy⟩
      have hjw : (w j).val = y := congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)
      have hstep := h j.val j.property ((hw j x).mpr (by rwa [hjw]))
      rwa [isBase_comapOn_elemStep_iff w haB x j, hjw] at hstep
    · have hstep := h (w ⟨j, hj⟩).val (w ⟨j, hj⟩).property ((hw ⟨j, hj⟩ x).mp hlt)
      rwa [← isBase_comapOn_elemStep_iff w haB x ⟨j, hj⟩] at hstep
  have hext : ∀ x : ↥E', Q.IsExternallyActive (comapVec w a.val) x.val ↔
      P.IsExternallyActive a.val (w x).val := fun x ↦ by
    rw [isExternallyActive_iff, isExternallyActive_iff, comapOn_E, and_iff_right x.property,
      and_iff_right (w x).property]
    refine ⟨fun h y hy hlt ↦ ?_, fun h j hj hlt ↦ ?_⟩
    · let j := w.symm ⟨y, hy⟩
      have hjw : (w j).val = y := congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)
      have hstep := h j.val j.property ((hw j x).mpr (by rwa [hjw]))
      rwa [isBase_comapOn_elemStep_iff w haB j x, hjw] at hstep
    · have hstep := h (w ⟨j, hj⟩).val (w ⟨j, hj⟩).property ((hw ⟨j, hj⟩ x).mp hlt)
      rwa [← isBase_comapOn_elemStep_iff w haB ⟨j, hj⟩ x] at hstep
  have hbij_card : ∀ (SQ : Finset α) (SP : Finset β), SQ ⊆ E' → SP ⊆ P.E →
      (∀ x : ↥E', x.val ∈ SQ ↔ (w x).val ∈ SP) → SQ.card = SP.card := fun SQ SP hSQ hSP hiff ↦
    Finset.card_bij (fun x hx ↦ (w ⟨x, hSQ hx⟩).val)
      (fun x hx ↦ (hiff ⟨x, hSQ hx⟩).mp hx)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (w.injective (Subtype.ext h)))
      fun y hy ↦ ⟨(w.symm ⟨y, hSP hy⟩).val,
        (hiff (w.symm ⟨y, hSP hy⟩)).mpr (by simpa [Subtype.coe_eta] using hy),
        by simp [Subtype.coe_eta]⟩
  have hoi : Q.onlyIntAct (comapVec w a.val) = P.onlyIntAct a.val :=
    hbij_card _ _ (Finset.sdiff_subset.trans (Q.intActFinset_subset_E _))
      (Finset.sdiff_subset.trans (P.intActFinset_subset_E _)) fun x ↦ by
        simp only [Finset.mem_sdiff, mem_intActFinset_iff, mem_extActFinset_iff, hint x, hext x]
  have hoe : Q.onlyExtAct (comapVec w a.val) = P.onlyExtAct a.val :=
    hbij_card _ _ (Finset.sdiff_subset.trans (Q.extActFinset_subset_E _))
      (Finset.sdiff_subset.trans (P.extActFinset_subset_E _)) fun x ↦ by
        simp only [Finset.mem_sdiff, mem_intActFinset_iff, mem_extActFinset_iff, hint x, hext x]
  have hie : Q.bothAct (comapVec w a.val) = P.bothAct a.val :=
    hbij_card _ _ (Finset.inter_subset_left.trans (Q.intActFinset_subset_E _))
      (Finset.inter_subset_left.trans (P.intActFinset_subset_E _)) fun x ↦ by
        simp only [Finset.mem_inter, mem_intActFinset_iff, mem_extActFinset_iff, hint x, hext x]
  change Q.tutteTermOrd (comapVec w a.val) = P.tutteTermOrd a.val
  rw [tutteTermOrd_def, tutteTermOrd_def, hoi, hoe, hie]

/-- **Ground-Set Bijection Invariance of `tuttePoly`**: pulling `P` back along any bijection
`w : ↥E' ≃ ↥P.E` preserves `tuttePoly`. -/
@[simp, grind =] theorem comapOn_tuttePoly (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).tuttePoly = P.tuttePoly := by
  classical
  let lb : LinearOrder β := @linearOrderOfSTO β WellOrderingRel inferInstance (Classical.decRel _)
  let rkB (y : β) : ℕ :=
    (@Finset.filter β (fun z ↦ @LT.lt β lb.toLT z y) (Classical.decPred _) P.E).card
  have hrkB_lt : ∀ {y₁ y₂ : β}, y₁ ∈ P.E → y₂ ∈ P.E →
      (@LT.lt β lb.toLT y₁ y₂ ↔ rkB y₁ < rkB y₂) := fun {y₁ y₂} hy₁ hy₂ ↦ by
    have hlt_imp : ∀ {u v : β}, u ∈ P.E → @LT.lt β lb.toLT u v → rkB u < rkB v :=
      fun {u v} hu huv ↦ Finset.card_lt_card <| Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ by
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hz ⊢
          exact ⟨hz.1, @lt_trans β lb.toPreorder _ _ _ hz.2 huv⟩,
         fun heq ↦ by
          have hu_mem : u ∈ @Finset.filter β (fun z ↦ @LT.lt β lb.toLT z v)
              (Classical.decPred _) P.E := by
            rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hu, huv⟩
          rw [← heq, @Finset.mem_filter _ _ (Classical.decPred _)] at hu_mem
          exact @lt_irrefl β lb.toPreorder u hu_mem.2⟩
    refine ⟨hlt_imp hy₁, fun hcard ↦ ?_⟩
    rcases @lt_trichotomy β lb y₁ y₂ with h | rfl | h
    · exact h
    · exact (lt_irrefl _ hcard).elim
    · exact (lt_asymm hcard (hlt_imp hy₂ h)).elim
  let keyA (x : α) : ℕ :=
    @dite ℕ (x ∈ E') (Classical.dec _) (fun hx ↦ rkB (w ⟨x, hx⟩).val) (fun _ ↦ E'.card)
  have hkeyA_mem : ∀ x : ↥E', keyA x.val = rkB (w x).val := fun x ↦ by
    change @dite ℕ (x.val ∈ E') (Classical.dec _) _ _ = _; split_ifs with h
    · rfl
    · exact (h x.property).elim
  let la₀ : LinearOrder α := @linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)
  let emb : α → ℕ ×ₗ α := fun x ↦ toLex (keyA x, x)
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ congrArg (Prod.snd ∘ ofLex) h
  let la : LinearOrder α := @LinearOrder.lift' α (ℕ ×ₗ α)
    (@Prod.Lex.instLinearOrder ℕ α inferInstance la₀) emb hemb_inj
  rw [@tuttePoly_eq_tuttePolyOrd α la (P.comapOn E' w), @tuttePoly_eq_tuttePolyOrd β lb P]
  refine @comapOn_tuttePolyOrd α β la lb P E' w fun x y ↦ ?_
  rw [hrkB_lt (w x).property (w y).property]
  change @LT.lt (ℕ ×ₗ α) (@Prod.Lex.instLinearOrder ℕ α inferInstance la₀).toLT
    (emb x.val) (emb y.val) ↔ _
  rw [@Prod.Lex.lt_iff ℕ α inferInstance la₀.toLT (emb x.val) (emb y.val)]
  dsimp only [emb, ofLex_toLex]
  rw [hkeyA_mem x, hkeyA_mem y]
  refine ⟨fun h ↦ h.elim id fun ⟨heq, hlt_a⟩ ↦ ?_, fun h ↦ Or.inl h⟩
  have hwx_eq : (w x).val = (w y).val := by
    rcases @lt_trichotomy β lb (w x).val (w y).val with hlt | hEq | hgt
    · exact absurd ((hrkB_lt (w x).property (w y).property).mp hlt) (by omega)
    · exact hEq
    · exact absurd ((hrkB_lt (w y).property (w x).property).mp hgt) (by omega)
  have hxy : x.val = y.val := congrArg Subtype.val (w.injective (Subtype.ext hwx_eq))
  exact (@lt_irrefl α la₀.toPreorder x.val (hxy ▸ hlt_a)).elim

/-- **Ground-Set Bijection Invariance of `interiorPoly`**. -/
@[simp, grind =] theorem comapOn_interiorPoly (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).interiorPoly = P.interiorPoly := by
  have hcard : E'.card = P.E.card :=
    Finset.card_bij (fun x hx ↦ (w ⟨x, hx⟩).val) (fun x hx ↦ (w ⟨x, hx⟩).property)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (w.injective (Subtype.ext h)))
      fun y hy ↦ ⟨(w.symm ⟨y, hy⟩).val, (w.symm ⟨y, hy⟩).property,
        congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)⟩
  exact Polynomial.toLaurent_injective <| by
    rw [← toLaurent_interiorPoly, ← toLaurent_interiorPoly, comapOn_E, hcard, comapOn_tuttePoly]

/-- **Ground-Set Bijection Invariance of `exteriorPoly`**. -/
@[simp, grind =] theorem comapOn_exteriorPoly (P : BasePolymatroid β) (E' : Finset α)
    (w : ↥E' ≃ ↥P.E) : (P.comapOn E' w).exteriorPoly = P.exteriorPoly := by
  have hcard : E'.card = P.E.card :=
    Finset.card_bij (fun x hx ↦ (w ⟨x, hx⟩).val) (fun x hx ↦ (w ⟨x, hx⟩).property)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (w.injective (Subtype.ext h)))
      fun y hy ↦ ⟨(w.symm ⟨y, hy⟩).val, (w.symm ⟨y, hy⟩).property,
        congrArg Subtype.val (w.apply_symm_apply ⟨y, hy⟩)⟩
  exact Polynomial.toLaurent_injective <| by
    rw [← toLaurent_exteriorPoly, ← toLaurent_exteriorPoly, comapOn_E, hcard, comapOn_tuttePoly]

end ComapOn

end BasePolymatroid

/-! ### 3. Polymatroid Isomorphism Invariance of Tutte, Interior, and Exterior Polynomials -/

namespace Polymatroid
variable {α β : Type*} {P : Polymatroid α} {Q : Polymatroid β}

/-- Ground-set `Finset` equivalence induced by a polymatroid isomorphism `e : P.Iso Q`. -/
noncomputable def Iso.toBaseEquiv (e : P.Iso Q) :
    ↥P.toBasePolymatroid.E ≃ ↥Q.toBasePolymatroid.E where
  toFun x := ⟨(e.toEquiv
    ⟨x.val, by simpa only [toBasePolymatroid_E, Set.Finite.mem_toFinset] using x.property⟩).val,
    by simp⟩
  invFun y := ⟨(e.toEquiv.symm
    ⟨y.val, by simpa only [toBasePolymatroid_E, Set.Finite.mem_toFinset] using y.property⟩).val,
    by simp⟩
  left_inv x := Subtype.ext <| by
    simpa only [Subtype.coe_eta] using congrArg Subtype.val (e.toEquiv.symm_apply_apply
      ⟨x.val, by simpa only [toBasePolymatroid_E, Set.Finite.mem_toFinset] using x.property⟩)
  right_inv y := Subtype.ext <| by
    simpa only [Subtype.coe_eta] using congrArg Subtype.val (e.toEquiv.apply_symm_apply
      ⟨y.val, by simpa only [toBasePolymatroid_E, Set.Finite.mem_toFinset] using y.property⟩)

/-- A polymatroid isomorphism `e : P.Iso Q` identifies `P.toBasePolymatroid` with the pullback
`Q.toBasePolymatroid.comapOn` along `e.toBaseEquiv`. -/
theorem Iso.toBasePolymatroid_eq_comapOn (e : P.Iso Q) :
    P.toBasePolymatroid =
      Q.toBasePolymatroid.comapOn P.toBasePolymatroid.E e.toBaseEquiv := by
  refine BasePolymatroid.ext rfl fun I' hI' ↦ ?_
  rw [BasePolymatroid.comapOn_rk_of_subset _ _ _ hI', toBasePolymatroid_rk, toBasePolymatroid_rk]
  congr 1
  have himg : ((I'.attach.map ⟨fun (x : ↥I') ↦ (e.toBaseEquiv ⟨x.val, hI' x.property⟩).val,
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (e.toBaseEquiv.injective (Subtype.ext h)))⟩ :
        Finset β) : Set β) = e.image (I' : Set α) := by
    ext y
    simp only [Finset.coe_map, Finset.coe_attach, Set.image_univ, Set.mem_range,
      Function.Embedding.coeFn_mk, Iso.toBaseEquiv, Equiv.coe_fn_mk, Iso.image_def, Set.mem_image,
      Set.mem_preimage, Finset.mem_coe, Subtype.exists]
    refine ⟨fun ⟨x, hxI', hxy⟩ ↦ ?_, fun ⟨_, _, ⟨x, hxE, hxI', hxy⟩, rfl⟩ ↦ ?_⟩
    · have hxE : x ∈ P.E := by
        simpa only [toBasePolymatroid_E, Set.Finite.mem_toFinset] using hI' hxI'
      exact ⟨(e.toEquiv ⟨x, hxE⟩).val, (e.toEquiv ⟨x, hxE⟩).property, ⟨x, hxE, hxI', rfl⟩, hxy⟩
    · exact ⟨x, hxI', congrArg Subtype.val hxy⟩
  rw [himg, e.rk_image]

/-- Isomorphic classical polymatroids have identical bivariate Tutte polynomials. -/
theorem Iso.toBasePolymatroid_tuttePoly_eq (e : P.Iso Q) :
    P.toBasePolymatroid.tuttePoly = Q.toBasePolymatroid.tuttePoly := by
  rw [e.toBasePolymatroid_eq_comapOn, BasePolymatroid.comapOn_tuttePoly]

/-- Isomorphic classical polymatroids have identical interior polynomials. -/
theorem Iso.toBasePolymatroid_interiorPoly_eq (e : P.Iso Q) :
    P.toBasePolymatroid.interiorPoly = Q.toBasePolymatroid.interiorPoly := by
  rw [e.toBasePolymatroid_eq_comapOn, BasePolymatroid.comapOn_interiorPoly]

/-- Isomorphic classical polymatroids have identical exterior polynomials. -/
theorem Iso.toBasePolymatroid_exteriorPoly_eq (e : P.Iso Q) :
    P.toBasePolymatroid.exteriorPoly = Q.toBasePolymatroid.exteriorPoly := by
  rw [e.toBasePolymatroid_eq_comapOn, BasePolymatroid.comapOn_exteriorPoly]

/-- `Polymatroid.IsIso` preserves `toBasePolymatroid.tuttePoly`. -/
theorem IsIso.toBasePolymatroid_tuttePoly_eq (h : P.IsIso Q) :
    P.toBasePolymatroid.tuttePoly = Q.toBasePolymatroid.tuttePoly :=
  let ⟨e⟩ := h; e.toBasePolymatroid_tuttePoly_eq

/-- `Polymatroid.IsIso` preserves `toBasePolymatroid.interiorPoly`. -/
theorem IsIso.toBasePolymatroid_interiorPoly_eq (h : P.IsIso Q) :
    P.toBasePolymatroid.interiorPoly = Q.toBasePolymatroid.interiorPoly :=
  let ⟨e⟩ := h; e.toBasePolymatroid_interiorPoly_eq

/-- `Polymatroid.IsIso` preserves `toBasePolymatroid.exteriorPoly`. -/
theorem IsIso.toBasePolymatroid_exteriorPoly_eq (h : P.IsIso Q) :
    P.toBasePolymatroid.exteriorPoly = Q.toBasePolymatroid.exteriorPoly :=
  let ⟨e⟩ := h; e.toBasePolymatroid_exteriorPoly_eq

end Polymatroid

/-! ### 4. Separating Witnesses for Greedy Bases and Ground-Set Pullbacks -/

namespace BasePolymatroid

section Witnesses
variable {α β : Type*}

private lemma exists_greedyBase_ne_of_lt [LinearOrder α] {u v : α} (hlt : u < v) :
    ∃ (P : BasePolymatroid α) (S : Fin 3 → Finset α) (b : α → ℤ),
      Monotone S ∧ (∀ r, S r ⊆ P.E) ∧ (∀ r, P.IsTight P.greedyBase (S r)) ∧
        P.IsBase b ∧ b ≠ P.greedyBase ∧ ¬ P.IsTight b (S 1) := by
  have huv : u ≠ v := hlt.ne
  let P := uniformTop ({u, v} : Finset α) 1 zero_le_one
  let S : Fin 3 → Finset α := ![∅, {u}, {u, v}]
  let b : α → ℤ := fun z ↦ if z = v then 1 else 0
  have hmono : Monotone S := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [S] at hij ⊢
  have hSE : ∀ r, S r ⊆ P.E := fun r ↦ by fin_cases r <;> simp [S, P]
  have hflt_u : P.E.filter (· ≤ u) = {u} := by
    ext z; simp only [P, uniformTop_E, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hz, hzu⟩ ↦ hz.elim id fun hzv ↦ (hlt.not_ge (hzv ▸ hzu)).elim,
      fun hzu ↦ ⟨Or.inl hzu, hzu.le⟩⟩
  have hb : P.IsBase b := by
    rw [P.isBase_def]
    refine ⟨fun z hz ↦ ?_, fun I hI ↦ ?_, ?_⟩
    · have hzv : z ≠ v := fun h ↦ hz (by simp [P, h])
      simp [b, hzv]
    · by_cases hvI : v ∈ I
      · have hsum : ∑ e ∈ I, b e = 1 := by
          rw [← Finset.add_sum_erase I _ hvI, Finset.sum_eq_zero fun z hz ↦ by
            simp [b, (Finset.mem_erase.mp hz).1]]
          simp [b]
        rw [hsum, uniformTop_rk_of_exists zero_le_one ⟨v, by simp, hvI⟩]
      · have hsum : ∑ e ∈ I, b e = 0 := Finset.sum_eq_zero fun z hz ↦ by
          have hzv : z ≠ v := fun h ↦ hvI (h ▸ hz)
          simp [b, hzv]
        rw [hsum]
        by_cases hIne : I.Nonempty
        · obtain ⟨w, hwI⟩ := hIne
          change 0 ≤ (uniformTop ({u, v} : Finset α) 1 zero_le_one).rk I
          rw [uniformTop_rk_of_exists zero_le_one ⟨w, by simpa [P] using hI hwI, hwI⟩]
          omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hIne, P.rk_empty]
    · change ∑ e ∈ ({u, v} : Finset α), b e = P.rk {u, v}
      rw [Finset.sum_pair huv, uniformTop_rk_of_exists zero_le_one ⟨u, by simp, by simp⟩]
      simp [b, huv]
  refine ⟨P, S, b, hmono, hSE, fun r ↦ ?_, hb, fun heq ↦ ?_, fun ht ↦ ?_⟩
  · fin_cases r
    · simp [S]
    · simpa [S, ← hflt_u] using P.isTight_greedyBase_filter_le u
    · simpa [S, P] using P.isBase_greedyBase.isTight_ground
  · have hgu : P.greedyBase u = 1 := by
      have hlt_u : P.E.filter (· < u) = ∅ := by
        ext z; simp only [P, uniformTop_E, Finset.mem_filter, Finset.mem_insert,
          Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl | rfl, hzu⟩
        · exact lt_irrefl _ hzu
        · exact lt_asymm hlt hzu
      rw [P.greedyBase_apply_of_mem (by simp [P]), hflt_u, hlt_u, P.rk_empty,
        uniformTop_rk_of_exists zero_le_one ⟨u, by simp, by simp⟩, sub_zero]
    have hbu : b u = 0 := by simp [b, huv]
    rw [heq] at hbu; omega
  · have hsum := ((P.isTight_def _ _).mp ht).2
    simp only [S, Matrix.cons_val_one, Matrix.cons_val_zero, Finset.sum_singleton] at hsum
    have hbu : b u = 0 := by simp [b, huv]
    have hrku : P.rk {u} = 1 := uniformTop_rk_of_exists zero_le_one ⟨u, by simp, by simp⟩
    omega

/-- Positive and negative witnesses on `[Nontrivial α] [LinearOrder α]`: on a two-element uniform
polymatroid `P`, `P.greedyBase` makes the 3-step chain `∅ ⊂ {u} ⊂ {u, v}` simultaneously tight,
whereas another base of `P` fails tightness on `{u}`. -/
theorem exists_greedyBase_ne_and_chain_isTight [Nontrivial α] [LinearOrder α] :
    ∃ (P : BasePolymatroid α) (S : Fin 3 → Finset α) (b : α → ℤ),
      Monotone S ∧ (∀ r, S r ⊆ P.E) ∧ (∀ r, P.IsTight P.greedyBase (S r)) ∧
        P.IsBase b ∧ b ≠ P.greedyBase ∧ ¬ P.IsTight b (S 1) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact exists_greedyBase_ne_of_lt hlt
  · exact (hxy rfl).elim
  · exact exists_greedyBase_ne_of_lt hgt

/-- Cross-type positive and negative witnesses on `[Nontrivial α] [Nontrivial β]` (without any
global equivalence `α ≃ β`): two distinct ground-set bijections `w₁, w₂ : ↥E' ≃ ↥P.E` produce
distinct base polymatroids `P.comapOn E' w₁ ≠ P.comapOn E' w₂` while preserving `tuttePoly`. -/
theorem exists_comapOn_ne_and_tuttePoly_eq [Nontrivial α] [Nontrivial β] :
    ∃ (P : BasePolymatroid β) (E' : Finset α) (w₁ w₂ : ↥E' ≃ ↥P.E),
      P.comapOn E' w₁ ≠ P.comapOn E' w₂ ∧
        (P.comapOn E' w₁).tuttePoly = P.tuttePoly ∧
        (P.comapOn E' w₂).tuttePoly = P.tuttePoly := by
  classical
  obtain ⟨x₁, x₂, hx⟩ := exists_pair_ne α
  obtain ⟨y₁, y₂, hy⟩ := exists_pair_ne β
  let E' : Finset α := {x₁, x₂}
  let E : Finset β := {y₁, y₂}
  let P : BasePolymatroid β := (uniformTop E 0 le_rfl).translate (fun y ↦ if y = y₁ then 1 else 0)
  have hPE : P.E = E := by simp [P]
  have hx₁ : x₁ ∈ E' := by simp [E']
  have hx₂ : x₂ ∈ E' := by simp [E']
  have hy₁ : y₁ ∈ P.E := by simp [hPE, E]
  have hy₂ : y₂ ∈ P.E := by simp [hPE, E]
  let w₁ : ↥E' ≃ ↥P.E :=
    { toFun := fun x ↦ if x.val = x₁ then ⟨y₁, hy₁⟩ else ⟨y₂, hy₂⟩
      invFun := fun y ↦ if y.val = y₁ then ⟨x₁, hx₁⟩ else ⟨x₂, hx₂⟩
      left_inv := fun ⟨x, hxE'⟩ ↦ by
        rcases Finset.mem_insert.mp hxE' with rfl | hmem
        · simp
        · obtain rfl := Finset.mem_singleton.mp hmem; simp [hx.symm, hy.symm]
      right_inv := fun ⟨y, hyE⟩ ↦ by
        rw [hPE] at hyE
        rcases Finset.mem_insert.mp hyE with rfl | hmem
        · simp
        · obtain rfl := Finset.mem_singleton.mp hmem; simp [hx.symm, hy.symm] }
  let w₂ : ↥E' ≃ ↥P.E := (Equiv.swap ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩).trans w₁
  refine ⟨P, E', w₁, w₂, fun heq ↦ ?_, comapOn_tuttePoly P E' w₁, comapOn_tuttePoly P E' w₂⟩
  have hrk := congrArg (fun Q : BasePolymatroid α ↦ Q.rk {x₁}) heq
  have hm₁ : comapImage w₁ {x₁} = {y₁} := by
    ext z; simp only [mem_comapImage_iff, Finset.mem_singleton, w₁, Equiv.coe_fn_symm_mk]
    refine ⟨fun ⟨hz, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hzy : z = y₁
      · exact hzy
      · exact (hx.symm (by simpa [hzy] using h)).elim
    · subst h; exact ⟨hy₁, by simp⟩
  have hm₂ : comapImage w₂ {x₁} = {y₂} := by
    ext z; simp only [mem_comapImage_iff, Finset.mem_singleton, w₂, w₁, Equiv.symm_trans_apply,
      Equiv.symm_swap, Equiv.coe_fn_symm_mk]
    refine ⟨fun ⟨hz, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hzy : z = y₁
      · exact (hx.symm (by simpa [hzy] using h)).elim
      · rw [hPE] at hz
        rcases Finset.mem_insert.mp hz with rfl | hz₂
        · exact (hzy rfl).elim
        · exact Finset.mem_singleton.mp hz₂
    · subst h; exact ⟨hy₂, by simp [hy.symm]⟩
  rw [comapOn_rk, comapOn_rk, hm₁, hm₂] at hrk
  have hrk₁ : P.rk {y₁} = 1 := by
    change ((uniformTop E 0 le_rfl).translate _).rk {y₁} = 1
    rw [translate_rk_of_subset _ _ (Finset.singleton_subset_iff.mpr (by simp [E])),
      uniformTop_rk_singleton le_rfl (by simp [E])]
    simp
  have hrk₂ : P.rk {y₂} = 0 := by
    change ((uniformTop E 0 le_rfl).translate _).rk {y₂} = 0
    rw [translate_rk_of_subset _ _ (Finset.singleton_subset_iff.mpr (by simp [E])),
      uniformTop_rk_singleton le_rfl (by simp [E])]
    simp [hy]
  omega

end Witnesses

end BasePolymatroid

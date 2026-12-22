module

public import Mathlib.Data.List.Cycle
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.MeasureTheory.Integral.Pi
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Cyclically Ordered Partitions, Combinatorial Cumulants, and the Cumulant Central Limit Theorem

Reusable Layer 3 combinatorial cumulant theory and its Gaussian limit theorem: `CyclicFinpartition`,
Speed conditioning (`condSetFun`), Björklund–Gorodnik split–merge involution
(`splitMergeInvolution`), Möbius inversion on `Finpartition`, joint and diagonal cumulants, Fubini
integral expansion, and the Fréchet–Shohat Cumulant CLT.

## Main declarations

* `CyclicFinpartition`, `CyclicFinpartition.card_filter_toFinpartition_eq`, `extSetFun`,
  `setCumulant`, `setCumulant_eq_sum_finpartition`, `setCumulant_pair`, `setCumulant_map`.
* `condSetFun`, `condSetFun_union_of_subset`, `splitMergeInvolution`,
  `splitMergeInvolution_involutive`, `splitMergeInvolution_card_modEq`,
  `splitMergeInvolution_neg_one_pow`, `extSetFun_splitMergeInvolution`,
  `setCumulant_eq_zero_of_mul_disjoint`, `setCumulant_condSetFun_eq_zero`,
  `abs_setCumulant_le_sum_abs_sub`, `abs_setCumulant_le_card_mul_sup`.
* `sum_finpartition_prod_neg_one_pow_factorial_eq_one`,
  `sum_finpartition_prod_neg_one_pow_factorial_eq_zero`, `eq_sum_finpartition_prod_setCumulant`.
* `jointMomentSetFun`, `jointCumulant`, `diagCumulant`, `diagCumulant_one`, `diagCumulant_two`,
  `integral_pow_eq_sum_finpartition_diagCumulant`, `diagCumulant_integral_eq`.
* `card_pairPartitions_eq_doubleFactorial`, `tendsto_integral_pow_gaussianReal_of_cumulants`,
  `tendsto_probabilityMeasure_gaussianReal_of_cumulants`,
  `tendstoInDistribution_gaussianReal_of_cumulants`, `exists_diagCumulant_nontrivial_witness`.
-/

public section

universe u
open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Nat Topology
namespace ProbabilityTheory

/-! ### 1. Cyclically Ordered Partitions and Combinatorial Set Cumulants -/

section CyclicFinpartition
variable {α : Type u} [DecidableEq α]

/-- A cyclically ordered finite partition of `S : Finset α`: a `Finpartition S` equipped with a
nodup `Cycle (Finset α)` listing its blocks up to cyclic rotation. -/
@[ext] structure CyclicFinpartition (S : Finset α) where
  /-- The underlying unordered `Finpartition S`. -/
  toFinpartition : Finpartition S
  /-- The cyclic ordering of the blocks. -/
  cycle : Cycle (Finset α)
  /-- The cycle contains no duplicate blocks. -/
  nodup : cycle.Nodup
  /-- The elements of the cycle are precisely the blocks of `toFinpartition`. -/
  toFinset_eq : cycle.toFinset = toFinpartition.parts

namespace CyclicFinpartition
variable {S : Finset α}

/-- Decidable equality on `CyclicFinpartition S`. -/
instance instDecidableEq (S : Finset α) : DecidableEq (CyclicFinpartition S) := fun c₁ c₂ ↦
  decidable_of_iff (c₁.toFinpartition = c₂.toFinpartition ∧ c₁.cycle = c₂.cycle)
    ⟨fun ⟨h₁, h₂⟩ ↦ CyclicFinpartition.ext h₁ h₂, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- The finset of blocks of a cyclically ordered partition. -/
def parts (c : CyclicFinpartition S) : Finset (Finset α) := c.toFinpartition.parts

/-- The number of blocks of a cyclically ordered partition. -/
def card (c : CyclicFinpartition S) : ℕ := c.parts.card

@[simp, grind =] theorem parts_eq (c : CyclicFinpartition S) :
    c.parts = c.toFinpartition.parts := by rfl

@[simp, grind =] theorem card_eq (c : CyclicFinpartition S) :
    c.card = c.toFinpartition.parts.card := by rfl

/-- Every block of a cyclically ordered partition is nonempty. -/
theorem nonempty_of_mem_parts {c : CyclicFinpartition S} {I : Finset α} (hI : I ∈ c.parts) :
    I.Nonempty := c.toFinpartition.nonempty_of_mem_parts hI

/-- Every block of a cyclically ordered partition of `S` is a subset of `S`. -/
theorem subset_of_mem_parts {c : CyclicFinpartition S} {I : Finset α} (hI : I ∈ c.parts) :
    I ⊆ S := c.toFinpartition.le hI

/-- A cyclically ordered partition of a nonempty finset has at least one block. -/
theorem card_pos_of_nonempty (hS : S.Nonempty) (c : CyclicFinpartition S) : 0 < c.card :=
  Finset.card_pos.mpr (c.toFinpartition.parts_nonempty hS.ne_empty)

private lemma exists_anchoredList {y₀ : α} (hy₀ : y₀ ∈ S) (c : CyclicFinpartition S) :
    ∃ l : List (Finset α), (l : Cycle (Finset α)) = c.cycle ∧
      l.head? = some (c.toFinpartition.part y₀) := by
  obtain ⟨l, hl⟩ := Quot.exists_rep c.cycle; rw [Cycle.mk_eq_coe] at hl
  have hlt := List.idxOf_lt_length_of_mem (a := c.toFinpartition.part y₀) (l := l) (by
    rw [← List.mem_toFinset, ← Cycle.coe_toFinset, hl, c.toFinset_eq]
    exact c.toFinpartition.part_mem.mpr hy₀)
  exact ⟨l.rotate (l.idxOf (c.toFinpartition.part y₀)),
    by rw [← hl, Cycle.coe_eq_coe]; exact List.IsRotated.forall l _,
    by rw [List.rotate_eq_drop_append_take hlt.le, List.head?_append_of_ne_nil _ (by simp [hlt]),
      List.head?_drop, List.getElem?_eq_getElem hlt, List.getElem_idxOf]⟩

private noncomputable def anchoredList {y₀ : α} (hy₀ : y₀ ∈ S) (c : CyclicFinpartition S) :
    List (Finset α) := (exists_anchoredList hy₀ c).choose

private lemma anchoredList_spec {y₀ : α} (hy₀ : y₀ ∈ S) (c : CyclicFinpartition S) :
    (anchoredList hy₀ c : Cycle (Finset α)) = c.cycle ∧
      (anchoredList hy₀ c).head? = some (c.toFinpartition.part y₀) ∧
      (anchoredList hy₀ c).Nodup ∧ (anchoredList hy₀ c).toFinset = c.parts ∧
      (anchoredList hy₀ c).length = c.card := by
  have hcoe : (anchoredList hy₀ c : Cycle _) = c.cycle := (exists_anchoredList hy₀ c).choose_spec.1
  have hnd : (anchoredList hy₀ c).Nodup := Cycle.nodup_coe_iff.mp (hcoe ▸ c.nodup)
  have htf : (anchoredList hy₀ c).toFinset = c.parts := by
    rw [← Cycle.coe_toFinset, hcoe, c.toFinset_eq, parts_eq]
  exact ⟨hcoe, (exists_anchoredList hy₀ c).choose_spec.2, hnd, htf,
    by rw [← List.toFinset_card_of_nodup hnd, htf, card_eq, parts_eq]⟩

private lemma anchoredList_eq_of_coe_head? {y₀ : α} (hy₀ : y₀ ∈ S) (c : CyclicFinpartition S)
    {l : List (Finset α)} (hcoe : (l : Cycle (Finset α)) = c.cycle)
    (hhead : l.head? = some (c.toFinpartition.part y₀)) : anchoredList hy₀ c = l := by
  have hs := anchoredList_spec hy₀ c; set l₁ := anchoredList hy₀ c
  obtain ⟨k, hk⟩ := Cycle.coe_eq_coe.mp (hs.1.trans hcoe.symm)
  have hne : l₁ ≠ [] := fun h ↦ by simp [h] at hs
  have hm : k % l₁.length < l₁.length := Nat.mod_lt k (List.length_pos_of_ne_nil hne)
  rw [← hk, ← List.rotate_mod l₁ k] at hhead ⊢
  have h0 : l₁[0]'(List.length_pos_of_ne_nil hne) = c.toFinpartition.part y₀ :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem, ← List.head?_eq_getElem?, hs.2.1])
  have hmeq : l₁[k % l₁.length] = c.toFinpartition.part y₀ := Option.some.inj (by
    rwa [List.rotate_eq_drop_append_take hm.le, List.head?_append_of_ne_nil _ (by simp [hm]),
      List.head?_drop, List.getElem?_eq_getElem hm] at hhead)
  simp [(List.Nodup.getElem_inj_iff hs.2.2.1).mp (hmeq.trans h0.symm)]

private lemma anchoredList_injective {y₀ : α} (hy₀ : y₀ ∈ S) :
    Function.Injective (anchoredList hy₀) := fun c₁ c₂ h ↦ by
  have hc : c₁.cycle = c₂.cycle := by
    rw [← (anchoredList_spec hy₀ c₁).1, ← (anchoredList_spec hy₀ c₂).1, h]
  exact CyclicFinpartition.ext (by ext I; rw [← c₁.toFinset_eq, ← c₂.toFinset_eq, hc]) hc

private noncomputable def fiberEquiv {y₀ : α} (hy₀ : y₀ ∈ S) (P : Finpartition S) :
    (Fin (P.parts.erase (P.part y₀)).card ≃ P.parts.erase (P.part y₀)) ≃
      { c : CyclicFinpartition S // c.toFinpartition = P } := by
  set B₀ := P.part y₀; have hB₀ : B₀ ∈ P.parts := P.part_mem.mpr hy₀; set R := P.parts.erase B₀
  let f : (Fin R.card ≃ R) → { c : CyclicFinpartition S // c.toFinpartition = P } := fun σ ↦
    let l := List.ofFn (fun i : Fin R.card ↦ (σ i).val)
    have hlF : l.toFinset = R := by
      ext I; simp only [l, List.mem_toFinset, List.mem_ofFn]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (σ i).property, fun hI ↦ ⟨σ.symm ⟨I, hI⟩, by simp⟩⟩
    ⟨⟨P, ↑(B₀ :: l), Cycle.nodup_coe_iff.mpr (List.nodup_cons.mpr
        ⟨fun h ↦ Finset.notMem_erase B₀ P.parts (show B₀ ∈ R from hlF ▸ List.mem_toFinset.mpr h),
         List.nodup_ofFn.mpr (Subtype.val_injective.comp σ.injective)⟩),
      by rw [Cycle.coe_toFinset, List.toFinset_cons, hlF, Finset.insert_erase hB₀]⟩, rfl⟩
  have hanch (σ : Fin R.card ≃ R) :
      anchoredList hy₀ (f σ).val = B₀ :: List.ofFn (fun i : Fin R.card ↦ (σ i).val) :=
    anchoredList_eq_of_coe_head? hy₀ _ rfl rfl
  refine Equiv.ofBijective f ⟨fun σ₁ σ₂ h ↦ Equiv.ext fun i ↦ Subtype.ext (congrFun
    (List.ofFn_injective (List.cons.inj ((hanch σ₁).symm.trans
      ((congrArg (anchoredList hy₀ ·.val) h).trans (hanch σ₂)))).2) i), fun ⟨c, hc⟩ ↦ ?_⟩
  have hs := anchoredList_spec hy₀ c; have hh : (anchoredList hy₀ c).head? = some B₀ := by
    rw [hs.2.1, hc]
  have hcons : anchoredList hy₀ c = B₀ :: (anchoredList hy₀ c).tail := by
    cases hl : anchoredList hy₀ c with
    | nil => simp [hl] at hh | cons _ _ => simp [Option.some.inj (by simpa [hl] using hh)]
  set l := (anchoredList hy₀ c).tail
  have ⟨hnot, hnd⟩ := List.nodup_cons.mp (hcons ▸ hs.2.2.1 : (B₀ :: l).Nodup)
  have htoF : l.toFinset = R := by
    rw [show R = P.parts.erase B₀ from rfl, ← hc, ← parts_eq, ← hs.2.2.2.1, hcons,
      List.toFinset_cons, Finset.erase_insert (by rwa [List.mem_toFinset])]
  have hlen : l.length = R.card := by rw [← htoF, List.toFinset_card_of_nodup hnd]
  let σ : Fin R.card ≃ R := Equiv.ofBijective
    (fun i ↦ ⟨l[i.val]'(by omega), htoF ▸ List.mem_toFinset.mpr (List.getElem_mem _)⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (congrArg Subtype.val h)), by simp⟩)
  exact ⟨σ, Subtype.ext (anchoredList_injective hy₀ (by
    rw [hanch, hcons]; congr 1
    exact List.ext_getElem (by rw [List.length_ofFn, hlen]) fun _ _ _ ↦ by simp [σ]))⟩

private lemma eq_empty_of_empty (c : CyclicFinpartition (∅ : Finset α)) :
    c = ⟨Finpartition.empty _, Cycle.nil, Cycle.subsingleton_nil.nodup, by simp⟩ :=
  CyclicFinpartition.ext (by ext I; simp [Finpartition.parts_eq_empty_iff.mpr rfl])
    (Cycle.toFinset_eq_nil.mp (c.toFinset_eq.trans (Finpartition.parts_eq_empty_iff.mpr rfl)))

/-- Finiteness instance on `CyclicFinpartition S`. -/
noncomputable instance instFintype (S : Finset α) : Fintype (CyclicFinpartition S) :=
  @Fintype.ofFinite _ (by
    by_cases hS : S.Nonempty
    · exact Finite.of_equiv _ ((Equiv.sigmaCongrRight fun P ↦ fiberEquiv hS.choose_spec P).trans
        (Equiv.sigmaFiberEquiv CyclicFinpartition.toFinpartition))
    · obtain rfl : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      have : Subsingleton (CyclicFinpartition (∅ : Finset α)) :=
        ⟨fun c₁ c₂ ↦ (eq_empty_of_empty c₁).trans (eq_empty_of_empty c₂).symm⟩
      exact Finite.of_subsingleton)

/-- Exact fiber-cardinality formula: for any `S : Finset α` and `P : Finpartition S`, the number
of cyclically ordered partitions with underlying partition `P` equals `(P.parts.card - 1)!`. -/
theorem card_filter_toFinpartition_eq (P : Finpartition S) :
    (Finset.univ.filter fun c : CyclicFinpartition S ↦ c.toFinpartition = P).card =
      (P.parts.card - 1).factorial := by
  by_cases hS : S = ∅
  · subst hS; have hP : P = Finpartition.empty _ := by
      ext I; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    subst hP; rw [show (Finset.univ.filter fun c : CyclicFinpartition (∅ : Finset α) ↦
        c.toFinpartition = Finpartition.empty _) =
      {⟨Finpartition.empty _, Cycle.nil, Cycle.subsingleton_nil.nodup, by simp⟩} by
        ext c; simp [eq_empty_of_empty c]]; simp
  · obtain ⟨y₀, hy₀⟩ := Finset.ne_empty_iff_nonempty.mp hS; set R := P.parts.erase (P.part y₀)
    rw [← Fintype.card_subtype, ← Fintype.card_congr (fiberEquiv hy₀ P),
      Fintype.card_equiv (Fintype.equivFinOfCardEq (Fintype.card_coe R)).symm,
      Fintype.card_fin, Finset.card_erase_of_mem (P.part_mem.mpr hy₀)]

end CyclicFinpartition

/-- Multiplicative extension of `ψ : Finset α → ℝ` to a cyclically ordered partition. -/
def extSetFun {S : Finset α} (ψ : Finset α → ℝ) (c : CyclicFinpartition S) : ℝ :=
  ∏ I ∈ c.parts, ψ I

/-- Unfolding equation for `extSetFun`. -/
theorem extSetFun_def {S : Finset α} (ψ : Finset α → ℝ) (c : CyclicFinpartition S) :
    extSetFun ψ c = ∏ I ∈ c.parts, ψ I := by rfl

/-- Congruence for `extSetFun` on blocks of `c`. -/
theorem extSetFun_congr {S : Finset α} {ψ₁ ψ₂ : Finset α → ℝ} {c : CyclicFinpartition S}
    (h : ∀ I ∈ c.parts, ψ₁ I = ψ₂ I) : extSetFun ψ₁ c = extSetFun ψ₂ c := Finset.prod_congr rfl h

/-- The combinatorial set cumulant of `ψ : Finset α → ℝ` on `S : Finset α`. -/
noncomputable def setCumulant (S : Finset α) (ψ : Finset α → ℝ) : ℝ :=
  ∑ c : CyclicFinpartition S, (-1 : ℝ) ^ (c.card - 1) * extSetFun ψ c

/-- Unfolding equation for `setCumulant`. -/
theorem setCumulant_def (S : Finset α) (ψ : Finset α → ℝ) :
    setCumulant S ψ = ∑ c : CyclicFinpartition S, (-1 : ℝ) ^ (c.card - 1) * extSetFun ψ c := by rfl

/-- **Partition-lattice expansion of `setCumulant`**. -/
theorem setCumulant_eq_sum_finpartition (S : Finset α) (ψ : Finset α → ℝ) :
    setCumulant S ψ = ∑ P : Finpartition S,
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) * ∏ I ∈ P.parts, ψ I := by
  rw [setCumulant_def, ← Finset.sum_fiberwise_of_maps_to (g := CyclicFinpartition.toFinpartition)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by
      rw [extSetFun_def, CyclicFinpartition.card_eq, CyclicFinpartition.parts_eq,
        (Finset.mem_filter.mp hc).2],
    Finset.sum_const, nsmul_eq_mul, CyclicFinpartition.card_filter_toFinpartition_eq P]; ring

private lemma finpartition_heq {S T : Finset α} {P : Finpartition S} {Q : Finpartition T}
    (hST : S = T) (hp : P.parts = Q.parts) : HEq P Q := by
  subst hST; exact heq_of_eq (Finpartition.ext hp)

private lemma finpartition_empty_eq (P : Finpartition (∅ : Finset α)) :
    P = Finpartition.empty (Finset α) := by ext I; simp [Finpartition.parts_eq_empty_iff.mpr rfl]

private lemma eq_indiscrete_of_card_parts_eq_one {S : Finset α} (hS : S.Nonempty)
    {P : Finpartition S} (h1 : P.parts.card = 1) : P = Finpartition.indiscrete hS.ne_empty := by
  obtain ⟨B, hB⟩ := Finset.card_eq_one.mp h1
  have hBS : B = S := by have := P.sup_parts; rw [hB] at this; simpa using this
  ext I; simp [hB, hBS]

private lemma finpartition_singleton_eq (a : α) (P : Finpartition ({a} : Finset α)) :
    P = Finpartition.indiscrete (Finset.singleton_nonempty a).ne_empty :=
  eq_indiscrete_of_card_parts_eq_one ⟨a, Finset.mem_singleton_self a⟩ (by
    have h1 := P.card_parts_le_card
    have h2 := Finset.one_le_card.mpr (P.parts_nonempty (Finset.singleton_nonempty a).ne_empty)
    simp at h1; omega)

private lemma eq_indiscrete_of_mem {S : Finset α} (hS : S ≠ ⊥) {P : Finpartition S}
    (h : S ∈ P.parts) : P = Finpartition.indiscrete hS := by
  ext J; simp only [Finpartition.indiscrete_parts, Finset.mem_singleton]
  exact ⟨fun hJ ↦ by_contra fun hne ↦ (P.nonempty_of_mem_parts hJ).ne_empty
    (disjoint_self.mp ((P.disjoint hJ h hne).mono_right (P.le hJ))), fun hJ ↦ hJ ▸ h⟩

private def finpartitionInsertEquiv {S : Finset α} {a : α} (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.val) where
  toFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
     P.ofSubset (Finset.erase_subset (P.part a) P.parts) (by
       ext x; simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
       exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦ ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
           (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
           fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
         fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦ ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
           P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x := x.2.extend (Finset.insert_nonempty a x.1.val).ne_empty
    (Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
    (by ext z; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha)
            fun hzK ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.property hzK)).2),
          fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.val <;> tauto⟩)
  left_inv P := by ext I; simp [Finset.insert_erase (P.mem_part_self.mpr ha),
    Finset.insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (Finset.insert_nonempty a x.1.val).ne_empty _ _
    have haK : a ∉ x.1.val := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.property h)).1 rfl
    have hPa : P.part a = insert a x.1.val := P.eq_of_mem_parts (P.part_mem.mpr ha)
      (Finset.mem_insert_self _ _) (P.mem_part_self.mpr ha) (Finset.mem_insert_self a x.1.val)
    have hKval : (P.part a).erase a = x.1.val := by rw [hPa, Finset.erase_insert haK]
    have hnot : insert a x.1.val ∉ x.2.parts := fun h ↦ (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (x.2.le h (Finset.mem_insert_self a x.1.val))).1).1 rfl
    exact Sigma.ext (Subtype.ext hKval) (finpartition_heq
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.val; rw [hKval])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact Finset.erase_insert hnot))

@[simp, grind =] theorem setCumulant_empty (ψ : Finset α → ℝ) :
    setCumulant (∅ : Finset α) ψ = 1 := by
  rw [setCumulant_eq_sum_finpartition, show (Finset.univ : Finset (Finpartition (∅ : Finset α))) =
    {Finpartition.empty _} by ext P; simp [finpartition_empty_eq P]]; simp

@[simp, grind =] theorem setCumulant_singleton (a : α) (ψ : Finset α → ℝ) :
    setCumulant ({a} : Finset α) ψ = ψ {a} := by
  rw [setCumulant_eq_sum_finpartition, show (Finset.univ : Finset (Finpartition ({a} : Finset α))) =
    {Finpartition.indiscrete (Finset.singleton_nonempty a).ne_empty}
    by ext P; simp [finpartition_singleton_eq a P]]; simp

/-- The set cumulant of a two-element set `{a, b}` (`a ≠ b`) is `ψ {a, b} - ψ {a} * ψ {b}`. -/
theorem setCumulant_pair {a b : α} (hab : a ≠ b) (ψ : Finset α → ℝ) :
    setCumulant ({a, b} : Finset α) ψ = ψ {a, b} - ψ {a} * ψ {b} := by
  rw [setCumulant_eq_sum_finpartition]
  let P₁ : Finpartition ({a, b} : Finset α) :=
    Finpartition.indiscrete (Finset.insert_nonempty a _).ne_empty
  let P₂ : Finpartition ({a, b} : Finset α) := ⊥
  have hcard2 : P₂.parts.card = 2 := by rw [Finpartition.card_bot, Finset.card_pair hab]
  have hne : P₁ ≠ P₂ := fun h ↦ by
    have := congrArg (fun P : Finpartition ({a, b} : Finset α) ↦ P.parts.card) h
    rw [Finpartition.indiscrete_parts, Finset.card_singleton, hcard2] at this; omega
  have huniv : (Finset.univ : Finset (Finpartition ({a, b} : Finset α))) = {P₁, P₂} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hle := P.card_parts_le_card; rw [Finset.card_pair hab] at hle
    have hge := Finset.one_le_card.mpr (P.parts_nonempty (Finset.insert_nonempty a {b}).ne_empty)
    rcases (by omega : P.parts.card = 1 ∨ P.parts.card = 2) with h1 | h2
    · exact Or.inl (eq_indiscrete_of_card_parts_eq_one ⟨a, Finset.mem_insert_self a {b}⟩ h1)
    · refine Or.inr (Finpartition.ext (Finset.eq_of_subset_of_card_le (fun I hI ↦ ?_) (by omega)))
      have hI1 : I.card = 1 := by
        have hI2 : I.card ≤ 2 := by simpa [Finset.card_pair hab] using Finset.card_le_card (P.le hI)
        have hIne2 : I.card ≠ 2 := fun heq ↦ by
          have := eq_indiscrete_of_mem (Finset.insert_nonempty a {b}).ne_empty
            ((Finset.eq_of_subset_of_card_le (P.le hI) (by rw [Finset.card_pair hab, heq])) ▸ hI)
          rw [this] at h2; simp at h2
        have := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hI); omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hI1
      exact Finpartition.mem_bot_iff.mpr ⟨x, P.le hI (Finset.mem_singleton_self x), rfl⟩
  rw [huniv, Finset.sum_pair hne, hcard2]
  simp only [P₁, P₂, Finpartition.indiscrete_parts, Finset.card_singleton, Finset.prod_singleton,
    Finpartition.parts_bot, Finset.prod_map, Finset.prod_pair hab]; norm_num; ring

/-- Congruence for `setCumulant`: only values of `ψ` on nonempty subsets of `S` matter. -/
theorem setCumulant_congr {S : Finset α} {ψ₁ ψ₂ : Finset α → ℝ}
    (h : ∀ I ⊆ S, I.Nonempty → ψ₁ I = ψ₂ I) : setCumulant S ψ₁ = setCumulant S ψ₂ :=
  Finset.sum_congr rfl fun c _ ↦ congrArg _ (extSetFun_congr fun I hI ↦
    h I (c.subset_of_mem_parts hI) (c.nonempty_of_mem_parts hI))

/-- Functoriality of `setCumulant` under an injective embedding `e : α ↪ β`. -/
theorem setCumulant_map {β : Type*} [DecidableEq β] (e : α ↪ β) (S : Finset α)
    (ψ : Finset β → ℝ) : setCumulant (S.map e) ψ = setCumulant S (fun I ↦ ψ (I.map e)) := by
  rw [setCumulant_eq_sum_finpartition, setCumulant_eq_sum_finpartition]
  let mapPart (P : Finpartition S) : Finpartition (S.map e) :=
    { parts := P.parts.image (Finset.map e)
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
        obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.mp hB
        exact (Finset.disjoint_map e).mpr (P.disjoint hI hJ fun h ↦ hAB (congrArg _ h))
      sup_parts := by
        rw [Finset.sup_image, Function.id_comp]
        exact P.sup_parts_apply Finset.map_union (Finset.map_empty e)
      bot_notMem := by simp [Finset.bot_eq_empty, P.empty_notMem_parts] }
  have hbij : Function.Bijective mapPart := by
    refine ⟨fun P Q hPQ ↦ Finpartition.ext (Finset.ext fun I ↦ by
      simpa [mapPart, (Finset.map_injective e).eq_iff] using
        Finset.ext_iff.mp (congrArg Finpartition.parts hPQ) (I.map e)), fun Q ↦ ?_⟩
    have hpre {J} (hJ : J ∈ Q.parts) : (J.preimage e e.injective.injOn).map e = J := by
      ext y; simp only [Finset.mem_map, Finset.mem_preimage]
      exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hy ↦
        let ⟨x, _, hx⟩ := Finset.mem_map.mp (Q.le hJ hy); ⟨x, hx ▸ hy, hx⟩⟩
    refine ⟨{ parts := Q.parts.image (fun J ↦ J.preimage e e.injective.injOn)
              supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hAB ↦ by
                obtain ⟨J₁, h₁, rfl⟩ := Finset.mem_image.mp hA
                obtain ⟨J₂, h₂, rfl⟩ := Finset.mem_image.mp hB
                exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ Finset.disjoint_left.mp
                  (Q.disjoint h₁ h₂ fun h ↦ hAB (by rw [h]))
                  (Finset.mem_preimage.mp hx₁) (Finset.mem_preimage.mp hx₂)
              sup_parts := by
                rw [Finset.sup_image, Function.id_comp]
                exact (Q.sup_parts_apply (fun _ _ ↦ Finset.preimage_union e.injective.injOn)
                  Finset.preimage_empty).trans (Finset.preimage_map e S)
              bot_notMem := by
                simp only [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨J, hJ, hemp⟩
                exact Q.empty_notMem_parts
                  ((by rw [← hpre hJ, hemp, Finset.map_empty] : J = ∅) ▸ hJ) },
      by ext J; simp only [mapPart, Finset.mem_image]
         exact ⟨fun ⟨_, ⟨J', hJ', rfl⟩, h⟩ ↦ h ▸ (hpre hJ').symm ▸ hJ',
           fun hJ ↦ ⟨J.preimage e e.injective.injOn, ⟨J, hJ, rfl⟩, hpre hJ⟩⟩⟩
  refine (Fintype.sum_bijective mapPart hbij _ _ fun P ↦ ?_).symm
  rw [show (mapPart P).parts.card = P.parts.card from
    Finset.card_image_of_injective _ (Finset.map_injective e),
    Finset.prod_image (fun _ _ _ _ h ↦ Finset.map_injective e h)]

end CyclicFinpartition

/-! ### 2. Speed Conditioning and the Björklund–Gorodnik Split–Merge Involution -/

section SplitMerge

variable {α : Type u} [DecidableEq α]

/-- Speed conditioning of `ψ` along a partition `Q : Finpartition S`. -/
def condSetFun {S : Finset α} (Q : Finpartition S) (ψ : Finset α → ℝ) (I : Finset α) : ℝ :=
  ∏ J ∈ Q.parts, ψ (I ∩ J)

/-- Unfolding equation for `condSetFun`. -/
theorem condSetFun_def {S : Finset α} (Q : Finpartition S) (ψ : Finset α → ℝ) (I : Finset α) :
    condSetFun Q ψ I = ∏ J ∈ Q.parts, ψ (I ∩ J) := by rfl

@[simp, grind =] theorem condSetFun_empty {S : Finset α} (Q : Finpartition S) {ψ : Finset α → ℝ}
    (hψ : ψ ∅ = 1) : condSetFun Q ψ ∅ = 1 := by simp [condSetFun_def, hψ]

/-- Congruence for `condSetFun`. -/
theorem condSetFun_congr {S : Finset α} (Q : Finpartition S) {ψ₁ ψ₂ : Finset α → ℝ} {I : Finset α}
    (h : ∀ J ∈ Q.parts, ψ₁ (I ∩ J) = ψ₂ (I ∩ J)) : condSetFun Q ψ₁ I = condSetFun Q ψ₂ I :=
  Finset.prod_congr rfl h

/-- Factorization of `condSetFun Q ψ` across `J₀ ⊔ (S \ J₀)` when `ψ ∅ = 1`. -/
theorem condSetFun_union_of_subset {S : Finset α} (Q : Finpartition S) {J₀ : Finset α}
    (hJ₀ : J₀ ∈ Q.parts) {ψ : Finset α → ℝ} (hψ : ψ ∅ = 1)
    {I K : Finset α} (hI : I ⊆ J₀) (hK : K ⊆ S \ J₀) :
    condSetFun Q ψ (I ∪ K) = condSetFun Q ψ I * condSetFun Q ψ K := by
  rw [condSetFun_def, condSetFun_def, condSetFun_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun J hJ ↦ ?_
  by_cases hJJ₀ : J = J₀
  · subst hJJ₀; have hKJ : Disjoint K J := Finset.disjoint_of_subset_left hK Finset.sdiff_disjoint
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hKJ,
      Finset.union_empty, hψ, mul_one]
  · have hIJ : Disjoint I J := (Q.disjoint hJ₀ hJ (Ne.symm hJJ₀)).mono_left hI
    rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hIJ,
      Finset.empty_union, hψ, one_mul]

private def splitMergeRaw (M N : Finset α) : List (Finset α) → List (Finset α)
  | [] => []
  | B :: rest =>
    if Disjoint B N then
      match rest with
      | C :: tail => if Disjoint C M then (B ∪ C) :: tail else B :: splitMergeRaw M N (C :: tail)
      | [] => [B]
    else (B ∩ M) :: (B ∩ N) :: rest

private structure ValidSM (M N : Finset α) (l : List (Finset α)) : Prop where
  sub : ∀ B ∈ l, B ⊆ M ∪ N
  ne : ∀ B ∈ l, B.Nonempty
  disj : l.Pairwise Disjoint
  headM : ∀ B, l.head? = some B → ¬ Disjoint B M
  hasN : ∃ B ∈ l, ¬ Disjoint B N

private lemma splitMergeRaw_spec {M N : Finset α} (hMN : Disjoint M N) :
    ∀ l : List (Finset α), ValidSM M N l →
      let l' := splitMergeRaw M N l
      ValidSM M N l' ∧ l'.toFinset.sup id = l.toFinset.sup id ∧ splitMergeRaw M N l' = l ∧
      l'.length + 1 ≡ l.length [MOD 2] ∧
      (∀ B, l.head? = some B → ∀ B', l'.head? = some B' → B ∩ M ⊆ B') ∧
      (∀ g : Finset α → ℝ, (∀ I ⊆ M, ∀ J ⊆ N, g (I ∪ J) = g I * g J) →
        (l'.map g).prod = (l.map g).prod)
  | [], hv => absurd hv.hasN (by simp)
  | B :: rest, hv => by
    have hBsub := hv.sub B List.mem_cons_self; have hBne := hv.ne B List.mem_cons_self
    obtain ⟨hBdisj, hrest_disj⟩ := List.pairwise_cons.mp hv.disj; have hBhead := hv.headM B rfl
    by_cases hBN : Disjoint B N
    · have hBM : B ⊆ M := fun x hx ↦
        (Finset.mem_union.mp (hBsub hx)).resolve_right (Finset.disjoint_left.mp hBN hx)
      cases rest with
      | nil => exfalso; obtain ⟨X, hX, hXN⟩ := hv.hasN; exact hXN ((List.mem_singleton.mp hX) ▸ hBN)
      | cons C tail =>
        have hCsub := hv.sub C (by simp); have hCne := hv.ne C (by simp)
        obtain ⟨hCdisj, htail_disj⟩ := List.pairwise_cons.mp hrest_disj
        by_cases hCM : Disjoint C M
        · have hCN : C ⊆ N := fun x hx ↦
            (Finset.mem_union.mp (hCsub hx)).resolve_left (Finset.disjoint_left.mp hCM hx)
          have hBC_M : (B ∪ C) ∩ M = B := by
            simp [Finset.union_inter_distrib_right, hBM, Finset.disjoint_iff_inter_eq_empty.mp hCM]
          have hBC_N : (B ∪ C) ∩ N = C := by
            simp [Finset.union_inter_distrib_right, hCN, Finset.disjoint_iff_inter_eq_empty.mp hBN]
          have hBC_nN : ¬ Disjoint (B ∪ C) N := fun h ↦ hCne.ne_empty
            ((Finset.inter_eq_left.mpr hCN).symm.trans
              (Finset.disjoint_iff_inter_eq_empty.mp (h.mono_left Finset.subset_union_right)))
          dsimp only; rw [show splitMergeRaw M N (B :: C :: tail) = (B ∪ C) :: tail by
            simp [splitMergeRaw, hBN, hCM]]
          refine ⟨⟨List.forall_mem_cons.mpr ⟨Finset.union_subset hBsub hCsub,
                fun X hX ↦ hv.sub X (by simp [hX])⟩,
              List.forall_mem_cons.mpr ⟨hBne.mono Finset.subset_union_left,
                fun X hX ↦ hv.ne X (by simp [hX])⟩,
              List.pairwise_cons.mpr ⟨fun X hX ↦ Finset.disjoint_union_left.mpr
                ⟨hBdisj X (by simp [hX]), hCdisj X hX⟩, htail_disj⟩,
              by rintro _ ⟨⟩ hd; exact hBhead (hd.mono_left Finset.subset_union_left),
              ⟨B ∪ C, List.mem_cons_self, hBC_nN⟩⟩,
            by simp only [List.toFinset_cons, Finset.sup_insert, id_eq]; exact sup_assoc _ _ _,
            by unfold splitMergeRaw; simp [hBC_nN, hBC_M, hBC_N], by simp [Nat.ModEq],
            by rintro _ ⟨⟩ _ ⟨⟩; exact Finset.inter_subset_left.trans Finset.subset_union_left,
            fun g hg ↦ by simp [hg B hBM C hCN, mul_assoc]⟩
        · have hv_r : ValidSM M N (C :: tail) :=
            ⟨fun X hX ↦ hv.sub X (by simp [hX]), fun X hX ↦ hv.ne X (by simp [hX]), hrest_disj,
             by rintro _ ⟨⟩; exact hCM,
             by obtain ⟨X, hX, hXN⟩ := hv.hasN
                exact ⟨X, (List.mem_cons.mp hX).resolve_left (fun h ↦ hXN (h ▸ hBN)), hXN⟩⟩
          obtain ⟨hv', hsup', hinv', hlen', _, hprod'⟩ := splitMergeRaw_spec hMN (C :: tail) hv_r
          dsimp only; rw [show splitMergeRaw M N (B :: C :: tail) =
            B :: splitMergeRaw M N (C :: tail) by simp [splitMergeRaw, hBN, hCM]]
          have hBdisj' : ∀ X ∈ splitMergeRaw M N (C :: tail), Disjoint B X := fun X hX ↦
            (hsup' ▸ Finset.disjoint_sup_right.mpr fun Y hY ↦
              hBdisj Y (List.mem_toFinset.mp hY)).mono_right
              (Finset.le_sup (f := id) (List.mem_toFinset.mpr hX))
          refine ⟨⟨List.forall_mem_cons.mpr ⟨hBsub, hv'.sub⟩,
              List.forall_mem_cons.mpr ⟨hBne, hv'.ne⟩,
              List.pairwise_cons.mpr ⟨hBdisj', hv'.disj⟩, by rintro _ ⟨⟩; exact hBhead,
              by obtain ⟨X, hX, hXN⟩ := hv'.hasN; exact ⟨X, List.mem_cons_of_mem B hX, hXN⟩⟩,
            by simp [hsup'],
            by cases hsp : splitMergeRaw M N (C :: tail) with
               | nil => exfalso; obtain ⟨X, hX, _⟩ := hv'.hasN; simp [hsp] at hX
               | cons C' tail' =>
                 have hC'M : ¬ Disjoint C' M := hv'.headM C' (by simp [hsp])
                 simp only [splitMergeRaw, hBN, ↓reduceIte, hC'M]; rw [← hsp, hinv'],
            by simpa [Nat.ModEq, Nat.add_assoc] using hlen'.add_right 1,
            by rintro _ ⟨⟩ _ ⟨⟩; exact Finset.inter_subset_left,
            fun g hg ↦ by simp [hprod' g hg]⟩
    · have hBM_ne : (B ∩ M).Nonempty :=
        let ⟨x, hx, hm⟩ := Finset.not_disjoint_iff.mp hBhead; ⟨x, Finset.mem_inter.mpr ⟨hx, hm⟩⟩
      have hBN_ne : (B ∩ N).Nonempty :=
        let ⟨x, hx, hn⟩ := Finset.not_disjoint_iff.mp hBN; ⟨x, Finset.mem_inter.mpr ⟨hx, hn⟩⟩
      have hBun : (B ∩ M) ∪ (B ∩ N) = B := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hBsub]
      dsimp only; rw [show splitMergeRaw M N (B :: rest) = (B ∩ M) :: (B ∩ N) :: rest by
        unfold splitMergeRaw; simp [hBN]]
      refine ⟨⟨List.forall_mem_cons.mpr ⟨Finset.inter_subset_left.trans hBsub,
                List.forall_mem_cons.mpr ⟨Finset.inter_subset_left.trans hBsub,
                  fun X hX ↦ hv.sub X (by simp [hX])⟩⟩,
              List.forall_mem_cons.mpr ⟨hBM_ne, List.forall_mem_cons.mpr ⟨hBN_ne,
                fun X hX ↦ hv.ne X (by simp [hX])⟩⟩,
              List.pairwise_cons.mpr ⟨List.forall_mem_cons.mpr
                  ⟨hMN.mono Finset.inter_subset_right Finset.inter_subset_right,
                   fun X hX ↦ (hBdisj X hX).mono_left Finset.inter_subset_left⟩,
                List.pairwise_cons.mpr ⟨fun X hX ↦ (hBdisj X hX).mono_left Finset.inter_subset_left,
                  hrest_disj⟩⟩,
              by rintro _ ⟨⟩ hd; exact hBM_ne.ne_empty (by
                simpa [Finset.inter_assoc] using Finset.disjoint_iff_inter_eq_empty.mp hd),
              ⟨B ∩ N, by simp, fun hd ↦ hBN_ne.ne_empty (by
                simpa [Finset.inter_assoc] using Finset.disjoint_iff_inter_eq_empty.mp hd)⟩⟩,
        by simp only [List.toFinset_cons, Finset.sup_insert, id_eq, ← sup_assoc]
           exact congrArg (· ⊔ _) hBun,
        by simp [splitMergeRaw, hMN.mono_left Finset.inter_subset_right,
          hMN.symm.mono_left Finset.inter_subset_right, hBun], by simp [Nat.ModEq]; omega,
        by rintro _ ⟨⟩ _ ⟨⟩; exact Subset.rfl,
        fun g hg ↦ by simp only [List.map_cons, List.prod_cons, ← mul_assoc,
          ← hg (B ∩ M) Finset.inter_subset_right (B ∩ N) Finset.inter_subset_right, hBun]⟩

private lemma validSM_anchored {S M N : Finset α} (hS : M ∪ N = S) (hN : N.Nonempty)
    {y₀ : α} (hy₀M : y₀ ∈ M) (c : CyclicFinpartition S) :
    ValidSM M N (CyclicFinpartition.anchoredList (hS ▸ Finset.mem_union_left N hy₀M) c) := by
  have hy₀S : y₀ ∈ S := hS ▸ Finset.mem_union_left N hy₀M
  have hs := CyclicFinpartition.anchoredList_spec hy₀S c
  have hmem {X} (hX : X ∈ CyclicFinpartition.anchoredList hy₀S c) : X ∈ c.toFinpartition.parts := by
    rwa [← CyclicFinpartition.parts_eq, ← hs.2.2.2.1, List.mem_toFinset]
  obtain ⟨z, hzN⟩ := hN; have hzS : z ∈ S := hS ▸ Finset.mem_union_right M hzN
  exact ⟨fun B hB ↦ hS.symm ▸ c.toFinpartition.le (hmem hB),
    fun B hB ↦ c.toFinpartition.nonempty_of_mem_parts (hmem hB),
    hs.2.2.1.imp_of_mem fun hA hB hne ↦ c.toFinpartition.disjoint (hmem hA) (hmem hB) hne,
    fun B hB ↦ Finset.not_disjoint_iff.mpr ⟨y₀, (Option.some.inj (hB.symm.trans hs.2.1)) ▸
      c.toFinpartition.mem_part_self.mpr hy₀S, hy₀M⟩,
    ⟨c.toFinpartition.part z,
     List.mem_toFinset.mp (hs.2.2.2.1.symm ▸ c.toFinpartition.part_mem.mpr hzS),
     Finset.not_disjoint_iff.mpr ⟨z, c.toFinpartition.mem_part_self.mpr hzS, hzN⟩⟩⟩

section SplitMergeInv

variable {S M N : Finset α} (hdisj : Disjoint M N) (hS : M ∪ N = S) (hN : N.Nonempty)
  {y₀ : α} (hy₀M : y₀ ∈ M)

private noncomputable def splitMergeFun (c : CyclicFinpartition S) : CyclicFinpartition S :=
  have hy₀S : y₀ ∈ S := hS ▸ Finset.mem_union_left N hy₀M
  have hspec := splitMergeRaw_spec hdisj _ (validSM_anchored hS hN hy₀M c)
  ⟨{ parts := (splitMergeRaw M N (CyclicFinpartition.anchoredList hy₀S c)).toFinset
     supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ hA _ hB hne ↦
       hspec.1.disj.forall (List.mem_toFinset.mp hA) (List.mem_toFinset.mp hB) hne
     sup_parts := by rw [hspec.2.1, (CyclicFinpartition.anchoredList_spec hy₀S c).2.2.2.1]
                     exact c.toFinpartition.sup_parts
     bot_notMem := fun h ↦ (hspec.1.ne ∅ (List.mem_toFinset.mp h)).ne_empty rfl },
   ↑(splitMergeRaw M N (CyclicFinpartition.anchoredList hy₀S c)),
   Cycle.nodup_coe_iff.mpr (hspec.1.disj.imp_of_mem fun {a b} hA _ (hD : Disjoint a b) hEq ↦
     (hspec.1.ne a hA).ne_empty (disjoint_self.mp (hEq ▸ hD))),
   Cycle.coe_toFinset _⟩

private lemma anchoredList_splitMergeFun (c : CyclicFinpartition S) :
    CyclicFinpartition.anchoredList (hS ▸ Finset.mem_union_left N hy₀M)
        (splitMergeFun hdisj hS hN hy₀M c) =
      splitMergeRaw M N
        (CyclicFinpartition.anchoredList (hS ▸ Finset.mem_union_left N hy₀M) c) := by
  have hy₀S : y₀ ∈ S := hS ▸ Finset.mem_union_left N hy₀M
  have hspec := splitMergeRaw_spec hdisj _ (validSM_anchored hS hN hy₀M c)
  refine CyclicFinpartition.anchoredList_eq_of_coe_head? hy₀S _ rfl ?_
  cases hsp : splitMergeRaw M N (CyclicFinpartition.anchoredList hy₀S c) with
  | nil => exfalso; obtain ⟨X, hX, _⟩ := hspec.1.hasN; simp [hsp] at hX
  | cons B' tail' =>
    have hy₀B' : y₀ ∈ B' := hspec.2.2.2.2.1 _ (CyclicFinpartition.anchoredList_spec hy₀S c).2.1 _
      (by simp [hsp]) (Finset.mem_inter.mpr ⟨c.toFinpartition.mem_part_self.mpr hy₀S, hy₀M⟩)
    set c' := splitMergeFun hdisj hS hN hy₀M c
    have hB'mem : B' ∈ c'.toFinpartition.parts := by
      rw [← c'.toFinset_eq]; change B' ∈ (↑(splitMergeRaw M N _) : Cycle _).toFinset
      rw [Cycle.coe_toFinset, hsp]; simp
    simp [c'.toFinpartition.eq_of_mem_parts hB'mem (c'.toFinpartition.part_mem.mpr hy₀S) hy₀B'
      (c'.toFinpartition.mem_part_self.mpr hy₀S)]

/-- **Björklund–Gorodnik split–merge involution** on `CyclicFinpartition S` for a nontrivial
bipartition `S = M ∪ N` with anchor `y₀ ∈ M`. -/
noncomputable def splitMergeInvolution : Equiv.Perm (CyclicFinpartition S) :=
  have hinv : Function.Involutive (splitMergeFun hdisj hS hN hy₀M) := fun c ↦
    CyclicFinpartition.anchoredList_injective (hS ▸ Finset.mem_union_left N hy₀M) (by
      rw [anchoredList_splitMergeFun, anchoredList_splitMergeFun]
      exact (splitMergeRaw_spec hdisj _ (validSM_anchored hS hN hy₀M c)).2.2.1)
  ⟨splitMergeFun hdisj hS hN hy₀M, splitMergeFun hdisj hS hN hy₀M, hinv, hinv⟩

/-- The Björklund–Gorodnik split–merge map is an involution. -/
theorem splitMergeInvolution_involutive :
    Function.Involutive (splitMergeInvolution hdisj hS hN hy₀M) :=
  (splitMergeInvolution hdisj hS hN hy₀M).left_inv

/-- The split–merge involution flips block-count parity: `(τ c).card + 1 ≡ c.card [MOD 2]`. -/
theorem splitMergeInvolution_card_modEq (c : CyclicFinpartition S) :
    (splitMergeInvolution hdisj hS hN hy₀M c).card + 1 ≡ c.card [MOD 2] := by
  have hy₀S : y₀ ∈ S := hS ▸ Finset.mem_union_left N hy₀M
  rw [← (CyclicFinpartition.anchoredList_spec hy₀S _).2.2.2.2,
    ← (CyclicFinpartition.anchoredList_spec hy₀S c).2.2.2.2]
  change (CyclicFinpartition.anchoredList hy₀S
    (splitMergeFun hdisj hS hN hy₀M c)).length + 1 ≡ _ [MOD 2]
  rw [anchoredList_splitMergeFun]
  exact (splitMergeRaw_spec hdisj _ (validSM_anchored hS hN hy₀M c)).2.2.2.1

/-- Sign reversal under the split–merge involution. -/
theorem splitMergeInvolution_neg_one_pow (c : CyclicFinpartition S) :
    (-1 : ℝ) ^ ((splitMergeInvolution hdisj hS hN hy₀M c).card - 1) =
      -((-1 : ℝ) ^ (c.card - 1)) := by
  have hS_ne : S.Nonempty := ⟨y₀, hS ▸ Finset.mem_union_left N hy₀M⟩
  have hc1 := c.card_pos_of_nonempty hS_ne
  have hτ1 := (splitMergeInvolution hdisj hS hN hy₀M c).card_pos_of_nonempty hS_ne
  have hmod := splitMergeInvolution_card_modEq hdisj hS hN hy₀M c
  rcases Nat.even_or_odd (c.card - 1) with he | ho
  · rw [he.neg_one_pow, (Nat.odd_iff.mpr (by
      simp only [Nat.ModEq] at hmod; rw [Nat.even_iff] at he; omega)).neg_one_pow]
  · rw [ho.neg_one_pow, (Nat.even_iff.mpr (by
      simp only [Nat.ModEq] at hmod; rw [Nat.odd_iff] at ho; omega)).neg_one_pow, neg_neg]

/-- Invariance of `extSetFun g` under `splitMergeInvolution` whenever `g` factorizes across
`M ⊔ N`. -/
theorem extSetFun_splitMergeInvolution {g : Finset α → ℝ}
    (hg : ∀ I ⊆ M, ∀ J ⊆ N, g (I ∪ J) = g I * g J) (c : CyclicFinpartition S) :
    extSetFun g (splitMergeInvolution hdisj hS hN hy₀M c) = extSetFun g c := by
  have hy₀S : y₀ ∈ S := hS ▸ Finset.mem_union_left N hy₀M
  have hprod (d : CyclicFinpartition S) :
      extSetFun g d = ((CyclicFinpartition.anchoredList hy₀S d).map g).prod := by
    have hs := CyclicFinpartition.anchoredList_spec hy₀S d
    rw [extSetFun_def, ← hs.2.2.2.1, List.prod_toFinset _ hs.2.2.1]
  rw [hprod, hprod]; change ((CyclicFinpartition.anchoredList hy₀S
    (splitMergeFun hdisj hS hN hy₀M c)).map g).prod = _
  rw [anchoredList_splitMergeFun]
  exact (splitMergeRaw_spec hdisj _ (validSM_anchored hS hN hy₀M c)).2.2.2.2.2 g hg

end SplitMergeInv

/-- **Björklund–Gorodnik vanishing theorem**: if `g` factorizes across a nontrivial bipartition
`S = M ∪ N`, then `setCumulant S g = 0`. -/
theorem setCumulant_eq_zero_of_mul_disjoint {S M N : Finset α} (hdisj : Disjoint M N)
    (hM : M.Nonempty) (hN : N.Nonempty) (hS : M ∪ N = S)
    {g : Finset α → ℝ} (hg : ∀ I ⊆ M, ∀ J ⊆ N, g (I ∪ J) = g I * g J) :
    setCumulant S g = 0 := by
  obtain ⟨y₀, hy₀M⟩ := hM; let τ := splitMergeInvolution hdisj hS hN hy₀M
  have hneg : setCumulant S g = -setCumulant S g := by
    rw [setCumulant_def]; conv_lhs => rw [← Equiv.sum_comp τ]
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun c _ ↦ by
      rw [splitMergeInvolution_neg_one_pow hdisj hS hN hy₀M c,
        extSetFun_splitMergeInvolution hdisj hS hN hy₀M hg c, neg_mul]
  linarith

/-- **Speed's vanishing theorem**: for `2 ≤ Q.parts.card` and `ψ ∅ = 1`,
`setCumulant S (condSetFun Q ψ) = 0`. -/
theorem setCumulant_condSetFun_eq_zero {S : Finset α} (Q : Finpartition S) (hQ : 2 ≤ Q.parts.card)
    {ψ : Finset α → ℝ} (hψ : ψ ∅ = 1) : setCumulant S (condSetFun Q ψ) = 0 := by
  obtain ⟨J₀, hJ₀, J₁, hJ₁, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.parts.card)
  exact setCumulant_eq_zero_of_mul_disjoint Finset.disjoint_sdiff (Q.nonempty_of_mem_parts hJ₀)
    ((Q.nonempty_of_mem_parts hJ₁).mono
      (Finset.subset_sdiff.mpr ⟨Q.le hJ₁, Q.disjoint hJ₁ hJ₀ hne.symm⟩))
    (Finset.union_sdiff_of_subset (Q.le hJ₀))
    fun _ hI _ hK ↦ condSetFun_union_of_subset Q hJ₀ hψ hI hK

/-- **Cumulant–conditioning difference bound**. -/
theorem abs_setCumulant_le_sum_abs_sub {S : Finset α} (Q : Finpartition S) (hQ : 2 ≤ Q.parts.card)
    {ψ : Finset α → ℝ} (hψ : ψ ∅ = 1) :
    |setCumulant S ψ| ≤ ∑ c : CyclicFinpartition S,
      |extSetFun ψ c - extSetFun (condSetFun Q ψ) c| := by
  rw [show setCumulant S ψ = ∑ c : CyclicFinpartition S,
      (-1 : ℝ) ^ (c.card - 1) * (extSetFun ψ c - extSetFun (condSetFun Q ψ) c) by
    rw [← sub_zero (setCumulant S ψ), ← setCumulant_condSetFun_eq_zero Q hQ hψ,
      setCumulant_def, setCumulant_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring]
  exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun c _ ↦ by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul])

/-- Uniform bound corollary of `abs_setCumulant_le_sum_abs_sub`. -/
theorem abs_setCumulant_le_card_mul_sup {S : Finset α} (Q : Finpartition S) (hQ : 2 ≤ Q.parts.card)
    {ψ : Finset α → ℝ} (hψ : ψ ∅ = 1) {B : ℝ}
    (hB : ∀ c : CyclicFinpartition S, |extSetFun ψ c - extSetFun (condSetFun Q ψ) c| ≤ B) :
    |setCumulant S ψ| ≤ (Fintype.card (CyclicFinpartition S) : ℝ) * B :=
  (abs_setCumulant_le_sum_abs_sub Q hQ hψ).trans <| (Finset.sum_le_sum fun c _ ↦ hB c).trans_eq <|
    by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end SplitMerge

/-! ### 3. Partition-Lattice Möbius Inversion and Moment–Cumulant Formula -/

section MobiusInversion

variable {α : Type u} [DecidableEq α]

/-- **Combinatorial Möbius-weight sum identity** (singleton/empty case). -/
theorem sum_finpartition_prod_neg_one_pow_factorial_eq_one (S : Finset α) (hS : S.card ≤ 1) :
    ∑ P : Finpartition S, ∏ I ∈ P.parts,
      ((-1 : ℝ) ^ (I.card - 1) * ((I.card - 1).factorial : ℝ)) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hS with h0 | h1
  · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
    rw [show (Finset.univ : Finset (Finpartition (∅ : Finset α))) = {Finpartition.empty _}
      by ext P; simp [finpartition_empty_eq P]]; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    rw [show (Finset.univ : Finset (Finpartition ({a} : Finset α))) =
      {Finpartition.indiscrete (Finset.singleton_nonempty a).ne_empty}
      by ext P; simp [finpartition_singleton_eq a P]]; simp

/-- **Combinatorial Möbius-weight vanishing identity** (`2 ≤ S.card`). -/
theorem sum_finpartition_prod_neg_one_pow_factorial_eq_zero (S : Finset α) (hS : 2 ≤ S.card) :
    ∑ P : Finpartition S, ∏ I ∈ P.parts,
      ((-1 : ℝ) ^ (I.card - 1) * ((I.card - 1).factorial : ℝ)) = 0 := by
  let w : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [← Equiv.sum_comp (finpartitionInsertEquiv ha).symm, Fintype.sum_sigma]
    set T := S.erase a; have hTcard : T.card = n - 1 := by rw [Finset.card_erase_of_mem ha, hn]
    have hterm (K : T.powerset) :
        ∑ Q : Finpartition (T \ K.val), ∏ I ∈ ((finpartitionInsertEquiv ha).symm ⟨K, Q⟩).parts,
            w I.card = if (T \ K.val).card ≤ 1 then w (K.val.card + 1) else 0 := by
      have haK : a ∉ K.val := fun h ↦
        (Finset.mem_erase.mp (Finset.mem_powerset.mp K.property h)).1 rfl
      rw [show (∑ Q : Finpartition (T \ K.val),
            ∏ I ∈ ((finpartitionInsertEquiv ha).symm ⟨K, Q⟩).parts, w I.card) =
          w (K.val.card + 1) * ∑ Q : Finpartition (T \ K.val), ∏ I ∈ Q.parts, w I.card by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun Q _ ↦ ?_
        have hnot : insert a K.val ∉ Q.parts := fun h ↦ (Finset.mem_erase.mp
          (Finset.mem_sdiff.mp (Q.le h (Finset.mem_insert_self a K.val))).1).1 rfl
        change ∏ I ∈ insert (insert a K.val) Q.parts, w I.card = _
        rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem haK]]
      by_cases h1 : (T \ K.val).card ≤ 1
      · rw [ite_eq_left h1, sum_finpartition_prod_neg_one_pow_factorial_eq_one _ h1, mul_one]
      · have hlt := Finset.card_le_card (Finset.sdiff_subset (s := T) (t := K.val))
        rw [ite_eq_right h1, ih (T \ K.val).card (by omega) (T \ K.val) (by omega) rfl, mul_zero]
    have hsplit : T.powerset.filter (fun K ↦ (T \ K).card ≤ 1) =
        T.powersetCard T.card ∪ T.powersetCard (T.card - 1) := by
      ext K; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union,
        Finset.mem_powersetCard]
      exact ⟨fun ⟨hKT, hle⟩ ↦ by
          have := Finset.card_le_card hKT
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKT] at hle
          exact (by omega : K.card = T.card ∨ K.card = T.card - 1).elim
            (fun h ↦ Or.inl ⟨hKT, h⟩) (fun h ↦ Or.inr ⟨hKT, h⟩),
        fun h ↦ h.elim (fun ⟨hKT, hk⟩ ↦ ⟨hKT, by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKT, hk]; omega⟩) fun ⟨hKT, hk⟩ ↦
          ⟨hKT, by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hKT, hk]; omega⟩⟩
    have hpow (m : ℕ) : ∑ K ∈ T.powersetCard m, w (K.card + 1) =
        (T.card.choose m : ℝ) * w (m + 1) := by
      rw [Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2],
        Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
    rw [Finset.sum_congr rfl fun K _ ↦ hterm K, Finset.sum_coe_sort T.powerset
        (fun K ↦ if (T \ K).card ≤ 1 then w (K.card + 1) else 0),
      ← Finset.sum_filter, hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun K h₁ h₂ ↦ by
        have := (Finset.mem_powersetCard.mp h₁).2; have := (Finset.mem_powersetCard.mp h₂).2
        omega), hpow, hpow, Nat.choose_self,
      Nat.choose_symm_of_eq_add (by omega : T.card = (T.card - 1) + 1), Nat.choose_one_right,
      show T.card = (T.card - 1) + 1 by omega]
    simp only [w, Nat.add_sub_cancel, pow_succ, Nat.factorial_succ]; push_cast; ring

private lemma bind_disj {S : Finset α} (P : Finpartition S)
    (R : (I : P.parts) → Finpartition I.val) {I₁ I₂ : P.parts} (hne : I₁ ≠ I₂) :
    Disjoint (R I₁).parts (R I₂).parts :=
  Finset.disjoint_left.mpr fun _ hB₁ hB₂ ↦ ((R I₁).nonempty_of_mem_parts hB₁).ne_empty
    (disjoint_self.mp ((P.disjoint I₁.property I₂.property (Subtype.coe_ne_coe.mpr hne)).mono
      ((R I₁).le hB₁) ((R I₂).le hB₂)))

private def bindFwd {S : Finset α} :
    (P : Finpartition S) × ((I : P.parts) → Finpartition I.val) →
      (Q : Finpartition S) × Finpartition Q.parts := fun ⟨P, R⟩ ↦
  ⟨P.bind (fun I hI ↦ R ⟨I, hI⟩), {
    parts := Finset.univ.image (fun I : P.parts ↦ (R I).parts)
    supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
      obtain ⟨I₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨I₂, _, rfl⟩ := Finset.mem_image.mp h₂
      exact bind_disj P R fun h ↦ hne (by rw [h])
    sup_parts := by
      ext B; simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finpartition.mem_bind]
      exact ⟨fun ⟨_, ⟨⟨I, hI⟩, rfl⟩, hB⟩ ↦ ⟨I, hI, hB⟩, fun ⟨I, hI, hB⟩ ↦ ⟨_, ⟨⟨I, hI⟩, rfl⟩, hB⟩⟩
    bot_notMem := by
      simp only [Finset.bot_eq_empty, Finset.mem_image, Finset.mem_univ, true_and]; rintro ⟨I, hE⟩
      exact ((R I).parts_nonempty (P.nonempty_of_mem_parts I.property).ne_empty).ne_empty hE }⟩

private lemma bindFwd_bijective (S : Finset α) : Function.Bijective (bindFwd (S := S)) := by
  constructor
  · rintro ⟨P₁, R₁⟩ ⟨P₂, R₂⟩ h
    have hT : (bindFwd ⟨P₁, R₁⟩).2.parts = (bindFwd ⟨P₂, R₂⟩).2.parts := congrArg (·.2.parts) h
    have hsub {Pa Pb : Finpartition S} {Ra : (I : Pa.parts) → Finpartition I.val}
        {Rb : (I : Pb.parts) → Finpartition I.val}
        (hEq : (bindFwd ⟨Pa, Ra⟩).2.parts = (bindFwd ⟨Pb, Rb⟩).2.parts) : Pa.parts ⊆ Pb.parts := by
      intro I hI
      have hmem : (Ra ⟨I, hI⟩).parts ∈ (bindFwd ⟨Pb, Rb⟩).2.parts :=
        hEq ▸ Finset.mem_image.mpr ⟨⟨I, hI⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hmem
      have hIJ : I = J.val := by
        change (⟨I, hI⟩ : Pa.parts).val = J.val
        rw [← (Ra ⟨I, hI⟩).sup_parts, ← hJ, (Rb J).sup_parts]
      exact hIJ ▸ J.property
    have hP : P₁ = P₂ := Finpartition.ext (Finset.Subset.antisymm (hsub hT) (hsub hT.symm))
    subst hP; refine Sigma.ext rfl (heq_of_eq (funext fun I ↦ Finpartition.ext ?_))
    have hmem : (R₁ I).parts ∈ (bindFwd ⟨P₁, R₂⟩).2.parts :=
      hT ▸ Finset.mem_image.mpr ⟨I, Finset.mem_univ _, rfl⟩
    obtain ⟨J, _, hJ⟩ := Finset.mem_image.mp hmem
    have hJI : J = I := Subtype.ext (by rw [← (R₂ J).sup_parts, hJ, (R₁ I).sup_parts])
    exact (hJI ▸ hJ).symm
  · rintro ⟨Q, T⟩
    have hdisjC {C₁ C₂} (h₁ : C₁ ∈ T.parts) (h₂ : C₂ ∈ T.parts) (hne : C₁ ≠ C₂) :
        Disjoint (C₁.sup id) (C₂.sup id) := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      obtain ⟨B₁, hB₁, hx₁⟩ := Finset.mem_sup.mp hx₁; obtain ⟨B₂, hB₂, hx₂⟩ := Finset.mem_sup.mp hx₂
      exact Finset.disjoint_left.mp (Q.disjoint (T.le h₁ hB₁) (T.le h₂ hB₂) fun h ↦
        Finset.disjoint_left.mp (T.disjoint h₁ h₂ hne) hB₁ (h ▸ hB₂)) hx₁ hx₂
    have hsup {C₁ C₂} (h₁ : C₁ ∈ T.parts) (h₂ : C₂ ∈ T.parts) (heq : C₁.sup id = C₂.sup id) :
        C₁ = C₂ := by_contra fun hne ↦ by
      obtain ⟨B, hB⟩ := T.nonempty_of_mem_parts h₁
      obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts (T.le h₁ hB)
      exact Finset.disjoint_left.mp (hdisjC h₁ h₂ hne) (Finset.le_sup (f := id) hB hx)
        (heq ▸ Finset.le_sup (f := id) hB hx)
    let P : Finpartition S := {
      parts := T.parts.image (·.sup id)
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr fun _ h₁ _ h₂ hne ↦ by
        obtain ⟨C₁, hC₁, rfl⟩ := Finset.mem_image.mp h₁
        obtain ⟨C₂, hC₂, rfl⟩ := Finset.mem_image.mp h₂
        exact hdisjC hC₁ hC₂ fun hc ↦ hne (congrArg _ hc)
      sup_parts := by
        rw [Finset.sup_image, Function.id_comp, ← Finset.sup_biUnion, ← Finset.sup_eq_biUnion]
        change (T.parts.sup id).sup id = S; rw [T.sup_parts, Q.sup_parts]
      bot_notMem := by
        simp only [Finset.bot_eq_empty, Finset.mem_image]; rintro ⟨C, hC, hemp⟩
        obtain ⟨B, hB⟩ := T.nonempty_of_mem_parts hC
        exact (Q.nonempty_of_mem_parts (T.le hC hB)).ne_empty
          (Finset.subset_empty.mp (hemp ▸ Finset.le_sup (f := id) hB)) }
    let R : (I : P.parts) → Finpartition I.val := fun I ↦
      let h := Finset.mem_image.mp I.property
      Q.ofSubset (T.le h.choose_spec.1) h.choose_spec.2
    have hQ : (bindFwd ⟨P, R⟩).1 = Q := by
      ext B; simp only [bindFwd, Finpartition.mem_bind, R, Finpartition.ofSubset_parts]
      refine ⟨fun ⟨_, hI, hB⟩ ↦ T.le (Finset.mem_image.mp hI).choose_spec.1 hB, fun hB ↦ ?_⟩
      have hI : (T.part B).sup id ∈ P.parts :=
        Finset.mem_image.mpr ⟨T.part B, T.part_mem.mpr hB, rfl⟩
      have h := (Finset.mem_image.mp hI).choose_spec
      exact ⟨_, hI, (hsup h.1 (T.part_mem.mpr hB) h.2).symm ▸ T.mem_part_self.mpr hB⟩
    refine ⟨⟨P, R⟩, Sigma.ext hQ (finpartition_heq (congrArg Finpartition.parts hQ) ?_)⟩
    ext C; simp only [bindFwd, Finset.mem_image, Finset.mem_univ, true_and, R,
      Finpartition.ofSubset_parts]
    refine ⟨by rintro ⟨I, rfl⟩; exact (Finset.mem_image.mp I.property).choose_spec.1,
      fun hC ↦ ?_⟩
    have hI : C.sup id ∈ P.parts := Finset.mem_image.mpr ⟨C, hC, rfl⟩
    exact ⟨⟨C.sup id, hI⟩, hsup (Finset.mem_image.mp hI).choose_spec.1 hC
      (Finset.mem_image.mp hI).choose_spec.2⟩

/-- **Möbius inversion on `Finpartition`**: for nonempty `S` and `ψ : Finset α → ℝ`,
`ψ S = ∑ P : Finpartition S, ∏ I ∈ P.parts, setCumulant I ψ`. -/
theorem eq_sum_finpartition_prod_setCumulant {S : Finset α} (hS : S.Nonempty)
    (ψ : Finset α → ℝ) : ψ S = ∑ P : Finpartition S, ∏ I ∈ P.parts, setCumulant I ψ := by
  let w : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ (k - 1) * ((k - 1).factorial : ℝ)
  have h1 : ∑ P : Finpartition S, ∏ I ∈ P.parts, setCumulant I ψ =
      ∑ Q : Finpartition S, (∑ T : Finpartition Q.parts, ∏ C ∈ T.parts, w C.card) *
        ∏ B ∈ Q.parts, ψ B := by
    calc _ = ∑ x : (P : Finpartition S) × ((I : P.parts) → Finpartition I.val),
              (∏ I : x.1.parts, w (x.2 I).parts.card) *
                ∏ I : x.1.parts, ∏ B ∈ (x.2 I).parts, ψ B := by
          rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun P _ ↦ ?_
          rw [← Finset.prod_coe_sort P.parts (fun I ↦ setCumulant I ψ),
            Finset.prod_congr rfl fun I _ ↦ setCumulant_eq_sum_finpartition I.val ψ,
            Fintype.prod_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_mul_distrib
      _ = ∑ y : (Q : Finpartition S) × Finpartition Q.parts,
            (∏ C ∈ y.2.parts, w C.card) * ∏ B ∈ y.1.parts, ψ B :=
          Fintype.sum_bijective bindFwd (bindFwd_bijective S) _ _ fun ⟨P, R⟩ ↦ by
            have hinj : Function.Injective (fun I : P.parts ↦ (R I).parts) := fun I₁ I₂ h ↦
              Subtype.ext (by dsimp only at h; rw [← (R I₁).sup_parts, h, (R I₂).sup_parts])
            rw [show ∏ I : P.parts, w (R I).parts.card =
                  ∏ C ∈ (bindFwd ⟨P, R⟩).2.parts, w C.card by
                simp only [bindFwd]; rw [Finset.prod_image (fun _ _ _ _ h ↦ hinj h)],
              show ∏ I : P.parts, ∏ B ∈ (R I).parts, ψ B = ∏ B ∈ (bindFwd ⟨P, R⟩).1.parts, ψ B by
                simp only [bindFwd, Finpartition.bind_parts]
                rw [Finset.prod_biUnion fun I₁ _ I₂ _ hne ↦ bind_disj P R hne,
                  Finset.univ_eq_attach]]
      _ = _ := by
          rw [Fintype.sum_sigma]
          exact Finset.sum_congr rfl fun _ _ ↦ (by dsimp only; rw [Finset.sum_mul])
  rw [h1, Finset.sum_congr rfl fun Q _ ↦ show (∑ T : Finpartition Q.parts,
        ∏ C ∈ T.parts, w C.card) *
        ∏ B ∈ Q.parts, ψ B = if Q = Finpartition.indiscrete hS.ne_empty then ψ S else 0 by
      by_cases hQ : Q = Finpartition.indiscrete hS.ne_empty
      · rw [ite_eq_left hQ, hQ, sum_finpartition_prod_neg_one_pow_factorial_eq_one _ (by simp),
          one_mul]; simp
      · rw [ite_eq_right hQ, sum_finpartition_prod_neg_one_pow_factorial_eq_zero _ (by
          have := Finset.one_le_card.mpr (Q.parts_nonempty hS.ne_empty)
          by_contra hlt; exact hQ (eq_indiscrete_of_card_parts_eq_one hS (by omega))), zero_mul]]
  simp

end MobiusInversion

/-! ### 4. Joint and Diagonal Cumulants and Fubini Integral Expansion -/

section JointAndDiagCumulants

variable {ι Ω : Type*} [MeasurableSpace Ω]

/-- Joint moment set function `I ↦ ∫ ω, ∏ i ∈ I, f i ω ∂μ`. -/
noncomputable def jointMomentSetFun (f : ι → Ω → ℝ) (μ : Measure Ω) (I : Finset ι) : ℝ :=
  ∫ ω, ∏ i ∈ I, f i ω ∂μ

/-- Unfolding equation for `jointMomentSetFun`. -/
theorem jointMomentSetFun_def (f : ι → Ω → ℝ) (μ : Measure Ω) (I : Finset ι) :
    jointMomentSetFun f μ I = ∫ ω, ∏ i ∈ I, f i ω ∂μ := by rfl

@[simp, grind =] theorem jointMomentSetFun_empty (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointMomentSetFun f μ ∅ = μ.real Set.univ := by simp [jointMomentSetFun_def]

@[simp, grind =] theorem jointMomentSetFun_singleton (f : ι → Ω → ℝ) (μ : Measure Ω) (i : ι) :
    jointMomentSetFun f μ {i} = ∫ ω, f i ω ∂μ := by simp [jointMomentSetFun_def]

/-- Congruence for `jointMomentSetFun`. -/
theorem jointMomentSetFun_congr {f g : ι → Ω → ℝ} {μ : Measure Ω} {I : Finset ι}
    (h : ∀ i ∈ I, ∀ ω, f i ω = g i ω) : jointMomentSetFun f μ I = jointMomentSetFun g μ I :=
  integral_congr_ae (ae_of_all _ fun ω ↦ Finset.prod_congr rfl fun i hi ↦ h i hi ω)

/-- Joint cumulant of a finite subset `S` of real random variables `f : ι → Ω → ℝ` under `μ`. -/
noncomputable def jointCumulant [DecidableEq ι] (S : Finset ι) (f : ι → Ω → ℝ) (μ : Measure Ω) :
    ℝ := setCumulant S (jointMomentSetFun f μ)

/-- Unfolding equation for `jointCumulant`. -/
theorem jointCumulant_def [DecidableEq ι] (S : Finset ι) (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulant S f μ = setCumulant S (jointMomentSetFun f μ) := by rfl

/-- Partition-lattice expansion of `jointCumulant`. -/
theorem jointCumulant_eq_sum_finpartition [DecidableEq ι] (S : Finset ι) (f : ι → Ω → ℝ)
    (μ : Measure Ω) :
    jointCumulant S f μ = ∑ P : Finpartition S,
      (-1 : ℝ) ^ (P.parts.card - 1) * ((P.parts.card - 1).factorial : ℝ) *
        ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, f i ω ∂μ :=
  setCumulant_eq_sum_finpartition S (jointMomentSetFun f μ)

@[simp, grind =] theorem jointCumulant_singleton [DecidableEq ι] (i : ι) (f : ι → Ω → ℝ)
    (μ : Measure Ω) : jointCumulant {i} f μ = ∫ ω, f i ω ∂μ := by
  rw [jointCumulant_def, setCumulant_singleton, jointMomentSetFun_singleton]

/-- Two-variable joint cumulant equals covariance `∫ f_i f_j - (∫ f_i)(∫ f_j)`. -/
theorem jointCumulant_pair [DecidableEq ι] {i j : ι} (hij : i ≠ j) (f : ι → Ω → ℝ)
    (μ : Measure Ω) :
    jointCumulant {i, j} f μ = (∫ ω, f i ω * f j ω ∂μ) - (∫ ω, f i ω ∂μ) * (∫ ω, f j ω ∂μ) := by
  rw [jointCumulant_def, setCumulant_pair hij, jointMomentSetFun_singleton,
    jointMomentSetFun_singleton, jointMomentSetFun_def]; simp_rw [Finset.prod_pair hij]

/-- Order-`r` diagonal cumulant of a single real random variable `f : Ω → ℝ` under `μ`. -/
noncomputable def diagCumulant (r : ℕ) (f : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  jointCumulant (Finset.univ : Finset (Fin r)) (fun _ ↦ f) μ

/-- Unfolding equation for `diagCumulant`. -/
theorem diagCumulant_def (r : ℕ) (f : Ω → ℝ) (μ : Measure Ω) :
    diagCumulant r f μ = jointCumulant (Finset.univ : Finset (Fin r)) (fun _ ↦ f) μ := by rfl

/-- Any constant-family joint cumulant over `I` equals `diagCumulant I.card f μ`. -/
theorem jointCumulant_const_eq_diagCumulant [DecidableEq ι] (I : Finset ι) (f : Ω → ℝ)
    (μ : Measure Ω) : jointCumulant I (fun _ ↦ f) μ = diagCumulant I.card f μ := by
  let e : Fin I.card ↪ ι := (I.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have hmap : (Finset.univ : Finset (Fin I.card)).map e = I := by
    ext x; simp only [Finset.mem_map, Finset.mem_univ, true_and, e, Function.Embedding.trans_apply,
      Equiv.toEmbedding_apply, Function.Embedding.coe_subtype]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (I.equivFin.symm i).property,
      fun hx ↦ ⟨I.equivFin ⟨x, hx⟩, by simp⟩⟩
  rw [jointCumulant_def, diagCumulant_def, jointCumulant_def, ← hmap, setCumulant_map]
  have hfun : (fun J : Finset (Fin I.card) ↦ jointMomentSetFun (fun _ : ι ↦ f) μ (J.map e)) =
      jointMomentSetFun (fun _ : Fin I.card ↦ f) μ := funext fun J ↦ by simp [jointMomentSetFun_def]
  rw [hfun]; convert rfl

@[simp, grind =] theorem diagCumulant_one (f : Ω → ℝ) (μ : Measure Ω) :
    diagCumulant 1 f μ = ∫ ω, f ω ∂μ := by
  rw [diagCumulant_def, show (Finset.univ : Finset (Fin 1)) = {0} from rfl, jointCumulant_singleton]

/-- The second diagonal cumulant is `∫ f ^ 2 - (∫ f) ^ 2`. -/
theorem diagCumulant_two (f : Ω → ℝ) (μ : Measure Ω) :
    diagCumulant 2 f μ = (∫ ω, f ω ^ 2 ∂μ) - (∫ ω, f ω ∂μ) ^ 2 := by
  rw [diagCumulant_def, show (Finset.univ : Finset (Fin 2)) = {0, 1} by decide,
    jointCumulant_pair (by decide : (0 : Fin 2) ≠ 1)]; simp only [sq]

/-- **Moment–cumulant identity for raw moments**. -/
theorem integral_pow_eq_sum_finpartition_diagCumulant {r : ℕ} (hr : 1 ≤ r) (f : Ω → ℝ)
    (μ : Measure Ω) :
    ∫ ω, f ω ^ r ∂μ = ∑ P : Finpartition (Finset.univ : Finset (Fin r)),
      ∏ I ∈ P.parts, diagCumulant I.card f μ := by
  have hmob := eq_sum_finpartition_prod_setCumulant (⟨⟨0, hr⟩, Finset.mem_univ _⟩ :
    (Finset.univ : Finset (Fin r)).Nonempty) (jointMomentSetFun (fun _ : Fin r ↦ f) μ)
  rw [show jointMomentSetFun (fun _ : Fin r ↦ f) μ Finset.univ = ∫ ω, f ω ^ r ∂μ by
    simp [jointMomentSetFun_def]] at hmob
  rw [hmob]; exact Finset.sum_congr rfl fun P _ ↦ Finset.prod_congr rfl fun I _ ↦
    jointCumulant_const_eq_diagCumulant I f μ

/-- **Fubini integral expansion of diagonal cumulants**: for finite measures `ν` on `H` and `μ` on
`Ω` and an a.e.-bounded jointly `AEStronglyMeasurable` kernel `g : H → Ω → ℝ`, the order-`r`
diagonal cumulant of `ω ↦ ∫ h, g h ω ∂ν` equals the product-measure integral of the joint cumulant
of `i ↦ g (u i)`. -/
theorem diagCumulant_integral_eq {H : Type*} [MeasurableSpace H]
    {ν : Measure H} [IsFiniteMeasure ν] {μ : Measure Ω} [IsFiniteMeasure μ]
    {g : H → Ω → ℝ} (hg_meas : AEStronglyMeasurable (Function.uncurry g) (ν.prod μ))
    (hg_bdd : ∃ M : ℝ, ∀ᵐ p ∂(ν.prod μ), |Function.uncurry g p| ≤ M) (r : ℕ) :
    diagCumulant r (fun ω ↦ ∫ h, g h ω ∂ν) μ =
      ∫ u : Fin r → H, jointCumulant Finset.univ (fun i ↦ g (u i)) μ
        ∂(Measure.pi fun _ : Fin r ↦ ν) := by
  obtain ⟨M, hM⟩ := hg_bdd
  have hblock (κ : Type) [Fintype κ] :
      Integrable (fun v : κ → H ↦ ∫ ω, ∏ i : κ, g (v i) ω ∂μ) (Measure.pi fun _ : κ ↦ ν) ∧
      ∫ v : κ → H, (∫ ω, ∏ i : κ, g (v i) ω ∂μ) ∂(Measure.pi fun _ : κ ↦ ν) =
        ∫ ω, (∫ h, g h ω ∂ν) ^ Fintype.card κ ∂μ := by
    have hqmp (i : κ) := (Measure.quasiMeasurePreserving_eval (fun _ : κ ↦ ν) i).prodMap
      (QuasiMeasurePreserving.id μ)
    have hΦ : Integrable (Function.uncurry fun (v : κ → H) (ω : Ω) ↦ ∏ i : κ, g (v i) ω)
        ((Measure.pi fun _ : κ ↦ ν).prod μ) :=
      Integrable.of_bound (Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
          hg_meas.comp_quasiMeasurePreserving (hqmp i)) ((max M 0) ^ Fintype.card κ) (by
        filter_upwards [(ae_ball_iff (Finset.countable_toSet _)).mpr fun i (_ : i ∈ Finset.univ) ↦
            ((hqmp i).ae hM).mono fun p hp ↦ hp.trans (le_max_left M 0)] with p hp
        rw [Function.uncurry_apply_pair, Real.norm_eq_abs, Finset.abs_prod]
        calc ∏ i : κ, |g (p.1 i) p.2| ≤ ∏ _ : κ, max M 0 := by gcongr with i hi; exact hp i hi
          _ = (max M 0) ^ Fintype.card κ := by simp)
    exact ⟨hΦ.integral_prod_left, by
      rw [integral_integral_swap hΦ]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_fintype_prod_eq_pow (fun h ↦ g h ω))⟩
  have hpart (P : Finpartition (Finset.univ : Finset (Fin r))) :
      Integrable (fun u : Fin r → H ↦ ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g (u i) ω ∂μ)
        (Measure.pi fun _ : Fin r ↦ ν) ∧
      ∫ u : Fin r → H, (∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g (u i) ω ∂μ)
          ∂(Measure.pi fun _ : Fin r ↦ ν) =
        ∏ I ∈ P.parts, ∫ ω, (∫ h, g h ω ∂ν) ^ I.card ∂μ := by
    let eIdx : ((I : P.parts) × I.val) ≃ Fin r :=
      P.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
    have hidx (v : (I : P.parts) → (I.val → H)) (I : P.parts) (i : I.val) :
        v (eIdx.symm i.val).1 (eIdx.symm i.val).2 = v I i :=
      congrArg (fun x : (I : P.parts) × I.val ↦ v x.1 x.2) (eIdx.symm_apply_apply ⟨I, i⟩)
    let eH : ((I : P.parts) → (I.val → H)) ≃ᵐ (Fin r → H) :=
      { toFun := fun v i ↦ v (eIdx.symm i).1 (eIdx.symm i).2, invFun := fun u I i ↦ u i.val
        left_inv := fun v ↦ funext fun I ↦ funext fun i ↦ hidx v I i, right_inv := fun _ ↦ rfl
        measurable_toFun := Measurable.of_eval fun i ↦
          (measurable_pi_apply (eIdx.symm i).2).comp (measurable_pi_apply (eIdx.symm i).1)
        measurable_invFun := Measurable.of_eval fun _ ↦
          Measurable.of_eval fun i ↦ measurable_pi_apply i.val }
    have hmp : MeasurePreserving eH (Measure.pi fun I : P.parts ↦ Measure.pi fun _ : I.val ↦ ν)
        (Measure.pi fun _ : Fin r ↦ ν) := by
      refine ⟨eH.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
      rw [Measure.map_apply eH.measurable (MeasurableSet.univ_pi hs), show eH ⁻¹' (Set.univ.pi s) =
          Set.univ.pi fun I : P.parts ↦ Set.univ.pi fun i : I.val ↦ s i.val by
        ext v; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
        exact ⟨fun h I i ↦ by
            have hi := h i.val
            change v (eIdx.symm i.val).1 (eIdx.symm i.val).2 ∈ _ at hi
            rwa [hidx v I i] at hi, fun h i ↦ by
          have := h (eIdx.symm i).1 (eIdx.symm i).2
          rwa [show (eIdx.symm i).2.val = i from eIdx.apply_symm_apply i] at this⟩,
        Measure.pi_pi]; simp_rw [Measure.pi_pi]
      rw [← Fintype.prod_sigma (f := fun x : (I : P.parts) × I.val ↦ ν (s x.2.val))]
      exact Fintype.prod_equiv eIdx _ _ fun _ ↦ rfl
    have hcomp (v : (I : P.parts) → (I.val → H)) :
        ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g (eH v i) ω ∂μ =
          ∏ I : P.parts, ∫ ω, ∏ i : I.val, g (v I i) ω ∂μ := by
      rw [← Finset.prod_coe_sort P.parts (fun I ↦ ∫ ω, ∏ i ∈ I, g (eH v i) ω ∂μ)]
      refine Finset.prod_congr rfl fun I _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only; rw [← Finset.prod_coe_sort I.val (fun i ↦ g (eH v i) ω)]
      exact Finset.prod_congr rfl fun i _ ↦ congrArg (fun h ↦ g h ω) (hidx v I i)
    exact ⟨by rw [← hmp.integrable_comp_emb eH.measurableEmbedding]; simpa only [Function.comp_def,
          hcomp] using Integrable.fintype_prod_dep (fun I : P.parts ↦ (hblock I.val).1),
      by rw [← hmp.integral_comp']; simp_rw [hcomp]
         rw [integral_fintype_prod_eq_prod (E := fun I : P.parts ↦ I.val → H)
             (fun I v ↦ ∫ ω, ∏ i : I.val, g (v i) ω ∂μ),
           ← Finset.prod_coe_sort P.parts (fun I ↦ ∫ ω, (∫ h, g h ω ∂ν) ^ I.card ∂μ)]
         exact Finset.prod_congr rfl fun I _ ↦ by simpa using (hblock I.val).2⟩
  rw [diagCumulant_def, jointCumulant_eq_sum_finpartition]
  simp_rw [jointCumulant_eq_sum_finpartition]
  rw [integral_finsetSum Finset.univ fun P _ ↦ (hpart P).1.const_mul _]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [integral_const_mul, (hpart P).2]; congr 1; exact Finset.prod_congr rfl fun I _ ↦ by simp

end JointAndDiagCumulants

/-! ### 5. Pair Partitions, Fréchet–Shohat Cumulant CLT, and Rademacher Witnesses -/

section CumulantCLT

/-- **Pair-partition counting formula**: for `S.card = 2 * m`, the number of partitions of `S` into
blocks of size `2` is the odd double factorial `(2 * m - 1)‼`. -/
theorem card_pairPartitions_eq_doubleFactorial {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (S : Finset α), S.card = 2 * m →
      (Finset.univ.filter fun P : Finpartition S ↦ ∀ I ∈ P.parts, I.card = 2).card = (2 * m - 1)‼
  | 0, S, hS => by
    obtain rfl : S = ∅ := Finset.card_eq_zero.mp (by simpa using hS)
    rw [show (Finset.univ.filter fun P : Finpartition (∅ : Finset α) ↦ ∀ I ∈ P.parts, I.card = 2) =
      {Finpartition.empty _} by ext P; simp [finpartition_empty_eq P]]; simp
  | m + 1, S, hS => by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [Finset.card_filter, ← Equiv.sum_comp (finpartitionInsertEquiv ha).symm, Fintype.sum_sigma]
    set T := S.erase a
    have hTcard : T.card = 2 * m + 1 := by rw [Finset.card_erase_of_mem ha, hS]; omega
    have hterm (K : T.powerset) :
        ∑ Q : Finpartition (T \ K.val),
          (if ∀ I ∈ ((finpartitionInsertEquiv ha).symm ⟨K, Q⟩).parts, I.card = 2 then 1 else 0) =
        if K.val.card = 1 then (2 * m - 1)‼ else 0 := by
      have hci : (insert a K.val).card = K.val.card + 1 := Finset.card_insert_of_notMem
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp K.property h)).1 rfl
      by_cases h1 : K.val.card = 1
      · rw [ite_eq_left h1, Finset.sum_congr rfl fun Q _ ↦ show
            (if ∀ I ∈ ((finpartitionInsertEquiv ha).symm ⟨K, Q⟩).parts, I.card = 2 then 1 else 0) =
              if ∀ I ∈ Q.parts, I.card = 2 then 1 else 0 by
            change (if ∀ I ∈ insert (insert a K.val) Q.parts, I.card = 2 then 1 else 0) = _
            simp only [Finset.mem_insert, forall_eq_or_imp, hci, h1, Nat.reduceAdd, true_and],
          ← Finset.card_filter]
        exact card_pairPartitions_eq_doubleFactorial m (T \ K.val) (by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.mem_powerset.mp K.property),
            hTcard, h1]
          omega)
      · rw [ite_eq_right h1]; exact Finset.sum_eq_zero fun Q _ ↦ ite_eq_right fun hall ↦
          h1 (by have := hall (insert a K.val) (Finset.mem_insert_self _ _); omega)
    rw [Finset.sum_congr rfl fun K _ ↦ hterm K,
      Finset.sum_coe_sort T.powerset (fun K ↦ if K.card = 1 then (2 * m - 1)‼ else 0),
      ← Finset.sum_filter, ← Finset.powersetCard_eq_filter, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Nat.choose_one_right, hTcard]
    cases m with | zero => simp | succ k =>
      rw [show 2 * (k + 1 + 1) - 1 = (2 * (k + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
        show 2 * (k + 1) + 1 = (2 * (k + 1) - 1) + 2 by omega]

/-- **Cumulant convergence implies convergence of all raw moments to `gaussianReal 0 v`**. -/
theorem tendsto_integral_pow_gaussianReal_of_cumulants
    {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} (v : ℝ≥0)
    (hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ ω, X i ω ^ 2 ∂(P i)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ 3, Tendsto (fun i ↦ diagCumulant r (X i) (P i)) l (𝓝 0)) (n : ℕ) :
    Tendsto (fun i ↦ ∫ ω, X i ω ^ n ∂(P i)) l (𝓝 (∫ x : ℝ, x ^ n ∂gaussianReal 0 v)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [tendsto_const_nhds]
  have hdiag (k : ℕ) (hk : 1 ≤ k) :
      Tendsto (fun i ↦ diagCumulant k (X i) (P i)) l (𝓝 (if k = 2 then (v : ℝ) else 0)) := by
    rcases eq_or_ne k 1 with rfl | h1
    · simpa [diagCumulant_one] using hmean
    · rcases eq_or_ne k 2 with rfl | h2
      · simpa [diagCumulant_two] using hvar.sub (hmean.pow 2)
      · rw [ite_eq_right h2]; exact hcum k (by omega)
  have hlim : Tendsto (fun i ↦ ∫ ω, X i ω ^ n ∂(P i)) l
      (𝓝 (∑ Q : Finpartition (Finset.univ : Finset (Fin n)),
        ∏ I ∈ Q.parts, (if I.card = 2 then (v : ℝ) else 0))) := by
    simp_rw [integral_pow_eq_sum_finpartition_diagCumulant (Nat.one_le_iff_ne_zero.mpr hn)]
    exact tendsto_finsetSum Finset.univ fun Q _ ↦ tendsto_finsetProd Q.parts fun I hI ↦
      hdiag I.card (Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hI))
  convert hlim using 2
  have hsum2 {k} (Q : Finpartition (Finset.univ : Finset (Fin k)))
      (hall : ∀ I ∈ Q.parts, I.card = 2) : Q.parts.card * 2 = k := by
    have hs := Q.sum_card_parts
    rwa [Finset.sum_congr rfl fun I hI ↦ hall I hI, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hs
  have hpz {k} (Q : Finpartition (Finset.univ : Finset (Fin k)))
      (hnot : ¬∀ I ∈ Q.parts, I.card = 2) :
      ∏ I ∈ Q.parts, (if I.card = 2 then (v : ℝ) else 0) = 0 := by
    push Not at hnot; obtain ⟨I, hI, hI2⟩ := hnot; exact Finset.prod_eq_zero hI (ite_eq_right hI2)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [show ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 v = (v : ℝ) ^ m * ((2 * m - 1)‼ : ℝ) by
        simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun Q : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦ ∀ I ∈ Q.parts, I.card = 2),
      Finset.sum_eq_zero fun Q hQ ↦ hpz Q (Finset.mem_filter.mp hQ).2, add_zero,
      Finset.sum_congr rfl fun Q hQ ↦ by
        have hall := (Finset.mem_filter.mp hQ).2; have := hsum2 Q hall
        rw [Finset.prod_congr rfl fun I hI ↦ ite_eq_left (hall I hI), Finset.prod_const,
          show Q.parts.card = m by omega], Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1; exact_mod_cast (by
      convert card_pairPartitions_eq_doubleFactorial m
        (Finset.univ : Finset (Fin (2 * m))) (by simp)
        : (Finset.univ.filter fun Q : Finpartition (Finset.univ : Finset (Fin (2 * m))) ↦
            ∀ I ∈ Q.parts, I.card = 2).card = (2 * m - 1)‼).symm
  · rw [show ∫ x : ℝ, x ^ (2 * m + 1) ∂gaussianReal 0 v = 0 by
      simpa [centralMoment] using
        TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v m]
    exact (Finset.sum_eq_zero fun Q _ ↦ hpz Q fun hall ↦ by have := hsum2 Q hall; omega).symm

/-- **Fréchet–Shohat Cumulant Central Limit Theorem (`ProbabilityMeasure` form)**. -/
theorem tendsto_probabilityMeasure_gaussianReal_of_cumulants
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ} (v : ℝ≥0)
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmean : Tendsto (fun i ↦ ∫ x : ℝ, x ∂(μs i : Measure ℝ)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ 3, Tendsto (fun i ↦ diagCumulant r id (μs i : Measure ℝ)) l (𝓝 0)) :
    Tendsto μs l (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) :=
  tendsto_probabilityMeasure_gaussianReal_of_moments 0 v hμ_int
    (tendsto_integral_pow_gaussianReal_of_cumulants (Ω := fun _ ↦ ℝ)
      (P := fun i ↦ (μs i : Measure ℝ)) (X := fun _ ↦ id) v hmean hvar hcum)

/-- **Fréchet–Shohat Cumulant Central Limit Theorem (`TendstoInDistribution` form)**. -/
theorem tendstoInDistribution_gaussianReal_of_cumulants
    {ι Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (v : ℝ≥0) (hX : ∀ i, AEMeasurable (X i) (P i)) (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ ω, X i ω ^ 2 ∂(P i)) l (𝓝 (v : ℝ)))
    (hcum : ∀ r ≥ 3, Tendsto (fun i ↦ diagCumulant r (X i) (P i)) l (𝓝 0)) :
    TendstoInDistribution X l Z P P' :=
  tendstoInDistribution_gaussianReal_of_moments 0 v hX hZ hX_int
    (tendsto_integral_pow_gaussianReal_of_cumulants v hmean hvar hcum)

/-- Second diagonal cumulant of the Rademacher law equals `1`. -/
theorem diagCumulant_two_id_rademacherMeasure :
    diagCumulant 2 id TauCeti.Probability.rademacherMeasure = 1 := by
  rw [diagCumulant_two]; simp only [id_eq, TauCeti.Probability.integral_pow_rademacherMeasure 2,
    TauCeti.Probability.integral_id_rademacherMeasure]; norm_num [show Even 2 by decide]

/-- Third diagonal cumulant of the Rademacher law equals `0`. -/
theorem diagCumulant_three_id_rademacherMeasure :
    diagCumulant 3 id TauCeti.Probability.rademacherMeasure = 0 := by
  set μ := TauCeti.Probability.rademacherMeasure
  have h1 : diagCumulant 1 id μ = 0 := by
    rw [diagCumulant_one]; exact TauCeti.Probability.integral_id_rademacherMeasure
  have hexp := integral_pow_eq_sum_finpartition_diagCumulant (by omega : 1 ≤ 3) id μ
  simp only [id_eq, μ, TauCeti.Probability.integral_pow_rademacherMeasure 3,
    show ¬Even 3 by decide, ↓reduceIte] at hexp
  have hne3 : (Finset.univ : Finset (Fin 3)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  rw [Finset.sum_congr rfl fun P _ ↦ show ∏ I ∈ P.parts, diagCumulant I.card id μ =
      if P = Finpartition.indiscrete hne3 then diagCumulant 3 id μ else 0 by
    by_cases hP : P = Finpartition.indiscrete hne3
    · rw [ite_eq_left hP, hP]; simp
    · rw [ite_eq_right hP]
      have hex1 : ∃ I ∈ P.parts, I.card = 1 := by
        by_contra hall; push Not at hall
        have h2 : ∑ _ ∈ P.parts, 2 ≤ ∑ I ∈ P.parts, I.card := Finset.sum_le_sum fun I hI ↦ by
          have := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hI); have := hall I hI; omega
        rw [Finset.sum_const, smul_eq_mul, P.sum_card_parts] at h2
        have := Finset.one_le_card.mpr (P.parts_nonempty hne3); simp at h2
        exact hP (eq_indiscrete_of_card_parts_eq_one Finset.univ_nonempty (by omega))
      obtain ⟨I, hI, hI1⟩ := hex1; exact Finset.prod_eq_zero hI (by rw [hI1, h1])] at hexp
  simpa using hexp.symm

/-- Fourth diagonal cumulant of the Rademacher law equals `-2`. -/
theorem diagCumulant_four_id_rademacherMeasure :
    diagCumulant 4 id TauCeti.Probability.rademacherMeasure = -2 := by
  set μ := TauCeti.Probability.rademacherMeasure
  have h1 : diagCumulant 1 id μ = 0 := by
    rw [diagCumulant_one]; exact TauCeti.Probability.integral_id_rademacherMeasure
  have h2 := diagCumulant_two_id_rademacherMeasure
  have h3 := diagCumulant_three_id_rademacherMeasure
  have hexp := integral_pow_eq_sum_finpartition_diagCumulant (by omega : 1 ≤ 4) id μ
  simp only [id_eq, μ, TauCeti.Probability.integral_pow_rademacherMeasure 4,
    show Even 4 by decide, ↓reduceIte] at hexp
  have hne4 : (Finset.univ : Finset (Fin 4)) ≠ ⊥ := Finset.univ_nonempty.ne_empty
  rw [Finset.sum_congr rfl fun P _ ↦ show ∏ I ∈ P.parts, diagCumulant I.card id μ =
      (if P = Finpartition.indiscrete hne4 then diagCumulant 4 id μ else 0) +
      (if ∀ I ∈ P.parts, I.card = 2 then (1 : ℝ) else 0) by
    by_cases hP : P = Finpartition.indiscrete hne4
    · rw [ite_eq_left hP, hP, ite_eq_right (by simp)]; simp
    · rw [ite_eq_right hP, zero_add]
      by_cases hpair : ∀ I ∈ P.parts, I.card = 2
      · rw [ite_eq_left hpair]; exact Finset.prod_eq_one fun I hI ↦ by rw [hpair I hI, h2]
      · rw [ite_eq_right hpair]; push Not at hpair; obtain ⟨I, hI, hI2⟩ := hpair
        have hIlt : I.card < 4 := lt_of_le_of_ne (by simpa using Finset.card_le_card (P.le hI))
          fun heq ↦ hP (eq_indiscrete_of_mem hne4
            ((Finset.eq_univ_of_card I (by simpa using heq)) ▸ hI))
        have := Finset.one_le_card.mpr (P.nonempty_of_mem_parts hI)
        refine Finset.prod_eq_zero hI ?_
        rcases (by omega : I.card = 1 ∨ I.card = 3) with h | h
        · rw [h]; exact h1
        · rw [h]; exact h3, Finset.sum_add_distrib] at hexp
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hexp
  have hc3 : (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset (Fin 4)) ↦
      ∀ I ∈ P.parts, I.card = 2).card = 3 := by
    convert (card_pairPartitions_eq_doubleFactorial 2
      (Finset.univ : Finset (Fin 4)) (by simp)).trans (by decide : (2 * 2 - 1)‼ = 3)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hc3] at hexp
  norm_num at hexp; linarith

/-- `[Nontrivial]` positive and nonzero witnesses for `diagCumulant` on `rademacherMeasure`. -/
theorem exists_diagCumulant_nontrivial_witness :
    Nontrivial ℝ ∧ diagCumulant 2 id TauCeti.Probability.rademacherMeasure = 1 ∧
      diagCumulant 3 id TauCeti.Probability.rademacherMeasure = 0 ∧
      diagCumulant 4 id TauCeti.Probability.rademacherMeasure ≠ 0 :=
  ⟨inferInstance, diagCumulant_two_id_rademacherMeasure, diagCumulant_three_id_rademacherMeasure,
    by rw [diagCumulant_four_id_rademacherMeasure]; norm_num⟩

end CumulantCLT

end ProbabilityTheory

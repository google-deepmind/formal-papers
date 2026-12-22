module

public import PaperLib.Combinatorics.CentralSet.Basic
public import PaperLib.Combinatorics.CentralSet.IdealKernel
public import PaperLib.Combinatorics.CentralSet.StoneCech
public import PaperLib.Combinatorics.IPSet.Basic
public import PaperLib.Combinatorics.Ramsey.CombinatoriallyRich

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.PNat.Basic
import Mathlib.Topology.Algebra.Semigroup

/-!
# Additive $J$-Ultrafilters, $C$-Sets, the Central Sets Theorem, and $C^\ast$-Sets

This module develops the combinatorial and Stone--Čech ultrafilter theory of additive $J$-sets,
$C$-sets, $\mathrm{central}^\ast$-sets, and $C^\ast$-sets in commutative additive semigroups:

1. **Additive $J$-ultrafilters and partition regularity of $J$-sets**:
   `Ultrafilter.addJUltrafilters S` ($J(S) \subseteq \beta S$) as a closed compact two-sided ideal
   containing the minimal kernel $K(\beta S)$, multiplicative--additive transport via
   `Ultrafilter.multiplicativeHomeomorph`, equality of `Ultrafilter.ultraMul` with scoped
   Stone--Čech multiplication, partition regularity of `Set.IsAddJSet` via Hales--Jewett, the
   ultrafilter characterization of `Set.IsAddJSet`, translation invariance in additive commutative
   groups, and exclusion of finite sets ($J(S) \subseteq \beta S^\ast$).
2. **$C$-sets and the Central Sets Theorem**:
   `Set.IsAddCSet`, its ultrafilter characterization
   (`Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters`), and the Central Sets Theorem
   (`Set.IsAddCentralSet.isAddCSet`).
3. **Dual families ($\mathrm{central}^\ast$ and $C^\ast$) and the implication chain**:
   `Set.IsCentralStarSet`, `Set.IsAddCentralStarSet`, and `Set.IsAddCStarSet`, intersection
   duality, finite intersection closure, and $\mathrm{IP}^\ast \Rightarrow C^\ast \Rightarrow
   \mathrm{central}^\ast$.
4. **Cartesian products of additive $J$-sets**:
   `Set.IsAddJSet.prod` via an idempotent ultrafilter on nonempty finite subsets of $\mathbb{N}_+$.
5. **Concrete nontrivial witnesses**:
   proper $C$-sets, $C^\ast$-sets, non-$C$-sets, and a strict separation between $C^\ast$ and
   $\mathrm{IP}^\ast$ on $\mathbb{N}_+$ and $\mathbb{Z}$.

## Main declarations

- `Ultrafilter.addJUltrafilters`, `Ultrafilter.mem_addJUltrafilters_multiplicativeHomeomorph_iff`,
  `Ultrafilter.ultraMul_eq_mul`, `Ultrafilter.isAddTwoSidedIdeal_addJUltrafilters`,
  `Ultrafilter.addJUltrafilters_nonempty`, `Ultrafilter.addMinimalIdeal_subset_addJUltrafilters`.
- `Set.IsAddJSet.or_of_union`, `SetFamily.hasRamseyProperty_isAddJSet`,
  `Set.isAddJSet_iff_exists_mem_addJUltrafilters`, `Set.isAddJSet_leftAddPreimageSet_iff`,
  `Set.isAddJSet_image_add_left_iff`, `Set.not_isAddJSet_finite`,
  `Ultrafilter.addJUltrafilters_subset_remainderSet`.
- `Set.IsAddCSet`, `Set.isAddCSet_iff_exists_idempotent_mem_addJUltrafilters`,
  `Set.IsAddCentralSet.isAddCSet`.
- `Set.IsCentralStarSet`, `Set.IsAddCentralStarSet`, `Set.IsAddCStarSet`,
  `Set.isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty`,
  `Set.isAddCStarSet_iff_forall_inter_isAddCSet_nonempty`,
  `Set.IsIPStar.mem_of_add_self`, `Set.IsIPStar.isAddCStarSet`,
  `Set.IsAddCStarSet.isAddCentralStarSet`, `Set.IsIPStar.isAddCentralStarSet`.
- `Set.IsAddJSet.prod`.
- `Set.isAddCSet_even_pnat`, `Set.not_isAddCSet_singleton_pnat`, `Set.isAddCStarSet_even_pnat`,
  `Set.isAddCStarSet_ne_zero_int`.

## References

* Aninda Chakraborty, *Combined Algebraic Properties in Gaussian and Quaternion Ring*,
  arXiv:2010.10306 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Set Topology

/-! ### 1. Additive $J$-Ultrafilters and Partition Regularity of Additive $J$-Sets -/

namespace Ultrafilter

section AddJUltrafilters

open scoped PaperLib.UltrafilterSemigroup

/-- The set $J(S) \subseteq \beta S$ of ultrafilters on an additive commutative semigroup $S$
whose every member is an additive $J$-set. -/
def addJUltrafilters (S : Type*) [AddCommSemigroup S] : Set (Ultrafilter S) :=
  SetFamily.ultrafilterSet {A : Set S | Set.IsAddJSet A}

/-- Definitional unfolding of `Ultrafilter.addJUltrafilters`. -/
theorem addJUltrafilters_def (S : Type*) [AddCommSemigroup S] :
    addJUltrafilters S = SetFamily.ultrafilterSet {A : Set S | Set.IsAddJSet A} := rfl

@[simp, grind =]
theorem mem_addJUltrafilters_iff {S : Type*} [AddCommSemigroup S] {p : Ultrafilter S} :
    p ∈ addJUltrafilters S ↔ ∀ A ∈ p, Set.IsAddJSet A := Iff.rfl

/-- `Ultrafilter.addJUltrafilters S` is closed in `Ultrafilter S`. -/
theorem isClosed_addJUltrafilters (S : Type*) [AddCommSemigroup S] :
    IsClosed (addJUltrafilters S) := SetFamily.isClosed_ultrafilterSet _

/-- `Ultrafilter.addJUltrafilters S` is compact in `Ultrafilter S`. -/
theorem isCompact_addJUltrafilters (S : Type*) [AddCommSemigroup S] :
    IsCompact (addJUltrafilters S) := SetFamily.isCompact_ultrafilterSet _

/-- Transport between `Ultrafilter.addJUltrafilters S` and
`Ultrafilter.jUltrafilters (Multiplicative S)` across `Ultrafilter.multiplicativeHomeomorph`. -/
theorem mem_addJUltrafilters_multiplicativeHomeomorph_iff {S : Type*} [AddCommSemigroup S]
    {p : Ultrafilter S} :
    p ∈ addJUltrafilters S ↔ multiplicativeHomeomorph S p ∈ jUltrafilters (Multiplicative S) := by
  simp only [mem_addJUltrafilters_iff, mem_jUltrafilters_iff, multiplicativeHomeomorph_apply]
  refine ⟨fun hp B hB ↦ ?_, fun hp A hA ↦ ?_⟩
  · have hEq : Multiplicative.toAdd ⁻¹' (Multiplicative.ofAdd ⁻¹' B) = B := by ext; simp
    rw [← hEq, Set.isJSet_multiplicative_iff_isAddJSet]
    exact hp _ (Ultrafilter.mem_map.mp hB)
  · rw [← Set.isJSet_multiplicative_iff_isAddJSet]
    exact hp _ (Ultrafilter.mem_map.mpr (by simpa [Set.preimage_preimage] using hA))

/-- Preimage identity relating `Ultrafilter.jUltrafilters (Multiplicative S)` and
`Ultrafilter.addJUltrafilters S`. -/
theorem preimage_jUltrafilters_multiplicativeHomeomorph (S : Type*) [AddCommSemigroup S] :
    multiplicativeHomeomorph S ⁻¹' jUltrafilters (Multiplicative S) = addJUltrafilters S :=
  Set.ext fun _ ↦ mem_addJUltrafilters_multiplicativeHomeomorph_iff.symm

/-- `Ultrafilter.ultraMul` agrees with scoped Stone--Čech multiplication `p * q`. -/
theorem ultraMul_eq_mul {S : Type*} [Mul S] (p q : Ultrafilter S) : ultraMul p q = p * q := by
  refine Ultrafilter.ext fun A ↦ ?_
  rw [ultraMul_def]
  change A ∈ (p : Filter S).bind (fun x ↦ (q.map (x * ·) : Filter S)) ↔
    ∀ᶠ x in p, ∀ᶠ y in q, x * y ∈ A
  rw [Filter.mem_bind']; rfl

/-- `Ultrafilter.jUltrafilters S` is a two-sided ideal of `Ultrafilter S` under scoped Stone--Čech
multiplication. -/
theorem isTwoSidedIdeal_jUltrafilters (S : Type*) [Semigroup S] :
    Semigroup.IsTwoSidedIdeal (jUltrafilters S) := by
  obtain ⟨hL, hR⟩ := isUltraMulTwoSidedIdeal_jUltrafilters S
  exact Semigroup.isTwoSidedIdeal_iff.mpr
    ⟨fun p q hq ↦ by simpa only [ultraMul_eq_mul] using hL p q hq,
     fun p q hp ↦ by simpa only [ultraMul_eq_mul] using hR p q hp⟩

/-- `Ultrafilter.addJUltrafilters S` is a two-sided ideal of `Ultrafilter S` under scoped
Stone--Čech addition. -/
theorem isAddTwoSidedIdeal_addJUltrafilters (S : Type*) [AddCommSemigroup S] :
    AddSemigroup.IsTwoSidedIdeal (addJUltrafilters S) := by
  rw [← preimage_jUltrafilters_multiplicativeHomeomorph S,
    isTwoSidedIdeal_preimage_multiplicativeHomeomorph_iff]
  exact isTwoSidedIdeal_jUltrafilters (Multiplicative S)

/-- For every nonempty additive commutative semigroup $S$, `Ultrafilter.addJUltrafilters S` is
nonempty. -/
theorem addJUltrafilters_nonempty (S : Type*) [AddCommSemigroup S] [Nonempty S] :
    (addJUltrafilters S).Nonempty := by
  let _ : Nonempty (Multiplicative S) := ⟨Multiplicative.ofAdd (Classical.arbitrary S)⟩
  obtain ⟨q, hq⟩ := jUltrafilters_nonempty (Multiplicative S)
  refine ⟨(multiplicativeHomeomorph S).symm q,
    mem_addJUltrafilters_multiplicativeHomeomorph_iff.mpr ?_⟩
  rwa [Homeomorph.apply_symm_apply]

/-- For every nonempty additive commutative semigroup $S$, the minimal kernel $K(\beta S)$ is
contained in `Ultrafilter.addJUltrafilters S`. -/
theorem addMinimalIdeal_subset_addJUltrafilters (S : Type*) [AddCommSemigroup S] [Nonempty S] :
    AddSemigroup.minimalIdeal (Ultrafilter S) ⊆ addJUltrafilters S :=
  AddSemigroup.minimalIdeal_subset_of_isTwoSidedIdeal
    (isAddTwoSidedIdeal_addJUltrafilters S) (addJUltrafilters_nonempty S)

end AddJUltrafilters

end Ultrafilter

namespace Set

section AddJSetProperties

/-- The universal set `Set.univ` is an additive $J$-set in every additive commutative semigroup. -/
theorem isAddJSet_univ {S : Type*} [AddCommSemigroup S] : IsAddJSet (Set.univ : Set S) :=
  isJSet_multiplicative_iff_isAddJSet.mp isJSet_univ

/-- In a nonempty additive commutative semigroup, the empty set is not an additive $J$-set. -/
theorem not_isAddJSet_empty {S : Type*} [AddCommSemigroup S] [Nonempty S] :
    ¬ IsAddJSet (∅ : Set S) := fun h ↦ by
  let _ : Nonempty (Multiplicative S) := ⟨Multiplicative.ofAdd (Classical.arbitrary S)⟩
  exact not_isJSet_empty (isJSet_multiplicative_iff_isAddJSet.mpr h)

private lemma blockIdx_injective {ι : Type} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι)) :
    Function.Injective (fun p : ℕ+ × ι ↦
      (⟨Fintype.card ι * ((p.1 : ℕ) - 1) + (e p.2).val + 1, Nat.succ_pos _⟩ : ℕ+)) := by
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  have hval : Fintype.card ι * ((n₁ : ℕ) - 1) + (e i₁).val =
      Fintype.card ι * ((n₂ : ℕ) - 1) + (e i₂).val := by
    have := congrArg PNat.val h; dsimp at this; omega
  clear h
  have hi₁ := (e i₁).isLt; have hi₂ := (e i₂).isLt
  have hn : (n₁ : ℕ) - 1 = (n₂ : ℕ) - 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.mul_le_mul_left (Fintype.card ι) hlt
      rw [Nat.mul_succ] at this; omega
    · have := Nat.mul_le_mul_left (Fintype.card ι) hgt
      rw [Nat.mul_succ] at this; omega
  have hn_eq : n₁ = n₂ := PNat.eq (by have := n₁.pos; have := n₂.pos; omega)
  have hi_eq : i₁ = i₂ := e.injective (Fin.ext (by rw [hn] at hval; omega))
  exact Prod.ext hn_eq hi_eq

private lemma nonemptyAddSum_block_split {S : Type*} [AddCommSemigroup S] {ι : Type} [Fintype ι]
    (hι : (Finset.univ : Finset ι).Nonempty) (blockIdx : ℕ+ × ι ↪ ℕ+)
    {H : Finset ℕ+} (hH : H.Nonempty) {act : Finset ι} (hact : act.Nonempty)
    (a : S) (f : ℕ+ → S) (rem : ℕ+ → ι → S) (v : ℕ+ → ι → S)
    (hact_eq : ∀ n ∈ H, ∀ i ∈ act, v n i = f (blockIdx (n, i)) + rem n i)
    (hfix_eq : ∀ n ∈ H, ∀ i ∉ act, v n i = rem n i) :
    a + H.nonemptyAddSum hH (fun n ↦ Finset.univ.nonemptyAddSum hι (v n)) =
      (a + H.nonemptyAddSum hH (fun n ↦ Finset.univ.nonemptyAddSum hι (rem n))) +
        ((H ×ˢ act).map blockIdx).nonemptyAddSum (hH.product hact).map f := by
  classical
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  simp only [ofAdd_add, WithOne.coe_mul, Finset.coe_ofAdd_nonemptyAddSum]
  have hinner : ∀ n ∈ H,
      (∏ i : ι, WithOne.coe (Multiplicative.ofAdd (v n i))) =
      (∏ i ∈ act, WithOne.coe (Multiplicative.ofAdd (f (blockIdx (n, i))))) *
        ∏ i : ι, WithOne.coe (Multiplicative.ofAdd (rem n i)) := by
    intro n hn
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ act)]
    have h1 : Finset.univ.filter (· ∈ act) = act := by ext; simp
    have h2 : (∏ i ∈ act, WithOne.coe (Multiplicative.ofAdd (v n i))) =
        (∏ i ∈ act, WithOne.coe (Multiplicative.ofAdd (f (blockIdx (n, i))))) *
          ∏ i ∈ act, WithOne.coe (Multiplicative.ofAdd (rem n i)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [hact_eq n hn i hi, ofAdd_add, WithOne.coe_mul]
    have h3 : (∏ i ∈ Finset.univ.filter (· ∉ act), WithOne.coe (Multiplicative.ofAdd (v n i))) =
        ∏ i ∈ Finset.univ.filter (· ∉ act), WithOne.coe (Multiplicative.ofAdd (rem n i)) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [hfix_eq n hn i (Finset.mem_filter.mp hi).2]
    rw [h1, h2, h3, mul_assoc]
    congr 1
    simpa [h1] using Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ act)
      (fun i ↦ WithOne.coe (Multiplicative.ofAdd (rem n i)))
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib, Finset.prod_map, Finset.prod_product]
  ac_rfl

/-- Partition regularity of additive $J$-sets in any additive commutative semigroup $S$, proved via
the Hales--Jewett theorem. -/
theorem IsAddJSet.or_of_union {S : Type*} [AddCommSemigroup S] {A₁ A₂ : Set S}
    (h : IsAddJSet (A₁ ∪ A₂)) : IsAddJSet A₁ ∨ IsAddJSet A₂ := by
  classical
  by_contra hnot; push Not at hnot; obtain ⟨hnot₁, hnot₂⟩ := hnot
  rw [isAddJSet_iff] at hnot₁ hnot₂; push Not at hnot₁ hnot₂
  obtain ⟨F₁, ⟨f₁₀, hf₁₀⟩, hF₁⟩ := hnot₁
  obtain ⟨F₂, ⟨f₂₀, hf₂₀⟩, hF₂⟩ := hnot₂
  obtain ⟨ι, hι_fin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (↥F₁ × ↥F₂) (Fin 2)
  have _ : Nonempty ι := let ⟨l₀, _⟩ := hHJ (fun _ ↦ 0); ⟨l₀.proper.choose⟩
  have hι_univ : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let blockIdx : ℕ+ × ι ↪ ℕ+ :=
    ⟨fun p ↦ ⟨Fintype.card ι * ((p.1 : ℕ) - 1) + (e p.2).val + 1, Nat.succ_pos _⟩,
      blockIdx_injective e⟩
  let g : (ι → ↥F₁ × ↥F₂) → (ℕ+ → S) := fun w n ↦
    Finset.univ.nonemptyAddSum hι_univ
      (fun i ↦ (w i).1.val (blockIdx (n, i)) + (w i).2.val (blockIdx (n, i)))
  let x₁₀ : ↥F₁ := ⟨f₁₀, hf₁₀⟩
  let x₂₀ : ↥F₂ := ⟨f₂₀, hf₂₀⟩
  have hG_ne : ((Finset.univ : Finset (ι → ↥F₁ × ↥F₂)).image g).Nonempty :=
    ⟨g (fun _ ↦ (x₁₀, x₂₀)), Finset.mem_image_of_mem g (Finset.mem_univ _)⟩
  obtain ⟨a, H, hH, hmem⟩ := h ((Finset.univ : Finset (ι → ↥F₁ × ↥F₂)).image g) hG_ne
  let C : (ι → ↥F₁ × ↥F₂) → Fin 2 := fun w ↦
    if a + H.nonemptyAddSum hH (g w) ∈ A₁ then 0 else 1
  obtain ⟨L, col, hL⟩ := hHJ C
  let act : Finset ι := Finset.univ.filter fun i ↦ L.idxFun i = none
  have hact : act.Nonempty :=
    let ⟨i₀, hi₀⟩ := L.proper; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let H' : Finset ℕ+ := (H ×ˢ act).map blockIdx
  have hH' : H'.Nonempty := (hH.product hact).map
  fin_cases col
  · let rem₁ : ℕ+ → ι → S := fun n i ↦ match L.idxFun i with
      | none => x₂₀.val (blockIdx (n, i))
      | some p => p.1.val (blockIdx (n, i)) + p.2.val (blockIdx (n, i))
    let a' : S := a + H.nonemptyAddSum hH (fun n ↦ Finset.univ.nonemptyAddSum hι_univ (rem₁ n))
    obtain ⟨f₁, hf₁, hf₁_not⟩ := hF₁ a' H' hH'
    let x₁ : ↥F₁ := ⟨f₁, hf₁⟩
    have heq : a + H.nonemptyAddSum hH (g (L (x₁, x₂₀))) = a' + H'.nonemptyAddSum hH' f₁ :=
      nonemptyAddSum_block_split hι_univ blockIdx hH hact a f₁ rem₁ _
        (fun n _ i hi ↦ by
          have hn : L.idxFun i = none := (Finset.mem_filter.mp hi).2
          simp only [Combinatorics.Line.coe_apply, hn, Option.getD_none, rem₁, x₁])
        (fun n _ i hi ↦ by
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp fun h0 ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          simp only [Combinatorics.Line.coe_apply, hp, Option.getD_some, rem₁])
    have hmemA₁ : a + H.nonemptyAddSum hH (g (L (x₁, x₂₀))) ∈ A₁ := by
      by_contra hnotA₁
      have hC1 : C (L (x₁, x₂₀)) = 1 := by simp [C, hnotA₁]
      exact absurd (hC1.symm.trans (hL (x₁, x₂₀))) (by decide)
    exact hf₁_not (heq ▸ hmemA₁)
  · let rem₂ : ℕ+ → ι → S := fun n i ↦ match L.idxFun i with
      | none => x₁₀.val (blockIdx (n, i))
      | some p => p.1.val (blockIdx (n, i)) + p.2.val (blockIdx (n, i))
    let a'' : S := a + H.nonemptyAddSum hH (fun n ↦ Finset.univ.nonemptyAddSum hι_univ (rem₂ n))
    obtain ⟨f₂, hf₂, hf₂_not⟩ := hF₂ a'' H' hH'
    let x₂ : ↥F₂ := ⟨f₂, hf₂⟩
    have heq : a + H.nonemptyAddSum hH (g (L (x₁₀, x₂))) = a'' + H'.nonemptyAddSum hH' f₂ :=
      nonemptyAddSum_block_split hι_univ blockIdx hH hact a f₂ rem₂ _
        (fun n _ i hi ↦ by
          have hn : L.idxFun i = none := (Finset.mem_filter.mp hi).2
          simp only [Combinatorics.Line.coe_apply, hn, Option.getD_none, rem₂, x₂, add_comm])
        (fun n _ i hi ↦ by
          obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.mp fun h0 ↦
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
          simp only [Combinatorics.Line.coe_apply, hp, Option.getD_some, rem₂])
    have hnotA₁ : a + H.nonemptyAddSum hH (g (L (x₁₀, x₂))) ∉ A₁ := fun hA₁ ↦ by
      have hC0 : C (L (x₁₀, x₂)) = 0 := by simp [C, hA₁]
      exact absurd (hC0.symm.trans (hL (x₁₀, x₂))) (by decide)
    have hmemU := hmem (g (L (x₁₀, x₂))) (Finset.mem_image_of_mem g (Finset.mem_univ _))
    exact hf₂_not (heq ▸ hmemU.resolve_left hnotA₁)

/-- Ultrafilter characterization of additive $J$-sets: in any nonempty additive commutative
semigroup $S$, $A$ is an additive $J$-set if and only if $A \in p$ for some $p \in J(S)$. -/
theorem isAddJSet_iff_exists_mem_addJUltrafilters {S : Type*} [AddCommSemigroup S] [Nonempty S]
    {A : Set S} : IsAddJSet A ↔ ∃ p ∈ Ultrafilter.addJUltrafilters S, A ∈ p :=
  ⟨fun hA ↦ SetFamily.exists_mem_ultrafilterSet_of_hasRamseyProperty
      (ℱ := {B : Set S | IsAddJSet B}) (fun _ _ hsub hB ↦ hB.mono hsub)
      not_isAddJSet_empty (fun _ _ hU ↦ hU.or_of_union) hA,
    fun ⟨_, hp, hAp⟩ ↦ hp A hAp⟩

/-- Equivalent intersection formulation of `Set.isAddJSet_iff_exists_mem_addJUltrafilters`. -/
theorem isAddJSet_iff_inter_addJUltrafilters_nonempty {S : Type*} [AddCommSemigroup S] [Nonempty S]
    {A : Set S} :
    IsAddJSet A ↔ ({p : Ultrafilter S | A ∈ p} ∩ Ultrafilter.addJUltrafilters S).Nonempty := by
  rw [isAddJSet_iff_exists_mem_addJUltrafilters]
  exact ⟨fun ⟨p, hp, hAp⟩ ↦ ⟨p, hAp, hp⟩, fun ⟨p, hAp, hp⟩ ↦ ⟨p, hp, hAp⟩⟩

/-- If `Set.leftAddPreimageSet x A` is an additive $J$-set, then $A$ is an additive $J$-set. -/
theorem IsAddJSet.of_leftAddPreimageSet {S : Type*} [AddCommSemigroup S] {x : S} {A : Set S}
    (h : IsAddJSet (leftAddPreimageSet x A)) : IsAddJSet A := fun F hF ↦
  let ⟨a, H, hH, hmem⟩ := h F hF
  ⟨x + a, H, hH, fun f hf ↦ by rw [add_assoc]; exact mem_leftAddPreimageSet_iff.mp (hmem f hf)⟩

/-- Left-translation preimage invariance of `Set.IsAddJSet` in an additive commutative group. -/
theorem IsAddJSet.leftAddPreimageSet {S : Type*} [AddCommGroup S] {A : Set S} (hA : IsAddJSet A)
    (x : S) : IsAddJSet (Set.leftAddPreimageSet x A) :=
  (show Set.leftAddPreimageSet (-x) (Set.leftAddPreimageSet x A) = A by ext; simp) ▸ hA
    |>.of_leftAddPreimageSet

/-- In an additive commutative group, `leftAddPreimageSet x A` is an additive $J$-set if and only
if $A$ is. -/
theorem isAddJSet_leftAddPreimageSet_iff {S : Type*} [AddCommGroup S] {A : Set S} (x : S) :
    IsAddJSet (Set.leftAddPreimageSet x A) ↔ IsAddJSet A :=
  ⟨IsAddJSet.of_leftAddPreimageSet, fun hA ↦ hA.leftAddPreimageSet x⟩

/-- Left-translation image invariance of `Set.IsAddJSet` in an additive commutative group. -/
theorem IsAddJSet.image_add_left {S : Type*} [AddCommGroup S] {A : Set S} (hA : IsAddJSet A)
    (x : S) : IsAddJSet ((x + ·) '' A) := by
  have hEq : (x + ·) '' A = Set.leftAddPreimageSet (-x) A := by
    ext y; simp only [Set.mem_image]
    exact ⟨fun ⟨a, ha, hay⟩ ↦ by rwa [mem_leftAddPreimageSet_iff, ← hay, neg_add_cancel_left],
      fun hy ↦ ⟨-x + y, hy, add_neg_cancel_left x y⟩⟩
  exact hEq ▸ hA.leftAddPreimageSet (-x)

/-- In an additive commutative group, `(x + ·) '' A` is an additive $J$-set if and only if $A$
is. -/
theorem isAddJSet_image_add_left_iff {S : Type*} [AddCommGroup S] {A : Set S} (x : S) :
    IsAddJSet ((x + ·) '' A) ↔ IsAddJSet A :=
  ⟨fun h ↦ (show (-x + ·) '' ((x + ·) '' A) = A by ext; simp) ▸ h.image_add_left (-x),
    fun h ↦ h.image_add_left x⟩

/-- In a left-cancellative additive commutative semigroup having an element $x_0$ with injective
positive multiples `AddSemigroup.pnsmul x₀`, no finite subset is an additive $J$-set. -/
theorem not_isAddJSet_finite_of_injective_pnsmul {S : Type*} [AddCommSemigroup S]
    [IsLeftCancelAdd S] {x₀ : S} (hx₀ : Function.Injective (AddSemigroup.pnsmul x₀))
    {A : Set S} (hA : A.Finite) : ¬ IsAddJSet A := by
  classical
  intro hJ
  let k : ℕ := hA.toFinset.card
  let seq : ℕ → ℕ+ → S := fun j _ ↦ AddSemigroup.pnsmul x₀ ⟨j + 1, Nat.succ_pos j⟩
  let F : Finset (ℕ+ → S) := (Finset.range (k + 1)).image seq
  have hF : F.Nonempty :=
    ⟨seq 0, Finset.mem_image_of_mem seq (Finset.mem_range.mpr (Nat.succ_pos k))⟩
  obtain ⟨a, H, hH, hmem⟩ := hJ F hF
  let m : ℕ+ := ⟨H.card, Finset.card_pos.mpr hH⟩
  let φ : Fin (k + 1) → ↥hA.toFinset := fun j ↦
    let nj : ℕ+ := ⟨j.val + 1, Nat.succ_pos j.val⟩
    ⟨a + AddSemigroup.pnsmul x₀ (nj * m), by
      rw [Set.Finite.mem_toFinset, AddSemigroup.pnsmul_mul, ← Finset.nonemptyAddSum_const H hH]
      exact hmem (seq j.val) (Finset.mem_image_of_mem seq (Finset.mem_range.mpr j.isLt))⟩
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    let ni : ℕ+ := ⟨i.val + 1, Nat.succ_pos i.val⟩
    let nj : ℕ+ := ⟨j.val + 1, Nat.succ_pos j.val⟩
    have hmul : ni * m = nj * m := hx₀ (add_left_cancel (congrArg Subtype.val hij))
    have hnat := congrArg PNat.val hmul
    rw [PNat.mul_coe, PNat.mul_coe] at hnat
    have heq := Nat.eq_of_mul_eq_mul_right m.pos hnat
    exact Fin.ext (by dsimp [ni, nj] at heq; omega)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  simp only [Fintype.card_fin, Fintype.card_coe, k] at hcard; omega

/-- In an additive commutative group having an element of infinite additive order, no finite subset
is an additive $J$-set. -/
theorem not_isAddJSet_finite {S : Type*} [AddCommGroup S]
    (hx₀ : ∃ x₀ : S, ∀ n : ℕ+, (n : ℕ) • x₀ ≠ 0) {A : Set S} (hA : A.Finite) : ¬ IsAddJSet A := by
  obtain ⟨x₀, hx₀⟩ := hx₀
  refine not_isAddJSet_finite_of_injective_pnsmul (x₀ := x₀) (fun m n hmn ↦ ?_) hA
  rw [AddSemigroup.pnsmul_eq_nsmul, AddSemigroup.pnsmul_eq_nsmul] at hmn
  by_contra hne
  rcases lt_or_gt_of_ne (fun h ↦ hne (PNat.eq h)) with hlt | hgt
  · let d : ℕ+ := ⟨(n : ℕ) - (m : ℕ), Nat.sub_pos_of_lt hlt⟩
    refine hx₀ d (add_left_cancel (a := (m : ℕ) • x₀) ?_)
    have hadd : (m : ℕ) + (d : ℕ) = (n : ℕ) := Nat.add_sub_of_le (le_of_lt hlt)
    rw [← add_nsmul, hadd, add_zero, hmn]
  · let d : ℕ+ := ⟨(m : ℕ) - (n : ℕ), Nat.sub_pos_of_lt hgt⟩
    refine hx₀ d (add_left_cancel (a := (n : ℕ) • x₀) ?_)
    have hadd : (n : ℕ) + (d : ℕ) = (m : ℕ) := Nat.add_sub_of_le (le_of_lt hgt)
    rw [← add_nsmul, hadd, add_zero, ← hmn]

end AddJSetProperties

end Set

namespace SetFamily

/-- The family of additive $J$-sets in an additive commutative semigroup has the Ramsey property. -/
theorem hasRamseyProperty_isAddJSet (S : Type*) [AddCommSemigroup S] :
    HasRamseyProperty {A : Set S | Set.IsAddJSet A} := fun _ _ h ↦ h.or_of_union

end SetFamily

namespace Ultrafilter

/-- In a left-cancellative additive commutative semigroup having an element with injective positive
multiples, every ultrafilter in `Ultrafilter.addJUltrafilters S` is nonprincipal. -/
theorem addJUltrafilters_subset_remainderSet_of_injective_pnsmul {S : Type*} [AddCommSemigroup S]
    [IsLeftCancelAdd S] {x₀ : S} (hx₀ : Function.Injective (AddSemigroup.pnsmul x₀)) :
    addJUltrafilters S ⊆ remainderSet S := fun _ hp ↦
  mem_remainderSet_iff_not_mem_of_finite.mpr fun _ hAfin hAp ↦
    Set.not_isAddJSet_finite_of_injective_pnsmul hx₀ hAfin (hp _ hAp)

/-- In an additive commutative group having an element of infinite additive order, every ultrafilter
in `Ultrafilter.addJUltrafilters S` is nonprincipal ($J(S) \subseteq \beta S^\ast$). -/
theorem addJUltrafilters_subset_remainderSet {S : Type*} [AddCommGroup S]
    (hx₀ : ∃ x₀ : S, ∀ n : ℕ+, (n : ℕ) • x₀ ≠ 0) :
    addJUltrafilters S ⊆ remainderSet S := fun _ hp ↦
  mem_remainderSet_iff_not_mem_of_finite.mpr fun _ hAfin hAp ↦
    Set.not_isAddJSet_finite hx₀ hAfin (hp _ hAp)

end Ultrafilter

/-! ### 2. Additive $C$-Sets, Ultrafilter Characterization, and the Central Sets Theorem -/

namespace Set

section CSetDefs

/-- A subset $A \subseteq S$ of an additive commutative semigroup $S$ is an *additive $C$-set* if
there exist maps $\alpha$ and $H$ assigning to each nonempty finite set $F \subset S^{\mathbb{N}_+}$
an element $\alpha(F) \in S$ and a nonempty finite set $H(F) \subset \mathbb{N}_+$ with
$\max H(F) < \min H(G)$ whenever $\emptyset \neq F \subsetneq G$, such that every chain sum
$\sum_{i=1}^m (\alpha(G_i) + \sum_{t \in H(G_i)} f_i(t))$ along strictly increasing nonempty finite
sets $G_1 \subsetneq \dots \subsetneq G_m$ with $f_i \in G_i$ lies in $A$. -/
def IsAddCSet {S : Type*} [AddCommSemigroup S] (A : Set S) : Prop :=
  ∃ (α : Finset (ℕ+ → S) → S) (H : Finset (ℕ+ → S) → Finset ℕ+)
    (hH : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty),
    (∀ F G : Finset (ℕ+ → S), F.Nonempty → F ⊂ G → ∀ s ∈ H F, ∀ t ∈ H G, s < t) ∧
    (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ+ → S)) (f : Fin m → (ℕ+ → S))
      (hG : ∀ i, (G i).Nonempty),
      (∀ i j : Fin m, i < j → G i ⊂ G j) → (∀ i, f i ∈ G i) →
      (Finset.univ : Finset (Fin m)).nonemptyAddSum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum (hH (G i) (hG i)) (f i)) ∈ A)

/-- Definitional unfolding of `Set.IsAddCSet`. -/
theorem isAddCSet_def {S : Type*} [AddCommSemigroup S] (A : Set S) :
    IsAddCSet A =
      (∃ (α : Finset (ℕ+ → S) → S) (H : Finset (ℕ+ → S) → Finset ℕ+)
        (hH : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty),
        (∀ F G : Finset (ℕ+ → S), F.Nonempty → F ⊂ G → ∀ s ∈ H F, ∀ t ∈ H G, s < t) ∧
        (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ+ → S)) (f : Fin m → (ℕ+ → S))
          (hG : ∀ i, (G i).Nonempty),
          (∀ i j : Fin m, i < j → G i ⊂ G j) → (∀ i, f i ∈ G i) →
          (Finset.univ : Finset (Fin m)).nonemptyAddSum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum (hH (G i) (hG i)) (f i)) ∈ A)) := rfl

/-- Unfolding equivalence for `Set.IsAddCSet`. -/
theorem isAddCSet_iff {S : Type*} [AddCommSemigroup S] {A : Set S} :
    IsAddCSet A ↔
      ∃ (α : Finset (ℕ+ → S) → S) (H : Finset (ℕ+ → S) → Finset ℕ+)
        (hH : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty),
        (∀ F G : Finset (ℕ+ → S), F.Nonempty → F ⊂ G → ∀ s ∈ H F, ∀ t ∈ H G, s < t) ∧
        (∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ+ → S)) (f : Fin m → (ℕ+ → S))
          (hG : ∀ i, (G i).Nonempty),
          (∀ i j : Fin m, i < j → G i ⊂ G j) → (∀ i, f i ∈ G i) →
          (Finset.univ : Finset (Fin m)).nonemptyAddSum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum (hH (G i) (hG i)) (f i)) ∈ A) := Iff.rfl

/-- Supersets of additive $C$-sets are additive $C$-sets. -/
theorem IsAddCSet.mono {S : Type*} [AddCommSemigroup S] {A B : Set S} (hA : IsAddCSet A)
    (hAB : A ⊆ B) : IsAddCSet B :=
  let ⟨α, H, hH, hlt, hsum⟩ := hA
  ⟨α, H, hH, hlt, fun m hm G f hG hinc hf ↦ hAB (hsum m hm G f hG hinc hf)⟩

/-- In a nonempty additive commutative semigroup, `Set.univ` is an additive $C$-set. -/
@[simp]
theorem isAddCSet_univ {S : Type*} [AddCommSemigroup S] [Nonempty S] :
    IsAddCSet (Set.univ : Set S) := by
  let cardP : Finset (ℕ+ → S) → ℕ+ := fun F ↦ ⟨F.card + 1, Nat.succ_pos _⟩
  let H : Finset (ℕ+ → S) → Finset ℕ+ := fun F ↦ {cardP F}
  refine ⟨fun _ ↦ Classical.arbitrary S, H,
    fun _ _ ↦ Finset.singleton_nonempty _, fun F G _ hFG s hs t ht ↦ ?_,
    fun _ _ _ _ _ _ _ ↦ Set.mem_univ _⟩
  simp only [H, Finset.mem_singleton] at hs ht
  subst hs; subst ht
  exact (PNat.coe_lt_coe _ _).mp (Nat.add_lt_add_right (Finset.card_lt_card hFG) 1)

/-- In any additive commutative semigroup, the empty set is not an additive $C$-set. -/
@[simp]
theorem not_isAddCSet_empty {S : Type*} [AddCommSemigroup S] : ¬ IsAddCSet (∅ : Set S) := by
  rintro ⟨α, H, hH, _, hsum⟩
  exact hsum 1 Nat.zero_lt_one (fun _ ↦ {fun _ ↦ α ∅}) (fun _ ↦ fun _ ↦ α ∅)
    (fun _ ↦ Finset.singleton_nonempty _) (fun i j hij ↦ absurd hij (by omega))
    (fun _ ↦ Finset.mem_singleton_self _)

end CSetDefs

section CSetCharacterization

open scoped PaperLib.UltrafilterSemigroup
open PaperLib.Set (IsAddCentralSet isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent)

private structure PartialCSetData {S : Type*} [AddCommSemigroup S]
    (p : Ultrafilter S) (A : Set S) (n : ℕ) where
  α : Finset (ℕ+ → S) → S
  H : Finset (ℕ+ → S) → Finset ℕ+
  hH : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H F).Nonempty
  hlt : ∀ F G : Finset (ℕ+ → S), F.Nonempty → F ⊂ G → G.card ≤ n →
    ∀ s ∈ H F, ∀ t ∈ H G, s < t
  hsum : ∀ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ+ → S)) (f : Fin m → (ℕ+ → S))
    (hG : ∀ i, (G i).Nonempty), (∀ i j : Fin m, i < j → G i ⊂ G j) → (∀ i, f i ∈ G i) →
    (G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).card ≤ n →
    (Finset.univ : Finset (Fin m)).nonemptyAddSum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum (hH (G i) (hG i)) (f i)) ∈
      Ultrafilter.betaAddStar p A

private lemma nonemptyAddSum_fin_succ {S : Type*} [AddCommSemigroup S] (k : ℕ)
    (u : Fin (k + 2) → S) :
    (Finset.univ : Finset (Fin (k + 2))).nonemptyAddSum Finset.univ_nonempty u =
      (Finset.univ : Finset (Fin (k + 1))).nonemptyAddSum Finset.univ_nonempty
        (fun i ↦ u i.castSucc) + u (Fin.last (k + 1)) := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [ofAdd_add, WithOne.coe_mul, Finset.coe_ofAdd_nonemptyAddSum,
    Finset.coe_ofAdd_nonemptyAddSum, Fin.prod_univ_castSucc]

private lemma nonemptyAddSum_fin_add {S : Type*} [AddCommSemigroup S] {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (u : Fin (m₁ + m₂) → S) :
    (Finset.univ : Finset (Fin (m₁ + m₂))).nonemptyAddSum
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.add_pos_left hm₁ m₂⟩⟩) u =
      (Finset.univ : Finset (Fin m₁)).nonemptyAddSum
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm₁⟩⟩) (fun i ↦ u (Fin.castAdd m₂ i)) +
      (Finset.univ : Finset (Fin m₂)).nonemptyAddSum
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm₂⟩⟩) (fun j ↦ u (Fin.natAdd m₁ j)) := by
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [ofAdd_add, WithOne.coe_mul, Finset.coe_ofAdd_nonemptyAddSum,
    Finset.coe_ofAdd_nonemptyAddSum, Finset.coe_ofAdd_nonemptyAddSum, Fin.prod_univ_add]

private lemma nonemptyAddSum_fin_one {S : Type*} [AddCommSemigroup S] (u : Fin 1 → S) :
    (Finset.univ : Finset (Fin 1)).nonemptyAddSum
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.zero_lt_one⟩⟩) u = u ⟨0, Nat.zero_lt_one⟩ := by
  have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.zero_lt_one⟩} := by
    ext i; simp [Fin.eq_zero i]
  exact (Finset.nonemptyAddSum_congr (hH₂ := Finset.singleton_nonempty _) huniv
    fun _ _ ↦ rfl).trans (Finset.nonemptyAddSum_singleton _ _ _)

private lemma card_chain_le_of_ssubset {α : Type*} {m : ℕ} (hm : 0 < m) {G : Fin m → Finset α}
    {F : Finset α} (hG : ∀ i, (G i).Nonempty) (hinc : ∀ i j : Fin m, i < j → G i ⊂ G j)
    (hlast : G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ ⊂ F) : m < F.card := by
  have hcard_ge : ∀ (j : ℕ) (hj : j < m), j + 1 ≤ (G ⟨j, hj⟩).card := by
    intro j
    induction j with
    | zero => intro hj; exact Finset.card_pos.mpr (hG ⟨0, hj⟩)
    | succ j ih =>
      intro hj
      have hlt : (G ⟨j, Nat.lt_of_succ_lt hj⟩).card < (G ⟨j + 1, hj⟩).card :=
        Finset.card_lt_card (hinc ⟨j, Nat.lt_of_succ_lt hj⟩ ⟨j + 1, hj⟩ (Nat.lt_succ_self j))
      have := ih (Nat.lt_of_succ_lt hj); omega
  have h1 := hcard_ge (m - 1) (Nat.sub_lt hm Nat.zero_lt_one)
  have h2 := Finset.card_lt_card hlast
  omega

private lemma partialCSetData_step {S : Type*} [AddCommSemigroup S]
    {p : Ultrafilter S} (hp : p ∈ Ultrafilter.addJUltrafilters S) (hpp : p + p = p)
    {A : Set S} (hAp : A ∈ p) (n : ℕ) (d : PartialCSetData p A n) :
    ∃ d' : PartialCSetData p A (n + 1),
      ∀ F : Finset (ℕ+ → S), F.card ≤ n → d'.α F = d.α F ∧ d'.H F = d.H F := by
  classical
  have hAstar := Ultrafilter.betaAddStar_mem_of_add_self hpp hAp
  have hchoose : ∀ F : Finset (ℕ+ → S), F.card = n + 1 →
      ∃ (a : S) (K : Finset ℕ+), ∃ hK : K.Nonempty,
        (∀ L : Finset (ℕ+ → S), L.Nonempty → L ⊂ F → ∀ s ∈ d.H L, ∀ t ∈ K, s < t) ∧
        (∀ f ∈ F, a + K.nonemptyAddSum hK f ∈ Ultrafilter.betaAddStar p A) ∧
        (∀ (k : ℕ) (hk : 0 < k) (G : Fin k → Finset (ℕ+ → S)) (g : Fin k → (ℕ+ → S))
          (hG : ∀ i, (G i).Nonempty), (∀ i j : Fin k, i < j → G i ⊂ G j) →
          G ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⊂ F → (∀ i, g i ∈ G i) → ∀ f ∈ F,
            (Finset.univ : Finset (Fin k)).nonemptyAddSum
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
              (fun i ↦ d.α (G i) + (d.H (G i)).nonemptyAddSum (d.hH (G i) (hG i)) (g i)) +
              (a + K.nonemptyAddSum hK f) ∈ Ultrafilter.betaAddStar p A) := by
    intro F hFcard
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let Kprev : Finset (Finset (ℕ+ → S)) := F.powerset.filter fun L ↦ L.Nonempty ∧ L ⊂ F
    let Mset : Finset ℕ+ := insert 1 (Kprev.biUnion d.H)
    let M : ℕ+ := Mset.max' (Finset.insert_nonempty _ _)
    let E : Set S := {x : S |
      ∃ (k : ℕ) (hk : 0 < k) (G : Fin k → Finset (ℕ+ → S)) (g : Fin k → (ℕ+ → S))
        (hG : ∀ i, (G i).Nonempty), (∀ i j : Fin k, i < j → G i ⊂ G j) ∧
        G ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ ⊂ F ∧ (∀ i, g i ∈ G i) ∧
        x = (Finset.univ : Finset (Fin k)).nonemptyAddSum (Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩)
          (fun i ↦ d.α (G i) + (d.H (G i)).nonemptyAddSum (d.hH (G i) (hG i)) (g i))}
    have hE_fin : E.Finite := by
      let idxType := Σ k : Fin (n + 1), (Fin (k.val + 1) → ↥Kprev) × (Fin (k.val + 1) → ↥F)
      let eval : idxType → S := fun ⟨k, G, g⟩ ↦
        (Finset.univ : Finset (Fin (k.val + 1))).nonemptyAddSum Finset.univ_nonempty
          (fun i ↦ d.α (G i).val + (d.H (G i).val).nonemptyAddSum
            (d.hH (G i).val (Finset.mem_filter.mp (G i).property).2.1) (g i).val)
      refine (Set.finite_range eval).subset fun x ⟨k, hk, G, g, hG, hinc, hlast, hg, hx⟩ ↦ ?_
      have hsubF : ∀ i : Fin k, G i ⊂ F := fun i ↦ by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with heq | hlt
        · exact (Fin.ext heq : i = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) ▸ hlast
        · exact (hinc i ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ hlt).trans hlast
      have hk_lt : k < n + 1 := hFcard ▸ card_chain_le_of_ssubset hk hG hinc hlast
      let k' : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hk_eq : k'.val + 1 = k := by dsimp [k']; omega
      let G' : Fin (k'.val + 1) → ↥Kprev := fun i ↦
        let i' : Fin k := i.cast hk_eq
        ⟨G i', Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (hsubF i').subset, hG i', hsubF i'⟩⟩
      let g' : Fin (k'.val + 1) → ↥F := fun i ↦ ⟨g (i.cast hk_eq), (hsubF _).subset (hg _)⟩
      refine ⟨⟨k', G', g'⟩, ?_⟩
      rw [hx]; dsimp only [eval, G', g']
      let eFin : Fin (k'.val + 1) ↪ Fin k := (finCongr hk_eq).toEmbedding
      have hmap_univ : (Finset.univ : Finset (Fin (k'.val + 1))).map eFin = Finset.univ := by
        ext i; simp only [Finset.mem_map, Finset.mem_univ, true_and, iff_true, eFin]
        exact ⟨(finCongr hk_eq).symm i, by simp⟩
      rw [← Finset.nonemptyAddSum_congr (hH₁ := Finset.univ_nonempty.map) hmap_univ
        (fun _ _ ↦ rfl), Finset.nonemptyAddSum_map _ Finset.univ_nonempty eFin]
      rfl
    have hE_sub : ∀ x ∈ E, x ∈ Ultrafilter.betaAddStar p A := by
      rintro x ⟨k, hk, G, g, hG, hinc, hlast, hg, rfl⟩
      exact d.hsum k hk G g hG hinc hg (by have := Finset.card_lt_card hlast; omega)
    let B : Set S := Ultrafilter.betaAddStar p A ∩
      ⋂ x ∈ E, leftAddPreimageSet x (Ultrafilter.betaAddStar p A)
    have hBp : B ∈ p := Filter.inter_mem hAstar <|
      (Filter.biInter_mem hE_fin).mpr fun x hx ↦
        Ultrafilter.leftAddPreimageSet_betaAddStar_mem hpp (hE_sub x hx)
    let shift : (ℕ+ → S) → (ℕ+ → S) := fun f t ↦ f (t + M)
    obtain ⟨a, H₀, hH₀, hH₀_mem⟩ := hp B hBp (F.image shift) (hFne.image shift)
    let addM : ℕ+ ↪ ℕ+ := ⟨fun t ↦ t + M, fun _ _ h ↦ add_right_cancel h⟩
    let K : Finset ℕ+ := H₀.map addM
    have hK : K.Nonempty := hH₀.map
    refine ⟨a, K, hK, fun L hLne hLF s hs t ht ↦ ?_, fun f hf ↦ ?_,
      fun k hk G g hG hinc hlast hg f hf ↦ ?_⟩
    · have hsM : s ≤ M := Finset.le_max' Mset s <| Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.mpr ⟨L, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr hLF.subset, hLne, hLF⟩, hs⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp ht
      exact lt_of_le_of_lt hsM ((PNat.coe_lt_coe _ _).mp
        (by change (M : ℕ) < (u : ℕ) + (M : ℕ); have := u.pos; omega))
    · rw [Finset.nonemptyAddSum_map H₀ hH₀ addM hK f]
      exact (hH₀_mem (shift f) (Finset.mem_image_of_mem shift hf)).1
    · rw [Finset.nonemptyAddSum_map H₀ hH₀ addM hK f]
      exact mem_leftAddPreimageSet_iff.mp <| Set.mem_iInter₂.mp
        (hH₀_mem (shift f) (Finset.mem_image_of_mem shift hf)).2 _
        ⟨k, hk, G, g, hG, hinc, hlast, hg, rfl⟩
  let α' : Finset (ℕ+ → S) → S := fun F ↦
    if hF : F.card = n + 1 then (hchoose F hF).choose else d.α F
  let H' : Finset (ℕ+ → S) → Finset ℕ+ := fun F ↦
    if hF : F.card = n + 1 then (hchoose F hF).choose_spec.choose else d.H F
  have hH' : ∀ F : Finset (ℕ+ → S), F.Nonempty → (H' F).Nonempty := fun F hFne ↦ by
    dsimp only [H']; split_ifs with hF
    · exact (hchoose F hF).choose_spec.choose_spec.choose
    · exact d.hH F hFne
  have hagree : ∀ F : Finset (ℕ+ → S), F.card ≤ n → α' F = d.α F ∧ H' F = d.H F := fun F hF ↦ by
    have hne : F.card ≠ n + 1 := by omega
    dsimp only [α', H']; split_ifs <;> [contradiction; exact ⟨rfl, rfl⟩]
  refine ⟨⟨α', H', hH', fun F G hFne hFG hGcard s hs t ht ↦ ?_,
      fun m hm G f hG hinc hf hlastCard ↦ ?_⟩, hagree⟩
  · have hFcard : F.card ≤ n := by have := Finset.card_lt_card hFG; omega
    rw [(hagree F hFcard).2] at hs
    by_cases hGn : G.card ≤ n
    · rw [(hagree G hGn).2] at ht; exact d.hlt F G hFne hFG hGn s hs t ht
    · have hGeq : G.card = n + 1 := by omega
      have hH'G : H' G = (hchoose G hGeq).choose_spec.choose := by
        dsimp only [H']; split_ifs; rfl
      rw [hH'G] at ht
      exact (hchoose G hGeq).choose_spec.choose_spec.choose_spec.1 F hFne hFG s hs t ht
  · by_cases hlastLe : (G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).card ≤ n
    · have hall : ∀ i : Fin m, (G i).card ≤ n := fun i ↦ by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with heq | hlt
        · exact (Fin.ext heq : i = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ▸ hlastLe
        · exact le_trans (le_of_lt (Finset.card_lt_card (hinc i _ hlt))) hlastLe
      have hcongr : (Finset.univ : Finset (Fin m)).nonemptyAddSum
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ α' (G i) + (H' (G i)).nonemptyAddSum (hH' (G i) (hG i)) (f i)) =
          (Finset.univ : Finset (Fin m)).nonemptyAddSum
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun i ↦ d.α (G i) + (d.H (G i)).nonemptyAddSum (d.hH (G i) (hG i)) (f i)) :=
        Finset.nonemptyAddSum_congr rfl fun i _ ↦ by
          obtain ⟨hαi, hHi⟩ := hagree (G i) (hall i)
          rw [hαi, Finset.nonemptyAddSum_congr hHi fun _ _ ↦ rfl]
      rw [hcongr]; exact d.hsum m hm G f hG hinc hf hlastLe
    · have hlastEq : (G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).card = n + 1 := by omega
      have hα_last : α' (G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
          (hchoose _ hlastEq).choose := by dsimp only [α']; split_ifs; rfl
      have hH_last : H' (G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) =
          (hchoose _ hlastEq).choose_spec.choose := by dsimp only [H']; split_ifs; rfl
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
      · rw [nonemptyAddSum_fin_one, hα_last, Finset.nonemptyAddSum_congr hH_last fun _ _ ↦ rfl]
        exact (hchoose _ hlastEq).choose_spec.choose_spec.choose_spec.2.1 _ (hf _)
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
        rw [nonemptyAddSum_fin_succ]
        have hprefix_sub : ∀ i : Fin (k + 1), G i.castSucc ⊂ G (Fin.last (k + 1)) := fun i ↦
          hinc i.castSucc (Fin.last (k + 1)) i.isLt
        have hprefix_congr : (Finset.univ : Finset (Fin (k + 1))).nonemptyAddSum
              Finset.univ_nonempty
              (fun i ↦ α' (G i.castSucc) +
                (H' (G i.castSucc)).nonemptyAddSum (hH' _ (hG _)) (f i.castSucc)) =
            (Finset.univ : Finset (Fin (k + 1))).nonemptyAddSum Finset.univ_nonempty
              (fun i ↦ d.α (G i.castSucc) +
                (d.H (G i.castSucc)).nonemptyAddSum (d.hH _ (hG _)) (f i.castSucc)) :=
          Finset.nonemptyAddSum_congr rfl fun i _ ↦ by
            have hcard_i : (G i.castSucc).card ≤ n := by
              have := Finset.card_lt_card (hprefix_sub i)
              have hle : Fin.last (k + 1) = ⟨k + 2 - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := rfl
              rw [hle] at this; omega
            obtain ⟨hαi, hHi⟩ := hagree (G i.castSucc) hcard_i
            rw [hαi, Finset.nonemptyAddSum_congr hHi fun _ _ ↦ rfl]
        have hlast_eq : Fin.last (k + 1) = ⟨k + 2 - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := rfl
        rw [hprefix_congr, hlast_eq, hα_last, Finset.nonemptyAddSum_congr hH_last fun _ _ ↦ rfl]
        exact (hchoose _ hlastEq).choose_spec.choose_spec.choose_spec.2.2
          (k + 1) (Nat.succ_pos k) (fun i ↦ G i.castSucc) (fun i ↦ f i.castSucc)
          (fun i ↦ hG i.castSucc) (fun i j hij ↦ hinc i.castSucc j.castSucc hij)
          (hprefix_sub ⟨k, Nat.lt_succ_self k⟩) (fun i ↦ hf i.castSucc) _ (hf _)

private lemma isAddCSet_of_exists_idempotent_mem_addJUltrafilters {S : Type*}
    [AddCommSemigroup S] {A : Set S}
    (h : ∃ p ∈ Ultrafilter.addJUltrafilters S, p + p = p ∧ A ∈ p) : IsAddCSet A := by
  obtain ⟨p, hp, hpp, hAp⟩ := h
  let d₀ : PartialCSetData p A 0 :=
    { α := fun _ ↦ (Ultrafilter.nonempty_of_mem hAp).some
      H := fun _ ↦ {1}
      hH := fun _ _ ↦ Finset.singleton_nonempty 1
      hlt := fun _ _ _ hFG hG0 ↦ by have := Finset.card_lt_card hFG; omega
      hsum := fun m hm G _ hG _ _ hlast0 ↦ by
        have := Finset.card_pos.mpr (hG ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩); omega }
  let tower : (n : ℕ) → PartialCSetData p A n :=
    Nat.rec d₀ fun n dn ↦ (partialCSetData_step hp hpp hAp n dn).choose
  have hcoh : ∀ {n m : ℕ}, n ≤ m → ∀ F : Finset (ℕ+ → S), F.card ≤ n →
      (tower m).α F = (tower n).α F ∧ (tower m).H F = (tower n).H F := by
    intro n m hnm F hFn
    induction hnm with
    | refl => exact ⟨rfl, rfl⟩
    | @step k hnk ih =>
      obtain ⟨h1, h2⟩ := (partialCSetData_step hp hpp hAp k (tower k)).choose_spec F
        (le_trans hFn hnk)
      exact ⟨h1.trans ih.1, h2.trans ih.2⟩
  refine ⟨fun F ↦ (tower F.card).α F, fun F ↦ (tower F.card).H F,
    fun F hF ↦ (tower F.card).hH F hF, fun F G hFne hFG s hs t ht ↦ ?_,
    fun m hm G f hG hinc hf ↦ ?_⟩
  · dsimp only at hs ht
    rw [← (hcoh (le_of_lt (Finset.card_lt_card hFG)) F le_rfl).2] at hs
    exact (tower G.card).hlt F G hFne hFG le_rfl s hs t ht
  · let N : ℕ := (G ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).card
    have hall : ∀ i : Fin m, (G i).card ≤ N := fun i ↦ by
      rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt i.isLt) with heq | hlt
      · exact (Fin.ext heq : i = ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) ▸ le_rfl
      · exact le_of_lt (Finset.card_lt_card (hinc i _ hlt))
    have hcongr : (Finset.univ : Finset (Fin m)).nonemptyAddSum
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i ↦ (tower (G i).card).α (G i) +
            ((tower (G i).card).H (G i)).nonemptyAddSum
              ((tower (G i).card).hH (G i) (hG i)) (f i)) =
        (Finset.univ : Finset (Fin m)).nonemptyAddSum
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i ↦ (tower N).α (G i) +
            ((tower N).H (G i)).nonemptyAddSum ((tower N).hH (G i) (hG i)) (f i)) :=
      Finset.nonemptyAddSum_congr rfl fun i _ ↦ by
        obtain ⟨hαi, hHi⟩ := hcoh (hall i) (G i) le_rfl
        rw [← hαi, Finset.nonemptyAddSum_congr hHi.symm fun _ _ ↦ rfl]
    rw [hcongr]
    exact Ultrafilter.betaAddStar_subset p A ((tower N).hsum m hm G f hG hinc hf le_rfl)

private lemma exists_idempotent_mem_addJUltrafilters_of_isAddCSet {S : Type*}
    [AddCommSemigroup S] {A : Set S} (hA : IsAddCSet A) :
    ∃ p ∈ Ultrafilter.addJUltrafilters S, p + p = p ∧ A ∈ p := by
  classical
  obtain ⟨α, H, hH, _, hsum⟩ := hA
  have _ : Nonempty S := ⟨α ∅⟩
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · let x₀ : S := α ∅
    have hmemA : x₀ ∈ A := by
      have h1 := hsum 1 Nat.zero_lt_one (fun _ ↦ {fun _ ↦ x₀}) (fun _ ↦ fun _ ↦ x₀)
        (fun _ ↦ Finset.singleton_nonempty _) (fun i j hij ↦ absurd hij (by omega))
        (fun _ ↦ Finset.mem_singleton_self _)
      exact Subsingleton.elim _ x₀ ▸ h1
    refine ⟨pure x₀, fun B hB ↦ ?_, ?_, Ultrafilter.mem_pure.mpr hmemA⟩
    · have hBuniv : B = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim x₀ y ▸ Ultrafilter.mem_pure.mp hB
      exact hBuniv ▸ isAddJSet_univ
    · rw [Ultrafilter.pure_add_pure, Subsingleton.elim (x₀ + x₀) x₀]
  · have _ : Infinite (ℕ+ → S) := by
      obtain ⟨s₁, s₂, hne⟩ := exists_pair_ne S
      refine Infinite.of_injective (fun n : ℕ+ ↦ fun k : ℕ+ ↦ if k = n then s₁ else s₂)
        fun n₁ n₂ h ↦ by_contra fun hneq ↦ by
          have h1 := congrFun h n₁; simp [hneq, hne] at h1
    let T : Finset (ℕ+ → S) → Set S := fun F ↦
      {x : S | ∃ (m : ℕ) (hm : 0 < m) (G : Fin m → Finset (ℕ+ → S)) (f : Fin m → (ℕ+ → S))
        (hG : ∀ i, (G i).Nonempty), F ⊂ G ⟨0, hm⟩ ∧ (∀ i j : Fin m, i < j → G i ⊂ G j) ∧
        (∀ i, f i ∈ G i) ∧ x = (Finset.univ : Finset (Fin m)).nonemptyAddSum
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
          (fun i ↦ α (G i) + (H (G i)).nonemptyAddSum (hH (G i) (hG i)) (f i))}
    have hT_sub : ∀ F, T F ⊆ A := fun _ _ ⟨m, hm, G, f, hG, _, hinc, hf, hx⟩ ↦
      hx ▸ hsum m hm G f hG hinc hf
    have hT_anti : ∀ {F₁ F₂ : Finset (ℕ+ → S)}, F₁ ⊆ F₂ → T F₂ ⊆ T F₁ :=
      fun hsub _ ⟨m, hm, G, f, hG, hF₂G, hinc, hf, hx⟩ ↦
        ⟨m, hm, G, f, hG, ssubset_of_subset_of_ssubset hsub hF₂G, hinc, hf, hx⟩
    have hT_J : ∀ F : Finset (ℕ+ → S), IsAddJSet (T F) := fun F E _ ↦ by
      obtain ⟨g₀, _, hg₀⟩ := Set.infinite_univ.exists_notMem_finset (F ∪ E)
      let G₀ : Finset (ℕ+ → S) := insert g₀ (F ∪ E)
      have hG₀ne : G₀.Nonempty := Finset.insert_nonempty _ _
      have hFG₀ : F ⊂ G₀ := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left.trans (Finset.subset_insert _ _), fun heq ↦
          hg₀ (Finset.mem_union_left E (heq ▸ Finset.mem_insert_self g₀ _))⟩
      refine ⟨α G₀, H G₀, hH G₀ hG₀ne, fun f hf ↦
        ⟨1, Nat.zero_lt_one, fun _ ↦ G₀, fun _ ↦ f, fun _ ↦ hG₀ne, hFG₀,
          fun i j hij ↦ absurd hij (by omega),
          fun _ ↦ Finset.mem_insert_of_mem (Finset.mem_union_right F hf),
          (nonemptyAddSum_fin_one fun _ ↦ α G₀ + (H G₀).nonemptyAddSum (hH G₀ hG₀ne) f).symm⟩⟩
    let K : Finset (ℕ+ → S) → Set (Ultrafilter S) := fun F ↦
      {p : Ultrafilter S | T F ∈ p} ∩ Ultrafilter.addJUltrafilters S
    let U : Set (Ultrafilter S) := ⋂ F : Finset (ℕ+ → S), K F
    have hK_closed : ∀ F, IsClosed (K F) := fun F ↦
      (ultrafilter_isClosed_basic (T F)).inter (Ultrafilter.isClosed_addJUltrafilters S)
    have hU_ne : U.Nonempty :=
      IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
        (fun F₁ F₂ ↦ ⟨F₁ ∪ F₂,
          Set.inter_subset_inter_left _ (fun _ hp ↦ Filter.mem_of_superset hp
            (hT_anti Finset.subset_union_left)),
          Set.inter_subset_inter_left _ (fun _ hp ↦ Filter.mem_of_superset hp
            (hT_anti Finset.subset_union_right))⟩)
        (fun F ↦ isAddJSet_iff_inter_addJUltrafilters_nonempty.mp (hT_J F))
        (fun F ↦ (hK_closed F).isCompact) hK_closed
    have hU_add : ∀ p ∈ U, ∀ q ∈ U, p + q ∈ U := fun p hp q hq ↦
      Set.mem_iInter.mpr fun F ↦ ⟨by
        rw [Set.mem_ofPred_eq, Ultrafilter.mem_add_iff_leftAddPreimageSet]
        refine Filter.mem_of_superset (Set.mem_iInter.mp hp F).1 ?_
        rintro _ ⟨m₁, hm₁, G₁, f₁, hG₁, hFG₁, hinc₁, hf₁, rfl⟩
        let F' := G₁ ⟨m₁ - 1, Nat.sub_lt hm₁ Nat.zero_lt_one⟩
        refine Filter.mem_of_superset (Set.mem_iInter.mp hq F').1 ?_
        rintro _ ⟨m₂, hm₂, G₂, f₂, hG₂, hF'G₂, hinc₂, hf₂, rfl⟩
        rw [mem_leftAddPreimageSet_iff]
        let G : Fin (m₁ + m₂) → Finset (ℕ+ → S) := fun i ↦
          if hi : i.val < m₁ then G₁ ⟨i.val, hi⟩ else G₂ ⟨i.val - m₁, by omega⟩
        let f : Fin (m₁ + m₂) → (ℕ+ → S) := fun i ↦
          if hi : i.val < m₁ then f₁ ⟨i.val, hi⟩ else f₂ ⟨i.val - m₁, by omega⟩
        have hG : ∀ i, (G i).Nonempty := fun i ↦ by
          dsimp only [G]; split_ifs with hi
          · exact hG₁ ⟨i.val, hi⟩
          · exact hG₂ ⟨i.val - m₁, by omega⟩
        have hG0 : G ⟨0, Nat.add_pos_left hm₁ m₂⟩ = G₁ ⟨0, hm₁⟩ := by
          simp [G, hm₁]
        have hinc : ∀ i j : Fin (m₁ + m₂), i < j → G i ⊂ G j := fun i j hij ↦ by
          dsimp only [G]; split_ifs with hi hj hj
          · exact hinc₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
          · have h1 : G₁ ⟨i.val, hi⟩ ⊆ F' := by
              rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hi) with heq | hlt
              · exact (Fin.ext heq : (⟨i.val, hi⟩ : Fin m₁) =
                  ⟨m₁ - 1, Nat.sub_lt hm₁ Nat.zero_lt_one⟩) ▸ subset_rfl
              · exact (hinc₁ ⟨i.val, hi⟩ _ hlt).subset
            have h2 : G₂ ⟨0, hm₂⟩ ⊆ G₂ ⟨j.val - m₁, by omega⟩ := by
              rcases eq_or_lt_of_le (Nat.zero_le (j.val - m₁)) with heq | hlt
              · exact (Fin.ext heq.symm : (⟨j.val - m₁, by omega⟩ : Fin m₂) =
                  ⟨0, hm₂⟩) ▸ subset_rfl
              · exact (hinc₂ ⟨0, hm₂⟩ ⟨j.val - m₁, by omega⟩ hlt).subset
            exact ssubset_of_subset_of_ssubset h1 (ssubset_of_ssubset_of_subset hF'G₂ h2)
          · exact absurd hij (by change ¬ i.val < j.val; omega)
          · exact hinc₂ ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩
              (by change i.val - m₁ < j.val - m₁; change i.val < j.val at hij; omega)
        have hf : ∀ i, f i ∈ G i := fun i ↦ by
          dsimp only [f, G]; split_ifs with hi
          · exact hf₁ ⟨i.val, hi⟩
          · exact hf₂ ⟨i.val - m₁, by omega⟩
        refine ⟨m₁ + m₂, Nat.add_pos_left hm₁ m₂, G, f, hG, hG0 ▸ hFG₁, hinc, hf, ?_⟩
        rw [nonemptyAddSum_fin_add hm₁ hm₂]
        congr 1
        · refine Finset.nonemptyAddSum_congr rfl fun i _ ↦ ?_
          have hGi : G (Fin.castAdd m₂ i) = G₁ i := by
            dsimp only [G]; split_ifs with hi
            · rfl
            · exact absurd i.isLt hi
          have hfi : f (Fin.castAdd m₂ i) = f₁ i := by
            dsimp only [f]; split_ifs with hi
            · rfl
            · exact absurd i.isLt hi
          simp only [hGi, hfi]
        · refine Finset.nonemptyAddSum_congr rfl fun j _ ↦ ?_
          have hGi : G (Fin.natAdd m₁ j) = G₂ j := by
            dsimp only [G]; split_ifs with hj
            · exact absurd hj (by change ¬ m₁ + j.val < m₁; omega)
            · congr 1; exact Fin.ext (by change m₁ + j.val - m₁ = j.val; omega)
          have hfi : f (Fin.natAdd m₁ j) = f₂ j := by
            dsimp only [f]; split_ifs with hj
            · exact absurd hj (by change ¬ m₁ + j.val < m₁; omega)
            · congr 1; exact Fin.ext (by change m₁ + j.val - m₁ = j.val; omega)
          simp only [hGi, hfi],
        (Ultrafilter.isAddTwoSidedIdeal_addJUltrafilters S).add_right
          (Set.mem_iInter.mp hp ∅).2 q⟩
    obtain ⟨p, hpU, hpp⟩ := exists_idempotent_in_compact_add_subsemigroup
      Ultrafilter.continuous_add_left U hU_ne (isClosed_iInter hK_closed).isCompact hU_add
    exact ⟨p, (Set.mem_iInter.mp hpU ∅).2, hpp,
      Filter.mem_of_superset (Set.mem_iInter.mp hpU ∅).1 (hT_sub ∅)⟩

/-- **Ultrafilter characterization of additive $C$-sets**: in any additive commutative semigroup
$S$, a subset $A \subseteq S$ is an additive $C$-set if and only if $A \in p$ for some additive
idempotent ultrafilter $p \in J(S)$. -/
theorem isAddCSet_iff_exists_idempotent_mem_addJUltrafilters {S : Type*} [AddCommSemigroup S]
    {A : Set S} : IsAddCSet A ↔ ∃ p ∈ Ultrafilter.addJUltrafilters S, p + p = p ∧ A ∈ p :=
  ⟨exists_idempotent_mem_addJUltrafilters_of_isAddCSet,
    isAddCSet_of_exists_idempotent_mem_addJUltrafilters⟩

/-- Every additive $C$-set is an additive $J$-set. -/
theorem IsAddCSet.isAddJSet {S : Type*} [AddCommSemigroup S] {A : Set S} (hA : IsAddCSet A) :
    IsAddJSet A :=
  let ⟨_, hp, _, hAp⟩ := isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mp hA
  hp A hAp

/-- **Central Sets Theorem**: every additively central subset of an additive commutative semigroup
is an additive $C$-set. -/
theorem IsAddCentralSet.isAddCSet {S : Type*} [AddCommSemigroup S] {C : Set S}
    (hC : IsAddCentralSet C) : IsAddCSet C := by
  obtain ⟨p, hpK, hpp, hCp⟩ := isAddCentralSet_iff_exists_mem_minimalIdeal_idempotent.mp hC
  have _ : Nonempty S := ⟨(Ultrafilter.nonempty_of_mem hCp).some⟩
  exact isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mpr
    ⟨p, Ultrafilter.addMinimalIdeal_subset_addJUltrafilters S hpK, hpp, hCp⟩

end CSetCharacterization

/-! ### 3. $\mathrm{central}^\ast$-Sets, $C^\ast$-Sets, and the Implication Chain -/

section StarFamilies

open scoped PaperLib.UltrafilterSemigroup
open PaperLib.Set (IsCentralSet isCentralSet_def IsAddCentralSet isAddCentralSet_def)

/-- A subset $A \subseteq S$ of a semigroup $S$ is *$\mathrm{central}^\ast$* if $A \in p$ for every
minimal idempotent ultrafilter $p \in \beta S$. -/
def IsCentralStarSet {S : Type*} [Semigroup S] (A : Set S) : Prop :=
  ∀ p : Ultrafilter S, Semigroup.IsMinimalIdempotentElem p → A ∈ p

/-- Definitional unfolding of `Set.IsCentralStarSet`. -/
theorem isCentralStarSet_def {S : Type*} [Semigroup S] (A : Set S) :
    IsCentralStarSet A = (∀ p : Ultrafilter S, Semigroup.IsMinimalIdempotentElem p → A ∈ p) := rfl

/-- A subset $A \subseteq S$ of an additive semigroup $S$ is *additively $\mathrm{central}^\ast$* if
$A \in p$ for every minimal additive idempotent ultrafilter $p \in \beta S$. -/
def IsAddCentralStarSet {S : Type*} [AddSemigroup S] (A : Set S) : Prop :=
  ∀ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p → A ∈ p

/-- Definitional unfolding of `Set.IsAddCentralStarSet`. -/
theorem isAddCentralStarSet_def {S : Type*} [AddSemigroup S] (A : Set S) :
    IsAddCentralStarSet A =
      (∀ p : Ultrafilter S, AddSemigroup.IsMinimalIdempotentElem p → A ∈ p) := rfl

/-- A subset $A \subseteq S$ of an additive commutative semigroup $S$ is an *additive $C^\ast$-set*
if $A \in p$ for every additive idempotent ultrafilter $p \in J(S)$. -/
def IsAddCStarSet {S : Type*} [AddCommSemigroup S] (A : Set S) : Prop :=
  ∀ p : Ultrafilter S, p ∈ Ultrafilter.addJUltrafilters S → p + p = p → A ∈ p

/-- Definitional unfolding of `Set.IsAddCStarSet`. -/
theorem isAddCStarSet_def {S : Type*} [AddCommSemigroup S] (A : Set S) :
    IsAddCStarSet A =
      (∀ p : Ultrafilter S, p ∈ Ultrafilter.addJUltrafilters S → p + p = p → A ∈ p) := rfl

/-- Intersection duality for `Set.IsCentralStarSet`: $A$ is $\mathrm{central}^\ast$ if and only if
$A$ meets every central subset of $S$. -/
theorem isCentralStarSet_iff_forall_inter_isCentralSet_nonempty {S : Type*} [Semigroup S]
    {A : Set S} : IsCentralStarSet A ↔ ∀ C : Set S, IsCentralSet C → (A ∩ C).Nonempty := by
  refine ⟨fun hA C hC ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [isCentralSet_def] at hC; obtain ⟨p, hp, hCp⟩ := hC
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hA p hp) hCp)
  · by_contra hnot
    obtain ⟨_, hxA, hxAc⟩ := h Aᶜ (by
      rw [isCentralSet_def]; exact ⟨p, hp, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩)
    exact hxAc hxA

/-- Supersets of $\mathrm{central}^\ast$-sets are $\mathrm{central}^\ast$-sets. -/
theorem IsCentralStarSet.mono {S : Type*} [Semigroup S] {A B : Set S} (hA : IsCentralStarSet A)
    (hAB : A ⊆ B) : IsCentralStarSet B := fun p hp ↦ Filter.mem_of_superset (hA p hp) hAB

/-- `Set.univ` is a $\mathrm{central}^\ast$-set in every semigroup. -/
@[simp] theorem isCentralStarSet_univ {S : Type*} [Semigroup S] :
    IsCentralStarSet (Set.univ : Set S) := fun _ _ ↦ Filter.univ_mem

/-- In a nonempty semigroup, the empty set is not a $\mathrm{central}^\ast$-set. -/
@[simp] theorem not_isCentralStarSet_empty {S : Type*} [Semigroup S] [Nonempty S] :
    ¬ IsCentralStarSet (∅ : Set S) := fun h ↦
  let ⟨p, hp⟩ := Semigroup.exists_isMinimalIdempotentElem (S := Ultrafilter S)
  Ultrafilter.empty_notMem (h p hp)

/-- Binary intersection closure of $\mathrm{central}^\ast$-sets. -/
theorem IsCentralStarSet.inter {S : Type*} [Semigroup S] {A B : Set S}
    (hA : IsCentralStarSet A) (hB : IsCentralStarSet B) : IsCentralStarSet (A ∩ B) :=
  fun p hp ↦ Filter.inter_mem (hA p hp) (hB p hp)

/-- Finite indexed intersection closure of $\mathrm{central}^\ast$-sets. -/
theorem IsCentralStarSet.biInter_finset {S ι : Type*} [Semigroup S] {I : Finset ι}
    {F : ι → Set S} (hF : ∀ i ∈ I, IsCentralStarSet (F i)) : IsCentralStarSet (⋂ i ∈ I, F i) :=
  fun p hp ↦ (Filter.biInter_finset_mem I).mpr fun i hi ↦ hF i hi p hp

/-- Intersection duality for `Set.IsAddCentralStarSet`: $A$ is additively $\mathrm{central}^\ast$
if and only if $A$ meets every additively central subset of $S$. -/
theorem isAddCentralStarSet_iff_forall_inter_isAddCentralSet_nonempty {S : Type*} [AddSemigroup S]
    {A : Set S} : IsAddCentralStarSet A ↔ ∀ C : Set S, IsAddCentralSet C → (A ∩ C).Nonempty := by
  refine ⟨fun hA C hC ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [isAddCentralSet_def] at hC; obtain ⟨p, hp, hCp⟩ := hC
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hA p hp) hCp)
  · by_contra hnot
    obtain ⟨_, hxA, hxAc⟩ := h Aᶜ (by
      rw [isAddCentralSet_def]; exact ⟨p, hp, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩)
    exact hxAc hxA

/-- Supersets of additively $\mathrm{central}^\ast$-sets are additively
$\mathrm{central}^\ast$-sets. -/
theorem IsAddCentralStarSet.mono {S : Type*} [AddSemigroup S] {A B : Set S}
    (hA : IsAddCentralStarSet A) (hAB : A ⊆ B) : IsAddCentralStarSet B :=
  fun p hp ↦ Filter.mem_of_superset (hA p hp) hAB

/-- `Set.univ` is additively $\mathrm{central}^\ast$ in every additive semigroup. -/
@[simp] theorem isAddCentralStarSet_univ {S : Type*} [AddSemigroup S] :
    IsAddCentralStarSet (Set.univ : Set S) := fun _ _ ↦ Filter.univ_mem

/-- In a nonempty additive semigroup, the empty set is not additively $\mathrm{central}^\ast$. -/
@[simp] theorem not_isAddCentralStarSet_empty {S : Type*} [AddSemigroup S] [Nonempty S] :
    ¬ IsAddCentralStarSet (∅ : Set S) := fun h ↦
  let ⟨p, hp⟩ := AddSemigroup.exists_isMinimalIdempotentElem_of_multiplicative (S := Ultrafilter S)
  Ultrafilter.empty_notMem (h p hp)

/-- Binary intersection closure of additively $\mathrm{central}^\ast$-sets. -/
theorem IsAddCentralStarSet.inter {S : Type*} [AddSemigroup S] {A B : Set S}
    (hA : IsAddCentralStarSet A) (hB : IsAddCentralStarSet B) : IsAddCentralStarSet (A ∩ B) :=
  fun p hp ↦ Filter.inter_mem (hA p hp) (hB p hp)

/-- Finite indexed intersection closure of additively $\mathrm{central}^\ast$-sets. -/
theorem IsAddCentralStarSet.biInter_finset {S ι : Type*} [AddSemigroup S] {I : Finset ι}
    {F : ι → Set S} (hF : ∀ i ∈ I, IsAddCentralStarSet (F i)) :
    IsAddCentralStarSet (⋂ i ∈ I, F i) :=
  fun p hp ↦ (Filter.biInter_finset_mem I).mpr fun i hi ↦ hF i hi p hp

/-- Intersection duality for `Set.IsAddCStarSet`: $A$ is an additive $C^\ast$-set if and only if
$A$ meets every additive $C$-set in $S$. -/
theorem isAddCStarSet_iff_forall_inter_isAddCSet_nonempty {S : Type*} [AddCommSemigroup S]
    {A : Set S} : IsAddCStarSet A ↔ ∀ C : Set S, IsAddCSet C → (A ∩ C).Nonempty := by
  refine ⟨fun hA C hC ↦ ?_, fun h p hp hpp ↦ ?_⟩
  · obtain ⟨p, hp, hpp, hCp⟩ := isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mp hC
    exact Ultrafilter.nonempty_of_mem (Filter.inter_mem (hA p hp hpp) hCp)
  · by_contra hnot
    obtain ⟨_, hxA, hxAc⟩ := h Aᶜ <| isAddCSet_iff_exists_idempotent_mem_addJUltrafilters.mpr
      ⟨p, hp, hpp, Ultrafilter.compl_mem_iff_notMem.mpr hnot⟩
    exact hxAc hxA

/-- Supersets of additive $C^\ast$-sets are additive $C^\ast$-sets. -/
theorem IsAddCStarSet.mono {S : Type*} [AddCommSemigroup S] {A B : Set S}
    (hA : IsAddCStarSet A) (hAB : A ⊆ B) : IsAddCStarSet B :=
  fun p hp hpp ↦ Filter.mem_of_superset (hA p hp hpp) hAB

/-- `Set.univ` is an additive $C^\ast$-set in every additive commutative semigroup. -/
@[simp] theorem isAddCStarSet_univ {S : Type*} [AddCommSemigroup S] :
    IsAddCStarSet (Set.univ : Set S) := fun _ _ _ ↦ Filter.univ_mem

/-- In a nonempty additive commutative semigroup, the empty set is not an additive $C^\ast$-set. -/
@[simp] theorem not_isAddCStarSet_empty {S : Type*} [AddCommSemigroup S] [Nonempty S] :
    ¬ IsAddCStarSet (∅ : Set S) := fun h ↦ by
  obtain ⟨_, hx, _⟩ :=
    isAddCStarSet_iff_forall_inter_isAddCSet_nonempty.mp h Set.univ isAddCSet_univ
  exact Set.notMem_empty _ hx

/-- Binary intersection closure of additive $C^\ast$-sets. -/
theorem IsAddCStarSet.inter {S : Type*} [AddCommSemigroup S] {A B : Set S}
    (hA : IsAddCStarSet A) (hB : IsAddCStarSet B) : IsAddCStarSet (A ∩ B) :=
  fun p hp hpp ↦ Filter.inter_mem (hA p hp hpp) (hB p hp hpp)

/-- Finite indexed intersection closure of additive $C^\ast$-sets. -/
theorem IsAddCStarSet.biInter_finset {S ι : Type*} [AddCommSemigroup S] {I : Finset ι}
    {F : ι → Set S} (hF : ∀ i ∈ I, IsAddCStarSet (F i)) : IsAddCStarSet (⋂ i ∈ I, F i) :=
  fun p hp hpp ↦ (Filter.biInter_finset_mem I).mpr fun i hi ↦ hF i hi p hp hpp

/-- Every $\mathrm{IP}^\ast$-set belongs to every additive idempotent ultrafilter. -/
theorem IsIPStar.mem_of_add_self {S : Type*} [AddSemigroup S] {A : Set S} (hA : A.IsIPStar)
    {p : Ultrafilter S} (hpp : p + p = p) : A ∈ p := by
  by_contra hnot
  obtain ⟨_, hxA, hxAc⟩ := hA <|
    Hindman.exists_FS_of_large p hpp Aᶜ (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
  exact hxAc hxA

/-- Every $\mathrm{IP}^\ast$-set in an additive commutative semigroup is an additive
$C^\ast$-set. -/
theorem IsIPStar.isAddCStarSet {S : Type*} [AddCommSemigroup S] {A : Set S} (hA : A.IsIPStar) :
    IsAddCStarSet A := fun _ _ hpp ↦ hA.mem_of_add_self hpp

/-- Every additive $C^\ast$-set in an additive commutative semigroup is additively
$\mathrm{central}^\ast$. -/
theorem IsAddCStarSet.isAddCentralStarSet {S : Type*} [AddCommSemigroup S] {A : Set S}
    (hA : IsAddCStarSet A) : IsAddCentralStarSet A := fun p hp ↦ by
  obtain ⟨hpK, hpp⟩ := AddSemigroup.isMinimalIdempotentElem_iff_mem_minimalIdeal.mp hp
  have _ : Nonempty S := ⟨(Ultrafilter.nonempty_of_mem (Filter.univ_mem : Set.univ ∈ p)).some⟩
  exact hA p (Ultrafilter.addMinimalIdeal_subset_addJUltrafilters S hpK) hpp

/-- Every $\mathrm{IP}^\ast$-set in an additive semigroup is additively
$\mathrm{central}^\ast$. -/
theorem IsIPStar.isAddCentralStarSet {S : Type*} [AddSemigroup S] {A : Set S} (hA : A.IsIPStar) :
    IsAddCentralStarSet A := fun _ hp ↦ hA.mem_of_add_self hp.add_self

end StarFamilies

/-! ### 4. Cartesian Products of Additive $J$-Sets -/

section AddJSetProd

open scoped PaperLib.UltrafilterSemigroup

private structure PNatFinsetSemigroup where
  val : Finset ℕ+
  nonempty : val.Nonempty

private lemma pnatFinsetSemigroup_ext {H₁ H₂ : PNatFinsetSemigroup} (h : H₁.val = H₂.val) :
    H₁ = H₂ := by cases H₁; cases H₂; simp only [PNatFinsetSemigroup.mk.injEq]; exact h

private local instance instSemigroupPNatFinsetSemigroup : Semigroup PNatFinsetSemigroup where
  mul H₁ H₂ := ⟨H₁.val ∪ H₂.val, H₁.nonempty.mono Finset.subset_union_left⟩
  mul_assoc H₁ H₂ H₃ := by
    cases H₁ with | mk s₁ hs₁ =>
    cases H₂ with | mk s₂ hs₂ =>
    cases H₃ with | mk s₃ hs₃ =>
    change PNatFinsetSemigroup.mk ((s₁ ∪ s₂) ∪ s₃) _ = PNatFinsetSemigroup.mk (s₁ ∪ (s₂ ∪ s₃)) _
    congr 1
    exact Finset.union_assoc s₁ s₂ s₃

private def pnatTail (m : ℕ+) : Set PNatFinsetSemigroup := {H | ∀ t ∈ H.val, m ≤ t}

private lemma exists_idempotent_pnatFinset :
    ∃ q : Ultrafilter PNatFinsetSemigroup, (∀ m : ℕ+, pnatTail m ∈ q) ∧ q * q = q := by
  let U : Set (Ultrafilter PNatFinsetSemigroup) := ⋂ m : ℕ+, {q | pnatTail m ∈ q}
  have hU_closed : IsClosed U := isClosed_iInter fun m ↦ ultrafilter_isClosed_basic (pnatTail m)
  have hU_ne : U.Nonempty :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      (fun m : ℕ+ ↦ {q : Ultrafilter PNatFinsetSemigroup | pnatTail m ∈ q})
      (fun m₁ m₂ ↦ ⟨max m₁ m₂,
        fun _ hq ↦ Filter.mem_of_superset hq fun _ hH t ht ↦ le_trans (le_max_left _ _) (hH t ht),
        fun _ hq ↦ Filter.mem_of_superset hq fun _ hH t ht ↦ le_trans (le_max_right _ _) (hH t ht)⟩)
      (fun m ↦ ⟨pure ⟨{m}, Finset.singleton_nonempty m⟩,
        Ultrafilter.mem_pure.mpr fun _ ht ↦ (Finset.mem_singleton.mp ht) ▸ le_rfl⟩)
      (fun m ↦ (ultrafilter_isClosed_basic (pnatTail m)).isCompact)
      (fun m ↦ ultrafilter_isClosed_basic (pnatTail m))
  have hU_mul : ∀ q₁ ∈ U, ∀ q₂ ∈ U, q₁ * q₂ ∈ U := fun q₁ hq₁ q₂ hq₂ ↦
    Set.mem_iInter.mpr fun m ↦ by
      rw [Set.mem_ofPred_eq, Ultrafilter.mem_mul_iff_leftPreimageSet]
      refine Filter.mem_of_superset (Set.mem_iInter.mp hq₁ m) fun _ hH₁ ↦
        Filter.mem_of_superset (Set.mem_iInter.mp hq₂ m) fun _ hH₂ t ht ↦ ?_
      rcases Finset.mem_union.mp ht with ht₁ | ht₂
      · exact hH₁ t ht₁
      · exact hH₂ t ht₂
  obtain ⟨q, hqU, hqq⟩ := exists_idempotent_in_compact_subsemigroup
    Ultrafilter.continuous_mul_left U hU_ne hU_closed.isCompact hU_mul
  exact ⟨q, fun m ↦ Set.mem_iInter.mp hqU m, hqq⟩

private lemma nonemptyAddSum_biUnion_of_pairwiseDisjoint {S ι : Type*} [AddCommSemigroup S]
    {G : Finset ι} (hG : G.Nonempty) {K : ι → Finset ℕ+} (hKne : ∀ i, (K i).Nonempty)
    (hdisj : Set.PairwiseDisjoint (G : Set ι) K) (f : ℕ+ → S) :
    (G.biUnion K).nonemptyAddSum
        (let ⟨i, hi⟩ := hG; (hKne i).mono (Finset.subset_biUnion_of_mem K hi)) f =
      G.nonemptyAddSum hG (fun i ↦ (K i).nonemptyAddSum (hKne i) f) := by
  classical
  apply Multiplicative.ofAdd.injective; apply WithOne.coe_injective
  rw [Finset.coe_ofAdd_nonemptyAddSum, Finset.coe_ofAdd_nonemptyAddSum, Finset.prod_biUnion hdisj]
  exact Finset.prod_congr rfl fun i _ ↦ (Finset.coe_ofAdd_nonemptyAddSum (K i) (hKne i) f).symm

private lemma mem_idempotent_pnatFinset_of_isAddJSet {S : Type*} [AddCommSemigroup S]
    {q : Ultrafilter PNatFinsetSemigroup} (hq_tail : ∀ m : ℕ+, pnatTail m ∈ q) (hqq : q * q = q)
    {A : Set S} (hA : IsAddJSet A) (F : Finset (ℕ+ → S)) (hF : F.Nonempty) :
    {H : PNatFinsetSemigroup |
      ∃ a : S, ∀ f ∈ F, a + H.val.nonemptyAddSum H.nonempty f ∈ A} ∈ q := by
  classical
  let T : Set PNatFinsetSemigroup :=
    {H | ∃ a : S, ∀ f ∈ F, a + H.val.nonemptyAddSum H.nonempty f ∈ A}
  by_contra hnot
  have hTstar := Ultrafilter.betaStar_mem_of_isIdempotentElem hqq
    (Ultrafilter.compl_mem_iff_notMem.mpr hnot)
  let State := { B : Set PNatFinsetSemigroup // B ∈ q } × ℕ+
  let hmem_ne : ∀ st : State, (Ultrafilter.betaStar q st.1.val ∩ pnatTail st.2).Nonempty :=
    fun st ↦ Ultrafilter.nonempty_of_mem
      (Filter.inter_mem (Ultrafilter.betaStar_mem_of_isIdempotentElem hqq st.1.property)
          (hq_tail st.2))
  let elem : State → PNatFinsetSemigroup := fun st ↦ (hmem_ne st).some
  let step : State → State := fun st ↦
    (⟨st.1.val ∩ leftPreimageSet (elem st) st.1.val, Filter.inter_mem st.1.property
      (Ultrafilter.mem_betaStar_iff_leftPreimageSet.mp (hmem_ne st).some_mem.1).2⟩,
      (elem st).val.max' (elem st).nonempty + 1)
  let st : ℕ → State := Nat.rec (⟨Ultrafilter.betaStar q Tᶜ, hTstar⟩, 1) (fun _ s ↦ step s)
  let K : ℕ → PNatFinsetSemigroup := fun n ↦ elem (st n)
  have hst_sub : ∀ {m n : ℕ}, m ≤ n → (st n).1.val ⊆ (st m).1.val := fun hmn ↦ by
    induction hmn with
    | refl => exact subset_rfl
    | @step _ _ ih => exact Set.inter_subset_left.trans ih
  have hK_lt : ∀ {i j : ℕ}, i < j → ∀ s ∈ (K i).val, ∀ t ∈ (K j).val, s < t :=
    fun {i j} hij s hs t ht ↦ by
    have hsucc : ∀ k : ℕ, (st k).2 < (st (k + 1)).2 := fun k ↦
      lt_of_le_of_lt ((hmem_ne (st k)).some_mem.2 _ ((K k).val.max'_mem (K k).nonempty))
        ((PNat.coe_lt_coe _ _).mp (Nat.lt_succ_self _))
    have hmono : ∀ {a b : ℕ}, a ≤ b → (st a).2 ≤ (st b).2 := fun hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | @step k _ ih => exact le_trans ih (le_of_lt (hsucc k))
    exact lt_of_le_of_lt (Finset.le_max' (K i).val s hs)
      (lt_of_lt_of_le (lt_of_lt_of_le ((PNat.coe_lt_coe _ _).mp (Nat.lt_succ_self _))
        (hmono (Nat.succ_le_of_lt hij))) ((hmem_ne (st j)).some_mem.2 t ht))
  let unionP : (G : Finset ℕ) → G.Nonempty → PNatFinsetSemigroup := fun G hG ↦
    ⟨G.biUnion (fun j ↦ (K j).val),
      let ⟨j, hj⟩ := hG
      (K j).nonempty.mono (Finset.subset_biUnion_of_mem (fun k ↦ (K k).val) hj)⟩
  have hbiUnion_mem : ∀ (G : Finset ℕ) (hG : G.Nonempty) (n : ℕ), (∀ i ∈ G, n ≤ i) →
      unionP G hG ∈ (st n).1.val := by
    intro G
    induction G using Finset.eraseInduction with
    | H G ih =>
      intro hG n hn
      let i₀ := G.min' hG
      have hi₀G : i₀ ∈ G := G.min'_mem hG
      refine hst_sub (hn i₀ hi₀G) ?_
      rcases (G.erase i₀).eq_empty_or_nonempty with hempty | hne'
      · have hGeq : G = {i₀} := by
          ext k; simp only [Finset.mem_singleton]
          refine ⟨fun hk ↦ by_contra fun hne ↦ ?_, fun hk ↦ hk ▸ hi₀G⟩
          have hmem := Finset.mem_erase.mpr ⟨hne, hk⟩
          rw [hempty] at hmem; exact Finset.notMem_empty k hmem
        have hEq : unionP G hG = K i₀ :=
          pnatFinsetSemigroup_ext (by simp [unionP, hGeq])
        exact hEq ▸ Ultrafilter.betaStar_subset q _ (hmem_ne (st i₀)).some_mem.1
      · have hrec := ih i₀ hi₀G hne' (i₀ + 1) fun k hk ↦
          Nat.succ_le_of_lt (lt_of_le_of_ne (G.min'_le k (Finset.mem_of_mem_erase hk))
            (Ne.symm (Finset.ne_of_mem_erase hk)))
        have hmul : K i₀ * unionP (G.erase i₀) hne' ∈ (st i₀).1.val :=
          mem_leftPreimageSet_iff.mp hrec.2
        have hEq : unionP G hG = K i₀ * unionP (G.erase i₀) hne' :=
          pnatFinsetSemigroup_ext <| by
            ext t
            change t ∈ G.biUnion (fun j ↦ (K j).val) ↔
              t ∈ (K i₀).val ∪ (G.erase i₀).biUnion (fun j ↦ (K j).val)
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_erase]
            refine ⟨fun ⟨a, ha, ht⟩ ↦ ?_, ?_⟩
            · by_cases h : a = i₀
              · exact Or.inl (h ▸ ht)
              · exact Or.inr ⟨a, ⟨h, ha⟩, ht⟩
            · rintro (ht | ⟨a, ⟨_, ha⟩, ht⟩)
              · exact ⟨i₀, hi₀G, ht⟩
              · exact ⟨a, ha, ht⟩
        rwa [hEq]
  let block : (ℕ+ → S) → (ℕ+ → S) := fun f n ↦
    (K ((n : ℕ) - 1)).val.nonemptyAddSum (K ((n : ℕ) - 1)).nonempty f
  obtain ⟨a, G, hG, hGmem⟩ := hA (F.image block) (hF.image block)
  let eSub : ℕ+ ↪ ℕ :=
    ⟨fun n ↦ (n : ℕ) - 1, fun n₁ n₂ h ↦
      PNat.eq (by dsimp only at h; have := n₁.pos; have := n₂.pos; omega)⟩
  let Gnat : Finset ℕ := G.map eSub
  have hGnat : Gnat.Nonempty := hG.map
  let H : PNatFinsetSemigroup := unionP Gnat hGnat
  have hdisj : Set.PairwiseDisjoint (Gnat : Set ℕ) (fun j ↦ (K j).val) := fun i _ j _ hij ↦
    Finset.disjoint_left.mpr fun t hti htj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact lt_irrefl t (hK_lt hlt t hti t htj)
      · exact lt_irrefl t (hK_lt hgt t htj t hti)
  exact Ultrafilter.betaStar_subset q Tᶜ (hbiUnion_mem Gnat hGnat 0 (fun _ _ ↦ Nat.zero_le _))
    ⟨a, fun f hf ↦ by
      have hsum_eq : H.val.nonemptyAddSum H.nonempty f = G.nonemptyAddSum hG (block f) := by
        change (Gnat.biUnion (fun j ↦ (K j).val)).nonemptyAddSum _ f = _
        rw [nonemptyAddSum_biUnion_of_pairwiseDisjoint hGnat (fun j ↦ (K j).nonempty) hdisj f,
          Finset.nonemptyAddSum_map G hG eSub hGnat]
      rw [hsum_eq]; exact hGmem (block f) (Finset.mem_image_of_mem block hf)⟩

/-- **Cartesian product theorem for additive $J$-sets**: if $A \subseteq S_1$ and $B \subseteq S_2$
are additive $J$-sets in additive commutative semigroups, then $A \times B \subseteq S_1 \times S_2$
is an additive $J$-set. -/
theorem IsAddJSet.prod {S₁ S₂ : Type*} [AddCommSemigroup S₁] [AddCommSemigroup S₂]
    {A : Set S₁} {B : Set S₂} (hA : IsAddJSet A) (hB : IsAddJSet B) : IsAddJSet (A ×ˢ B) := by
  classical
  obtain ⟨q, hq_tail, hqq⟩ := exists_idempotent_pnatFinset
  intro F hF
  have hT₁ := mem_idempotent_pnatFinset_of_isAddJSet hq_tail hqq hA
    (F.image fun f ↦ Prod.fst ∘ f) (hF.image _)
  have hT₂ := mem_idempotent_pnatFinset_of_isAddJSet hq_tail hqq hB
    (F.image fun f ↦ Prod.snd ∘ f) (hF.image _)
  obtain ⟨H, ⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hT₁ hT₂)
  refine ⟨(a₁, a₂), H.val, H.nonempty, fun f hf ↦ ⟨?_, ?_⟩⟩
  · change a₁ + (H.val.nonemptyAddSum H.nonempty f).1 ∈ A
    rw [Finset.fst_nonemptyAddSum]; exact ha₁ (Prod.fst ∘ f) (Finset.mem_image_of_mem _ hf)
  · change a₂ + (H.val.nonemptyAddSum H.nonempty f).2 ∈ B
    rw [Finset.snd_nonemptyAddSum]; exact ha₂ (Prod.snd ∘ f) (Finset.mem_image_of_mem _ hf)

end AddJSetProd

/-! ### 5. Concrete Nontrivial Witnesses on `ℕ+` and `ℤ` -/

section ConcreteWitnesses

open scoped Pointwise
open PaperLib.Set (isAddCentralSet_even_pnat)

/-- The even positive integers form a proper additive $C$-set in `ℕ+`. -/
theorem isAddCSet_even_pnat :
    IsAddCSet {x : ℕ+ | Even (x : ℕ)} ∧ {x : ℕ+ | Even (x : ℕ)} ≠ Set.univ :=
  ⟨Set.IsAddCentralSet.isAddCSet isAddCentralSet_even_pnat.1, isAddCentralSet_even_pnat.2⟩

/-- No singleton `{a}` in `ℕ+` is an additive $C$-set. -/
theorem not_isAddCSet_singleton_pnat (a : ℕ+) : ¬ IsAddCSet ({a} : Set ℕ+) := fun h ↦ by
  let valHom : ℕ+ →ₙ+ ℕ := ⟨PNat.val, PNat.add_coe⟩
  have hinj : Function.Injective (AddSemigroup.pnsmul (1 : ℕ+)) := fun m n hmn ↦ by
    have hval := congrArg valHom hmn
    rw [AddSemigroup.map_pnsmul, AddSemigroup.map_pnsmul,
      AddSemigroup.pnsmul_eq_nsmul, AddSemigroup.pnsmul_eq_nsmul] at hval
    exact PNat.eq (by simpa [valHom] using hval)
  exact not_isAddJSet_finite_of_injective_pnsmul hinj (Set.finite_singleton a) h.isAddJSet

/-- The even positive integers form a proper additive $C^\ast$-set and additively
$\mathrm{central}^\ast$-set in `ℕ+`. -/
theorem isAddCStarSet_even_pnat :
    IsAddCStarSet {x : ℕ+ | Even (x : ℕ)} ∧
      IsAddCentralStarSet {x : ℕ+ | Even (x : ℕ)} ∧
      {x : ℕ+ | Even (x : ℕ)} ≠ Set.univ := by
  have hEq : {x : ℕ+ | Even (x : ℕ)} = (2 : ℕ+) • (Set.univ : Set ℕ+) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_smul_set, Set.mem_univ, true_and, smul_eq_mul]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ⟨(y : ℕ), by
        have := congrArg PNat.val hy; rw [PNat.mul_coe] at this; dsimp at this; omega⟩⟩
    let y : ℕ+ := ⟨k, by have := x.pos; omega⟩
    exact ⟨y, PNat.eq (by rw [PNat.mul_coe]; dsimp [y]; omega)⟩
  have hIP : ({x : ℕ+ | Even (x : ℕ)} : Set ℕ+).IsIPStar :=
    hEq ▸ (isIPrStar_pnat_smul_univ 2).isIPStar
  exact ⟨hIP.isAddCStarSet, hIP.isAddCStarSet.isAddCentralStarSet, isAddCentralSet_even_pnat.2⟩

/-- Strict separation witness in `ℤ`: the proper subset `{n : ℤ | n ≠ 0}` is an additive
$C^\ast$-set and additively $\mathrm{central}^\ast$-set, yet is not an $\mathrm{IP}^\ast$-set. -/
theorem isAddCStarSet_ne_zero_int :
    IsAddCStarSet {n : ℤ | n ≠ 0} ∧
      IsAddCentralStarSet {n : ℤ | n ≠ 0} ∧
      ¬ ({n : ℤ | n ≠ 0} : Set ℤ).IsIPStar ∧
      {n : ℤ | n ≠ 0} ≠ Set.univ := by
  have hx₀ : ∃ x₀ : ℤ, ∀ n : ℕ+, (n : ℕ) • x₀ ≠ 0 := ⟨1, fun n h ↦ by simp at h⟩
  have hCstar : IsAddCStarSet {n : ℤ | n ≠ 0} := fun p hp _ ↦ by
    have hnot0 : ({(0 : ℤ)} : Set ℤ) ∉ p :=
      Ultrafilter.mem_remainderSet_iff_not_mem_of_finite.mp
        (Ultrafilter.addJUltrafilters_subset_remainderSet hx₀ hp) {0} (Set.finite_singleton 0)
    have hEq : ({(0 : ℤ)} : Set ℤ)ᶜ = {n : ℤ | n ≠ 0} := by ext; simp
    exact hEq ▸ Ultrafilter.compl_mem_iff_notMem.mpr hnot0
  refine ⟨hCstar, hCstar.isAddCentralStarSet, fun h ↦ zero_mem_of_isIPStar_int h rfl, fun h ↦ ?_⟩
  exact (h ▸ Set.mem_univ (0 : ℤ) : (0 : ℤ) ∈ {n : ℤ | n ≠ 0}) rfl

end ConcreteWitnesses

end Set

module

public import PaperLib.Combinatorics.Hypergraph.LooseForest
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp

/-!
# Enumeration of Uniform Loose Hypertrees and Forest Extensions

Classical enumeration formulas for spanning `b`-uniform loose hypertrees on a finite vertex set `V`:

1. **Bacher's uniform degree enumeration formula** (`card_looseHypertreesWithDeg_mul`,
   `card_looseHypertreesWithDeg_real`, `exists_isLooseHypertree_degree_eq`).
2. **Lu--Mohr--Székely forest-extension enumeration formula** (`card_looseHypertreesContaining_mul`,
   `card_looseHypertreesContaining_mul_of_pos`, `card_looseHypertreesContaining_real`).
3. **Selivanov's total hypertree enumeration formula** (`card_looseHypertrees_mul`,
   `card_looseHypertrees_real`) and concrete witnesses (`card_looseHypertrees_fin_three`,
   `card_looseHypertrees_fin_five`, `card_looseHypertreesWithDeg_fin_five`).

## Main declarations

- `TauCeti.UniformHypergraph.instFintypeUniformHypergraph`
- `TauCeti.UniformHypergraph.looseHypertrees`, `looseHypertrees_def`, `mem_looseHypertrees_iff`
- `TauCeti.UniformHypergraph.looseHypertreesWithDeg`, `looseHypertreesWithDeg_def`,
  `mem_looseHypertreesWithDeg_iff`
- `TauCeti.UniformHypergraph.looseHypertreesContaining`, `looseHypertreesContaining_def`,
  `mem_looseHypertreesContaining_iff`, `looseHypertreesContaining_empty`
- `TauCeti.UniformHypergraph.card_looseHypertreesWithDeg_mul`, `card_looseHypertreesWithDeg_real`,
  `exists_isLooseHypertree_degree_eq`
- `TauCeti.UniformHypergraph.card_looseHypertreesContaining_mul`,
  `card_looseHypertreesContaining_mul_of_pos`, `card_looseHypertreesContaining_real`
- `TauCeti.UniformHypergraph.card_looseHypertrees_mul`, `card_looseHypertrees_real`
- `TauCeti.UniformHypergraph.card_looseHypertrees_fin_three`, `card_looseHypertrees_fin_five`,
  `card_looseHypertreesWithDeg_fin_five`
-/

@[expose] public section

open scoped Finset Nat
open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Finsets of Loose Hypertrees -/

section FinsetDefs

variable {V : Type*}

/-- Canonical `Fintype` instance on `UniformHypergraph b V` induced from the powerset of
`b`-element subsets of `Finset.univ`. -/
noncomputable instance instFintypeUniformHypergraph (b : ℕ) (V : Type*) [Fintype V] :
    Fintype (UniformHypergraph b V) := by
  classical
  exact Fintype.ofEquiv {E : Finset (Finset V) // E ∈ (Finset.univ.powersetCard b).powerset}
    { toFun := fun ⟨E, hE⟩ ↦ ⟨E, fun _ he ↦
        (Finset.mem_powersetCard.mp (Finset.mem_powerset.mp hE he)).2⟩
      invFun := fun H ↦ ⟨H.edges, Finset.mem_powerset.mpr fun e he ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, H.edge_card e he⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl }

/-- The finset of all spanning `b`-uniform loose hypertrees on a finite vertex type `V`. -/
noncomputable def looseHypertrees (b : ℕ) (V : Type*) [Fintype V] :
    Finset (UniformHypergraph b V) :=
  @Finset.filter _ (fun T : UniformHypergraph b V ↦ T.IsLooseHypertree)
    (Classical.decPred _) Finset.univ

lemma looseHypertrees_def (b : ℕ) (V : Type*) [Fintype V] :
    looseHypertrees b V = @Finset.filter _ (fun T : UniformHypergraph b V ↦ T.IsLooseHypertree)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_looseHypertrees_iff {b : ℕ} [Fintype V] {T : UniformHypergraph b V} :
    T ∈ looseHypertrees b V ↔ T.IsLooseHypertree := by simp [looseHypertrees]

/-- The finset of spanning `b`-uniform loose hypertrees on `V` with prescribed vertex degree
function `a : V → ℕ`. -/
noncomputable def looseHypertreesWithDeg (b : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (a : V → ℕ) : Finset (UniformHypergraph b V) :=
  @Finset.filter _ (fun T ↦ ∀ v : V, T.degree v = a v) (Classical.decPred _) (looseHypertrees b V)

lemma looseHypertreesWithDeg_def (b : ℕ) (V : Type*) [Fintype V] [DecidableEq V] (a : V → ℕ) :
    looseHypertreesWithDeg b V a = @Finset.filter _ (fun T ↦ ∀ v : V, T.degree v = a v)
      (Classical.decPred _) (looseHypertrees b V) := rfl

@[simp, grind =]
lemma mem_looseHypertreesWithDeg_iff {b : ℕ} [Fintype V] [DecidableEq V] {a : V → ℕ}
    {T : UniformHypergraph b V} :
    T ∈ looseHypertreesWithDeg b V a ↔ T.IsLooseHypertree ∧ ∀ v : V, T.degree v = a v := by
  simp [looseHypertreesWithDeg]

/-- The finset of spanning `b`-uniform loose hypertrees on `V` containing all hyperedges of `F`. -/
noncomputable def looseHypertreesContaining {b : ℕ} [Fintype V]
    (F : UniformHypergraph b V) : Finset (UniformHypergraph b V) :=
  @Finset.filter _ (fun T ↦ F.edges ⊆ T.edges) (Classical.decPred _) (looseHypertrees b V)

lemma looseHypertreesContaining_def {b : ℕ} [Fintype V] (F : UniformHypergraph b V) :
    F.looseHypertreesContaining = @Finset.filter _ (fun T ↦ F.edges ⊆ T.edges)
      (Classical.decPred _) (looseHypertrees b V) := rfl

@[simp, grind =]
lemma mem_looseHypertreesContaining_iff {b : ℕ} [Fintype V] {F T : UniformHypergraph b V} :
    T ∈ F.looseHypertreesContaining ↔ T.IsLooseHypertree ∧ F.edges ⊆ T.edges := by
  simp [looseHypertreesContaining]

@[simp, grind =]
lemma looseHypertreesContaining_empty (b : ℕ) (V : Type*) [Fintype V] :
    (empty b V).looseHypertreesContaining = looseHypertrees b V := by ext T; simp

end FinsetDefs

/-! ### 2. Combinatorial Counting Helpers: Block Partitions and Fiber Assignments -/

section CountingHelpers

variable {α : Type*} [DecidableEq α]

private noncomputable def dBlockPartitions (d : ℕ) (S : Finset α) : Finset (Finset (Finset α)) :=
  @Finset.filter _ (fun P ↦
    (∀ B ∈ P, #B = d) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id = S)
    (Classical.decPred _) S.powerset.powerset
private lemma mem_dBlockPartitions_iff {d : ℕ} {S : Finset α} {P : Finset (Finset α)} :
    P ∈ dBlockPartitions d S ↔
      (∀ B ∈ P, #B = d) ∧ (P : Set (Finset α)).PairwiseDisjoint id ∧ P.biUnion id = S := by
  simp only [dBlockPartitions, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  rintro ⟨_, _, hbi⟩ B hBP; rw [Finset.mem_powerset, ← hbi]
  exact Finset.subset_biUnion_of_mem id hBP
private lemma card_of_mem_dBlockPartitions {d u : ℕ} (hd : 0 < d) {S : Finset α} (hS : #S = d * u)
    {P : Finset (Finset α)} (hP : P ∈ dBlockPartitions d S) : #P = u := by
  obtain ⟨hcard, hdisj, hbi⟩ := mem_dBlockPartitions_iff.mp hP
  refine Nat.eq_of_mul_eq_mul_left hd (show d * #P = d * u from ?_)
  rw [← hS, ← hbi, Finset.card_biUnion hdisj]
  simp [Finset.sum_congr rfl fun B hB ↦ hcard B hB, mul_comm]

private lemma card_dBlockPartitions_mul (d : ℕ) (hd : 0 < d) :
    ∀ (u : ℕ) {S : Finset α}, #S = d * u →
      u ! * d ! ^ u * #(dBlockPartitions d S) = (d * u) ! := by
  intro u; induction u with
  | zero =>
    intro S hS; rw [Nat.mul_zero, Finset.card_eq_zero] at hS; subst hS
    have hP : dBlockPartitions d (∅ : Finset α) = {∅} := by
      ext P; rw [mem_dBlockPartitions_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hcard, _, hbi⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun B hB ↦ ?_,
        fun h ↦ h ▸ ⟨by simp, by simp, by simp⟩⟩
      have hBe : B = ∅ := Finset.subset_empty.mp (hbi ▸ Finset.subset_biUnion_of_mem id hB)
      have := hcard B hB; rw [hBe, Finset.card_empty] at this; omega
    rw [hP, Finset.card_singleton]; simp
  | succ u ih =>
    intro S hS; have hdu : d * (u + 1) = d * u + d := by ring
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #S by rw [hS]; exact Nat.mul_pos hd u.succ_pos)
    let Cands := (S.erase x).powersetCard (d - 1)
    let img (T : Finset α) := (dBlockPartitions d (S \ insert x T)).image (insert (insert x T))
    have hxT_of : ∀ {T}, T ∈ Cands → x ∉ T := fun hT h ↦
      (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hT).1 h)).1 rfl
    have hbiU : dBlockPartitions d S = Cands.biUnion img := by
      ext P; simp only [Finset.mem_biUnion, img, Finset.mem_image]
      refine ⟨fun hP ↦ ?_, fun ⟨T, hT, Q, hQ, hPQ⟩ ↦ hPQ ▸ ?_⟩
      · obtain ⟨hcard, hdisj, hbi⟩ := mem_dBlockPartitions_iff.mp hP
        obtain ⟨B, hBP, hxB⟩ := Finset.mem_biUnion.mp (hbi ▸ hx); change x ∈ B at hxB
        refine ⟨B.erase x, Finset.mem_powersetCard.mpr ⟨fun y hy ↦ Finset.mem_erase.mpr
            ⟨(Finset.mem_erase.mp hy).1,
              hbi ▸ Finset.mem_biUnion.mpr ⟨B, hBP, (Finset.mem_erase.mp hy).2⟩⟩,
            by rw [Finset.card_erase_of_mem hxB, hcard B hBP]⟩,
          P.erase B, ?_, by rw [Finset.insert_erase hxB, Finset.insert_erase hBP]⟩
        rw [mem_dBlockPartitions_iff, Finset.insert_erase hxB]
        refine ⟨fun C hC ↦ hcard C (Finset.mem_of_mem_erase hC),
          hdisj.subset fun _ hC ↦ Finset.mem_of_mem_erase hC, ?_⟩
        ext y; simp only [Finset.mem_biUnion, id_eq, Finset.mem_erase, Finset.mem_sdiff]
        exact ⟨fun ⟨C, ⟨hCB, hCP⟩, hyC⟩ ↦ ⟨hbi ▸ Finset.mem_biUnion.mpr ⟨C, hCP, hyC⟩,
            fun hyB ↦ Finset.disjoint_left.mp (hdisj hCP hBP hCB) hyC hyB⟩,
          fun ⟨hyS, hyB⟩ ↦ let ⟨C, hCP, hyC⟩ := Finset.mem_biUnion.mp (hbi ▸ hyS)
            ⟨C, ⟨fun h ↦ hyB (h ▸ hyC), hCP⟩, hyC⟩⟩
      · have hxT := hxT_of hT; rw [Finset.mem_powersetCard] at hT
        obtain ⟨hQcard, hQdisj, hQbi⟩ := mem_dBlockPartitions_iff.mp hQ
        have hB_disj : ∀ C ∈ Q, Disjoint (insert x T) C := fun C hC ↦
          Finset.disjoint_left.mpr fun _ hyB hyC ↦
            (Finset.mem_sdiff.mp (hQbi ▸ Finset.mem_biUnion.mpr ⟨C, hC, hyC⟩)).2 hyB
        rw [mem_dBlockPartitions_iff]
        refine ⟨fun C hC ↦ (Finset.mem_insert.mp hC).elim (fun h ↦ by
            rw [h, Finset.card_insert_of_notMem hxT, hT.2]; omega) (hQcard C),
          fun C₁ hC₁ C₂ hC₂ hne ↦ by
            rcases Finset.mem_insert.mp hC₁ with rfl | hC₁ <;>
              rcases Finset.mem_insert.mp hC₂ with rfl | hC₂
            · exact (hne rfl).elim
            · exact hB_disj C₂ hC₂
            · exact (hB_disj C₁ hC₁).symm
            · exact hQdisj hC₁ hC₂ hne, ?_⟩
        ext y; simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert]
        refine ⟨?_, fun hyS ↦ if hyB : y ∈ insert x T then ⟨insert x T, Or.inl rfl, hyB⟩ else
          let ⟨C, hC, hy⟩ := Finset.mem_biUnion.mp (hQbi ▸ Finset.mem_sdiff.mpr ⟨hyS, hyB⟩)
          ⟨C, Or.inr hC, hy⟩⟩
        rintro ⟨C, rfl | hCQ, hyC⟩
        · exact (Finset.mem_insert.mp hyC).elim (· ▸ hx) (fun h ↦ Finset.mem_of_mem_erase (hT.1 h))
        · exact (Finset.mem_sdiff.mp (hQbi ▸ Finset.mem_biUnion.mpr ⟨C, hCQ, hyC⟩)).1
    have hdisj : (Cands : Set (Finset α)).PairwiseDisjoint img :=
      fun T₁ hT₁ T₂ hT₂ hne ↦ Finset.disjoint_left.mpr fun P hP₁ hP₂ ↦ by
        have hPdisj := (mem_dBlockPartitions_iff.mp
          (hbiU ▸ Finset.mem_biUnion.mpr ⟨T₁, hT₁, hP₁⟩)).2.1
        rcases Finset.mem_image.mp hP₁ with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hP₂ with ⟨_, _, hEq⟩
        have h12 : insert x T₁ = insert x T₂ := by_contra fun hBne ↦
          Finset.disjoint_left.mp (hPdisj (Finset.mem_insert_self _ _)
            (hEq ▸ Finset.mem_insert_self _ _) hBne) (Finset.mem_insert_self _ _)
            (Finset.mem_insert_self _ _)
        exact hne (by
          rw [← Finset.erase_insert (hxT_of hT₁), h12, Finset.erase_insert (hxT_of hT₂)])
    have hnotMem : ∀ T, ∀ Q ∈ dBlockPartitions d (S \ insert x T), insert x T ∉ Q :=
      fun T Q hQ hmem ↦ (Finset.mem_sdiff.mp ((mem_dBlockPartitions_iff.mp hQ).2.2 ▸
        Finset.mem_biUnion.mpr ⟨insert x T, hmem, Finset.mem_insert_self x T⟩)).2
        (Finset.mem_insert_self x T)
    have hterm : ∀ T ∈ Cands, u ! * d ! ^ u * #(img T) = (d * u) ! := fun T hT ↦ by
      rw [Finset.card_image_of_injOn fun Q₁ hQ₁ Q₂ hQ₂ hEq ↦ by
        rw [← Finset.erase_insert (hnotMem T Q₁ hQ₁), hEq, Finset.erase_insert (hnotMem T Q₂ hQ₂)]]
      have hxT := hxT_of hT; rw [Finset.mem_powersetCard] at hT
      exact ih (by rw [Finset.card_sdiff_of_subset
        (Finset.insert_subset hx (hT.1.trans (Finset.erase_subset x S))),
        Finset.card_insert_of_notMem hxT, hT.2, hS]; omega)
    have hsum_mul : u ! * d ! ^ u * #(dBlockPartitions d S) = #Cands * (d * u) ! := by
      rw [hbiU, Finset.card_biUnion hdisj, Finset.mul_sum, Finset.sum_congr rfl hterm,
        Finset.sum_const, smul_eq_mul]
    have hchoose : (d - 1) ! * (d * u) ! * #Cands = (d * u + (d - 1)) ! := by
      have h := Nat.choose_mul_factorial_mul_factorial
        (n := d * u + (d - 1)) (k := d - 1) (by omega)
      rw [Nat.add_sub_cancel] at h; rw [show #Cands = (d * u + (d - 1)).choose (d - 1) by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx, hS]; congr 1; omega]; linarith
    calc (u + 1) ! * d ! ^ (u + 1) * #(dBlockPartitions d S)
        = (u + 1) * d * ((d - 1) ! * (u ! * d ! ^ u * #(dBlockPartitions d S))) := by
          rw [Nat.factorial_succ, pow_succ, ← Nat.mul_factorial_pred (by omega : d ≠ 0)]; ring
      _ = (d * (u + 1)) * ((d - 1) ! * (d * u) ! * #Cands) := by rw [hsum_mul]; ring
      _ = (d * (u + 1)) * (d * u + (d - 1)) ! := by rw [hchoose]
      _ = (d * (u + 1)) ! := by
          have htop : d * (u + 1) = (d * u + (d - 1)) + 1 := by omega
          conv_rhs => rw [htop, Nat.factorial_succ, ← htop]
private lemma card_fun_fiber_card_eq {ι : Type*} [DecidableEq ι] (I : Finset ι) (B : Finset α)
    (k : α → ℕ) (hsum : ∑ v ∈ B, k v = #I) :
    #(Finset.univ.filter fun g : I → B ↦
      ∀ v : B, #(Finset.univ.filter fun i : I ↦ g i = v) = k v.val) = Nat.multinomial B k := by
  classical
  induction B using Finset.induction generalizing I with
  | empty =>
    rw [Finset.sum_empty] at hsum; obtain rfl := Finset.card_eq_zero.mp hsum.symm
    rw [Nat.multinomial_empty, Finset.filter_true_of_mem
      fun _ _ v ↦ (Finset.notMem_empty v.val v.property).elim, Finset.card_univ]
    have : Unique ((∅ : Finset ι) → (∅ : Finset α)) :=
      ⟨⟨fun i ↦ (notMem_empty i.val i.property).elim⟩,
        fun _ ↦ funext fun i ↦ (notMem_empty i.val i.property).elim⟩
    exact Fintype.card_unique
  | @insert b B hb ih =>
    rw [Finset.sum_insert hb] at hsum
    let b' : (insert b B : Finset α) := ⟨b, Finset.mem_insert_self b B⟩
    let Target := Finset.univ.filter fun g : I → (insert b B : Finset α) ↦
      ∀ v : (insert b B : Finset α), #(Finset.univ.filter fun i : I ↦ g i = v) = k v.val
    let Subsets := I.powersetCard (k b)
    let preB (g : I → (insert b B : Finset α)) : Finset ι :=
      (I.attach.filter fun i ↦ g i = b').image Subtype.val
    let Slice (J : Finset ι) := Target.filter fun g ↦ preB g = J
    let Fib (J : Finset ι) := Finset.univ.filter fun h : (I \ J : Finset ι) → B ↦
      ∀ v : B, #(Finset.univ.filter fun i : (I \ J : Finset ι) ↦ h i = v) = k v.val
    have hpreB_iff : ∀ (g : I → (insert b B : Finset α)) (i : I), i.val ∈ preB g ↔ g i = b' :=
      fun g i ↦ by
        simp only [preB, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
        exact ⟨fun ⟨_, hj, hji⟩ ↦ (Subtype.ext hji) ▸ hj, fun h ↦ ⟨i, h, rfl⟩⟩
    have hbiU : Target = Subsets.biUnion Slice := by
      ext g; simp only [Finset.mem_biUnion, Slice, Finset.mem_filter]
      refine ⟨fun hg ↦ ⟨preB g, Finset.mem_powersetCard.mpr ⟨fun _ hx ↦ by
          rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact i.property,
        by rw [Finset.card_image_of_injective _ Subtype.val_injective]
           exact (Finset.mem_filter.mp hg).2 b'⟩, hg, rfl⟩, fun ⟨_, _, hg, _⟩ ↦ hg⟩
    have hdisj : (Subsets : Set (Finset ι)).PairwiseDisjoint Slice :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
    have hslice_card : ∀ J ∈ Subsets, #(Slice J) = #(Fib J) := fun J hJ ↦ by
      rw [Finset.mem_powersetCard] at hJ
      let rest (g : I → (insert b B : Finset α)) (hg : preB g = J) : (I \ J : Finset ι) → B :=
        fun i ↦ let ii : I := ⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩
          ⟨(g ii).val, (Finset.mem_insert.mp (g ii).property).resolve_left fun heq ↦
            (Finset.mem_sdiff.mp i.property).2 (hg ▸ (hpreB_iff g ii).mpr (Subtype.ext heq))⟩
      have hfib_bij : ∀ (g : I → (insert b B : Finset α)) (hg : preB g = J) (v : B),
          #(Finset.univ.filter fun i : (I \ J : Finset ι) ↦ rest g hg i = v) =
            #(Finset.univ.filter fun i : I ↦ g i = ⟨v.val, Finset.mem_insert_of_mem v.property⟩) :=
        fun g hg v ↦ Finset.card_bij (fun i _ ↦ (⟨i.val, (Finset.mem_sdiff.mp i.property).1⟩ : I))
          (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Subtype.ext (congrArg Subtype.val (a₁ := rest g hg i) (Finset.mem_filter.mp hi).2)⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun i hi ↦ by
            have hgi : g i = ⟨v.val, Finset.mem_insert_of_mem v.property⟩ :=
              (Finset.mem_filter.mp hi).2
            have hiJ : i.val ∉ J := fun hm ↦ by
              have hvb : v.val = b := congrArg Subtype.val
                (hgi.symm.trans ((hpreB_iff g i).mp (hg ▸ hm)))
              exact hb (hvb ▸ v.property)
            exact ⟨⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hiJ⟩⟩, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Subtype.ext (congrArg Subtype.val hgi : (g i).val = v.val)⟩, rfl⟩)
      refine Finset.card_bij (fun g hg ↦ rest g (Finset.mem_filter.mp hg).2)
        (fun g hg ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ by
          rw [hfib_bij g (Finset.mem_filter.mp hg).2 v]
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
            ⟨v.val, Finset.mem_insert_of_mem v.property⟩⟩)
        (fun g₁ hg₁ g₂ hg₂ hEq ↦ funext fun i ↦ by
          have hp1 := (Finset.mem_filter.mp hg₁).2; have hp2 := (Finset.mem_filter.mp hg₂).2
          by_cases hiJ : i.val ∈ J
          · exact ((hpreB_iff g₁ i).mp (hp1.symm ▸ hiJ)).trans
              ((hpreB_iff g₂ i).mp (hp2.symm ▸ hiJ)).symm
          · exact Subtype.ext (congrArg Subtype.val
              (a₁ := rest g₁ hp1 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hiJ⟩⟩)
              (congrFun hEq ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hiJ⟩⟩)))
        (fun h hh ↦ by
          let g : I → (insert b B : Finset α) := fun i ↦ if hi : i.val ∈ J then b'
            else let ii : (I \ J : Finset ι) := ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
              ⟨(h ii).val, Finset.mem_insert_of_mem (h ii).property⟩
          have hg_pre : preB g = J := by
            ext x; simp only [preB, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
              true_and]
            refine ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ by_contra fun hxJ ↦ by
                simp only [g, dite_eq_right hxJ] at hi
                have hbv : (h ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hxJ⟩⟩).val = b :=
                  congrArg Subtype.val hi
                exact hb (hbv ▸ (h ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hxJ⟩⟩).property),
              fun hx ↦ ⟨⟨x, hJ.1 hx⟩, by simp [g, hx], rfl⟩⟩
          have hrest_g : rest g hg_pre = h := funext fun i ↦
            Subtype.ext (by simp [rest, g, (Finset.mem_sdiff.mp i.property).2])
          refine ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v ↦ ?_⟩,
            hg_pre⟩, hrest_g⟩
          by_cases hvb : v.val = b
          · obtain rfl : v = b' := Subtype.ext hvb
            rw [show #(Finset.univ.filter fun i : I ↦ g i = b') = #(preB g) from by
              dsimp only [preB]; rw [Finset.card_image_of_injective _ Subtype.val_injective]; rfl,
              hg_pre, hJ.2]
          · have hvB : v.val ∈ B := (Finset.mem_insert.mp v.property).resolve_left hvb
            rw [show v = ⟨v.val, Finset.mem_insert_of_mem hvB⟩ from rfl,
              ← hfib_bij g hg_pre ⟨v.val, hvB⟩, hrest_g]
            exact (Finset.mem_filter.mp hh).2 ⟨v.val, hvB⟩)
    have hterm : ∀ J ∈ Subsets, #(Slice J) = Nat.multinomial B k := fun J hJ ↦
      (hslice_card J hJ).trans (ih (I \ J) (by
        rw [Finset.mem_powersetCard] at hJ; rw [Finset.card_sdiff_of_subset hJ.1, hJ.2]; omega))
    change #Target = Nat.multinomial (insert b B) k
    rw [hbiU, Finset.card_biUnion hdisj, Finset.sum_congr rfl hterm, Finset.sum_const,
      smul_eq_mul, Nat.multinomial_insert hb, Finset.card_powersetCard, hsum.symm,
      Nat.choose_symm_add, mul_comm]

end CountingHelpers

/-! ### 3. Rooted Tree Parents and Bacher's Uniform Degree Enumeration Formula -/

section TreeParentHelpers

variable {b : ℕ} {V : Type*}

private lemma mem_toH_V' (H : UniformHypergraph b V) (v : V) : v ∈ H.toHypergraph.vertexSet := by
  simp
private lemma mem_toH_E' {H : UniformHypergraph b V} {S : Set V} :
    S ∈ H.toHypergraph.edgeSet ↔ ∃ e ∈ H.edges, (e : Set V) = S := by simp [toHypergraph_edgeSet]
private abbrev LeviNode (T : UniformHypergraph b V) :=
  ↑T.toHypergraph.vertexSet ⊕ ↑T.toHypergraph.edgeSet
private abbrev vNode (T : UniformHypergraph b V) (v : V) : LeviNode T := Sum.inl ⟨v, mem_toH_V' T v⟩
private abbrev eNode (T : UniformHypergraph b V) (e : T.edges) : LeviNode T :=
  Sum.inr ⟨(e.val : Set V), coe_mem_toHypergraph_edgeSet.mpr e.property⟩

private noncomputable def treeParent {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    (root : W) {x : W} (_hx : x ≠ root) : W :=
  match Classical.choose (hG.existsUnique_path x root) with
  | .nil => x | .cons (v := y) _ _ => y
private lemma treeParent_cast {W : Type*} {G₁ G₂ : SimpleGraph W} (hEq : G₁ = G₂)
    (hG₁ : G₁.IsTree) (root : W) {x : W} (hx : x ≠ root) :
    treeParent (hEq ▸ hG₁) root hx = treeParent hG₁ root hx := by subst hEq; rfl
private lemma treeParent_adj {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    (root : W) {x : W} (hx : x ≠ root) : G.Adj x (treeParent hG root hx) := by
  unfold treeParent; generalize Classical.choose (hG.existsUnique_path x root) = p
  cases p with | nil => exact (hx rfl).elim | cons hadj _ => exact hadj
private lemma treeParent_eq_iff {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    (root : W) {x y : W} (hx : x ≠ root) (hadj : G.Adj x y) :
    treeParent hG root hx = y ↔ ∃ q : G.Walk y root, q.IsPath ∧ x ∉ q.support := by
  unfold treeParent; have hp_spec := Classical.choose_spec (hG.existsUnique_path x root)
  generalize Classical.choose (hG.existsUnique_path x root) = p at hp_spec ⊢
  cases p with
  | nil => exact (hx rfl).elim
  | cons hxy' q' =>
    dsimp only; refine ⟨fun h ↦ h ▸ ⟨q', (SimpleGraph.Walk.cons_isPath_iff hxy' q').mp hp_spec.1⟩,
      fun ⟨q, hq, hx_not⟩ ↦ ?_⟩
    cases hp_spec.2 (.cons hadj q) ((SimpleGraph.Walk.cons_isPath_iff hadj q).mpr ⟨hq, hx_not⟩); rfl
private lemma treeParent_dichotomy {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    (root : W) {x y : W} (hadj : G.Adj x y) :
    (∃ hx : x ≠ root, treeParent hG root hx = y) ∨
      (∃ hy : y ≠ root, treeParent hG root hy = x) := by
  classical
  obtain ⟨px, hpx⟩ := (hG.existsUnique_path x root).exists
  by_cases hy_mem : y ∈ px.support
  · have hx : x ≠ root := fun hEq ↦ by
      subst hEq; cases (hG.existsUnique_path x x).unique hpx .nil
      exact hadj.ne' (by simpa using hy_mem)
    refine Or.inl ⟨hx, (treeParent_eq_iff hG root hx hadj).mpr ⟨px.dropUntil y hy_mem,
      hpx.dropUntil hy_mem, fun hx_in ↦ ?_⟩⟩
    have hnodup := hpx.support_nodup
    rw [← px.take_spec hy_mem, SimpleGraph.Walk.support_append] at hnodup
    rw [show (px.dropUntil y hy_mem).support = y :: (px.dropUntil y hy_mem).support.tail by
      cases px.dropUntil y hy_mem <;> simp, List.mem_cons] at hx_in
    exact hx_in.elim hadj.ne fun hx_tail ↦
      (List.nodup_append.mp hnodup).2.2 x (SimpleGraph.Walk.start_mem_support _) x hx_tail rfl
  · exact Or.inr ⟨fun h ↦ hy_mem (h ▸ SimpleGraph.Walk.end_mem_support px),
      (treeParent_eq_iff hG root _ hadj.symm).mpr ⟨px, hpx, hy_mem⟩⟩
private lemma treeParent_not_both {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    (root : W) {x y : W} (hx : x ≠ root) (hy : y ≠ root)
    (h1 : treeParent hG root hx = y) (h2 : treeParent hG root hy = x) : False := by
  have hadj : G.Adj x y := h1 ▸ treeParent_adj hG root hx
  obtain ⟨qy, hqy, hx_not⟩ := (treeParent_eq_iff hG root hx hadj).mp h1
  obtain ⟨qx, hqx, hy_not⟩ := (treeParent_eq_iff hG root hy hadj.symm).mp h2
  have heq : SimpleGraph.Walk.cons hadj qy = qx := (hG.existsUnique_path x root).unique
    ((SimpleGraph.Walk.cons_isPath_iff hadj qy).mpr ⟨hqy, hx_not⟩) hqx
  exact hy_not (heq ▸ by simp [SimpleGraph.Walk.start_mem_support])
private lemma card_treeChildren {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} (hG : G.IsTree) (root x : W) :
    #(Finset.univ.filter fun y : W ↦ ∃ hy : y ≠ root, treeParent hG root hy = x) =
      if x = root then (G.neighborSet x).ncard else (G.neighborSet x).ncard - 1 := by
  classical
  have hncard : (G.neighborSet x).ncard = #(Finset.univ.filter fun y : W ↦ G.Adj x y) := by
    rw [← Set.ncard_coe_finset]; congr 1; ext y; simp [SimpleGraph.mem_neighborSet]
  rw [hncard]; by_cases hxr : x = root
  · subst hxr; rw [ite_eq_left rfl]; congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hy, hpar⟩ ↦ (hpar ▸ treeParent_adj hG x hy).symm, fun hadj ↦
      (treeParent_dichotomy hG x hadj).elim (fun ⟨hx, _⟩ ↦ (hx rfl).elim) id⟩
  · rw [ite_eq_right hxr, ← Finset.card_erase_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, treeParent_adj hG root hxr⟩)]
    congr 1; ext y; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hy, hpar⟩ ↦ ⟨fun hyp ↦ treeParent_not_both hG root hxr hy hyp.symm hpar,
        (hpar ▸ treeParent_adj hG root hy).symm⟩,
      fun ⟨hyp, hadj⟩ ↦ (treeParent_dichotomy hG root hadj).elim
        (fun ⟨_, hpar⟩ ↦ (hyp hpar.symm).elim) id⟩
private lemma card_option_treeChildren {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : SimpleGraph (Option ι)} (hG : G.IsTree) (x : Option ι) :
    #(Finset.univ.filter fun C : ι ↦ treeParent hG none (Option.some_ne_none C) = x) =
      if x = none then (G.neighborSet x).ncard else (G.neighborSet x).ncard - 1 := by
  classical
  rw [← card_treeChildren hG none x]
  exact Finset.card_bij (fun C _ ↦ some C)
    (fun C hC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some_ne_none C,
      (Finset.mem_filter.mp hC).2⟩) (fun _ _ _ _ h ↦ Option.some.inj h)
    (fun y hy ↦ match y, (Finset.mem_filter.mp hy).2 with
      | none, ⟨hy_ne, _⟩ => (hy_ne rfl).elim
      | some C, ⟨_, hpar⟩ => ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpar⟩, rfl⟩)

private lemma isTree_of_parentMap {W : Type*} [Finite W]
    (root : W) (par : {x : W // x ≠ root} → W) (rank : W → ℕ)
    (hrank : ∀ x : {x : W // x ≠ root}, rank (par x) < rank x.val) :
    let G : SimpleGraph W := SimpleGraph.fromRel fun x y ↦ ∃ hx : x ≠ root, par ⟨x, hx⟩ = y
    ∃ hG : G.IsTree, ∀ (x : W) (hx : x ≠ root), treeParent hG root hx = par ⟨x, hx⟩ := by
  let _ := Fintype.ofFinite W; classical
  let G : SimpleGraph W := SimpleGraph.fromRel fun x y ↦ ∃ hx : x ≠ root, par ⟨x, hx⟩ = y
  have hadj_par : ∀ (x : W) (hx : x ≠ root), G.Adj x (par ⟨x, hx⟩) := fun x hx ↦
    ⟨fun hEq ↦ Nat.ne_of_lt (hrank ⟨x, hx⟩) (congrArg rank hEq.symm), Or.inl ⟨hx, rfl⟩⟩
  have hpath : ∀ n (x : W), rank x = n →
      ∃ p : G.Walk x root, p.IsPath ∧ ∀ w ∈ p.support, rank w ≤ rank x := fun n ↦ by
    induction n using Nat.strong_induction_on with | ind n ih =>
      intro x hx; by_cases hxr : x = root
      · subst hxr; exact ⟨.nil, .nil, fun w hw ↦ by
          simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ le_rfl⟩
      · have hlt : rank (par ⟨x, hxr⟩) < rank x := hrank ⟨x, hxr⟩
        obtain ⟨q, hq, hq_rank⟩ := ih (rank (par ⟨x, hxr⟩)) (by omega) _ rfl
        refine ⟨.cons (hadj_par x hxr) q, (SimpleGraph.Walk.cons_isPath_iff _ q).mpr
          ⟨hq, fun hm ↦ by have := hq_rank x hm; omega⟩, fun w hw ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        exact hw.elim (· ▸ le_rfl) fun hwq ↦ (hq_rank w hwq).trans hlt.le
  have _ : Nonempty W := ⟨root⟩
  have hconn : G.Connected := ⟨fun x y ↦
    (hpath _ x rfl).choose.reachable.trans (hpath _ y rfl).choose.reachable.symm⟩
  have hedge_le : G.edgeFinset.card ≤ Fintype.card W - 1 :=
    (Finset.card_le_card (s := G.edgeFinset)
      (t := Finset.univ.image fun x : {x : W // x ≠ root} ↦ s(x.val, par x)) fun e he ↦ by
        rcases e with ⟨u, v⟩; rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.2.elim (fun ⟨hu, h⟩ ↦ h ▸ Finset.mem_image.mpr ⟨⟨u, hu⟩, Finset.mem_univ _, rfl⟩)
          (fun ⟨hv, h⟩ ↦ h ▸ Finset.mem_image.mpr ⟨⟨v, hv⟩, Finset.mem_univ _, Sym2.eq_swap⟩)).trans
      (Finset.card_image_le.trans <| by
        rw [Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_subtype_eq])
  have htree : G.IsTree := by
    rw [SimpleGraph.isTree_iff_connected_and_card]; refine ⟨hconn, ?_⟩
    have hge := hconn.card_vert_le_card_edgeSet_add_one
    have hfin : G.edgeSet.ncard = G.edgeFinset.card := by
      rw [← Set.ncard_coe_finset]; congr 1; ext e; simp
    rw [Nat.card_coe_set_eq, hfin, Nat.card_eq_fintype_card] at hge ⊢
    have hpos : 0 < Fintype.card W := Fintype.card_pos; omega
  refine ⟨htree, fun x hx ↦ (treeParent_eq_iff htree root hx (hadj_par x hx)).mpr ?_⟩
  obtain ⟨q, hq, hq_rank⟩ := hpath _ (par ⟨x, hx⟩) rfl
  exact ⟨q, hq, fun hm ↦ Nat.not_lt_of_ge (hq_rank x hm) (hrank ⟨x, hx⟩)⟩

private lemma leviGraph_ncard_neighborSet_inl [DecidableEq V] (T : UniformHypergraph b V) (v : V) :
    (T.toHypergraph.leviGraph.neighborSet (vNode T v)).ncard = T.degree v := by
  classical
  rw [show T.toHypergraph.leviGraph.neighborSet (vNode T v) =
      ((T.incEdges v).attach.image fun e ↦
        eNode T ⟨e.val, (mem_incEdges_iff.mp e.property).1⟩ : Set _) by
    ext (u | f)
    · simp
    · simp only [SimpleGraph.mem_neighborSet, Finset.coe_image, Set.mem_image,
        Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists, Sum.inr.injEq]
      refine ⟨fun hvf ↦ ?_, fun ⟨e, he, hfe⟩ ↦ ?_⟩
      · rcases mem_toH_E'.mp f.property with ⟨e, he, hfe⟩
        exact ⟨e, mem_incEdges_iff.mpr
          ⟨he, by change v ∈ f.val at hvf; rw [← hfe] at hvf; exact hvf⟩, Subtype.ext hfe⟩
      · change v ∈ f.val; rw [← congrArg Subtype.val hfe]; exact (mem_incEdges_iff.mp he).2,
    Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun _ _ h ↦
      Subtype.ext (Finset.coe_injective (congrArg Subtype.val (Sum.inr.inj h)))),
    Finset.card_attach, ← degree_def]

private noncomputable def edgeParent {T : UniformHypergraph b V} (hT : T.IsLooseHypertree)
    (r : V) (e : T.edges) : V :=
  match treeParent ((isLooseHypertree_def T).mp hT) (vNode T r) (x := eNode T e) Sum.inr_ne_inl with
  | Sum.inl v => v.val | Sum.inr _ => r
private lemma edgeParent_spec {T : UniformHypergraph b V} (hT : T.IsLooseHypertree)
    (r : V) (e : T.edges) :
    treeParent ((isLooseHypertree_def T).mp hT) (vNode T r) (x := eNode T e) Sum.inr_ne_inl =
      vNode T (edgeParent hT r e) ∧ edgeParent hT r e ∈ e.val := by
  let hT' : T.toHypergraph.leviGraph.IsTree := (isLooseHypertree_def T).mp hT
  have hadj := treeParent_adj hT' (vNode T r) (x := eNode T e) Sum.inr_ne_inl
  cases h : treeParent hT' (vNode T r) (x := eNode T e) Sum.inr_ne_inl with
  | inr _ => rw [h] at hadj; exact hadj.elim
  | inl v =>
    have hed : edgeParent hT r e = v.val := by unfold edgeParent; rw [h]
    rw [h] at hadj; exact ⟨congrArg Sum.inl (Subtype.ext hed.symm), hed ▸ hadj⟩
private noncomputable def edgeChildBlock [DecidableEq V] {T : UniformHypergraph b V}
    (hT : T.IsLooseHypertree) (r : V) (e : T.edges) : Finset V := e.val.erase (edgeParent hT r e)
private noncomputable def rootedBlockPartition [DecidableEq V] {T : UniformHypergraph b V}
    (hT : T.IsLooseHypertree) (r : V) : Finset (Finset V) :=
  T.edges.attach.image (edgeChildBlock hT r)
private lemma mem_edgeChildBlock_iff [DecidableEq V] {T : UniformHypergraph b V}
    (hT : T.IsLooseHypertree) (r : V) (e : T.edges) (v : V) :
    v ∈ edgeChildBlock hT r e ↔ ∃ hv : vNode T v ≠ vNode T r,
      treeParent ((isLooseHypertree_def T).mp hT) (vNode T r) hv = eNode T e := by
  let hT' : T.toHypergraph.leviGraph.IsTree := (isLooseHypertree_def T).mp hT
  have hpe := edgeParent_spec hT r e; simp only [edgeChildBlock, Finset.mem_erase]
  refine ⟨fun ⟨hne_p, hve⟩ ↦ (treeParent_dichotomy hT' (vNode T r)
      (show T.toHypergraph.leviGraph.Adj (vNode T v) (eNode T e) from hve)).elim id
      fun ⟨_, hpar⟩ ↦ (hne_p (congrArg Subtype.val (Sum.inl.inj (hpar.symm.trans hpe.1)))).elim,
    fun ⟨hv, hpar⟩ ↦ ⟨fun hEq ↦ treeParent_not_both hT' _ hv Sum.inr_ne_inl hpar
      (hpe.1.trans (congrArg Sum.inl (Subtype.ext hEq)).symm),
      by have hadj := treeParent_adj hT' (vNode T r) hv; rw [hpar] at hadj; exact hadj⟩⟩
private lemma edgeChildBlock_injective [DecidableEq V] (hb : 2 ≤ b)
    {T : UniformHypergraph b V} (hT : T.IsLooseHypertree) (r : V) :
    Function.Injective (edgeChildBlock hT r) := fun e₁ e₂ heq ↦ by
  obtain ⟨v, hv₁⟩ := Finset.card_pos.mp (show 0 < #(edgeChildBlock hT r e₁) by
    rw [edgeChildBlock, Finset.card_erase_of_mem (edgeParent_spec hT r e₁).2,
      T.edge_card e₁.val e₁.property]
    omega)
  exact Subtype.ext (Finset.coe_injective (congrArg Subtype.val (Sum.inr.inj
    (((mem_edgeChildBlock_iff hT r e₁ v).mp hv₁).2.symm.trans
      ((mem_edgeChildBlock_iff hT r e₂ v).mp (heq ▸ hv₁)).2))))
private lemma rootedBlockPartition_mem_dBlockPartitions [Fintype V] [DecidableEq V]
    {T : UniformHypergraph b V} (hT : T.IsLooseHypertree) (r : V) :
    rootedBlockPartition hT r ∈ dBlockPartitions (b - 1) (Finset.univ.erase r) := by
  rw [mem_dBlockPartitions_iff]
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, ?_⟩
  · rcases Finset.mem_image.mp hB with ⟨e, _, rfl⟩
    rw [edgeChildBlock, Finset.card_erase_of_mem (edgeParent_spec hT r e).2,
      T.edge_card e.val e.property]
  · rcases Finset.mem_image.mp hB₁ with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hB₂ with ⟨e₂, _, rfl⟩
    refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ hne <| congrArg (edgeChildBlock hT r) <|
      Subtype.ext (Finset.coe_injective (congrArg Subtype.val (Sum.inr.inj
        (((mem_edgeChildBlock_iff hT r e₁ v).mp hv₁).2.symm.trans
          ((mem_edgeChildBlock_iff hT r e₂ v).mp hv₂).2))))
  · ext v
    simp only [rootedBlockPartition, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach,
      true_and, id_eq, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun ⟨_, ⟨e, rfl⟩, hv⟩ hEq ↦ ((mem_edgeChildBlock_iff hT r e v).mp hv).1
        (congrArg Sum.inl (Subtype.ext hEq)), fun hvr ↦ ?_⟩
    let hT' : T.toHypergraph.leviGraph.IsTree := (isLooseHypertree_def T).mp hT
    have hv_ne : vNode T v ≠ vNode T r := fun h ↦ hvr (congrArg Subtype.val (Sum.inl.inj h))
    have hadj := treeParent_adj hT' (vNode T r) hv_ne
    cases hp : treeParent hT' (vNode T r) hv_ne with
    | inl _ => rw [hp] at hadj; exact hadj.elim
    | inr f =>
      rcases mem_toH_E'.mp f.property with ⟨e, he, hfe⟩
      exact ⟨edgeChildBlock hT r ⟨e, he⟩, ⟨⟨e, he⟩, rfl⟩,
        (mem_edgeChildBlock_iff hT r ⟨e, he⟩ v).mpr
          ⟨hv_ne, hp.trans (congrArg Sum.inr (Subtype.ext hfe.symm))⟩⟩
private lemma treePathLen_parent {W : Type*} {G : SimpleGraph W} (hG : G.IsTree)
    (root : W) {x : W} (hx : x ≠ root) :
    (Classical.choose (hG.existsUnique_path (treeParent hG root hx) root)).length + 1 =
      (Classical.choose (hG.existsUnique_path x root)).length := by
  have hadj := treeParent_adj hG root hx
  obtain ⟨q, hq, hnot⟩ := (treeParent_eq_iff hG root hx hadj).mp rfl
  have hq_eq := (hG.existsUnique_path _ root).unique hq
    (Classical.choose_spec (hG.existsUnique_path _ root)).1
  have hx_eq := (hG.existsUnique_path x root).unique
    ((SimpleGraph.Walk.cons_isPath_iff hadj q).mpr ⟨hq, hnot⟩)
    (Classical.choose_spec (hG.existsUnique_path x root)).1
  rw [← hx_eq, ← hq_eq]; simp

end TreeParentHelpers

section PartitionHelpers

variable {b : ℕ} {V : Type*}

private def excessOpt (r : V) (a : V → ℕ) (P : Finset (Finset V)) : Option P → ℕ
  | none => a r - 1 | some B => ∑ v ∈ B.val, (a v - 1)

private noncomputable def partEdgeOf [DecidableEq V] {r : V} {P : Finset (Finset V)}
    {T : UniformHypergraph b V} (hT : T.IsLooseHypertree) (hpart : rootedBlockPartition hT r = P)
    (B : P) : T.edges :=
  Classical.choose (show ∃ e : T.edges, edgeChildBlock hT r e = B.val from
    let ⟨e, _, he⟩ := Finset.mem_image.mp (show B.val ∈ T.edges.attach.image (edgeChildBlock hT r)
      from hpart ▸ B.property); ⟨e, he⟩)
private lemma partEdgeOf_child [DecidableEq V] {r : V} {P : Finset (Finset V)}
    {T : UniformHypergraph b V} (hT : T.IsLooseHypertree) (hpart : rootedBlockPartition hT r = P)
    (B : P) : edgeChildBlock hT r (partEdgeOf hT hpart B) = B.val :=
  Classical.choose_spec (show ∃ e : T.edges, edgeChildBlock hT r e = B.val from
    let ⟨e, _, he⟩ := Finset.mem_image.mp (show B.val ∈ T.edges.attach.image (edgeChildBlock hT r)
      from hpart ▸ B.property); ⟨e, he⟩)
private lemma partEdgeOf_eq [DecidableEq V] (hb : 2 ≤ b) {r : V} {P : Finset (Finset V)}
    {T : UniformHypergraph b V} (hT : T.IsLooseHypertree) (hpart : rootedBlockPartition hT r = P)
    (e : T.edges) (B : P) (heq : edgeChildBlock hT r e = B.val) : partEdgeOf hT hpart B = e :=
  edgeChildBlock_injective hb hT r ((partEdgeOf_child hT hpart B).trans heq.symm)
private noncomputable def partParVert [DecidableEq V] {r : V} {P : Finset (Finset V)}
    {T : UniformHypergraph b V} (hT : T.IsLooseHypertree) (hpart : rootedBlockPartition hT r = P)
    (B : P) : V := edgeParent hT r (partEdgeOf hT hpart B)

private lemma card_filter_partParVert [Finite V] [DecidableEq V] (hb : 2 ≤ b) {r : V}
    {P : Finset (Finset V)} {T : UniformHypergraph b V} (hT : T.IsLooseHypertree)
    (hpart : rootedBlockPartition hT r = P) (v : V) :
    #(Finset.univ.filter fun B : P ↦ partParVert hT hpart B = v) =
      if v = r then T.degree r else T.degree v - 1 := by
  let _ := Fintype.ofFinite V; classical
  let hT' : T.toHypergraph.leviGraph.IsTree := (isLooseHypertree_def T).mp hT
  have hch := card_treeChildren hT' (vNode T r) (vNode T v)
  rw [leviGraph_ncard_neighborSet_inl] at hch
  have hch_bij : #(Finset.univ.filter fun B : P ↦ partParVert hT hpart B = v) =
      #(Finset.univ.filter fun y : LeviNode T ↦
        ∃ hy : y ≠ vNode T r, treeParent hT' (vNode T r) hy = vNode T v) :=
    Finset.card_bij (fun B _ ↦ eNode T (partEdgeOf hT hpart B))
      (fun B hB ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sum.inr_ne_inl,
        (edgeParent_spec hT r (partEdgeOf hT hpart B)).1.trans
          (congrArg Sum.inl (Subtype.ext (Finset.mem_filter.mp hB).2))⟩)
      (fun B₁ _ B₂ _ hEq ↦ Subtype.ext ((partEdgeOf_child hT hpart B₁).symm.trans
        ((congrArg (edgeChildBlock hT r) (Subtype.ext (Finset.coe_injective
          (congrArg Subtype.val (Sum.inr.inj hEq))))).trans (partEdgeOf_child hT hpart B₂))))
      (fun y hy ↦ by
        rcases (Finset.mem_filter.mp hy).2 with ⟨hy_ne, hpar⟩
        have hadj := hpar ▸ treeParent_adj hT' (vNode T r) hy_ne
        cases y with
        | inl _ => exact hadj.elim
        | inr f =>
          rcases mem_toH_E'.mp f.property with ⟨e, he, hfe⟩
          let B : P := ⟨edgeChildBlock hT r ⟨e, he⟩,
            hpart ▸ Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩)⟩
          have hBe : partEdgeOf hT hpart B = ⟨e, he⟩ := partEdgeOf_eq hb hT hpart ⟨e, he⟩ B rfl
          refine ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            by simp only [eNode, hBe, Sum.inr.injEq]; exact Subtype.ext hfe⟩
          dsimp only [partParVert]; rw [hBe]
          have h2 : treeParent hT' (vNode T r) (x := eNode T ⟨e, he⟩) Sum.inr_ne_inl =
              vNode T v := by cases (congrArg Sum.inr (Subtype.ext hfe.symm) :
                (Sum.inr f : LeviNode T) = eNode T ⟨e, he⟩); exact hpar
          exact congrArg Subtype.val
            (Sum.inl.inj ((edgeParent_spec hT r ⟨e, he⟩).1.symm.trans h2)))
  rw [hch_bij, hch]; by_cases hvr : v = r
  · subst hvr; simp
  · rw [ite_eq_right (fun h ↦ hvr (congrArg Subtype.val (Sum.inl.inj h))), ite_eq_right hvr]

private noncomputable def partTreeCh {P : Finset (Finset V)} {G : SimpleGraph (Option P)}
    (hG : G.IsTree) (B : P) : Finset P := by
  classical
  exact Finset.univ.filter fun C : P ↦ treeParent hG none (Option.some_ne_none C) = some B
private lemma mem_partTreeCh_iff {P : Finset (Finset V)} {G : SimpleGraph (Option P)}
    (hG : G.IsTree) {B C : P} :
    C ∈ partTreeCh hG B ↔ treeParent hG none (Option.some_ne_none C) = some B := by
  classical
  simp [partTreeCh]
private noncomputable def partPVert (r : V) {P : Finset (Finset V)} {G : SimpleGraph (Option P)}
    (hG : G.IsTree) (ψ : ∀ B : P, (partTreeCh hG B) → B.val) (B : P) : V :=
  match hp : treeParent hG none (Option.some_ne_none B) with
  | none => r | some C => (ψ C ⟨B, (mem_partTreeCh_iff hG).mpr hp⟩).val
private lemma partPVert_some (r : V) {P : Finset (Finset V)} {G : SimpleGraph (Option P)}
    (hG : G.IsTree) (ψ : ∀ B : P, (partTreeCh hG B) → B.val) {B C : P}
    (hp : treeParent hG none (Option.some_ne_none B) = some C) :
    partPVert r hG ψ B = (ψ C ⟨B, (mem_partTreeCh_iff hG).mpr hp⟩).val := by
  dsimp only [partPVert]; split
  · rename_i h; rw [hp] at h; cases h
  · rename_i C' h; rw [hp] at h; cases Option.some.inj h; rfl

end PartitionHelpers

section BacherFormula

variable {b : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def fiberOverPartition (b : ℕ) (r : V) (a : V → ℕ)
    (P : Finset (Finset V)) : Finset (UniformHypergraph b V) :=
  @Finset.filter _ (fun T ↦ ∃ hT : T.IsLooseHypertree, rootedBlockPartition hT r = P)
    (Classical.decPred _) (looseHypertreesWithDeg b V a)
private lemma mem_fiberOverPartition_iff {r : V} {a : V → ℕ} {P : Finset (Finset V)}
    {T : UniformHypergraph b V} :
    T ∈ fiberOverPartition b r a P ↔ T.IsLooseHypertree ∧ (∀ v : V, T.degree v = a v) ∧
      ∃ hT : T.IsLooseHypertree, rootedBlockPartition hT r = P := by
  simp [fiberOverPartition, and_assoc]

private noncomputable def blockOfPart (r : V) {P : Finset (Finset V)}
    (hP_bi : P.biUnion id = Finset.univ.erase r) (v : V) : Option P :=
  if hvr : v = r then none
  else have hv_bi : v ∈ P.biUnion id := hP_bi ▸ Finset.mem_erase.mpr ⟨hvr, Finset.mem_univ v⟩
    some ⟨Classical.choose (Finset.mem_biUnion.mp hv_bi),
      (Classical.choose_spec (Finset.mem_biUnion.mp hv_bi)).1⟩
private lemma blockOfPart_eq_some {r : V} {P : Finset (Finset V)}
    (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {v : V} {B : P} :
    blockOfPart r hP_bi v = some B ↔ v ∈ B.val := by
  have hr_not_B : r ∉ B.val := fun hrB ↦
    (Finset.mem_erase.mp (hP_bi ▸ Finset.mem_biUnion.mpr ⟨B.val, B.property, hrB⟩)).1 rfl
  dsimp only [blockOfPart]; by_cases hvr : v = r
  · subst hvr; rw [dite_eq_left rfl]; exact ⟨by simp, fun h ↦ (hr_not_B h).elim⟩
  · rw [dite_eq_right hvr, Option.some.injEq]; generalize_proofs h1
    set C := Classical.choose h1; have hC : C ∈ P ∧ v ∈ C := Classical.choose_spec h1
    exact ⟨fun h ↦ (congrArg Subtype.val h : C = B.val) ▸ hC.2, fun hvB ↦ Subtype.ext <|
      by_contra fun hne ↦ Finset.disjoint_left.mp (hP_disj hC.1 B.property hne) hC.2 hvB⟩
private lemma blockOfPart_eq_none {r : V} {P : Finset (Finset V)}
    (hP_bi : P.biUnion id = Finset.univ.erase r) {v : V} :
    blockOfPart r hP_bi v = none ↔ v = r := by
  dsimp only [blockOfPart]; by_cases hvr : v = r <;> simp [hvr]

private noncomputable def partToGraph {r : V} {P : Finset (Finset V)}
    (hP_bi : P.biUnion id = Finset.univ.erase r) {T : UniformHypergraph b V}
    (hT : T.IsLooseHypertree) (hpart : rootedBlockPartition hT r = P) : SimpleGraph (Option P) :=
  SimpleGraph.fromRel fun x y ↦
    ∃ B : P, x = some B ∧ blockOfPart r hP_bi (partParVert hT hpart B) = y

private lemma partToGraph_props (hb : 2 ≤ b) {r : V} {a : V → ℕ} (ha_pos : ∀ v : V, 1 ≤ a v)
    {P : Finset (Finset V)} (hP_ne : 1 ≤ #P) (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {T : UniformHypergraph b V}
    (hT : T.IsLooseHypertree) (hdeg : ∀ v : V, T.degree v = a v)
    (hpart : rootedBlockPartition hT r = P) :
    ∃ hτ : (partToGraph hP_bi hT hpart).IsTree,
      (∀ B : P, treeParent hτ none (Option.some_ne_none B) =
        blockOfPart r hP_bi (partParVert hT hpart B)) ∧
      ∀ x : Option P, ((partToGraph hP_bi hT hpart).neighborSet x).ncard =
        excessOpt r a P x + 1 := by
  classical
  have hr_not_B : ∀ B ∈ P, r ∉ B := fun B hB hrB ↦
    (Finset.mem_erase.mp (hP_bi ▸ Finset.mem_biUnion.mpr ⟨B, hB, hrB⟩)).1 rfl
  have hT' : T.toHypergraph.leviGraph.IsTree := (isLooseHypertree_def T).mp hT
  let rankOpt : Option P → ℕ
    | none => 0
    | some B => (Classical.choose
        (hT'.existsUnique_path (eNode T (partEdgeOf hT hpart B)) (vNode T r))).length
  let parOpt : {x : Option P // x ≠ none} → Option P
    | ⟨none, hx⟩ => (hx rfl).elim | ⟨some B, _⟩ => blockOfPart r hP_bi (partParVert hT hpart B)
  have hrank : ∀ x : {x : Option P // x ≠ none}, rankOpt (parOpt x) < rankOpt x.val := by
    rintro ⟨none | B, hx⟩
    · exact (hx rfl).elim
    · dsimp only [parOpt]; cases hbc : blockOfPart r hP_bi (partParVert hT hpart B) with
      | none =>
        have h0 : rankOpt (some B) ≠ 0 :=
          fun h ↦ Sum.inr_ne_inl (SimpleGraph.Walk.eq_of_length_eq_zero h)
        dsimp only [rankOpt] at h0 ⊢; omega
      | some C =>
        dsimp only [rankOpt]; set v := partParVert hT hpart B
        obtain ⟨hv_ne, hv_par⟩ := (mem_edgeChildBlock_iff hT r (partEdgeOf hT hpart C) v).mp
          ((partEdgeOf_child hT hpart C).symm ▸ (blockOfPart_eq_some hP_disj hP_bi).mp hbc)
        have h1 := treePathLen_parent hT' (vNode T r)
          (x := eNode T (partEdgeOf hT hpart B)) Sum.inr_ne_inl
        have h2 := treePathLen_parent hT' (vNode T r) hv_ne
        have hv_eq : treeParent hT' (vNode T r) (x := eNode T (partEdgeOf hT hpart B))
            Sum.inr_ne_inl = vNode T v := (edgeParent_spec hT r (partEdgeOf hT hpart B)).1
        rw [hv_eq] at h1; rw [hv_par] at h2; omega
  have hGtree := isTree_of_parentMap none parOpt rankOpt hrank
  have hG_eq : (SimpleGraph.fromRel fun x y : Option P ↦ ∃ hx : x ≠ none, parOpt ⟨x, hx⟩ = y) =
      partToGraph hP_bi hT hpart := by
    congr 1; funext x y; apply propext; cases x with | none => simp | some B => simp [parOpt]
  have hτ_tree : (partToGraph hP_bi hT hpart).IsTree := hG_eq ▸ hGtree.choose
  have hτ_par : ∀ B : P, treeParent hτ_tree none (Option.some_ne_none B) =
      blockOfPart r hP_bi (partParVert hT hpart B) :=
    fun B ↦ (treeParent_cast hG_eq hGtree.choose none _).trans
      (hGtree.choose_spec (some B) (Option.some_ne_none B))
  refine ⟨hτ_tree, hτ_par, fun x ↦ ?_⟩
  have hch := card_option_treeChildren hτ_tree x; simp_rw [hτ_par] at hch
  cases x with
  | none =>
    rw [ite_eq_left rfl] at hch; rw [← hch,
      show (Finset.univ.filter fun C : P ↦ blockOfPart r hP_bi (partParVert hT hpart C) = none) =
        Finset.univ.filter fun C : P ↦ partParVert hT hpart C = r by
          ext C; simp [blockOfPart_eq_none],
      card_filter_partParVert hb hT hpart r, ite_eq_left rfl, hdeg r]
    dsimp only [excessOpt]; have := ha_pos r; omega
  | some B =>
    rw [ite_eq_right (Option.some_ne_none B)] at hch
    have _ : Nontrivial (Option P) := Fintype.one_lt_card_iff_nontrivial.mp
      (by rw [Fintype.card_option, Fintype.card_coe]; omega)
    have hpos_nc := hτ_tree.pos_ncard_neighborSet (some B)
    rw [show (Finset.univ.filter fun C : P ↦
          blockOfPart r hP_bi (partParVert hT hpart C) = some B) =
        B.val.biUnion fun v ↦ Finset.univ.filter fun C : P ↦ partParVert hT hpart C = v by
          ext C; simp [blockOfPart_eq_some hP_disj hP_bi],
      Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2),
      show ∑ v ∈ B.val, #(Finset.univ.filter fun C : P ↦ partParVert hT hpart C = v) =
        excessOpt r a P (some B) from Finset.sum_congr rfl fun v hv ↦ by
          rw [card_filter_partParVert hb hT hpart v,
            ite_eq_right (fun h : v = r ↦ hr_not_B B.val B.property (h ▸ hv)), hdeg v]] at hch
    omega

private lemma partPVert_block {r : V} {P : Finset (Finset V)}
    (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {G : SimpleGraph (Option P)} (hG : G.IsTree)
    (ψ : ∀ B : P, (partTreeCh hG B) → B.val) (B : P) :
    blockOfPart r hP_bi (partPVert r hG ψ B) = treeParent hG none (Option.some_ne_none B) := by
  dsimp only [partPVert]; split
  · rename_i hp; exact ((blockOfPart_eq_none hP_bi).mpr rfl).trans hp.symm
  · rename_i C hp; exact ((blockOfPart_eq_some hP_disj hP_bi).mpr (ψ C _).property).trans hp.symm
private lemma partPVert_not_mem {r : V} {P : Finset (Finset V)}
    (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {G : SimpleGraph (Option P)} (hG : G.IsTree)
    (ψ : ∀ B : P, (partTreeCh hG B) → B.val) (B : P) : partPVert r hG ψ B ∉ B.val :=
  fun hm ↦ (treeParent_adj hG none (Option.some_ne_none B)).ne
    ((partPVert_block hP_disj hP_bi hG ψ B).symm.trans
      ((blockOfPart_eq_some hP_disj hP_bi).mpr hm)).symm
private noncomputable def partMkTree (hb : 2 ≤ b) {r : V} {P : Finset (Finset V)}
    (hP_size : ∀ B ∈ P, #B = b - 1) (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {G : SimpleGraph (Option P)} (hG : G.IsTree)
    (ψ : ∀ B : P, (partTreeCh hG B) → B.val) : UniformHypergraph b V :=
  ⟨Finset.univ.image fun B : P ↦ insert (partPVert r hG ψ B) B.val, fun _ he ↦ by
    rcases Finset.mem_image.mp he with ⟨B, _, rfl⟩
    rw [Finset.card_insert_of_notMem (partPVert_not_mem hP_disj hP_bi hG ψ B),
      hP_size B.val B.property]
    omega⟩

private lemma partMkTree_isTree (hb : 2 ≤ b) {r : V} {P : Finset (Finset V)}
    (hP_size : ∀ B ∈ P, #B = b - 1) (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {G : SimpleGraph (Option P)} (hG : G.IsTree)
    (ψ : ∀ B : P, (partTreeCh hG B) → B.val) :
    let T := partMkTree hb hP_size hP_disj hP_bi hG ψ
    ∃ hT : T.IsLooseHypertree, rootedBlockPartition hT r = P ∧
      ∀ B : P, edgeParent hT r ⟨insert (partPVert r hG ψ B) B.val,
        Finset.mem_image_of_mem _ (Finset.mem_univ B)⟩ = partPVert r hG ψ B := by
  classical
  intro T
  have hr_not_B : ∀ B ∈ P, r ∉ B := fun B hB hrB ↦
    (Finset.mem_erase.mp (hP_bi ▸ Finset.mem_biUnion.mpr ⟨B, hB, hrB⟩)).1 rfl
  let pVert := partPVert r hG ψ; let mkEdge (B : P) : Finset V := insert (pVert B) B.val
  have hmkEdge_inj : Function.Injective mkEdge := fun B₁ B₂ hEq ↦ by_contra fun hne ↦ by
    have hdisj := hP_disj B₁.property B₂.property (Subtype.coe_ne_coe.mpr hne)
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp
      (show 0 < #B₁.val by rw [hP_size B₁.val B₁.property]; omega)
    obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp
      (show 0 < #B₂.val by rw [hP_size B₂.val B₂.property]; omega)
    have hv1_eq : v₁ = partPVert r hG ψ B₂ :=
      (Finset.mem_insert.mp (show v₁ ∈ insert (pVert B₂) B₂.val by
        change v₁ ∈ mkEdge B₂; rw [← hEq]; exact Finset.mem_insert_of_mem hv₁)).resolve_right
        (Finset.disjoint_left.mp hdisj hv₁)
    have hv2_eq : v₂ = partPVert r hG ψ B₁ := (Finset.mem_insert.mp (show v₂ ∈ insert (pVert B₁)
      B₁.val by change v₂ ∈ mkEdge B₁; rw [hEq]; exact Finset.mem_insert_of_mem hv₂)).resolve_right
        (Finset.disjoint_right.mp hdisj hv₂)
    exact treeParent_not_both hG none (Option.some_ne_none B₁) (Option.some_ne_none B₂)
      ((partPVert_block hP_disj hP_bi hG ψ B₁).symm.trans
        (hv2_eq ▸ (blockOfPart_eq_some hP_disj hP_bi).mpr hv₂))
      ((partPVert_block hP_disj hP_bi hG ψ B₂).symm.trans
        (hv1_eq ▸ (blockOfPart_eq_some hP_disj hP_bi).mpr hv₁))
  let mkE (B : P) : T.edges := ⟨mkEdge B, Finset.mem_image_of_mem mkEdge (Finset.mem_univ B)⟩
  have hEdge_ex : ∀ f : T.toHypergraph.edgeSet, ∃ B : P, (mkEdge B : Set V) = f.val := fun f ↦ by
    rcases mem_toH_E'.mp f.property with ⟨_, he, hfe⟩
    rcases Finset.mem_image.mp he with ⟨B, _, rfl⟩; exact ⟨B, hfe⟩
  let edgeBlock (f : T.toHypergraph.edgeSet) : P := Classical.choose (hEdge_ex f)
  have hedgeBlock_spec : ∀ f : T.toHypergraph.edgeSet, (mkEdge (edgeBlock f) : Set V) = f.val :=
    fun f ↦ Classical.choose_spec (hEdge_ex f)
  have hedgeBlock_eNode : ∀ B : P, edgeBlock ⟨(mkEdge B : Set V),
      coe_mem_toHypergraph_edgeSet.mpr (mkE B).property⟩ = B :=
    fun B ↦ hmkEdge_inj (Finset.coe_injective (hedgeBlock_spec _))
  let distG (x : Option P) : ℕ := (Classical.choose (hG.existsUnique_path x none)).length
  let rankL : LeviNode T → ℕ
    | Sum.inl v => 2 * distG (blockOfPart r hP_bi v.val)
    | Sum.inr f => 2 * distG (some (edgeBlock f)) - 1
  let parL : {x : LeviNode T // x ≠ vNode T r} → LeviNode T
    | ⟨Sum.inl v, hx⟩ => match hb_eq : blockOfPart r hP_bi v.val with
      | none => (hx (congrArg Sum.inl (Subtype.ext ((blockOfPart_eq_none hP_bi).mp hb_eq)))).elim
      | some B => eNode T (mkE B)
    | ⟨Sum.inr f, _⟩ => vNode T (pVert (edgeBlock f))
  have hrankL : ∀ x : {x : LeviNode T // x ≠ vNode T r}, rankL (parL x) < rankL x.val := by
    rintro ⟨x, hx⟩; cases x with
    | inl v =>
      dsimp only [parL]; split
      · rename_i h
        exact (hx (congrArg Sum.inl (Subtype.ext ((blockOfPart_eq_none hP_bi).mp h)))).elim
      · rename_i B hb_eq; dsimp only [rankL, eNode, mkE, distG]; rw [hedgeBlock_eNode B, hb_eq]
        have := treePathLen_parent hG none (Option.some_ne_none B); omega
    | inr f =>
      dsimp only [parL, rankL, vNode, distG]; rw [partPVert_block hP_disj hP_bi hG ψ]
      have := treePathLen_parent hG none (Option.some_ne_none (edgeBlock f)); omega
  have hparL_tree := isTree_of_parentMap (vNode T r) parL rankL hrankL
  have hlevi_eq :
      (SimpleGraph.fromRel fun x y : LeviNode T ↦ ∃ hx : x ≠ vNode T r, parL ⟨x, hx⟩ = y) =
        T.toHypergraph.leviGraph := by
    ext x y; simp only [SimpleGraph.fromRel_adj]
    have haux : ∀ (u w : LeviNode T), (∃ hu : u ≠ vNode T r, parL ⟨u, hu⟩ = w) →
        T.toHypergraph.leviGraph.Adj u w := by
      rintro u w ⟨hu, rfl⟩; cases u with
      | inl v =>
        dsimp only [parL]; split
        · rename_i h
          exact (hu (congrArg Sum.inl (Subtype.ext ((blockOfPart_eq_none hP_bi).mp h)))).elim
        · rename_i B hb_eq
          exact Finset.mem_insert_of_mem ((blockOfPart_eq_some hP_disj hP_bi).mp hb_eq)
      | inr f =>
        change pVert (edgeBlock f) ∈ f.val
        rw [← hedgeBlock_spec f]; exact Finset.mem_insert_self _ _
    refine ⟨fun ⟨_, h⟩ ↦ h.elim (haux x y) fun h' ↦ (haux y x h').symm, fun hadj ↦ ⟨hadj.ne, ?_⟩⟩
    have hstep : ∀ (v : T.toHypergraph.vertexSet) (f : T.toHypergraph.edgeSet),
        v.val ∈ f.val → (∃ hv : (Sum.inl v : LeviNode T) ≠ vNode T r,
            parL ⟨Sum.inl v, hv⟩ = Sum.inr f) ∨
          (∃ hf : (Sum.inr f : LeviNode T) ≠ vNode T r, parL ⟨Sum.inr f, hf⟩ = Sum.inl v) :=
      fun v f hvf ↦ by
        rw [← hedgeBlock_spec f] at hvf
        rcases Finset.mem_insert.mp hvf with hv_eq | hvB
        · exact Or.inr ⟨Sum.inr_ne_inl, congrArg Sum.inl (Subtype.ext hv_eq.symm)⟩
        · have hvr : v.val ≠ r := fun h ↦ hr_not_B _ (edgeBlock f).property (h ▸ hvB)
          refine Or.inl ⟨fun h ↦ hvr (congrArg Subtype.val (Sum.inl.inj h)), ?_⟩
          have hb_eq := (blockOfPart_eq_some hP_disj hP_bi).mpr hvB
          dsimp only [parL]; split
          · rename_i h; rw [hb_eq] at h; cases h
          · rename_i B h; rw [hb_eq] at h; cases Option.some.inj h
            exact congrArg Sum.inr (Subtype.ext (hedgeBlock_spec f))
    cases x with
    | inl v => cases y with | inl _ => exact hadj.elim | inr f => exact hstep v f hadj
    | inr f => cases y with | inr _ => exact hadj.elim | inl v => exact (hstep v f hadj).symm
  have hT_tree : T.IsLooseHypertree := (isLooseHypertree_def T).mpr (hlevi_eq ▸ hparL_tree.choose)
  have hedgePar_eq : ∀ B : P, edgeParent hT_tree r (mkE B) = pVert B := fun B ↦ by
    have h1 := (edgeParent_spec hT_tree r (mkE B)).1
    have h2 := (treeParent_cast hlevi_eq hparL_tree.choose (vNode T r) Sum.inr_ne_inl).trans
      (hparL_tree.choose_spec (eNode T (mkE B)) Sum.inr_ne_inl)
    have h3 : parL ⟨eNode T (mkE B), Sum.inr_ne_inl⟩ = vNode T (pVert B) := by
      dsimp only [parL, eNode, mkE]; rw [hedgeBlock_eNode B]
    exact congrArg Subtype.val (Sum.inl.inj (h1.symm.trans (h2.trans h3)))
  have hpart_eq : rootedBlockPartition hT_tree r = P := by
    ext B; simp only [rootedBlockPartition, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, edgeChildBlock]
    refine ⟨fun ⟨_, he, hEq⟩ ↦ ?_, fun hB ↦ ⟨mkEdge ⟨B, hB⟩, (mkE ⟨B, hB⟩).property, by
      rw [hedgePar_eq ⟨B, hB⟩, Finset.erase_insert (partPVert_not_mem hP_disj hP_bi hG ψ _)]⟩⟩
    rcases Finset.mem_image.mp he with ⟨C, _, rfl⟩
    rw [← hEq, hedgePar_eq C, Finset.erase_insert (partPVert_not_mem hP_disj hP_bi hG ψ C)]
    exact C.property
  exact ⟨hT_tree, hpart_eq, hedgePar_eq⟩

private lemma partMkTree_degree (hb : 2 ≤ b) {r : V} {a : V → ℕ} (ha_pos : ∀ v : V, 1 ≤ a v)
    {P : Finset (Finset V)} (hP_size : ∀ B ∈ P, #B = b - 1)
    (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) {G : SimpleGraph (Option P)} (hG : G.IsTree)
    (hG_deg : ∀ x : Option P, (G.neighborSet x).ncard = excessOpt r a P x + 1)
    (ψ : ∀ B : P, (partTreeCh hG B) → B.val)
    (hψ : ∀ (B : P) (v : B.val),
      #(Finset.univ.filter fun c : partTreeCh hG B ↦ ψ B c = v) = a v.val - 1) (v : V) :
    (partMkTree hb hP_size hP_disj hP_bi hG ψ).degree v = a v := by
  classical
  obtain ⟨hT_tree, hpart_eq, hedgePar_eq⟩ := partMkTree_isTree hb hP_size hP_disj hP_bi hG ψ
  let pVert := partPVert r hG ψ
  have hdp := card_filter_partParVert hb hT_tree hpart_eq v
  have hpar_eq : ∀ B : P, partParVert hT_tree hpart_eq B = pVert B := fun B ↦ by
    have heq := partEdgeOf_eq hb hT_tree hpart_eq ⟨insert (pVert B) B.val,
      Finset.mem_image_of_mem _ (Finset.mem_univ B)⟩ B (by
        dsimp only [edgeChildBlock]
        rw [hedgePar_eq B, Finset.erase_insert (partPVert_not_mem hP_disj hP_bi hG ψ B)])
    dsimp only [partParVert]; rw [heq, hedgePar_eq B]
  simp_rw [hpar_eq] at hdp; by_cases hvr : v = r
  · subst hvr; rw [ite_eq_left rfl] at hdp; rw [← hdp]
    have hch_r := card_option_treeChildren hG none; rw [ite_eq_left rfl, hG_deg none] at hch_r
    have hfilt : (Finset.univ.filter fun B : P ↦ pVert B = v) =
        Finset.univ.filter fun B : P ↦ treeParent hG none (Option.some_ne_none B) = none := by
      ext B; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← partPVert_block hP_disj hP_bi hG ψ B, blockOfPart_eq_none]
    rw [hfilt, hch_r]; dsimp only [excessOpt]; have := ha_pos v; omega
  · rw [ite_eq_right hvr] at hdp
    obtain ⟨B, hB⟩ : ∃ B : P, blockOfPart r hP_bi v = some B := by
      cases hb_eq : blockOfPart r hP_bi v with
      | none => exact (hvr ((blockOfPart_eq_none hP_bi).mp hb_eq)).elim | some B => exact ⟨B, rfl⟩
    have hvB : v ∈ B.val := (blockOfPart_eq_some hP_disj hP_bi).mp hB
    have hbij_v : #(Finset.univ.filter fun C : P ↦ pVert C = v) =
        #(Finset.univ.filter fun c : partTreeCh hG B ↦ ψ B c = ⟨v, hvB⟩) :=
      Finset.card_bij (fun C hC ↦ ⟨C, (mem_partTreeCh_iff hG).mpr
          ((partPVert_block hP_disj hP_bi hG ψ C).symm.trans
            (show blockOfPart r hP_bi (pVert C) = some B by
              rw [(Finset.mem_filter.mp hC).2, hB]))⟩)
        (fun C hC ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC ⊢
          exact Subtype.ext ((partPVert_some r hG ψ
            ((partPVert_block hP_disj hP_bi hG ψ C).symm.trans
              (show blockOfPart r hP_bi (pVert C) = some B by rw [hC, hB]))).symm.trans hC))
        (fun _ _ _ _ h ↦ Subtype.mk.inj h)
        (fun c hc ↦ ⟨c.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (partPVert_some r hG ψ ((mem_partTreeCh_iff hG).mp c.property)).trans
            (congrArg Subtype.val (Finset.mem_filter.mp hc).2)⟩, Subtype.ext rfl⟩)
    rw [hbij_v, hψ B ⟨v, hvB⟩] at hdp; dsimp only at hdp
    have hdeg_pos : 1 ≤ (partMkTree hb hP_size hP_disj hP_bi hG ψ).degree v := by
      rw [degree_def]
      exact Finset.card_pos.mpr ⟨insert (pVert B) B.val, mem_incEdges_iff.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ B), Finset.mem_insert_of_mem hvB⟩⟩
    have := ha_pos v; omega

private lemma fiber_equiv_sigma (hb : 2 ≤ b) (r : V) (a : V → ℕ) (ha_pos : ∀ v : V, 1 ≤ a v)
    {P : Finset (Finset V)} (hP_ne : 1 ≤ #P) (hP_size : ∀ B ∈ P, #B = b - 1)
    (hP_disj : (P : Set (Finset V)).PairwiseDisjoint id)
    (hP_bi : P.biUnion id = Finset.univ.erase r) :
    Nonempty ({T // T ∈ fiberOverPartition b r a P} ≃
      Σ τ : {τ : SimpleGraph (Option P) //
        τ.IsTree ∧ ∀ x : Option P, (τ.neighborSet x).ncard = excessOpt r a P x + 1},
        ∀ B : P, {g : (partTreeCh τ.property.1 B) → B.val //
          ∀ v : B.val,
            #(Finset.univ.filter fun c : partTreeCh τ.property.1 B ↦ g c = v) = a v.val - 1}) := by
  classical
  have hr_not_B : ∀ B ∈ P, r ∉ B := fun B hB hrB ↦
    (Finset.mem_erase.mp (hP_bi ▸ Finset.mem_biUnion.mpr ⟨B, hB, hrB⟩)).1 rfl
  let TreeSet := {τ : SimpleGraph (Option P) //
    τ.IsTree ∧ ∀ x : Option P, (τ.neighborSet x).ncard = excessOpt r a P x + 1}
  let AssignMap (τ : TreeSet) := ∀ B : P, {g : (partTreeCh τ.property.1 B) → B.val //
    ∀ v : B.val, #(Finset.univ.filter fun c : partTreeCh τ.property.1 B ↦ g c = v) = a v.val - 1}
  let Fiber := fiberOverPartition b r a P
  let toFun : {T // T ∈ Fiber} → Σ τ : TreeSet, AssignMap τ := fun ⟨T, hTF⟩ ↦ by
    have hTF' := mem_fiberOverPartition_iff.mp hTF
    have hT := hTF'.1; have hdeg := hTF'.2.1; have hpart := hTF'.2.2.choose_spec
    have hpr := partToGraph_props hb ha_pos hP_ne hP_disj hP_bi hT hdeg hpart
    let τSub : TreeSet := ⟨partToGraph hP_bi hT hpart, hpr.choose, hpr.choose_spec.2⟩
    refine ⟨τSub, fun B ↦ ⟨fun c ↦ ⟨partParVert hT hpart c.val,
      (blockOfPart_eq_some hP_disj hP_bi).mp ((hpr.choose_spec.1 c.val).symm.trans
        ((mem_partTreeCh_iff τSub.property.1).mp c.property))⟩, fun v ↦ ?_⟩⟩
    rw [show #(Finset.univ.filter fun c : partTreeCh τSub.property.1 B ↦
          (⟨partParVert hT hpart c.val, _⟩ : B.val) = v) =
        #(Finset.univ.filter fun C : P ↦ partParVert hT hpart C = v.val) from
      Finset.card_bij (fun c _ ↦ c.val)
        (fun _ hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Subtype.val (Finset.mem_filter.mp hc).2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun C hC ↦ ⟨⟨C, (mem_partTreeCh_iff τSub.property.1).mpr (by
          rw [hpr.choose_spec.1 C, (Finset.mem_filter.mp hC).2]
          exact (blockOfPart_eq_some hP_disj hP_bi).mpr v.property)⟩,
          by simp [(Finset.mem_filter.mp hC).2], rfl⟩),
      card_filter_partParVert hb hT hpart v.val,
      ite_eq_right (fun h : v.val = r ↦ hr_not_B B.val B.property (h ▸ v.property)), hdeg v.val]
  have htoFun_par : ∀ (x : {T // T ∈ Fiber}) (hT : x.val.IsLooseHypertree)
      (hpart : rootedBlockPartition hT r = P) (B : P),
      treeParent (toFun x).fst.property.1 none (Option.some_ne_none B) =
        blockOfPart r hP_bi (partParVert hT hpart B) := fun ⟨T, hTF⟩ hT hpart B ↦
    (partToGraph_props hb ha_pos hP_ne hP_disj hP_bi hT
      (mem_fiberOverPartition_iff.mp hTF).2.1 hpart).choose_spec.1 B
  have htoFun_val : ∀ (x : {T // T ∈ Fiber}) (hT : x.val.IsLooseHypertree)
      (hpart : rootedBlockPartition hT r = P) (C B : P)
      (hBC : B ∈ partTreeCh (toFun x).fst.property.1 C),
      (((toFun x).snd C).val ⟨B, hBC⟩).val = partParVert hT hpart B := fun ⟨_, _⟩ _ _ _ _ _ ↦ rfl
  let invFun : (Σ τ : TreeSet, AssignMap τ) → {T // T ∈ Fiber} := fun ⟨τ, ψ⟩ ↦
    ⟨partMkTree hb hP_size hP_disj hP_bi τ.property.1 (fun B ↦ (ψ B).val), by
      obtain ⟨hT, hpart, _⟩ :=
        partMkTree_isTree hb hP_size hP_disj hP_bi τ.property.1 (fun B ↦ (ψ B).val)
      exact mem_fiberOverPartition_iff.mpr ⟨hT, fun v ↦ partMkTree_degree hb ha_pos hP_size
        hP_disj hP_bi τ.property.1 τ.property.2 (fun B ↦ (ψ B).val) (fun B ↦ (ψ B).property) v,
        hT, hpart⟩⟩
  have hleft : Function.LeftInverse invFun toFun := by
    rintro ⟨T, hTF⟩; apply Subtype.ext
    obtain ⟨hT, _, _, hpart⟩ := mem_fiberOverPartition_iff.mp hTF
    ext e; change e ∈ (partMkTree hb hP_size hP_disj hP_bi (toFun ⟨T, hTF⟩).fst.property.1
      (fun B ↦ ((toFun ⟨T, hTF⟩).snd B).val)).edges ↔ e ∈ T.edges
    simp only [partMkTree, Finset.mem_image, Finset.mem_univ, true_and]
    have hpar_rec : ∀ B : P, partPVert r (toFun ⟨T, hTF⟩).fst.property.1
        (fun C ↦ ((toFun ⟨T, hTF⟩).snd C).val) B = partParVert hT hpart B := fun B ↦ by
      have hτ_par := htoFun_par ⟨T, hTF⟩ hT hpart B; dsimp only [partPVert]; split
      · rename_i hp; exact ((blockOfPart_eq_none hP_bi).mp (hτ_par.symm.trans hp)).symm
      · rename_i C hp; exact htoFun_val ⟨T, hTF⟩ hT hpart C B _
    refine ⟨fun ⟨B, hEq⟩ ↦ hEq ▸ by
        rw [hpar_rec B, ← partEdgeOf_child hT hpart B, partParVert, edgeChildBlock,
          Finset.insert_erase (edgeParent_spec hT r (partEdgeOf hT hpart B)).2]
        exact (partEdgeOf hT hpart B).property,
      fun he ↦ let B : P := ⟨edgeChildBlock hT r ⟨e, he⟩,
        hpart ▸ Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨e, he⟩)⟩; ⟨B, by
          rw [hpar_rec B, show partParVert hT hpart B = edgeParent hT r ⟨e, he⟩ from by
            dsimp only [partParVert]; rw [partEdgeOf_eq hb hT hpart ⟨e, he⟩ B rfl]]
          exact Finset.insert_erase (edgeParent_spec hT r ⟨e, he⟩).2⟩⟩
  have hright : Function.RightInverse invFun toFun := by
    rintro ⟨τ, ψ⟩
    have hprops := partMkTree_isTree hb hP_size hP_disj hP_bi τ.property.1 (fun B ↦ (ψ B).val)
    have hT_p := hprops.choose; have hpart_p := hprops.choose_spec.1
    have hpar_inv : ∀ B : P, partParVert hT_p hpart_p B =
        partPVert r τ.property.1 (fun C ↦ (ψ C).val) B := fun B ↦ by
      have hpe := hprops.choose_spec.2 B
      have hBe := partEdgeOf_eq hb hT_p hpart_p ⟨insert _ B.val, Finset.mem_image_of_mem _
        (Finset.mem_univ B)⟩ B (by dsimp only [edgeChildBlock]; rw [hpe,
          Finset.erase_insert (partPVert_not_mem hP_disj hP_bi τ.property.1 (fun C ↦ (ψ C).val) B)])
      dsimp only [partParVert]; rw [hBe, hpe]
    have hτ_eq : (toFun (invFun ⟨τ, ψ⟩)).fst = τ := by
      apply Subtype.ext
      have hpar_agree : ∀ B : P,
          treeParent (toFun (invFun ⟨τ, ψ⟩)).fst.property.1 none (Option.some_ne_none B) =
            treeParent τ.property.1 none (Option.some_ne_none B) := fun B ↦ by
        rw [htoFun_par (invFun ⟨τ, ψ⟩) hT_p hpart_p B, hpar_inv B, partPVert_block hP_disj hP_bi]
      have hdir : ∀ {G₁ G₂ : SimpleGraph (Option P)} (h₁ : G₁.IsTree) (h₂ : G₂.IsTree),
          (∀ B, treeParent h₁ none (Option.some_ne_none B) =
            treeParent h₂ none (Option.some_ne_none B)) →
          ∀ {x y}, G₁.Adj x y → G₂.Adj x y := fun {_ _} h₁ h₂ hag {x y} hadj ↦ by
        rcases treeParent_dichotomy h₁ none hadj with ⟨hx, hpx⟩ | ⟨hy, hpy⟩
        · cases x with
          | none => exact (hx rfl).elim
          | some B => exact (hag B ▸ hpx) ▸ treeParent_adj h₂ none (Option.some_ne_none B)
        · cases y with
          | none => exact (hy rfl).elim
          | some B => exact ((hag B ▸ hpy) ▸ treeParent_adj h₂ none (Option.some_ne_none B)).symm
      ext x y; exact ⟨hdir (toFun (invFun ⟨τ, ψ⟩)).fst.property.1 τ.property.1 hpar_agree,
        hdir τ.property.1 (toFun (invFun ⟨τ, ψ⟩)).fst.property.1 fun B ↦ (hpar_agree B).symm⟩
    have hsigma : ∀ (τ₁ τ₂ : TreeSet) (ψ₁ : AssignMap τ₁) (ψ₂ : AssignMap τ₂), τ₁ = τ₂ →
        (∀ (B C : P) (hC₁ : C ∈ partTreeCh τ₁.property.1 B) (hC₂ : C ∈ partTreeCh τ₂.property.1 B),
          ((ψ₁ B).val ⟨C, hC₁⟩).val = ((ψ₂ B).val ⟨C, hC₂⟩).val) →
        (⟨τ₁, ψ₁⟩ : Σ τ : TreeSet, AssignMap τ) = ⟨τ₂, ψ₂⟩ := by
      rintro τ₁ _ ψ₁ ψ₂ rfl hψ; congr 1; funext B; apply Subtype.ext; funext c
      exact Subtype.ext (hψ B c.val c.property c.property)
    refine hsigma _ _ _ _ hτ_eq fun B C hC₁ hC₂ ↦ ?_
    rw [htoFun_val (invFun ⟨τ, ψ⟩) hT_p hpart_p B C hC₁, hpar_inv C]
    exact partPVert_some r τ.property.1 (fun D ↦ (ψ D).val)
      ((mem_partTreeCh_iff τ.property.1).mp hC₂)
  exact ⟨⟨toFun, invFun, hleft, hright⟩⟩

private lemma card_fiber_over_partition_mul (hb : 2 ≤ b) {u : ℕ} (hu : 1 ≤ u)
    (hcard : Fintype.card V = 1 + (b - 1) * u) (r : V)
    (a : V → ℕ) (ha_pos : ∀ v : V, 1 ≤ a v) (ha_sum : ∑ v : V, (a v - 1) = u - 1)
    {P : Finset (Finset V)} (hP : P ∈ dBlockPartitions (b - 1) (Finset.univ.erase r)) :
    (∏ v : V, (a v - 1) !) * #(fiberOverPartition b r a P) = (u - 1) ! := by
  classical
  have hS : #(Finset.univ.erase r) = (b - 1) * u := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]; omega
  have hP_card : #P = u := card_of_mem_dBlockPartitions (by omega) hS hP
  obtain ⟨hP_size, hP_disj, hP_bi⟩ := mem_dBlockPartitions_iff.mp hP
  have hcard_opt : Fintype.card (Option P) = u + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, hP_card]
  have hexcess_sum : ∑ x : Option P, excessOpt r a P x = Fintype.card (Option P) - 2 := by
    rw [Fintype.sum_option, hcard_opt]; dsimp only [excessOpt]
    have hsum_bi : ∑ B ∈ P, ∑ v ∈ B, (a v - 1) = ∑ v ∈ Finset.univ.erase r, (a v - 1) := by
      rw [← hP_bi, Finset.sum_biUnion hP_disj]; rfl
    rw [Finset.sum_coe_sort P (fun B ↦ ∑ v ∈ B, (a v - 1)), hsum_bi,
      Finset.add_sum_erase Finset.univ (fun v ↦ a v - 1) (Finset.mem_univ r), ha_sum]; omega
  obtain ⟨e⟩ := fiber_equiv_sigma (b := b) hb r a ha_pos (by omega : 1 ≤ #P) hP_size hP_disj hP_bi
  have hcard_fiber : #(fiberOverPartition b r a P) =
      Nat.card {τ : SimpleGraph (Option P) //
        τ.IsTree ∧ ∀ x : Option P, (τ.neighborSet x).ncard = excessOpt r a P x + 1} *
        ∏ B : P, Nat.multinomial B.val (fun v ↦ a v - 1) := by
    rw [show #(fiberOverPartition b r a P) = Nat.card {T // T ∈ fiberOverPartition b r a P} by
        rw [Nat.card_eq_fintype_card, Fintype.card_coe], Nat.card_congr e, Nat.card_sigma]
    have hterm : ∀ τ : {τ : SimpleGraph (Option P) //
          τ.IsTree ∧ ∀ x : Option P, (τ.neighborSet x).ncard = excessOpt r a P x + 1},
        Nat.card (∀ B : P, {g : (partTreeCh τ.property.1 B) → B.val //
          ∀ v : B.val,
            #(Finset.univ.filter fun c : partTreeCh τ.property.1 B ↦ g c = v) = a v.val - 1}) =
        ∏ B : P, Nat.multinomial B.val (fun v ↦ a v - 1) := fun τ ↦ by
      rw [Nat.card_pi]; refine Finset.prod_congr rfl fun B _ ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hcard_ch : #(partTreeCh τ.property.1 B) = excessOpt r a P (some B) := by
        have h1 := card_option_treeChildren τ.property.1 (some B)
        rw [ite_eq_right (Option.some_ne_none B), τ.property.2 (some B)] at h1
        rw [show partTreeCh τ.property.1 B = Finset.univ.filter
            (fun C : P ↦ treeParent τ.property.1 none (Option.some_ne_none C) = some B) by
          ext C; simp [mem_partTreeCh_iff]]; exact h1
      exact card_fun_fiber_card_eq (partTreeCh τ.property.1 B) B.val (fun v ↦ a v - 1) hcard_ch.symm
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  have hTreeSet_card : Nat.card {τ : SimpleGraph (Option P) //
      τ.IsTree ∧ ∀ x : Option P, (τ.neighborSet x).ncard = excessOpt r a P x + 1} =
      Nat.multinomial Finset.univ (excessOpt r a P) := by
    rw [SimpleGraph.natCard_isTree_ncard_neighborSet_eq_succ (by omega) (excessOpt r a P),
      ite_eq_left hexcess_sum]
  rw [hcard_fiber, hTreeSet_card]
  have hprod_split : (∏ v : V, (a v - 1) !) = (a r - 1) ! * ∏ B : P, ∏ v ∈ B.val, (a v - 1) ! := by
    rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ (a v - 1) !) (Finset.mem_univ r),
      Finset.prod_coe_sort P (fun B ↦ ∏ v ∈ B, (a v - 1) !), ← hP_bi, Finset.prod_biUnion hP_disj]
    rfl
  calc (∏ v : V, (a v - 1) !) * (Nat.multinomial Finset.univ (excessOpt r a P) *
        ∏ B : P, Nat.multinomial B.val (fun v ↦ a v - 1))
      = Nat.multinomial Finset.univ (excessOpt r a P) * ((a r - 1) ! *
          ((∏ B : P, ∏ v ∈ B.val, (a v - 1) !) *
            ∏ B : P, Nat.multinomial B.val (fun v ↦ a v - 1))) := by rw [hprod_split]; ring
    _ = (∏ x : Option P, (excessOpt r a P x) !) *
          Nat.multinomial Finset.univ (excessOpt r a P) := by
        rw [← Finset.prod_mul_distrib]
        simp_rw [fun B : P ↦ Nat.multinomial_spec B.val (fun v ↦ a v - 1)]
        rw [Fintype.prod_option (fun x : Option P ↦ (excessOpt r a P x) !), mul_comm]; rfl
    _ = (∑ x : Option P, excessOpt r a P x) ! := Nat.multinomial_spec Finset.univ (excessOpt r a P)
    _ = (u - 1) ! := by rw [hexcess_sum, hcard_opt]; rfl

/-- **Bacher's uniform degree enumeration formula (`ℕ` form).** For `2 ≤ b`, `1 ≤ u`,
`Fintype.card V = 1 + (b - 1) * u`, and `a : V → ℕ` with `1 ≤ a v` and `∑ v, (a v - 1) = u - 1`,
`((b - 1) ! ^ u * ∏ v, (a v - 1) !) * #(looseHypertreesWithDeg b V a) =
  (b - 1) * (Fintype.card V - 2) !`. -/
theorem card_looseHypertreesWithDeg_mul (hb : 2 ≤ b) {u : ℕ} (hu : 1 ≤ u)
    (hcard : Fintype.card V = 1 + (b - 1) * u) (a : V → ℕ) (ha_pos : ∀ v : V, 1 ≤ a v)
    (ha_sum : ∑ v : V, (a v - 1) = u - 1) :
    ((b - 1) ! ^ u * ∏ v : V, (a v - 1) !) * #(looseHypertreesWithDeg b V a) =
      (b - 1) * (Fintype.card V - 2) ! := by
  classical
  obtain ⟨r⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  have hd : 0 < b - 1 := by omega
  have hS : #(Finset.univ.erase r) = (b - 1) * u := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, hcard]; omega
  let Part := dBlockPartitions (b - 1) (Finset.univ.erase r)
  have hpart_biUnion : looseHypertreesWithDeg b V a = Part.biUnion (fiberOverPartition b r a) := by
    ext T
    simp only [Finset.mem_biUnion, mem_fiberOverPartition_iff, mem_looseHypertreesWithDeg_iff]
    exact ⟨fun ⟨hT, hdeg⟩ ↦ ⟨rootedBlockPartition hT r,
        rootedBlockPartition_mem_dBlockPartitions hT r, hT, hdeg, hT, rfl⟩,
      fun ⟨_, _, hT, hdeg, _⟩ ↦ ⟨hT, hdeg⟩⟩
  have hpart_disj : (Part : Set (Finset (Finset V))).PairwiseDisjoint
      (fiberOverPartition b r a) := fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    hne ((mem_fiberOverPartition_iff.mp h₁).2.2.choose_spec.symm.trans
      (mem_fiberOverPartition_iff.mp h₂).2.2.choose_spec)
  have hmul_sum : (∏ v : V, (a v - 1) !) * #(looseHypertreesWithDeg b V a) = #Part * (u - 1) ! := by
    rw [hpart_biUnion, Finset.card_biUnion hpart_disj, Finset.mul_sum, Finset.sum_congr rfl
      (fun P hP ↦ card_fiber_over_partition_mul hb hu hcard r a ha_pos ha_sum hP),
      Finset.sum_const, smul_eq_mul]
  have hdu_fac : ((b - 1) * u) ! = (b - 1) * u * (Fintype.card V - 2) ! := by
    rw [← Nat.mul_factorial_pred (ne_of_gt (Nat.mul_pos hd hu)),
      show (b - 1) * u - 1 = Fintype.card V - 2 by omega]
  refine Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos u) ?_
  calc u ! * (((b - 1) ! ^ u * ∏ v : V, (a v - 1) !) * #(looseHypertreesWithDeg b V a))
      = (u ! * (b - 1) ! ^ u) * ((∏ v : V, (a v - 1) !) * #(looseHypertreesWithDeg b V a)) := by
        ring
    _ = (u ! * (b - 1) ! ^ u * #Part) * (u - 1) ! := by rw [hmul_sum]; ring
    _ = ((b - 1) * u) ! * (u - 1) ! := by rw [card_dBlockPartitions_mul (b - 1) hd u hS]
    _ = u ! * ((b - 1) * (Fintype.card V - 2) !) := by
        rw [hdu_fac, ← Nat.mul_factorial_pred (by omega : u ≠ 0)]; ring

/-- **Bacher's uniform degree enumeration formula (`ℝ` form).** -/
theorem card_looseHypertreesWithDeg_real (hb : 2 ≤ b) {u : ℕ} (hu : 1 ≤ u)
    (hcard : Fintype.card V = 1 + (b - 1) * u) (a : V → ℕ) (ha_pos : ∀ v : V, 1 ≤ a v)
    (ha_sum : ∑ v : V, (a v - 1) = u - 1) :
    (#(looseHypertreesWithDeg b V a) : ℝ) =
      (((b - 1) * (Fintype.card V - 2) ! : ℕ) : ℝ) /
        (((b - 1) ! : ℝ) ^ u * ∏ v : V, (((a v - 1) ! : ℕ) : ℝ)) := by
  have hden_ne : (((b - 1) ! : ℝ) ^ u * ∏ v : V, (((a v - 1) ! : ℕ) : ℝ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero u (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [eq_div_iff hden_ne, mul_comm]
  have hcast : (((((b - 1) ! ^ u * ∏ v : V, (a v - 1) !) * #(looseHypertreesWithDeg b V a)) : ℕ) :
      ℝ) = (((b - 1) * (Fintype.card V - 2) ! : ℕ) : ℝ) := by
    exact_mod_cast card_looseHypertreesWithDeg_mul hb hu hcard a ha_pos ha_sum
  simpa [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] using hcast

/-- Every positive degree sequence `a : V → ℕ` with `∑ v, (a v - 1) = u - 1` on a vertex set of
size `1 + (b - 1) * u` (`2 ≤ b`, `1 ≤ u`) is realized by a spanning `b`-uniform loose hypertree. -/
theorem exists_isLooseHypertree_degree_eq (hb : 2 ≤ b) {u : ℕ} (hu : 1 ≤ u)
    (hcard : Fintype.card V = 1 + (b - 1) * u) (a : V → ℕ) (ha_pos : ∀ v : V, 1 ≤ a v)
    (ha_sum : ∑ v : V, (a v - 1) = u - 1) :
    ∃ T : UniformHypergraph b V, T.IsLooseHypertree ∧ ∀ v : V, T.degree v = a v := by
  have hmul := card_looseHypertreesWithDeg_mul hb hu hcard a ha_pos ha_sum
  have hrhs_pos : 0 < (b - 1) * (Fintype.card V - 2) ! :=
    Nat.mul_pos (by omega) (Nat.factorial_pos _)
  obtain ⟨T, hT⟩ := Finset.card_pos.mp (show 0 < #(looseHypertreesWithDeg b V a) by
    by_contra h0; have hz : #(looseHypertreesWithDeg b V a) = 0 := by omega
    rw [hz, mul_zero] at hmul; omega)
  exact ⟨T, mem_looseHypertreesWithDeg_iff.mp hT⟩

end BacherFormula

/-! ### 4. Lu--Mohr--Székely Forest-Extension Enumeration Formula -/

section ForestExtensionFormula

variable {b : ℕ} {V : Type*} [Fintype V]

/-- **Lu--Mohr--Székely forest-extension enumeration formula (`ℕ` form, all `u ≥ 0`).** -/
theorem card_looseHypertreesContaining_mul (hb : 2 ≤ b) {s : ℕ}
    (hcard : Fintype.card V = 1 + (b - 1) * s) {F : UniformHypergraph b V} (hF : F.IsLooseForest) :
    (s - #F.edges) ! * (b - 1) ! ^ (s - #F.edges) * Fintype.card V *
        #(F.looseHypertreesContaining) =
      (#F.components - 1) ! * (∏ C ∈ F.components, #C) * (Fintype.card V) ^ (s - #F.edges) := by
  classical
  have hb1 : 1 ≤ b := by omega
  have hd : 0 < b - 1 := by omega
  have heuler := hF.card_components_add_mul_card_edges hb1
  have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hm_pos : 1 ≤ #F.components :=
    Finset.card_pos.mpr ⟨F.componentOf (Classical.arbitrary V), F.componentOf_mem_components _⟩
  have hj_le_s : #F.edges ≤ s :=
    Nat.le_of_mul_le_mul_left (by omega : (b - 1) * #F.edges ≤ (b - 1) * s) hd
  set u := s - #F.edges
  have hm_eq : #F.components = 1 + (b - 1) * u := by
    have : (b - 1) * s = (b - 1) * u + (b - 1) * #F.edges := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj_le_s]
    omega
  by_cases hu : u = 0
  · rw [hu] at hm_eq ⊢; have hm1 : #F.components = 1 := by omega
    have hFT : F.IsLooseHypertree :=
      (isLooseHypertree_iff_isLooseForest_and_card_components_eq_one hb1 F).mpr ⟨hF, hm1⟩
    have hsing : F.looseHypertreesContaining = {F} := by
      ext T; rw [mem_looseHypertreesContaining_iff, Finset.mem_singleton]
      refine ⟨fun ⟨hT, hsub⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hFT, Finset.Subset.rfl⟩⟩
      have hcardT := hT.one_add_mul_card_edges hb1; have hcardF := hFT.one_add_mul_card_edges hb1
      have : #F.edges = #T.edges := Nat.eq_of_mul_eq_mul_left hd (by omega)
      exact UniformHypergraph.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hprod_eq : ∏ C ∈ F.components, #C = Fintype.card V := by
      obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp hm1; have hsum := F.sum_card_components
      rw [hC₀, Finset.sum_singleton] at hsum; rw [hC₀, Finset.prod_singleton, hsum]
    rw [hsing, Finset.card_singleton, hm1, hprod_eq]; simp
  · have hu1 : 1 ≤ u := by omega
    have hcard_comp : Fintype.card F.components = 1 + (b - 1) * u := by rw [Fintype.card_coe, hm_eq]
    let cFib (Tc : UniformHypergraph b F.components) : Finset (UniformHypergraph b V) :=
      F.looseHypertreesContaining.filter fun T ↦ (T.edges \ F.edges).image F.contractEdge = Tc.edges
    have hcFib_biU :
        F.looseHypertreesContaining = (looseHypertrees b F.components).biUnion cFib := by
      ext T; simp only [Finset.mem_biUnion, cFib, Finset.mem_filter, mem_looseHypertrees_iff]
      refine ⟨fun hTmem ↦ ?_, fun ⟨_, _, hTmem, _⟩ ↦ hTmem⟩
      obtain ⟨hT, hsub⟩ := mem_looseHypertreesContaining_iff.mp hTmem
      have hsimple : ∀ e ∈ T.edges \ F.edges, ∀ C ∈ F.components, #(e ∩ C) ≤ 1 :=
        fun _ he ↦ hT.isLooseForest.card_inter_component_le_one_of_subset hsub he
      exact ⟨F.contractHypergraph (T.edges \ F.edges)
          (fun e he ↦ ⟨T.edge_card e (Finset.mem_sdiff.mp he).1, hsimple e he⟩),
        ((isLooseHypertree_iff_contract hb hF hsub hsimple).mp hT).1, hTmem,
        (contractHypergraph_def _ _ _).symm⟩
    have hcFib_disj : (looseHypertrees b F.components : Set _).PairwiseDisjoint cFib :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (UniformHypergraph.ext
        ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2))
    have hcFib_card : ∀ Tc ∈ looseHypertrees b F.components,
        #(cFib Tc) = ∏ C : F.components, (#C.val) ^ (Tc.degree C) := fun Tc hTc ↦ by
      rw [← natCard_contractFiber_eq_prod_pow_degree hb hF (mem_looseHypertrees_iff.mp hTc),
        show #(cFib Tc) = Nat.card {T // T ∈ cFib Tc} from by
          rw [Nat.card_eq_fintype_card, Fintype.card_coe]]
      exact Nat.card_congr ⟨fun ⟨T, h⟩ ↦ ⟨T,
          (mem_looseHypertreesContaining_iff.mp (Finset.mem_filter.mp h).1).2,
          (mem_looseHypertreesContaining_iff.mp (Finset.mem_filter.mp h).1).1,
          (Finset.mem_filter.mp h).2⟩,
        fun ⟨T, hFT, hT, hImg⟩ ↦ ⟨T, Finset.mem_filter.mpr
          ⟨mem_looseHypertreesContaining_iff.mpr ⟨hT, hFT⟩, hImg⟩⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    let Anti := Finset.piAntidiag (Finset.univ : Finset F.components) (u - 1)
    let degFib (z : F.components → ℕ) := looseHypertreesWithDeg b F.components (fun C ↦ z C + 1)
    have hbiU : looseHypertrees b F.components = Anti.biUnion degFib := by
      ext Tc; simp only [mem_looseHypertrees_iff, Finset.mem_biUnion, degFib,
        mem_looseHypertreesWithDeg_iff]
      refine ⟨fun hTc ↦ ?_, fun ⟨_, _, hTc, _⟩ ↦ hTc⟩
      have h_u : #Tc.edges = u :=
        Nat.eq_of_mul_eq_mul_left hd (by have := hTc.one_add_mul_card_edges hb1; omega)
      exact ⟨fun C ↦ Tc.degree C - 1, Finset.mem_piAntidiag.mpr
          ⟨by rw [hTc.sum_degree_sub_one hb1 (by omega), h_u], fun _ _ ↦ Finset.mem_univ _⟩,
        hTc, fun C ↦ (Nat.sub_add_cancel (hTc.one_le_degree hb1 (by omega) C)).symm⟩
    have hdisj_deg : (Anti : Set (F.components → ℕ)).PairwiseDisjoint degFib :=
      fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (funext fun C ↦ by
        have := (mem_looseHypertreesWithDeg_iff.mp h₁).2 C
        have := (mem_looseHypertreesWithDeg_iff.mp h₂).2 C; omega)
    have hsum_deg : #(F.looseHypertreesContaining) =
        ∑ z ∈ Anti, #(degFib z) * ∏ C : F.components, (#C.val) ^ (z C + 1) := by
      rw [hcFib_biU, Finset.card_biUnion hcFib_disj, Finset.sum_congr rfl hcFib_card, hbiU,
        Finset.sum_biUnion hdisj_deg]
      exact Finset.sum_congr rfl fun z _ ↦ by
        rw [Finset.sum_congr rfl fun Tc hTc ↦ Finset.prod_congr rfl fun C _ ↦ by
            rw [(mem_looseHypertreesWithDeg_iff.mp hTc).2 C], Finset.sum_const, smul_eq_mul]
    have hterm_z : ∀ z ∈ Anti,
        (u - 1) ! * (b - 1) ! ^ u * (#(degFib z) * ∏ C : F.components, (#C.val) ^ (z C + 1)) =
          (b - 1) * (#F.components - 2) ! * (∏ C ∈ F.components, #C) *
            (Nat.multinomial Finset.univ z * ∏ C : F.components, (#C.val) ^ (z C)) := fun z hz ↦ by
      have hsum_z : ∑ C : F.components, z C = u - 1 := (Finset.mem_piAntidiag.mp hz).1
      have hbacher := card_looseHypertreesWithDeg_mul hb hu1 hcard_comp (fun C ↦ z C + 1)
        (fun _ ↦ Nat.succ_pos _) (by simpa using hsum_z)
      simp only [Nat.add_sub_cancel, Fintype.card_coe] at hbacher
      have hmult := Nat.multinomial_spec (Finset.univ : Finset F.components) z; rw [hsum_z] at hmult
      have hpow_split : (∏ C : F.components, (#C.val) ^ (z C + 1)) =
          (∏ C ∈ F.components, #C) * (∏ C : F.components, (#C.val) ^ (z C)) := by
        simp_rw [pow_succ']
        rw [Finset.prod_mul_distrib, Finset.prod_coe_sort F.components (fun C ↦ #C)]
      refine Nat.eq_of_mul_eq_mul_left
        (Finset.prod_pos (s := Finset.univ) fun C _ ↦ Nat.factorial_pos (z C)) ?_
      calc (∏ C : F.components, (z C) !) *
            ((u - 1) ! * (b - 1) ! ^ u * (#(degFib z) * ∏ C : F.components, (#C.val) ^ (z C + 1)))
          = (u - 1) ! * (((b - 1) ! ^ u * ∏ C : F.components, (z C) !) * #(degFib z)) *
              ∏ C : F.components, (#C.val) ^ (z C + 1) := by ring
        _ = ((∏ C : F.components, (z C) !) * Nat.multinomial Finset.univ z) *
              ((b - 1) * (#F.components - 2) !) *
              ((∏ C ∈ F.components, #C) * ∏ C : F.components, (#C.val) ^ (z C)) := by
            rw [hbacher, hpow_split, ← hmult]
        _ = _ := by ring
    have hmul_u1 : (u - 1) ! * (b - 1) ! ^ u * #(F.looseHypertreesContaining) =
        (b - 1) * (#F.components - 2) ! *
          (∏ C ∈ F.components, #C) * (Fintype.card V) ^ (u - 1) := by
      rw [hsum_deg, Finset.mul_sum, Finset.sum_congr rfl hterm_z, ← Finset.mul_sum]; congr 1
      have hpoly := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset F.components)
        (fun C : F.components ↦ #C.val) (u - 1)
      rw [Finset.sum_coe_sort F.components (fun C ↦ #C), F.sum_card_components] at hpoly
      exact hpoly.symm
    have hufac : u ! = u * (u - 1) ! := (Nat.mul_factorial_pred (by omega : u ≠ 0)).symm
    have hm1_fac : (#F.components - 1) ! = (b - 1) * u * (#F.components - 2) ! := by
      have hm2 : #F.components - 1 ≠ 0 := by have := Nat.mul_pos hd hu1; omega
      rw [← Nat.mul_factorial_pred hm2, show #F.components - 1 - 1 = #F.components - 2 by omega,
        show #F.components - 1 = (b - 1) * u by omega]
    have hpow_u : (Fintype.card V) ^ u = Fintype.card V * (Fintype.card V) ^ (u - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hu1, pow_succ']
    calc u ! * (b - 1) ! ^ u * Fintype.card V * #(F.looseHypertreesContaining)
        = u * Fintype.card V * ((u - 1) ! * (b - 1) ! ^ u * #(F.looseHypertreesContaining)) := by
          rw [hufac]; ring
      _ = u * Fintype.card V * ((b - 1) * (#F.components - 2) ! *
            (∏ C ∈ F.components, #C) * (Fintype.card V) ^ (u - 1)) := by rw [hmul_u1]
      _ = (#F.components - 1) ! * (∏ C ∈ F.components, #C) * (Fintype.card V) ^ u := by
          rw [hm1_fac, hpow_u]; ring

/-- **Lu--Mohr--Székely forest-extension enumeration formula (`ℕ` form, `1 ≤ s - #F.edges`).** -/
theorem card_looseHypertreesContaining_mul_of_pos (hb : 2 ≤ b) {s : ℕ}
    (hcard : Fintype.card V = 1 + (b - 1) * s) {F : UniformHypergraph b V} (hF : F.IsLooseForest)
    (hu : 1 ≤ s - #F.edges) :
    (s - #F.edges) ! * (b - 1) ! ^ (s - #F.edges) * #(F.looseHypertreesContaining) =
      (#F.components - 1) ! * (∏ C ∈ F.components, #C) * (Fintype.card V) ^ (s - #F.edges - 1) := by
  refine Nat.eq_of_mul_eq_mul_left (by omega : 0 < Fintype.card V) ?_
  calc Fintype.card V *
        ((s - #F.edges) ! * (b - 1) ! ^ (s - #F.edges) * #(F.looseHypertreesContaining))
      = (s - #F.edges) ! * (b - 1) ! ^ (s - #F.edges) * Fintype.card V *
          #(F.looseHypertreesContaining) := by ring
    _ = (#F.components - 1) ! * (∏ C ∈ F.components, #C) * (Fintype.card V) ^ (s - #F.edges) :=
        card_looseHypertreesContaining_mul hb hcard hF
    _ = Fintype.card V * ((#F.components - 1) ! * (∏ C ∈ F.components, #C) *
          (Fintype.card V) ^ (s - #F.edges - 1)) := by
        rw [show (Fintype.card V) ^ (s - #F.edges) = Fintype.card V *
          (Fintype.card V) ^ (s - #F.edges - 1) by
            conv_lhs => rw [← Nat.sub_add_cancel hu, pow_succ']]; ring

/-- **Lu--Mohr--Székely forest-extension enumeration formula (`ℝ` form, all `u ≥ 0`).** -/
theorem card_looseHypertreesContaining_real (hb : 2 ≤ b) {s : ℕ}
    (hcard : Fintype.card V = 1 + (b - 1) * s) {F : UniformHypergraph b V} (hF : F.IsLooseForest) :
    (#(F.looseHypertreesContaining) : ℝ) =
      (((#F.components - 1) ! : ℕ) : ℝ) /
          ((((s - #F.edges) ! : ℕ) : ℝ) * (((b - 1) ! : ℕ) : ℝ) ^ (s - #F.edges)) *
        (∏ C ∈ F.components, (#C : ℝ)) * (Fintype.card V : ℝ) ^ (((s - #F.edges : ℕ) : ℤ) - 1) := by
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set D : ℝ := (((s - #F.edges) ! : ℕ) : ℝ) * (((b - 1) ! : ℕ) : ℝ) ^ (s - #F.edges)
  have hden_ne : D ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
  have hcast : (((((s - #F.edges) ! * (b - 1) ! ^ (s - #F.edges) * Fintype.card V *
        #(F.looseHypertreesContaining)) : ℕ) : ℝ)) =
      ((((#F.components - 1) ! * (∏ C ∈ F.components, #C) *
        (Fintype.card V) ^ (s - #F.edges)) : ℕ) : ℝ) := by
    exact_mod_cast card_looseHypertreesContaining_mul hb hcard hF
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] at hcast
  rw [zpow_sub₀ hV_ne, zpow_natCast, zpow_one]
  refine mul_left_cancel₀ (mul_ne_zero hden_ne hV_ne) ?_
  calc (D * (Fintype.card V : ℝ)) * (#(F.looseHypertreesContaining) : ℝ)
      = (((#F.components - 1) ! : ℕ) : ℝ) * (∏ C ∈ F.components, (#C : ℝ)) *
          (Fintype.card V : ℝ) ^ (s - #F.edges) := hcast
    _ = _ := by field_simp [hV_ne, hden_ne]

end ForestExtensionFormula
/-! ### 5. Selivanov's Total Hypertree Enumeration Formula -/
section SelivanovFormula
variable {b : ℕ} {V : Type*}

private lemma card_component_empty [Fintype V] {C : Finset V}
    (hC : C ∈ (empty b V).components) : #C = 1 := by
  classical
  obtain ⟨v, _, hv⟩ := Hypergraph.mem_components_iff.mp (mem_components_iff.mp hC)
  rw [show C = {v} by
    ext w; have hm := congrArg (fun S : Set V ↦ w ∈ S) hv
    simp only [Finset.mem_coe, Hypergraph.mem_componentOf_iff, Finset.mem_singleton] at hm ⊢
    rw [← hm]; refine ⟨fun ⟨_, _, hrel⟩ ↦ ?_,
      fun h ↦ h ▸ Hypergraph.VertReachable.refl (mem_toH_V' _ w)⟩
    induction hrel with
    | refl => rfl
    | tail _ hadj _ =>
      rcases hadj with ⟨_, _, hS, _, _⟩; rcases mem_toH_E'.mp hS with ⟨e, he, _⟩
      rw [edges_empty] at he; exact (Finset.notMem_empty e he).elim, Finset.card_singleton]

variable [Fintype V]

/-- **Selivanov's total hypertree enumeration formula (`ℕ` form).** -/
theorem card_looseHypertrees_mul (hb : 2 ≤ b) {s : ℕ} (hcard : Fintype.card V = 1 + (b - 1) * s) :
    s ! * (b - 1) ! ^ s * Fintype.card V * #(looseHypertrees b V) =
      (Fintype.card V - 1) ! * (Fintype.card V) ^ s := by
  simpa [Finset.prod_eq_one fun _ hC ↦ card_component_empty hC] using
    card_looseHypertreesContaining_mul hb hcard (isLooseForest_empty b V)

/-- **Selivanov's total hypertree enumeration formula (`ℝ` form).** -/
theorem card_looseHypertrees_real (hb : 2 ≤ b) {s : ℕ} (hcard : Fintype.card V = 1 + (b - 1) * s) :
    (#(looseHypertrees b V) : ℝ) =
      (((Fintype.card V - 1) ! : ℕ) : ℝ) / (((s ! : ℕ) : ℝ) * (((b - 1) ! : ℕ) : ℝ) ^ s) *
        (Fintype.card V : ℝ) ^ ((s : ℤ) - 1) := by
  have hprod1 : ∏ C ∈ (empty b V).components, (#C : ℝ) = 1 :=
    Finset.prod_eq_one fun _ hC ↦ by rw [card_component_empty hC]; simp
  simpa [hprod1] using card_looseHypertreesContaining_real hb hcard (isLooseForest_empty b V)

end SelivanovFormula
/-! ### 6. Concrete Enumeration Witnesses -/
section Witnesses

/-- On `Fin 3`, there is exactly `1` spanning `3`-uniform loose hypertree. -/
theorem card_looseHypertrees_fin_three : #(looseHypertrees 3 (Fin 3)) = 1 := by
  have h := card_looseHypertrees_mul (b := 3) (V := Fin 3) (s := 1) (by omega) (by decide)
  norm_num [Nat.factorial] at h; omega

/-- On `Fin 5`, there are exactly `15` spanning `3`-uniform loose hypertrees. -/
theorem card_looseHypertrees_fin_five : #(looseHypertrees 3 (Fin 5)) = 15 := by
  have h := card_looseHypertrees_mul (b := 3) (V := Fin 5) (s := 2) (by omega) (by decide)
  norm_num [Nat.factorial] at h; omega

/-- On `Fin 5`, `3` spanning `3`-uniform loose hypertrees have degrees `![2, 1, 1, 1, 1]`. -/
theorem card_looseHypertreesWithDeg_fin_five :
    #(looseHypertreesWithDeg 3 (Fin 5) ![2, 1, 1, 1, 1]) = 3 := by
  have h := card_looseHypertreesWithDeg_mul (b := 3) (V := Fin 5) (u := 2) (by omega) (by omega)
    (by decide) ![2, 1, 1, 1, 1] (fun v ↦ by fin_cases v <;> decide)
    (by rw [Fin.sum_univ_five]; decide)
  rw [Fin.prod_univ_five] at h; norm_num [Nat.factorial] at h; omega

end Witnesses
end TauCeti.UniformHypergraph

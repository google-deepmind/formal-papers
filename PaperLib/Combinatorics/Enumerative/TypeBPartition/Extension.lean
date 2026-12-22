module

public import PaperLib.Combinatorics.Enumerative.TypeBPartition.Basic

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Restriction and Extension Bijection for Type-$B$ Set Partitions

This module constructs the canonical restriction map from `Combinatorics.TypeBPartition (n + 1)`
to `Combinatorics.TypeBPartition n` obtained by intersecting blocks with $[\pm n]$, classifies
the ways to adjoin $\pm(n + 1)$ to a type-$B$ partition $Q$ of $[n]$ via the inductive family
`Combinatorics.TypeBPartition.ExtChoice Q`, and packages the resulting mutual inverses into the
equivalence `Combinatorics.TypeBPartition.extendEquiv` under standard Lean axioms.

## Main declarations

- `Combinatorics.TypeBPartition.restrictPred`: restriction of a type-$B$ partition of $[n + 1]$
  to $[n]$ by intersecting blocks with `signedRange n` and discarding empty intersections.
- `Combinatorics.TypeBPartition.ExtChoice`: inductive type classifying placements of
  $\pm(n + 1)$ into the zero block (`toZero`), as a new singleton pair (`newSingleton`), or into
  an existing non-zero block (`toNonZero`).
- `Combinatorics.TypeBPartition.extendChoice`, `Combinatorics.TypeBPartition.extractChoice`:
  explicit extension and choice-extraction maps between `Σ Q, ExtChoice Q` and
  `TypeBPartition (n + 1)`.
- `Combinatorics.TypeBPartition.numNonZeroBlocks_extendChoice`: exact effect of each extension
  choice on `numNonZeroBlocks`.
- `Combinatorics.TypeBPartition.extendEquiv`: canonical equivalence
  `(Σ Q : TypeBPartition n, ExtChoice Q) ≃ TypeBPartition (n + 1)`.

## References

* Eli Bagno, David Garber, *Type-B analogue of Bell numbers using Rota's Umbral calculus
  approach*, arXiv:2406.16393 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Combinatorics

namespace TypeBPartition

/-! ### Restriction from $[\pm(n + 1)]$ to $[\pm n]$ -/

lemma succ_notMem_signedRange (n : ℕ) : ((n : ℤ) + 1) ∉ signedRange n := by
  rw [mem_signedRange_iff]
  omega

lemma neg_succ_notMem_signedRange (n : ℕ) : -((n : ℤ) + 1) ∉ signedRange n := by
  rw [mem_signedRange_iff]
  omega

lemma signedRange_subset_succ (n : ℕ) :
    signedRange n ⊆ signedRange (n + 1) := by
  intro x hx
  rw [signedRange_succ]
  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)

/-- Restrict a type-$B$ partition of $[n + 1]$ to $[n]$ by intersecting every block with
`signedRange n` and discarding empty intersections. -/
def restrictPred {n : ℕ} (P : TypeBPartition (n + 1)) : TypeBPartition n where
  partition := P.partition.restrict (signedRange_subset_succ n)
  neg_mem := by
    intro B hB
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hB
    obtain ⟨hBne, C, hC, rfl⟩ := hB
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image]
    refine ⟨?_, negBlock C, P.neg_mem hC, ?_⟩
    · intro hempty
      apply hBne
      have h' := congrArg negBlock hempty
      rw [negBlock_negBlock, Finset.bot_eq_empty, negBlock_empty] at h'
      rwa [Finset.bot_eq_empty]
    · change negBlock C ∩ signedRange n = negBlock (C ∩ signedRange n)
      rw [negBlock_inter, negBlock_signedRange]
  zero_unique := by
    intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
    rw [Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image] at hB₁ hB₂
    obtain ⟨h1ne, C₁, hC₁, rfl⟩ := hB₁
    obtain ⟨h2ne, C₂, hC₂, rfl⟩ := hB₂
    have hC1neg : negBlock C₁ = C₁ := by
      obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp h1ne
      have hxC1 : x ∈ C₁ := (Finset.mem_inter.mp hx).1
      have hxneg : x ∈ negBlock C₁ := by
        have h1' : x ∈ negBlock (C₁ ∩ signedRange n) := by rwa [hneg₁]
        exact (Finset.mem_inter.mp (negBlock_inter C₁ (signedRange n) ▸ h1')).1
      exact P.partition.eq_of_mem_parts (P.neg_mem hC₁) hC₁ hxneg hxC1
    have hC2neg : negBlock C₂ = C₂ := by
      obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp h2ne
      have hxC2 : x ∈ C₂ := (Finset.mem_inter.mp hx).1
      have hxneg : x ∈ negBlock C₂ := by
        have h2' : x ∈ negBlock (C₂ ∩ signedRange n) := by rwa [hneg₂]
        exact (Finset.mem_inter.mp (negBlock_inter C₂ (signedRange n) ▸ h2')).1
      exact P.partition.eq_of_mem_parts (P.neg_mem hC₂) hC₂ hxneg hxC2
    have hCeq := P.zero_unique hC₁ hC₂ hC1neg hC2neg
    subst hCeq
    rfl

/-- Unfolding equation for `(restrictPred P).partition`. -/
lemma partition_restrictPred {n : ℕ} (P : TypeBPartition (n + 1)) :
    (restrictPred P).partition = P.partition.restrict (signedRange_subset_succ n) := by rfl

/-- The blocks of `restrictPred P` are the nonempty intersections `C ∩ signedRange n` for
`C ∈ P.partition.parts`. -/
@[simp, grind =] theorem parts_restrictPred {n : ℕ} (P : TypeBPartition (n + 1)) :
    (restrictPred P).partition.parts =
      (P.partition.parts.image (· ⊓ signedRange n)).erase ⊥ := by
  rw [partition_restrictPred]
  exact Finpartition.parts_restrict P.partition (signedRange_subset_succ n)

/-! ### Extension choices and explicit extension map -/

/-- Extension choice for placing $\pm(n + 1)$ into a type-$B$ partition $Q$ of $[n]$:
- `toZero`: adjoin both $n + 1$ and $-(n + 1)$ to the zero block of $Q$ (creating the zero block
  $\{n + 1, -(n + 1)\}$ if $Q$ had none);
- `newSingleton`: adjoin $\{n + 1\}$ and $\{-(n + 1)\}$ as a new pair of singleton non-zero
  blocks;
- `toNonZero B`: adjoin $n + 1$ to an existing non-zero block $B$ of $Q$ and $-(n + 1)$ to
  $-B$. -/
inductive ExtChoice {n : ℕ} (Q : TypeBPartition n) where
  /-- Place $\pm(n + 1)$ into the zero block of $Q$. -/
  | toZero : ExtChoice Q
  /-- Form a new pair of singleton non-zero blocks $\{n + 1\}$ and $\{-(n + 1)\}$. -/
  | newSingleton : ExtChoice Q
  /-- Adjoin $n + 1$ to the non-zero block $B$ and $-(n + 1)$ to $-B$. -/
  | toNonZero (B : {B : Finset ℤ // B ∈ Q.nonZeroBlocks}) : ExtChoice Q
  deriving DecidableEq

private lemma zeroBlock_union_sup_erase {n : ℕ} (Q : TypeBPartition n) :
    Q.zeroBlock ⊔ (Q.partition.parts.erase Q.zeroBlock).sup id = signedRange n := by
  by_cases h0 : Q.zeroBlockSet.Nonempty
  · have hZmem : Q.zeroBlock ∈ Q.partition.parts := Q.zeroBlock_mem_parts_of_nonempty h0
    have hsup := congrArg (fun S : Finset (Finset ℤ) ↦ S.sup id) (Finset.insert_erase hZmem)
    rwa [Finset.sup_insert, id_eq, Q.partition.sup_parts] at hsup
  · have hZemp : Q.zeroBlock = ∅ := Q.zeroBlock_eq_empty_of_not_nonempty h0
    have hnot : (∅ : Finset ℤ) ∉ Q.partition.parts := by
      rw [← Finset.bot_eq_empty]
      exact Q.partition.bot_notMem
    rw [hZemp, Finset.erase_eq_of_notMem hnot, Q.partition.sup_parts, ← Finset.bot_eq_empty,
      bot_sup_eq]

private lemma negBlock_ne_self_of_mem_erase_zeroBlock {n : ℕ} (Q : TypeBPartition n)
    {B : Finset ℤ} (hB : B ∈ Q.partition.parts.erase Q.zeroBlock) : negBlock B ≠ B := by
  obtain ⟨hBZ, hBQ⟩ := Finset.mem_erase.mp hB
  intro hneg
  exact hBZ (Q.zeroBlock_eq_of_mem_zeroBlockSet
    ((mem_zeroBlockSet_iff Q B).mpr ⟨hBQ, hneg⟩)).symm

/-- Extend a type-$B$ partition `Q : TypeBPartition n` to `TypeBPartition (n + 1)` according to
the placement choice `c : ExtChoice Q`. -/
def extendChoice {n : ℕ} (Q : TypeBPartition n) (c : ExtChoice Q) :
    TypeBPartition (n + 1) :=
  match c with
  | .toZero =>
    let Z := Q.zeroBlock
    let Z' : Finset ℤ := insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) Z)
    { partition :=
        { parts := insert Z' (Q.partition.parts.erase Z)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert,
              Set.pairwiseDisjoint_insert]
            refine ⟨Q.partition.disjoint.subset
              (Finset.coe_subset.mpr (Finset.erase_subset Z _)), fun D hD _ ↦ ?_⟩
            obtain ⟨hDZ, hDQ⟩ := Finset.mem_erase.mp (Finset.mem_coe.mp hD)
            rw [Finset.disjoint_left]
            intro x hxZ' hxD
            have hxR : x ∈ signedRange n := Q.partition.le hDQ hxD
            change x ∈ insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) Z) at hxZ'
            simp only [Finset.mem_insert] at hxZ'
            rcases hxZ' with rfl | rfl | hxZ
            · exact succ_notMem_signedRange n hxR
            · exact neg_succ_notMem_signedRange n hxR
            · change x ∈ Q.zeroBlock at hxZ
              rw [zeroBlock_def, Finset.mem_biUnion] at hxZ
              obtain ⟨B₀, hB₀, hxB₀⟩ := hxZ
              have hZeq : Z = B₀ := Q.zeroBlock_eq_of_mem_zeroBlockSet hB₀
              have hB₀mem : B₀ ∈ Q.partition.parts := ((mem_zeroBlockSet_iff Q B₀).mp hB₀).1
              exact Finset.disjoint_left.mp
                (Q.partition.disjoint hB₀mem hDQ (hZeq ▸ hDZ).symm) hxB₀ hxD
          sup_parts := by
            rw [Finset.sup_insert, id_eq, signedRange_succ]
            ext x
            have hcov : x ∈ signedRange n ↔ x ∈ Z ∪ (Q.partition.parts.erase Z).sup id :=
              (Finset.ext_iff.mp (zeroBlock_union_sup_erase Q) x).symm
            change x ∈ Z' ∪ (Q.partition.parts.erase Z).sup id ↔
              x ∈ insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (signedRange n))
            simp only [Z', Finset.mem_union, Finset.mem_insert, hcov]
            tauto
          bot_notMem := by
            rw [Finset.mem_insert]
            rintro (h | h)
            · exact (Finset.insert_nonempty _ _).ne_empty h.symm
            · exact Q.partition.bot_notMem (Finset.mem_of_mem_erase h) }
      neg_mem := by
        intro B hB
        rw [Finset.mem_insert] at hB ⊢
        rcases hB with rfl | hB
        · left
          simp only [Z', Z, negBlock_insert, neg_neg, Q.negBlock_zeroBlock]
          exact Finset.insert_comm _ _ _
        · right
          obtain ⟨hBZ, hBQ⟩ := Finset.mem_erase.mp hB
          refine Finset.mem_erase.mpr ⟨?_, Q.neg_mem hBQ⟩
          intro hnegZ
          apply hBZ
          have h' := congrArg negBlock hnegZ
          rwa [negBlock_negBlock, Q.negBlock_zeroBlock] at h'
      zero_unique := by
        intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
        have honly : ∀ B ∈ insert Z' (Q.partition.parts.erase Z), negBlock B = B → B = Z' := by
          intro B hB hBneg
          rw [Finset.mem_insert] at hB
          rcases hB with rfl | hB
          · rfl
          · exact absurd hBneg (negBlock_ne_self_of_mem_erase_zeroBlock Q hB)
        rw [honly B₁ hB₁ hneg₁, honly B₂ hB₂ hneg₂] }
  | .newSingleton =>
    let Spos : Finset ℤ := {((n : ℤ) + 1)}
    let Sneg : Finset ℤ := {-((n : ℤ) + 1)}
    { partition :=
        { parts := insert Spos (insert Sneg Q.partition.parts)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Finset.coe_insert,
              Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_insert]
            refine ⟨⟨Q.partition.disjoint, fun D hD _ ↦ ?_⟩, fun D hD _ ↦ ?_⟩
            · have hDQ : D ∈ Q.partition.parts := Finset.mem_coe.mp hD
              rw [Finset.disjoint_left]
              intro x hx hxD
              change x ∈ ({-((n : ℤ) + 1)} : Finset ℤ) at hx
              rw [Finset.mem_singleton] at hx
              subst hx
              exact neg_succ_notMem_signedRange n (Q.partition.le hDQ hxD)
            · simp only [Set.mem_insert_iff, Finset.mem_coe] at hD
              rcases hD with rfl | hDQ
              · rw [Finset.disjoint_left]
                intro x hx1 hx2
                change x ∈ ({((n : ℤ) + 1)} : Finset ℤ) at hx1
                change x ∈ ({-((n : ℤ) + 1)} : Finset ℤ) at hx2
                rw [Finset.mem_singleton] at hx1 hx2
                omega
              · rw [Finset.disjoint_left]
                intro x hx hxD
                change x ∈ ({((n : ℤ) + 1)} : Finset ℤ) at hx
                rw [Finset.mem_singleton] at hx
                subst hx
                exact succ_notMem_signedRange n (Q.partition.le hDQ hxD)
          sup_parts := by
            rw [Finset.sup_insert, Finset.sup_insert]
            change id Spos ⊔ (id Sneg ⊔ Q.partition.parts.sup id) = signedRange (n + 1)
            rw [id_eq, id_eq, Q.partition.sup_parts, signedRange_succ]
            ext x
            simp only [Spos, Sneg, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          bot_notMem := by
            simp only [Finset.mem_insert, Spos, Sneg]
            rintro (h | h | h)
            · exact (Finset.singleton_nonempty _).ne_empty h.symm
            · exact (Finset.singleton_nonempty _).ne_empty h.symm
            · exact Q.partition.bot_notMem h }
      neg_mem := by
        intro B hB
        simp only [Finset.mem_insert] at hB ⊢
        rcases hB with rfl | rfl | hB
        · exact Or.inr (Or.inl (by simp [Spos, Sneg]))
        · exact Or.inl (by simp [Spos, Sneg])
        · exact Or.inr (Or.inr (Q.neg_mem hB))
      zero_unique := by
        intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
        have hSpos_ne : negBlock Spos ≠ Spos := by
          intro h
          have hmem : -((n : ℤ) + 1) ∈ Spos := by rw [← h]; simp [Spos]
          simp only [Spos, Finset.mem_singleton] at hmem
          omega
        have hSneg_ne : negBlock Sneg ≠ Sneg := by
          intro h
          have hmem : ((n : ℤ) + 1) ∈ Sneg := by rw [← h]; simp [Sneg]
          simp only [Sneg, Finset.mem_singleton] at hmem
          omega
        have hQ1 : B₁ ∈ Q.partition.parts := by
          simp only [Finset.mem_insert] at hB₁
          rcases hB₁ with rfl | rfl | h
          · exact absurd hneg₁ hSpos_ne
          · exact absurd hneg₁ hSneg_ne
          · exact h
        have hQ2 : B₂ ∈ Q.partition.parts := by
          simp only [Finset.mem_insert] at hB₂
          rcases hB₂ with rfl | rfl | h
          · exact absurd hneg₂ hSpos_ne
          · exact absurd hneg₂ hSneg_ne
          · exact h
        exact Q.zero_unique hQ1 hQ2 hneg₁ hneg₂ }
  | .toNonZero ⟨B₀, hB₀⟩ =>
    have hB₀mem : B₀ ∈ Q.partition.parts := ((mem_nonZeroBlocks_iff Q B₀).mp hB₀).1
    have hB₀ne : negBlock B₀ ≠ B₀ := ((mem_nonZeroBlocks_iff Q B₀).mp hB₀).2
    have hnegB₀mem : negBlock B₀ ∈ Q.partition.parts := Q.neg_mem hB₀mem
    let Bpos : Finset ℤ := insert ((n : ℤ) + 1) B₀
    let Bneg : Finset ℤ := insert (-((n : ℤ) + 1)) (negBlock B₀)
    let rest : Finset (Finset ℤ) := (Q.partition.parts.erase B₀).erase (negBlock B₀)
    { partition :=
        { parts := insert Bpos (insert Bneg rest)
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint, Finset.coe_insert, Finset.coe_insert,
              Set.pairwiseDisjoint_insert, Set.pairwiseDisjoint_insert]
            have hrest_sub : rest ⊆ Q.partition.parts :=
              (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
            refine ⟨⟨Q.partition.disjoint.subset (Finset.coe_subset.mpr hrest_sub),
              fun D hD _ ↦ ?_⟩, fun D hD _ ↦ ?_⟩
            · have hDr : D ∈ rest := Finset.mem_coe.mp hD
              have hDneNeg : D ≠ negBlock B₀ := (Finset.mem_erase.mp hDr).1
              have hDQ : D ∈ Q.partition.parts := hrest_sub hDr
              rw [Finset.disjoint_left]
              intro x hxBneg hxD
              change x ∈ insert (-((n : ℤ) + 1)) (negBlock B₀) at hxBneg
              rw [Finset.mem_insert] at hxBneg
              rcases hxBneg with rfl | hx
              · exact neg_succ_notMem_signedRange n (Q.partition.le hDQ hxD)
              · exact Finset.disjoint_left.mp
                  (Q.partition.disjoint hnegB₀mem hDQ hDneNeg.symm) hx hxD
            · simp only [Set.mem_insert_iff, Finset.mem_coe] at hD
              rcases hD with rfl | hDr
              · rw [Finset.disjoint_left]
                intro x hx1 hx2
                change x ∈ insert ((n : ℤ) + 1) B₀ at hx1
                change x ∈ insert (-((n : ℤ) + 1)) (negBlock B₀) at hx2
                rw [Finset.mem_insert] at hx1 hx2
                rcases hx1 with rfl | hxB0
                · rcases hx2 with heq | hxneg
                  · omega
                  · exact succ_notMem_signedRange n (Q.partition.le hnegB₀mem hxneg)
                · rcases hx2 with rfl | hxneg
                  · exact neg_succ_notMem_signedRange n (Q.partition.le hB₀mem hxB0)
                  · exact Finset.disjoint_left.mp
                      (Q.partition.disjoint hB₀mem hnegB₀mem hB₀ne.symm) hxB0 hxneg
              · have hDneB0 : D ≠ B₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hDr).2).1
                have hDQ : D ∈ Q.partition.parts := hrest_sub hDr
                rw [Finset.disjoint_left]
                intro x hxBpos hxD
                change x ∈ insert ((n : ℤ) + 1) B₀ at hxBpos
                rw [Finset.mem_insert] at hxBpos
                rcases hxBpos with rfl | hx
                · exact succ_notMem_signedRange n (Q.partition.le hDQ hxD)
                · exact Finset.disjoint_left.mp
                    (Q.partition.disjoint hB₀mem hDQ hDneB0.symm) hx hxD
          sup_parts := by
            rw [Finset.sup_insert, Finset.sup_insert]
            have hparts_eq : insert B₀ (insert (negBlock B₀) rest) = Q.partition.parts := by
              have hmem1 : negBlock B₀ ∈ Q.partition.parts.erase B₀ :=
                Finset.mem_erase.mpr ⟨hB₀ne, hnegB₀mem⟩
              rw [Finset.insert_erase hmem1, Finset.insert_erase hB₀mem]
            have hsupQ : B₀ ⊔ (negBlock B₀ ⊔ rest.sup id) = signedRange n := by
              have hsup := congrArg (fun S : Finset (Finset ℤ) ↦ S.sup id) hparts_eq
              rw [Finset.sup_insert, Finset.sup_insert, Q.partition.sup_parts] at hsup
              exact hsup
            change id Bpos ⊔ (id Bneg ⊔ rest.sup id) = signedRange (n + 1)
            rw [id_eq, id_eq, signedRange_succ]
            ext x
            have hcov : x ∈ signedRange n ↔ x ∈ B₀ ∪ (negBlock B₀ ∪ rest.sup id) :=
              (Finset.ext_iff.mp hsupQ x).symm
            change x ∈ Bpos ∪ (Bneg ∪ rest.sup id) ↔
              x ∈ insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (signedRange n))
            simp only [Bpos, Bneg, Finset.mem_union, Finset.mem_insert, hcov]
            tauto
          bot_notMem := by
            simp only [Finset.mem_insert]
            rintro (h | h | h)
            · exact (Finset.insert_nonempty _ _).ne_empty h.symm
            · exact (Finset.insert_nonempty _ _).ne_empty h.symm
            · exact Q.partition.bot_notMem
                (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)) }
      neg_mem := by
        intro B hB
        simp only [Finset.mem_insert] at hB ⊢
        rcases hB with rfl | rfl | hBr
        · exact Or.inr (Or.inl (by simp [Bpos, Bneg]))
        · exact Or.inl (by simp [Bpos, Bneg])
        · right; right
          have h1 : B ≠ negBlock B₀ := (Finset.mem_erase.mp hBr).1
          have h2 : B ≠ B₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hBr).2).1
          have hBQ : B ∈ Q.partition.parts :=
            Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hBr)
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Q.neg_mem hBQ⟩⟩
          · intro h; exact h2 (negBlock_injective h)
          · intro h
            apply h1
            have h' := congrArg negBlock h
            rwa [negBlock_negBlock] at h'
      zero_unique := by
        intro B₁ B₂ hB₁ hB₂ hneg₁ hneg₂
        have hBpos_ne : negBlock Bpos ≠ Bpos := by
          intro h
          have hmem : -((n : ℤ) + 1) ∈ Bpos := by rw [← h]; simp [Bpos]
          simp only [Bpos, Finset.mem_insert] at hmem
          rcases hmem with heq | hx
          · omega
          · exact neg_succ_notMem_signedRange n (Q.partition.le hB₀mem hx)
        have hBneg_ne : negBlock Bneg ≠ Bneg := by
          intro h
          have hmem : ((n : ℤ) + 1) ∈ Bneg := by rw [← h]; simp [Bneg]
          simp only [Bneg, Finset.mem_insert] at hmem
          rcases hmem with heq | hx
          · omega
          · exact succ_notMem_signedRange n (Q.partition.le hnegB₀mem hx)
        have hQ1 : B₁ ∈ Q.partition.parts := by
          simp only [Finset.mem_insert] at hB₁
          rcases hB₁ with rfl | rfl | h
          · exact absurd hneg₁ hBpos_ne
          · exact absurd hneg₁ hBneg_ne
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
        have hQ2 : B₂ ∈ Q.partition.parts := by
          simp only [Finset.mem_insert] at hB₂
          rcases hB₂ with rfl | rfl | h
          · exact absurd hneg₂ hBpos_ne
          · exact absurd hneg₂ hBneg_ne
          · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
        exact Q.zero_unique hQ1 hQ2 hneg₁ hneg₂ }

@[simp, grind =] lemma parts_extendChoice_toZero {n : ℕ} (Q : TypeBPartition n) :
    (extendChoice Q .toZero).partition.parts =
      insert (insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) Q.zeroBlock))
        (Q.partition.parts.erase Q.zeroBlock) := by rfl

@[simp, grind =] lemma parts_extendChoice_newSingleton {n : ℕ} (Q : TypeBPartition n) :
    (extendChoice Q .newSingleton).partition.parts =
      insert {((n : ℤ) + 1)} (insert {-((n : ℤ) + 1)} Q.partition.parts) := by rfl

@[simp, grind =] lemma parts_extendChoice_toNonZero {n : ℕ} (Q : TypeBPartition n)
    (B : {B : Finset ℤ // B ∈ Q.nonZeroBlocks}) :
    (extendChoice Q (.toNonZero B)).partition.parts =
      insert (insert ((n : ℤ) + 1) B.val)
        (insert (insert (-((n : ℤ) + 1)) (negBlock B.val))
          ((Q.partition.parts.erase B.val).erase (negBlock B.val))) := by rfl

@[simp, grind =] lemma part_succ_extendChoice_toZero {n : ℕ} (Q : TypeBPartition n) :
    (extendChoice Q .toZero).partition.part ((n : ℤ) + 1) =
      insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) Q.zeroBlock) :=
  Finpartition.part_eq_of_mem _ (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)

@[simp, grind =] lemma part_succ_extendChoice_newSingleton {n : ℕ} (Q : TypeBPartition n) :
    (extendChoice Q .newSingleton).partition.part ((n : ℤ) + 1) = {((n : ℤ) + 1)} :=
  Finpartition.part_eq_of_mem _ (Finset.mem_insert_self _ _) (Finset.mem_singleton_self _)

@[simp, grind =] lemma part_succ_extendChoice_toNonZero {n : ℕ} (Q : TypeBPartition n)
    (B : {B : Finset ℤ // B ∈ Q.nonZeroBlocks}) :
    (extendChoice Q (.toNonZero B)).partition.part ((n : ℤ) + 1) =
      insert ((n : ℤ) + 1) B.val :=
  Finpartition.part_eq_of_mem _ (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)

/-- Effect of `extendChoice Q c` on `numNonZeroBlocks`:
- `toZero` and `toNonZero _` preserve `numNonZeroBlocks`;
- `newSingleton` increments `numNonZeroBlocks` by `1`. -/
theorem numNonZeroBlocks_extendChoice {n : ℕ} (Q : TypeBPartition n) (c : ExtChoice Q) :
    (extendChoice Q c).numNonZeroBlocks =
      match c with
      | .newSingleton => Q.numNonZeroBlocks + 1
      | .toZero => Q.numNonZeroBlocks
      | .toNonZero _ => Q.numNonZeroBlocks := by
  suffices h2 : 2 * (extendChoice Q c).numNonZeroBlocks =
      2 * (match c with
        | .newSingleton => Q.numNonZeroBlocks + 1
        | .toZero => Q.numNonZeroBlocks
        | .toNonZero _ => Q.numNonZeroBlocks) by omega
  rw [numNonZeroBlocks_def, ← card_nonZeroBlocks_eq_two_mul_card_repBlocks]
  cases c with
  | toZero =>
    dsimp only
    rw [numNonZeroBlocks_def, ← card_nonZeroBlocks_eq_two_mul_card_repBlocks]
    set Z := Q.zeroBlock
    set Z' : Finset ℤ := insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) Z)
    have hZ'neg : negBlock Z' = Z' := by
      simp only [Z', Z, negBlock_insert, neg_neg, Q.negBlock_zeroBlock]
      exact Finset.insert_comm _ _ _
    have heq : (extendChoice Q .toZero).nonZeroBlocks = Q.nonZeroBlocks := by
      ext B
      simp only [mem_nonZeroBlocks_iff, extendChoice, Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨rfl | ⟨-, hBQ⟩, hne⟩
        · exact absurd hZ'neg hne
        · exact ⟨hBQ, hne⟩
      · rintro ⟨hBQ, hne⟩
        exact ⟨Or.inr ⟨fun hBZ ↦ hne (hBZ ▸ Q.negBlock_zeroBlock), hBQ⟩, hne⟩
    exact congrArg Finset.card heq
  | newSingleton =>
    dsimp only
    rw [mul_add, mul_one, numNonZeroBlocks_def, ← card_nonZeroBlocks_eq_two_mul_card_repBlocks]
    set Spos : Finset ℤ := {((n : ℤ) + 1)}
    set Sneg : Finset ℤ := {-((n : ℤ) + 1)}
    have hSpos_ne : negBlock Spos ≠ Spos := by
      intro h
      have hmem : -((n : ℤ) + 1) ∈ Spos := by rw [← h]; simp [Spos]
      simp only [Spos, Finset.mem_singleton] at hmem
      omega
    have hSneg_ne : negBlock Sneg ≠ Sneg := by
      intro h
      have hmem : ((n : ℤ) + 1) ∈ Sneg := by rw [← h]; simp [Sneg]
      simp only [Sneg, Finset.mem_singleton] at hmem
      omega
    have hSpos_not : Spos ∉ Q.nonZeroBlocks := fun h ↦
      succ_notMem_signedRange n
        (Q.partition.le ((mem_nonZeroBlocks_iff Q Spos).mp h).1 (by simp [Spos]))
    have hSneg_not : Sneg ∉ Q.nonZeroBlocks := fun h ↦
      neg_succ_notMem_signedRange n
        (Q.partition.le ((mem_nonZeroBlocks_iff Q Sneg).mp h).1 (by simp [Sneg]))
    have hS_ne : Spos ≠ Sneg := by
      intro h
      have hmem : ((n : ℤ) + 1) ∈ Sneg := by rw [← h]; simp [Spos]
      simp only [Sneg, Finset.mem_singleton] at hmem
      omega
    have heq : (extendChoice Q .newSingleton).nonZeroBlocks =
        insert Spos (insert Sneg Q.nonZeroBlocks) := by
      ext B
      simp only [mem_nonZeroBlocks_iff, extendChoice, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | rfl | hBQ, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hBQ, hne⟩)
      · rintro (rfl | rfl | ⟨hBQ, hne⟩)
        · exact ⟨Or.inl rfl, hSpos_ne⟩
        · exact ⟨Or.inr (Or.inl rfl), hSneg_ne⟩
        · exact ⟨Or.inr (Or.inr hBQ), hne⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [hS_ne, hSpos_not]),
      Finset.card_insert_of_notMem hSneg_not]
  | toNonZero Bsub =>
    rcases Bsub with ⟨B₀, hB₀⟩
    dsimp only
    rw [numNonZeroBlocks_def, ← card_nonZeroBlocks_eq_two_mul_card_repBlocks]
    have hB₀mem : B₀ ∈ Q.partition.parts := ((mem_nonZeroBlocks_iff Q B₀).mp hB₀).1
    have hB₀ne : negBlock B₀ ≠ B₀ := ((mem_nonZeroBlocks_iff Q B₀).mp hB₀).2
    have hnegB₀mem : negBlock B₀ ∈ Q.partition.parts := Q.neg_mem hB₀mem
    have hnegB₀nz : negBlock B₀ ∈ Q.nonZeroBlocks :=
      (mem_nonZeroBlocks_iff Q (negBlock B₀)).mpr
        ⟨hnegB₀mem, fun h ↦ hB₀ne (by rw [negBlock_negBlock] at h; exact h.symm)⟩
    set Bpos : Finset ℤ := insert ((n : ℤ) + 1) B₀
    set Bneg : Finset ℤ := insert (-((n : ℤ) + 1)) (negBlock B₀)
    set restNZ : Finset (Finset ℤ) := (Q.nonZeroBlocks.erase B₀).erase (negBlock B₀)
    have hBpos_ne : negBlock Bpos ≠ Bpos := by
      intro h
      have hmem : -((n : ℤ) + 1) ∈ Bpos := by rw [← h]; simp [Bpos]
      simp only [Bpos, Finset.mem_insert] at hmem
      rcases hmem with heq | hx
      · omega
      · exact neg_succ_notMem_signedRange n (Q.partition.le hB₀mem hx)
    have hBneg_ne : negBlock Bneg ≠ Bneg := by
      intro h
      have hmem : ((n : ℤ) + 1) ∈ Bneg := by rw [← h]; simp [Bneg]
      simp only [Bneg, Finset.mem_insert] at hmem
      rcases hmem with heq | hx
      · omega
      · exact succ_notMem_signedRange n (Q.partition.le hnegB₀mem hx)
    have hBpos_not : Bpos ∉ restNZ := fun h ↦ by
      have hQ : Bpos ∈ Q.partition.parts :=
        ((mem_nonZeroBlocks_iff Q Bpos).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1
      exact succ_notMem_signedRange n (Q.partition.le hQ (Finset.mem_insert_self _ _))
    have hBneg_not : Bneg ∉ restNZ := fun h ↦ by
      have hQ : Bneg ∈ Q.partition.parts :=
        ((mem_nonZeroBlocks_iff Q Bneg).mp
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1
      exact neg_succ_notMem_signedRange n (Q.partition.le hQ (Finset.mem_insert_self _ _))
    have hB_ne : Bpos ≠ Bneg := by
      intro h
      have hmem : ((n : ℤ) + 1) ∈ Bneg := h ▸ Finset.mem_insert_self _ _
      simp only [Bneg, Finset.mem_insert] at hmem
      rcases hmem with heq | hx
      · omega
      · exact succ_notMem_signedRange n (Q.partition.le hnegB₀mem hx)
    have heq : (extendChoice Q (.toNonZero ⟨B₀, hB₀⟩)).nonZeroBlocks =
        insert Bpos (insert Bneg restNZ) := by
      ext B
      simp only [mem_nonZeroBlocks_iff, extendChoice, Finset.mem_insert, restNZ,
        Finset.mem_erase]
      constructor
      · rintro ⟨rfl | rfl | ⟨h1, h2, hBQ⟩, hne⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨h1, h2, hBQ, hne⟩)
      · rintro (rfl | rfl | ⟨h1, h2, hBQ, hne⟩)
        · exact ⟨Or.inl rfl, hBpos_ne⟩
        · exact ⟨Or.inr (Or.inl rfl), hBneg_ne⟩
        · exact ⟨Or.inr (Or.inr ⟨h1, h2, hBQ⟩), hne⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [hB_ne, hBpos_not]),
      Finset.card_insert_of_notMem hBneg_not]
    have h1 : negBlock B₀ ∈ Q.nonZeroBlocks.erase B₀ :=
      Finset.mem_erase.mpr ⟨hB₀ne, hnegB₀nz⟩
    have h2 : #(Q.nonZeroBlocks.erase B₀) = #restNZ + 1 := (Finset.card_erase_add_one h1).symm
    have h3 : #Q.nonZeroBlocks = #(Q.nonZeroBlocks.erase B₀) + 1 :=
      (Finset.card_erase_add_one hB₀).symm
    omega

@[simp, grind =] lemma numNonZeroBlocks_extendChoice_toZero {n : ℕ} (Q : TypeBPartition n) :
    (extendChoice Q .toZero).numNonZeroBlocks = Q.numNonZeroBlocks :=
  numNonZeroBlocks_extendChoice Q .toZero

@[simp, grind =] lemma numNonZeroBlocks_extendChoice_newSingleton {n : ℕ}
    (Q : TypeBPartition n) :
    (extendChoice Q .newSingleton).numNonZeroBlocks = Q.numNonZeroBlocks + 1 :=
  numNonZeroBlocks_extendChoice Q .newSingleton

@[simp, grind =] lemma numNonZeroBlocks_extendChoice_toNonZero {n : ℕ} (Q : TypeBPartition n)
    (B : {B : Finset ℤ // B ∈ Q.nonZeroBlocks}) :
    (extendChoice Q (.toNonZero B)).numNonZeroBlocks = Q.numNonZeroBlocks :=
  numNonZeroBlocks_extendChoice Q (.toNonZero B)

/-! ### Choice extraction and equivalence -/

/-- `restrictPred` is a left inverse to `extendChoice`. -/
@[simp, grind =] theorem restrictPred_extendChoice {n : ℕ} (Q : TypeBPartition n)
    (c : ExtChoice Q) : restrictPred (extendChoice Q c) = Q := by
  ext : 1
  apply Finpartition.ext
  ext B
  cases c with
  | toZero =>
    simp only [restrictPred, extendChoice, Finpartition.parts_restrict, Finset.mem_erase,
      Finset.mem_image, Finset.bot_eq_empty]
    set Z := Q.zeroBlock
    set Z' : Finset ℤ := insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) Z)
    have hZ'inter : Z' ∩ signedRange n = Z := by
      ext x
      simp only [Z', Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxR⟩ ↦ hx.resolve_left (fun h ↦ succ_notMem_signedRange n (h ▸ hxR))
        |>.resolve_left (fun h ↦ neg_succ_notMem_signedRange n (h ▸ hxR)),
        fun hxZ ↦ ⟨Or.inr (Or.inr hxZ), Q.zeroBlock_subset_signedRange hxZ⟩⟩
    constructor
    · rintro ⟨hBne, C, hC, rfl⟩
      rw [Finset.mem_insert] at hC
      rcases hC with rfl | hC
      · rw [show Z' ⊓ signedRange n = Z from hZ'inter] at hBne ⊢
        by_cases h0 : Q.zeroBlockSet.Nonempty
        · exact Q.zeroBlock_mem_parts_of_nonempty h0
        · exact absurd (Q.zeroBlock_eq_empty_of_not_nonempty h0) hBne
      · have hCQ : C ∈ Q.partition.parts := Finset.mem_of_mem_erase hC
        rwa [show C ⊓ signedRange n = C from Finset.inter_eq_left.mpr (Q.partition.le hCQ)]
    · intro hB
      refine ⟨(Q.nonempty_of_mem_parts hB).ne_empty, ?_⟩
      by_cases hBZ : B = Z
      · subst hBZ
        exact ⟨Z', Finset.mem_insert_self _ _, hZ'inter⟩
      · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBZ, hB⟩),
          Finset.inter_eq_left.mpr (Q.partition.le hB)⟩
  | newSingleton =>
    simp only [restrictPred, extendChoice, Finpartition.parts_restrict, Finset.mem_erase,
      Finset.mem_image, Finset.bot_eq_empty]
    have h1 : ({((n : ℤ) + 1)} : Finset ℤ) ∩ signedRange n = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hxR⟩
      exact succ_notMem_signedRange n hxR
    have h2 : ({-((n : ℤ) + 1)} : Finset ℤ) ∩ signedRange n = ∅ := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hxR⟩
      exact neg_succ_notMem_signedRange n hxR
    constructor
    · rintro ⟨hBne, C, hC, rfl⟩
      simp only [Finset.mem_insert] at hC
      rcases hC with rfl | rfl | hCQ
      · exact absurd h1 hBne
      · exact absurd h2 hBne
      · rwa [show C ⊓ signedRange n = C from Finset.inter_eq_left.mpr (Q.partition.le hCQ)]
    · intro hB
      exact ⟨(Q.nonempty_of_mem_parts hB).ne_empty, B,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hB),
        Finset.inter_eq_left.mpr (Q.partition.le hB)⟩
  | toNonZero Bsub =>
    rcases Bsub with ⟨B₀, hB₀⟩
    have hB₀mem : B₀ ∈ Q.partition.parts := ((mem_nonZeroBlocks_iff Q B₀).mp hB₀).1
    have hnegB₀mem : negBlock B₀ ∈ Q.partition.parts := Q.neg_mem hB₀mem
    set Bpos : Finset ℤ := insert ((n : ℤ) + 1) B₀
    set Bneg : Finset ℤ := insert (-((n : ℤ) + 1)) (negBlock B₀)
    have hBpos_inter : Bpos ∩ signedRange n = B₀ := by
      ext x
      simp only [Bpos, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxR⟩ ↦ hx.resolve_left (fun h ↦ succ_notMem_signedRange n (h ▸ hxR)),
        fun hx ↦ ⟨Or.inr hx, Q.partition.le hB₀mem hx⟩⟩
    have hBneg_inter : Bneg ∩ signedRange n = negBlock B₀ := by
      ext x
      simp only [Bneg, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hx, hxR⟩ ↦ hx.resolve_left (fun h ↦ neg_succ_notMem_signedRange n (h ▸ hxR)),
        fun hx ↦ ⟨Or.inr hx, Q.partition.le hnegB₀mem hx⟩⟩
    simp only [restrictPred, extendChoice, Finpartition.parts_restrict, Finset.mem_erase,
      Finset.mem_image, Finset.bot_eq_empty]
    constructor
    · rintro ⟨_, C, hC, rfl⟩
      simp only [Finset.mem_insert] at hC
      rcases hC with rfl | rfl | hCr
      · rwa [show Bpos ⊓ signedRange n = B₀ from hBpos_inter]
      · rwa [show Bneg ⊓ signedRange n = negBlock B₀ from hBneg_inter]
      · have hCQ : C ∈ Q.partition.parts :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hCr)
        rwa [show C ⊓ signedRange n = C from Finset.inter_eq_left.mpr (Q.partition.le hCQ)]
    · intro hB
      refine ⟨(Q.nonempty_of_mem_parts hB).ne_empty, ?_⟩
      by_cases h1 : B = B₀
      · subst h1
        exact ⟨Bpos, Finset.mem_insert_self _ _, hBpos_inter⟩
      · by_cases h2 : B = negBlock B₀
        · subst h2
          exact ⟨Bneg, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hBneg_inter⟩
        · exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, hB⟩⟩)),
            Finset.inter_eq_left.mpr (Q.partition.le hB)⟩

/-- Recover the `ExtChoice (restrictPred P)` of a type-$B$ partition `P : TypeBPartition (n + 1)`
by inspecting the block of `P` containing `n + 1`. -/
def extractChoice {n : ℕ} (P : TypeBPartition (n + 1)) :
    ExtChoice (restrictPred P) :=
  let B := P.partition.part ((n : ℤ) + 1)
  have hmem : ((n : ℤ) + 1) ∈ signedRange (n + 1) := by
    rw [mem_signedRange_iff]
    omega
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hmem
  if hneg : negBlock B = B then
    .toZero
  else if hsing : B ∩ signedRange n = ∅ then
    .newSingleton
  else
    .toNonZero ⟨B ∩ signedRange n, by
      rw [mem_nonZeroBlocks_iff]
      refine ⟨?_, ?_⟩
      · simp only [restrictPred, Finpartition.parts_restrict, Finset.mem_erase, Finset.mem_image,
          Finset.bot_eq_empty]
        exact ⟨hsing, B, hBmem, rfl⟩
      · intro hnegeq
        apply hneg
        obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hsing
        have hxB : x ∈ B := (Finset.mem_inter.mp hx).1
        have hxnegB : x ∈ negBlock B := by
          have h' : x ∈ negBlock (B ∩ signedRange n) := by rwa [hnegeq]
          exact (Finset.mem_inter.mp (negBlock_inter B (signedRange n) ▸ h')).1
        exact P.partition.eq_of_mem_parts (P.neg_mem hBmem) hBmem hxnegB hxB⟩

/-- Extending `restrictPred P` by `extractChoice P` recovers `P`. -/
@[simp, grind =] theorem extendChoice_extractChoice {n : ℕ} (P : TypeBPartition (n + 1)) :
    extendChoice (restrictPred P) (extractChoice P) = P := by
  have hmem_pos : ((n : ℤ) + 1) ∈ signedRange (n + 1) := by
    rw [mem_signedRange_iff]; omega
  set B := P.partition.part ((n : ℤ) + 1)
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hmem_pos
  have hpos_in_B : ((n : ℤ) + 1) ∈ B := P.partition.mem_part hmem_pos
  have hneg_in_negB : -((n : ℤ) + 1) ∈ negBlock B :=
    mem_negBlock_iff.mpr (by rwa [neg_neg])
  have hnegBmem : negBlock B ∈ P.partition.parts := P.neg_mem hBmem
  have hother_sub : ∀ C ∈ P.partition.parts, C ≠ B → C ≠ negBlock B → C ⊆ signedRange n := by
    intro C hC hCB hCneg x hx
    have hxR := P.partition.le hC hx
    rw [signedRange_succ, Finset.mem_insert, Finset.mem_insert] at hxR
    rcases hxR with rfl | rfl | hxRn
    · exact absurd (P.partition.eq_of_mem_parts hC hBmem hx hpos_in_B) hCB
    · exact absurd (P.partition.eq_of_mem_parts hC hnegBmem hx hneg_in_negB) hCneg
    · exact hxRn
  ext : 1
  apply Finpartition.ext
  unfold extractChoice
  dsimp only
  split_ifs with hneg hsing
  · have hneg' : negBlock B = B := hneg
    have hB_eq : B = insert ((n : ℤ) + 1) (insert (-((n : ℤ) + 1)) (B ∩ signedRange n)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hxB
        have hxR := P.partition.le hBmem hxB
        rw [signedRange_succ, Finset.mem_insert, Finset.mem_insert] at hxR
        rcases hxR with rfl | rfl | hxRn
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hxB, hxRn⟩)
      · rintro (rfl | rfl | ⟨hxB, -⟩)
        · exact hpos_in_B
        · exact hneg' ▸ hneg_in_negB
        · exact hxB
    have hZeq : (restrictPred P).zeroBlock = B ∩ signedRange n := by
      by_cases hBinter_ne : (B ∩ signedRange n).Nonempty
      · refine (restrictPred P).zeroBlock_eq_of_mem_zeroBlockSet ?_
        rw [mem_zeroBlockSet_iff]
        refine ⟨?_, by rw [negBlock_inter, hneg', negBlock_signedRange]⟩
        rw [parts_restrictPred, Finset.mem_erase, Finset.mem_image]
        exact ⟨Finset.ne_empty_iff_nonempty.mpr hBinter_ne, B, hBmem, rfl⟩
      · have hemp : B ∩ signedRange n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hBinter_ne
        rw [hemp]
        refine (restrictPred P).zeroBlock_eq_empty_of_not_nonempty ?_
        rintro ⟨D, hD⟩
        rw [mem_zeroBlockSet_iff, parts_restrictPred, Finset.mem_erase, Finset.mem_image] at hD
        obtain ⟨⟨hDne, C, hC, rfl⟩, hDneg⟩ := hD
        have hCB : C ≠ B := fun heq ↦ hDne (heq ▸ hemp)
        have hCinter : C ⊓ signedRange n = C :=
          Finset.inter_eq_left.mpr (hother_sub C hC hCB (by rwa [hneg']))
        rw [hCinter] at hDneg
        exact hCB (P.zero_unique hC hBmem hDneg hneg')
    simp only [extendChoice, hZeq, ← hB_eq]
    ext C
    simp only [Finset.mem_insert, Finset.mem_erase, parts_restrictPred, Finset.mem_image,
      Finset.bot_eq_empty]
    constructor
    · rintro (rfl | ⟨hCne, _, D, hD, rfl⟩)
      · exact hBmem
      · have hDB : D ≠ B := fun heq ↦ hCne (by subst heq; rfl)
        have hDsub := hother_sub D hD hDB (by rwa [hneg'])
        rwa [show D ⊓ signedRange n = D from Finset.inter_eq_left.mpr hDsub]
    · intro hC
      by_cases hCB : C = B
      · exact Or.inl hCB
      · right
        have hCsub := hother_sub C hC hCB (by rwa [hneg'])
        have hCinter : C ⊓ signedRange n = C := Finset.inter_eq_left.mpr hCsub
        have hCneZ : C ≠ B ∩ signedRange n := by
          intro hceq
          obtain ⟨x, hxC⟩ := P.nonempty_of_mem_parts hC
          have hxB : x ∈ B := (Finset.mem_inter.mp (hceq ▸ hxC)).1
          exact hCB (P.partition.eq_of_mem_parts hC hBmem hxC hxB)
        exact ⟨hCneZ, (P.nonempty_of_mem_parts hC).ne_empty, C, hC, hCinter⟩
  · have hB_eq : B = {((n : ℤ) + 1)} := by
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hxB
        have hxR := P.partition.le hBmem hxB
        rw [signedRange_succ, Finset.mem_insert, Finset.mem_insert] at hxR
        rcases hxR with rfl | rfl | hxRn
        · rfl
        · exact absurd (P.partition.eq_of_mem_parts hnegBmem hBmem hneg_in_negB hxB) hneg
        · exact absurd (Finset.mem_inter.mpr ⟨hxB, hxRn⟩) (hsing ▸ Finset.notMem_empty x)
      · rintro rfl; exact hpos_in_B
    have hnegB_eq : negBlock B = {-((n : ℤ) + 1)} := by rw [hB_eq, negBlock_singleton]
    have hnegB_inter : negBlock B ∩ signedRange n = ∅ := by
      rw [hnegB_eq]
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hxR⟩
      exact neg_succ_notMem_signedRange n hxR
    simp only [extendChoice, ← hB_eq, ← hnegB_eq]
    ext C
    simp only [Finset.mem_insert, parts_restrictPred, Finset.mem_erase, Finset.mem_image,
      Finset.bot_eq_empty]
    constructor
    · rintro (rfl | rfl | ⟨hCne, D, hD, rfl⟩)
      · exact hBmem
      · exact hnegBmem
      · have hDB : D ≠ B := fun heq ↦ hCne (heq ▸ hsing)
        have hDnegB : D ≠ negBlock B := fun heq ↦ hCne (heq ▸ hnegB_inter)
        rwa [show D ⊓ signedRange n = D from Finset.inter_eq_left.mpr
          (hother_sub D hD hDB hDnegB)]
    · intro hC
      by_cases hCB : C = B
      · exact Or.inl hCB
      · by_cases hCnegB : C = negBlock B
        · exact Or.inr (Or.inl hCnegB)
        · exact Or.inr (Or.inr ⟨(P.nonempty_of_mem_parts hC).ne_empty, C, hC,
            Finset.inter_eq_left.mpr (hother_sub C hC hCB hCnegB)⟩)
  · have hB_eq : B = insert ((n : ℤ) + 1) (B ∩ signedRange n) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_inter]
      constructor
      · intro hxB
        have hxR := P.partition.le hBmem hxB
        rw [signedRange_succ, Finset.mem_insert, Finset.mem_insert] at hxR
        rcases hxR with rfl | rfl | hxRn
        · exact Or.inl rfl
        · exact absurd (P.partition.eq_of_mem_parts hnegBmem hBmem hneg_in_negB hxB) hneg
        · exact Or.inr ⟨hxB, hxRn⟩
      · rintro (rfl | ⟨hxB, -⟩)
        · exact hpos_in_B
        · exact hxB
    have hnegB_eq : negBlock B = insert (-((n : ℤ) + 1)) (negBlock (B ∩ signedRange n)) := by
      calc
        negBlock B = negBlock (insert ((n : ℤ) + 1) (B ∩ signedRange n)) := by rw [← hB_eq]
        _ = insert (-((n : ℤ) + 1)) (negBlock (B ∩ signedRange n)) := negBlock_insert _ _
    have hnegB_inter : negBlock B ∩ signedRange n = negBlock (B ∩ signedRange n) := by
      rw [negBlock_inter, negBlock_signedRange]
    have hBmem' : insert ((n : ℤ) + 1) (B ∩ signedRange n) ∈ P.partition.parts :=
      hB_eq ▸ hBmem
    have hnegBmem' :
        insert (-((n : ℤ) + 1)) (negBlock (B ∩ signedRange n)) ∈ P.partition.parts :=
      hnegB_eq ▸ hnegBmem
    simp only [extendChoice]
    ext C
    simp only [Finset.mem_insert, Finset.mem_erase, parts_restrictPred, Finset.mem_image,
      Finset.bot_eq_empty]
    constructor
    · rintro (rfl | rfl | ⟨h1, h2, _, D, hD, rfl⟩)
      · exact hBmem'
      · exact hnegBmem'
      · have hDB : D ≠ B := fun heq ↦ h2 (by subst heq; rfl)
        have hDnegB : D ≠ negBlock B := fun heq ↦ h1 (heq ▸ hnegB_inter)
        rwa [show D ⊓ signedRange n = D from Finset.inter_eq_left.mpr
          (hother_sub D hD hDB hDnegB)]
    · intro hC
      by_cases hCB : C = B
      · exact Or.inl (hCB.trans hB_eq)
      · by_cases hCnegB : C = negBlock B
        · exact Or.inr (Or.inl (hCnegB.trans hnegB_eq))
        · right; right
          have hCsub := hother_sub C hC hCB hCnegB
          have hCinter : C ⊓ signedRange n = C := Finset.inter_eq_left.mpr hCsub
          have hCne1 : C ≠ B ∩ signedRange n := by
            intro heq
            obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hsing
            exact hCB (P.partition.eq_of_mem_parts hC hBmem (heq.symm ▸ hx)
              (Finset.mem_inter.mp hx).1)
          have hCne2 : C ≠ negBlock (B ∩ signedRange n) := by
            intro heq
            obtain ⟨x, hx⟩ := Finset.ne_empty_iff_nonempty.mp hsing
            have hnx : -x ∈ negBlock (B ∩ signedRange n) :=
              mem_negBlock_iff.mpr (by rwa [neg_neg])
            have hnx_negB : -x ∈ negBlock B :=
              mem_negBlock_iff.mpr (by rw [neg_neg]; exact (Finset.mem_inter.mp hx).1)
            exact hCnegB (P.partition.eq_of_mem_parts hC hnegBmem (heq.symm ▸ hnx) hnx_negB)
          exact ⟨hCne2, hCne1, (P.nonempty_of_mem_parts hC).ne_empty, C, hC, hCinter⟩

/-- Two distinct extension choices on `Q` produce distinct partitions of `[n + 1]`. -/
theorem extendChoice_injective {n : ℕ} (Q : TypeBPartition n) :
    Function.Injective (extendChoice Q) := by
  intro c₁ c₂ h
  have hpart : (extendChoice Q c₁).partition.part ((n : ℤ) + 1) =
      (extendChoice Q c₂).partition.part ((n : ℤ) + 1) := by rw [h]
  cases c₁ <;> cases c₂
  · rfl
  · rw [part_succ_extendChoice_toZero, part_succ_extendChoice_newSingleton] at hpart
    have hmem : -((n : ℤ) + 1) ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by rw [← hpart]; simp
    rw [Finset.mem_singleton] at hmem
    omega
  · rename_i B₂
    rw [part_succ_extendChoice_toZero, part_succ_extendChoice_toNonZero] at hpart
    have hmem : -((n : ℤ) + 1) ∈ insert ((n : ℤ) + 1) B₂.val := by rw [← hpart]; simp
    rcases Finset.mem_insert.mp hmem with heq | hx
    · omega
    · exact absurd (Q.partition.le ((mem_nonZeroBlocks_iff Q B₂.val).mp B₂.property).1 hx)
        (neg_succ_notMem_signedRange n)
  · rw [part_succ_extendChoice_newSingleton, part_succ_extendChoice_toZero] at hpart
    have hmem : -((n : ℤ) + 1) ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by rw [hpart]; simp
    rw [Finset.mem_singleton] at hmem
    omega
  · rfl
  · rename_i B₂
    rw [part_succ_extendChoice_newSingleton, part_succ_extendChoice_toNonZero] at hpart
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts ((mem_nonZeroBlocks_iff Q B₂.val).mp B₂.property).1
    have hmem : x ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by
      rw [hpart]; exact Finset.mem_insert_of_mem hx
    rw [Finset.mem_singleton] at hmem
    exact absurd (hmem ▸ Q.partition.le ((mem_nonZeroBlocks_iff Q B₂.val).mp B₂.property).1 hx)
      (succ_notMem_signedRange n)
  · rename_i B₁
    rw [part_succ_extendChoice_toNonZero, part_succ_extendChoice_toZero] at hpart
    have hmem : -((n : ℤ) + 1) ∈ insert ((n : ℤ) + 1) B₁.val := by rw [hpart]; simp
    rcases Finset.mem_insert.mp hmem with heq | hx
    · omega
    · exact absurd (Q.partition.le ((mem_nonZeroBlocks_iff Q B₁.val).mp B₁.property).1 hx)
        (neg_succ_notMem_signedRange n)
  · rename_i B₁
    rw [part_succ_extendChoice_toNonZero, part_succ_extendChoice_newSingleton] at hpart
    obtain ⟨x, hx⟩ := Q.nonempty_of_mem_parts ((mem_nonZeroBlocks_iff Q B₁.val).mp B₁.property).1
    have hmem : x ∈ ({((n : ℤ) + 1)} : Finset ℤ) := by
      rw [← hpart]; exact Finset.mem_insert_of_mem hx
    rw [Finset.mem_singleton] at hmem
    exact absurd (hmem ▸ Q.partition.le ((mem_nonZeroBlocks_iff Q B₁.val).mp B₁.property).1 hx)
      (succ_notMem_signedRange n)
  · rename_i B₁ B₂
    rw [part_succ_extendChoice_toNonZero, part_succ_extendChoice_toNonZero] at hpart
    have hB : B₁.val = B₂.val := by
      ext x
      have hx1 : ((n : ℤ) + 1) ∉ B₁.val := fun hm ↦
        succ_notMem_signedRange n
          (Q.partition.le ((mem_nonZeroBlocks_iff Q B₁.val).mp B₁.property).1 hm)
      have hx2 : ((n : ℤ) + 1) ∉ B₂.val := fun hm ↦
        succ_notMem_signedRange n
          (Q.partition.le ((mem_nonZeroBlocks_iff Q B₂.val).mp B₂.property).1 hm)
      have hmem := Finset.ext_iff.mp hpart x
      simp only [Finset.mem_insert] at hmem
      exact ⟨fun h1 ↦ (hmem.mp (Or.inr h1)).resolve_left (fun heq ↦ hx1 (heq ▸ h1)),
        fun h2 ↦ (hmem.mpr (Or.inr h2)).resolve_left (fun heq ↦ hx2 (heq ▸ h2))⟩
    cases B₁; cases B₂; simp only at hB; subst hB; rfl

/-- Characterization of `extractChoice P = .toZero` via negation invariance of the block of `P`
containing `n + 1`, avoiding dependent transport across `restrictPred P`. -/
theorem extractChoice_eq_toZero_iff {n : ℕ} (P : TypeBPartition (n + 1)) :
    extractChoice P = .toZero ↔
      negBlock (P.partition.part ((n : ℤ) + 1)) = P.partition.part ((n : ℤ) + 1) := by
  unfold extractChoice
  dsimp only
  split_ifs with hneg hsing
  · exact ⟨fun _ ↦ hneg, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h hneg⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h hneg⟩

/-- Characterization of `extractChoice P = .newSingleton` via the block of `P` containing
`n + 1`, avoiding dependent transport across `restrictPred P`. -/
theorem extractChoice_eq_newSingleton_iff {n : ℕ} (P : TypeBPartition (n + 1)) :
    extractChoice P = .newSingleton ↔ P.partition.part ((n : ℤ) + 1) = {((n : ℤ) + 1)} := by
  have hmem_pos : ((n : ℤ) + 1) ∈ signedRange (n + 1) := by
    rw [mem_signedRange_iff]; omega
  set B := P.partition.part ((n : ℤ) + 1)
  have hBmem : B ∈ P.partition.parts := P.partition.part_mem.mpr hmem_pos
  have hpos_in_B : ((n : ℤ) + 1) ∈ B := P.partition.mem_part hmem_pos
  unfold extractChoice
  dsimp only
  split_ifs with hneg hsing
  · have hneg' : negBlock B = B := hneg
    constructor
    · intro h; cases h
    · intro hsingB
      have hneg_in : -((n : ℤ) + 1) ∈ B := by
        have h1 : -((n : ℤ) + 1) ∈ negBlock B := mem_negBlock_iff.mpr (by rwa [neg_neg])
        rwa [hneg'] at h1
      rw [hsingB, Finset.mem_singleton] at hneg_in
      omega
  · constructor
    · intro _
      ext x
      simp only [Finset.mem_singleton]
      constructor
      · intro hxB
        have hxR := P.partition.le hBmem hxB
        rw [signedRange_succ, Finset.mem_insert, Finset.mem_insert] at hxR
        rcases hxR with rfl | rfl | hxRn
        · rfl
        · exfalso
          have hnegBmem : negBlock B ∈ P.partition.parts := P.neg_mem hBmem
          have hneg_in : -((n : ℤ) + 1) ∈ negBlock B :=
            mem_negBlock_iff.mpr (by rwa [neg_neg])
          exact hneg (P.partition.eq_of_mem_parts hnegBmem hBmem hneg_in hxB)
        · exact absurd (Finset.mem_inter.mpr ⟨hxB, hxRn⟩) (hsing ▸ Finset.notMem_empty x)
      · rintro rfl; exact hpos_in_B
    · intro _; rfl
  · constructor
    · intro h; cases h
    · intro hsingB
      exfalso
      apply hsing
      change B ∩ signedRange n = ∅
      rw [hsingB]
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hxR⟩
      exact succ_notMem_signedRange n hxR

/-- Canonical bijection between pairs `(Q, c)` of a type-$B$ partition of $[n]$ together with
an extension choice `c : ExtChoice Q` and type-$B$ partitions of $[n + 1]`. -/
def extendEquiv (n : ℕ) :
    (Σ Q : TypeBPartition n, ExtChoice Q) ≃ TypeBPartition (n + 1) where
  toFun p := extendChoice p.1 p.2
  invFun P := ⟨restrictPred P, extractChoice P⟩
  left_inv := fun ⟨Q, c⟩ ↦ by
    have hQ : restrictPred (extendChoice Q c) = Q := restrictPred_extendChoice Q c
    have hc : ∀ (Q' : TypeBPartition n) (c' : ExtChoice Q'), Q' = Q →
        extendChoice Q' c' = extendChoice Q c →
        (⟨Q', c'⟩ : Σ R : TypeBPartition n, ExtChoice R) = ⟨Q, c⟩ := by
      rintro Q' c' rfl heq
      rw [extendChoice_injective Q' heq]
    exact hc _ _ hQ (extendChoice_extractChoice (extendChoice Q c))
  right_inv P := extendChoice_extractChoice P

/-- Action of `extendEquiv n` on an extension pair `p`. -/
@[simp, grind =] theorem extendEquiv_apply (n : ℕ)
    (p : Σ Q : TypeBPartition n, ExtChoice Q) :
    extendEquiv n p = extendChoice p.1 p.2 := by rfl

/-- Action of `(extendEquiv n).symm` on a type-$B$ partition `P` of `[n + 1]`. -/
@[simp, grind =] theorem extendEquiv_symm_apply (n : ℕ) (P : TypeBPartition (n + 1)) :
    (extendEquiv n).symm P = ⟨restrictPred P, extractChoice P⟩ := by rfl

end TypeBPartition

end Combinatorics

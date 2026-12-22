module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import Mathlib.RingTheory.Idempotents
public import TauCeti.RepresentationTheory.Symmetric.Standard

import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Augmentation.BaseChange
import TauCeti.RepresentationTheory.Symmetric.Specht.SingletonSecondRow
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.RingTheory.Idempotents.Module

/-!
# S₃ Tableaux, Canonical Isotypic Projectors, and the Standard Multiplicity Space

Standard Young tableaux and partitions of size $3$, canonical central Specht idempotent formulas
for $\mathfrak{S}_3$, isotypic decompositions over commutative $\mathbb{Q}$-algebras and
characteristic-zero fields, and the $(2, 1)$ standard-multiplicity space construction.

## Main declarations

* `Nat.Partition.eq_three_cases`, `TauCeti.card_partition_three`, `TauCeti.sytIndiscreteThree`,
  `TauCeti.sytOnesThree`, `TauCeti.sytSingletonSecondRowOneFst`,
  `TauCeti.sytSingletonSecondRowOneSnd`, `TauCeti.standardCount_*`: $n = 3$ partition and
  standard Young tableau classification.
* `TauCeti.spechtCentralIdempotent_indiscrete_three`, `TauCeti.spechtCentralIdempotent_ones_three`,
  `TauCeti.spechtCentralIdempotent_singletonSecondRow_one_eq_cycle`, `TauCeti.sym3TrivSubspace`,
  `TauCeti.sym3SignSubspace`, `TauCeti.sym3StdSubspace`, `TauCeti.isInternal_sym3IsotypicSubspaces`,
  `TauCeti.finrank_eq_sum_sym3IsotypicSubspaces`: $\mathfrak{S}_3$ central idempotents and
  isotypic decomposition.
* `TauCeti.sym3StdFirstSubspace`, `TauCeti.sym3StdDoublingEquiv`, `TauCeti.finrank_sym3StdSubspace`,
  `TauCeti.sym3StdSpanSubrepresentation`, `TauCeti.sym3StdSpanSubrepresentationEquivStandard`,
  `TauCeti.standardRepresentationEquivSpechtModuleBaseChange`,
  `TauCeti.sym3StdSpanSubrepresentationEquivSpechtModuleBaseChange`,
  `TauCeti.isIrreducible_sym3StdSpanSubrepresentation`: $(2, 1)$-multiplicity space, doubling
  isomorphism, and generated irreducible $S^{(2, 1)}$-subrepresentation.

## References

* William Fulton and Joe Harris, *Representation Theory: A First Course*, Graduate Texts in
  Mathematics 129, Springer-Verlag, 2004, DOI `10.1007/978-1-4612-0979-9`.
* Bruce E. Sagan, *The Symmetric Group: Representations, Combinatorial Algorithms, and Symmetric
  Functions*, 2nd ed., Graduate Texts in Mathematics 203, Springer-Verlag, 2001,
  DOI `10.1007/978-1-4757-6804-6`.
* Jean-Pierre Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer-Verlag, 1977, DOI `10.1007/978-1-4684-9458-7`.
-/

public section

open scoped DirectSum Pointwise

/-! ### Partitions of Three -/

namespace Nat.Partition

/-- Every partition of `3` is one of `(3)`, `(2, 1)`, or `(1, 1, 1)`. -/
theorem eq_three_cases (μ : Nat.Partition 3) :
    μ = Nat.Partition.indiscrete 3 ∨
      μ = TauCeti.Nat.Partition.singletonSecondRow 1 ∨
      μ = TauCeti.Nat.Partition.ones 3 := by
  have hzero : ∀ s : Multiset ℕ, (∀ x ∈ s, 0 < x) → s.sum = 0 → s = 0 := fun s hp hs ↦
    Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := hp x hx; have := Multiset.le_sum_of_mem hx; omega
  by_cases h3 : 3 ∈ μ.parts
  · left; apply Nat.Partition.ext; rw [Nat.Partition.indiscrete_parts (by decide)]
    have hs := congrArg Multiset.sum (Multiset.cons_erase h3)
    rw [Multiset.sum_cons, μ.parts_sum] at hs
    have h0 := hzero _ (fun x hx ↦ μ.parts_pos (Multiset.erase_subset 3 _ hx)) (by omega)
    simpa [h0] using (Multiset.cons_erase h3).symm
  · by_cases h2 : 2 ∈ μ.parts
    · right; left; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.singletonSecondRow_parts]
      have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, μ.parts_sum] at hs
      have h1 : 1 ∈ μ.parts.erase 2 := by
        rcases Multiset.empty_or_exists_mem (μ.parts.erase 2) with h0 | ⟨a, ha⟩
        · rw [h0, Multiset.sum_zero] at hs; omega
        · have := μ.parts_pos (Multiset.erase_subset 2 _ ha)
          have := Multiset.le_sum_of_mem ha; have h1a : a = 1 := by omega
          exact h1a ▸ ha
      have hs1 := congrArg Multiset.sum (Multiset.cons_erase h1); rw [Multiset.sum_cons] at hs1
      have h0 := hzero _ (fun x hx ↦
        μ.parts_pos (Multiset.erase_subset 2 _ (Multiset.erase_subset 1 _ hx))) (by omega)
      have hsub : μ.parts.erase 2 = {1} := by simpa [h0] using (Multiset.cons_erase h1).symm
      simpa [hsub] using (Multiset.cons_erase h2).symm
    · right; right; apply Nat.Partition.ext; rw [TauCeti.Nat.Partition.ones_parts]
      have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
        Multiset.eq_replicate_card.mpr fun a ha ↦ by
          have := μ.parts_pos ha; have := μ.le_of_mem_parts ha
          have : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
          have : a ≠ 3 := fun h ↦ h3 (h ▸ ha); omega
      have hcard := congrArg Multiset.sum hrep
      rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hcard
      rwa [← hcard] at hrep

end Nat.Partition

namespace TauCeti

/-! ### Standard Young Tableaux of Size `3` -/

section ConcreteTableaux

/-- Pairwise distinctness of the three partitions `(3)`, `(2, 1)`, and `(1, 1, 1)` of `3`. -/
theorem partition_three_pairwise_ne :
    Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.singletonSecondRow 1 ∧
      Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 ∧
      TauCeti.Nat.Partition.singletonSecondRow 1 ≠ TauCeti.Nat.Partition.ones 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    have hc := congrArg (fun p : Nat.Partition 3 ↦ p.parts.card) h
  · rw [Nat.Partition.indiscrete_parts (by decide),
      TauCeti.Nat.Partition.singletonSecondRow_parts] at hc; simp at hc
  · rw [Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  · rw [TauCeti.Nat.Partition.singletonSecondRow_parts, TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc

/-- There are exactly three partitions of `3`. -/
theorem card_partition_three : Fintype.card (Nat.Partition 3) = 3 := by
  have hne := partition_three_pairwise_ne
  let s : Finset (Nat.Partition 3) :=
    {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
      TauCeti.Nat.Partition.ones 3}
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases Nat.Partition.eq_three_cases μ with rfl | rfl | rfl <;> simp [s]
  rw [← Finset.card_univ, ← huniv]; simp [s, hne.1, hne.2.1, hne.2.2]

private theorem mem_ofPartition_indiscrete_three_iff {i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofPartition (Nat.Partition.indiscrete 3) ↔ i = 0 ∧ j < 3 := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
    Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton]
  rcases i with _ | _ <;> simp

private theorem mem_ofPartition_ones_three_iff {i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3) ↔ i < 3 ∧ j = 0 := by
  have hcol0 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).colLen 0 = 3 := by
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
      Multiset.card_replicate]
  refine ⟨fun hmem ↦ ?_,
    fun ⟨hi, hj⟩ ↦ hj ▸ YoungDiagram.mem_iff_lt_colLen.mpr (hcol0.symm ▸ hi)⟩
  have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
  have := YoungDiagram.rowLen_ofPartition_ones_le_one 3 i
  have hj0 : j = 0 := by omega
  subst hj0; exact ⟨hcol0 ▸ YoungDiagram.mem_iff_lt_colLen.mp hmem, rfl⟩

private theorem mem_ofPartition_singletonSecondRow_one_iff {i j : ℕ} :
    (i, j) ∈ YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1) ↔
      (i = 0 ∧ j < 2) ∨ (i = 1 ∧ j = 0) := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition,
    TauCeti.Nat.Partition.sort_parts_singletonSecondRow]
  rcases i with _ | _ | _ <;> simp

private theorem val_lt_of_ofPartition {n : ℕ} {μ : n.Partition}
    (k : Fin (YoungDiagram.ofPartition μ).card) : k.val < n :=
  lt_of_lt_of_eq k.isLt (YoungDiagram.card_ofPartition μ)

/-- The unique standard Young tableau of shape `(3)`, labeling `(0, j) ↦ j`. -/
def sytIndiscreteThree :
    StandardYoungTableau (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)) where
  toTableau :=
    { toFun := fun c ↦ ⟨c.val.2, by
        rw [YoungDiagram.card_ofPartition]
        exact (mem_ofPartition_indiscrete_three_iff.mp
            ((YoungDiagram.mem_cells c.val).mp c.property)).2⟩
      invFun := fun k ↦ ⟨(0, k.val), (YoungDiagram.mem_cells _).mpr <|
        mem_ofPartition_indiscrete_three_iff.mpr ⟨rfl, val_lt_of_ofPartition k⟩⟩
      left_inv := fun c ↦ Subtype.ext <| Prod.ext
        (mem_ofPartition_indiscrete_three_iff.mp
            ((YoungDiagram.mem_cells c.val).mp c.property)).1.symm rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  row_strict' := fun hj _ ↦ hj
  col_strict' := fun hi hcell ↦ by
    have := (mem_ofPartition_indiscrete_three_iff.mp hcell).1; omega

/-- `TauCeti.sytIndiscreteThree` labels cell `(0, j)` by `j`. -/
@[simp] theorem sytIndiscreteThree_apply
    (c : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).cells) :
    (sytIndiscreteThree c).val = c.val.2 := by rfl

/-- The unique standard Young tableau of shape `(1, 1, 1)`, labeling `(i, 0) ↦ i`. -/
def sytOnesThree :
    StandardYoungTableau (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)) where
  toTableau :=
    { toFun := fun c ↦ ⟨c.val.1, by
        rw [YoungDiagram.card_ofPartition]
        exact (mem_ofPartition_ones_three_iff.mp ((YoungDiagram.mem_cells c.val).mp c.property)).1⟩
      invFun := fun k ↦ ⟨(k.val, 0), (YoungDiagram.mem_cells _).mpr <|
        mem_ofPartition_ones_three_iff.mpr ⟨val_lt_of_ofPartition k, rfl⟩⟩
      left_inv := fun c ↦ Subtype.ext <| Prod.ext rfl
        (mem_ofPartition_ones_three_iff.mp ((YoungDiagram.mem_cells c.val).mp c.property)).2.symm
      right_inv := fun _ ↦ Fin.ext rfl }
  row_strict' := fun hj hcell ↦ by
    have := (mem_ofPartition_ones_three_iff.mp hcell).2; omega
  col_strict' := fun hi _ ↦ hi

/-- `TauCeti.sytOnesThree` labels cell `(i, 0)` by `i`. -/
@[simp] theorem sytOnesThree_apply
    (c : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).cells) :
    (sytOnesThree c).val = c.val.1 := by rfl

private def mkSyt21 (v01 v10 : ℕ) (hv : (v01 = 1 ∧ v10 = 2) ∨ (v01 = 2 ∧ v10 = 1)) :
    StandardYoungTableau
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) where
  toTableau :=
    { toFun := fun ⟨⟨i, j⟩, hc⟩ ↦ ⟨if i = 0 then (if j = 0 then 0 else v01) else v10, by
        rw [YoungDiagram.card_ofPartition]
        rcases mem_ofPartition_singletonSecondRow_one_iff.mp
          ((YoungDiagram.mem_cells (i, j)).mp hc) with ⟨rfl, hj⟩ | ⟨rfl, rfl⟩
        · interval_cases j <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
      invFun := fun k ↦
        ⟨if k.val = 0 then (0, 0) else if k.val = v01 then (0, 1) else (1, 0), by
          rw [YoungDiagram.mem_cells, mem_ofPartition_singletonSecondRow_one_iff]
          have hk := val_lt_of_ofPartition k
          interval_cases k.val <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
      left_inv := fun ⟨⟨i, j⟩, hc⟩ ↦ Subtype.ext <| by
        rcases mem_ofPartition_singletonSecondRow_one_iff.mp
          ((YoungDiagram.mem_cells (i, j)).mp hc) with ⟨rfl, hj⟩ | ⟨rfl, rfl⟩
        · interval_cases j <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
      right_inv := fun k ↦ Fin.ext <| by
        have hk := val_lt_of_ofPartition k
        interval_cases h : k.val <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h] }
  row_strict' := fun {i j₁ j₂} hj hcell ↦ by
    rcases mem_ofPartition_singletonSecondRow_one_iff.mp hcell with
      ⟨rfl, hj₂⟩ | ⟨rfl, rfl⟩
    · have hj1 : j₁ = 0 := by omega
      have hj2 : j₂ = 1 := by omega
      subst hj1 hj2; rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (by decide : (0 : ℕ) < 1)
      · exact (by decide : (0 : ℕ) < 2)
    · omega
  col_strict' := fun {i₁ _ _} hi hcell ↦ by
    rcases mem_ofPartition_singletonSecondRow_one_iff.mp hcell with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
    · omega
    · have hi0 : i₁ = 0 := by omega
      subst hi0; rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (by decide : (0 : ℕ) < 2)
      · exact (by decide : (0 : ℕ) < 1)

/-- The first standard Young tableau of shape `(2, 1)`: row `0` is `(0, 1)`, row `1` is `(2)`. -/
def sytSingletonSecondRowOneFst :
    StandardYoungTableau (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) :=
  mkSyt21 1 2 (Or.inl ⟨rfl, rfl⟩)

/-- The second standard Young tableau of shape `(2, 1)`: row `0` is `(0, 2)`, row `1` is `(1)`. -/
def sytSingletonSecondRowOneSnd :
    StandardYoungTableau (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) :=
  mkSyt21 2 1 (Or.inr ⟨rfl, rfl⟩)

/-- The two explicit standard Young tableaux of shape `(2, 1)` are distinct. -/
theorem sytSingletonSecondRowOneFst_ne_snd :
    sytSingletonSecondRowOneFst ≠ sytSingletonSecondRowOneSnd := fun h ↦ by
  have hmem : ((0, 1) : ℕ × ℕ) ∈
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells :=
    (YoungDiagram.mem_cells _).mpr <|
      mem_ofPartition_singletonSecondRow_one_iff.mpr (Or.inl ⟨rfl, by decide⟩)
  have hv : (1 : ℕ) = 2 :=
    congrArg (fun T : StandardYoungTableau _ ↦ (T ⟨(0, 1), hmem⟩).val) h
  omega

/-- There is exactly one standard Young tableau of shape `(3)`. -/
@[simp] theorem standardCount_indiscrete_three :
    standardCount (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)) = 1 := by
  rw [← finrank_spechtModule, finrank_spechtModule_indiscrete]

/-- There is exactly one standard Young tableau of shape `(1, 1, 1)`. -/
@[simp] theorem standardCount_ones_three :
    standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)) = 1 := by
  rw [← finrank_spechtModule, finrank_spechtModule_ones]

/-- There are exactly two standard Young tableaux of shape `(2, 1)`. -/
@[simp] theorem standardCount_singletonSecondRow_one :
    standardCount (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) = 2 := by
  rw [← finrank_spechtModule, finrank_spechtModule_singletonSecondRow]

/-- Every standard Young tableau of shape `(2, 1)` is `sytSingletonSecondRowOneFst` or
`sytSingletonSecondRowOneSnd`. -/
theorem eq_sytSingletonSecondRowOneFst_or_snd
    (T : StandardYoungTableau
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))) :
    T = sytSingletonSecondRowOneFst ∨ T = sytSingletonSecondRowOneSnd := by
  classical
  let α := StandardYoungTableau
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))
  let s : Finset α := {sytSingletonSecondRowOneFst, sytSingletonSecondRowOneSnd}
  have hcard : s.card = Fintype.card α := by
    rw [Finset.card_pair sytSingletonSecondRowOneFst_ne_snd, ← standardCount_def,
      standardCount_singletonSecondRow_one]
  simpa [s] using (Finset.eq_univ_of_card s hcard ▸ Finset.mem_univ T : T ∈ s)

end ConcreteTableaux

/-! ### Explicit Central Specht Idempotents and Isotypic Decomposition for `S₃` -/

section Sym3CentralIdempotents

private theorem sum_perm_fin_three_eq_mul_cycle {M : Type*} [AddCommMonoid M]
    (f : Equiv.Perm (Fin 3) → M) :
    ∑ σ : Equiv.Perm (Fin 3), f σ =
      (f 1 + f (finRotate 3) + f (finRotate 3)⁻¹) +
        (f (Equiv.swap 0 1) + f (Equiv.swap 1 2) + f (Equiv.swap 0 2)) := by
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 0 2,
        finRotate 3, (finRotate 3)⁻¹} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

private theorem sign_perm_fin_three_values :
    Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 ∧
      Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 ∧
      Equiv.Perm.sign (finRotate 3) = 1 ∧ Equiv.Perm.sign (finRotate 3)⁻¹ = 1 := by
  decide

private theorem perm_fin_three_mul_table :
    Equiv.swap (0 : Fin 3) 2 * Equiv.swap 0 1 = finRotate 3 ∧
      Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 = (finRotate 3)⁻¹ ∧
      Equiv.swap (0 : Fin 3) 2 * (finRotate 3)⁻¹ = Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 1 * finRotate 3 = Equiv.swap 1 2 ∧
      Equiv.swap (0 : Fin 3) 1 * (finRotate 3)⁻¹ = Equiv.swap 0 2 := by
  decide

private theorem forall_perm_fin_three_of_swaps {P : Equiv.Perm (Fin 3) → Prop} (h1 : P 1)
    (h01 : P (Equiv.swap 0 1)) (h02 : P (Equiv.swap 0 2))
    (hmul : ∀ a b, P a → P b → P (a * b)) (g : Equiv.Perm (Fin 3)) : P g := by
  obtain ⟨hs02s01, hs01s02, _, hs01c, _⟩ := perm_fin_three_mul_table
  rcases Equiv.Perm.fin_three_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h1
  · exact h01
  · rw [← hs01c, ← hs02s01]; exact hmul _ _ h01 (hmul _ _ h02 h01)
  · exact h02
  · rw [← hs02s01]; exact hmul _ _ h02 h01
  · rw [← hs01s02]; exact hmul _ _ h01 h02

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Explicit formula for the trivial central Specht idempotent in $K[\mathfrak{S}_3]$:
$z_{(3)} = \frac{1}{6} \sum_{\sigma \in \mathfrak{S}_3} \sigma$. -/
theorem spechtCentralIdempotent_indiscrete_three :
    spechtCentralIdempotent K (Nat.Partition.indiscrete 3) =
      algebraMap ℚ K (1 / 6) •
        ∑ σ : Equiv.Perm (Fin 3), MonoidAlgebra.single σ (1 : K) := by
  rw [spechtCentralIdempotent_def,
    show (Module.finrank ℚ (spechtModule (R := ℚ) (Nat.Partition.indiscrete 3)) : ℚ) /
      ((3 : ℕ).factorial : ℚ) = 1 / 6 by rw [finrank_spechtModule_indiscrete]; norm_num]
  congr 1
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [spechtChar_indiscrete, Int.cast_one, one_smul]

/-- Explicit formula for the sign central Specht idempotent in $K[\mathfrak{S}_3]$:
$z_{(1, 1, 1)} = \frac{1}{6} \sum_{\sigma \in \mathfrak{S}_3} \mathrm{sgn}(\sigma)\, \sigma$. -/
theorem spechtCentralIdempotent_ones_three :
    spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3) =
      algebraMap ℚ K (1 / 6) • ∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : K) • MonoidAlgebra.single σ (1 : K) := by
  rw [spechtCentralIdempotent_def,
    show (Module.finrank ℚ (spechtModule (R := ℚ) (TauCeti.Nat.Partition.ones 3)) : ℚ) /
      ((3 : ℕ).factorial : ℚ) = 1 / 6 by rw [finrank_spechtModule_ones]; norm_num]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by rw [spechtChar_ones]

/-- The three central Specht idempotents of $\mathfrak{S}_3$ sum to $1$. -/
theorem sum_spechtCentralIdempotent_three :
    spechtCentralIdempotent K (Nat.Partition.indiscrete 3) +
      spechtCentralIdempotent K (TauCeti.Nat.Partition.singletonSecondRow 1) +
      spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3) = 1 := by
  have hne := partition_three_pairwise_ne
  let s : Finset (Nat.Partition 3) :=
    {Nat.Partition.indiscrete 3, TauCeti.Nat.Partition.singletonSecondRow 1,
      TauCeti.Nat.Partition.ones 3}
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases Nat.Partition.eq_three_cases μ with rfl | rfl | rfl <;> simp [s]
  have hsum := sum_spechtCentralIdempotent K 3
  rw [← huniv] at hsum; simpa [s, hne.1, hne.2.1, hne.2.2, add_assoc] using hsum

/-- Complement formula $z_{(2, 1)} = 1 - z_{(3)} - z_{(1, 1, 1)}$ in $K[\mathfrak{S}_3]$. -/
theorem spechtCentralIdempotent_singletonSecondRow_one_eq_one_sub :
    spechtCentralIdempotent K (TauCeti.Nat.Partition.singletonSecondRow 1) =
      1 - spechtCentralIdempotent K (Nat.Partition.indiscrete 3) -
        spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3) := by
  have h := sum_spechtCentralIdempotent_three K; abel_nf at h ⊢; rw [← h]; abel

/-- Explicit $3$-cycle formula $z_{(2, 1)} = 1 - \frac{1}{3}(1 + c + c^{-1})$ in
$K[\mathfrak{S}_3]$. -/
theorem spechtCentralIdempotent_singletonSecondRow_one_eq_cycle :
    spechtCentralIdempotent K (TauCeti.Nat.Partition.singletonSecondRow 1) =
      1 - algebraMap ℚ K (1 / 3) •
        (MonoidAlgebra.single (1 : Equiv.Perm (Fin 3)) (1 : K) +
          MonoidAlgebra.single (finRotate 3) (1 : K) +
          MonoidAlgebra.single (finRotate 3)⁻¹ (1 : K)) := by
  rw [spechtCentralIdempotent_singletonSecondRow_one_eq_one_sub,
    spechtCentralIdempotent_indiscrete_three, spechtCentralIdempotent_ones_three, sub_sub,
    ← smul_add]
  congr 1; rw [sum_perm_fin_three_eq_mul_cycle, sum_perm_fin_three_eq_mul_cycle]
  obtain ⟨hs1, hs01, hs12, hs02, hsc, hsc'⟩ := sign_perm_fin_three_values
  simp only [hs1, hs01, hs12, hs02, hsc, hsc', Units.val_one, Units.val_neg, Int.cast_one,
    Int.cast_neg, one_smul, neg_smul]
  set cyc : MonoidAlgebra K (Equiv.Perm (Fin 3)) :=
    MonoidAlgebra.single 1 1 + MonoidAlgebra.single (finRotate 3) 1 +
      MonoidAlgebra.single (finRotate 3)⁻¹ 1
  rw [show (cyc + (MonoidAlgebra.single (Equiv.swap 0 1) (1 : K) +
        MonoidAlgebra.single (Equiv.swap 1 2) 1 + MonoidAlgebra.single (Equiv.swap 0 2) 1)) +
      (cyc + (-MonoidAlgebra.single (Equiv.swap 0 1) (1 : K) +
        -MonoidAlgebra.single (Equiv.swap 1 2) 1 + -MonoidAlgebra.single (Equiv.swap 0 2) 1)) =
      algebraMap ℚ K 2 • cyc by rw [map_ofNat, two_smul]; abel, smul_smul, ← map_mul]
  norm_num

/-- The central Specht idempotents $z_\mu$ ($\mu \vdash n$) form a complete orthogonal family. -/
theorem completeOrthogonalIdempotents_spechtCentralIdempotent (n : ℕ) :
    CompleteOrthogonalIdempotents (spechtCentralIdempotent K (n := n)) where
  idem μ := isIdempotentElem_spechtCentralIdempotent K μ
  ortho _ _ hμν := by
    dsimp only; rw [spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_right hμν]
  complete := sum_spechtCentralIdempotent K n

end Sym3CentralIdempotents

/-! ### Canonical `S₃` Isotypic Subspaces and Internal Direct Sum Decomposition -/

section Sym3IsotypicBasic

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  (ρ : Representation K (Equiv.Perm (Fin 3)) V)

/-- The trivial isotypic subspace $\{v \in V \mid \forall \sigma,\, \rho(\sigma) v = v\}$. -/
def sym3TrivSubspace : Submodule K V where
  carrier := {v : V | ∀ σ : Equiv.Perm (Fin 3), ρ σ v = v}
  add_mem' ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' σ := map_zero (ρ σ)
  smul_mem' _ _ ha σ := by rw [map_smul, ha σ]

/-- Membership characterization for `TauCeti.sym3TrivSubspace`. -/
theorem mem_sym3TrivSubspace_iff {v : V} :
    v ∈ sym3TrivSubspace ρ ↔ ∀ σ : Equiv.Perm (Fin 3), ρ σ v = v := Iff.rfl

/-- `TauCeti.sym3TrivSubspace ρ` coincides with `ρ.invariants`. -/
theorem sym3TrivSubspace_eq_invariants : sym3TrivSubspace ρ = ρ.invariants := by ext v; rfl

/-- The sign isotypic subspace
$\{v \in V \mid \forall \sigma,\, \rho(\sigma) v = \mathrm{sgn}(\sigma) v\}$. -/
def sym3SignSubspace : Submodule K V where
  carrier := {v : V | ∀ σ : Equiv.Perm (Fin 3), ρ σ v = ((Equiv.Perm.sign σ : ℤ) : K) • v}
  add_mem' ha hb σ := by rw [map_add, ha σ, hb σ, smul_add]
  zero_mem' σ := by rw [map_zero, smul_zero]
  smul_mem' _ _ ha σ := by rw [map_smul, ha σ, smul_comm]

/-- Membership characterization for `TauCeti.sym3SignSubspace`. -/
theorem mem_sym3SignSubspace_iff {v : V} :
    v ∈ sym3SignSubspace ρ ↔
      ∀ σ : Equiv.Perm (Fin 3), ρ σ v = ((Equiv.Perm.sign σ : ℤ) : K) • v := Iff.rfl

/-- The canonical $(2, 1)$-multiplicity subspace: vectors negated by $(0\ 1)$ whose $3$-cycle
orbit sum vanishes. -/
def sym3StdFirstSubspace : Submodule K V where
  carrier := {v : V | ρ (Equiv.swap 0 1) v = -v ∧
    v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v = 0}
  add_mem' {a b} ha hb := ⟨by rw [map_add, ha.1, hb.1, neg_add], by
    rw [map_add, map_add, show a + b + (ρ (finRotate 3) a + ρ (finRotate 3) b) +
      (ρ (finRotate 3)⁻¹ a + ρ (finRotate 3)⁻¹ b) =
      (a + ρ (finRotate 3) a + ρ (finRotate 3)⁻¹ a) +
        (b + ρ (finRotate 3) b + ρ (finRotate 3)⁻¹ b) by abel, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨by rw [map_zero, neg_zero], by simp⟩
  smul_mem' _ _ hx := ⟨by rw [map_smul, hx.1, smul_neg], by
    rw [map_smul, map_smul, ← smul_add, ← smul_add, hx.2, smul_zero]⟩

/-- Membership characterization for `TauCeti.sym3StdFirstSubspace`. -/
theorem mem_sym3StdFirstSubspace_iff {v : V} :
    v ∈ sym3StdFirstSubspace ρ ↔
      ρ (Equiv.swap 0 1) v = -v ∧ v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v = 0 := Iff.rfl

private theorem cycle_sum_apply_swap_eq_zero {τ : Equiv.Perm (Fin 3)}
    (h1 : finRotate 3 * τ = τ * (finRotate 3)⁻¹)
    (h2 : (finRotate 3)⁻¹ * τ = τ * finRotate 3)
    {v : V} (hv : v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v = 0) :
    ρ τ v + ρ (finRotate 3) (ρ τ v) + ρ (finRotate 3)⁻¹ (ρ τ v) = 0 := by
  have ha : ρ (finRotate 3) (ρ τ v) = ρ τ (ρ (finRotate 3)⁻¹ v) := by
    rw [← mul_apply_eq_comp, ← map_mul, h1, map_mul, mul_apply_eq_comp]
  have hb : ρ (finRotate 3)⁻¹ (ρ τ v) = ρ τ (ρ (finRotate 3) v) := by
    rw [← mul_apply_eq_comp, ← map_mul, h2, map_mul, mul_apply_eq_comp]
  rw [ha, hb, ← map_add, ← map_add,
    show v + ρ (finRotate 3)⁻¹ v + ρ (finRotate 3) v = 0 by
      rw [add_assoc, add_comm (ρ (finRotate 3)⁻¹ v), ← add_assoc, hv], map_zero]

private theorem neg_swap02_mem_sym3StdSubspace {v : V}
    (hv : v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v = 0) :
    (-ρ (Equiv.swap 0 2) v) + ρ (finRotate 3) (-ρ (Equiv.swap 0 2) v) +
      ρ (finRotate 3)⁻¹ (-ρ (Equiv.swap 0 2) v) = 0 := by
  rw [map_neg, map_neg, ← neg_add, ← neg_add,
    cycle_sum_apply_swap_eq_zero ρ (by decide) (by decide) hv, neg_zero]

private theorem swap01_swap02_of_mem_sym3StdFirstSubspace {u : V}
    (hu : u ∈ sym3StdFirstSubspace ρ) :
    ρ (Equiv.swap 0 1) (ρ (Equiv.swap 0 2) u) = -u + ρ (Equiv.swap 0 2) u := by
  have hc : ρ (finRotate 3) u = -ρ (Equiv.swap 0 2) u := by
    rw [show ρ (finRotate 3) u = ρ (Equiv.swap 0 2) (ρ (Equiv.swap 0 1) u) by
      rw [← mul_apply_eq_comp, ← map_mul, perm_fin_three_mul_table.1], hu.1, map_neg]
  have hc' : ρ (finRotate 3)⁻¹ u = ρ (Equiv.swap 0 1) (ρ (Equiv.swap 0 2) u) := by
    rw [← mul_apply_eq_comp, ← map_mul, perm_fin_three_mul_table.2.1]
  have hsum := hu.2; rw [hc, hc'] at hsum; exact eq_of_sub_eq_zero (by rw [← hsum]; abel)

/-- For $P_1 \in \mathrm{sym3StdFirstSubspace}(\rho)$, setting $P_2 := -\rho((0\ 2)) P_1$ and
$P_3 := -\rho((0\ 1)) P_2$ yields $P_1 + P_2 + P_3 = 0$. -/
theorem sym3StdFirstSubspace_cycle_sum_eq_zero {P₁ : V}
    (hP₁ : P₁ ∈ sym3StdFirstSubspace ρ) :
    P₁ + (-ρ (Equiv.swap 0 2) P₁) +
      (-ρ (Equiv.swap 0 1) (-ρ (Equiv.swap 0 2) P₁)) = 0 := by
  rw [map_neg, neg_neg, swap01_swap02_of_mem_sym3StdFirstSubspace ρ hP₁]; abel

private theorem span_pair_apply_mem {P₁ : V} (hP₁ : P₁ ∈ sym3StdFirstSubspace ρ)
    (g : Equiv.Perm (Fin 3)) {v : V}
    (hv : v ∈ Submodule.span K ({P₁, -ρ (Equiv.swap 0 2) P₁} : Set V)) :
    ρ g v ∈ Submodule.span K ({P₁, -ρ (Equiv.swap 0 2) P₁} : Set V) := by
  set P₂ : V := -ρ (Equiv.swap 0 2) P₁; set S := Submodule.span K ({P₁, P₂} : Set V)
  have hP₁S : P₁ ∈ S := Submodule.subset_span (by simp)
  have hP₂S : P₂ ∈ S := Submodule.subset_span (by simp)
  have hs02_P₂ : ρ (Equiv.swap 0 2) P₂ = -P₁ := by
    simp only [P₂, map_neg]
    rw [← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one, one_apply_eq_self]
  have hs01_P₂ : ρ (Equiv.swap 0 1) P₂ = P₁ + P₂ := by
    simp only [P₂, map_neg, swap01_swap02_of_mem_sym3StdFirstSubspace ρ hP₁]; abel
  have hgen :
      ∀ τ, (τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2) → ∀ x ∈ S, ρ τ x ∈ S :=
    fun τ hτ x hx ↦ Submodule.span_induction (fun y hy ↦ by
      rcases Set.mem_insert_iff.mp hy with rfl | hy2
      · rcases hτ with rfl | rfl
        · rw [hP₁.1]; exact S.neg_mem hP₁S
        · rw [show ρ (Equiv.swap 0 2) y = -P₂ by simp [P₂]]; exact S.neg_mem hP₂S
      · rcases Set.mem_singleton_iff.mp hy2 with rfl
        rcases hτ with rfl | rfl
        · rw [hs01_P₂]; exact S.add_mem hP₁S hP₂S
        · rw [hs02_P₂]; exact S.neg_mem hP₁S)
      (by rw [map_zero]; exact S.zero_mem)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact S.add_mem ha hb)
      (fun c _ _ ha ↦ by rw [map_smul]; exact S.smul_mem c ha) hx
  exact forall_perm_fin_three_of_swaps (P := fun g ↦ ∀ x ∈ S, ρ g x ∈ S)
    (fun _ hx ↦ by simpa using hx) (hgen _ (Or.inl rfl)) (hgen _ (Or.inr rfl))
    (fun a b ha hb x hx ↦ by rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb _ hx)) g v hv

/-- The $\mathfrak{S}_3$-subrepresentation spanned by $P_1$ and $-\rho((0\ 2)) P_1$. -/
def sym3StdSpanSubrepresentation {P₁ : V} (hP₁ : P₁ ∈ sym3StdFirstSubspace ρ) :
    Subrepresentation ρ where
  toSubmodule := Submodule.span K ({P₁, -ρ (Equiv.swap 0 2) P₁} : Set V)
  apply_mem_toSubmodule g _ hv := span_pair_apply_mem ρ hP₁ g hv

/-- Underlying submodule of `TauCeti.sym3StdSpanSubrepresentation`. -/
@[simp] theorem toSubmodule_sym3StdSpanSubrepresentation {P₁ : V}
    (hP₁ : P₁ ∈ sym3StdFirstSubspace ρ) :
    (sym3StdSpanSubrepresentation ρ hP₁).toSubmodule =
      Submodule.span K ({P₁, -ρ (Equiv.swap 0 2) P₁} : Set V) := (rfl)

end Sym3IsotypicBasic

section Sym3Isotypic

variable {K V : Type*} [CommRing K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
  (ρ : Representation K (Equiv.Perm (Fin 3)) V)

/-- The standard $(2, 1)$-isotypic subspace, defined as the range of $z_{(2, 1)}$. -/
noncomputable def sym3StdSubspace : Submodule K V :=
  LinearMap.range (ρ.asAlgebraHom (spechtCentralIdempotent K
    (TauCeti.Nat.Partition.singletonSecondRow 1)))

/-- Definitional unfolding of `TauCeti.sym3StdSubspace`. -/
theorem sym3StdSubspace_def :
    sym3StdSubspace ρ =
      LinearMap.range (ρ.asAlgebraHom (spechtCentralIdempotent K
        (TauCeti.Nat.Partition.singletonSecondRow 1))) := (rfl)

private theorem asAlgebraHom_indiscrete_three_apply (v : V) :
    ρ.asAlgebraHom (spechtCentralIdempotent K (Nat.Partition.indiscrete 3)) v =
      algebraMap ℚ K (1 / 6) • ∑ σ : Equiv.Perm (Fin 3), ρ σ v := by
  rw [spechtCentralIdempotent_indiscrete_three, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by rw [Representation.asAlgebraHom_single_one]

private theorem asAlgebraHom_ones_three_apply (v : V) :
    ρ.asAlgebraHom (spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3)) v =
      algebraMap ℚ K (1 / 6) •
        ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : K) • ρ σ v := by
  rw [spechtCentralIdempotent_ones_three, map_smul, map_sum, LinearMap.smul_apply,
    LinearMap.sum_apply]
  congr 1; exact Finset.sum_congr rfl fun σ _ ↦ by
    rw [map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one]

private theorem asAlgebraHom_singletonSecondRow_one_apply (v : V) :
    ρ.asAlgebraHom (spechtCentralIdempotent K (TauCeti.Nat.Partition.singletonSecondRow 1)) v =
      v - algebraMap ℚ K (1 / 3) • (v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v) := by
  rw [spechtCentralIdempotent_singletonSecondRow_one_eq_cycle, map_sub, map_one, map_smul,
    map_add, map_add, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.add_apply, Representation.asAlgebraHom_single_one,
    Representation.asAlgebraHom_single_one, Representation.asAlgebraHom_single_one, map_one,
    one_apply_eq_self]

/-- `sym3TrivSubspace ρ` is the range of the trivial central Specht idempotent $z_{(3)}$. -/
theorem sym3TrivSubspace_eq_range :
    sym3TrivSubspace ρ =
      LinearMap.range
        (ρ.asAlgebraHom (spechtCentralIdempotent K (Nat.Partition.indiscrete 3))) := by
  have hidem :=
    (isIdempotentElem_spechtCentralIdempotent K (Nat.Partition.indiscrete 3)).map ρ.asAlgebraHom
  ext v; rw [mem_sym3TrivSubspace_iff, LinearMap.IsIdempotentElem.mem_range_iff hidem]
  refine ⟨fun hv ↦ ?_, fun hv σ ↦ ?_⟩
  · rw [asAlgebraHom_indiscrete_three_apply]; simp_rw [hv]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    change algebraMap ℚ K (1 / 6) • ((6 : ℕ) • v) = v
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, ← map_natCast (algebraMap ℚ K) 6, ← map_mul]
    norm_num
  · rw [← hv]
    have hmul : MonoidAlgebra.single σ (1 : K) *
        spechtCentralIdempotent K (Nat.Partition.indiscrete 3) =
        spechtCentralIdempotent K (Nat.Partition.indiscrete 3) := by
      rw [spechtCentralIdempotent_indiscrete_three, mul_smul_comm, Finset.mul_sum]; congr 1
      exact (Finset.sum_congr rfl fun τ _ ↦ by
          rw [MonoidAlgebra.single_mul_single, one_mul]; rfl).trans
        (Equiv.sum_comp (Equiv.mulLeft σ) (fun g ↦ MonoidAlgebra.single g (1 : K)))
    simpa only [map_mul, mul_apply_eq_comp, Representation.asAlgebraHom_single_one] using
      congrArg (fun x ↦ ρ.asAlgebraHom x v) hmul

/-- `sym3SignSubspace ρ` is the range of the sign central Specht idempotent $z_{(1, 1, 1)}$. -/
theorem sym3SignSubspace_eq_range :
    sym3SignSubspace ρ =
      LinearMap.range (ρ.asAlgebraHom (spechtCentralIdempotent K
        (TauCeti.Nat.Partition.ones 3))) := by
  have hidem :=
    (isIdempotentElem_spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3)).map ρ.asAlgebraHom
  ext v; rw [mem_sym3SignSubspace_iff, LinearMap.IsIdempotentElem.mem_range_iff hidem]
  refine ⟨fun hv ↦ ?_, fun hv σ ↦ ?_⟩
  · rw [asAlgebraHom_ones_three_apply]
    simp_rw [hv, smul_smul, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one, one_smul]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    change algebraMap ℚ K (1 / 6) • ((6 : ℕ) • v) = v
    rw [← Nat.cast_smul_eq_nsmul K, smul_smul, ← map_natCast (algebraMap ℚ K) 6, ← map_mul]
    norm_num
  · rw [← hv]
    have hmul : MonoidAlgebra.single σ (1 : K) *
        spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3) =
        ((Equiv.Perm.sign σ : ℤ) : K) •
          spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3) := by
      rw [spechtCentralIdempotent_ones_three, mul_smul_comm, smul_comm, Finset.mul_sum]; congr 1
      rw [Finset.smul_sum]
      refine (Finset.sum_congr rfl fun τ _ ↦ ?_).trans
        (Equiv.sum_comp (Equiv.mulLeft σ) (fun g ↦ ((Equiv.Perm.sign σ : ℤ) : K) •
          (((Equiv.Perm.sign g : ℤ) : K) • MonoidAlgebra.single g (1 : K))))
      rw [mul_smul_comm, MonoidAlgebra.single_mul_single, one_mul]
      change ((Equiv.Perm.sign τ : ℤ) : K) • MonoidAlgebra.single (σ * τ) (1 : K) =
        ((Equiv.Perm.sign σ : ℤ) : K) •
          (((Equiv.Perm.sign (σ * τ) : ℤ) : K) • MonoidAlgebra.single (σ * τ) (1 : K))
      rw [smul_smul, map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, ← Int.cast_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
    simpa only [map_mul, map_smul, mul_apply_eq_comp, LinearMap.smul_apply,
      Representation.asAlgebraHom_single_one] using congrArg (fun x ↦ ρ.asAlgebraHom x v) hmul

/-- A vector lies in `sym3StdSubspace ρ` iff $v + \rho(c) v + \rho(c^{-1}) v = 0$. -/
theorem mem_sym3StdSubspace_iff_sum_cycle_eq_zero {v : V} :
    v ∈ sym3StdSubspace ρ ↔ v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v = 0 := by
  have hidem := (isIdempotentElem_spechtCentralIdempotent K
    (TauCeti.Nat.Partition.singletonSecondRow 1)).map ρ.asAlgebraHom
  rw [sym3StdSubspace_def, LinearMap.IsIdempotentElem.mem_range_iff hidem,
    asAlgebraHom_singletonSecondRow_one_apply, sub_eq_self]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, smul_zero]⟩
  have h3 := congrArg (fun x ↦ algebraMap ℚ K 3 • x) h
  rw [smul_zero, smul_smul, ← map_mul] at h3; simpa using h3

/-- A vector lies in `sym3StdSubspace ρ` iff both its symmetrization and antisymmetrization
over $\mathfrak{S}_3$ vanish. -/
theorem mem_sym3StdSubspace_iff_sums_eq_zero {v : V} :
    v ∈ sym3StdSubspace ρ ↔
      (∑ σ : Equiv.Perm (Fin 3), ρ σ v = 0) ∧
        (∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : K) • ρ σ v = 0) := by
  have hidem := (isIdempotentElem_spechtCentralIdempotent K
    (TauCeti.Nat.Partition.singletonSecondRow 1)).map ρ.asAlgebraHom
  rw [sym3StdSubspace_def, LinearMap.IsIdempotentElem.mem_range_iff hidem]
  refine ⟨fun hv ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hzero : ∀ μ : Nat.Partition 3, μ ≠ TauCeti.Nat.Partition.singletonSecondRow 1 →
        ρ.asAlgebraHom (spechtCentralIdempotent K μ) v = 0 := fun μ hne ↦ by
      rw [← hv, ← mul_apply_eq_comp, ← map_mul,
        spechtCentralIdempotent_mul_spechtCentralIdempotent, ite_eq_right hne, map_zero,
        LinearMap.zero_apply]
    have htriv := hzero (Nat.Partition.indiscrete 3) partition_three_pairwise_ne.1
    have hsign := hzero (TauCeti.Nat.Partition.ones 3) partition_three_pairwise_ne.2.2.symm
    rw [asAlgebraHom_indiscrete_three_apply] at htriv; rw [asAlgebraHom_ones_three_apply] at hsign
    refine ⟨?_, ?_⟩ <;> [have h6 := congrArg (fun x ↦ algebraMap ℚ K 6 • x) htriv;
      have h6 := congrArg (fun x ↦ algebraMap ℚ K 6 • x) hsign] <;>
      (rw [smul_zero, smul_smul, ← map_mul] at h6; simpa using h6)
  · rw [spechtCentralIdempotent_singletonSecondRow_one_eq_one_sub, map_sub, map_sub, map_one,
      LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self,
      asAlgebraHom_indiscrete_three_apply, asAlgebraHom_ones_three_apply, h1, h2, smul_zero,
      sub_zero, sub_zero]

/-- Any $\mathfrak{S}_3$-representation over a commutative $\mathbb{Q}$-algebra decomposes as the
internal direct sum of its trivial, sign, and standard isotypic subspaces. -/
theorem isInternal_sym3IsotypicSubspaces :
    DirectSum.IsInternal ![sym3TrivSubspace ρ, sym3SignSubspace ρ, sym3StdSubspace ρ] := by
  let e : Fin 3 → Module.End K V :=
    ![ρ.asAlgebraHom (spechtCentralIdempotent K (Nat.Partition.indiscrete 3)),
      ρ.asAlgebraHom (spechtCentralIdempotent K (TauCeti.Nat.Partition.ones 3)),
      ρ.asAlgebraHom (spechtCentralIdempotent K (TauCeti.Nat.Partition.singletonSecondRow 1))]
  have hne := partition_three_pairwise_ne
  have he : CompleteOrthogonalIdempotents e :=
    { idem := fun i ↦ by
        fin_cases i <;> exact (isIdempotentElem_spechtCentralIdempotent K _).map ρ.asAlgebraHom
      ortho := fun {i j} hij ↦ by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | simp [e, ← map_mul, spechtCentralIdempotent_mul_spechtCentralIdempotent,
              hne.1, hne.2.1, hne.2.2, hne.1.symm, hne.2.1.symm, hne.2.2.symm]
      complete := by
        rw [Fin.sum_univ_three]; dsimp [e]
        rw [← map_add, ← map_add, add_right_comm, sum_spechtCentralIdempotent_three, map_one] }
  have hsub : (fun i : Fin 3 ↦ e i • (⊤ : Submodule K V)) =
      ![sym3TrivSubspace ρ, sym3SignSubspace ρ, sym3StdSubspace ρ] := by
    funext i; fin_cases i <;> rw [Submodule.pointwise_smul_def, Submodule.map_top]
    · exact (sym3TrivSubspace_eq_range ρ).symm
    · exact (sym3SignSubspace_eq_range ρ).symm
    · exact (sym3StdSubspace_def ρ).symm
  rw [← hsub]; exact isInternal_smul_top (S := K) (M := V) he

/-- Dimension formula for the $\mathfrak{S}_3$-isotypic decomposition over a characteristic-zero
field. -/
theorem finrank_eq_sum_sym3IsotypicSubspaces {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (σ : Representation F (Equiv.Perm (Fin 3)) W) :
    Module.finrank F W =
      Module.finrank F (sym3TrivSubspace σ) + Module.finrank F (sym3SignSubspace σ) +
        Module.finrank F (sym3StdSubspace σ) := by
  have h := finrank_eq_sum_finrank_of_isInternal (isInternal_sym3IsotypicSubspaces σ)
  rwa [Fin.sum_univ_three] at h

/-! ### The `(2, 1)` Multiplicity Space, Doubling Isomorphism, and Irreducible Span -/

/-- The multiplicity subspace `sym3StdFirstSubspace ρ` is contained in `sym3StdSubspace ρ`. -/
theorem sym3StdFirstSubspace_le_sym3StdSubspace :
    sym3StdFirstSubspace ρ ≤ sym3StdSubspace ρ := fun _ hv ↦
  (mem_sym3StdSubspace_iff_sum_cycle_eq_zero ρ).mpr hv.2

private theorem antiSwap01_mem_sym3StdFirstSubspace {v : V}
    (hv : v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v = 0) :
    algebraMap ℚ K (1 / 2) • (v - ρ (Equiv.swap 0 1) v) ∈ sym3StdFirstSubspace ρ := by
  have hs01_sq : ρ (Equiv.swap 0 1) (ρ (Equiv.swap 0 1) v) = v := by
    rw [← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one, one_apply_eq_self]
  have hcyc := cycle_sum_apply_swap_eq_zero ρ (τ := Equiv.swap 0 1) (by decide) (by decide) hv
  refine (sym3StdFirstSubspace ρ).smul_mem _ ⟨by rw [map_sub, hs01_sq, neg_sub], ?_⟩
  rw [map_sub, map_sub,
    show (v - ρ (Equiv.swap 0 1) v) +
          (ρ (finRotate 3) v - ρ (finRotate 3) (ρ (Equiv.swap 0 1) v)) +
        (ρ (finRotate 3)⁻¹ v - ρ (finRotate 3)⁻¹ (ρ (Equiv.swap 0 1) v)) =
      (v + ρ (finRotate 3) v + ρ (finRotate 3)⁻¹ v) -
        (ρ (Equiv.swap 0 1) v + ρ (finRotate 3) (ρ (Equiv.swap 0 1) v) +
          ρ (finRotate 3)⁻¹ (ρ (Equiv.swap 0 1) v)) by abel, hv, hcyc, sub_zero]

private lemma antiSwap01_sub_swap02_apply {u w : V}
    (hu : u ∈ sym3StdFirstSubspace ρ) (hw : w ∈ sym3StdFirstSubspace ρ) :
    algebraMap ℚ K (1 / 2) •
      ((u - ρ (Equiv.swap 0 2) w) - ρ (Equiv.swap 0 1) (u - ρ (Equiv.swap 0 2) w)) =
      u - algebraMap ℚ K (1 / 2) • w := by
  rw [map_sub, hu.1, swap01_swap02_of_mem_sym3StdFirstSubspace ρ hw,
    show (u - ρ (Equiv.swap 0 2) w) - (-u - (-w + ρ (Equiv.swap 0 2) w)) =
      algebraMap ℚ K 2 • u - w by rw [map_ofNat, two_smul]; abel,
    smul_sub, smul_smul, ← map_mul]
  norm_num

private lemma four_thirds_two_thirds_cancel (a b : V) :
    algebraMap ℚ K (4 / 3) • (a - algebraMap ℚ K (1 / 2) • b) +
      algebraMap ℚ K (2 / 3) • (b - algebraMap ℚ K (1 / 2) • a) = a := by
  rw [smul_sub, smul_sub, smul_smul, smul_smul, ← map_mul, ← map_mul,
    show (algebraMap ℚ K (4 / 3) • a - algebraMap ℚ K (4 / 3 * (1 / 2)) • b) +
        (algebraMap ℚ K (2 / 3) • b - algebraMap ℚ K (2 / 3 * (1 / 2)) • a) =
      (algebraMap ℚ K (4 / 3) - algebraMap ℚ K (2 / 3 * (1 / 2))) • a +
        (algebraMap ℚ K (2 / 3) - algebraMap ℚ K (4 / 3 * (1 / 2))) • b by
      rw [sub_smul, sub_smul]; abel, ← map_sub, ← map_sub]
  norm_num

/-- Explicit doubling isomorphism identifying `sym3StdSubspace ρ` with
`sym3StdFirstSubspace ρ × sym3StdFirstSubspace ρ`, with inverse
$(u, w) \mapsto u - \rho((0\ 2)) w$. -/
noncomputable def sym3StdDoublingEquiv :
    sym3StdSubspace ρ ≃ₗ[K] sym3StdFirstSubspace ρ × sym3StdFirstSubspace ρ := by
  let pMinus : sym3StdSubspace ρ →ₗ[K] sym3StdFirstSubspace ρ :=
    { toFun := fun v ↦ ⟨algebraMap ℚ K (1 / 2) • (v.val - ρ (Equiv.swap 0 1) v.val),
        antiSwap01_mem_sym3StdFirstSubspace ρ
          ((mem_sym3StdSubspace_iff_sum_cycle_eq_zero ρ).mp v.property)⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Submodule.coe_add, map_add]; rw [← smul_add]; congr 1; abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [SetLike.val_smul, map_smul, RingHom.id_apply]; rw [← smul_sub, smul_comm] }
  let negS02 : sym3StdSubspace ρ →ₗ[K] sym3StdSubspace ρ :=
    { toFun := fun v ↦ ⟨-ρ (Equiv.swap 0 2) v.val,
        (mem_sym3StdSubspace_iff_sum_cycle_eq_zero ρ).mpr
          (neg_swap02_mem_sym3StdSubspace ρ
            ((mem_sym3StdSubspace_iff_sum_cycle_eq_zero ρ).mp v.property))⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by simp only [Submodule.coe_add, map_add]; abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by simp [smul_neg] }
  let fwd := LinearMap.prod
    (algebraMap ℚ K (4 / 3) • pMinus + algebraMap ℚ K (2 / 3) • (pMinus.comp negS02))
    (algebraMap ℚ K (2 / 3) • pMinus + algebraMap ℚ K (4 / 3) • (pMinus.comp negS02))
  let bwd : sym3StdFirstSubspace ρ × sym3StdFirstSubspace ρ →ₗ[K] sym3StdSubspace ρ :=
    { toFun := fun uw ↦ ⟨uw.1.val - ρ (Equiv.swap 0 2) uw.2.val, by
        rw [mem_sym3StdSubspace_iff_sum_cycle_eq_zero, sub_eq_add_neg, map_add, map_add,
          show uw.1.val + -ρ (Equiv.swap 0 2) uw.2.val +
              (ρ (finRotate 3) uw.1.val + ρ (finRotate 3) (-ρ (Equiv.swap 0 2) uw.2.val)) +
              (ρ (finRotate 3)⁻¹ uw.1.val + ρ (finRotate 3)⁻¹ (-ρ (Equiv.swap 0 2) uw.2.val)) =
            (uw.1.val + ρ (finRotate 3) uw.1.val + ρ (finRotate 3)⁻¹ uw.1.val) +
              ((-ρ (Equiv.swap 0 2) uw.2.val) + ρ (finRotate 3) (-ρ (Equiv.swap 0 2) uw.2.val) +
                ρ (finRotate 3)⁻¹ (-ρ (Equiv.swap 0 2) uw.2.val)) by abel,
          uw.1.property.2, neg_swap02_mem_sym3StdSubspace ρ uw.2.property.2, add_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, map_smul, RingHom.id_apply,
          smul_sub] }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun ⟨u, w⟩ ↦ ?_)
    (LinearMap.ext fun v ↦ Subtype.ext ?_)
  · have hp1 : (pMinus (bwd (u, w))).val = u.val - algebraMap ℚ K (1 / 2) • w.val :=
      antiSwap01_sub_swap02_apply ρ u.property w.property
    have hp2 : (pMinus (negS02 (bwd (u, w)))).val = w.val - algebraMap ℚ K (1 / 2) • u.val := by
      have hval : (negS02 (bwd (u, w))).val = w.val - ρ (Equiv.swap 0 2) u.val := by
        change -ρ (Equiv.swap 0 2) (u.val - ρ (Equiv.swap 0 2) w.val) = _
        rw [map_sub, ← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one,
          one_apply_eq_self, neg_sub]
      change algebraMap ℚ K (1 / 2) •
        ((negS02 (bwd (u, w))).val - ρ (Equiv.swap 0 1) (negS02 (bwd (u, w))).val) = _
      rw [hval]; exact antiSwap01_sub_swap02_apply ρ w.property u.property
    apply Prod.ext <;> apply Subtype.ext
    · change (algebraMap ℚ K (4 / 3) • pMinus (bwd (u, w)) +
        algebraMap ℚ K (2 / 3) • pMinus (negS02 (bwd (u, w)))).val = u.val
      rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, hp1, hp2]
      exact four_thirds_two_thirds_cancel (K := K) u.val w.val
    · change (algebraMap ℚ K (2 / 3) • pMinus (bwd (u, w)) +
        algebraMap ℚ K (4 / 3) • pMinus (negS02 (bwd (u, w)))).val = w.val
      rw [Submodule.coe_add, SetLike.val_smul, SetLike.val_smul, hp1, hp2, add_comm]
      exact four_thirds_two_thirds_cancel (K := K) w.val u.val
  · have hv := (mem_sym3StdSubspace_iff_sum_cycle_eq_zero ρ).mp v.property
    obtain ⟨hs02s01, hs01s02, hs02c', hs01c, hs01c'⟩ := perm_fin_three_mul_table
    have hs02_sq : ρ (Equiv.swap 0 2) (ρ (Equiv.swap 0 2) v.val) = v.val := by
      rw [← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self, map_one, one_apply_eq_self]
    have h0201 : ρ (Equiv.swap 0 2) (ρ (Equiv.swap 0 1) v.val) = ρ (finRotate 3) v.val := by
      rw [← mul_apply_eq_comp, ← map_mul, hs02s01]
    have h0102 : ρ (Equiv.swap 0 1) (ρ (Equiv.swap 0 2) v.val) = ρ (finRotate 3)⁻¹ v.val := by
      rw [← mul_apply_eq_comp, ← map_mul, hs01s02]
    have h02c' : ρ (Equiv.swap 0 2) (ρ (finRotate 3)⁻¹ v.val) = ρ (Equiv.swap 1 2) v.val := by
      rw [← mul_apply_eq_comp, ← map_mul, hs02c']
    have hs01_sum :
        ρ (Equiv.swap 0 1) v.val + ρ (Equiv.swap 1 2) v.val + ρ (Equiv.swap 0 2) v.val = 0 := by
      have h := congrArg (ρ (Equiv.swap 0 1)) hv
      rwa [map_add, map_add, map_zero, ← mul_apply_eq_comp, ← map_mul, hs01c,
        ← mul_apply_eq_comp, ← map_mul, hs01c'] at h
    change (algebraMap ℚ K (4 / 3) •
          (algebraMap ℚ K (1 / 2) • (v.val - ρ (Equiv.swap 0 1) v.val)) +
        algebraMap ℚ K (2 / 3) • (algebraMap ℚ K (1 / 2) •
          (-ρ (Equiv.swap 0 2) v.val - ρ (Equiv.swap 0 1) (-ρ (Equiv.swap 0 2) v.val)))) -
      ρ (Equiv.swap 0 2)
        (algebraMap ℚ K (2 / 3) •
            (algebraMap ℚ K (1 / 2) • (v.val - ρ (Equiv.swap 0 1) v.val)) +
        algebraMap ℚ K (4 / 3) • (algebraMap ℚ K (1 / 2) •
          (-ρ (Equiv.swap 0 2) v.val - ρ (Equiv.swap 0 1) (-ρ (Equiv.swap 0 2) v.val)))) = v.val
    simp only [smul_smul, ← map_mul, map_add, map_smul, map_sub, map_neg, hs02_sq, h0201, h0102,
      h02c']
    rw [show algebraMap ℚ K (4 / 3 * (1 / 2)) =
          algebraMap ℚ K (1 / 3) + algebraMap ℚ K (1 / 3) by
        rw [← map_add]; norm_num,
      show algebraMap ℚ K (2 / 3 * (1 / 2)) = algebraMap ℚ K (1 / 3) by norm_num]
    set t : K := algebraMap ℚ K (1 / 3)
    rw [show ((t + t) • (v.val - ρ (Equiv.swap 0 1) v.val) +
          t • (-ρ (Equiv.swap 0 2) v.val - -ρ (finRotate 3)⁻¹ v.val)) -
        (t • (ρ (Equiv.swap 0 2) v.val - ρ (finRotate 3) v.val) +
          (t + t) • (-v.val - -ρ (Equiv.swap 1 2) v.val)) =
        t • (algebraMap ℚ K 3 • v.val) +
            t • (v.val + ρ (finRotate 3) v.val + ρ (finRotate 3)⁻¹ v.val) -
          (t + t) •
            (ρ (Equiv.swap 0 1) v.val + ρ (Equiv.swap 1 2) v.val + ρ (Equiv.swap 0 2) v.val) by
          rw [map_ofNat, show (3 : K) = 1 + 1 + 1 by norm_num]
          simp only [add_smul, smul_sub, smul_neg, sub_neg_eq_add, smul_add, one_smul]; abel,
      hv, hs01_sum, smul_zero, smul_zero, add_zero, sub_zero, smul_smul, ← map_mul]
    norm_num

/-- Inverse of `sym3StdDoublingEquiv`: `(u, w) ↦ u - ρ (Equiv.swap 0 2) w`. -/
@[simp] theorem coe_sym3StdDoublingEquiv_symm_apply
    (uw : sym3StdFirstSubspace ρ × sym3StdFirstSubspace ρ) :
    ((sym3StdDoublingEquiv ρ).symm uw : V) = uw.1.val - ρ (Equiv.swap 0 2) uw.2.val := (rfl)

/-- Dimension doubling:
`finrank F (sym3StdSubspace σ) = 2 * finrank F (sym3StdFirstSubspace σ)`. -/
theorem finrank_sym3StdSubspace {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (σ : Representation F (Equiv.Perm (Fin 3)) W) :
    Module.finrank F (sym3StdSubspace σ) = 2 * Module.finrank F (sym3StdFirstSubspace σ) := by
  rw [(sym3StdDoublingEquiv σ).finrank_eq, Module.finrank_prod, two_mul]

/-- Total dimension identity $\dim W = m_{(3)} + m_{(1^3)} + 2 m_{(2, 1)}$. -/
theorem two_mul_finrank_sym3StdFirstSubspace_eq {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (σ : Representation F (Equiv.Perm (Fin 3)) W) :
    Module.finrank F W =
      Module.finrank F (sym3TrivSubspace σ) + Module.finrank F (sym3SignSubspace σ) +
        2 * Module.finrank F (sym3StdFirstSubspace σ) := by
  rw [finrank_eq_sum_sym3IsotypicSubspaces σ, finrank_sym3StdSubspace σ]

/-- Any nonzero $P_1 \in \mathrm{sym3StdFirstSubspace}(\sigma)$ yields a linearly independent pair
`(P₁, -σ (Equiv.swap 0 2) P₁)`. -/
theorem linearIndependent_sym3StdFirstSubspace_pair {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    LinearIndependent F ![P₁, -σ (Equiv.swap 0 2) P₁] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg; dsimp at hg
  let u₁ : sym3StdFirstSubspace σ := ⟨P₁, hP₁⟩
  have hpair :
      (g 0 • u₁, g 1 • u₁) = (0 : sym3StdFirstSubspace σ × sym3StdFirstSubspace σ) :=
    (sym3StdDoublingEquiv σ).symm.injective (Subtype.ext (by
      rw [coe_sym3StdDoublingEquiv_symm_apply]; simpa [u₁, smul_neg, sub_eq_add_neg] using hg))
  fin_cases i
  · exact (smul_eq_zero.mp (congrArg (fun p : sym3StdFirstSubspace σ × _ ↦ p.1.val) hpair)
      : g 0 = 0 ∨ P₁ = 0).resolve_right hne
  · exact (smul_eq_zero.mp (congrArg (fun p : sym3StdFirstSubspace σ × _ ↦ p.2.val) hpair)
      : g 1 = 0 ∨ P₁ = 0).resolve_right hne

private noncomputable def stdFinThreeBasis (F : Type*) [Field F] :
    Module.Basis (Fin 2) F
      (augmentationSubrepresentation F (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule := by
  let e₀₁ : (augmentationSubrepresentation F (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
    ⟨MonoidAlgebra.single (0 : Fin 3) (1 : F) - MonoidAlgebra.single 1 1,
      single_sub_single_mem_augmentationSubrepresentation 0 1⟩
  let e₁₂ : (augmentationSubrepresentation F (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
    ⟨MonoidAlgebra.single (1 : Fin 3) (1 : F) - MonoidAlgebra.single 2 1,
      single_sub_single_mem_augmentationSubrepresentation 1 2⟩
  refine Module.Basis.mk (v := ![e₀₁, e₁₂])
    (Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_) fun v _ ↦ ?_
  · rw [Fin.sum_univ_two] at hc
    have h0 := congrArg (fun w : (augmentationSubrepresentation F _ _).toSubmodule ↦
      (w : MonoidAlgebra F (Fin 3)).coeff (0 : Fin 3)) hc
    have h2 := congrArg (fun w : (augmentationSubrepresentation F _ _).toSubmodule ↦
      (w : MonoidAlgebra F (Fin 3)).coeff (2 : Fin 3)) hc
    simp [e₀₁, e₁₂] at h0 h2; fin_cases i <;> assumption
  · have hsum : (v : MonoidAlgebra F (Fin 3)).coeff 0 + (v : MonoidAlgebra F (Fin 3)).coeff 1 +
        (v : MonoidAlgebra F (Fin 3)).coeff 2 = 0 := by
      have hv := mem_augmentationSubrepresentation_iff.mp v.property
      rw [Module.Basis.coe_sumCoords] at hv; dsimp only at hv
      rw [MonoidAlgebra.basis_repr, Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        Fin.sum_univ_three] at hv
      simpa using hv
    have hv_eq : v = (v : MonoidAlgebra F (Fin 3)).coeff 0 • e₀₁ +
        (-((v : MonoidAlgebra F (Fin 3)).coeff 2)) • e₁₂ := by
      apply Subtype.ext; apply MonoidAlgebra.coeff_injective; ext k
      fin_cases k <;> simp [e₀₁, e₁₂]; linear_combination hsum
    rw [hv_eq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

private noncomputable def sym3StdSpanBasis {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    Module.Basis (Fin 2) F (sym3StdSpanSubrepresentation σ hP₁).toSubmodule :=
  (Module.Basis.span (linearIndependent_sym3StdFirstSubspace_pair σ hP₁ hne)).map
    (LinearEquiv.ofEq _ _ (by
      rw [toSubmodule_sym3StdSpanSubrepresentation]; congr 1; ext x
      simp [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm]))

/-- Explicit equivalence between `sym3StdSpanSubrepresentation σ hP₁` and
`standardRepresentation F (Fin 3)`, sending `P₁ ↦ e₀ - e₁` and
`-σ (Equiv.swap 0 2) P₁ ↦ e₁ - e₂`. -/
noncomputable def sym3StdSpanSubrepresentationEquivStandard {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    (sym3StdSpanSubrepresentation σ hP₁).toRepresentation.Equiv
      (standardRepresentation F (Fin 3)) := by
  let bSpan := sym3StdSpanBasis σ hP₁ hne; let bStd := stdFinThreeBasis F
  let eLin := bSpan.equiv bStd (Equiv.refl (Fin 2))
  have hb0 : (bSpan 0 : W) = P₁ := by simp [bSpan, sym3StdSpanBasis, Module.Basis.span_apply]
  have hb1 : (bSpan 1 : W) = -σ (Equiv.swap 0 2) P₁ := by
    simp [bSpan, sym3StdSpanBasis, Module.Basis.span_apply]
  have hs0 : (bStd 0 : MonoidAlgebra F (Fin 3)) =
      MonoidAlgebra.single 0 1 - MonoidAlgebra.single 1 1 := by simp [bStd, stdFinThreeBasis]
  have hs1 : (bStd 1 : MonoidAlgebra F (Fin 3)) =
      MonoidAlgebra.single 1 1 - MonoidAlgebra.single 2 1 := by simp [bStd, stdFinThreeBasis]
  have he0 : eLin (bSpan 0) = bStd 0 := by simp [eLin]
  have he1 : eLin (bSpan 1) = bStd 1 := by simp [eLin]
  have hinter_gen : ∀ τ, (τ = Equiv.swap 0 1 ∨ τ = Equiv.swap 0 2) →
      eLin.toLinearMap.comp ((sym3StdSpanSubrepresentation σ hP₁).toRepresentation τ) =
        (standardRepresentation F (Fin 3) τ).comp eLin.toLinearMap := fun τ hτ ↦
    bSpan.ext fun i ↦ by
      fin_cases i
      · change eLin ((sym3StdSpanSubrepresentation σ hP₁).toRepresentation τ (bSpan 0)) =
          standardRepresentation F (Fin 3) τ (eLin (bSpan 0))
        rcases hτ with rfl | rfl
        · rw [show (sym3StdSpanSubrepresentation σ hP₁).toRepresentation (Equiv.swap 0 1)
              (bSpan 0) = -(bSpan 0) from Subtype.ext (by
                change σ (Equiv.swap 0 1) (bSpan 0 : W) = -(bSpan 0 : W); rw [hb0, hP₁.1]),
            map_neg, he0]
          exact Subtype.ext (by
            simp [hs0, Representation.ofMulAction_single, Equiv.Perm.smul_def, neg_sub])
        · rw [show (sym3StdSpanSubrepresentation σ hP₁).toRepresentation (Equiv.swap 0 2)
              (bSpan 0) = -(bSpan 1) from Subtype.ext (by
                change σ (Equiv.swap 0 2) (bSpan 0 : W) = -(bSpan 1 : W); rw [hb0, hb1, neg_neg]),
            map_neg, he1, he0]
          exact Subtype.ext (by
            simp [hs0, hs1, Representation.ofMulAction_single, Equiv.Perm.smul_def,
              show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, neg_sub])
      · change eLin ((sym3StdSpanSubrepresentation σ hP₁).toRepresentation τ (bSpan 1)) =
          standardRepresentation F (Fin 3) τ (eLin (bSpan 1))
        rcases hτ with rfl | rfl
        · rw [show (sym3StdSpanSubrepresentation σ hP₁).toRepresentation (Equiv.swap 0 1)
              (bSpan 1) = bSpan 0 + bSpan 1 from Subtype.ext (by
                change σ (Equiv.swap 0 1) (bSpan 1 : W) = (bSpan 0 : W) + (bSpan 1 : W)
                rw [hb0, hb1, map_neg, swap01_swap02_of_mem_sym3StdFirstSubspace σ hP₁]; abel),
            map_add, he0, he1]
          exact Subtype.ext (by
            simp only [Submodule.coe_add, coe_standardRepresentation_apply, hs0, hs1, map_sub,
              Representation.ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_right,
              show Equiv.swap (0 : Fin 3) 1 2 = 2 by decide]; abel)
        · rw [show (sym3StdSpanSubrepresentation σ hP₁).toRepresentation (Equiv.swap 0 2)
              (bSpan 1) = -(bSpan 0) from Subtype.ext (by
                change σ (Equiv.swap 0 2) (bSpan 1 : W) = -(bSpan 0 : W)
                rw [hb0, hb1, map_neg, ← mul_apply_eq_comp, ← map_mul, Equiv.swap_mul_self,
                  map_one, one_apply_eq_self]),
            map_neg, he0, he1]
          exact Subtype.ext (by
            simp [hs0, hs1, Representation.ofMulAction_single, Equiv.Perm.smul_def,
              show Equiv.swap (0 : Fin 3) 2 1 = 1 by decide, neg_sub])
  refine Representation.Equiv.mk eLin <| forall_perm_fin_three_of_swaps
    (LinearMap.ext fun _ ↦ by simp) (hinter_gen _ (Or.inl rfl)) (hinter_gen _ (Or.inr rfl))
    (fun a b ha hb ↦ LinearMap.ext fun v ↦ by
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_mul, mul_apply_eq_comp]
          using
        (congrArg (fun f ↦
          f ((sym3StdSpanSubrepresentation σ hP₁).toRepresentation b v)) ha).trans
          (congrArg (standardRepresentation F (Fin 3) a) (congrArg (fun f ↦ f v) hb)))

/-- `sym3StdSpanSubrepresentationEquivStandard` sends `P₁` to `e₀ - e₁`. -/
@[simp] theorem coe_sym3StdSpanSubrepresentationEquivStandard_apply_fst {F W : Type*} [Field F]
    [CharZero F] [AddCommGroup W] [Module F W] (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    ((sym3StdSpanSubrepresentationEquivStandard σ hP₁ hne
      ⟨P₁, (toSubmodule_sym3StdSpanSubrepresentation σ hP₁).symm ▸
        Submodule.subset_span (by simp)⟩ :
      (augmentationSubrepresentation F (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
      MonoidAlgebra F (Fin 3)) =
      MonoidAlgebra.single (0 : Fin 3) (1 : F) - MonoidAlgebra.single (1 : Fin 3) 1 := by
  have h0 : (⟨P₁, (toSubmodule_sym3StdSpanSubrepresentation σ hP₁).symm ▸
      Submodule.subset_span (by simp)⟩ :
      (sym3StdSpanSubrepresentation σ hP₁).toSubmodule) = sym3StdSpanBasis σ hP₁ hne 0 :=
    Subtype.ext (by simp [sym3StdSpanBasis, Module.Basis.span_apply])
  rw [h0]
  change ((((sym3StdSpanBasis σ hP₁ hne).equiv (stdFinThreeBasis F) (Equiv.refl (Fin 2)))
    (sym3StdSpanBasis σ hP₁ hne 0)) : MonoidAlgebra F (Fin 3)) = _
  rw [Module.Basis.equiv_apply]; simp [stdFinThreeBasis]

/-- Scalar extension identifies `standardRepresentation F (Fin (n + 2))` with
`spechtModuleBaseChange F (Nat.Partition.singletonSecondRow n)`. -/
noncomputable def standardRepresentationEquivSpechtModuleBaseChange (F : Type*) [Field F]
    [CharZero F] (n : ℕ) :
    (standardRepresentation F (Fin (n + 2))).Equiv
      (spechtModuleBaseChange F (TauCeti.Nat.Partition.singletonSecondRow n)).ρ := by
  let hBC := isBaseChange_augmentationScalarMap ℚ F (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))
  let eAug : (Representation.baseChange F (standardRepresentation ℚ (Fin (n + 2)))).Equiv
      (standardRepresentation F (Fin (n + 2))) :=
    Representation.Equiv.mk hBC.equiv fun g ↦ LinearMap.ext fun x ↦ by
      induction x using TensorProduct.inductionOn with
      | tmul a v =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            Representation.baseChange_apply,
          LinearMap.baseChange_tmul, IsBaseChange.equiv_tmul, map_smul]; congr 1
        simpa only [toRepresentation_augmentationSubrepresentation] using
          augmentationScalarMap_action ℚ F (Equiv.Perm (Fin (n + 2))) (Fin (n + 2)) g v
      | add x y hx hy =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_add] at hx hy ⊢; rw [hx,
            hy]
  exact eAug.symm.trans ((spechtModuleBaseChange_def F _) ▸
    (standardRepresentationEquivSpechtModuleSingletonSecondRow n).baseChange F)

/-- `TauCeti.standardRepresentationEquivSpechtModuleBaseChange` intertwines the
$\mathfrak{S}_{n+2}$-actions. -/
theorem standardRepresentationEquivSpechtModuleBaseChange_apply_smul (F : Type*) [Field F]
    [CharZero F] (n : ℕ) (g : Equiv.Perm (Fin (n + 2)))
    (v : (augmentationSubrepresentation F (Equiv.Perm (Fin (n + 2))) (Fin (n + 2))).toSubmodule) :
    standardRepresentationEquivSpechtModuleBaseChange F n
      (standardRepresentation F (Fin (n + 2)) g v) =
      (spechtModuleBaseChange F (TauCeti.Nat.Partition.singletonSecondRow n)).ρ g
        (standardRepresentationEquivSpechtModuleBaseChange F n v) := by
  have h := congrArg (fun f ↦ f v)
    ((standardRepresentationEquivSpechtModuleBaseChange F n).toIntertwiningMap.isIntertwining' g)
  simpa only [LinearMap.comp_apply, Representation.IntertwiningMap.coe_toLinearMap,
    Representation.Equiv.coe_toIntertwiningMap] using h

/-- Equivalence of `sym3StdSpanSubrepresentation σ hP₁` with
`spechtModuleBaseChange F (Nat.Partition.singletonSecondRow 1)`. -/
noncomputable def sym3StdSpanSubrepresentationEquivSpechtModuleBaseChange {F W : Type*}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W]
    (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    (sym3StdSpanSubrepresentation σ hP₁).toRepresentation.Equiv
      (spechtModuleBaseChange F (TauCeti.Nat.Partition.singletonSecondRow 1)).ρ :=
  (sym3StdSpanSubrepresentationEquivStandard σ hP₁ hne).trans
    (standardRepresentationEquivSpechtModuleBaseChange F 1)

/-- `TauCeti.sym3StdSpanSubrepresentationEquivSpechtModuleBaseChange` sends $P_1$ to the image
of $e_0 - e_1$ under `standardRepresentationEquivSpechtModuleBaseChange F 1`. -/
theorem sym3StdSpanSubrepresentationEquivSpechtModuleBaseChange_apply_fst {F W : Type*}
    [Field F] [CharZero F] [AddCommGroup W] [Module F W]
    (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    sym3StdSpanSubrepresentationEquivSpechtModuleBaseChange σ hP₁ hne
      ⟨P₁, (toSubmodule_sym3StdSpanSubrepresentation σ hP₁).symm ▸
        Submodule.subset_span (by simp)⟩ =
      standardRepresentationEquivSpechtModuleBaseChange F 1
        ⟨MonoidAlgebra.single (0 : Fin 3) (1 : F) - MonoidAlgebra.single (1 : Fin 3) 1,
          single_sub_single_mem_augmentationSubrepresentation 0 1⟩ := by
  change (standardRepresentationEquivSpechtModuleBaseChange F 1)
    ((sym3StdSpanSubrepresentationEquivStandard σ hP₁ hne)
      ⟨P₁, (toSubmodule_sym3StdSpanSubrepresentation σ hP₁).symm ▸
        Submodule.subset_span (by simp)⟩) = _
  congr 1
  exact Subtype.ext (coe_sym3StdSpanSubrepresentationEquivStandard_apply_fst σ hP₁ hne)

/-- For nonzero $P_1 \in \mathrm{sym3StdFirstSubspace}(\sigma)$, the spanned
$\mathfrak{S}_3$-subrepresentation is irreducible. -/
theorem isIrreducible_sym3StdSpanSubrepresentation {F W : Type*} [Field F] [CharZero F]
    [AddCommGroup W] [Module F W] (σ : Representation F (Equiv.Perm (Fin 3)) W)
    {P₁ : W} (hP₁ : P₁ ∈ sym3StdFirstSubspace σ) (hne : P₁ ≠ 0) :
    (sym3StdSpanSubrepresentation σ hP₁).toRepresentation.IsIrreducible := by
  let e := (sym3StdSpanSubrepresentationEquivStandard σ hP₁ hne).symm
  exact Representation.isIrreducible_of_linearEquiv e.toLinearEquiv
    (fun g v ↦ congrArg (fun f ↦ f v) (e.toIntertwiningMap.isIntertwining' g))
    (isIrreducible_standardRepresentation_fin_three (by norm_num))

end Sym3Isotypic

end TauCeti

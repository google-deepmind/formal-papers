/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Order.UpperLower.KlymPoset

import Mathlib.Data.Nat.Cast.Order.Ring

/-!
# Hierarchical Finite Posets, Rank Bridges, and Closure Layer Decompositions

Reusable order-theoretic infrastructure for finite posets equipped with the chain-rank
stratification (`Order.strictPointHeight`, `Order.heightLayer`, `Order.posetDepth`) and the class
of **hierarchical finite posets** (`Order.IsHierarchicalPoset`), where comparability holds
across consecutive height layers (equivalently, strictly lower height implies strict order). All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Order.IsHierarchicalPoset`: typeclass for finite posets in which every element of
  `Order.heightLayer P h` precedes every element of `Order.heightLayer P (h + 1)`.

## Main results

- **Rank and depth bridges**: `Order.strictPointHeight_add_one_eq_sSup_chain`,
  `Order.strictPointHeight_toDual_eq_strictPointDepth`,
  `Order.posetDepth_orderDual`,
  `Order.posetDepth_eq_sup_strictPointHeight_add_one`,
  `Order.strictPointHeight_lt_posetDepth`,
  `Order.heightLayer_eq_empty_of_posetDepth_le`,
  `Order.biUnion_range_posetDepth_heightLayer_eq_univ`,
  `Order.strictPointHeight_chain_apply`,
  `Order.heightLayer_nonempty_of_lt_posetDepth`,
  `Order.exists_mem_heightLayer_zero_le`.
- **Peeling the minimal layer**: `Order.strictPointHeight_subtype_pos`,
  `Order.mem_heightLayer_subtype_pos_iff`,
  `Order.map_subtype_heightLayer_subtype_pos`, `Order.heightLayer_subtype_pos`,
  `Order.card_heightLayer_subtype_pos`, `Order.posetDepth_subtype_pos`.
- **Hierarchical posets**: `Order.isHierarchicalPoset_def`,
  `Order.isHierarchicalPoset_iff`,
  `Order.IsHierarchicalPoset.le_of_strictPointHeight_lt`,
  `Order.IsHierarchicalPoset.lt_of_strictPointHeight_lt`,
  `Order.IsHierarchicalPoset.lt_iff_strictPointHeight_lt`,
  `Order.isHierarchicalPoset_iff_forall_strictPointHeight_lt`.
- **Closure layer decompositions**: `Order.IsHierarchicalPoset.mem_lowerClosure_iff`,
  `Order.IsHierarchicalPoset.mem_upperClosure_iff`,
  `Order.IsHierarchicalPoset.coe_lowerClosure_eq`,
  `Order.IsHierarchicalPoset.natCard_lowerClosure_eq`,
  `Order.IsHierarchicalPoset.lowerClosure_finset_eq`,
  `Order.IsHierarchicalPoset.card_lowerClosure_finset`,
  `Order.IsHierarchicalPoset.coe_upperClosure_eq`,
  `Order.IsHierarchicalPoset.natCard_upperClosure_eq`,
  `Order.IsHierarchicalPoset.upperClosure_finset_eq`,
  `Order.IsHierarchicalPoset.card_upperClosure_finset`.
- **Duality and invariance**: `Order.IsHierarchicalPoset.strictPointHeight_toDual`,
  `Order.IsHierarchicalPoset.toDual_mem_heightLayer_orderDual_iff`,
  `Order.IsHierarchicalPoset.card_heightLayer_orderDual`,
  `Order.IsHierarchicalPoset.instOrderDual`,
  `Order.isHierarchicalPoset_orderDual_iff`,
  `Order.IsHierarchicalPoset.subtype_pos`,
  `Order.isHierarchicalPoset_of_layerZero_of_subtype_pos`,
  `OrderIso.isHierarchicalPoset_iff`.
- **KLYM transfer and witnesses**: `Order.IsHierarchicalPoset.toIsKlymPoset`,
  `Order.IsHierarchicalPoset.of_linearOrder`,
  `Order.isHierarchicalPoset_bool_prod`,
  `Order.isHierarchicalPoset_withBot_fin_two`,
  `Order.isHierarchicalPoset_withBot_unit_sum_unit`,
  `Order.not_isHierarchicalPoset_bool_sum_unit`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* K. Engel, *Sperner Theory*, Encyclopedia of Mathematics and its Applications 65, Cambridge
  University Press, 1997, doi:10.1017/cbo9780511574719.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
* Jerry Anderson Pinheiro, Marcelo Firer, *Classification of poset-block spaces admitting
  MacWilliams-type identity*, arXiv:1202.6409 (2012) (source licensed under CC BY 3.0).
-/

public section

namespace Order

/-! ### Chain rank and poset height bridges -/

section ChainRankAndHeight

variable {P : Type*} [PartialOrder P] [Fintype P]

private lemma exists_strictMono_of_finset_isChain {Q : Type*} [PartialOrder Q] :
    ∀ {k : ℕ} {A : Finset Q}, A.card = k → IsChain (· ≤ ·) (A : Set Q) →
      ∃ f : Fin k → Q, (∀ i, f i ∈ A) ∧ StrictMono f
  | 0, _, _, _ => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | k + 1, A, _, hchain => by
      classical
      have hne : A.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨x, hxA, hmin_prop⟩ := A.exists_minimal hne
      have hmin : ∀ y ∈ A, x ≤ y := fun y hyA ↦ by
        rcases eq_or_ne x y with rfl | hne_xy
        · exact le_rfl
        · exact (hchain hxA hyA hne_xy).elim id (fun hyx ↦ hmin_prop hyA hyx)
      have hcard' : (A.erase x).card = k := by have h := Finset.card_erase_of_mem hxA; omega
      obtain ⟨g, hgA, hg_mono⟩ := exists_strictMono_of_finset_isChain hcard'
        (hchain.mono fun _ hz ↦ Finset.mem_of_mem_erase hz)
      refine ⟨Fin.cons x g, Fin.cases hxA (fun i ↦ Finset.mem_of_mem_erase (hgA i)),
        fun i j hij ↦ ?_⟩
      refine Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j _ ↦ ?_) j)
        (fun i ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
          (fun j h ↦ hg_mono (Fin.succ_lt_succ_iff.mp h)) j) i hij
      have hgj := Finset.mem_erase.mp (hgA j)
      exact lt_of_le_of_ne (hmin (g j) hgj.2) hgj.1.symm

/-- `Order.strictPointHeight x + 1` equals the maximum cardinality of a finite chain in
`Set.Iic x`. -/
theorem strictPointHeight_add_one_eq_sSup_chain (x : P) :
    strictPointHeight x + 1 = sSup {k : ℕ | k ≤ Fintype.card P ∧
      ∃ C : Finset P, (C : Set P) ⊆ Set.Iic x ∧ IsChain (· ≤ ·) (C : Set P) ∧ C.card = k} := by
  let S : Set ℕ := {k : ℕ | k ≤ Fintype.card P ∧
    ∃ C : Finset P, (C : Set P) ⊆ Set.Iic x ∧ IsChain (· ≤ ·) (C : Set P) ∧ C.card = k}
  have hne : S.Nonempty := ⟨1, Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr ⟨x⟩),
    {x}, by simp, by simp, Finset.card_singleton x⟩
  have hbdd : BddAbove S := ⟨Fintype.card P, fun _ hm ↦ hm.1⟩
  refine le_antisymm ?_ (csSup_le hne fun k ⟨_, C, hsub, hchain, hcard⟩ ↦ ?_)
  · classical
    obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    let C : Finset P := insert x (Finset.univ.image f)
    have hx_not : x ∉ Finset.univ.image f := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun i hi ↦ (hlt i).ne hi
    have hcard : C.card = strictPointHeight x + 1 := by
      rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective _ hf.injective,
        Finset.card_univ, Fintype.card_fin]
    have hsub : (C : Set P) ⊆ Set.Iic x := fun y hy ↦ by
      simp only [C, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
        Finset.mem_univ, true_and, Finset.mem_coe] at hy
      exact hy.elim (fun h ↦ h ▸ le_rfl) fun ⟨i, hi⟩ ↦ hi ▸ (hlt i).le
    have hchain : IsChain (· ≤ ·) (C : Set P) := fun u hu v hv _ ↦ by
      simp only [C, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
        Finset.mem_univ, true_and, Finset.mem_coe] at hu hv
      rcases hu with rfl | ⟨i, rfl⟩ <;> rcases hv with rfl | ⟨j, rfl⟩
      · exact Or.inl le_rfl
      · exact Or.inr (hlt j).le
      · exact Or.inl (hlt i).le
      · exact (le_total i j).imp (fun h ↦ hf.monotone h) (fun h ↦ hf.monotone h)
    exact le_csSup hbdd ⟨hcard ▸ C.card_le_univ, C, hsub, hchain, hcard⟩
  · classical
    let C' : Finset P := C.erase x
    obtain ⟨f, hfC', hf⟩ := exists_strictMono_of_finset_isChain (A := C') rfl
      (hchain.mono fun _ hz ↦ Finset.mem_of_mem_erase hz)
    have hle : C'.card ≤ strictPointHeight x := le_strictPointHeight_of_strictMono
      (fun i ↦ lt_of_le_of_ne (hsub (Finset.mem_of_mem_erase (hfC' i)))
        (Finset.ne_of_mem_erase (hfC' i))) hf
    by_cases hx : x ∈ C
    · have hce : C'.card = C.card - 1 := Finset.card_erase_of_mem hx; omega
    · have hce : C' = C := Finset.erase_eq_of_notMem hx; rw [hce] at hle; omega

/-- In `Pᵒᵈ`, `Order.strictPointHeight (OrderDual.toDual x)` equals `Order.strictPointDepth x`.
-/
theorem strictPointHeight_toDual_eq_strictPointDepth (x : P) :
    strictPointHeight (OrderDual.toDual x) = strictPointDepth x := by
  rw [strictPointHeight_def, strictPointDepth_def]
  congr 1; ext m
  refine ⟨fun ⟨hm, f, hlt, hf⟩ ↦ ⟨by simpa using hm, fun i ↦ OrderDual.ofDual (f i.rev),
      fun i ↦ hlt i.rev, fun _ _ hij ↦ hf (Fin.rev_lt_rev.mpr hij)⟩,
    fun ⟨hm, g, hlt, hg⟩ ↦ ⟨by simpa using hm, fun i ↦ OrderDual.toDual (g i.rev),
      fun i ↦ hlt i.rev, fun _ _ hij ↦ hg (Fin.rev_lt_rev.mpr hij)⟩⟩

variable (P) in
/-- Passing to the order dual `Pᵒᵈ` preserves `Order.posetDepth`. -/
theorem posetDepth_orderDual : posetDepth Pᵒᵈ = posetDepth P := by
  rw [posetDepth_def, posetDepth_def]
  congr 1; ext m
  refine ⟨fun ⟨hm, f, hf⟩ ↦ ⟨by simpa using hm, fun i ↦ OrderDual.ofDual (f i.rev),
      fun _ _ hij ↦ hf (Fin.rev_lt_rev.mpr hij)⟩,
    fun ⟨hm, g, hg⟩ ↦ ⟨by simpa using hm, fun i ↦ OrderDual.toDual (g i.rev),
      fun _ _ hij ↦ hg (Fin.rev_lt_rev.mpr hij)⟩⟩

variable (P) in
/-- The global depth `Order.posetDepth P` equals the supremum of `strictPointHeight x + 1`. -/
theorem posetDepth_eq_sup_strictPointHeight_add_one :
    posetDepth P = Finset.univ.sup (fun x : P ↦ strictPointHeight x + 1) := by
  rw [← posetDepth_orderDual P, posetDepth_eq_sup_strictPointDepth_add_one Pᵒᵈ]
  refine le_antisymm (Finset.sup_le fun y _ ↦ ?_) (Finset.sup_le fun x _ ↦ ?_)
  · have hy : y = OrderDual.toDual (OrderDual.ofDual y) := rfl
    rw [hy, ← strictPointHeight_eq_strictPointDepth_toDual (OrderDual.ofDual y)]
    exact Finset.le_sup (f := fun x : P ↦ strictPointHeight x + 1) (Finset.mem_univ _)
  · rw [strictPointHeight_eq_strictPointDepth_toDual x]
    exact Finset.le_sup (f := fun y : Pᵒᵈ ↦ strictPointDepth y + 1) (Finset.mem_univ _)

/-- Every element `x : P` satisfies `strictPointHeight x < posetDepth P`. -/
theorem strictPointHeight_lt_posetDepth (x : P) : strictPointHeight x < posetDepth P := by
  have hle : strictPointHeight x + 1 ≤ Finset.univ.sup (fun y : P ↦ strictPointHeight y + 1) :=
    Finset.le_sup (f := fun y : P ↦ strictPointHeight y + 1) (Finset.mem_univ x)
  rw [← posetDepth_eq_sup_strictPointHeight_add_one P] at hle; omega

/-- Any height layer at index `h ≥ posetDepth P` is empty. -/
theorem heightLayer_eq_empty_of_posetDepth_le {h : ℕ} (hh : posetDepth P ≤ h) :
    heightLayer P h = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro x hx; rw [mem_heightLayer_iff] at hx
  have hlt := strictPointHeight_lt_posetDepth x; omega

/-- The height layers for `0 ≤ h < posetDepth P` cover `Finset.univ`. -/
theorem biUnion_range_posetDepth_heightLayer_eq_univ [DecidableEq P] :
    (Finset.range (posetDepth P)).biUnion (heightLayer P) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_heightLayer_iff, Finset.mem_univ, iff_true]
  exact ⟨strictPointHeight x, strictPointHeight_lt_posetDepth x, rfl⟩

/-- Along a maximum-length strictly ascending chain `f : Fin (strictPointHeight x) → P` strictly
below `x`, the `i`-th element has strict point height `i.1`. -/
theorem strictPointHeight_chain_apply {k : ℕ} {x : P} {f : Fin k → P}
    (hk : k = strictPointHeight x) (hlt : ∀ i, f i < x) (hf : StrictMono f) (i : Fin k) :
    strictPointHeight (f i) = i.val := by
  refine le_antisymm ?_ ?_
  · -- Step 1: rule out `strictPointHeight (f i) > i.1` by splicing chains below `f i` and above `i`
    by_contra hgt
    let m := strictPointHeight (f i)
    obtain ⟨g, hglt, hg⟩ := exists_strictMono_lt_strictPointHeight (f i)
    let h : Fin (m + (k - i.val)) → P := fun j ↦
      if hj : j.val < m then g ⟨j.val, hj⟩ else f ⟨i.val + (j.val - m), by omega⟩
    have hh_lt : ∀ j, h j < x := fun j ↦ by
      dsimp only [h]; split_ifs with hj
      · exact (hglt ⟨j.val, hj⟩).trans (hlt i)
      · exact hlt _
    have hh_mono : StrictMono h := fun j₁ j₂ hj ↦ by
      dsimp only [h]; have hjv : j₁.val < j₂.val := hj
      by_cases h₁ : j₁.val < m <;> by_cases h₂ : j₂.val < m <;> simp only [h₁, h₂, ↓reduceDIte]
      · exact hg (Fin.mk_lt_mk.mpr hjv)
      · exact lt_of_lt_of_le (hglt ⟨j₁.val, h₁⟩) (hf.monotone (Fin.mk_le_mk.mpr (by omega)))
      · exfalso; exact h₁ (lt_trans hjv h₂)
      · exact hf (Fin.mk_lt_mk.mpr (by omega))
    have hbound := le_strictPointHeight_of_strictMono hh_lt hh_mono
    omega
  · -- Step 2: the prefix `f 0 < ... < f (i - 1) < f i` witnesses `i.1 ≤ strictPointHeight (f i)`
    exact le_strictPointHeight_of_strictMono (f := fun j : Fin i.val ↦ f ⟨j.val, by omega⟩)
      (fun j ↦ hf (Fin.mk_lt_mk.mpr j.isLt))
      (fun _ _ hj ↦ hf (Fin.mk_lt_mk.mpr (Fin.mk_lt_mk.mp hj)))

/-- Every height layer at index `h < posetDepth P` is nonempty. -/
theorem heightLayer_nonempty_of_lt_posetDepth {h : ℕ} (hh : h < posetDepth P) :
    (heightLayer P h).Nonempty := by
  have hex : ∃ x : P, h ≤ strictPointHeight x := by
    by_contra! hlt
    have hsup : Finset.univ.sup (fun x : P ↦ strictPointHeight x + 1) ≤ h :=
      Finset.sup_le fun x _ ↦ hlt x
    rw [← posetDepth_eq_sup_strictPointHeight_add_one P] at hsup; omega
  obtain ⟨x, hx⟩ := hex
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact ⟨x, mem_heightLayer_iff.mpr rfl⟩
  · obtain ⟨f, hflt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    exact ⟨f ⟨h, hlt⟩,
      mem_heightLayer_iff.mpr (strictPointHeight_chain_apply rfl hflt hf ⟨h, hlt⟩)⟩

/-- Every element `x : P` lies above some element of `heightLayer P 0`. -/
theorem exists_mem_heightLayer_zero_le (x : P) : ∃ z ∈ heightLayer P 0, z ≤ x := by
  rcases Nat.eq_zero_or_pos (strictPointHeight x) with h0 | hpos
  · exact ⟨x, mem_heightLayer_iff.mpr h0, le_rfl⟩
  · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    exact ⟨f ⟨0, hpos⟩,
      mem_heightLayer_iff.mpr (strictPointHeight_chain_apply rfl hlt hf ⟨0, hpos⟩),
      (hlt ⟨0, hpos⟩).le⟩

end ChainRankAndHeight

/-! ### Peeling the minimal height layer -/

section PeelingMinimalLayer

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Deleting `heightLayer P 0` decreases every positive strict point height by `1`. -/
@[simp, grind =] theorem strictPointHeight_subtype_pos
    [Fintype {x : P // 0 < strictPointHeight x}] (x : {x : P // 0 < strictPointHeight x}) :
    strictPointHeight x = strictPointHeight x.val - 1 := by
  refine le_antisymm ?_ ?_
  · -- Step 1: prepend a `heightLayer P 0` element below an attaining chain in the peeled subposet
    let m := strictPointHeight x
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · rw [show strictPointHeight x = 0 from hm0]; exact Nat.zero_le _
    · obtain ⟨g, hglt, hg⟩ := exists_strictMono_lt_strictPointHeight x
      have hx0 : 0 < strictPointHeight (g ⟨0, hm_pos⟩).val := (g ⟨0, hm_pos⟩).property
      obtain ⟨z, hz0, hzg⟩ := exists_mem_heightLayer_zero_le (g ⟨0, hm_pos⟩).val
      rw [mem_heightLayer_iff] at hz0
      have hz_lt : z < (g ⟨0, hm_pos⟩).val := lt_of_le_of_ne hzg fun heq ↦ by
        rw [← heq, hz0] at hx0; exact Nat.lt_irrefl 0 hx0
      let f : Fin (m + 1) → P := Fin.cons z (fun i ↦ (g i).val)
      have hf_lt : ∀ j, f j < x.val := Fin.cases (hz_lt.trans (hglt ⟨0, hm_pos⟩)) fun i ↦ hglt i
      have hf_mono : StrictMono f := fun i j hij ↦ by
        refine Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim) (fun j' _ ↦ ?_) j)
          (fun i' ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
            (fun j' h ↦ hg (Fin.succ_lt_succ_iff.mp h)) j) i hij
        exact lt_of_lt_of_le hz_lt (hg.monotone (Nat.zero_le j'.val))
      have hle := le_strictPointHeight_of_strictMono hf_lt hf_mono
      omega
  · -- Step 2: drop the minimal element from an attaining chain in `P` to stay inside the subposet
    let h := strictPointHeight x.val
    have hxpos : 0 < h := x.property
    obtain ⟨f, hflt, hf⟩ := exists_strictMono_lt_strictPointHeight x.val
    let g : Fin (h - 1) → {y : P // 0 < strictPointHeight y} := fun i ↦
      ⟨f ⟨i.val + 1, by omega⟩, by
        have hlt0 : (⟨0, hxpos⟩ : Fin h) < ⟨i.val + 1, by omega⟩ :=
          Fin.mk_lt_mk.mpr (Nat.zero_lt_succ i.val)
        have hstep := strictPointHeight_strict_mono (hf hlt0)
        omega⟩
    exact le_strictPointHeight_of_strictMono (f := g) (fun i ↦ hflt ⟨i.val + 1, by omega⟩)
      fun _ _ hij ↦ hf (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right (Fin.mk_lt_mk.mp hij) 1))

/-- Membership characterization for height layers of `{x : P // 0 < strictPointHeight x}`. -/
theorem mem_heightLayer_subtype_pos_iff [Fintype {x : P // 0 < strictPointHeight x}]
    {h : ℕ} {x : {x : P // 0 < strictPointHeight x}} :
    x ∈ heightLayer {y : P // 0 < strictPointHeight y} h ↔ x.val ∈ heightLayer P (h + 1) := by
  simp only [mem_heightLayer_iff, strictPointHeight_subtype_pos]
  have := x.property; omega

/-- Embedding `heightLayer {x : P // 0 < strictPointHeight x} h` into `P` yields
`heightLayer P (h + 1)`. -/
theorem map_subtype_heightLayer_subtype_pos [Fintype {x : P // 0 < strictPointHeight x}]
    (h : ℕ) :
    (heightLayer {x : P // 0 < strictPointHeight x} h).map (Function.Embedding.subtype _) =
      heightLayer P (h + 1) := by
  ext y; rw [Finset.mem_map]
  refine ⟨?_, fun hy ↦ ⟨⟨y, by rw [mem_heightLayer_iff.mp hy]; exact Nat.succ_pos _⟩,
    mem_heightLayer_subtype_pos_iff.mpr hy, rfl⟩⟩
  rintro ⟨⟨x, _⟩, hx, rfl⟩; exact mem_heightLayer_subtype_pos_iff.mp hx

/-- Exact subtype identity for `heightLayer {x : P // 0 < strictPointHeight x} h`. -/
theorem heightLayer_subtype_pos [Fintype {x : P // 0 < strictPointHeight x}]
    [DecidablePred (fun x : P ↦ 0 < strictPointHeight x)] (h : ℕ) :
    heightLayer {x : P // 0 < strictPointHeight x} h =
      (heightLayer P (h + 1)).subtype (fun x ↦ 0 < strictPointHeight x) := by
  ext x; rw [Finset.mem_subtype, mem_heightLayer_subtype_pos_iff]

/-- Deleting `heightLayer P 0` shifts height-layer cardinalities down by `1`. -/
theorem card_heightLayer_subtype_pos [Fintype {x : P // 0 < strictPointHeight x}] (h : ℕ) :
    (heightLayer {x : P // 0 < strictPointHeight x} h).card = (heightLayer P (h + 1)).card := by
  rw [← map_subtype_heightLayer_subtype_pos h, Finset.card_map]

/-- Deleting `heightLayer P 0` reduces `Order.posetDepth` by `1`. -/
theorem posetDepth_subtype_pos [Fintype {x : P // 0 < strictPointHeight x}] :
    posetDepth {x : P // 0 < strictPointHeight x} = posetDepth P - 1 := by
  rw [posetDepth_eq_sup_strictPointHeight_add_one]
  refine le_antisymm (Finset.sup_le fun x _ ↦ ?_) ?_
  · rw [strictPointHeight_subtype_pos]
    have hlt := strictPointHeight_lt_posetDepth x.val; have := x.property; omega
  · rcases le_or_gt (posetDepth P) 1 with hle | hgt
    · have hsub : posetDepth P - 1 = 0 := by omega
      rw [hsub]; exact Nat.zero_le _
    · obtain ⟨x, hx⟩ := heightLayer_nonempty_of_lt_posetDepth (P := P) (h := posetDepth P - 1)
        (by omega)
      rw [mem_heightLayer_iff] at hx
      let x' : {y : P // 0 < strictPointHeight y} := ⟨x, by omega⟩
      have hle := Finset.le_sup (f := fun y : {y : P // 0 < strictPointHeight y} ↦
        strictPointHeight y + 1) (Finset.mem_univ x')
      rw [strictPointHeight_subtype_pos] at hle
      have hval : strictPointHeight x'.val = posetDepth P - 1 := hx
      change posetDepth P - 1 ≤ _; omega

end PeelingMinimalLayer

/-! ### Hierarchical finite posets -/

section HierarchicalPosetClass

/-- A finite partial order `P` is a *hierarchical poset* if every element of `heightLayer P h`
lies below every element of `heightLayer P (h + 1)`. -/
class IsHierarchicalPoset (P : Type*) [PartialOrder P] [Fintype P] : Prop where
  /-- Every element at strict height `h` precedes every element at strict height `h + 1`. -/
  le_of_mem_heightLayer :
    ∀ ⦃h : ℕ⦄ ⦃x y : P⦄, x ∈ heightLayer P h → y ∈ heightLayer P (h + 1) → x ≤ y

/-- Definitional characterization of `Order.IsHierarchicalPoset`. -/
theorem isHierarchicalPoset_def (P : Type*) [PartialOrder P] [Fintype P] :
    IsHierarchicalPoset P ↔
      ∀ ⦃h : ℕ⦄ ⦃x y : P⦄, x ∈ heightLayer P h → y ∈ heightLayer P (h + 1) → x ≤ y :=
  ⟨fun h ↦ h.le_of_mem_heightLayer, fun h ↦ ⟨h⟩⟩

/-- Characterization of `Order.IsHierarchicalPoset P` via adjacent height-layer
comparability. -/
@[grind =] lemma isHierarchicalPoset_iff (P : Type*) [PartialOrder P] [Fintype P] :
    IsHierarchicalPoset P ↔
      ∀ ⦃h : ℕ⦄ ⦃x y : P⦄, x ∈ heightLayer P h → y ∈ heightLayer P (h + 1) → x ≤ y :=
  isHierarchicalPoset_def P

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- In a hierarchical finite poset, `strictPointHeight x < strictPointHeight y` implies
`x ≤ y`. -/
theorem IsHierarchicalPoset.le_of_strictPointHeight_lt [IsHierarchicalPoset P]
    {x y : P} (h : strictPointHeight x < strictPointHeight y) : x ≤ y := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h
  suffices hstep : ∀ m (w : P), strictPointHeight w = strictPointHeight x + m + 1 → x ≤ w from
    hstep n y (by omega)
  intro m
  induction m with
  | zero =>
    intro w hw
    exact IsHierarchicalPoset.le_of_mem_heightLayer
      (mem_heightLayer_iff.mpr rfl) (mem_heightLayer_iff.mpr hw)
  | succ k ih =>
    intro w hw
    have hlt_depth : strictPointHeight x + k + 1 < posetDepth P := by
      have hw_lt := strictPointHeight_lt_posetDepth w; omega
    obtain ⟨z, hz⟩ := heightLayer_nonempty_of_lt_posetDepth hlt_depth
    have hxz : x ≤ z := ih z (mem_heightLayer_iff.mp hz)
    have hzy : z ≤ w := IsHierarchicalPoset.le_of_mem_heightLayer hz
      (mem_heightLayer_iff.mpr (by omega))
    exact hxz.trans hzy

/-- In a hierarchical finite poset, `strictPointHeight x < strictPointHeight y` implies
`x < y`. -/
theorem IsHierarchicalPoset.lt_of_strictPointHeight_lt [IsHierarchicalPoset P]
    {x y : P} (h : strictPointHeight x < strictPointHeight y) : x < y :=
  lt_of_le_of_ne (IsHierarchicalPoset.le_of_strictPointHeight_lt h) fun heq ↦ by
    rw [heq] at h; exact lt_irrefl _ h

/-- In a hierarchical finite poset, strict order coincides with strict point-height inequality. -/
theorem IsHierarchicalPoset.lt_iff_strictPointHeight_lt [IsHierarchicalPoset P] {x y : P} :
    x < y ↔ strictPointHeight x < strictPointHeight y :=
  ⟨fun hxy ↦ strictPointHeight_strict_mono hxy, IsHierarchicalPoset.lt_of_strictPointHeight_lt⟩

/-- A finite poset `P` is hierarchical iff `strictPointHeight x < strictPointHeight y → x ≤ y`. -/
theorem isHierarchicalPoset_iff_forall_strictPointHeight_lt :
    IsHierarchicalPoset P ↔ ∀ ⦃x y : P⦄, strictPointHeight x < strictPointHeight y → x ≤ y :=
  ⟨fun _ _ _ h ↦ IsHierarchicalPoset.le_of_strictPointHeight_lt h,
    fun h ↦ ⟨fun _ _ _ hx hy ↦ h (by
      rw [mem_heightLayer_iff.mp hx, mem_heightLayer_iff.mp hy]
      exact Nat.lt_succ_self _)⟩⟩

end HierarchicalPosetClass

/-! ### Lower and upper closures in hierarchical posets -/

section HierarchicalClosures

variable {P : Type*} [PartialOrder P] [Fintype P] [IsHierarchicalPoset P]

/-- In a hierarchical poset, `z ∈ lowerClosure S` iff `z ∈ S` or
`∃ y ∈ S, strictPointHeight z < strictPointHeight y`. -/
theorem IsHierarchicalPoset.mem_lowerClosure_iff (S : Set P) (z : P) :
    z ∈ lowerClosure S ↔ z ∈ S ∨ ∃ y ∈ S, strictPointHeight z < strictPointHeight y := by
  rw [mem_lowerClosure]
  refine ⟨fun ⟨y, hyS, hzy⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (eq_or_lt_of_le hzy).elim (fun h ↦ Or.inl (h ▸ hyS))
      fun hlt ↦ Or.inr ⟨y, hyS, strictPointHeight_strict_mono hlt⟩
  · exact h.elim (fun hzS ↦ ⟨z, hzS, le_rfl⟩)
      fun ⟨y, hyS, hlt⟩ ↦ ⟨y, hyS, IsHierarchicalPoset.le_of_strictPointHeight_lt hlt⟩

/-- In a hierarchical poset, `z ∈ upperClosure S` iff `z ∈ S` or
`∃ y ∈ S, strictPointHeight y < strictPointHeight z`. -/
theorem IsHierarchicalPoset.mem_upperClosure_iff (S : Set P) (z : P) :
    z ∈ upperClosure S ↔ z ∈ S ∨ ∃ y ∈ S, strictPointHeight y < strictPointHeight z := by
  rw [mem_upperClosure]
  refine ⟨fun ⟨y, hyS, hyz⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (eq_or_lt_of_le hyz).elim (fun h ↦ Or.inl (h.symm ▸ hyS))
      fun hlt ↦ Or.inr ⟨y, hyS, strictPointHeight_strict_mono hlt⟩
  · exact h.elim (fun hzS ↦ ⟨z, hzS, le_rfl⟩)
      fun ⟨y, hyS, hlt⟩ ↦ ⟨y, hyS, IsHierarchicalPoset.le_of_strictPointHeight_lt hlt⟩

/-- Exact layer decomposition of `(lowerClosure S : Set P)` when `h` is the maximum strict point
height attained on `S`. -/
theorem IsHierarchicalPoset.coe_lowerClosure_eq {S : Set P} {h : ℕ}
    (hmax : ∀ y ∈ S, strictPointHeight y ≤ h) (hex : ∃ y ∈ S, strictPointHeight y = h) :
    (lowerClosure S : Set P) =
      (⋃ k < h, (heightLayer P k : Set P)) ∪ (S ∩ (heightLayer P h : Set P)) := by
  obtain ⟨y₀, hy₀S, hy₀h⟩ := hex
  ext z
  simp only [SetLike.mem_coe, IsHierarchicalPoset.mem_lowerClosure_iff, Set.mem_union,
    Set.mem_iUnion, exists_prop, mem_heightLayer_iff, Set.mem_inter_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases hz with hzS | ⟨y, hyS, hzy⟩
    · exact (lt_or_eq_of_le (hmax z hzS)).imp (fun hlt ↦ ⟨_, hlt, rfl⟩) fun heq ↦ ⟨hzS, heq⟩
    · exact Or.inl ⟨_, lt_of_lt_of_le hzy (hmax y hyS), rfl⟩
  · exact hz.elim (fun ⟨_, hk, hzk⟩ ↦ Or.inr ⟨y₀, hy₀S, hy₀h ▸ hzk ▸ hk⟩) fun h ↦ Or.inl h.1

/-- Finset decomposition of `lowerClosure (S : Set P)` when `h` is the maximum strict point height
attained on `S`. -/
theorem IsHierarchicalPoset.lowerClosure_finset_eq [DecidableEq P] {S A : Finset P} {h : ℕ}
    (hmax : ∀ y ∈ S, strictPointHeight y ≤ h) (hex : ∃ y ∈ S, strictPointHeight y = h)
    (hA : (A : Set P) = (lowerClosure (S : Set P) : Set P)) :
    A = (Finset.range h).biUnion (heightLayer P) ∪ (S ∩ heightLayer P h) := by
  apply Finset.coe_injective
  rw [hA, IsHierarchicalPoset.coe_lowerClosure_eq (S := (S : Set P)) hmax hex,
    Finset.coe_union, Finset.coe_biUnion, Finset.coe_inter]
  congr 1; ext z; simp

/-- Cardinality of a finset `A` equal to `lowerClosure (S : Set P)` when `h` is the maximum strict
point height attained on `S`. -/
theorem IsHierarchicalPoset.card_lowerClosure_finset [DecidableEq P] {S A : Finset P} {h : ℕ}
    (hmax : ∀ y ∈ S, strictPointHeight y ≤ h) (hex : ∃ y ∈ S, strictPointHeight y = h)
    (hA : (A : Set P) = (lowerClosure (S : Set P) : Set P)) :
    A.card = (∑ k ∈ Finset.range h, (heightLayer P k).card) + (S ∩ heightLayer P h).card := by
  have hdisj_low : (Finset.range h : Set ℕ).PairwiseDisjoint (heightLayer P) :=
    fun _ _ _ _ hne ↦ disjoint_heightLayer hne
  have hdisj_top : Disjoint ((Finset.range h).biUnion (heightLayer P)) (S ∩ heightLayer P h) :=
    Finset.disjoint_left.mpr fun z hzL hzT ↦ by
      obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hzL
      rw [Finset.mem_range] at hk
      rw [← mem_heightLayer_iff.mp hzk,
        ← mem_heightLayer_iff.mp (Finset.mem_inter.mp hzT).2] at hk
      exact Nat.lt_irrefl _ hk
  rw [IsHierarchicalPoset.lowerClosure_finset_eq hmax hex hA,
    Finset.card_union_of_disjoint hdisj_top, Finset.card_biUnion hdisj_low]

/-- Cardinality of `lowerClosure S` in a hierarchical poset when `h` is the maximum strict point
height attained on `S`. -/
theorem IsHierarchicalPoset.natCard_lowerClosure_eq {S : Set P} {h : ℕ}
    (hmax : ∀ y ∈ S, strictPointHeight y ≤ h) (hex : ∃ y ∈ S, strictPointHeight y = h) :
    Nat.card (lowerClosure S : Set P) =
      (∑ k ∈ Finset.range h, (heightLayer P k).card) +
        Nat.card ↥(S ∩ (heightLayer P h : Set P)) := by
  classical
  let Sf : Finset P := Finset.univ.filter (· ∈ S)
  let A : Finset P := Finset.univ.filter (· ∈ (lowerClosure S : Set P))
  have hSf_coe : (Sf : Set P) = S := by ext z; simp [Sf]
  have hA_coe : (A : Set P) = (lowerClosure (Sf : Set P) : Set P) := by
    rw [hSf_coe]; ext z; simp [A]
  have htop_coe :
      ((Sf ∩ heightLayer P h : Finset P) : Set P) = S ∩ (heightLayer P h : Set P) := by
    rw [Finset.coe_inter, hSf_coe]
  rw [show (lowerClosure S : Set P) = (A : Set P) from by rw [hA_coe, hSf_coe],
    Nat.card_coe_set_eq, Set.ncard_coe_finset, ← htop_coe, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  obtain ⟨y₀, hy₀, hy₀h⟩ := hex
  exact IsHierarchicalPoset.card_lowerClosure_finset
    (fun y hy ↦ hmax y (hSf_coe ▸ hy)) ⟨y₀, by rw [← Finset.mem_coe, hSf_coe]; exact hy₀, hy₀h⟩
    hA_coe

/-- Exact layer decomposition of `(upperClosure S : Set P)` when `h` is the minimum strict point
height attained on `S`. -/
theorem IsHierarchicalPoset.coe_upperClosure_eq {S : Set P} {h : ℕ}
    (hmin : ∀ y ∈ S, h ≤ strictPointHeight y) (hex : ∃ y ∈ S, strictPointHeight y = h) :
    (upperClosure S : Set P) =
      (S ∩ (heightLayer P h : Set P)) ∪
        (⋃ k ∈ Finset.Ico (h + 1) (posetDepth P), (heightLayer P k : Set P)) := by
  obtain ⟨y₀, hy₀S, hy₀h⟩ := hex
  ext z
  simp only [SetLike.mem_coe, IsHierarchicalPoset.mem_upperClosure_iff, Set.mem_union,
    Set.mem_inter_iff, mem_heightLayer_iff, Set.mem_iUnion, Finset.mem_Ico, exists_prop]
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · rcases hz with hzS | ⟨y, hyS, hyz⟩
    · exact (lt_or_eq_of_le (hmin z hzS)).imp (fun heq ↦ Or.inr ⟨_, ⟨heq,
        strictPointHeight_lt_posetDepth z⟩, rfl⟩) (fun heq ↦ Or.inl ⟨hzS, heq.symm⟩) |>.elim
        (fun h' ↦ h') id
    · exact Or.inr ⟨_, ⟨lt_of_le_of_lt (hmin y hyS) hyz, strictPointHeight_lt_posetDepth z⟩, rfl⟩
  · exact hz.elim (fun h' ↦ Or.inl h'.1)
      fun ⟨_, ⟨hk, _⟩, hzk⟩ ↦ Or.inr ⟨y₀, hy₀S, hy₀h ▸ hzk ▸ hk⟩

/-- Finset decomposition of `upperClosure (S : Set P)` when `h` is the minimum strict point height
attained on `S`. -/
theorem IsHierarchicalPoset.upperClosure_finset_eq [DecidableEq P] {S A : Finset P} {h : ℕ}
    (hmin : ∀ y ∈ S, h ≤ strictPointHeight y) (hex : ∃ y ∈ S, strictPointHeight y = h)
    (hA : (A : Set P) = (upperClosure (S : Set P) : Set P)) :
    A = (S ∩ heightLayer P h) ∪ (Finset.Ico (h + 1) (posetDepth P)).biUnion (heightLayer P) := by
  apply Finset.coe_injective
  rw [hA, IsHierarchicalPoset.coe_upperClosure_eq (S := (S : Set P)) hmin hex,
    Finset.coe_union, Finset.coe_inter, Finset.coe_biUnion]
  simp only [Finset.mem_coe]

/-- Cardinality of a finset `A` equal to `upperClosure (S : Set P)` when `h` is the minimum strict
point height attained on `S`. -/
theorem IsHierarchicalPoset.card_upperClosure_finset [DecidableEq P] {S A : Finset P} {h : ℕ}
    (hmin : ∀ y ∈ S, h ≤ strictPointHeight y) (hex : ∃ y ∈ S, strictPointHeight y = h)
    (hA : (A : Set P) = (upperClosure (S : Set P) : Set P)) :
    A.card = (S ∩ heightLayer P h).card +
      ∑ k ∈ Finset.Ico (h + 1) (posetDepth P), (heightLayer P k).card := by
  have hdisj_high :
      (Finset.Ico (h + 1) (posetDepth P) : Set ℕ).PairwiseDisjoint (heightLayer P) :=
    fun _ _ _ _ hne ↦ disjoint_heightLayer hne
  have hdisj_bot : Disjoint (S ∩ heightLayer P h)
      ((Finset.Ico (h + 1) (posetDepth P)).biUnion (heightLayer P)) :=
    Finset.disjoint_left.mpr fun z hzB hzH ↦ by
      have hzh := (Finset.mem_inter.mp hzB).2
      obtain ⟨k, hk, hzk⟩ := Finset.mem_biUnion.mp hzH
      rw [Finset.mem_Ico] at hk; rw [mem_heightLayer_iff] at hzh hzk; omega
  rw [IsHierarchicalPoset.upperClosure_finset_eq hmin hex hA,
    Finset.card_union_of_disjoint hdisj_bot, Finset.card_biUnion hdisj_high]

/-- Cardinality of `upperClosure S` in a hierarchical poset when `h` is the minimum strict point
height attained on `S`. -/
theorem IsHierarchicalPoset.natCard_upperClosure_eq {S : Set P} {h : ℕ}
    (hmin : ∀ y ∈ S, h ≤ strictPointHeight y) (hex : ∃ y ∈ S, strictPointHeight y = h) :
    Nat.card (upperClosure S : Set P) =
      Nat.card ↥(S ∩ (heightLayer P h : Set P)) +
        ∑ k ∈ Finset.Ico (h + 1) (posetDepth P), (heightLayer P k).card := by
  classical
  let Sf : Finset P := Finset.univ.filter (· ∈ S)
  let A : Finset P := Finset.univ.filter (· ∈ (upperClosure S : Set P))
  have hSf_coe : (Sf : Set P) = S := by ext z; simp [Sf]
  have hA_coe : (A : Set P) = (upperClosure (Sf : Set P) : Set P) := by
    rw [hSf_coe]; ext z; simp [A]
  have hbot_coe :
      ((Sf ∩ heightLayer P h : Finset P) : Set P) = S ∩ (heightLayer P h : Set P) := by
    rw [Finset.coe_inter, hSf_coe]
  rw [show (upperClosure S : Set P) = (A : Set P) from by rw [hA_coe, hSf_coe],
    Nat.card_coe_set_eq, Set.ncard_coe_finset, ← hbot_coe, Nat.card_coe_set_eq,
    Set.ncard_coe_finset]
  obtain ⟨y₀, hy₀, hy₀h⟩ := hex
  exact IsHierarchicalPoset.card_upperClosure_finset
    (fun y hy ↦ hmin y (hSf_coe ▸ hy)) ⟨y₀, by rw [← Finset.mem_coe, hSf_coe]; exact hy₀, hy₀h⟩
    hA_coe

end HierarchicalClosures

/-! ### Duality, induced subposets, and order-isomorphism invariance -/

section DualityAndSubposet

variable {P : Type*} [PartialOrder P] [Fintype P]

/-- In a hierarchical finite poset `P`, dualizing flips strict point height across
`posetDepth P - 1`. -/
theorem IsHierarchicalPoset.strictPointHeight_toDual [IsHierarchicalPoset P] (x : P) :
    strictPointHeight (OrderDual.toDual x) = posetDepth P - 1 - strictPointHeight x := by
  rw [strictPointHeight_toDual_eq_strictPointDepth]
  refine le_antisymm ?_ ?_
  · -- Step 1: splice an attaining chain below `x` with `x` and any chain above `x`
    rw [strictPointDepth_def]
    refine csSup_le ⟨0, Nat.zero_le _, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩ ?_
    rintro m ⟨_, g, hglt, hg⟩
    obtain ⟨f, hflt, hf⟩ := exists_strictMono_lt_strictPointHeight x
    let h := strictPointHeight x
    let s : Fin (h + 1) → P := fun j ↦ if hj : j.val < h then f ⟨j.val, hj⟩ else x
    have hs_mono : StrictMono s := fun j₁ j₂ hj ↦ by
      dsimp only [s]; have hjv : j₁.val < j₂.val := hj
      by_cases h₁ : j₁.val < h <;> by_cases h₂ : j₂.val < h <;> simp only [h₁, h₂, ↓reduceDIte]
      · exact hf (Fin.mk_lt_mk.mpr hjv)
      · exact hflt ⟨j₁.val, h₁⟩
      · exfalso; omega
      · exfalso; have := j₁.isLt; have := j₂.isLt; omega
    have hs_le : ∀ j, s j ≤ x := fun j ↦ by
      dsimp only [s]; split_ifs with hj
      · exact (hflt ⟨j.val, hj⟩).le
      · exact le_rfl
    let c : Fin ((h + 1) + m) → P := fun j ↦
      if hj : j.val < h + 1 then s ⟨j.val, hj⟩ else g ⟨j.val - (h + 1), by have := j.isLt; omega⟩
    have hc_mono : StrictMono c := fun j₁ j₂ hj ↦ by
      dsimp only [c]; have hjv : j₁.val < j₂.val := hj
      by_cases h₁ : j₁.val < h + 1 <;> by_cases h₂ : j₂.val < h + 1 <;>
        simp only [h₁, h₂, ↓reduceDIte]
      · exact hs_mono (Fin.mk_lt_mk.mpr hjv)
      · exact lt_of_le_of_lt (hs_le ⟨j₁.val, h₁⟩) (hglt _)
      · exfalso; omega
      · exact hg (Fin.mk_lt_mk.mpr (by omega))
    have hc_le : h + 1 + m ≤ posetDepth P :=
      le_csSup (posetDepth_set_bddAbove P) ⟨hc_mono.card_le_fintype_card, c, hc_mono⟩
    omega
  · -- Step 2: pick one representative from each higher layer to build a strict chain above `x`
    let h := strictPointHeight x
    let m := posetDepth P - 1 - h
    have hx_lt : h < posetDepth P := strictPointHeight_lt_posetDepth x
    have hlayer : ∀ i : Fin m, (heightLayer P (h + 1 + i.val)).Nonempty := fun i ↦
      heightLayer_nonempty_of_lt_posetDepth (by omega)
    let g : Fin m → P := fun i ↦ (hlayer i).choose
    have hg_height : ∀ i, strictPointHeight (g i) = h + 1 + i.val := fun i ↦
      mem_heightLayer_iff.mp (hlayer i).choose_spec
    exact le_strictPointDepth_of_strictMono
      (fun i ↦ IsHierarchicalPoset.lt_of_strictPointHeight_lt
        (by rw [hg_height i]; change h < _; omega))
      fun i j hij ↦ IsHierarchicalPoset.lt_of_strictPointHeight_lt (by
        rw [hg_height i, hg_height j]; have : i.val < j.val := hij; omega)

/-- Membership characterization for height layers of `Pᵒᵈ` when `P` is hierarchical and
`h < posetDepth P`. -/
theorem IsHierarchicalPoset.toDual_mem_heightLayer_orderDual_iff [IsHierarchicalPoset P]
    {h : ℕ} (hh : h < posetDepth P) {x : P} :
    OrderDual.toDual x ∈ heightLayer Pᵒᵈ h ↔ x ∈ heightLayer P (posetDepth P - 1 - h) := by
  rw [mem_heightLayer_iff, mem_heightLayer_iff, IsHierarchicalPoset.strictPointHeight_toDual]
  have hx := strictPointHeight_lt_posetDepth x; omega

/-- Height-layer cardinality symmetry under order duality for hierarchical finite posets. -/
theorem IsHierarchicalPoset.card_heightLayer_orderDual [IsHierarchicalPoset P]
    {h : ℕ} (hh : h < posetDepth P) :
    (heightLayer Pᵒᵈ h).card = (heightLayer P (posetDepth P - 1 - h)).card := by
  refine Finset.card_bij (fun u _ ↦ OrderDual.ofDual u) (fun u hu ↦ ?_)
    (fun _ _ _ _ heq ↦ OrderDual.ofDual_inj.mp heq) (fun x hx ↦ ?_)
  · exact (IsHierarchicalPoset.toDual_mem_heightLayer_orderDual_iff hh).mp hu
  · exact ⟨OrderDual.toDual x,
      (IsHierarchicalPoset.toDual_mem_heightLayer_orderDual_iff hh).mpr hx, rfl⟩

/-- The order dual of a hierarchical finite poset is hierarchical. -/
instance (priority := 100) IsHierarchicalPoset.instOrderDual [IsHierarchicalPoset P] :
    IsHierarchicalPoset Pᵒᵈ where
  le_of_mem_heightLayer h u v hu hv := by
    rw [mem_heightLayer_iff] at hu hv
    have hu' : strictPointHeight (OrderDual.toDual (OrderDual.ofDual u)) = h := hu
    have hv' : strictPointHeight (OrderDual.toDual (OrderDual.ofDual v)) = h + 1 := hv
    rw [IsHierarchicalPoset.strictPointHeight_toDual] at hu' hv'
    have hlu := strictPointHeight_lt_posetDepth (OrderDual.ofDual u)
    have hlv := strictPointHeight_lt_posetDepth (OrderDual.ofDual v)
    change OrderDual.ofDual v ≤ OrderDual.ofDual u
    exact IsHierarchicalPoset.le_of_strictPointHeight_lt (by omega)

/-- Peeling `heightLayer P 0` from a hierarchical poset yields a hierarchical subposet. -/
theorem IsHierarchicalPoset.subtype_pos [IsHierarchicalPoset P]
    [Fintype {x : P // 0 < strictPointHeight x}] :
    IsHierarchicalPoset {x : P // 0 < strictPointHeight x} where
  le_of_mem_heightLayer _ x y hx hy := by
    rw [mem_heightLayer_subtype_pos_iff, mem_heightLayer_iff] at hx hy
    exact IsHierarchicalPoset.le_of_strictPointHeight_lt (P := P) (by omega)

/-- A finite poset `P` is hierarchical if `heightLayer P 0` lies below `heightLayer P 1` and the
peeled subposet `{x : P // 0 < strictPointHeight x}` is hierarchical. -/
theorem isHierarchicalPoset_of_layerZero_of_subtype_pos
    [Fintype {x : P // 0 < strictPointHeight x}]
    (h01 : ∀ x ∈ heightLayer P 0, ∀ y ∈ heightLayer P 1, x ≤ y)
    (hsub : IsHierarchicalPoset {x : P // 0 < strictPointHeight x}) :
    IsHierarchicalPoset P where
  le_of_mem_heightLayer h x y hx hy := by
    rcases h with _ | k
    · exact h01 x hx y hy
    · have hxpos : 0 < strictPointHeight x := by rw [mem_heightLayer_iff.mp hx]; omega
      have hypos : 0 < strictPointHeight y := by rw [mem_heightLayer_iff.mp hy]; omega
      exact hsub.le_of_mem_heightLayer
        ((mem_heightLayer_subtype_pos_iff (x := ⟨x, hxpos⟩)).mpr hx)
        ((mem_heightLayer_subtype_pos_iff (x := ⟨y, hypos⟩)).mpr hy)

end DualityAndSubposet

end Order

namespace OrderIso

open Order

private lemma isHierarchicalPoset_of_orderIso {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) (hP : IsHierarchicalPoset P) :
    IsHierarchicalPoset Q where
  le_of_mem_heightLayer _ x y hx hy := by
    rw [mem_heightLayer_iff] at hx hy
    have hlt : strictPointHeight (e.symm x) < strictPointHeight (e.symm y) := by
      rw [e.symm.strictPointHeight_apply, e.symm.strictPointHeight_apply, hx, hy]
      exact Nat.lt_succ_self _
    simpa only [e.apply_symm_apply] using e.monotone (hP.le_of_strictPointHeight_lt hlt)

/-- Being a hierarchical finite poset is invariant under order isomorphism. -/
theorem isHierarchicalPoset_iff {P Q : Type*} [PartialOrder P] [Fintype P]
    [PartialOrder Q] [Fintype Q] (e : P ≃o Q) :
    IsHierarchicalPoset P ↔ IsHierarchicalPoset Q :=
  ⟨isHierarchicalPoset_of_orderIso e, isHierarchicalPoset_of_orderIso e.symm⟩

end OrderIso

namespace Order

/-- A finite poset `P` is hierarchical if and only if its order dual `Pᵒᵈ` is hierarchical. -/
theorem isHierarchicalPoset_orderDual_iff {P : Type*} [PartialOrder P] [Fintype P] :
    IsHierarchicalPoset Pᵒᵈ ↔ IsHierarchicalPoset P := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  let e : Pᵒᵈᵒᵈ ≃o P :=
    { toFun := fun x ↦ OrderDual.ofDual (OrderDual.ofDual x)
      invFun := fun x ↦ OrderDual.toDual (OrderDual.toDual x)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (e.isHierarchicalPoset_iff).mp inferInstance

/-! ### KLYM transfer, linear orders, and concrete separation witnesses -/

section ClassesAndWitnesses

/-- Every hierarchical finite poset is a KLYM poset (and hence a Sperner poset). -/
theorem IsHierarchicalPoset.toIsKlymPoset {P : Type*} [PartialOrder P] [Fintype P]
    [IsHierarchicalPoset P] : IsKlymPoset P where
  sum_inv_card_heightLayer_le_one A hA := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    · have hconst : ∀ x ∈ A, strictPointHeight x = strictPointHeight x₀ := fun x hx ↦ by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hA hx hx₀ (fun h ↦ hne (congrArg strictPointHeight h))
            (IsHierarchicalPoset.le_of_strictPointHeight_lt hlt)
        · exact hA hx₀ hx (fun h ↦ hne (congrArg strictPointHeight h).symm)
            (IsHierarchicalPoset.le_of_strictPointHeight_lt hgt)
      have hsub : A ⊆ heightLayer P (strictPointHeight x₀) := fun x hx ↦
        mem_heightLayer_iff.mpr (hconst x hx)
      have hpos : (0 : ℚ) < (heightLayer P (strictPointHeight x₀)).card :=
        Nat.cast_pos.mpr (card_heightLayer_strictPointHeight_pos x₀)
      calc
        ∑ x ∈ A, ((heightLayer P (strictPointHeight x)).card : ℚ)⁻¹
          = ∑ _ ∈ A, ((heightLayer P (strictPointHeight x₀)).card : ℚ)⁻¹ :=
              Finset.sum_congr rfl fun x hx ↦ by rw [hconst x hx]
        _ = (A.card : ℚ) / (heightLayer P (strictPointHeight x₀)).card := by
              rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
        _ ≤ ((heightLayer P (strictPointHeight x₀)).card : ℚ) /
              (heightLayer P (strictPointHeight x₀)).card :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hpos.le
        _ = 1 := div_self hpos.ne'

/-- Every finite linear order is a hierarchical poset. -/
theorem IsHierarchicalPoset.of_linearOrder {P : Type*} [LinearOrder P] [Fintype P] :
    IsHierarchicalPoset P := by
  refine ⟨fun _ x y hx hy ↦ (le_total x y).resolve_right fun hyx ↦ ?_⟩
  have hle := strictPointHeight_monotone hyx
  rw [mem_heightLayer_iff.mp hx, mem_heightLayer_iff.mp hy] at hle; omega

private lemma strictPointHeight_bool_prod :
    strictPointHeight ((false, false) : Bool × Bool) = 0 ∧
      strictPointHeight ((false, true) : Bool × Bool) = 1 ∧
      strictPointHeight ((true, false) : Bool × Bool) = 1 ∧
      strictPointHeight ((true, true) : Bool × Bool) = 2 := by
  have h00 : strictPointHeight ((false, false) : Bool × Bool) = 0 :=
    strictPointHeight_eq_zero_iff_isMin.mpr fun ⟨a, b⟩ _ ↦ by
      cases a <;> cases b <;> exact ⟨Bool.false_le _, Bool.false_le _⟩
  have h01_ge : 1 ≤ strictPointHeight ((false, true) : Bool × Bool) := by
    have hlt : ((false, false) : Bool × Bool) < (false, true) :=
      lt_of_le_of_ne ⟨le_rfl, Bool.false_le _⟩ (by decide)
    simpa [h00] using strictPointHeight_strict_mono hlt
  have h11_ge : strictPointHeight ((false, true) : Bool × Bool) + 1 ≤
      strictPointHeight ((true, true) : Bool × Bool) := by
    have hlt2 : ((false, true) : Bool × Bool) < (true, true) :=
      lt_of_le_of_ne ⟨Bool.false_le _, le_rfl⟩ (by decide)
    exact strictPointHeight_strict_mono hlt2
  have h11_le : strictPointHeight ((true, true) : Bool × Bool) ≤ 2 := by
    obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight ((true, true) : Bool × Bool)
    have hwt : ∀ {u v : Bool × Bool}, u < v →
        (if u.1 then 1 else 0) + (if u.2 then 1 else 0) <
          (if v.1 then 1 else 0) + (if v.2 then 1 else 0) := fun {u v} huv ↦ by
      have hle := huv.le; have hne := huv.ne
      rcases u with ⟨a1, b1⟩; rcases v with ⟨a2, b2⟩
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;>
        simp only [Prod.mk_le_mk, ne_eq, Prod.mk.injEq] at hle hne <;>
        revert hle hne <;> decide
    let g : Fin (strictPointHeight ((true, true) : Bool × Bool)) → Fin 2 := fun i ↦
      ⟨(if (f i).1 then 1 else 0) + (if (f i).2 then 1 else 0), hwt (hlt i)⟩
    have hg : StrictMono g := fun _ _ hij ↦ Fin.mk_lt_mk.mpr (hwt (hf hij))
    simpa using Fintype.card_le_of_injective g hg.injective
  have hswap : strictPointHeight ((true, false) : Bool × Bool) =
      strictPointHeight ((false, true) : Bool × Bool) :=
    (OrderIso.prodComm (α := Bool) (β := Bool)).strictPointHeight_apply (false, true)
  exact ⟨h00, by omega, by omega, by omega⟩

/-- Non-vacuity witness: the nontrivial non-linear `3`-level Boolean diamond `Bool × Bool` is a
hierarchical poset. -/
theorem isHierarchicalPoset_bool_prod : IsHierarchicalPoset (Bool × Bool) := by
  obtain ⟨h00, h01, h10, h11⟩ := strictPointHeight_bool_prod
  rw [isHierarchicalPoset_iff]
  rintro h ⟨a, b⟩ ⟨c, d⟩ hx hy; rw [mem_heightLayer_iff] at hx hy
  cases a <;> cases b <;> cases c <;> cases d <;> simp only [h00, h01, h10, h11] at hx hy
  all_goals first | (exfalso; omega) | decide

/-- Witness: the `3`-element pointed chain `WithBot (Fin 2)` is a hierarchical poset. -/
theorem isHierarchicalPoset_withBot_fin_two : IsHierarchicalPoset (WithBot (Fin 2)) :=
  IsHierarchicalPoset.of_linearOrder

/-- Non-vacuity witness: the nontrivial non-linear `3`-element V-poset `WithBot (Unit ⊕ Unit)` is
a hierarchical poset. -/
theorem isHierarchicalPoset_withBot_unit_sum_unit :
    IsHierarchicalPoset (WithBot (Unit ⊕ Unit)) := by
  have hno : ∀ v u : Unit ⊕ Unit, ¬ (v < u) := by rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) <;> simp
  have hheight : ∀ x : WithBot (Unit ⊕ Unit), strictPointHeight x = if x = ⊥ then 0 else 1 := by
    intro x
    cases x with
    | bot => simp only [↓reduceIte]; exact strictPointHeight_eq_zero_iff_isMin.mpr isMin_bot
    | coe u =>
      simp only [WithBot.coe_ne_bot, ↓reduceIte]
      refine le_antisymm ?_ ?_
      · obtain ⟨f, hlt, hf⟩ := exists_strictMono_lt_strictPointHeight (↑u : WithBot (Unit ⊕ Unit))
        have hbot : ∀ i, f i = ⊥ := fun i ↦ by
          have hi := hlt i
          rcases hfi : f i with _ | v
          · rfl
          · rw [hfi] at hi; exact (hno v u (WithBot.coe_lt_coe.mp hi)).elim
        by_contra hgt
        have h01 : f ⟨0, by omega⟩ < f ⟨1, by omega⟩ := hf (Fin.mk_lt_mk.mpr (by omega))
        rw [hbot _, hbot _] at h01; exact lt_irrefl _ h01
      · have h0 : strictPointHeight (⊥ : WithBot (Unit ⊕ Unit)) = 0 :=
          strictPointHeight_eq_zero_iff_isMin.mpr isMin_bot
        have hstep := strictPointHeight_strict_mono (WithBot.bot_lt_coe u); omega
  rw [isHierarchicalPoset_iff]
  intro h x y hx hy; rw [mem_heightLayer_iff] at hx hy
  cases x with
  | bot => exact bot_le
  | coe u =>
    exfalso
    cases y with
    | bot => simp [hheight] at hx hy
    | coe v => simp [hheight] at hx hy; omega

/-- Separation witness: the `3`-element Sperner poset `Bool ⊕ Unit` is *not* hierarchical. -/
theorem not_isHierarchicalPoset_bool_sum_unit : ¬ IsHierarchicalPoset (Bool ⊕ Unit) := fun hH ↦ by
  have hfalse : strictPointHeight (false : Bool) = 0 :=
    strictPointHeight_eq_zero_iff_isMin.mpr isMin_bot
  have htrue : strictPointHeight (true : Bool) = 1 := by
    refine le_antisymm ?_ ?_
    · have hlt := strictPointHeight_lt_card (true : Bool)
      simp only [Fintype.card_bool] at hlt; omega
    · have hstep := strictPointHeight_strict_mono (show false < true by decide); omega
  have hunit : strictPointHeight () = 0 :=
    strictPointHeight_eq_zero_iff_isMin.mpr fun _ _ ↦ le_rfl
  exact Sum.not_inr_le_inl (hH.le_of_mem_heightLayer
    (mem_heightLayer_iff.mpr (by rw [strictPointHeight_inr, hunit]))
    (mem_heightLayer_iff.mpr (by rw [strictPointHeight_inl, htrue])))

end ClassesAndWitnesses

end Order

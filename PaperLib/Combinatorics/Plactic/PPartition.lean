/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.OrderPolytope.Ehrhart
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Combinatorics.Young.Kostka

/-!
# Labeled $(P, \omega)$-Partitions, Polynomiality, and Semistandard Young Tableaux

This module develops **Stanley's general labeled $(P, \omega)$-partition theorem** for an arbitrary
partial order `P` and arbitrary bijection `ω : P ≃ Fin n` (without assuming `ω` is a natural
labeling), proves rationality of its generating series and explicit polynomiality of the count,
and applies the theory to semistandard Young tableaux of bounded alphabet.

## Main declarations

- `Order.IsPPartition`, `Order.BoundedPPartition`, `Order.pPartitionCount`,
  `Order.pPartitionSeries`: labeled $(P, \omega)$-partitions, bounded counts
  $\Omega_{P, \omega}(m)$, and generating series $\sum_{m \ge 0} \Omega_{P, \omega}(m) X^m$.
- `Order.boundedPPartitionEquivSigmaCompatible`, `Order.pPartitionCount_eq_sum_choose`,
  `Order.one_sub_X_pow_mul_pPartitionSeries_eq_posetEulerianPoly`: Stanley's bijection onto
  $\sigma$-compatible pairs over $\sigma \in \mathcal{L}(P, \omega)$, binomial formula, and
  Eulerian identity $(1 - X)^{n + 1} \sum_{m \ge 0} \Omega_{P, \omega}(m) X^m = W_{P, \omega}(X)$.
- `Order.jordanHolderSet_nonempty`, `Order.pPartitionPoly`, `Order.pPartitionPoly_eval_nat`,
  `Order.natDegree_pPartitionPoly`, `Order.leadingCoeff_pPartitionPoly`,
  `Order.leadingCoeff_pPartitionPoly_pos`: nonemptiness of $\mathcal{L}(P, \omega)$ and the
  explicit degree-$n$ rational polynomial `Order.pPartitionPoly P ω`.
- `YoungDiagram.rowRightToLeftLabeling`, `YoungDiagram.boundedSSYTEquivBoundedPPartition`,
  `YoungDiagram.card_boundedSSYT_eq_pPartitionCount`,
  `YoungDiagram.card_boundedSSYT_eq_pPartitionPoly`, `YoungDiagram.shiftedSSYTEquivBoundedSSYT`,
  `YoungDiagram.card_boundedSSYT_ofPartition_ones`: right-to-left row labeling of Young diagrams,
  bijection with `TauCeti.BoundedSSYT (m + 1) μ`, shifted-alphabet bijection, and single-column
  count $\binom{m}{k}$.
- `Order.pPartitionCount_fin_two_swap`, `YoungDiagram.pPartitionCount_two_one`: concrete
  witnesses on `Fin 2` with `Equiv.swap 0 1` and on the `(2, 1)` Young diagram.

## References

* R. P. Stanley, *Ordered Structures and Partitions*, Mem. Amer. Math. Soc. 119 (1972).
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge (2012), Section 3.15.
* Bruce E. Sagan, Alexander N. Wilson, *Centralizers in the plactic monoid*, arXiv:2410.20460
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Nat Polynomial

private def orderEmbeddingEquivPowersetCard (n m : ℕ) :
    (Fin n ↪o Fin m) ≃ {s : Finset (Fin m) // s ∈ (Finset.univ : Finset (Fin m)).powersetCard n}
  where
  toFun e :=
    ⟨Finset.univ.map e.toEmbedding, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩⟩
  invFun s := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  left_inv e :=
    (Finset.orderEmbOfFin_unique' _ fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩).symm
  right_inv s := by ext x; simp [Finset.map_orderEmbOfFin_univ]

private lemma natCard_orderEmbedding_fin (n m : ℕ) : Nat.card (Fin n ↪o Fin m) = m.choose n := by
  rw [Nat.card_congr (orderEmbeddingEquivPowersetCard n m), Nat.card_eq_fintype_card,
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

namespace Order

/-! ### Labeled $(P, \omega)$-partitions -/

section PPartitionDefs

/-- A function $f : P \to \mathbb{N}$ on a partially ordered set $P$ equipped with a bijection
$\omega : P \simeq \mathrm{Fin}\, n$ is a $(P, \omega)$-partition if it is antitone
($x \le y \implies f(y) \le f(x)$) and strictly reverses order along descents of $\omega$
($x \le y$ and $\omega(y) < \omega(x) \implies f(y) < f(x)$). -/
def IsPPartition {P : Type*} [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (f : P → ℕ) : Prop :=
  (∀ ⦃x y : P⦄, x ≤ y → f y ≤ f x) ∧ (∀ ⦃x y : P⦄, x ≤ y → ω y < ω x → f y < f x)

/-- Definitional characterization of `Order.IsPPartition`. -/
theorem isPPartition_def {P : Type*} [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (f : P → ℕ) :
    IsPPartition ω f =
      ((∀ ⦃x y : P⦄, x ≤ y → f y ≤ f x) ∧ (∀ ⦃x y : P⦄, x ≤ y → ω y < ω x → f y < f x)) := rfl

@[simp, grind =]
lemma isPPartition_iff {P : Type*} [PartialOrder P] {n : ℕ} {ω : P ≃ Fin n} {f : P → ℕ} :
    IsPPartition ω f ↔
      (∀ ⦃x y : P⦄, x ≤ y → f y ≤ f x) ∧ (∀ ⦃x y : P⦄, x ≤ y → ω y < ω x → f y < f x) := Iff.rfl

/-- Bounded $(P, \omega)$-partitions taking values in `{0, ..., m}` (encoded as `Fin (m + 1)`). -/
abbrev BoundedPPartition (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (m : ℕ) : Type _ :=
  {f : P → Fin (m + 1) // IsPPartition ω (fun x ↦ (f x : ℕ))}

/-- Bounded $(P, \omega)$-partitions form a finite type. -/
instance instFiniteBoundedPPartition (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n)
    (m : ℕ) : Finite (BoundedPPartition P ω m) := by
  have : Finite P := Finite.of_equiv (Fin n) ω.symm; exact Subtype.finite

/-- The number of bounded $(P, \omega)$-partitions taking values in `{0, ..., m}`. -/
noncomputable def pPartitionCount (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n)
    (m : ℕ) : ℕ := Nat.card (BoundedPPartition P ω m)

/-- Definitional characterization of `Order.pPartitionCount`. -/
theorem pPartitionCount_def (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (m : ℕ) :
    pPartitionCount P ω m = Nat.card (BoundedPPartition P ω m) := rfl

/-- The formal power series $\sum_{m \ge 0} \Omega_{P, \omega}(m) X^m$ in
$\mathbb{R}\llbracket X \rrbracket$ enumerating bounded $(P, \omega)$-partitions. -/
noncomputable def pPartitionSeries (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    PowerSeries ℝ := PowerSeries.mk fun m ↦ (pPartitionCount P ω m : ℝ)

/-- Definitional characterization of `Order.pPartitionSeries`. -/
theorem pPartitionSeries_def (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    pPartitionSeries P ω = PowerSeries.mk fun m ↦ (pPartitionCount P ω m : ℝ) := rfl

@[simp, grind =]
lemma coeff_pPartitionSeries (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (m : ℕ) :
    PowerSeries.coeff m (pPartitionSeries P ω) = (pPartitionCount P ω m : ℝ) := by
  rw [pPartitionSeries_def, PowerSeries.coeff_mk]

/-- Reindexing the codomain of a labeling along `finCongr` preserves `Order.IsPPartition`. -/
theorem isPPartition_trans_finCongr {P : Type*} [PartialOrder P] {n k : ℕ} (hn : n = k)
    (ω : P ≃ Fin n) (f : P → ℕ) :
    IsPPartition (ω.trans (finCongr hn)) f ↔ IsPPartition ω f := by subst hn; rfl

/-- Reindexing the codomain of a labeling along `finCongr` preserves `Order.pPartitionCount`. -/
theorem pPartitionCount_trans_finCongr {P : Type*} [PartialOrder P] {n k : ℕ} (hn : n = k)
    (ω : P ≃ Fin n) (m : ℕ) :
    pPartitionCount P (ω.trans (finCongr hn)) m = pPartitionCount P ω m := by subst hn; rfl

end PPartitionDefs

/-! ### $\sigma$-compatible sequences and Stanley's $(P, \omega)$-partition theorem -/

section SigmaCompatibleBijection

attribute [local instance] Equiv.Perm.instDecidablePredIsDescentAt

private lemma orderEmbedding_add_sub_le {n m : ℕ} (e : Fin n ↪o Fin m) {a b : Fin n}
    (hab : a ≤ b) : (e a : ℕ) + ((b : ℕ) - (a : ℕ)) ≤ (e b : ℕ) := by
  have haux : ∀ k (hk : k ≤ (b : ℕ)), (a : ℕ) ≤ k →
      (e a : ℕ) + (k - (a : ℕ)) ≤ (e ⟨k, hk.trans_lt b.isLt⟩ : ℕ) := fun k hk hak ↦ by
    induction k, hak using Nat.le_induction with
    | base => simp
    | succ k hak ih =>
      have hlt : (e ⟨k, (Nat.lt_of_succ_le hk).trans b.isLt⟩ : ℕ) <
          (e ⟨k + 1, hk.trans_lt b.isLt⟩ : ℕ) :=
        Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self k)))
      have ih' := ih (Nat.le_of_succ_le hk); omega
  simpa using haux b le_rfl hab

private lemma orderEmbedding_val_ge {n m : ℕ} (e : Fin n ↪o Fin m) (i : Fin n) :
    (i : ℕ) ≤ (e i : ℕ) := by
  have hz := orderEmbedding_add_sub_le e (a := ⟨0, Nat.zero_lt_of_lt i.isLt⟩) (b := i)
    (Fin.le_def.mpr (Nat.zero_le _))
  simp only [Nat.sub_zero] at hz; omega

private def ascentPrefixCount {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (i : ℕ) - (σ.descentSet.filter (· < i)).card

private lemma descentPrefixCount_le_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (σ.descentSet.filter (· < i)).card ≤ (i : ℕ) := by
  have hsub : (σ.descentSet.filter (· < i)).image Fin.val ⊆ Finset.range (i : ℕ) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hj).2)
  simpa only [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] using
    Finset.card_le_card hsub

private lemma ascentPrefixCount_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (hi : (i : ℕ) + 1 < n) :
    ascentPrefixCount σ ⟨(i : ℕ) + 1, hi⟩ =
      ascentPrefixCount σ i + if σ.IsDescentAt i then 0 else 1 := by
  let i' : Fin n := ⟨(i : ℕ) + 1, hi⟩
  have hlt : ∀ j : Fin n, j < i' ↔ j < i ∨ j = i := fun j ↦ by
    simp only [Fin.lt_def, Fin.ext_iff, i']; omega
  have hle := descentPrefixCount_le_val σ i
  have hset : σ.descentSet.filter (· < i') =
      if σ.IsDescentAt i then insert i (σ.descentSet.filter (· < i))
      else σ.descentSet.filter (· < i) := by
    ext j; split_ifs <;> simp only [Finset.mem_filter, Finset.mem_insert, hlt,
      Equiv.Perm.mem_descentSet_iff] <;> grind
  have hsucc : (σ.descentSet.filter (· < i')).card =
      (σ.descentSet.filter (· < i)).card + if σ.IsDescentAt i then 1 else 0 := by
    rw [hset]; split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · rw [add_zero]
  simp only [ascentPrefixCount] at hle ⊢
  change (i : ℕ) + 1 - (σ.descentSet.filter (· < i')).card = _
  split_ifs at hsucc ⊢ <;> omega

private lemma ascentPrefixCount_add_descentCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ascentPrefixCount σ i + σ.descentCount ≤ n - 1 := by
  have hsplit : (σ.descentSet.filter (· < i)).card + (σ.descentSet.filter fun j ↦ ¬ j < i).card =
      σ.descentCount := by
    rw [Equiv.Perm.descentCount_def]; exact Finset.card_filter_add_card_filter_not _
  have hsub : (σ.descentSet.filter fun j ↦ ¬ j < i).image Fin.val ⊆ Finset.Ico (i : ℕ) (n - 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    have hj' := Finset.mem_filter.mp hj
    rcases (Equiv.Perm.isDescentAt_iff σ j).mp
      ((Equiv.Perm.mem_descentSet_iff σ j).mp hj'.1) with ⟨hjlt, _⟩
    have hnot : ¬ (j : ℕ) < (i : ℕ) := hj'.2; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  have htail : (σ.descentSet.filter fun j ↦ ¬ j < i).card ≤ (n - 1) - (i : ℕ) :=
    ((Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
      (Finset.card_le_card hsub)).trans_eq (Nat.card_Ico _ _)
  have hle := descentPrefixCount_le_val σ i; have hi : (i : ℕ) < n := i.isLt
  simp only [ascentPrefixCount]; omega

private def sigmaCompatibleEquivOrderEmbedding {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    {h : Fin n → Fin (k + 1) // IsSigmaCompatible σ h} ≃
      (Fin n ↪o Fin (k + n - σ.descentCount)) where
  toFun h :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨(h.val i : ℕ) + ascentPrefixCount σ i, by
        have h1 : (h.val i : ℕ) ≤ k := Nat.le_of_lt_succ (h.val i).isLt
        have h2 := ascentPrefixCount_add_descentCount_le σ i
        have hi : (i : ℕ) < n := i.isLt; omega⟩)
      (by
        rcases n with _ | m
        · exact Subsingleton.strictMono _
        · refine Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_
          have hi : (i.castSucc : ℕ) + 1 < m + 1 := Nat.succ_lt_succ i.isLt
          have hc := isSigmaCompatible_iff.mp h.property; simp only [Fin.lt_def]
          rw [show i.succ = ⟨(i.castSucc : ℕ) + 1, hi⟩ from Fin.ext rfl,
            ascentPrefixCount_succ σ i.castSucc hi]
          by_cases hdes : σ.IsDescentAt i.castSucc
          · have hlt := hc.2 i.castSucc hi hdes; simp only [hdes, ↓reduceIte, add_zero]; omega
          · have hle := hc.1
              (show i.castSucc ≤ ⟨(i.castSucc : ℕ) + 1, hi⟩ from Fin.le_def.mpr (Nat.le_succ _))
            simp only [hdes, ↓reduceIte]; omega)
  invFun e :=
    ⟨fun i ↦ ⟨(e i : ℕ) - ascentPrefixCount σ i, by
      have hi : (i : ℕ) < n := i.isLt; let last : Fin n := ⟨n - 1, by omega⟩
      have hlast : (e i : ℕ) + ((n - 1) - (i : ℕ)) ≤ (e last : ℕ) := by
        simpa only [last] using
          orderEmbedding_add_sub_le e (a := i) (b := last) (Fin.le_def.mpr (by simp [last]; omega))
      have hlt : (e last : ℕ) < k + n - σ.descentCount := (e last).isLt
      have hdes_le : σ.descentCount ≤ n - 1 := σ.descentCount_le_pred
      have hpref_le : (σ.descentSet.filter (· < i)).card ≤ σ.descentCount := by
        rw [Equiv.Perm.descentCount_def]; exact Finset.card_filter_le _ _
      have hval_le := descentPrefixCount_le_val σ i; simp only [ascentPrefixCount]; omega⟩,
      isSigmaCompatible_iff.mpr
        ⟨by
          rcases n with _ | m
          · exact Subsingleton.monotone _
          · refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
            have hi : (i.castSucc : ℕ) + 1 < m + 1 := Nat.succ_lt_succ i.isLt
            simp only [Fin.le_def]; rw [show i.succ = ⟨(i.castSucc : ℕ) + 1, hi⟩ from Fin.ext rfl,
              ascentPrefixCount_succ σ i.castSucc hi]
            have hlt : (e i.castSucc : ℕ) < (e ⟨(i.castSucc : ℕ) + 1, hi⟩ : ℕ) :=
              e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self (i.castSucc : ℕ)))
            split_ifs <;> omega,
        fun i hi hdes ↦ by
          simp only [Fin.lt_def]; rw [ascentPrefixCount_succ σ i hi, ite_eq_left hdes, add_zero]
          have hlt : (e i : ℕ) < (e ⟨(i : ℕ) + 1, hi⟩ : ℕ) :=
            e.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self (i : ℕ)))
          have h0 := orderEmbedding_val_ge e i
          have ha : ascentPrefixCount σ i ≤ (i : ℕ) := Nat.sub_le _ _; omega⟩⟩
  left_inv h := by ext i; simp
  right_inv e := by
    ext i; simp only [OrderEmbedding.coe_ofStrictMono]
    have h0 := orderEmbedding_val_ge e i
    have ha : ascentPrefixCount σ i ≤ (i : ℕ) := Nat.sub_le _ _; omega

private lemma natCard_sigmaCompatible {n k : ℕ} (σ : Equiv.Perm (Fin n)) :
    Nat.card {h : Fin n → Fin (k + 1) // IsSigmaCompatible σ h} =
      (k + n - σ.descentCount).choose n := by
  rw [Nat.card_congr (sigmaCompatibleEquivOrderEmbedding (k := k) σ), natCard_orderEmbedding_fin]

/-- Sorting the reversed values `Fin.rev ∘ f.1 ∘ ω.symm` of a bounded $(P, \omega)$-partition
produces a permutation in the Jordan--H\"older set `Order.jordanHolderSet P ω`. -/
theorem sort_rev_mem_jordanHolderSet {P : Type*} [PartialOrder P] {n m : ℕ}
    (ω : P ≃ Fin n) (f : BoundedPPartition P ω m) :
    Tuple.sort (Fin.rev ∘ f.val ∘ ω.symm) ∈ jordanHolderSet P ω := by
  rw [mem_jordanHolderSet]; intro x y hxy
  set g : Fin n → Fin (m + 1) := Fin.rev ∘ f.val ∘ ω.symm; set σ := Tuple.sort g
  have hf := isPPartition_iff.mp f.property
  have hgxy : g (ω x) ≤ g (ω y) := by
    simpa only [g, Function.comp_apply, Equiv.symm_apply_apply, Fin.rev_le_rev] using
      Fin.le_def.mpr (hf.1 hxy.le)
  rcases eq_or_lt_of_le hgxy with heq | hlt
  · have hf_eq : f.val x = f.val y := Fin.rev_injective <| by
      simpa only [g, Function.comp_apply, Equiv.symm_apply_apply] using heq
    have hω_ne : ω x ≠ ω y := fun h ↦ hxy.ne (ω.injective h)
    have hω_lt : ω x < ω y := lt_of_le_of_ne (le_of_not_gt fun hgt ↦ by
      have hflt : (f.val y : ℕ) < (f.val x : ℕ) := hf.2 hxy.le hgt; omega) hω_ne
    have hle := ((Tuple.isStable_iff g σ).mp (Tuple.isStable_sort g) heq).mp hω_lt.le
    exact lt_of_le_of_ne hle fun h ↦ hω_ne (σ.symm.injective h)
  · by_contra hge
    have hmono : (g ∘ σ) (σ.symm (ω y)) ≤ (g ∘ σ) (σ.symm (ω x)) :=
      Tuple.monotone_sort g (le_of_not_gt hge)
    exact not_lt_of_ge (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hmono) hlt

/-- For any tuple `g : Fin n → Fin (k + 1)`, the sorted tuple `g ∘ Tuple.sort g` is compatible
with `Tuple.sort g`. -/
theorem isSigmaCompatible_comp_sort {n k : ℕ} (g : Fin n → Fin (k + 1)) :
    IsSigmaCompatible (Tuple.sort g) (g ∘ Tuple.sort g) := by
  rw [isSigmaCompatible_iff]; refine ⟨Tuple.monotone_sort g, fun i hi hdes ↦ ?_⟩
  rcases (Equiv.Perm.isDescentAt_iff (Tuple.sort g) i).mp hdes with ⟨_, hlt⟩
  have hle : (g ∘ Tuple.sort g) i ≤ (g ∘ Tuple.sort g) ⟨(i : ℕ) + 1, hi⟩ :=
    Tuple.monotone_sort g (Fin.le_def.mpr (Nat.le_succ (i : ℕ)))
  exact lt_of_le_of_ne hle fun heq ↦
    not_lt_of_ge (Tuple.isStable_sort g (Fin.le_def.mpr (Nat.le_succ (i : ℕ))) heq) hlt

/-- If `h : Fin n → Fin (k + 1)` is `σ`-compatible, then `σ` is a stable sort for `h ∘ σ.symm`. -/
theorem isStable_of_isSigmaCompatible {n k : ℕ} {σ : Equiv.Perm (Fin n)}
    {h : Fin n → Fin (k + 1)} (hcompat : IsSigmaCompatible σ h) :
    IsStable (h ∘ σ.symm) σ := by
  have hc := isSigmaCompatible_iff.mp hcompat; intro a b hab heq
  have hEq : h a = h b := by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using heq
  have haux : ∀ d (j : Fin n), (j : ℕ) = (a : ℕ) + d → j ≤ b → σ a ≤ σ j := fun d ↦ by
    induction d with
    | zero => intro j hj _; exact (Fin.ext (by omega) : j = a) ▸ le_rfl
    | succ d ih =>
      intro j hj hjb; let prev : Fin n := ⟨(a : ℕ) + d, by omega⟩
      have h1 := ih prev rfl (Fin.le_def.mpr (by simp [prev]; omega))
      have hval_eq : h prev = h j := le_antisymm (hc.1 (Fin.le_def.mpr (by simp [prev]; omega)))
        ((hc.1 hjb).trans (hEq.symm.le.trans (hc.1 (Fin.le_def.mpr (by simp [prev])))))
      refine h1.trans ?_; by_contra hgt
      have hprev_lt : (prev : ℕ) + 1 < n := by simp [prev]; omega
      have hj' : j = ⟨(prev : ℕ) + 1, hprev_lt⟩ := Fin.ext (by simp [prev]; omega)
      have hdes := (Equiv.Perm.isDescentAt_iff σ prev).mpr ⟨hprev_lt, hj' ▸ lt_of_not_ge hgt⟩
      exact (hj' ▸ hc.2 prev hprev_lt hdes).ne hval_eq
  exact haux ((b : ℕ) - (a : ℕ)) b (by omega) le_rfl

/-- Given `σ ∈ Order.jordanHolderSet P ω` and a `σ`-compatible tuple `h : Fin n → Fin (m + 1)`,
the function `x ↦ Fin.rev (h (σ.symm (ω x)))` is a $(P, \omega)$-partition. -/
theorem isPPartition_of_sigmaCompatible {P : Type*} [PartialOrder P] {n m : ℕ}
    (ω : P ≃ Fin n) {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ jordanHolderSet P ω)
    {h : Fin n → Fin (m + 1)} (hcompat : IsSigmaCompatible σ h) :
    IsPPartition ω (fun x ↦ (Fin.rev (h (σ.symm (ω x))) : ℕ)) := by
  have hc := isSigmaCompatible_iff.mp hcompat
  rw [isPPartition_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy hω ↦ ?_⟩
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact Fin.le_def.mp (Fin.rev_le_rev.mpr (hc.1 ((mem_jordanHolderSet.mp hσ) hlt).le))
  · have hxy_lt : x < y := lt_of_le_of_ne hxy fun heq ↦ hω.ne (congrArg ω heq.symm)
    have hab : σ.symm (ω x) < σ.symm (ω y) := (mem_jordanHolderSet.mp hσ) hxy_lt
    have hσba : σ (σ.symm (ω y)) < σ (σ.symm (ω x)) := by
      simpa only [Equiv.apply_symm_apply] using hω
    have hex : ∃ j : Fin n, (j : ℕ) + 1 < n ∧ σ.symm (ω x) ≤ j ∧ (j : ℕ) + 1 ≤ σ.symm (ω y) ∧
        σ.IsDescentAt j := by
      by_contra! hno
      have hstep : ∀ (k : ℕ) (hk : k ≤ (σ.symm (ω y) : ℕ)), (σ.symm (ω x) : ℕ) ≤ k →
          σ (σ.symm (ω x)) ≤ σ ⟨k, hk.trans_lt (σ.symm (ω y)).isLt⟩ := fun k hk hak ↦ by
        induction k, hak using Nat.le_induction with
        | base => exact le_rfl
        | succ k hak ih =>
          let j : Fin n := ⟨k, (Nat.lt_of_succ_le hk).trans (σ.symm (ω y)).isLt⟩
          have hjlt : (j : ℕ) + 1 < n := Nat.lt_of_le_of_lt hk (σ.symm (ω y)).isLt
          have h2 : σ j ≤ σ ⟨(j : ℕ) + 1, hjlt⟩ := by
            by_contra! hlt
            exact hno j hjlt (Fin.le_def.mpr hak) hk
              ((Equiv.Perm.isDescentAt_iff σ j).mpr ⟨hjlt, hlt⟩)
          exact (ih (Nat.le_of_succ_le hk)).trans h2
      exact not_lt_of_ge (hstep _ le_rfl hab.le) hσba
    obtain ⟨j, hj, haj, hjb, hdes⟩ := hex
    exact Fin.lt_def.mp (Fin.rev_lt_rev.mpr
      (lt_of_le_of_lt (hc.1 haj) (lt_of_lt_of_le (hc.2 j hj hdes) (hc.1 (Fin.le_def.mpr hjb)))))

/-- **Stanley's fundamental bijection for $(P, \omega)$-partitions**: for any partial order $P$,
any labeling $\omega : P \simeq \mathrm{Fin}\, n$, and any bound $m \in \mathbb{N}$, bounded
$(P, \omega)$-partitions in $\{0, \dots, m\}$ are in canonical bijection with pairs $(\sigma, h)$
where $\sigma \in \mathcal{L}(P, \omega)$ and $h : \mathrm{Fin}\, n \to \mathrm{Fin}\, (m + 1)$
is $\sigma$-compatible. -/
noncomputable def boundedPPartitionEquivSigmaCompatible {P : Type*} [PartialOrder P] {n : ℕ}
    (ω : P ≃ Fin n) (m : ℕ) :
    BoundedPPartition P ω m ≃
      Σ σ : jordanHolderSet P ω, {h : Fin n → Fin (m + 1) // IsSigmaCompatible σ.val h} where
  toFun f :=
    ⟨⟨Tuple.sort (Fin.rev ∘ f.val ∘ ω.symm), sort_rev_mem_jordanHolderSet ω f⟩,
      ⟨(Fin.rev ∘ f.val ∘ ω.symm) ∘ Tuple.sort (Fin.rev ∘ f.val ∘ ω.symm),
        isSigmaCompatible_comp_sort (Fin.rev ∘ f.val ∘ ω.symm)⟩⟩
  invFun p :=
    ⟨fun x ↦ Fin.rev (p.2.val (p.1.val.symm (ω x))),
      isPPartition_of_sigmaCompatible ω p.1.property p.2.property⟩
  left_inv f := by ext x; simp
  right_inv p := by
    rcases p with ⟨⟨σ, hσ⟩, ⟨h, hcompat⟩⟩
    have hcomp : Fin.rev ∘ (fun x ↦ Fin.rev (h (σ.symm (ω x)))) ∘ ω.symm = h ∘ σ.symm :=
      funext fun _ ↦ by simp
    have hsort : Tuple.sort (h ∘ σ.symm) = σ := by
      symm; refine Tuple.eq_sort_iff.mpr ⟨?_, isStable_of_isSigmaCompatible hcompat⟩
      simpa only [show (h ∘ σ.symm) ∘ σ = h from funext fun _ ↦ by simp] using
        (isSigmaCompatible_iff.mp hcompat).1
    have hmk : ∀ (τ : Equiv.Perm (Fin n)) (hτ : τ ∈ jordanHolderSet P ω)
        (f' : Fin n → Fin (m + 1)) (hf' : IsSigmaCompatible τ f'), τ = σ → f' = h →
        (⟨⟨τ, hτ⟩, ⟨f', hf'⟩⟩ :
          Σ s : jordanHolderSet P ω, {h : Fin n → Fin (m + 1) // IsSigmaCompatible s.val h}) =
          ⟨⟨σ, hσ⟩, ⟨h, hcompat⟩⟩ := by rintro _ _ _ _ rfl rfl; rfl
    refine hmk _ _ _ _ (by rw [hcomp, hsort]) (funext fun i ↦ by
      change (Fin.rev ∘ _ ∘ ω.symm) (Tuple.sort _ i) = h i; rw [hcomp, hsort]; simp)

@[simp]
theorem boundedPPartitionEquivSigmaCompatible_symm_apply {P : Type*} [PartialOrder P] {n : ℕ}
    (ω : P ≃ Fin n) (m : ℕ)
    (p : Σ σ : jordanHolderSet P ω, {h : Fin n → Fin (m + 1) // IsSigmaCompatible σ.val h})
    (x : P) :
    ((boundedPPartitionEquivSigmaCompatible ω m).symm p).val x =
      Fin.rev (p.2.val (p.1.val.symm (ω x))) := rfl

/-- **Stanley's binomial formula for $(P, \omega)$-partitions**: for any partial order $P$, any
labeling $\omega : P \simeq \mathrm{Fin}\, n$, and any $m \in \mathbb{N}$,
$\Omega_{P, \omega}(m) =
\sum_{\sigma \in \mathcal{L}(P, \omega)} \binom{m + n - \mathrm{des}(\sigma)}{n}$. -/
theorem pPartitionCount_eq_sum_choose (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n)
    (m : ℕ) :
    pPartitionCount P ω m = ∑ σ ∈ jordanHolderSet P ω, (m + n - σ.descentCount).choose n := by
  classical
  rw [pPartitionCount_def, Nat.card_congr (boundedPPartitionEquivSigmaCompatible ω m),
    Nat.card_eq_fintype_card, Fintype.card_sigma, Finset.univ_eq_attach,
    ← Finset.sum_attach (jordanHolderSet P ω) (fun σ ↦ (m + n - σ.descentCount).choose n)]
  exact Finset.sum_congr rfl fun σ _ ↦ by rw [← Nat.card_eq_fintype_card, natCard_sigmaCompatible]

private lemma one_sub_X_mul_choose_series (n : ℕ) :
    (1 - PowerSeries.X) * PowerSeries.mk (fun k ↦ ((k + (n + 1)).choose (n + 1) : ℝ)) =
      PowerSeries.mk (fun k ↦ ((k + n).choose n : ℝ)) := by
  ext k; rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp [Nat.choose_self]
  · rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_mk]
    have hpas : ((k + 1 + (n + 1)).choose (n + 1) : ℝ) =
        ((k + (n + 1)).choose n : ℝ) + ((k + (n + 1)).choose (n + 1) : ℝ) := by
      exact_mod_cast (show (k + 1 + (n + 1)).choose (n + 1) = _ by
        rw [show k + 1 + (n + 1) = (k + (n + 1)) + 1 by omega, Nat.choose_succ_succ])
    rw [show k + 1 + n = k + (n + 1) by omega, hpas, add_sub_cancel_right]

private lemma one_sub_X_pow_mul_choose_series (n : ℕ) :
    (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun k ↦ ((k + n).choose n : ℝ)) = 1 := by
  induction n with
  | zero =>
    ext k; rw [pow_one, sub_mul, one_mul, map_sub]
    rcases k with _ | k
    · simp
    · rw [← pow_one PowerSeries.X]; simp
  | succ n ih => rw [pow_succ, mul_assoc, one_sub_X_mul_choose_series, ih]

private lemma one_sub_X_pow_mul_shifted_choose_series {n d : ℕ} (hd : d ≤ n) :
    (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fun k ↦ ((k + n - d).choose n : ℝ)) =
      PowerSeries.X ^ d := by
  have hshift : PowerSeries.mk (fun k ↦ ((k + n - d).choose n : ℝ)) =
      PowerSeries.X ^ d * PowerSeries.mk (fun k ↦ ((k + n).choose n : ℝ)) := by
    ext k; rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']
    split_ifs with hdk
    · rw [PowerSeries.coeff_mk, show k - d + n = k + n - d by omega]
    · simp [Nat.choose_eq_zero_of_lt (show k + n - d < n by omega)]
  rw [hshift, ← mul_assoc, mul_comm ((1 - PowerSeries.X) ^ (n + 1)) (PowerSeries.X ^ d),
    mul_assoc, one_sub_X_pow_mul_choose_series, mul_one]

/-- **Stanley's generating function for $(P, \omega)$-partitions**: for any partial order $P$ and
any labeling $\omega : P \simeq \mathrm{Fin}\, n$,
$(1 - X)^{n + 1} \sum_{m \ge 0} \Omega_{P, \omega}(m) X^m = W_{P, \omega}(X)$ in
$\mathbb{R}\llbracket X \rrbracket$. -/
theorem one_sub_X_pow_mul_pPartitionSeries_eq_posetEulerianPoly (P : Type*) [PartialOrder P]
    {n : ℕ} (ω : P ≃ Fin n) :
    (1 - PowerSeries.X) ^ (n + 1) * pPartitionSeries P ω =
      (posetEulerianPoly P ω : PowerSeries ℝ) := by
  have hser : pPartitionSeries P ω =
      ∑ σ ∈ jordanHolderSet P ω,
        PowerSeries.mk (fun m ↦ ((m + n - σ.descentCount).choose n : ℝ)) := by
    ext m; rw [coeff_pPartitionSeries, pPartitionCount_eq_sum_choose, map_sum, Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [PowerSeries.coeff_mk]
  have hpoly : (posetEulerianPoly P ω : PowerSeries ℝ) =
      ∑ σ ∈ jordanHolderSet P ω, PowerSeries.X ^ σ.descentCount := by
    ext j; rw [Polynomial.coeff_coe, posetEulerianPoly_def, Polynomial.finsetSum_coeff, map_sum]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Polynomial.coeff_X_pow, PowerSeries.coeff_X_pow]
  rw [hser, Finset.mul_sum, hpoly]
  exact Finset.sum_congr rfl fun σ _ ↦
    one_sub_X_pow_mul_shifted_choose_series (σ.descentCount_le_pred.trans (Nat.sub_le n 1))

end SigmaCompatibleBijection

/-! ### Nonemptiness of $\mathcal{L}(P, \omega)$ and polynomiality of $\Omega_{P, \omega}(m)$ -/

section Polynomiality

/-- For any partial order $P$ and any labeling $\omega : P \simeq \mathrm{Fin}\, n$, the
Jordan--H\"older set $\mathcal{L}(P, \omega)$ is nonempty. -/
theorem jordanHolderSet_nonempty (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    (jordanHolderSet P ω).Nonempty := by
  have : Fintype P := Fintype.ofEquiv (Fin n) ω.symm
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension P
  have hc : Fintype.card P = n := (Fintype.card_congr ω).trans (Fintype.card_fin n)
  let e' : Fin n ≃ P := (finCongr hc.symm).trans e
  have he' : e'.IsLinearExtension := fun i j hij ↦ Fin.le_def.mpr (Fin.le_def.mp (he hij))
  have hstrict : StrictMono e'.symm := Equiv.isLinearExtension_iff_strictMono_symm.mp he'
  refine ⟨e'.trans ω, mem_jordanHolderSet.mpr fun i j hij ↦ ?_⟩
  simpa only [Equiv.symm_trans_apply, Equiv.symm_apply_apply] using hstrict hij

/-- The $(P, \omega)$-partition polynomial $\Omega_{P, \omega}(X) \in \mathbb{Q}[X]$, given
explicitly by
$\sum_{\sigma \in \mathcal{L}(P, \omega)} \frac{1}{n!} \prod_{k = 0}^{n - 1}
(X + n - \mathrm{des}(\sigma) - k)$. -/
noncomputable def pPartitionPoly (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) : ℚ[X] :=
  ∑ σ ∈ jordanHolderSet P ω,
    Polynomial.C ((n ! : ℚ)⁻¹) *
      (descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C ((n - σ.descentCount : ℕ) : ℚ))

/-- Definitional characterization of `Order.pPartitionPoly`. -/
theorem pPartitionPoly_def (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    pPartitionPoly P ω = ∑ σ ∈ jordanHolderSet P ω, Polynomial.C ((n ! : ℚ)⁻¹) *
      (descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C ((n - σ.descentCount : ℕ) : ℚ)) :=
  rfl

/-- At every natural number $m \in \mathbb{N}$, `Order.pPartitionPoly P ω` evaluates to
`Order.pPartitionCount P ω m`. -/
theorem pPartitionPoly_eval_nat (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) (m : ℕ) :
    (pPartitionPoly P ω).eval (m : ℚ) = (pPartitionCount P ω m : ℚ) := by
  rw [pPartitionPoly_def, Polynomial.eval_finsetSum, pPartitionCount_eq_sum_choose, Nat.cast_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hdes : σ.descentCount ≤ n := σ.descentCount_le_pred.trans (Nat.sub_le n 1)
  have hnat : m + (n - σ.descentCount) = m + n - σ.descentCount := by omega
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, ← Nat.cast_add, hnat,
    Nat.cast_choose_eq_descPochhammer_div ℚ (m + n - σ.descentCount) n, div_eq_inv_mul]

private lemma natDegree_descPochhammer_comp_shift {n : ℕ} (c : ℕ) :
    ((descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C (c : ℚ))).natDegree = n := by
  rw [Polynomial.natDegree_comp, descPochhammer_natDegree, Polynomial.natDegree_X_add_C, mul_one]

private lemma coeff_pPartitionPoly_nat (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    (pPartitionPoly P ω).coeff n = ((jordanHolderSet P ω).card : ℚ) / (n ! : ℚ) := by
  rw [pPartitionPoly_def, Polynomial.finsetSum_coeff]
  have hterm : ∀ σ : Equiv.Perm (Fin n), (Polynomial.C ((n ! : ℚ)⁻¹) *
      (descPochhammer ℚ n).comp
        (Polynomial.X + Polynomial.C ((n - σ.descentCount : ℕ) : ℚ))).coeff n =
      (n ! : ℚ)⁻¹ := fun σ ↦ by
    let q : ℚ[X] :=
      (descPochhammer ℚ n).comp (Polynomial.X + Polynomial.C ((n - σ.descentCount : ℕ) : ℚ))
    have hdeg : q.natDegree = n := natDegree_descPochhammer_comp_shift (n - σ.descentCount)
    have hlc : q.leadingCoeff = 1 := by
      rw [Polynomial.leadingCoeff_comp
          ((Polynomial.natDegree_X_add_C (((n - σ.descentCount : ℕ) : ℚ))).symm ▸ one_ne_zero),
        (monic_descPochhammer ℚ n).leadingCoeff, Polynomial.leadingCoeff_X_add_C, one_pow, one_mul]
    change (Polynomial.C ((n ! : ℚ)⁻¹) * q).coeff n = (n ! : ℚ)⁻¹
    rw [Polynomial.coeff_C_mul,
      show q.coeff n = q.coeff q.natDegree from congrArg (fun k ↦ q.coeff k) hdeg.symm,
      Polynomial.coeff_natDegree, hlc, mul_one]
  rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private lemma coeff_pPartitionPoly_of_gt (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n)
    {k : ℕ} (hk : n < k) : (pPartitionPoly P ω).coeff k = 0 := by
  rw [pPartitionPoly_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  have hdeg : ((descPochhammer ℚ n).comp
      (Polynomial.X + Polynomial.C ((n - σ.descentCount : ℕ) : ℚ))).natDegree < k := by
    rwa [natDegree_descPochhammer_comp_shift]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]

/-- The polynomial `Order.pPartitionPoly P ω` has degree equal to $n = |P|$. -/
theorem natDegree_pPartitionPoly (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    (pPartitionPoly P ω).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_pPartitionPoly_of_gt P ω hk) ?_
  rw [coeff_pPartitionPoly_nat]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (jordanHolderSet_nonempty P ω).card_pos.ne')
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))

/-- The leading coefficient of `Order.pPartitionPoly P ω` equals $|\mathcal{L}(P, \omega)| / n!$. -/
theorem leadingCoeff_pPartitionPoly (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    (pPartitionPoly P ω).leadingCoeff = ((jordanHolderSet P ω).card : ℚ) / (n ! : ℚ) := by
  rw [Polynomial.leadingCoeff, natDegree_pPartitionPoly, coeff_pPartitionPoly_nat]

/-- The leading coefficient of `Order.pPartitionPoly P ω` is strictly positive. -/
theorem leadingCoeff_pPartitionPoly_pos (P : Type*) [PartialOrder P] {n : ℕ} (ω : P ≃ Fin n) :
    0 < (pPartitionPoly P ω).leadingCoeff := by
  rw [leadingCoeff_pPartitionPoly]
  exact div_pos (Nat.cast_pos.mpr (jordanHolderSet_nonempty P ω).card_pos)
    (Nat.cast_pos.mpr (Nat.factorial_pos n))

end Polynomiality

end Order

/-! ### Application to Young diagrams and semistandard Young tableaux -/

namespace YoungDiagram

section RowRightToLeftLabeling

/-- The right-to-left row labeling `OrderDual ↥μ.cells ≃ Fin μ.card` of a Young diagram `μ`,
sending cell `(i, j)` to `(∑ r ∈ Finset.range i, μ.rowLen r) + (μ.rowLen i - 1 - j)`. -/
noncomputable def rowRightToLeftLabeling (μ : YoungDiagram) : OrderDual ↥μ.cells ≃ Fin μ.card :=
  Equiv.ofBijective
    (fun x ↦ ⟨(∑ r ∈ Finset.range (OrderDual.ofDual x).val.1, μ.rowLen r) +
        (μ.rowLen (OrderDual.ofDual x).val.1 - 1 - (OrderDual.ofDual x).val.2), by
      obtain ⟨⟨⟨i, j⟩, hmem⟩, rfl⟩ := OrderDual.toDual.surjective x
      have hj := mem_iff_lt_rowLen.mp ((mem_cells _).mp hmem)
      have hi := lt_colLen_zero_of_mem ((mem_cells _).mp hmem)
      have hsum : ∑ r ∈ Finset.range (i + 1), μ.rowLen r ≤ μ.card := by
        rw [card_eq_sum_range_rowLen μ le_rfl]
        exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hi))
      rw [Finset.sum_range_succ] at hsum; simp only [OrderDual.ofDual_toDual]; omega⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x y hxy ↦ by
      obtain ⟨⟨⟨i₁, j₁⟩, h₁⟩, rfl⟩ := OrderDual.toDual.surjective x
      obtain ⟨⟨⟨i₂, j₂⟩, h₂⟩, rfl⟩ := OrderDual.toDual.surjective y
      have hval : (∑ r ∈ Finset.range i₁, μ.rowLen r) + (μ.rowLen i₁ - 1 - j₁) =
          (∑ r ∈ Finset.range i₂, μ.rowLen r) + (μ.rowLen i₂ - 1 - j₂) := congrArg Fin.val hxy
      have hx := mem_iff_lt_rowLen.mp ((mem_cells _).mp h₁)
      have hy := mem_iff_lt_rowLen.mp ((mem_cells _).mp h₂)
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have h1 := Finset.sum_le_sum_of_subset (f := μ.rowLen)
          (Finset.range_mono (Nat.succ_le_of_lt hlt))
        rw [Finset.sum_range_succ] at h1; omega
      · rw [Nat.add_left_cancel_iff] at hval; have hj_eq : j₁ = j₂ := by omega
        subst hj_eq; rfl
      · have h1 := Finset.sum_le_sum_of_subset (f := μ.rowLen)
          (Finset.range_mono (Nat.succ_le_of_lt hgt))
        rw [Finset.sum_range_succ] at h1; omega, by simp⟩)

@[simp, grind =]
theorem val_rowRightToLeftLabeling_apply (μ : YoungDiagram) (x : OrderDual ↥μ.cells) :
    (rowRightToLeftLabeling μ x : ℕ) =
      (∑ r ∈ Finset.range (OrderDual.ofDual x).val.1, μ.rowLen r) +
        (μ.rowLen (OrderDual.ofDual x).val.1 - 1 - (OrderDual.ofDual x).val.2) := rfl

/-- Any cell in an upper row of `μ` receives a strictly smaller `rowRightToLeftLabeling` index
than any cell in a strictly lower row of `μ`. -/
theorem rowRightToLeftLabeling_lt_of_fst_lt (μ : YoungDiagram) {c c' : ↥μ.cells}
    (hfst : c.val.1 < c'.val.1) :
    rowRightToLeftLabeling μ (OrderDual.toDual c) <
      rowRightToLeftLabeling μ (OrderDual.toDual c') := by
  have hc : c.val.2 < μ.rowLen c.val.1 := mem_iff_lt_rowLen.mp ((mem_cells _).mp c.property)
  have hsum := Finset.sum_le_sum_of_subset (f := μ.rowLen)
    (Finset.range_mono (Nat.succ_le_of_lt hfst))
  rw [Finset.sum_range_succ] at hsum
  simp only [Fin.lt_def, val_rowRightToLeftLabeling_apply, OrderDual.ofDual_toDual]; omega

/-- Along a single row of a Young diagram `μ`, `YoungDiagram.rowRightToLeftLabeling μ` decreases
strictly from left to right. -/
theorem rowRightToLeftLabeling_row_lt (μ : YoungDiagram) {i j j' : ℕ}
    (hj : j < j') (h : (i, j) ∈ μ.cells) (h' : (i, j') ∈ μ.cells) :
    rowRightToLeftLabeling μ (OrderDual.toDual ⟨(i, j'), h'⟩) <
      rowRightToLeftLabeling μ (OrderDual.toDual ⟨(i, j), h⟩) := by
  have hj' : j' < μ.rowLen i := mem_iff_lt_rowLen.mp ((mem_cells _).mp h')
  simp only [Fin.lt_def, val_rowRightToLeftLabeling_apply, OrderDual.ofDual_toDual]; omega

/-- Along a single column of a Young diagram `μ`, `YoungDiagram.rowRightToLeftLabeling μ`
increases strictly from top to bottom. -/
theorem rowRightToLeftLabeling_col_lt (μ : YoungDiagram) {i i' j : ℕ}
    (hi : i < i') (h : (i, j) ∈ μ.cells) (h' : (i', j) ∈ μ.cells) :
    rowRightToLeftLabeling μ (OrderDual.toDual ⟨(i, j), h⟩) <
      rowRightToLeftLabeling μ (OrderDual.toDual ⟨(i', j), h'⟩) :=
  rowRightToLeftLabeling_lt_of_fst_lt μ (c := ⟨(i, j), h⟩) (c' := ⟨(i', j), h'⟩) hi

/-- For two cells `c = (i, j)` and `c' = (i', j')` of a Young diagram `μ` satisfying
`OrderDual.toDual c' ≤ OrderDual.toDual c` (equivalently `i ≤ i'` and `j ≤ j'`),
`rowRightToLeftLabeling μ (OrderDual.toDual c) < rowRightToLeftLabeling μ (OrderDual.toDual c')`
holds if and only if `i < i'`. -/
theorem rowRightToLeftLabeling_lt_iff_fst_lt (μ : YoungDiagram) {c c' : ↥μ.cells}
    (hle : OrderDual.toDual c' ≤ OrderDual.toDual c) :
    rowRightToLeftLabeling μ (OrderDual.toDual c) <
        rowRightToLeftLabeling μ (OrderDual.toDual c') ↔ c.val.1 < c'.val.1 := by
  have hle' : c.val.1 ≤ c'.val.1 ∧ c.val.2 ≤ c'.val.2 := OrderDual.toDual_le_toDual.mp hle
  refine ⟨fun hlt ↦ ?_, rowRightToLeftLabeling_lt_of_fst_lt μ⟩
  rcases eq_or_lt_of_le hle'.1 with heq | hlt_fst
  · have hc' : c'.val.2 < μ.rowLen c'.val.1 := mem_iff_lt_rowLen.mp ((mem_cells _).mp c'.property)
    simp only [Fin.lt_def, val_rowRightToLeftLabeling_apply, OrderDual.ofDual_toDual] at hlt
    rw [heq] at hlt; omega
  · exact hlt_fst

end RowRightToLeftLabeling

section BoundedSSYTBijection

/-- Canonical bijection between bounded semistandard Young tableaux
`TauCeti.BoundedSSYT (m + 1) μ` (entries in `{0, ..., m}`) and bounded $(P, \omega)$-partitions
on `OrderDual ↥μ.cells` equipped with `YoungDiagram.rowRightToLeftLabeling μ`. -/
noncomputable def boundedSSYTEquivBoundedPPartition (μ : YoungDiagram) (m : ℕ) :
    TauCeti.BoundedSSYT (m + 1) μ ≃
      Order.BoundedPPartition (OrderDual ↥μ.cells) (rowRightToLeftLabeling μ) m where
  toFun T :=
    ⟨fun x ↦ ⟨T.val (OrderDual.ofDual x).val.1 (OrderDual.ofDual x).val.2,
        T.entry_lt ((mem_cells _).mp (OrderDual.ofDual x).property)⟩,
      Order.isPPartition_iff.mpr
        ⟨fun x y hxy ↦ by
          obtain ⟨c', rfl⟩ := OrderDual.toDual.surjective x
          obtain ⟨c, rfl⟩ := OrderDual.toDual.surjective y
          have hle := OrderDual.toDual_le_toDual.mp hxy
          exact T.val.entry_le_of_le hle.1 hle.2 ((mem_cells _).mp c'.property),
        fun x y hxy hω ↦ by
          obtain ⟨c', rfl⟩ := OrderDual.toDual.surjective x
          obtain ⟨c, rfl⟩ := OrderDual.toDual.surjective y
          have hle := OrderDual.toDual_le_toDual.mp hxy
          have hfst := (rowRightToLeftLabeling_lt_iff_fst_lt μ hxy).mp hω
          exact lt_of_le_of_lt
            (T.val.row_weak_of_le hle.2 (μ.up_left_mem hfst.le le_rfl
                ((mem_cells _).mp c'.property)))
            (T.val.col_strict hfst ((mem_cells _).mp c'.property))⟩⟩
  invFun f :=
    ⟨{ entry := fun i j ↦
          if h : (i, j) ∈ μ.cells then (f.val (OrderDual.toDual ⟨(i, j), h⟩) : ℕ) else 0
       row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
         have h₂' : (i, j₂) ∈ μ.cells := (mem_cells _).mpr h₂
         have h₁' : (i, j₁) ∈ μ.cells := (mem_cells _).mpr (μ.up_left_mem le_rfl hj.le h₂)
         rw [dite_eq_left h₁', dite_eq_left h₂']
         exact (Order.isPPartition_iff.mp f.property).1
           (OrderDual.toDual_le_toDual.mpr (show (⟨(i, j₁), h₁'⟩ : ↥μ.cells) ≤ ⟨(i, j₂), h₂'⟩
             from ⟨le_rfl, hj.le⟩))
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
         have h₂' : (i₂, j) ∈ μ.cells := (mem_cells _).mpr h₂
         have h₁' : (i₁, j) ∈ μ.cells := (mem_cells _).mpr (μ.up_left_mem hi.le le_rfl h₂)
         rw [dite_eq_left h₁', dite_eq_left h₂']
         exact (Order.isPPartition_iff.mp f.property).2
           (OrderDual.toDual_le_toDual.mpr (show (⟨(i₁, j), h₁'⟩ : ↥μ.cells) ≤ ⟨(i₂, j), h₂'⟩
             from ⟨hi.le, le_rfl⟩)) (rowRightToLeftLabeling_col_lt μ hi h₁' h₂')
       zeros' := fun hnot ↦ dite_eq_right hnot },
      fun i c hic ↦ by
        change (if h : (i, c) ∈ μ.cells then (f.val (OrderDual.toDual ⟨(i, c), h⟩) : ℕ) else 0) <
          m + 1
        rw [dite_eq_left ((mem_cells _).mpr hic)]; exact (f.val _).isLt⟩
  left_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
    change (if h : (i, j) ∈ μ.cells then T.val i j else 0) = T.val i j
    by_cases hij : (i, j) ∈ μ.cells
    · rw [dite_eq_left hij]
    · rw [dite_eq_right hij, T.val.zeros ((mem_cells _).not.mp hij)]
  right_inv f := by
    refine Subtype.ext (funext fun x ↦ Fin.ext ?_)
    obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := OrderDual.toDual.surjective x
    change (if h : (i, j) ∈ μ.cells then (f.val (OrderDual.toDual ⟨(i, j), h⟩) : ℕ) else 0) =
      (f.val (OrderDual.toDual ⟨(i, j), hij⟩) : ℕ)
    rw [dite_eq_left hij]

@[simp]
theorem boundedSSYTEquivBoundedPPartition_apply_val (μ : YoungDiagram) (m : ℕ)
    (T : TauCeti.BoundedSSYT (m + 1) μ) (x : OrderDual ↥μ.cells) :
    ((boundedSSYTEquivBoundedPPartition μ m T).val x : ℕ) =
      T.val (OrderDual.ofDual x).val.1 (OrderDual.ofDual x).val.2 := rfl

@[simp]
theorem boundedSSYTEquivBoundedPPartition_symm_apply (μ : YoungDiagram) (m : ℕ)
    (f : Order.BoundedPPartition (OrderDual ↥μ.cells) (rowRightToLeftLabeling μ) m) (i j : ℕ) :
    ((boundedSSYTEquivBoundedPPartition μ m).symm f).val i j =
      if h : (i, j) ∈ μ.cells then (f.val (OrderDual.toDual ⟨(i, j), h⟩) : ℕ) else 0 := rfl

/-- The number of bounded semistandard Young tableaux of shape `μ` with entries in `{0, ..., m}`
equals the $(P, \omega)$-partition count of `(OrderDual ↥μ.cells, rowRightToLeftLabeling μ)`. -/
theorem card_boundedSSYT_eq_pPartitionCount (μ : YoungDiagram) (m : ℕ) :
    Nat.card (TauCeti.BoundedSSYT (m + 1) μ) =
      Order.pPartitionCount (OrderDual ↥μ.cells) (rowRightToLeftLabeling μ) m := by
  rw [Order.pPartitionCount_def]; exact Nat.card_congr (boundedSSYTEquivBoundedPPartition μ m)

/-- For every `m ≥ 1`, the number of bounded semistandard Young tableaux of shape `μ` with entries
in `{0, ..., m - 1}` is the evaluation of `Order.pPartitionPoly` at `m - 1`. -/
theorem card_boundedSSYT_eq_pPartitionPoly (μ : YoungDiagram) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.card (TauCeti.BoundedSSYT m μ) : ℚ) =
      (Order.pPartitionPoly (OrderDual ↥μ.cells) (rowRightToLeftLabeling μ)).eval
        ((m - 1 : ℕ) : ℚ) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm_eq, card_boundedSSYT_eq_pPartitionCount]
  exact (Order.pPartitionPoly_eval_nat (OrderDual ↥μ.cells) (rowRightToLeftLabeling μ) (m - 1)).symm

/-- Shifting entries down by `r + 1` establishes a canonical bijection between semistandard Young
tableaux of shape `μ` with cell entries in `{r + 1, ..., m}` and `TauCeti.BoundedSSYT (m - r) μ`. -/
def shiftedSSYTEquivBoundedSSYT (μ : YoungDiagram) (r m : ℕ) :
    {T : SemistandardYoungTableau μ // ∀ c ∈ μ.cells, r < T c.1 c.2 ∧ T c.1 c.2 ≤ m} ≃
      TauCeti.BoundedSSYT (m - r) μ where
  toFun T :=
    ⟨{ entry := fun i j ↦ if (i, j) ∈ μ then T.val i j - (r + 1) else 0
       row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
         have h₁ := μ.up_left_mem le_rfl hj.le h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
         exact Nat.sub_le_sub_right (T.val.row_weak hj h₂) (r + 1)
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
         have h₁ := μ.up_left_mem hi.le le_rfl h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
         have hr₁ : r < T.val i₁ j := (T.property (i₁, j) ((mem_cells _).mpr h₁)).1
         have hlt := T.val.col_strict hi h₂; omega
       zeros' := fun hnot ↦ ite_eq_right hnot },
      fun i j hij ↦ by
        change (if (i, j) ∈ μ then T.val i j - (r + 1) else 0) < m - r; rw [ite_eq_left hij]
        have hbounds : r < T.val i j ∧ T.val i j ≤ m :=
            T.property (i, j) ((mem_cells _).mpr hij); omega⟩
  invFun T' :=
    ⟨{ entry := fun i j ↦ if (i, j) ∈ μ then T'.val i j + (r + 1) else 0
       row_weak' := fun {i j₁ j₂} hj h₂ ↦ by
         have h₁ := μ.up_left_mem le_rfl hj.le h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
         exact Nat.add_le_add_right (T'.val.row_weak hj h₂) (r + 1)
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
         have h₁ := μ.up_left_mem hi.le le_rfl h₂; rw [ite_eq_left h₁, ite_eq_left h₂]
         exact Nat.add_lt_add_right (T'.val.col_strict hi h₂) (r + 1)
       zeros' := fun hnot ↦ ite_eq_right hnot },
      fun c hc ↦ by
        have hc' : c ∈ μ := (mem_cells _).mp hc
        change r < (if c ∈ μ then T'.val c.1 c.2 + (r + 1) else 0) ∧
          (if c ∈ μ then T'.val c.1 c.2 + (r + 1) else 0) ≤ m
        rw [ite_eq_left hc']; have hlt := T'.entry_lt hc'; omega⟩
  left_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
    change (if (i, j) ∈ μ then (if (i, j) ∈ μ then T.val i j - (r + 1) else 0) + (r + 1) else 0) =
      T.val i j
    by_cases hij : (i, j) ∈ μ
    · have hr : r < T.val i j := (T.property (i, j) ((mem_cells _).mpr hij)).1
      rw [ite_eq_left hij, ite_eq_left hij]; omega
    · rw [ite_eq_right hij, T.val.zeros hij]
  right_inv T' := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
    change (if (i, j) ∈ μ then (if (i, j) ∈ μ then T'.val i j + (r + 1) else 0) - (r + 1) else 0) =
      T'.val i j
    by_cases hij : (i, j) ∈ μ
    · rw [ite_eq_left hij, ite_eq_left hij]; omega
    · rw [ite_eq_right hij, T'.val.zeros hij]

private lemma mem_ofPartition_ones_iff {k i j : ℕ} :
    (i, j) ∈ ofPartition (TauCeti.Nat.Partition.ones k) ↔ i < k ∧ j = 0 := by
  have hrow := rowLen_ofPartition_ones_le_one k 0
  have hcol : (ofPartition (TauCeti.Nat.Partition.ones k)).colLen 0 = k := by
    rw [colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts, Multiset.card_replicate]
  rw [mem_iff_of_rowLen_le_one hrow, hcol]

private def boundedSSYTOfPartitionOnesEquivOrderEmbedding (k m : ℕ) :
    TauCeti.BoundedSSYT m (ofPartition (TauCeti.Nat.Partition.ones k)) ≃ (Fin k ↪o Fin m) where
  toFun T :=
    OrderEmbedding.ofStrictMono
      (fun i ↦ ⟨T.val i 0, T.entry_lt (mem_ofPartition_ones_iff.mpr ⟨i.isLt, rfl⟩)⟩)
      (fun _ j hij ↦ Fin.lt_def.mpr
        (T.val.col_strict (Fin.lt_def.mp hij) (mem_ofPartition_ones_iff.mpr ⟨j.isLt, rfl⟩)))
  invFun e :=
    ⟨{ entry := fun i j ↦ if h : i < k ∧ j = 0 then (e ⟨i, h.1⟩ : ℕ) else 0
       row_weak' := fun {i j₁ j₂} hj h₂ ↦ by have hmem := mem_ofPartition_ones_iff.mp h₂; omega
       col_strict' := fun {i₁ i₂ j} hi h₂ ↦ by
         have h₂' := mem_ofPartition_ones_iff.mp h₂
         rw [dite_eq_left (show i₁ < k ∧ j = 0 from ⟨hi.trans h₂'.1, h₂'.2⟩), dite_eq_left h₂']
         exact Fin.lt_def.mp (e.strictMono (Fin.lt_def.mpr hi))
       zeros' := fun hnot ↦ dite_eq_right fun h ↦ hnot (mem_ofPartition_ones_iff.mpr h) },
      fun i j hij ↦ by
        have hmem := mem_ofPartition_ones_iff.mp hij
        change (if h : i < k ∧ j = 0 then (e ⟨i, h.1⟩ : ℕ) else 0) < m
        rw [dite_eq_left hmem]; exact (e _).isLt⟩
  left_inv T := by
    refine Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ ?_)
    change (if h : i < k ∧ j = 0 then T.val i 0 else 0) = T.val i j
    by_cases hmem : i < k ∧ j = 0
    · rw [dite_eq_left hmem, hmem.2]
    · rw [dite_eq_right hmem, T.val.zeros (mt mem_ofPartition_ones_iff.mp hmem)]
  right_inv e := by
    ext i; change (if h : (i : ℕ) < k ∧ (0 : ℕ) = 0 then (e ⟨i, h.1⟩ : ℕ) else 0) = (e i : ℕ)
    rw [dite_eq_left ⟨i.isLt, rfl⟩]

/-- The number of bounded semistandard Young tableaux of single-column shape `(1^k)` with entries
in `{0, ..., m - 1}` equals $\binom{m}{k}$. -/
theorem card_boundedSSYT_ofPartition_ones (k m : ℕ) :
    Nat.card (TauCeti.BoundedSSYT m (ofPartition (TauCeti.Nat.Partition.ones k))) = m.choose k := by
  rw [Nat.card_congr (boundedSSYTOfPartitionOnesEquivOrderEmbedding k m),
    natCard_orderEmbedding_fin]

/-- Shifted-alphabet single-column specialization: the number of semistandard Young tableaux of
single-column shape `(1^k)` with entries in `{r + 1, ..., m}` equals $\binom{m - r}{k}$. -/
theorem card_shiftedSSYT_ofPartition_ones (k r m : ℕ) :
    Nat.card
      {T : SemistandardYoungTableau (ofPartition (TauCeti.Nat.Partition.ones k)) //
        ∀ c ∈ (ofPartition (TauCeti.Nat.Partition.ones k)).cells,
          r < T c.1 c.2 ∧ T c.1 c.2 ≤ m} =
      (m - r).choose k := by
  rw [Nat.card_congr (shiftedSSYTEquivBoundedSSYT _ r m), card_boundedSSYT_ofPartition_ones]

end BoundedSSYTBijection

end YoungDiagram

/-! ### Concrete witnesses -/

namespace Order

section FinTwoSwapWitness

/-- Non-vacuity witness on `Fin 2` with the reverse labeling `Equiv.swap 0 1`: the strictly
decreasing function `i ↦ if i = 0 then 1 else 0` is a `(P, ω)`-partition. -/
theorem isPPartition_swap_fin_two :
    IsPPartition (Equiv.swap (0 : Fin 2) 1) (fun i : Fin 2 ↦ if i = 0 then 1 else 0) := by
  rw [isPPartition_iff]
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy hω ↦ ?_⟩ <;> fin_cases x <;> fin_cases y <;> simp_all

/-- Non-tautology witness on `Fin 2` with the reverse labeling `Equiv.swap 0 1`: the constant zero
function is not a `(P, ω)`-partition because `0 < 1` and `ω 1 < ω 0`. -/
theorem not_isPPartition_swap_fin_two :
    ¬ IsPPartition (Equiv.swap (0 : Fin 2) 1) (fun _ : Fin 2 ↦ 0) := by
  intro h
  have hlt := (isPPartition_iff.mp h).2 (show (0 : Fin 2) ≤ 1 by decide) (by decide)
  omega

/-- The Jordan--H\"older set of `(Fin 2, Equiv.swap 0 1)` is the singleton `{Equiv.swap 0 1}`. -/
theorem jordanHolderSet_fin_two_swap :
    jordanHolderSet (Fin 2) (Equiv.swap (0 : Fin 2) 1) = {Equiv.swap (0 : Fin 2) 1} := by
  ext σ; rw [mem_jordanHolderSet]
  have hiff : ∀ τ : Equiv.Perm (Fin 2),
      (∀ ⦃i j : Fin 2⦄, i < j → τ.symm (Equiv.swap 0 1 i) < τ.symm (Equiv.swap 0 1 j)) ↔
        τ.symm 1 < τ.symm 0 := by
    intro τ; refine ⟨fun h ↦ by simpa using h (show (0 : Fin 2) < 1 by decide), fun h i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> simp_all
  rw [hiff σ]; revert σ; decide

/-- Concrete witness on `Fin 2` with `Equiv.swap 0 1`: the bounded $(P, \omega)$-partition count
equals $\binom{m + 1}{2}$. -/
theorem pPartitionCount_fin_two_swap (m : ℕ) :
    pPartitionCount (Fin 2) (Equiv.swap (0 : Fin 2) 1) m = (m + 1).choose 2 := by
  rw [pPartitionCount_eq_sum_choose, jordanHolderSet_fin_two_swap, Finset.sum_singleton]
  have hdes : (Equiv.swap (0 : Fin 2) 1).descentCount = 1 := by
    rw [Equiv.Perm.descentCount_succ_eq_card_filter]; decide
  rw [hdes, show m + 2 - 1 = m + 1 by omega]

end FinTwoSwapWitness

end Order

namespace YoungDiagram

section TwoOneWitness

private lemma rowLen_two_one (i : ℕ) :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).rowLen i = [2, 1].getD i 0 := by
  rw [rowLen_ofPartition, TauCeti.Nat.Partition.sort_parts_singletonSecondRow]

private lemma card_two_one :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).card = 3 := by rw [card_ofPartition]

private lemma mem_cells_two_one (c : ℕ × ℕ) :
    c ∈ (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells ↔
      c = (0, 0) ∨ c = (0, 1) ∨ c = (1, 0) := by
  rw [mem_cells, mem_iff_lt_rowLen, rowLen_two_one]
  rcases c with ⟨_ | _ | i, j⟩
  · simp [List.getD]; omega
  all_goals simp [List.getD]

/-- Concrete witness on the `(2, 1)` Young diagram: the bounded $(P, \omega)$-partition count
equals $2 \binom{m + 2}{3}$. -/
theorem pPartitionCount_two_one (m : ℕ) :
    Order.pPartitionCount
        (OrderDual ↥(ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).cells)
        (rowRightToLeftLabeling (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))) m =
      2 * (m + 2).choose 3 := by
  let μ := ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)
  let ω' : OrderDual ↥μ.cells ≃ Fin 3 := (rowRightToLeftLabeling μ).trans (finCongr card_two_one)
  have hcount : Order.pPartitionCount (OrderDual ↥μ.cells) (rowRightToLeftLabeling μ) m =
      Order.pPartitionCount (OrderDual ↥μ.cells) ω' m :=
    (Order.pPartitionCount_trans_finCongr card_two_one (rowRightToLeftLabeling μ) m).symm
  have h00 : ((0, 0) : ℕ × ℕ) ∈ μ.cells := (mem_cells_two_one _).mpr (Or.inl rfl)
  have h01 : ((0, 1) : ℕ × ℕ) ∈ μ.cells := (mem_cells_two_one _).mpr (Or.inr (Or.inl rfl))
  have h10 : ((1, 0) : ℕ × ℕ) ∈ μ.cells := (mem_cells_two_one _).mpr (Or.inr (Or.inr rfl))
  have hrow0 : μ.rowLen 0 = 2 := rowLen_two_one 0; have hrow1 : μ.rowLen 1 = 1 := rowLen_two_one 1
  have hw01 : ω' (OrderDual.toDual ⟨(0, 1), h01⟩) = 0 := Fin.ext (by simp [ω', hrow0])
  have hw00 : ω' (OrderDual.toDual ⟨(0, 0), h00⟩) = 1 := Fin.ext (by simp [ω', hrow0])
  have hw10 : ω' (OrderDual.toDual ⟨(1, 0), h10⟩) = 2 := Fin.ext (by simp [ω', hrow0, hrow1])
  let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2
  have hiff : ∀ σ : Equiv.Perm (Fin 3),
      (∀ ⦃x y : OrderDual ↥μ.cells⦄, x < y → σ.symm (ω' x) < σ.symm (ω' y)) ↔
        σ.symm 0 < σ.symm 1 ∧ σ.symm 2 < σ.symm 1 := fun σ ↦ by
    refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h2⟩ x y hxy ↦ ?_⟩
    · simpa [hw01, hw00] using h (show OrderDual.toDual ⟨(0, 1), h01⟩ <
        OrderDual.toDual ⟨(0, 0), h00⟩ from
          OrderDual.toDual_lt_toDual.mpr (Prod.lt_iff.mpr (Or.inr ⟨le_rfl, Nat.zero_lt_one⟩)))
    · simpa [hw10, hw00] using h (show OrderDual.toDual ⟨(1, 0), h10⟩ <
        OrderDual.toDual ⟨(0, 0), h00⟩ from
          OrderDual.toDual_lt_toDual.mpr (Prod.lt_iff.mpr (Or.inl ⟨Nat.zero_lt_one, le_rfl⟩)))
    · obtain ⟨cx, rfl⟩ := OrderDual.toDual.surjective x
      obtain ⟨cy, rfl⟩ := OrderDual.toDual.surjective y
      have hlt : cy.val < cx.val := OrderDual.toDual_lt_toDual.mp hxy
      rcases (mem_cells_two_one cx.val).mp cx.property with hx | hx | hx <;>
        rcases (mem_cells_two_one cy.val).mp cy.property with hy | hy | hy
      all_goals try (exfalso; rw [hx, hy, Prod.lt_iff] at hlt; omega)
      · simpa [show cx = ⟨(0, 1), h01⟩ from Subtype.ext hx,
          show cy = ⟨(0, 0), h00⟩ from Subtype.ext hy, hw01, hw00] using h0
      · simpa [show cx = ⟨(1, 0), h10⟩ from Subtype.ext hx,
          show cy = ⟨(0, 0), h00⟩ from Subtype.ext hy, hw10, hw00] using h2
  have hjh : Order.jordanHolderSet (OrderDual ↥μ.cells) ω' = {σ₁, σ₂} := by
    ext σ; rw [Order.mem_jordanHolderSet, hiff σ]; revert σ; decide
  have hd1 : σ₁.descentCount = 1 := by rw [Equiv.Perm.descentCount_succ_eq_card_filter]; decide
  have hd2 : σ₂.descentCount = 1 := by rw [Equiv.Perm.descentCount_succ_eq_card_filter]; decide
  rw [hcount, Order.pPartitionCount_eq_sum_choose, hjh,
    Finset.sum_pair (show σ₁ ≠ σ₂ by decide), hd1, hd2, show m + 3 - 1 = m + 2 by omega, two_mul]

/-- Concrete witness on the `(2, 1)` Young diagram: the number of semistandard Young tableaux of
shape `(2, 1)` with entries in `{0, ..., m}` equals $2 \binom{m + 2}{3}$. -/
theorem card_boundedSSYT_two_one (m : ℕ) :
    Nat.card (TauCeti.BoundedSSYT (m + 1)
        (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))) =
      2 * (m + 2).choose 3 := by rw [card_boundedSSYT_eq_pPartitionCount, pPartitionCount_two_one]

end TwoOneWitness

end YoungDiagram

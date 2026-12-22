module

public import PaperLib.InformationTheory.Coding.AlonDeletionCode

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sima–Raviv–Bruck Two-Deletion Correcting Codes

This module formalizes the Sima–Raviv–Bruck syndrome construction for binary two-deletion
correcting codes of block length $n \ge 3$ and proves its two-deletion uniqueness, two-insdel
equivalence, and $2^n / (12 n^7)$ cardinality lower bound under standard Lean axioms. It develops
adjacent-transition indicators (`adjTransitionInd`) and deletion preservation, higher-order VT
identities and three-moment sign-block uniqueness without adjacent $1$s, the Hamming-distance-$2$
bound from equal $10$-indicators with $\mathrm{LCS} \ge n - 2$, the syndrome maps `simaF` and
`simaH`, the code family `simaRavivBruckCode`, and concrete $n = 3$ and $n = 2$ witnesses.

## Main declarations

* `InformationTheory.adjTransitionInd`, `InformationTheory.adjTransitionInd_def`,
  `InformationTheory.adjTransitionInd_apply`, `InformationTheory.adjTransitionInd_noAdjacentOnes`,
  `InformationTheory.exists_deleteAt_adjTransitionInd_eq_adjTransitionInd_deleteAt`,
  `InformationTheory.exists_del2_adjTransitionInd_of_sublist`: adjacent-transition indicators.
* `InformationTheory.vtSyndrome_two_eq`, `InformationTheory.vtSyndrome_three_eq`,
  `InformationTheory.sum_adjTransitionInd_sub`,
  `InformationTheory.vtSyndrome_one_adjTransitionInd_sub`,
  `InformationTheory.vtSyndrome_two_adjTransitionInd_sub`,
  `InformationTheory.abs_tailWeightDiff_le_two_of_two_deletion`,
  `InformationTheory.eq_of_vtSyndrome_eq_of_two_deletion_noAdjacentOnes`,
  `InformationTheory.hammingDist_le_two_of_adjTransitionInd_eq_of_lcsLength`,
  `InformationTheory.hammingDist_le_two_of_adjTransitionInd_eq`: VT and Hamming-$2$ bounds.
* `InformationTheory.simaF`, `InformationTheory.simaF_def`, `InformationTheory.simaF_fst`,
  `InformationTheory.simaF_snd_fst`, `InformationTheory.simaF_snd_snd`,
  `InformationTheory.simaF_eq_iff`, `InformationTheory.simaH`, `InformationTheory.simaH_def`,
  `InformationTheory.simaH_fst`, `InformationTheory.simaH_snd`, `InformationTheory.simaH_eq_iff`,
  `InformationTheory.simaRavivBruckCode`, `InformationTheory.simaRavivBruckCode_def`,
  `InformationTheory.mem_simaRavivBruckCode_iff`,
  `InformationTheory.isDeletionCode_simaRavivBruckCode`,
  `InformationTheory.isInsdelCorrecting_simaRavivBruckCode`,
  `InformationTheory.exists_simaRavivBruckCode_card_ge`,
  `InformationTheory.simaRavivBruckCode_nontrivial_witness`,
  `InformationTheory.not_isDeletionCode_simaRavivBruckCode_two`: Sima–Raviv–Bruck codes.

## References

* Zuo Ye, Xin Liu, Xiande Zhang, Gennian Ge, *Reconstruction of Sequences Distorted by Two
  Insertions*, arXiv:2302.09798 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace InformationTheory

open scoped Finset List

/-! ### 1. Adjacent-transition indicators and deletion preservation -/

section AdjTransitionInd

/-- Adjacent-transition indicator vector of a binary word `x : Fin n → ZMod 2` recording at
coordinate `i : Fin (n - 1)` whether `(x i, x (i + 1)) = (a, b)`. -/
def adjTransitionInd {n : ℕ} (a b : ZMod 2) (x : Fin n → ZMod 2) : Fin (n - 1) → ZMod 2 :=
  fun i ↦ if x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = a ∧
    x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = b then 1 else 0

/-- Definitional expansion of `InformationTheory.adjTransitionInd`. -/
theorem adjTransitionInd_def {n : ℕ} (a b : ZMod 2) (x : Fin n → ZMod 2) :
    adjTransitionInd a b x = fun i ↦ if x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = a ∧
      x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = b then 1 else 0 := by rfl

/-- Coordinatewise evaluation of `InformationTheory.adjTransitionInd`. -/
@[simp, grind =]
theorem adjTransitionInd_apply {n : ℕ} (a b : ZMod 2) (x : Fin n → ZMod 2) (i : Fin (n - 1)) :
    adjTransitionInd a b x i = if x ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = a ∧
      x ⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩ = b then 1 else 0 := by rfl

/-- Whenever $a \neq b$, the adjacent-transition indicator `adjTransitionInd a b x` cannot have
two consecutive $1$s. -/
theorem adjTransitionInd_noAdjacentOnes {n : ℕ} {a b : ZMod 2} (hab : a ≠ b)
    (x : Fin n → ZMod 2) {i : Fin (n - 1)} (hi : i.val + 1 < n - 1)
    (h1 : adjTransitionInd a b x i = 1) : adjTransitionInd a b x ⟨i.val + 1, hi⟩ = 0 := by
  simp only [adjTransitionInd_apply] at h1 ⊢
  split_ifs at h1 with h
  · simp [show x ⟨i.val + 1, Nat.lt_of_lt_pred hi⟩ ≠ a from fun ha ↦ hab (ha.symm.trans h.2)]
  · exact absurd h1 (by decide)

private lemma adj_triple_ite_eq {a b u m v : ZMod 2} (hab : a ≠ b) :
    (if u = a ∧ m = b then (1 : ZMod 2) else 0) = (if u = a ∧ v = b then 1 else 0) ∨
      (if m = a ∧ v = b then (1 : ZMod 2) else 0) = (if u = a ∧ v = b then 1 else 0) := by
  revert a b u m v hab; decide

private lemma deleteAt_succ_apply {n : ℕ} {α : Type*} (x : Fin (n + 1) → α)
    (d : Fin (n + 1)) (i : Fin n) : TauCeti.deleteAt x d i =
      if i.val < d.val then x ⟨i.val, by omega⟩ else x ⟨i.val + 1, by omega⟩ := by
  rw [TauCeti.deleteAt_apply]; split_ifs with h
  · exact congrArg x (Fin.ext (Fin.deleteIdx_of_lt h))
  · exact congrArg x (Fin.ext (Fin.deleteIdx_of_ge (not_lt.mp h)))

/-- Deleting a single bit from `x : Fin (n + 2) → ZMod 2` induces a single deletion in
`adjTransitionInd a b x` whenever $a \neq b$. -/
theorem exists_deleteAt_adjTransitionInd_eq_adjTransitionInd_deleteAt {n : ℕ} {a b : ZMod 2}
    (hab : a ≠ b) (x : Fin (n + 2) → ZMod 2) (d : Fin (n + 2)) :
    ∃ d' : Fin (n + 1), adjTransitionInd a b (TauCeti.deleteAt x d) =
      TauCeti.deleteAt (adjTransitionInd a b x) d' := by
  by_cases hd0 : d.val = 0
  · refine ⟨0, funext fun i ↦ ?_⟩
    simp only [adjTransitionInd_apply, deleteAt_succ_apply, hd0, Nat.not_lt_zero, ↓reduceIte,
      Fin.val_zero]
  · by_cases hdn : d.val = n + 1
    · refine ⟨⟨n, Nat.lt_succ_self n⟩, funext fun i ↦ ?_⟩
      simp only [adjTransitionInd_apply, deleteAt_succ_apply, show i.val < d.val by omega,
        show i.val + 1 < d.val by omega, show i.val < n from i.isLt, ↓reduceIte]
    · have hpos : 0 < d.val := Nat.pos_of_ne_zero hd0; have hlt : d.val < n + 1 := by omega
      have hx (u v : ℕ) {hu : u < n + 2} {hv : v < n + 2} (h : u = v) :
          x ⟨u, hu⟩ = x ⟨v, hv⟩ := congrArg x (Fin.ext h)
      rcases adj_triple_ite_eq (u := x ⟨d.val - 1, by omega⟩) (m := x d)
          (v := x ⟨d.val + 1, by omega⟩) hab with hl | hr
      · refine ⟨⟨d.val, hlt⟩, funext fun i ↦ ?_⟩
        simp only [adjTransitionInd_apply, deleteAt_succ_apply]
        by_cases h1 : i.val + 1 < d.val
        · simp only [h1, show i.val < d.val by omega, ↓reduceIte]
        · by_cases h2 : i.val < d.val
          · simp only [h2, h1, ↓reduceIte]
            rw [hx i.val (d.val - 1) (by omega), hx (i.val + 1 + 1) (d.val + 1) (by omega),
              show x ⟨i.val + 1, by omega⟩ = x d from hx (i.val + 1) d.val (by omega)]
            exact hl.symm
          · simp only [h2, h1, ↓reduceIte]
      · refine ⟨⟨d.val - 1, by omega⟩, funext fun i ↦ ?_⟩
        simp only [adjTransitionInd_apply, deleteAt_succ_apply]
        by_cases h1 : i.val < d.val - 1
        · simp only [h1, show i.val < d.val by omega, show i.val + 1 < d.val by omega, ↓reduceIte]
        · by_cases h2 : i.val < d.val
          · simp only [h2, show ¬ (i.val + 1 < d.val) by omega, h1, ↓reduceIte]
            rw [hx i.val (d.val - 1) (by omega), hx (i.val + 1 + 1) (d.val + 1) (by omega),
              show x ⟨i.val + 1, by omega⟩ = x d from hx (i.val + 1) d.val (by omega)]
            exact hr.symm
          · simp only [h2, h1, show ¬ (i.val + 1 < d.val) by omega, ↓reduceIte]

private lemma exists_del2_of_sublist {m : ℕ} {α : Type*} {x : Fin (m + 2) → α}
    {y : List α} (hlen : y.length = m) (hsub : y <+ List.ofFn x) :
    ∃ (d₁ : Fin (m + 2)) (d₂ : Fin (m + 1)),
      y = List.ofFn (TauCeti.deleteAt (TauCeti.deleteAt x d₁) d₂) := by
  classical
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let ι : Fin m ↪o Fin (m + 2) := (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans
    (e.trans (Fin.castOrderIso (List.length_ofFn (f := x))).toOrderEmbedding)
  let s : Finset (Fin (m + 2)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard]; omega
  obtain ⟨d₁, hd₁⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ s).card)
  obtain ⟨p₂, hp₂⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hd₁, hcompl])
  have hp₂_ne : p₂ ≠ d₁ := (Finset.mem_erase.mp (hp₂ ▸ Finset.mem_singleton_self p₂)).1
  let d₂ : Fin (m + 1) :=
    if h : p₂.val < d₁.val then ⟨p₂.val, by omega⟩ else ⟨p₂.val - 1, by omega⟩
  have hd₂_eq : d₁.succAbove d₂ = p₂ := by
    have := Fin.val_ne_of_ne hp₂_ne; by_cases hlt : p₂.val < d₁.val
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, d₂, hlt])]
      exact Fin.ext (by simp [d₂, hlt])
    · rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, d₂, hlt]; omega)]
      exact Fin.ext (by simp [d₂, hlt]; omega)
  let ι' : Fin m ↪o Fin (m + 2) := d₂.succAboveOrderEmb.trans d₁.succAboveOrderEmb
  have hι_eq : ι = ι' := RelEmbedding.ext fun j ↦ congrFun
    ((Finset.orderEmbOfFin_unique hscard (fun j ↦ Finset.mem_map_of_mem _ (Finset.mem_univ j))
      ι.strictMono).trans (Finset.orderEmbOfFin_unique hscard (fun j ↦ by
        by_contra hnot
        have her : ι' j ∈ (Finset.univ \ s).erase d₁ := Finset.mem_erase.mpr
          ⟨Fin.succAbove_ne d₁ _, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
        rw [hp₂, Finset.mem_singleton] at her
        exact Fin.succAbove_ne d₂ j (Fin.succAbove_right_injective (her.trans hd₂_eq.symm)))
      ι'.strictMono).symm) j
  refine ⟨d₁, d₂, List.ext_getElem (by simp [hlen]) fun i hi₁ _ ↦ ?_⟩
  have hget := he ⟨i, hi₁⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn, TauCeti.deleteAt_apply,
    Fin.deleteIdx_succ] at hget ⊢
  exact hget.trans (congrArg x (by
    change ι ⟨i, hlen ▸ hi₁⟩ = ι' ⟨i, hlen ▸ hi₁⟩; rw [hι_eq]))

private lemma ofFn_deleteAt_sublist {m : ℕ} {α : Type*} (w : Fin (m + 1) → α)
    (d : Fin (m + 1)) : List.ofFn (TauCeti.deleteAt w d) <+ List.ofFn w := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  refine ⟨(Fin.castOrderIso (List.length_ofFn (f := TauCeti.deleteAt w d))).toOrderEmbedding.trans
    (d.succAboveOrderEmb.trans
      (Fin.castOrderIso (List.length_ofFn (f := w)).symm).toOrderEmbedding), fun i ↦ ?_⟩
  simp only [List.get_eq_getElem, List.getElem_ofFn, RelEmbedding.coe_trans, Function.comp_apply,
    OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply, Fin.succAboveOrderEmb_apply,
    TauCeti.deleteAt_apply, Fin.deleteIdx_succ]; rfl

/-- If two binary words of length $n + 3$ share a common subsequence $y$ of length $n + 1$, then
their $(a, b)$-transition indicators ($a \neq b$) share a common subsequence of length $n$. -/
theorem exists_del2_adjTransitionInd_of_sublist {n : ℕ} {a b : ZMod 2} (hab : a ≠ b)
    {c c' : Fin (n + 3) → ZMod 2} {y : List (ZMod 2)} (hlen : y.length = n + 1)
    (hc : y <+ List.ofFn c) (hc' : y <+ List.ofFn c') :
    ∃ z : List (ZMod 2), z.length = n ∧ z <+ List.ofFn (adjTransitionInd a b c) ∧
        z <+ List.ofFn (adjTransitionInd a b c') := by
  let yFn : Fin (n + 1) → ZMod 2 := fun i ↦ y[i.val]'(by omega)
  have hy_eq : y = List.ofFn yFn :=
    List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by rw [List.getElem_ofFn]
  have hstep (w : Fin (n + 3) → ZMod 2) (hw : y <+ List.ofFn w) :
      List.ofFn (adjTransitionInd a b yFn) <+ List.ofFn (adjTransitionInd a b w) := by
    obtain ⟨d₁, d₂, hdw⟩ := exists_del2_of_sublist hlen hw
    obtain ⟨d₁', hd₁'⟩ := exists_deleteAt_adjTransitionInd_eq_adjTransitionInd_deleteAt hab w d₁
    obtain ⟨d₂', hd₂'⟩ :=
      exists_deleteAt_adjTransitionInd_eq_adjTransitionInd_deleteAt hab (TauCeti.deleteAt w d₁) d₂
    rw [List.ofFn_inj.mp (hy_eq.symm.trans hdw), hd₂', hd₁']
    exact (ofFn_deleteAt_sublist _ d₂').trans (ofFn_deleteAt_sublist _ d₁')
  exact ⟨List.ofFn (adjTransitionInd a b yFn), by simp, hstep c hc, hstep c' hc'⟩

end AdjTransitionInd

/-! ### 2. VT syndrome identities and sign-block uniqueness -/

section VTIdentities

private lemma two_mul_sum_range_add_one : ∀ r : ℕ,
    2 * ∑ k ∈ Finset.range (r + 1), (k + 1) = (r + 1) * (r + 2)
  | 0 => by decide
  | r + 1 => by rw [Finset.sum_range_succ, mul_add, two_mul_sum_range_add_one r]; ring

private lemma six_mul_sum_range_add_one_sq : ∀ r : ℕ,
    6 * ∑ k ∈ Finset.range (r + 1), (k + 1) ^ 2 = (r + 1) * (r + 2) * (2 * r + 3)
  | 0 => by decide
  | r + 1 => by rw [Finset.sum_range_succ, mul_add, six_mul_sum_range_add_one_sq r]; ring

private lemma sum_fin_le_eq_sum_range {m : ℕ} (i : Fin m) (f : ℕ → ℕ) :
    (∑ ℓ : Fin m, if ℓ ≤ i then f ℓ.val else 0) = ∑ k ∈ Finset.range (i.val + 1), f k := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun ℓ _ ↦ ℓ.val)
    (fun ℓ hℓ ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hℓ).2)))
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans_lt i.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Explicit polynomial-weight expansion of the second-order VT syndrome $f_2(u)$. -/
theorem vtSyndrome_two_eq {m : ℕ} (u : Fin m → ZMod 2) :
    TauCeti.vtSyndrome 2 u = ∑ i : Fin m, ((i.val + 1) * (i.val + 2) / 2) * (u i).val := by
  rw [TauCeti.vtSyndrome_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.reduceSub, pow_one]
  rw [sum_fin_le_eq_sum_range i (fun k ↦ k + 1), ← two_mul_sum_range_add_one i.val,
    Nat.mul_div_right _ (by decide)]

/-- Explicit polynomial-weight expansion of the third-order VT syndrome $f_3(u)$. -/
theorem vtSyndrome_three_eq {m : ℕ} (u : Fin m → ZMod 2) :
    TauCeti.vtSyndrome 3 u =
      ∑ i : Fin m, ((i.val + 1) * (i.val + 2) * (2 * i.val + 3) / 6) * (u i).val := by
  rw [TauCeti.vtSyndrome_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Nat.reduceSub]
  rw [sum_fin_le_eq_sum_range i (fun k ↦ (k + 1) ^ 2), ← six_mul_sum_range_add_one_sq i.val,
    Nat.mul_div_right _ (by decide)]

private lemma int_hammingNorm_eq_sum {ι : Type*} [Fintype ι] (z : ι → ZMod 2) :
    (hammingNorm z : ℤ) = ∑ i : ι, ((z i).val : ℤ) := by
  rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (by decide : ∀ a : ZMod 2, ((if a ≠ 0 then 1 else 0 : ℕ) : ℤ) = (a.val : ℤ)) (z i)

private lemma adjTransitionInd_sub_apply {m : ℕ} (x : Fin (m + 1) → ZMod 2) (i : Fin m) :
    ((adjTransitionInd 0 1 x i).val : ℤ) - ((adjTransitionInd 1 0 x i).val : ℤ) =
      ((x i.succ).val : ℤ) - ((x i.castSucc).val : ℤ) := by
  simp only [adjTransitionInd_apply]
  exact (by decide : ∀ a b : ZMod 2, ((if a = 0 ∧ b = 1 then (1 : ZMod 2) else 0).val : ℤ) -
    ((if a = 1 ∧ b = 0 then (1 : ZMod 2) else 0).val : ℤ) = (b.val : ℤ) - (a.val : ℤ)) _ _

/-- Telescoping identity relating the boundary bit difference $x_{n-1} - x_0$ to the counts of
$01$- and $10$-transitions. -/
theorem sum_adjTransitionInd_sub {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) :
    ((x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).val : ℤ) - ((x ⟨0, hn⟩).val : ℤ) =
      (hammingNorm (adjTransitionInd 0 1 x) : ℤ) -
        (hammingNorm (adjTransitionInd 1 0 x) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let g : Fin (m + 1) → ℤ := fun k ↦ ((x k).val : ℤ)
  have hnorm : (hammingNorm (adjTransitionInd 0 1 x) : ℤ) -
        (hammingNorm (adjTransitionInd 1 0 x) : ℤ) =
      (∑ i : Fin m, g i.succ) - ∑ i : Fin m, g i.castSucc := by
    rw [int_hammingNorm_eq_sum, int_hammingNorm_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ adjTransitionInd_sub_apply x i
  have h1 := Fin.sum_univ_succ g; have h2 := Fin.sum_univ_castSucc g
  have h0 : g 0 = ((x ⟨0, hn⟩).val : ℤ) := rfl
  have hlast : g (Fin.last m) = ((x ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩).val : ℤ) := rfl
  linarith

/-- First-order VT syndrome difference between the $01$- and $10$-transition indicators:
$f_1(01\text{-ind}(x)) - f_1(10\text{-ind}(x)) = n x_{n-1} - \mathrm{wt}(x)$. -/
theorem vtSyndrome_one_adjTransitionInd_sub {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) :
    (TauCeti.vtSyndrome 1 (adjTransitionInd 0 1 x) : ℤ) -
      (TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 x) : ℤ) =
      (n : ℤ) * ((x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).val : ℤ) -
        (hammingNorm x : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let g : Fin (m + 1) → ℤ := fun k ↦ ((x k).val : ℤ)
  have hlhs : (TauCeti.vtSyndrome 1 (adjTransitionInd 0 1 x) : ℤ) -
        (TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 x) : ℤ) =
      (∑ i : Fin m, ((i.val + 1 : ℤ) * g i.succ - (i.val : ℤ) * g i.castSucc)) -
        ∑ i : Fin m, g i.castSucc := by
    rw [TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq]; push_cast
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, adjTransitionInd_sub_apply]; ring
  have h1 := Fin.sum_univ_succ (fun k : Fin (m + 1) ↦ (k.val : ℤ) * g k)
  have h2 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) ↦ (k.val : ℤ) * g k)
  have h3 := Fin.sum_univ_castSucc g
  rw [hlhs, int_hammingNorm_eq_sum]
  simp only [Fin.val_zero, Int.ofNat_zero, zero_mul, zero_add, Fin.val_succ, Nat.cast_add,
    Nat.cast_one, Fin.val_castSucc, Fin.val_last, Finset.sum_sub_distrib] at h1 h2 ⊢
  rw [← show g (Fin.last m) = ((x ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩).val : ℤ) from rfl]
  push_cast; linarith

/-- Second-order VT syndrome difference between the $01$- and $10$-transition indicators:
$f_2(01\text{-ind}(x)) - f_2(10\text{-ind}(x)) = \frac{n(n+1)}{2} x_{n-1} - f_1(x)$. -/
theorem vtSyndrome_two_adjTransitionInd_sub {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ZMod 2) :
    (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 x) : ℤ) -
      (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 x) : ℤ) =
      (((n * (n + 1) / 2 : ℕ) : ℤ)) * ((x ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).val : ℤ) -
        (TauCeti.vtSyndrome 1 x : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let g : Fin (m + 1) → ℤ := fun k ↦ ((x k).val : ℤ)
  have hsum_tri : ∀ r : ℕ, (∑ k ∈ Finset.range r, (k + 1)) = r * (r + 1) / 2
    | 0 => rfl
    | r' + 1 => by rw [← two_mul_sum_range_add_one r', Nat.mul_div_right _ (by decide)]
  have htri (r : ℕ) : ((r + 1) * (r + 2) / 2 : ℕ) = r * (r + 1) / 2 + (r + 1) := by
    rw [← hsum_tri (r + 1), ← hsum_tri r, Finset.sum_range_succ]
  have hvt1 : (TauCeti.vtSyndrome 1 x : ℤ) = ∑ k : Fin (m + 1), (k.val + 1 : ℤ) * g k := by
    rw [TauCeti.vtSyndrome_one_eq]; push_cast; rfl
  let h : Fin (m + 1) → ℤ := fun k ↦ ((k.val * (k.val + 1) / 2 : ℕ) : ℤ) * g k
  have hlhs : (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 x) : ℤ) -
        (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 x) : ℤ) =
      (∑ i : Fin m, (h i.succ - h i.castSucc)) - ∑ i : Fin m, (i.val + 1 : ℤ) * g i.castSucc := by
    rw [vtSyndrome_two_eq, vtSyndrome_two_eq, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (((i.val + 1) * (i.val + 2) / 2 : ℕ) : ℤ) =
        ((i.val * (i.val + 1) / 2 : ℕ) : ℤ) + (i.val + 1 : ℤ) := by exact_mod_cast htri i.val
    rw [Nat.cast_mul, Nat.cast_mul, ← mul_sub, adjTransitionInd_sub_apply, hi]
    simp only [h, Fin.val_succ, Fin.val_castSucc, htri i.val]; push_cast; ring
  have h1 := Fin.sum_univ_succ h; have h2 := Fin.sum_univ_castSucc h
  have h3 := Fin.sum_univ_castSucc (fun k : Fin (m + 1) ↦ (k.val + 1 : ℤ) * g k)
  have hm_tri : (((m + 1) * (m + 1 + 1) / 2 : ℕ) : ℤ) =
      ((m * (m + 1) / 2 : ℕ) : ℤ) + ((m : ℤ) + 1) := by exact_mod_cast htri m
  rw [hlhs, hvt1, hm_tri]
  simp only [h, Fin.val_zero, zero_mul, Nat.zero_div, Nat.cast_zero, zero_add,
    Fin.val_castSucc, Fin.val_last, Finset.sum_sub_distrib] at h1 h2 h3 ⊢
  rw [← show g (Fin.last m) = ((x ⟨m + 1 - 1, Nat.sub_lt hn zero_lt_one⟩).val : ℤ) from rfl]
  linarith

private lemma succAbove_val {r : ℕ} (d : Fin (r + 1)) (x : Fin r) :
    (d.succAbove x).val = if x.val < d.val then x.val else x.val + 1 := by
  by_cases h : x.castSucc < d
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc]; simp [show x.val < d.val from h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h), Fin.val_succ]
    simp [show ¬ x.val < d.val from h]

private lemma min_succAbove_val {k : ℕ} (d₁ : Fin (k + 2)) (d₂ : Fin (k + 1)) :
    (min d₁ (d₁.succAbove d₂)).val = if d₂.val < d₁.val then d₂.val else d₁.val := by
  rcases le_total d₁ (d₁.succAbove d₂) with h | h
  · have h1 : d₁.val ≤ (d₁.succAbove d₂).val := h
    rw [min_eq_left h]; rw [succAbove_val] at h1; split_ifs at h1 ⊢ <;> omega
  · have h1 : (d₁.succAbove d₂).val ≤ d₁.val := h
    rw [min_eq_right h]; rw [succAbove_val] at h1 ⊢; split_ifs at h1 ⊢ <;> omega

private lemma max_succAbove_val {k : ℕ} (d₁ : Fin (k + 2)) (d₂ : Fin (k + 1)) :
    (max d₁ (d₁.succAbove d₂)).val = if d₂.val < d₁.val then d₁.val else d₂.val + 1 := by
  rcases le_total d₁ (d₁.succAbove d₂) with h | h
  · have h1 : d₁.val ≤ (d₁.succAbove d₂).val := h
    rw [max_eq_right h]; rw [succAbove_val] at h1 ⊢; split_ifs at h1 ⊢ <;> omega
  · have h1 : (d₁.succAbove d₂).val ≤ d₁.val := h
    rw [max_eq_left h]; rw [succAbove_val] at h1; split_ifs at h1 ⊢ <;> omega

private lemma le_succAbove_iff {r : ℕ} (a d : Fin (r + 1)) (b : Fin r) :
    a ≤ d.succAbove b ↔ if a ≤ d then a.val ≤ b.val else a.val ≤ b.val + 1 := by
  simp only [Fin.le_def, succAbove_val]; split_ifs <;> omega

private lemma le_two_succAbove_iff {k : ℕ} (d₁ : Fin (k + 2)) (d₂ : Fin (k + 1))
    (i : Fin (k + 2)) (j : Fin k) :
    i ≤ d₁.succAbove (d₂.succAbove j) ↔ if i ≤ min d₁ (d₁.succAbove d₂) then i.val ≤ j.val
      else if i ≤ max d₁ (d₁.succAbove d₂) then i.val ≤ j.val + 1 else i.val ≤ j.val + 2 := by
  rw [le_succAbove_iff, succAbove_val]
  simp only [Fin.le_def, min_succAbove_val, max_succAbove_val]; split_ifs <;> omega

private lemma min_lt_max_succAbove {k : ℕ} (d₁ : Fin (k + 2)) (d₂ : Fin (k + 1)) :
    min d₁ (d₁.succAbove d₂) < max d₁ (d₁.succAbove d₂) := by
  refine lt_of_le_of_ne min_le_max ?_
  rcases le_total d₁ (d₁.succAbove d₂) with h | h
  · rw [min_eq_left h, max_eq_right h]; exact (Fin.succAbove_ne d₁ d₂).symm
  · rw [min_eq_right h, max_eq_left h]; exact Fin.succAbove_ne d₁ d₂

private lemma two_delete_sum_ite_le {k : ℕ} (u : Fin (k + 2) → ZMod 2)
    (d₁ : Fin (k + 2)) (d₂ : Fin (k + 1)) (i : Fin (k + 2)) :
    (∑ ℓ : Fin (k + 2), if i ≤ ℓ then ((u ℓ).val : ℤ) else 0) =
      (∑ j : Fin k, if (if i ≤ min d₁ (d₁.succAbove d₂) then i.val ≤ j.val
          else if i ≤ max d₁ (d₁.succAbove d₂) then i.val ≤ j.val + 1 else i.val ≤ j.val + 2)
        then ((TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ j).val : ℤ) else 0) +
        (if i ≤ min d₁ (d₁.succAbove d₂) then ((u (min d₁ (d₁.succAbove d₂))).val : ℤ) else 0) +
        (if i ≤ max d₁ (d₁.succAbove d₂) then ((u (max d₁ (d₁.succAbove d₂))).val : ℤ) else 0) := by
  have h1 := Fin.sum_univ_succAbove
    (fun ℓ : Fin (k + 2) ↦ if i ≤ ℓ then ((u ℓ).val : ℤ) else 0) d₁
  rw [Fin.sum_univ_succAbove
    (fun a : Fin (k + 1) ↦ if i ≤ d₁.succAbove a then ((u (d₁.succAbove a)).val : ℤ) else 0) d₂]
    at h1
  have hy_sum : (∑ j : Fin k, if i ≤ d₁.succAbove (d₂.succAbove j)
      then ((u (d₁.succAbove (d₂.succAbove j))).val : ℤ) else 0) =
      ∑ j : Fin k, if (if i ≤ min d₁ (d₁.succAbove d₂) then i.val ≤ j.val
        else if i ≤ max d₁ (d₁.succAbove d₂) then i.val ≤ j.val + 1 else i.val ≤ j.val + 2)
        then ((TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ j).val : ℤ) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [le_two_succAbove_iff, TauCeti.deleteAt_apply, Fin.deleteIdx_succ]
  rw [h1, hy_sum]; rcases le_total d₁ (d₁.succAbove d₂) with hle | hle <;>
    [rw [min_eq_left hle, max_eq_right hle]; rw [min_eq_right hle, max_eq_left hle]] <;> ring

private lemma zmod_two_val_bounds (z : ZMod 2) : (0 : ℤ) ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ 1 := by
  fin_cases z <;> decide

private lemma sum_ite_le_add_succ {k : ℕ} (y : Fin k → ℤ) (i c : ℕ) :
    (∑ j : Fin k, if i ≤ j.val + (c + 1) then y j else 0) =
      (∑ j : Fin k, if i ≤ j.val + c then y j else 0) +
        ∑ j : Fin k, if j.val + (c + 1) = i then y j else 0 := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h1 : i ≤ j.val + c
  · simp [h1, show i ≤ j.val + (c + 1) by omega, show j.val + (c + 1) ≠ i by omega]
  · by_cases h2 : j.val + (c + 1) = i
    · simp [h1, h2]
    · simp [h1, h2, show ¬ i ≤ j.val + (c + 1) by omega]

private lemma sum_ite_eq_apply {k : ℕ} (y : Fin k → ℤ) {j₀ : Fin k} {i c : ℕ}
    (hj₀ : j₀.val + c = i) : (∑ j : Fin k, if j.val + c = i then y j else 0) = y j₀ := by
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hne; simp [show j.val + c ≠ i from fun h1 ↦ hne (Fin.ext (by omega))]
  · intro hmem; exact absurd (Finset.mem_univ j₀) hmem

private lemma sum_ite_eq_bounds {k : ℕ} (y : Fin k → ℤ) (hy : ∀ j, 0 ≤ y j ∧ y j ≤ 1)
    (i c : ℕ) : 0 ≤ (∑ j : Fin k, if j.val + c = i then y j else 0) ∧
      (∑ j : Fin k, if j.val + c = i then y j else 0) ≤ 1 := by
  by_cases h : ∃ j₀ : Fin k, j₀.val + c = i
  · obtain ⟨j₀, hj₀⟩ := h; rw [sum_ite_eq_apply y hj₀]; exact hy j₀
  · push Not at h; simp [h]

private lemma tailWeightDiff_sub_base_bounds {k : ℕ} (u : Fin (k + 2) → ZMod 2)
    (d₁ : Fin (k + 2)) (d₂ : Fin (k + 1)) (i : Fin (k + 2)) :
    let y := TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂
    let S_u : ℤ := ∑ ℓ : Fin (k + 2), if i ≤ ℓ then ((u ℓ).val : ℤ) else 0
    let S_y : ℤ := ∑ j : Fin k, if i.val ≤ j.val then ((y j).val : ℤ) else 0
    0 ≤ S_u - S_y ∧ S_u - S_y ≤ 2 := by
  dsimp only; rw [two_delete_sum_ite_le u d₁ d₂ i]
  let yInt : Fin k → ℤ := fun j ↦ ((TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ j).val : ℤ)
  have hyb : ∀ j, 0 ≤ yInt j ∧ yInt j ≤ 1 := fun j ↦ zmod_two_val_bounds _
  have he1 := sum_ite_eq_bounds yInt hyb i.val 1; have he2 := sum_ite_eq_bounds yInt hyb i.val 2
  have hs1 := sum_ite_le_add_succ yInt i.val 0; have hs2 := sum_ite_le_add_succ yInt i.val 1
  simp only [Nat.add_zero, Nat.zero_add, Nat.reduceAdd] at hs1 hs2
  dsimp only [yInt] at he1 he2 hs1 hs2
  have hup1 := zmod_two_val_bounds (u (min d₁ (d₁.succAbove d₂)))
  have hup2 := zmod_two_val_bounds (u (max d₁ (d₁.succAbove d₂)))
  by_cases hi1 : i ≤ min d₁ (d₁.succAbove d₂)
  · simp only [hi1, hi1.trans (min_lt_max_succAbove d₁ d₂).le, ↓reduceIte]; omega
  · by_cases hi2 : i ≤ max d₁ (d₁.succAbove d₂) <;> simp only [hi1, hi2, ↓reduceIte] <;> omega

/-- Tail-weight difference bound for two words sharing a two-deletion descendant:
$|u_i(u, v)| \le 2$ for every coordinate $i$. -/
theorem abs_tailWeightDiff_le_two_of_two_deletion {m : ℕ} {u v : Fin m → ZMod 2}
    {d₁ : Fin m} {d₂ : Fin (m - 1)} {e₁ : Fin m} {e₂ : Fin (m - 1)}
    (hdel : TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt v e₁) e₂) (i : Fin m) :
    |TauCeti.tailWeightDiff u v i| ≤ 2 := by
  rcases m with _ | _ | k
  · exact Fin.elim0 d₁
  · exact Fin.elim0 d₂
  · have hu := tailWeightDiff_sub_base_bounds u d₁ d₂ i
    have hv := tailWeightDiff_sub_base_bounds v e₁ e₂ i
    have htail : TauCeti.tailWeightDiff u v i =
        (∑ ℓ : Fin (k + 2), if i ≤ ℓ then ((u ℓ).val : ℤ) else 0) -
          (∑ ℓ : Fin (k + 2), if i ≤ ℓ then ((v ℓ).val : ℤ) else 0) := by
      rw [TauCeti.tailWeightDiff_def, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by split_ifs <;> ring
    rw [hdel] at hu; rw [htail, abs_le]; omega

private lemma two_succAbove_eq_self_of_lt {k : ℕ} (e₁ : Fin (k + 2)) (e₂ : Fin (k + 1))
    {j : Fin k} (hj : j.val < (min e₁ (e₁.succAbove e₂)).val) :
    e₁.succAbove (e₂.succAbove j) = ⟨j.val, by omega⟩ := by
  have hle : (⟨j.val, by omega⟩ : Fin (k + 2)) ≤ e₁.succAbove (e₂.succAbove j) := by
    rw [le_two_succAbove_iff]; simp only [Fin.le_def]; split_ifs <;> omega
  have hnot : ¬ ((⟨j.val + 1, by omega⟩ : Fin (k + 2)) ≤ e₁.succAbove (e₂.succAbove j)) := by
    rw [le_two_succAbove_iff]; simp only [Fin.le_def]; split_ifs <;> omega
  exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp (Fin.lt_def.mp (lt_of_not_ge hnot)))
    (Fin.le_def.mp hle))

private lemma eq_of_three_signBlocks {k : ℕ} {u v : Fin (k + 2) → ZMod 2}
    (hmom : ∀ r ≤ 2, ∑ i : Fin (k + 2), TauCeti.tailWeightDiff u v i * ((i.val + 1 : ℤ) ^ r) = 0)
    (a b : ℕ) (ha : a ≤ b) (hb : b ≤ k + 2)
    (hb0 : (∀ i : Fin (k + 2), i.val < a → 0 ≤ TauCeti.tailWeightDiff u v i) ∨
      (∀ i : Fin (k + 2), i.val < a → TauCeti.tailWeightDiff u v i ≤ 0))
    (hb1 : (∀ i : Fin (k + 2), a ≤ i.val → i.val < b → 0 ≤ TauCeti.tailWeightDiff u v i) ∨
      (∀ i : Fin (k + 2), a ≤ i.val → i.val < b → TauCeti.tailWeightDiff u v i ≤ 0))
    (hb2 : (∀ i : Fin (k + 2), b ≤ i.val → 0 ≤ TauCeti.tailWeightDiff u v i) ∨
      (∀ i : Fin (k + 2), b ≤ i.val → TauCeti.tailWeightDiff u v i ≤ 0)) : u = v := by
  let p : ℕ → ℕ := fun r ↦ if r = 0 then 0 else if r = 1 then a else if r = 2 then b else k + 2
  refine TauCeti.eq_of_tailWeightDiff_eq_zero
    (TauCeti.eq_zero_of_sum_mul_pow_eq_zero_of_signBlocks hmom p rfl rfl ?_ ?_)
  · intro r hr
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> dsimp [p] <;> omega
  · intro r hr; rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
    · simpa [p] using hb0
    · simpa [p] using hb1
    · simpa [p] using hb2

private lemma tailWeightDiff_swap {m : ℕ} (u v : Fin m → ZMod 2) (i : Fin m) :
    TauCeti.tailWeightDiff u v i = -TauCeti.tailWeightDiff v u i := by
  rw [TauCeti.tailWeightDiff_def, TauCeti.tailWeightDiff_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

private lemma two_del_tailWeightDiff_eq {k : ℕ} {u v : Fin (k + 2) → ZMod 2}
    {d₁ : Fin (k + 2)} {d₂ : Fin (k + 1)} {e₁ : Fin (k + 2)} {e₂ : Fin (k + 1)}
    (hdel : TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt v e₁) e₂) (i : Fin (k + 2)) :
    let yInt : Fin k → ℤ := fun j ↦ ((TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ j).val : ℤ)
    let p₁ := min d₁ (d₁.succAbove d₂); let p₂ := max d₁ (d₁.succAbove d₂)
    let q₁ := min e₁ (e₁.succAbove e₂); let q₂ := max e₁ (e₁.succAbove e₂)
    TauCeti.tailWeightDiff u v i =
      ((∑ j : Fin k, if (if i ≤ p₁ then i.val ≤ j.val else if i ≤ p₂ then i.val ≤ j.val + 1
          else i.val ≤ j.val + 2) then yInt j else 0) +
        (if i ≤ p₁ then ((u p₁).val : ℤ) else 0) + (if i ≤ p₂ then ((u p₂).val : ℤ) else 0)) -
      ((∑ j : Fin k, if (if i ≤ q₁ then i.val ≤ j.val else if i ≤ q₂ then i.val ≤ j.val + 1
          else i.val ≤ j.val + 2) then yInt j else 0) +
        (if i ≤ q₁ then ((v q₁).val : ℤ) else 0) + (if i ≤ q₂ then ((v q₂).val : ℤ) else 0)) := by
  dsimp only; have hu := two_delete_sum_ite_le u d₁ d₂ i
  have hv := two_delete_sum_ite_le v e₁ e₂ i; rw [← hdel] at hv
  rw [show TauCeti.tailWeightDiff u v i =
      (∑ ℓ : Fin (k + 2), if i ≤ ℓ then ((u ℓ).val : ℤ) else 0) -
        (∑ ℓ : Fin (k + 2), if i ≤ ℓ then ((v ℓ).val : ℤ) else 0) from by
    rw [TauCeti.tailWeightDiff_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring, hu, hv]

private lemma two_del_tail_signBlock {k : ℕ} {u v : Fin (k + 2) → ZMod 2}
    {d₁ : Fin (k + 2)} {d₂ : Fin (k + 1)} {e₁ : Fin (k + 2)} {e₂ : Fin (k + 1)}
    (hdel : TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt v e₁) e₂) (cut : Fin (k + 2))
    (hcut1 : max d₁ (d₁.succAbove d₂) ≤ cut) (hcut2 : min e₁ (e₁.succAbove e₂) ≤ cut) :
    (∀ i : Fin (k + 2), cut.val + 1 ≤ i.val → 0 ≤ TauCeti.tailWeightDiff u v i) ∨
      (∀ i : Fin (k + 2), cut.val + 1 ≤ i.val → TauCeti.tailWeightDiff u v i ≤ 0) := by
  let yInt : Fin k → ℤ := fun j ↦ ((TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ j).val : ℤ)
  let q₂ := max e₁ (e₁.succAbove e₂)
  have hmem : ∀ i : Fin (k + 2), cut.val + 1 ≤ i.val → TauCeti.tailWeightDiff u v i = 0 ∨
      ∃ s : ℤ, 0 ≤ s ∧ s ≤ 1 ∧ TauCeti.tailWeightDiff u v i = s - ((v q₂).val : ℤ) := fun i hi ↦ by
    have hp2_lt : max d₁ (d₁.succAbove d₂) < i := lt_of_le_of_lt hcut1 (Fin.lt_def.mpr (by omega))
    have hq1_lt : min e₁ (e₁.succAbove e₂) < i := lt_of_le_of_lt hcut2 (Fin.lt_def.mpr (by omega))
    have hp1_lt : min d₁ (d₁.succAbove d₂) < i := (min_lt_max_succAbove d₁ d₂).trans hp2_lt
    rw [two_del_tailWeightDiff_eq hdel i]
    by_cases hiq2 : i ≤ q₂
    · have hs2 := sum_ite_le_add_succ yInt i.val 1
      have he2 := sum_ite_eq_bounds yInt (fun _ ↦ zmod_two_val_bounds _) i.val 2
      dsimp only [yInt] at hs2 he2; dsimp only [q₂] at hiq2 ⊢; refine Or.inr ⟨_, he2.1, he2.2, ?_⟩
      simp only [not_le_of_gt hp1_lt, not_le_of_gt hp2_lt, not_le_of_gt hq1_lt, hiq2, ↓reduceIte]
      linarith
    · left; dsimp only [q₂] at hiq2
      simp only [not_le_of_gt hp1_lt, not_le_of_gt hp2_lt, not_le_of_gt hq1_lt, hiq2, ↓reduceIte]
      ring
  have hvb := zmod_two_val_bounds (v q₂); by_cases hvq2 : ((v q₂).val : ℤ) = 0 <;>
    [left; right] <;> intro i hi <;> rcases hmem i hi with h | ⟨s, _, _, h⟩ <;> omega

private lemma eq_of_vtSyndrome_eq_of_two_deletion_le {k : ℕ} {u v : Fin (k + 2) → ZMod 2}
    (hv : ∀ {i : Fin (k + 2)} (hi : i.val + 1 < k + 2), v i = 1 → v ⟨i.val + 1, hi⟩ = 0)
    (hf1 : TauCeti.vtSyndrome 1 u = TauCeti.vtSyndrome 1 v)
    (hf2 : TauCeti.vtSyndrome 2 u = TauCeti.vtSyndrome 2 v)
    (hf3 : TauCeti.vtSyndrome 3 u = TauCeti.vtSyndrome 3 v)
    {d₁ : Fin (k + 2)} {d₂ : Fin (k + 1)} {e₁ : Fin (k + 2)} {e₂ : Fin (k + 1)}
    (hpq : min d₁ (d₁.succAbove d₂) ≤ min e₁ (e₁.succAbove e₂))
    (hdel : TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt v e₁) e₂) : u = v := by
  let p₁ := min d₁ (d₁.succAbove d₂); let p₂ := max d₁ (d₁.succAbove d₂)
  let q₁ := min e₁ (e₁.succAbove e₂); let q₂ := max e₁ (e₁.succAbove e₂)
  let y := TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂
  let yInt : Fin k → ℤ := fun j ↦ ((y j).val : ℤ)
  have hp_lt : p₁ < p₂ := min_lt_max_succAbove d₁ d₂
  have hq_lt : q₁ < q₂ := min_lt_max_succAbove e₁ e₂
  have hy_b : ∀ j : Fin k, 0 ≤ yInt j ∧ yInt j ≤ 1 := fun j ↦ zmod_two_val_bounds (y j)
  have hmom : ∀ r ≤ 2, ∑ i : Fin (k + 2), TauCeti.tailWeightDiff u v i * ((i.val + 1 : ℤ) ^ r) =
      0 := fun r hr ↦ by
    have h := TauCeti.vtSyndrome_sub_vtSyndrome_eq (r + 1) u v
    simp only [Nat.add_sub_cancel] at h
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
      simp only [Nat.reduceAdd, zero_add] at h <;> linarith
  have hblock_init (cut : Fin (k + 2)) (hp2 : cut ≤ p₂) (hq1 : cut ≤ q₁) :
      (∀ i : Fin (k + 2), i.val < cut.val + 1 → 0 ≤ TauCeti.tailWeightDiff u v i) ∨
        (∀ i : Fin (k + 2), i.val < cut.val + 1 → TauCeti.tailWeightDiff u v i ≤ 0) := by
    let c : ℤ := ((u p₂).val : ℤ) - ((v q₁).val : ℤ) - ((v q₂).val : ℤ)
    have hmem : ∀ i : Fin (k + 2), i.val < cut.val + 1 →
        ∃ s : ℤ, 0 ≤ s ∧ s ≤ 1 ∧ TauCeti.tailWeightDiff u v i = c + s := fun i hi ↦ by
      have hc' : i ≤ cut := Fin.le_def.mpr (by omega)
      have hip2 := hc'.trans hp2; have hiq1 := hc'.trans hq1; have hiq2 := hiq1.trans hq_lt.le
      rw [two_del_tailWeightDiff_eq hdel i]
      by_cases hip1 : i ≤ p₁
      · dsimp only [p₁, p₂, q₁, q₂] at hip1 hip2 hiq1 hiq2 ⊢
        refine ⟨((u p₁).val : ℤ), (zmod_two_val_bounds _).1, (zmod_two_val_bounds _).2, ?_⟩
        simp only [hip1, hip2, hiq1, hiq2, ↓reduceIte]; ring
      · have hs1 := sum_ite_le_add_succ yInt i.val 0
        have he1 := sum_ite_eq_bounds yInt hy_b i.val 1
        dsimp only [yInt, y, p₁, p₂, q₁, q₂] at hs1 he1 hip1 hip2 hiq1 hiq2 ⊢
        refine ⟨_, he1.1, he1.2, ?_⟩
        simp only [hip1, hip2, hiq1, hiq2, ↓reduceIte]; simp only [Nat.add_zero] at hs1; linarith
    rcases le_or_gt 0 c with hc | hc <;>
      [left; right] <;> intro i hi <;> obtain ⟨s, _, _, h⟩ := hmem i hi <;> omega
  have hblock_mid (lo hi : Fin (k + 2)) (hlo : q₁ ≤ lo) (h1 : hi ≤ p₂) (h2 : hi ≤ q₂) :
      (∀ i : Fin (k + 2), lo.val + 1 ≤ i.val → i.val < hi.val + 1 →
        0 ≤ TauCeti.tailWeightDiff u v i) ∨
      (∀ i : Fin (k + 2), lo.val + 1 ≤ i.val → i.val < hi.val + 1 →
        TauCeti.tailWeightDiff u v i ≤ 0) := by
    have hc (i : Fin (k + 2)) (hi1 : lo.val + 1 ≤ i.val) (hi2 : i.val < hi.val + 1) :
        TauCeti.tailWeightDiff u v i = ((u p₂).val : ℤ) - ((v q₂).val : ℤ) := by
      have hq1_lt : q₁ < i := lt_of_le_of_lt hlo (Fin.lt_def.mpr (by omega))
      have hp1_lt : p₁ < i := lt_of_le_of_lt hpq hq1_lt
      have hip2 : i ≤ p₂ := (Fin.le_def.mpr (by omega)).trans h1
      have hiq2 : i ≤ q₂ := (Fin.le_def.mpr (by omega)).trans h2
      dsimp only [p₁, p₂, q₁, q₂] at hp1_lt hip2 hq1_lt hiq2 ⊢
      rw [two_del_tailWeightDiff_eq hdel i]
      simp only [not_le_of_gt hp1_lt, hip2, not_le_of_gt hq1_lt, hiq2, ↓reduceIte]; ring
    rcases le_or_gt 0 (((u p₂).val : ℤ) - ((v q₂).val : ℤ)) with h | h <;>
      [left; right] <;> intro i hi1 hi2 <;> rw [hc i hi1 hi2] <;> linarith
  rcases le_or_gt q₁ p₂ with hq1p2 | hp2q1
  · rcases le_or_gt p₂ q₂ with hp2q2 | hq2p2
    · exact eq_of_three_signBlocks hmom (q₁.val + 1) (p₂.val + 1) (Nat.add_le_add_right hq1p2 1)
        p₂.isLt (hblock_init q₁ hq1p2 le_rfl) (hblock_mid q₁ p₂ le_rfl le_rfl hp2q2)
        (two_del_tail_signBlock hdel p₂ le_rfl hq1p2)
    · have hswap := two_del_tail_signBlock hdel.symm q₂ le_rfl (hpq.trans hq_lt.le)
      exact eq_of_three_signBlocks hmom (q₁.val + 1) (q₂.val + 1)
        (Nat.add_le_add_right hq_lt.le 1) q₂.isLt (hblock_init q₁ hq1p2 le_rfl)
        (hblock_mid q₁ q₂ le_rfl hq2p2.le le_rfl) (by
          rcases hswap with h | h <;>
            [right; left] <;> intro i hi <;> rw [tailWeightDiff_swap] <;> have := h i hi <;> omega)
  · have hblock1 :
        (∀ i : Fin (k + 2), p₂.val + 1 ≤ i.val → i.val < q₁.val + 1 →
          0 ≤ TauCeti.tailWeightDiff u v i) ∨
        (∀ i : Fin (k + 2), p₂.val + 1 ≤ i.val → i.val < q₁.val + 1 →
          TauCeti.tailWeightDiff u v i ≤ 0) := by
      let d : ℤ := ((v q₁).val : ℤ) + ((v q₂).val : ℤ)
      have hmem1 : ∀ i : Fin (k + 2), p₂.val + 1 ≤ i.val → i.val < q₁.val + 1 →
          ∃ s : ℤ, 0 ≤ s ∧ s ≤ 1 ∧ TauCeti.tailWeightDiff u v i = s - d := fun i hi1 hi2 ↦ by
        have hp2_lt : p₂ < i := Fin.lt_def.mpr (by omega)
        have hp1_lt : p₁ < i := hp_lt.trans hp2_lt
        have hiq1 : i ≤ q₁ := Fin.le_def.mpr (by omega); have hiq2 := hiq1.trans hq_lt.le
        have h2k : 2 ≤ i.val ∧ i.val ≤ k := by
          have := hp_lt; have := hq_lt; have := q₂.isLt; have := Fin.le_def.mp hiq1; omega
        let j₂ : Fin k := ⟨i.val - 2, by omega⟩; let j₁ : Fin k := ⟨i.val - 1, by omega⟩
        have hy_eq (j : Fin k) (hj : j.val < q₁.val) : y j = v ⟨j.val, by omega⟩ := by
          dsimp only [y]; rw [hdel, TauCeti.deleteAt_apply, TauCeti.deleteAt_apply,
            Fin.deleteIdx_succ, Fin.deleteIdx_succ]
          exact congrArg v (two_succAbove_eq_self_of_lt e₁ e₂ hj)
        have hsum_le1 : yInt j₂ + yInt j₁ ≤ 1 := by
          change ((y j₂).val : ℤ) + ((y j₁).val : ℤ) ≤ 1
          rw [hy_eq j₂ (by change i.val - 2 < q₁.val; have := Fin.le_def.mp hiq1; omega),
            hy_eq j₁ (by change i.val - 1 < q₁.val; have := Fin.le_def.mp hiq1; omega)]
          by_cases hv1 : v ⟨i.val - 2, by omega⟩ = 1
          · have hv0 := hv (i := ⟨i.val - 2, by omega⟩) (by dsimp; omega) hv1
            rw [show (⟨(⟨i.val - 2, by omega⟩ : Fin (k + 2)).val + 1, by dsimp; omega⟩ :
                Fin (k + 2)) = ⟨i.val - 1, by omega⟩ from Fin.ext (by dsimp; omega)] at hv0
            rw [hv1, hv0]; decide
          · rw [(by decide : ∀ z : ZMod 2, z ≠ 1 → z = 0) _ hv1]
            simpa using (zmod_two_val_bounds (v ⟨i.val - 1, by omega⟩)).2
        have hs1 := sum_ite_le_add_succ yInt i.val 0; have hs2 := sum_ite_le_add_succ yInt i.val 1
        have he1 := sum_ite_eq_apply yInt (j₀ := j₁) (i := i.val) (c := 1) (by simp [j₁]; omega)
        have he2 := sum_ite_eq_apply yInt (j₀ := j₂) (i := i.val) (c := 2) (by simp [j₂]; omega)
        refine ⟨yInt j₂ + yInt j₁, by have := (hy_b j₂).1; have := (hy_b j₁).1; omega,
          hsum_le1, ?_⟩
        dsimp only [yInt, y, p₁, p₂, q₁, q₂] at hs1 hs2 he1 he2 hp1_lt hp2_lt hiq1 hiq2 ⊢
        rw [two_del_tailWeightDiff_eq hdel i]
        simp only [not_le_of_gt hp1_lt, not_le_of_gt hp2_lt, hiq1, hiq2, ↓reduceIte]
        simp only [Nat.add_zero] at hs1; linarith
      have := zmod_two_val_bounds (v q₁); have := zmod_two_val_bounds (v q₂)
      by_cases hd0 : d = 0 <;>
        [left; right] <;> intro i hi1 hi2 <;> obtain ⟨s, _, _, h⟩ := hmem1 i hi1 hi2 <;> omega
    exact eq_of_three_signBlocks hmom (p₂.val + 1) (q₁.val + 1)
      (Nat.add_le_add_right hp2q1.le 1) q₁.isLt
      (hblock_init p₂ le_rfl hp2q1.le) hblock1 (two_del_tail_signBlock hdel q₁ hp2q1.le le_rfl)

/-- **Three-moment sign-block uniqueness without consecutive $1$s**: if $u, v \in \mathbb{F}_2^m$
($m \ge 2$) avoid consecutive $1$s, share the same first three VT syndromes $f_1, f_2, f_3$, and
agree after deleting two coordinates from each, then $u = v$. -/
theorem eq_of_vtSyndrome_eq_of_two_deletion_noAdjacentOnes {m : ℕ} {u v : Fin m → ZMod 2}
    (hm : 2 ≤ m)
    (hu : ∀ {i : Fin m} (hi : i.val + 1 < m), u i = 1 → u ⟨i.val + 1, hi⟩ = 0)
    (hv : ∀ {i : Fin m} (hi : i.val + 1 < m), v i = 1 → v ⟨i.val + 1, hi⟩ = 0)
    (hf1 : TauCeti.vtSyndrome 1 u = TauCeti.vtSyndrome 1 v)
    (hf2 : TauCeti.vtSyndrome 2 u = TauCeti.vtSyndrome 2 v)
    (hf3 : TauCeti.vtSyndrome 3 u = TauCeti.vtSyndrome 3 v)
    {d₁ : Fin m} {d₂ : Fin (m - 1)} {e₁ : Fin m} {e₂ : Fin (m - 1)}
    (hdel : TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt v e₁) e₂) : u = v := by
  rcases m with _ | _ | k <;> try omega
  rcases le_total (min d₁ (d₁.succAbove d₂)) (min e₁ (e₁.succAbove e₂)) with hpq | hqp
  · exact eq_of_vtSyndrome_eq_of_two_deletion_le hv hf1 hf2 hf3 hpq hdel
  · exact (eq_of_vtSyndrome_eq_of_two_deletion_le hu hf1.symm hf2.symm hf3.symm
      hqp hdel.symm).symm

end VTIdentities

section HammingTwo

private def listInd10 : List (ZMod 2) → List (ZMod 2)
  | [] => []
  | [_] => []
  | a :: b :: t => (if a = 1 ∧ b = 0 then (1 : ZMod 2) else 0) :: listInd10 (b :: t)

private def listHammingDist : List (ZMod 2) → List (ZMod 2) → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: u, b :: v => (if a = b then 0 else 1) + listHammingDist u v

private lemma listHammingDist_comm : ∀ u v : List (ZMod 2),
    listHammingDist u v = listHammingDist v u
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: u, b :: v => by simp only [listHammingDist, listHammingDist_comm u v, @eq_comm _ a b]

private lemma listHammingDist_self : ∀ u : List (ZMod 2), listHammingDist u u = 0
  | [] => rfl
  | _ :: u => by simp [listHammingDist, listHammingDist_self u]

private lemma listHammingDist_le_length : ∀ u v : List (ZMod 2), listHammingDist u v ≤ u.length
  | [], _ | _ :: _, [] => by simp [listHammingDist]
  | _ :: u, _ :: v => by
    simp only [listHammingDist, List.length_cons]
    have := listHammingDist_le_length u v; split_ifs <;> omega

private lemma listInd10_of_eq_ofFn : ∀ u : List (ZMod 2),
    listInd10 u = List.ofFn (adjTransitionInd 1 0 (fun i : Fin u.length ↦ u[i]))
  | [] | [_] => rfl
  | a :: b :: t => by
    simp only [listInd10, List.length_cons, List.ofFn_succ, List.cons.injEq]
    refine ⟨by simp [adjTransitionInd_apply], (listInd10_of_eq_ofFn (b :: t)).trans ?_⟩
    exact congrArg List.ofFn (funext fun i ↦ by simp [adjTransitionInd_apply])

private lemma card_filter_ne_eq_listHammingDist :
    ∀ (u v : List (ZMod 2)) (hlen : u.length = v.length),
      (Finset.univ.filter fun i : Fin u.length ↦ u[i] ≠ v[i.cast hlen]).card =
        listHammingDist u v
  | [], [], _ => by simp [listHammingDist]
  | a :: u, b :: v, hlen => by
    have ih := card_filter_ne_eq_listHammingDist u v (Nat.succ.inj hlen)
    rw [Finset.card_filter] at ih ⊢
    rw [show (∑ i : Fin (a :: u).length, if (a :: u)[i] ≠ (b :: v)[i.cast hlen] then 1 else 0) =
        ∑ i : Fin (u.length + 1),
          if (a :: u)[i.val] ≠ (b :: v)[i.val]'(hlen ▸ i.isLt) then 1 else 0 from rfl,
      Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [show (∑ i : Fin u.length,
        if u[i.val] ≠ v[i.val]'(Nat.succ.inj hlen ▸ i.isLt) then 1 else 0) =
      listHammingDist u v from ih, listHammingDist]
    by_cases hab : a = b <;> simp [hab]

private lemma listInd10_tail : ∀ {a b : ZMod 2} {u v : List (ZMod 2)},
    listInd10 (a :: u) = listInd10 (b :: v) → listInd10 u = listInd10 v
  | _, _, [], [] => fun _ ↦ rfl
  | _, _, _ :: _, _ :: _ => fun h ↦ by simp only [listInd10, List.cons.injEq] at h; exact h.2
  | _, _, [], _ :: _ | _, _, _ :: _, [] => fun h ↦ by simp [listInd10] at h

private lemma listInd10_one_head_eq {a b : ZMod 2} {u v : List (ZMod 2)}
    (h : listInd10 (1 :: a :: u) = listInd10 (1 :: b :: v)) : a = b := by
  simp only [listInd10, List.cons.injEq, true_and] at h
  exact (by decide : ∀ x y : ZMod 2,
    (if x = 0 then (1 : ZMod 2) else 0) = (if y = 0 then 1 else 0) → x = y) a b h.1

private lemma listInd10_zero_one_ne {u v : List (ZMod 2)} :
    listInd10 (1 :: 0 :: u) ≠ listInd10 (0 :: v) := by cases v <;> simp [listInd10]

private lemma listInd10_of_zero_head : ∀ {a : ZMod 2} {u v : List (ZMod 2)},
    listInd10 (0 :: u) = listInd10 (1 :: a :: v) → a = 1
  | _, [], _ => fun h ↦ by simp [listInd10] at h
  | a, _ :: _, _ => fun h ↦ by
    simp only [listInd10, show (0 : ZMod 2) ≠ 1 by decide, false_and, ↓reduceIte,
      List.cons.injEq, true_and] at h
    exact (by decide : ∀ x : ZMod 2, (0 : ZMod 2) = (if x = 0 then 1 else 0) → x = 1) a h.1

private lemma listInd10_of_one_zero_head {a : ZMod 2} {u v : List (ZMod 2)}
    (h : listInd10 (1 :: a :: u) = listInd10 (0 :: v)) : a = 1 :=
  listInd10_of_zero_head h.symm

private lemma zmod2_ne_cases {a b : ZMod 2} (hne : a ≠ b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by revert a b hne; decide

private lemma zmod2_eq_one_of_ne_zero {a : ZMod 2} (h : a ≠ 0) : a = 1 := by revert a h; decide

private lemma sublist_of_ne_head {a c : ZMod 2} {z u : List (ZMod 2)} (hne : a ≠ c)
    (h : a :: z <+ c :: u) : a :: z <+ u := by
  cases h with | cons _ h1 => exact h1 | cons_cons _ _ => exact absurd rfl hne

private lemma eq_of_sublist_cons_ne {a c : ZMod 2} {z u : List (ZMod 2)} (hne : a ≠ c)
    (hlen : (a :: z).length = u.length) (h : a :: z <+ c :: u) : u = a :: z :=
  ((sublist_of_ne_head hne h).eq_of_length hlen).symm

private lemma replicate_one_sublist : ∀ (z w : List (ZMod 2)) (k : ℕ),
    z.length = w.length → listInd10 (1 :: z) = listInd10 (1 :: w) →
    z <+ List.replicate k 1 ++ w → z = w
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, hlen, _, _ | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | _ :: z', _ :: w', k, hlen, hind, hsub => by
    have hab := listInd10_one_head_eq hind; subst hab
    induction k with
    | zero => simpa using hsub.eq_of_length hlen
    | succ k ihk =>
      simp only [List.replicate_succ, List.cons_append] at hsub
      cases hsub with
      | cons _ h1 => exact ihk h1
      | cons_cons _ h1 =>
        exact congrArg (1 :: ·) (replicate_one_sublist z' w' (k + 1) (Nat.succ.inj hlen)
          (listInd10_tail hind) (by simpa [List.replicate_succ', List.append_assoc] using h1))

private lemma lemmaA : ∀ (u v : List (ZMod 2)) (c : ZMod 2),
    u.length = v.length → listInd10 u = listInd10 v → v <+ c :: u → listHammingDist u v ≤ 1
  | [], [], _, _, _, _ => by decide
  | [], _ :: _, _, hlen, _, _ | _ :: _, [], _, hlen, _, _ => by simp at hlen
  | a :: u', b :: v', c, hlen, hind, hsub => by
    cases hsub with
    | cons _ h1 => rw [h1.eq_of_length hlen.symm, listHammingDist_self]; decide
    | cons_cons _ h1 =>
      by_cases hab : a = b
      · subst hab
        simpa [listHammingDist] using lemmaA u' v' a (Nat.succ.inj hlen) (listInd10_tail hind) h1
      · have huv : u' = v' := by
          have hlen' : u'.length = v'.length := Nat.succ.inj hlen
          rcases u' with _ | ⟨x, u''⟩; · rcases v' with _ | _ <;> simp_all
          rcases v' with _ | ⟨y, v''⟩; · simp at hlen'
          have ht := listInd10_tail hind
          rcases zmod2_ne_cases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · obtain rfl := listInd10_of_zero_head hind
            exact eq_of_sublist_cons_ne (by decide) hlen'.symm h1
          · obtain rfl := listInd10_of_one_zero_head hind
            cases h1 with
            | cons _ h2 => cases h2 with
              | cons _ h3 => have := h3.length_le; simp at hlen' this; omega
              | cons_cons _ h3 =>
                exact congrArg (1 :: ·) (h3.eq_of_length (Nat.succ.inj hlen').symm).symm
            | cons_cons _ h2 => exact congrArg (1 :: ·) (replicate_one_sublist v'' u'' 1
                (Nat.succ.inj hlen').symm ht.symm (by simpa using h2)).symm
        rw [huv]; simp [listHammingDist, listHammingDist_self, hab]

private lemma sublemmaC : ∀ (n : ℕ) (z w : List (ZMod 2)),
    z.length = n → z.length = w.length → listInd10 z = listInd10 w → z <+ 1 :: 0 :: w →
    listHammingDist z w ≤ 1 := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro z w hzn hlen hind hsub
  rcases z with _ | ⟨a, z'⟩; · cases w <;> simp [listHammingDist]
  rcases w with _ | ⟨b, w'⟩; · simp at hlen
  cases hsub with
  | cons _ h1 =>
    rw [listHammingDist_comm]; exact lemmaA (b :: w') (a :: z') 0 hlen.symm hind.symm h1
  | cons_cons _ h1 =>
    rcases z' with _ | ⟨x, z''⟩
    · cases w' with
      | nil => simp [listHammingDist]; split_ifs <;> omega
      | cons _ _ => simp at hlen
    rcases w' with _ | ⟨y, w''⟩; · simp at hlen
    have hlen'' : z''.length = w''.length := Nat.succ.inj (Nat.succ.inj hlen)
    by_cases hb : b = 0
    · subst hb; obtain rfl := listInd10_of_one_zero_head hind
      rw [eq_of_sublist_cons_ne (by decide) (Nat.succ.inj hlen)
        (sublist_of_ne_head (by decide) h1)]
      simp [listHammingDist, listHammingDist_self]
    · obtain rfl := zmod2_eq_one_of_ne_zero hb
      obtain rfl := listInd10_one_head_eq hind; have ht := listInd10_tail hind
      by_cases hx : x = 1
      · subst hx; have heq : z'' = w'' := by
          cases sublist_of_ne_head (by decide) h1 with
          | cons _ h3 => exact (List.cons.inj (h3.eq_of_length (Nat.succ.inj hlen))).2
          | cons_cons _ h3 => exact replicate_one_sublist z'' w'' 1 hlen'' ht (by simpa using h3)
        rw [heq]; simp [listHammingDist_self]
      · have hx0 : x = 0 := (by decide : ∀ c : ZMod 2, c ≠ 1 → c = 0) x hx; subst hx0
        cases h1 with
        | cons _ h2 =>
          rw [eq_of_sublist_cons_ne (by decide) (Nat.succ.inj hlen) h2]
          simp [listHammingDist_self]
        | cons_cons _ h2 =>
          simpa [listHammingDist] using ih z''.length (by simp at hzn; omega) z'' w'' rfl
            hlen'' (listInd10_tail ht) h2

private lemma p1 : ∀ (z u v : List (ZMod 2)), u.length = v.length → listInd10 u = listInd10 v →
    z.length + 1 = u.length → z <+ u → z <+ v → listHammingDist u v ≤ 1 := by
  let asym (z' u' v' : List (ZMod 2)) (a c : ZMod 2) (hlen : (a :: u').length = (c :: v').length)
      (hind : listInd10 (a :: u') = listInd10 (c :: v')) (hzu : z'.length + 1 = u'.length)
      (hac : a ≠ c) (h1 : c :: z' <+ u') (h2 : z' <+ v') :
      listHammingDist (a :: u') (c :: v') ≤ 1 := by
    have hu' : u' = c :: z' := (h1.eq_of_length hzu).symm; subst hu'
    rcases zmod2_ne_cases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases v' with _ | ⟨d, v''⟩; · simp at hlen
      obtain rfl := listInd10_of_zero_head hind
      rw [replicate_one_sublist z' v'' 1 (by simp at hlen; omega) (listInd10_tail hind)
        (by simpa using h2)]; simp [listHammingDist, listHammingDist_self]
    · exact absurd hind listInd10_zero_one_ne
  intro z; induction z with
  | nil => intro u v _ _ hu _; have := listHammingDist_le_length u v; simp at hu; omega
  | cons c z' ih =>
    intro u v hlen hind hzu_len hzu hzv
    rcases u with _ | ⟨a, u'⟩; · simp at hzu_len
    rcases v with _ | ⟨b, v'⟩; · simp at hlen
    have hlen' : u'.length = v'.length := Nat.succ.inj hlen; have ht := listInd10_tail hind
    cases hzu with
    | cons _ h1 => cases hzv with
      | cons _ h2 =>
        rw [← h1.eq_of_length (Nat.succ.inj hzu_len),
          ← h2.eq_of_length ((Nat.succ.inj hzu_len).trans hlen')]
        simp only [listHammingDist, listHammingDist_self]; split_ifs <;> omega
      | cons_cons _ h2 =>
        by_cases hac : a = c
        · subst hac
          simpa [listHammingDist] using ih u' v' hlen' ht (Nat.succ.inj hzu_len)
            ((List.sublist_cons_self _ _).trans h1) h2
        · exact asym z' u' v' a c hlen hind (Nat.succ.inj hzu_len) hac h1 h2
    | cons_cons _ h1 => cases hzv with
      | cons _ h2 =>
        by_cases hbc : b = c
        · subst hbc
          simpa [listHammingDist] using ih u' v' hlen' ht (Nat.succ.inj hzu_len) h1
            ((List.sublist_cons_self _ _).trans h2)
        · rw [listHammingDist_comm]; exact asym z' v' u' b c hlen.symm hind.symm
            ((Nat.succ.inj hzu_len).trans hlen') hbc h2 h1
      | cons_cons _ h2 =>
        simpa [listHammingDist] using ih u' v' hlen' ht (Nat.succ.inj hzu_len) h1 h2

private lemma lemmaB : ∀ (n : ℕ) (u v z : List (ZMod 2)), u.length = n → u.length = v.length →
    listInd10 (1 :: u) = listInd10 (1 :: v) → z.length + 2 = u.length →
    1 :: z <+ u → z <+ v → listHammingDist u v ≤ 1 := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro u v z hun hlen hind hzu_len hzu hzv
  rcases u with _ | ⟨x, u'⟩; · simp at hzu_len
  rcases v with _ | ⟨y, v'⟩; · simp at hlen
  obtain rfl := listInd10_one_head_eq hind
  have hlen' : u'.length = v'.length := Nat.succ.inj hlen; have ht := listInd10_tail hind
  by_cases hx : x = 0
  · subst hx
    have hu' : u' = 1 :: z := eq_of_sublist_cons_ne (by decide) (by simp at hzu_len; omega) hzu
    rw [hu'] at hlen' ht; rcases v' with _ | ⟨d, w'⟩; · simp at hlen'
    have hdw : w'.length = z.length := by simp at hlen'; omega
    rcases z with _ | ⟨e, z'⟩
    · cases w' with
      | nil => simp [hu', listHammingDist]; split_ifs <;> omega
      | cons _ _ => simp at hdw
    by_cases hd : d = 0
    · subst hd; cases hzv with
      | cons _ h2 =>
        by_cases he : e = 0
        · subst he; exact absurd (listInd10_tail ht) listInd10_zero_one_ne
        · obtain rfl := zmod2_eq_one_of_ne_zero he; cases h2 with | cons _ h3 =>
          rw [hu', ← h3.eq_of_length hdw.symm]; simp [listHammingDist, listHammingDist_self]
      | cons_cons _ _ => exact absurd (listInd10_tail ht) listInd10_zero_one_ne
    · obtain rfl := zmod2_eq_one_of_ne_zero hd; have ht' := listInd10_tail ht
      cases hzv with
      | cons _ h2 =>
        rw [hu', replicate_one_sublist (e :: z') w' 1 hdw.symm ht' (by simpa using h2),
          listHammingDist_self]; decide
      | cons_cons _ h2 =>
        rcases w' with _ | ⟨f, w''⟩; · simp at hdw
        obtain rfl := listInd10_one_head_eq ht'
        simpa [hu', listHammingDist] using sublemmaC z'.length z' w'' rfl
          (by simp at hdw; omega) (listInd10_tail (listInd10_tail ht')) h2
  · obtain rfl := zmod2_eq_one_of_ne_zero hx; cases hzu with
    | cons _ h1 =>
      have hu' : u' = 1 :: z := (h1.eq_of_length (by simp at hzu_len; omega)).symm
      rw [hu'] at hlen' ht; rcases v' with _ | ⟨d, w'⟩; · simp at hlen'
      obtain rfl := listInd10_one_head_eq ht
      rw [hu', replicate_one_sublist z w' 2 (by simp at hlen'; omega) (listInd10_tail ht)
        (by simpa using hzv), listHammingDist_self]; decide
    | cons_cons _ h1 =>
      rcases z with _ | ⟨d, z'⟩
      · simp only [listHammingDist, ↓reduceIte, Nat.zero_add]
        exact (listHammingDist_le_length u' v').trans (by simp at hzu_len; omega)
      · cases hzv with
        | cons _ h2 =>
          simpa [listHammingDist] using p1 (d :: z') u' v' hlen' (listInd10_tail ht)
            (by simp at hzu_len; omega) h1 h2
        | cons_cons _ h2 =>
          simpa [listHammingDist] using ih u'.length (by simp at hun; omega) u' v' z' rfl
            hlen' ht (by simp at hzu_len; omega) h1 h2

private lemma p2_asym (a c : ZMod 2) (z' u' v' : List (ZMod 2))
    (hlen : (a :: u').length = (c :: v').length)
    (hind : listInd10 (a :: u') = listInd10 (c :: v')) (hzlen : z'.length + 2 = u'.length)
    (hac : a ≠ c) (h1 : c :: z' <+ u') (h2 : z' <+ v') :
    listHammingDist (a :: u') (c :: v') ≤ 2 := by
  have hlen' : u'.length = v'.length := Nat.succ.inj hlen; have ht := listInd10_tail hind
  rcases u' with _ | ⟨x, u''⟩; · simp at hzlen
  rcases v' with _ | ⟨y, v''⟩; · simp at hlen'
  have hlen'' : u''.length = v''.length := Nat.succ.inj hlen'
  rcases zmod2_ne_cases hac with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain rfl := listInd10_of_zero_head hind; have ht' := listInd10_tail ht
    by_cases hx : x = 0
    · subst hx
      have hu'' : u'' = 1 :: z' := eq_of_sublist_cons_ne (by decide) (by simp at hzlen; omega) h1
      subst hu''; rcases v'' with _ | ⟨d, w''⟩; · simp at hlen'
      obtain rfl := listInd10_of_zero_head ht
      rw [replicate_one_sublist z' w'' 2 (by simp at hlen'; omega) ht' (by simpa using h2)]
      simp [listHammingDist, listHammingDist_self]
    · obtain rfl := zmod2_eq_one_of_ne_zero hx
      have hz'u : z' <+ u'' := by
        cases h1 with
        | cons _ h3 => exact (List.sublist_cons_self _ _).trans h3
        | cons_cons _ h3 => exact h3
      have hdist : listHammingDist u'' v'' ≤ 1 := by
        rcases z' with _ | ⟨d, z''⟩
        · have := listHammingDist_le_length u'' v''; simp at hzlen; omega
        · cases h2 with
          | cons _ h3 => exact p1 (d :: z'') u'' v'' hlen'' ht' (by simp at hzlen; omega) hz'u h3
          | cons_cons _ h3 =>
            have h1u : 1 :: z'' <+ u'' := by
              cases h1 with
              | cons _ h4 => exact (List.sublist_cons_self _ _).trans h4
              | cons_cons _ h4 => exact h4
            exact lemmaB u''.length u'' v'' z'' rfl hlen'' ht (by simp at hzlen; omega) h1u h3
      simp [listHammingDist]; omega
  · obtain rfl := listInd10_of_one_zero_head hind
    have hu'' : u'' = 0 :: z' := eq_of_sublist_cons_ne (by decide) (by simp at hzlen; omega) h1
    subst hu''; rcases v'' with _ | ⟨d, w''⟩; · simp at hlen'
    have hsub_ind := ht; simp only [listInd10, List.cons.injEq] at hsub_ind
    have hy1 : y = 1 ∧ d = 0 := (by decide : ∀ u v : ZMod 2,
      (1 : ZMod 2) = (if u = 1 ∧ v = 0 then 1 else 0) → u = 1 ∧ v = 0) y d
      (by simpa using hsub_ind.1)
    rcases hy1 with ⟨rfl, rfl⟩
    have hrec := sublemmaC z'.length z' w'' rfl (by simp at hlen'; omega)
      (listInd10_tail hsub_ind.2) h2
    simp [listHammingDist]; omega

private lemma p2 : ∀ (n : ℕ) (z u v : List (ZMod 2)), u.length = n → u.length = v.length →
    listInd10 u = listInd10 v → z.length + 2 = u.length →
    z <+ u → z <+ v → listHammingDist u v ≤ 2 := by
  intro n; induction n using Nat.strong_induction_on with | ind n ih =>
  intro z u v hun hlen hind hzu_len hzu hzv
  rcases z with _ | ⟨c, z'⟩; · have := listHammingDist_le_length u v; simp at hzu_len; omega
  rcases u with _ | ⟨a, u'⟩; · simp at hzu_len
  rcases v with _ | ⟨b, v'⟩; · simp at hlen
  have hlen' : u'.length = v'.length := Nat.succ.inj hlen
  have ht := listInd10_tail hind; have hlt : u'.length < n := by simp at hun; omega
  cases hzu with
  | cons _ h1 => cases hzv with
    | cons _ h2 =>
      have hp := p1 (c :: z') u' v' hlen' ht (by simp at hzu_len; omega) h1 h2
      simp only [listHammingDist]; split_ifs <;> omega
    | cons_cons _ h2 =>
      by_cases hac : a = c
      · subst hac
        simpa [listHammingDist] using ih u'.length hlt z' u' v' rfl hlen' ht
          (by simp at hzu_len; omega) ((List.sublist_cons_self _ _).trans h1) h2
      · exact p2_asym a c z' u' v' hlen hind (by simp at hzu_len; omega) hac h1 h2
  | cons_cons _ h1 => cases hzv with
    | cons _ h2 =>
      rw [listHammingDist_comm]; by_cases hbc : b = c
      · subst hbc
        simpa [listHammingDist] using ih u'.length hlt z' v' u' hlen'.symm hlen'.symm
          ht.symm (by simp at hzu_len hlen'; omega) ((List.sublist_cons_self _ _).trans h2) h1
      · exact p2_asym b c z' v' u' hlen.symm hind.symm (by simp at hzu_len hlen'; omega) hbc h2 h1
    | cons_cons _ h2 =>
      simpa [listHammingDist] using ih u'.length hlt z' u' v' rfl hlen' ht
        (by simp at hzu_len; omega) h1 h2

/-- If two binary lists of equal length have identical $10$-transition indicators and longest
common subsequence length at least $n - 2$, then they differ in at most $2$ positions. -/
theorem hammingDist_le_two_of_adjTransitionInd_eq_of_lcsLength (u v : List (ZMod 2))
    (hlen : u.length = v.length)
    (hind : List.ofFn (adjTransitionInd 1 0 (fun i : Fin u.length ↦ u[i])) =
      List.ofFn (adjTransitionInd 1 0 (fun i : Fin v.length ↦ v[i])))
    (hlcs : u.length - 2 ≤ List.lcsLength u v) :
    (Finset.univ.filter fun i : Fin u.length ↦ u[i] ≠ v[i.cast hlen]).card ≤ 2 := by
  rw [card_filter_ne_eq_listHammingDist u v hlen]
  by_cases hu : u.length ≤ 2
  · exact (listHammingDist_le_length u v).trans hu
  · obtain ⟨w, hwu, hwv, hwlen⟩ := List.exists_sublist_length_eq_lcsLength u v
    let z := w.take (u.length - 2)
    have hzlen : z.length + 2 = u.length := by simp [z, List.length_take, hwlen]; omega
    exact p2 u.length z u v rfl hlen
      (by rw [listInd10_of_eq_ofFn, listInd10_of_eq_ofFn, hind]) hzlen
      ((List.take_sublist _ _).trans hwu) ((List.take_sublist _ _).trans hwv)

/-- If two binary words of length $n$ have equal $10$-transition indicators and share a common
subsequence of length $n - 2$, then their Hamming distance is at most $2$. -/
theorem hammingDist_le_two_of_adjTransitionInd_eq {n : ℕ} {c c' : Fin n → ZMod 2}
    (hind : adjTransitionInd 1 0 c = adjTransitionInd 1 0 c')
    {y : List (ZMod 2)} (hlen : y.length = n - 2)
    (hc : y <+ List.ofFn c) (hc' : y <+ List.ofFn c') :
    hammingDist c c' ≤ 2 := by
  let u := List.ofFn c; let v := List.ofFn c'
  have hul : u.length = n := List.length_ofFn; have hvl : v.length = n := List.length_ofFn
  have huv_len : u.length = v.length := hul.trans hvl.symm
  have hind' : List.ofFn (adjTransitionInd 1 0 (fun i : Fin u.length ↦ u[i])) =
      List.ofFn (adjTransitionInd 1 0 (fun i : Fin v.length ↦ v[i])) :=
    List.ext_getElem (by simp [hul, hvl]) fun i hi _ ↦ by
      simp only [List.length_ofFn] at hi
      simpa [u, v, adjTransitionInd_apply] using congrFun hind ⟨i, by omega⟩
  rw [show hammingDist c c' =
      (Finset.univ.filter fun i : Fin u.length ↦ u[i] ≠ v[i.cast huv_len]).card from by
    rw [hammingDist]; refine Finset.card_bij (fun i _ ↦ i.cast hul.symm)
      (fun i hi ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; simpa [u, v])
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨j.cast hul, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        simpa [u, v, Fin.cast] using hj⟩, rfl⟩)]
  exact hammingDist_le_two_of_adjTransitionInd_eq_of_lcsLength u v huv_len hind'
    (by rw [hul, ← hlen]; exact List.length_le_lcsLength_of_sublist hc hc')

end HammingTwo

/-! ### 3. Sima–Raviv–Bruck syndrome maps, code family, and bounds -/

section SimaRavivBruck

/-- Sima–Raviv–Bruck primary syndrome map sending $x \in \mathbb{F}_2^n$ to the first three
higher-order VT syndromes of `adjTransitionInd 1 0 x` modulo $2n$, $n^2$, and $n^3$. -/
def simaF (n : ℕ) (x : Fin n → ZMod 2) : ZMod (2 * n) × ZMod (n ^ 2) × ZMod (n ^ 3) :=
  ((TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 x) : ZMod (2 * n)),
    (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 x) : ZMod (n ^ 2)),
    (TauCeti.vtSyndrome 3 (adjTransitionInd 1 0 x) : ZMod (n ^ 3)))

/-- Definitional formula for `InformationTheory.simaF`. -/
theorem simaF_def (n : ℕ) (x : Fin n → ZMod 2) :
    simaF n x = ((TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 x) : ZMod (2 * n)),
      (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 x) : ZMod (n ^ 2)),
      (TauCeti.vtSyndrome 3 (adjTransitionInd 1 0 x) : ZMod (n ^ 3))) := by rfl

/-- First coordinate of `InformationTheory.simaF`. -/
@[simp, grind =]
theorem simaF_fst (n : ℕ) (x : Fin n → ZMod 2) :
    (simaF n x).1 = (TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 x) : ZMod (2 * n)) := by rfl

/-- Second coordinate of `InformationTheory.simaF`. -/
@[simp, grind =]
theorem simaF_snd_fst (n : ℕ) (x : Fin n → ZMod 2) :
    (simaF n x).2.1 = (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 x) : ZMod (n ^ 2)) := by rfl

/-- Third coordinate of `InformationTheory.simaF`. -/
@[simp, grind =]
theorem simaF_snd_snd (n : ℕ) (x : Fin n → ZMod 2) :
    (simaF n x).2.2 = (TauCeti.vtSyndrome 3 (adjTransitionInd 1 0 x) : ZMod (n ^ 3)) := by rfl

/-- Coordinatewise equality criterion for `InformationTheory.simaF`. -/
theorem simaF_eq_iff {n : ℕ} (x y : Fin n → ZMod 2) :
    simaF n x = simaF n y ↔
      (TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 x) : ZMod (2 * n)) =
          (TauCeti.vtSyndrome 1 (adjTransitionInd 1 0 y) : ZMod (2 * n)) ∧
        (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 x) : ZMod (n ^ 2)) =
          (TauCeti.vtSyndrome 2 (adjTransitionInd 1 0 y) : ZMod (n ^ 2)) ∧
        (TauCeti.vtSyndrome 3 (adjTransitionInd 1 0 x) : ZMod (n ^ 3)) =
          (TauCeti.vtSyndrome 3 (adjTransitionInd 1 0 y) : ZMod (n ^ 3)) := by
  simp only [simaF, Prod.mk.injEq]

/-- Sima–Raviv–Bruck auxiliary syndrome map sending $x \in \mathbb{F}_2^n$ to the weight of
`adjTransitionInd 0 1 x` modulo $3$ and its second-order VT syndrome modulo $2n$. -/
def simaH (n : ℕ) (x : Fin n → ZMod 2) : ZMod 3 × ZMod (2 * n) :=
  ((hammingNorm (adjTransitionInd 0 1 x) : ZMod 3),
    (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 x) : ZMod (2 * n)))

/-- Definitional formula for `InformationTheory.simaH`. -/
theorem simaH_def (n : ℕ) (x : Fin n → ZMod 2) :
    simaH n x = ((hammingNorm (adjTransitionInd 0 1 x) : ZMod 3),
      (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 x) : ZMod (2 * n))) := by rfl

/-- First coordinate of `InformationTheory.simaH`. -/
@[simp, grind =]
theorem simaH_fst (n : ℕ) (x : Fin n → ZMod 2) :
    (simaH n x).1 = (hammingNorm (adjTransitionInd 0 1 x) : ZMod 3) := by rfl

/-- Second coordinate of `InformationTheory.simaH`. -/
@[simp, grind =]
theorem simaH_snd (n : ℕ) (x : Fin n → ZMod 2) :
    (simaH n x).2 = (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 x) : ZMod (2 * n)) := by rfl

/-- Coordinatewise equality criterion for `InformationTheory.simaH`. -/
theorem simaH_eq_iff {n : ℕ} (x y : Fin n → ZMod 2) :
    simaH n x = simaH n y ↔
      (hammingNorm (adjTransitionInd 0 1 x) : ZMod 3) =
          (hammingNorm (adjTransitionInd 0 1 y) : ZMod 3) ∧
        (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 x) : ZMod (2 * n)) =
          (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 y) : ZMod (2 * n)) := by
  simp only [simaH, Prod.mk.injEq]

/-- Sima–Raviv–Bruck two-deletion correcting code of length $n$ with syndrome residues
$(a_1, a_2, a_3)$ for `simaF` and $(a_4, a_5)$ for `simaH`. -/
def simaRavivBruckCode (n : ℕ) (a₁ : ZMod (2 * n)) (a₂ : ZMod (n ^ 2)) (a₃ : ZMod (n ^ 3))
    (a₄ : ZMod 3) (a₅ : ZMod (2 * n)) : Set (Fin n → ZMod 2) :=
  {x | simaF n x = (a₁, a₂, a₃) ∧ simaH n x = (a₄, a₅)}

/-- Definitional formula for `InformationTheory.simaRavivBruckCode`. -/
theorem simaRavivBruckCode_def (n : ℕ) (a₁ : ZMod (2 * n)) (a₂ : ZMod (n ^ 2))
    (a₃ : ZMod (n ^ 3)) (a₄ : ZMod 3) (a₅ : ZMod (2 * n)) :
    simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅ =
      {x | simaF n x = (a₁, a₂, a₃) ∧ simaH n x = (a₄, a₅)} := by rfl

/-- Membership characterization for `InformationTheory.simaRavivBruckCode`. -/
@[simp, grind =]
theorem mem_simaRavivBruckCode_iff (n : ℕ) (a₁ : ZMod (2 * n)) (a₂ : ZMod (n ^ 2))
    (a₃ : ZMod (n ^ 3)) (a₄ : ZMod 3) (a₅ : ZMod (2 * n)) (x : Fin n → ZMod 2) :
    x ∈ simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅ ↔
      simaF n x = (a₁, a₂, a₃) ∧ simaH n x = (a₄, a₅) := by rfl

private lemma int_dvd_sub_of_zmod_nat_eq {a b M : ℕ} (h : (a : ZMod M) = (b : ZMod M)) :
    (M : ℤ) ∣ (a : ℤ) - (b : ℤ) :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp (by push_cast; exact sub_eq_zero.mpr h)

private lemma zmod_nat_eq_of_abs_lt {a b M : ℕ} (h : (a : ZMod M) = (b : ZMod M))
    (hlt : |(a : ℤ) - (b : ℤ)| < (M : ℤ)) : a = b :=
  Int.ofNat.inj (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd (int_dvd_sub_of_zmod_nat_eq h) hlt))

private lemma zmod2_ne_pm_one {a b : ZMod 2} (h : a ≠ b) :
    (a.val : ℤ) - (b.val : ℤ) = 1 ∨ (a.val : ℤ) - (b.val : ℤ) = -1 := by
  revert a b h; decide

private lemma vtSyndrome_one_sub_eq_filter_sum {n : ℕ} (c c' : Fin n → ZMod 2) :
    (TauCeti.vtSyndrome 1 c : ℤ) - (TauCeti.vtSyndrome 1 c' : ℤ) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ c i ≠ c' i),
        ((i.val : ℤ) + 1) * (((c i).val : ℤ) - ((c' i).val : ℤ)) := by
  have h1 : (TauCeti.vtSyndrome 1 c : ℤ) - (TauCeti.vtSyndrome 1 c' : ℤ) =
      ∑ i : Fin n, ((i.val : ℤ) + 1) * (((c i).val : ℤ) - ((c' i).val : ℤ)) := by
    rw [TauCeti.vtSyndrome_one_eq, TauCeti.vtSyndrome_one_eq, Nat.cast_sum, Nat.cast_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  rw [h1, eq_comm]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have heq : c i = c' i := by simpa using hi
  simp [heq]

private lemma eq_of_vtSyndrome_one_eq_of_hammingDist_le_two {n : ℕ} {c c' : Fin n → ZMod 2}
    (hvt : TauCeti.vtSyndrome 1 c = TauCeti.vtSyndrome 1 c') (hdist : hammingDist c c' ≤ 2) :
    c = c' := by
  let S : Finset (Fin n) := Finset.univ.filter fun i ↦ c i ≠ c' i
  have hS : S.card ≤ 2 := hdist
  have hsum : ∑ i ∈ S, ((i.val : ℤ) + 1) * (((c i).val : ℤ) - ((c' i).val : ℤ)) = 0 := by
    rw [← vtSyndrome_one_sub_eq_filter_sum, hvt, sub_self]
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact funext fun i ↦ not_not.mp fun hne ↦ h0 (Finset.mem_univ i) hne
  · obtain ⟨i, hiS⟩ := Finset.card_eq_one.mp h1
    have hi : i ∈ S := hiS ▸ Finset.mem_singleton_self i
    rw [hiS, Finset.sum_singleton] at hsum
    rcases zmod2_ne_pm_one (Finset.mem_filter.mp hi).2 with h | h <;> rw [h] at hsum <;> omega
  · obtain ⟨i, j, hij, hijS⟩ := Finset.card_eq_two.mp h2
    have hiS : i ∈ S := hijS ▸ Finset.mem_insert_self i {j}
    have hjS : j ∈ S := hijS ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
    rw [hijS, Finset.sum_pair hij] at hsum
    rcases zmod2_ne_pm_one (Finset.mem_filter.mp hiS).2 with hi | hi <;>
      rcases zmod2_ne_pm_one (Finset.mem_filter.mp hjS).2 with hj | hj <;>
      rw [hi, hj] at hsum <;> omega

/-- Every Sima–Raviv–Bruck code `simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅` of block length $n \ge 3$
is a binary $2$-deletion code. -/
theorem isDeletionCode_simaRavivBruckCode {n : ℕ} (hn : 3 ≤ n) (a₁ : ZMod (2 * n))
    (a₂ : ZMod (n ^ 2)) (a₃ : ZMod (n ^ 3)) (a₄ : ZMod 3) (a₅ : ZMod (2 * n)) :
    PaperLib.Set.IsDeletionCode (simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅) 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  intro c hc c' hc' y hlen hsubc hsubc'
  obtain ⟨hFc, hHc⟩ := (mem_simaRavivBruckCode_iff _ _ _ _ _ _ c).mp hc
  obtain ⟨hFc', hHc'⟩ := (mem_simaRavivBruckCode_iff _ _ _ _ _ _ c').mp hc'
  have hF := hFc.trans hFc'.symm; have hH := hHc.trans hHc'.symm
  rw [simaF_eq_iff] at hF; rw [simaH_eq_iff] at hH
  let u := adjTransitionInd 1 0 c; let v := adjTransitionInd 1 0 c'
  obtain ⟨z, hzlen, hzc, hzc'⟩ :=
    exists_del2_adjTransitionInd_of_sublist (by decide : (1 : ZMod 2) ≠ 0) hlen hsubc hsubc'
  obtain ⟨d₁, d₂, hzd⟩ := exists_del2_of_sublist hzlen hzc
  obtain ⟨e₁, e₂, hze⟩ := exists_del2_of_sublist hzlen hzc'
  have hdel : TauCeti.deleteAt (TauCeti.deleteAt u d₁) d₂ =
      TauCeti.deleteAt (TauCeti.deleteAt v e₁) e₂ := List.ofFn_inj.mp (hzd.symm.trans hze)
  have hbd : ∀ r : ℕ, |(TauCeti.vtSyndrome (r + 1) u : ℤ) - (TauCeti.vtSyndrome (r + 1) v : ℤ)| ≤
      ∑ i : Fin (m + 2), 2 * ((i.val : ℤ) + 1) ^ r := fun r ↦ by
    rw [TauCeti.vtSyndrome_sub_vtSyndrome_eq (r + 1) u v, Nat.add_sub_cancel]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi_nonneg : (0 : ℤ) ≤ ((i.val : ℤ) + 1) ^ r := pow_nonneg (by omega) r
    rw [abs_mul, abs_of_nonneg hi_nonneg]
    exact mul_le_mul_of_nonneg_right (abs_tailWeightDiff_le_two_of_two_deletion hdel i) hi_nonneg
  have hf1 : TauCeti.vtSyndrome 1 u = TauCeti.vtSyndrome 1 v := by
    have h1 := hbd 0
    simp only [zero_add, pow_zero, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    exact zmod_nat_eq_of_abs_lt hF.1 (by push_cast at h1 ⊢; linarith)
  have hf2 : TauCeti.vtSyndrome 2 u = TauCeti.vtSyndrome 2 v := by
    have hs : (∑ i : Fin (m + 2), (2 : ℤ) * ((i.val : ℤ) + 1) ^ 1) =
        ((m : ℤ) + 2) * (m + 3) := by
      rw [← show ((2 * ∑ k ∈ Finset.range (m + 2), (k + 1) : ℕ) : ℤ) =
          ((m : ℤ) + 2) * (m + 3) by exact_mod_cast two_mul_sum_range_add_one (m + 1),
        Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have h1 := hs ▸ hbd 1
    exact zmod_nat_eq_of_abs_lt hF.2.1 (by push_cast at h1 ⊢; nlinarith)
  have hf3 : TauCeti.vtSyndrome 3 u = TauCeti.vtSyndrome 3 v := by
    have hs : 3 * (∑ i : Fin (m + 2), (2 : ℤ) * ((i.val : ℤ) + 1) ^ 2) =
        ((m : ℤ) + 2) * (m + 3) * (2 * m + 5) := by
      rw [Finset.mul_sum, ← show ((6 * ∑ k ∈ Finset.range (m + 2), (k + 1) ^ 2 : ℕ) : ℤ) =
          ((m : ℤ) + 2) * (m + 3) * (2 * m + 5) by
        exact_mod_cast (six_mul_sum_range_add_one_sq (m + 1)).trans (by ring),
        ← Fin.sum_univ_eq_sum_range]
      push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h1 := hs ▸ mul_le_mul_of_nonneg_left (hbd 2) (by decide : (0 : ℤ) ≤ 3)
    exact zmod_nat_eq_of_abs_lt hF.2.2 (by push_cast at h1 ⊢; nlinarith [sq_nonneg (m : ℤ)])
  have huv : u = v := eq_of_vtSyndrome_eq_of_two_deletion_noAdjacentOnes (by omega)
    (fun hi ↦ adjTransitionInd_noAdjacentOnes (by decide) c hi)
    (fun hi ↦ adjTransitionInd_noAdjacentOnes (by decide) c' hi) hf1 hf2 hf3 hdel
  have hdist : hammingDist c c' ≤ 2 :=
    hammingDist_le_two_of_adjTransitionInd_eq huv hlen hsubc hsubc'
  have hn1 : 1 ≤ m + 3 := by omega
  let z0 : Fin (m + 3) := ⟨0, hn1⟩
  let zL : Fin (m + 3) := ⟨m + 3 - 1, Nat.sub_lt hn1 zero_lt_one⟩
  let δL : ℤ := ((c zL).val : ℤ) - ((c' zL).val : ℤ)
  let δ₀ : ℤ := ((c z0).val : ℤ) - ((c' z0).val : ℤ)
  have hδ : δL = δ₀ := by
    have hsc := sum_adjTransitionInd_sub hn1 c; have hsc' := sum_adjTransitionInd_sub hn1 c'
    rw [show adjTransitionInd 1 0 c = adjTransitionInd 1 0 c' from huv] at hsc
    have := zmod_two_val_bounds (c zL); have := zmod_two_val_bounds (c' zL)
    have := zmod_two_val_bounds (c z0); have := zmod_two_val_bounds (c' z0)
    have hsub : (hammingNorm (adjTransitionInd 0 1 c) : ℤ) -
        (hammingNorm (adjTransitionInd 0 1 c') : ℤ) = δL - δ₀ := by
      dsimp only [δL, δ₀, zL, z0]; linarith
    have h0 := Int.eq_zero_of_abs_lt_dvd (int_dvd_sub_of_zmod_nat_eq hH.1)
      (by rw [hsub, abs_lt]; omega)
    linarith
  have hdvdH2 : (2 * ((m : ℤ) + 3)) ∣ (((m + 3) * (m + 4) / 2 : ℕ) : ℤ) * δL -
      ((TauCeti.vtSyndrome 1 c : ℤ) - (TauCeti.vtSyndrome 1 c' : ℤ)) := by
    have h2c := vtSyndrome_two_adjTransitionInd_sub hn1 c
    have h2c' := vtSyndrome_two_adjTransitionInd_sub hn1 c'
    rw [show adjTransitionInd 1 0 c = adjTransitionInd 1 0 c' from huv] at h2c
    have hdvd := int_dvd_sub_of_zmod_nat_eq hH.2
    rw [show (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 c) : ℤ) -
        (TauCeti.vtSyndrome 2 (adjTransitionInd 0 1 c') : ℤ) =
        (((m + 3) * (m + 4) / 2 : ℕ) : ℤ) * δL -
          ((TauCeti.vtSyndrome 1 c : ℤ) - (TauCeti.vtSyndrome 1 c' : ℤ)) by
      dsimp only [δL, zL]; linarith] at hdvd
    push_cast at hdvd; exact hdvd
  let S : Finset (Fin (m + 3)) := Finset.univ.filter fun i ↦ c i ≠ c' i
  by_cases hcl : c zL = c' zL
  · rw [show δL = 0 by simp [δL, hcl], mul_zero, zero_sub, dvd_neg] at hdvdH2
    have hle : |(TauCeti.vtSyndrome 1 c : ℤ) - (TauCeti.vtSyndrome 1 c' : ℤ)| ≤
        ∑ _i ∈ S, ((m : ℤ) + 2) := by
      rw [vtSyndrome_one_sub_eq_filter_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hival : (i.val : ℤ) + 1 ≤ m + 2 := by
        have hneL : i ≠ zL := fun h ↦ (Finset.mem_filter.mp hi).2 (h ▸ hcl)
        have := Fin.val_ne_of_ne hneL; dsimp [zL] at this; omega
      have := zmod_two_val_bounds (c i); have := zmod_two_val_bounds (c' i)
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity)
        (abs_le.mpr ⟨by omega, by omega⟩)).trans hival
    simp only [Finset.sum_const, nsmul_eq_mul] at hle
    have hScard : (S.card : ℤ) ≤ 2 := by exact_mod_cast hdist
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvdH2 (by nlinarith)
    exact eq_of_vtSyndrome_one_eq_of_hammingDist_le_two (by omega) hdist
  · have hc0 : c z0 ≠ c' z0 := fun h ↦ hcl <|
      (show ∀ x y : ZMod 2, x.val = y.val → x = y by decide) _ _ (by
        have h1 : δ₀ = 0 := by simp [δ₀, h]
        dsimp only [δL, δ₀] at hδ h1; omega)
    have hz_ne : z0 ≠ zL := Fin.ext_iff.not.mpr (by dsimp [z0, zL]; omega)
    have hSeq : S = {z0, zL} := (Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩)
      (by rw [Finset.card_pair hz_ne]; exact hdist)).symm
    have hvt_diff : (TauCeti.vtSyndrome 1 c : ℤ) - (TauCeti.vtSyndrome 1 c' : ℤ) =
        ((m : ℤ) + 4) * δL := by
      rw [vtSyndrome_one_sub_eq_filter_sum]; change ∑ i ∈ S, _ = _
      rw [hSeq, Finset.sum_pair hz_ne]
      have hzv : (zL.val : ℤ) = m + 2 := by change ((m + 3 - 1 : ℕ) : ℤ) = m + 2; omega
      dsimp only [δ₀, δL] at hδ ⊢; rw [show (z0.val : ℤ) = 0 from rfl, hzv]; linarith
    rw [hvt_diff, show (((m + 3) * (m + 4) / 2 : ℕ) : ℤ) * δL - ((m : ℤ) + 4) * δL =
        ((((m + 3) * (m + 4) / 2 : ℕ) : ℤ) - (m + 4)) * δL by ring] at hdvdH2
    have hdvd_pm : (2 * ((m : ℤ) + 3)) ∣ (((m + 3) * (m + 4) / 2 : ℕ) : ℤ) - (m + 4) := by
      rcases zmod2_ne_pm_one hcl with h | h
      · simpa [δL, h] using hdvdH2
      · exact dvd_neg.mp (by simpa [δL, h] using hdvdH2)
    have htwo_mul : 2 * (((m + 3) * (m + 4) / 2 : ℕ) : ℤ) = ((m : ℤ) + 3) * (m + 4) := by
      exact_mod_cast Nat.mul_div_cancel' (Nat.two_dvd_mul_add_one (m + 3))
    have h1 : ((m : ℤ) + 3) ∣ ((m : ℤ) + 3) * (m + 2) - 2 := by
      rw [show ((m : ℤ) + 3) * (m + 2) - 2 =
          2 * ((((m + 3) * (m + 4) / 2 : ℕ) : ℤ) - (m + 4)) by linarith]
      exact dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ 2) hdvd_pm) 2
    have := Int.le_of_dvd (by decide)
      ((dvd_sub_right (dvd_mul_right ((m : ℤ) + 3) (m + 2))).mp h1)
    omega

/-- Every Sima–Raviv–Bruck code `simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅` of block length $n \ge 3$
is $2$-insdel-correcting. -/
theorem isInsdelCorrecting_simaRavivBruckCode {n : ℕ} (hn : 3 ≤ n) (a₁ : ZMod (2 * n))
    (a₂ : ZMod (n ^ 2)) (a₃ : ZMod (n ^ 3)) (a₄ : ZMod 3) (a₅ : ZMod (2 * n)) :
    PaperLib.Set.IsInsdelCorrecting (simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅) 2 :=
  (isDeletionCode_simaRavivBruckCode hn a₁ a₂ a₃ a₄ a₅).isInsdelCorrecting

/-- **Pigeonhole cardinality lower bound**: for every $n \ge 3$, there exists a Sima–Raviv–Bruck
$2$-deletion code $C \subseteq \mathbb{F}_2^n$ of size $|C| \ge 2^n / (12 n^7)$. -/
theorem exists_simaRavivBruckCode_card_ge (n : ℕ) (hn : 3 ≤ n) :
    ∃ a₁ : ZMod (2 * n), ∃ a₂ : ZMod (n ^ 2), ∃ a₃ : ZMod (n ^ 3),
      ∃ a₄ : ZMod 3, ∃ a₅ : ZMod (2 * n), ∃ C : Finset (Fin n → ZMod 2),
        (C : Set (Fin n → ZMod 2)) = simaRavivBruckCode n a₁ a₂ a₃ a₄ a₅ ∧
          PaperLib.Set.IsDeletionCode (C : Set (Fin n → ZMod 2)) 2 ∧
          (2 : ℝ) ^ n / (12 * (n : ℝ) ^ 7) ≤ (#C : ℝ) := by
  have : NeZero (2 * n) := ⟨by omega⟩; have : NeZero (n ^ 2) := ⟨pow_ne_zero 2 (by omega)⟩
  have : NeZero (n ^ 3) := ⟨pow_ne_zero 3 (by omega)⟩
  let T := (ZMod (2 * n) × ZMod (n ^ 2) × ZMod (n ^ 3)) × (ZMod 3 × ZMod (2 * n))
  let fib (t : T) : Finset (Fin n → ZMod 2) :=
    Finset.univ.filter fun x ↦ (simaF n x, simaH n x) = t
  have hfib_eq (t : T) : (fib t : Set (Fin n → ZMod 2)) =
      simaRavivBruckCode n t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 := by
    ext x; simp [fib, mem_simaRavivBruckCode_iff, Prod.ext_iff, and_assoc]
  have hsum : ∑ t : T, #(fib t) = 2 ^ n := by
    simpa [fib, Fintype.card_pi, ZMod.card] using Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin n → ZMod 2))) (t := (Finset.univ : Finset T))
      (g := fun x ↦ (simaF n x, simaH n x))
  by_contra! hlt
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦
    hlt t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2 (fib t) (hfib_eq t)
      (hfib_eq t ▸ isDeletionCode_simaRavivBruckCode hn _ _ _ _ _)
  have hsum_lhs : (∑ t : T, (#(fib t) : ℝ)) = (2 : ℝ) ^ n := by exact_mod_cast hsum
  have hcardT : (Fintype.card T : ℝ) = 12 * (n : ℝ) ^ 7 := by
    simp only [T, Fintype.card_prod, ZMod.card]; push_cast; ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardT,
    mul_div_cancel₀ _ (by positivity), hsum_lhs] at hsum_lt
  exact lt_irrefl _ hsum_lt

/-- Nontrivial two-deletion code witness at $n = 3$: `![0, 0, 0]` and `![1, 1, 1]` are distinct
codewords of the $2$-deletion code `simaRavivBruckCode 3 0 0 0 0 0`. -/
theorem simaRavivBruckCode_nontrivial_witness :
    let c₀ : Fin 3 → ZMod 2 := ![0, 0, 0]
    let c₁ : Fin 3 → ZMod 2 := ![1, 1, 1]
    c₀ ∈ simaRavivBruckCode 3 0 0 0 0 0 ∧ c₁ ∈ simaRavivBruckCode 3 0 0 0 0 0 ∧
      c₀ ≠ c₁ ∧ PaperLib.Set.IsDeletionCode (simaRavivBruckCode 3 0 0 0 0 0) 2 :=
  ⟨by rw [mem_simaRavivBruckCode_iff, simaF_def, simaH_def]; decide,
    by rw [mem_simaRavivBruckCode_iff, simaF_def, simaH_def]; decide,
    by decide, isDeletionCode_simaRavivBruckCode (by decide) 0 0 0 0 0⟩

/-- Sharpness of $n \ge 3$: at $n = 2$, `simaRavivBruckCode 2 0 0 0 0 0` contains both
`![0, 0]` and `![1, 1]` and fails to be a $2$-deletion code. -/
theorem not_isDeletionCode_simaRavivBruckCode_two :
    ¬ PaperLib.Set.IsDeletionCode (simaRavivBruckCode 2 0 0 0 0 0) 2 := fun h ↦
  (by decide : (![0, 0] : Fin 2 → ZMod 2) ≠ ![1, 1]) (h _
    (by rw [mem_simaRavivBruckCode_iff, simaF_def, simaH_def]; decide) _
    (by rw [mem_simaRavivBruckCode_iff, simaF_def, simaH_def]; decide)
    [] (by decide) (List.nil_sublist _) (List.nil_sublist _))

end SimaRavivBruck

end InformationTheory

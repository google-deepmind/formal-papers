module

public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Combinatorics.Derangements.Multiset
public import PaperLib.Order.Monotone.BalancingExtrema
public import Mathlib.Data.Matrix.Basic

import Mathlib.Data.Fintype.Perm

/-!
# Colored Anagrams, Zero-Diagonal Contingency Matrices, and Integer Muirhead Chains

This module develops the discrete majorization, multiset anagram, and contingency-matrix
infrastructure underlying multiset derangement counts and permutation match inequalities:

1. **Integer Muirhead chains (`Combinatorics`)**: Any majorization `x ≺ y` between
   `Fin q → ℕ` tuples (cast to `ℝ`) decomposes into a finite chain of antitone unit-balancing
   steps `balancingStep` across gaps `≥ 2`. Consequently, every permutation-invariant,
   balancing-monotone function `F` (including via gap-two checks) satisfies `F y ≤ F x`.
2. **Multiset anagrams and zero-diagonal contingency matrices (`Equiv.Perm`)**: We define
   `Equiv.Perm.colorAnagrams`, `Equiv.Perm.derangedColorAnagrams`, `Equiv.Perm.multisetAnagrams`,
   `Equiv.Perm.derangedAnagrams`, `Equiv.Perm.contingencyMatrices`,
   `Equiv.Perm.zeroDiagContingencyMatrices`, `Equiv.Perm.permContingencyMatrix`, and the
   inverse-factorial weight `Equiv.Perm.derangedMatrixWeight` (along with its signed extension
   `Equiv.Perm.derangedMatrixWeightInt` and `Equiv.Perm.invFactorialInt`), establish the exact
   contingency-matrix fiber count and diagonal-prescribed permutation count, and link `B(z)` to
   `(derangedAnagrams z).toFinset.card` and `(multisetDerangements z).toFinset.card`.

## Main declarations

- `Combinatorics.exists_antitone_balancingStep_chain_of_majorizedBy`,
  `IsBalancingMonotone.le_of_majorizedBy`, `IsPermInvariant.le_of_majorizedBy_of_gap_two`:
  discrete integer Muirhead unit-balancing chain and discrete Schur-monotonicity.
- `Equiv.Perm.colorAnagrams`, `Equiv.Perm.derangedColorAnagrams`, `Equiv.Perm.multisetAnagrams`,
  `Equiv.Perm.derangedAnagrams`, `Equiv.Perm.mem_colorAnagrams_iff_exists_perm`,
  `Equiv.Perm.card_multisetDerangements_eq_prod_factorial_mul_card_derangedAnagrams`: colored and
  multiset anagrams and their factorial fiber relation with multiset derangements.
- `Equiv.Perm.contingencyMatrices`, `Equiv.Perm.zeroDiagContingencyMatrices`,
  `Equiv.Perm.permContingencyMatrix`, `Equiv.Perm.invFactorialInt`,
  `Equiv.Perm.derangedMatrixWeight`, `Equiv.Perm.derangedMatrixWeightInt`,
  `Equiv.Perm.invFactorialInt_ratio_ge`, `Equiv.Perm.card_filter_permContingencyMatrix_mul`,
  `Equiv.Perm.card_derangedAnagrams_eq_prod_factorial_mul_derangedMatrixWeight`,
  `Equiv.Perm.card_multisetDerangements_eq_prod_factorial_sq_mul_derangedMatrixWeight`,
  `Equiv.Perm.card_filter_diagCount_eq`, `Equiv.Perm.card_filter_nonMatchDiagCount_eq`:
  contingency matrix fibers and diagonal-prescribed counts.

## References

* Felipe Gonçalves, *A component-wise inequality for permutation matches*, arXiv:2609.31979
  (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Nat

/-! ### Section 1: Integer Muirhead Chains and Discrete Schur-Monotonicity -/

section IntegerMuirhead

private lemma antitone_balancingStep_of_mid_eq {q : ℕ} {x y : Fin q → ℕ} {j k : Fin q}
    (hx : Antitone x) (hy : Antitone y) (hjk : j < k) (hxyj : x j < y j) (hyxk : y k < x k)
    (hmid : ∀ i : Fin q, j < i → i < k → y i = x i) :
    Antitone (balancingStep y k j) := by
  intro a b hab
  have hkj : k ≠ j := hjk.ne.symm
  rcases hab.eq_or_lt with rfl | hablt
  · exact le_rfl
  by_cases haj : a = j
  · subst a
    rw [balancingStep_apply_right hkj]
    by_cases hbk : b = k
    · subst b; rw [balancingStep_apply_left hkj]; have := hx hjk.le; omega
    · rw [balancingStep_apply_of_ne hbk (Fin.ne_of_gt hablt)]
      rcases lt_or_gt_of_ne hbk with hbklt | hkblt
      · rw [hmid b hablt hbklt]; have := hx hablt.le; omega
      · have := hx hjk.le; have := hy hkblt.le; omega
  · by_cases hak : a = k
    · subst a
      rw [balancingStep_apply_left hkj]
      have hbj : b ≠ j := fun h ↦ by subst h; exact absurd (hablt.trans hjk) (lt_irrefl _)
      rw [balancingStep_apply_of_ne (Fin.ne_of_gt hablt) hbj]
      have := hy hablt.le; omega
    · rw [balancingStep_apply_of_ne hak haj]
      by_cases hbj : b = j
      · subst b; rw [balancingStep_apply_right hkj]; have := hy hablt.le; omega
      · by_cases hbk : b = k
        · subst b; rw [balancingStep_apply_left hkj]
          rcases lt_or_gt_of_ne haj with hajlt | hjalt
          · have := hx hjk.le; have := hy hajlt.le; omega
          · rw [hmid a hjalt hablt]; have := hx hablt.le; omega
        · rw [balancingStep_apply_of_ne hbk hbj]; exact hy hablt.le

private lemma prefixSum_nat_le_balancingStep {q : ℕ} {x y : Fin q → ℕ} {j k : Fin q}
    (hjk : j < k) (hbefore : ∀ i : Fin q, i < k → x i ≤ y i) (hxyj : x j < y j)
    (hle : ∀ l : ℕ, TauCeti.prefixSum l x ≤ TauCeti.prefixSum l y) (l : ℕ) :
    TauCeti.prefixSum l x ≤ TauCeti.prefixSum l (balancingStep y k j) := by
  have hkj : k ≠ j := hjk.ne.symm
  have hsum_step : ∀ u : Fin q → ℕ, ∀ m : ℕ, 1 ≤ u j →
      TauCeti.prefixSum m (balancingStep u k j) + (if (j : ℕ) < m then 1 else 0) =
        TauCeti.prefixSum m u + (if (k : ℕ) < m then 1 else 0) := by
    intro u m huj
    by_cases hkm : (k : ℕ) < m
    · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
      have hjm : (j : ℕ) < m := (Fin.lt_def.mp hjk).trans hkm
      have hkmem : k ∈ univ.filter (fun i : Fin q ↦ i.val < m) := by simp [hkm]
      have hjmem : j ∈ (univ.filter (fun i : Fin q ↦ i.val < m)).erase k :=
        mem_erase.mpr ⟨hjk.ne, mem_filter.mpr ⟨mem_univ _, hjm⟩⟩
      have hcongr : ∑ i ∈ ((univ.filter fun i : Fin q ↦ i.val < m).erase k).erase j,
          balancingStep u k j i =
          ∑ i ∈ ((univ.filter fun i : Fin q ↦ i.val < m).erase k).erase j, u i :=
        sum_congr rfl fun i hi ↦ balancingStep_apply_of_ne
          (mem_erase.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
      rw [← add_sum_erase _ (balancingStep u k j) hkmem, ← add_sum_erase _ _ hjmem,
        ← add_sum_erase _ u hkmem, ← add_sum_erase _ _ hjmem,
        balancingStep_apply_left hkj, balancingStep_apply_right hkj, hcongr,
        ite_eq_left hjm, ite_eq_left hkm]
      omega
    · by_cases hjm : (j : ℕ) < m
      · rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
        have hjmem : j ∈ univ.filter (fun i : Fin q ↦ i.val < m) := by simp [hjm]
        have hcongr : ∑ i ∈ (univ.filter fun i : Fin q ↦ i.val < m).erase j,
            balancingStep u k j i =
            ∑ i ∈ (univ.filter fun i : Fin q ↦ i.val < m).erase j, u i :=
          sum_congr rfl fun i hi ↦ balancingStep_apply_of_ne
            (fun hik ↦ by subst hik; exact hkm (mem_filter.mp (mem_erase.mp hi).2).2)
            (mem_erase.mp hi).1
        rw [← add_sum_erase _ (balancingStep u k j) hjmem, ← add_sum_erase _ u hjmem,
          balancingStep_apply_right hkj, hcongr, ite_eq_left hjm, ite_eq_right hkm]
        omega
      · have hcongr : TauCeti.prefixSum m (balancingStep u k j) = TauCeti.prefixSum m u :=
          TauCeti.prefixSum_congr fun i him ↦ balancingStep_apply_of_ne
            (fun hik ↦ by subst hik; exact hkm him) (fun hij ↦ by subst hij; exact hjm him)
        rw [hcongr, ite_eq_right hjm, ite_eq_right hkm]
  have hs := hsum_step y l (by omega)
  by_cases hkm : (k : ℕ) < l
  · have hjm : (j : ℕ) < l := (Fin.lt_def.mp hjk).trans hkm
    rw [ite_eq_left hjm, ite_eq_left hkm] at hs
    have := hle l; omega
  · by_cases hjm : (j : ℕ) < l
    · rw [ite_eq_left hjm, ite_eq_right hkm] at hs
      have hjmem : j ∈ univ.filter (fun i : Fin q ↦ i.val < l) := by simp [hjm]
      have hsub : ∑ i ∈ (univ.filter fun i : Fin q ↦ i.val < l).erase j, x i ≤
          ∑ i ∈ (univ.filter fun i : Fin q ↦ i.val < l).erase j, y i :=
        sum_le_sum fun i hi ↦ hbefore i (Fin.lt_def.mpr (by
          have hil := (mem_filter.mp (mem_erase.mp hi).2).2; omega))
      rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def] at hs ⊢
      rw [← add_sum_erase _ x hjmem]
      rw [← add_sum_erase _ y hjmem] at hs
      omega
    · rw [ite_eq_right hjm, ite_eq_right hkm] at hs
      have := hle l; omega

private lemma exists_antitone_balancingStep_step {q : ℕ} {x y : Fin q → ℕ}
    (hx : Antitone x) (hy : Antitone y) (hle : ∀ l, TauCeti.prefixSum l x ≤ TauCeti.prefixSum l y)
    (hsum : ∑ i, x i = ∑ i, y i) (hne : y ≠ x) :
    ∃ (i j : Fin q), i ≠ j ∧ y i + 2 ≤ y j ∧ Antitone (balancingStep y i j) ∧
      (∀ l, TauCeti.prefixSum l x ≤ TauCeti.prefixSum l (balancingStep y i j)) ∧
      ∑ m, x m = ∑ m, balancingStep y i j m := by
  let P : Finset (Fin q) := univ.filter fun i ↦ y i < x i
  have hP : P.Nonempty := by
    by_contra hPe
    have hge : ∀ i, x i ≤ y i := fun i ↦ by
      by_contra hlt; exact hPe ⟨i, mem_filter.mpr ⟨mem_univ _, not_le.mp hlt⟩⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
    have hlt := sum_lt_sum (fun i _ ↦ hge i) ⟨i₀, mem_univ _, lt_of_le_of_ne (hge i₀) hi₀.symm⟩
    omega
  let k := P.min' hP
  have hk : y k < x k := (mem_filter.mp (P.min'_mem hP)).2
  have hbefore : ∀ i : Fin q, i < k → x i ≤ y i := fun i hik ↦ by
    by_contra hlt; exact not_le.mpr hik (P.min'_le i (mem_filter.mpr ⟨mem_univ _, not_le.mp hlt⟩))
  let Q : Finset (Fin q) := univ.filter fun i ↦ i < k ∧ x i < y i
  have hQ : Q.Nonempty := by
    by_contra hQe
    have heq : ∀ i : Fin q, i < k → y i = x i := fun i hik ↦
      le_antisymm (by by_contra hlt; exact hQe ⟨i, mem_filter.mpr ⟨mem_univ _, hik, not_le.mp hlt⟩⟩)
        (hbefore i hik)
    have hk1 := hle (k.val + 1)
    rw [TauCeti.prefixSum_succ k.isLt, TauCeti.prefixSum_succ k.isLt,
      TauCeti.prefixSum_congr fun i hi ↦ (heq i (Fin.lt_def.mpr hi)).symm] at hk1
    simp only [Fin.eta] at hk1
    omega
  let j := Q.max' hQ
  have hjmem := (mem_filter.mp (Q.max'_mem hQ)).2
  have hjk : j < k := hjmem.1
  have hj : x j < y j := hjmem.2
  have hmid : ∀ i : Fin q, j < i → i < k → y i = x i := fun i hji hik ↦
    le_antisymm
      (by by_contra hlt
          exact not_le.mpr hji (Q.le_max' i (mem_filter.mpr ⟨mem_univ _, hik, not_le.mp hlt⟩)))
      (hbefore i hik)
  have hgap : y k + 2 ≤ y j := by have := hx hjk.le; omega
  refine ⟨k, j, hjk.ne.symm, hgap,
    antitone_balancingStep_of_mid_eq hx hy hjk hj hk hmid,
    prefixSum_nat_le_balancingStep hjk hbefore hj hle, ?_⟩
  rw [sum_balancingStep_of_lt (by omega), hsum]

private lemma prefixSum_nat_le_iff_real {q : ℕ} {x y : Fin q → ℕ} :
    (∀ l, TauCeti.prefixSum l x ≤ TauCeti.prefixSum l y) ↔
      ∀ l, TauCeti.prefixSum l (fun i ↦ (x i : ℝ)) ≤ TauCeti.prefixSum l (fun i ↦ (y i : ℝ)) := by
  refine forall_congr' fun l ↦ ?_
  have hcast (v : Fin q → ℕ) :
      TauCeti.prefixSum l (fun i ↦ (v i : ℝ)) = ((TauCeti.prefixSum l v : ℕ) : ℝ) := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, Nat.cast_sum]
  rw [hcast x, hcast y, Nat.cast_le]

private lemma sum_nat_eq_iff_real {q : ℕ} {x y : Fin q → ℕ} :
    ∑ i, x i = ∑ i, y i ↔ ∑ i, (x i : ℝ) = ∑ i, (y i : ℝ) := by
  have hcast (v : Fin q → ℕ) : ∑ i, (v i : ℝ) = ((∑ i, v i : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
  rw [hcast x, hcast y, Nat.cast_inj]

namespace Combinatorics

section

open TauCeti

private lemma exists_antitone_balancingStep_chain_aux {q : ℕ} :
    ∀ M : ℕ, ∀ {x y : Fin q → ℕ},
      ∑ i, (y i) ^ 2 = M → Antitone x → Antitone y →
      (∀ l, prefixSum l x ≤ prefixSum l y) → ∑ i, x i = ∑ i, y i →
      ∃ (m : ℕ) (u : Fin (m + 1) → Fin q → ℕ),
        u 0 = y ∧ u (Fin.last m) = x ∧ (∀ k, Antitone (u k)) ∧
        ∀ k : Fin m, ∃ i j : Fin q,
          i ≠ j ∧ u k.castSucc i + 2 ≤ u k.castSucc j ∧
          u k.succ = balancingStep (u k.castSucc) i j := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    intro x y hM hx hy hle hsum
    rcases eq_or_ne y x with rfl | hne
    · exact ⟨0, fun _ ↦ y, rfl, rfl, fun _ ↦ hy, fun k ↦ Fin.elim0 k⟩
    · obtain ⟨i, j, hij, hgap, hy'anti, hle', hsum'⟩ :=
        exists_antitone_balancingStep_step hx hy hle hsum hne
      let y' := balancingStep y i j
      have hy'M : ∑ l, (y' l) ^ 2 < M := hM ▸ sum_sq_balancingStep_lt hij hgap
      obtain ⟨m', u', hu'0, hu'last, hu'anti, hu'step⟩ :=
        ih _ hy'M rfl hx hy'anti hle' hsum'
      refine ⟨m' + 1, Fin.cons y u', rfl, ?_, Fin.cases hy hu'anti, fun k ↦ ?_⟩
      · rw [← Fin.succ_last, Fin.cons_succ]; exact hu'last
      · refine Fin.cases ?_ (fun k' ↦ by simpa using hu'step k') k
        exact ⟨i, j, hij, hgap, by simp [hu'0, y']⟩

/-- **Integer Muirhead unit-balancing chain**: if `x` and `y` are antitone `Fin q → ℕ` tuples with
`x ≺ y` (after casting to `ℝ`), there exists a finite chain of antitone `Fin q → ℕ` tuples from `y`
to `x` in which each step applies a single `balancingStep` across a gap of at least `2`. -/
theorem exists_antitone_balancingStep_chain_of_majorizedBy {q : ℕ} {x y : Fin q → ℕ}
    (hx : Antitone x) (hy : Antitone y)
    (hmaj : MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) :
    ∃ (m : ℕ) (u : Fin (m + 1) → Fin q → ℕ),
      u 0 = y ∧ u (Fin.last m) = x ∧ (∀ k, Antitone (u k)) ∧
      ∀ k : Fin m, ∃ i j : Fin q,
        i ≠ j ∧ u k.castSucc i + 2 ≤ u k.castSucc j ∧
        u k.succ = balancingStep (u k.castSucc) i j := by
  rw [majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, weaklySubmajorizedBy_def] at hmaj
  have hcast : ∀ v : Fin q → ℕ, Antitone v →
      decSort (fun i ↦ (v i : ℝ)) = fun i ↦ (v i : ℝ) := fun v hv ↦
    decSort_eq_self_of_antitone (Nat.mono_cast.comp_antitone hv)
  rw [hcast x hx, hcast y hy, ← prefixSum_nat_le_iff_real, ← sum_nat_eq_iff_real] at hmaj
  exact exists_antitone_balancingStep_chain_aux _ rfl hx hy hmaj.1 hmaj.2

end

end Combinatorics

/-- Every permutation-invariant, balancing-monotone function `F : (Fin q → ℕ) → α` into a
preorder reverses the integer majorization order: `x ≺ y → F y ≤ F x`. -/
theorem IsBalancingMonotone.le_of_majorizedBy {q : ℕ} {α : Type*} [Preorder α]
    {F : (Fin q → ℕ) → α} (hperm : IsPermInvariant F) (hbal : IsBalancingMonotone F)
    {x y : Fin q → ℕ} (hmaj : TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) :
    F y ≤ F x := by
  let x' := TauCeti.decSort x
  let y' := TauCeti.decSort y
  have hx' : Antitone x' := TauCeti.decSort_antitone x
  have hy' : Antitone y' := TauCeti.decSort_antitone y
  have hmaj' : TauCeti.MajorizedBy (fun i ↦ (x' i : ℝ)) (fun i ↦ (y' i : ℝ)) := by
    obtain ⟨σx, hσx⟩ := TauCeti.exists_perm_decSort x
    obtain ⟨σy, hσy⟩ := TauCeti.exists_perm_decSort y
    have hrx : (fun i ↦ (x' i : ℝ)) = (fun i ↦ (x i : ℝ)) ∘ σx := by
      funext i; exact congrArg (Nat.cast : ℕ → ℝ) (congrFun hσx i)
    have hry : (fun i ↦ (y' i : ℝ)) = (fun i ↦ (y i : ℝ)) ∘ σy := by
      funext i; exact congrArg (Nat.cast : ℕ → ℝ) (congrFun hσy i)
    rw [hrx, hry]
    exact (hmaj.comp_perm_left σx).comp_perm_right σy
  obtain ⟨m, u, hu0, hulast, _, hustep⟩ :=
    Combinatorics.exists_antitone_balancingStep_chain_of_majorizedBy hx' hy' hmaj'
  have hchain : ∀ k : Fin (m + 1), F (u 0) ≤ F (u k) := by
    intro ⟨k, hk⟩
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      let idx : Fin m := ⟨k, Nat.succ_lt_succ_iff.mp hk⟩
      obtain ⟨i, j, hij, hgap, hstep⟩ := hustep idx
      have hk1 : F (u 0) ≤ F (u idx.castSucc) := ih (Nat.lt_trans idx.isLt (Nat.lt_succ_self m))
      have hmono := (isBalancingMonotone_iff_forall.mp hbal) hij
        (by omega : u idx.castSucc i < u idx.castSucc j)
      have hsucc : u ⟨k + 1, hk⟩ = u idx.succ := rfl
      exact hk1.trans (hsucc ▸ hstep ▸ hmono)
  have hFy'x' : F y' ≤ F x' := by simpa only [hu0, hulast] using hchain (Fin.last m)
  obtain ⟨σx, hσx⟩ := TauCeti.exists_perm_decSort x
  obtain ⟨σy, hσy⟩ := TauCeti.exists_perm_decSort y
  have hFy : F y ≤ F y' := by simpa only [y', hσy] using hperm.le_comp y σy
  have hFx : F x' ≤ F x := by simpa only [x', hσx] using hperm.comp_le x σx
  exact (hFy.trans hFy'x').trans hFx

/-- Discrete Schur-monotonicity from permutation invariance and gap-two balancing steps. -/
theorem IsPermInvariant.le_of_majorizedBy_of_gap_two {q : ℕ} {α : Type*} [Preorder α]
    {F : (Fin q → ℕ) → α} (hperm : IsPermInvariant F)
    (hgap : ∀ ⦃v : Fin q → ℕ⦄ ⦃i j : Fin q⦄,
      i ≠ j → v i + 2 ≤ v j → F v ≤ F (balancingStep v i j))
    {x y : Fin q → ℕ} (hmaj : TauCeti.MajorizedBy (fun i ↦ (x i : ℝ)) (fun i ↦ (y i : ℝ))) :
    F y ≤ F x :=
  IsBalancingMonotone.le_of_majorizedBy hperm
    ((isBalancingMonotone_iff_gap_two hperm).mpr hgap) hmaj

end IntegerMuirhead

namespace Equiv.Perm

open PaperLib.Equiv.Perm

/-! ### Section 2: Colored and Multiset Anagrams -/

section Anagrams

/-- The set of `c`-colored anagrams: words `w : β → ι` preserving all letter multiplicities. -/
def colorAnagrams {β ι : Type*} [Fintype β] [DecidableEq ι] (c : β → ι) : Set (β → ι) :=
  {w | ∀ l : ι, #{x : β | w x = l} = #{x : β | c x = l}}

/-- Definitional unfolding of `Equiv.Perm.colorAnagrams`. -/
theorem colorAnagrams_def {β ι : Type*} [Fintype β] [DecidableEq ι] (c : β → ι) :
    colorAnagrams c = {w | ∀ l : ι, #{x : β | w x = l} = #{x : β | c x = l}} := rfl

/-- Membership characterization of `Equiv.Perm.colorAnagrams`. -/
@[simp, grind =] theorem mem_colorAnagrams_iff {β ι : Type*} [Fintype β] [DecidableEq ι]
    {c w : β → ι} : w ∈ colorAnagrams c ↔ ∀ l : ι, #{x : β | w x = l} = #{x : β | c x = l} :=
  Iff.rfl

/-- Decidability of membership in `Equiv.Perm.colorAnagrams c`. -/
instance instDecidablePredMemColorAnagrams {β ι : Type*} [Fintype β] [Fintype ι] [DecidableEq ι]
    (c : β → ι) : DecidablePred (· ∈ colorAnagrams c) :=
  fun _ ↦ decidable_of_iff (∀ _, _) mem_colorAnagrams_iff.symm

/-- The set of deranged `c`-colored anagrams: anagrams differing from `c` at every position. -/
def derangedColorAnagrams {β ι : Type*} [Fintype β] [DecidableEq ι] (c : β → ι) : Set (β → ι) :=
  {w ∈ colorAnagrams c | ∀ x : β, w x ≠ c x}

/-- Definitional unfolding of `Equiv.Perm.derangedColorAnagrams`. -/
theorem derangedColorAnagrams_def {β ι : Type*} [Fintype β] [DecidableEq ι] (c : β → ι) :
    derangedColorAnagrams c = {w ∈ colorAnagrams c | ∀ x : β, w x ≠ c x} := rfl

/-- Membership characterization of `Equiv.Perm.derangedColorAnagrams`. -/
@[simp, grind =] theorem mem_derangedColorAnagrams_iff {β ι : Type*} [Fintype β] [DecidableEq ι]
    {c w : β → ι} : w ∈ derangedColorAnagrams c ↔ w ∈ colorAnagrams c ∧ ∀ x : β, w x ≠ c x :=
  Iff.rfl

/-- Decidability of membership in `Equiv.Perm.derangedColorAnagrams c`. -/
instance instDecidablePredMemDerangedColorAnagrams {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq ι] (c : β → ι) : DecidablePred (· ∈ derangedColorAnagrams c) :=
  fun _ ↦ decidable_of_iff (_ ∧ _) mem_derangedColorAnagrams_iff.symm

/-- Canonical multiset anagrams with letter multiplicities `z : ι → ℕ`. -/
def multisetAnagrams {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    Set ((Σ l : ι, Fin (z l)) → ι) :=
  colorAnagrams Sigma.fst

/-- Definitional unfolding of `Equiv.Perm.multisetAnagrams`. -/
theorem multisetAnagrams_def {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    multisetAnagrams z = colorAnagrams Sigma.fst := rfl

private lemma card_filter_sigma_fst_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) (l : ι) :
    #{x : Σ i : ι, Fin (z i) | x.1 = l} = z l := by
  let e : {x : Σ i : ι, Fin (z i) // x.1 = l} ≃ Fin (z l) :=
    { toFun := fun ⟨⟨_, a⟩, h⟩ ↦ Fin.cast (congrArg z h) a
      invFun := fun a ↦ ⟨⟨l, a⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, h⟩ ↦ by subst h; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr e).trans (Fintype.card_fin (z l))

/-- Membership characterization of `Equiv.Perm.multisetAnagrams`. -/
@[simp, grind =] theorem mem_multisetAnagrams_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℕ} {w : (Σ l : ι, Fin (z l)) → ι} :
    w ∈ multisetAnagrams z ↔ ∀ l : ι, #{x : Σ i : ι, Fin (z i) | w x = l} = z l := by
  simp only [multisetAnagrams_def, mem_colorAnagrams_iff, card_filter_sigma_fst_eq]

/-- Decidability of membership in `Equiv.Perm.multisetAnagrams z`. -/
instance instDecidablePredMemMultisetAnagrams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) : DecidablePred (· ∈ multisetAnagrams z) :=
  fun _ ↦ decidable_of_iff (∀ _, _) mem_multisetAnagrams_iff.symm

/-- Canonical deranged multiset anagrams with letter multiplicities `z : ι → ℕ`. -/
def derangedAnagrams {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    Set ((Σ l : ι, Fin (z l)) → ι) :=
  derangedColorAnagrams Sigma.fst

/-- Definitional unfolding of `Equiv.Perm.derangedAnagrams`. -/
theorem derangedAnagrams_def {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    derangedAnagrams z = derangedColorAnagrams Sigma.fst := rfl

/-- Membership characterization of `Equiv.Perm.derangedAnagrams`. -/
@[simp, grind =] theorem mem_derangedAnagrams_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℕ} {w : (Σ l : ι, Fin (z l)) → ι} :
    w ∈ derangedAnagrams z ↔
      (∀ l : ι, #{x : Σ i : ι, Fin (z i) | w x = l} = z l) ∧ ∀ x, w x ≠ x.1 := by
  simp only [derangedAnagrams_def, mem_derangedColorAnagrams_iff,
    show colorAnagrams Sigma.fst = multisetAnagrams z from rfl, mem_multisetAnagrams_iff]

/-- Decidability of membership in `Equiv.Perm.derangedAnagrams z`. -/
instance instDecidablePredMemDerangedAnagrams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) : DecidablePred (· ∈ derangedAnagrams z) :=
  fun _ ↦ decidable_of_iff (_ ∧ _) mem_derangedAnagrams_iff.symm

/-- A word `w : β → ι` is a `c`-colored anagram iff `w = c ∘ σ` for some permutation `σ`. -/
theorem mem_colorAnagrams_iff_exists_perm {β ι : Type*} [Fintype β] [DecidableEq ι]
    {c w : β → ι} : w ∈ colorAnagrams c ↔ ∃ σ : Perm β, w = c ∘ σ := by
  classical
  constructor
  · intro hw
    have hcard : ∀ l : ι,
        Fintype.card {x : β // w x = l} = Fintype.card {y : β // c y = l} := fun l ↦ by
      rw [Fintype.card_subtype, Fintype.card_subtype]; exact hw l
    let eFib : (l : ι) → {x : β // w x = l} ≃ {y : β // c y = l} :=
      fun l ↦ Fintype.equivOfCardEq (hcard l)
    let eL : β ≃ Σ l : ι, {x : β // w x = l} :=
      { toFun := fun x ↦ ⟨w x, ⟨x, rfl⟩⟩
        invFun := fun p ↦ p.2.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨x, hx⟩⟩ ↦ by subst hx; rfl }
    let eR : (Σ l : ι, {y : β // c y = l}) ≃ β :=
      { toFun := fun p ↦ p.2.val
        invFun := fun y ↦ ⟨c y, ⟨y, rfl⟩⟩
        left_inv := fun ⟨_, ⟨y, hy⟩⟩ ↦ by subst hy; rfl
        right_inv := fun _ ↦ rfl }
    refine ⟨eL.trans ((Equiv.sigmaCongrRight eFib).trans eR), funext fun x ↦ ?_⟩
    simp only [Function.comp_apply, Equiv.trans_apply, eL, eR, Equiv.coe_fn_mk,
      Equiv.sigmaCongrRight_apply]
    exact (eFib (w x) ⟨x, rfl⟩).property.symm
  · rintro ⟨σ, rfl⟩ l
    exact Finset.card_equiv σ fun x ↦ by simp [Function.comp_apply]

private lemma fin_cast_heq {n m : ℕ} (h : n = m) (a : Fin n) : Fin.cast h a ≍ a := by
  subst h; rfl

private noncomputable def multisetDerangementsEquivFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) :
    multisetDerangements z ≃
      Σ w : derangedAnagrams z,
        ((l : ι) → {x : Σ i : ι, Fin (z i) // w.val x = l} ≃ Fin (z l)) where
  toFun := fun σ ↦
    ⟨⟨fun x ↦ (σ.val x).1, (mem_derangedAnagrams_iff).mpr
      ⟨fun l ↦ by
        have hcard : #{x : Σ i : ι, Fin (z i) | (σ.val x).1 = l} =
            #{y : Σ i : ι, Fin (z i) | y.1 = l} :=
          Finset.card_equiv σ.val fun x ↦ by simp
        exact hcard.trans (card_filter_sigma_fst_eq z l),
       fun x ↦ mem_multisetDerangements_iff.mp σ.property x⟩⟩,
     fun l ↦
      { toFun := fun p ↦ Fin.cast (congrArg z p.property) (σ.val p.val).2
        invFun := fun b ↦ ⟨σ.val.symm ⟨l, b⟩, by simp⟩
        left_inv := fun ⟨x, hx⟩ ↦ by
          apply Subtype.ext
          rw [Equiv.symm_apply_eq]
          refine Sigma.ext hx.symm ?_
          dsimp only
          exact fin_cast_heq (congrArg z hx) _
        right_inv := fun b ↦ by
          apply Fin.ext
          simp only [Fin.val_cast]
          rw [σ.val.apply_symm_apply] }⟩
  invFun := fun ⟨w, g⟩ ↦
    let f : (Σ i : ι, Fin (z i)) ≃ Σ l : ι, {x : Σ i : ι, Fin (z i) // w.val x = l} :=
      { toFun := fun x ↦ ⟨w.val x, ⟨x, rfl⟩⟩
        invFun := fun p ↦ p.2.val
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨_, ⟨x, hx⟩⟩ ↦ by subst hx; rfl }
    ⟨f.trans (Equiv.sigmaCongrRight g), mem_multisetDerangements_iff.mpr fun x ↦
      (mem_derangedAnagrams_iff.mp w.property).2 x⟩
  left_inv := fun σ ↦ by
    apply Subtype.ext; ext1 x
    rw [Equiv.trans_apply]
    dsimp only [Equiv.coe_fn_mk]
    rw [Equiv.sigmaCongrRight_apply]
    refine Sigma.ext rfl ?_
    dsimp only
    exact fin_cast_heq rfl _
  right_inv := fun ⟨w, g⟩ ↦ by
    refine Sigma.ext rfl (heq_of_eq (funext fun l ↦ Equiv.ext fun ⟨x, hx⟩ ↦ ?_))
    have hw : w.val x = l := hx
    cases hw; rfl

/-- The number of multiset derangements with multiplicities `z` equals
`(∏ i, (z i)!) * (derangedAnagrams z).toFinset.card`. -/
theorem card_multisetDerangements_eq_prod_factorial_mul_card_derangedAnagrams
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    (multisetDerangements z).toFinset.card =
      (∏ i : ι, (z i)!) * (derangedAnagrams z).toFinset.card := by
  classical
  rw [Set.toFinset_card, Set.toFinset_card, Fintype.card_congr (multisetDerangementsEquivFiber z),
    Fintype.card_sigma]
  have hfib : ∀ w : derangedAnagrams z,
      Fintype.card ((l : ι) → {x : Σ i : ι, Fin (z i) // w.val x = l} ≃ Fin (z l)) =
        ∏ l : ι, (z l)! := fun w ↦ by
    rw [Fintype.card_pi]
    refine prod_congr rfl fun l _ ↦ ?_
    have hcard : Fintype.card {x : Σ i : ι, Fin (z i) // w.val x = l} = z l := by
      rw [Fintype.card_subtype]; exact (mem_derangedAnagrams_iff.mp w.property).1 l
    rw [Fintype.card_equiv (Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin (z l)).symm)),
      hcard]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end Anagrams

/-! ### Section 3: Contingency Matrices, Weights, and Fiber Counts -/

section ContingencyMatrices

/-- The finite set of nonnegative `ι × ι` contingency matrices with row sums `r` and column
sums `c`. -/
def contingencyMatrices {ι : Type*} [Fintype ι] [DecidableEq ι] (r c : ι → ℕ) :
    Finset (Matrix ι ι ℕ) :=
  ((Fintype.piFinset fun i : ι ↦ Finset.piAntidiag Finset.univ (r i)).filter fun M : ι → ι → ℕ ↦
      ∀ j : ι, ∑ i : ι, M i j = c j).map
    ⟨Matrix.of, fun _ _ h ↦ funext fun i ↦ funext fun j ↦ congr_fun₂ h i j⟩

/-- Membership characterization of `Equiv.Perm.contingencyMatrices`. -/
@[simp, grind =] theorem mem_contingencyMatrices_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r c : ι → ℕ} {C : Matrix ι ι ℕ} :
    C ∈ contingencyMatrices r c ↔
      (∀ i : ι, ∑ j : ι, C i j = r i) ∧ ∀ j : ι, ∑ i : ι, C i j = c j := by
  simp only [contingencyMatrices, mem_map, mem_filter, Fintype.mem_piFinset, mem_piAntidiag,
    mem_univ, implies_true, and_true]
  constructor
  · rintro ⟨M, ⟨hMrow, hMcol⟩, rfl⟩
    exact ⟨hMrow, hMcol⟩
  · rintro ⟨hCrow, hCcol⟩
    exact ⟨fun i j ↦ C i j, ⟨hCrow, hCcol⟩, by ext i j; rfl⟩

/-- The finite set of zero-diagonal contingency matrices with row and column sums `z`. -/
def zeroDiagContingencyMatrices {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    Finset (Matrix ι ι ℕ) :=
  (contingencyMatrices z z).filter fun C ↦ ∀ i : ι, C i i = 0

/-- Membership characterization of `Equiv.Perm.zeroDiagContingencyMatrices`. -/
@[simp, grind =] theorem mem_zeroDiagContingencyMatrices_iff {ι : Type*} [Fintype ι]
    [DecidableEq ι] {z : ι → ℕ} {C : Matrix ι ι ℕ} :
    C ∈ zeroDiagContingencyMatrices z ↔
      (∀ i : ι, ∑ j : ι, C i j = z i) ∧ (∀ j : ι, ∑ i : ι, C i j = z j) ∧ ∀ i : ι, C i i = 0 := by
  simp only [zeroDiagContingencyMatrices, mem_filter, mem_contingencyMatrices_iff, and_assoc]

/-- The contingency matrix induced by `π : Perm β` and a coloring `c : β → ι`: entry `(i, j)`
counts positions `v` with `c v = i` and `c (π v) = j`. -/
def permContingencyMatrix {β ι : Type*} [Fintype β] [DecidableEq ι] (c : β → ι) (π : Perm β) :
    Matrix ι ι ℕ :=
  Matrix.of fun i j ↦ #{v : β | c v = i ∧ c (π v) = j}

/-- Entrywise evaluation of `Equiv.Perm.permContingencyMatrix`. -/
@[simp, grind =] theorem permContingencyMatrix_apply {β ι : Type*} [Fintype β] [DecidableEq ι]
    (c : β → ι) (π : Perm β) (i j : ι) :
    permContingencyMatrix c π i j = #{v : β | c v = i ∧ c (π v) = j} := rfl

private lemma permContingencyMatrix_mem_contingencyMatrices {β ι : Type*} [Fintype β] [Fintype ι]
    [DecidableEq ι] (c : β → ι) (π : Perm β) :
    permContingencyMatrix c π ∈
      contingencyMatrices (fun i ↦ #{v : β | c v = i}) (fun j ↦ #{v : β | c v = j}) := by
  rw [mem_contingencyMatrices_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp_rw [permContingencyMatrix_apply, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : c v = i <;> simp [hv]
  · simp_rw [permContingencyMatrix_apply]
    have hsum : ∑ i : ι, #{v : β | c v = i ∧ c (π v) = j} = #{v : β | c (π v) = j} := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : c (π v) = j <;> simp [hv]
    rw [hsum]
    exact Finset.card_equiv π fun v ↦ by simp

private noncomputable def fiberSubEquivFin {β ι : Type*} (c : β → ι) {C : ι → ι → ℕ}
    (F G : β ≃ Σ p : ι × ι, Fin (C p.1 p.2)) (hF : ∀ v, (F v).1.1 = c v)
    (hG : ∀ w, (G w).1.2 = c w) (p : ι × ι) :
    {v : β // c v = p.1 ∧ c ((F.trans G.symm) v) = p.2} ≃ Fin (C p.1 p.2) :=
  let π0 : Perm β := F.trans G.symm
  have hGπ : ∀ v, G (π0 v) = F v := fun v ↦ G.apply_symm_apply (F v)
  have hfst : ∀ v, (F v).1 = (c v, c (π0 v)) := fun v ↦
    Prod.ext (hF v) (by rw [← hGπ v, hG (π0 v)])
  { toFun := fun q ↦
      Fin.cast (congrArg (fun r : ι × ι ↦ C r.1 r.2) ((hfst q.val).trans
          (Prod.ext q.property.1 q.property.2)))
        (F q.val).2
    invFun := fun a ↦
      ⟨F.symm ⟨p, a⟩, by
        have h := hF (F.symm ⟨p, a⟩); rw [F.apply_symm_apply] at h; exact h.symm, by
        have h := hG (π0 (F.symm ⟨p, a⟩)); rw [hGπ, F.apply_symm_apply] at h; exact h.symm⟩
    left_inv := fun ⟨v, hv1, hv2⟩ ↦ by
      apply Subtype.ext
      rw [Equiv.symm_apply_eq]
      have h := (hfst v).trans (Prod.ext hv1 hv2)
      refine Sigma.ext h.symm ?_
      dsimp only
      exact fin_cast_heq (congrArg (fun q : ι × ι ↦ C q.1 q.2) h) (F v).2
    right_inv := fun a ↦ by
      apply Fin.ext
      simp only [Fin.val_cast]
      rw [F.apply_symm_apply] }

private noncomputable def permFibLeft {β ι : Type*} (c : β → ι) (π : Perm β) :
    β ≃ Σ p : ι × ι, {v : β // c v = p.1 ∧ c (π v) = p.2} where
  toFun v := ⟨(c v, c (π v)), ⟨v, rfl, rfl⟩⟩
  invFun q := q.2.val
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨v, hv1, hv2⟩⟩ ↦ by
    refine Sigma.ext (Prod.ext hv1 hv2) ?_
    rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hv1, hv2])]

private noncomputable def permFibRight {β ι : Type*} (c : β → ι) (π : Perm β) :
    β ≃ Σ p : ι × ι, {v : β // c v = p.1 ∧ c (π v) = p.2} where
  toFun w := ⟨(c (π.symm w), c w), ⟨π.symm w, rfl, by simp⟩⟩
  invFun q := π q.2.val
  left_inv w := by simp
  right_inv := fun ⟨⟨_, _⟩, ⟨v, hv1, hv2⟩⟩ ↦ by
    dsimp only
    refine Sigma.ext (Prod.ext (by simp [hv1]) hv2) ?_
    rw [Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hv1, hv2])]
    exact π.symm_apply_apply v

private lemma permFibRight_apply_perm {β ι : Type*} (c : β → ι) (π : Perm β) (v : β) :
    permFibRight c π (π v) = permFibLeft c π v := by
  refine Sigma.ext (Prod.ext (congrArg c (π.symm_apply_apply v)) rfl) ?_
  rw [Subtype.heq_iff_coe_eq (fun u ↦ by dsimp only [permFibRight, permFibLeft]; simp)]
  exact π.symm_apply_apply v

private lemma equiv_fin_pair_congr {β ι : Type*} {c : β → ι} {π : Perm β} {C : ι → ι → ℕ}
    (ψ : (p : ι × ι) → {v : β // c v = p.1 ∧ c (π v) = p.2} ≃ Fin (C p.1 p.2))
    {v : β} {p₁ p₂ : ι} (hv1 : c v = p₁) (hv2 : c (π v) = p₂) :
    (ψ (c v, c (π v)) ⟨v, rfl, rfl⟩).val = (ψ (p₁, p₂) ⟨v, hv1, hv2⟩).val := by
  subst hv1; subst hv2; rfl

private lemma subtype_perm_sigma_eq {β ι : Type*} [Fintype β] [DecidableEq ι]
    (c : β → ι) (C : ι → ι → ℕ) {π₁ π₂ : Perm β} (hπ : π₁ = π₂)
    (hC₁ : permContingencyMatrix c π₁ = Matrix.of C)
    (hC₂ : permContingencyMatrix c π₂ = Matrix.of C)
    (ψ₁ : (p : ι × ι) → {v : β // c v = p.1 ∧ c (π₁ v) = p.2} ≃ Fin (C p.1 p.2))
    (ψ₂ : (p : ι × ι) → {v : β // c v = p.1 ∧ c (π₂ v) = p.2} ≃ Fin (C p.1 p.2))
    (hψ : ∀ p : ι × ι, ∀ v (hv1 : c v = p.1) (hv2 : c (π₁ v) = p.2),
      (ψ₁ p ⟨v, hv1, hv2⟩).val = (ψ₂ p ⟨v, hv1, hπ ▸ hv2⟩).val) :
    (⟨⟨π₁, hC₁⟩, ψ₁⟩ :
        Σ π : {π : Perm β // permContingencyMatrix c π = Matrix.of C},
          ((p : ι × ι) → {v : β // c v = p.1 ∧ c (π.val v) = p.2} ≃ Fin (C p.1 p.2))) =
      ⟨⟨π₂, hC₂⟩, ψ₂⟩ := by
  subst hπ
  refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (funext fun p ↦ Equiv.ext fun ⟨v, hv1, hv2⟩ ↦ ?_))
  exact Fin.ext (hψ p v hv1 hv2)

private noncomputable def permContingencyFiberEquiv {β ι : Type*} [Fintype β]
    [DecidableEq ι] (c : β → ι) (C : ι → ι → ℕ) :
    (Σ π : {π : Perm β // permContingencyMatrix c π = Matrix.of C},
        ((p : ι × ι) → {v : β // c v = p.1 ∧ c (π.val v) = p.2} ≃ Fin (C p.1 p.2))) ≃
      ({F : β ≃ Σ p : ι × ι, Fin (C p.1 p.2) // ∀ v, (F v).1.1 = c v} ×
        {G : β ≃ Σ p : ι × ι, Fin (C p.1 p.2) // ∀ w, (G w).1.2 = c w}) where
  toFun := fun ⟨π, ψ⟩ ↦
    (⟨(permFibLeft c π.val).trans (Equiv.sigmaCongrRight ψ), fun _ ↦ rfl⟩,
     ⟨(permFibRight c π.val).trans (Equiv.sigmaCongrRight ψ), fun _ ↦ rfl⟩)
  invFun := fun ⟨F, G⟩ ↦
    let ψ := fiberSubEquivFin c F.val G.val F.property G.property
    have hCeq : permContingencyMatrix c (F.val.trans G.val.symm) = Matrix.of C := by
      ext i j; rw [permContingencyMatrix_apply, ← Fintype.card_subtype]
      exact (Fintype.card_congr (ψ (i, j))).trans (Fintype.card_fin _)
    ⟨⟨F.val.trans G.val.symm, hCeq⟩, ψ⟩
  left_inv := fun ⟨⟨π, hπ⟩, ψ⟩ ↦ by
    let F := (permFibLeft c π).trans (Equiv.sigmaCongrRight ψ)
    let G := (permFibRight c π).trans (Equiv.sigmaCongrRight ψ)
    have hF : ∀ v, (F v).1.1 = c v := fun _ ↦ rfl
    have hG : ∀ w, (G w).1.2 = c w := fun _ ↦ rfl
    have hπeq : F.trans G.symm = π := by
      ext v
      rw [Equiv.trans_apply, G.symm_apply_eq]
      dsimp only [F, G]
      rw [Equiv.trans_apply, Equiv.trans_apply, permFibRight_apply_perm]
    refine subtype_perm_sigma_eq c C hπeq _ hπ (fiberSubEquivFin c F G hF hG) ψ ?_
    rintro ⟨p1, p2⟩ v hv1 hv2
    have hv2' : c (π v) = p2 := by rw [← hπeq]; exact hv2
    dsimp only [fiberSubEquivFin, Fin.val_cast, Equiv.coe_fn_mk]
    exact equiv_fin_pair_congr ψ hv1 hv2'
  right_inv := fun ⟨⟨F, hF⟩, ⟨G, hG⟩⟩ ↦ by
    let π0 : Perm β := F.trans G.symm
    let ψ := fiberSubEquivFin c F G hF hG
    have hF' : (permFibLeft c π0).trans (Equiv.sigmaCongrRight ψ) = F := by
      ext1 v
      have hGπ : G (π0 v) = F v := G.apply_symm_apply (F v)
      have hfst : (F v).1 = (c v, c (π0 v)) := Prod.ext (hF v) (by rw [← hGπ, hG (π0 v)])
      rw [Equiv.trans_apply]
      change Equiv.sigmaCongrRight ψ ⟨(c v, c (π0 v)), ⟨v, rfl, rfl⟩⟩ = F v
      rw [Equiv.sigmaCongrRight_apply]
      refine Sigma.ext hfst.symm ?_
      dsimp only [ψ, fiberSubEquivFin, Equiv.coe_fn_mk]
      exact fin_cast_heq _ (F v).2
    have hG' : (permFibRight c π0).trans (Equiv.sigmaCongrRight ψ) = G := by
      ext1 w
      have h1 : permFibRight c π0 w = permFibLeft c π0 (π0.symm w) := by
        have h := permFibRight_apply_perm c π0 (π0.symm w)
        rwa [π0.apply_symm_apply] at h
      rw [Equiv.trans_apply, h1]
      have hFw : ((permFibLeft c π0).trans (Equiv.sigmaCongrRight ψ)) (π0.symm w) = F (π0.symm w) :=
        congrFun (congrArg DFunLike.coe hF') (π0.symm w)
      rw [Equiv.trans_apply] at hFw
      rw [hFw]
      change F ((F.trans G.symm).symm w) = G w
      simp
    exact Prod.ext (Subtype.ext hF') (Subtype.ext hG')

private lemma rowAssign_aux {β ι : Type*} {c : β → ι} {C : ι → ι → ℕ}
    (f : (i : ι) → ({v : β // c v = i} ≃ Σ j : ι, Fin (C i j))) (i j : ι) (a : Fin (C i j)) :
    (⟨(c ((f i).symm ⟨j, a⟩).val,
        (f (c ((f i).symm ⟨j, a⟩).val) ⟨((f i).symm ⟨j, a⟩).val, rfl⟩).1),
      (f (c ((f i).symm ⟨j, a⟩).val) ⟨((f i).symm ⟨j, a⟩).val, rfl⟩).2⟩ :
        Σ p : ι × ι, Fin (C p.1 p.2)) = ⟨(i, j), a⟩ := by
  have h := (f i).apply_symm_apply ⟨j, a⟩
  generalize hx : (f i).symm ⟨j, a⟩ = x at h
  rcases x with ⟨v, hv⟩
  dsimp only at hv ⊢
  subst hv
  refine Sigma.ext (Prod.ext rfl (congrArg Sigma.fst h)) ?_
  rw [Fin.heq_ext_iff (by simp [congrArg Sigma.fst h])]
  exact (Fin.heq_ext_iff (congrArg (fun r ↦ C (c v) r) (congrArg Sigma.fst h))).mp
    (Sigma.ext_iff.mp h).2

private noncomputable def rowAssignEquiv {β ι : Type*} (c : β → ι) (C : ι → ι → ℕ) :
    {F : β ≃ Σ p : ι × ι, Fin (C p.1 p.2) // ∀ v, (F v).1.1 = c v} ≃
      ((i : ι) → ({v : β // c v = i} ≃ Σ j : ι, Fin (C i j))) where
  toFun := fun F i ↦
    { toFun := fun p ↦ ⟨(F.val p.val).1.2, Fin.cast (by rw [F.property p.val, p.property])
        (F.val p.val).2⟩
      invFun := fun ⟨j, a⟩ ↦ ⟨F.val.symm ⟨(i, j), a⟩, by
        have h := F.property (F.val.symm ⟨(i, j), a⟩)
        rw [F.val.apply_symm_apply] at h
        exact h.symm⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        apply Subtype.ext
        rw [Equiv.symm_apply_eq]
        have h1 : (F.val v).1 = (i, (F.val v).1.2) := Prod.ext ((F.property v).trans hv) rfl
        refine Sigma.ext h1.symm ?_
        dsimp only
        exact fin_cast_heq (by rw [F.property v, hv]) _
      right_inv := fun ⟨j, a⟩ ↦ by
        have h := F.val.apply_symm_apply ⟨(i, j), a⟩
        have hj : (F.val (F.val.symm ⟨(i, j), a⟩)).1.2 = j := congrArg (fun x ↦ x.1.2) h
        refine Sigma.ext hj ?_
        rw [Fin.heq_ext_iff (congrArg (fun r ↦ C i r) hj)]
        simp only [Fin.val_cast]
        exact (Fin.heq_ext_iff
          (congrArg (fun x : Σ p : ι × ι, Fin (C p.1 p.2) ↦ C x.1.1 x.1.2) h)).mp
          (Sigma.ext_iff.mp h).2 }
  invFun := fun f ↦
    { val :=
        { toFun := fun v ↦ ⟨(c v, (f (c v) ⟨v, rfl⟩).1), (f (c v) ⟨v, rfl⟩).2⟩
          invFun := fun ⟨⟨i, j⟩, a⟩ ↦ ((f i).symm ⟨j, a⟩).val
          left_inv := fun v ↦ by simp
          right_inv := fun ⟨⟨i, j⟩, a⟩ ↦ rowAssign_aux f i j a }
      property := fun _ ↦ rfl }
  left_inv F := by
    apply Subtype.ext; ext1 v
    dsimp only [Equiv.coe_fn_mk]
    refine Sigma.ext (Prod.ext (F.property v).symm rfl) ?_
    exact fin_cast_heq (by rw [F.property v]) _
  right_inv f := funext fun i ↦ Equiv.ext fun ⟨v, hv⟩ ↦ by
    dsimp only
    subst hv; rfl

private noncomputable def swapSigmaEquiv {ι : Type*} (C : ι → ι → ℕ) :
    (Σ p : ι × ι, Fin (C p.1 p.2)) ≃ Σ p : ι × ι, Fin (C p.2 p.1) where
  toFun x := ⟨(x.1.2, x.1.1), x.2⟩
  invFun y := ⟨(y.1.2, y.1.1), y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def colAssignEquiv {β ι : Type*} (c : β → ι) (C : ι → ι → ℕ) :
    {G : β ≃ Σ p : ι × ι, Fin (C p.1 p.2) // ∀ w, (G w).1.2 = c w} ≃
      ((j : ι) → ({w : β // c w = j} ≃ Σ i : ι, Fin (C i j))) :=
  let eSwap : {G : β ≃ Σ p : ι × ι, Fin (C p.1 p.2) // ∀ w, (G w).1.2 = c w} ≃
      {F : β ≃ Σ p : ι × ι, Fin (C p.2 p.1) // ∀ w, (F w).1.1 = c w} :=
    { toFun := fun ⟨G, hG⟩ ↦ ⟨G.trans (swapSigmaEquiv C), hG⟩
      invFun := fun ⟨F, hF⟩ ↦ ⟨F.trans (swapSigmaEquiv C).symm, hF⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  eSwap.trans (rowAssignEquiv c (fun i j ↦ C j i))

/-- Contingency matrix fiber count: for any coloring `c : β → ι` and matrix `C` matching the
row/column color counts of `c`, `#{π | permContingencyMatrix c π = C} * ∏ i, ∏ j, (C i j)! =
(∏ i, (#{v | c v = i})!) ^ 2`. -/
theorem card_filter_permContingencyMatrix_mul {β ι : Type*} [Fintype β] [DecidableEq β]
    [Fintype ι] [DecidableEq ι] (c : β → ι) {C : Matrix ι ι ℕ}
    (hC : C ∈ contingencyMatrices (fun i ↦ #{v : β | c v = i}) (fun j ↦ #{v : β | c v = j})) :
    #{π : Perm β | permContingencyMatrix c π = C} * ∏ i : ι, ∏ j : ι, (C i j)! =
      (∏ i : ι, (#{v : β | c v = i})!) ^ 2 := by
  classical
  let Cfn : ι → ι → ℕ := fun i j ↦ C i j
  have hCfn : Matrix.of Cfn = C := by ext i j; rfl
  obtain ⟨hCrow, hCcol⟩ := mem_contingencyMatrices_iff.mp hC
  have hLHS : Fintype.card (Σ π : {π : Perm β // permContingencyMatrix c π = Matrix.of Cfn},
        ((p : ι × ι) → {v : β // c v = p.1 ∧ c (π.val v) = p.2} ≃ Fin (Cfn p.1 p.2))) =
      #{π : Perm β | permContingencyMatrix c π = C} * ∏ i : ι, ∏ j : ι, (C i j)! := by
    rw [Fintype.card_sigma]
    have hfib : ∀ π : {π : Perm β // permContingencyMatrix c π = Matrix.of Cfn},
        Fintype.card ((p : ι × ι) → {v : β // c v = p.1 ∧ c (π.val v) = p.2} ≃ Fin (Cfn p.1 p.2)) =
          ∏ i : ι, ∏ j : ι, (C i j)! := fun π ↦ by
      rw [Fintype.card_pi]
      have hp : ∀ p : ι × ι,
          Fintype.card ({v : β // c v = p.1 ∧ c (π.val v) = p.2} ≃ Fin (Cfn p.1 p.2)) =
            (Cfn p.1 p.2)! := fun p ↦ by
        have hc : Fintype.card {v : β // c v = p.1 ∧ c (π.val v) = p.2} = Cfn p.1 p.2 := by
          rw [Fintype.card_subtype, ← permContingencyMatrix_apply c π.val p.1 p.2, π.property]
          rfl
        exact (Fintype.card_equiv (Fintype.equivOfCardEq
          (hc.trans (Fintype.card_fin _).symm))).trans (congrArg Nat.factorial hc)
      simp_rw [hp, Fintype.prod_prod_type]
      rfl
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_subtype, hCfn]
  have hRow : Fintype.card {F : β ≃ Σ p : ι × ι, Fin (Cfn p.1 p.2) // ∀ v, (F v).1.1 = c v} =
      ∏ i : ι, (#{v : β | c v = i})! := by
    have : ∀ i : ι, Fintype ({v : β // c v = i} ≃ Σ j : ι, Fin (Cfn i j)) := fun _ ↦ inferInstance
    rw [Fintype.card_congr (rowAssignEquiv c Cfn), Fintype.card_pi]
    refine prod_congr rfl fun i _ ↦ ?_
    have hc : Fintype.card {v : β // c v = i} = Fintype.card (Σ j : ι, Fin (Cfn i j)) := by
      simp [Fintype.card_subtype, Fintype.card_sigma, Cfn, hCrow i]
    convert (Fintype.card_equiv (Fintype.equivOfCardEq hc)).trans
      (congrArg Nat.factorial (Fintype.card_subtype _))
  have hCol : Fintype.card {G : β ≃ Σ p : ι × ι, Fin (Cfn p.1 p.2) // ∀ w, (G w).1.2 = c w} =
      ∏ j : ι, (#{v : β | c v = j})! := by
    have : ∀ j : ι, Fintype ({w : β // c w = j} ≃ Σ i : ι, Fin (Cfn i j)) := fun _ ↦ inferInstance
    rw [Fintype.card_congr (colAssignEquiv c Cfn), Fintype.card_pi]
    refine prod_congr rfl fun j _ ↦ ?_
    have hc : Fintype.card {w : β // c w = j} = Fintype.card (Σ i : ι, Fin (Cfn i j)) := by
      simp [Fintype.card_subtype, Fintype.card_sigma, Cfn, hCcol j]
    convert (Fintype.card_equiv (Fintype.equivOfCardEq hc)).trans
      (congrArg Nat.factorial (Fintype.card_subtype _))
  have hRHS := Fintype.card_congr (permContingencyFiberEquiv c Cfn)
  rw [hLHS, Fintype.card_prod, hRow, hCol, ← sq] at hRHS
  exact hRHS

/-- Rational inverse factorial `1 / t!` extended by `0` on negative integers `t < 0`. -/
def invFactorialInt (t : ℤ) : ℚ :=
  if 0 ≤ t then ((t.toNat)! : ℚ)⁻¹ else 0

/-- Definitional unfolding of `Equiv.Perm.invFactorialInt`. -/
theorem invFactorialInt_def (t : ℤ) :
    invFactorialInt t = if 0 ≤ t then ((t.toNat)! : ℚ)⁻¹ else 0 := rfl

@[simp, grind =] theorem invFactorialInt_ofNat (n : ℕ) :
    invFactorialInt (n : ℤ) = ((n)! : ℚ)⁻¹ := by
  simp [invFactorialInt_def]

/-- `invFactorialInt t` vanishes for negative integers `t < 0`. -/
theorem invFactorialInt_of_neg {t : ℤ} (ht : t < 0) :
    invFactorialInt t = 0 := by
  simp [invFactorialInt_def, not_le.mpr ht]

/-- `invFactorialInt t` is nonnegative for every `t : ℤ`. -/
theorem invFactorialInt_nonneg (t : ℤ) : 0 ≤ invFactorialInt t := by
  rw [invFactorialInt_def]
  split_ifs <;> positivity

/-- Cross-factorial ratio inequality for `invFactorialInt`: whenever `r₂ ≤ r₁` and `z₂ ≤ z₁`,
`(1 / (r₁ - z₂)!) * (1 / (r₂ - z₁)!) ≤ (1 / (r₁ - z₁)!) * (1 / (r₂ - z₂)!)`. -/
theorem invFactorialInt_ratio_ge {r₁ r₂ z₁ z₂ : ℕ} (hr : r₂ ≤ r₁) (hz : z₂ ≤ z₁) :
    invFactorialInt ((r₁ : ℤ) - (z₂ : ℤ)) * invFactorialInt ((r₂ : ℤ) - (z₁ : ℤ)) ≤
      invFactorialInt ((r₁ : ℤ) - (z₁ : ℤ)) * invFactorialInt ((r₂ : ℤ) - (z₂ : ℤ)) := by
  by_cases h1 : z₁ ≤ r₂
  · have ha : (0 : ℤ) ≤ (r₁ : ℤ) - z₂ := by omega
    have hb : (0 : ℤ) ≤ (r₂ : ℤ) - z₁ := by omega
    have hc : (0 : ℤ) ≤ (r₁ : ℤ) - z₁ := by omega
    have hd : (0 : ℤ) ≤ (r₂ : ℤ) - z₂ := by omega
    rw [invFactorialInt_def, ite_eq_left ha, invFactorialInt_def, ite_eq_left hb,
      invFactorialInt_def, ite_eq_left hc, invFactorialInt_def, ite_eq_left hd]
    rw [show ((r₁ : ℤ) - z₂).toNat = r₁ - z₂ by omega,
      show ((r₂ : ℤ) - z₁).toNat = r₂ - z₁ by omega,
      show ((r₁ : ℤ) - z₁).toNat = r₁ - z₁ by omega,
      show ((r₂ : ℤ) - z₂).toNat = r₂ - z₂ by omega,
      ← mul_inv, ← mul_inv]
    refine inv_anti₀ (by positivity) ?_
    norm_cast
    have hch1 := Nat.choose_mul_factorial_mul_factorial (by omega : z₁ - z₂ ≤ r₁ - z₂)
    have hch2 := Nat.choose_mul_factorial_mul_factorial (by omega : z₁ - z₂ ≤ r₂ - z₂)
    rw [show r₁ - z₂ - (z₁ - z₂) = r₁ - z₁ by omega] at hch1
    rw [show r₂ - z₂ - (z₁ - z₂) = r₂ - z₁ by omega] at hch2
    have hch := Nat.choose_le_choose (z₁ - z₂) (by omega : r₂ - z₂ ≤ r₁ - z₂)
    calc (r₁ - z₁)! * (r₂ - z₂)!
        = (r₁ - z₁)! * ((r₂ - z₂).choose (z₁ - z₂) * (z₁ - z₂)! * (r₂ - z₁)!) := by rw [hch2]
      _ ≤ (r₁ - z₁)! * ((r₁ - z₂).choose (z₁ - z₂) * (z₁ - z₂)! * (r₂ - z₁)!) := by gcongr
      _ = ((r₁ - z₂).choose (z₁ - z₂) * (z₁ - z₂)! * (r₁ - z₁)!) * (r₂ - z₁)! := by ring
      _ = (r₁ - z₂)! * (r₂ - z₁)! := by rw [hch1]
  · rw [invFactorialInt_of_neg (by omega : (r₂ : ℤ) - z₁ < 0), mul_zero]
    exact mul_nonneg (invFactorialInt_nonneg _) (invFactorialInt_nonneg _)

/-- The zero-diagonal contingency-matrix inverse-factorial weight `B(z)`. -/
def derangedMatrixWeight {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) : ℚ :=
  ∑ C ∈ zeroDiagContingencyMatrices z, (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹

/-- Definitional unfolding of `Equiv.Perm.derangedMatrixWeight`. -/
theorem derangedMatrixWeight_def {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    derangedMatrixWeight z =
      ∑ C ∈ zeroDiagContingencyMatrices z, (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ))⁻¹ := rfl

/-- Expression of `derangedMatrixWeight z` using off-diagonal products only. -/
theorem derangedMatrixWeight_eq_sum_offDiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) :
    derangedMatrixWeight z =
      ∑ C ∈ zeroDiagContingencyMatrices z,
        (∏ i : ι, ∏ j ∈ Finset.univ.erase i, ((C i j)! : ℚ))⁻¹ := by
  rw [derangedMatrixWeight_def]
  refine Finset.sum_congr rfl fun C hC ↦ ?_
  have hdiag := (mem_zeroDiagContingencyMatrices_iff.mp hC).2.2
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hdiag i, Nat.factorial_zero,
    Nat.cast_one, one_mul]

/-- `derangedMatrixWeight z` is nonnegative for every `z : ι → ℕ`. -/
theorem derangedMatrixWeight_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    0 ≤ derangedMatrixWeight z := by
  rw [derangedMatrixWeight_def]
  exact Finset.sum_nonneg fun _ _ ↦ by positivity

/-- `derangedMatrixWeight` is invariant under coordinate permutations. -/
theorem derangedMatrixWeight_comp_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ)
    (σ : Perm ι) : derangedMatrixWeight (z ∘ σ) = derangedMatrixWeight z := by
  rw [derangedMatrixWeight_def, derangedMatrixWeight_def]
  refine Finset.sum_nbij'
    (fun C ↦ Matrix.of fun i j ↦ C (σ.symm i) (σ.symm j))
    (fun C ↦ Matrix.of fun i j ↦ C (σ i) (σ j)) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hC
    refine mem_zeroDiagContingencyMatrices_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [Matrix.of_apply]
      rw [Equiv.sum_comp σ.symm (fun j ↦ C (σ.symm i) j), hrow (σ.symm i),
        Function.comp_apply, Equiv.apply_symm_apply]
    · dsimp only [Matrix.of_apply]
      rw [Equiv.sum_comp σ.symm (fun i ↦ C i (σ.symm j)), hcol (σ.symm j),
        Function.comp_apply, Equiv.apply_symm_apply]
    · exact hdiag (σ.symm i)
  · intro C hC
    obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hC
    refine mem_zeroDiagContingencyMatrices_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [Matrix.of_apply]
      rw [Equiv.sum_comp σ (fun j ↦ C (σ i) j), hrow (σ i)]
      rfl
    · dsimp only [Matrix.of_apply]
      rw [Equiv.sum_comp σ (fun i ↦ C i (σ j)), hcol (σ j)]
      rfl
    · exact hdiag (σ i)
  · intro C _; ext i j; simp
  · intro C _; ext i j; simp
  · intro C _; dsimp only [Matrix.of_apply]; congr 1
    rw [Equiv.prod_comp σ.symm (fun i ↦ ∏ j : ι, ((C i (σ.symm j))! : ℚ))]
    exact Finset.prod_congr rfl fun i _ ↦
      (Equiv.prod_comp σ.symm (fun j ↦ ((C i j)! : ℚ))).symm

/-- Integer extension of `derangedMatrixWeight`, returning `0` whenever any coordinate is `< 0`. -/
def derangedMatrixWeightInt {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) : ℚ :=
  if ∀ i : ι, 0 ≤ z i then derangedMatrixWeight (fun i ↦ (z i).toNat) else 0

/-- Definitional unfolding of `Equiv.Perm.derangedMatrixWeightInt`. -/
theorem derangedMatrixWeightInt_def {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    derangedMatrixWeightInt z =
      if ∀ i : ι, 0 ≤ z i then derangedMatrixWeight (fun i ↦ (z i).toNat) else 0 := rfl

/-- On natural-number tuples, `derangedMatrixWeightInt` agrees with `derangedMatrixWeight`. -/
theorem derangedMatrixWeightInt_natCast {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℕ) : derangedMatrixWeightInt (fun i ↦ (z i : ℤ)) = derangedMatrixWeight z := by
  simp [derangedMatrixWeightInt_def]

/-- `derangedMatrixWeightInt z` vanishes whenever some coordinate is negative. -/
theorem derangedMatrixWeightInt_of_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {z : ι → ℤ} {i : ι} (hi : z i < 0) : derangedMatrixWeightInt z = 0 := by
  rw [derangedMatrixWeightInt_def, ite_eq_right (fun h ↦ absurd (h i) (not_le.mpr hi))]

/-- `derangedMatrixWeightInt z` is nonnegative for every `z : ι → ℤ`. -/
theorem derangedMatrixWeightInt_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    0 ≤ derangedMatrixWeightInt z := by
  rw [derangedMatrixWeightInt_def]
  split_ifs
  · exact derangedMatrixWeight_nonneg _
  · exact le_rfl

/-- `derangedMatrixWeightInt` is invariant under coordinate permutations. -/
theorem derangedMatrixWeightInt_comp_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ)
    (σ : Perm ι) : derangedMatrixWeightInt (z ∘ σ) = derangedMatrixWeightInt z := by
  rw [derangedMatrixWeightInt_def, derangedMatrixWeightInt_def]
  by_cases h : ∀ i, 0 ≤ z i
  · have h' : ∀ i, 0 ≤ (z ∘ σ) i := fun i ↦ h (σ i)
    rw [ite_eq_left h', ite_eq_left h]
    exact derangedMatrixWeight_comp_perm (fun i ↦ (z i).toNat) σ
  · have h' : ¬ ∀ i, 0 ≤ (z ∘ σ) i := fun hh ↦ h fun i ↦ by simpa using hh (σ.symm i)
    rw [ite_eq_right h', ite_eq_right h]

private lemma card_filter_diagCount_eq_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r y : ι → ℕ} (hy : ∀ i : ι, y i ≤ r i) :
    (#{η : Perm (Σ i : ι, Fin (r i)) |
        ∀ l : ι, permContingencyMatrix Sigma.fst η l l = y l} : ℚ) =
      ((∏ i : ι, ((r i)! : ℚ)) ^ 2 / ∏ i : ι, ((y i)! : ℚ)) *
        derangedMatrixWeight (fun i ↦ r i - y i) := by
  let S : Finset (Matrix ι ι ℕ) :=
    (contingencyMatrices r r).filter fun C ↦ ∀ l : ι, C l l = y l
  have hmaps : Set.MapsTo (permContingencyMatrix (Sigma.fst : (Σ i : ι, Fin (r i)) → ι))
      (Finset.univ.filter fun η : Perm (Σ i : ι, Fin (r i)) ↦
        ∀ l : ι, permContingencyMatrix Sigma.fst η l l = y l) S := by
    intro η hη
    rw [Finset.mem_coe, mem_filter] at hη ⊢
    refine ⟨?_, hη.2⟩
    have hm := permContingencyMatrix_mem_contingencyMatrices
      (Sigma.fst : (Σ i : ι, Fin (r i)) → ι) η
    simpa [card_filter_sigma_fst_eq] using hm
  have hpart := Finset.card_eq_sum_card_fiberwise hmaps
  have hfib : ∀ C ∈ S,
      (#{η ∈ Finset.univ.filter (fun η : Perm (Σ i : ι, Fin (r i)) ↦
          ∀ l : ι, permContingencyMatrix Sigma.fst η l l = y l) |
          permContingencyMatrix Sigma.fst η = C} : ℚ) =
        (∏ i : ι, ((r i)! : ℚ)) ^ 2 / ∏ i : ι, ∏ j : ι, ((C i j)! : ℚ) := by
    intro C hC
    have hC' : C ∈ contingencyMatrices r r := (mem_filter.mp hC).1
    have hC'' : C ∈ contingencyMatrices (fun i ↦ #{v : Σ k, Fin (r k) | v.1 = i})
        (fun j ↦ #{v : Σ k, Fin (r k) | v.1 = j}) := by
      simpa [card_filter_sigma_fst_eq] using hC'
    have hmul := card_filter_permContingencyMatrix_mul
      (Sigma.fst : (Σ k : ι, Fin (r k)) → ι) hC''
    simp_rw [card_filter_sigma_fst_eq] at hmul
    have hfilt : (Finset.univ.filter fun η : Perm (Σ i : ι, Fin (r i)) ↦
        (∀ l, permContingencyMatrix Sigma.fst η l l = y l) ∧
        permContingencyMatrix Sigma.fst η = C) =
        Finset.univ.filter fun η ↦ permContingencyMatrix Sigma.fst η = C := by
      ext η; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hη; subst hη; exact (mem_filter.mp hC).2
    rw [Finset.filter_filter, hfilt]
    have hmulQ : ((#{η : Perm (Σ i : ι, Fin (r i)) |
        permContingencyMatrix Sigma.fst η = C} : ℕ) : ℚ) *
          ∏ i : ι, ∏ j : ι, ((C i j)! : ℚ) = (∏ i : ι, ((r i)! : ℚ)) ^ 2 := by
      exact_mod_cast hmul
    have hpos : (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ)) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hpos hmulQ
  rw [hpart, Nat.cast_sum, Finset.sum_congr rfl fun C hC ↦ hfib C hC, derangedMatrixWeight_def,
    Finset.mul_sum]
  refine Finset.sum_nbij'
    (fun C ↦ Matrix.of fun i j ↦ if i = j then 0 else C i j)
    (fun D ↦ Matrix.of fun i j ↦ if i = j then y i else D i j) ?_ ?_ ?_ ?_ ?_
  · intro C hC
    obtain ⟨⟨hrow, hcol⟩, hdiag⟩ := by simpa [S] using hC
    refine mem_zeroDiagContingencyMatrices_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_, fun i ↦ by simp⟩
    · have hi := hrow i
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ C i j) (Finset.mem_univ i), hdiag i] at hi
      have hsub : ∑ j : ι, (if i = j then 0 else C i j) =
          ∑ j ∈ Finset.univ.erase i, C i j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then 0 else C i j)
          (Finset.mem_univ i), ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1.symm
      dsimp only [Matrix.of_apply]
      rw [hsub]; omega
    · have hj := hcol j
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ C i j) (Finset.mem_univ j), hdiag j] at hj
      have hsub : ∑ i : ι, (if i = j then 0 else C i j) =
          ∑ i ∈ Finset.univ.erase j, C i j := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then 0 else C i j)
          (Finset.mem_univ j), ite_eq_left rfl, zero_add]
        exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
      dsimp only [Matrix.of_apply]
      rw [hsub]; omega
  · intro D hD
    obtain ⟨hrow, hcol, hdiag⟩ := mem_zeroDiagContingencyMatrices_iff.mp hD
    refine mem_filter.mpr
      ⟨mem_contingencyMatrices_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩, fun l ↦ by simp⟩
    · have hadd : ∑ j : ι, (if i = j then y i else D i j) = y i + ∑ j : ι, D i j := by
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ if i = j then y i else D i j)
          (Finset.mem_univ i), ite_eq_left rfl]
        have he1 : ∑ j ∈ Finset.univ.erase i, (if i = j then y i else D i j) =
            ∑ j ∈ Finset.univ.erase i, D i j :=
          Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.mem_erase.mp hj).1.symm
        have he2 : ∑ j : ι, D i j = ∑ j ∈ Finset.univ.erase i, D i j := by
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ D i j) (Finset.mem_univ i),
            hdiag i, zero_add]
        rw [he1, he2]
      dsimp only [Matrix.of_apply]
      rw [hadd, hrow i, Nat.add_sub_of_le (hy i)]
    · have hadd : ∑ i : ι, (if i = j then y i else D i j) = y j + ∑ i : ι, D i j := by
        rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if i = j then y i else D i j)
          (Finset.mem_univ j), ite_eq_left rfl]
        have he1 : ∑ i ∈ Finset.univ.erase j, (if i = j then y i else D i j) =
            ∑ i ∈ Finset.univ.erase j, D i j :=
          Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_erase.mp hi).1
        have he2 : ∑ i : ι, D i j = ∑ i ∈ Finset.univ.erase j, D i j := by
          rw [← Finset.add_sum_erase Finset.univ (fun i ↦ D i j) (Finset.mem_univ j),
            hdiag j, zero_add]
        rw [he1, he2]
      dsimp only [Matrix.of_apply]
      rw [hadd, hcol j, Nat.add_sub_of_le (hy j)]
  · intro C hC
    have hdiag : ∀ l : ι, C l l = y l := (mem_filter.mp hC).2
    ext i j; by_cases hij : i = j <;> simp [hij, hdiag]
  · intro D hD
    have hdiag : ∀ l : ι, D l l = 0 := (mem_zeroDiagContingencyMatrices_iff.mp hD).2.2
    ext i j; by_cases hij : i = j <;> simp [hij, hdiag]
  · intro C hC
    have hdiag : ∀ l : ι, C l l = y l := (mem_filter.mp hC).2
    have hprod : (∏ i : ι, ∏ j : ι, ((C i j)! : ℚ)) =
        (∏ i : ι, ((y i)! : ℚ)) *
          ∏ i : ι, ∏ j : ι, (((if i = j then 0 else C i j)! : ℕ) : ℚ) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ ((C i j)! : ℚ)) (Finset.mem_univ i),
        hdiag i, ← Finset.mul_prod_erase Finset.univ
          (fun j ↦ (((if i = j then 0 else C i j)! : ℕ) : ℚ)) (Finset.mem_univ i),
        ite_eq_left rfl, Nat.factorial_zero, Nat.cast_one, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1.symm]
    dsimp only [Matrix.of_apply]
    rw [hprod]
    field_simp

/-- Diagonal-prescribed permutation count: the number of permutations `η` of `Σ i, Fin (r i)`
whose diagonal match counts equal `y l` is `(∏ i, (r i)!) ^ 2 / (∏ i, (y i)!) * B(r - y)`. -/
theorem card_filter_diagCount_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (r y : ι → ℕ) :
    (#{η : Perm (Σ i : ι, Fin (r i)) |
        ∀ l : ι, permContingencyMatrix Sigma.fst η l l = y l} : ℚ) =
      ((∏ i : ι, ((r i)! : ℚ)) ^ 2 / ∏ i : ι, ((y i)! : ℚ)) *
        derangedMatrixWeightInt (fun i ↦ (r i : ℤ) - (y i : ℤ)) := by
  by_cases hy : ∀ i : ι, y i ≤ r i
  · have hpos : ∀ i : ι, 0 ≤ (r i : ℤ) - (y i : ℤ) := fun i ↦ by have := hy i; omega
    rw [card_filter_diagCount_eq_of_le hy, derangedMatrixWeightInt_def, ite_eq_left hpos]
    congr 2
    ext i; have := hy i; omega
  · push Not at hy
    obtain ⟨i₀, hi₀⟩ := hy
    have hemp : (Finset.univ.filter fun η : Perm (Σ i : ι, Fin (r i)) ↦
        ∀ l : ι, permContingencyMatrix Sigma.fst η l l = y l) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro η hη
      have hle : permContingencyMatrix Sigma.fst η i₀ i₀ ≤ r i₀ := by
        rw [permContingencyMatrix_apply, ← card_filter_sigma_fst_eq r i₀]
        exact Finset.card_le_card fun v hv ↦ by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
      have heq := (mem_filter.mp hη).2 i₀
      omega
    have hneg : (r i₀ : ℤ) - (y i₀ : ℤ) < 0 := by omega
    rw [hemp, Finset.card_empty, Nat.cast_zero,
      derangedMatrixWeightInt_of_neg (i := i₀) hneg, mul_zero]

/-- Shifted diagonal-prescribed permutation count in terms of non-matching diagonal deficits
`z = r - y`. -/
theorem card_filter_nonMatchDiagCount_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (r z : ι → ℕ) :
    (#{η : Perm (Σ i : ι, Fin (r i)) |
        ∀ l : ι, (r l : ℤ) - (permContingencyMatrix Sigma.fst η l l : ℤ) = z l} : ℚ) =
      (∏ i : ι, ((r i)! : ℚ)) ^ 2 * derangedMatrixWeight z *
        ∏ i : ι, invFactorialInt ((r i : ℤ) - (z i : ℤ)) := by
  by_cases hz : ∀ i : ι, z i ≤ r i
  · let y : ι → ℕ := fun i ↦ r i - z i
    have hy : ∀ i : ι, y i ≤ r i := fun i ↦ Nat.sub_le (r i) (z i)
    have hfilt : (Finset.univ.filter fun η : Perm (Σ i : ι, Fin (r i)) ↦
        ∀ l : ι, (r l : ℤ) - (permContingencyMatrix Sigma.fst η l l : ℤ) = z l) =
        Finset.univ.filter fun η : Perm (Σ i : ι, Fin (r i)) ↦
          ∀ l : ι, permContingencyMatrix Sigma.fst η l l = y l := by
      ext η; simp only [mem_filter, mem_univ, true_and]
      refine forall_congr' fun l ↦ ?_
      have hle : permContingencyMatrix Sigma.fst η l l ≤ r l := by
        rw [permContingencyMatrix_apply, ← card_filter_sigma_fst_eq r l]
        exact Finset.card_le_card fun v hv ↦ by
          simp only [mem_filter, mem_univ, true_and] at hv ⊢; exact hv.1
      have hzl := hz l
      dsimp only [y]; omega
    rw [hfilt, card_filter_diagCount_eq_of_le hy]
    have hsub : (fun i ↦ r i - y i) = z := funext fun i ↦ by have := hz i; dsimp only [y]; omega
    have hinv : (∏ i : ι, ((y i)! : ℚ))⁻¹ =
        ∏ i : ι, invFactorialInt ((r i : ℤ) - (z i : ℤ)) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hi : (r i : ℤ) - (z i : ℤ) = (y i : ℤ) := by have := hz i; dsimp only [y]; omega
      rw [hi, invFactorialInt_ofNat]
    rw [hsub, div_eq_mul_inv, hinv]
    ring
  · push Not at hz
    obtain ⟨i₀, hi₀⟩ := hz
    have hemp : (Finset.univ.filter fun η : Perm (Σ i : ι, Fin (r i)) ↦
        ∀ l : ι, (r l : ℤ) - (permContingencyMatrix Sigma.fst η l l : ℤ) = z l) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro η hη
      have heq := (mem_filter.mp hη).2 i₀
      omega
    have hzero : (∏ i : ι, invFactorialInt ((r i : ℤ) - (z i : ℤ))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀)
        (invFactorialInt_of_neg (by omega : (r i₀ : ℤ) - (z i₀ : ℤ) < 0))
    rw [hemp, Finset.card_empty, Nat.cast_zero, hzero, mul_zero]

/-- The number of multiset derangements with multiplicities `z` equals
`(∏ i, (z i)!) ^ 2 * derangedMatrixWeight z`. -/
theorem card_multisetDerangements_eq_prod_factorial_sq_mul_derangedMatrixWeight
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    ((multisetDerangements z).toFinset.card : ℚ) =
      (∏ i : ι, ((z i)! : ℚ)) ^ 2 * derangedMatrixWeight z := by
  classical
  have hfilt : (multisetDerangements z).toFinset =
      Finset.univ.filter fun η : Perm (Σ i : ι, Fin (z i)) ↦
        ∀ l : ι, permContingencyMatrix Sigma.fst η l l = 0 := by
    ext η; simp only [Set.mem_toFinset, mem_multisetDerangements_iff, mem_filter, mem_univ,
      true_and, permContingencyMatrix_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact ⟨fun h l v _ ⟨h1, h2⟩ ↦ h v (h2.trans h1.symm),
      fun h v hv ↦ h v.1 trivial ⟨rfl, hv⟩⟩
  rw [hfilt]
  simpa [derangedMatrixWeightInt_natCast] using card_filter_diagCount_eq z 0

/-- The number of deranged multiset anagrams with multiplicities `z` equals
`(∏ i, (z i)!) * derangedMatrixWeight z`. -/
theorem card_derangedAnagrams_eq_prod_factorial_mul_derangedMatrixWeight
    {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℕ) :
    ((derangedAnagrams z).toFinset.card : ℚ) =
      (∏ i : ι, ((z i)! : ℚ)) * derangedMatrixWeight z := by
  have h1 : ((multisetDerangements z).toFinset.card : ℚ) =
      (∏ i : ι, ((z i)! : ℚ)) * ((derangedAnagrams z).toFinset.card : ℚ) := by
    exact_mod_cast card_multisetDerangements_eq_prod_factorial_mul_card_derangedAnagrams z
  have h2 := card_multisetDerangements_eq_prod_factorial_sq_mul_derangedMatrixWeight z
  have hpos : (∏ i : ι, ((z i)! : ℚ)) ≠ 0 := by positivity
  exact mul_left_cancel₀ hpos (by linear_combination h2 - h1)

end ContingencyMatrices

end Equiv.Perm

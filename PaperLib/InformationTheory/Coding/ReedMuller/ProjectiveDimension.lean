/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.ReedMuller.ProjectiveAction

import Mathlib.Combinatorics.Enumerative.InclusionExclusion

/-!
# Inclusion–Exclusion Dimension Formula for Projective Reed–Muller Codes

This module establishes the explicit inclusion–exclusion dimension formula of Lachaud (1988) and
Sørensen (1991) for canonical projective Reed–Muller codes `ProjectiveReedMuller.code F n k`
(and `ProjectiveReedMuller.codeWith F n k rep`) over finite fields, proved unconditionally under
standard Lean axioms:

1. **Inclusion–exclusion enumeration of `reducedHomExponents`**:
   `ProjectiveReedMuller.intCast_card_reducedHomExponents`.
2. **Exact dimension formulas**: `ProjectiveReedMuller.intCast_finrank_code`,
   `ProjectiveReedMuller.finrank_code`, `ProjectiveReedMuller.intCast_finrank_codeWith`, and
   `ProjectiveReedMuller.finrank_codeWith` (building directly on
   `ProjectiveReedMuller.finrank_code_eq_card_reducedHomExponents`).
3. **Concrete ternary dimension witness on $\mathrm{PG}(2, \mathbb{F}_3)$**:
   `ProjectiveReedMuller.finrank_code_zmod_three_two`.

## Main results

* `ProjectiveReedMuller.intCast_card_reducedHomExponents`: integer-valued inclusion–exclusion
  cardinality formula for `ProjectiveReedMuller.reducedHomExponents q n k` (`1 ≤ k`).
* `ProjectiveReedMuller.intCast_finrank_code`, `ProjectiveReedMuller.finrank_code`: integer- and
  natural-number-valued dimension formulas for `ProjectiveReedMuller.code F n k`.
* `ProjectiveReedMuller.intCast_finrank_codeWith`, `ProjectiveReedMuller.finrank_codeWith`:
  analogous dimension formulas for `ProjectiveReedMuller.codeWith F n k rep` under any valid
  representative family `rep`.
* `ProjectiveReedMuller.finrank_code_zmod_three_two`: concrete ternary dimension evaluation on
  $\mathrm{PG}(2, \mathbb{F}_3)$ for orders $k = 1, 2, 3, 4$.

## References

* G. Lachaud, *Projective Reed–Muller codes*, Coding Theory and Applications (Cachan, 1986),
  Lecture Notes in Comput. Sci. **311**, Springer, Berlin, 1988, 125–129,
  doi:10.1007/3-540-19368-5_13.
* G. Lachaud, *The parameters of projective Reed–Müller codes*, Discrete Math. **81** (1990),
  no. 2, 217–221, doi:10.1016/0012-365x(90)90155-b.
* A. B. Sørensen, *Projective Reed–Muller codes*, IEEE Trans. Inform. Theory **37** (1991),
  no. 6, 1567–1576, doi:10.1109/18.104317.
* E. F. Assmus and J. D. Key, *Designs and their Codes*, Cambridge Tracts in Math. **103**,
  Cambridge University Press, 1992, doi:10.1017/cbo9781316529836, ISBN 978-0-521-41361-9.
* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Encyclopedia Math. Appl. **20**,
  Cambridge University Press, 1996, doi:10.1017/cbo9780511525926.
* Cunsheng Ding, Zhonghua Sun, Qianqian Yan, *The Support Designs of Several Families of Lifted
  Linear Codes*, arXiv:2407.15104 (2024) (source licensed under CC BY 4.0).

## Tags

coding theory, projective Reed–Muller codes, inclusion–exclusion, finite fields
-/

public section

open Finset
open scoped BigOperators

namespace ProjectiveReedMuller

/-! ### 1. Inclusion–exclusion cardinality and dimension formulas -/

section Dimension

private lemma card_antidiagonalTuple_choose :
    ∀ (n t : ℕ), #(Finset.Nat.antidiagonalTuple (n + 1) t) = (t + n).choose t := by
  intro n
  induction n with
  | zero =>
    intro t
    simp [Finset.Nat.antidiagonalTuple_one]
  | succ n ihn =>
    intro t
    induction t with
    | zero => simp [Finset.Nat.antidiagonalTuple_zero_right]
    | succ t iht =>
      let S := Finset.Nat.antidiagonalTuple (n + 2) (t + 1)
      let S₀ := S.filter fun f : Fin (n + 2) → ℕ ↦ f 0 = 0
      let S₁ := S.filter fun f : Fin (n + 2) → ℕ ↦ f 0 ≠ 0
      have hpart : #S = #S₀ + #S₁ := by
        simpa [S₀, S₁] using (Finset.card_filter_add_card_filter_not (s := S)
          (fun f : Fin (n + 2) → ℕ ↦ f 0 = 0)).symm
      have hS₀ : #S₀ = #(Finset.Nat.antidiagonalTuple (n + 1) (t + 1)) := by
        refine Finset.card_bij (fun f _ j ↦ f j.succ)
          (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ h ↦ ?_) (fun g hg ↦ ?_)
        · rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hf
          rw [Finset.Nat.mem_antidiagonalTuple, ← hf.1, hf.2, zero_add]
        · rw [Finset.mem_filter] at hf₁ hf₂
          ext i
          exact Fin.cases (hf₁.2.trans hf₂.2.symm) (fun j ↦ congrFun h j) i
        · rw [Finset.Nat.mem_antidiagonalTuple] at hg
          refine ⟨Fin.cons 0 g, Finset.mem_filter.mpr ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_,
            by simp⟩, by simp⟩
          rw [Fin.sum_univ_succ]; simp [hg]
      have hS₁ : #S₁ = #(Finset.Nat.antidiagonalTuple (n + 2) t) := by
        refine Finset.card_bij (fun f _ i ↦ if i = 0 then f 0 - 1 else f i)
          (fun f hf ↦ ?_) (fun f₁ hf₁ f₂ hf₂ h ↦ ?_) (fun g hg ↦ ?_)
        · rw [Finset.mem_filter, Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ] at hf
          rw [Finset.Nat.mem_antidiagonalTuple, Fin.sum_univ_succ]
          simp only [ite_true]
          have htail : ∑ i : Fin (n + 1), (if i.succ = 0 then f 0 - 1 else f i.succ) =
              ∑ i : Fin (n + 1), f i.succ :=
            Finset.sum_congr rfl fun i _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)
          rw [htail]; omega
        · rw [Finset.mem_filter] at hf₁ hf₂
          ext i
          have hi := congrFun h i
          rcases eq_or_ne i 0 with rfl | hne
          · simp only [ite_true] at hi; omega
          · simpa [hne] using hi
        · rw [Finset.Nat.mem_antidiagonalTuple] at hg
          refine ⟨fun i ↦ if i = 0 then g 0 + 1 else g i, Finset.mem_filter.mpr
            ⟨Finset.Nat.mem_antidiagonalTuple.mpr ?_, by simp⟩, ?_⟩
          · rw [Fin.sum_univ_succ] at hg ⊢
            simp only [ite_true]
            have htail : ∑ i : Fin (n + 1), (if i.succ = 0 then g 0 + 1 else g i.succ) =
                ∑ i : Fin (n + 1), g i.succ :=
              Finset.sum_congr rfl fun i _ ↦
                ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero i)
            rw [htail]; omega
          · ext i; by_cases hi : i = 0
            · subst hi; simp
            · simp [hi]
      rw [hpart, hS₀, hS₁, ihn (t + 1), iht,
        show t + 1 + n = t + n + 1 by omega,
        show t + (n + 1) = t + n + 1 by omega,
        show t + 1 + (n + 1) = (t + n + 1) + 1 by omega,
        add_comm ((t + n + 1).choose (t + 1)),
        ← Nat.choose_succ_succ (t + n + 1) t]

private lemma intCast_card_reducedExponentsOfSum (q n t : ℕ) :
    (#(TauCeti.reducedExponentsOfSum q (n + 1) t) : ℤ) =
      ∑ j ∈ Finset.range (n + 2),
        (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
          (if j * q ≤ t then ((t - j * q + n).choose (t - j * q) : ℤ) else 0) := by
  classical
  let U := {e : Fin (n + 1) → ℕ // e ∈ Finset.Nat.antidiagonalTuple (n + 1) t}
  let S : Fin (n + 1) → Finset U := fun i ↦ Finset.univ.filter fun e ↦ q ≤ e.val i
  -- Step 1: Identify `reducedExponentsOfSum` with the complement of the bad coordinate events.
  have hcard_red : #(TauCeti.reducedExponentsOfSum q (n + 1) t) =
      #((Finset.univ : Finset (Fin (n + 1))).inf fun i ↦ (S i)ᶜ) := by
    refine Finset.card_bij
      (fun e he ↦ ⟨e, Finset.Nat.mem_antidiagonalTuple.mpr
        (TauCeti.mem_reducedExponentsOfSum_iff.mp he).2⟩)
      (fun e he ↦ Finset.mem_inf.mpr fun i _ ↦ by
        simp [S, (TauCeti.mem_reducedExponentsOfSum_iff.mp he).1 i])
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun e he ↦ ⟨e.val, TauCeti.mem_reducedExponentsOfSum_iff.mpr ⟨fun i ↦ by
        have hi := (Finset.mem_inf.mp he) i (Finset.mem_univ i)
        simpa [S] using hi, Finset.Nat.mem_antidiagonalTuple.mp e.property⟩, Subtype.eta e _⟩)
  -- Step 2: Apply finite inclusion–exclusion and evaluate each `I`-intersection cardinality.
  rw [hcard_red, Finset.inclusion_exclusion_card_inf_compl]
  have hinf_card (I : Finset (Fin (n + 1))) :
      (#(I.inf S) : ℤ) =
        if #I * q ≤ t then ((t - #I * q + n).choose (t - #I * q) : ℤ) else 0 := by
    split_ifs with hle
    · norm_cast
      rw [← card_antidiagonalTuple_choose n (t - #I * q)]
      refine Finset.card_bij (fun e _ i ↦ if i ∈ I then e.val i - q else e.val i)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun f hf ↦ ?_)
      · rw [Finset.mem_inf] at he
        rw [Finset.Nat.mem_antidiagonalTuple]
        have hesum : ∑ i : Fin (n + 1), e.val i = t :=
          Finset.Nat.mem_antidiagonalTuple.mp e.property
        have hadd : (∑ i : Fin (n + 1), if i ∈ I then e.val i - q else e.val i) + #I * q =
            ∑ i : Fin (n + 1), e.val i := by
          have hqsum : #I * q = ∑ i : Fin (n + 1), if i ∈ I then q else 0 := by
            simp [Finset.sum_ite_mem]
          rw [hqsum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs with hi
          · exact Nat.sub_add_cancel (by simpa [S] using he i hi)
          · omega
        omega
      · rw [Finset.mem_inf] at he₁ he₂
        ext i
        have hi := congrFun h i
        by_cases hiI : i ∈ I
        · have h1 : q ≤ e₁.val i := by simpa [S] using he₁ i hiI
          have h2 : q ≤ e₂.val i := by simpa [S] using he₂ i hiI
          simp only [hiI, ↓reduceIte] at hi
          omega
        · simpa [hiI] using hi
      · rw [Finset.Nat.mem_antidiagonalTuple] at hf
        let e : Fin (n + 1) → ℕ := fun i ↦ if i ∈ I then f i + q else f i
        have he_mem : e ∈ Finset.Nat.antidiagonalTuple (n + 1) t := by
          rw [Finset.Nat.mem_antidiagonalTuple]
          have hqsum : #I * q = ∑ i : Fin (n + 1), if i ∈ I then q else 0 := by
            simp [Finset.sum_ite_mem]
          have hsum : ∑ i : Fin (n + 1), e i = (∑ i : Fin (n + 1), f i) + #I * q := by
            rw [hqsum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [e]; split_ifs <;> omega
          omega
        refine ⟨⟨e, he_mem⟩, Finset.mem_inf.mpr fun i hi ↦ by simp [S, e, hi], ?_⟩
        ext i; simp only [e]; split_ifs <;> omega
    · have hempty : I.inf S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [Finset.mem_inf] at he
        have hsum : #I * q ≤ ∑ i : Fin (n + 1), e.val i := by
          calc
            #I * q = ∑ _i ∈ I, q := by simp
            _ ≤ ∑ i ∈ I, e.val i := Finset.sum_le_sum fun i hi ↦ by simpa [S] using he i hi
            _ ≤ ∑ i : Fin (n + 1), e.val i := Finset.sum_le_sum_of_subset (Finset.subset_univ I)
        have ht := Finset.Nat.mem_antidiagonalTuple.mp e.property
        omega
      simp [hempty]
  -- Step 3: Group the powerset sum by subset cardinality `j = #I`.
  simp_rw [hinf_card]
  let g : ℕ → ℤ := fun j ↦
    (-1 : ℤ) ^ j * (if j * q ≤ t then ((t - j * q + n).choose (t - j * q) : ℤ) else 0)
  calc
    ∑ I ∈ (Finset.univ : Finset (Fin (n + 1))).powerset, g #I
      = ∑ j ∈ Finset.range (n + 2), ((n + 1).choose j) • g j := by
        simpa [Finset.card_univ, Fintype.card_fin] using
          Finset.sum_powerset_apply_card g (x := (Finset.univ : Finset (Fin (n + 1))))
    _ = ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * q ≤ t then ((t - j * q + n).choose (t - j * q) : ℤ) else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [g, nsmul_eq_mul]; ring

/-- Integer inclusion–exclusion cardinality formula for
`ProjectiveReedMuller.reducedHomExponents q n k` (`1 ≤ k`). -/
theorem intCast_card_reducedHomExponents (q n k : ℕ) (_hk : 1 ≤ k) :
    (#(reducedHomExponents q n k) : ℤ) =
      ∑ t ∈ (Finset.Icc 1 k).filter (fun t ↦ t ≡ k [MOD (q - 1)]),
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * q ≤ t then ((t - j * q + n).choose (t - j * q) : ℤ) else 0) := by
  classical
  have hpart : reducedHomExponents q n k =
      ((Finset.Icc 1 k).filter (fun t ↦ t ≡ k [MOD (q - 1)])).biUnion
        (fun t ↦ TauCeti.reducedExponentsOfSum q (n + 1) t) := by
    ext e
    simp only [mem_reducedHomExponents_iff, Finset.mem_biUnion,
      TauCeti.mem_reducedExponentsOfSum_iff]
    constructor
    · rintro ⟨hlt, hpos, hle, hmod⟩
      exact ⟨∑ j, e j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hmod⟩, hlt, rfl⟩
    · rintro ⟨t, ht, hlt, hsum⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at ht
      rw [hsum]
      exact ⟨hlt, ht.1.1, ht.1.2, ht.2⟩
  rw [hpart, Finset.card_biUnion]
  · push_cast
    exact Finset.sum_congr rfl fun t _ ↦ intCast_card_reducedExponentsOfSum q n t
  · intro t₁ _ t₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [TauCeti.mem_reducedExponentsOfSum_iff] at he₁ he₂
    exact hne (he₁.2.symm.trans he₂.2)

/-- Integer-valued inclusion–exclusion dimension formula for `ProjectiveReedMuller.code F n k`
(Lachaud 1988, Sørensen 1991). -/
theorem intCast_finrank_code (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    (Module.finrank F (code F n k) : ℤ) =
      ∑ t ∈ (Finset.Icc 1 k).filter (fun t ↦ t ≡ k [MOD (Fintype.card F - 1)]),
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * Fintype.card F ≤ t then
              ((t - j * Fintype.card F + n).choose (t - j * Fintype.card F) : ℤ)
            else 0) := by
  rw [finrank_code_eq_card_reducedHomExponents F n hk]
  exact intCast_card_reducedHomExponents (Fintype.card F) n k hk

/-- Natural-number inclusion–exclusion dimension formula for `ProjectiveReedMuller.code F n k`. -/
theorem finrank_code (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ)
    {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F (code F n k) =
      (∑ t ∈ (Finset.Icc 1 k).filter (fun t ↦ t ≡ k [MOD (Fintype.card F - 1)]),
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * Fintype.card F ≤ t then
              ((t - j * Fintype.card F + n).choose (t - j * Fintype.card F) : ℤ)
            else 0)).toNat := by
  rw [← intCast_finrank_code F n hk, Int.toNat_natCast]

/-- Integer-valued inclusion–exclusion dimension formula for `codeWith F n k rep` under any
valid representative family `rep`. -/
theorem intCast_finrank_codeWith (F : Type*) [Field F] [Fintype F] (n : ℕ)
    {k : ℕ} {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P)
    (hk : 1 ≤ k) :
    (Module.finrank F (codeWith F n k rep) : ℤ) =
      ∑ t ∈ (Finset.Icc 1 k).filter (fun t ↦ t ≡ k [MOD (Fintype.card F - 1)]),
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * Fintype.card F ≤ t then
              ((t - j * Fintype.card F + n).choose (t - j * Fintype.card F) : ℤ)
            else 0) := by
  classical
  rw [← (codeWith_isMonomialEquivalent_code hrep).finrank_eq]
  exact intCast_finrank_code F n hk

/-- Natural-number inclusion–exclusion dimension formula for `codeWith F n k rep` under any
valid representative family `rep`. -/
theorem finrank_codeWith (F : Type*) [Field F] [Fintype F] (n : ℕ)
    {k : ℕ} {rep : Projectivization F (Fin (n + 1) → F) → (Fin (n + 1) → F)}
    (hrep : ∀ P : Projectivization F (Fin (n + 1) → F),
      ∃ hr : rep P ≠ 0, Projectivization.mk F (rep P) hr = P)
    (hk : 1 ≤ k) :
    Module.finrank F (codeWith F n k rep) =
      (∑ t ∈ (Finset.Icc 1 k).filter (fun t ↦ t ≡ k [MOD (Fintype.card F - 1)]),
        ∑ j ∈ Finset.range (n + 2),
          (-1 : ℤ) ^ j * ((n + 1).choose j : ℤ) *
            (if j * Fintype.card F ≤ t then
              ((t - j * Fintype.card F + n).choose (t - j * Fintype.card F) : ℤ)
            else 0)).toNat := by
  classical
  rw [← (codeWith_isMonomialEquivalent_code hrep).finrank_eq]
  exact finrank_code F n hk

end Dimension

/-! ### 2. Concrete ternary non-vacuity witness on $\mathrm{PG}(2, \mathbb{F}_3)$ -/

section ConcreteWitnesses

/-- Concrete ternary dimension witness on $\mathrm{PG}(2, \mathbb{F}_3)$:
the codes `code (ZMod 3) 2 k` for `k = 1, 2, 3, 4` have dimensions `3, 6, 10, 12`. -/
theorem finrank_code_zmod_three_two :
    Module.finrank (ZMod 3) (code (ZMod 3) 2 1) = 3 ∧
    Module.finrank (ZMod 3) (code (ZMod 3) 2 2) = 6 ∧
    Module.finrank (ZMod 3) (code (ZMod 3) 2 3) = 10 ∧
    Module.finrank (ZMod 3) (code (ZMod 3) 2 4) = 12 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [finrank_code (ZMod 3) 2 (by decide), ZMod.card]; decide
  · rw [finrank_code (ZMod 3) 2 (by decide), ZMod.card]; decide
  · rw [finrank_code (ZMod 3) 2 (by decide), ZMod.card]; decide
  · rw [finrank_code (ZMod 3) 2 (by decide), ZMod.card]; decide

end ConcreteWitnesses

end ProjectiveReedMuller

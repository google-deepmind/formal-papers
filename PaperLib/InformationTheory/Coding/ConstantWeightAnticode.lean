/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.Anticode
public import PaperLib.InformationTheory.Coding.PrescribedDistance
public import PaperLib.InformationTheory.Coding.WeightShell
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.Combinatorics.SetFamily.WeightedIntersection
import PaperLib.InformationTheory.Coding.WordIntersection

/-!
# Constant-Weight Anticodes, Monomial Transitivity, and Diameter Bounds

This module establishes the Delsarte–Etzion constant-weight code–anticode bound and exact
fixed-diameter anticode bounds on finite Hamming spaces `ι → α`, proved unconditionally under
standard Lean axioms:

1. **Monomial transitivity and Delsarte–Etzion constant-weight code–anticode bound**: proves
   transitivity of zero-preserving `TauCeti.hammingIsometry` on every Hamming weight shell
   (`PaperLib.InformationTheory.exists_hammingIsometry_zero_apply_eq`), and deduces by finite-group
   double counting over the monomial group:
   - `PaperLib.InformationTheory.card_mul_card_le_card_weightShell`:
     `#C * #A ≤ #(weightShell ι α k)`,
   - `PaperLib.InformationTheory.card_mul_card_le_choose_mul_pow`:
     `#C * #A ≤ n.choose k * (q - 1) ^ k`,
   - `PaperLib.InformationTheory.card_mul_card_le_of_hammingMinDist`: `Set.hammingMinDist` form.
2. **Support intersection and Ahlswede–Khachatrian diameter `(n - t)` anticode theorem**:
   - `PaperLib.InformationTheory.card_commonSupport_ge_of_isAnticode_weightShell`: lower bound
     `2 * k - d` on twice the common support size of words in a constant-weight `d`-anticode.
   - `PaperLib.InformationTheory.card_le_pow_sub_of_isAnticode` and
     `PaperLib.InformationTheory.maxAnticodeCard_sub_eq_pow`: when `t ≤ Fintype.card ι` and
     `t + 1 ≤ Fintype.card α`, any `(Fintype.card ι - t)`-anticode has size at most
     `(Fintype.card α) ^ (Fintype.card ι - t)`, hence
     `maxAnticodeCard ι α (Fintype.card ι - t) = (Fintype.card α) ^ (Fintype.card ι - t)`.
3. **Concrete `[Nontrivial]` non-vacuity check**: internal `example` verifying exact attainment of
   the constant-weight code–anticode bound and `maxAnticodeCard` equality on `Fin 3 → ZMod 3`.

## Main results

- `PaperLib.InformationTheory.exists_hammingIsometry_zero_apply_eq`,
  `PaperLib.InformationTheory.card_mul_card_le_card_weightShell`,
  `PaperLib.InformationTheory.card_mul_card_le_choose_mul_pow`,
  `PaperLib.InformationTheory.card_mul_card_le_of_hammingMinDist`: monomial transitivity and
  constant-weight code–anticode bounds.
- `PaperLib.InformationTheory.card_commonSupport_ge_of_isAnticode_weightShell`: support intersection
  lower bound for constant-weight anticodes.
- `PaperLib.InformationTheory.card_le_pow_sub_of_isAnticode`,
  `PaperLib.InformationTheory.maxAnticodeCard_sub_eq_pow`: exact `(n - t)` anticode upper bound and
  `maxAnticodeCard` evaluation.

## References

- P. Delsarte, *An algebraic approach to the association schemes of coding theory*, Philips
  Research Reports Supplements, 1973, Zbl 1075.05606.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3.
- G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland, 1997,
  doi:10.1016/s0924-6509(97)x8001-8.
- R. Ahlswede and L. H. Khachatrian, *The Diametric Theorem in Hamming Spaces—Optimal Anticodes*,
  Advances in Applied Mathematics **20** (1998), 429–449, doi:10.1006/aama.1998.0588.
* Xuan Wang, Tuvi Etzion, Denis Krotov, Minjia Shi, *Maximum Size $t$-Intersecting Families and
  Anticodes*, arXiv:2503.15116 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Function TauCeti
open _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### 1. Monomial transitivity and the Delsarte–Etzion code–anticode bound -/

section CodeAnticode

/-- Every pair of words `x, y : ι → α` of equal Hamming weight is connected by a zero-preserving
monomial Hamming isometry `(e, σ)` with `∀ i, σ i 0 = 0` and `hammingIsometry e σ x = y`. -/
theorem exists_hammingIsometry_zero_apply_eq {ι α : Type*}
    [Fintype ι] [Zero α] [DecidableEq α] {x y : ι → α}
    (hxy : hammingNorm x = hammingNorm y) :
    ∃ (e : Equiv.Perm ι) (σ : ι → Equiv.Perm α),
      (∀ i, σ i 0 = 0) ∧ hammingIsometry e σ x = y := by
  classical
  let Tx : Finset ι := Finset.univ.filter fun i : ι ↦ x i ≠ 0
  let Ty : Finset ι := Finset.univ.filter fun i : ι ↦ y i ≠ 0
  have hTcard : Tx.card = Ty.card := hxy
  have h1 : Fintype.card {i : ι // i ∈ Ty} = Fintype.card {i : ι // i ∈ Tx} := by
    simp [Fintype.card_coe, hTcard]
  have h2 : Fintype.card {i : ι // i ∉ Ty} = Fintype.card {i : ι // i ∉ Tx} := by
    simp [Fintype.card_subtype_compl, hTcard]
  let e₁ : {i : ι // i ∈ Ty} ≃ {i : ι // i ∈ Tx} := Fintype.equivOfCardEq h1
  let e₂ : {i : ι // i ∉ Ty} ≃ {i : ι // i ∉ Tx} := Fintype.equivOfCardEq h2
  let e : Equiv.Perm ι :=
    (Equiv.sumCompl (· ∈ Ty)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ Tx)))
  have he_mem : ∀ i : ι, i ∈ Ty → e i ∈ Tx := fun i hi ↦ by
    change
      (Equiv.sumCompl (· ∈ Tx)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ Ty)).symm i)) ∈ Tx
    rw [Equiv.sumCompl_symm_apply_of_pos hi]
    exact (e₁ ⟨i, hi⟩).property
  have he_notMem : ∀ i : ι, i ∉ Ty → e i ∉ Tx := fun i hi ↦ by
    change
      (Equiv.sumCompl (· ∈ Tx)) ((Equiv.sumCongr e₁ e₂) ((Equiv.sumCompl (· ∈ Ty)).symm i)) ∉ Tx
    rw [Equiv.sumCompl_symm_apply_of_neg hi]
    exact (e₂ ⟨i, hi⟩).property
  let σ : ι → Equiv.Perm α := fun i ↦ if i ∈ Ty then Equiv.swap (x (e i)) (y i) else Equiv.refl α
  refine ⟨e, σ, fun i ↦ ?_, ?_⟩
  · by_cases hi : i ∈ Ty
    · have hx0 : x (e i) ≠ 0 := (mem_filter.mp (he_mem i hi)).2
      have hy0 : y i ≠ 0 := (mem_filter.mp hi).2
      simp [σ, hi, Equiv.swap_apply_of_ne_of_ne hx0.symm hy0.symm]
    · simp [σ, hi]
  · ext i
    simp only [hammingIsometry_apply, σ]
    split_ifs with hi
    · exact Equiv.swap_apply_left (x (e i)) (y i)
    · have hxe : e i ∉ Tx := he_notMem i hi
      simp only [Tx, Ty, mem_filter, mem_univ, true_and, not_not] at hi hxe
      exact hxe.trans hi.symm

private abbrev ZeroPermGroup (ι α : Type*) [Zero α] :=
  Equiv.Perm ι × (ι → {f : Equiv.Perm α // f 0 = 0})

private def zeroPermAct {ι α : Type*} [Zero α] (γ : ZeroPermGroup ι α) :
    (ι → α) ≃ (ι → α) :=
  hammingIsometry γ.1 (fun i ↦ (γ.2 i).val)

private def zeroPermComp {ι α : Type*} [Zero α]
    (γ₂ γ₁ : ZeroPermGroup ι α) : ZeroPermGroup ι α :=
  (γ₂.1.trans γ₁.1, fun i ↦ ⟨(γ₁.2 (γ₂.1 i)).val.trans (γ₂.2 i).val, by
    simp [(γ₁.2 (γ₂.1 i)).property, (γ₂.2 i).property]⟩)

private def zeroPermInv {ι α : Type*} [Zero α]
    (γ : ZeroPermGroup ι α) : ZeroPermGroup ι α :=
  (γ.1.symm, fun i ↦ ⟨(γ.2 (γ.1.symm i)).val.symm, by
    simpa using (Equiv.symm_apply_eq _).mpr ((γ.2 (γ.1.symm i)).property.symm)⟩)

private lemma zeroPermAct_comp {ι α : Type*} [Zero α]
    (γ₂ γ₁ : ZeroPermGroup ι α) (x : ι → α) :
    zeroPermAct (zeroPermComp γ₂ γ₁) x = zeroPermAct γ₂ (zeroPermAct γ₁ x) :=
  rfl

private lemma zeroPermAct_inv {ι α : Type*} [Zero α]
    (γ : ZeroPermGroup ι α) (x : ι → α) :
    zeroPermAct (zeroPermInv γ) (zeroPermAct γ x) = x := by
  ext i
  change (γ.2 (γ.1.symm i)).val.symm ((γ.2 (γ.1.symm i)).val (x (γ.1 (γ.1.symm i)))) = x i
  simp

private lemma zeroPermComp_inv_cancel_left {ι α : Type*} [Zero α]
    (γ₀ γ : ZeroPermGroup ι α) :
    zeroPermComp (zeroPermInv γ₀) (zeroPermComp γ₀ γ) = γ := by
  ext i a
  · simp [zeroPermComp, zeroPermInv]
  · change (γ.2 (γ₀.1 (γ₀.1.symm i))).val.trans ((γ₀.2 (γ₀.1.symm i)).val.trans
      (γ₀.2 (γ₀.1.symm i)).val.symm) a = (γ.2 i).val a
    simp

private lemma zeroPermComp_cancel_inv_left {ι α : Type*} [Zero α]
    (γ₀ γ : ZeroPermGroup ι α) :
    zeroPermComp γ₀ (zeroPermComp (zeroPermInv γ₀) γ) = γ := by
  ext i a
  · simp [zeroPermComp, zeroPermInv]
  · change (γ.2 (γ₀.1.symm (γ₀.1 i))).val.trans (((γ₀.2 (γ₀.1.symm (γ₀.1 i))).val.symm).trans
      (γ₀.2 i).val) a = (γ.2 i).val a
    simp

private lemma card_fiber_zeroPermAct {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] [DecidableEq ι] {k : ℕ} {a c : ι → α}
    (ha : a ∈ weightShell ι α k) (hc : c ∈ weightShell ι α k) :
    #(weightShell ι α k) *
        #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = c) =
      Fintype.card (ZeroPermGroup ι α) := by
  have hconst : ∀ y ∈ weightShell ι α k,
      #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = y) =
      #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = c) := by
    intro y hy
    have hnorm : hammingNorm c = hammingNorm y :=
      ((mem_weightShell _ _).mp hc).trans ((mem_weightShell _ _).mp hy).symm
    obtain ⟨e, σ, hσ0, heq⟩ := exists_hammingIsometry_zero_apply_eq hnorm
    let γ₀ : ZeroPermGroup ι α := (e, fun i ↦ ⟨σ i, hσ0 i⟩)
    have hγ₀ : zeroPermAct γ₀ c = y := heq
    refine Finset.card_bij' (fun γ _ ↦ zeroPermComp (zeroPermInv γ₀) γ)
      (fun γ _ ↦ zeroPermComp γ₀ γ) ?_ ?_
      (fun γ _ ↦ zeroPermComp_cancel_inv_left γ₀ γ)
      (fun γ _ ↦ zeroPermComp_inv_cancel_left γ₀ γ)
    · intro γ hγ; rw [mem_filter] at hγ ⊢
      refine ⟨mem_univ _, ?_⟩
      rw [zeroPermAct_comp, hγ.2, ← hγ₀, zeroPermAct_inv]
    · intro γ hγ; rw [mem_filter] at hγ ⊢
      exact ⟨mem_univ _, by rw [zeroPermAct_comp, hγ.2, hγ₀]⟩
  have hpart : (Finset.univ : Finset (ZeroPermGroup ι α)) =
      (weightShell ι α k).biUnion fun y ↦
        Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = y := by
    ext γ; simp only [mem_univ, mem_biUnion, mem_filter, true_and, true_iff]
    refine ⟨zeroPermAct γ a, ?_, rfl⟩
    rw [mem_weightShell, ← (mem_weightShell _ _).mp ha]
    exact hammingNorm_hammingIsometry γ.1 (fun i ↦ (γ.2 i).val) (fun i ↦ (γ.2 i).property) a
  have hdisj : ((weightShell ι α k : Set (ι → α))).PairwiseDisjoint
      fun y ↦ Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = y := by
    intro y₁ _ y₂ _ hne; refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ hne ?_
    rw [mem_filter] at h₁ h₂; exact h₁.2.symm.trans h₂.2
  have hsum : Fintype.card (ZeroPermGroup ι α) =
      ∑ y ∈ weightShell ι α k,
        #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = y) := by
    conv_lhs => rw [← card_univ, hpart]
    exact card_biUnion (fun y₁ hy₁ y₂ hy₂ hne ↦ hdisj hy₁ hy₂ hne)
  rw [hsum, sum_congr rfl hconst, sum_const, smul_eq_mul]

/-- **Delsarte–Etzion Constant-Weight Code–Anticode Bound (Weight Shell Form)**:
if `C` and `A` are subsets of `weightShell ι α k`, every pair of distinct codewords in `C` has
Hamming distance at least `d`, and `A` is a `(d - 1)`-anticode, then
`#C * #A ≤ #(weightShell ι α k)`. -/
theorem card_mul_card_le_card_weightShell {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {k d : ℕ} {C A : Finset (ι → α)}
    (hCsub : C ⊆ weightShell ι α k) (hAsub : A ⊆ weightShell ι α k)
    (hCdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hAanti : IsAnticode A (d - 1)) :
    #C * #A ≤ #(weightShell ι α k) := by
  classical
  have hAd := isAnticode_iff.mp hAanti
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hA1 : #A ≤ 1 := Finset.card_le_one.mpr fun x hx y hy ↦
      hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero (hAd x hx y hy))
    calc #C * #A ≤ #C * 1 := Nat.mul_le_mul_left #C hA1
      _ = #C := Nat.mul_one #C
      _ ≤ #(weightShell ι α k) := Finset.card_le_card hCsub
  · -- Step 1: Every monomial translate `γ(A)` meets `C` in at most one codeword.
    have hstep_le : ∀ γ : ZeroPermGroup ι α,
        #(C ∩ A.image (zeroPermAct γ)) ≤ 1 := fun γ ↦ Finset.card_le_one.mpr fun x hx y hy ↦ by
      rw [mem_inter, mem_image] at hx hy
      obtain ⟨a₁, ha₁, rfl⟩ := hx.2; obtain ⟨a₂, ha₂, rfl⟩ := hy.2
      by_contra hne
      have hd_le := hCdist _ hx.1 _ hy.1 hne
      have ha_le : hammingDist (zeroPermAct γ a₁) (zeroPermAct γ a₂) ≤ d - 1 := by
        simpa [zeroPermAct] using hAd a₁ ha₁ a₂ ha₂
      omega
    -- Step 2: Sum `#(C ∩ γ(A))` over `γ` and double count incidence triples `(γ, c, a)`.
    have hsum_ub :
        ∑ γ : ZeroPermGroup ι α, #(C ∩ A.image (zeroPermAct γ)) ≤
          Fintype.card (ZeroPermGroup ι α) := by
      calc ∑ γ : ZeroPermGroup ι α, #(C ∩ A.image (zeroPermAct γ))
          ≤ ∑ _ : ZeroPermGroup ι α, 1 := sum_le_sum fun γ _ ↦ hstep_le γ
        _ = Fintype.card (ZeroPermGroup ι α) := by simp
    have hsum_eval :
        ∑ γ : ZeroPermGroup ι α, #(C ∩ A.image (zeroPermAct γ)) =
          ∑ c ∈ C, ∑ a ∈ A,
            #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = c) := by
      have hterm : ∀ γ : ZeroPermGroup ι α,
          #(C ∩ A.image (zeroPermAct γ)) =
            ∑ c ∈ C, ∑ a ∈ A, if zeroPermAct γ a = c then 1 else 0 := fun γ ↦ by
        rw [← Finset.filter_mem_eq_inter, Finset.card_filter]
        refine sum_congr rfl fun c _ ↦ ?_
        by_cases hc : c ∈ A.image (zeroPermAct γ)
        · simp only [eq_true hc, ↓reduceIte]
          obtain ⟨a₀, ha₀A, ha₀eq⟩ := mem_image.mp hc; symm
          rw [sum_eq_single a₀
            (fun a _ ha ↦ by
              simp [show zeroPermAct γ a ≠ c from fun h ↦
                ha ((zeroPermAct γ).injective (h.trans ha₀eq.symm))])
            (fun h ↦ absurd ha₀A h)]
          simp [ha₀eq]
        · simp only [eq_false hc, ↓reduceIte]; symm
          exact sum_eq_zero fun a ha ↦ by
            simp [show zeroPermAct γ a ≠ c from fun h ↦ hc (mem_image.mpr ⟨a, ha, h⟩)]
      simp_rw [hterm]; rw [sum_comm]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [sum_comm]; exact sum_congr rfl fun a _ ↦ by simp [sum_boole]
    have hmul_eval :
        #(weightShell ι α k) * ∑ γ : ZeroPermGroup ι α, #(C ∩ A.image (zeroPermAct γ)) =
          #C * #A * Fintype.card (ZeroPermGroup ι α) := by
      rw [hsum_eval, mul_sum]
      have hc_sum : ∀ c ∈ C,
          #(weightShell ι α k) * ∑ a ∈ A,
              #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = c) =
            #A * Fintype.card (ZeroPermGroup ι α) := fun c hc ↦ by
        rw [mul_sum]
        have ha_eq : ∀ a ∈ A,
            #(weightShell ι α k) *
                #(Finset.univ.filter fun γ : ZeroPermGroup ι α ↦ zeroPermAct γ a = c) =
              Fintype.card (ZeroPermGroup ι α) := fun a ha ↦
          card_fiber_zeroPermAct (hAsub ha) (hCsub hc)
        rw [sum_congr rfl ha_eq, sum_const, smul_eq_mul]
      rw [sum_congr rfl hc_sum, sum_const, smul_eq_mul, mul_assoc]
    -- Step 3: Cancel the positive group cardinality `Fintype.card (ZeroPermGroup ι α)`.
    have hcard_pos : 0 < Fintype.card (ZeroPermGroup ι α) :=
      Fintype.card_pos_iff.mpr ⟨(Equiv.refl ι, fun _ ↦ ⟨Equiv.refl α, rfl⟩)⟩
    have hmul_ineq :
        #C * #A * Fintype.card (ZeroPermGroup ι α) ≤
          #(weightShell ι α k) * Fintype.card (ZeroPermGroup ι α) := by
      rw [← hmul_eval]; exact Nat.mul_le_mul_left _ hsum_ub
    exact Nat.le_of_mul_le_mul_right hmul_ineq hcard_pos

/-- **Delsarte–Etzion Constant-Weight Code–Anticode Bound**:
for `C, A ⊆ weightShell ι α k`, minimum pairwise distance `d` on `C`, and `IsAnticode A (d - 1)`,
`#C * #A ≤ (Fintype.card ι).choose k * (Fintype.card α - 1) ^ k`. -/
theorem card_mul_card_le_choose_mul_pow {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {k d : ℕ} {C A : Finset (ι → α)}
    (hCsub : C ⊆ weightShell ι α k) (hAsub : A ⊆ weightShell ι α k)
    (hCdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hAanti : IsAnticode A (d - 1)) :
    #C * #A ≤ (Fintype.card ι).choose k * (Fintype.card α - 1) ^ k :=
  (card_mul_card_le_card_weightShell hCsub hAsub hCdist hAanti).trans_eq (card_weightShell ι α k)

/-- **Delsarte–Etzion Constant-Weight Code–Anticode Bound (`hammingMinDist` Form)**:
for `C, A ⊆ weightShell ι α k` and `IsAnticode A ((C : Set (ι → α)).hammingMinDist - 1)`,
`#C * #A ≤ (Fintype.card ι).choose k * (Fintype.card α - 1) ^ k`. -/
theorem card_mul_card_le_of_hammingMinDist {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {k : ℕ} {C A : Finset (ι → α)}
    (hCsub : C ⊆ weightShell ι α k) (hAsub : A ⊆ weightShell ι α k)
    (hAanti : IsAnticode A ((C : Set (ι → α)).hammingMinDist - 1)) :
    #C * #A ≤ (Fintype.card ι).choose k * (Fintype.card α - 1) ^ k :=
  card_mul_card_le_choose_mul_pow hCsub hAsub
    (fun _ hx _ hy hxy ↦ Set.hammingMinDist_le hx hy hxy) hAanti

end CodeAnticode

/-! ### 2. Constant-weight anticode supports and exact diameter `(n - t)` bound -/

section AnticodeBounds

/-- Lower bound on common-support size for pairs in a constant-weight `d`-anticode:
`2 * k ≤ d + 2 * #{i | x i ≠ 0 ∧ y i ≠ 0}`. -/
theorem card_commonSupport_ge_of_isAnticode_weightShell {ι α : Type*} [Fintype ι] [Fintype α]
    [Zero α] [DecidableEq α] {A : Finset (ι → α)} {k d : ℕ} (hAk : A ⊆ weightShell ι α k)
    (hAd : IsAnticode A d) {x y : ι → α} (hx : x ∈ A) (hy : y ∈ A) :
    2 * k ≤ d + 2 * (Finset.univ.filter fun i : ι ↦ x i ≠ 0 ∧ y i ≠ 0).card := by
  have hwx := (mem_weightShell _ _).mp (hAk hx)
  have hwy := (mem_weightShell _ _).mp (hAk hy)
  have hdec := hammingDist_add_card_commonSupport_add_nonzeroAgreeCount x y
  have hdist := isAnticode_iff.mp hAd x hx y hy
  have hle := nonzeroAgreeCount_le_card_commonSupport x y
  omega

private noncomputable def targetMismatchCount {ι α : Type*} [Fintype ι] [DecidableEq α]
    (z : α) (F : Finset (ι → α)) : ℕ :=
  ∑ x ∈ F, (Finset.univ.filter fun j : ι ↦ x j ≠ z).card

private lemma targetMismatchCount_valueCompress_lt {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] {i : ι} {b z : α} (hbz : b ≠ z) {F : Finset (ι → α)}
    (hne : valueCompress i b z F ≠ F) :
    targetMismatchCount z (valueCompress i b z F) < targetMismatchCount z F := by
  let φ : (ι → α) → ℕ := fun x ↦ (Finset.univ.filter fun j : ι ↦ x j ≠ z).card
  have hsum : targetMismatchCount z (valueCompress i b z F) = ∑ x ∈ F, φ
      (if x i = b ∧ Function.update x i z ∉ F then Function.update x i z else x) :=
    sum_valueCompress i b z F φ
  have hle : ∀ x ∈ F, φ (if x i = b ∧ Function.update x i z ∉ F then
      Function.update x i z else x) ≤ φ x := fun x _ ↦ by
    split_ifs
    · refine card_le_card fun j hj ↦ ?_
      rw [mem_filter] at hj ⊢
      by_cases hji : j = i
      · exfalso; exact hj.2 (by simp [hji])
      · simpa [Function.update_of_ne hji] using hj
    · exact le_rfl
  obtain ⟨x₀, hx₀, hxi, hupd⟩ := exists_mem_of_valueCompress_ne hne
  have hlt : φ (if x₀ i = b ∧ Function.update x₀ i z ∉ F then Function.update x₀ i z else x₀) <
      φ x₀ := by
    simp only [hxi, hupd, not_false_eq_true, and_self, ↓reduceIte]
    have hmem : i ∈ Finset.univ.filter fun j : ι ↦ x₀ j ≠ z :=
      mem_filter.mpr ⟨mem_univ i, hxi ▸ hbz⟩
    have herase : (Finset.univ.filter fun j : ι ↦ Function.update x₀ i z j ≠ z) =
        (Finset.univ.filter fun j : ι ↦ x₀ j ≠ z).erase i := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    change (Finset.univ.filter fun j : ι ↦ Function.update x₀ i z j ≠ z).card < φ x₀
    rw [herase]
    exact card_erase_lt_of_mem hmem
  rw [hsum]
  exact Finset.sum_lt_sum hle ⟨x₀, hx₀, hlt⟩

private lemma exists_compressed_anticode_to {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (z : α) (F : Finset (ι → α)) {d : ℕ} (hF : IsAnticode F d) :
    ∃ G : Finset (ι → α), #G = #F ∧ IsAnticode G d ∧
      ∀ x ∈ G, ∀ i : ι, Function.update x i z ∈ G := by
  let w := targetMismatchCount z F
  have hw : targetMismatchCount z F = w := rfl
  clear_value w
  induction w using Nat.strong_induction_on generalizing F with
  | ind w ih =>
    by_cases hcomp : ∀ (i : ι) (b : α), b ≠ z → valueCompress i b z F = F
    · refine ⟨F, rfl, hF, fun x hx i ↦ ?_⟩
      by_cases hxz : x i = z
      · rwa [Function.update_eq_self_iff.mpr hxz.symm]
      · by_contra hnot
        have hmem : Function.update x i z ∈ valueCompress i (x i) z F := by
          rw [valueCompress_def, mem_image]; exact ⟨x, hx, by simp [hnot]⟩
        rw [hcomp i (x i) hxz] at hmem; exact hnot hmem
    · push Not at hcomp
      obtain ⟨i, b, hbz, hne⟩ := hcomp
      have hlt : targetMismatchCount z (valueCompress i b z F) < w :=
        hw ▸ targetMismatchCount_valueCompress_lt hbz hne
      obtain ⟨G, hGcard, hGanti, hGcomp⟩ :=
        ih _ hlt (valueCompress i b z F) (isAnticode_valueCompress i b z hF) rfl
      exact ⟨G, hGcard.trans (card_valueCompress i b z F), hGanti, hGcomp⟩

private lemma ite_mem_of_compressed_to {ι α : Type*} [DecidableEq ι] {z : α}
    {G : Finset (ι → α)} (hcomp : ∀ x ∈ G, ∀ i : ι, Function.update x i z ∈ G)
    (S : Finset ι) {x : ι → α} (hx : x ∈ G) :
    (fun i ↦ if i ∈ S then z else x i) ∈ G := by
  induction S using Finset.induction with
  | empty => simpa using hx
  | @insert j S _hjS ih =>
    have hupd : Function.update (fun i ↦ if i ∈ S then z else x i) j z =
        fun i ↦ if i ∈ insert j S then z else x i := by
      ext i; by_cases hi : i = j <;> simp [Function.update_of_ne, hi]
    rw [← hupd]
    exact hcomp _ ih j

/-- **Ahlswede–Khachatrian Anticode Bound (Diameter `n - t`)**: for `t ≤ Fintype.card ι` and
`t + 1 ≤ Fintype.card α`, every `(Fintype.card ι - t)`-anticode `A` in `ι → α` satisfies
`#A ≤ (Fintype.card α) ^ (Fintype.card ι - t)`. -/
theorem card_le_pow_sub_of_isAnticode {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {A : Finset (ι → α)} {t : ℕ} (htn : t ≤ Fintype.card ι) (htq : t + 1 ≤ Fintype.card α)
    (hA : IsAnticode A (Fintype.card ι - t)) :
    #A ≤ Fintype.card α ^ (Fintype.card ι - t) := by
  classical
  -- Step 1: Compress `A` toward a symbol `z : α` into a closed `(n - t)`-anticode `G`.
  obtain ⟨z⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  obtain ⟨G, hGcard, hGanti, hGcomp⟩ := exists_compressed_anticode_to z A hA
  have hGd := isAnticode_iff.mp hGanti
  rw [← hGcard]
  -- Step 2: Show the `z`-support family `ℱz` of `G` is `t`-intersecting.
  let zeroSet : (ι → α) → Finset ι := fun x ↦ Finset.univ.filter fun i : ι ↦ x i = z
  let ℱz : Finset (Finset ι) := G.image zeroSet
  have hℱz_int : (ℱz : Set (Finset ι)).IsTIntersecting t := by
    intro X hX Y hY
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_coe.mp hX)
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_coe.mp hY)
    let S : Finset ι := Finset.univ.filter fun i : ι ↦ x i = y i ∧ x i ≠ z
    have hx' : (fun i ↦ if i ∈ S then z else x i) ∈ G :=
      ite_mem_of_compressed_to hGcomp S hx
    have hdiff : (Finset.univ.filter fun i : ι ↦
        (if i ∈ S then z else x i) ≠ y i) = (zeroSet x ∩ zeroSet y)ᶜ := by
      ext i
      simp only [S, zeroSet, mem_filter, mem_univ, true_and, mem_compl, mem_inter]
      by_cases hiS : x i = y i ∧ x i ≠ z
      · have hyz : y i ≠ z := hiS.1 ▸ hiS.2
        simp [hiS, hyz.symm]
      · simp only [eq_false hiS, ↓reduceIte]
        by_cases hxi : x i = z
        · by_cases hyi : y i = z
          · simp [hxi, hyi]
          · simp [hxi, hyi, Ne.symm hyi]
        · by_cases hyi : y i = z
          · simp [hxi, hyi]
          · have hxy : x i ≠ y i := fun h ↦ hiS ⟨h, hxi⟩
            simp [hxi, hyi, hxy]
    have hdist : hammingDist (fun i ↦ if i ∈ S then z else x i) y =
        Fintype.card ι - #(zeroSet x ∩ zeroSet y) := by
      rw [hammingDist, hdiff, card_compl]
    have hle := hGd _ hx' y hy
    have hinter_le : #(zeroSet x ∩ zeroSet y) ≤ Fintype.card ι := card_le_univ _
    omega
  -- Step 3: Bound each `zeroSet`-fiber by `(q - 1) ^ (n - #X)` and apply weighted `t`-intersection.
  have hpart : #G = ∑ X ∈ ℱz, #(G.filter fun x ↦ zeroSet x = X) := by
    rw [← card_biUnion]
    · congr 1; ext x; simp only [mem_biUnion, mem_filter, ℱz, mem_image]
      exact ⟨fun hx ↦ ⟨zeroSet x, ⟨x, hx, rfl⟩, hx, rfl⟩, fun ⟨_, _, hx, _⟩ ↦ hx⟩
    · intro X _ Y _ hne; exact Finset.disjoint_left.mpr fun x h₁ h₂ ↦
        hne ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
  have hfib : ∀ X ∈ ℱz, #(G.filter fun x ↦ zeroSet x = X) ≤
      (Fintype.card α - 1) ^ (Fintype.card ι - #X) := fun X _ ↦ by
    have hinj : Set.InjOn (fun x : ι → α ↦ fun i : {i : ι // i ∉ X} ↦ x i.val)
        ((G.filter fun x ↦ zeroSet x = X) : Set (ι → α)) := fun x hx y hy hxy ↦ by
      rw [mem_coe, mem_filter] at hx hy; ext i
      by_cases hi : i ∈ X
      · exact ((mem_filter.mp (hx.2.symm ▸ hi)).2).trans
          ((mem_filter.mp (hy.2.symm ▸ hi)).2).symm
      · exact congrFun hxy ⟨i, hi⟩
    let img := (G.filter fun x ↦ zeroSet x = X).image
      (fun x : ι → α ↦ fun i : {i : ι // i ∉ X} ↦ x i.val)
    have himg_sub : img ⊆ Fintype.piFinset fun _ : {i : ι // i ∉ X} ↦ Finset.univ.erase z := by
      intro f hf; obtain ⟨x, hx, rfl⟩ := mem_image.mp hf; rw [mem_filter] at hx
      rw [Fintype.mem_piFinset]; intro i
      refine mem_erase.mpr ⟨fun h0 ↦ ?_, mem_univ _⟩
      have hiX : i.val ∈ zeroSet x := mem_filter.mpr ⟨mem_univ _, h0⟩
      rw [hx.2] at hiX
      exact i.property hiX
    calc #(G.filter fun x ↦ zeroSet x = X)
        = #img := (card_image_of_injOn hinj).symm
      _ ≤ #(Fintype.piFinset fun _ : {i : ι // i ∉ X} ↦ Finset.univ.erase z) :=
          card_le_card himg_sub
      _ = (Fintype.card α - 1) ^ (Fintype.card ι - #X) := by
          rw [Fintype.card_piFinset, prod_const, card_univ, card_erase_of_mem (mem_univ _),
            card_univ, Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hpart]
  exact (sum_le_sum hfib).trans (Finset.sum_sub_pow_le_of_isTIntersecting htq hℱz_int)

/-- Exact maximum size of an `(Fintype.card ι - t)`-anticode in `ι → α`:
when `t ≤ Fintype.card ι` and `t + 1 ≤ Fintype.card α`,
`maxAnticodeCard ι α (Fintype.card ι - t) = Fintype.card α ^ (Fintype.card ι - t)`. -/
theorem maxAnticodeCard_sub_eq_pow {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {t : ℕ} (htn : t ≤ Fintype.card ι) (htq : t + 1 ≤ Fintype.card α) :
    maxAnticodeCard ι α (Fintype.card ι - t) = Fintype.card α ^ (Fintype.card ι - t) := by
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  exact le_antisymm
    (maxAnticodeCard_le_iff.mpr fun _ hA ↦ card_le_pow_sub_of_isAnticode htn htq hA)
    (pow_le_maxAnticodeCard (Nat.sub_le (Fintype.card ι) t))

end AnticodeBounds

/-! ### 3. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/- Concrete `[Nontrivial]` witness on `Fin 3 → ZMod 3`: an optimal constant-weight `(3, 3, 2)_3`
code `C` of size `3` and an optimal `(3, 2, 2)_3` anticode `A` of size `4` attaining equality
`#C * #A = 12 = #(weightShell (Fin 3) (ZMod 3) 2)` in the Delsarte–Etzion bound, together with
the exact `maxAnticodeCard (Fin 3) (ZMod 3) (3 - 2) = 3` evaluation. -/
example :
    let C : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![0, 2, 1], ![2, 0, 2]}
    let A : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 2, 0]}
    Nontrivial (Fin 3 → ZMod 3) ∧
      C ⊆ weightShell (Fin 3) (ZMod 3) 2 ∧ A ⊆ weightShell (Fin 3) (ZMod 3) 2 ∧
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y) ∧ IsAnticode A (3 - 1) ∧
      #C * #A = #(weightShell (Fin 3) (ZMod 3) 2) ∧
      maxAnticodeCard (Fin 3) (ZMod 3) (3 - 2) = 3 ^ (3 - 2) := by
  dsimp only
  let C : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![0, 2, 1], ![2, 0, 2]}
  let A : Finset (Fin 3 → ZMod 3) := {![1, 1, 0], ![1, 2, 0], ![2, 1, 0], ![2, 2, 0]}
  have hCsub : C ⊆ weightShell (Fin 3) (ZMod 3) 2 := by
    intro x hx
    rw [mem_weightShell, hammingNorm]
    simp only [C, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  have hAsub : A ⊆ weightShell (Fin 3) (ZMod 3) 2 := by
    intro x hx
    rw [mem_weightShell, hammingNorm]
    simp only [A, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide
  have hCdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 3 ≤ hammingDist x y := by
    simp only [C, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    decide
  have hAanti : IsAnticode A (3 - 1) := by
    rw [isAnticode_iff]
    simp only [A, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    decide
  have hprod : #C * #A = #(weightShell (Fin 3) (ZMod 3) 2) := by
    rw [card_weightShell]
    decide
  exact ⟨inferInstance, hCsub, hAsub, hCdist, hAanti, hprod, by
    simpa using maxAnticodeCard_sub_eq_pow (ι := Fin 3) (α := ZMod 3) (t := 2)
      (by decide) (by decide)⟩

end Witnesses

end PaperLib.InformationTheory

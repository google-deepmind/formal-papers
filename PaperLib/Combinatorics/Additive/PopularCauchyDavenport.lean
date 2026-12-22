module

public import PaperLib.Combinatorics.Additive.Kneser
public import PaperLib.Combinatorics.Additive.PollardDenseConvolution

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Popular Cauchy--Davenport Theorem in Finite Abelian Groups

This module generalizes Pollard's theorem and its iterated dense-convolution corollaries from prime
cyclic groups to arbitrary finite abelian groups, establishing the Green--Ruzsa popular
Cauchy--Davenport inequality controlled by proper subgroup cardinalities.

Given a nontrivial finite abelian group `G`, `Finset.maxProperSubgroupCard G` denotes the largest
cardinality `Nat.card H` among proper additive subgroups `H : AddSubgroup G` (`H ≠ ⊤`). For any
nonempty finite subsets `A, B : Finset G` and `1 ≤ t ≤ min #A #B`, if every proper additive
subgroup of `G` has cardinality at most `h`, then
`t * min (Fintype.card G) (#A + #B - t - h) ≤ ∑ x : G, min t (A.addConvolution B x)`.

Combining this with two-point convex splitting in `[0, 1]^G`, sorting tuple factors by
cardinality, and iterating along `s`-fold additive convolutions yields the `s`-fold popular
Cauchy--Davenport inequality and dense `s`-fold tuple convolution lower bounds for finite abelian
groups without large proper subgroups.

## Main declarations

- `Finset.maxProperSubgroupCard`, `Finset.maxProperSubgroupCard_def`,
  `Finset.natCard_le_maxProperSubgroupCard`,
  `Finset.exists_addSubgroup_natCard_eq_maxProperSubgroupCard`,
  `Finset.one_le_maxProperSubgroupCard`, `Finset.maxProperSubgroupCard_dvd_card`,
  `Finset.maxProperSubgroupCard_le_card_div_two`, `Finset.maxProperSubgroupCard_lt_card`,
  `Finset.maxProperSubgroupCard_zmod_prime`, `Finset.maxProperSubgroupCard_zmod_six`:
  proper subgroup cardinality API for finite abelian groups.
- `Finset.popularAdd_sum_min_sub_le_of_subgroup_le`,
  `Finset.popularAdd_sum_min_sub_maxSubgroup`,
  `Finset.popularAdd_sum_card_sub_le_of_subgroup_le`,
  `Finset.popularAdd_sum_card_sub_maxSubgroup`: Green--Ruzsa popular Cauchy--Davenport
  inequality in finite abelian groups.
- `Finset.popularAdd_fun_finset_of_subgroup_le`, `Finset.popularAdd_fun_finset_maxSubgroup`,
  `Finset.popularAdd_tuple_of_subgroup_le`, `Finset.popularAdd_tuple_maxSubgroup`: functional and
  `s`-fold popular Cauchy--Davenport inequalities.
- `Finset.dense_tupleAddConvolution_of_subgroup_le`,
  `Finset.dense_tupleAddConvolution_maxSubgroup`,
  `Finset.exists_dense_tupleAddConvolution_of_subgroup_le`,
  `Finset.exists_dense_tupleAddConvolution_maxSubgroup`: dense `s`-fold tuple convolution lower
  bounds for finite abelian groups without large proper subgroups.
- `Finset.exists_popularAdd_zmod6_witness`,
  `Finset.exists_dense_tupleAddConvolution_zmod7_witness`,
  `Finset.exists_dense_tupleAddConvolution_nontrivial_witness`: non-vacuity and sharpness
  witnesses.

## References

* Sam Chow, Zi Li Lim, Akshat Mudgal, *Generalised Fermat equations in dense variables over
  finite fields and rings*, arXiv:2601.00135 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Pointwise

namespace Finset

/-! ### Section 1: Proper subgroup cardinality API -/

section ProperSubgroupCard

/-- The maximum cardinality `Nat.card H` over all proper additive subgroups `H : AddSubgroup G`
(`H ≠ ⊤`) of a nontrivial finite abelian group `G`. -/
@[expose] noncomputable def maxProperSubgroupCard
    (G : Type*) [AddCommGroup G] : ℕ :=
  sSup {n : ℕ | ∃ H : AddSubgroup G, H ≠ ⊤ ∧ Nat.card H = n}

lemma maxProperSubgroupCard_def (G : Type*) [AddCommGroup G] :
    maxProperSubgroupCard G = sSup {n : ℕ | ∃ H : AddSubgroup G, H ≠ ⊤ ∧ Nat.card H = n} :=
  rfl

private lemma properSubgroupCards_nonempty (G : Type*) [AddCommGroup G] [Nontrivial G] :
    {n : ℕ | ∃ H : AddSubgroup G, H ≠ ⊤ ∧ Nat.card H = n}.Nonempty :=
  ⟨1, ⊥, bot_ne_top, AddSubgroup.card_bot⟩

private lemma properSubgroupCards_bddAbove (G : Type*) [AddCommGroup G] [Finite G] :
    BddAbove {n : ℕ | ∃ H : AddSubgroup G, H ≠ ⊤ ∧ Nat.card H = n} := by
  refine ⟨Nat.card G, ?_⟩
  rintro n ⟨H, _, rfl⟩
  exact Nat.card_le_card_of_injective (Subtype.val : H → G) Subtype.coe_injective

/-- Every proper additive subgroup `H ≠ ⊤` of a nontrivial finite abelian group `G` satisfies
`Nat.card H ≤ Finset.maxProperSubgroupCard G`. -/
theorem natCard_le_maxProperSubgroupCard {G : Type*} [AddCommGroup G] [Finite G]
    {H : AddSubgroup G} (hH : H ≠ ⊤) :
    Nat.card H ≤ maxProperSubgroupCard G := by
  rw [maxProperSubgroupCard_def]
  exact le_csSup (properSubgroupCards_bddAbove G) ⟨H, hH, rfl⟩

/-- There exists a proper additive subgroup `H ≠ ⊤` of `G` attaining
`Nat.card H = Finset.maxProperSubgroupCard G`. -/
theorem exists_addSubgroup_natCard_eq_maxProperSubgroupCard
    (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G] :
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧ Nat.card H = maxProperSubgroupCard G := by
  rw [maxProperSubgroupCard_def]
  exact Nat.sSup_mem (properSubgroupCards_nonempty G) (properSubgroupCards_bddAbove G)

/-- In a nontrivial finite abelian group `G`, `1 ≤ Finset.maxProperSubgroupCard G`. -/
theorem one_le_maxProperSubgroupCard (G : Type*) [AddCommGroup G] [Finite G] [Nontrivial G] :
    1 ≤ maxProperSubgroupCard G := by
  have h := natCard_le_maxProperSubgroupCard (G := G) (H := ⊥) bot_ne_top
  rwa [AddSubgroup.card_bot] at h

/-- `Finset.maxProperSubgroupCard G` divides `Fintype.card G`. -/
theorem maxProperSubgroupCard_dvd_card (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    maxProperSubgroupCard G ∣ Fintype.card G := by
  obtain ⟨H, _, hcard⟩ := exists_addSubgroup_natCard_eq_maxProperSubgroupCard G
  rw [← hcard, ← Nat.card_eq_fintype_card (α := G)]
  exact AddSubgroup.card_addSubgroup_dvd_card H

/-- In a nontrivial finite abelian group `G`, `Finset.maxProperSubgroupCard G ≤ Fintype.card G / 2`.
-/
theorem maxProperSubgroupCard_le_card_div_two
    (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    maxProperSubgroupCard G ≤ Fintype.card G / 2 := by
  obtain ⟨H, hH, hcard⟩ := exists_addSubgroup_natCard_eq_maxProperSubgroupCard G
  have hdvd : Nat.card H ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := G)]
    exact AddSubgroup.card_addSubgroup_dvd_card H
  obtain ⟨k, hk⟩ := hdvd
  have hlt : Nat.card H < Fintype.card G := by
    refine lt_of_le_of_ne ?_ fun heq ↦ ?_
    · have hle : Nat.card H ≤ Nat.card G := Nat.card_le_card_of_injective _ Subtype.coe_injective
      rwa [Nat.card_eq_fintype_card (α := G)] at hle
    · rw [← Nat.card_eq_fintype_card (α := G), AddSubgroup.card_eq_iff_eq_top] at heq
      exact hH heq
  have hk_ge : 2 ≤ k := by
    rcases k with _ | _ | k
    · exact absurd (by rw [mul_zero] at hk; exact hk) Fintype.card_ne_zero
    · simp at hk; omega
    · omega
  have h2 : maxProperSubgroupCard G * 2 ≤ Fintype.card G := by
    calc maxProperSubgroupCard G * 2 = Nat.card H * 2 := by rw [hcard]
      _ ≤ Nat.card H * k := Nat.mul_le_mul_left _ hk_ge
      _ = Fintype.card G := hk.symm
  exact (Nat.le_div_iff_mul_le (by decide)).mpr h2

/-- In a nontrivial finite abelian group `G`, `Finset.maxProperSubgroupCard G < Fintype.card G`. -/
theorem maxProperSubgroupCard_lt_card (G : Type*) [AddCommGroup G] [Fintype G] [Nontrivial G] :
    maxProperSubgroupCard G < Fintype.card G := by
  have h1 := maxProperSubgroupCard_le_card_div_two G
  have h2 : 0 < Fintype.card G := Fintype.card_pos
  omega

/-- For prime `p`, `Finset.maxProperSubgroupCard (ZMod p) = 1`. -/
theorem maxProperSubgroupCard_zmod_prime (p : ℕ) [Fact p.Prime] :
    maxProperSubgroupCard (ZMod p) = 1 := by
  have hp : p.Prime := Fact.out
  refine le_antisymm ?_ (one_le_maxProperSubgroupCard (ZMod p))
  obtain ⟨H, _, hcard⟩ := exists_addSubgroup_natCard_eq_maxProperSubgroupCard (ZMod p)
  have hdvd : Nat.card H ∣ p := by
    have h := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_eq_fintype_card (α := ZMod p), ZMod.card] at h
  rcases hp.eq_one_or_self_of_dvd (Nat.card H) hdvd with h1 | hp_eq
  · omega
  · exfalso
    have hlt := maxProperSubgroupCard_lt_card (ZMod p)
    rw [ZMod.card, ← hcard] at hlt
    omega

/-- In `ZMod 6`, the largest proper additive subgroup has cardinality `3`. -/
theorem maxProperSubgroupCard_zmod_six :
    ∃ (_ : Nontrivial (ZMod 6)), maxProperSubgroupCard (ZMod 6) = 3 := by
  have hnt : Nontrivial (ZMod 6) := ⟨⟨0, 1, by decide⟩⟩
  refine ⟨hnt, le_antisymm ?_ ?_⟩
  · simpa [ZMod.card] using maxProperSubgroupCard_le_card_div_two (ZMod 6)
  · let H : AddSubgroup (ZMod 6) :=
      { carrier := {x : ZMod 6 | x = 0 ∨ x = 2 ∨ x = 4}
        zero_mem' := Or.inl rfl
        add_mem' := by decide
        neg_mem' := by decide }
    have hH_ne : H ≠ ⊤ := fun htop ↦ by
      have hmem : (1 : ZMod 6) ∈ H := htop ▸ AddSubgroup.mem_top 1
      have h1 : (1 : ZMod 6) = 0 ∨ (1 : ZMod 6) = 2 ∨ (1 : ZMod 6) = 4 := hmem
      revert h1; decide
    have hcard : Nat.card H = 3 := by
      let S : Finset (ZMod 6) := {0, 2, 4}
      have hbij : H ≃ S :=
        { toFun := fun x ↦ ⟨x.val, by
            have hx : x.val = 0 ∨ x.val = 2 ∨ x.val = 4 := x.property
            rcases hx with hx | hx | hx <;> simp [S, hx]⟩
          invFun := fun x ↦ ⟨x.val, by
            have hx := x.property; simp only [S, mem_insert, mem_singleton] at hx; exact hx⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]; decide
    exact hcard ▸ natCard_le_maxProperSubgroupCard hH_ne

end ProperSubgroupCard

/-! ### Section 2: Green--Ruzsa popular Cauchy--Davenport theorem in finite abelian groups -/

section PopularCauchyDavenport

private lemma popularAdd_sum_min_sub_le_aux
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ n : ℕ, ∀ (A B : Finset G) (t h : ℕ),
      #B = n → A.Nonempty → B.Nonempty →
      (∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h) →
      1 ≤ t → t ≤ #A → t ≤ #B →
      t * min (Fintype.card G) (#A + #B - t - h) ≤
        ∑ x : G, min t (A.addConvolution B x) := by
  intro n
  refine Nat.strong_induction_on n fun n ih A B t h hBn hA hB hh ht1 htA htB ↦ ?_
  subst hBn
  by_cases hBt : #B = t
  · have hmin : ∀ x : G, min t (A.addConvolution B x) = A.addConvolution B x := fun x ↦
      min_eq_right (addConvolution_le_card_right.trans_eq hBt)
    simp_rw [hmin]
    rw [sum_addConvolution_eq_mul, hBt, mul_comm #A t]
    exact Nat.mul_le_mul_left t ((min_le_right _ _).trans (by omega))
  have hB_gt : t < #B := lt_of_le_of_ne htB (Ne.symm hBt)
  by_cases he : ∃ e : G, (B ∩ ((-e) +ᵥ A)).Nonempty ∧ #(B ∩ ((-e) +ᵥ A)) < #B
  · obtain ⟨e, hBe_ne, hBe_lt⟩ := he
    let A' : Finset G := (addDysonETransform e (A, B)).1
    let B' : Finset G := (addDysonETransform e (A, B)).2
    have hcard_sum : #A' + #B' = #A + #B := addDysonETransform.card e (A, B)
    have hA_le_A' : #A ≤ #A' := card_le_card subset_union_left
    have hA'_ne : A'.Nonempty := hA.mono subset_union_left
    by_cases htB' : t ≤ #B'
    · have hih := ih #B' hBe_lt A' B' t h rfl hA'_ne hBe_ne hh ht1 (htA.trans hA_le_A') htB'
      rw [hcard_sum] at hih
      exact hih.trans (sum_le_sum fun x _ ↦
        min_le_min_left t (addConvolution_dysonETransform_le A B e x))
    · push Not at htB'
      let r' : ℕ := #B'
      let A₁ : Finset G := A \ (e +ᵥ B)
      let B₁ : Finset G := B \ ((-e) +ᵥ A)
      have hA₀_card : #(A ∩ (e +ᵥ B)) = r' := by
        have hA₀_eq : A ∩ (e +ᵥ B) = e +ᵥ B' := by
          ext y
          simp only [B', addDysonETransform_snd, mem_inter, mem_vadd_finset, vadd_eq_add]
          constructor
          · rintro ⟨hyA, b, hbB, rfl⟩; exact ⟨b, ⟨hbB, e + b, hyA, by abel⟩, rfl⟩
          · rintro ⟨b, ⟨hbB, a', ha'A, hba⟩, rfl⟩
            exact ⟨(by rw [← hba]; abel : e + b = a') ▸ ha'A, b, hbB, rfl⟩
        rw [hA₀_eq, card_vadd_finset]
      have hA₁_card : #A₁ + r' = #A := by
        rw [← hA₀_card, add_comm]; exact card_inter_add_card_sdiff A (e +ᵥ B)
      have hB₁_card : #B₁ + r' = #B := by
        rw [show r' = #(B ∩ ((-e) +ᵥ A)) from rfl, add_comm]
        exact card_inter_add_card_sdiff B ((-e) +ᵥ A)
      have hr'_pos : 1 ≤ r' := hBe_ne.card_pos
      have hB₁_lt : #B₁ < #B := by omega
      have hih := ih #B₁ hB₁_lt A₁ B₁ (t - r') h rfl
        (card_pos.mp (by omega)) (card_pos.mp (by omega)) hh (by omega) (by omega) (by omega)
      have hA'_le_G : #A' ≤ Fintype.card G := card_le_univ A'
      have hmin_right : min (Fintype.card G) (#A₁ + #B₁ - (t - r') - h) = #A' - t - h := by
        rw [show #A₁ + #B₁ - (t - r') - h = #A' - t - h by omega]
        exact min_eq_right (by omega)
      rw [hmin_right] at hih
      have hpt : ∀ x : G,
          A'.addConvolution B' x + min (t - r') (A₁.addConvolution B₁ x) ≤
            min t (A.addConvolution B x) := fun x ↦ by
        rw [addConvolution_dysonETransform_add A B e x]
        have hle : A'.addConvolution B' x ≤ r' := addConvolution_le_card_right
        exact le_min (by omega) (Nat.add_le_add_left (min_le_right _ _) _)
      have hsum_step : #A' * r' + (t - r') * (#A' - t - h) ≤
          ∑ x : G, min t (A.addConvolution B x) := by
        calc #A' * r' + (t - r') * (#A' - t - h)
            = (∑ x : G, A'.addConvolution B' x) + (t - r') * (#A' - t - h) := by
              rw [sum_addConvolution_eq_mul]
          _ ≤ (∑ x : G, A'.addConvolution B' x) +
                ∑ x : G, min (t - r') (A₁.addConvolution B₁ x) := Nat.add_le_add_left hih _
          _ = ∑ x : G, (A'.addConvolution B' x + min (t - r') (A₁.addConvolution B₁ x)) := by
              rw [← sum_add_distrib]
          _ ≤ ∑ x : G, min t (A.addConvolution B x) := sum_le_sum fun x _ ↦ hpt x
      have halg : t * (#A + #B - t - h) ≤ #A' * r' + (t - r') * (#A' - t - h) := by
        have ht_le_A' : t ≤ #A' := htA.trans hA_le_A'
        by_cases hAth : t + h ≤ #A'
        · have h1 : (#A' : ℤ) + (r' : ℤ) = (#A : ℤ) + (#B : ℤ) := by exact_mod_cast hcard_sum
          have h2 : (#A' : ℤ) - (t : ℤ) - (h : ℤ) = ((#A' - t - h : ℕ) : ℤ) := by omega
          have h3 : (t : ℤ) - (r' : ℤ) = ((t - r' : ℕ) : ℤ) := by omega
          have h4 : (#A : ℤ) + (#B : ℤ) - (t : ℤ) - (h : ℤ) =
              ((#A + #B - t - h : ℕ) : ℤ) := by omega
          zify; rw [← h2, ← h3, ← h4, ← h1]
          nlinarith [show (0 : ℤ) ≤ (r' : ℤ) * (h : ℤ) from by positivity]
        · exact le_trans (Nat.mul_le_mul ht_le_A' (by omega)) (Nat.le_add_right _ _)
      calc t * min (Fintype.card G) (#A + #B - t - h)
          ≤ t * (#A + #B - t - h) := Nat.mul_le_mul_left t (min_le_right _ _)
        _ ≤ #A' * r' + (t - r') * (#A' - t - h) := halg
        _ ≤ ∑ x : G, min t (A.addConvolution B x) := hsum_step
  · push Not at he
    have hno : ∀ e : G, (B ∩ ((-e) +ᵥ A)).Nonempty → B ⊆ (-e) +ᵥ A := fun e hne ↦ by
      have heq : B ∩ ((-e) +ᵥ A) = B := eq_of_subset_of_card_le inter_subset_left (he e hne)
      exact heq ▸ inter_subset_right
    let H : AddSubgroup G := AddAction.stabilizer G A
    have hdiff_mem : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ - b₂ ∈ H := by
      intro b₁ hb₁ b₂ hb₂
      rw [AddAction.mem_stabilizer_finset']
      intro a ha
      let e : G := a - b₂
      have hne : (B ∩ ((-e) +ᵥ A)).Nonempty :=
        ⟨b₂, mem_inter.mpr ⟨hb₂, mem_vadd_finset.mpr ⟨a, ha, by simp only [vadd_eq_add, e]; abel⟩⟩⟩
      obtain ⟨a', ha', ha'eq⟩ := mem_vadd_finset.mp (hno e hne hb₁)
      have heq : (b₁ - b₂) +ᵥ a = a' := by
        simp only [vadd_eq_add, e] at ha'eq ⊢; rw [← ha'eq]; abel
      exact heq ▸ ha'
    by_cases hH_top : H = ⊤
    · obtain ⟨a₀, ha₀⟩ := hA
      have hA_univ : A = univ := by
        rw [eq_univ_iff_forall]
        intro x
        have hxH : x - a₀ ∈ H := hH_top ▸ AddSubgroup.mem_top _
        simpa [vadd_eq_add, sub_add_cancel] using (AddAction.mem_stabilizer_finset'.mp hxH) ha₀
      have hmin : ∀ x : G, min t (A.addConvolution B x) = t := fun x ↦ by
        rw [hA_univ, univ_addConvolution]; exact min_eq_left htB
      simp_rw [hmin, sum_const, card_univ, smul_eq_mul, mul_comm (Fintype.card G) t]
      exact Nat.mul_le_mul_left t (min_le_left _ _)
    · have hH_le : Nat.card H ≤ h := hh H hH_top
      obtain ⟨b₀, hb₀⟩ := hB
      have hB_le_H : #B ≤ Nat.card H := by
        have hinj : Function.Injective
            (fun b : B ↦ (⟨b.val - b₀, hdiff_mem b.val b.property b₀ hb₀⟩ : H)) :=
              fun b₁ b₂ h12 ↦ by
          have hval : b₁.val - b₀ = b₂.val - b₀ := congrArg (fun z : H ↦ (z : G)) h12
          exact Subtype.ext (sub_left_inj.mp hval)
        have hle := Nat.card_le_card_of_injective _ hinj
        rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
      have hB_le_h : #B ≤ h := hB_le_H.trans hH_le
      have hconv_ge : ∀ x ∈ A + B, #B ≤ A.addConvolution B x := by
        intro x hx
        obtain ⟨a₁, ha₁, b₁, hb₁, rfl⟩ := mem_add.mp hx
        rw [← card_add_eq]
        refine card_le_card_of_injOn (fun b ↦ (a₁ + (b₁ - b), b)) ?_ ?_
        · intro b hb
          simp only [mem_coe, mem_filter, mem_product]
          have ha_mem : a₁ + (b₁ - b) ∈ A := by
            have h1 := (AddAction.mem_stabilizer_finset'.mp (hdiff_mem b₁ hb₁ b hb)) ha₁
            simpa only [vadd_eq_add, add_comm] using h1
          exact ⟨⟨ha_mem, hb⟩, by abel⟩
        · intro b₁' _ b₂' _ h12
          exact congrArg Prod.snd h12
      have hsum_ge : t * #(A + B) ≤ ∑ x : G, min t (A.addConvolution B x) := by
        calc t * #(A + B) = ∑ _x ∈ A + B, t := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = ∑ x ∈ A + B, min t (A.addConvolution B x) :=
              sum_congr rfl fun x hx ↦ (min_eq_left (htB.trans (hconv_ge x hx))).symm
          _ ≤ ∑ x : G, min t (A.addConvolution B x) := sum_le_sum_of_subset (subset_univ _)
      have hA_le_sum : #A ≤ #(A + B) := by
        calc #A = #(b₀ +ᵥ A) := (card_vadd_finset b₀ A).symm
          _ ≤ #(A + B) := card_le_card fun x hx ↦ by
              obtain ⟨a, ha, rfl⟩ := mem_vadd_finset.mp hx
              exact mem_add.mpr ⟨a, ha, b₀, hb₀, add_comm _ _⟩
      calc t * min (Fintype.card G) (#A + #B - t - h)
          ≤ t * (#A + #B - t - h) := Nat.mul_le_mul_left t (min_le_right _ _)
        _ ≤ t * #A := Nat.mul_le_mul_left t (by omega)
        _ ≤ t * #(A + B) := Nat.mul_le_mul_left t hA_le_sum
        _ ≤ ∑ x : G, min t (A.addConvolution B x) := hsum_ge

/-- **Green--Ruzsa popular Cauchy--Davenport theorem** in finite abelian groups (explicit subgroup
bound form): if every proper additive subgroup of `G` has cardinality at most `h`, then for
nonempty `A, B : Finset G` and `1 ≤ t ≤ min #A #B`,
`t * min (Fintype.card G) (#A + #B - t - h) ≤ ∑ x : G, min t (A.addConvolution B x)`. -/
theorem popularAdd_sum_min_sub_le_of_subgroup_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {t h : ℕ}
    (hh : ∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h)
    (ht1 : 1 ≤ t) (htA : t ≤ #A) (htB : t ≤ #B) :
    t * min (Fintype.card G) (#A + #B - t - h) ≤
      ∑ x : G, min t (A.addConvolution B x) :=
  popularAdd_sum_min_sub_le_aux #B A B t h rfl hA hB hh ht1 htA htB

/-- **Green--Ruzsa popular Cauchy--Davenport theorem** in nontrivial finite abelian groups
(capped-sum form using `Finset.maxProperSubgroupCard G`). -/
theorem popularAdd_sum_min_sub_maxSubgroup
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {t : ℕ}
    (ht1 : 1 ≤ t) (htA : t ≤ #A) (htB : t ≤ #B) :
    t * min (Fintype.card G) (#A + #B - t - maxProperSubgroupCard G) ≤
      ∑ x : G, min t (A.addConvolution B x) :=
  popularAdd_sum_min_sub_le_of_subgroup_le hA hB
    (fun _ hH ↦ natCard_le_maxProperSubgroupCard hH) ht1 htA htB

/-- **Green--Ruzsa popular Cauchy--Davenport theorem** (popular-sumset form with explicit
proper-subgroup bound). -/
theorem popularAdd_sum_card_sub_le_of_subgroup_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {t h : ℕ}
    (hh : ∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h)
    (ht1 : 1 ≤ t) (htA : t ≤ #A) (htB : t ≤ #B) :
    t * min (Fintype.card G) (#A + #B - t - h) ≤
      ∑ i ∈ Icc 1 t, #(A.popularAdd B i) := by
  rw [sum_card_popularAdd_univ]
  exact popularAdd_sum_min_sub_le_of_subgroup_le hA hB hh ht1 htA htB

/-- **Green--Ruzsa popular Cauchy--Davenport theorem** (popular-sumset form using
`Finset.maxProperSubgroupCard G`). -/
theorem popularAdd_sum_card_sub_maxSubgroup
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {t : ℕ}
    (ht1 : 1 ≤ t) (htA : t ≤ #A) (htB : t ≤ #B) :
    t * min (Fintype.card G) (#A + #B - t - maxProperSubgroupCard G) ≤
      ∑ i ∈ Icc 1 t, #(A.popularAdd B i) := by
  rw [sum_card_popularAdd_univ]
  exact popularAdd_sum_min_sub_maxSubgroup hA hB ht1 htA htB

end PopularCauchyDavenport

/-! ### Section 3: Functional popular Cauchy--Davenport in finite abelian groups -/

section FunctionalPopular

private lemma concave_min_convex_comb {r θ u v : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (1 - θ) * min r u + θ * min r v ≤ min r ((1 - θ) * u + θ * v) := by
  refine le_min ?_ ?_
  · linarith [mul_le_mul_of_nonneg_left (min_le_left r u) (sub_nonneg.mpr hθ1),
      mul_le_mul_of_nonneg_left (min_le_left r v) hθ0]
  · linarith [mul_le_mul_of_nonneg_left (min_le_right r u) (sub_nonneg.mpr hθ1),
      mul_le_mul_of_nonneg_left (min_le_right r v) hθ0]

private lemma sum_indicator_sub_eq_addConvolution {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    (∑ b ∈ B, if x - b ∈ A then (1 : ℝ) else 0) = (A.addConvolution B x : ℝ) := by
  rw [sum_boole, ← card_add_eq]
  congr 1
  exact card_nbij' (fun b ↦ (x - b, b)) Prod.snd
    (fun b hb ↦ by
      rw [mem_coe, mem_filter] at hb; rw [mem_coe, mem_filter, mem_product]
      exact ⟨⟨hb.2, hb.1⟩, sub_add_cancel x b⟩)
    (fun ab hab ↦ by
      rw [mem_coe, mem_filter, mem_product] at hab; rw [mem_coe, mem_filter]
      exact ⟨hab.1.2, (sub_eq_of_eq_add hab.2.symm) ▸ hab.1.1⟩)
    (fun _ _ ↦ rfl)
    (fun ab hab ↦ by
      rw [mem_coe, mem_filter] at hab
      exact Prod.ext (sub_eq_of_eq_add hab.2.symm) rfl)

private lemma sum_indicator_mem_sub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A B : Finset G) (x : G) :
    (∑ y ∈ A, if x - y ∈ B then (1 : ℝ) else 0) = (A.addConvolution B x : ℝ) := by
  have hcomm : ∑ y ∈ A, (if x - y ∈ B then (1 : ℝ) else 0) =
      ∑ b ∈ B, if x - b ∈ A then (1 : ℝ) else 0 := by
    have h1 : ∀ y : G, (if x - y ∈ B then (1 : ℝ) else 0) =
        ∑ b ∈ B, if x - y = b then (1 : ℝ) else 0 := fun y ↦ by simp [eq_comm]
    simp_rw [h1]; rw [sum_comm]
    refine sum_congr rfl fun b _ ↦ ?_
    have hxy : ∀ y : G, (x - y = b ↔ y = x - b) := fun y ↦
      ⟨fun h ↦ by rw [← h]; abel, fun h ↦ by rw [h]; abel⟩
    simp_rw [hxy, sum_ite_eq']
  rw [hcomm, sum_indicator_sub_eq_addConvolution]

private noncomputable def fracSet {G : Type*} [Fintype G] (g : G → ℝ) : Finset G := by
  classical
  exact univ.filter fun x ↦ 0 < g x ∧ g x < 1

private lemma indicator_of_fracSet_empty {G : Type*} [Fintype G] [DecidableEq G] {g : G → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hm : #(fracSet g) = 0) :
    ∃ A : Finset G, (∀ x, g x = if x ∈ A then (1 : ℝ) else 0) := by
  classical
  refine ⟨univ.filter fun x ↦ g x = 1, fun x ↦ ?_⟩
  have hnot : x ∉ fracSet g := by rw [card_eq_zero.mp hm]; exact notMem_empty x
  simp only [fracSet, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hnot
  by_cases h1 : g x = 1
  · simp [h1]
  · have h0 : g x = 0 := by
      rcases hnot with hle | hge
      · linarith [hg0 x]
      · exact absurd (le_antisymm (hg1 x) hge) h1
    simp [h0]

private lemma comb_of_fracSet_singleton {G : Type*} [Fintype G] [DecidableEq G] {g : G → ℝ}
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1) (hm : #(fracSet g) = 1) :
    ∃ (x₀ : G) (A A' : Finset G),
      0 < g x₀ ∧ g x₀ < 1 ∧ x₀ ∉ A ∧ A' = insert x₀ A ∧ #A' = #A + 1 ∧
      ∀ x, g x = (1 - g x₀) * (if x ∈ A then (1 : ℝ) else 0) +
        g x₀ * (if x ∈ A' then (1 : ℝ) else 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := card_eq_one.mp hm
  have hx₀_bounds : 0 < g x₀ ∧ g x₀ < 1 :=
    (mem_filter.mp (hx₀ ▸ mem_singleton_self x₀ : x₀ ∈ fracSet g)).2
  let A : Finset G := univ.filter fun x ↦ g x = 1
  have hx₀_notA : x₀ ∉ A := by
    simp only [A, mem_filter, mem_univ, true_and]; linarith [hx₀_bounds.2]
  let A' : Finset G := insert x₀ A
  refine ⟨x₀, A, A', hx₀_bounds.1, hx₀_bounds.2, hx₀_notA, rfl,
    card_insert_of_notMem hx₀_notA, fun x ↦ ?_⟩
  by_cases hxx₀ : x = x₀
  · subst hxx₀; simp [A', hx₀_notA]
  · have hnot : x ∉ fracSet g := by rw [hx₀, mem_singleton]; exact hxx₀
    simp only [fracSet, mem_filter, mem_univ, true_and, not_and_or, not_lt] at hnot
    by_cases h1 : g x = 1
    · have hxA : x ∈ A := mem_filter.mpr ⟨mem_univ x, h1⟩
      simp only [hxA, mem_insert_of_mem hxA, ↓reduceIte, h1, A']; ring
    · have hx0 : g x = 0 := by
        rcases hnot with hle | hge
        · linarith [hg0 x]
        · exact absurd (le_antisymm (hg1 x) hge) h1
      have hxA : x ∉ A := by simp [A, h1]
      have hxA' : x ∉ A' := by simp [A', hxx₀, hxA]
      simp [hxA, hxA', hx0]

private lemma sum_two_point_split_eq {G : Type*} [Fintype G] [DecidableEq G] (h g : G → ℝ)
    {u v : G} (huv : u ≠ v) (t : ℝ)
    (hh : h = fun x ↦ if x = u then g u + t else if x = v then g v - t else g x) :
    ∑ x : G, h x = ∑ x : G, g x := by
  subst hh
  have hdiff : ∑ x : G,
      ((if x = u then g u + t else if x = v then g v - t else g x) - g x) = 0 := by
    have hsupp : ∀ x : G, x ∉ ({u, v} : Finset G) →
        (if x = u then g u + t else if x = v then g v - t else g x) - g x = 0 := fun x hx ↦ by
      simp only [mem_insert, mem_singleton, not_or] at hx; simp [hx.1, hx.2]
    rw [← sum_subset (subset_univ {u, v}) (fun x _ hx ↦ hsupp x hx), sum_pair huv]
    simp only [↓reduceIte, huv.symm]; ring
  linarith [sum_sub_distrib (s := univ)
    (fun x ↦ if x = u then g u + t else if x = v then g v - t else g x) g]

private lemma two_point_convex_comb {G : Type*} [DecidableEq G] (g : G → ℝ) (u v : G)
    (t₁ t₂ : ℝ) (hsum_pos : 0 < t₁ + t₂) :
    let θ := t₁ / (t₁ + t₂)
    ∀ x : G,
      g x = (1 - θ) * (if x = u then g u + t₁ else if x = v then g v - t₁ else g x) +
        θ * (if x = u then g u - t₂ else if x = v then g v + t₂ else g x) := by
  intro θ x
  have h1θ : 1 - θ = t₂ / (t₁ + t₂) := by dsimp [θ]; field_simp [hsum_pos.ne']; ring
  rw [h1θ]; dsimp [θ]
  by_cases hxu : x = u
  · subst hxu; simp only [↓reduceIte]; field_simp [hsum_pos.ne']; ring
  · by_cases hxv : x = v
    · subst hxv; simp only [hxu, ↓reduceIte]; field_simp [hsum_pos.ne']; ring
    · simp only [hxu, hxv, ↓reduceIte]; field_simp [hsum_pos.ne']; ring

private lemma fracSet_lt_of_two_point_split {G : Type*} [Fintype G] [DecidableEq G]
    (g : G → ℝ) (u v : G) (huv : u ≠ v)
    (hu0 : 0 < g u) (hu1 : g u < 1) (hv0 : 0 < g v) (hv1 : g v < 1) :
    let t₁ := min (1 - g u) (g v)
    let t₂ := min (g u) (1 - g v)
    #(fracSet fun x ↦ if x = u then g u + t₁ else if x = v then g v - t₁ else g x) <
        #(fracSet g) ∧
      #(fracSet fun x ↦ if x = u then g u - t₂ else if x = v then g v + t₂ else g x) <
        #(fracSet g) := by
  classical
  intro t₁ t₂
  have hu : u ∈ fracSet g := mem_filter.mpr ⟨mem_univ u, hu0, hu1⟩
  have hv : v ∈ fracSet g := mem_filter.mpr ⟨mem_univ v, hv0, hv1⟩
  constructor <;> refine card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · by_cases hxu : x = u
    · exact hxu ▸ hu
    · by_cases hxv : x = v
      · exact hxv ▸ hv
      · simpa [fracSet, hxu, hxv] using hx
  · rcases min_cases (1 - g u) (g v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hu₁ := hsub hu
      simp only [fracSet, mem_filter, mem_univ, true_and, ↓reduceIte, t₁, hmin] at hu₁
      linarith [hu₁.2]
    · have hv₁ := hsub hv
      simp only [fracSet, mem_filter, mem_univ, true_and, huv.symm, ↓reduceIte, t₁, hmin] at hv₁
      linarith [hv₁.1]
  · by_cases hxu : x = u
    · exact hxu ▸ hu
    · by_cases hxv : x = v
      · exact hxv ▸ hv
      · simpa [fracSet, hxu, hxv] using hx
  · rcases min_cases (g u) (1 - g v) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · have hu₂ := hsub hu
      simp only [fracSet, mem_filter, mem_univ, true_and, ↓reduceIte, t₂, hmin] at hu₂
      linarith [hu₂.1]
    · have hv₂ := hsub hv
      simp only [fracSet, mem_filter, mem_univ, true_and, huv.symm, ↓reduceIte, t₂, hmin] at hv₂
      linarith [hv₂.2]

private lemma two_point_split_bounds {G : Type*} [DecidableEq G] (g : G → ℝ)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    {u v : G} (hu0 : 0 < g u) (hu1 : g u < 1) (hv0 : 0 < g v) (hv1 : g v < 1) :
    let t₁ := min (1 - g u) (g v)
    let t₂ := min (g u) (1 - g v)
    (0 < t₁ ∧ 0 < t₂) ∧
      (∀ x, 0 ≤ if x = u then g u + t₁ else if x = v then g v - t₁ else g x) ∧
      (∀ x, (if x = u then g u + t₁ else if x = v then g v - t₁ else g x) ≤ 1) ∧
      (∀ x, 0 ≤ if x = u then g u - t₂ else if x = v then g v + t₂ else g x) ∧
      (∀ x, (if x = u then g u - t₂ else if x = v then g v + t₂ else g x) ≤ 1) := by
  intro t₁ t₂
  have ht₁0 : 0 ≤ t₁ := le_min (sub_nonneg.mpr hu1.le) hv0.le
  have ht₂0 : 0 ≤ t₂ := le_min hu0.le (sub_nonneg.mpr hv1.le)
  refine ⟨⟨lt_min (by linarith) hv0, lt_min hu0 (by linarith)⟩, ?_, ?_, ?_, ?_⟩
  · intro x; split_ifs <;> linarith [hg0 x, min_le_right (1 - g u) (g v)]
  · intro x; split_ifs <;> linarith [hg1 x, min_le_left (1 - g u) (g v)]
  · intro x; split_ifs <;> linarith [hg0 x, min_le_left (g u) (1 - g v)]
  · intro x; split_ifs <;> linarith [hg1 x, min_le_right (g u) (1 - g v)]

private lemma popularAdd_concave_induction {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (k : G → ℝ) {r : ℝ} (L : ℝ → ℝ)
    (h0 : ∀ (A : Finset G), r ≤ (#A : ℝ) →
      L (#A : ℝ) ≤ ∑ x : G, min r (∑ y ∈ A, k (x - y)))
    (h1 : ∀ (x₀ : G) (A A' : Finset G) (θ : ℝ),
      0 < θ → θ < 1 → x₀ ∉ A → A' = insert x₀ A → r ≤ (#A : ℝ) + θ →
      L ((#A : ℝ) + θ) ≤
        ∑ x : G, min r ((1 - θ) * (∑ y ∈ A, k (x - y)) + θ * (∑ y ∈ A', k (x - y))))
    {g : G → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hrg : r ≤ ∑ x : G, g x) :
    L (∑ x : G, g x) ≤ ∑ x : G, min r (∑ y : G, k (x - y) * g y) := by
  have hmain : ∀ m : ℕ, ∀ h : G → ℝ,
      #(fracSet h) = m → (∀ x, 0 ≤ h x) → (∀ x, h x ≤ 1) →
      r ≤ ∑ x : G, h x →
      L (∑ x : G, h x) ≤ ∑ x : G, min r (∑ y : G, k (x - y) * h y) := by
    intro m
    refine Nat.strong_induction_on m fun m ih h hm hh0 hh1 hrh ↦ ?_
    rcases m with _ | m'
    · obtain ⟨A, hA⟩ := indicator_of_fracSet_empty hh0 hh1 hm
      have hsum_h : ∑ x : G, h x = (#A : ℝ) := by simp [hA]
      have hconv : ∀ x : G, (∑ y : G, k (x - y) * h y) = ∑ y ∈ A, k (x - y) := fun x ↦ by
        simp_rw [hA, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter]
      simp_rw [hconv, hsum_h]
      exact h0 A (hsum_h ▸ hrh)
    · rcases m' with _ | m''
      · obtain ⟨x₀, A, A', hx₀0, hx₀1, hx₀A, hA'eq, hA'_card, hh_comb⟩ :=
          comb_of_fracSet_singleton hh0 hh1 hm
        set θ : ℝ := h x₀
        have hsum_h : ∑ x : G, h x = (#A : ℝ) + θ := by
          simp_rw [hh_comb, sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter, sum_const,
            nsmul_eq_mul, mul_one, hA'_card]
          push_cast; ring
        have hconv : ∀ x : G, (∑ y : G, k (x - y) * h y) =
            (1 - θ) * (∑ y ∈ A, k (x - y)) + θ * (∑ y ∈ A', k (x - y)) := fun x ↦ by
          have hterm : ∀ y : G, k (x - y) * h y =
              (1 - θ) * (if y ∈ A then k (x - y) else 0) +
                θ * (if y ∈ A' then k (x - y) else 0) := fun y ↦ by
            rw [hh_comb y]; split_ifs <;> ring
          simp_rw [hterm, sum_add_distrib, ← mul_sum, sum_ite_mem, univ_inter]
        simp_rw [hconv, hsum_h]
        exact h1 x₀ A A' θ hx₀0 hx₀1 hx₀A hA'eq (hsum_h ▸ hrh)
      · obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < #(fracSet h))
        have hu' : 0 < h u ∧ h u < 1 := (mem_filter.mp hu).2
        have hv' : 0 < h v ∧ h v < 1 := (mem_filter.mp hv).2
        set t₁ := min (1 - h u) (h v); set t₂ := min (h u) (1 - h v)
        obtain ⟨⟨ht₁, ht₂⟩, hh₁0, hh₁1, hh₂0, hh₂1⟩ :=
          two_point_split_bounds h hh0 hh1 hu'.1 hu'.2 hv'.1 hv'.2
        let h₁ : G → ℝ := fun x ↦ if x = u then h u + t₁ else if x = v then h v - t₁ else h x
        let h₂ : G → ℝ := fun x ↦ if x = u then h u - t₂ else if x = v then h v + t₂ else h x
        have hsum₁ : ∑ x : G, h₁ x = ∑ x : G, h x := sum_two_point_split_eq h₁ h huv t₁ rfl
        have hsum₂ : ∑ x : G, h₂ x = ∑ x : G, h x :=
          sum_two_point_split_eq h₂ h huv (-t₂) (by ext x; simp [h₂, sub_eq_add_neg])
        have hfrac := fracSet_lt_of_two_point_split h u v huv hu'.1 hu'.2 hv'.1 hv'.2
        rw [hm] at hfrac
        have hih₁ := ih #(fracSet h₁) hfrac.1 h₁ rfl hh₁0 hh₁1 (hsum₁.symm ▸ hrh)
        have hih₂ := ih #(fracSet h₂) hfrac.2 h₂ rfl hh₂0 hh₂1 (hsum₂.symm ▸ hrh)
        rw [hsum₁] at hih₁; rw [hsum₂] at hih₂
        set θ := t₁ / (t₁ + t₂)
        have hsum_pos : 0 < t₁ + t₂ := by linarith
        have hθ0 : 0 ≤ θ := by positivity
        have hθ1 : θ ≤ 1 := by rw [div_le_one hsum_pos]; linarith
        have hcomb := two_point_convex_comb h u v t₁ t₂ hsum_pos
        have hconv : ∀ x : G, ∑ y : G, k (x - y) * h y =
            (1 - θ) * (∑ y : G, k (x - y) * h₁ y) +
              θ * (∑ y : G, k (x - y) * h₂ y) := fun x ↦ by
          have hterm : ∀ y : G, k (x - y) * h y =
              (1 - θ) * (k (x - y) * h₁ y) + θ * (k (x - y) * h₂ y) := fun y ↦ by
            rw [hcomb y]; ring
          simp_rw [hterm, sum_add_distrib, ← mul_sum]
        calc L (∑ x : G, h x)
            = (1 - θ) * L (∑ x : G, h x) + θ * L (∑ x : G, h x) := by ring
          _ ≤ (1 - θ) * (∑ x : G, min r (∑ y : G, k (x - y) * h₁ y)) +
              θ * (∑ x : G, min r (∑ y : G, k (x - y) * h₂ y)) := by
              have := sub_nonneg.mpr hθ1; gcongr
          _ = ∑ x : G, ((1 - θ) * min r (∑ y : G, k (x - y) * h₁ y) +
                θ * min r (∑ y : G, k (x - y) * h₂ y)) := by
              rw [mul_sum, mul_sum, ← sum_add_distrib]
          _ ≤ ∑ x : G, min r (∑ y : G, k (x - y) * h y) :=
              sum_le_sum fun x _ ↦ by rw [hconv x]; exact concave_min_convex_comb hθ0 hθ1
  exact hmain #(fracSet g) g rfl hg0 hg1 hrg

private lemma sub_le_cast_sub (m n : ℕ) : (m : ℝ) - (n : ℝ) ≤ ((m - n : ℕ) : ℝ) := by
  by_cases h : n ≤ m
  · rw [Nat.cast_sub h]
  · push Not at h
    rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    linarith [show (m : ℝ) < (n : ℝ) from by exact_mod_cast h]

private lemma popularAdd_sum_min_real_cast {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) {r h : ℕ}
    (hh : ∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h) (hr1 : 1 ≤ r) (hrA : r ≤ #A)
    (hrB : r ≤ #B) :
    (r : ℝ) * min (Fintype.card G : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ)) ≤
      ∑ x : G, min (r : ℝ) (A.addConvolution B x : ℝ) := by
  have hpoll : ((r * min (Fintype.card G) (#A + #B - r - h) : ℕ) : ℝ) ≤
      ((∑ x : G, min r (A.addConvolution B x) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (popularAdd_sum_min_sub_le_of_subgroup_le hA hB hh hr1 hrA hrB)
  simp only [Nat.cast_mul, Nat.cast_min, Nat.cast_sum] at hpoll
  have hsub : (#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ) ≤ ((#A + #B - r - h : ℕ) : ℝ) := by
    have h1 := sub_le_cast_sub (#A + #B) (r + h)
    have h2 : (#A + #B - r - h : ℕ) = #A + #B - (r + h) := by omega
    push_cast at h1; rw [h2]; linarith
  calc (r : ℝ) * min (Fintype.card G : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ))
      ≤ (r : ℝ) * min (Fintype.card G : ℝ) ((#A + #B - r - h : ℕ) : ℝ) := by gcongr
    _ ≤ ∑ x : G, min (r : ℝ) (A.addConvolution B x : ℝ) := hpoll

/-- **Functional popular Cauchy--Davenport inequality** in finite abelian groups (explicit
proper-subgroup bound form) for a `[0, 1]`-valued weight `f : G → ℝ` convolved with `B : Finset G`.
-/
theorem popularAdd_fun_finset_of_subgroup_le
    {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {B : Finset G} {r h : ℕ}
    (hh : ∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h)
    (hr1 : 1 ≤ r) (hrf : (r : ℝ) ≤ ∑ x : G, f x) (hrB : r ≤ #B) :
    (r : ℝ) * min (Fintype.card G : ℝ) ((∑ x : G, f x) + (#B : ℝ) - (r : ℝ) - (h : ℝ)) ≤
      ∑ x : G, min (r : ℝ) (∑ b ∈ B, f (x - b)) := by
  classical
  have hB_ne : B.Nonempty := card_pos.mp (lt_of_lt_of_le hr1 hrB)
  let k : G → ℝ := fun z ↦ if z ∈ B then 1 else 0
  have hconv_k : ∀ x : G, ∑ b ∈ B, f (x - b) = ∑ y : G, k (x - y) * f y := fun x ↦ by
    have hbij : ∑ y : G, k (x - y) * f y = ∑ b : G, k b * f (x - b) :=
      Fintype.sum_equiv (Equiv.subLeft x) _ _ fun b ↦ by simp [Equiv.subLeft]
    rw [hbij]; simp only [k, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter]
  simp_rw [hconv_k]
  refine popularAdd_concave_induction k
    (fun S ↦ (r : ℝ) * min (Fintype.card G : ℝ) (S + (#B : ℝ) - (r : ℝ) - (h : ℝ)))
    ?_ ?_ hf0 hf1 hrf
  · intro A hrA'
    have hrA : r ≤ #A := by exact_mod_cast hrA'
    dsimp only [k]; simp_rw [sum_indicator_mem_sub A B]
    exact popularAdd_sum_min_real_cast (card_pos.mp (lt_of_lt_of_le hr1 hrA)) hB_ne hh hr1 hrA hrB
  · intro x₀ A A' θ hθ0 hθ1 hx₀A hA'eq _
    have hrA : r ≤ #A := by
      have : (r : ℝ) < (#A : ℝ) + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
    have hA_ne : A.Nonempty := card_pos.mp (lt_of_lt_of_le hr1 hrA)
    have hA'_ne : A'.Nonempty := by rw [hA'eq]; exact insert_nonempty x₀ A
    have hA'_card : #A' = #A + 1 := by rw [hA'eq, card_insert_of_notMem hx₀A]
    have hrA' : r ≤ #A' := by omega
    dsimp only [k]; simp_rw [sum_indicator_mem_sub _ B]
    have hpollA := popularAdd_sum_min_real_cast hA_ne hB_ne hh hr1 hrA hrB
    have hpollA' := popularAdd_sum_min_real_cast hA'_ne hB_ne hh hr1 hrA' hrB
    rw [hA'_card, Nat.cast_add, Nat.cast_one] at hpollA'
    have hmin_exact : min (Fintype.card G : ℝ) ((#A : ℝ) + θ + (#B : ℝ) - (r : ℝ) - (h : ℝ)) =
        (1 - θ) * min (Fintype.card G : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ)) +
          θ * min (Fintype.card G : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ) - (h : ℝ)) := by
      by_cases hlt : (#A : ℤ) + (#B : ℤ) - (r : ℤ) - (h : ℤ) < (Fintype.card G : ℤ)
      · have hle1 : (#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ) ≤ (Fintype.card G : ℝ) := by
          have : ((#A : ℤ) + (#B : ℤ) - (r : ℤ) - (h : ℤ) : ℝ) ≤ (Fintype.card G : ℝ) := by
            exact_mod_cast hlt.le
          push_cast at this; linarith
        have hle2 : (#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ) - (h : ℝ) ≤ (Fintype.card G : ℝ) := by
          have hzi : (#A : ℤ) + (#B : ℤ) - (r : ℤ) - (h : ℤ) + 1 ≤ (Fintype.card G : ℤ) := by
            omega
          have : ((#A : ℤ) + (#B : ℤ) - (r : ℤ) - (h : ℤ) + 1 : ℝ) ≤ (Fintype.card G : ℝ) := by
            exact_mod_cast hzi
          push_cast at this; linarith
        rw [min_eq_right (by linarith), min_eq_right hle1, min_eq_right hle2]; ring
      · push Not at hlt
        have hge1 : (Fintype.card G : ℝ) ≤ (#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ) := by
          have : ((Fintype.card G : ℤ) : ℝ) ≤ ((#A : ℤ) + (#B : ℤ) - (r : ℤ) - (h : ℤ) : ℝ) := by
            exact_mod_cast hlt
          push_cast at this; linarith
        rw [min_eq_left (by linarith), min_eq_left hge1, min_eq_left (by linarith)]; ring
    rw [hmin_exact]
    calc (r : ℝ) * ((1 - θ) * min (Fintype.card G : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ)) +
          θ * min (Fintype.card G : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ) - (h : ℝ)))
        = (1 - θ) * ((r : ℝ) *
            min (Fintype.card G : ℝ) ((#A : ℝ) + (#B : ℝ) - (r : ℝ) - (h : ℝ))) +
          θ * ((r : ℝ) *
            min (Fintype.card G : ℝ) ((#A : ℝ) + 1 + (#B : ℝ) - (r : ℝ) - (h : ℝ))) := by ring
      _ ≤ (1 - θ) * (∑ x : G, min (r : ℝ) (A.addConvolution B x : ℝ)) +
          θ * (∑ x : G, min (r : ℝ) (A'.addConvolution B x : ℝ)) := by
          have := sub_nonneg.mpr hθ1.le; gcongr
      _ = ∑ x : G, ((1 - θ) * min (r : ℝ) (A.addConvolution B x : ℝ) +
            θ * min (r : ℝ) (A'.addConvolution B x : ℝ)) := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
      _ ≤ ∑ x : G, min (r : ℝ) ((1 - θ) * (A.addConvolution B x : ℝ) +
            θ * (A'.addConvolution B x : ℝ)) :=
          sum_le_sum fun x _ ↦ concave_min_convex_comb hθ0.le hθ1.le

/-- **Functional popular Cauchy--Davenport inequality** in nontrivial finite abelian groups using
`Finset.maxProperSubgroupCard G`. -/
theorem popularAdd_fun_finset_maxSubgroup
    {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {B : Finset G} {r : ℕ}
    (hr1 : 1 ≤ r) (hrf : (r : ℝ) ≤ ∑ x : G, f x) (hrB : r ≤ #B) :
    (r : ℝ) * min (Fintype.card G : ℝ)
        ((∑ x : G, f x) + (#B : ℝ) - (r : ℝ) - (maxProperSubgroupCard G : ℝ)) ≤
      ∑ x : G, min (r : ℝ) (∑ b ∈ B, f (x - b)) :=
  popularAdd_fun_finset_of_subgroup_le hf0 hf1
    (fun _ hH ↦ natCard_le_maxProperSubgroupCard hH) hr1 hrf hrB

end FunctionalPopular

/-! ### Section 4: `s`-fold popular Cauchy--Davenport inequality -/

section TuplePopular

private lemma tupleAddConvolution_perm {G : Type*} [AddCommGroup G] [DecidableEq G]
    {s : ℕ} (B : Fin s → Finset G) (σ : Equiv.Perm (Fin s)) (x : G) :
    tupleAddConvolution (B ∘ σ) x = tupleAddConvolution B x := by
  simp only [tupleAddConvolution_def]
  refine card_nbij' (fun v i ↦ v (σ.symm i)) (fun w i ↦ w (σ i)) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [mem_coe, mem_filter, Fintype.mem_piFinset, Function.comp_apply] at hv ⊢
    exact ⟨fun i ↦ by simpa using hv.1 (σ.symm i), (Equiv.sum_comp σ.symm v).symm ▸ hv.2⟩
  · intro w hw
    simp only [mem_coe, mem_filter, Fintype.mem_piFinset, Function.comp_apply] at hw ⊢
    exact ⟨fun i ↦ hw.1 (σ i), (Equiv.sum_comp σ w).symm ▸ hw.2⟩
  · intro _ _; ext i; simp
  · intro _ _; ext i; simp

private lemma tupleAddConvolution_le_prod_init {G : Type*} [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (B : Fin (k + 1) → Finset G) (x : G) :
    tupleAddConvolution B x ≤ ∏ i : Fin k, #(B i.castSucc) := by
  rw [tupleAddConvolution_def]
  calc #((Fintype.piFinset B).filter fun v ↦ ∑ i, v i = x)
      ≤ #(Fintype.piFinset (Fin.init B)) := by
        refine card_le_card_of_injOn Fin.init ?_ ?_
        · intro v hv
          simp only [mem_coe, mem_filter, Fintype.mem_piFinset] at hv ⊢
          exact fun i ↦ hv.1 i.castSucc
        · intro v₁ hv₁ v₂ hv₂ hinit
          simp only [mem_coe, mem_filter] at hv₁ hv₂
          have hlast : v₁ (Fin.last k) = v₂ (Fin.last k) := by
            have h1 := hv₁.2; have h2 := hv₂.2
            rw [Fin.sum_univ_castSucc] at h1 h2
            have hsum_eq : ∑ i : Fin k, v₁ i.castSucc = ∑ i : Fin k, v₂ i.castSucc :=
              sum_congr rfl fun i _ ↦ congrFun hinit i
            rw [hsum_eq] at h1
            exact add_left_cancel (h1.trans h2.symm)
          ext i
          exact Fin.lastCases hlast (fun j ↦ congrFun hinit j) i
    _ = ∏ i : Fin k, #(B i.castSucc) := by rw [Fintype.card_piFinset]; rfl

private lemma pow_le_sum_min_tupleAddConvolution
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 1 ≤ s) (B : Fin s → Finset G) {r : ℕ} (hr : ∀ i, r ≤ #(B i)) :
    r ^ s ≤ ∑ x : G, min (r ^ (s - 1)) (tupleAddConvolution B x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel]
  choose B' hB'sub hB'card using fun i : Fin (k + 1) ↦ exists_subset_card_eq (hr i)
  have hconv_le : ∀ x : G, tupleAddConvolution B' x ≤ tupleAddConvolution B x := fun x ↦ by
    simp only [tupleAddConvolution_def]
    refine card_le_card (filter_subset_filter _ ?_)
    intro v hv
    simp only [Fintype.mem_piFinset] at hv ⊢
    exact fun i ↦ hB'sub i (hv i)
  have hconv_pow : ∀ x : G, tupleAddConvolution B' x ≤ r ^ k := fun x ↦
    calc tupleAddConvolution B' x ≤ ∏ i : Fin k, #(B' i.castSucc) :=
          tupleAddConvolution_le_prod_init B' x
      _ = ∏ _i : Fin k, r := prod_congr rfl fun i _ ↦ hB'card i.castSucc
      _ = r ^ k := by simp
  calc r ^ (k + 1) = ∏ _i : Fin (k + 1), r := by simp
    _ = ∏ i : Fin (k + 1), #(B' i) := prod_congr rfl fun i _ ↦ (hB'card i).symm
    _ = ∑ x : G, tupleAddConvolution B' x := (sum_tupleAddConvolution B').symm
    _ ≤ ∑ x : G, min (r ^ k) (tupleAddConvolution B x) :=
        sum_le_sum fun x _ ↦ le_min (hconv_pow x) (hconv_le x)

private lemma popularAdd_tuple_monotone_aux
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] :
    ∀ {s : ℕ}, 1 ≤ s → ∀ (B : Fin s → Finset G), Monotone (fun i ↦ #(B i)) →
      ∀ {r h : ℕ}, (∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h) →
      1 ≤ r → (∀ i, r ≤ #(B i)) →
      r ^ (s - 1) * min (Fintype.card G) ((∑ i : Fin s, #(B i)) - (s - 1) * r - (s - 1) * h) ≤
        ∑ x : G, min (r ^ (s - 1)) (tupleAddConvolution B x) := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    intro B hmono r h hh hr1 hr
    rcases k with _ | k'
    · simp only [Nat.add_sub_cancel, pow_zero, one_mul, zero_mul, Nat.sub_zero]
      have hcard : ∀ x : G, min 1 (tupleAddConvolution B x) = if x ∈ B 0 then 1 else 0 := by
        intro x; rw [tupleAddConvolution_one]; split_ifs <;> simp
      simp_rw [hcard, sum_boole, Nat.cast_id]
      have hfilt : (univ.filter fun x ↦ x ∈ B 0) = B 0 := by ext x; simp
      rw [hfilt, Fin.sum_univ_one]
      exact min_le_right (Fintype.card G) #(B 0)
    · set S_total : ℕ := ∑ i : Fin (k' + 2), #(B i)
      by_cases hzero : S_total ≤ (k' + 1) * r + (k' + 1) * h
      · have hsub0 : S_total - (k' + 1) * r - (k' + 1) * h = 0 := by omega
        simp only [Nat.add_sub_cancel, S_total] at hsub0 ⊢
        rw [hsub0, Nat.min_zero, mul_zero]
        exact Nat.zero_le _
      · push Not at hzero
        have hr_pow_pos : (0 : ℝ) < (r : ℝ) ^ k' := by positivity
        have hmono_init : Monotone (fun i : Fin (k' + 1) ↦ #(Fin.init B i)) :=
          fun i j hij ↦ hmono (Fin.castSucc_le_castSucc_iff.mpr hij)
        have hih := ih (by omega) (Fin.init B) hmono_init hh hr1 (fun i ↦ hr i.castSucc)
        simp only [Nat.add_sub_cancel] at hih ⊢
        let f : G → ℝ := fun x ↦
          (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ) / ((r : ℝ) ^ k')
        have hf0 : ∀ x, 0 ≤ f x := fun x ↦ by dsimp [f]; positivity
        have hf1 : ∀ x, f x ≤ 1 := fun x ↦ by
          dsimp [f]; rw [div_le_one hr_pow_pos]
          exact_mod_cast min_le_left (r ^ k') (tupleAddConvolution (Fin.init B) x)
        set S_init : ℕ := ∑ i : Fin (k' + 1), #(Fin.init B i)
        have hsum_f : min (Fintype.card G : ℝ) (((S_init - k' * r - k' * h : ℕ) : ℝ)) ≤
            ∑ x : G, f x := by
          have hih' : ((r : ℝ) ^ k') *
              min (Fintype.card G : ℝ) (((S_init - k' * r - k' * h : ℕ) : ℝ)) ≤
              ∑ x : G, (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ) := by
            have hc : ((r ^ k' * min (Fintype.card G) (S_init - k' * r - k' * h) : ℕ) : ℝ) ≤
                ((∑ x : G, min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℕ) : ℝ) :=
              Nat.cast_le.mpr hih
            simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_min, Nat.cast_sum] using hc
          have hsum_div : ∑ x : G, f x =
              (∑ x : G, (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ)) /
                ((r : ℝ) ^ k') := by dsimp [f]; rw [sum_div]
          rw [hsum_div, le_div_iff₀ hr_pow_pos, mul_comm]; exact hih'
        have hpow_ge := pow_le_sum_min_tupleAddConvolution (by omega : 1 ≤ k' + 1) (Fin.init B)
          (fun i ↦ hr i.castSucc)
        simp only [Nat.add_sub_cancel] at hpow_ge
        have hrf : (r : ℝ) ≤ ∑ x : G, f x := by
          have hsum_div : ∑ x : G, f x =
              (∑ x : G, (min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℝ)) /
                ((r : ℝ) ^ k') := by dsimp [f]; rw [sum_div]
          rw [hsum_div, le_div_iff₀ hr_pow_pos]
          have hp : ((r ^ (k' + 1) : ℕ) : ℝ) ≤
              ((∑ x : G, min (r ^ k') (tupleAddConvolution (Fin.init B) x) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hpow_ge
          simp only [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_min] at hp
          exact hp
        have hpoll := popularAdd_fun_finset_of_subgroup_le hf0 hf1 hh hr1 hrf
          (hr (Fin.last (k' + 1)))
        have hstep_pt : ∀ x : G,
            (r : ℝ) ^ k' * min (r : ℝ) (∑ b ∈ B (Fin.last (k' + 1)), f (x - b)) ≤
              min ((r : ℝ) ^ (k' + 1)) (tupleAddConvolution B x : ℝ) := fun x ↦ by
          rw [mul_min_of_nonneg _ _ hr_pow_pos.le,
            show (r : ℝ) ^ k' * (r : ℝ) = (r : ℝ) ^ (k' + 1) by rw [pow_succ]]
          refine min_le_min_left _ ?_
          rw [mul_sum, tupleAddConvolution_succ, Nat.cast_sum]
          refine sum_le_sum fun b _ ↦ ?_
          dsimp [f]; rw [mul_div_cancel₀ _ hr_pow_pos.ne']
          exact_mod_cast min_le_right (r ^ k') (tupleAddConvolution (Fin.init B) (x - b))
        have hsum_total : S_total = S_init + #(B (Fin.last (k' + 1))) := by
          dsimp [S_total, S_init]; rw [Fin.sum_univ_castSucc]; rfl
        have hmin_collapse :
            min (Fintype.card G : ℝ) (((S_total - (k' + 1) * r - (k' + 1) * h : ℕ) : ℝ)) ≤
              min (Fintype.card G : ℝ)
                ((∑ x : G, f x) + (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ) - (h : ℝ)) := by
          refine le_min (min_le_left _ _) ?_
          have hsub_total :
              (((S_total - (k' + 1) * r - (k' + 1) * h : ℕ) : ℝ)) =
                (S_total : ℝ) - ((k' + 1 : ℕ) : ℝ) * (r : ℝ) - ((k' + 1 : ℕ) : ℝ) * (h : ℝ) := by
            have h1 : S_total - (k' + 1) * r - (k' + 1) * h =
                S_total - ((k' + 1) * r + (k' + 1) * h) := by omega
            rw [h1, Nat.cast_sub hzero.le, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring
          have hcast_total : (S_total : ℝ) =
              (S_init : ℝ) + (#(B (Fin.last (k' + 1))) : ℝ) := by exact_mod_cast hsum_total
          by_cases hlast : r + h ≤ #(B (Fin.last (k' + 1)))
          · have hsub_init :
                (S_init : ℝ) - (k' : ℝ) * (r : ℝ) - (k' : ℝ) * (h : ℝ) ≤
                  ((S_init - k' * r - k' * h : ℕ) : ℝ) := by
              have h1 := sub_le_cast_sub S_init (k' * r + k' * h)
              have h2 : S_init - k' * r - k' * h = S_init - (k' * r + k' * h) := by omega
              push_cast at h1; rw [h2]; linarith
            rcases le_total (Fintype.card G : ℝ) ((S_init - k' * r - k' * h : ℕ) : ℝ) with
              hle | hle
            · have hG_le_f : (Fintype.card G : ℝ) ≤ ∑ x : G, f x := by
                rwa [min_eq_left hle] at hsum_f
              have hb_nonneg : (0 : ℝ) ≤ (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ) - (h : ℝ) := by
                have : (r : ℝ) + (h : ℝ) ≤ (#(B (Fin.last (k' + 1))) : ℝ) := by exact_mod_cast hlast
                linarith
              exact (min_le_left _ _).trans (by linarith)
            · rw [min_eq_right hle] at hsum_f
              refine (min_le_right _ _).trans ?_
              rw [hsub_total, hcast_total]; push_cast; linarith
          · push Not at hlast
            have hle_init : S_init ≤ Fintype.card G + k' * r + k' * h := by
              have hsplit : S_init = #(Fin.init B 0) + ∑ i : Fin k', #(Fin.init B i.succ) :=
                Fin.sum_univ_succ _
              have h0_le : #(Fin.init B 0) ≤ Fintype.card G := card_le_univ _
              have htail_le : ∑ i : Fin k', #(Fin.init B i.succ) ≤ k' * (r + h) :=
                (sum_le_sum fun i _ ↦ (hmono (Fin.le_last i.succ.castSucc)).trans hlast.le).trans_eq
                  (by simp)
              have hmul_eq : k' * (r + h) = k' * r + k' * h := mul_add k' r h
              omega
            have hkr : (k' + 1) * r = k' * r + r := add_one_mul k' r
            have hkh : (k' + 1) * h = k' * h + h := add_one_mul k' h
            have hinit_le_G : S_init - k' * r - k' * h ≤ Fintype.card G := by omega
            have hkrh_le_init : k' * r + k' * h ≤ S_init := by omega
            rw [min_eq_right (by exact_mod_cast hinit_le_G)] at hsum_f
            have hinit_cast : ((S_init - k' * r - k' * h : ℕ) : ℝ) =
                (S_init : ℝ) - (k' : ℝ) * (r : ℝ) - (k' : ℝ) * (h : ℝ) := by
              have h1 : S_init - k' * r - k' * h = S_init - (k' * r + k' * h) := by omega
              rw [h1, Nat.cast_sub hkrh_le_init, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]; ring
            refine (min_le_right _ _).trans ?_
            rw [hsub_total, hcast_total]; rw [hinit_cast] at hsum_f; push_cast; linarith
        have hfinal :
            ((r ^ (k' + 1) * min (Fintype.card G)
                (S_total - (k' + 1) * r - (k' + 1) * h) : ℕ) : ℝ) ≤
            ((∑ x : G, min (r ^ (k' + 1)) (tupleAddConvolution B x) : ℕ) : ℝ) := by
          simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_min, Nat.cast_sum]
          calc (r : ℝ) ^ (k' + 1) *
                min (Fintype.card G : ℝ) (((S_total - (k' + 1) * r - (k' + 1) * h : ℕ) : ℝ))
              = (r : ℝ) ^ k' * ((r : ℝ) *
                  min (Fintype.card G : ℝ)
                    (((S_total - (k' + 1) * r - (k' + 1) * h : ℕ) : ℝ))) := by rw [pow_succ]; ring
            _ ≤ (r : ℝ) ^ k' * ((r : ℝ) *
                  min (Fintype.card G : ℝ) ((∑ x : G, f x) +
                    (#(B (Fin.last (k' + 1))) : ℝ) - (r : ℝ) - (h : ℝ))) := by gcongr
            _ ≤ (r : ℝ) ^ k' *
                  (∑ x : G, min (r : ℝ) (∑ b ∈ B (Fin.last (k' + 1)), f (x - b))) := by gcongr
            _ = ∑ x : G, (r : ℝ) ^ k' *
                  min (r : ℝ) (∑ b ∈ B (Fin.last (k' + 1)), f (x - b)) := by rw [mul_sum]
            _ ≤ ∑ x : G, min ((r : ℝ) ^ (k' + 1)) (tupleAddConvolution B x : ℝ) :=
                sum_le_sum fun x _ ↦ hstep_pt x
        exact_mod_cast hfinal

/-- **Iterated `s`-fold popular Cauchy--Davenport theorem** in finite abelian groups (explicit
proper-subgroup bound form). -/
theorem popularAdd_tuple_of_subgroup_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 1 ≤ s) (B : Fin s → Finset G) {r h : ℕ}
    (hh : ∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h)
    (hr1 : 1 ≤ r) (hr : ∀ i, r ≤ #(B i)) :
    r ^ (s - 1) * min (Fintype.card G) ((∑ i : Fin s, #(B i)) - (s - 1) * r - (s - 1) * h) ≤
      ∑ x : G, min (r ^ (s - 1)) (tupleAddConvolution B x) := by
  let σ : Equiv.Perm (Fin s) := Tuple.sort (fun i ↦ #(B i))
  have hmono : Monotone (fun i ↦ #((B ∘ σ) i)) := Tuple.monotone_sort (fun i ↦ #(B i))
  have hbound := popularAdd_tuple_monotone_aux hs (B ∘ σ) hmono hh hr1 (fun i ↦ hr (σ i))
  have hsum : ∑ i : Fin s, #((B ∘ σ) i) = ∑ i : Fin s, #(B i) :=
    Equiv.sum_comp σ (fun i ↦ #(B i))
  have hconv : ∀ x : G, tupleAddConvolution (B ∘ σ) x = tupleAddConvolution B x :=
    tupleAddConvolution_perm B σ
  simpa only [hsum, hconv] using hbound

/-- **Iterated `s`-fold popular Cauchy--Davenport theorem** in nontrivial finite abelian groups
using `Finset.maxProperSubgroupCard G`. -/
theorem popularAdd_tuple_maxSubgroup
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 1 ≤ s) (B : Fin s → Finset G) {r : ℕ}
    (hr1 : 1 ≤ r) (hr : ∀ i, r ≤ #(B i)) :
    r ^ (s - 1) *
        min (Fintype.card G)
          ((∑ i : Fin s, #(B i)) - (s - 1) * r - (s - 1) * maxProperSubgroupCard G) ≤
      ∑ x : G, min (r ^ (s - 1)) (tupleAddConvolution B x) :=
  popularAdd_tuple_of_subgroup_le hs B
    (fun _ hH ↦ natCard_le_maxProperSubgroupCard hH) hr1 hr

end TuplePopular

/-! ### Section 5: Dense `s`-fold tuple convolution lower bounds -/

section DenseTupleConvolution

/-- Explicit-threshold dense `s`-fold tuple convolution lower bound in finite abelian groups
without large proper subgroups. -/
theorem dense_tupleAddConvolution_of_subgroup_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 2 ≤ s) {δ κ ε M : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hε : 0 < ε) (hM : 0 < M)
    (hε_le : ε ≤ δ)
    (h_budget : ((s - 1 : ℕ) : ℝ) * (ε + 1 / M) ≤ κ / 2)
    (h_scale : 1 ≤ ε * (Fintype.card G : ℝ))
    (hH : ∀ H : AddSubgroup G, H ≠ ⊤ → (Nat.card H : ℝ) ≤ (Fintype.card G : ℝ) / M)
    {θ : Fin s → ℝ} {A : Fin s → Finset G}
    (hθ_gt : ∀ i, δ < θ i) (hθ_sum : 1 + κ ≤ ∑ i, θ i)
    (hA_card : ∀ i, θ i * (Fintype.card G : ℝ) ≤ #(A i)) (x : G) :
    min δ (κ / 2) * (ε / 2) ^ (s - 2) * (Fintype.card G : ℝ) ^ (s - 1) ≤
      (tupleAddConvolution A x : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hs
  rw [show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  set N : ℝ := (Fintype.card G : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  set r : ℕ := Nat.floor (ε * N)
  have hr1 : 1 ≤ r := Nat.le_floor (by simpa using h_scale)
  have hr_le : (r : ℝ) ≤ ε * N := Nat.floor_le (by positivity)
  have hr_ge : (ε / 2) * N ≤ (r : ℝ) := by
    by_cases h2 : 2 ≤ ε * N
    · linarith [Nat.lt_floor_add_one (ε * N)]
    · push Not at h2
      have h1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      linarith
  have hr_card : ∀ i : Fin (k + 2), r ≤ #(A i) := fun i ↦ by
    have hlt : (r : ℝ) < (#(A i) : ℝ) := calc (r : ℝ) ≤ ε * N := hr_le
      _ ≤ δ * N := mul_le_mul_of_nonneg_right hε_le hN_pos.le
      _ < θ i * N := mul_lt_mul_of_pos_right (hθ_gt i) hN_pos
      _ ≤ #(A i) := hA_card i
    exact_mod_cast hlt.le
  set h : ℕ := Nat.floor (N / M)
  have hh_sub : ∀ H : AddSubgroup G, H ≠ ⊤ → Nat.card H ≤ h := fun H hH_ne ↦
    Nat.le_floor (hH H hH_ne)
  have hh_le : (h : ℝ) ≤ N / M := Nat.floor_le (by positivity)
  have hpow_pos : (0 : ℝ) < (r : ℝ) ^ k := by positivity
  have htup := popularAdd_tuple_of_subgroup_le (by omega : 1 ≤ k + 1) (Fin.init A) hh_sub hr1
    (fun i ↦ hr_card i.castSucc)
  simp only [Nat.add_sub_cancel] at htup
  let g : G → ℝ := fun y ↦
    (min (r ^ k) (tupleAddConvolution (Fin.init A) y) : ℝ) / ((r : ℝ) ^ k)
  have hg1 : ∀ y, g y ≤ 1 := fun y ↦ by
    dsimp [g]; rw [div_le_one hpow_pos]
    exact_mod_cast min_le_left (r ^ k) (tupleAddConvolution (Fin.init A) y)
  set S_init : ℕ := ∑ i : Fin (k + 1), #(Fin.init A i)
  have hsum_g : min N (((S_init - k * r - k * h : ℕ) : ℝ)) ≤ ∑ y : G, g y := by
    have hcast : ((r ^ k * min (Fintype.card G) (S_init - k * r - k * h) : ℕ) : ℝ) ≤
        ((∑ y : G, min (r ^ k) (tupleAddConvolution (Fin.init A) y) : ℕ) : ℝ) :=
      Nat.cast_le.mpr htup
    have hsum_div : ∑ y : G, g y =
        (∑ y : G, (min (r ^ k) (tupleAddConvolution (Fin.init A) y) : ℝ)) / ((r : ℝ) ^ k) := by
      dsimp [g]; rw [sum_div]
    rw [hsum_div, le_div_iff₀ hpow_pos, mul_comm]
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_min, Nat.cast_sum] using hcast
  have hsum_g_real : min N ((S_init : ℝ) - (k : ℝ) * (r : ℝ) - (k : ℝ) * (h : ℝ)) ≤
      ∑ y : G, g y := by
    have hsub : (S_init : ℝ) - (k : ℝ) * (r : ℝ) - (k : ℝ) * (h : ℝ) ≤
        ((S_init - k * r - k * h : ℕ) : ℝ) := by
      have h1 := sub_le_cast_sub S_init (k * r + k * h)
      have h2 : S_init - k * r - k * h = S_init - (k * r + k * h) := by omega
      push_cast at h1; rw [h2]; linarith
    exact le_trans (min_le_min_left N hsub) hsum_g
  set η : ℝ := min δ (κ / 2)
  have hη_le_δ : η ≤ δ := min_le_left _ _
  have hη_le_κ : η ≤ κ / 2 := min_le_right _ _
  have hlast_ge : η * N ≤ (#(A (Fin.last (k + 1))) : ℝ) := by
    calc η * N ≤ δ * N := mul_le_mul_of_nonneg_right hη_le_δ hN_pos.le
      _ ≤ θ (Fin.last (k + 1)) * N := mul_le_mul_of_nonneg_right (hθ_gt _).le hN_pos.le
      _ ≤ #(A (Fin.last (k + 1))) := hA_card _
  have hsum_total_ge : (1 + η) * N ≤ (∑ y : G, g y) + (#(A (Fin.last (k + 1))) : ℝ) := by
    rcases le_total N ((S_init : ℝ) - (k : ℝ) * (r : ℝ) - (k : ℝ) * (h : ℝ)) with hNle | hleN
    · rw [min_eq_left hNle] at hsum_g_real; linarith
    · rw [min_eq_right hleN] at hsum_g_real
      have hS_total : (S_init : ℝ) + (#(A (Fin.last (k + 1))) : ℝ) =
          ∑ i : Fin (k + 2), (#(A i) : ℝ) := by
        dsimp [S_init]; rw [← Nat.cast_sum, ← Nat.cast_add, Fin.sum_univ_castSucc (n := k + 1)]; rfl
      have hsum_A : (1 + κ) * N ≤ ∑ i : Fin (k + 2), (#(A i) : ℝ) :=
        calc (1 + κ) * N ≤ (∑ i : Fin (k + 2), θ i) * N :=
              mul_le_mul_of_nonneg_right hθ_sum hN_pos.le
          _ = ∑ i : Fin (k + 2), θ i * N := sum_mul _ _ _
          _ ≤ ∑ i : Fin (k + 2), (#(A i) : ℝ) := sum_le_sum fun i _ ↦ hA_card i
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hkr_le : (k : ℝ) * (r : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * ε * N :=
        (mul_le_mul hk_le hr_le (Nat.cast_nonneg r) (by positivity)).trans_eq (by ring)
      have hkh_le : (k : ℝ) * (h : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (1 / M) * N :=
        (mul_le_mul hk_le hh_le (Nat.cast_nonneg h) (by positivity)).trans_eq (by ring)
      have hloss : ((k + 1 : ℕ) : ℝ) * ε * N + ((k + 1 : ℕ) : ℝ) * (1 / M) * N ≤ (κ / 2) * N := by
        rw [show ((k + 1 : ℕ) : ℝ) * ε * N + ((k + 1 : ℕ) : ℝ) * (1 / M) * N =
            (((k + 1 : ℕ) : ℝ) * (ε + 1 / M)) * N by ring]
        exact mul_le_mul_of_nonneg_right (by simpa using h_budget) hN_pos.le
      have hηN : η * N ≤ (κ / 2) * N := mul_le_mul_of_nonneg_right hη_le_κ hN_pos.le
      linarith
  let B_last : Finset G := A (Fin.last (k + 1))
  let T : Finset G := B_last.map (Equiv.subLeft x).toEmbedding
  have hT_card : #T = #B_last := card_map _
  have hT_sum : ∑ y ∈ T, g y = ∑ b ∈ B_last, g (x - b) := by rw [sum_map]; rfl
  have hcomp_sum : ∑ y ∈ univ \ T, g y ≤ N - (#B_last : ℝ) := by
    have hsc := card_sdiff_add_card_eq_card (subset_univ T)
    rw [card_univ] at hsc
    have hsc' : (#(univ \ T) : ℝ) + (#T : ℝ) = N := by dsimp only [N]; exact_mod_cast hsc
    calc ∑ y ∈ univ \ T, g y ≤ ∑ _y ∈ univ \ T, (1 : ℝ) := sum_le_sum fun y _ ↦ hg1 y
      _ = (#(univ \ T) : ℝ) := by simp
      _ = N - (#B_last : ℝ) := by rw [hT_card] at hsc'; linarith
  have hsplit_sum : ∑ y : G, g y = (∑ y ∈ T, g y) + ∑ y ∈ univ \ T, g y :=
    (sum_sdiff (subset_univ T)).symm.trans (add_comm _ _)
  have hconv_g : η * N ≤ ∑ b ∈ B_last, g (x - b) := by linarith
  have hconv_nat : η * N * (r : ℝ) ^ k ≤ (tupleAddConvolution A x : ℝ) := by
    calc η * N * (r : ℝ) ^ k
        ≤ (∑ b ∈ B_last, g (x - b)) * (r : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hconv_g hpow_pos.le
      _ = ∑ b ∈ B_last, g (x - b) * (r : ℝ) ^ k := sum_mul _ _ _
      _ ≤ ∑ b ∈ B_last, (tupleAddConvolution (Fin.init A) (x - b) : ℝ) := by
          refine sum_le_sum fun b _ ↦ ?_
          dsimp [g]; rw [div_mul_cancel₀ _ hpow_pos.ne']
          exact_mod_cast min_le_right (r ^ k) (tupleAddConvolution (Fin.init A) (x - b))
      _ = (tupleAddConvolution A x : ℝ) := by rw [← Nat.cast_sum, ← tupleAddConvolution_succ A x]
  have hpow_r : ((ε / 2) * N) ^ k ≤ (r : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hr_ge k
  have hη_pos : 0 < η := lt_min hδ (half_pos hκ)
  calc η * (ε / 2) ^ k * N ^ (k + 1)
      = η * N * ((ε / 2) * N) ^ k := by rw [pow_succ, mul_pow]; ring
    _ ≤ η * N * (r : ℝ) ^ k := by gcongr
    _ ≤ (tupleAddConvolution A x : ℝ) := hconv_nat

/-- Explicit-threshold dense `s`-fold tuple convolution lower bound in nontrivial finite abelian
groups using `Finset.maxProperSubgroupCard G`. -/
theorem dense_tupleAddConvolution_maxSubgroup
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {s : ℕ} (hs : 2 ≤ s) {δ κ ε M : ℝ}
    (hδ : 0 < δ) (hκ : 0 < κ) (hε : 0 < ε) (hM : 0 < M)
    (hε_le : ε ≤ δ)
    (h_budget : ((s - 1 : ℕ) : ℝ) * (ε + 1 / M) ≤ κ / 2)
    (h_scale : 1 ≤ ε * (Fintype.card G : ℝ))
    (hmax : (maxProperSubgroupCard G : ℝ) ≤ (Fintype.card G : ℝ) / M)
    {θ : Fin s → ℝ} {A : Fin s → Finset G}
    (hθ_gt : ∀ i, δ < θ i) (hθ_sum : 1 + κ ≤ ∑ i, θ i)
    (hA_card : ∀ i, θ i * (Fintype.card G : ℝ) ≤ #(A i)) (x : G) :
    min δ (κ / 2) * (ε / 2) ^ (s - 2) * (Fintype.card G : ℝ) ^ (s - 1) ≤
      (tupleAddConvolution A x : ℝ) :=
  dense_tupleAddConvolution_of_subgroup_le hs hδ hκ hε hM hε_le h_budget h_scale
    (fun _ hH ↦ le_trans (Nat.cast_le.mpr (natCard_le_maxProperSubgroupCard hH)) hmax)
    hθ_gt hθ_sum hA_card x

/-- **Dense `s`-fold popular Cauchy--Davenport theorem** (existential threshold form over finite
abelian groups with bounded proper-subgroup ratios). -/
theorem exists_dense_tupleAddConvolution_of_subgroup_le
    (s : ℕ) (hs : 1 ≤ s) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (c M : ℝ), 0 < c ∧ 0 < M ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G],
        (∀ H : AddSubgroup G, H ≠ ⊤ → (Nat.card H : ℝ) ≤ (Fintype.card G : ℝ) / M) →
        ∀ (θ : Fin s → ℝ) (A : Fin s → Finset G),
          (∀ i, δ < θ i) → (1 + κ ≤ ∑ i, θ i) →
          (∀ i, θ i * (Fintype.card G : ℝ) ≤ #(A i)) →
          ∀ x : G, c * (Fintype.card G : ℝ) ^ (s - 1) ≤ (tupleAddConvolution A x : ℝ) := by
  rcases eq_or_lt_of_le hs with rfl | hs2
  · refine ⟨1, 1, one_pos, one_pos, fun {G} _ _ _ _ θ A _ hθ_sum hA_card _ ↦ ?_⟩
    exfalso
    have h0 : θ 0 ≤ 1 := by
      have hcard : (#(A 0) : ℝ) ≤ (Fintype.card G : ℝ) := by exact_mod_cast card_le_univ (A 0)
      have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      exact le_of_mul_le_mul_right (by linarith [hA_card 0]) hG_pos
    rw [Fin.sum_univ_one] at hθ_sum; linarith
  · have hm_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    set ε₀ : ℝ := min (1 : ℝ) (min δ (κ / (4 * ((s - 1 : ℕ) : ℝ))))
    have hε₀_pos : 0 < ε₀ := lt_min one_pos (lt_min hδ (by positivity))
    have hε₀_le1 : ε₀ ≤ 1 := min_le_left _ _
    have hε₀_leδ : ε₀ ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
    have hε₀_leκ : ε₀ ≤ κ / (4 * ((s - 1 : ℕ) : ℝ)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    set M : ℝ := max (4 * ((s - 1 : ℕ) : ℝ) / κ) (1 / ε₀)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    set c : ℝ := min (1 : ℝ) (min δ (κ / 2)) * (ε₀ / 2) ^ (s - 2)
    have hc_pos : 0 < c :=
      mul_pos (lt_min one_pos (lt_min hδ (half_pos hκ))) (pow_pos (half_pos hε₀_pos) (s - 2))
    have hc_le1 : c ≤ 1 := by
      have h1 : min (1 : ℝ) (min δ (κ / 2)) ≤ 1 := min_le_left _ _
      have h2 : (ε₀ / 2) ^ (s - 2) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      exact (mul_le_mul h1 h2 (by positivity) zero_le_one).trans_eq (one_mul 1)
    refine ⟨c, M, hc_pos, hM_pos, fun {G} _ _ _ hH θ A hθ_gt hθ_sum hA_card x ↦ ?_⟩
    by_cases hG1 : Fintype.card G = 1
    · have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp hG1.le
      have hA_univ : ∀ i : Fin s, A i = univ := fun i ↦ by
        have hpos : (0 : ℝ) < (#(A i) : ℝ) := by
          have h1 : 0 < θ i := lt_trans hδ (hθ_gt i)
          have h2 : θ i * (Fintype.card G : ℝ) ≤ #(A i) := hA_card i
          rw [hG1, Nat.cast_one, mul_one] at h2; linarith
        obtain ⟨a, ha⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
        rw [eq_univ_iff_forall]; intro y; rwa [Subsingleton.elim y a]
      have htup1 : tupleAddConvolution A x = 1 := by
        rw [tupleAddConvolution_def]
        have hset : (Fintype.piFinset A).filter (fun v ↦ ∑ i, v i = x) = {fun _ ↦ 0} := by
          ext v; simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
          exact ⟨fun _ ↦ by ext i; exact Subsingleton.elim _ _,
            fun hv ↦ hv ▸ ⟨fun i ↦ (hA_univ i).symm ▸ mem_univ _, Subsingleton.elim _ _⟩⟩
        rw [hset, card_singleton]
      rw [hG1, Nat.cast_one, one_pow, mul_one, htup1, Nat.cast_one]; exact hc_le1
    · have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp
        (lt_of_le_of_ne Fintype.card_pos (Ne.symm hG1))
      have hM_le_G : M ≤ (Fintype.card G : ℝ) := by
        have hbot := hH ⊥ bot_ne_top
        rw [AddSubgroup.card_bot, Nat.cast_one] at hbot
        linarith [(le_div_iff₀ hM_pos).mp hbot]
      have h_scale : 1 ≤ ε₀ * (Fintype.card G : ℝ) :=
        by linarith [(div_le_iff₀ hε₀_pos).mp (le_trans (le_max_right _ _) hM_le_G)]
      have h_budget : ((s - 1 : ℕ) : ℝ) * (ε₀ + 1 / M) ≤ κ / 2 := by
        have hinvM : 1 / M ≤ κ / (4 * ((s - 1 : ℕ) : ℝ)) := by
          have h1 : 4 * ((s - 1 : ℕ) : ℝ) / κ ≤ M := le_max_left _ _
          rw [div_le_iff₀ hκ] at h1
          rw [div_le_div_iff₀ hM_pos (by positivity), one_mul]; linarith
        calc ((s - 1 : ℕ) : ℝ) * (ε₀ + 1 / M)
            ≤ ((s - 1 : ℕ) : ℝ) *
                (κ / (4 * ((s - 1 : ℕ) : ℝ)) + κ / (4 * ((s - 1 : ℕ) : ℝ))) := by gcongr
          _ = κ / 2 := by field_simp [hm_pos.ne']; ring
      have hbound := dense_tupleAddConvolution_of_subgroup_le hs2 hδ hκ hε₀_pos hM_pos hε₀_leδ
        h_budget h_scale hH hθ_gt hθ_sum hA_card x
      have hc_le_base : c ≤ min δ (κ / 2) * (ε₀ / 2) ^ (s - 2) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      calc c * (Fintype.card G : ℝ) ^ (s - 1)
          ≤ min δ (κ / 2) * (ε₀ / 2) ^ (s - 2) * (Fintype.card G : ℝ) ^ (s - 1) := by gcongr
        _ ≤ (tupleAddConvolution A x : ℝ) := hbound

/-- **Dense `s`-fold popular Cauchy--Davenport theorem** in nontrivial finite abelian groups using
`Finset.maxProperSubgroupCard G`. -/
theorem exists_dense_tupleAddConvolution_maxSubgroup
    (s : ℕ) (hs : 1 ≤ s) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (c M : ℝ), 0 < c ∧ 0 < M ∧
      ∀ {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G],
        (maxProperSubgroupCard G : ℝ) ≤ (Fintype.card G : ℝ) / M →
        ∀ (θ : Fin s → ℝ) (A : Fin s → Finset G),
          (∀ i, δ < θ i) → (1 + κ ≤ ∑ i, θ i) →
          (∀ i, θ i * (Fintype.card G : ℝ) ≤ #(A i)) →
          ∀ x : G, c * (Fintype.card G : ℝ) ^ (s - 1) ≤ (tupleAddConvolution A x : ℝ) := by
  obtain ⟨c, M, hc, hM, hmain⟩ := exists_dense_tupleAddConvolution_of_subgroup_le s hs hδ hκ
  refine ⟨c, M, hc, hM, fun {G} _ _ _ _ hmax θ A hθ_gt hθ_sum hA_card x ↦ ?_⟩
  exact hmain (fun H hH ↦ le_trans (Nat.cast_le.mpr (natCard_le_maxProperSubgroupCard hH)) hmax)
    θ A hθ_gt hθ_sum hA_card x

end DenseTupleConvolution

/-! ### Section 6: Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity and sharpness witness for `Finset.popularAdd_sum_min_sub_maxSubgroup` in
`ZMod 6`: with `A = B = {0, 2, 4}` and `t = 2`, the prime-order Pollard bound fails strictly
(`∑ x, min 2 (A.addConvolution B x) = 6 < 8 = 2 * min 6 (#A + #B - 2)`), whereas the
Green--Ruzsa bound using `maxProperSubgroupCard (ZMod 6) = 3` holds with positive margin. -/
theorem exists_popularAdd_zmod6_witness :
    ∃ (_ : Nontrivial (ZMod 6)) (A B : Finset (ZMod 6)) (t : ℕ),
      maxProperSubgroupCard (ZMod 6) = 3 ∧
      A.Nonempty ∧ B.Nonempty ∧ 1 ≤ t ∧ t ≤ #A ∧ t ≤ #B ∧
      ∑ x : ZMod 6, min t (A.addConvolution B x) < t * min 6 (#A + #B - t) ∧
      t * min (Fintype.card (ZMod 6)) (#A + #B - t - maxProperSubgroupCard (ZMod 6)) ≤
        ∑ x : ZMod 6, min t (A.addConvolution B x) := by
  obtain ⟨hnt, hmax3⟩ := maxProperSubgroupCard_zmod_six
  exact ⟨hnt, {0, 2, 4}, {0, 2, 4}, 2, hmax3, by decide, by decide, by decide, by decide,
    by decide, by decide,
    popularAdd_sum_min_sub_maxSubgroup (by decide) (by decide) (by decide) (by decide) (by decide)⟩

/-- Non-vacuity witness for `Finset.dense_tupleAddConvolution_maxSubgroup` in `ZMod 7`: with
`s = 3`, `δ = 1 / 2`, `κ = 3 / 2`, `ε = 3 / 16`, `M = 16 / 3`, and proper subsets
`A _ = {0, 1, 2, 3, 4, 5}`, `maxProperSubgroupCard (ZMod 7) = 1 ≤ 7 / (16 / 3)` holds and
`Finset.dense_tupleAddConvolution_maxSubgroup` yields a strictly positive uniform lower bound on
`tupleAddConvolution A x`. -/
theorem exists_dense_tupleAddConvolution_zmod7_witness :
    ∃ (_ : Nontrivial (ZMod 7)),
      maxProperSubgroupCard (ZMod 7) = 1 ∧
      ∃ (θ : Fin 3 → ℝ) (A : Fin 3 → Finset (ZMod 7)),
        (∀ i, (1 / 2 : ℝ) < θ i) ∧ (1 + (3 / 2 : ℝ) ≤ ∑ i, θ i) ∧
        (∀ i, θ i * (Fintype.card (ZMod 7) : ℝ) ≤ #(A i)) ∧ (∀ i, A i ≠ Finset.univ) ∧
        (maxProperSubgroupCard (ZMod 7) : ℝ) ≤ (Fintype.card (ZMod 7) : ℝ) / (16 / 3 : ℝ) ∧
        ∀ x : ZMod 7,
          min (1 / 2 : ℝ) ((3 / 2 : ℝ) / 2) * ((3 / 16 : ℝ) / 2) ^ (3 - 2) *
              (Fintype.card (ZMod 7) : ℝ) ^ (3 - 1) ≤
            (tupleAddConvolution A x : ℝ) := by
  have h7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hnt : Nontrivial (ZMod 7) := ZMod.nontrivial 7
  have hmax1 : maxProperSubgroupCard (ZMod 7) = 1 := maxProperSubgroupCard_zmod_prime 7
  let θ : Fin 3 → ℝ := fun _ ↦ 6 / 7
  let S : Finset (ZMod 7) := {0, 1, 2, 3, 4, 5}
  let A : Fin 3 → Finset (ZMod 7) := fun _ ↦ S
  have hS_card : #S = 6 := by decide
  have hS_ne : S ≠ Finset.univ := by decide
  have hθ_gt : ∀ i : Fin 3, (1 / 2 : ℝ) < θ i := fun _ ↦ by dsimp [θ]; norm_num
  have hθ_sum : 1 + (3 / 2 : ℝ) ≤ ∑ i : Fin 3, θ i := by simp only [θ, Fin.sum_univ_three]; norm_num
  have hA_card : ∀ i : Fin 3, θ i * (Fintype.card (ZMod 7) : ℝ) ≤ #(A i) := fun _ ↦ by
    dsimp [θ, A]; rw [ZMod.card, hS_card]; norm_num
  have hmax_le : (maxProperSubgroupCard (ZMod 7) : ℝ) ≤
      (Fintype.card (ZMod 7) : ℝ) / (16 / 3 : ℝ) := by rw [hmax1, ZMod.card]; norm_num
  refine ⟨hnt, hmax1, θ, A, hθ_gt, hθ_sum, hA_card, fun _ ↦ hS_ne, hmax_le, fun x ↦ ?_⟩
  exact dense_tupleAddConvolution_maxSubgroup (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [ZMod.card]; norm_num) hmax_le hθ_gt hθ_sum hA_card x

/-- Joint non-vacuity witness for `Finset.exists_dense_tupleAddConvolution_maxSubgroup`: for
`s = 3`, `δ = 1 / 2`, `κ = 1`, the returned threshold pair `(c, M)` is inhabited by a prime
cyclic group `ZMod p` and proper subsets `A : Fin 3 → Finset (ZMod p)`. -/
theorem exists_dense_tupleAddConvolution_nontrivial_witness :
    ∃ (c M : ℝ), 0 < c ∧ 0 < M ∧
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : Nontrivial (ZMod p))
        (θ : Fin 3 → ℝ) (A : Fin 3 → Finset (ZMod p)),
        (maxProperSubgroupCard (ZMod p) : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) / M ∧
        (∀ i, (1 / 2 : ℝ) < θ i) ∧ (1 + (1 : ℝ) ≤ ∑ i, θ i) ∧
        (∀ i, θ i * (Fintype.card (ZMod p) : ℝ) ≤ #(A i)) ∧ (∀ i, A i ≠ Finset.univ) ∧
        ∀ x : ZMod p, c * (Fintype.card (ZMod p) : ℝ) ^ (3 - 1) ≤
          (tupleAddConvolution A x : ℝ) := by
  obtain ⟨c, M, hc, hM, hmain⟩ := exists_dense_tupleAddConvolution_maxSubgroup
    3 (by decide) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1)
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max 7 (Nat.ceil M + 2))
  have hp_fact : Fact p.Prime := ⟨hp_prime⟩
  have hnt : Nontrivial (ZMod p) := ZMod.nontrivial p
  have hp_real : M ≤ (p : ℝ) := by
    have h1 : Nat.ceil M ≤ p := (Nat.le_add_right _ 2).trans ((le_max_right 7 _).trans hp_ge)
    exact (Nat.le_ceil M).trans (by exact_mod_cast h1)
  have hmax1 : maxProperSubgroupCard (ZMod p) = 1 := maxProperSubgroupCard_zmod_prime p
  have hmax_le : (maxProperSubgroupCard (ZMod p) : ℝ) ≤ (Fintype.card (ZMod p) : ℝ) / M := by
    rw [hmax1, ZMod.card, Nat.cast_one, le_div_iff₀ hM, one_mul]; exact hp_real
  let k : ℕ := Nat.ceil ((2 / 3 : ℝ) * (p : ℝ))
  have hk_lt_p : k < p := by
    have hp_r : (7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_max_left 7 _).trans hp_ge
    have hceil : (k : ℝ) < (2 / 3 : ℝ) * (p : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    exact_mod_cast (by linarith : (k : ℝ) < (p : ℝ))
  have hfin_lt : k ≤ #(univ : Finset (ZMod p)) := by rw [card_univ, ZMod.card]; exact hk_lt_p.le
  obtain ⟨S, -, hS_card⟩ := exists_subset_card_eq hfin_lt
  have hS_ne : S ≠ Finset.univ := fun heq ↦ by
    have h1 := congrArg card heq; rw [hS_card, card_univ, ZMod.card] at h1; omega
  let θ : Fin 3 → ℝ := fun _ ↦ 2 / 3
  let A : Fin 3 → Finset (ZMod p) := fun _ ↦ S
  have hθ_gt : ∀ i : Fin 3, (1 / 2 : ℝ) < θ i := fun _ ↦ by dsimp [θ]; norm_num
  have hθ_sum : 1 + (1 : ℝ) ≤ ∑ i : Fin 3, θ i := by simp only [θ, Fin.sum_univ_three]; norm_num
  have hA_card : ∀ i : Fin 3, θ i * (Fintype.card (ZMod p) : ℝ) ≤ #(A i) := fun _ ↦ by
    dsimp [θ, A]; rw [ZMod.card, hS_card]; exact Nat.le_ceil ((2 / 3 : ℝ) * (p : ℝ))
  exact ⟨c, M, hc, hM, p, hp_fact, hnt, θ, A, hmax_le, hθ_gt, hθ_sum, hA_card,
    fun _ ↦ hS_ne, fun x ↦ hmain hmax_le θ A hθ_gt hθ_sum hA_card x⟩

end Witnesses

end Finset

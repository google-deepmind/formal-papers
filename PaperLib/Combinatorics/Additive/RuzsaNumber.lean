module

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Ruzsa Number and Modular Bounded-Representation Additive Bases

This module develops representation counts, bounded-representation additive bases, and Ruzsa's
number `R(G)` on finite abelian groups and cyclic groups `ZMod m`, together with concrete exact
values, the Euclidean grid upper bound, Jacobsthal's consecutive quadratic non-residue lemma, and
Chen's theorem `ZMod.ruzsaNumber (2 * p ^ 2) ≤ 48` for all primes `p`.

1. **Representation count and bounded additive bases (`Set.addRepCount`, `Set.IsBoundedAddBasis`,
   `AddCommGroup.ruzsaNumber`, `ZMod.ruzsaNumber`)**: decidability-free representation count
   `Set.addRepCount A B n = ({p : G × G | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}).ncard`, bridged to
   `Finset.addConvolution` and `Finset.addRepCount 2 A n`, bounded additive bases
   `1 ≤ A.addRepCount A n ≤ r`, and the extremal invariant `AddCommGroup.ruzsaNumber G` and its
   modular specialization `ZMod.ruzsaNumber m`.
2. **Concrete evaluations and Euclidean grid upper bound**: exact values `ZMod.ruzsaNumber 1 = 1`,
   `ZMod.ruzsaNumber 2 = 2`, `ZMod.ruzsaNumber 3 = 2`, `ZMod.ruzsaNumber 4 = 3`, non-vacuity and
   empty-set separation witnesses, a pigeonhole upper bound when `Fintype.card G < 2 * r`, and the
   Euclidean grid bound `ZMod.ruzsaNumber m ≤ 2 * k` for `m ≤ k ^ 2`.
3. **Jacobsthal consecutive non-residues and Chen's theorem**: evaluation of the Jacobsthal sum
   `∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1)) = -1`, existence of consecutive quadratic
   non-residues `g - 1, g` with `3 * g + 1 ≠ 0` for primes `p ≥ 7`, and the unconditional bound
   `ZMod.ruzsaNumber (2 * p ^ 2) ≤ 48` for every prime `p`.

## Main declarations

* `Set.addRepCount`, `Set.addRepCount_def`, `Set.addRepCount_coe`, `Set.addRepCount_coe_self`,
  `Set.addRepCount_comm`, `Set.addRepCount_mono`, `Set.addRepCount_pos_iff`,
  `Set.addRepCount_eq_zero_iff`, `Set.addRepCount_univ_left`, `Set.addRepCount_univ_right`,
  `Set.sum_addRepCount`, `Set.addRepCount_le_ncard`, `Set.addRepCount_addEquiv`:
  decidability-free additive representation count and its core API.
* `Set.IsBoundedAddBasis`, `Set.isBoundedAddBasis_def`, `Set.isBoundedAddBasis_iff`,
  `Set.isBoundedAddBasis_coe_iff`, `Set.not_isBoundedAddBasis_empty`:
  bounded-representation additive bases.
* `AddCommGroup.exists_isBoundedAddBasis`, `AddCommGroup.ruzsaNumber`,
  `AddCommGroup.ruzsaNumber_pos`, `AddCommGroup.ruzsaNumber_le_card`,
  `AddCommGroup.ruzsaNumber_spec`, `AddCommGroup.ruzsaNumber_le_iff`,
  `Set.IsBoundedAddBasis.ruzsaNumber_le`, `AddEquiv.ruzsaNumber_eq`:
  Ruzsa number on finite abelian groups and isomorphism invariance.
* `ZMod.ruzsaNumber`, `ZMod.ruzsaNumber_def`, `ZMod.ruzsaNumber_pos`, `ZMod.ruzsaNumber_le`,
  `ZMod.ruzsaNumber_spec`, `ZMod.ruzsaNumber_le_iff`,
  `ZMod.exists_finset_isBoundedAddBasis_ruzsaNumber`: modular Ruzsa number `R_m`.
* `ZMod.ruzsaNumber_one`, `ZMod.ruzsaNumber_two`, `ZMod.ruzsaNumber_three`,
  `ZMod.ruzsaNumber_four_le`, `ZMod.ruzsaNumber_le_two_mul_of_le_sq`:
  exact small values, sharpness witnesses, and the Euclidean grid bound.
* `ZMod.sum_quadraticChar_mul_sub_one`, `ZMod.exists_not_isSquare_consecutive`,
  `ZMod.ruzsaNumber_two_mul_sq_le_of_prime`:
  Jacobsthal sum, consecutive quadratic non-residues, and Chen's theorem `R_{2p^2} ≤ 48`.

## References

* Yuchen Ding, Lilu Zhao, *A new upper bound on Ruzsa's number on the Erd\H os-Tur\'{a}n
  conjecture*, arXiv:2307.12311 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Pointwise

namespace Set

/-! ### 1. Representation Count and Bounded Additive Bases -/

section AddRepCount

variable {G : Type*} [AddCommGroup G]

/-- The additive representation count of `n : G` as a sum `a + b = n` with `a ∈ A` and `b ∈ B`,
defined via `Set.ncard` without requiring `[DecidableEq G]`. -/
noncomputable def addRepCount (A B : Set G) (n : G) : ℕ :=
  ({p : G × G | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}).ncard

/-- Definitional unfolding of `Set.addRepCount`. -/
theorem addRepCount_def (A B : Set G) (n : G) :
    addRepCount A B n = ({p : G × G | p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n}).ncard :=
  rfl

/-- On finite sets coerced to `Set G`, `Set.addRepCount` coincides with `Finset.addConvolution`. -/
@[simp, grind =]
theorem addRepCount_coe [DecidableEq G] (A B : Finset G) (n : G) :
    addRepCount (A : Set G) (B : Set G) n = A.addConvolution B n := by
  rw [addRepCount_def, ← Finset.card_add_eq]
  have hcoe : {p : G × G | p.1 ∈ (A : Set G) ∧ p.2 ∈ (B : Set G) ∧ p.1 + p.2 = n} =
      (((A ×ˢ B).filter fun p ↦ p.1 + p.2 = n : Finset (G × G)) : Set (G × G)) := by
    ext p
    simp [Finset.mem_product, and_assoc]
  rw [hcoe, Set.ncard_coe_finset]

/-- Bridge between `Set.addRepCount` on `(A : Set G)` and `Finset.addRepCount 2 A n` from
`PaperLib.Combinatorics.Additive.HigherSidon`. -/
theorem addRepCount_coe_self [DecidableEq G] (A : Finset G) (n : G) :
    addRepCount (A : Set G) (A : Set G) n = Finset.addRepCount 2 A n := by
  rw [addRepCount_coe, Finset.addRepCount_two_eq_addConvolution]

/-- Symmetry of `Set.addRepCount` in its two set arguments. -/
theorem addRepCount_comm (A B : Set G) (n : G) :
    addRepCount A B n = addRepCount B A n := by
  rw [addRepCount_def, addRepCount_def]
  refine Set.ncard_congr (fun p _ ↦ (p.2, p.1)) (fun p hp ↦ ?_) ?_ ?_
  · exact ⟨hp.2.1, hp.1, (add_comm p.2 p.1).trans hp.2.2⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.2 hab.1
  · rintro ⟨b, a⟩ hb
    exact ⟨(a, b), ⟨hb.2.1, hb.1, (add_comm a b).trans hb.2.2⟩, rfl⟩

/-- When the second factor is `Set.univ`, `Set.addRepCount A Set.univ n` equals `A.ncard`. -/
theorem addRepCount_univ_right (A : Set G) (n : G) :
    addRepCount A Set.univ n = A.ncard := by
  rw [addRepCount_def]
  refine Set.ncard_congr (fun p _ ↦ p.1) (fun p hp ↦ hp.1) ?_ ?_
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨_, _, h₁⟩ ⟨_, _, h₂⟩ ha
    dsimp only at ha
    subst ha
    have hb : b₁ = b₂ := add_left_cancel (h₁.trans h₂.symm)
    rw [hb]
  · intro a ha
    exact ⟨(a, n - a), ⟨ha, Set.mem_univ _, add_sub_cancel a n⟩, rfl⟩

/-- When the first factor is `Set.univ`, `Set.addRepCount Set.univ B n` equals `B.ncard`. -/
theorem addRepCount_univ_left (B : Set G) (n : G) :
    addRepCount Set.univ B n = B.ncard := by
  rw [addRepCount_comm, addRepCount_univ_right]

/-- An additive group isomorphism preserves `Set.addRepCount`. -/
theorem addRepCount_addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    (A B : Set G) (n : G) :
    addRepCount (e '' A) (e '' B) (e n) = addRepCount A B n := by
  rw [addRepCount_def, addRepCount_def]
  symm
  refine Set.ncard_congr (fun p _ ↦ (e p.1, e p.2)) (fun p hp ↦ ?_) ?_ ?_
  · exact ⟨Set.mem_image_of_mem e hp.1, Set.mem_image_of_mem e hp.2.1, by
      rw [← map_add, hp.2.2]⟩
  · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ _ _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (e.injective hab.1) (e.injective hab.2)
  · rintro ⟨y₁, y₂⟩ ⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hsum⟩
    exact ⟨(a, b), ⟨ha, hb, e.injective (by rw [map_add, hsum])⟩, rfl⟩

section Finite

variable [Finite G]

/-- Monotonicity of `Set.addRepCount` under subset inclusion in finite abelian groups. -/
theorem addRepCount_mono {A₁ A₂ B₁ B₂ : Set G} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) (n : G) :
    addRepCount A₁ B₁ n ≤ addRepCount A₂ B₂ n := by
  rw [addRepCount_def, addRepCount_def]
  exact Set.ncard_le_ncard (fun p hp ↦ ⟨hA hp.1, hB hp.2.1, hp.2.2⟩)

/-- `0 < addRepCount A B n` if and only if `n` lies in the pointwise sumset `A + B`. -/
theorem addRepCount_pos_iff {A B : Set G} {n : G} :
    0 < addRepCount A B n ↔ n ∈ A + B := by
  rw [addRepCount_def, Set.ncard_pos]
  refine ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2⟩,
    fun ⟨a, ha, b, hb, hab⟩ ↦ ⟨(a, b), ha, hb, hab⟩⟩

/-- `addRepCount A B n = 0` if and only if `n` does not lie in `A + B`. -/
theorem addRepCount_eq_zero_iff {A B : Set G} {n : G} :
    addRepCount A B n = 0 ↔ n ∉ A + B := by
  rw [← not_ne_iff, ← Nat.pos_iff_ne_zero, addRepCount_pos_iff]

/-- Upper bound `addRepCount A B n ≤ A.ncard` in a finite abelian group. -/
theorem addRepCount_le_ncard (A B : Set G) (n : G) :
    addRepCount A B n ≤ A.ncard := by
  calc
    addRepCount A B n ≤ addRepCount A Set.univ n :=
      addRepCount_mono Subset.rfl (Set.subset_univ B) n
    _ = A.ncard := addRepCount_univ_right A n

/-- Upper bound `addRepCount A B n ≤ B.ncard` in a finite abelian group. -/
theorem addRepCount_le_ncard_right (A B : Set G) (n : G) :
    addRepCount A B n ≤ B.ncard := by
  rw [addRepCount_comm]
  exact addRepCount_le_ncard B A n

end Finite

/-- Summing `Set.addRepCount A B n` over all `n : G` equals `A.ncard * B.ncard`. -/
theorem sum_addRepCount [Fintype G] (A B : Set G) :
    ∑ n : G, addRepCount A B n = A.ncard * B.ncard := by
  classical
  let Af : Finset G := A.toFinset
  let Bf : Finset G := B.toFinset
  have hA : (Af : Set G) = A := Set.coe_toFinset A
  have hB : (Bf : Set G) = B := Set.coe_toFinset B
  rw [← hA, ← hB]
  simp_rw [addRepCount_coe, Set.ncard_coe_finset, ← Finset.card_add_eq]
  exact (Finset.sum_card_fiberwise_eq_card_filter (Af ×ˢ Bf) Finset.univ
    (fun ab ↦ ab.1 + ab.2)).trans (by simp)

end AddRepCount

section BoundedAddBasis

variable {G : Type*} [AddCommGroup G]

/-- A subset `A : Set G` is an `r`-bounded additive basis if every `n : G` has at least `1` and at
most `r` ordered representations `a + b = n` with `a, b ∈ A`. -/
def IsBoundedAddBasis (A : Set G) (r : ℕ) : Prop :=
  ∀ n : G, 1 ≤ addRepCount A A n ∧ addRepCount A A n ≤ r

/-- Definitional unfolding of `Set.IsBoundedAddBasis`. -/
theorem isBoundedAddBasis_def (A : Set G) (r : ℕ) :
    IsBoundedAddBasis A r = ∀ n : G, 1 ≤ addRepCount A A n ∧ addRepCount A A n ≤ r :=
  rfl

/-- Logical characterization of `Set.IsBoundedAddBasis`. -/
@[grind =]
theorem isBoundedAddBasis_iff {A : Set G} {r : ℕ} :
    IsBoundedAddBasis A r ↔ ∀ n : G, 1 ≤ addRepCount A A n ∧ addRepCount A A n ≤ r :=
  Iff.rfl

/-- Finite-set characterization of `Set.IsBoundedAddBasis` in terms of `Finset.addConvolution`. -/
theorem isBoundedAddBasis_coe_iff [DecidableEq G] (A : Finset G) (r : ℕ) :
    IsBoundedAddBasis (A : Set G) r ↔
      ∀ n : G, 1 ≤ A.addConvolution A n ∧ A.addConvolution A n ≤ r := by
  simp [isBoundedAddBasis_iff]

/-- Increasing the upper bound `r` preserves `Set.IsBoundedAddBasis`. -/
theorem IsBoundedAddBasis.mono_bound {A : Set G} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hA : IsBoundedAddBasis A r₁) : IsBoundedAddBasis A r₂ :=
  fun n ↦ ⟨(hA n).1, (hA n).2.trans hr⟩

/-- An additive group isomorphism preserves `Set.IsBoundedAddBasis`. -/
theorem IsBoundedAddBasis.addEquiv {H : Type*} [AddCommGroup H] (e : G ≃+ H)
    {A : Set G} {r : ℕ} (hA : IsBoundedAddBasis A r) :
    IsBoundedAddBasis (e '' A) r := by
  intro m
  have hm := hA (e.symm m)
  rw [← addRepCount_addEquiv e A A (e.symm m), e.apply_symm_apply] at hm
  exact hm

/-- The empty set is never a bounded additive basis for any bound `r`. -/
theorem not_isBoundedAddBasis_empty (r : ℕ) :
    ¬ IsBoundedAddBasis (∅ : Set G) r := by
  intro h
  have h0 := (h 0).1
  have hempty : ({p : G × G | p.1 ∈ (∅ : Set G) ∧ p.2 ∈ (∅ : Set G) ∧ p.1 + p.2 = 0}) = ∅ := by
    ext p
    simp
  rw [addRepCount_def, hempty, Set.ncard_empty] at h0
  omega

/-- No subset can be a `0`-bounded additive basis. -/
theorem not_isBoundedAddBasis_zero (A : Set G) :
    ¬ IsBoundedAddBasis A 0 := by
  intro h
  have h0 := h 0
  omega

/-- The whole group `Set.univ` is a `Fintype.card G`-bounded additive basis of any finite abelian
group `G`. -/
theorem isBoundedAddBasis_univ [Fintype G] :
    IsBoundedAddBasis (Set.univ : Set G) (Fintype.card G) := by
  intro n
  rw [addRepCount_univ_left, Set.ncard_univ, Nat.card_eq_fintype_card]
  exact ⟨Fintype.card_pos, le_rfl⟩

end BoundedAddBasis

end Set

namespace AddCommGroup

/-! ### 2. Ruzsa Number on Finite Abelian Groups -/

/-- Every finite abelian group admits a bounded-representation additive basis (witnessed by
`Set.univ` with bound `Fintype.card G`). -/
theorem exists_isBoundedAddBasis (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ r : ℕ, ∃ A : Set G, A.IsBoundedAddBasis r := by
  have hft : Fintype G := Fintype.ofFinite G
  exact ⟨Fintype.card G, Set.univ, Set.isBoundedAddBasis_univ⟩

/-- The **Ruzsa number** `R(G)` of a finite abelian group `G`: the least natural number `r` for
which there exists an `r`-bounded additive basis `A ⊆ G`. -/
noncomputable def ruzsaNumber (G : Type*) [AddCommGroup G] [Fintype G] : ℕ := by
  classical exact Nat.find (exists_isBoundedAddBasis G)

section RuzsaNumberAPI

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- There exists a subset `A ⊆ G` realizing the Ruzsa number `AddCommGroup.ruzsaNumber G`. -/
theorem ruzsaNumber_spec :
    ∃ A : Set G, A.IsBoundedAddBasis (ruzsaNumber G) := by
  classical exact Nat.find_spec (exists_isBoundedAddBasis G)

/-- `AddCommGroup.ruzsaNumber G` is strictly positive for every finite abelian group `G`. -/
theorem ruzsaNumber_pos : 0 < ruzsaNumber G := by
  obtain ⟨A, hA⟩ := ruzsaNumber_spec (G := G)
  have h0 := hA 0
  omega

/-- Upper bound `AddCommGroup.ruzsaNumber G ≤ Fintype.card G`. -/
theorem ruzsaNumber_le_card : ruzsaNumber G ≤ Fintype.card G := by
  classical exact Nat.find_le ⟨Set.univ, Set.isBoundedAddBasis_univ⟩

/-- Threshold characterization: `ruzsaNumber G ≤ r` if and only if `G` admits an `r`-bounded
additive basis. -/
theorem ruzsaNumber_le_iff {r : ℕ} :
    ruzsaNumber G ≤ r ↔ ∃ A : Set G, A.IsBoundedAddBasis r := by
  refine ⟨fun hr ↦ ?_, fun h ↦ by classical exact Nat.find_le h⟩
  obtain ⟨A, hA⟩ := ruzsaNumber_spec (G := G)
  exact ⟨A, hA.mono_bound hr⟩

/-- Any `r`-bounded additive basis of `G` witnesses `AddCommGroup.ruzsaNumber G ≤ r`. -/
theorem _root_.Set.IsBoundedAddBasis.ruzsaNumber_le {A : Set G} {r : ℕ}
    (hA : A.IsBoundedAddBasis r) : ruzsaNumber G ≤ r :=
  ruzsaNumber_le_iff.mpr ⟨A, hA⟩

/-- Pigeonhole upper bound: if `Fintype.card G < 2 * r` and `r ≤ Fintype.card G`, then
`AddCommGroup.ruzsaNumber G ≤ r`. -/
theorem ruzsaNumber_le_of_card_lt_two_mul {r : ℕ} (hlt : Fintype.card G < 2 * r)
    (hle : r ≤ Fintype.card G) : ruzsaNumber G ≤ r := by
  classical
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset G))
    (by simpa using hle)
  have hbasis : (A : Set G).IsBoundedAddBasis r := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro n
    refine ⟨?_, (Finset.addConvolution_le_card_left).trans hAcard.le⟩
    rw [← Finset.card_inter_vadd_neg]
    have hunion : #(A ∪ (n +ᵥ (-A))) ≤ Fintype.card G :=
      (Finset.card_le_univ _).trans_eq rfl
    have hsum := Finset.card_union_add_card_inter A (n +ᵥ (-A))
    have hcard_trans : #(n +ᵥ (-A)) = r := by
      rw [Finset.card_vadd_finset, Finset.card_neg, hAcard]
    omega
  exact hbasis.ruzsaNumber_le

end RuzsaNumberAPI

end AddCommGroup

/-- Isomorphic finite abelian groups have equal Ruzsa numbers. -/
theorem AddEquiv.ruzsaNumber_eq {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] (e : G ≃+ H) :
    AddCommGroup.ruzsaNumber G = AddCommGroup.ruzsaNumber H := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, hB⟩ := AddCommGroup.ruzsaNumber_spec (G := H)
    exact (hB.addEquiv e.symm).ruzsaNumber_le
  · obtain ⟨A, hA⟩ := AddCommGroup.ruzsaNumber_spec (G := G)
    exact (hA.addEquiv e).ruzsaNumber_le

namespace ZMod

/-! ### 3. Modular Ruzsa Number `ZMod.ruzsaNumber`, Small Values, and Grid Bound -/

/-- The modular Ruzsa number `R_m := AddCommGroup.ruzsaNumber (ZMod m)` for `m ≥ 1`. -/
noncomputable def ruzsaNumber (m : ℕ) [NeZero m] : ℕ :=
  AddCommGroup.ruzsaNumber (ZMod m)

/-- Definitional unfolding of `ZMod.ruzsaNumber`. -/
theorem ruzsaNumber_def (m : ℕ) [NeZero m] :
    ruzsaNumber m = AddCommGroup.ruzsaNumber (ZMod m) :=
  rfl

/-- `ZMod.ruzsaNumber m` is strictly positive for all `m ≥ 1`. -/
theorem ruzsaNumber_pos (m : ℕ) [NeZero m] : 0 < ruzsaNumber m :=
  AddCommGroup.ruzsaNumber_pos

/-- Trivial upper bound `ZMod.ruzsaNumber m ≤ m`. -/
theorem ruzsaNumber_le (m : ℕ) [NeZero m] : ruzsaNumber m ≤ m := by
  simpa [ruzsaNumber_def, ZMod.card] using AddCommGroup.ruzsaNumber_le_card (G := ZMod m)

/-- Existence of a subset of `ZMod m` realizing `ZMod.ruzsaNumber m`. -/
theorem ruzsaNumber_spec (m : ℕ) [NeZero m] :
    ∃ A : Set (ZMod m), A.IsBoundedAddBasis (ruzsaNumber m) :=
  AddCommGroup.ruzsaNumber_spec

/-- Threshold characterization of `ZMod.ruzsaNumber m ≤ r`. -/
theorem ruzsaNumber_le_iff (m r : ℕ) [NeZero m] :
    ruzsaNumber m ≤ r ↔ ∃ A : Set (ZMod m), A.IsBoundedAddBasis r :=
  AddCommGroup.ruzsaNumber_le_iff

/-- Existence of a `Finset (ZMod m)` realizing `ZMod.ruzsaNumber m`. -/
theorem exists_finset_isBoundedAddBasis_ruzsaNumber (m : ℕ) [NeZero m] :
    ∃ A : Finset (ZMod m), (A : Set (ZMod m)).IsBoundedAddBasis (ruzsaNumber m) := by
  classical
  obtain ⟨S, hS⟩ := ruzsaNumber_spec m
  refine ⟨S.toFinset, ?_⟩
  simpa using hS

/-- Exact value `ZMod.ruzsaNumber 1 = 1`. -/
@[simp]
theorem ruzsaNumber_one : ruzsaNumber 1 = 1 := by
  have hpos := ruzsaNumber_pos 1
  have hle := ruzsaNumber_le 1
  omega

/-- Lower bound `2 ≤ ZMod.ruzsaNumber m` whenever `2 ≤ m`. -/
theorem two_le_ruzsaNumber {m : ℕ} [NeZero m] (hm : 2 ≤ m) : 2 ≤ ruzsaNumber m := by
  obtain ⟨A, hA⟩ := exists_finset_isBoundedAddBasis_ruzsaNumber m
  rw [Set.isBoundedAddBasis_coe_iff] at hA
  have hsum_ge : m ≤ ∑ n : ZMod m, A.addConvolution A n := by
    calc
      m = ∑ _n : ZMod m, 1 := by simp [ZMod.card]
      _ ≤ ∑ n : ZMod m, A.addConvolution A n := Finset.sum_le_sum fun n _ ↦ (hA n).1
  have hsum_eq : ∑ n : ZMod m, A.addConvolution A n = #A * #A := by
    simp_rw [← Set.addRepCount_coe]
    simpa [Set.ncard_coe_finset] using Set.sum_addRepCount (A : Set (ZMod m)) (A : Set (ZMod m))
  have hcard : 1 < #A := by
    by_contra hle
    have hle1 : #A ≤ 1 := by omega
    have hsq : #A * #A ≤ 1 := (Nat.mul_le_mul hle1 hle1).trans_eq (mul_one 1)
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
  have h2_le : 2 ≤ A.addConvolution A (a + b) := by
    rw [← Finset.card_add_eq]
    have hsub : {(a, b), (b, a)} ⊆ (A ×ˢ A).filter fun p ↦ p.1 + p.2 = a + b := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_filter, Finset.mem_product]
      rcases hp with rfl | rfl
      · exact ⟨⟨ha, hb⟩, rfl⟩
      · exact ⟨⟨hb, ha⟩, add_comm b a⟩
    have hne : (a, b) ≠ (b, a) := fun h ↦ hab (congrArg Prod.fst h)
    calc
      2 = #({(a, b), (b, a)} : Finset (ZMod m × ZMod m)) := (Finset.card_pair hne).symm
      _ ≤ #((A ×ˢ A).filter fun p ↦ p.1 + p.2 = a + b) := Finset.card_le_card hsub
  exact h2_le.trans (hA (a + b)).2

/-- Exact value `ZMod.ruzsaNumber 2 = 2`. -/
@[simp]
theorem ruzsaNumber_two : ruzsaNumber 2 = 2 :=
  le_antisymm (ruzsaNumber_le 2) (two_le_ruzsaNumber le_rfl)

/-- Exact value `ZMod.ruzsaNumber 3 = 2`. -/
@[simp]
theorem ruzsaNumber_three : ruzsaNumber 3 = 2 := by
  refine le_antisymm ?_ (two_le_ruzsaNumber (by decide))
  have hbasis : (({0, 1} : Finset (ZMod 3)) : Set (ZMod 3)).IsBoundedAddBasis 2 := by
    rw [Set.isBoundedAddBasis_coe_iff]
    decide
  exact hbasis.ruzsaNumber_le

/-- Exact value `ZMod.ruzsaNumber 4 = 3`. -/
theorem ruzsaNumber_four : ruzsaNumber 4 = 3 := by
  refine le_antisymm ?_ ?_
  · have hbasis : (({0, 1, 2} : Finset (ZMod 4)) : Set (ZMod 4)).IsBoundedAddBasis 3 := by
      rw [Set.isBoundedAddBasis_coe_iff]
      decide
    exact hbasis.ruzsaNumber_le
  · obtain ⟨A, hA⟩ := exists_finset_isBoundedAddBasis_ruzsaNumber 4
    rw [Set.isBoundedAddBasis_coe_iff] at hA
    have hcard : 3 ≤ #A := by
      by_contra hlt
      have hsum_card : #(A + A) ≤ 3 := by
        rcases le_or_gt #A 1 with h1 | h2
        · rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
          · simp
          · have hsub : A + A ⊆ {a + a} := by
              intro x hx
              obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
              rw [Finset.mem_singleton, Finset.card_le_one.mp h1 u hu a ha,
                Finset.card_le_one.mp h1 v hv a ha]
            exact (Finset.card_le_card hsub).trans (by simp)
        · have hA2 : #A = 2 := by omega
          obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hA2
          have hsub : ({a, b} : Finset (ZMod 4)) + {a, b} ⊆ {a + a, a + b, b + b} := by
            intro x hx
            obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv ⊢
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl (add_comm _ _))
            · exact Or.inr (Or.inr rfl)
          exact (Finset.card_le_card hsub).trans (by
            refine (Finset.card_insert_le _ _).trans ?_
            refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
            simp)
      have huniv : A + A = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro n
        exact Finset.addConvolution_pos.mp (lt_of_lt_of_le (by decide) (hA n).1)
      rw [huniv, Finset.card_univ, ZMod.card] at hsum_card
      omega
    have hsum_eq : ∑ n : ZMod 4, A.addConvolution A n = #A * #A := by
      simp_rw [← Set.addRepCount_coe]
      simpa [Set.ncard_coe_finset] using Set.sum_addRepCount (A : Set (ZMod 4)) (A : Set (ZMod 4))
    by_contra hr
    have hsum_le : ∑ n : ZMod 4, A.addConvolution A n ≤ 8 := by
      calc
        ∑ n : ZMod 4, A.addConvolution A n ≤ ∑ _n : ZMod 4, 2 :=
          Finset.sum_le_sum fun n _ ↦ (hA n).2.trans (by omega)
        _ = 8 := by simp [ZMod.card]
    have hsq : 9 ≤ #A * #A := Nat.mul_le_mul hcard hcard
    omega

/-- Non-vacuity witness showing `ZMod.ruzsaNumber 4 ≤ 3 < 4`. -/
theorem ruzsaNumber_four_le : ruzsaNumber 4 ≤ 3 :=
  ruzsaNumber_four.le

/-- **Euclidean grid upper bound**: whenever `0 < k` and `m ≤ k ^ 2`, we have
`ZMod.ruzsaNumber m ≤ 2 * k`. -/
theorem ruzsaNumber_le_two_mul_of_le_sq {m k : ℕ} [NeZero m] (hk : 0 < k) (hm : m ≤ k ^ 2) :
    ruzsaNumber m ≤ 2 * k := by
  let S : Finset ℕ := Finset.range (k + 1) ∪ (Finset.Icc 2 k).image (· * k)
  let A : Finset (ZMod m) := S.image ((↑) : ℕ → ZMod m)
  have hS_card : #S ≤ 2 * k := by
    calc
      #S ≤ #(Finset.range (k + 1)) + #((Finset.Icc 2 k).image (· * k)) :=
        Finset.card_union_le _ _
      _ ≤ (k + 1) + #(Finset.Icc 2 k) := by
        rw [Finset.card_range]
        exact Nat.add_le_add_left Finset.card_image_le _
      _ = (k + 1) + (k - 1) := by rw [Nat.card_Icc]; omega
      _ = 2 * k := by omega
  have hA_card : #A ≤ 2 * k := Finset.card_image_le.trans hS_card
  have hbasis : (A : Set (ZMod m)).IsBoundedAddBasis (2 * k) := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro n
    refine ⟨?_, Finset.addConvolution_le_card_left.trans hA_card⟩
    refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
    have hn_lt : n.val < k * k := (ZMod.val_lt n).trans_le (hm.trans_eq (sq k))
    let q : ℕ := n.val / k
    let r : ℕ := n.val % k
    have hq_lt : q < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr_lt : r < k := Nat.mod_lt n.val hk
    have hr_mem : (r : ZMod m) ∈ A :=
      Finset.mem_image_of_mem _ (Finset.mem_union_left _ (Finset.mem_range.mpr (by omega)))
    have hdecomp : k * q + r = n.val := Nat.div_add_mod n.val k
    rcases q with _ | _ | q'
    · refine ⟨((0 : ℕ) : ZMod m), Finset.mem_image_of_mem _
        (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.zero_lt_succ k))),
        (r : ZMod m), hr_mem, ?_⟩
      rw [Nat.cast_zero, zero_add]
      have hnr : r = n.val := by rw [mul_zero, zero_add] at hdecomp; exact hdecomp
      rw [hnr, ZMod.natCast_zmod_val]
    · refine ⟨(k : ZMod m), Finset.mem_image_of_mem _
        (Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_succ_self k))),
        (r : ZMod m), hr_mem, ?_⟩
      have hnr : k + r = n.val := by simpa using hdecomp
      rw [← Nat.cast_add, hnr, ZMod.natCast_zmod_val]
    · have hq_mem : q' + 2 ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨Nat.le_add_left 2 q', hq_lt.le⟩
      refine ⟨(((q' + 2) * k : ℕ) : ZMod m), Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq_mem)),
        (r : ZMod m), hr_mem, ?_⟩
      have hnr : (q' + 2) * k + r = n.val := by rwa [mul_comm]
      rw [← Nat.cast_add, hnr, ZMod.natCast_zmod_val]
  exact hbasis.ruzsaNumber_le

/-! ### 4. Jacobsthal Sum and Consecutive Quadratic Non-Residues -/

section Jacobsthal

/-- Evaluation of the Jacobsthal sum `∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1)) = -1`
for any odd prime `p`. -/
theorem sum_quadraticChar_mul_sub_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) (x * (x - 1)) = -1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by
    rwa [ZMod.ringChar_zmod_n]
  let σ : ZMod p ≃ ZMod p := (Equiv.inv (ZMod p)).trans (Equiv.subLeft (1 : ZMod p))
  have hσ_sum : ∑ x : ZMod p, quadraticChar (ZMod p) (σ x) = 0 := by
    rw [Equiv.sum_comp σ, quadraticChar_sum_zero hF]
  have hterm : ∀ x : ZMod p,
      quadraticChar (ZMod p) (x * (x - 1)) =
        quadraticChar (ZMod p) (σ x) - if x = 0 then 1 else 0 := fun x ↦ by
    by_cases hx : x = 0
    · subst hx
      simp [σ]
    · have hfac : x * (x - 1) = x ^ 2 * σ x := by
        dsimp [σ]
        rw [Equiv.subLeft_apply, Equiv.inv_apply, mul_sub, mul_one, sq, mul_sub, mul_one,
          mul_assoc, mul_inv_cancel₀ hx, mul_one]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim), sub_zero, hfac, map_mul,
        quadraticChar_sq_one' hx, one_mul]
  simp_rw [hterm, Finset.sum_sub_distrib, hσ_sum, zero_sub, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

private lemma exists_not_isSquare_consecutive_seven :
    ∃ g : ZMod 7, g ≠ 0 ∧ ¬ IsSquare g ∧ ¬ IsSquare (g - 1) ∧ 3 * g + 1 ≠ 0 := by
  refine ⟨(6 : ZMod 7), by decide, ?_, ?_, by decide⟩
  · rintro ⟨r, hr⟩
    fin_cases r <;> cases hr
  · rintro ⟨r, hr⟩
    fin_cases r <;> cases hr

/-- **Jacobsthal consecutive quadratic non-residue lemma**: for every prime `p ≥ 7`, there exists
`g : ZMod p` such that `g ≠ 0`, `¬ IsSquare g`, `¬ IsSquare (g - 1)`, and `3 * g + 1 ≠ 0`. -/
theorem exists_not_isSquare_consecutive (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∃ g : ZMod p, g ≠ 0 ∧ ¬ IsSquare g ∧ ¬ IsSquare (g - 1) ∧ 3 * g + 1 ≠ 0 := by
  by_cases hp_eq : p = 7
  · subst hp_eq
    exact exists_not_isSquare_consecutive_seven
  · have hp_prime : p.Prime := Fact.out
    have hp11 : 11 ≤ p := by
      by_contra hlt
      have h8 : p = 8 ∨ p = 9 ∨ p = 10 := by omega
      rcases h8 with rfl | rfl | rfl <;> exact absurd hp_prime (by decide)
    have hnz : NeZero p := ⟨hp_prime.ne_zero⟩
    have hF : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      omega
    have h3 : (3 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
      have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hdvd
      omega
    let χ : ZMod p → ℤ := quadraticChar (ZMod p)
    let f : ZMod p → ℤ := fun x ↦ (1 - χ x) * (1 - χ (x - 1))
    have hχ_bounds : ∀ x : ZMod p, -1 ≤ χ x ∧ χ x ≤ 1 := fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp [χ]
      · rcases quadraticChar_dichotomy hx with h | h <;> simp [χ, h]
    have hf_bounds : ∀ x : ZMod p, 0 ≤ f x ∧ f x ≤ 4 := fun x ↦ by
      have hx1 := hχ_bounds x
      have hx2 := hχ_bounds (x - 1)
      dsimp [f]
      exact ⟨by nlinarith, by nlinarith⟩
    have hsum_total : ∑ x : ZMod p, f x = (p : ℤ) - 1 := by
      have hexp : ∀ x : ZMod p, f x = 1 - χ x - χ (x - 1) + χ (x * (x - 1)) := fun x ↦ by
        dsimp [f, χ]
        rw [map_mul]
        ring
      have hsum1 : ∑ _x : ZMod p, (1 : ℤ) = (p : ℤ) := by
        simp [ZMod.card]
      have hsum2 : ∑ x : ZMod p, χ x = 0 := quadraticChar_sum_zero hF
      have hsum3 : ∑ x : ZMod p, χ (x - 1) = 0 := by
        change ∑ x : ZMod p, χ (Equiv.subRight (1 : ZMod p) x) = 0
        rw [Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) χ]
        exact quadraticChar_sum_zero hF
      have hsum4 : ∑ x : ZMod p, χ (x * (x - 1)) = -1 :=
        sum_quadraticChar_mul_sub_one p (by omega)
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum1, hsum2, hsum3, hsum4]
      ring
    let inv3 : ZMod p := -(3 : ZMod p)⁻¹
    let bad : Finset (ZMod p) := {0, 1, inv3}
    have hsum_ins : ∀ (a : ZMod p) (s : Finset (ZMod p)),
        ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := fun a s ↦ by
      by_cases ha : a ∈ s
      · rw [Finset.insert_eq_of_mem ha]
        linarith [(hf_bounds a).1]
      · rw [Finset.sum_insert ha]
    have hf0 : f 0 ≤ 2 := by
      have hneg := hχ_bounds (-1)
      dsimp [f, χ]
      rw [zero_sub, quadraticChar_zero]
      linarith
    have hf1 : f 1 = 0 := by
      dsimp [f, χ]
      simp
    have hsum_bad : ∑ x ∈ bad, f x ≤ 6 := by
      have hi1 := hsum_ins 0 {1, inv3}
      have hi2 := hsum_ins 1 {inv3}
      have hs1 : ∑ x ∈ ({inv3} : Finset (ZMod p)), f x = f inv3 := Finset.sum_singleton f inv3
      have hbad_eq : bad = insert (0 : ZMod p) {1, inv3} := rfl
      rw [hbad_eq]
      calc
        ∑ x ∈ insert (0 : ZMod p) {1, inv3}, f x
          ≤ f 0 + ∑ x ∈ ({1, inv3} : Finset (ZMod p)), f x := hi1
        _ ≤ f 0 + (f 1 + ∑ x ∈ ({inv3} : Finset (ZMod p)), f x) := by gcongr
        _ = f 0 + f 1 + f inv3 := by rw [hs1, add_assoc]
        _ ≤ 2 + 0 + 4 := by linarith [hf0, hf1, (hf_bounds inv3).2]
        _ = 6 := by norm_num
    have hsum_good : 0 < ∑ x ∈ Finset.univ \ bad, f x := by
      have hsplit := Finset.sum_sdiff (f := f) (Finset.subset_univ bad)
      rw [hsum_total] at hsplit
      linarith
    obtain ⟨g, hg_mem, hg_pos⟩ : ∃ g ∈ Finset.univ \ bad, 0 < f g := by
      by_contra hno
      push Not at hno
      have hle : ∑ x ∈ Finset.univ \ bad, f x ≤ 0 :=
        Finset.sum_nonpos fun x hx ↦ hno x hx
      omega
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hg_mem
    have hg0 : g ≠ 0 := fun h ↦ hg_mem (by simp [bad, h])
    have hg1 : g ≠ 1 := fun h ↦ hg_mem (by simp [bad, h])
    have hginv : g ≠ inv3 := fun h ↦ hg_mem (by simp [bad, h])
    have h3g1 : 3 * g + 1 ≠ 0 := by
      intro h0
      apply hginv
      dsimp [inv3]
      have hmul : 3 * g = -1 := eq_neg_of_add_eq_zero_left h0
      calc
        g = (3 : ZMod p)⁻¹ * (3 * g) := by rw [← mul_assoc, inv_mul_cancel₀ h3, one_mul]
        _ = (3 : ZMod p)⁻¹ * (-1) := by rw [hmul]
        _ = -(3 : ZMod p)⁻¹ := by ring
    have hg_sq : ¬ IsSquare g := by
      rw [← quadraticChar_neg_one_iff_not_isSquare]
      rcases quadraticChar_dichotomy hg0 with h | h
      · exfalso
        have hfg0 : f g = 0 := by
          dsimp [f, χ]
          rw [h]
          norm_num
        omega
      · exact h
    have hg1_sq : ¬ IsSquare (g - 1) := by
      rw [← quadraticChar_neg_one_iff_not_isSquare]
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hg1) with h | h
      · exfalso
        have hfg0 : f g = 0 := by
          dsimp [f, χ]
          rw [h]
          norm_num
        omega
      · exact h
    exact ⟨g, hg0, hg_sq, hg1_sq, h3g1⟩

end Jacobsthal

/-! ### 5. Chen's Theorem 1: `ZMod.ruzsaNumber (2 * p ^ 2) ≤ 48` -/

section ChenTheorem

private lemma quad_complete_square_special {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {a b : F} (hab_ne : a + b ≠ 0) (hab_rel : 2 * a * b = a + b) (u x : F) :
    a * x ^ 2 + b * (u - x) ^ 2 = (a + b) * (x - b / (a + b) * u) ^ 2 + u ^ 2 / 2 := by
  have h12 : b ^ 2 / (a + b) + 1 / 2 = b := by
    have hhalf : (1 : F) / 2 = a * b / (a + b) := by
      field_simp [h2, hab_ne]
      exact hab_rel.symm
    rw [hhalf, ← add_div]
    field_simp [hab_ne]
    ring
  calc
    a * x ^ 2 + b * (u - x) ^ 2
      = (a + b) * x ^ 2 - 2 * b * u * x + b * u ^ 2 := by ring
    _ = (a + b) * x ^ 2 - 2 * b * u * x + (b ^ 2 / (a + b) + 1 / 2) * u ^ 2 := by rw [h12]
    _ = (a + b) * (x - b / (a + b) * u) ^ 2 + u ^ 2 / 2 := by
      field_simp [hab_ne]
      ring

private lemma card_filter_quad_le_two {p : ℕ} [Fact p.Prime] {a b d : ZMod p}
    (hab : a + b ≠ 0) (u : ZMod p) :
    #(Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 + b * (u - x) ^ 2 = d) ≤ 2 := by
  classical
  let P : Polynomial (ZMod p) :=
    Polynomial.C (a + b) * Polynomial.X ^ 2 -
      Polynomial.C (2 * b * u) * Polynomial.X + Polynomial.C (b * u ^ 2 - d)
  have hP_coeff : P.coeff 2 = a + b := by
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP_coeff
    exact hab hP_coeff.symm
  have hP_deg : P.natDegree ≤ 2 := by
    dsimp [P]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by
      simp only [Polynomial.natDegree_C, Nat.zero_le]))
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.natDegree_C_mul_X_pow_le (a + b) 2
    · rw [← pow_one (Polynomial.X : Polynomial (ZMod p))]
      exact (Polynomial.natDegree_C_mul_X_pow_le (2 * b * u) 1).trans (by decide)
  have hsub : (Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 + b * (u - x) ^ 2 = d).val ⊆
      P.roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_filter] at hx
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    have heval : P.eval x = a * x ^ 2 + b * (u - x) ^ 2 - d := by
      simp [P]
      ring
    rw [heval, hx.2, sub_self]
  exact (Polynomial.card_le_degree_of_subset_roots hsub).trans hP_deg

private lemma card_filter_sq_eq_le_two {p : ℕ} [Fact p.Prime] (w : ZMod p) :
    #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = w) ≤ 2 := by
  classical
  let P : Polynomial (ZMod p) := Polynomial.X ^ 2 - Polynomial.C w
  have hP_coeff : P.coeff 2 = 1 := by simp [P]
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hP_coeff
    exact one_ne_zero hP_coeff.symm
  have hP_deg : P.natDegree ≤ 2 := by
    dsimp [P]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have hsub : (Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = w).val ⊆ P.roots := by
    intro t ht
    rw [Finset.mem_val, Finset.mem_filter] at ht
    rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot]
    simp [P, ht.2]
  exact (Polynomial.card_le_degree_of_subset_roots hsub).trans hP_deg

private lemma card_filter_sq_eq_zero_of_not_isSquare {p : ℕ} [Fact p.Prime] {w : ZMod p}
    (hw : ¬ IsSquare w) :
    #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = w) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro t _ ht
  exact hw ⟨t, by simpa [sq] using ht.symm⟩

private lemma card_filter_sq_eq_zero_zero {p : ℕ} [Fact p.Prime] :
    #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = 0) = 1 := by
  have hset : Finset.univ.filter (fun t : ZMod p ↦ t ^ 2 = 0) = {0} := by
    ext t
    simp
  rw [hset, Finset.card_singleton]

private lemma card_filter_quad_special_eq {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {a b : ZMod p} (hab_ne : a + b ≠ 0) (hab_rel : 2 * a * b = a + b) (u w : ZMod p) :
    #(Finset.univ.filter fun x : ZMod p ↦ a * x ^ 2 + b * (u - x) ^ 2 = w + u ^ 2 / 2) =
      #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = w / (a + b)) := by
  refine Finset.card_nbij' (fun x ↦ x - b / (a + b) * u) (fun t ↦ t + b / (a + b) * u)
    ?_ ?_ (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hid := quad_complete_square_special h2 hab_ne hab_rel u x
    rw [hx.2] at hid
    have hmul : (a + b) * (x - b / (a + b) * u) ^ 2 = w := by linear_combination -hid
    rw [← hmul, mul_div_cancel_left₀ _ hab_ne]
  · intro t ht
    rw [Finset.mem_coe, Finset.mem_filter] at ht ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hid := quad_complete_square_special h2 hab_ne hab_rel u (t + b / (a + b) * u)
    rw [add_sub_cancel_right] at hid
    rw [hid, ht.2, mul_div_cancel₀ _ hab_ne]

private lemma eps_pair_card_le :
    ∀ (η δ k : Fin 2),
      #{e : Fin 2 × Fin 2 | δ.val + e.1.val + e.2.val = η.val + 2 * k.val} ≤
        if k = η then 1 else 2 := by
  decide

private def chenElem (p : ℕ) (c : Fin 3 → ZMod p) (i : Fin 3) (ε : Fin 2)
    (x : ZMod p) : ZMod (2 * p ^ 2) :=
  ((x.val + ε.val * p + 2 * p * (c i * x ^ 2).val : ℕ) : ZMod (2 * p ^ 2))

private def chenSet (p : ℕ) [NeZero p] (c : Fin 3 → ZMod p) : Finset (ZMod (2 * p ^ 2)) :=
  (Finset.univ : Finset (Fin 3 × Fin 2 × ZMod p)).image fun t ↦ chenElem p c t.1 t.2.1 t.2.2

private lemma zmod_two_mul_sq_decomp {p : ℕ} (n : ZMod (2 * p ^ 2)) :
    n.val % p + (n.val / p % 2) * p + 2 * p * (n.val / (2 * p)) = n.val := by
  have h1 : (n.val / p) / 2 = n.val / (2 * p) := by
    rw [Nat.div_div_eq_div_mul, mul_comm p 2]
  have h2 : (n.val / p) % 2 + 2 * ((n.val / p) / 2) = n.val / p := by
    rw [add_comm]
    exact Nat.div_add_mod (n.val / p) 2
  calc
    n.val % p + (n.val / p % 2) * p + 2 * p * (n.val / (2 * p))
      = n.val % p + ((n.val / p) % 2 + 2 * ((n.val / p) / 2)) * p := by rw [h1]; ring
    _ = n.val % p + (n.val / p) * p := by rw [h2]
    _ = p * (n.val / p) + n.val % p := by ring
    _ = n.val := Nat.div_add_mod n.val p

private lemma zmod_carry_spec {p : ℕ} [NeZero p] {u₀ : ℕ} (hu₀ : u₀ < p)
    (x₁ x₂ : ZMod p) (hsum : x₁ + x₂ = (u₀ : ZMod p)) :
    x₁.val + x₂.val = u₀ + ((x₁.val + x₂.val) / p) * p ∧ (x₁.val + x₂.val) / p < 2 := by
  have hcast : ((x₁.val + x₂.val : ℕ) : ZMod p) = (u₀ : ZMod p) := by
    push_cast
    simpa [ZMod.natCast_zmod_val] using hsum
  have hmod : (x₁.val + x₂.val) % p = u₀ := by
    have hm := (ZMod.natCast_eq_natCast_iff _ _ p).mp hcast
    simpa [Nat.ModEq, Nat.mod_eq_of_lt hu₀] using hm
  have hdiv_lt : (x₁.val + x₂.val) / p < 2 := by
    refine Nat.div_lt_of_lt_mul ?_
    have h1 := ZMod.val_lt x₁
    have h2 := ZMod.val_lt x₂
    omega
  refine ⟨?_, hdiv_lt⟩
  calc
    x₁.val + x₂.val = p * ((x₁.val + x₂.val) / p) + (x₁.val + x₂.val) % p :=
      (Nat.div_add_mod _ p).symm
    _ = u₀ + ((x₁.val + x₂.val) / p) * p := by rw [hmod]; ring

private lemma chenElem_sum_eq {p : ℕ} [NeZero p] [NeZero (2 * p ^ 2)]
    (c : Fin 3 → ZMod p) (n : ZMod (2 * p ^ 2))
    {i j : Fin 3} {ε₁ ε₂ : Fin 2} {x₁ x₂ : ZMod p} {k : ℕ}
    (hx_sum : x₁ + x₂ = ((n.val % p : ℕ) : ZMod p))
    (hε_eq : (x₁.val + x₂.val) / p + ε₁.val + ε₂.val = (n.val / p % 2) + 2 * k)
    (hquad : c i * x₁ ^ 2 + c j * x₂ ^ 2 = ((n.val / (2 * p) : ℕ) : ZMod p) - (k : ZMod p)) :
    chenElem p c i ε₁ x₁ + chenElem p c j ε₂ x₂ = n := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  set u₀ : ℕ := n.val % p
  set η : ℕ := n.val / p % 2
  set v₀' : ℕ := n.val / (2 * p)
  obtain ⟨hcarry, _⟩ := zmod_carry_spec (Nat.mod_lt n.val hp_pos) x₁ x₂ hx_sum
  dsimp [chenElem]
  rw [← Nat.cast_add, ← ZMod.natCast_zmod_val n, ZMod.natCast_eq_natCast_iff,
    ← Int.natCast_modEq_iff, Int.modEq_iff_dvd]
  have hdiff_eq : (n.val : ℤ) - ((x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
      (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) : ℕ) : ℤ) =
      (2 * p : ℤ) * ((v₀' : ℤ) - ((k : ℤ) + (c i * x₁ ^ 2).val + (c j * x₂ ^ 2).val)) := by
    have hcZ : (x₁.val : ℤ) + x₂.val = (u₀ : ℤ) + (((x₁.val + x₂.val) / p : ℕ) : ℤ) * p := by
      exact_mod_cast hcarry
    have hεZ : (((x₁.val + x₂.val) / p : ℕ) : ℤ) + ε₁.val + ε₂.val = (η : ℤ) + 2 * k := by
      exact_mod_cast hε_eq
    have hnZ : (n.val : ℤ) = (u₀ : ℤ) + (η : ℤ) * p + 2 * p * (v₀' : ℤ) := by
      exact_mod_cast (zmod_two_mul_sq_decomp n).symm
    push_cast
    linear_combination hnZ - p * hεZ - hcZ
  have hdvd_p : (p : ℤ) ∣
      (v₀' : ℤ) - ((k : ℤ) + (c i * x₁ ^ 2).val + (c j * x₂ ^ 2).val) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    linear_combination -hquad
  obtain ⟨q, hq⟩ := hdvd_p
  refine ⟨q, ?_⟩
  rw [hdiff_eq, hq]
  push_cast
  ring

private lemma chen_lower_bound {p : ℕ} [Fact p.Prime] [NeZero (2 * p ^ 2)]
    (h2 : (2 : ZMod p) ≠ 0) {g : ZMod p} (hg0 : g ≠ 0) (hg_sq : ¬ IsSquare g)
    {c : Fin 3 → ZMod p} (hc0 : c 0 = 1) (hc12_add : c 1 + c 2 = 2 * g)
    (hc12_mul : c 1 * c 2 = g) (n : ZMod (2 * p ^ 2)) :
    1 ≤ (chenSet p c).addConvolution (chenSet p c) n := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have helem_mem : ∀ i ε x, chenElem p c i ε x ∈ chenSet p c := fun i ε x ↦
    Finset.mem_image.mpr ⟨(i, ε, x), Finset.mem_univ _, rfl⟩
  refine Nat.succ_le_of_lt (Finset.addConvolution_pos.mpr (Finset.mem_add.mpr ?_))
  let u₀ : ℕ := n.val % p
  let η : ℕ := (n.val / p) % 2
  let v₀' : ℕ := n.val / (2 * p)
  have hu₀_lt : u₀ < p := Nat.mod_lt n.val hp_pos
  have hη_lt : η < 2 := Nat.mod_lt _ (by decide)
  let k₀ : ℕ := 1 - η
  let v : ZMod p := (v₀' : ZMod p) - (k₀ : ZMod p)
  let w : ZMod p := v - (u₀ : ZMod p) ^ 2 / 2
  have hsq_or : IsSquare (w / 2) ∨ IsSquare (w / (2 * g)) := by
    by_cases hw : w = 0
    · left; rw [hw, zero_div]; exact IsSquare.zero
    · have hw2 : w / 2 ≠ 0 := div_ne_zero hw h2
      rcases quadraticChar_dichotomy hw2 with h1 | hm1
      · left; exact (quadraticChar_one_iff_isSquare hw2).mp h1
      · right
        have h2g : 2 * g ≠ 0 := mul_ne_zero h2 hg0
        have hwg : w / (2 * g) ≠ 0 := div_ne_zero hw h2g
        have hrel : w / 2 = g * (w / (2 * g)) := by field_simp [h2, hg0]
        rw [hrel, map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hg_sq] at hm1
        exact (quadraticChar_one_iff_isSquare hwg).mp (by linarith)
  have hpick_eps : ∀ δ : ℕ, δ < 2 →
      ∃ ε₁ ε₂ : Fin 2, δ + ε₁.val + ε₂.val = η + 2 * k₀ := by
    intro δ hδ
    have hη01 : η = 0 ∨ η = 1 := by omega
    have hδ01 : δ = 0 ∨ δ = 1 := by omega
    rcases hη01 with hη0 | hη1 <;> rcases hδ01 with hδ0 | hδ1
    · exact ⟨1, 1, by simp [k₀, hη0, hδ0]⟩
    · exact ⟨0, 1, by simp [k₀, hη0, hδ1]⟩
    · exact ⟨0, 1, by simp [k₀, hη1, hδ0]⟩
    · exact ⟨0, 0, by simp [k₀, hη1, hδ1]⟩
  rcases hsq_or with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht2 : t ^ 2 = w / 2 := by rw [sq, ht]
    let x₁ : ZMod p := (u₀ : ZMod p) / 2 + t
    let x₂ : ZMod p := (u₀ : ZMod p) - x₁
    have hx_sum : x₁ + x₂ = (u₀ : ZMod p) := by dsimp [x₂]; ring
    have hquad : c 0 * x₁ ^ 2 + c 0 * x₂ ^ 2 = v := by
      have hid := quad_complete_square_special h2 (a := (1 : ZMod p)) (b := (1 : ZMod p))
        (by rw [one_add_one_eq_two]; exact h2) (by ring) (u₀ : ZMod p) x₁
      have hsub : x₁ - 1 / (1 + 1) * (u₀ : ZMod p) = t := by
        dsimp [x₁]; rw [one_add_one_eq_two]; ring
      rw [hsub, one_add_one_eq_two, ht2] at hid
      rw [hc0, show x₂ = (u₀ : ZMod p) - x₁ from rfl, hid]
      dsimp [w]; field_simp [h2]; ring
    obtain ⟨_, hδ⟩ := zmod_carry_spec hu₀_lt x₁ x₂ hx_sum
    obtain ⟨ε₁, ε₂, hε⟩ := hpick_eps _ hδ
    exact ⟨chenElem p c 0 ε₁ x₁, helem_mem 0 ε₁ x₁, chenElem p c 0 ε₂ x₂,
      helem_mem 0 ε₂ x₂, chenElem_sum_eq c n hx_sum hε hquad⟩
  · have ht2 : t ^ 2 = w / (2 * g) := by rw [sq, ht]
    let x₁ : ZMod p := c 2 / (2 * g) * (u₀ : ZMod p) + t
    let x₂ : ZMod p := (u₀ : ZMod p) - x₁
    have hx_sum : x₁ + x₂ = (u₀ : ZMod p) := by dsimp [x₂]; ring
    have hquad : c 1 * x₁ ^ 2 + c 2 * x₂ ^ 2 = v := by
      have h2g : c 1 + c 2 ≠ 0 := by rw [hc12_add]; exact mul_ne_zero h2 hg0
      have hrel : 2 * c 1 * c 2 = c 1 + c 2 := by rw [mul_assoc, hc12_mul, hc12_add]
      have hid := quad_complete_square_special h2 h2g hrel (u₀ : ZMod p) x₁
      have hsub : x₁ - c 2 / (c 1 + c 2) * (u₀ : ZMod p) = t := by
        dsimp [x₁]; rw [hc12_add]; ring
      rw [hsub, hc12_add, ht2] at hid
      rw [show x₂ = (u₀ : ZMod p) - x₁ from rfl, hid]
      dsimp [w]; field_simp [h2, hg0]; ring
    obtain ⟨_, hδ⟩ := zmod_carry_spec hu₀_lt x₁ x₂ hx_sum
    obtain ⟨ε₁, ε₂, hε⟩ := hpick_eps _ hδ
    exact ⟨chenElem p c 1 ε₁ x₁, helem_mem 1 ε₁ x₁, chenElem p c 2 ε₂ x₂,
      helem_mem 2 ε₂ x₂, chenElem_sum_eq c n hx_sum hε hquad⟩

private lemma chen_sol_prop {p : ℕ} [NeZero p] [NeZero (2 * p ^ 2)]
    (c : Fin 3 → ZMod p) (n : ZMod (2 * p ^ 2))
    {i j : Fin 3} {ε₁ ε₂ : Fin 2} {x₁ : ZMod p}
    (hsum : chenElem p c i ε₁ x₁ + chenElem p c j ε₂ (((n.val % p : ℕ) : ZMod p) - x₁) = n) :
    ∃ k : Fin 2,
      (x₁.val + (((n.val % p : ℕ) : ZMod p) - x₁).val) / p + ε₁.val + ε₂.val =
        n.val / p % 2 + 2 * k.val ∧
      c i * x₁ ^ 2 + c j * (((n.val % p : ℕ) : ZMod p) - x₁) ^ 2 =
        ((n.val / (2 * p) : ℕ) : ZMod p) - (k.val : ZMod p) := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let u₀ : ℕ := n.val % p
  let η : ℕ := (n.val / p) % 2
  let v₀' : ℕ := n.val / (2 * p)
  let x₂ : ZMod p := (u₀ : ZMod p) - x₁
  have hx_sum : x₁ + x₂ = (u₀ : ZMod p) := by dsimp [x₂]; ring
  obtain ⟨hcarry, hδ_lt⟩ := zmod_carry_spec (Nat.mod_lt n.val hp_pos) x₁ x₂ hx_sum
  have hcast_eq : ((x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
      (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) : ℕ) : ZMod (2 * p ^ 2)) =
      (n.val : ZMod (2 * p ^ 2)) := by
    simpa only [chenElem, x₂, u₀, Nat.cast_add, ZMod.natCast_zmod_val] using hsum
  have hdvd_tot : ((2 * p ^ 2 : ℕ) : ℤ) ∣
      ((x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
        (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) : ℕ) : ℤ) - (n.val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr (by simpa [Nat.cast_add] using hcast_eq)
  let δ : ℕ := (x₁.val + x₂.val) / p
  have hdiff_split : ((x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
      (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) : ℕ) : ℤ) - (n.val : ℤ) =
      (p : ℤ) * ((δ : ℤ) + (ε₁.val : ℤ) + (ε₂.val : ℤ) - (η : ℤ) +
        2 * (((c i * x₁ ^ 2).val : ℤ) + ((c j * x₂ ^ 2).val : ℤ) - (v₀' : ℤ))) := by
    have hcZ : (x₁.val : ℤ) + x₂.val = u₀ + (δ : ℤ) * p := by exact_mod_cast hcarry
    have hnZ : (n.val : ℤ) = u₀ + η * p + 2 * p * v₀' := by
      exact_mod_cast (zmod_two_mul_sq_decomp n).symm
    push_cast
    linear_combination hcZ - hnZ
  have hdvd_2p : (2 * p : ℤ) ∣
      (p : ℤ) * ((δ : ℤ) + (ε₁.val : ℤ) + (ε₂.val : ℤ) - (η : ℤ) +
        2 * (((c i * x₁ ^ 2).val : ℤ) + ((c j * x₂ ^ 2).val : ℤ) - (v₀' : ℤ))) := by
    rw [← hdiff_split]
    have hdvd' : ((2 * p : ℕ) : ℤ) ∣ ((2 * p ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast (⟨p, by ring⟩ : 2 * p ∣ 2 * p ^ 2)
    push_cast at hdvd'
    exact dvd_trans hdvd' hdvd_tot
  have hdvd_2 : (2 : ℤ) ∣
      (δ : ℤ) + (ε₁.val : ℤ) + (ε₂.val : ℤ) - (η : ℤ) +
        2 * (((c i * x₁ ^ 2).val : ℤ) + ((c j * x₂ ^ 2).val : ℤ) - (v₀' : ℤ)) := by
    rw [mul_comm (2 : ℤ) (p : ℤ)] at hdvd_2p
    exact (Int.mul_dvd_mul_iff_left (by positivity)).mp hdvd_2p
  have hdvd_2' : (2 : ℤ) ∣ (δ : ℤ) + (ε₁.val : ℤ) + (ε₂.val : ℤ) - (η : ℤ) :=
    (Int.dvd_add_left ⟨_, rfl⟩).mp hdvd_2
  have hδZ : (0 : ℤ) ≤ δ ∧ (δ : ℤ) < 2 := ⟨Int.natCast_nonneg _, by exact_mod_cast hδ_lt⟩
  have hηZ : (0 : ℤ) ≤ η ∧ (η : ℤ) < 2 :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt (n.val / p) (by decide)⟩
  have hε1Z : (0 : ℤ) ≤ ε₁.val ∧ (ε₁.val : ℤ) < 2 :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast ε₁.isLt⟩
  have hε2Z : (0 : ℤ) ≤ ε₂.val ∧ (ε₂.val : ℤ) < 2 :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast ε₂.isLt⟩
  obtain ⟨k_nat, hk_lt, hk_eq⟩ : ∃ k_nat < 2, δ + ε₁.val + ε₂.val = η + 2 * k_nat := by
    obtain ⟨q, hq⟩ := hdvd_2'
    have hq_bounds : q = 0 ∨ q = 1 := by omega
    rcases hq_bounds with rfl | rfl
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
  refine ⟨⟨k_nat, hk_lt⟩, hk_eq, ?_⟩
  have hkZ : (δ : ℤ) + ε₁.val + ε₂.val = η + 2 * k_nat := by exact_mod_cast hk_eq
  have hdiff2 : ((x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
      (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) : ℕ) : ℤ) - (n.val : ℤ) =
      (2 * p : ℤ) * ((k_nat : ℤ) + (c i * x₁ ^ 2).val + (c j * x₂ ^ 2).val - v₀') := by
    rw [hdiff_split]
    linear_combination (p : ℤ) * hkZ
  have hdvd_p_rem : (p : ℤ) ∣
      (k_nat : ℤ) + (c i * x₁ ^ 2).val + (c j * x₂ ^ 2).val - v₀' := by
    rw [hdiff2] at hdvd_tot
    have hmul_eq : ((2 * p ^ 2 : ℕ) : ℤ) = (2 * p : ℤ) * p := by push_cast; ring
    rw [hmul_eq] at hdvd_tot
    exact (Int.mul_dvd_mul_iff_left (by positivity)).mp hdvd_tot
  have hzmod : (((k_nat : ℤ) + (c i * x₁ ^ 2).val + (c j * x₂ ^ 2).val - v₀' : ℤ) : ZMod p) =
      0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hdvd_p_rem
  push_cast at hzmod
  simp only [ZMod.natCast_zmod_val] at hzmod
  linear_combination hzmod

private lemma chen_conv_le_sols {p : ℕ} [NeZero p] [NeZero (2 * p ^ 2)]
    (c : Fin 3 → ZMod p) (n : ZMod (2 * p ^ 2)) :
    (chenSet p c).addConvolution (chenSet p c) n ≤
      #(Finset.univ.filter fun s : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) × ZMod p ↦
        chenElem p c s.1.1 s.2.1.1 s.2.2 +
          chenElem p c s.1.2 s.2.1.2 (((n.val % p : ℕ) : ZMod p) - s.2.2) = n) := by
  let u₀ : ℕ := n.val % p
  let sols : Finset ((Fin 3 × Fin 3) × (Fin 2 × Fin 2) × ZMod p) :=
    Finset.univ.filter fun s ↦
      chenElem p c s.1.1 s.2.1.1 s.2.2 +
        chenElem p c s.1.2 s.2.1.2 ((u₀ : ZMod p) - s.2.2) = n
  rw [← Finset.card_add_eq]
  let Φ : (Fin 3 × Fin 3) × (Fin 2 × Fin 2) × ZMod p →
      ZMod (2 * p ^ 2) × ZMod (2 * p ^ 2) :=
    fun s ↦ (chenElem p c s.1.1 s.2.1.1 s.2.2,
      chenElem p c s.1.2 s.2.1.2 ((u₀ : ZMod p) - s.2.2))
  refine (Finset.card_le_card (t := sols.image Φ) ?_).trans Finset.card_image_le
  rintro ⟨z₁, z₂⟩ hz
  rw [Finset.mem_filter, Finset.mem_product] at hz
  obtain ⟨⟨i, ε₁, x₁⟩, _, h1⟩ := Finset.mem_image.mp hz.1.1
  obtain ⟨⟨j, ε₂, x₂⟩, _, h2'⟩ := Finset.mem_image.mp hz.1.2
  have hsum_mod : chenElem p c i ε₁ x₁ + chenElem p c j ε₂ x₂ = n := by
    simpa only [h1, h2'] using hz.2
  have hx2 : x₂ = (u₀ : ZMod p) - x₁ := by
    have hdvd_p : p ∣ 2 * p ^ 2 := dvd_mul_of_dvd_right (dvd_pow_self p (by decide)) 2
    have hcast_eq : ((x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
        (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) : ℕ) : ZMod (2 * p ^ 2)) =
        (n.val : ZMod (2 * p ^ 2)) := by
      simpa [chenElem, Nat.cast_add, ZMod.natCast_zmod_val] using hsum_mod
    have hmod_p : x₁.val + ε₁.val * p + 2 * p * (c i * x₁ ^ 2).val +
        (x₂.val + ε₂.val * p + 2 * p * (c j * x₂ ^ 2).val) ≡ n.val [MOD p] :=
      ((ZMod.natCast_eq_natCast_iff _ _ (2 * p ^ 2)).mp hcast_eq).of_dvd hdvd_p
    have hzp := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod_p
    push_cast at hzp
    simp only [ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_mul, add_zero] at hzp
    have hn_p : (n.val : ZMod p) = (u₀ : ZMod p) := by
      have hn_cast := congrArg (Nat.cast : ℕ → ZMod p) (zmod_two_mul_sq_decomp n)
      push_cast at hn_cast
      simpa only [ZMod.natCast_self, mul_zero, zero_mul, add_zero] using hn_cast.symm
    rw [hn_p] at hzp
    exact eq_sub_of_add_eq' hzp
  refine Finset.mem_image.mpr ⟨((i, j), (ε₁, ε₂), x₁),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
  · simpa [hx2] using hsum_mod
  · exact Prod.ext h1 (by dsimp only [Φ]; rw [← hx2]; exact h2')

private lemma chen_special_le_four {p : ℕ} [Fact p.Prime] (h2 : (2 : ZMod p) ≠ 0)
    {g : ZMod p} (hg0 : g ≠ 0) (hg_sq : ¬ IsSquare g)
    {c : Fin 3 → ZMod p} (hc0 : c 0 = 1) (hc12_add : c 1 + c 2 = 2 * g)
    (hc12_mul : c 1 * c 2 = g) (hc_add_ne : ∀ i j : Fin 3, c i + c j ≠ 0)
    (u₀ v₀' : ZMod p) (k : Fin 2) :
    #(Finset.univ.filter fun x₁ : ZMod p ↦
        c 0 * x₁ ^ 2 + c 0 * (u₀ - x₁) ^ 2 = v₀' - (k.val : ZMod p)) +
      #(Finset.univ.filter fun x₁ : ZMod p ↦
        c 1 * x₁ ^ 2 + c 2 * (u₀ - x₁) ^ 2 = v₀' - (k.val : ZMod p)) +
      #(Finset.univ.filter fun x₁ : ZMod p ↦
        c 2 * x₁ ^ 2 + c 1 * (u₀ - x₁) ^ 2 = v₀' - (k.val : ZMod p)) ≤ 4 := by
  let wk : ZMod p := v₀' - (k.val : ZMod p) - u₀ ^ 2 / 2
  have hwk : v₀' - (k.val : ZMod p) = wk + u₀ ^ 2 / 2 := by dsimp [wk]; ring
  have hQ00 : #(Finset.univ.filter fun x₁ : ZMod p ↦
      c 0 * x₁ ^ 2 + c 0 * (u₀ - x₁) ^ 2 = v₀' - (k.val : ZMod p)) =
      #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = wk / 2) := by
    have h00 : c 0 + c 0 = 2 := by rw [hc0]; ring
    have hrel : 2 * c 0 * c 0 = c 0 + c 0 := by rw [hc0]; ring
    simpa [hwk, h00] using card_filter_quad_special_eq h2 (hc_add_ne 0 0) hrel u₀ wk
  have hQ12 : #(Finset.univ.filter fun x₁ : ZMod p ↦
      c 1 * x₁ ^ 2 + c 2 * (u₀ - x₁) ^ 2 = v₀' - (k.val : ZMod p)) =
      #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = wk / (2 * g)) := by
    have hrel : 2 * c 1 * c 2 = c 1 + c 2 := by rw [mul_assoc, hc12_mul, hc12_add]
    simpa [hwk, hc12_add] using card_filter_quad_special_eq h2 (hc_add_ne 1 2) hrel u₀ wk
  have hQ21 : #(Finset.univ.filter fun x₁ : ZMod p ↦
      c 2 * x₁ ^ 2 + c 1 * (u₀ - x₁) ^ 2 = v₀' - (k.val : ZMod p)) =
      #(Finset.univ.filter fun t : ZMod p ↦ t ^ 2 = wk / (2 * g)) := by
    have h21 : c 2 + c 1 = 2 * g := by rw [add_comm, hc12_add]
    have hrel : 2 * c 2 * c 1 = c 2 + c 1 := by
      rw [mul_assoc, mul_comm (c 2) (c 1), hc12_mul, h21]
    simpa [hwk, h21] using card_filter_quad_special_eq h2 (hc_add_ne 2 1) hrel u₀ wk
  rw [hQ00, hQ12, hQ21]
  by_cases hwk0 : wk = 0
  · rw [hwk0, zero_div, zero_div, card_filter_sq_eq_zero_zero]; omega
  · by_cases hsq : IsSquare (wk / 2)
    · have hnsq : ¬ IsSquare (wk / (2 * g)) := by
        intro hsq'
        apply hg_sq
        have hdiv : g = (wk / 2) / (wk / (2 * g)) := by field_simp [h2, hg0, hwk0]
        rw [hdiv]
        exact hsq.div hsq'
      rw [card_filter_sq_eq_zero_of_not_isSquare hnsq]
      exact (card_filter_sq_eq_le_two (wk / 2)).trans (by omega)
    · rw [card_filter_sq_eq_zero_of_not_isSquare hsq, zero_add]
      have h2' := card_filter_sq_eq_le_two (wk / (2 * g))
      omega

private lemma chen_upper_bound {p : ℕ} [Fact p.Prime] [NeZero (2 * p ^ 2)]
    (h2 : (2 : ZMod p) ≠ 0) {g : ZMod p} (hg0 : g ≠ 0) (hg_sq : ¬ IsSquare g)
    {c : Fin 3 → ZMod p} (hc0 : c 0 = 1) (hc12_add : c 1 + c 2 = 2 * g)
    (hc12_mul : c 1 * c 2 = g) (hc_add_ne : ∀ i j : Fin 3, c i + c j ≠ 0)
    (n : ZMod (2 * p ^ 2)) :
    (chenSet p c).addConvolution (chenSet p c) n ≤ 48 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  let u₀ : ℕ := n.val % p
  let η : ℕ := (n.val / p) % 2
  let v₀' : ℕ := n.val / (2 * p)
  have hu₀_lt : u₀ < p := Nat.mod_lt n.val hp_pos
  have hη_lt : η < 2 := Nat.mod_lt _ (by decide)
  let sols : Finset ((Fin 3 × Fin 3) × (Fin 2 × Fin 2) × ZMod p) :=
    Finset.univ.filter fun s ↦
      chenElem p c s.1.1 s.2.1.1 s.2.2 +
        chenElem p c s.1.2 s.2.1.2 ((u₀ : ZMod p) - s.2.2) = n
  have hconv_le : (chenSet p c).addConvolution (chenSet p c) n ≤ #sols :=
    chen_conv_le_sols c n
  let ηF : Fin 2 := ⟨η, hη_lt⟩
  let w : Fin 2 → ℕ := fun k ↦ if k = ηF then 1 else 2
  have hw_sum : w 0 + w 1 = 3 := by
    have hη01 : η = 0 ∨ η = 1 := by
      rcases Nat.mod_two_eq_zero_or_one (n.val / p) with h | h <;> simp [η, h]
    rcases hη01 with hη0 | hη1
    · have h0 : (0 : Fin 2) = ηF := Fin.ext hη0.symm
      have h1 : (1 : Fin 2) ≠ ηF := fun h ↦
        one_ne_zero ((congrArg Fin.val h : (1 : ℕ) = η).trans hη0)
      simp [w, h0, h1]
    · have h0 : (0 : Fin 2) ≠ ηF := fun h ↦
        zero_ne_one ((congrArg Fin.val h : (0 : ℕ) = η).trans hη1)
      have h1 : (1 : Fin 2) = ηF := Fin.ext hη1.symm
      simp [w, h0, h1]
  let Q (i j : Fin 3) (k : Fin 2) : Finset (ZMod p) :=
    Finset.univ.filter fun x₁ : ZMod p ↦
      c i * x₁ ^ 2 + c j * ((u₀ : ZMod p) - x₁) ^ 2 = (v₀' : ZMod p) - (k.val : ZMod p)
  let fiber (x₁ : ZMod p) (k : Fin 2) : Finset (Fin 2 × Fin 2) :=
    Finset.univ.filter fun e ↦
      (x₁.val + ((u₀ : ZMod p) - x₁).val) / p + e.1.val + e.2.val = η + 2 * k.val
  have hsub : sols ⊆ (Finset.univ : Finset (Fin 3 × Fin 3)).biUnion fun p_ij ↦
      (Finset.univ : Finset (Fin 2)).biUnion fun k ↦
        (Q p_ij.1 p_ij.2 k).biUnion fun x₁ ↦
          (fiber x₁ k).image fun e ↦ (p_ij, e, x₁) := by
    rintro ⟨⟨i, j⟩, ⟨ε₁, ε₂⟩, x₁⟩ hs
    rw [Finset.mem_filter] at hs
    obtain ⟨k, hk1, hk2⟩ := chen_sol_prop c n hs.2
    refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk2⟩,
          Finset.mem_image.mpr ⟨(ε₁, ε₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk1⟩, rfl⟩⟩⟩⟩
  have hsols_bound : #sols ≤
      ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, w k * #(Q p_ij.1 p_ij.2 k) := by
    calc
      #sols ≤ #((Finset.univ : Finset (Fin 3 × Fin 3)).biUnion fun p_ij ↦
          (Finset.univ : Finset (Fin 2)).biUnion fun k ↦
            (Q p_ij.1 p_ij.2 k).biUnion fun x₁ ↦
              (fiber x₁ k).image fun e ↦ (p_ij, e, x₁)) := Finset.card_le_card hsub
      _ ≤ ∑ p_ij : Fin 3 × Fin 3, #((Finset.univ : Finset (Fin 2)).biUnion fun k ↦
          (Q p_ij.1 p_ij.2 k).biUnion fun x₁ ↦
            (fiber x₁ k).image fun e ↦ (p_ij, e, x₁)) := Finset.card_biUnion_le
      _ ≤ ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, #((Q p_ij.1 p_ij.2 k).biUnion fun x₁ ↦
          (fiber x₁ k).image fun e ↦ (p_ij, e, x₁)) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, ∑ x₁ ∈ Q p_ij.1 p_ij.2 k,
          #((fiber x₁ k).image fun e ↦ (p_ij, e, x₁)) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, ∑ x₁ ∈ Q p_ij.1 p_ij.2 k, #(fiber x₁ k) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ ≤ ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, ∑ _x₁ ∈ Q p_ij.1 p_ij.2 k, w k := by
        refine Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun k _ ↦
          Finset.sum_le_sum fun x₁ _ ↦ ?_
        have hδ_lt : (x₁.val + ((u₀ : ZMod p) - x₁).val) / p < 2 :=
          (zmod_carry_spec hu₀_lt x₁ ((u₀ : ZMod p) - x₁) (by ring)).2
        simpa [fiber, w, ηF] using eps_pair_card_le ηF ⟨_, hδ_lt⟩ k
      _ = ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, w k * #(Q p_ij.1 p_ij.2 k) := by
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hpair_le_six : ∀ i j : Fin 3, ∑ k : Fin 2, w k * #(Q i j k) ≤ 6 := by
    intro i j
    have h0 := card_filter_quad_le_two (hc_add_ne i j) (u₀ : ZMod p)
      (d := (v₀' : ZMod p) - ((0 : Fin 2).val : ZMod p))
    have h1 := card_filter_quad_le_two (hc_add_ne i j) (u₀ : ZMod p)
      (d := (v₀' : ZMod p) - ((1 : Fin 2).val : ZMod p))
    rw [Fin.sum_univ_two]
    calc
      w 0 * #(Q i j 0) + w 1 * #(Q i j 1) ≤ w 0 * 2 + w 1 * 2 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h0) (Nat.mul_le_mul_left _ h1)
      _ = (w 0 + w 1) * 2 := by ring
      _ = 6 := by rw [hw_sum]
  have hspecial_le_four : ∀ k : Fin 2, #(Q 0 0 k) + #(Q 1 2 k) + #(Q 2 1 k) ≤ 4 :=
    fun k ↦ chen_special_le_four h2 hg0 hg_sq hc0 hc12_add hc12_mul hc_add_ne
      (u₀ : ZMod p) (v₀' : ZMod p) k
  have hspecial_sum :
      (∑ k : Fin 2, w k * #(Q 0 0 k)) + (∑ k : Fin 2, w k * #(Q 1 2 k)) +
        (∑ k : Fin 2, w k * #(Q 2 1 k)) ≤ 12 := by
    simp_rw [Fin.sum_univ_two]
    calc
      w 0 * #(Q 0 0 0) + w 1 * #(Q 0 0 1) + (w 0 * #(Q 1 2 0) + w 1 * #(Q 1 2 1)) +
          (w 0 * #(Q 2 1 0) + w 1 * #(Q 2 1 1))
        = w 0 * (#(Q 0 0 0) + #(Q 1 2 0) + #(Q 2 1 0)) +
            w 1 * (#(Q 0 0 1) + #(Q 1 2 1) + #(Q 2 1 1)) := by ring
      _ ≤ w 0 * 4 + w 1 * 4 :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (hspecial_le_four 0))
          (Nat.mul_le_mul_left _ (hspecial_le_four 1))
      _ = (w 0 + w 1) * 4 := by ring
      _ = 12 := by rw [hw_sum]
  have htotal_le : ∑ p_ij : Fin 3 × Fin 3, ∑ k : Fin 2, w k * #(Q p_ij.1 p_ij.2 k) ≤ 48 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fin.sum_univ_three]
    have h01 := hpair_le_six 0 1
    have h02 := hpair_le_six 0 2
    have h10 := hpair_le_six 1 0
    have h11 := hpair_le_six 1 1
    have h20 := hpair_le_six 2 0
    have h22 := hpair_le_six 2 2
    omega
  exact hconv_le.trans (hsols_bound.trans htotal_le)

private lemma chen_lower_upper_prime_ge_seven {p : ℕ} [Fact p.Prime] [NeZero (2 * p ^ 2)]
    (hp7 : 7 ≤ p) :
    ZMod.ruzsaNumber (2 * p ^ 2) ≤ 48 := by
  have hp_prime : p.Prime := Fact.out
  have hnzp : NeZero p := ⟨hp_prime.ne_zero⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  obtain ⟨g, hg0, hg_sq, hg1_sq, h3g1⟩ := exists_not_isSquare_consecutive p hp7
  have hprod_sq : IsSquare (g * (g - 1)) := by
    rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hg0 (sub_ne_zero.mpr fun h ↦
      hg1_sq (by rw [h, sub_self]; exact IsSquare.zero))),
      map_mul, quadraticChar_neg_one_iff_not_isSquare.mpr hg_sq,
      quadraticChar_neg_one_iff_not_isSquare.mpr hg1_sq]
    norm_num
  obtain ⟨r, hr_mul⟩ := hprod_sq
  have hr : r ^ 2 = g * (g - 1) := by rw [sq, hr_mul]
  let c : Fin 3 → ZMod p := ![1, g + r, g - r]
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = g + r := rfl
  have hc2 : c 2 = g - r := rfl
  have hc12_add : c 1 + c 2 = 2 * g := by simp only [hc1, hc2]; ring
  have hc12_mul : c 1 * c 2 = g := by
    simp only [hc1, hc2]
    calc
      (g + r) * (g - r) = g ^ 2 - r ^ 2 := by ring
      _ = g ^ 2 - g * (g - 1) := by rw [hr]
      _ = g := by ring
  have hc1_ne : c 1 ≠ 0 := fun h ↦ hg0 (by rw [← hc12_mul, h, zero_mul])
  have hc2_ne : c 2 ≠ 0 := fun h ↦ hg0 (by rw [← hc12_mul, h, mul_zero])
  have hc01_prod : (1 + c 1) * (1 + c 2) = 3 * g + 1 := by
    calc
      (1 + c 1) * (1 + c 2) = 1 + (c 1 + c 2) + c 1 * c 2 := by ring
      _ = 1 + 2 * g + g := by rw [hc12_add, hc12_mul]
      _ = 3 * g + 1 := by ring
  have hc01 : c 0 + c 1 ≠ 0 := fun h ↦ h3g1 (by rw [← hc01_prod, ← hc0, h, zero_mul])
  have hc02 : c 0 + c 2 ≠ 0 := fun h ↦ h3g1 (by rw [← hc01_prod, ← hc0, h, mul_zero])
  have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hc_add_ne : ∀ i j : Fin 3, c i + c j ≠ 0 := by
    intro i j
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · rw [hc0, one_add_one_eq_two]; exact h2
    · exact hc01
    · exact hc02
    · rw [add_comm]; exact hc01
    · rw [← two_mul]; exact mul_ne_zero h2 hc1_ne
    · rw [hc12_add]; exact mul_ne_zero h2 hg0
    · rw [add_comm]; exact hc02
    · rw [add_comm, hc12_add]; exact mul_ne_zero h2 hg0
    · rw [← two_mul]; exact mul_ne_zero h2 hc2_ne
  have hbasis : ((chenSet p c : Finset (ZMod (2 * p ^ 2))) :
      Set (ZMod (2 * p ^ 2))).IsBoundedAddBasis 48 := by
    rw [Set.isBoundedAddBasis_coe_iff]
    intro n
    exact ⟨chen_lower_bound h2 hg0 hg_sq hc0 hc12_add hc12_mul n,
      chen_upper_bound h2 hg0 hg_sq hc0 hc12_add hc12_mul hc_add_ne n⟩
  exact hbasis.ruzsaNumber_le

/-- **Chen's theorem**: for every prime `p`, `ZMod.ruzsaNumber (2 * p ^ 2) ≤ 48`. -/
theorem ruzsaNumber_two_mul_sq_le_of_prime {p : ℕ} (hp : p.Prime) [NeZero (2 * p ^ 2)] :
    ruzsaNumber (2 * p ^ 2) ≤ 48 := by
  rcases eq_or_ne p 2 with rfl | hp2
  · exact (ruzsaNumber_le (2 * 2 ^ 2)).trans (by decide)
  · rcases eq_or_ne p 3 with rfl | hp3
    · exact (ruzsaNumber_le (2 * 3 ^ 2)).trans (by decide)
    · rcases eq_or_ne p 5 with rfl | hp5
      · exact (AddCommGroup.ruzsaNumber_le_of_card_lt_two_mul
          (G := ZMod (2 * 5 ^ 2)) (r := 48) (by simp [ZMod.card]) (by simp [ZMod.card]))
      · have hp7 : 7 ≤ p := by
          have h2le : 2 ≤ p := hp.two_le
          by_contra hlt
          have h4 : p = 4 ∨ p = 6 := by omega
          rcases h4 with rfl | rfl <;> exact absurd hp (by decide)
        have hfp : Fact p.Prime := ⟨hp⟩
        exact chen_lower_upper_prime_ge_seven hp7

end ChenTheorem

end ZMod

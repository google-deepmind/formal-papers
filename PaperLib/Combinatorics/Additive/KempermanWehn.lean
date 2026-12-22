module

public import Mathlib.Combinatorics.Additive.Convolution
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Combinatorics.Additive.ETransform

/-!
# The Kemperman--Wehn Representation Inequality and Set-Level Convolution

This module develops set-level multiplicative and additive convolution `Set.convolution` /
`Set.addConvolution` on arbitrary (not necessarily commutative) groups and proves the
Kemperman--Wehn inequality: for finite subsets `A, B` of a group `G` and any element `g ∈ A * B`,
`#A + #B ≤ #(A * B) + A.convolution B g` (additively `#A + #B ≤ #(A + B) + A.addConvolution B g`
for `g ∈ A + B`).

The proof reduces to `g = 1` via right translation by `g⁻¹` and applies lexicographic extremality
with the Kemperman--DeVos `e`-transform pair `Finset.mulETransformLeft` and
`Finset.mulETransformRight`. We also exhibit a concrete nonabelian non-coset equality witness in
`Equiv.Perm (Fin 3)` and a counterexample in `ZMod 4` showing that the membership hypothesis
`g ∈ A * B` cannot be omitted.

## Main declarations

- `Finset.card_add_card_le_card_mul_add_convolution`,
  `Finset.card_add_card_le_card_add_add_addConvolution`,
  `Finset.card_add_card_sub_convolution_le_card_mul`,
  `Finset.card_add_card_sub_addConvolution_le_card_add`: the Kemperman--Wehn inequality for finite
  subsets of arbitrary multiplicative and additive groups.
- `Set.convolution`, `Set.addConvolution`, `Set.convolution_def`, `Set.addConvolution_def`,
  `Set.convolution_apply`, `Set.addConvolution_apply`, `Set.coe_convolution`,
  `Set.coe_addConvolution`: set-level convolution on arbitrary groups and agreement with
  `Finset.convolution` / `Finset.addConvolution`.
- `Set.ncard_smul_inter_smul`, `Set.ncard_vadd_inter_vadd`, `Set.ncard_inter_smul`,
  `Set.ncard_inter_vadd`, `Set.ncard_smul_inter`, `Set.ncard_vadd_inter`,
  `Set.ncard_inter_smul_inv`, `Set.ncard_inter_vadd_neg`: shifted-intersection formulas for
  `Set.convolution` without finiteness or decidability hypotheses.
- `Set.convolution_pos_of_left`, `Set.addConvolution_pos_of_left`,
  `Set.convolution_pos_of_right`, `Set.addConvolution_pos_of_right`,
  `Set.convolution_eq_zero_of_left`, `Set.addConvolution_eq_zero_of_left`,
  `Set.convolution_eq_zero_of_right`, `Set.addConvolution_eq_zero_of_right`,
  `Set.convolution_le_ncard_left`, `Set.addConvolution_le_ncard_left`,
  `Set.convolution_le_ncard_right`, `Set.addConvolution_le_ncard_right`: support positivity,
  vanishing, and one-sided cardinality bounds under finiteness of either factor.
- `Set.convolution_inv`, `Set.addConvolution_neg`,
  `Set.op_smul_convolution_eq_convolution_smul`,
  `Set.op_vadd_addConvolution_eq_addConvolution_vadd`,
  `Set.smul_convolution_eq_convolution_inv_mul`,
  `Set.vadd_addConvolution_eq_addConvolution_neg_add`,
  `Set.convolution_op_smul_eq_convolution_mul_inv`,
  `Set.addConvolution_op_vadd_eq_addConvolution_add_neg`: inversion symmetry and translation
  covariance for `Set.convolution`.
- `Set.ncard_add_ncard_le_ncard_mul_add_convolution`,
  `Set.ncard_add_ncard_le_ncard_add_add_addConvolution`,
  `Set.ncard_add_ncard_sub_convolution_le_ncard_mul`,
  `Set.ncard_add_ncard_sub_addConvolution_le_ncard_add`: set-level Kemperman--Wehn inequality.
- `Finset.exists_nonabelian_kemperman_wehn_eq_perm_fin_three`: nonabelian non-coset equality
  witness in `Equiv.Perm (Fin 3)`.
- `ZMod.exists_add_card_gt_card_add_add_addConvolution_of_notMem`: sharpness of `g ∈ A + B` in
  `ZMod 4`.

## References

* Vsevolod F. Lev, *Quotient sets in nonabelian groups*, arXiv:2404.06887 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open MulOpposite
open scoped Finset Pointwise RightActions

/-! ### 1. Kemperman--Wehn inequality on `Finset G` -/

namespace Finset

section KempermanWehn

private lemma card_inter_union_add_card_union_inter_le {α : Type*} [DecidableEq α]
    (X X' Y Y' : Finset α) :
    #((X ∩ X') ∩ (Y ∪ Y')) + #((X ∪ X') ∩ (Y ∩ Y')) ≤ #(X ∩ Y) + #(X' ∩ Y') := by
  let U := (X ∩ X') ∩ (Y ∪ Y')
  let V := (X ∪ X') ∩ (Y ∩ Y')
  have hUV_union : U ∪ V ⊆ (X ∩ Y) ∪ (X' ∩ Y') := by
    intro z hz
    simp only [U, V, mem_union, mem_inter] at hz ⊢
    tauto
  have hUV_inter : U ∩ V ⊆ (X ∩ Y) ∩ (X' ∩ Y') := by
    intro z hz
    simp only [U, V, mem_inter, mem_union] at hz ⊢
    tauto
  calc
    #U + #V = #(U ∪ V) + #(U ∩ V) := (card_union_add_card_inter U V).symm
    _ ≤ #((X ∩ Y) ∪ (X' ∩ Y')) + #((X ∩ Y) ∩ (X' ∩ Y')) :=
      Nat.add_le_add (card_le_card hUV_union) (card_le_card hUV_inter)
    _ = #(X ∩ Y) + #(X' ∩ Y') := card_union_add_card_inter (X ∩ Y) (X' ∩ Y')

section Group

variable {G : Type*} [Group G] [DecidableEq G] {A B : Finset G} {g : G}

@[to_additive]
private lemma card_add_card_le_two_mul_of_one_mem_mul {N : ℕ} {X Y : Finset G}
    (h1 : (1 : G) ∈ X * Y) (hN : #(X * Y) ≤ N) :
    #X + #Y ≤ 2 * N := by
  obtain ⟨x, hx, y, hy, -⟩ := mem_mul.mp h1
  have hX : #X ≤ N := by
    calc
      #X = #(op y • X) := (card_smul_finset (op y) X).symm
      _ ≤ #(X * Y) := card_le_card (op_smul_finset_subset_mul hy)
      _ ≤ N := hN
  have hY : #Y ≤ N := by
    calc
      #Y = #(x • Y) := (card_smul_finset x Y).symm
      _ ≤ #(X * Y) := card_le_card (smul_finset_subset_mul hx)
      _ ≤ N := hN
  omega

@[to_additive]
private lemma card_inter_inv_eTransform_add_le (d : G) (A₁ B₁ : Finset G) :
    #((mulETransformLeft d (A₁, B₁)).1 ∩ (mulETransformLeft d (A₁, B₁)).2⁻¹) +
      #((mulETransformRight d (A₁, B₁)).1 ∩ (mulETransformRight d (A₁, B₁)).2⁻¹) ≤
      2 * #(A₁ ∩ B₁⁻¹) := by
  have hinv : (d⁻¹ • B₁)⁻¹ = op d • B₁⁻¹ := by
    rw [inv_smul_finset_distrib, inv_inv]
  have hL : (mulETransformLeft d (A₁, B₁)).2⁻¹ = B₁⁻¹ ∪ op d • B₁⁻¹ := by
    ext x
    rw [mulETransformLeft_snd, mem_inv', mem_union, ← mem_inv', ← mem_inv', hinv, mem_union]
  have hR : (mulETransformRight d (A₁, B₁)).2⁻¹ = B₁⁻¹ ∩ op d • B₁⁻¹ := by
    rw [mulETransformRight_snd, inv_inter, hinv]
  rw [mulETransformLeft_fst, mulETransformRight_fst, hL, hR]
  calc
    #((A₁ ∩ op d • A₁) ∩ (B₁⁻¹ ∪ op d • B₁⁻¹)) +
        #((A₁ ∪ op d • A₁) ∩ (B₁⁻¹ ∩ op d • B₁⁻¹)) ≤
        #(A₁ ∩ B₁⁻¹) + #((op d • A₁) ∩ (op d • B₁⁻¹)) :=
      card_inter_union_add_card_union_inter_le A₁ (op d • A₁) B₁⁻¹ (op d • B₁⁻¹)
    _ = 2 * #(A₁ ∩ B₁⁻¹) := by
      rw [← smul_finset_inter, card_smul_finset, two_mul]

@[to_additive]
private lemma card_add_card_le_card_mul_add_card_inter_inv (h1 : (1 : G) ∈ A * B) :
    #A + #B ≤ #(A * B) + #(A ∩ B⁻¹) := by
  by_contra hcontra
  let N : ℕ := #(A * B)
  let Φ : Finset G → Finset G → ℤ := fun X Y ↦ (#X : ℤ) + #Y - #(X * Y) - #(X ∩ Y⁻¹)
  let C : Set (Finset G × Finset G) :=
    {p | (1 : G) ∈ p.1 * p.2 ∧ #(p.1 * p.2) ≤ N ∧ 0 < Φ p.1 p.2}
  let μ : Finset G × Finset G → ℕ × ℕ :=
    fun p ↦ ((2 * (N : ℤ) - Φ p.1 p.2).toNat, #p.1)
  have hAB_mem : (A, B) ∈ C := ⟨h1, le_rfl, by dsimp [Φ]; omega⟩
  have hwf : WellFounded (InvImage (Prod.Lex (· < ·) (· < ·)) μ) :=
    InvImage.wf μ (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf
  obtain ⟨⟨X, Y⟩, ⟨h1XY, hNXY, hΦXY⟩, hmin⟩ := hwf.has_min C ⟨(A, B), hAB_mem⟩
  -- Step 1: Translate `(X, Y)` to `(A₁, B₁)` with `1 ∈ A₁` and `1 ∈ B₁`.
  obtain ⟨x₀, hx₀, y₀, hy₀, hx₀y₀⟩ := mem_mul.mp h1XY
  let A₁ : Finset G := op x₀⁻¹ • X
  let B₁ : Finset G := x₀ • Y
  have h1A₁ : (1 : G) ∈ A₁ :=
    mem_smul_finset.mpr ⟨x₀, hx₀, mul_inv_cancel x₀⟩
  have h1B₁ : (1 : G) ∈ B₁ :=
    mem_smul_finset.mpr ⟨y₀, hy₀, hx₀y₀⟩
  have hmul₁ : A₁ * B₁ = X * Y := by
    change op x₀⁻¹ • X * (x₀ • Y) = X * Y
    rw [op_smul_finset_mul_eq_mul_smul_finset, inv_smul_smul]
  have hcardA₁ : #A₁ = #X := card_smul_finset (op x₀⁻¹) X
  have hcardB₁ : #B₁ = #Y := card_smul_finset x₀ Y
  have hinter₁ : #(A₁ ∩ B₁⁻¹) = #(X ∩ Y⁻¹) := by
    change #(op x₀⁻¹ • X ∩ (x₀ • Y)⁻¹) = #(X ∩ Y⁻¹)
    rw [inv_smul_finset_distrib, ← smul_finset_inter, card_smul_finset]
  have hΦ₁ : Φ A₁ B₁ = Φ X Y := by
    simp only [Φ, hcardA₁, hcardB₁, hmul₁, hinter₁]
  -- Step 2: Select a pivot `d ∈ A₁ ∩ B₁` with `d⁻¹ ∉ A₁`.
  let S : Finset G := A₁ ∩ B₁⁻¹
  have hSinv_sub : S⁻¹ ⊆ B₁ := by
    change (A₁ ∩ B₁⁻¹)⁻¹ ⊆ B₁
    rw [inv_inter, inv_inv]
    exact inter_subset_right
  have hcard_sdiff : #(B₁ \ S⁻¹) = #B₁ - #S := by
    rw [card_sdiff_of_subset hSinv_sub, card_inv]
  have hcard_S_le : #S ≤ #B₁ := by
    rw [← card_inv S]
    exact card_le_card hSinv_sub
  have hA₁_sub : A₁ ⊆ A₁ * B₁ := by
    intro a ha
    simpa using mul_mem_mul ha h1B₁
  have hBsdiff_sub : B₁ \ S⁻¹ ⊆ A₁ * B₁ := by
    intro b hb
    simpa using mul_mem_mul h1A₁ (sdiff_subset hb)
  have hunion_le : #(A₁ ∪ (B₁ \ S⁻¹)) ≤ #(A₁ * B₁) :=
    card_le_card (union_subset hA₁_sub hBsdiff_sub)
  have hinter_pos : 0 < #(A₁ ∩ (B₁ \ S⁻¹)) := by
    have hsum := card_union_add_card_inter A₁ (B₁ \ S⁻¹)
    have hΦ₁_pos : 0 < Φ A₁ B₁ := hΦ₁.symm ▸ hΦXY
    change 0 < (#A₁ : ℤ) + #B₁ - #(A₁ * B₁) - #S at hΦ₁_pos
    omega
  obtain ⟨d, hd⟩ := card_pos.mp hinter_pos
  rw [mem_inter, mem_sdiff] at hd
  obtain ⟨hdA, hdB, hdnotS⟩ := hd
  have hdinv_notA : d⁻¹ ∉ A₁ := by
    intro hdinv
    apply hdnotS
    change d ∈ (A₁ ∩ B₁⁻¹)⁻¹
    rw [mem_inv', mem_inter, mem_inv', inv_inv]
    exact ⟨hdinv, hdB⟩
  -- Step 3: Apply the Kemperman--DeVos `e`-transform pair at `d`.
  let pL := mulETransformLeft d (A₁, B₁)
  let pR := mulETransformRight d (A₁, B₁)
  have hL_mul_le₁ : #(pL.1 * pL.2) ≤ #(A₁ * B₁) :=
    card_le_card (mulETransformLeft.fst_mul_snd_subset d (A₁, B₁))
  have hR_mul_le₁ : #(pR.1 * pR.2) ≤ #(A₁ * B₁) :=
    card_le_card (mulETransformRight.fst_mul_snd_subset d (A₁, B₁))
  have hpL_mul_le : #(pL.1 * pL.2) ≤ N := hL_mul_le₁.trans (hmul₁.symm ▸ hNXY)
  have hpR_mul_le : #(pR.1 * pR.2) ≤ N := hR_mul_le₁.trans (hmul₁.symm ▸ hNXY)
  have h1pL : (1 : G) ∈ pL.1 * pL.2 := by
    have hd_mem : d ∈ pL.1 := by
      rw [mulETransformLeft_fst, mem_inter]
      exact ⟨hdA, mem_smul_finset.mpr ⟨1, h1A₁, one_mul d⟩⟩
    have hdinv_mem : d⁻¹ ∈ pL.2 := by
      rw [mulETransformLeft_snd, mem_union]
      exact Or.inr (mem_smul_finset.mpr ⟨1, h1B₁, mul_one d⁻¹⟩)
    simpa using mul_mem_mul hd_mem hdinv_mem
  have h1pR : (1 : G) ∈ pR.1 * pR.2 := by
    have h1_fst : (1 : G) ∈ pR.1 := by
      rw [mulETransformRight_fst, mem_union]
      exact Or.inl h1A₁
    have h1_snd : (1 : G) ∈ pR.2 := by
      rw [mulETransformRight_snd, mem_inter]
      exact ⟨h1B₁, mem_smul_finset.mpr ⟨d, hdB, inv_mul_cancel d⟩⟩
    simpa using mul_mem_mul h1_fst h1_snd
  have hpL_card_lt : #pL.1 < #X := by
    rw [← hcardA₁]
    have hle : #pL.1 ≤ #A₁ := card_le_card inter_subset_left
    refine lt_of_le_of_ne hle fun heq ↦ hdinv_notA ?_
    have heq_set : pL.1 = A₁ := eq_of_subset_of_card_le inter_subset_left heq.ge
    have hsub : A₁ ⊆ op d • A₁ := inter_eq_left.mp heq_set
    have hfix : op d • A₁ = A₁ :=
      (eq_of_subset_of_card_le hsub (card_smul_finset (op d) A₁).le).symm
    have hmem : (1 : G) ∈ op d • A₁ := hfix.symm ▸ h1A₁
    obtain ⟨a, ha, had⟩ := mem_smul_finset.mp hmem
    rw [op_smul_eq_mul] at had
    rwa [← eq_inv_of_mul_eq_one_left had]
  have hcards := Finset.MulETransform.card d (A₁, B₁)
  have hinters := card_inter_inv_eTransform_add_le d A₁ B₁
  have hΦ_sum : 2 * Φ X Y ≤ Φ pL.1 pL.2 + Φ pR.1 pR.2 := by
    rw [← hΦ₁]
    dsimp [Φ, pL, pR] at hcards hinters hL_mul_le₁ hR_mul_le₁ ⊢
    omega
  have hXY_bound : #X + #Y ≤ 2 * N := card_add_card_le_two_mul_of_one_mem_mul h1XY hNXY
  by_cases hR_gt : Φ X Y < Φ pR.1 pR.2
  · have hpR_mem : pR ∈ C := ⟨h1pR, hpR_mul_le, lt_trans hΦXY hR_gt⟩
    have hpR_bound : #pR.1 + #pR.2 ≤ 2 * N :=
      card_add_card_le_two_mul_of_one_mem_mul h1pR hpR_mul_le
    have hlex : Prod.Lex (· < ·) (· < ·) (μ pR) (μ (X, Y)) := by
      refine Prod.Lex.left _ _ ?_
      dsimp [μ, Φ] at hR_gt hXY_bound hpR_bound ⊢
      omega
    exact hmin pR hpR_mem hlex
  · push Not at hR_gt
    have hpL_ge : Φ X Y ≤ Φ pL.1 pL.2 := by omega
    have hpL_mem : pL ∈ C := ⟨h1pL, hpL_mul_le, lt_of_lt_of_le hΦXY hpL_ge⟩
    have hpL_bound : #pL.1 + #pL.2 ≤ 2 * N :=
      card_add_card_le_two_mul_of_one_mem_mul h1pL hpL_mul_le
    have hfst_le : (μ pL).1 ≤ (μ (X, Y)).1 := by
      dsimp [μ, Φ] at hpL_ge hXY_bound hpL_bound ⊢
      omega
    rcases lt_or_eq_of_le hfst_le with hfst_lt | hfst_eq
    · exact hmin pL hpL_mem (Prod.Lex.left _ _ hfst_lt)
    · have hlex : Prod.Lex (· < ·) (· < ·) (μ pL) (μ (X, Y)) := by
        change Prod.Lex (· < ·) (· < ·) ((μ pL).1, #pL.1) ((μ (X, Y)).1, #X)
        rw [hfst_eq]
        exact Prod.Lex.right _ hpL_card_lt
      exact hmin pL hpL_mem hlex

/-- **Kemperman--Wehn inequality** (multiplicative form): for finite subsets `A, B` of an
arbitrary (not necessarily commutative) group `G` and any `g ∈ A * B`,
`#A + #B ≤ #(A * B) + A.convolution B g`. -/
@[to_additive card_add_card_le_card_add_add_addConvolution
/-- **Kemperman--Wehn inequality** (additive form): for finite subsets `A, B` of an arbitrary
(not necessarily commutative) additive group `G` and any `g ∈ A + B`,
`#A + #B ≤ #(A + B) + A.addConvolution B g`. -/]
theorem card_add_card_le_card_mul_add_convolution (hg : g ∈ A * B) :
    #A + #B ≤ #(A * B) + A.convolution B g := by
  let B' : Finset G := B <• g⁻¹
  have h1 : (1 : G) ∈ A * B' := by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_mul.mp hg
    have hbg : b * g⁻¹ ∈ B' := smul_mem_smul_finset hb
    have prod_eq : a * (b * g⁻¹) = 1 := by rw [← mul_assoc, hab, mul_inv_cancel]
    exact prod_eq ▸ mul_mem_mul ha hbg
  have hcardB' : #B' = #B := card_smul_finset (op g⁻¹) B
  have hcardMul : #(A * B') = #(A * B) := by
    change #(A * (B <• g⁻¹)) = #(A * B)
    rw [mul_smul_comm, card_smul_finset]
  have hconv : #(A ∩ B'⁻¹) = A.convolution B g := by
    change #(A ∩ (B <• g⁻¹)⁻¹) = A.convolution B g
    rw [← one_smul G (B <• g⁻¹)⁻¹, card_inter_smul_inv,
      convolution_op_smul_eq_convolution_mul_inv, one_mul, inv_inv]
  have hmain := card_add_card_le_card_mul_add_card_inter_inv h1
  rwa [hcardB', hcardMul, hconv] at hmain

/-- Subtracted form of the **Kemperman--Wehn inequality**: for finite subsets `A, B` of an
arbitrary group `G` and any `g ∈ A * B`, `#A + #B - A.convolution B g ≤ #(A * B)`. -/
@[to_additive card_add_card_sub_addConvolution_le_card_add
/-- Subtracted form of the **Kemperman--Wehn inequality**: for finite subsets `A, B` of an
arbitrary additive group `G` and any `g ∈ A + B`, `#A + #B - A.addConvolution B g ≤ #(A + B)`. -/]
theorem card_add_card_sub_convolution_le_card_mul (hg : g ∈ A * B) :
    #A + #B - A.convolution B g ≤ #(A * B) :=
  Nat.sub_le_iff_le_add.mpr (card_add_card_le_card_mul_add_convolution hg)

end Group

end KempermanWehn

end Finset

/-! ### 2. Set-level multiplicative and additive convolution -/

namespace Set

section Group

variable {G : Type*} [Group G] {A B : Set G} {s x y : G}

/-- Given subsets `A` and `B` of a group `G`, the set-level convolution `A.convolution B : G → ℕ`
maps `x : G` to the natural-number cardinality of the representation fiber
`{ab ∈ A ×ˢ B | ab.1 * ab.2 = x}` (taking value `0` if the fiber is infinite, though every fiber
is finite whenever `A` or `B` is finite). -/
@[to_additive addConvolution
/-- Given subsets `A` and `B` of an additive group `G`, the set-level additive convolution
`A.addConvolution B : G → ℕ` maps `x : G` to the natural-number cardinality of the representation
fiber `{ab ∈ A ×ˢ B | ab.1 + ab.2 = x}` (taking value `0` if the fiber is infinite, though every
fiber is finite whenever `A` or `B` is finite). -/]
noncomputable def convolution (A B : Set G) : G → ℕ :=
  fun x ↦ {ab ∈ A ×ˢ B | ab.1 * ab.2 = x}.ncard

@[to_additive addConvolution_def]
lemma convolution_def (A B : Set G) :
    A.convolution B = fun x ↦ {ab ∈ A ×ˢ B | ab.1 * ab.2 = x}.ncard :=
  rfl

@[to_additive addConvolution_apply]
lemma convolution_apply (A B : Set G) (x : G) :
    A.convolution B x = {ab ∈ A ×ˢ B | ab.1 * ab.2 = x}.ncard :=
  rfl

/-- Set-level convolution of coerced `Finset`s agrees with `Finset.convolution`. -/
@[to_additive (attr := simp, grind =) coe_addConvolution
/-- Set-level additive convolution of coerced `Finset`s agrees with `Finset.addConvolution`. -/]
lemma coe_convolution [DecidableEq G] (A B : Finset G) (x : G) :
    (A : Set G).convolution (B : Set G) x = A.convolution B x := by
  rw [convolution_apply, ← Finset.card_mul_eq, ← Set.ncard_coe_finset]
  congr 1
  ext ab
  simp only [Finset.coe_filter, mem_ofPred_eq, Finset.mem_coe, Finset.mem_product, mem_prod]

/-- The natural-number cardinality of `(x • A) ∩ (y • B)` equals `A.convolution B⁻¹ (x⁻¹ * y)`
without any finiteness or decidability hypotheses. -/
@[to_additive
/-- The natural-number cardinality of `(x +ᵥ A) ∩ (y +ᵥ B)` equals
`A.addConvolution (-B) (-x + y)` without any finiteness or decidability hypotheses. -/]
lemma ncard_smul_inter_smul (A B : Set G) (x y : G) :
    ((x • A) ∩ (y • B)).ncard = A.convolution B⁻¹ (x⁻¹ * y) := by
  rw [convolution_apply]
  refine BijOn.ncard_eq (f := fun z ↦ (x⁻¹ * z, z⁻¹ * y)) ⟨?_, ?_, ?_⟩
  · rintro z ⟨hzA, hzB⟩
    rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul] at hzA hzB
    refine ⟨⟨hzA, ?_⟩, ?_⟩
    · rw [mem_inv, mul_inv_rev, inv_inv]
      exact hzB
    · dsimp
      rw [← mul_assoc, mul_inv_cancel_right]
  · intro z₁ _ z₂ _ hEq
    have hfst : x⁻¹ * z₁ = x⁻¹ * z₂ := congrArg Prod.fst hEq
    exact mul_left_cancel hfst
  · rintro ⟨a, u⟩ ⟨⟨ha, hu⟩, hau⟩
    dsimp at hau
    refine ⟨x * a, ⟨smul_mem_smul_set ha, ?_⟩, ?_⟩
    · rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul]
      have hy : y⁻¹ * (x * a) = u⁻¹ := by
        calc
          y⁻¹ * (x * a) = (a * u)⁻¹ * a := by
            rw [hau, mul_inv_rev, inv_inv, ← mul_assoc]
          _ = u⁻¹ * (a⁻¹ * a) := by rw [mul_inv_rev, mul_assoc]
          _ = u⁻¹ := by rw [inv_mul_cancel, mul_one]
      rw [hy]
      exact mem_inv.mp hu
    · ext
      · exact inv_mul_cancel_left x a
      · dsimp
        calc
          (x * a)⁻¹ * y = a⁻¹ * (x⁻¹ * y) := by rw [mul_inv_rev, mul_assoc]
          _ = a⁻¹ * (a * u) := by rw [← hau]
          _ = u := inv_mul_cancel_left a u

/-- The natural-number cardinality of `A ∩ (x • B)` equals `A.convolution B⁻¹ x`. -/
@[to_additive
/-- The natural-number cardinality of `A ∩ (x +ᵥ B)` equals `A.addConvolution (-B) x`. -/]
lemma ncard_inter_smul (A B : Set G) (x : G) :
    (A ∩ (x • B)).ncard = A.convolution B⁻¹ x := by
  simpa using ncard_smul_inter_smul A B 1 x

/-- The natural-number cardinality of `(x • A) ∩ B` equals `A.convolution B⁻¹ x⁻¹`. -/
@[to_additive
/-- The natural-number cardinality of `(x +ᵥ A) ∩ B` equals `A.addConvolution (-B) (-x)`. -/]
lemma ncard_smul_inter (A B : Set G) (x : G) :
    ((x • A) ∩ B).ncard = A.convolution B⁻¹ x⁻¹ := by
  simpa using ncard_smul_inter_smul A B x 1

/-- The natural-number cardinality of `A ∩ (x • B⁻¹)` equals `A.convolution B x`. -/
@[to_additive
/-- The natural-number cardinality of `A ∩ (x +ᵥ -B)` equals `A.addConvolution B x`. -/]
lemma ncard_inter_smul_inv (A B : Set G) (x : G) :
    (A ∩ (x • B⁻¹)).ncard = A.convolution B x := by
  rw [ncard_inter_smul, inv_inv]

@[to_additive]
private lemma inter_smul_inv_nonempty_iff (A B : Set G) (x : G) :
    (A ∩ (x • B⁻¹)).Nonempty ↔ x ∈ A * B := by
  constructor
  · rintro ⟨a, ha, hxB⟩
    rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_inv, mul_inv_rev, inv_inv] at hxB
    have hprod : a * (a⁻¹ * x) = x := mul_inv_cancel_left a x
    exact hprod ▸ mul_mem_mul ha hxB
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨a, ha, ?_⟩
    rw [mem_smul_set_iff_inv_smul_mem, smul_eq_mul, mem_inv, mul_inv_rev, inv_inv]
    simpa [← mul_assoc] using hb

/-- When `A` is finite, `0 < A.convolution B x` holds if and only if `x ∈ A * B`. -/
@[to_additive addConvolution_pos_of_left
/-- When `A` is finite, `0 < A.addConvolution B x` holds if and only if `x ∈ A + B`. -/]
lemma convolution_pos_of_left (hA : A.Finite) :
    0 < A.convolution B x ↔ x ∈ A * B := by
  rw [← ncard_inter_smul_inv, ncard_pos (hA.inter_of_left _), inter_smul_inv_nonempty_iff]

/-- When `B` is finite, `0 < A.convolution B x` holds if and only if `x ∈ A * B`. -/
@[to_additive addConvolution_pos_of_right
/-- When `B` is finite, `0 < A.addConvolution B x` holds if and only if `x ∈ A + B`. -/]
lemma convolution_pos_of_right (hB : B.Finite) :
    0 < A.convolution B x ↔ x ∈ A * B := by
  have hfin : (A ∩ (x • B⁻¹)).Finite := (hB.inv.map _).inter_of_right _
  rw [← ncard_inter_smul_inv, ncard_pos hfin, inter_smul_inv_nonempty_iff]

/-- When `A` is finite, `A.convolution B x = 0` holds if and only if `x ∉ A * B`. -/
@[to_additive addConvolution_eq_zero_of_left
/-- When `A` is finite, `A.addConvolution B x = 0` holds if and only if `x ∉ A + B`. -/]
lemma convolution_eq_zero_of_left (hA : A.Finite) :
    A.convolution B x = 0 ↔ x ∉ A * B := by
  rw [← convolution_pos_of_left hA]
  omega

/-- When `B` is finite, `A.convolution B x = 0` holds if and only if `x ∉ A * B`. -/
@[to_additive addConvolution_eq_zero_of_right
/-- When `B` is finite, `A.addConvolution B x = 0` holds if and only if `x ∉ A + B`. -/]
lemma convolution_eq_zero_of_right (hB : B.Finite) :
    A.convolution B x = 0 ↔ x ∉ A * B := by
  rw [← convolution_pos_of_right hB]
  omega

/-- When `A` is finite, `A.convolution B x ≤ A.ncard`. -/
@[to_additive addConvolution_le_ncard_left
/-- When `A` is finite, `A.addConvolution B x ≤ A.ncard`. -/]
lemma convolution_le_ncard_left (hA : A.Finite) :
    A.convolution B x ≤ A.ncard := by
  rw [← ncard_inter_smul_inv]
  exact ncard_inter_le_ncard_left A (x • B⁻¹) hA

/-- When `B` is finite, `A.convolution B x ≤ B.ncard`. -/
@[to_additive addConvolution_le_ncard_right
/-- When `B` is finite, `A.addConvolution B x ≤ B.ncard`. -/]
lemma convolution_le_ncard_right (hB : B.Finite) :
    A.convolution B x ≤ B.ncard := by
  have hEq : A.convolution B x = ((x⁻¹ • A) ∩ B⁻¹).ncard := by
    rw [ncard_smul_inter, inv_inv, inv_inv]
  have hncard_inv : B⁻¹.ncard = B.ncard := by
    rw [← image_inv_eq_inv]
    exact ncard_image_of_injective B inv_injective
  rw [hEq, ← hncard_inv]
  exact ncard_inter_le_ncard_right (x⁻¹ • A) B⁻¹ hB.inv

/-- Inversion symmetry of set-level convolution: `A.convolution B x⁻¹ = B⁻¹.convolution A⁻¹ x`. -/
@[to_additive (attr := simp, grind =) addConvolution_neg
/-- Negation symmetry of set-level additive convolution:
`A.addConvolution B (-x) = (-B).addConvolution (-A) x`. -/]
lemma convolution_inv (A B : Set G) (x : G) :
    A.convolution B x⁻¹ = B⁻¹.convolution A⁻¹ x := by
  nth_rw 1 [← inv_inv B]
  rw [← ncard_smul_inter, ← ncard_inter_smul, inter_comm]

/-- Associativity of internal translation in set-level convolution:
`(A <• s).convolution B = A.convolution (s • B)`. -/
@[to_additive (attr := simp, grind =) op_vadd_addConvolution_eq_addConvolution_vadd
/-- Associativity of internal translation in set-level additive convolution:
`(A <+ᵥ s).addConvolution B = A.addConvolution (s +ᵥ B)`. -/]
lemma op_smul_convolution_eq_convolution_smul (A B : Set G) (s : G) :
    (A <• s).convolution B = A.convolution (s • B) := by
  funext x
  rw [convolution_apply, convolution_apply]
  refine BijOn.ncard_eq (f := fun ab ↦ (ab.1 * s⁻¹, s * ab.2)) ⟨?_, ?_, ?_⟩
  · rintro ⟨u, b⟩ ⟨⟨hu, hb⟩, hub⟩
    dsimp at hub ⊢
    refine ⟨⟨?_, smul_mem_smul_set hb⟩, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := mem_smul_set.mp hu
      simpa [op_smul_eq_mul, mul_assoc] using ha
    · rw [mul_assoc, inv_mul_cancel_left, hub]
  · rintro ⟨u₁, b₁⟩ _ ⟨u₂, b₂⟩ _ hEq
    dsimp at hEq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    exact Prod.ext (mul_right_cancel (b := s⁻¹) h1) (mul_left_cancel h2)
  · rintro ⟨a, v⟩ ⟨⟨ha, hv⟩, hav⟩
    dsimp at hav ⊢
    refine ⟨(a * s, s⁻¹ * v), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact smul_mem_smul_set ha
    · obtain ⟨b, hb, rfl⟩ := mem_smul_set.mp hv
      simpa using hb
    · dsimp
      rw [mul_assoc, mul_inv_cancel_left, hav]
    · dsimp
      rw [mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left]

/-- Left-translation covariance of set-level convolution:
`(s •> A).convolution B x = A.convolution B (s⁻¹ * x)`. -/
@[to_additive (attr := simp, grind =) vadd_addConvolution_eq_addConvolution_neg_add
/-- Left-translation covariance of set-level additive convolution:
`(s +ᵥ A).addConvolution B x = A.addConvolution B (-s + x)`. -/]
lemma smul_convolution_eq_convolution_inv_mul (A B : Set G) (s x : G) :
    (s •> A).convolution B x = A.convolution B (s⁻¹ * x) := by
  nth_rw 1 [← inv_inv x, ← inv_inv (s⁻¹ * x)]
  rw [← inv_inv B, ← ncard_smul_inter, ← ncard_smul_inter, mul_inv_rev, inv_inv, smul_smul]

/-- Right-translation covariance of set-level convolution:
`A.convolution (B <• s) x = A.convolution B (x * s⁻¹)`. -/
@[to_additive (attr := simp, grind =) addConvolution_op_vadd_eq_addConvolution_add_neg
/-- Right-translation covariance of set-level additive convolution:
`A.addConvolution (B <+ᵥ s) x = A.addConvolution B (x + -s)`. -/]
lemma convolution_op_smul_eq_convolution_mul_inv (A B : Set G) (s x : G) :
    A.convolution (B <• s) x = A.convolution B (x * s⁻¹) := by
  have hinv : (B <• s)⁻¹ = s⁻¹ • B⁻¹ := by
    ext u
    simp only [mem_inv, mem_smul_set, op_smul_eq_mul, smul_eq_mul]
    constructor
    · rintro ⟨b, hb, hbu⟩
      refine ⟨b⁻¹, ?_, ?_⟩
      · rwa [inv_inv]
      · rw [← mul_inv_rev, hbu, inv_inv]
    · rintro ⟨v, hv, rfl⟩
      refine ⟨v⁻¹, mem_inv.mp hv, ?_⟩
      rw [mul_inv_rev, inv_inv]
  rw [← ncard_inter_smul_inv, hinv, smul_smul, ncard_inter_smul_inv]

/-- **Set-level Kemperman--Wehn inequality** (multiplicative form): for finite subsets `A, B` of an
arbitrary (not necessarily commutative) group `G` and any `g ∈ A * B`,
`A.ncard + B.ncard ≤ (A * B).ncard + A.convolution B g`. -/
@[to_additive ncard_add_ncard_le_ncard_add_add_addConvolution
/-- **Set-level Kemperman--Wehn inequality** (additive form): for finite subsets `A, B` of an
arbitrary (not necessarily commutative) additive group `G` and any `g ∈ A + B`,
`A.ncard + B.ncard ≤ (A + B).ncard + A.addConvolution B g`. -/]
theorem ncard_add_ncard_le_ncard_mul_add_convolution {g : G} (hA : A.Finite) (hB : B.Finite)
    (hg : g ∈ A * B) :
    A.ncard + B.ncard ≤ (A * B).ncard + A.convolution B g := by
  classical
  lift A to Finset G using hA
  lift B to Finset G using hB
  rw [← Finset.coe_mul] at hg ⊢
  rw [ncard_coe_finset, ncard_coe_finset, ncard_coe_finset, coe_convolution]
  exact Finset.card_add_card_le_card_mul_add_convolution (Finset.mem_coe.mp hg)

/-- Subtracted form of the **set-level Kemperman--Wehn inequality**: for finite subsets `A, B` of
an arbitrary group `G` and any `g ∈ A * B`,
`A.ncard + B.ncard - A.convolution B g ≤ (A * B).ncard`. -/
@[to_additive ncard_add_ncard_sub_addConvolution_le_ncard_add
/-- Subtracted form of the **set-level Kemperman--Wehn inequality**: for finite subsets `A, B` of
an arbitrary additive group `G` and any `g ∈ A + B`,
`A.ncard + B.ncard - A.addConvolution B g ≤ (A + B).ncard`. -/]
theorem ncard_add_ncard_sub_convolution_le_ncard_mul {g : G} (hA : A.Finite) (hB : B.Finite)
    (hg : g ∈ A * B) :
    A.ncard + B.ncard - A.convolution B g ≤ (A * B).ncard :=
  Nat.sub_le_iff_le_add.mpr (ncard_add_ncard_le_ncard_mul_add_convolution hA hB hg)

end Group

end Set

/-! ### 3. Nonabelian non-coset equality witness and membership sharpness -/

namespace Finset

private lemma coe_ne_smul_subgroup_perm_fin_three_of_card_eq_four
    {S : Finset (Equiv.Perm (Fin 3))} (hS : #S = 4)
    (H : Subgroup (Equiv.Perm (Fin 3))) (x : Equiv.Perm (Fin 3)) :
    (S : Set (Equiv.Perm (Fin 3))) ≠ x • (H : Set (Equiv.Perm (Fin 3))) := by
  intro hcoset
  have hncard := congrArg Set.ncard hcoset
  rw [Set.ncard_coe_finset, hS, ← Set.image_smul,
    Set.ncard_image_of_injective _ (MulAction.injective x), ← Nat.card_coe_set_eq] at hncard
  have hcardH : Nat.card H = 4 := hncard.symm
  have hdvd : Nat.card H ∣ Nat.card (Equiv.Perm (Fin 3)) := H.card_subgroup_dvd_card
  have hcardG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide
  rw [hcardH, hcardG] at hdvd
  omega

/-- Concrete nonabelian equality witness for the Kemperman--Wehn inequality in
`Equiv.Perm (Fin 3)`: taking `A = A₃ ∪ {(0 1)}`, `B = A₃ ∪ {(1 2)}`, and `g = (0 1)` gives
`#A = #B = 4`, `#(A * B) = 6`, `g ∈ A * B`, `A.convolution B g = 2`, exact equality
`#A + #B = #(A * B) + A.convolution B g`, and neither `A` nor `B` is a left coset of any subgroup
of `Equiv.Perm (Fin 3)`. -/
theorem exists_nonabelian_kemperman_wehn_eq_perm_fin_three :
    ∃ (A B : Finset (Equiv.Perm (Fin 3))) (g : Equiv.Perm (Fin 3)),
      #A = 4 ∧ #B = 4 ∧ #(A * B) = 6 ∧ g ∈ A * B ∧ A.convolution B g = 2 ∧
      #A + #B = #(A * B) + A.convolution B g ∧
      (∀ (H : Subgroup (Equiv.Perm (Fin 3))) (x : Equiv.Perm (Fin 3)),
        (A : Set (Equiv.Perm (Fin 3))) ≠ x • (H : Set (Equiv.Perm (Fin 3)))) ∧
      (∀ (H : Subgroup (Equiv.Perm (Fin 3))) (x : Equiv.Perm (Fin 3)),
        (B : Set (Equiv.Perm (Fin 3))) ≠ x • (H : Set (Equiv.Perm (Fin 3)))) := by
  let c₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  let A : Finset (Equiv.Perm (Fin 3)) := {1, c₁, c₂, Equiv.swap 0 1}
  let B : Finset (Equiv.Perm (Fin 3)) := {1, c₁, c₂, Equiv.swap 1 2}
  have hA : #A = 4 := by decide
  have hB : #B = 4 := by decide
  refine ⟨A, B, Equiv.swap 0 1, hA, hB, by decide, by decide, by decide, by decide,
    coe_ne_smul_subgroup_perm_fin_three_of_card_eq_four hA,
    coe_ne_smul_subgroup_perm_fin_three_of_card_eq_four hB⟩

end Finset

namespace ZMod

/-- In `ZMod 4`, the nonempty subsets `A = B = {0, 2}` and `g = 1 ∉ A + B` satisfy
`#(A + B) + A.addConvolution B g < #A + #B`, demonstrating that the membership hypothesis
`g ∈ A + B` in the Kemperman--Wehn inequality cannot be omitted. -/
theorem exists_add_card_gt_card_add_add_addConvolution_of_notMem :
    ∃ (A B : Finset (ZMod 4)) (g : ZMod 4),
      A.Nonempty ∧ B.Nonempty ∧ g ∉ A + B ∧
      #(A + B) + A.addConvolution B g < #A + #B :=
  ⟨{0, 2}, {0, 2}, 1, by decide, by decide, by decide, by decide⟩

end ZMod

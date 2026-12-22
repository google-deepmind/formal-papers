module

public import PaperLib.Combinatorics.DifferenceSet.Defs

/-!
# Menon Difference Sets, Complementation, and Small-Order Constructions

This module establishes the foundational definitions, complementation laws, `@[to_additive]`
multiplicative–additive bridges, translation and isomorphism invariance, product-fiber difference
multiplicity decompositions, and explicit small-order constructions ($n = 1, 2, 3$) for Menon
(Hadamard) difference sets in finite groups.

1. **Complement and product-fiber difference multiplicities** (`Finset.mulDiffCount_univ_right`,
   `Finset.mulDiffCount_univ_left`, `Finset.mulDiffCount_univ_sdiff_add_two_mul`,
   `Finset.mulDiffCount_univ_sdiff`, `Finset.mulDiffCount_image_mul_left`,
   `Finset.mulDiffCount_biUnion_singleton_product`).
2. **General difference-set complementation** (`Finset.IsMulDifferenceSet.univ_sdiff`,
   `Finset.IsDifferenceSet.univ_sdiff`, `Finset.isMulDifferenceSet_univ_sdiff_iff`,
   `Finset.isMulDifferenceSet_univ_sdiff_menon_add_iff`,
   `Finset.isMulDifferenceSet_univ_sdiff_menon_sub_iff`).
3. **Multiplicative and additive Menon difference sets** (`Finset.IsMenonDifferenceSet`,
   `Finset.IsAddMenonDifferenceSet`, `Finset.isMenonDifferenceSet_iff_of_card_eq`,
   `Finset.isMenonDifferenceSet_univ_sdiff_iff`, `MulEquiv.isMenonDifferenceSet_map_iff`,
   `Finset.IsMenonDifferenceSet.image_mul_right`, `Finset.IsMenonDifferenceSet.image_mul_left`,
   `Finset.isMenonDifferenceSet_map_ofAdd_iff`, `Finset.isAddMenonDifferenceSet_map_ofMul_iff`).
4. **Small-order constructions ($n = 1, 2, 3$)** (`Finset.menon16AddSet`, `Finset.menon16MulSet`,
   `Finset.menon36AddSet`, `Finset.menon36MulSet`, together with their difference-set and Menon
   difference-set proofs and negative non-tautology benchmark).

## Main declarations

- `Finset.IsMenonDifferenceSet`, `Finset.IsAddMenonDifferenceSet`,
  `Finset.IsMenonDifferenceSet.exists_pos_card_eq`, `Finset.isMenonDifferenceSet_iff_of_card_eq`,
  `Finset.isMenonDifferenceSet_of_sub`, `Finset.isMenonDifferenceSet_of_add`.
- `Finset.mulDiffCount_univ_sdiff_add_two_mul`, `Finset.IsMulDifferenceSet.univ_sdiff`,
  `Finset.IsDifferenceSet.univ_sdiff`, `Finset.isMulDifferenceSet_univ_sdiff_iff`,
  `Finset.isMulDifferenceSet_univ_sdiff_menon_add_iff`,
  `Finset.isMenonDifferenceSet_univ_sdiff_iff`.
- `MulEquiv.isMenonDifferenceSet_map_iff`, `AddEquiv.isAddMenonDifferenceSet_map_iff`,
  `Finset.IsMenonDifferenceSet.image_mul_right`, `Finset.IsMenonDifferenceSet.image_mul_left`,
  `Finset.isMenonDifferenceSet_map_ofAdd_iff`, `Finset.isAddMenonDifferenceSet_map_ofMul_iff`.
- `Finset.isMenonDifferenceSet_singleton_of_card_eq_four`,
  `Finset.isMenonDifferenceSet_univ_sdiff_singleton_of_card_eq_four`,
  `Finset.menon16AddSet`, `Finset.menon16MulSet`, `Finset.isDifferenceSet_menon16AddSet`,
  `Finset.isMenonDifferenceSet_menon16MulSet`, `Finset.menon36AddSet`, `Finset.menon36MulSet`,
  `Finset.isDifferenceSet_menon36AddSet`, `Finset.isMenonDifferenceSet_menon36MulSet`.

## References

* Stephen P. Humphries, Nathan L. Nicholson, *Difference sets disjoint from a subgroup II:
  groups of order $4p^2$*, arXiv:2103.09892 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

section ComplementDiffCount

variable {G : Type*} [Group G] [DecidableEq G]

/-- Every element `g : G` occurs `#A` times as `a * b⁻¹` with `(a, b) ∈ A ×ˢ univ`. -/
@[to_additive (attr := simp, grind =)
/-- Every element `g : G` occurs `#A` times as `a - b` with `(a, b) ∈ A ×ˢ univ`. -/]
theorem mulDiffCount_univ_right [Fintype G] (A : Finset G) (g : G) :
    mulDiffCount A univ g = #A := by
  rw [mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    exact hp.1.1
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
    rw [mem_filter] at hp₁ hp₂
    dsimp at hp₁ hp₂
    have hb₁ : b₁ = g⁻¹ * a₁ := by
      have := congrArg (fun x ↦ g⁻¹ * x * b₁) hp₁.2
      simpa [mul_assoc] using this.symm
    have hb₂ : b₂ = g⁻¹ * a₁ := by
      have := congrArg (fun x ↦ g⁻¹ * x * b₂) hp₂.2
      simpa [mul_assoc] using this.symm
    exact Prod.ext rfl (hb₁.trans hb₂.symm)
  · intro a ha
    refine ⟨(a, g⁻¹ * a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_univ _⟩, ?_⟩, rfl⟩
    simp

/-- Every element `g : G` occurs `#B` times as `a * b⁻¹` with `(a, b) ∈ univ ×ˢ B`. -/
@[to_additive (attr := simp, grind =)
/-- Every element `g : G` occurs `#B` times as `a - b` with `(a, b) ∈ univ ×ˢ B`. -/]
theorem mulDiffCount_univ_left [Fintype G] (B : Finset G) (g : G) :
    mulDiffCount univ B g = #B := by
  rw [← inv_inv g, mulDiffCount_inv_comm, mulDiffCount_univ_right]

/-- `Finset.mulDiffCount` is additive across disjoint unions in the first argument. -/
@[to_additive
/-- `Finset.addDiffCount` is additive across disjoint unions in the first argument. -/]
theorem mulDiffCount_union_left {A₁ A₂ : Finset G} (h : Disjoint A₁ A₂) (B : Finset G) (g : G) :
    mulDiffCount (A₁ ∪ A₂) B g = mulDiffCount A₁ B g + mulDiffCount A₂ B g := by
  rw [mulDiffCount_def, mulDiffCount_def, mulDiffCount_def, union_product, filter_union]
  refine card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _) ?_)
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h₁ h₂
  exact Finset.disjoint_left.mp h (mem_product.mp h₁).1 (mem_product.mp h₂).1

/-- `Finset.mulDiffCount` is additive across disjoint unions in the second argument. -/
@[to_additive
/-- `Finset.addDiffCount` is additive across disjoint unions in the second argument. -/]
theorem mulDiffCount_union_right (A : Finset G) {B₁ B₂ : Finset G} (h : Disjoint B₁ B₂) (g : G) :
    mulDiffCount A (B₁ ∪ B₂) g = mulDiffCount A B₁ g + mulDiffCount A B₂ g := by
  rw [← inv_inv g, mulDiffCount_inv_comm, mulDiffCount_union_left h, mulDiffCount_inv_comm,
    mulDiffCount_inv_comm, inv_inv]

/-- Subtraction-free complement identity for difference multiplicities:
`mulDiffCount (univ \ D) (univ \ D) g + 2 * #D = Fintype.card G + mulDiffCount D D g`. -/
@[to_additive addDiffCount_univ_sdiff_add_two_mul
/-- Subtraction-free complement identity for additive difference multiplicities:
`addDiffCount (univ \ D) (univ \ D) g + 2 * #D = Fintype.card G + addDiffCount D D g`. -/]
theorem mulDiffCount_univ_sdiff_add_two_mul [Fintype G] (D : Finset G) (g : G) :
    mulDiffCount ((univ : Finset G) \ D) ((univ : Finset G) \ D) g + 2 * #D =
      Fintype.card G + mulDiffCount D D g := by
  have hunion : D ∪ (univ \ D) = (univ : Finset G) := union_sdiff_of_subset (subset_univ D)
  have hdisj : Disjoint D ((univ : Finset G) \ D) := disjoint_sdiff
  have h1 : mulDiffCount D D g + mulDiffCount D ((univ : Finset G) \ D) g = #D := by
    rw [← mulDiffCount_union_right D hdisj g, hunion, mulDiffCount_univ_right]
  have h2 : mulDiffCount D ((univ : Finset G) \ D) g +
      mulDiffCount ((univ : Finset G) \ D) ((univ : Finset G) \ D) g = Fintype.card G - #D := by
    rw [← mulDiffCount_union_left hdisj ((univ : Finset G) \ D) g, hunion, mulDiffCount_univ_left,
      card_sdiff_of_subset (subset_univ D), card_univ]
  have hle : #D ≤ Fintype.card G := card_le_univ D
  omega

/-- Difference multiplicity of the complement `(univ : Finset G) \ D` at any `g : G`. -/
@[to_additive
/-- Additive difference multiplicity of the complement `(univ : Finset G) \ D` at any `g : G`. -/]
theorem mulDiffCount_univ_sdiff [Fintype G] (D : Finset G) (g : G) :
    mulDiffCount ((univ : Finset G) \ D) ((univ : Finset G) \ D) g =
      Fintype.card G + mulDiffCount D D g - 2 * #D := by
  have h := mulDiffCount_univ_sdiff_add_two_mul D g
  omega

/-- Simultaneous left translation conjugates the target argument of `Finset.mulDiffCount`. -/
@[to_additive
/-- Simultaneous left translation conjugates the target argument of `Finset.addDiffCount`. -/]
theorem mulDiffCount_image_mul_left (A B : Finset G) (g x : G) :
    mulDiffCount (A.image (x * ·)) (B.image (x * ·)) g = mulDiffCount A B (x⁻¹ * g * x) := by
  rw [mulDiffCount_def, mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ (x⁻¹ * p.1, x⁻¹ * p.2)) ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp
    rw [mem_filter, mem_product] at hp ⊢
    rcases mem_image.mp hp.1.1 with ⟨a, ha, rfl⟩
    rcases mem_image.mp hp.1.2 with ⟨b, hb, rfl⟩
    simp only [inv_mul_cancel_left]
    refine ⟨⟨ha, hb⟩, ?_⟩
    have hmul := congrArg (fun z ↦ x⁻¹ * z * x) hp.2
    simpa [mul_assoc] using hmul
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    injection h with ha hb
    exact Prod.ext ((mul_right_inj x⁻¹).mp ha) ((mul_right_inj x⁻¹).mp hb)
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    refine ⟨(x * a, x * b), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_image_of_mem _ hp.1.1, mem_image_of_mem _ hp.1.2⟩, ?_⟩, by simp⟩
    dsimp at hp ⊢
    calc
      (x * a) * (x * b)⁻¹ = x * (a * b⁻¹) * x⁻¹ := by simp [mul_assoc]
      _ = x * (x⁻¹ * g * x) * x⁻¹ := by rw [hp.2]
      _ = g := by simp [mul_assoc]

end ComplementDiffCount

section FiberCard

variable {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]

/-- Cardinality of a first-coordinate fiber union `⋃ a, {a} ×ˢ F a` in a product type. -/
theorem card_biUnion_singleton_product (F : A → Finset B) :
    #((univ : Finset A).biUnion fun a ↦ ({a} : Finset A) ×ˢ F a) = ∑ a : A, #(F a) := by
  rw [card_biUnion]
  · simp
  · intro a₁ _ a₂ _ hne
    change Disjoint (({a₁} : Finset A) ×ˢ F a₁) (({a₂} : Finset A) ×ˢ F a₂)
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h₁ h₂
    rw [mem_product, mem_singleton] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)

end FiberCard

section FiberDiffCount

variable {A B : Type*} [Group A] [Group B] [DecidableEq A] [DecidableEq B]

/-- Fiber decomposition of `Finset.mulDiffCount` on a product group `A × B` for a subset
`⋃ a, {a} ×ˢ F a`. -/
@[to_additive
/-- Fiber decomposition of `Finset.addDiffCount` on an additive product group `A × B` for a subset
`⋃ a, {a} ×ˢ F a`. -/]
theorem mulDiffCount_biUnion_singleton_product [Fintype A] (F : A → Finset B) (u : A) (w : B) :
    mulDiffCount ((univ : Finset A).biUnion fun a ↦ ({a} : Finset A) ×ˢ F a)
      ((univ : Finset A).biUnion fun a ↦ ({a} : Finset A) ×ˢ F a) (u, w) =
      ∑ a : A, mulDiffCount (F (u * a)) (F a) w := by
  let U := (univ : Finset A).biUnion fun a ↦ ({a} : Finset A) ×ˢ F a
  have hmemU : ∀ (a : A) (b : B), (a, b) ∈ U ↔ b ∈ F a := by
    intro a b
    simp [U]
  have hsigma : ∑ a : A, mulDiffCount (F (u * a)) (F a) w =
      #((univ : Finset A).sigma fun a ↦
        ((F (u * a) ×ˢ F a).filter fun q ↦ q.1 * q.2⁻¹ = w)) := by
    simp only [card_sigma, mulDiffCount_def]
  rw [hsigma, mulDiffCount_def]
  refine Finset.card_bij (fun p _ ↦ ⟨p.2.1, (p.1.2, p.2.2)⟩) ?_ ?_ ?_
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp
    rw [mem_filter, mem_product] at hp
    have heq := Prod.ext_iff.mp hp.2
    dsimp at heq
    have ha₁ : a₁ = u * a₂ := eq_mul_of_mul_inv_eq heq.1
    subst ha₁
    rw [mem_sigma, mem_filter, mem_product]
    exact ⟨mem_univ _, ⟨(hmemU _ _).mp hp.1.1, (hmemU _ _).mp hp.1.2⟩, heq.2⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hp₁ ⟨⟨a₁', b₁'⟩, ⟨a₂', b₂'⟩⟩ hp₂ h
    rw [Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, hb⟩
    have hb' : (b₁, b₂) = (b₁', b₂') := eq_of_heq hb
    injection hb' with hb₁ hb₂
    subst hb₁ hb₂
    rw [mem_filter] at hp₁ hp₂
    have ha₁ : a₁ = u * a₂ := eq_mul_of_mul_inv_eq (Prod.ext_iff.mp hp₁.2).1
    have ha₁' : a₁' = u * a₂ := eq_mul_of_mul_inv_eq (Prod.ext_iff.mp hp₂.2).1
    exact Prod.ext (Prod.ext (ha₁.trans ha₁'.symm) rfl) rfl
  · rintro ⟨a, ⟨b₁, b₂⟩⟩ hs
    rw [mem_sigma, mem_filter, mem_product] at hs
    refine ⟨((u * a, b₁), (a, b₂)), mem_filter.mpr ⟨mem_product.mpr
      ⟨(hmemU _ _).mpr hs.2.1.1, (hmemU _ _).mpr hs.2.1.2⟩, ?_⟩, rfl⟩
    exact Prod.ext (mul_inv_cancel_right u a) hs.2.2

end FiberDiffCount

section AddDifferenceSetComplement

variable {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]

/-- Complementation for additive difference sets: if `D` is a `(v, k, l)`-difference set in `H`,
then `(univ : Finset H) \ D` is a `(v, v - k, v + l - 2 * k)`-difference set in `H`. -/
theorem IsDifferenceSet.univ_sdiff {v k l : ℕ} {D : Finset H}
    (hD : D.IsDifferenceSet v k l) :
    ((univ : Finset H) \ D).IsDifferenceSet v (v - k) (v + l - 2 * k) := by
  rw [isDifferenceSet_iff_addDiffCount] at hD ⊢
  refine ⟨hD.1, ?_, fun d hd ↦ ?_⟩
  · rw [card_sdiff_of_subset (subset_univ D), card_univ, hD.1, hD.2.1]
  · rw [addDiffCount_univ_sdiff, hD.1, hD.2.2 d hd, hD.2.1]

/-- On any additive group of order `v > 1`, every `(v, k, l)`-difference set satisfies
`2 * k ≤ v + l`. -/
theorem IsDifferenceSet.two_mul_le_add {v k l : ℕ} {D : Finset H}
    (hD : D.IsDifferenceSet v k l) (hv : 1 < v) : 2 * k ≤ v + l := by
  rw [isDifferenceSet_iff_addDiffCount] at hD
  have hcard : 1 < Fintype.card H := hD.1 ▸ hv
  have : Nontrivial H := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨d, hd⟩ := exists_ne (0 : H)
  have h := addDiffCount_univ_sdiff_add_two_mul D d
  rw [hD.1, hD.2.2 d hd, hD.2.1] at h
  omega

end AddDifferenceSetComplement

section DifferenceSetComplement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Complementation for multiplicative difference sets: if `D` is a `(v, k, l)`-difference set in
`G`, then `(univ : Finset G) \ D` is a `(v, v - k, v + l - 2 * k)`-difference set in `G`. -/
@[to_additive existing]
theorem IsMulDifferenceSet.univ_sdiff {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) :
    ((univ : Finset G) \ D).IsMulDifferenceSet v (v - k) (v + l - 2 * k) := by
  rw [isMulDifferenceSet_iff]
  refine ⟨hD.card_group, ?_, fun d hd ↦ ?_⟩
  · rw [card_sdiff_of_subset (subset_univ D), card_univ, hD.card_group, hD.card]
  · rw [mulDiffCount_univ_sdiff, hD.card_group, hD.mulDiffCount_eq hd, hD.card]

/-- On any group of order `v > 1`, every `(v, k, l)`-difference set satisfies `2 * k ≤ v + l`,
guaranteeing that `v + l - 2 * k` involves no truncated natural-number subtraction. -/
@[to_additive existing IsDifferenceSet.two_mul_le_add]
theorem IsMulDifferenceSet.two_mul_le_add {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) (hv : 1 < v) : 2 * k ≤ v + l := by
  have hcard : 1 < Fintype.card G := hD.card_group ▸ hv
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨d, hd⟩ := exists_ne (1 : G)
  have h := mulDiffCount_univ_sdiff_add_two_mul D d
  rw [hD.card_group, hD.mulDiffCount_eq hd, hD.card] at h
  omega

/-- Guarded two-way complementation equivalence for `(v, k, l)`-difference sets when `k ≤ v` and
`2 * k ≤ v + l`. -/
@[to_additive isDifferenceSet_univ_sdiff_iff
/-- Guarded two-way complementation equivalence for additive `(v, k, l)`-difference sets when
`k ≤ v` and `2 * k ≤ v + l`. -/]
theorem isMulDifferenceSet_univ_sdiff_iff {v k l : ℕ} {D : Finset G}
    (hk : k ≤ v) (hkl : 2 * k ≤ v + l) :
    ((univ : Finset G) \ D).IsMulDifferenceSet v (v - k) (v + l - 2 * k) ↔
      D.IsMulDifferenceSet v k l := by
  constructor
  · intro hC
    have hCC := hC.univ_sdiff
    rw [sdiff_sdiff_eq_self (subset_univ D)] at hCC
    have hk' : v - (v - k) = k := by omega
    have hl' : v + (v + l - 2 * k) - 2 * (v - k) = l := by omega
    rwa [hk', hl'] at hCC
  · exact IsMulDifferenceSet.univ_sdiff

/-- For `0 < n`, `(univ : Finset G) \ D` is a `(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference
set iff `D` is a `(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set. -/
@[to_additive isDifferenceSet_univ_sdiff_menon_add_iff
/-- For `0 < n`, `(univ : Finset G) \ D` is an additive
`(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set iff `D` is an additive
`(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set. -/]
theorem isMulDifferenceSet_univ_sdiff_menon_add_iff {n : ℕ} {D : Finset G} (hn : 0 < n) :
    ((univ : Finset G) \ D).IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n) ↔
      D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) := by
  have hn2 : n ≤ n ^ 2 := by nlinarith
  have hk : 2 * n ^ 2 - n ≤ 4 * n ^ 2 := by omega
  have hkl : 2 * (2 * n ^ 2 - n) ≤ 4 * n ^ 2 + (n ^ 2 - n) := by omega
  have hk_eq : 4 * n ^ 2 - (2 * n ^ 2 - n) = 2 * n ^ 2 + n := by omega
  have hl_eq : 4 * n ^ 2 + (n ^ 2 - n) - 2 * (2 * n ^ 2 - n) = n ^ 2 + n := by omega
  rw [← hk_eq, ← hl_eq]
  exact isMulDifferenceSet_univ_sdiff_iff hk hkl

/-- For `0 < n`, `(univ : Finset G) \ D` is a `(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference
set iff `D` is a `(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set. -/
@[to_additive isDifferenceSet_univ_sdiff_menon_sub_iff
/-- For `0 < n`, `(univ : Finset G) \ D` is an additive
`(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set iff `D` is an additive
`(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set. -/]
theorem isMulDifferenceSet_univ_sdiff_menon_sub_iff {n : ℕ} {D : Finset G} (hn : 0 < n) :
    ((univ : Finset G) \ D).IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ↔
      D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n) := by
  have h := (isMulDifferenceSet_univ_sdiff_menon_add_iff (G := G)
    (D := (univ : Finset G) \ D) hn).symm
  rwa [sdiff_sdiff_eq_self (subset_univ D)] at h

/-- Left translation by `g ∈ G` preserves multiplicative `(v, k, l)`-difference sets in any
(not necessarily abelian) finite group. -/
theorem IsMulDifferenceSet.image_mul_left {v k l : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet v k l) (g : G) :
    (D.image (g * ·)).IsMulDifferenceSet v k l := by
  rw [isMulDifferenceSet_iff]
  refine ⟨hD.card_group, ?_, fun d hd ↦ ?_⟩
  · rw [card_image_of_injective D (mul_right_injective g), hD.card]
  · rw [mulDiffCount_image_mul_left]
    refine hD.mulDiffCount_eq ?_
    intro hconj
    apply hd
    have hmul := congrArg (fun z ↦ g * z * g⁻¹) hconj
    simpa [mul_assoc] using hmul

end DifferenceSetComplement

section MenonDifferenceSet

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- A subset `D` of a finite group `G` is a *Menon* (or *Hadamard*) *difference set* if there
exists `n > 0` such that `D` is a `(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set or a
`(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set in `G`. -/
@[to_additive IsAddMenonDifferenceSet
/-- A subset `D` of a finite additive group `G` is an *additive Menon* (or *Hadamard*) *difference
set* if there exists `n > 0` such that `D` is an additive
`(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set or an additive
`(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set in `G`. -/]
def IsMenonDifferenceSet (D : Finset G) : Prop :=
  ∃ n : ℕ, 0 < n ∧
    (D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ∨
      D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n))

@[to_additive isAddMenonDifferenceSet_def]
lemma isMenonDifferenceSet_def (D : Finset G) :
    D.IsMenonDifferenceSet = (∃ n : ℕ, 0 < n ∧
      (D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ∨
        D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n))) := rfl

@[to_additive (attr := simp, grind =) isAddMenonDifferenceSet_iff]
lemma isMenonDifferenceSet_iff {D : Finset G} :
    D.IsMenonDifferenceSet ↔ ∃ n : ℕ, 0 < n ∧
      (D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ∨
        D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n)) := Iff.rfl

/-- Every Menon difference set lives in a finite group of order `4 * n ^ 2` for some `n > 0`. -/
@[to_additive
/-- Every additive Menon difference set lives in a finite additive group of order `4 * n ^ 2` for
some `n > 0`. -/]
theorem IsMenonDifferenceSet.exists_pos_card_eq {D : Finset G} (hD : D.IsMenonDifferenceSet) :
    ∃ n : ℕ, 0 < n ∧ Fintype.card G = 4 * n ^ 2 := by
  rcases hD with ⟨n, hn, h | h⟩
  · exact ⟨n, hn, h.card_group⟩
  · exact ⟨n, hn, h.card_group⟩

/-- When `Fintype.card G = 4 * n ^ 2`, `D` is a Menon difference set iff `D` satisfies one of the
two Menon parameter triples at that unique parameter `n`. -/
@[to_additive isAddMenonDifferenceSet_iff_of_card_eq
/-- When `Fintype.card G = 4 * n ^ 2`, `D` is an additive Menon difference set iff `D` satisfies
one of the two additive Menon parameter triples at that unique parameter `n`. -/]
theorem isMenonDifferenceSet_iff_of_card_eq {n : ℕ} {D : Finset G}
    (hcard : Fintype.card G = 4 * n ^ 2) :
    D.IsMenonDifferenceSet ↔
      D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n) ∨
        D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n) := by
  have hn : 0 < n := by
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    nlinarith
  constructor
  · rintro ⟨m, _, hm⟩
    have hm_card : Fintype.card G = 4 * m ^ 2 := by
      rcases hm with h | h <;> exact h.card_group
    have hmn : m = n := by nlinarith
    exact hmn ▸ hm
  · intro h
    exact ⟨n, hn, h⟩

/-- Any `(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set is a Menon difference set. -/
@[to_additive isAddMenonDifferenceSet_of_sub
/-- Any additive `(4 * n ^ 2, 2 * n ^ 2 - n, n ^ 2 - n)`-difference set is an additive Menon
difference set. -/]
theorem isMenonDifferenceSet_of_sub {n : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 - n) (n ^ 2 - n)) :
    D.IsMenonDifferenceSet :=
  (isMenonDifferenceSet_iff_of_card_eq hD.card_group).mpr (Or.inl hD)

/-- Any `(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set is a Menon difference set. -/
@[to_additive isAddMenonDifferenceSet_of_add
/-- Any additive `(4 * n ^ 2, 2 * n ^ 2 + n, n ^ 2 + n)`-difference set is an additive Menon
difference set. -/]
theorem isMenonDifferenceSet_of_add {n : ℕ} {D : Finset G}
    (hD : D.IsMulDifferenceSet (4 * n ^ 2) (2 * n ^ 2 + n) (n ^ 2 + n)) :
    D.IsMenonDifferenceSet :=
  (isMenonDifferenceSet_iff_of_card_eq hD.card_group).mpr (Or.inr hD)

/-- Menon difference sets are preserved and reflected by set-theoretic complementation in `G`. -/
@[to_additive isAddMenonDifferenceSet_univ_sdiff_iff
/-- Additive Menon difference sets are preserved and reflected by set-theoretic complementation in
`G`. -/]
theorem isMenonDifferenceSet_univ_sdiff_iff {D : Finset G} :
    ((univ : Finset G) \ D).IsMenonDifferenceSet ↔ D.IsMenonDifferenceSet := by
  simp only [isMenonDifferenceSet_iff]
  refine exists_congr fun n ↦ and_congr_right fun hn ↦ ?_
  rw [isMulDifferenceSet_univ_sdiff_menon_sub_iff hn,
    isMulDifferenceSet_univ_sdiff_menon_add_iff hn, Or.comm]

/-- Forward complementation for Menon difference sets. -/
@[to_additive
/-- Forward complementation for additive Menon difference sets. -/]
theorem IsMenonDifferenceSet.univ_sdiff {D : Finset G} (hD : D.IsMenonDifferenceSet) :
    ((univ : Finset G) \ D).IsMenonDifferenceSet :=
  isMenonDifferenceSet_univ_sdiff_iff.mpr hD

/-- Passing from an additive group `H` to `Multiplicative H` preserves and reflects Menon
difference sets. -/
theorem isMenonDifferenceSet_map_ofAdd_iff {H : Type*} [AddGroup H] [Fintype H] [DecidableEq H]
    {D : Finset H} :
    (D.map Multiplicative.ofAdd.toEmbedding).IsMenonDifferenceSet ↔
      D.IsAddMenonDifferenceSet := by
  simp only [isMenonDifferenceSet_iff, isAddMenonDifferenceSet_iff,
    isMulDifferenceSet_map_ofAdd_iff]

/-- Passing from a multiplicative group `G` to `Additive G` preserves and reflects Menon
difference sets. -/
theorem isAddMenonDifferenceSet_map_ofMul_iff {D : Finset G} :
    (D.map Additive.ofMul.toEmbedding).IsAddMenonDifferenceSet ↔
      D.IsMenonDifferenceSet := by
  simp only [isAddMenonDifferenceSet_iff, isMenonDifferenceSet_iff,
    isDifferenceSet_map_ofMul_iff]

end MenonDifferenceSet

end Finset

namespace MulEquiv

/-- Transport along a group isomorphism `e : G ≃* H` preserves and reflects Menon difference
sets. -/
@[to_additive isAddMenonDifferenceSet_map_iff
/-- Transport along an additive group isomorphism `e : G ≃+ H` preserves and reflects additive
Menon difference sets. -/]
theorem isMenonDifferenceSet_map_iff {G H : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Group H] [Fintype H] [DecidableEq H] (e : G ≃* H) {D : Finset G} :
    (D.map e.toEmbedding).IsMenonDifferenceSet ↔ D.IsMenonDifferenceSet := by
  simp only [Finset.isMenonDifferenceSet_iff, e.isMulDifferenceSet_map_iff]

end MulEquiv

namespace Finset

section MenonTranslation

/-- Right translation by `g ∈ H` preserves additive Menon difference sets. -/
theorem IsAddMenonDifferenceSet.image_add_right {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {D : Finset H} (hD : D.IsAddMenonDifferenceSet) (g : H) :
    (D.image (· + g)).IsAddMenonDifferenceSet := by
  rcases hD with ⟨n, hn, h | h⟩
  · exact ⟨n, hn, Or.inl (h.image_add_right g)⟩
  · exact ⟨n, hn, Or.inr (h.image_add_right g)⟩

/-- Right translation by `g ∈ G` preserves Menon difference sets. -/
@[to_additive existing]
theorem IsMenonDifferenceSet.image_mul_right {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} (hD : D.IsMenonDifferenceSet) (g : G) :
    (D.image (· * g)).IsMenonDifferenceSet := by
  rcases hD with ⟨n, hn, h | h⟩
  · exact ⟨n, hn, Or.inl (h.image_mul_right g)⟩
  · exact ⟨n, hn, Or.inr (h.image_mul_right g)⟩

/-- Left translation by `g ∈ H` preserves additive Menon difference sets. -/
theorem IsAddMenonDifferenceSet.image_add_left {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] {D : Finset H} (hD : D.IsAddMenonDifferenceSet) (g : H) :
    (D.image (g + ·)).IsAddMenonDifferenceSet := by
  have hmul : (D.map Multiplicative.ofAdd.toEmbedding).IsMenonDifferenceSet :=
    isMenonDifferenceSet_map_ofAdd_iff.mpr hD
  rcases hmul with ⟨n, hn, h | h⟩
  · have hleft := h.image_mul_left (Multiplicative.ofAdd g)
    have heq : (D.map Multiplicative.ofAdd.toEmbedding).image (Multiplicative.ofAdd g * ·) =
        (D.image (g + ·)).map Multiplicative.ofAdd.toEmbedding := by
      ext x
      simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨g + d, ⟨d, hd, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨Multiplicative.ofAdd d, ⟨d, hd, rfl⟩, rfl⟩
    rw [heq] at hleft
    exact isMenonDifferenceSet_map_ofAdd_iff.mp ⟨n, hn, Or.inl hleft⟩
  · have hleft := h.image_mul_left (Multiplicative.ofAdd g)
    have heq : (D.map Multiplicative.ofAdd.toEmbedding).image (Multiplicative.ofAdd g * ·) =
        (D.image (g + ·)).map Multiplicative.ofAdd.toEmbedding := by
      ext x
      simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨g + d, ⟨d, hd, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨d, hd, rfl⟩, rfl⟩
        exact ⟨Multiplicative.ofAdd d, ⟨d, hd, rfl⟩, rfl⟩
    rw [heq] at hleft
    exact isMenonDifferenceSet_map_ofAdd_iff.mp ⟨n, hn, Or.inr hleft⟩

/-- Left translation by `g ∈ G` preserves Menon difference sets. -/
@[to_additive existing]
theorem IsMenonDifferenceSet.image_mul_left {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {D : Finset G} (hD : D.IsMenonDifferenceSet) (g : G) :
    (D.image (g * ·)).IsMenonDifferenceSet := by
  rcases hD with ⟨n, hn, h | h⟩
  · exact ⟨n, hn, Or.inl (h.image_mul_left g)⟩
  · exact ⟨n, hn, Or.inr (h.image_mul_left g)⟩

end MenonTranslation

section SmallOrderWitnesses

section OrderFour

/-- In any finite additive group `H` of order `4`, every singleton `{a}` is an additive
`(4, 1, 0)`-difference set. -/
theorem isDifferenceSet_singleton_of_card_eq_four {H : Type*} [AddGroup H] [Fintype H]
    [DecidableEq H] (hH : Fintype.card H = 4) (a : H) :
    ({a} : Finset H).IsDifferenceSet 4 1 0 :=
  hH ▸ isDifferenceSet_singleton a

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- In any finite group `G` of order `4`, every singleton `{a}` is a `(4, 1, 0)`-difference set. -/
@[to_additive existing isDifferenceSet_singleton_of_card_eq_four]
theorem isMulDifferenceSet_singleton_of_card_eq_four (hG : Fintype.card G = 4) (a : G) :
    ({a} : Finset G).IsMulDifferenceSet 4 1 0 :=
  hG ▸ isMulDifferenceSet_singleton a

/-- In any finite group `G` of order `4`, every singleton `{a}` is a Menon difference set
(`n = 1`). -/
@[to_additive isAddMenonDifferenceSet_singleton_of_card_eq_four
/-- In any finite additive group `G` of order `4`, every singleton `{a}` is an additive Menon
difference set (`n = 1`). -/]
theorem isMenonDifferenceSet_singleton_of_card_eq_four (hG : Fintype.card G = 4) (a : G) :
    ({a} : Finset G).IsMenonDifferenceSet :=
  isMenonDifferenceSet_of_sub (n := 1) (isMulDifferenceSet_singleton_of_card_eq_four hG a)

/-- In any finite group `G` of order `4`, the punctured complement `univ \ {a}` is a
`(4, 3, 2)`-difference set. -/
@[to_additive isDifferenceSet_univ_sdiff_singleton_of_card_eq_four
/-- In any finite additive group `G` of order `4`, the punctured complement `univ \ {a}` is an
additive `(4, 3, 2)`-difference set. -/]
theorem isMulDifferenceSet_univ_sdiff_singleton_of_card_eq_four (hG : Fintype.card G = 4) (a : G) :
    ((univ : Finset G) \ {a}).IsMulDifferenceSet 4 3 2 :=
  (isMulDifferenceSet_univ_sdiff_menon_add_iff (n := 1) Nat.one_pos).mpr
    (isMulDifferenceSet_singleton_of_card_eq_four hG a)

/-- In any finite group `G` of order `4`, the punctured complement `univ \ {a}` is a Menon
difference set (`n = 1`). -/
@[to_additive isAddMenonDifferenceSet_univ_sdiff_singleton_of_card_eq_four
/-- In any finite additive group `G` of order `4`, the punctured complement `univ \ {a}` is an
additive Menon difference set (`n = 1`). -/]
theorem isMenonDifferenceSet_univ_sdiff_singleton_of_card_eq_four (hG : Fintype.card G = 4)
    (a : G) : ((univ : Finset G) \ {a}).IsMenonDifferenceSet :=
  (isMenonDifferenceSet_singleton_of_card_eq_four hG a).univ_sdiff

end OrderFour

/-- Concrete `n = 1` witness: every singleton `{a}` in `ZMod 4` is an additive Menon difference
set. -/
theorem isAddMenonDifferenceSet_singleton_zmod_four (a : ZMod 4) :
    ({a} : Finset (ZMod 4)).IsAddMenonDifferenceSet :=
  isAddMenonDifferenceSet_singleton_of_card_eq_four (ZMod.card 4) a

/-- Negative non-tautology witness: the two-element subset `{0, 1}` in `ZMod 4` is not an additive
Menon difference set. -/
theorem not_isAddMenonDifferenceSet_zero_one_zmod_four :
    ¬ ({0, 1} : Finset (ZMod 4)).IsAddMenonDifferenceSet := by
  rw [isAddMenonDifferenceSet_iff_of_card_eq (n := 1) (ZMod.card 4)]
  rintro (h | h)
  · have hc := h.card
    have hc2 : #({0, 1} : Finset (ZMod 4)) = 2 := by decide
    omega
  · have hc := h.card
    have hc2 : #({0, 1} : Finset (ZMod 4)) = 2 := by decide
    omega

/-- The `6`-element `(16, 6, 2)` Menon difference set
`{(0, 1), (3, 0), (1, 1), (1, 2), (1, 3), (2, 1)}` in `ZMod 4 × ZMod 4` (`n = 2`). -/
def menon16AddSet : Finset (ZMod 4 × ZMod 4) :=
  {(0, 1), (3, 0), (1, 1), (1, 2), (1, 3), (2, 1)}

lemma menon16AddSet_def :
    menon16AddSet = ({(0, 1), (3, 0), (1, 1), (1, 2), (1, 3), (2, 1)} : Finset (ZMod 4 × ZMod 4)) :=
  rfl

@[simp, grind =]
lemma mem_menon16AddSet {x : ZMod 4 × ZMod 4} :
    x ∈ menon16AddSet ↔ x = (0, 1) ∨ x = (3, 0) ∨ x = (1, 1) ∨ x = (1, 2) ∨ x = (1, 3) ∨
      x = (2, 1) := by
  simp [menon16AddSet]

@[simp, grind =]
lemma card_menon16AddSet : #menon16AddSet = 6 := by decide

private def menon16Fiber : ZMod 4 → Finset (ZMod 4)
  | 0 => {1}
  | 1 => {1, 2, 3}
  | 2 => {1}
  | 3 => {0}

private lemma menon16AddSet_eq_biUnion :
    menon16AddSet = (univ : Finset (ZMod 4)).biUnion fun a ↦ ({a} : Finset (ZMod 4)) ×ˢ
      menon16Fiber a := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- `Finset.menon16AddSet` is an additive `(16, 6, 2)`-difference set in `ZMod 4 × ZMod 4`. -/
theorem isDifferenceSet_menon16AddSet : menon16AddSet.IsDifferenceSet 16 6 2 := by
  rw [isDifferenceSet_iff_addDiffCount]
  have hcard : Fintype.card (ZMod 4 × ZMod 4) = 16 := by
    rw [Fintype.card_prod, ZMod.card 4]
  refine ⟨hcard, card_menon16AddSet, ?_⟩
  rintro ⟨u, w⟩ hne
  rw [menon16AddSet_eq_biUnion, addDiffCount_biUnion_singleton_product]
  simp only [addDiffCount_eq_card_filter_sub]
  fin_cases u <;> fin_cases w
  · exact False.elim (hne rfl)
  all_goals decide

/-- `Finset.menon16AddSet` is an additive Menon difference set in `ZMod 4 × ZMod 4` (`n = 2`). -/
theorem isAddMenonDifferenceSet_menon16AddSet : menon16AddSet.IsAddMenonDifferenceSet :=
  isAddMenonDifferenceSet_of_sub (n := 2) isDifferenceSet_menon16AddSet

/-- Multiplicative copy of `Finset.menon16AddSet` in `Multiplicative (ZMod 4 × ZMod 4)`. -/
def menon16MulSet : Finset (Multiplicative (ZMod 4 × ZMod 4)) :=
  menon16AddSet.map Multiplicative.ofAdd.toEmbedding

lemma menon16MulSet_def :
    menon16MulSet = menon16AddSet.map Multiplicative.ofAdd.toEmbedding := rfl

@[simp, grind =]
lemma card_menon16MulSet : #menon16MulSet = 6 := by
  rw [menon16MulSet, card_map, card_menon16AddSet]

/-- `Finset.menon16MulSet` is a multiplicative `(16, 6, 2)`-difference set in
`Multiplicative (ZMod 4 × ZMod 4)`. -/
theorem isMulDifferenceSet_menon16MulSet : menon16MulSet.IsMulDifferenceSet 16 6 2 :=
  isMulDifferenceSet_map_ofAdd_iff.mpr isDifferenceSet_menon16AddSet

/-- `Finset.menon16MulSet` is a multiplicative Menon difference set (`n = 2`). -/
theorem isMenonDifferenceSet_menon16MulSet : menon16MulSet.IsMenonDifferenceSet :=
  isMenonDifferenceSet_map_ofAdd_iff.mpr isAddMenonDifferenceSet_menon16AddSet

/-- First `1`-dimensional subspace `{(0, 0), (1, 0), (2, 0)}` of `(ZMod 3) × (ZMod 3)`. -/
def menon36Line0 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 0), (2, 0)}

/-- Second `1`-dimensional subspace `{(0, 0), (0, 1), (0, 2)}` of `(ZMod 3) × (ZMod 3)`. -/
def menon36Line1 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (0, 1), (0, 2)}

/-- Third `1`-dimensional subspace `{(0, 0), (1, 1), (2, 2)}` of `(ZMod 3) × (ZMod 3)`. -/
def menon36Line2 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 1), (2, 2)}

/-- Fourth `1`-dimensional subspace `{(0, 0), (1, 2), (2, 1)}` of `(ZMod 3) × (ZMod 3)`. -/
def menon36Line3 : Finset (ZMod 3 × ZMod 3) := {(0, 0), (1, 2), (2, 1)}

lemma menon36Line0_def : menon36Line0 = ({(0, 0), (1, 0), (2, 0)} : Finset (ZMod 3 × ZMod 3)) := rfl

lemma menon36Line1_def : menon36Line1 = ({(0, 0), (0, 1), (0, 2)} : Finset (ZMod 3 × ZMod 3)) := rfl

lemma menon36Line2_def : menon36Line2 = ({(0, 0), (1, 1), (2, 2)} : Finset (ZMod 3 × ZMod 3)) := rfl

lemma menon36Line3_def : menon36Line3 = ({(0, 0), (1, 2), (2, 1)} : Finset (ZMod 3 × ZMod 3)) := rfl

/-- McFarland's `15`-element `(36, 15, 6)` additive Menon difference set in
`(ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)` (`n = 3`) constructed from the four `1`-dimensional
subspaces of `𝔽₃²`. -/
def menon36AddSet : Finset ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) :=
  (({(0, 0)} : Finset (ZMod 2 × ZMod 2)) ×ˢ ((univ : Finset (ZMod 3 × ZMod 3)) \ menon36Line0)) ∪
    (({(1, 0)} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Line1) ∪
    (({(0, 1)} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Line2) ∪
    (({(1, 1)} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Line3)

lemma menon36AddSet_def :
    menon36AddSet =
      (({(0, 0)} : Finset (ZMod 2 × ZMod 2)) ×ˢ
          ((univ : Finset (ZMod 3 × ZMod 3)) \ menon36Line0)) ∪
        (({(1, 0)} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Line1) ∪
        (({(0, 1)} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Line2) ∪
        (({(1, 1)} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Line3) := rfl

private def menon36Fiber : ZMod 2 × ZMod 2 → Finset (ZMod 3 × ZMod 3)
  | (0, 0) => (univ : Finset (ZMod 3 × ZMod 3)) \ menon36Line0
  | (1, 0) => menon36Line1
  | (0, 1) => menon36Line2
  | (1, 1) => menon36Line3

private lemma menon36Fiber_zero_zero :
    menon36Fiber (0, 0) = (univ : Finset (ZMod 3 × ZMod 3)) \ menon36Line0 := rfl

private lemma menon36Fiber_one_zero : menon36Fiber (1, 0) = menon36Line1 := rfl

private lemma menon36Fiber_zero_one : menon36Fiber (0, 1) = menon36Line2 := rfl

private lemma menon36Fiber_one_one : menon36Fiber (1, 1) = menon36Line3 := rfl

private lemma menon36AddSet_eq_biUnion :
    menon36AddSet = (univ : Finset (ZMod 2 × ZMod 2)).biUnion fun u ↦
      ({u} : Finset (ZMod 2 × ZMod 2)) ×ˢ menon36Fiber u := by
  ext ⟨⟨u₁, u₂⟩, ⟨w₁, w₂⟩⟩
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases w₁ <;> fin_cases w₂ <;> decide

@[simp, grind =]
lemma card_menon36AddSet : #menon36AddSet = 15 := by
  rw [menon36AddSet_eq_biUnion, card_biUnion_singleton_product]
  have huniv : (univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
  decide

private lemma addDiffCount_sdiff_univ_left (S T : Finset (ZMod 3 × ZMod 3)) (w : ZMod 3 × ZMod 3) :
    addDiffCount ((univ : Finset (ZMod 3 × ZMod 3)) \ S) T w = #T - addDiffCount S T w := by
  have h := addDiffCount_union_left (A₁ := S) (A₂ := (univ : Finset (ZMod 3 × ZMod 3)) \ S)
    disjoint_sdiff T w
  rw [union_sdiff_of_subset (subset_univ S), addDiffCount_univ_left] at h
  omega

private lemma addDiffCount_sdiff_univ_right (S T : Finset (ZMod 3 × ZMod 3)) (w : ZMod 3 × ZMod 3) :
    addDiffCount S ((univ : Finset (ZMod 3 × ZMod 3)) \ T) w = #S - addDiffCount S T w := by
  have h := addDiffCount_union_right S (B₁ := T) (B₂ := (univ : Finset (ZMod 3 × ZMod 3)) \ T)
    disjoint_sdiff w
  rw [union_sdiff_of_subset (subset_univ T), addDiffCount_univ_right] at h
  omega

private lemma sum_menon36_pair (u : ZMod 2 × ZMod 2) (w : ZMod 3 × ZMod 3) :
    ∑ a : ZMod 2 × ZMod 2, addDiffCount (menon36Fiber (u + a)) (menon36Fiber a) w =
      addDiffCount (menon36Fiber (u + (0, 0))) (menon36Fiber (0, 0)) w +
        (addDiffCount (menon36Fiber (u + (1, 0))) (menon36Fiber (1, 0)) w +
          (addDiffCount (menon36Fiber (u + (0, 1))) (menon36Fiber (0, 1)) w +
            addDiffCount (menon36Fiber (u + (1, 1))) (menon36Fiber (1, 1)) w)) := by
  have huniv : (univ : Finset (ZMod 2 × ZMod 2)) = {(0, 0), (1, 0), (0, 1), (1, 1)} := by decide
  rw [huniv, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]

/-- `Finset.menon36AddSet` is an additive `(36, 15, 6)`-difference set in
`(ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)`. -/
theorem isDifferenceSet_menon36AddSet : menon36AddSet.IsDifferenceSet 36 15 6 := by
  rw [isDifferenceSet_iff_addDiffCount]
  have hcard : Fintype.card ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)) = 36 := by
    simp [Fintype.card_prod, ZMod.card]
  have hcardV : Fintype.card (ZMod 3 × ZMod 3) = 9 := by
    simp [Fintype.card_prod, ZMod.card]
  refine ⟨hcard, card_menon36AddSet, ?_⟩
  rintro ⟨u, w⟩ hne
  rw [menon36AddSet_eq_biUnion, addDiffCount_biUnion_singleton_product, sum_menon36_pair]
  have hu : ∀ x : ZMod 2 × ZMod 2, x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1) ∨ x = (1, 1) := by
    decide
  rcases hu u with rfl | rfl | rfl | rfl
  · have hw : w ≠ 0 := fun hw0 ↦ hne (Prod.ext rfl hw0)
    clear hne
    have e0 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (0, 0) := rfl
    have e1 : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (1, 0) := rfl
    have e2 : ((0 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (0, 1) := rfl
    have e3 : ((0 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (1, 1) := rfl
    rw [e0, e1, e2, e3, menon36Fiber_zero_zero, menon36Fiber_one_zero, menon36Fiber_zero_one,
      menon36Fiber_one_one, addDiffCount_univ_sdiff, hcardV]
    simp only [addDiffCount_eq_card_filter_sub]
    revert w hw; decide
  · clear hne
    have e0 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 0) = (1, 0) := by decide
    have e1 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 0) = (0, 0) := by decide
    have e2 : ((1 : ZMod 2), (0 : ZMod 2)) + (0, 1) = (1, 1) := by decide
    have e3 : ((1 : ZMod 2), (0 : ZMod 2)) + (1, 1) = (0, 1) := by decide
    rw [e0, e1, e2, e3, menon36Fiber_zero_zero, menon36Fiber_one_zero, menon36Fiber_zero_one,
      menon36Fiber_one_one, addDiffCount_sdiff_univ_right, addDiffCount_sdiff_univ_left]
    simp only [addDiffCount_eq_card_filter_sub]
    revert w; decide
  · clear hne
    have e0 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (0, 1) := by decide
    have e1 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (1, 1) := by decide
    have e2 : ((0 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (0, 0) := by decide
    have e3 : ((0 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (1, 0) := by decide
    rw [e0, e1, e2, e3, menon36Fiber_zero_zero, menon36Fiber_one_zero, menon36Fiber_zero_one,
      menon36Fiber_one_one, addDiffCount_sdiff_univ_right, addDiffCount_sdiff_univ_left]
    simp only [addDiffCount_eq_card_filter_sub]
    revert w; decide
  · clear hne
    have e0 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 0) = (1, 1) := by decide
    have e1 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 0) = (0, 1) := by decide
    have e2 : ((1 : ZMod 2), (1 : ZMod 2)) + (0, 1) = (1, 0) := by decide
    have e3 : ((1 : ZMod 2), (1 : ZMod 2)) + (1, 1) = (0, 0) := by decide
    rw [e0, e1, e2, e3, menon36Fiber_zero_zero, menon36Fiber_one_zero, menon36Fiber_zero_one,
      menon36Fiber_one_one, addDiffCount_sdiff_univ_right, addDiffCount_sdiff_univ_left]
    simp only [addDiffCount_eq_card_filter_sub]
    revert w; decide

/-- `Finset.menon36AddSet` is an additive Menon difference set in
`(ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3)` (`n = 3`). -/
theorem isAddMenonDifferenceSet_menon36AddSet : menon36AddSet.IsAddMenonDifferenceSet :=
  isAddMenonDifferenceSet_of_sub (n := 3) isDifferenceSet_menon36AddSet

/-- Multiplicative copy of `Finset.menon36AddSet` in
`Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3))`. -/
def menon36MulSet : Finset (Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3))) :=
  menon36AddSet.map Multiplicative.ofAdd.toEmbedding

lemma menon36MulSet_def :
    menon36MulSet = menon36AddSet.map Multiplicative.ofAdd.toEmbedding := rfl

@[simp, grind =]
lemma card_menon36MulSet : #menon36MulSet = 15 := by
  rw [menon36MulSet, card_map, card_menon36AddSet]

/-- `Finset.menon36MulSet` is a multiplicative `(36, 15, 6)`-difference set in
`Multiplicative ((ZMod 2 × ZMod 2) × (ZMod 3 × ZMod 3))`. -/
theorem isMulDifferenceSet_menon36MulSet : menon36MulSet.IsMulDifferenceSet 36 15 6 :=
  isMulDifferenceSet_map_ofAdd_iff.mpr isDifferenceSet_menon36AddSet

/-- `Finset.menon36MulSet` is a multiplicative Menon difference set (`n = 3`). -/
theorem isMenonDifferenceSet_menon36MulSet : menon36MulSet.IsMenonDifferenceSet :=
  isMenonDifferenceSet_map_ofAdd_iff.mpr isAddMenonDifferenceSet_menon36AddSet

end SmallOrderWitnesses

end Finset

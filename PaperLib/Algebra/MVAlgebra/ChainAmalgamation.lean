module

public import PaperLib.Algebra.MVAlgebra.Hom

import PaperLib.Algebra.MVAlgebra.Completeness
import Mathlib.Data.DFinsupp.BigOperators
import Mathlib.GroupTheory.DivisibleHull
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Order.Zorn

/-!
# Levi's Cone Extension Theorem and Pierce's Amalgamation of MV-Chains

Develops under standard Lean axioms:
1. **Levi's strict-cone total-order extension theorem** (`Order.exists_linearOrder_of_strictCone`):
   every strict positive subsemigroup $P_0$ ($0 \notin P_0$, $P_0 + P_0 \subseteq P_0$) in a
   torsion-free abelian group $G$ extends to the strict positive cone of a translation-invariant
   linear order on $G$.
2. **Wide, binary, and finite amalgamation of totally ordered abelian groups**
   (`Order.exists_wide_amalgamation_of_linearOrderedAddCommGroup`,
   `Order.exists_amalgamation_of_linearOrderedAddCommGroup`,
   `Order.exists_fin_amalgamation_of_linearOrderedAddCommGroup`): passing to $\mathbb{Q}$-divisible
   hulls (`DivisibleHull`), forming the amalgamated pushout quotient, and ordering the torsion-free
   pushout via `Order.exists_linearOrder_of_strictCone`.
3. **Pierce's wide, binary, and finite amalgamation property for MV-chains**
   (`MVAlgebra.IsMVChain.exists_wide_amalgamation`, `MVAlgebra.IsMVChain.exists_amalgamation`,
   `MVAlgebra.IsMVChain.exists_fin_amalgamation`): lifting injective MV-chain embeddings to
   unital order embeddings of universal totally ordered abelian groups via Mundici's functor and
   restricting the amalgamated ordered abelian group back to its unit interval.

## Main declarations

- `Order.exists_linearOrder_of_strictCone`, `Order.exists_linearOrder_int_prod_quadrant`.
- `Order.exists_wide_amalgamation_of_linearOrderedAddCommGroup`,
  `Order.exists_amalgamation_of_linearOrderedAddCommGroup`,
  `Order.exists_fin_amalgamation_of_linearOrderedAddCommGroup`.
- `MVAlgebra.isMVChain_icc_of_pos`, `MVAlgebra.IsMVChain.exists_strongOrderUnit_iccMVEquiv`,
  `MVAlgebra.IsMVChain.exists_wide_amalgamation`, `MVAlgebra.IsMVChain.exists_amalgamation`,
  `MVAlgebra.IsMVChain.exists_fin_amalgamation`.
- `MVAlgebra.isEmpty_mvHom_icc_two_three_int`, `MVAlgebra.exists_amalgamation_icc_two_three_int`.

## References

* Diego Castaño, José Patricio Díaz Varela, Gabriel Savoy, *Strong standard completeness
  theorems for S5-modal Lukasiewicz logics*, arXiv:2408.04757 (2024) (source licensed under CC
  BY 4.0).
-/

public section

namespace Order

universe u v w

/-! ### Section 1: Levi's Strict-Cone Total-Order Extension Theorem -/

private lemma nsmul_mem_of_add_closed {G : Type u} [AddCommGroup G] {P : Set G}
    (hadd : ∀ ⦃x y : G⦄, x ∈ P → y ∈ P → x + y ∈ P) {p : G} (hp : p ∈ P) :
    ∀ {n : ℕ}, n ≠ 0 → n • p ∈ P
  | 0, hn => absurd rfl hn
  | 1, _ => by simpa using hp
  | n + 2, _ => by
    rw [succ_nsmul]
    exact hadd (nsmul_mem_of_add_closed hadd hp (Nat.succ_ne_zero n)) hp

@[instance_reducible]
private noncomputable def linearOrderOfMaxCone {G : Type u} [AddCommGroup G] (P : Set G)
    (hP0 : (0 : G) ∉ P) (hPadd : ∀ ⦃x y : G⦄, x ∈ P → y ∈ P → x + y ∈ P)
    (htri : ∀ g : G, g ≠ 0 → g ∈ P ∨ -g ∈ P) : LinearOrder G where
  le x y := x = y ∨ y - x ∈ P
  lt x y := y - x ∈ P
  le_refl x := Or.inl rfl
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | h₁
    · exact hyz
    · rcases hyz with rfl | h₂
      · exact Or.inr h₁
      · refine Or.inr ?_
        have hsum : (z - y) + (y - x) = z - x := by abel
        exact hsum ▸ hPadd h₂ h₁
  lt_iff_le_not_ge x y := by
    refine ⟨fun h ↦ ⟨Or.inr h, ?_⟩, fun ⟨hxy, hnyx⟩ ↦ ?_⟩
    · rintro (rfl | h')
      · exact hP0 (by simpa using h)
      · have h0' : (y - x) + (x - y) = 0 := by abel
        exact hP0 (h0' ▸ hPadd h h')
    · exact hxy.resolve_left fun hEq ↦ hnyx (Or.inl hEq.symm)
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | h₁
    · rfl
    · rcases hyx with rfl | h₂
      · rfl
      · have h0' : (y - x) + (x - y) = 0 := by abel
        exact False.elim (hP0 (h0' ▸ hPadd h₁ h₂))
  le_total x y := by
    by_cases hEq : x = y
    · exact Or.inl (Or.inl hEq)
    · rcases htri (y - x) (sub_ne_zero.mpr (Ne.symm hEq)) with hpos | hneg
      · exact Or.inl (Or.inr hpos)
      · exact Or.inr (Or.inr (by simpa [neg_sub] using hneg))
  toDecidableLE := Classical.decRel _
  toDecidableEq := Classical.decEq _
  toDecidableLT := Classical.decRel _

private lemma isOrderedAddMonoid_linearOrderOfMaxCone {G : Type u} [AddCommGroup G] (P : Set G)
    (hP0 : (0 : G) ∉ P) (hPadd : ∀ ⦃x y : G⦄, x ∈ P → y ∈ P → x + y ∈ P)
    (htri : ∀ g : G, g ≠ 0 → g ∈ P ∨ -g ∈ P) :
    @IsOrderedAddMonoid G _ (linearOrderOfMaxCone P hP0 hPadd htri).toPreorder :=
  @IsOrderedAddMonoid.mk G _ (linearOrderOfMaxCone P hP0 hPadd htri).toPreorder
    (fun a b hab c ↦ by
      rcases hab with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by convert h using 1; abel))
    (fun a b hab c ↦ by
      rcases hab with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by convert h using 1; abel))

/-- **Levi's Strict-Cone Total-Order Extension Theorem**: in any torsion-free abelian group `G`,
every strict positive subsemigroup `P₀` (`0 ∉ P₀` and `P₀ + P₀ ⊆ P₀`) extends to the strict
positive cone of a translation-invariant linear order on `G`. -/
theorem exists_linearOrder_of_strictCone {G : Type u} [AddCommGroup G]
    (htf : ∀ (n : ℕ) (x : G), n ≠ 0 → n • x = 0 → x = 0)
    {P₀ : Set G} (h0 : (0 : G) ∉ P₀) (hadd : ∀ ⦃x y : G⦄, x ∈ P₀ → y ∈ P₀ → x + y ∈ P₀) :
    ∃ instLO : LinearOrder G, @IsOrderedAddMonoid G _ instLO.toPreorder ∧
      ∀ x ∈ P₀, @LT.lt G instLO.toLT 0 x := by
  let S : Set (Set G) :=
    {P : Set G | P₀ ⊆ P ∧ (0 : G) ∉ P ∧ ∀ ⦃x y : G⦄, x ∈ P → y ∈ P → x + y ∈ P}
  have hP₀_mem : P₀ ∈ S := ⟨Set.Subset.rfl, h0, hadd⟩
  obtain ⟨P, hP₀P, hmax⟩ := zorn_subset_nonempty S
    (fun c hc hchain ⟨Q₀, hQ₀⟩ ↦ by
      refine ⟨⋃₀ c, ⟨(hc hQ₀).1.trans (Set.subset_sUnion_of_mem hQ₀), ?_, ?_⟩,
        fun Q hQ ↦ Set.subset_sUnion_of_mem hQ⟩
      · rintro ⟨Q, hQc, h0Q⟩
        exact (hc hQc).2.1 h0Q
      · rintro x y ⟨Q₁, hQ₁c, hx₁⟩ ⟨Q₂, hQ₂c, hy₂⟩
        rcases hchain.total hQ₁c hQ₂c with h12 | h21
        · exact ⟨Q₂, hQ₂c, (hc hQ₂c).2.2 (h12 hx₁) hy₂⟩
        · exact ⟨Q₁, hQ₁c, (hc hQ₁c).2.2 hx₁ (h21 hy₂)⟩)
    P₀ hP₀_mem
  obtain ⟨_, hP0, hPadd⟩ := hmax.prop
  have hadj : ∀ g : G, g ≠ 0 → g ∉ P → ∃ p ∈ P, ∃ n : ℕ, n ≠ 0 ∧ p + n • g = 0 := by
    intro g hg0 hgP
    let P' : Set G :=
      {z : G | ∃ p : G, (p = 0 ∨ p ∈ P) ∧ ∃ n : ℕ, (p ∈ P ∨ n ≠ 0) ∧ z = p + n • g}
    have hPP' : P ⊆ P' := fun p hp ↦ ⟨p, Or.inr hp, 0, Or.inl hp, by simp⟩
    have hgP' : g ∈ P' := ⟨0, Or.inl rfl, 1, Or.inr one_ne_zero, by simp⟩
    have hP'_add : ∀ ⦃x y : G⦄, x ∈ P' → y ∈ P' → x + y ∈ P' := by
      rintro x y ⟨p₁, hp₁, n₁, hn₁, rfl⟩ ⟨p₂, hp₂, n₂, hn₂, rfl⟩
      have hp12 : p₁ + p₂ = 0 ∨ p₁ + p₂ ∈ P := by
        rcases hp₁ with rfl | h₁ <;> rcases hp₂ with rfl | h₂
        · exact Or.inl (add_zero 0)
        · exact Or.inr (by simpa using h₂)
        · exact Or.inr (by simpa using h₁)
        · exact Or.inr (hPadd h₁ h₂)
      have hn12 : p₁ + p₂ ∈ P ∨ n₁ + n₂ ≠ 0 := by
        by_cases h0n : n₁ + n₂ = 0
        · have hz₁ : n₁ = 0 := Nat.eq_zero_of_add_eq_zero_right h0n
          have hz₂ : n₂ = 0 := Nat.eq_zero_of_add_eq_zero_left h0n
          exact Or.inl (hPadd (hn₁.resolve_right (by simp [hz₁]))
            (hn₂.resolve_right (by simp [hz₂])))
        · exact Or.inr h0n
      exact ⟨p₁ + p₂, hp12, n₁ + n₂, hn12, by rw [add_nsmul]; abel⟩
    have h0P' : (0 : G) ∈ P' := by
      by_contra h0not
      have hP'S : P' ∈ S := ⟨hP₀P.trans hPP', h0not, hP'_add⟩
      exact hgP (hmax.eq_of_le hP'S hPP' ▸ hgP')
    obtain ⟨p, hp, n, hn, hEq⟩ := h0P'
    rcases hp with rfl | hpP
    · have hn0 : n ≠ 0 := hn.resolve_left hP0
      rw [zero_add] at hEq
      exact absurd (htf n g hn0 hEq.symm) hg0
    · refine ⟨p, hpP, n, ?_, hEq.symm⟩
      rintro rfl
      rw [zero_nsmul, add_zero] at hEq
      exact hP0 (hEq ▸ hpP)
  have htri : ∀ g : G, g ≠ 0 → g ∈ P ∨ -g ∈ P := by
    intro g hg0
    by_contra! hnot
    obtain ⟨hgP, hngP⟩ := hnot
    obtain ⟨p₁, hp₁, n, hn, eq₁⟩ := hadj g hg0 hgP
    obtain ⟨p₂, hp₂, m, hm, eq₂⟩ := hadj (-g) (neg_ne_zero.mpr hg0) hngP
    have hmem : m • p₁ + n • p₂ ∈ P :=
      hPadd (nsmul_mem_of_add_closed hPadd hp₁ hm) (nsmul_mem_of_add_closed hPadd hp₂ hn)
    have h₁ : m • p₁ + (m * n) • g = 0 := by
      rw [mul_smul, ← smul_add, eq₁, smul_zero]
    have h₂ : n • p₂ - (m * n) • g = 0 := by
      have h₂' : n • (p₂ + m • (-g)) = 0 := by rw [eq₂, smul_zero]
      rw [smul_add, smul_neg, smul_neg, ← mul_smul, mul_comm n m, ← sub_eq_add_neg] at h₂'
      exact h₂'
    have hzero : m • p₁ + n • p₂ = 0 := by
      calc m • p₁ + n • p₂
          = (m • p₁ + (m * n) • g) + (n • p₂ - (m * n) • g) := by abel
        _ = 0 := by rw [h₁, h₂, add_zero]
    exact hP0 (hzero ▸ hmem)
  refine ⟨linearOrderOfMaxCone P hP0 hPadd htri,
    isOrderedAddMonoid_linearOrderOfMaxCone P hP0 hPadd htri, fun x hx ↦ ?_⟩
  change x - 0 ∈ P
  simpa using hP₀P hx

/-- As an application of `Order.exists_linearOrder_of_strictCone`, the strict first quadrant
`{(x, y) ∈ ℤ × ℤ | 0 ≤ x ∧ 0 ≤ y ∧ (0 < x ∨ 0 < y)}` extends to a translation-invariant linear
order on `ℤ × ℤ`. -/
theorem exists_linearOrder_int_prod_quadrant :
    ∃ instLO : LinearOrder (ℤ × ℤ), @IsOrderedAddMonoid (ℤ × ℤ) _ instLO.toPreorder ∧
      ∀ p : ℤ × ℤ, 0 ≤ p.1 → 0 ≤ p.2 → (0 < p.1 ∨ 0 < p.2) →
        @LT.lt (ℤ × ℤ) instLO.toLT 0 p := by
  let P₀ : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ (0 < p.1 ∨ 0 < p.2)}
  have htf : ∀ (n : ℕ) (p : ℤ × ℤ), n ≠ 0 → n • p = 0 → p = 0 := by
    intro n p hn hp
    have h1 : (n : ℤ) * p.1 = 0 := by simpa [Prod.ext_iff] using congrArg Prod.fst hp
    have h2 : (n : ℤ) * p.2 = 0 := by simpa [Prod.ext_iff] using congrArg Prod.snd hp
    have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    exact Prod.ext ((mul_eq_zero.mp h1).resolve_left hnZ) ((mul_eq_zero.mp h2).resolve_left hnZ)
  have h0 : (0 : ℤ × ℤ) ∉ P₀ := by simp [P₀]
  have hadd : ∀ ⦃x y : ℤ × ℤ⦄, x ∈ P₀ → y ∈ P₀ → x + y ∈ P₀ := by
    rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ ⟨hx₁, hx₂, hxpos⟩ ⟨hy₁, hy₂, _⟩
    refine ⟨add_nonneg hx₁ hy₁, add_nonneg hx₂ hy₂, ?_⟩
    exact hxpos.imp (fun h ↦ add_pos_of_pos_of_nonneg h hy₁)
      (fun h ↦ add_pos_of_pos_of_nonneg h hy₂)
  obtain ⟨instLO, instOAM, hpos⟩ := exists_linearOrder_of_strictCone htf h0 hadd
  exact ⟨instLO, instOAM, fun p h1 h2 hlt ↦ hpos p ⟨h1, h2, hlt⟩⟩

/-! ### Section 2: Divisible-Hull Lifts and Wide Amalgamation of Totally Ordered Abelian Groups -/

private noncomputable def mapDivisibleHull {A B : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B] (φ : A →+ B) :
    DivisibleHull A →+ DivisibleHull B where
  toFun x := DivisibleHull.liftOn x (fun m s ↦ DivisibleHull.mk (φ m) s) fun m m' s s' h ↦ by
    rw [DivisibleHull.mk_eq_mk_iff_smul_eq_smul] at h ⊢
    rw [← map_nsmul, ← map_nsmul, h]
  map_zero' := by
    rw [← DivisibleHull.mk_zero 1, DivisibleHull.liftOn_mk, map_zero, DivisibleHull.mk_zero]
  map_add' x y := by
    induction x with | mk m₁ s₁ =>
    induction y with | mk m₂ s₂ =>
    rw [DivisibleHull.mk_add_mk]
    change DivisibleHull.mk (φ (s₂.val • m₁ + s₁.val • m₂)) (s₁ * s₂) =
      DivisibleHull.mk (φ m₁) s₁ + DivisibleHull.mk (φ m₂) s₂
    rw [DivisibleHull.mk_add_mk, map_add, map_nsmul, map_nsmul]

private lemma mapDivisibleHull_mk {A B : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B]
    (φ : A →+ B) (m : A) (s : ℕ+) :
    mapDivisibleHull φ (DivisibleHull.mk m s) = DivisibleHull.mk (φ m) s := rfl

private lemma mapDivisibleHull_le_iff {A B : Type*} [AddCommGroup A] [LinearOrder A]
    [IsOrderedAddMonoid A] [AddCommGroup B] [LinearOrder B] [IsOrderedAddMonoid B]
    (φ : A →+ B) (hφ : ∀ x y : A, φ x ≤ φ y ↔ x ≤ y) (x y : DivisibleHull A) :
    mapDivisibleHull φ x ≤ mapDivisibleHull φ y ↔ x ≤ y := by
  induction x with | mk m₁ s₁ =>
  induction y with | mk m₂ s₂ =>
  rw [mapDivisibleHull_mk, mapDivisibleHull_mk, DivisibleHull.mk_le_mk, DivisibleHull.mk_le_mk,
    ← map_nsmul, ← map_nsmul, hφ]

private lemma ratModule_nsmul_eq_zero {M : Type*} [AddCommGroup M] [Module ℚ M]
    {n : ℕ} (hn : n ≠ 0) {x : M} (hx : n • x = 0) : x = 0 := by
  have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hQ : (n : ℚ) • x = 0 := by rwa [Nat.cast_smul_eq_nsmul]
  calc x = (n : ℚ)⁻¹ • ((n : ℚ) • x) := (inv_smul_smul₀ hnQ x).symm
    _ = 0 := by rw [hQ, smul_zero]

@[instance_reducible]
private noncomputable def uliftLinearOrder {Q : Type v} (instLO : LinearOrder Q) :
    LinearOrder (ULift.{u} Q) :=
  @LinearOrder.lift' (ULift.{u} Q) Q instLO ULift.down ULift.down_injective

private lemma isOrderedAddMonoid_uliftLinearOrder {Q : Type v} [AddCommGroup Q]
    (instLO : LinearOrder Q) (instOAM : @IsOrderedAddMonoid Q _ instLO.toPreorder) :
    @IsOrderedAddMonoid (ULift.{u} Q) _ (uliftLinearOrder.{u} instLO).toPreorder :=
  @IsOrderedAddMonoid.mk (ULift.{u} Q) _ (uliftLinearOrder.{u} instLO).toPreorder
    (fun a b hab c ↦ instOAM.add_le_add_left a.down b.down hab c.down)
    (fun a b hab c ↦ instOAM.add_le_add_right a.down b.down hab c.down)

private noncomputable def dfinsuppSumAway {ι : Type v} [DecidableEq ι] (M : Type u)
    [AddCommGroup M] (i₀ : ι) : (Π₀ _ : ι, M) →+ M :=
  DFinsupp.liftAddHom fun i ↦ if i = i₀ then 0 else AddMonoidHom.id M

private lemma dfinsuppSumAway_nonneg {ι : Type v} [DecidableEq ι] {M : Type u}
    [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] (i₀ : ι) (z : Π₀ _ : ι, M)
    (hz : ∀ j ≠ i₀, 0 ≤ z j) :
    0 ≤ dfinsuppSumAway M i₀ z ∧ (dfinsuppSumAway M i₀ z ≤ 0 → ∀ j ≠ i₀, z j = 0) := by
  induction z using DFinsupp.induction with
  | h0 => exact ⟨by simp [dfinsuppSumAway], fun _ _ _ ↦ rfl⟩
  | ha k a w hwk ha0 ih =>
    have hw_zero : w k = 0 := hwk
    have hw_nonneg : ∀ j ≠ i₀, 0 ≤ w j := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; simp [hw_zero]
      · have hzj := hz j hj
        rwa [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hjk, zero_add] at hzj
    obtain ⟨hSw_nn, hSw_eq0⟩ := ih hw_nonneg
    have hSa : dfinsuppSumAway M i₀ (DFinsupp.single k a + w) =
        (if k = i₀ then 0 else a) + dfinsuppSumAway M i₀ w := by
      rw [map_add]
      dsimp only [dfinsuppSumAway]
      rw [DFinsupp.liftAddHom_apply_single]
      split_ifs <;> simp
    by_cases hk : k = i₀
    · subst hk
      simp only [↓reduceIte, zero_add] at hSa
      rw [hSa]
      refine ⟨hSw_nn, fun hle j hj ↦ ?_⟩
      rw [DFinsupp.add_apply, DFinsupp.single_eq_of_ne hj, zero_add, hSw_eq0 hle j hj]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk] at hSa
      rw [hSa]
      have ha_nn : 0 ≤ a := by
        have hzk := hz k hk
        rwa [DFinsupp.add_apply, DFinsupp.single_eq_same, hw_zero, add_zero] at hzk
      have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
      refine ⟨add_nonneg ha_nn hSw_nn, fun hle ↦ ?_⟩
      exact absurd hle (not_le_of_gt (add_pos_of_pos_of_nonneg ha_pos hSw_nn))

/-- **Wide Amalgamation of Totally Ordered Abelian Groups**: given a totally ordered abelian group
`G₀`, a nonempty family `G : ι → Type w` of totally ordered abelian groups, and order-embedding
group homomorphisms `φ i : G₀ →+ G i`, there exists a totally ordered abelian group
`W : Type (max u v w)` together with order-embedding group homomorphisms `ψ i : G i →+ W` satisfying
`ψ i (φ i x) = ψ j (φ j x)` for all `i, j : ι` and `x : G₀`. -/
theorem exists_wide_amalgamation_of_linearOrderedAddCommGroup
    {G₀ : Type u} [AddCommGroup G₀] [LinearOrder G₀] [IsOrderedAddMonoid G₀]
    {ι : Type v} [Nonempty ι]
    {G : ι → Type w} [∀ i, AddCommGroup (G i)] [∀ i, LinearOrder (G i)]
    [∀ i, IsOrderedAddMonoid (G i)]
    (φ : ∀ i, G₀ →+ G i) (hφ : ∀ i x y, φ i x ≤ φ i y ↔ x ≤ y) :
    ∃ (W : Type (max u v w)) (instACG : AddCommGroup W) (instLO : LinearOrder W),
      @IsOrderedAddMonoid W instACG.toAddCommMonoid instLO.toPreorder ∧
      ∃ ψ : ∀ i, @AddMonoidHom (G i) W _ instACG.toAddZero,
        (∀ i x y, @LE.le W instLO.toLE (ψ i x) (ψ i y) ↔ x ≤ y) ∧
        ∀ i j x, ψ i (φ i x) = ψ j (φ j x) := by
  let _ : DecidableEq ι := Classical.decEq ι
  let D₀ := DivisibleHull G₀
  let D : ι → Type w := fun i ↦ DivisibleHull (G i)
  let ψ₀ : ∀ i, D₀ →+ D i := fun i ↦ mapDivisibleHull (φ i)
  have hψ₀_le : ∀ i x y, ψ₀ i x ≤ ψ₀ i y ↔ x ≤ y := fun i ↦ mapDivisibleHull_le_iff (φ i) (hφ i)
  let i₀ : ι := Classical.arbitrary ι
  let E := Π₀ i : ι, D i
  let δ : (Π₀ _ : ι, D₀) →+ E :=
    DFinsupp.liftAddHom fun i ↦
      (DFinsupp.singleAddHom D i).comp (ψ₀ i) - (DFinsupp.singleAddHom D i₀).comp (ψ₀ i₀)
  have hδ_coord_ne : ∀ {j : ι}, j ≠ i₀ → ∀ z : Π₀ _ : ι, D₀, (δ z) j = ψ₀ j (z j) := by
    intro j hj
    have hcomp : (DFinsupp.evalAddMonoidHom j).comp δ =
        (ψ₀ j).comp (DFinsupp.evalAddMonoidHom j) := by
      refine DFinsupp.addHom_ext' fun i ↦ AddMonoidHom.ext fun a ↦ ?_
      change (δ (DFinsupp.single (β := fun _ ↦ D₀) i a)) j =
        ψ₀ j ((DFinsupp.single (β := fun _ ↦ D₀) i a) j)
      dsimp only [δ]
      rw [DFinsupp.liftAddHom_apply_single, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
        AddMonoidHom.comp_apply, DFinsupp.singleAddHom_apply, DFinsupp.singleAddHom_apply,
        DFinsupp.sub_apply]
      by_cases hij : j = i
      · subst hij
        rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hj, sub_zero,
          DFinsupp.single_eq_same]
      · rw [DFinsupp.single_eq_of_ne hij, DFinsupp.single_eq_of_ne hj, sub_zero,
          DFinsupp.single_eq_of_ne hij, map_zero]
    exact fun z ↦ DFunLike.congr_fun hcomp z
  let sumAway : (Π₀ _ : ι, D₀) →+ D₀ := dfinsuppSumAway D₀ i₀
  have hδ_coord_i₀ : ∀ z : Π₀ _ : ι, D₀, (δ z) i₀ = -ψ₀ i₀ (sumAway z) := by
    have hcomp : (DFinsupp.evalAddMonoidHom i₀).comp δ = -((ψ₀ i₀).comp sumAway) := by
      refine DFinsupp.addHom_ext' fun i ↦ AddMonoidHom.ext fun a ↦ ?_
      change (δ (DFinsupp.single (β := fun _ ↦ D₀) i a)) i₀ =
        -ψ₀ i₀ (sumAway (DFinsupp.single (β := fun _ ↦ D₀) i a))
      dsimp only [δ, sumAway, dfinsuppSumAway]
      rw [DFinsupp.liftAddHom_apply_single, DFinsupp.liftAddHom_apply_single,
        AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        DFinsupp.singleAddHom_apply, DFinsupp.singleAddHom_apply, DFinsupp.sub_apply]
      by_cases hi₀ : i = i₀
      · subst hi₀
        simp
      · rw [DFinsupp.single_eq_of_ne (Ne.symm hi₀), DFinsupp.single_eq_same, zero_sub,
          ite_eq_right_iff.mpr fun h ↦ absurd h hi₀, AddMonoidHom.id_apply]
    exact fun z ↦ DFunLike.congr_fun hcomp z
  have hsumAway_nonneg : ∀ z : Π₀ _ : ι, D₀, (∀ j ≠ i₀, 0 ≤ z j) →
      0 ≤ sumAway z ∧ (sumAway z ≤ 0 → ∀ j ≠ i₀, z j = 0) :=
    dfinsuppSumAway_nonneg i₀
  let Q := E ⧸ δ.range
  let π : E →+ Q := QuotientAddGroup.mk' δ.range
  have hπ_eq_zero : ∀ y : E, π y = 0 ↔ y ∈ δ.range := fun y ↦ by
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
  have hQ_tf : ∀ (n : ℕ) (q : Q), n ≠ 0 → n • q = 0 → q = 0 := by
    intro n q hn hnq
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective δ.range q
    change π (n • x) = 0 at hnq
    rw [hπ_eq_zero] at hnq
    obtain ⟨z, hz⟩ := hnq
    have hnQ : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let z' : Π₀ _ : ι, D₀ :=
      DFinsupp.mapRange (fun (_ : ι) (d : D₀) ↦ (n : ℚ)⁻¹ • d) (fun _ ↦ smul_zero _) z
    have hnz' : n • z' = z := by
      ext i
      rw [DFinsupp.nsmul_apply, DFinsupp.mapRange_apply, ← Nat.cast_smul_eq_nsmul ℚ n,
        smul_inv_smul₀ hnQ]
    have hdiff : n • (x - δ z') = 0 := by
      rw [smul_sub, ← map_nsmul, hnz', hz, sub_self]
    have hx_eq : x = δ z' := by
      refine sub_eq_zero.mp (DFinsupp.ext fun i ↦ ?_)
      have hi := DFunLike.congr_fun hdiff i
      rw [DFinsupp.nsmul_apply, DFinsupp.zero_apply] at hi
      exact ratModule_nsmul_eq_zero hn hi
    change π x = 0
    rw [hx_eq, hπ_eq_zero]
    exact ⟨z', rfl⟩
  let Praw : Set E := {f : E | (∀ i, 0 ≤ f i) ∧ ∃ i, 0 < f i}
  let P₀ : Set Q := π '' Praw
  have h0_not_mem : (0 : Q) ∉ P₀ := by
    rintro ⟨f, ⟨hf_nn, i_pos, hfi_pos⟩, hf0⟩
    rw [hπ_eq_zero] at hf0
    obtain ⟨z, rfl⟩ := hf0
    have hz_nn : ∀ j ≠ i₀, 0 ≤ z j := by
      intro j hj
      have h1 : 0 ≤ (δ z) j := hf_nn j
      rw [hδ_coord_ne hj z, ← map_zero (ψ₀ j), hψ₀_le j] at h1
      exact h1
    have hS_le : sumAway z ≤ 0 := by
      have h1 : 0 ≤ (δ z) i₀ := hf_nn i₀
      rw [hδ_coord_i₀ z, neg_nonneg, ← map_zero (ψ₀ i₀), hψ₀_le i₀] at h1
      exact h1
    have hz_zero : ∀ j ≠ i₀, z j = 0 := (hsumAway_nonneg z hz_nn).2 hS_le
    have hS_zero : sumAway z = 0 := le_antisymm hS_le (hsumAway_nonneg z hz_nn).1
    have hδz_zero : δ z = 0 := by
      ext j
      by_cases hj : j = i₀
      · subst hj; simp [hδ_coord_i₀, hS_zero]
      · simp [hδ_coord_ne hj, hz_zero j hj]
    rw [hδz_zero, DFinsupp.zero_apply] at hfi_pos
    exact lt_irrefl (0 : D i_pos) hfi_pos
  have hP₀_add : ∀ ⦃q₁ q₂ : Q⦄, q₁ ∈ P₀ → q₂ ∈ P₀ → q₁ + q₂ ∈ P₀ := by
    rintro _ _ ⟨f₁, ⟨hf₁_nn, i₁, hfi₁⟩, rfl⟩ ⟨f₂, ⟨hf₂_nn, _⟩, rfl⟩
    refine ⟨f₁ + f₂, ⟨fun i ↦ add_nonneg (hf₁_nn i) (hf₂_nn i),
      i₁, add_pos_of_pos_of_nonneg hfi₁ (hf₂_nn i₁)⟩, map_add π f₁ f₂⟩
  obtain ⟨instLO_Q, instOAM_Q, hP₀_pos⟩ :=
    exists_linearOrder_of_strictCone hQ_tf h0_not_mem hP₀_add
  let ψQ : ∀ i, G i →+ Q := fun i ↦
    π.comp ((DFinsupp.singleAddHom D i).comp (DivisibleHull.coeAddMonoidHom (G i)))
  have hψQ_pos : ∀ (i : ι) {g : G i}, 0 < g → @LT.lt Q instLO_Q.toLT 0 (ψQ i g) := by
    intro i g hg
    let c : D i := (g : D i)
    have hc_pos : 0 < c := by
      have hmk : (0 : D i) < DivisibleHull.mk g 1 := by
        rw [← DivisibleHull.mk_zero 1, DivisibleHull.mk_lt_mk]
        simpa using hg
      exact hmk
    refine hP₀_pos (ψQ i g) ⟨DFinsupp.single i c, ⟨fun j ↦ ?_, i, ?_⟩, rfl⟩
    · by_cases hji : j = i
      · subst hji; rw [DFinsupp.single_eq_same]; exact hc_pos.le
      · rw [DFinsupp.single_eq_of_ne hji]
    · rw [DFinsupp.single_eq_same]; exact hc_pos
  have hψQ_le : ∀ i x y, @LE.le Q instLO_Q.toLE (ψQ i x) (ψQ i y) ↔ x ≤ y := by
    intro i x y
    let _ : LinearOrder Q := instLO_Q
    let _ : IsOrderedAddMonoid Q := instOAM_Q
    have hsm : StrictMono (ψQ i) := fun a b hab ↦ by
      have hsub : 0 < ψQ i (b - a) := hψQ_pos i (sub_pos.mpr hab)
      rw [map_sub, sub_pos] at hsub
      exact hsub
    exact hsm.le_iff_le
  have hψQ_amalg_i₀ : ∀ i x, ψQ i (φ i x) = ψQ i₀ (φ i₀ x) := by
    intro i x
    let z₀ : D₀ := (x : D₀)
    have hmem : DFinsupp.single i (φ i x : D i) -
        DFinsupp.single i₀ (φ i₀ x : D i₀) ∈ δ.range := by
      refine ⟨DFinsupp.single i z₀, ?_⟩
      dsimp only [δ]
      rw [DFinsupp.liftAddHom_apply_single]
      rfl
    change π (DFinsupp.single i (φ i x : D i)) = π (DFinsupp.single i₀ (φ i₀ x : D i₀))
    exact sub_eq_zero.mp ((map_sub π _ _).symm.trans ((hπ_eq_zero _).mpr hmem))
  let W := ULift.{u} Q
  let instACG_W : AddCommGroup W := inferInstance
  let instLO_W : LinearOrder W := uliftLinearOrder.{u} instLO_Q
  have instOAM_W : @IsOrderedAddMonoid W instACG_W.toAddCommMonoid instLO_W.toPreorder :=
    isOrderedAddMonoid_uliftLinearOrder.{u} instLO_Q instOAM_Q
  let upHom : Q →+ W :=
    { toFun := ULift.up
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine ⟨W, instACG_W, instLO_W, instOAM_W, fun i ↦ upHom.comp (ψQ i),
    fun i x y ↦ hψQ_le i x y, fun i j x ↦ ?_⟩
  exact congrArg ULift.up ((hψQ_amalg_i₀ i x).trans (hψQ_amalg_i₀ j x).symm)

/-- **Binary Amalgamation of Totally Ordered Abelian Groups**: specialization of
`Order.exists_wide_amalgamation_of_linearOrderedAddCommGroup` to a span `G₁ ← G₀ → G₂`. -/
theorem exists_amalgamation_of_linearOrderedAddCommGroup
    {G₀ : Type u} [AddCommGroup G₀] [LinearOrder G₀] [IsOrderedAddMonoid G₀]
    {G₁ : Type v} [AddCommGroup G₁] [LinearOrder G₁] [IsOrderedAddMonoid G₁]
    {G₂ : Type w} [AddCommGroup G₂] [LinearOrder G₂] [IsOrderedAddMonoid G₂]
    (φ₁ : G₀ →+ G₁) (hφ₁ : ∀ x y, φ₁ x ≤ φ₁ y ↔ x ≤ y)
    (φ₂ : G₀ →+ G₂) (hφ₂ : ∀ x y, φ₂ x ≤ φ₂ y ↔ x ≤ y) :
    ∃ (W : Type (max u v w)) (instACG : AddCommGroup W) (instLO : LinearOrder W),
      @IsOrderedAddMonoid W instACG.toAddCommMonoid instLO.toPreorder ∧
      ∃ (ψ₁ : @AddMonoidHom G₁ W _ instACG.toAddZero)
        (ψ₂ : @AddMonoidHom G₂ W _ instACG.toAddZero),
        (∀ x y, @LE.le W instLO.toLE (ψ₁ x) (ψ₁ y) ↔ x ≤ y) ∧
        (∀ x y, @LE.le W instLO.toLE (ψ₂ x) (ψ₂ y) ↔ x ≤ y) ∧
        ∀ x, ψ₁ (φ₁ x) = ψ₂ (φ₂ x) := by
  let Fam : Bool → Type (max v w) := fun
    | false => ULift.{w} G₁
    | true => ULift.{v} G₂
  let instACG_Fam : ∀ b, AddCommGroup (Fam b) := fun
    | false => inferInstance
    | true => inferInstance
  let instLO_Fam : ∀ b, LinearOrder (Fam b) := fun
    | false => uliftLinearOrder.{w} (inferInstance : LinearOrder G₁)
    | true => uliftLinearOrder.{v} (inferInstance : LinearOrder G₂)
  let instOAM_Fam : ∀ b, @IsOrderedAddMonoid (Fam b)
      (instACG_Fam b).toAddCommMonoid (instLO_Fam b).toPreorder := fun
    | false => isOrderedAddMonoid_uliftLinearOrder.{w}
        (inferInstance : LinearOrder G₁) inferInstance
    | true => isOrderedAddMonoid_uliftLinearOrder.{v}
        (inferInstance : LinearOrder G₂) inferInstance
  let up₁ : G₁ →+ ULift.{w} G₁ := ⟨⟨ULift.up, rfl⟩, fun _ _ ↦ rfl⟩
  let up₂ : G₂ →+ ULift.{v} G₂ := ⟨⟨ULift.up, rfl⟩, fun _ _ ↦ rfl⟩
  let φFam : ∀ b, @AddMonoidHom G₀ (Fam b) _ (instACG_Fam b).toAddZero := fun
    | false => up₁.comp φ₁
    | true => up₂.comp φ₂
  have hφFam : ∀ b x y,
      @LE.le (Fam b) (instLO_Fam b).toLE (φFam b x) (φFam b y) ↔ x ≤ y := by
    rintro (_ | _) x y
    · exact hφ₁ x y
    · exact hφ₂ x y
  obtain ⟨W, instACG, instLO, instOAM, ψ, hψ_le, hψ_amalg⟩ :=
    @exists_wide_amalgamation_of_linearOrderedAddCommGroup G₀ _ _ _ Bool ⟨false⟩
      Fam instACG_Fam instLO_Fam instOAM_Fam φFam hφFam
  refine ⟨W, instACG, instLO, instOAM, (ψ false).comp up₁, (ψ true).comp up₂,
    fun x y ↦ hψ_le false (ULift.up x) (ULift.up y),
    fun x y ↦ hψ_le true (ULift.up x) (ULift.up y),
    fun x ↦ hψ_amalg false true x⟩

/-- **`Fin k`-Indexed Amalgamation of Totally Ordered Abelian Groups**: handles both empty (`k = 0`)
and nonempty (`k ≥ 1`) finite families uniformly, producing a common order-embedding `ψ₀ : G₀ →+ W`
through which all `ψ i ∘ φ i` factor. -/
theorem exists_fin_amalgamation_of_linearOrderedAddCommGroup
    {G₀ : Type u} [AddCommGroup G₀] [LinearOrder G₀] [IsOrderedAddMonoid G₀]
    {k : ℕ} {G : Fin k → Type w} [∀ i, AddCommGroup (G i)] [∀ i, LinearOrder (G i)]
    [∀ i, IsOrderedAddMonoid (G i)]
    (φ : ∀ i, G₀ →+ G i) (hφ : ∀ i x y, φ i x ≤ φ i y ↔ x ≤ y) :
    ∃ (W : Type (max u w)) (instACG : AddCommGroup W) (instLO : LinearOrder W),
      @IsOrderedAddMonoid W instACG.toAddCommMonoid instLO.toPreorder ∧
      ∃ (ψ₀ : @AddMonoidHom G₀ W _ instACG.toAddZero)
        (ψ : ∀ i, @AddMonoidHom (G i) W _ instACG.toAddZero),
        (∀ x y, @LE.le W instLO.toLE (ψ₀ x) (ψ₀ y) ↔ x ≤ y) ∧
        (∀ i x y, @LE.le W instLO.toLE (ψ i x) (ψ i y) ↔ x ≤ y) ∧
        ∀ i x, ψ i (φ i x) = ψ₀ x := by
  cases k with
  | zero =>
    let W := ULift.{w} G₀
    let instLO_W : LinearOrder W := uliftLinearOrder.{w} inferInstance
    have instOAM_W : @IsOrderedAddMonoid W _ instLO_W.toPreorder :=
      isOrderedAddMonoid_uliftLinearOrder.{w} inferInstance inferInstance
    let up₀ : G₀ →+ W := ⟨⟨ULift.up, rfl⟩, fun _ _ ↦ rfl⟩
    exact ⟨W, inferInstance, instLO_W, instOAM_W, up₀, fun i ↦ i.elim0, fun _ _ ↦ Iff.rfl,
      fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m =>
    have _ : Nonempty (Fin (m + 1)) := ⟨0⟩
    obtain ⟨W, instACG, instLO, instOAM, ψ, hψ_le, hψ_amalg⟩ :=
      exists_wide_amalgamation_of_linearOrderedAddCommGroup φ hφ
    refine ⟨W, instACG, instLO, instOAM, (ψ 0).comp (φ 0), ψ,
      fun x y ↦ (hψ_le 0 (φ 0 x) (φ 0 y)).trans (hφ 0 x y),
      hψ_le, fun i x ↦ hψ_amalg i 0 x⟩

end Order

namespace MVAlgebra

open PseudoMVAlgebra UniversalGroup

universe u v w

/-! ### Section 3: Universal-Group Representation and Pierce's Amalgamation of MV-Chains -/

/-- Every unit interval `Set.Icc (0 : G) u` in a totally ordered abelian group `G` with `0 < u` is
an MV-chain. -/
theorem isMVChain_icc_of_pos {G : Type u} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {u : G} [Fact (0 ≤ u)] (hu : 0 < u) :
    IsMVChain (Set.Icc (0 : G) u) := by
  rw [isMVChain_iff]
  refine ⟨⟨⟨0, le_rfl, hu.le⟩, ⟨u, hu.le, le_rfl⟩, fun hEq ↦ hu.ne (congrArg Subtype.val hEq)⟩,
    fun x y ↦ ?_⟩
  rw [mvLe_icc_iff, mvLe_icc_iff]
  exact le_total x y

/-- Every MV-chain `A : Type u` is isomorphic via an `MVEquiv` to Mundici's unit interval
`Set.Icc (0 : G) u.1` for a totally ordered abelian group `G : Type u` and a strictly positive
strong order unit `u : {g : G // 0 ≤ g}`. -/
theorem IsMVChain.exists_strongOrderUnit_iccMVEquiv {A : Type u} [MVAlgebra A]
    (hchain : IsMVChain A) :
    ∃ (G : Type u) (_ : AddCommGroup G) (_ : LinearOrder G) (_ : IsOrderedAddMonoid G)
      (u : {g : G // 0 ≤ g}),
      0 < u.val ∧ Order.IsStrongOrderUnit u.val ∧ Nonempty (MVEquiv A (Set.Icc (0 : G) u.val)) := by
  let _ : PseudoMVAlgebra A := toPseudoMVAlgebra A
  have hpc : IsPseudoMVChain A := (isPseudoMVChain_toPseudoMVAlgebra_iff A).mpr hchain
  let G := UniversalGroup A
  let instACG : AddCommGroup G := toAddCommGroup mvAdd_comm
  let instLO : LinearOrder G := toLinearOrder hpc
  have instOAM : @IsOrderedAddMonoid G instACG.toAddCommMonoid instLO.toPreorder :=
    toIsOrderedAddMonoid mvAdd_comm hpc
  have hu_pos : 0 < universalUnit A := universalUnit_pos_of_isPseudoMVChain hpc
  have hu_strong : Order.IsStrongOrderUnit (universalUnit A) := isStrongOrderUnit_universalUnit A
  let uSub : {g : G // 0 ≤ g} := ⟨universalUnit A, hu_pos.le⟩
  let ev := universalUnitIntervalEquiv A
  let eEquiv : A ≃ Set.Icc (0 : G) uSub.val := ev.toEquiv.trans UnitIntervalPseudoMV.iccEquiv
  let mvEq : @MVEquiv A (Set.Icc (0 : G) uSub.val) _ (instMVAlgebraIcc uSub.val) :=
    { toEquiv := eEquiv
      map_mvZero' := by
        change UnitIntervalPseudoMV.iccEquiv (ev 0) = MVAlgebra.mvZero
        rw [map_zero]
        exact MVHom.map_mvZero UnitIntervalPseudoMV.iccMVHom
      map_mvNeg' := fun x ↦ by
        have hneg : ev.toEquiv (pNegL x) = pNegL (ev.toEquiv x) := ev.map_pNegL' x
        change UnitIntervalPseudoMV.iccEquiv (ev.toEquiv (pNegL x)) =
          MVAlgebra.mvNeg (UnitIntervalPseudoMV.iccEquiv (ev.toEquiv x))
        rw [hneg]
        exact MVHom.map_mvNeg UnitIntervalPseudoMV.iccMVHom (ev.toEquiv x)
      map_mvAdd' := fun x y ↦ by
        change UnitIntervalPseudoMV.iccEquiv (ev (x + y)) =
          MVAlgebra.mvAdd (UnitIntervalPseudoMV.iccEquiv (ev x))
            (UnitIntervalPseudoMV.iccEquiv (ev y))
        rw [map_add]
        exact MVHom.map_mvAdd UnitIntervalPseudoMV.iccMVHom (ev x) (ev y) }
  exact ⟨G, instACG, instLO, instOAM, uSub, hu_pos, hu_strong, ⟨mvEq⟩⟩

private structure ChainGroupRep (A : Type u) [MVAlgebra A] where
  G : Type u
  instACG : AddCommGroup G
  instLO : LinearOrder G
  instOAM : @IsOrderedAddMonoid G instACG.toAddCommMonoid instLO.toPreorder
  u : {g : G // @LE.le G instLO.toLE 0 g}
  hu_pos : @LT.lt G instLO.toLT 0 u.val
  hu_bound : ∀ g : G, ∃ n : ℕ, @LE.le G instLO.toLE g (n • u.val)
  iso : @MVEquiv A (@Set.Icc G instLO.toPreorder 0 u.val) _
    (@instMVAlgebraIcc G instACG instLO.toLattice instOAM u.val ⟨u.property⟩)

private lemma exists_chainGroupRep {A : Type u} [MVAlgebra A] (hA : IsMVChain A) :
    Nonempty (ChainGroupRep A) := by
  obtain ⟨G, instACG, instLO, instOAM, u, hu_pos, hu_strong, ⟨iso⟩⟩ :=
    hA.exists_strongOrderUnit_iccMVEquiv
  let _ : AddCommGroup G := instACG
  let _ : LinearOrder G := instLO
  let _ : IsOrderedAddMonoid G := instOAM
  exact ⟨⟨G, instACG, instLO, instOAM, u, hu_pos,
    (Order.isStrongOrderUnit_iff_exists_le.mp hu_strong).2, iso⟩⟩

private lemma unitalLift_le_iff_of_injective
    {G H : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    (u : {g : G // 0 ≤ g}) (hu_pos : 0 < u.val) (hu : ∀ g : G, ∃ n : ℕ, g ≤ n • u.val)
    (v : {h : H // 0 ≤ h})
    (f : MVHom (Set.Icc (0 : G) u.val) (Set.Icc (0 : H) v.val)) (hf : Function.Injective f)
    (x y : G) :
    mundiciLiftHom u hu v f x ≤ mundiciLiftHom u hu v f y ↔ x ≤ y := by
  let φ := mundiciLiftHom u hu v f
  have hγ : mundiciGammaHom u v φ = f := mundiciGammaHom_mundiciLiftHom u hu v f
  have hpos : ∀ g : G, 0 < g → 0 < φ g := by
    intro g hg
    have hinf_pos : 0 < g ⊓ u.val := lt_inf_iff.mpr ⟨hg, hu_pos⟩
    let z : Set.Icc (0 : G) u.val := ⟨g ⊓ u.val, hinf_pos.le, inf_le_right⟩
    have hz_ne : z ≠ MVAlgebra.mvZero := fun hEq ↦
      hinf_pos.ne (congrArg Subtype.val hEq).symm
    have hfz_ne : f z ≠ MVAlgebra.mvZero := fun hEq ↦
      hz_ne (hf (hEq.trans f.map_mvZero.symm))
    have hval_ne : ((f z : Set.Icc (0 : H) v.val) : H) ≠ 0 := fun hEq ↦
      hfz_ne (Subtype.ext hEq)
    have hφz : ((f z : Set.Icc (0 : H) v.val) : H) = φ (g ⊓ u.val) := by
      rw [← hγ, coe_mundiciGammaHom_apply]
    have hφinf_pos : 0 < φ (g ⊓ u.val) :=
      lt_of_le_of_ne (hφz ▸ (f z).property.1) (Ne.symm (hφz ▸ hval_ne))
    exact hφinf_pos.trans_le ((map_inf φ g u.val).trans_le inf_le_left)
  have hsm : StrictMono φ := fun a b hab ↦ by
    have hsub : 0 < φ (b - a) := hpos (b - a) (sub_pos.mpr hab)
    rwa [map_sub, sub_pos] at hsub
  exact hsm.le_iff_le

/-- **Pierce's Wide Amalgamation Theorem for MV-Chains**: for any MV-chain `C₀`, any nonempty
family `B : ι → Type w` of MV-chains, and any family of injective MV-homomorphisms
`e i : MVHom C₀ (B i)`, there exist an MV-chain `V : Type (max u v w)` and injective
MV-homomorphisms `β i : MVHom (B i) V` such that `(β i).comp (e i) = (β j).comp (e j)` for all
`i, j : ι`. -/
theorem IsMVChain.exists_wide_amalgamation {C₀ : Type u} [MVAlgebra C₀] (hC₀ : IsMVChain C₀)
    {ι : Type v} [Nonempty ι] {B : ι → Type w} [∀ i, MVAlgebra (B i)]
    (hB : ∀ i, IsMVChain (B i)) (e : ∀ i, MVHom C₀ (B i))
    (he : ∀ i, Function.Injective (e i)) :
    ∃ (V : Type (max u v w)) (instV : MVAlgebra V),
      @IsMVChain V instV ∧
      ∃ β : ∀ i, @MVHom (B i) V _ instV,
        (∀ i, Function.Injective (β i)) ∧
        ∀ i j, (@MVHom.comp C₀ (B i) V _ _ instV (β i) (e i)) =
          (@MVHom.comp C₀ (B j) V _ _ instV (β j) (e j)) := by
  obtain ⟨R₀⟩ := exists_chainGroupRep hC₀
  obtain ⟨R⟩ := Classical.nonempty_pi.mpr fun i ↦ exists_chainGroupRep (hB i)
  let _ : AddCommGroup R₀.G := R₀.instACG
  let _ : LinearOrder R₀.G := R₀.instLO
  let _ : IsOrderedAddMonoid R₀.G := R₀.instOAM
  let _ : ∀ i, AddCommGroup (R i).G := fun i ↦ (R i).instACG
  let _ : ∀ i, LinearOrder (R i).G := fun i ↦ (R i).instLO
  let _ : ∀ i, IsOrderedAddMonoid (R i).G := fun i ↦ (R i).instOAM
  let eIcc : ∀ i, MVHom (Set.Icc (0 : R₀.G) R₀.u.val) (Set.Icc (0 : (R i).G) (R i).u.val) :=
    fun i ↦ (R i).iso.toMVHom.comp ((e i).comp R₀.iso.symm.toMVHom)
  have heIcc_inj : ∀ i, Function.Injective (eIcc i) := fun i ↦
    (EquivLike.injective (R i).iso).comp ((he i).comp (EquivLike.injective R₀.iso.symm))
  let φL : ∀ i, UnitalLGroupHom R₀.G (R i).G R₀.u.val (R i).u.val :=
    fun i ↦ mundiciLiftHom R₀.u R₀.hu_bound (R i).u (eIcc i)
  have hφ_le : ∀ i x y, φL i x ≤ φL i y ↔ x ≤ y := fun i ↦
    unitalLift_le_iff_of_injective R₀.u R₀.hu_pos R₀.hu_bound (R i).u (eIcc i) (heIcc_inj i)
  obtain ⟨W, instACG_W, instLO_W, instOAM_W, ψ, hψ_le, hψ_amalg⟩ :=
    Order.exists_wide_amalgamation_of_linearOrderedAddCommGroup
      (fun i ↦ (φL i).toAddMonoidHom) hφ_le
  let _ : AddCommGroup W := instACG_W
  let _ : LinearOrder W := instLO_W
  let _ : IsOrderedAddMonoid W := instOAM_W
  let i₀ : ι := Classical.arbitrary ι
  let uW : W := ψ i₀ (R i₀).u.val
  have huW_eq : ∀ i, ψ i (R i).u.val = uW := fun i ↦ by
    have h₁ : (R i).u.val = (φL i).toAddMonoidHom R₀.u.val := (φL i).map_unit'.symm
    have h₂ : (R i₀).u.val = (φL i₀).toAddMonoidHom R₀.u.val := (φL i₀).map_unit'.symm
    dsimp [uW]
    rw [h₁, h₂]
    exact hψ_amalg i i₀ R₀.u.val
  have huW_pos : 0 < uW := by
    have h0 : ψ i₀ 0 < ψ i₀ (R i₀).u.val :=
      lt_of_le_of_ne ((hψ_le i₀ 0 (R i₀).u.val).mpr (R i₀).u.property) fun hEq ↦
        (R i₀).hu_pos.ne
          (le_antisymm (R i₀).u.property ((hψ_le i₀ (R i₀).u.val 0).mp (le_of_eq hEq.symm)))
    simpa [map_zero] using h0
  let _ : Fact (0 ≤ uW) := ⟨huW_pos.le⟩
  let uWSub : {w : W // 0 ≤ w} := ⟨uW, huW_pos.le⟩
  let V : Type (max u v w) := Set.Icc (0 : W) uW
  have hV_chain : IsMVChain V := isMVChain_icc_of_pos huW_pos
  let ψL : ∀ i, UnitalLGroupHom (R i).G W (R i).u.val uWSub.val := fun i ↦
    { toAddMonoidHom := ψ i
      map_sup' := Monotone.map_sup fun _ _ h ↦ (hψ_le i _ _).mpr h
      map_inf' := Monotone.map_inf fun _ _ h ↦ (hψ_le i _ _).mpr h
      map_unit' := huW_eq i }
  let βIcc : ∀ i, MVHom (Set.Icc (0 : (R i).G) (R i).u.val) V :=
    fun i ↦ mundiciGammaHom (R i).u uWSub (ψL i)
  let β : ∀ i, MVHom (B i) V := fun i ↦ (βIcc i).comp (R i).iso.toMVHom
  have hβ_inj : ∀ i, Function.Injective (β i) := by
    intro i x y hxy
    have hψ_inj : Function.Injective (ψ i) := fun a b hab ↦
      le_antisymm ((hψ_le i a b).mp (le_of_eq hab)) ((hψ_le i b a).mp (le_of_eq hab.symm))
    have hval : ψ i ((R i).iso x).val = ψ i ((R i).iso y).val :=
      congrArg Subtype.val hxy
    exact EquivLike.injective (R i).iso (Subtype.ext (hψ_inj hval))
  refine ⟨V, inferInstance, hV_chain, β, hβ_inj, fun i j ↦ ?_⟩
  have hcomp_eq : ∀ k, (β k).comp (e k) =
      (mundiciGammaHom R₀.u uWSub ((ψL k).comp (φL k))).comp R₀.iso.toMVHom := by
    intro k
    refine MVHom.ext fun x ↦ ?_
    have hiso_k : (R k).iso (e k x) = eIcc k (R₀.iso x) := by
      simp [eIcc, MVHom.comp_apply, MVEquiv.toMVHom_apply]
    have hγ_k : mundiciGammaHom R₀.u (R k).u (φL k) = eIcc k :=
      mundiciGammaHom_mundiciLiftHom R₀.u R₀.hu_bound (R k).u (eIcc k)
    calc β k (e k x)
        = βIcc k ((R k).iso (e k x)) := rfl
      _ = βIcc k (mundiciGammaHom R₀.u (R k).u (φL k) (R₀.iso x)) := by rw [hiso_k, hγ_k]
      _ = ((mundiciGammaHom (R k).u uWSub (ψL k)).comp
            (mundiciGammaHom R₀.u (R k).u (φL k))) (R₀.iso x) := rfl
      _ = mundiciGammaHom R₀.u uWSub ((ψL k).comp (φL k)) (R₀.iso x) := by
            rw [← mundiciGammaHom_comp]
  have hψφ_eq : (ψL i).comp (φL i) = (ψL j).comp (φL j) :=
    UnitalLGroupHom.ext fun x ↦ hψ_amalg i j x
  rw [hcomp_eq i, hcomp_eq j, hψφ_eq]

/-- **Pierce's Binary Amalgamation Property for MV-Chains**: given MV-chains `C₀`, `B₁`, `B₂` and
injective MV-homomorphisms `e₁ : MVHom C₀ B₁` and `e₂ : MVHom C₀ B₂`, there exist an MV-chain `V`
and injective MV-homomorphisms `β₁ : MVHom B₁ V` and `β₂ : MVHom B₂ V` with
`β₁.comp e₁ = β₂.comp e₂`. -/
theorem IsMVChain.exists_amalgamation {C₀ : Type u} [MVAlgebra C₀] (hC₀ : IsMVChain C₀)
    {B₁ : Type v} [MVAlgebra B₁] (hB₁ : IsMVChain B₁)
    {B₂ : Type w} [MVAlgebra B₂] (hB₂ : IsMVChain B₂)
    (e₁ : MVHom C₀ B₁) (he₁ : Function.Injective e₁)
    (e₂ : MVHom C₀ B₂) (he₂ : Function.Injective e₂) :
    ∃ (V : Type (max u v w)) (instV : MVAlgebra V),
      @IsMVChain V instV ∧
      ∃ (β₁ : @MVHom B₁ V _ instV) (β₂ : @MVHom B₂ V _ instV),
        Function.Injective β₁ ∧ Function.Injective β₂ ∧
        @MVHom.comp C₀ B₁ V _ _ instV β₁ e₁ = @MVHom.comp C₀ B₂ V _ _ instV β₂ e₂ := by
  let Fam : Bool → Type (max v w) := fun
    | false => ULift.{w} B₁
    | true => ULift.{v} B₂
  let instFam : ∀ b, MVAlgebra (Fam b) := fun
    | false => inferInstance
    | true => inferInstance
  have hFam : ∀ b, @IsMVChain (Fam b) (instFam b) := by
    rintro (_ | _)
    · exact ULift.isMVChain_iff.mpr hB₁
    · exact ULift.isMVChain_iff.mpr hB₂
  let eFam : ∀ b, @MVHom C₀ (Fam b) _ (instFam b) := fun
    | false => (ULift.mvHomUp.{w} B₁).comp e₁
    | true => (ULift.mvHomUp.{v} B₂).comp e₂
  have heFam : ∀ b, Function.Injective
      (@DFunLike.coe (@MVHom C₀ (Fam b) _ (instFam b)) _ _
        (@MVHom.instFunLike C₀ (Fam b) _ (instFam b)) (eFam b)) := by
    rintro (_ | _)
    · exact ULift.up_injective.comp he₁
    · exact ULift.up_injective.comp he₂
  obtain ⟨V, instV, hV, β, hβ_inj, hβ_amalg⟩ :=
    @IsMVChain.exists_wide_amalgamation C₀ _ hC₀ Bool ⟨false⟩ Fam instFam hFam eFam heFam
  let _ : MVAlgebra V := instV
  refine ⟨V, instV, hV, (β false).comp (ULift.mvHomUp.{w} B₁),
    (β true).comp (ULift.mvHomUp.{v} B₂),
    (hβ_inj false).comp ULift.up_injective, (hβ_inj true).comp ULift.up_injective, ?_⟩
  ext x
  exact DFunLike.congr_fun (hβ_amalg false true) x

/-- **Finite `Fin k`-Indexed Amalgamation of MV-Chains**: amalgamates any finite family
`e : ∀ i : Fin k, MVHom C₀ (B i)` of MV-chain embeddings (including `k = 0`) into a common
MV-chain `V` with a distinguished injective composite embedding `β₀ : MVHom C₀ V`. -/
theorem IsMVChain.exists_fin_amalgamation {C₀ : Type u} [MVAlgebra C₀] (hC₀ : IsMVChain C₀)
    {k : ℕ} {B : Fin k → Type w} [∀ i, MVAlgebra (B i)]
    (hB : ∀ i, IsMVChain (B i)) (e : ∀ i, MVHom C₀ (B i))
    (he : ∀ i, Function.Injective (e i)) :
    ∃ (V : Type (max u w)) (instV : MVAlgebra V),
      @IsMVChain V instV ∧
      ∃ (β₀ : @MVHom C₀ V _ instV) (β : ∀ i, @MVHom (B i) V _ instV),
        Function.Injective β₀ ∧
        (∀ i, Function.Injective (β i)) ∧
        (∀ i, @MVHom.comp C₀ (B i) V _ _ instV (β i) (e i) = β₀) ∧
        ∀ i j, (@MVHom.comp C₀ (B i) V _ _ instV (β i) (e i)) =
          (@MVHom.comp C₀ (B j) V _ _ instV (β j) (e j)) := by
  cases k with
  | zero =>
    let V := ULift.{w} C₀
    exact ⟨V, inferInstance, ULift.isMVChain_iff.mpr hC₀,
      ULift.mvHomUp.{w} C₀, fun i ↦ i.elim0, ULift.up_injective,
      fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | succ m =>
    have _ : Nonempty (Fin (m + 1)) := ⟨0⟩
    obtain ⟨V, instV, hV, β, hβ_inj, hβ_amalg⟩ :=
      IsMVChain.exists_wide_amalgamation hC₀ hB e he
    let _ : MVAlgebra V := instV
    refine ⟨V, instV, hV, (β 0).comp (e 0), β, (hβ_inj 0).comp (he 0), hβ_inj,
      fun i ↦ hβ_amalg i 0, hβ_amalg⟩

/-! ### Section 4: Amalgamation of Incomparable Finite Łukasiewicz Chains -/

local instance instFactNonnegThreeInt : Fact ((0 : ℤ) ≤ 3) := ⟨by decide⟩

/-- No MV-homomorphism exists from the 3-element Łukasiewicz chain `Set.Icc (0 : ℤ) 2` into the
4-element Łukasiewicz chain `Set.Icc (0 : ℤ) 3`, because the involutive fixed point `1` in
`Set.Icc (0 : ℤ) 2` has no counterpart in `Set.Icc (0 : ℤ) 3`. -/
theorem isEmpty_mvHom_icc_two_three_int :
    IsEmpty (MVHom (Set.Icc (0 : ℤ) 2) (Set.Icc (0 : ℤ) 3)) := by
  refine ⟨fun f ↦ ?_⟩
  let mid : Set.Icc (0 : ℤ) 2 := ⟨1, by decide, by decide⟩
  have hmid : mvNeg mid = mid := Subtype.ext (by decide)
  have hf := congrArg Subtype.val (f.map_mvNeg mid)
  rw [hmid, coe_mvNeg_icc] at hf
  have hlo : 0 ≤ ((f mid : Set.Icc (0 : ℤ) 3) : ℤ) := (f mid).property.1
  have hhi : ((f mid : Set.Icc (0 : ℤ) 3) : ℤ) ≤ 3 := (f mid).property.2
  omega

/-- The 2-element Boolean MV-chain `Set.Icc (0 : ℤ) 1` embeds into the incomparable finite
Łukasiewicz chains `Set.Icc (0 : ℤ) 2` and `Set.Icc (0 : ℤ) 3`, and Pierce's amalgamation theorem
(`MVAlgebra.IsMVChain.exists_amalgamation`) embeds both chains jointly into a common MV-chain
`V`. -/
theorem exists_amalgamation_icc_two_three_int :
    ∃ (e₁ : MVHom (Set.Icc (0 : ℤ) 1) (Set.Icc (0 : ℤ) 2))
      (e₂ : MVHom (Set.Icc (0 : ℤ) 1) (Set.Icc (0 : ℤ) 3)),
      Function.Injective e₁ ∧ Function.Injective e₂ ∧
      ∃ (V : Type) (instV : MVAlgebra V),
        @IsMVChain V instV ∧
        ∃ (β₁ : @MVHom (Set.Icc (0 : ℤ) 2) V _ instV)
          (β₂ : @MVHom (Set.Icc (0 : ℤ) 3) V _ instV),
          Function.Injective β₁ ∧ Function.Injective β₂ ∧
          @MVHom.comp _ _ V _ _ instV β₁ e₁ = @MVHom.comp _ _ V _ _ instV β₂ e₂ := by
  let u₁ : {g : ℤ // 0 ≤ g} := ⟨1, by decide⟩
  let u₂ : {g : ℤ // 0 ≤ g} := ⟨2, by decide⟩
  let u₃ : {g : ℤ // 0 ≤ g} := ⟨3, by decide⟩
  let φ₁ : UnitalLGroupHom ℤ ℤ u₁.val u₂.val :=
    { toAddMonoidHom :=
        { toFun := fun z ↦ 2 * z
          map_zero' := by simp
          map_add' := fun a b ↦ mul_add 2 a b }
      map_sup' := Monotone.map_sup fun a b hab ↦ by omega
      map_inf' := Monotone.map_inf fun a b hab ↦ by omega
      map_unit' := by decide }
  let φ₂ : UnitalLGroupHom ℤ ℤ u₁.val u₃.val :=
    { toAddMonoidHom :=
        { toFun := fun z ↦ 3 * z
          map_zero' := by simp
          map_add' := fun a b ↦ mul_add 3 a b }
      map_sup' := Monotone.map_sup fun a b hab ↦ by omega
      map_inf' := Monotone.map_inf fun a b hab ↦ by omega
      map_unit' := by decide }
  let e₁ : MVHom (Set.Icc (0 : ℤ) 1) (Set.Icc (0 : ℤ) 2) := mundiciGammaHom u₁ u₂ φ₁
  let e₂ : MVHom (Set.Icc (0 : ℤ) 1) (Set.Icc (0 : ℤ) 3) := mundiciGammaHom u₁ u₃ φ₂
  have he₁ : Function.Injective e₁ := by
    intro a b hab
    have hval : 2 * (a : ℤ) = 2 * (b : ℤ) := congrArg Subtype.val hab
    exact Subtype.ext (by omega)
  have he₂ : Function.Injective e₂ := by
    intro a b hab
    have hval : 3 * (a : ℤ) = 3 * (b : ℤ) := congrArg Subtype.val hab
    exact Subtype.ext (by omega)
  have hC₀ : IsMVChain (Set.Icc (0 : ℤ) 1) := isMVChain_icc_of_pos (by decide)
  have hB₁ : IsMVChain (Set.Icc (0 : ℤ) 2) := isMVChain_icc_of_pos (by decide)
  have hB₂ : IsMVChain (Set.Icc (0 : ℤ) 3) := isMVChain_icc_of_pos (by decide)
  obtain ⟨V, instV, hV, β₁, β₂, hβ₁, hβ₂, hamalg⟩ :=
    IsMVChain.exists_amalgamation hC₀ hB₁ hB₂ e₁ he₁ e₂ he₂
  exact ⟨e₁, e₂, he₁, he₂, V, instV, hV, β₁, β₂, hβ₁, hβ₂, hamalg⟩

end MVAlgebra

end

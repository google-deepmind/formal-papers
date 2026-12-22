/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessPeriph
public import PaperLib.Combinatorics.GraphMinor.Contraction

/-!
# Combinatorial Surgery on Spherical Rotation Maps

This module implements (under standard Lean axioms) combinatorial surgery operations on finite
spherical rotation maps:

1. **Permutation extensions** (`extendPerm`, `orbitCount_extendPerm_compl_pair`,
   `card_orbits_extendPerm_isolated_pair`): extending permutations across an injection whose
   complement is a pair of points.
2. **Edge deletion** (`deleteEdgeMap`, `RotationMap.IsSpherical.deleteEdge`,
   `RotationMap.IsSpherical.exists_submap_of_le`): deleting an edge (or passing to any spanning
   subgraph) preserves sphericity and the cyclic rotation order at untouched vertices.
3. **Facial edge addition** (`paAddEdge`, `addFaceEdgeMap`,
   `RotationMap.IsSpherical.addFaceEdge`): adding a non-edge between two vertices on a common face
   splits that face into two, preserves sphericity, and leaves all other faces pointwise unchanged.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section ExtendPerm

variable {α β : Type*}

/-- Every integer power of a permutation fixes any fixed point of that permutation. -/
lemma zpow_apply_eq_of_apply_eq {σ : Equiv.Perm α} {p : α} (hp : σ p = p) (k : ℤ) :
    (σ ^ k) p = p := by
  have hinv : σ⁻¹ p = p := by
    apply σ.injective
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hp]
  induction k using Int.induction_on with
  | zero => rfl
  | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hp, ih]
  | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih]

/-- No point distinct from a fixed point `p` of `σ` shares a cycle of `σ` with `p`. -/
lemma not_sameCycle_of_apply_eq {σ : Equiv.Perm α} {p x : α} (hp : σ p = p) (hx : x ≠ p) :
    ¬ σ.SameCycle x p := by
  intro hsc
  obtain ⟨k, hk⟩ := hsc.symm
  exact hx (hk.symm.trans (zpow_apply_eq_of_apply_eq hp k))

/-- Extend `σ : Equiv.Perm α` along an injection `ι : α → β`, fixing points outside
`Set.range ι`. -/
noncomputable def extendPerm (ι : α → β) (hι : Function.Injective ι)
    (σ : Equiv.Perm α) : Equiv.Perm β :=
  @Equiv.Perm.extendDomain α β σ (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι)

lemma extendPerm_apply_image (ι : α → β) (hι : Function.Injective ι)
    (σ : Equiv.Perm α) (x : α) :
    extendPerm ι hι σ (ι x) = ι (σ x) :=
  @Equiv.Perm.extendDomain_apply_image α β σ (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι) x

lemma extendPerm_apply_not_mem (ι : α → β) (hι : Function.Injective ι)
    (σ : Equiv.Perm α) {y : β} (hy : y ∉ Set.range ι) :
    extendPerm ι hι σ y = y :=
  @Equiv.Perm.extendDomain_apply_not_subtype α β σ (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι) y hy

@[simp]
lemma extendPerm_one (ι : α → β) (hι : Function.Injective ι) :
    extendPerm ι hι 1 = 1 :=
  @Equiv.Perm.extendDomain_one α β (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι)

@[simp]
lemma extendPerm_inv (ι : α → β) (hι : Function.Injective ι) (σ : Equiv.Perm α) :
    (extendPerm ι hι σ)⁻¹ = extendPerm ι hι σ⁻¹ :=
  @Equiv.Perm.extendDomain_inv α β σ (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι)

lemma extendPerm_mul (ι : α → β) (hι : Function.Injective ι) (σ τ : Equiv.Perm α) :
    extendPerm ι hι σ * extendPerm ι hι τ = extendPerm ι hι (σ * τ) :=
  @Equiv.Perm.extendDomain_mul α β (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι) σ τ

lemma extendPerm_zpow (ι : α → β) (hι : Function.Injective ι)
    (σ : Equiv.Perm α) (k : ℤ) :
    extendPerm ι hι (σ ^ k) = (extendPerm ι hι σ) ^ k :=
  @Equiv.Perm.extendDomain_zpow α β σ (· ∈ Set.range ι) (Classical.decPred _)
    (Equiv.ofInjective ι hι) k

lemma sameCycle_extendPerm_iff {ι : α → β} (hι : Function.Injective ι) {σ : Equiv.Perm α}
    {x y : α} :
    (extendPerm ι hι σ).SameCycle (ι x) (ι y) ↔ σ.SameCycle x y := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, hι ?_⟩
    rw [← extendPerm_zpow, extendPerm_apply_image] at hk
    exact hk
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← extendPerm_zpow, extendPerm_apply_image, hk]⟩

lemma sameCycle_extendPerm_not_mem_iff {ι : α → β} (hι : Function.Injective ι)
    {σ : Equiv.Perm α} {y z : β} (hy : y ∉ Set.range ι) :
    (extendPerm ι hι σ).SameCycle y z ↔ y = z := by
  constructor
  · rintro ⟨k, hk⟩
    rw [← extendPerm_zpow, extendPerm_apply_not_mem _ _ _ hy] at hk
    exact hk
  · rintro rfl
    exact Equiv.Perm.SameCycle.refl _ _

lemma not_sameCycle_extendPerm_of_not_mem {ι : α → β} (hι : Function.Injective ι)
    {σ : Equiv.Perm α} {y : β} (hy : y ∉ Set.range ι) (x : α) :
    ¬ (extendPerm ι hι σ).SameCycle (ι x) y := by
  intro h
  have h' := (sameCycle_extendPerm_not_mem_iff hι hy).mp h.symm
  exact hy ⟨x, h'.symm⟩

lemma extendPerm_comm_swap_of_not_mem [DecidableEq β] {ι : α → β}
    (hι : Function.Injective ι) (σ : Equiv.Perm α) {p q : β}
    (hp : p ∉ Set.range ι) (hq : q ∉ Set.range ι) :
    extendPerm ι hι σ * Equiv.swap p q = Equiv.swap p q * extendPerm ι hι σ := by
  apply Equiv.Perm.ext
  intro x
  simp only [Equiv.Perm.mul_apply]
  by_cases hxp : x = p
  · subst hxp
    rw [Equiv.swap_apply_left, extendPerm_apply_not_mem _ _ _ hq,
      extendPerm_apply_not_mem _ _ _ hp, Equiv.swap_apply_left]
  by_cases hxq : x = q
  · subst hxq
    rw [Equiv.swap_apply_right, extendPerm_apply_not_mem _ _ _ hp,
      extendPerm_apply_not_mem _ _ _ hq, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hxp hxq]
  by_cases hx : x ∈ Set.range ι
  · obtain ⟨a, rfl⟩ := hx
    rw [extendPerm_apply_image]
    have h1 : ι (σ a) ≠ p := fun h ↦ hp ⟨σ a, h⟩
    have h2 : ι (σ a) ≠ q := fun h ↦ hq ⟨σ a, h⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rw [extendPerm_apply_not_mem _ _ _ hx, Equiv.swap_apply_of_ne_of_ne hxp hxq]

lemma natCard_eq_add_two_of_compl_pair [Finite α] {ι : α → β}
    (hι : Function.Injective ι) {p q : β} (hpq : p ≠ q) (hcompl : (Set.range ι)ᶜ = {p, q}) :
    Nat.card β = Nat.card α + 2 := by
  have hp : p ∉ Set.range ι := by
    have : p ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  have hq : q ∉ Set.range ι := by
    have : q ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  let f : α ⊕ Bool → β := Sum.elim ι (fun b ↦ if b then p else q)
  have hbij : Function.Bijective f := by
    constructor
    · rintro (a₁ | b₁) (a₂ | b₂) h
      · exact congrArg Sum.inl (hι h)
      · cases b₂
        · exact (hq ⟨a₁, h⟩).elim
        · exact (hp ⟨a₁, h⟩).elim
      · cases b₁
        · exact (hq ⟨a₂, h.symm⟩).elim
        · exact (hp ⟨a₂, h.symm⟩).elim
      · cases b₁ <;> cases b₂
        · rfl
        · exact (hpq h.symm).elim
        · exact (hpq h).elim
        · rfl
    · intro y
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨a, rfl⟩ := hy
        exact ⟨Sum.inl a, rfl⟩
      · have hy' : y ∈ (Set.range ι)ᶜ := hy
        rw [hcompl] at hy'
        rcases hy' with rfl | rfl
        · exact ⟨Sum.inr true, rfl⟩
        · exact ⟨Sum.inr false, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]

lemma orbitCount_extendPerm_compl_pair [Finite α] {ι : α → β}
    (hι : Function.Injective ι) {p q : β} (hpq : p ≠ q) (hcompl : (Set.range ι)ᶜ = {p, q})
    (σ : Equiv.Perm α) :
    orbitCount (extendPerm ι hι σ) = orbitCount σ + 2 := by
  have hp : p ∉ Set.range ι := by
    have : p ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  have hq : q ∉ Set.range ι := by
    have : q ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  let σ' := extendPerm ι hι σ
  let f : Quotient (Equiv.Perm.SameCycle.setoid σ) ⊕ Bool →
      Quotient (Equiv.Perm.SameCycle.setoid σ') :=
    Sum.elim
      (Quotient.lift (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ') (ι x)) fun _ _ h ↦
        Quotient.sound ((sameCycle_extendPerm_iff hι).mpr h))
      (fun b ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid σ') (if b then p else q))
  have hbij : Function.Bijective f := by
    constructor
    · rintro (c₁ | b₁) (c₂ | b₂) h
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
        exact congrArg Sum.inl
          (Quotient.sound ((sameCycle_extendPerm_iff hι).mp (Quotient.exact h)))
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
        have hsc := Quotient.exact h
        cases b₂
        · exact (not_sameCycle_extendPerm_of_not_mem hι hq x₁ hsc).elim
        · exact (not_sameCycle_extendPerm_of_not_mem hι hp x₁ hsc).elim
      · obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
        have hsc := (Quotient.exact h).symm
        cases b₁
        · exact (not_sameCycle_extendPerm_of_not_mem hι hq x₂ hsc).elim
        · exact (not_sameCycle_extendPerm_of_not_mem hι hp x₂ hsc).elim
      · have hsc := Quotient.exact h
        cases b₁ <;> cases b₂
        · rfl
        · exact (hpq ((sameCycle_extendPerm_not_mem_iff hι hq).mp hsc).symm).elim
        · exact (hpq ((sameCycle_extendPerm_not_mem_iff hι hp).mp hsc)).elim
        · rfl
    · intro c
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
      · have hy' : y ∈ (Set.range ι)ᶜ := hy
        rw [hcompl] at hy'
        rcases hy' with rfl | rfl
        · exact ⟨Sum.inr true, rfl⟩
        · exact ⟨Sum.inr false, rfl⟩
  rw [orbitCount_def, orbitCount_def, ← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum,
    show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card, Fintype.card_bool]]

/-- Splicing a fixed point `q` of `φ` into the cycle of `p ≠ q` via `swap p q * φ` does not
change `SameCycle` among points other than `q`. -/
lemma sameCycle_swap_mul_fixed_iff [DecidableEq α] {φ : Equiv.Perm α} {p q a b : α}
    (hq : φ q = q) (hpq : p ≠ q) (ha : a ≠ q) (hb : b ≠ q) :
    (Equiv.swap p q * φ).SameCycle a b ↔ φ.SameCycle a b := by
  constructor
  · intro h
    rcases h.sameCycle_or_of_swap_mul with hab | ⟨h1, h2⟩
    · exact hab
    · exact (h1.resolve_right (not_sameCycle_of_apply_eq hq ha)).trans
        (h2.resolve_right (not_sameCycle_of_apply_eq hq hb)).symm
  · intro hab
    have hper : q ∈ Function.periodicPts (φ : α → α) :=
      ⟨1, Nat.one_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hq⟩
    have hpq_sc : (Equiv.swap p q * φ).SameCycle p q :=
      sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper
        (not_sameCycle_of_apply_eq hq hpq)
    exact hpq_sc.swap_mul_of_sameCycle hab

/-- Cutting a single point `p` out of its cycle via `Equiv.swap p (σ p) * σ` preserves
`SameCycle` among all points distinct from `p`. -/
lemma sameCycle_removePoint [Finite α] [DecidableEq α] {σ : Equiv.Perm α} {p x y : α}
    (hx : x ≠ p) (hy : y ≠ p) (h : σ.SameCycle x y) :
    (Equiv.swap p (σ p) * σ).SameCycle x y := by
  by_cases hfix : σ p = p
  · rw [hfix, Equiv.swap_self, ← Equiv.Perm.one_def, one_mul]
    exact h
  let σ' : Equiv.Perm α := Equiv.swap p (σ p) * σ
  have hstep : ∀ (k : ℕ) (z : α), z ≠ p → (σ ^ k) z ≠ p →
      σ'.SameCycle z ((σ ^ k) z) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro z hz hzk
      cases k with
      | zero => simpa using Equiv.Perm.SameCycle.refl σ' z
      | succ m =>
        by_cases hm : (σ ^ m) z = p
        · cases m with
          | zero =>
            simp only [pow_zero, Equiv.Perm.one_apply] at hm
            exact (hz hm).elim
          | succ r =>
            have hr : (σ ^ r) z ≠ p := by
              intro hcon
              have h1 : σ ((σ ^ r) z) = p := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ']
                exact hm
              rw [hcon] at h1
              exact hfix h1
            have hsc_r := ih r (by omega) z hz hr
            have hnext : σ' ((σ ^ r) z) = (σ ^ (r + 2)) z := by
              have h1 : σ ((σ ^ r) z) = p := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ']
                exact hm
              calc
                σ' ((σ ^ r) z) = Equiv.swap p (σ p) (σ ((σ ^ r) z)) := rfl
                _ = σ p := by rw [h1, Equiv.swap_apply_left]
                _ = σ ((σ ^ (r + 1)) z) := by rw [hm]
                _ = (σ ^ (r + 2)) z := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
            exact hsc_r.trans ⟨1, by simpa using hnext⟩
        · have hsc_m := ih m (by omega) z hz hm
          have h1 : σ ((σ ^ m) z) ≠ p := by
            rw [← Equiv.Perm.mul_apply, ← pow_succ']
            exact hzk
          have h2 : σ ((σ ^ m) z) ≠ σ p := fun heq ↦ hm (σ.injective heq)
          have hnext : σ' ((σ ^ m) z) = (σ ^ (m + 1)) z := by
            calc
              σ' ((σ ^ m) z) = Equiv.swap p (σ p) (σ ((σ ^ m) z)) := rfl
              _ = σ ((σ ^ m) z) := Equiv.swap_apply_of_ne_of_ne h1 h2
              _ = (σ ^ (m + 1)) z := by rw [← Equiv.Perm.mul_apply, ← pow_succ']
          exact hsc_m.trans ⟨1, by simpa using hnext⟩
  have hnat : ∃ k : ℕ, (σ ^ k) x = y := by
    obtain ⟨z, hz⟩ := h
    have hper : x ∈ Function.periodicPts (σ : α → α) := σ.injective.mem_periodicPts x
    let m := Function.minimalPeriod (σ : α → α) x
    have hmpos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper
    have hm : (σ ^ (m : ℤ)) x = x := by
      have h1 : (σ^[m]) x = x := Function.isPeriodicPt_minimalPeriod (σ : α → α) x
      rwa [zpow_natCast, Equiv.Perm.coe_pow]
    have hzm : ∀ (t : ℤ), (σ ^ (z + t * (m : ℤ))) x = y := by
      intro t
      have htm : (σ ^ (t * (m : ℤ))) x = x := by
        rw [mul_comm, zpow_mul]
        exact zpow_apply_eq_of_apply_eq hm t
      rw [zpow_add, Equiv.Perm.mul_apply, htm, hz]
    let k : ℤ := z + (|z| + 1) * (m : ℤ)
    have hk0 : 0 ≤ k := by
      have : (1 : ℤ) ≤ m := by omega
      nlinarith [abs_nonneg z, neg_abs_le z]
    refine ⟨k.toNat, ?_⟩
    have h1 := hzm (|z| + 1)
    have hcast : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk0
    rw [← zpow_natCast, hcast]
    exact h1
  obtain ⟨k, rfl⟩ := hnat
  exact hstep k x hx hy

/-- Adding an isolated pair `{p, q}` fixed by `ρ` and swapped by `τ` increases the number of
orbits of `⟨ρ, τ⟩` by exactly `1`. -/
lemma card_orbits_extendPerm_isolated_pair [Finite α] [DecidableEq β]
    {ι : α → β} (hι : Function.Injective ι) {p q : β} (hpq : p ≠ q)
    (hcompl : (Set.range ι)ᶜ = {p, q}) (ρ τ : Equiv.Perm α) :
    Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure
          ({extendPerm ι hι ρ, Equiv.swap p q * extendPerm ι hι τ} :
            Set (Equiv.Perm β))) β) =
      Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure ({ρ, τ} : Set (Equiv.Perm α))) α) + 1 := by
  have hp : p ∉ Set.range ι := by
    have : p ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  have hq : q ∉ Set.range ι := by
    have : q ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  let ρ' := extendPerm ι hι ρ
  let τ' := Equiv.swap p q * extendPerm ι hι τ
  let Kα := Subgroup.closure ({ρ, τ} : Set (Equiv.Perm α))
  let Kβ := Subgroup.closure ({ρ', τ'} : Set (Equiv.Perm β))
  have hτ'_img : ∀ x : α, τ' (ι x) = ι (τ x) := by
    intro x
    change Equiv.swap p q (extendPerm ι hι τ (ι x)) = ι (τ x)
    rw [extendPerm_apply_image]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hp ⟨τ x, h⟩) (fun h ↦ hq ⟨τ x, h⟩)
  have hτ'_p : τ' p = q := by
    change Equiv.swap p q (extendPerm ι hι τ p) = q
    rw [extendPerm_apply_not_mem _ _ _ hp, Equiv.swap_apply_left]
  have hτ'_q : τ' q = p := by
    change Equiv.swap p q (extendPerm ι hι τ q) = p
    rw [extendPerm_apply_not_mem _ _ _ hq, Equiv.swap_apply_right]
  have hρ'_p : ρ' p = p := extendPerm_apply_not_mem _ _ _ hp
  have hρ'_q : ρ' q = q := extendPerm_apply_not_mem _ _ _ hq
  have hKβ_act : ∀ g : Equiv.Perm β, g ∈ Kβ →
      (∃ h : Equiv.Perm α, h ∈ Kα ∧ ∀ x : α, g (ι x) = ι (h x)) ∧
        (g p = p ∨ g p = q) ∧ (g q = p ∨ g q = q) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨⟨ρ, Subgroup.subset_closure (by simp), extendPerm_apply_image ι hι ρ⟩,
          Or.inl hρ'_p, Or.inr hρ'_q⟩
      · exact ⟨⟨τ, Subgroup.subset_closure (by simp), hτ'_img⟩,
          Or.inr hτ'_p, Or.inl hτ'_q⟩
    | one =>
      exact ⟨⟨1, one_mem _, fun _ ↦ rfl⟩, Or.inl rfl, Or.inr rfl⟩
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
      obtain ⟨⟨h₁, hh₁, hact₁⟩, hp₁, hq₁⟩ := ih₁
      obtain ⟨⟨h₂, hh₂, hact₂⟩, hp₂, hq₂⟩ := ih₂
      refine ⟨⟨h₁ * h₂, mul_mem hh₁ hh₂, fun x ↦ ?_⟩, ?_, ?_⟩
      · simp only [Equiv.Perm.mul_apply, hact₂, hact₁]
      · simp only [Equiv.Perm.mul_apply]
        rcases hp₂ with h | h <;> rw [h]
        · exact hp₁
        · exact hq₁
      · simp only [Equiv.Perm.mul_apply]
        rcases hq₂ with h | h <;> rw [h]
        · exact hp₁
        · exact hq₁
    | inv g _ ih =>
      obtain ⟨⟨h, hh, hact⟩, hp₁, hq₁⟩ := ih
      refine ⟨⟨h⁻¹, inv_mem hh, fun x ↦ ?_⟩, ?_, ?_⟩
      · apply g.injective
        rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hact,
          Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      · rcases hp₁ with hgp | hgp
        · left; apply g.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hgp]
        · rcases hq₁ with hgq | hgq
          · right; apply g.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hgq]
          · exact (hpq (g.injective (hgp.trans hgq.symm))).elim
      · rcases hq₁ with hgq | hgq
        · rcases hp₁ with hgp | hgp
          · exact (hpq (g.injective (hgp.trans hgq.symm))).elim
          · left; apply g.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hgp]
        · right; apply g.injective; rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hgq]
  have hKα_lift : ∀ h : Equiv.Perm α, h ∈ Kα →
      ∃ g : Equiv.Perm β, g ∈ Kβ ∧ ∀ x : α, g (ι x) = ι (h x) := by
    intro h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨ρ', Subgroup.subset_closure (by simp), extendPerm_apply_image ι hι _⟩
      · exact ⟨τ', Subgroup.subset_closure (by simp), hτ'_img⟩
    | one =>
      exact ⟨1, one_mem _, fun _ ↦ rfl⟩
    | mul h₁ h₂ _ _ ih₁ ih₂ =>
      obtain ⟨g₁, hg₁, hact₁⟩ := ih₁
      obtain ⟨g₂, hg₂, hact₂⟩ := ih₂
      exact ⟨g₁ * g₂, mul_mem hg₁ hg₂, fun x ↦ by
        simp only [Equiv.Perm.mul_apply, hact₂, hact₁]⟩
    | inv h _ ih =>
      obtain ⟨g, hg, hact⟩ := ih
      refine ⟨g⁻¹, inv_mem hg, fun x ↦ ?_⟩
      apply g.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hact,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  let f : MulAction.orbitRel.Quotient Kα α ⊕ Unit → MulAction.orbitRel.Quotient Kβ β :=
    Sum.elim
      (Quotient.lift (fun x ↦ Quotient.mk (MulAction.orbitRel Kβ β) (ι x)) fun x y hxy ↦ by
        obtain ⟨⟨h, hh⟩, rfl⟩ := hxy
        obtain ⟨g, hg, hact⟩ := hKα_lift h hh
        exact Quotient.sound ⟨⟨g, hg⟩, hact y⟩)
      (fun _ ↦ Quotient.mk (MulAction.orbitRel Kβ β) p)
  have hbij : Function.Bijective f := by
    constructor
    · rintro (c₁ | ⟨⟩) (c₂ | ⟨⟩) h
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
        obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact h
        obtain ⟨⟨k, hk, hact⟩, _, _⟩ := hKβ_act g hg
        have hx : ι (k x₂) = ι x₁ := (hact x₂).symm.trans hgx
        exact congrArg Sum.inl (Quotient.sound ⟨⟨k, hk⟩, hι hx⟩)
      · obtain ⟨x₁, rfl⟩ := Quotient.exists_rep c₁
        obtain ⟨⟨g, hg⟩, hgp⟩ := Quotient.exact h
        obtain ⟨_, hp₁, _⟩ := hKβ_act g hg
        rcases hp₁ with hgp' | hgp'
        · exact (hp ⟨x₁, hgp.symm.trans hgp'⟩).elim
        · exact (hq ⟨x₁, hgp.symm.trans hgp'⟩).elim
      · obtain ⟨x₂, rfl⟩ := Quotient.exists_rep c₂
        obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact h.symm
        obtain ⟨_, hp₁, _⟩ := hKβ_act g hg
        rcases hp₁ with hgp' | hgp'
        · exact (hp ⟨x₂, hgx.symm.trans hgp'⟩).elim
        · exact (hq ⟨x₂, hgx.symm.trans hgp'⟩).elim
      · rfl
    · intro c
      obtain ⟨y, rfl⟩ := Quotient.exists_rep c
      by_cases hy : y ∈ Set.range ι
      · obtain ⟨x, rfl⟩ := hy
        exact ⟨Sum.inl (Quotient.mk _ x), rfl⟩
      · have hy' : y ∈ (Set.range ι)ᶜ := hy
        rw [hcompl] at hy'
        rcases hy' with rfl | rfl
        · exact ⟨Sum.inr (), rfl⟩
        · refine ⟨Sum.inr (), Quotient.sound
            ⟨⟨τ', Subgroup.subset_closure (by simp)⟩, ?_⟩⟩
          exact hτ'_q
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_sum,
    show Nat.card Unit = 1 by rw [Nat.card_eq_fintype_card, Fintype.card_unit]]

/-- Equivalence of the spherical Euler equality when adjoining an isolated pair `{p, q}` fixed by
`ρ` and swapped by `τ`. -/
lemma isSpherical_iff_isolated_pair [Finite α] [Finite β] [DecidableEq β]
    {ι : α → β} (hι : Function.Injective ι) {p q : β} (hpq : p ≠ q)
    (hcompl : (Set.range ι)ᶜ = {p, q}) (ρ τ : Equiv.Perm α) :
    (orbitCount ρ + orbitCount τ + orbitCount (ρ * τ) =
      Nat.card α +
        2 * Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({ρ, τ} : Set (Equiv.Perm α))) α)) ↔
    (orbitCount (extendPerm ι hι ρ) + orbitCount (Equiv.swap p q * extendPerm ι hι τ) +
        orbitCount (extendPerm ι hι ρ * (Equiv.swap p q * extendPerm ι hι τ)) =
      Nat.card β +
        2 * Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure
            ({extendPerm ι hι ρ, Equiv.swap p q * extendPerm ι hι τ} :
              Set (Equiv.Perm β))) β)) := by
  have hp : p ∉ Set.range ι := by
    have : p ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  have hq : q ∉ Set.range ι := by
    have : q ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp
    exact this
  have hρ := orbitCount_extendPerm_compl_pair hι hpq hcompl ρ
  have hτ_ext := orbitCount_extendPerm_compl_pair hι hpq hcompl τ
  have hnot_τ : ¬ (extendPerm ι hι τ).SameCycle p q := by
    rw [sameCycle_extendPerm_not_mem_iff hι hp]; exact hpq
  have hτ := orbitCount_swap_mul_add_one_of_not_sameCycle hnot_τ
  have hcomm := extendPerm_comm_swap_of_not_mem hι ρ hp hq
  have hprod_eq : extendPerm ι hι ρ * (Equiv.swap p q * extendPerm ι hι τ) =
      Equiv.swap p q * extendPerm ι hι (ρ * τ) := by
    rw [← mul_assoc, hcomm, mul_assoc, extendPerm_mul]
  have hρτ_ext := orbitCount_extendPerm_compl_pair hι hpq hcompl (ρ * τ)
  have hnot_ρτ : ¬ (extendPerm ι hι (ρ * τ)).SameCycle p q := by
    rw [sameCycle_extendPerm_not_mem_iff hι hp]; exact hpq
  have hρτ := orbitCount_swap_mul_add_one_of_not_sameCycle hnot_ρτ
  have hcard := natCard_eq_add_two_of_compl_pair hι hpq hcompl
  have hcomp := card_orbits_extendPerm_isolated_pair hι hpq hcompl ρ τ
  rw [hprod_eq]
  omega

end ExtendPerm

section DeleteEdge

variable {V : Type u}

/-- Canonical injection of darts from `G.deleteEdges {s(a, b)}` into `G`. -/
def deleteEdgeDartIncl {G : SimpleGraph V} (a b : V) :
    (G.deleteEdges {s(a, b)}).Dart → G.Dart :=
  fun d ↦ ⟨d.toProd, d.adj.1⟩

lemma deleteEdgeDartIncl_injective {G : SimpleGraph V} (a b : V) :
    Function.Injective (deleteEdgeDartIncl (G := G) a b) := by
  intro d₁ d₂ h
  cases d₁; cases d₂
  simp only [deleteEdgeDartIncl, Dart.mk.injEq] at h
  exact Dart.ext _ _ h

lemma compl_range_deleteEdgeDartIncl {G : SimpleGraph V} {a b : V} (hab : G.Adj a b) :
    (Set.range (deleteEdgeDartIncl (G := G) a b))ᶜ =
      {⟨(a, b), hab⟩, ⟨(b, a), hab.symm⟩} := by
  ext d
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    by_cases he : d.edge = s(a, b)
    · have h1 := Sym2.eq_iff.mp he
      rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact Dart.ext _ _ (Prod.ext h1 h2)
      · right; exact Dart.ext _ _ (Prod.ext h1 h2)
    · exfalso
      refine h ⟨⟨d.toProd, d.adj, fun hf ↦ he hf.1⟩, ?_⟩
      exact Dart.ext _ _ rfl
  · rintro (rfl | rfl) ⟨d', hd'⟩
    · have he : d'.edge = s(a, b) := by
        have h1 : d'.toProd = (a, b) := congrArg Dart.toProd hd'
        simp [Dart.edge, h1]
      exact d'.adj.2 ⟨he, d'.adj.1.ne⟩
    · have he : d'.edge = s(a, b) := by
        have h1 : d'.toProd = (b, a) := congrArg Dart.toProd hd'
        simp [Dart.edge, h1, Sym2.eq_swap]
      exact d'.adj.2 ⟨he, d'.adj.1.ne⟩

/-- Excision permutation on `G.Dart` fixing both darts of `s(a, b)`. -/
noncomputable def deleteEdgeExtRot {G : SimpleGraph V} (M : RotationMap G)
    {a b : V} (hab : G.Adj a b) : Equiv.Perm G.Dart :=
  let d_ab : G.Dart := ⟨(a, b), hab⟩
  let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  let ρ₁ : Equiv.Perm G.Dart := @Equiv.swap _ (Classical.decEq _) d_ab (M.rot d_ab) * M.rot
  @Equiv.swap _ (Classical.decEq _) d_ba (ρ₁ d_ba) * ρ₁

/-- Deleting an edge `s(a, b)` from a finite rotation map `M` produces an induced rotation map on
`G.deleteEdges {s(a, b)}` by excising the two darts `(a, b)` and `(b, a)` from their vertex cycles.
-/
noncomputable def deleteEdgeMap {G : SimpleGraph V} [Finite V] (M : RotationMap G)
    {a b : V} (hab : G.Adj a b) : RotationMap (G.deleteEdges {s(a, b)}) := by
  classical
  let ι := deleteEdgeDartIncl (G := G) a b
  have hι := deleteEdgeDartIncl_injective (G := G) a b
  let d_ab : G.Dart := ⟨(a, b), hab⟩
  let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  have hne : d_ab ≠ d_ba := fun h ↦ hab.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  let ρ₁ : Equiv.Perm G.Dart := Equiv.swap d_ab (M.rot d_ab) * M.rot
  let ρ₂ : Equiv.Perm G.Dart := Equiv.swap d_ba (ρ₁ d_ba) * ρ₁
  have hρ₁_ab : ρ₁ d_ab = d_ab := by simp [ρ₁]
  have hρ₂_ba : ρ₂ d_ba = d_ba := by simp [ρ₂]
  have hρ₂_ab : ρ₂ d_ab = d_ab := by
    change Equiv.swap d_ba (ρ₁ d_ba) (ρ₁ d_ab) = d_ab
    rw [hρ₁_ab]
    exact Equiv.swap_apply_of_ne_of_ne hne fun h ↦ hne (ρ₁.injective (hρ₁_ab.trans h))
  have hcompl := compl_range_deleteEdgeDartIncl hab
  have hmem_range : ∀ d : G.Dart, d ∈ Set.range ι ↔ d ≠ d_ab ∧ d ≠ d_ba := by
    intro d
    rw [← not_iff_not]
    have : d ∉ Set.range ι ↔ d ∈ (Set.range ι)ᶜ := Iff.rfl
    rw [this, hcompl]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have hρ₂_range : ∀ d : G.Dart, ρ₂ d ∈ Set.range ι ↔ d ∈ Set.range ι := by
    intro d
    rw [hmem_range, hmem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h1 (h ▸ hρ₂_ab), fun h ↦ h2 (h ▸ hρ₂_ba)⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ h1 (ρ₂.injective (h.trans hρ₂_ab.symm)),
        fun h ↦ h2 (ρ₂.injective (h.trans hρ₂_ba.symm))⟩
  let eι : (G.deleteEdges {s(a, b)}).Dart ≃ {d : G.Dart // d ∈ Set.range ι} :=
    Equiv.ofInjective ι hι
  let ρsub : Equiv.Perm (G.deleteEdges {s(a, b)}).Dart :=
    eι.symm.permCongr (ρ₂.subtypePerm hρ₂_range)
  have hρsub_eq : ∀ d, ι (ρsub d) = ρ₂ (ι d) := by
    intro d
    change (eι (eι.symm ⟨ρ₂ (eι d).val, (hρ₂_range _).mpr (eι d).property⟩)).val = ρ₂ (ι d)
    simp [eι]
  have hρ₁_fst : ∀ d : G.Dart, (ρ₁ d).fst = d.fst := by
    intro d
    change (Equiv.swap d_ab (M.rot d_ab) (M.rot d)).fst = d.fst
    by_cases h1 : M.rot d = d_ab
    · rw [h1, Equiv.swap_apply_left, M.fst_rot, ← h1, M.fst_rot]
    · by_cases h2 : M.rot d = M.rot d_ab
      · rw [h2, Equiv.swap_apply_right, M.rot.injective h2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, M.fst_rot]
  have hρ₂_fst : ∀ d : G.Dart, (ρ₂ d).fst = d.fst := by
    intro d
    change (Equiv.swap d_ba (ρ₁ d_ba) (ρ₁ d)).fst = d.fst
    by_cases h1 : ρ₁ d = d_ba
    · rw [h1, Equiv.swap_apply_left, hρ₁_fst, ← h1, hρ₁_fst]
    · by_cases h2 : ρ₁ d = ρ₁ d_ba
      · rw [h2, Equiv.swap_apply_right, ρ₁.injective h2]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hρ₁_fst]
  have hρsub_ext : extendPerm ι hι ρsub = ρ₂ := by
    apply Equiv.Perm.ext
    intro d
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hd
      rw [extendPerm_apply_image, hρsub_eq]
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ι)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · exact hρ₂_ab.symm
      · exact hρ₂_ba.symm
  refine
    { rot := ρsub
      fst_rot := fun d ↦ by
        have := hρ₂_fst (ι d)
        rw [← hρsub_eq d] at this
        exact this
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
        rw [← sameCycle_extendPerm_iff hι, hρsub_ext]
        have h1 : M.rot.SameCycle (ι d₁) (ι d₂) := M.sameCycle_rot hfst
        have hd₁_ne := (hmem_range (ι d₁)).mp ⟨d₁, rfl⟩
        have hd₂_ne := (hmem_range (ι d₂)).mp ⟨d₂, rfl⟩
        have h2 : ρ₁.SameCycle (ι d₁) (ι d₂) :=
          sameCycle_removePoint hd₁_ne.1 hd₂_ne.1 h1
        exact sameCycle_removePoint hd₁_ne.2 hd₂_ne.2 h2 }

lemma extendPerm_deleteEdgeMap_rot {G : SimpleGraph V} [Finite V] [DecidableEq V]
    (M : RotationMap G) {a b : V} (hab : G.Adj a b) :
    let d_ab : G.Dart := ⟨(a, b), hab⟩
    let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
    let ρ₁ := Equiv.swap d_ab (M.rot d_ab) * M.rot
    extendPerm (deleteEdgeDartIncl (G := G) a b) (deleteEdgeDartIncl_injective a b)
      (deleteEdgeMap M hab).rot = Equiv.swap d_ba (ρ₁ d_ba) * ρ₁ := by
  let ι := deleteEdgeDartIncl (G := G) a b
  have hι := deleteEdgeDartIncl_injective (G := G) a b
  let d_ab : G.Dart := ⟨(a, b), hab⟩
  let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  let ρ₁ : Equiv.Perm G.Dart := Equiv.swap d_ab (M.rot d_ab) * M.rot
  let ρ₂ : Equiv.Perm G.Dart := Equiv.swap d_ba (ρ₁ d_ba) * ρ₁
  have hne : d_ab ≠ d_ba := fun h ↦ hab.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hρ₁_ab : ρ₁ d_ab = d_ab := by simp [ρ₁]
  have hρ₂_ba : ρ₂ d_ba = d_ba := by simp [ρ₂]
  have hρ₂_ab : ρ₂ d_ab = d_ab := by
    change Equiv.swap d_ba (ρ₁ d_ba) (ρ₁ d_ab) = d_ab
    rw [hρ₁_ab]
    exact Equiv.swap_apply_of_ne_of_ne hne fun h ↦ hne (ρ₁.injective (hρ₁_ab.trans h))
  have hcompl := compl_range_deleteEdgeDartIncl hab
  apply Equiv.Perm.ext
  intro d
  by_cases hd : d ∈ Set.range ι
  · obtain ⟨x, rfl⟩ := hd
    rw [extendPerm_apply_image]
    dsimp only [deleteEdgeMap]
    simp only [Equiv.permCongr_apply, Equiv.symm_symm]
    have hsub : ∀ y : Set.range (deleteEdgeDartIncl (G := G) a b),
        deleteEdgeDartIncl (G := G) a b
          ((Equiv.ofInjective (deleteEdgeDartIncl (G := G) a b)
            (deleteEdgeDartIncl_injective (G := G) a b)).symm y) = y.val := fun y ↦
      congrArg Subtype.val ((Equiv.ofInjective _ _).apply_symm_apply y)
    rw [hsub]
    dsimp only [Equiv.Perm.subtypePerm_apply]
    convert rfl
    rfl
  · rw [extendPerm_apply_not_mem _ _ _ hd]
    have hd' : d ∈ (Set.range ι)ᶜ := hd
    rw [hcompl] at hd'
    rcases hd' with rfl | rfl
    · exact hρ₂_ab.symm
    · exact hρ₂_ba.symm

lemma deleteEdgeMap_rot_of_fst_ne {G : SimpleGraph V} [Finite V] (M : RotationMap G)
    {a b : V} (hab : G.Adj a b) (d : (G.deleteEdges {s(a, b)}).Dart)
    (ha : d.fst ≠ a) (hb : d.fst ≠ b) :
    deleteEdgeDartIncl a b ((deleteEdgeMap M hab).rot d) =
      M.rot (deleteEdgeDartIncl a b d) := by
  classical
  have hext := extendPerm_deleteEdgeMap_rot M hab
  have h1 := Equiv.Perm.ext_iff.mp hext (deleteEdgeDartIncl a b d)
  rw [extendPerm_apply_image] at h1
  rw [h1]
  let d_ab : G.Dart := ⟨(a, b), hab⟩
  let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  let x : G.Dart := deleteEdgeDartIncl a b d
  have hxfst : x.fst = d.fst := rfl
  have hne1 : M.rot x ≠ d_ab := fun h ↦ ha (by rw [← hxfst, ← M.fst_rot x, h])
  have hne2 : M.rot x ≠ M.rot d_ab := fun h ↦
    ha (by rw [← hxfst, ← M.fst_rot x, h, M.fst_rot])
  have hρ₁x : (Equiv.swap d_ab (M.rot d_ab) * M.rot) x = M.rot x := by
    simp only [Equiv.Perm.mul_apply]
    exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
  have hne3 : M.rot x ≠ d_ba := fun h ↦ hb (by rw [← hxfst, ← M.fst_rot x, h])
  have hne4 : M.rot x ≠ (Equiv.swap d_ab (M.rot d_ab) * M.rot) d_ba := by
    intro h
    have hfst : (M.rot x).fst = ((Equiv.swap d_ab (M.rot d_ab) * M.rot) d_ba).fst :=
      congrArg (fun d' : G.Dart ↦ d'.fst) h
    rw [M.fst_rot, hxfst] at hfst
    have hba_ne1 : M.rot d_ba ≠ d_ab := fun h' ↦ by
      have hf := congrArg (fun d' : G.Dart ↦ d'.fst) h'
      rw [M.fst_rot] at hf
      exact hab.ne.symm hf
    have hba_ne2 : M.rot d_ba ≠ M.rot d_ab := fun h' ↦ by
      have hf := congrArg (fun d' : G.Dart ↦ d'.fst) h'
      rw [M.fst_rot, M.fst_rot] at hf
      exact hab.ne.symm hf
    have hρ₁ba : (Equiv.swap d_ab (M.rot d_ab) * M.rot) d_ba = M.rot d_ba := by
      simp only [Equiv.Perm.mul_apply]
      exact Equiv.swap_apply_of_ne_of_ne hba_ne1 hba_ne2
    rw [hρ₁ba, M.fst_rot] at hfst
    exact hb hfst
  change Equiv.swap d_ba ((Equiv.swap d_ab (M.rot d_ab) * M.rot) d_ba)
    ((Equiv.swap d_ab (M.rot d_ab) * M.rot) x) = M.rot x
  rw [hρ₁x]
  exact Equiv.swap_apply_of_ne_of_ne hne3 hne4

/-- **Sphericity is preserved under edge deletion.** Deleting any edge from a finite spherical
rotation map yields a spherical rotation map. -/
theorem RotationMap.IsSpherical.deleteEdge {G : SimpleGraph V} [Finite V]
    {M : RotationMap G} (hM : M.IsSpherical) {a b : V} (hab : G.Adj a b) :
    (deleteEdgeMap M hab).IsSpherical := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite (G.deleteEdges {s(a, b)}).Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  let ι := deleteEdgeDartIncl (G := G) a b
  have hι := deleteEdgeDartIncl_injective (G := G) a b
  let d_ab : G.Dart := ⟨(a, b), hab⟩
  let d_ba : G.Dart := ⟨(b, a), hab.symm⟩
  have hne : d_ab ≠ d_ba := fun h ↦ hab.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
  have hcompl := compl_range_deleteEdgeDartIncl hab
  let ρ₁ := Equiv.swap d_ab (M.rot d_ab) * M.rot
  let ρ₂ := Equiv.swap d_ba (ρ₁ d_ba) * ρ₁
  let τ := paDartSymm G
  have hM' : orbitCount M.rot + orbitCount τ + orbitCount (τ * M.rot) =
      Nat.card G.Dart +
        2 * Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({M.rot, τ} : Set (Equiv.Perm G.Dart))) G.Dart) := by
    have hcomm : orbitCount (τ * M.rot) = orbitCount M.facePerm := orbitCount_mul_comm τ M.rot
    rw [hcomm]
    exact hM
  have h1 := orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq
    (a := d_ab) (b := M.rot d_ab) ⟨1, rfl⟩ hM'
  have h2 := orbitCount_swap_mul_add_orbitCount_add_orbitCount_mul_swap_mul_eq
    (a := d_ba) (b := ρ₁ d_ba) ⟨1, rfl⟩ h1
  have hτ_eq : τ =
      Equiv.swap d_ab d_ba * extendPerm ι hι (paDartSymm (G.deleteEdges {s(a, b)})) := by
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hd
      rw [extendPerm_apply_image]
      have hx1 : ι (paDartSymm (G.deleteEdges {s(a, b)}) x) ≠ d_ab := fun h ↦ by
        have hmem : d_ab ∈ Set.range ι := ⟨_, h⟩
        have hnot : d_ab ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ab]
        exact hnot hmem
      have hx2 : ι (paDartSymm (G.deleteEdges {s(a, b)}) x) ≠ d_ba := fun h ↦ by
        have hmem : d_ba ∈ Set.range ι := ⟨_, h⟩
        have hnot : d_ba ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ba]
        exact hnot hmem
      rw [Equiv.swap_apply_of_ne_of_ne hx1 hx2]
      rfl
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ι)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · rw [Equiv.swap_apply_left]; rfl
      · rw [Equiv.swap_apply_right]; rfl
  have hρ_eq : ρ₂ = extendPerm ι hι (deleteEdgeMap M hab).rot :=
    (extendPerm_deleteEdgeMap_rot M hab).symm
  have h2' : orbitCount ρ₂ + orbitCount τ + orbitCount (ρ₂ * τ) =
      Nat.card G.Dart +
        2 * Nat.card (MulAction.orbitRel.Quotient
          (Subgroup.closure ({ρ₂, τ} : Set (Equiv.Perm G.Dart))) G.Dart) := by
    rw [orbitCount_mul_comm ρ₂ τ]
    exact h2
  rw [hρ_eq, hτ_eq] at h2'
  exact (isSpherical_iff_isolated_pair hι hne hcompl (deleteEdgeMap M hab).rot
    (paDartSymm (G.deleteEdges {s(a, b)}))).mpr h2'

/-- Any spanning subgraph `H ≤ G` of a finite graph carrying a spherical rotation map `M` carries
a spherical rotation map `M_H` that agrees with `M` at every vertex whose incident edges are all
retained in `H`. -/
theorem RotationMap.IsSpherical.exists_submap_of_le {G H : SimpleGraph V} [Finite V]
    {M : RotationMap G} (hM : M.IsSpherical) (hle : H ≤ G) :
    ∃ M_H : RotationMap H, M_H.IsSpherical ∧
      ∀ (d : H.Dart), (∀ w : V, G.Adj d.fst w → H.Adj d.fst w) →
        (M_H.rot d).snd = (M.rot ⟨d.toProd, hle d.adj⟩).snd := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices ∀ (n : ℕ) (G : SimpleGraph V) (M : RotationMap G),
      M.IsSpherical → (hle' : H ≤ G) → (G.edgeSet \ H.edgeSet).ncard = n →
      ∃ M_H : RotationMap H, M_H.IsSpherical ∧
        ∀ (d : H.Dart), (∀ w : V, G.Adj d.fst w → H.Adj d.fst w) →
          (M_H.rot d).snd = (M.rot ⟨d.toProd, hle' d.adj⟩).snd by
    exact this (G.edgeSet \ H.edgeSet).ncard G M hM hle rfl
  intro n
  induction n with
  | zero =>
    intro G M hM hle h0
    have hdiff : G.edgeSet \ H.edgeSet = ∅ :=
      (Set.ncard_eq_zero (s := G.edgeSet \ H.edgeSet) (Set.toFinite _)).mp h0
    have hEq : H = G := by
      apply le_antisymm hle
      intro u v huv
      by_contra hn
      have : s(u, v) ∈ G.edgeSet \ H.edgeSet := ⟨huv, hn⟩
      rw [hdiff] at this
      exact this
    subst hEq
    exact ⟨M, hM, fun _ _ ↦ rfl⟩
  | succ k ih =>
    intro G M hM hle hcard
    have hne : (G.edgeSet \ H.edgeSet).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Set.ncard_empty] at hcard
      omega
    obtain ⟨e, heG, heH⟩ := hne
    induction e using Sym2.ind with | _ a b =>
    have hab : G.Adj a b := G.mem_edgeSet.mp heG
    let G' := G.deleteEdges {s(a, b)}
    have hle' : H ≤ G' := by
      intro u v huv
      refine ⟨hle huv, ?_⟩
      intro heq
      have hmem : s(u, v) ∈ H.edgeSet := huv
      have hEq : s(u, v) = s(a, b) := Set.mem_singleton_iff.mp heq.1
      rw [hEq] at hmem
      exact heH hmem
    have hdiff_eq : G'.edgeSet \ H.edgeSet = (G.edgeSet \ H.edgeSet) \ {s(a, b)} := by
      ext e'
      simp [G', edgeSet_deleteEdges]
      tauto
    have hcard' : (G'.edgeSet \ H.edgeSet).ncard = k := by
      have hmem_ab : s(a, b) ∈ G.edgeSet \ H.edgeSet := ⟨heG, heH⟩
      rw [hdiff_eq, Set.ncard_sdiff_singleton_of_mem hmem_ab, hcard]
      omega
    obtain ⟨M_H, hMH, hrot⟩ := ih G' (deleteEdgeMap M hab) (hM.deleteEdge hab) hle' hcard'
    refine ⟨M_H, hMH, fun d hall ↦ ?_⟩
    have ha : d.fst ≠ a := by
      rintro rfl
      exact heH (hall b hab)
    have hb : d.fst ≠ b := by
      rintro rfl
      exact heH (hall a hab.symm).symm
    have h1 := hrot d (fun w hw ↦ hall w hw.1)
    have h2 := deleteEdgeMap_rot_of_fst_ne M hab ⟨d.toProd, hle' d.adj⟩ ha hb
    have h3 : ((deleteEdgeMap M hab).rot ⟨d.toProd, hle' d.adj⟩).snd =
        (M.rot ⟨d.toProd, hle d.adj⟩).snd := congrArg (fun d' : G.Dart ↦ d'.snd) h2
    exact h1.trans h3

end DeleteEdge

section AddFaceEdge

variable {V : Type u}

/-- Adjoin a single edge `s(a, b)` to a simple graph `G`. -/
def paAddEdge (G : SimpleGraph V) (a b : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromEdgeSet {s(a, b)}

lemma paAddEdge_adj_iff {G : SimpleGraph V} {a b x y : V} (hab : a ≠ b) :
    (paAddEdge G a b).Adj x y ↔ G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  simp only [paAddEdge, sup_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  constructor
  · rintro (h | ⟨(⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩

/-- Canonical injection of darts from `G` into `paAddEdge G a b`. -/
def addEdgeDartIncl {G : SimpleGraph V} (a b : V) : G.Dart → (paAddEdge G a b).Dart :=
  fun d ↦ ⟨d.toProd, Or.inl d.adj⟩

lemma addEdgeDartIncl_injective {G : SimpleGraph V} (a b : V) :
    Function.Injective (addEdgeDartIncl (G := G) a b) :=
  fun _ _ h ↦ Dart.ext _ _ (congrArg (fun d : (paAddEdge G a b).Dart ↦ d.toProd) h)

lemma compl_range_addEdgeDartIncl {G : SimpleGraph V} {a b : V} (hab_ne : a ≠ b)
    (hab_nadj : ¬ G.Adj a b) :
    (Set.range (addEdgeDartIncl (G := G) a b))ᶜ =
      {⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩,
       ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩} := by
  ext d
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    rcases (paAddEdge_adj_iff hab_ne).mp d.adj with hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (h ⟨⟨d.toProd, hadj⟩, Dart.ext _ _ rfl⟩).elim
    · left; exact Dart.ext _ _ (Prod.ext h1 h2)
    · right; exact Dart.ext _ _ (Prod.ext h1 h2)
  · rintro (rfl | rfl) ⟨d', hd'⟩
    · have h1 : d'.toProd = (a, b) := congrArg Dart.toProd hd'
      have hadj : G.Adj a b := by
        have := d'.adj
        rwa [show d'.fst = a from congrArg Prod.fst h1,
          show d'.snd = b from congrArg Prod.snd h1] at this
      exact hab_nadj hadj
    · have h1 : d'.toProd = (b, a) := congrArg Dart.toProd hd'
      have hadj : G.Adj b a := by
        have := d'.adj
        rwa [show d'.fst = b from congrArg Prod.fst h1,
          show d'.snd = a from congrArg Prod.snd h1] at this
      exact hab_nadj hadj.symm

/-- Four-point transposition identity for facial edge addition. -/
private lemma four_swap_addEdge_identity {α : Type*} [DecidableEq α] {x₁ x₂ y₁ y₂ : α}
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ y₁) (h14 : x₁ ≠ y₂)
    (h23 : x₂ ≠ y₁) (h24 : x₂ ≠ y₂) (h34 : y₁ ≠ y₂) :
    Equiv.swap x₂ y₂ * Equiv.swap x₁ y₁ * Equiv.swap y₁ y₂ =
      Equiv.swap x₁ y₂ * Equiv.swap x₂ y₁ * Equiv.swap x₁ x₂ := by
  apply Equiv.Perm.ext
  intro z
  simp only [Equiv.Perm.mul_apply]
  by_cases hz1 : z = x₁
  · subst hz1
    rw [Equiv.swap_apply_of_ne_of_ne h13 h14, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne h23.symm h34, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h13.symm h34]
  by_cases hz2 : z = x₂
  · subst hz2
    rw [Equiv.swap_apply_of_ne_of_ne h23 h24, Equiv.swap_apply_of_ne_of_ne h12.symm h23,
      Equiv.swap_apply_left, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12 h13,
      Equiv.swap_apply_left]
  by_cases hz3 : z = y₁
  · subst hz3
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h14.symm h34.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h12.symm h24]
  by_cases hz4 : z = y₂
  · subst hz4
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h12 h14, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm,
      Equiv.swap_apply_of_ne_of_ne h24.symm h34.symm, Equiv.swap_apply_right]
  rw [Equiv.swap_apply_of_ne_of_ne hz3 hz4, Equiv.swap_apply_of_ne_of_ne hz1 hz3,
    Equiv.swap_apply_of_ne_of_ne hz2 hz4, Equiv.swap_apply_of_ne_of_ne hz1 hz2,
    Equiv.swap_apply_of_ne_of_ne hz2 hz3, Equiv.swap_apply_of_ne_of_ne hz1 hz4]

/-- Insert a new non-edge `s(a, b)` into a rotation map `M` immediately before dart `u₁` at `a`
and immediately before dart `u₂` at `b`. -/
noncomputable def addFaceEdgeMap {G : SimpleGraph V} (M : RotationMap G)
    {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b)
    (u₁ u₂ : G.Dart) (hu₁ : u₁.fst = a) (hu₂ : u₂.fst = b) :
    RotationMap (paAddEdge G a b) := by
  classical
  let ι := addEdgeDartIncl (G := G) a b
  have hι := addEdgeDartIncl_injective (G := G) a b
  let d_ab : (paAddEdge G a b).Dart :=
    ⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let d_ba : (paAddEdge G a b).Dart :=
    ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hcompl := compl_range_addEdgeDartIncl hab_ne hab_nadj
  have hdab_not : d_ab ∉ Set.range ι := by
    have : d_ab ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ab]
    exact this
  have hdba_not : d_ba ∉ Set.range ι := by
    have : d_ba ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ba]
    exact this
  let ρ₁ := extendPerm ι hι M.rot
  let ρ' := Equiv.swap (ι u₁) d_ab * ρ₁
  let ρ₂ := Equiv.swap (ι u₂) d_ba * ρ'
  have hρ₁_fst : ∀ d : (paAddEdge G a b).Dart, (ρ₁ d).fst = d.fst := by
    intro d
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hd
      rw [extendPerm_apply_image]
      exact M.fst_rot w
    · rw [extendPerm_apply_not_mem _ _ _ hd]
  have hswap_fst : ∀ (x y z : (paAddEdge G a b).Dart), x.fst = y.fst →
      (Equiv.swap x y z).fst = z.fst := by
    intro x y z hxy
    by_cases h1 : z = x
    · subst h1; rw [Equiv.swap_apply_left]; exact hxy.symm
    by_cases h2 : z = y
    · subst h2; rw [Equiv.swap_apply_right]; exact hxy
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hρ'_sc_ab : ρ'.SameCycle (ι u₁) d_ab := by
    have hper : d_ab ∈ Function.periodicPts (ρ₁ : (paAddEdge G a b).Dart → _) :=
      ⟨1, Nat.one_pos, by
        simpa [Function.IsPeriodicPt, Function.IsFixedPt] using
          extendPerm_apply_not_mem ι hι M.rot hdab_not⟩
    exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper
      (not_sameCycle_extendPerm_of_not_mem hι hdab_not u₁)
  have hρ'_ba : ρ' d_ba = d_ba := by
    change Equiv.swap (ι u₁) d_ab (ρ₁ d_ba) = d_ba
    rw [extendPerm_apply_not_mem _ _ _ hdba_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdba_not ⟨u₁, h.symm⟩)
      (fun h ↦ hab_ne.symm (congrArg (fun d : (paAddEdge G a b).Dart ↦ d.fst) h))
  have hρ₂_sc_ba : ρ₂.SameCycle (ι u₂) d_ba := by
    have hper : d_ba ∈ Function.periodicPts (ρ' : (paAddEdge G a b).Dart → _) :=
      ⟨1, Nat.one_pos, by simpa [Function.IsPeriodicPt, Function.IsFixedPt] using hρ'_ba⟩
    exact sameCycle_swap_mul_of_mem_periodicPts_of_not_sameCycle hper
      (not_sameCycle_of_apply_eq hρ'_ba (fun h ↦ hdba_not ⟨u₂, h⟩))
  have hρ₁_to_ρ₂ : ∀ x y, ρ₁.SameCycle x y → ρ₂.SameCycle x y := fun x y h ↦
    hρ₂_sc_ba.swap_mul_of_sameCycle (hρ'_sc_ab.swap_mul_of_sameCycle h)
  refine
    { rot := ρ₂
      fst_rot := fun d ↦ by
        change (Equiv.swap (ι u₂) d_ba (Equiv.swap (ι u₁) d_ab (ρ₁ d))).fst = d.fst
        rw [hswap_fst _ _ _ hu₂, hswap_fst _ _ _ hu₁, hρ₁_fst]
      sameCycle_rot := fun {d₁ d₂} hfst ↦ by
        have hrep : ∀ d : (paAddEdge G a b).Dart,
            ∃ w : G.Dart, w.fst = d.fst ∧ ρ₂.SameCycle d (ι w) := by
          intro d
          by_cases hd : d ∈ Set.range ι
          · obtain ⟨w, rfl⟩ := hd
            exact ⟨w, rfl, Equiv.Perm.SameCycle.refl _ _⟩
          · have hd' : d ∈ (Set.range ι)ᶜ := hd
            rw [hcompl] at hd'
            rcases hd' with rfl | rfl
            · exact ⟨u₁, hu₁, (hρ₂_sc_ba.swap_mul_of_sameCycle hρ'_sc_ab).symm⟩
            · exact ⟨u₂, hu₂, hρ₂_sc_ba.symm⟩
        obtain ⟨w₁, hw₁, hsc₁⟩ := hrep d₁
        obtain ⟨w₂, hw₂, hsc₂⟩ := hrep d₂
        have hw12 : M.rot.SameCycle w₁ w₂ :=
          M.sameCycle_rot (hw₁.trans (hfst.trans hw₂.symm))
        exact (hsc₁.trans (hρ₁_to_ρ₂ _ _ ((sameCycle_extendPerm_iff hι).mpr hw12))).trans
          hsc₂.symm }

lemma addFaceEdgeMap_rot_eq {G : SimpleGraph V} [DecidableEq V] (M : RotationMap G)
    {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b)
    (u₁ u₂ : G.Dart) (hu₁ : u₁.fst = a) (hu₂ : u₂.fst = b) :
    let ι := addEdgeDartIncl (G := G) a b
    let hι := addEdgeDartIncl_injective (G := G) a b
    let d_ab : (paAddEdge G a b).Dart :=
      ⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    let d_ba : (paAddEdge G a b).Dart :=
      ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).rot =
      Equiv.swap (ι u₂) d_ba * Equiv.swap (ι u₁) d_ab * extendPerm ι hι M.rot := by
  dsimp only [addFaceEdgeMap]
  convert (mul_assoc _ _ _).symm

lemma addFaceEdgeMap_facePerm_eq {G : SimpleGraph V} [DecidableEq V] (M : RotationMap G)
    {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b)
    (u₁ u₂ : G.Dart) (hu₁ : u₁.fst = a) (hu₂ : u₂.fst = b) :
    let ι := addEdgeDartIncl (G := G) a b
    let hι := addEdgeDartIncl_injective (G := G) a b
    let d_ab : (paAddEdge G a b).Dart :=
      ⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    let d_ba : (paAddEdge G a b).Dart :=
      ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).facePerm =
      Equiv.swap (ι u₁) d_ba * Equiv.swap (ι u₂) d_ab * Equiv.swap (ι u₁) (ι u₂) *
        extendPerm ι hι M.facePerm := by
  let ι := addEdgeDartIncl (G := G) a b
  have hι := addEdgeDartIncl_injective (G := G) a b
  let d_ab : (paAddEdge G a b).Dart :=
    ⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let d_ba : (paAddEdge G a b).Dart :=
    ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hcompl := compl_range_addEdgeDartIncl hab_ne hab_nadj
  have hdab_not : d_ab ∉ Set.range ι := by
    have : d_ab ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ab]
    exact this
  have hdba_not : d_ba ∉ Set.range ι := by
    have : d_ba ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ba]
    exact this
  have hτ : paDartSymm (paAddEdge G a b) =
      Equiv.swap d_ab d_ba * extendPerm ι hι (paDartSymm G) := by
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hd
      rw [extendPerm_apply_image]
      rw [Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdab_not ⟨G.paDartSymm w, h⟩)
        (fun h ↦ hdba_not ⟨G.paDartSymm w, h⟩)]
      rfl
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ι)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · rw [Equiv.swap_apply_left]; rfl
      · rw [Equiv.swap_apply_right]; rfl
  have hrot := addFaceEdgeMap_rot_eq M hab_ne hab_nadj u₁ u₂ hu₁ hu₂
  have h12 : ι u₁ ≠ ι u₂ := fun h ↦
    hab_ne (hu₁.symm.trans ((congrArg (fun d ↦ d.fst) h).trans hu₂))
  have h13 : ι u₁ ≠ d_ab := fun h ↦ hdab_not ⟨u₁, h⟩
  have h14 : ι u₁ ≠ d_ba := fun h ↦ hdba_not ⟨u₁, h⟩
  have h23 : ι u₂ ≠ d_ab := fun h ↦ hdab_not ⟨u₂, h⟩
  have h24 : ι u₂ ≠ d_ba := fun h ↦ hdba_not ⟨u₂, h⟩
  have h34 : d_ab ≠ d_ba := fun h ↦
    hab_ne (congrArg (fun d : (paAddEdge G a b).Dart ↦ d.fst) h)
  change (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).rot *
      paDartSymm (paAddEdge G a b) = _
  rw [hrot, hτ, mul_assoc, ← mul_assoc (extendPerm ι hι M.rot),
    extendPerm_comm_swap_of_not_mem hι M.rot hdab_not hdba_not,
    mul_assoc (Equiv.swap d_ab d_ba), extendPerm_mul,
    ← mul_assoc (Equiv.swap (ι u₂) d_ba * Equiv.swap (ι u₁) d_ab),
    four_swap_addEdge_identity h12 h13 h14 h23 h24 h34]
  rfl

/-- **Sphericity is preserved when adding an edge across a face of a connected spherical map.** -/
theorem RotationMap.IsSpherical.addFaceEdge {G : SimpleGraph V} [Finite V]
    {M : RotationMap G} (hconn : G.Connected) (hM : M.IsSpherical)
    {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b)
    (u₁ u₂ : G.Dart) (hu₁ : u₁.fst = a) (hu₂ : u₂.fst = b)
    (hface : M.facePerm.SameCycle u₁ u₂) :
    (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).IsSpherical := by
  classical
  let _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Finite (paAddEdge G a b).Dart :=
    Finite.of_injective Dart.toProd Dart.toProd_injective
  let ι := addEdgeDartIncl (G := G) a b
  have hι := addEdgeDartIncl_injective (G := G) a b
  let d_ab : (paAddEdge G a b).Dart :=
    ⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let d_ba : (paAddEdge G a b).Dart :=
    ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hne : d_ab ≠ d_ba := fun h ↦
    hab_ne (congrArg (fun d : (paAddEdge G a b).Dart ↦ d.fst) h)
  have hcompl := compl_range_addEdgeDartIncl hab_ne hab_nadj
  have hdab_not : d_ab ∉ Set.range ι := by
    have : d_ab ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ab]
    exact this
  have hdba_not : d_ba ∉ Set.range ι := by
    have : d_ba ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ba]
    exact this
  have hconn2 : (paAddEdge G a b).Connected :=
    Connected.mono (fun _ _ h ↦ Or.inl h) hconn
  let _ : Nonempty G.Dart := ⟨u₁⟩
  let _ : Nonempty (paAddEdge G a b).Dart := ⟨d_ab⟩
  rw [RotationMap.isSpherical_iff_of_connected _ hconn] at hM
  rw [RotationMap.isSpherical_iff_of_connected _ hconn2]
  have hcard := natCard_eq_add_two_of_compl_pair hι hne hcompl
  -- 1. orbitCount of rot is unchanged
  let ρ₁ := extendPerm ι hι M.rot
  let ρ' := Equiv.swap (ι u₁) d_ab * ρ₁
  have hρ₁_c := orbitCount_extendPerm_compl_pair hι hne hcompl M.rot
  have hρ'_c : orbitCount ρ' + 1 = orbitCount ρ₁ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_extendPerm_of_not_mem hι hdab_not u₁)
  have hρ'_ba : ρ' d_ba = d_ba := by
    change Equiv.swap (ι u₁) d_ab (ρ₁ d_ba) = d_ba
    rw [extendPerm_apply_not_mem _ _ _ hdba_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdba_not ⟨u₁, h.symm⟩) hne.symm
  have hρ₂_c : orbitCount (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).rot + 1 =
      orbitCount ρ' := by
    have hrot_eq := addFaceEdgeMap_rot_eq M hab_ne hab_nadj u₁ u₂ hu₁ hu₂
    rw [hrot_eq, mul_assoc]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_of_apply_eq hρ'_ba fun h ↦ hdba_not ⟨u₂, h⟩)
  -- 2. orbitCount of paDartSymm increases by 1
  have hτ_eq : paDartSymm (paAddEdge G a b) =
      Equiv.swap d_ab d_ba * extendPerm ι hι (paDartSymm G) := by
    apply Equiv.Perm.ext
    intro d
    simp only [Equiv.Perm.mul_apply]
    by_cases hd : d ∈ Set.range ι
    · obtain ⟨w, rfl⟩ := hd
      rw [extendPerm_apply_image, Equiv.swap_apply_of_ne_of_ne
        (fun h ↦ hdab_not ⟨G.paDartSymm w, h⟩)
        (fun h ↦ hdba_not ⟨G.paDartSymm w, h⟩)]
      rfl
    · rw [extendPerm_apply_not_mem _ _ _ hd]
      have hd' : d ∈ (Set.range ι)ᶜ := hd
      rw [hcompl] at hd'
      rcases hd' with rfl | rfl
      · rw [Equiv.swap_apply_left]; rfl
      · rw [Equiv.swap_apply_right]; rfl
  have hτ_ext := orbitCount_extendPerm_compl_pair hι hne hcompl (paDartSymm G)
  have hτ_not : ¬ (extendPerm ι hι (paDartSymm G)).SameCycle d_ab d_ba := by
    rw [sameCycle_extendPerm_not_mem_iff hι hdab_not]; exact hne
  have hτ_c : orbitCount (paDartSymm (paAddEdge G a b)) + 1 =
      orbitCount (extendPerm ι hι (paDartSymm G)) := by
    rw [hτ_eq]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle hτ_not
  -- 3. orbitCount of facePerm increases by 1
  let φ₁ := extendPerm ι hι M.facePerm
  let φ₂ := Equiv.swap (ι u₁) (ι u₂) * φ₁
  let φ₃ := Equiv.swap (ι u₂) d_ab * φ₂
  have hφ₁_c := orbitCount_extendPerm_compl_pair hι hne hcompl M.facePerm
  have hu12 : ι u₁ ≠ ι u₂ := fun h ↦
    hab_ne (hu₁.symm.trans ((congrArg (fun d ↦ d.fst) h).trans hu₂))
  have hφ₂_c : orbitCount φ₂ = orbitCount φ₁ + 1 :=
    orbitCount_swap_mul_of_sameCycle hu12 ((sameCycle_extendPerm_iff hι).mpr hface)
  have hφ₂_ab : φ₂ d_ab = d_ab := by
    change Equiv.swap (ι u₁) (ι u₂) (φ₁ d_ab) = d_ab
    rw [extendPerm_apply_not_mem _ _ _ hdab_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdab_not ⟨u₁, h.symm⟩)
      (fun h ↦ hdab_not ⟨u₂, h.symm⟩)
  have hφ₂_ba : φ₂ d_ba = d_ba := by
    change Equiv.swap (ι u₁) (ι u₂) (φ₁ d_ba) = d_ba
    rw [extendPerm_apply_not_mem _ _ _ hdba_not]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdba_not ⟨u₁, h.symm⟩)
      (fun h ↦ hdba_not ⟨u₂, h.symm⟩)
  have hφ₃_c : orbitCount φ₃ + 1 = orbitCount φ₂ :=
    orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_of_apply_eq hφ₂_ab fun h ↦ hdab_not ⟨u₂, h⟩)
  have hφ₃_ba : φ₃ d_ba = d_ba := by
    change Equiv.swap (ι u₂) d_ab (φ₂ d_ba) = d_ba
    rw [hφ₂_ba]
    exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hdba_not ⟨u₂, h.symm⟩) hne.symm
  have hφ₄_c : orbitCount (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).facePerm + 1 =
      orbitCount φ₃ := by
    have hfeq := addFaceEdgeMap_facePerm_eq M hab_ne hab_nadj u₁ u₂ hu₁ hu₂
    rw [hfeq, mul_assoc, mul_assoc]
    exact orbitCount_swap_mul_add_one_of_not_sameCycle
      (not_sameCycle_of_apply_eq hφ₃_ba fun h ↦ hdba_not ⟨u₁, h⟩)
  dsimp only [ι, ρ₁, ρ', φ₁, φ₂, φ₃] at *
  omega

/-- Adding an edge across the face of `u₁` and `u₂` leaves every other face cycle pointwise
unchanged. -/
lemma addFaceEdgeMap_sameCycle_of_not_sameCycle {G : SimpleGraph V} (M : RotationMap G)
    {a b : V} (hab_ne : a ≠ b) (hab_nadj : ¬ G.Adj a b)
    (u₁ u₂ : G.Dart) (hu₁ : u₁.fst = a) (hu₂ : u₂.fst = b)
    (hface : M.facePerm.SameCycle u₁ u₂) {w₁ w₂ : G.Dart}
    (hnot : ¬ M.facePerm.SameCycle w₁ u₁) (hw : M.facePerm.SameCycle w₁ w₂) :
    (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).facePerm.SameCycle
      (addEdgeDartIncl a b w₁) (addEdgeDartIncl a b w₂) := by
  classical
  let ι := addEdgeDartIncl (G := G) a b
  have hι := addEdgeDartIncl_injective (G := G) a b
  let M₂ := addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂
  have hcompl := compl_range_addEdgeDartIncl hab_ne hab_nadj
  let d_ab : (paAddEdge G a b).Dart :=
    ⟨(a, b), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
  let d_ba : (paAddEdge G a b).Dart :=
    ⟨(b, a), (paAddEdge_adj_iff hab_ne).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
  have hdab_not : d_ab ∉ Set.range ι := by
    have : d_ab ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ab]
    exact this
  have hdba_not : d_ba ∉ Set.range ι := by
    have : d_ba ∈ (Set.range ι)ᶜ := by rw [hcompl]; simp [d_ba]
    exact this
  have hstep : ∀ w : G.Dart, ¬ M.facePerm.SameCycle w u₁ →
      M₂.facePerm (ι w) = ι (M.facePerm w) := by
    intro w hwnot
    have hfeq := addFaceEdgeMap_facePerm_eq M hab_ne hab_nadj u₁ u₂ hu₁ hu₂
    change (addFaceEdgeMap M hab_ne hab_nadj u₁ u₂ hu₁ hu₂).facePerm (ι w) =
      ι (M.facePerm w)
    rw [hfeq]
    simp only [Equiv.Perm.mul_apply]
    change Equiv.swap (ι u₁) d_ba (Equiv.swap (ι u₂) d_ab
      (Equiv.swap (ι u₁) (ι u₂) (extendPerm ι hι M.facePerm (ι w)))) = ι (M.facePerm w)
    rw [extendPerm_apply_image]
    have h1 : ι (M.facePerm w) ≠ ι u₁ := fun h ↦
      hwnot ((Equiv.Perm.SameCycle.refl M.facePerm w).trans ⟨1, by simpa using hι h⟩)
    have h2 : ι (M.facePerm w) ≠ ι u₂ := fun h ↦
      hwnot (((Equiv.Perm.SameCycle.refl M.facePerm w).trans
        ⟨1, by simpa using hι h⟩).trans hface.symm)
    have h3 : ι (M.facePerm w) ≠ d_ab := fun h ↦ hdab_not ⟨_, h⟩
    have h4 : ι (M.facePerm w) ≠ d_ba := fun h ↦ hdba_not ⟨_, h⟩
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h2 h3,
      Equiv.swap_apply_of_ne_of_ne h1 h4]
  obtain ⟨k, hk⟩ := hw
  refine ⟨k, ?_⟩
  have hpow : ∀ n : ℤ, (M₂.facePerm ^ n) (ι w₁) = ι ((M.facePerm ^ n) w₁) := by
    intro n
    induction n using Int.induction_on with
    | zero => rfl
    | succ m ih =>
      rw [add_comm (m : ℤ) 1, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih,
        zpow_add, zpow_one, Equiv.Perm.mul_apply]
      exact hstep _ (fun h ↦ hnot (Equiv.Perm.SameCycle.trans ⟨(m : ℤ), rfl⟩ h))
    | pred m ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih,
        zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      apply M₂.facePerm.injective
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hstep _ (fun h ↦ hnot
        (Equiv.Perm.SameCycle.trans
          ⟨((-1 : ℤ) + (-m : ℤ)), by rw [zpow_add, zpow_neg_one]; rfl⟩ h)),
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [hpow k, hk]

end AddFaceEdge

end SimpleGraph

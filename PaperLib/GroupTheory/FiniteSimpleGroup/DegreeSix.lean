module

public import PaperLib.GroupTheory.FiniteSimpleGroup.PermSupport

import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveSocle
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum.Prime

/-!
# Conjugacy Obstructions and Degree-6 $A_5$ Identification

Under standard Lean axioms, structural results supporting the low-degree cases (`n = 6, 7, 8, 9,
10`) of the
Liebeck–Praeger–Saxl alternating factorization theorem: disjoint-factor conjugacy obstructions,
even-group conjugacy lifting via odd centralizing permutations, prime-order cycle-type lemmas,
Sylow counting helpers, and degree-6 $A_5$ recognition.

## Main declarations

- `Equiv.Perm.eq_one_of_mem_alternatingGroup_of_card_support_le_two`,
  `Equiv.Perm.not_isConj_of_isFactorization_inf_eq_bot`,
  `Equiv.Perm.exists_mem_alternatingGroup_conj_eq_of_cycleType_eq_and_comm_odd`,
  `Equiv.Perm.exists_odd_comm_of_even_mem_cycleType`,
  `Equiv.Perm.exists_odd_comm_of_cycleType_eq_three_three`,
  `Equiv.Perm.cycleType_eq_replicate_of_orderOf_eq_prime`,
  `Equiv.Perm.cycleType_eq_three_or_three_three_of_orderOf_eq_three`: disjoint-factor conjugacy
  obstructions, odd centralizers for even-group conjugacy lifting, and prime-order cycle-type
  lemmas.
- `Equiv.Perm.pow_factorization_eq_of_dvd_of_not_dvd`,
  `Equiv.Perm.card_sylow_mul_pred_le_card_orderOf_eq`: exact `Nat.factorization` evaluation and
  Sylow counting helpers.
- `Equiv.Perm.mem_zpowers_of_commute_five_cycle_six`,
  `Equiv.Perm.isSimpleGroup_of_isPretransitive_card_60_six`,
  `Equiv.Perm.mulEquiv_alternatingGroup_fin_five_of_simple_card_60`: degree-6 $A_5$ recognition
  showing every transitive subgroup of `Perm (Fin 6)` of order `60` is simple and isomorphic to
  `alternatingGroup (Fin 5)`.
-/

@[expose] public section

open MulAction Finset Subgroup
open scoped Pointwise

namespace Equiv.Perm

section ConjugacyObstructions

/-- An even permutation with support of cardinality at most `2` is the identity. -/
theorem eq_one_of_mem_alternatingGroup_of_card_support_le_two {α : Type*} [Fintype α]
    [DecidableEq α] {σ : Perm α} (hσ : σ ∈ alternatingGroup α) (hc : σ.supportFinset.card ≤ 2) :
    σ = 1 := by
  have hne1 : σ.supportFinset.card ≠ 1 := card_supportFinset_ne_one σ
  have hne2 : σ.supportFinset.card ≠ 2 := by
    intro h2
    have hsw : σ.IsSwap := card_supportFinset_eq_two.mp h2
    have hs1 : Perm.sign σ = 1 := mem_alternatingGroup.mp hσ
    rw [hsw.sign_eq] at hs1
    exact absurd hs1 (by decide)
  have h0 : σ.supportFinset.card = 0 := by omega
  exact supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp h0)

/-- In a factorization `H * K = ⊤` with `H ⊓ K = ⊥`, no non-identity element of `H` is conjugate
to an element of `K`. -/
theorem not_isConj_of_isFactorization_inf_eq_bot {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H.IsFactorization K) (hinf : H ⊓ K = ⊥) {h k : G} (hh : h ∈ H) (hk : k ∈ K)
    (hh1 : h ≠ 1) : ¬ IsConj h k := by
  intro hconj
  obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  have hgmem : g⁻¹ ∈ (H : Set G) * (K : Set G) := by
    rw [hHK.mul_eq_univ]; exact Set.mem_univ _
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hgmem
  have hg_eq : g = b⁻¹ * a⁻¹ := by
    have := congrArg Inv.inv hab
    simpa [mul_inv_rev] using this.symm
  have hconj_eq : b * k * b⁻¹ = a⁻¹ * h * a := by
    rw [← hg, hg_eq]
    group
  have hmemH : a⁻¹ * h * a ∈ H := H.mul_mem (H.mul_mem (H.inv_mem ha) hh) ha
  have hmemK : a⁻¹ * h * a ∈ K := hconj_eq ▸ K.mul_mem (K.mul_mem hb hk) (K.inv_mem hb)
  have hbot : a⁻¹ * h * a = 1 :=
    Subgroup.mem_bot.mp (hinf ▸ (⟨hmemH, hmemK⟩ : a⁻¹ * h * a ∈ H ⊓ K))
  apply hh1
  calc h = a * (a⁻¹ * h * a) * a⁻¹ := by group
    _ = a * 1 * a⁻¹ := by rw [hbot]
    _ = 1 := by group

/-- Two permutations with the same `cycleType` are conjugate by an element of `alternatingGroup α`
whenever one of them commutes with an odd permutation. -/
theorem exists_mem_alternatingGroup_conj_eq_of_cycleType_eq_and_comm_odd {α : Type*} [Fintype α]
    [DecidableEq α] {σ τ : Perm α} (hct : σ.cycleType = τ.cycleType)
    (hodd : ∃ ρ : Perm α, Perm.sign ρ = -1 ∧ Commute ρ σ) :
    ∃ g ∈ alternatingGroup α, g * σ * g⁻¹ = τ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp (isConj_iff_cycleType_eq.mpr hct)
  rcases Int.units_eq_one_or (Perm.sign g) with hs | hs
  · exact ⟨g, mem_alternatingGroup.mpr hs, hg⟩
  · obtain ⟨ρ, hρs, hρc⟩ := hodd
    refine ⟨g * ρ, ?_, ?_⟩
    · rw [mem_alternatingGroup, map_mul, hs, hρs]; rfl
    · calc (g * ρ) * σ * (g * ρ)⁻¹ = g * (ρ * σ) * ρ⁻¹ * g⁻¹ := by group
        _ = g * (σ * ρ) * ρ⁻¹ * g⁻¹ := by rw [hρc.eq]
        _ = g * σ * g⁻¹ := by group
        _ = τ := hg

/-- Any permutation containing an even cycle length in its `cycleType` commutes with an odd
permutation (namely that cycle factor). -/
theorem exists_odd_comm_of_even_mem_cycleType {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {k : ℕ} (hk : k ∈ σ.cycleType) (heven : Even k) :
    ∃ ρ : Perm α, Perm.sign ρ = -1 ∧ Commute ρ σ := by
  rw [Perm.cycleType_def, Multiset.mem_map] at hk
  obtain ⟨c, hc_mem, hc_card⟩ := hk
  have hc_fin : c ∈ σ.cycleFactorsFinset := hc_mem
  have hc_cyc : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc_fin).1
  have hccard : c.supportFinset.card = k := hc_card
  have hsign : Perm.sign c = -1 := by
    rw [hc_cyc.sign, hccard, heven.neg_one_pow]
  have hcomm : Commute c σ := by
    have hprod := (cycleFactorsFinset_noncommProd σ).symm
    have hdisj : ∀ d ∈ σ.cycleFactorsFinset, Commute c d := fun d hd ↦ by
      by_cases hcd : c = d
      · subst hcd; exact Commute.refl c
      · exact (cycleFactorsFinset_pairwise_disjoint σ hc_fin hd hcd).commute
    rw [hprod]
    exact Finset.noncommProd_commute _ _ _ _ fun d hd ↦ hdisj d hd
  exact ⟨c, hsign, hcomm⟩

/-- Any permutation of `cycleType = {3, 3}` commutes with an odd permutation (an involution
swapping the two disjoint 3-cycles). -/
theorem exists_odd_comm_of_cycleType_eq_three_three {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} (hct : σ.cycleType = {3, 3}) :
    ∃ ρ : Perm α, Perm.sign ρ = -1 ∧ Commute ρ σ := by
  have hcard : σ.cycleFactorsFinset.card = 2 := by
    have h1 : σ.cycleType.card = 2 := by rw [hct]; rfl
    rwa [Perm.cycleType_def, Multiset.card_map, Finset.card_val] at h1
  obtain ⟨c₁, c₂, hne, hset⟩ := Finset.card_eq_two.mp hcard
  have hc₁_mem : c₁ ∈ σ.cycleFactorsFinset := by rw [hset]; simp
  have hc₂_mem : c₂ ∈ σ.cycleFactorsFinset := by rw [hset]; simp
  have hc₁ : c₁.IsCycle := (mem_cycleFactorsFinset_iff.mp hc₁_mem).1
  have hc₂ : c₂.IsCycle := (mem_cycleFactorsFinset_iff.mp hc₂_mem).1
  have hdisj : Perm.Disjoint c₁ c₂ := cycleFactorsFinset_pairwise_disjoint σ hc₁_mem hc₂_mem hne
  have hσ_eq : σ = c₁ * c₂ := by
    have hprod := (cycleFactorsFinset_noncommProd σ).symm
    have hcomm_pair : (({c₁, c₂} : Finset (Perm α)) : Set (Perm α)).Pairwise
        (Function.onFun Commute id) := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, ← hset] at hx hy
      exact (cycleFactorsFinset_pairwise_disjoint σ hx hy hxy).commute
    calc σ = σ.cycleFactorsFinset.noncommProd id (cycleFactorsFinset_mem_commute σ) := hprod
      _ = ({c₁, c₂} : Finset (Perm α)).noncommProd id hcomm_pair := by
          congr 1
      _ = c₁ * c₂ := by
          rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by simp [hne]),
            Finset.noncommProd_singleton]
          rfl
  have hlen : ∀ c ∈ σ.cycleFactorsFinset, c.supportFinset.card = 3 := by
    intro c hc
    have hmem : c.supportFinset.card ∈ σ.cycleType := by
      rw [Perm.cycleType_def, Multiset.mem_map]
      exact ⟨c, hc, rfl⟩
    rw [hct] at hmem
    rcases Multiset.mem_cons.mp hmem with h1 | h2
    · exact h1
    · exact Multiset.mem_singleton.mp h2
  have hc₁_card : c₁.supportFinset.card = 3 := hlen c₁ hc₁_mem
  have hc₂_card : c₂.supportFinset.card = 3 := hlen c₂ hc₂_mem
  have hc₁_ord : orderOf c₁ = 3 := by rw [hc₁.orderOf, hc₁_card]
  have hc₂_ord : orderOf c₂ = 3 := by rw [hc₂.orderOf, hc₂_card]
  obtain ⟨a, ha⟩ := hc₁.nonempty_supportFinset
  obtain ⟨b, hb⟩ := hc₂.nonempty_supportFinset
  have ha1 : c₁ a ∈ c₁.supportFinset := mem_supportFinset_iff.mpr fun h ↦
    (mem_supportFinset_iff.mp ha) (c₁.injective h)
  have ha2 : c₁ (c₁ a) ∈ c₁.supportFinset := mem_supportFinset_iff.mpr fun h ↦
    (mem_supportFinset_iff.mp ha1) (c₁.injective h)
  have hb1 : c₂ b ∈ c₂.supportFinset := mem_supportFinset_iff.mpr fun h ↦
    (mem_supportFinset_iff.mp hb) (c₂.injective h)
  have hb2 : c₂ (c₂ b) ∈ c₂.supportFinset := mem_supportFinset_iff.mpr fun h ↦
    (mem_supportFinset_iff.mp hb1) (c₂.injective h)
  have hc₁3 : c₁ (c₁ (c₁ a)) = a := by
    have h3 : c₁ ^ 3 = 1 := hc₁_ord ▸ pow_orderOf_eq_one c₁
    have := congrArg (fun f : Perm α ↦ f a) h3
    simpa [pow_succ, Perm.mul_apply] using this
  have hc₂3 : c₂ (c₂ (c₂ b)) = b := by
    have h3 : c₂ ^ 3 = 1 := hc₂_ord ▸ pow_orderOf_eq_one c₂
    have := congrArg (fun f : Perm α ↦ f b) h3
    simpa [pow_succ, Perm.mul_apply] using this
  have hne_a01 : a ≠ c₁ a := (mem_supportFinset_iff.mp ha).symm
  have hne_a12 : c₁ a ≠ c₁ (c₁ a) := fun h ↦ hne_a01 (c₁.injective h)
  have hne_a02 : a ≠ c₁ (c₁ a) := fun h ↦
    hne_a01 (by have := congrArg c₁ h; rw [hc₁3] at this; exact this.symm)
  have hne_b01 : b ≠ c₂ b := (mem_supportFinset_iff.mp hb).symm
  have hne_b12 : c₂ b ≠ c₂ (c₂ b) := fun h ↦ hne_b01 (c₂.injective h)
  have hne_b02 : b ≠ c₂ (c₂ b) := fun h ↦
    hne_b01 (by have := congrArg c₂ h; rw [hc₂3] at this; exact this.symm)
  have hds : _root_.Disjoint c₁.supportFinset c₂.supportFinset :=
    disjoint_iff_disjoint_supportFinset.mp hdisj
  have hne_ab : ∀ x ∈ c₁.supportFinset, ∀ y ∈ c₂.supportFinset, x ≠ y :=
    fun x hx y hy hxy ↦ Finset.disjoint_left.mp hds hx (hxy ▸ hy)
  have hsupp1 : c₁.supportFinset = {a, c₁ a, c₁ (c₁ a)} := by
    have hsub : ({a, c₁ a, c₁ (c₁ a)} : Finset α) ⊆ c₁.supportFinset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard3 : ({a, c₁ a, c₁ (c₁ a)} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_a12]
      simp [hne_a01, hne_a02]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc₁_card, hcard3])).symm
  have hsupp2 : c₂.supportFinset = {b, c₂ b, c₂ (c₂ b)} := by
    have hsub : ({b, c₂ b, c₂ (c₂ b)} : Finset α) ⊆ c₂.supportFinset := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have hcard3 : ({b, c₂ b, c₂ (c₂ b)} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne_b12]
      simp [hne_b01, hne_b02]
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc₂_card, hcard3])).symm
  let ρ : Perm α :=
    Equiv.swap a b * Equiv.swap (c₁ a) (c₂ b) * Equiv.swap (c₁ (c₁ a)) (c₂ (c₂ b))
  have hsign : Perm.sign ρ = -1 := by
    simp only [ρ, map_mul, Perm.sign_swap (hne_ab a ha b hb),
      Perm.sign_swap (hne_ab (c₁ a) ha1 (c₂ b) hb1),
      Perm.sign_swap (hne_ab (c₁ (c₁ a)) ha2 (c₂ (c₂ b)) hb2)]
    decide
  have hρa0 : ρ a = b := by
    simp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hne_a02 (hne_ab a ha _ hb2),
      Equiv.swap_apply_of_ne_of_ne hne_a01 (hne_ab a ha _ hb1), Equiv.swap_apply_left]
  have hρa1 : ρ (c₁ a) = c₂ b := by
    simp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne hne_a12 (hne_ab _ ha1 _ hb2),
      Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hne_ab a ha _ hb1).symm hne_b01.symm]
  have hρa2 : ρ (c₁ (c₁ a)) = c₂ (c₂ b) := by
    simp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (hne_ab _ ha1 _ hb2).symm hne_b12.symm,
      Equiv.swap_apply_of_ne_of_ne (hne_ab a ha _ hb2).symm hne_b02.symm]
  have hρb0 : ρ b = a := by
    simp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hne_ab _ ha2 b hb).symm hne_b02,
      Equiv.swap_apply_of_ne_of_ne (hne_ab _ ha1 b hb).symm hne_b01, Equiv.swap_apply_right]
  have hρb1 : ρ (c₂ b) = c₁ a := by
    simp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_of_ne_of_ne (hne_ab _ ha2 _ hb1).symm hne_b12,
      Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hne_a01.symm (hne_ab _ ha1 b hb)]
  have hρb2 : ρ (c₂ (c₂ b)) = c₁ (c₁ a) := by
    simp only [ρ, Perm.mul_apply]
    rw [Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hne_a12.symm (hne_ab _ ha2 _ hb1),
      Equiv.swap_apply_of_ne_of_ne hne_a02.symm (hne_ab _ ha2 b hb)]
  have hfix_c2 : ∀ x ∈ c₁.supportFinset, c₂ x = x :=
    fun x hx ↦ notMem_supportFinset_iff.mp fun h ↦ hne_ab x hx x h rfl
  have hfix_c1 : ∀ y ∈ c₂.supportFinset, c₁ y = y :=
    fun y hy ↦ notMem_supportFinset_iff.mp fun h ↦ hne_ab y h y hy rfl
  have hcomm : Commute ρ σ := by
    rw [Commute, SemiconjBy]
    ext x
    simp only [Perm.mul_apply, hσ_eq]
    by_cases hx1 : x ∈ c₁.supportFinset
    · rw [hsupp1] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with hxeq | hxeq | hxeq <;> rw [hxeq]
      · rw [hfix_c2 a ha, hρa1, hρa0, hfix_c1 (c₂ b) hb1]
      · rw [hfix_c2 (c₁ a) ha1, hρa2, hρa1, hfix_c1 (c₂ (c₂ b)) hb2]
      · rw [hfix_c2 (c₁ (c₁ a)) ha2, hc₁3, hρa0, hρa2, hc₂3, hfix_c1 b hb]
    · by_cases hx2 : x ∈ c₂.supportFinset
      · rw [hsupp2] at hx2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
        rcases hx2 with hxeq | hxeq | hxeq <;> rw [hxeq]
        · rw [hfix_c1 (c₂ b) hb1, hρb1, hρb0, hfix_c2 a ha]
        · rw [hfix_c1 (c₂ (c₂ b)) hb2, hρb2, hρb1, hfix_c2 (c₁ a) ha1]
        · rw [hc₂3, hfix_c1 b hb, hρb0, hρb2, hfix_c2 (c₁ (c₁ a)) ha2, hc₁3]
      · have hc₁x : c₁ x = x := notMem_supportFinset_iff.mp hx1
        have hc₂x : c₂ x = x := notMem_supportFinset_iff.mp hx2
        have hρx : ρ x = x := by
          have hne_s1 : ∀ y ∈ c₁.supportFinset, x ≠ y := fun y hy hxy ↦ hx1 (hxy ▸ hy)
          have hne_s2 : ∀ y ∈ c₂.supportFinset, x ≠ y := fun y hy hxy ↦ hx2 (hxy ▸ hy)
          simp only [ρ, Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne (hne_s1 _ ha2) (hne_s2 _ hb2),
            Equiv.swap_apply_of_ne_of_ne (hne_s1 _ ha1) (hne_s2 _ hb1),
            Equiv.swap_apply_of_ne_of_ne (hne_s1 a ha) (hne_s2 b hb)]
        rw [hc₂x, hc₁x, hρx, hc₂x, hc₁x]
  exact ⟨ρ, hsign, hcomm⟩

/-- If `orderOf σ = p` for a prime `p`, every entry in `σ.cycleType` equals `p`. -/
theorem cycleType_eq_replicate_of_orderOf_eq_prime {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Perm α} {p : ℕ} (hp : p.Prime) (hord : orderOf σ = p) :
    ∃ m : ℕ, 1 ≤ m ∧ m * p = σ.supportFinset.card ∧ σ.cycleType = Multiset.replicate m p := by
  have hall : ∀ k ∈ σ.cycleType, k = p := by
    intro k hk
    have hk2 : 2 ≤ k := Perm.two_le_of_mem_cycleType hk
    have hkdvd : k ∣ p := by
      rw [← hord, ← Perm.lcm_cycleType]
      exact Multiset.dvd_lcm hk
    exact (hp.eq_one_or_self_of_dvd k hkdvd).resolve_left (by omega)
  refine ⟨σ.cycleType.card, ?_, ?_, ?_⟩
  · by_contra h0
    have hc0 : σ.cycleType.card = 0 := by omega
    have h1 : σ = 1 := Perm.card_cycleType_eq_zero.mp hc0
    rw [h1, orderOf_one] at hord
    exact hp.ne_one hord.symm
  · have hsum := Perm.sum_cycleType σ
    rw [Multiset.eq_replicate_card.mpr hall, Multiset.sum_replicate, smul_eq_mul] at hsum
    exact hsum
  · exact Multiset.eq_replicate_card.mpr hall

/-- On `Fin 6`, any permutation of order `3` has `cycleType = {3}` or `{3, 3}`. -/
theorem cycleType_eq_three_or_three_three_of_orderOf_eq_three {σ : Perm (Fin 6)}
    (hord : orderOf σ = 3) : σ.cycleType = {3} ∨ σ.cycleType = {3, 3} := by
  obtain ⟨m, hm1, hms, hct⟩ :=
    cycleType_eq_replicate_of_orderOf_eq_prime Nat.prime_three hord
  have hle : m * 3 ≤ 6 := by
    rw [hms]
    exact (Finset.card_le_univ _).trans (by simp)
  have hm : m = 1 ∨ m = 2 := by omega
  rcases hm with rfl | rfl
  · left; simpa using hct
  · right; simpa using hct

end ConjugacyObstructions

section SylowHelpers

/-- Compute `p ^ n.factorization p` from exact prime-power divisibility. -/
theorem pow_factorization_eq_of_dvd_of_not_dvd {p n k : ℕ} (hp : p.Prime) (hn : n ≠ 0)
    (h1 : p ^ k ∣ n) (h2 : ¬ p ^ (k + 1) ∣ n) : p ^ n.factorization p = p ^ k := by
  have hle : k ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn).mp h1
  have hlt : ¬ k + 1 ≤ n.factorization p := fun h ↦
    h2 ((hp.pow_dvd_iff_le_factorization hn).mpr h)
  have heq : n.factorization p = k := by omega
  rw [heq]

/-- If every Sylow `p`-subgroup of a finite group `G` has prime order `p`, then `G` contains at
least `Nat.card (Sylow p G) * (p - 1)` elements of order `p`. -/
theorem card_sylow_mul_pred_le_card_orderOf_eq {G : Type*} [Group G] [Fintype G]
    {p : ℕ} [hp : Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ (Finset.univ.filter fun x : G ↦ orderOf x = p).card := by
  classical
  let f : Sylow p G → Finset G := fun P ↦ (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1
  have hf_sub : Finset.univ.biUnion f ⊆ Finset.univ.filter fun x : G ↦ orderOf x = p := by
    intro x hx
    obtain ⟨P, _, hPx⟩ := Finset.mem_biUnion.mp hx
    have h1 := Finset.mem_erase.mp hPx
    have hdvd : orderOf x ∣ p := by
      have := Subgroup.orderOf_dvd_natCard (s := P.toSubgroup) (Finset.mem_filter.mp h1.2).2
      rwa [hP P] at this
    have hord : orderOf x = p :=
      (hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left (by rw [orderOf_eq_one_iff]; exact h1.1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hord⟩
  have hf_card : ∀ P : Sylow p G, (f P).card = p - 1 := fun P ↦ by
    have h1 : (1 : G) ∈ Finset.univ.filter (· ∈ P.toSubgroup) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.toSubgroup.one_mem⟩
    rw [Finset.card_erase_of_mem h1, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hP P]
  have hf_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow p G))) f := by
    intro P₁ _ P₂ _ hne
    change _root_.Disjoint (f P₁) (f P₂)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := Finset.mem_erase.mp hx1
    have h2 := Finset.mem_erase.mp hx2
    have hdvd : orderOf x ∣ p := by
      have := Subgroup.orderOf_dvd_natCard (s := P₁.toSubgroup) (Finset.mem_filter.mp h1.2).2
      rwa [hP P₁] at this
    have hord : orderOf x = p :=
      (hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left (by rw [orderOf_eq_one_iff]; exact h1.1)
    have hzp : Nat.card (Subgroup.zpowers x) = p := by rw [Nat.card_zpowers, hord]
    have heq1 := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp h1.2).2) (by rw [hP P₁, hzp])
    have heq2 := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Finset.mem_filter.mp h2.2).2) (by rw [hP P₂, hzp])
    exact hne (Sylow.ext (heq1.symm.trans heq2))
  calc Nat.card (Sylow p G) * (p - 1)
      = (Finset.univ.biUnion f).card := by
          rw [Finset.card_biUnion hf_disj, Finset.sum_congr rfl (fun P _ ↦ hf_card P),
            Finset.sum_const, smul_eq_mul, Finset.card_univ, Nat.card_eq_fintype_card]
    _ ≤ (Finset.univ.filter fun x : G ↦ orderOf x = p).card := Finset.card_le_card hf_sub

end SylowHelpers

section DegreeSixA5

/-- On `Fin 6`, any permutation commuting with a `5`-cycle lies in the cyclic subgroup generated
by that `5`-cycle. -/
theorem mem_zpowers_of_commute_five_cycle_six {σ τ : Perm (Fin 6)}
    (hord : orderOf σ = 5) (hcomm : Commute σ τ) : τ ∈ Subgroup.zpowers σ := by
  obtain ⟨m, hm1, hms, hct⟩ :=
    cycleType_eq_replicate_of_orderOf_eq_prime (by norm_num : Nat.Prime 5) hord
  have hle : m * 5 ≤ 6 := hms.symm ▸ (Finset.card_le_univ _).trans (by simp)
  have hm1_eq : m = 1 := by omega
  subst hm1_eq
  have hcard5 : σ.supportFinset.card = 5 := by omega
  have hcyc : σ.IsCycle := by
    rw [← Perm.card_cycleType_eq_one, hct]; rfl
  have hcompl1 : σ.supportFinsetᶜ.card = 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hcard5]
  obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hcompl1
  have hfix : ∀ x : Fin 6, σ x = x ↔ x = x₀ := fun x ↦ by
    rw [← notMem_supportFinset_iff, ← Finset.mem_compl, hx₀, Finset.mem_singleton]
  have hτx₀ : τ x₀ = x₀ := by
    rw [← hfix]
    calc σ (τ x₀) = (σ * τ) x₀ := rfl
      _ = (τ * σ) x₀ := by rw [hcomm.eq]
      _ = τ (σ x₀) := rfl
      _ = τ x₀ := by rw [(hfix x₀).mpr rfl]
  obtain ⟨a, ha⟩ := hcyc.nonempty_supportFinset
  have hτa_mem : τ a ∈ σ.supportFinset := by
    rw [mem_supportFinset_iff]
    intro hfixτa
    have hτa_eq : τ a = x₀ := (hfix (τ a)).mp hfixτa
    have ha_eq : a = x₀ := τ.injective (hτa_eq.trans hτx₀.symm)
    exact (mem_supportFinset_iff.mp ha) ((hfix a).mpr ha_eq)
  obtain ⟨k, hk⟩ := hcyc.sameCycle (mem_supportFinset_iff.mp ha) (mem_supportFinset_iff.mp hτa_mem)
  refine ⟨k, ?_⟩
  ext x
  change ((σ ^ k) x : ℕ) = (τ x : ℕ)
  congr 1
  by_cases hx : x = x₀
  · have hinv_x₀ : σ⁻¹ x₀ = x₀ := σ.injective (by simp [(hfix x₀).mpr rfl])
    have hpow_fix : ∀ n : ℤ, (σ ^ n) x₀ = x₀ := fun n ↦ by
      induction n using Int.induction_on with
      | zero => simp
      | succ i ih => rw [zpow_add_one, Perm.mul_apply, (hfix x₀).mpr rfl, ih]
      | pred i ih => rw [zpow_sub_one, Perm.mul_apply, hinv_x₀, ih]
    rw [hx, hpow_fix k, hτx₀]
  · have hx_mem : x ∈ σ.supportFinset := mem_supportFinset_iff.mpr fun h ↦ hx ((hfix x).mp h)
    obtain ⟨j, hj⟩ := hcyc.sameCycle (mem_supportFinset_iff.mp ha) (mem_supportFinset_iff.mp hx_mem)
    have hcomm_j : Commute (σ ^ j) τ := hcomm.zpow_left j
    have hcomm_jk : Commute (σ ^ k) (σ ^ j) := (Commute.refl σ).zpow_zpow k j
    calc (σ ^ k) x = (σ ^ k) ((σ ^ j) a) := by rw [← hj]
      _ = ((σ ^ k) * (σ ^ j)) a := rfl
      _ = ((σ ^ j) * (σ ^ k)) a := by rw [hcomm_jk.eq]
      _ = (σ ^ j) ((σ ^ k) a) := rfl
      _ = (σ ^ j) (τ a) := by rw [hk]
      _ = ((σ ^ j) * τ) a := rfl
      _ = (τ * (σ ^ j)) a := by rw [hcomm_j.eq]
      _ = τ ((σ ^ j) a) := rfl
      _ = τ x := by rw [hj]

/-- A subgroup of `Perm (Fin 6)` normalized by a `5`-cycle cannot have order `2`, `3`, or `4`. -/
private lemma not_card_mem_two_three_four_of_normalized_by_five_cycle {Q : Subgroup (Perm (Fin 6))}
    {σ : Perm (Fin 6)} (hord : orderOf σ = 5)
    (hnorm : ∀ q ∈ Q, σ * q * σ⁻¹ ∈ Q) (hQ : Nat.card Q = 2 ∨ Nat.card Q = 3 ∨ Nat.card Q = 4) :
    False := by
  classical
  have hQne : Q ≠ ⊥ := fun hbot ↦ by rw [hbot, Subgroup.card_bot] at hQ; omega
  obtain ⟨q, hq, hq1⟩ : ∃ q ∈ Q, q ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hQne (eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx))
  have hpow_mem : ∀ n : ℕ, σ ^ n * q * (σ ^ n)⁻¹ ∈ Q := fun n ↦ by
    induction n with
    | zero => simpa using hq
    | succ m ih =>
      have : σ ^ (m + 1) * q * (σ ^ (m + 1))⁻¹ = σ * (σ ^ m * q * (σ ^ m)⁻¹) * σ⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      rw [this]
      exact hnorm _ ih
  have hcomm_false : ¬ Commute σ q := by
    intro hcomm
    have hq_zpow := mem_zpowers_of_commute_five_cycle_six hord hcomm
    have hq_ord_dvd5 : orderOf q ∣ 5 := hord ▸ orderOf_dvd_of_mem_zpowers hq_zpow
    have hq_ord_eq5 : orderOf q = 5 :=
      ((by norm_num : Nat.Prime 5).eq_one_or_self_of_dvd _ hq_ord_dvd5).resolve_left
        (by rwa [orderOf_eq_one_iff])
    have h5_dvd_Q : 5 ∣ Nat.card Q := by
      rw [← hq_ord_eq5]
      exact Subgroup.orderOf_dvd_natCard (s := Q) hq
    omega
  -- The 5 conjugates `σ^k * q * σ^(-k)` (`k : Fin 5`) are pairwise distinct and lie in `Q`
  let f : Fin 5 → Q := fun k ↦ ⟨σ ^ k.val * q * (σ ^ k.val)⁻¹, hpow_mem k.val⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hval : σ ^ i.val * q * (σ ^ i.val)⁻¹ = σ ^ j.val * q * (σ ^ j.val)⁻¹ :=
        congrArg Subtype.val hij
    have hcomm_diff : ∀ d : ℕ, 0 < d → d < 5 → Commute (σ ^ d) q → False := by
      intro d hd0 hd5 hcd
      have hσ5 : σ ^ (5 : ℕ) = 1 := hord ▸ pow_orderOf_eq_one σ
      have heq_m : ∃ m : ℕ, m * d % 5 = 1 := by
        have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact ⟨1, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨4, rfl⟩
      obtain ⟨m, hm⟩ := heq_m
      have hσ_eq : (σ ^ d) ^ m = σ := by
        rw [← pow_mul, mul_comm d m]
        have hdiv : m * d = 5 * (m * d / 5) + 1 := by omega
        rw [hdiv, pow_add, pow_mul, hσ5, one_pow, one_mul, pow_one]
      exact hcomm_false (hσ_eq ▸ hcd.pow_left m)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hcomm_d : Commute (σ ^ (j.val - i.val)) q := by
        rw [Commute, SemiconjBy]
        have hj : σ ^ j.val = σ ^ i.val * σ ^ (j.val - i.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [hj, mul_inv_rev] at hval
        have h1 : σ ^ (j.val - i.val) * q * (σ ^ (j.val - i.val))⁻¹ = q := by
          calc σ ^ (j.val - i.val) * q * (σ ^ (j.val - i.val))⁻¹
              = (σ ^ i.val)⁻¹ * (σ ^ i.val * σ ^ (j.val - i.val) * q *
                  ((σ ^ (j.val - i.val))⁻¹ * (σ ^ i.val)⁻¹)) * σ ^ i.val := by group
            _ = (σ ^ i.val)⁻¹ * (σ ^ i.val * q * (σ ^ i.val)⁻¹) * σ ^ i.val := by rw [← hval]
            _ = q := by group
        calc σ ^ (j.val - i.val) * q =
            (σ ^ (j.val - i.val) * q * (σ ^ (j.val - i.val))⁻¹) * σ ^ (j.val - i.val) :=
              by group
          _ = q * σ ^ (j.val - i.val) := by rw [h1]
      exact hcomm_diff (j.val - i.val) (by omega) (by omega) hcomm_d
    · have hcomm_d : Commute (σ ^ (i.val - j.val)) q := by
        rw [Commute, SemiconjBy]
        have hi : σ ^ i.val = σ ^ j.val * σ ^ (i.val - j.val) := by
          rw [← pow_add, Nat.add_sub_cancel' hgt.le]
        rw [hi, mul_inv_rev] at hval
        have h1 : σ ^ (i.val - j.val) * q * (σ ^ (i.val - j.val))⁻¹ = q := by
          calc σ ^ (i.val - j.val) * q * (σ ^ (i.val - j.val))⁻¹
              = (σ ^ j.val)⁻¹ * (σ ^ j.val * σ ^ (i.val - j.val) * q *
                  ((σ ^ (i.val - j.val))⁻¹ * (σ ^ j.val)⁻¹)) * σ ^ j.val := by group
            _ = (σ ^ j.val)⁻¹ * (σ ^ j.val * q * (σ ^ j.val)⁻¹) * σ ^ j.val := by rw [hval]
            _ = q := by group
        calc σ ^ (i.val - j.val) * q =
            (σ ^ (i.val - j.val) * q * (σ ^ (i.val - j.val))⁻¹) * σ ^ (i.val - j.val) :=
              by group
          _ = q * σ ^ (i.val - j.val) := by rw [h1]
      exact hcomm_diff (i.val - j.val) (by omega) (by omega) hcomm_d
  have h5_le : 5 ≤ Nat.card Q := by
    have := Nat.card_le_card_of_injective f hf_inj
    simpa using this
  omega

/-- Every transitive subgroup of `Perm (Fin 6)` of order `60` is simple. -/
theorem isSimpleGroup_of_isPretransitive_card_60_six {K : Subgroup (Perm (Fin 6))}
    (hKtr : MulAction.IsPretransitive K (Fin 6)) (hKcard : Nat.card K = 60) :
    IsSimpleGroup K := by
  classical
  have h5K : 5 ∣ Nat.card K := by rw [hKcard]; decide
  have hKprim : MulAction.IsPreprimitive K (Fin 6) := by
    have := hKtr
    exact isPreprimitive_of_prime_dvd_card_gt_half (by norm_num : Nat.Prime 5) (by simp) h5K
  obtain ⟨σ, hσK, hσcyc, hσcard⟩ :=
    exists_isCycle_of_prime_dvd_card_gt_half (by norm_num : Nat.Prime 5) (by simp) h5K
  have hσord : orderOf σ = 5 := by rw [hσcyc.orderOf, hσcard]
  have : Nontrivial K := by rw [← Finite.one_lt_card_iff_nontrivial, hKcard]; omega
  refine ⟨fun N hN ↦ ?_⟩
  by_contra hne
  push Not at hne
  obtain ⟨hNbot, hNtop⟩ := hne
  have hN_nontriv : fixedPoints N (Fin 6) ≠ _root_.Set.univ := by
    intro hfix
    apply hNbot
    rw [eq_bot_iff]
    intro x hx
    rw [Subgroup.mem_bot]
    apply Subtype.ext; apply Equiv.ext; intro a
    exact (hfix ▸ Set.mem_univ a : a ∈ fixedPoints N (Fin 6)) ⟨x, hx⟩
  have hNtr : MulAction.IsPretransitive N (Fin 6) :=
    hKprim.isQuasiPreprimitive.isPretransitive_of_normal hN_nontriv
  have h6_dvd : 6 ∣ Nat.card N := by
    have horb := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer N (0 : Fin 6))
    have heq : Nat.card (MulAction.orbit N (0 : Fin 6)) = 6 := by
      have := hNtr; rw [MulAction.orbit_eq_univ]; simp
    rw [heq, ← Subgroup.index_eq_card] at horb
    have hdvd := Subgroup.index_dvd_card (stabilizer N (0 : Fin 6))
    rwa [← horb] at hdvd
  have hN_dvd : Nat.card N ∣ 60 := by rw [← hKcard]; exact Subgroup.card_subgroup_dvd_card N
  have hN_lt : Nat.card N < 60 := by
    by_contra hge
    have heq : Nat.card N = 60 := le_antisymm (Nat.le_of_dvd (by omega) hN_dvd) (by omega)
    exact hNtop (Subgroup.eq_top_of_card_eq N (heq.trans hKcard.symm))
  have hN_cases : Nat.card N = 6 ∨ Nat.card N = 12 ∨ Nat.card N = 30 := by
    have hle : Nat.card N ≤ 60 := Nat.le_of_dvd (by omega) hN_dvd
    obtain ⟨k, hk⟩ := h6_dvd
    have : k ≤ 10 := by omega
    interval_cases k <;> simp_all
  have hkill_uniq : ∀ (p : ℕ) [Fact p.Prime],
      Nat.card (Sylow p N) = 1 →
      (∀ P : Sylow p N, Nat.card P = 2 ∨ Nat.card P = 3 ∨ Nat.card P = 4) → False := by
    intro p _ h1 hPord
    have : Subsingleton (Sylow p N) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := N)
    let Q : Subgroup (Perm (Fin 6)) := (P.toSubgroup.map N.subtype).map K.subtype
    have hQcard : Nat.card Q = Nat.card P := by
      have h1' := Nat.card_congr
        (Subgroup.equivMapOfInjective P.toSubgroup N.subtype
          (Subgroup.subtype_injective N)).symm.toEquiv
      have h2' := Nat.card_congr
        (Subgroup.equivMapOfInjective (P.toSubgroup.map N.subtype) K.subtype
          (Subgroup.subtype_injective K)).symm.toEquiv
      exact h2'.trans h1'
    have hPchar : P.toSubgroup.Characteristic :=
      P.characteristic_of_normal P.normal_of_subsingleton
    have hQnorm : ∀ q ∈ Q, σ * q * σ⁻¹ ∈ Q := by
      rintro q ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      let φ : MulAut N :=
        { toFun := fun n ↦ ⟨⟨σ, hσK⟩ * n.val * ⟨σ, hσK⟩⁻¹, hN.conj_mem n.val n.property ⟨σ, hσK⟩⟩
          invFun := fun n ↦ ⟨⟨σ, hσK⟩⁻¹ * n.val * ⟨σ, hσK⟩,
            by simpa using hN.conj_mem n.val n.property ⟨σ, hσK⟩⁻¹⟩
          left_inv := fun n ↦ Subtype.ext (by group)
          right_inv := fun n ↦ Subtype.ext (by group)
          map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
      have hmemP : φ z ∈ P.toSubgroup := by
        have hfix := Subgroup.Characteristic.fixed hPchar φ
        exact Subgroup.mem_comap.mp (by rwa [hfix])
      exact ⟨(φ z).val, ⟨φ z, hmemP, rfl⟩, rfl⟩
    exact not_card_mem_two_three_four_of_normalized_by_five_cycle hσord hQnorm
      (hQcard ▸ hPord P)
  rcases hN_cases with h6 | h12 | h30
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hP3 : ∀ P : Sylow 3 N, Nat.card P = 3 := fun P ↦ by
      rw [P.card_eq_multiplicity, h6]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) Nat.prime_three (by decide)
        (by decide) (by decide)
    have hn3_dvd : Nat.card (Sylow 3 N) ∣ 2 := by
      obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := N)
      have hidx : P.toSubgroup.index = 2 := by
        have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP3 P, h6] at hmul; omega
      have hdvd := Sylow.card_dvd_index P; rwa [hidx] at hdvd
    have hn3_mod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
    have hn3_eq1 : Nat.card (Sylow 3 N) = 1 := by
      have hle := Nat.le_of_dvd (by omega) hn3_dvd
      have hpos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
      rw [Nat.ModEq] at hn3_mod; omega
    exact hkill_uniq 3 hn3_eq1 (fun P ↦ Or.inr (Or.inl (hP3 P)))
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hP3 : ∀ P : Sylow 3 N, Nat.card P = 3 := fun P ↦ by
      rw [P.card_eq_multiplicity, h12]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) Nat.prime_three (by decide)
        (by decide) (by decide)
    have hP2 : ∀ P : Sylow 2 N, Nat.card P = 4 := fun P ↦ by
      rw [P.card_eq_multiplicity, h12]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 2) Nat.prime_two (by decide)
        (by decide) (by decide)
    have hn3_dvd : Nat.card (Sylow 3 N) ∣ 4 := by
      obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := N)
      have hidx : P.toSubgroup.index = 4 := by
        have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP3 P, h12] at hmul; omega
      have hdvd := Sylow.card_dvd_index P; rwa [hidx] at hdvd
    have hn3_mod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
    have hn3_cases : Nat.card (Sylow 3 N) = 1 ∨ Nat.card (Sylow 3 N) = 4 := by
      have hle := Nat.le_of_dvd (by omega) hn3_dvd
      have hpos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
      rw [Nat.ModEq] at hn3_mod; omega
    rcases hn3_cases with hn3_1 | hn3_4
    · exact hkill_uniq 3 hn3_1 (fun P ↦ Or.inr (Or.inl (hP3 P)))
    · have hn2_1 : Nat.card (Sylow 2 N) = 1 := by
        by_contra hne1
        have hpos : 0 < Nat.card (Sylow 2 N) := Nat.card_pos
        have hgt1 : 1 < Fintype.card (Sylow 2 N) := by
          rw [← Nat.card_eq_fintype_card]; omega
        obtain ⟨Q₁, Q₂, hQne⟩ := Fintype.one_lt_card_iff.mp hgt1
        let S3 : Finset N := Finset.univ.filter fun x ↦ orderOf x = 3
        have hS3_ge : 8 ≤ S3.card := by
          have := card_sylow_mul_pred_le_card_orderOf_eq hP3
          rw [hn3_4] at this; exact this
        let S2 : Finset N := Finset.univ.filter fun x ↦ x ∈ Q₁.toSubgroup ∨ x ∈ Q₂.toSubgroup
        have hS2_ge : 5 ≤ S2.card := by
          have hsub : Finset.univ.filter (· ∈ Q₁.toSubgroup) ⊂ S2 := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hx).2⟩, ?_⟩
            intro heq
            have hle : Q₂.toSubgroup ≤ Q₁.toSubgroup := fun x hx ↦ by
              have hxS2 : x ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hx⟩
              rw [← heq] at hxS2; exact (Finset.mem_filter.mp hxS2).2
            exact hQne (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle
              (by rw [hP2 Q₁, hP2 Q₂])).symm)
          have hQ1_card : (Finset.univ.filter (· ∈ Q₁.toSubgroup)).card = 4 := by
            rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hP2 Q₁]
          have := Finset.card_lt_card hsub; omega
        have hdisj23 : _root_.Disjoint S2 S3 := by
          rw [Finset.disjoint_left]
          intro x hx2 hx3
          have hord3 : orderOf x = 3 := (Finset.mem_filter.mp hx3).2
          rcases (Finset.mem_filter.mp hx2).2 with h1 | h2
          · have hdvd := Subgroup.orderOf_dvd_natCard (s := Q₁.toSubgroup) h1
            rw [hord3, hP2 Q₁] at hdvd; omega
          · have hdvd := Subgroup.orderOf_dvd_natCard (s := Q₂.toSubgroup) h2
            rw [hord3, hP2 Q₂] at hdvd; omega
        have hsum_le : S2.card + S3.card ≤ 12 := by
          rw [← Finset.card_union_of_disjoint hdisj23]
          exact (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card, h12])
        omega
      exact hkill_uniq 2 hn2_1 (fun P ↦ Or.inr (Or.inr (hP2 P)))
  · have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hP5 : ∀ P : Sylow 5 N, Nat.card P = 5 := fun P ↦ by
      rw [P.card_eq_multiplicity, h30]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) (by norm_num : Nat.Prime 5)
        (by decide) (by decide) (by decide)
    have hP3 : ∀ P : Sylow 3 N, Nat.card P = 3 := fun P ↦ by
      rw [P.card_eq_multiplicity, h30]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) Nat.prime_three (by decide)
        (by decide) (by decide)
    have hn5_dvd : Nat.card (Sylow 5 N) ∣ 6 := by
      obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := N)
      have hidx : P.toSubgroup.index = 6 := by
        have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP5 P, h30] at hmul; omega
      have hdvd := Sylow.card_dvd_index P; rwa [hidx] at hdvd
    have hn5_mod : Nat.card (Sylow 5 N) ≡ 1 [MOD 5] := card_sylow_modEq_one 5 N
    have hn5_cases : Nat.card (Sylow 5 N) = 1 ∨ Nat.card (Sylow 5 N) = 6 := by
      have hle := Nat.le_of_dvd (by omega) hn5_dvd
      have hpos : 0 < Nat.card (Sylow 5 N) := Nat.card_pos
      rw [Nat.ModEq] at hn5_mod; omega
    rcases hn5_cases with hn5_1 | hn5_6
    · have : Subsingleton (Sylow 5 N) := (Nat.card_eq_one_iff_unique.mp hn5_1).1
      obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := N)
      have hPchar : P.toSubgroup.Characteristic :=
        P.characteristic_of_normal P.normal_of_subsingleton
      let PK : Subgroup K := P.toSubgroup.map N.subtype
      have : PK.Normal := by
        constructor
        rintro x ⟨z, hz, rfl⟩ g
        let φ : MulAut N :=
          { toFun := fun n ↦ ⟨g * n.val * g⁻¹, hN.conj_mem n.val n.property g⟩
            invFun := fun n ↦ ⟨g⁻¹ * n.val * g, by simpa using hN.conj_mem n.val n.property g⁻¹⟩
            left_inv := fun n ↦ Subtype.ext (by group)
            right_inv := fun n ↦ Subtype.ext (by group)
            map_mul' := fun a b ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
        have hmemP : φ z ∈ P.toSubgroup := by
          have hfix := Subgroup.Characteristic.fixed hPchar φ
          exact Subgroup.mem_comap.mp (by rwa [hfix])
        exact ⟨φ z, hmemP, rfl⟩
      have hPK_card : Nat.card PK = 5 :=
        (Nat.card_congr (Subgroup.equivMapOfInjective P.toSubgroup N.subtype
          (Subgroup.subtype_injective N)).symm.toEquiv).trans (hP5 P)
      have hPK_nontriv : fixedPoints PK (Fin 6) ≠ _root_.Set.univ := by
        intro hfix
        have hbot : PK = ⊥ := eq_bot_iff.mpr fun x hx ↦ Subgroup.mem_bot.mpr
          (Subtype.ext (Equiv.ext fun a ↦
            (hfix ▸ Set.mem_univ a : a ∈ fixedPoints PK (Fin 6)) ⟨x, hx⟩))
        rw [hbot, Subgroup.card_bot] at hPK_card; omega
      have hPKtr : MulAction.IsPretransitive PK (Fin 6) :=
        hKprim.isQuasiPreprimitive.isPretransitive_of_normal (N := PK) hPK_nontriv
      have h6_dvd_5 : 6 ∣ 5 := by
        rw [← hPK_card]
        have horb := Nat.card_congr (MulAction.orbitEquivQuotientStabilizer PK (0 : Fin 6))
        have heq : Nat.card (MulAction.orbit PK (0 : Fin 6)) = 6 := by
          have := hPKtr; rw [MulAction.orbit_eq_univ]; simp
        rw [heq, ← Subgroup.index_eq_card] at horb
        have hdvd := Subgroup.index_dvd_card (stabilizer PK (0 : Fin 6))
        rwa [← horb] at hdvd
      omega
    · have hn3_dvd : Nat.card (Sylow 3 N) ∣ 10 := by
        obtain ⟨P⟩ := Sylow.nonempty (p := 3) (G := N)
        have hidx : P.toSubgroup.index = 10 := by
          have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP3 P, h30] at hmul; omega
        have hdvd := Sylow.card_dvd_index P; rwa [hidx] at hdvd
      have hn3_mod : Nat.card (Sylow 3 N) ≡ 1 [MOD 3] := card_sylow_modEq_one 3 N
      have hn3_1 : Nat.card (Sylow 3 N) = 1 := by
        by_contra hne1
        have hle := Nat.le_of_dvd (by omega) hn3_dvd
        have hpos : 0 < Nat.card (Sylow 3 N) := Nat.card_pos
        rw [Nat.ModEq] at hn3_mod
        have hn3_ge4 : 4 ≤ Nat.card (Sylow 3 N) := by omega
        have hS5_ge : 24 ≤ (Finset.univ.filter fun x : N ↦ orderOf x = 5).card := by
          have := card_sylow_mul_pred_le_card_orderOf_eq hP5
          rw [hn5_6] at this; exact this
        have hS3_ge : 8 ≤ (Finset.univ.filter fun x : N ↦ orderOf x = 3).card := by
          have := card_sylow_mul_pred_le_card_orderOf_eq hP3
          omega
        have hdisj53 : _root_.Disjoint (Finset.univ.filter fun x : N ↦ orderOf x = 5)
            (Finset.univ.filter fun x : N ↦ orderOf x = 3) := by
          rw [Finset.disjoint_left]
          intro x h5 h3
          have := (Finset.mem_filter.mp h5).2
          have := (Finset.mem_filter.mp h3).2
          omega
        have hsum_le : (Finset.univ.filter fun x : N ↦ orderOf x = 5).card +
            (Finset.univ.filter fun x : N ↦ orderOf x = 3).card ≤ 30 := by
          rw [← Finset.card_union_of_disjoint hdisj53]
          exact (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card, h30])
        omega
      exact hkill_uniq 3 hn3_1 (fun P ↦ Or.inr (Or.inl (hP3 P)))

/-- Every finite simple group of order `60` is isomorphic to `alternatingGroup (Fin 5)`. -/
theorem mulEquiv_alternatingGroup_fin_five_of_simple_card_60 {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  cases nonempty_fintype G
  have hidx_ge5 : ∀ M : Subgroup G, M ≠ ⊤ → 5 ≤ M.index := by
    intro M hMtop
    by_contra hlt
    let φ : G →* Perm (G ⧸ M) := MulAction.toPermHom G (G ⧸ M)
    have hker : φ.ker = ⊥ := by
      have := φ.normal_ker
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
      · exact hbot
      · exfalso
        have hle : (⊤ : Subgroup G) ≤ M := fun g _ ↦ by
          have hg : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
          have h1 : φ g (QuotientGroup.mk (1 : G) : G ⧸ M) = QuotientGroup.mk (1 : G) := by
            rw [MonoidHom.mem_ker.mp hg]; rfl
          have h2 : (QuotientGroup.mk g : G ⧸ M) = QuotientGroup.mk (1 : G) := by
            simpa [φ, MulAction.toPermHom_apply] using h1
          have h3 : g⁻¹ * 1 ∈ M := QuotientGroup.eq.mp h2
          simpa using M.inv_mem h3
        exact hMtop (top_le_iff.mp hle)
    have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
    have hdvd : Nat.card G ∣ Nat.card (Perm (G ⧸ M)) := by
      have hcard_eq : Nat.card G = Nat.card φ.range := Nat.card_congr (Equiv.ofBijective
        φ.rangeRestrict ⟨fun a b h ↦ hinj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩)
      rw [hcard_eq]
      exact Subgroup.card_subgroup_dvd_card φ.range
    have hcard_perm : Nat.card (Perm (G ⧸ M)) = (M.index).factorial := by
      rw [Nat.card_perm, ← Subgroup.index_eq_card]
    rw [hcard, hcard_perm] at hdvd
    have hle4 : M.index ≤ 4 := by omega
    interval_cases h : M.index <;> simp_all [Nat.factorial]
  have hex_idx5 : ∃ M : Subgroup G, M.index = 5 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    have hP2 : ∀ P : Sylow 2 G, Nat.card P = 4 := fun P ↦ by
      rw [P.card_eq_multiplicity, hcard]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 2) Nat.prime_two (by decide)
        (by decide) (by decide)
    have hP5 : ∀ P : Sylow 5 G, Nat.card P = 5 := fun P ↦ by
      rw [P.card_eq_multiplicity, hcard]
      exact pow_factorization_eq_of_dvd_of_not_dvd (k := 1) (by norm_num : Nat.Prime 5)
        (by decide) (by decide) (by decide)
    have hn2_dvd : Nat.card (Sylow 2 G) ∣ 15 := by
      obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
      have hidx : P.toSubgroup.index = 15 := by
        have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP2 P, hcard] at hmul; omega
      have hdvd := Sylow.card_dvd_index P; rwa [hidx] at hdvd
    have hn2_ge5 : 5 ≤ Nat.card (Sylow 2 G) := by
      obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
      rw [P.card_eq_index_normalizer]
      apply hidx_ge5
      intro htop
      have : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hbot | hptop
      · have := hP2 P; rw [hbot, Subgroup.card_bot] at this; omega
      · have := hP2 P; rw [hptop, Subgroup.card_top, hcard] at this; omega
    have hn2_cases : Nat.card (Sylow 2 G) = 5 ∨ Nat.card (Sylow 2 G) = 15 := by
      have hle := Nat.le_of_dvd (by omega) hn2_dvd
      interval_cases h : Nat.card (Sylow 2 G) <;> simp_all
    rcases hn2_cases with hn2_5 | hn2_15
    · obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
      exact ⟨Subgroup.normalizer (P : Set G), by rw [← P.card_eq_index_normalizer, hn2_5]⟩
    · have hn5_eq6 : Nat.card (Sylow 5 G) = 6 := by
        obtain ⟨P⟩ := Sylow.nonempty (p := 5) (G := G)
        have hidx : P.toSubgroup.index = 12 := by
          have hmul := Subgroup.card_mul_index P.toSubgroup; rw [hP5 P, hcard] at hmul; omega
        have hdvd : Nat.card (Sylow 5 G) ∣ 12 := by
          have := Sylow.card_dvd_index P; rwa [hidx] at this
        have hmod := card_sylow_modEq_one 5 G
        have hge5 : 5 ≤ Nat.card (Sylow 5 G) := by
          rw [P.card_eq_index_normalizer]
          apply hidx_ge5
          intro htop
          have : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp htop
          rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
          · have := hP5 P; rw [hb, Subgroup.card_bot] at this; omega
          · have := hP5 P; rw [ht, Subgroup.card_top, hcard] at this; omega
        have hle := Nat.le_of_dvd (by omega) hdvd
        rw [Nat.ModEq] at hmod
        interval_cases h : Nat.card (Sylow 5 G) <;> simp_all
      have hex_inter : ∃ P₁ P₂ : Sylow 2 G, P₁ ≠ P₂ ∧ (P₁.toSubgroup ⊓ P₂.toSubgroup) ≠ ⊥ := by
        by_contra hdisj_all
        push Not at hdisj_all
        let f2 : Sylow 2 G → Finset G := fun P ↦ (Finset.univ.filter (· ∈ P.toSubgroup)).erase 1
        have hf2_card : ∀ P : Sylow 2 G, (f2 P).card = 3 := fun P ↦ by
          have h1 : (1 : G) ∈ Finset.univ.filter (· ∈ P.toSubgroup) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, P.toSubgroup.one_mem⟩
          rw [Finset.card_erase_of_mem h1, ← Fintype.card_subtype,
            ← Nat.card_eq_fintype_card, hP2 P]
        have hf2_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow 2 G))) f2 := by
          intro P₁ _ P₂ _ hne
          change _root_.Disjoint (f2 P₁) (f2 P₂)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := Finset.mem_erase.mp hx1
          have h2 := Finset.mem_erase.mp hx2
          have hmem : x ∈ P₁.toSubgroup ⊓ P₂.toSubgroup :=
            ⟨(Finset.mem_filter.mp h1.2).2, (Finset.mem_filter.mp h2.2).2⟩
          rw [hdisj_all P₁ P₂ hne, Subgroup.mem_bot] at hmem
          exact h1.1 hmem
        have hS2_card : (Finset.univ.biUnion f2).card = 45 := by
          rw [Finset.card_biUnion hf2_disj, Finset.sum_congr rfl (fun P _ ↦ hf2_card P),
            Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, hn2_15]
        have hS5_ge : 24 ≤ (Finset.univ.filter fun x : G ↦ orderOf x = 5).card := by
          have := card_sylow_mul_pred_le_card_orderOf_eq hP5
          rw [hn5_eq6] at this; exact this
        have hdisj25 : _root_.Disjoint (Finset.univ.biUnion f2)
            (Finset.univ.filter fun x : G ↦ orderOf x = 5) := by
          rw [Finset.disjoint_left]
          intro x hx2 hx5
          obtain ⟨P2, _, hP2x⟩ := Finset.mem_biUnion.mp hx2
          have h1 := Finset.mem_erase.mp hP2x
          have hord5 : orderOf x = 5 := (Finset.mem_filter.mp hx5).2
          have hd2 := Subgroup.orderOf_dvd_natCard (s := P2.toSubgroup)
            (Finset.mem_filter.mp h1.2).2
          rw [hord5, hP2 P2] at hd2; omega
        have hsum_le : (Finset.univ.biUnion f2).card +
            (Finset.univ.filter fun x : G ↦ orderOf x = 5).card ≤ 60 := by
          rw [← Finset.card_union_of_disjoint hdisj25]
          exact (Finset.card_le_univ _).trans (by rw [← Nat.card_eq_fintype_card, hcard])
        omega
      obtain ⟨P₁, P₂, hPne, hDne⟩ := hex_inter
      let D : Subgroup G := P₁.toSubgroup ⊓ P₂.toSubgroup
      have hD_le1 : D ≤ P₁.toSubgroup := inf_le_left
      have hD_le2 : D ≤ P₂.toSubgroup := inf_le_right
      have hD_card : Nat.card D = 2 := by
        have hdvd : Nat.card D ∣ 4 := by
          rw [← hP2 P₁]; exact Subgroup.card_dvd_of_le hD_le1
        have hgt1 : 1 < Nat.card D := by
          by_contra hle
          exact hDne (Subgroup.eq_bot_of_card_eq D (le_antisymm (by omega) Nat.card_pos))
        have hlt4 : Nat.card D < 4 := by
          by_contra hge
          have h4 : Nat.card D = 4 := le_antisymm (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have heq1 := Subgroup.eq_of_le_of_card_ge hD_le1 (by rw [h4, hP2 P₁])
          have heq2 := Subgroup.eq_of_le_of_card_ge hD_le2 (by rw [h4, hP2 P₂])
          exact hPne (Sylow.ext (heq1.symm.trans heq2))
        have hle4 := Nat.le_of_dvd (by omega) hdvd
        interval_cases h : Nat.card D <;> simp_all
      have hle_norm : ∀ P : Sylow 2 G, D ≤ P.toSubgroup →
          P.toSubgroup ≤ Subgroup.normalizer (D : Set G) := by
        intro P hDP
        have hcardD : Nat.card (D.subgroupOf P.toSubgroup) = 2 :=
          (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hDP)).trans hD_card
        have hidx2 : (D.subgroupOf P.toSubgroup).index = 2 := by
          have hmul := Subgroup.card_mul_index (D.subgroupOf P.toSubgroup)
          rw [hcardD, hP2 P] at hmul; omega
        have hnorm := Subgroup.normal_of_index_eq_two hidx2
        intro g hg
        rw [Subgroup.mem_normalizer_iff]
        intro d
        constructor
        · intro hd
          exact hnorm.conj_mem ⟨d, hDP hd⟩ hd ⟨g, hg⟩
        · intro hd
          have h : (⟨g, hg⟩⁻¹ * ⟨g * d * g⁻¹, hDP hd⟩ * ⟨g, hg⟩ : P.toSubgroup) ∈
              D.subgroupOf P.toSubgroup := by
            simpa using hnorm.conj_mem ⟨g * d * g⁻¹, hDP hd⟩ hd ⟨g, hg⟩⁻¹
          rw [Subgroup.mem_subgroupOf] at h
          have hval : ((⟨g, hg⟩⁻¹ * ⟨g * d * g⁻¹, hDP hd⟩ * ⟨g, hg⟩ : P.toSubgroup) : G) = d := by
            change g⁻¹ * (g * d * g⁻¹) * g = d; group
          rwa [hval] at h
      have hP1_le := hle_norm P₁ hD_le1
      have hP2_le := hle_norm P₂ hD_le2
      have hND_ne_top : Subgroup.normalizer (D : Set G) ≠ ⊤ := by
        intro htop
        have : D.Normal := Subgroup.normalizer_eq_top_iff.mp htop
        rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D with hb | ht
        · rw [hb, Subgroup.card_bot] at hD_card; omega
        · rw [ht, Subgroup.card_top, hcard] at hD_card; omega
      have h4_dvd_ND : 4 ∣ Nat.card (Subgroup.normalizer (D : Set G)) := by
        rw [← hP2 P₁]; exact Subgroup.card_dvd_of_le hP1_le
      have h4_lt_ND : 4 < Nat.card (Subgroup.normalizer (D : Set G)) := by
        by_contra hle
        have h4 : Nat.card (Subgroup.normalizer (D : Set G)) = 4 :=
          le_antisymm (by omega) (Nat.le_of_dvd Nat.card_pos h4_dvd_ND)
        have heq1 := Subgroup.eq_of_le_of_card_ge hP1_le (by rw [h4, hP2 P₁])
        have heq2 := Subgroup.eq_of_le_of_card_ge hP2_le (by rw [h4, hP2 P₂])
        exact hPne (Sylow.ext (heq1.trans heq2.symm))
      have hND_idx_ge5 : 5 ≤ (Subgroup.normalizer (D : Set G)).index := hidx_ge5 _ hND_ne_top
      have hmul := Subgroup.card_mul_index (Subgroup.normalizer (D : Set G))
      rw [hcard] at hmul
      obtain ⟨k, hk⟩ := h4_dvd_ND
      rw [hk] at hmul
      have hND_idx : (Subgroup.normalizer (D : Set G)).index = 5 := by
        have hk2 : 2 ≤ k := by omega
        have h15 : k * (Subgroup.normalizer (D : Set G)).index = 15 := by
          have : 4 * (k * (Subgroup.normalizer (D : Set G)).index) = 4 * 15 := by
            calc 4 * (k * (Subgroup.normalizer (D : Set G)).index)
                = 4 * k * (Subgroup.normalizer (D : Set G)).index := by ring
              _ = 60 := hmul
              _ = 4 * 15 := by ring
          omega
        have hk_le3 : k ≤ 3 := by nlinarith
        interval_cases k <;> omega
      exact ⟨Subgroup.normalizer (D : Set G), hND_idx⟩
  obtain ⟨M, hMidx⟩ := hex_idx5
  have hQcard : Nat.card (G ⧸ M) = 5 := by rw [← Subgroup.index_eq_card, hMidx]
  let e : (G ⧸ M) ≃ Fin 5 := Finite.equivFinOfCardEq hQcard
  let pc : Perm (G ⧸ M) ≃* Perm (Fin 5) :=
    { toEquiv := Equiv.permCongr e
      map_mul' := fun a b ↦ by ext x; simp [Equiv.permCongr_apply] }
  let φ : G →* Perm (Fin 5) := pc.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ M))
  have hker : φ.ker = ⊥ := by
    have := φ.normal_ker
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker with hbot | htop
    · exact hbot
    · exfalso
      have hMtop : M = ⊤ := top_le_iff.mp fun g _ ↦ by
        have hg : g ∈ φ.ker := htop ▸ Subgroup.mem_top g
        have h2 : pc (MulAction.toPermHom G (G ⧸ M) g) = 1 := MonoidHom.mem_ker.mp hg
        have h4 : MulAction.toPermHom G (G ⧸ M) g = 1 := pc.injective (by simpa using h2)
        have h1 : MulAction.toPermHom G (G ⧸ M) g (QuotientGroup.mk (1 : G)) =
            QuotientGroup.mk (1 : G) := by rw [h4]; rfl
        have h3 : (QuotientGroup.mk g : G ⧸ M) = QuotientGroup.mk (1 : G) := by
          simpa [MulAction.toPermHom_apply] using h1
        have h5 : g⁻¹ * 1 ∈ M := QuotientGroup.eq.mp h3
        simpa using M.inv_mem h5
      rw [hMtop, Subgroup.index_top] at hMidx
      omega
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
  have hle_alt : φ.range ≤ alternatingGroup (Fin 5) := by
    intro σ hσ
    by_contra hnot
    let Kker : Subgroup G := (Perm.sign.comp φ).ker
    have := (Perm.sign.comp φ).normal_ker
    have hKne_top : Kker ≠ ⊤ := by
      intro htop
      obtain ⟨g, rfl⟩ := hσ
      have hg : g ∈ Kker := htop ▸ Subgroup.mem_top g
      exact hnot (mem_alternatingGroup.mpr (MonoidHom.mem_ker.mp hg))
    have hKbot : Kker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal Kker).resolve_right hKne_top
    have hinj_sign : Function.Injective (Perm.sign.comp φ) :=
      (MonoidHom.ker_eq_bot_iff _).mp hKbot
    have hle2 : Nat.card G ≤ Nat.card (ℤˣ) := Nat.card_le_card_of_injective _ hinj_sign
    have hZ2 : Nat.card (ℤˣ) = 2 := by
      have e2 : ℤˣ ≃ Bool :=
        { toFun := fun u ↦ decide (u = 1)
          invFun := fun b ↦ if b then 1 else -1
          left_inv := fun u ↦ by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
          right_inv := fun b ↦ by cases b <;> decide }
      rw [Nat.card_congr e2]; simp
    rw [hcard, hZ2] at hle2
    omega
  let ψ : G →* alternatingGroup (Fin 5) := φ.codRestrict (alternatingGroup (Fin 5))
    fun g ↦ hle_alt ⟨g, rfl⟩
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ hinj (congrArg Subtype.val hab)
  have hA5_card : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    have hmul := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at hmul
    have hfac : (5 : ℕ).factorial = 120 := by decide
    rw [hfac] at hmul; omega
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr
      ⟨hψ_inj, by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard, hA5_card]⟩
  exact ⟨MulEquiv.ofBijective ψ hψ_bij⟩

end DegreeSixA5

end Equiv.Perm

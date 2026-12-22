module

public import PaperLib.GroupTheory.Coxeter.MaxDihedral
public import PaperLib.GroupTheory.Coxeter.ShortInversion

import TauCeti.GroupTheory.Coxeter.Matsumoto

/-!
# Inversion Sets and Bruhat Chains in Maximal Dihedral Reflection Subgroups

Let `cs : CoxeterSystem M W` be an arbitrary Coxeter system on a group `W` with simple reflections
indexed by `B`, acting on `B →₀ ℝ` via `cs.geometricRepresentation` with canonical symmetric
bilinear form `M.geometricForm`. Building on `PaperLib.GroupTheory.Coxeter.MaxDihedral` and
`PaperLib.GroupTheory.Coxeter.ShortInversion` without any finiteness hypothesis on `B` or `W`,
this module establishes two core results on maximal dihedral reflection subgroups:

1. **Conical description of inversion sets (`prop:InvMDRG`)**: for any maximal dihedral reflection
   subgroup `H` and any non-identity element `u : H`, there exist a canonical simple root
   `α ∈ cs.canonicalSimpleRoots H` and a positive root `β ∈ cs.posSubRoots H` such that
   `cs.rootInversions u.1 ∩ cs.posSubRoots H = cs.posGeometricRoots ∩ span ℝ≥0 {α, β}`
   (equivalently `cs.rootCone {α, β}`).
2. **Bruhat-chain generator criterion (`lem:BruhatKey`)**: if `z : W`, `s : B`, and a reflection
   `t = s_β` satisfy `z < s_s z < t s_s z < s_s t s_s z` in Bruhat order with
   `cs.length (t * (cs.simple s * z)) = cs.length (cs.simple s * z) + 1`, then
   `cs.canonicalGenerators (cs.maxDihedralSubgroup (Finsupp.single s 1) β.1) = {cs.simple s, t}`
   and `cs.length (cs.simple s * t * cs.simple s) + 2 ≠ cs.length t`.
3. **Non-vacuity witnesses**: explicit witnesses on `CoxeterMatrix.infiniteDihedral` actively
   exercising both main theorems on nontrivial elements and chains.

## Main declarations

* `CoxeterSystem.exists_rootInversions_inter_posSubRoots_eq_nnrealSpan`
* `CoxeterSystem.exists_rootInversions_inter_posSubRoots_eq_rootCone`
* `CoxeterSystem.canonicalGenerators_maxDihedralSubgroup_of_bruhat_chain`
* `CoxeterSystem.maxDihedralInversions_infiniteDihedral_witness`

## References

* Matthew Dyer, Christophe Hohlweg, Susanna Fishel, Alice Mark, *Shi arrangements and low
  elements in Coxeter groups*, arXiv:2303.16569 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped NNReal

namespace CoxeterSystem

section Helpers

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Two distinct positive geometric roots are never collinear. -/
private lemma not_collinear_of_posGeometricRoots_ne {α β : B →₀ ℝ}
    (hα : α ∈ cs.posGeometricRoots) (hβ : β ∈ cs.posGeometricRoots) (hne : α ≠ β) :
    ¬ ∃ c : ℝ, β = c • α := by
  rintro ⟨c, rfl⟩
  have hαm := cs.mem_posGeometricRoots.mp hα
  have hβm := cs.mem_posGeometricRoots.mp hβ
  have h1 := cs.geometricForm_self_of_mem_geometricRoots hαm.1
  have h2 := cs.geometricForm_self_of_mem_geometricRoots hβm.1
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h1, mul_one] at h2
  rcases mul_self_eq_one_iff.mp h2 with rfl | rfl
  · rw [one_smul] at hne; exact hne rfl
  · rw [neg_one_smul] at hβm
    exact lt_asymm hαm.2 (neg_pos.mp hβm.2)

/-- Introduction wrapper for `CoxeterSystem.IsReduced`. -/
private lemma isReduced_of_length_eq {ω : List B} (h : cs.length (cs.wordProd ω) = ω.length) :
    cs.IsReduced ω := h

/-- In a rank-`2` Coxeter system, `cs.length u < cs.length v` implies `cs.BruhatLT u v`. -/
private lemma rankTwo_bruhatLT_of_length_lt {i₁ i₂ : B} (hi12 : i₁ ≠ i₂)
    (hB : ∀ k : B, k = i₁ ∨ k = i₂) {u v : W} (huv : cs.length u < cs.length v) :
    cs.BruhatLT u v := by
  obtain ⟨ω₁, hred₁, hprod₁⟩ := cs.exists_isReduced u
  obtain ⟨ω₂, hred₂, hprod₂⟩ := cs.exists_isReduced v
  have hsub : ∀ {n m : ℕ} {a b c d : B},
      n < m → (a = i₁ ∧ b = i₂ ∨ a = i₂ ∧ b = i₁) →
      (c = i₁ ∧ d = i₂ ∨ c = i₂ ∧ d = i₁) →
      (alternatingWord a b n).Sublist (alternatingWord c d m) := by
    intro n m
    induction m generalizing n with
    | zero => intro _ _ _ _ h; omega
    | succ m ih =>
      intro a b c d hlt hab hcd
      rcases Nat.eq_zero_or_pos n with rfl | hnpos
      · simp [alternatingWord]
      · rw [alternatingWord_succ, List.concat_eq_append]
        by_cases hbd : b = d
        · subst hbd
          have hac : a = c := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hcd with ⟨rfl, h⟩ | ⟨rfl, h⟩
            · rfl
            · exact absurd h.symm hi12
            · exact absurd h hi12
            · rfl
          subst hac
          obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
          rw [alternatingWord_succ, List.concat_eq_append]
          exact (ih (Nat.lt_of_succ_lt_succ hlt) (by tauto) (by tauto)).append
            (List.Sublist.refl [b])
        · have hbc : b = c := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          have had : a = d := by
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          subst hbc; subst had
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hlt' | rfl
          · exact (ih hlt' (by tauto) (by tauto)).trans (List.sublist_append_left _ _)
          · exact List.sublist_append_left _ _
  have hlen₁ : ω₁.length = cs.length u := by rw [hprod₁, hred₁.eq]
  have hlen₂ : ω₂.length = cs.length v := by rw [hprod₂, hred₂.eq]
  have hsubω : ω₁.Sublist ω₂ := by
    rcases cs.eq_alternatingWord_or_of_isReduced hred₁ (fun k _ ↦ hB k) with h₁ | h₁ <;>
      rcases cs.eq_alternatingWord_or_of_isReduced hred₂ (fun k _ ↦ hB k) with h₂ | h₂ <;>
      rw [h₁, h₂] <;> exact hsub (by omega) (by tauto) (by tauto)
  refine cs.bruhatLT_iff.mpr ⟨?_, fun h ↦ by rw [h] at huv; omega⟩
  simpa [hprod₁, hprod₂] using cs.bruhatLE_wordProd_of_sublist hred₂ hsubω

/-- In a rank-`2` Coxeter system, two reduced words of equal length with the same first letter are
identical. -/
private lemma rankTwo_eq_of_length_eq_of_isReduced_cons {i₁ i₂ : B}
    (hB : ∀ k : B, k = i₁ ∨ k = i₂) {w₁ w₂ : W} {k : B}
    (hlen : cs.length w₁ = cs.length w₂)
    (h1 : ∃ σ₁, cs.IsReduced (k :: σ₁) ∧ cs.wordProd (k :: σ₁) = w₁)
    (h2 : ∃ σ₂, cs.IsReduced (k :: σ₂) ∧ cs.wordProd (k :: σ₂) = w₂) :
    w₁ = w₂ := by
  obtain ⟨σ₁, hred₁, hprod₁⟩ := h1
  obtain ⟨σ₂, hred₂, hprod₂⟩ := h2
  have hlist_eq : ∀ {n : ℕ} {l₁ l₂ : List B},
      l₁.length = n → l₂.length = n → cs.IsReduced l₁ → cs.IsReduced l₂ →
      l₁.head? = l₂.head? → l₁ = l₂ := by
    intro n
    induction n with
    | zero =>
      intro l₁ l₂ hl1 hl2 _ _ _
      rw [List.eq_nil_of_length_eq_zero hl1, List.eq_nil_of_length_eq_zero hl2]
    | succ n ih =>
      intro l₁ l₂ hl1 hl2 hr₁ hr₂ hhead
      rcases l₁ with _ | ⟨a₁, t₁⟩; · simp at hl1
      rcases l₂ with _ | ⟨a₂, t₂⟩; · simp at hl2
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      congr 1
      rcases n with _ | n'
      · have ht1 : t₁ = [] := List.eq_nil_of_length_eq_zero (by simpa using hl1)
        have ht2 : t₂ = [] := List.eq_nil_of_length_eq_zero (by simpa using hl2)
        rw [ht1, ht2]
      · rcases t₁ with _ | ⟨b₁, u₁⟩; · simp at hl1
        rcases t₂ with _ | ⟨b₂, u₂⟩; · simp at hl2
        have hne1 : a₁ ≠ b₁ := (List.isChain_cons_cons.mp hr₁.isChain_ne).1
        have hne2 : a₁ ≠ b₂ := (List.isChain_cons_cons.mp hr₂.isChain_ne).1
        have hb_eq : b₁ = b₂ := by
          rcases hB a₁ with rfl | rfl <;> rcases hB b₁ with rfl | rfl <;>
            rcases hB b₂ with rfl | rfl
          · exact absurd rfl hne1
          · exact absurd rfl hne1
          · exact absurd rfl hne2
          · rfl
          · rfl
          · exact absurd rfl hne2
          · exact absurd rfl hne1
          · exact absurd rfl hne1
        exact ih (by simpa using hl1) (by simpa using hl2)
          (by simpa [List.drop_one] using hr₁.drop 1)
          (by simpa [List.drop_one] using hr₂.drop 1) (by simp [hb_eq])
  have heqL := hlist_eq (n := cs.length w₁)
    (by rw [← hred₁.eq, hprod₁]) (by rw [← hred₂.eq, hprod₂, hlen]) hred₁ hred₂ rfl
  rw [← hprod₁, ← hprod₂, heqL]

end Helpers

section MaximalDihedralInversions

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Inversion sets in a maximal dihedral reflection subgroup (`prop:InvMDRG`): for a maximal
dihedral reflection subgroup `H` and any non-identity `u : H`, there exist
`α ∈ cs.canonicalSimpleRoots H` and `β ∈ cs.posSubRoots H` such that
`cs.rootInversions u.1 ∩ cs.posSubRoots H = cs.posGeometricRoots ∩ Submodule.span ℝ≥0 {α, β}`. -/
theorem exists_rootInversions_inter_posSubRoots_eq_nnrealSpan {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) {u : H} (hu : u ≠ 1) :
    ∃ α ∈ cs.canonicalSimpleRoots H, ∃ β ∈ cs.posSubRoots H,
      cs.rootInversions u.val ∩ cs.posSubRoots H =
        cs.posGeometricRoots ∩
          (Submodule.span ℝ≥0 ({α, β} : Set (B →₀ ℝ)) : Set (B →₀ ℝ)) := by
  let csH := cs.reflectionSubgroupSystem hH.1.1
  obtain ⟨s₁, s₂, hs12, hcan⟩ := Set.ncard_eq_two.mp hH.1.2
  have hs1R : cs.IsReflection s₁ := (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1
  have hs2R : cs.IsReflection s₂ := (cs.mem_canonicalGenerators.mp (by rw [hcan]; simp)).1
  let i₁ : cs.canonicalGenerators H := ⟨s₁, by rw [hcan]; simp⟩
  let i₂ : cs.canonicalGenerators H := ⟨s₂, by rw [hcan]; simp⟩
  have hB : ∀ k : cs.canonicalGenerators H, k = i₁ ∨ k = i₂ := fun k ↦ by
    have hk : k.val ∈ ({s₁, s₂} : Set W) := hcan ▸ k.property
    rcases hk with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  let δ₁ := cs.reflectionOfPosRoot.symm ⟨s₁, hs1R⟩
  let δ₂ := cs.reflectionOfPosRoot.symm ⟨s₂, hs2R⟩
  have hδ₁ : (cs.reflectionOfPosRoot δ₁).val = s₁ := by simp [δ₁]
  have hδ₂ : (cs.reflectionOfPosRoot δ₂).val = s₂ := by simp [δ₂]
  have hδne : δ₁.val ≠ δ₂.val := fun h ↦ hs12 (by rw [← hδ₁, ← hδ₂, Subtype.ext h])
  have hΔ : cs.canonicalSimpleRoots H = {δ₁.val, δ₂.val} := by
    ext γ
    simp only [cs.mem_canonicalSimpleRoots, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hγ, hγc⟩ ↦ ?_, ?_⟩
    · rw [hcan] at hγc
      rcases hγc with h | h
      · left
        exact congrArg Subtype.val
          (cs.reflectionOfPosRoot.injective (Subtype.ext (h.trans hδ₁.symm)))
      · right
        exact congrArg Subtype.val
          (cs.reflectionOfPosRoot.injective (Subtype.ext (h.trans hδ₂.symm)))
    · rintro (rfl | rfl)
      · exact ⟨δ₁.property, by rw [hδ₁, hcan]; simp⟩
      · exact ⟨δ₂.property, by rw [hδ₂, hcan]; simp⟩
  have hmax_pos := (cs.isMaxDihedralReflectionSubgroup_iff_posSubRoots_eq_span hH.1).mp hH
  have hcone_H := cs.posSubRoots_subset_nnrealSpan_canonicalSimpleRoots hH.1
  -- Helper: if `x ∈ H` and `γ ∈ posSubRoots H` has `x⁻¹(γ) < 0`, then `-x⁻¹(γ) ∈ posSubRoots H`.
  have hneg_inv_mem (x : H) {γ : B →₀ ℝ} (hγ : γ ∈ cs.posSubRoots H)
      (hneg : cs.geometricRepresentation x.val⁻¹ γ < 0) :
      -cs.geometricRepresentation x.val⁻¹ γ ∈ cs.posSubRoots H := by
    have hroot : -cs.geometricRepresentation x.val⁻¹ γ ∈ cs.geometricRoots :=
      cs.neg_mem_geometricRoots_iff.mpr
        ((cs.geometricRepresentation_apply_mem_geometricRoots_iff x.val⁻¹).mpr
          (cs.mem_posGeometricRoots.mp hγ.1).1)
    have hpos : -cs.geometricRepresentation x.val⁻¹ γ ∈ cs.posGeometricRoots :=
      cs.mem_posGeometricRoots.mpr ⟨hroot, neg_pos.mpr hneg⟩
    refine ⟨hpos, ?_⟩
    obtain ⟨w₀, j₀, hw₀⟩ := cs.mem_geometricRoots.mp (cs.mem_posGeometricRoots.mp hγ.1).1
    have horb :
        cs.geometricRepresentation (x.val⁻¹ * w₀ * cs.simple j₀) (Finsupp.single j₀ 1) =
          -cs.geometricRepresentation x.val⁻¹ γ := by
      rw [cs.geometricRepresentation_mul_simple_single, map_mul, mul_apply_eq_comp, hw₀]
    rw [cs.reflectionOfPosRoot_coe_of_eq horb, mul_inv_rev, mul_inv_rev, cs.inv_simple]
    have hsγ : (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val = w₀ * cs.simple j₀ * w₀⁻¹ :=
      cs.reflectionOfPosRoot_coe_of_eq hw₀
    have heq :
        x.val⁻¹ * w₀ * cs.simple j₀ * cs.simple j₀ * (cs.simple j₀ * (w₀⁻¹ * (x.val⁻¹)⁻¹)) =
          x.val⁻¹ * (cs.reflectionOfPosRoot ⟨γ, hγ.1⟩).val * x.val := by
      rw [hsγ]
      calc
        x.val⁻¹ * w₀ * cs.simple j₀ * cs.simple j₀ * (cs.simple j₀ * (w₀⁻¹ * (x.val⁻¹)⁻¹))
            = x.val⁻¹ * w₀ * (cs.simple j₀ * cs.simple j₀ * cs.simple j₀) * w₀⁻¹ * x.val := by group
        _ = _ := by rw [cs.simple_mul_simple_self, one_mul]; group
    rw [heq]
    exact mul_mem (mul_mem (inv_mem x.property) hγ.2) x.property
  -- Case 1: Both `δ₁` and `δ₂` are in `rootInversions u.1`.
  by_cases hboth : δ₁.val ∈ cs.rootInversions u.val ∧ δ₂.val ∈ cs.rootInversions u.val
  · refine ⟨δ₁.val, by rw [hΔ]; simp, δ₂.val,
      cs.canonicalSimpleRoots_subset_posSubRoots H (by rw [hΔ]; simp), ?_⟩
    ext γ
    simp only [Set.mem_inter_iff]
    refine ⟨fun ⟨_, hγH⟩ ↦ ⟨hγH.1, hΔ ▸ hcone_H hγH⟩, fun ⟨hγpos, hγcone⟩ ↦ ?_⟩
    have hγspan : γ ∈ Submodule.span ℝ (cs.canonicalSimpleRoots H) := by
      rw [hΔ]
      rw [SetLike.mem_coe, Submodule.mem_span_pair] at hγcone
      obtain ⟨p, q, hpq⟩ := hγcone
      rw [← hpq, Submodule.mem_span_pair]
      exact ⟨(p : ℝ), (q : ℝ), rfl⟩
    have hγH : γ ∈ cs.posSubRoots H := by rw [hmax_pos]; exact ⟨hγpos, hγspan⟩
    refine ⟨cs.mem_rootInversions.mpr ⟨hγpos, cs.mem_negGeometricRoots.mpr
      ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff u.val⁻¹).mpr
        (cs.mem_posGeometricRoots.mp hγpos).1, ?_⟩⟩, hγH⟩
    rw [SetLike.mem_coe, Submodule.mem_span_pair] at hγcone
    obtain ⟨p, q, hpq⟩ := hγcone
    change (p : ℝ) • δ₁.val + (q : ℝ) • δ₂.val = γ at hpq
    have h1neg := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hboth.1).2).2
    have h2neg := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hboth.2).2).2
    rw [← hpq, map_add, map_smul, map_smul]
    rcases eq_or_lt_of_le (NNReal.coe_nonneg p) with hp0 | hppos
    · rcases eq_or_lt_of_le (NNReal.coe_nonneg q) with hq0 | hqpos
      · exfalso
        have : γ = 0 := by rw [← hpq]; simp [← hp0, ← hq0]
        exact (cs.mem_posGeometricRoots.mp hγpos).2.ne' this
      · rw [← hp0, zero_smul, zero_add]; exact smul_neg_of_pos_of_neg hqpos h2neg
    · exact add_neg_of_neg_of_nonpos (smul_neg_of_pos_of_neg hppos h1neg)
        (smul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg q) h2neg.le)
  -- Case 2: At most one of `δ₁, δ₂` is in `rootInversions u.1`.
  obtain ⟨a, haL⟩ := csH.exists_leftDescent_of_ne_one hu
  obtain ⟨c, hcR⟩ := csH.exists_rightDescent_of_ne_one hu
  let α : cs.posGeometricRoots :=
    cs.reflectionOfPosRoot.symm ⟨a.val, (cs.mem_canonicalGenerators.mp a.property).1⟩
  let γc : cs.posGeometricRoots :=
    cs.reflectionOfPosRoot.symm ⟨c.val, (cs.mem_canonicalGenerators.mp c.property).1⟩
  have hα_coe : (cs.reflectionOfPosRoot α).val = a.val := by simp [α]
  have hγc_coe : (cs.reflectionOfPosRoot γc).val = c.val := by simp [γc]
  have hαΔ : α.val ∈ cs.canonicalSimpleRoots H :=
    (cs.mem_canonicalSimpleRoots_iff α).mpr (hα_coe.symm ▸ a.property)
  have hγcΔ : γc.val ∈ cs.canonicalSimpleRoots H :=
    (cs.mem_canonicalSimpleRoots_iff γc).mpr (hγc_coe.symm ▸ c.property)
  have hother (x : cs.posGeometricRoots) (hx : x.val ∈ cs.canonicalSimpleRoots H) :
      ∃ y : cs.posGeometricRoots, y.val ∈ cs.canonicalSimpleRoots H ∧ x.val ≠ y.val ∧
        cs.canonicalSimpleRoots H = {x.val, y.val} := by
    rw [hΔ] at hx ⊢
    rcases hx with h | h
    · exact ⟨δ₂, Or.inr rfl, h ▸ hδne, by rw [h]⟩
    · exact ⟨δ₁, Or.inl rfl, h ▸ hδne.symm, by rw [h, Set.pair_comm]⟩
  obtain ⟨α', hα'Δ, hα_ne_α', hΔ_α⟩ := hother α hαΔ
  obtain ⟨γd, hγdΔ, hγc_ne_γd, hΔ_c⟩ := hother γc hγcΔ
  have hα_inv : α.val ∈ cs.rootInversions u.val := by
    have ha_in : a.val ∈ cs.subLeftInversions H u.val := by
      rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 u]
      exact ⟨csH.simple a, csH.mem_leftInversions.mpr ⟨csH.isReflection_simple a,
        by have := csH.isLeftDescent_iff.mp haL; omega⟩,
        cs.reflectionSubgroupSystem_simple hH.1.1 a⟩
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff u.val α).mp
      (hα_coe.symm ▸ (cs.mem_subLeftInversions.mp ha_in).1)
  have huinv_α_neg : cs.geometricRepresentation u.val⁻¹ α.val < 0 :=
    (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hα_inv).2).2
  have hγc_inv_uinv : γc.val ∈ cs.rootInversions u.val⁻¹ := by
    have hcL : csH.IsLeftDescent u⁻¹ c := csH.isLeftDescent_inv_iff.mpr hcR
    have hc_in : c.val ∈ cs.subLeftInversions H u.val⁻¹ := by
      change c.val ∈ cs.subLeftInversions H (u⁻¹).val
      rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 u⁻¹]
      exact ⟨csH.simple c, csH.mem_leftInversions.mpr ⟨csH.isReflection_simple c,
        by have := csH.isLeftDescent_iff.mp hcL; omega⟩,
        cs.reflectionSubgroupSystem_simple hH.1.1 c⟩
    exact (cs.mem_leftInversions_reflectionOfPosRoot_iff u.val⁻¹ γc).mp
      (hγc_coe.symm ▸ (cs.mem_subLeftInversions.mp hc_in).1)
  have hu_γc_neg : cs.geometricRepresentation u.val γc.val < 0 := by
    have h := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγc_inv_uinv).2).2
    rwa [inv_inv] at h
  set β := -cs.geometricRepresentation u.val γc.val
  have hβH : β ∈ cs.posSubRoots H := by
    have h := hneg_inv_mem u⁻¹ (cs.canonicalSimpleRoots_subset_posSubRoots H hγcΔ)
      (by simpa using hu_γc_neg)
    simpa [β] using h
  have huinv_β_eq : cs.geometricRepresentation u.val⁻¹ β = -γc.val := by
    simp [β, map_neg, Representation.inv_self_apply]
  have huinv_β_neg : cs.geometricRepresentation u.val⁻¹ β < 0 := by
    rw [huinv_β_eq]; exact neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp γc.property).2
  refine ⟨α.val, hαΔ, β, hβH, ?_⟩
  ext γ
  simp only [Set.mem_inter_iff]
  refine ⟨fun ⟨hγinv, hγH⟩ ↦ ⟨hγH.1, ?_⟩, fun ⟨hγpos, hγcone⟩ ↦ ?_⟩
  · -- Direction `⇒`: `γ ∈ rootInversions u.1 ∩ posSubRoots H → γ ∈ span ℝ≥0 {α, β}`.
    by_cases hβα : β = α.val
    · have hu_eq_a : u = csH.simple a := by
        by_contra hu_ne_a
        let v : H := csH.simple a * u
        have hv_ne : v ≠ 1 := fun h ↦ hu_ne_a (by
          have := congrArg (fun z : H ↦ csH.simple a * z) h
          simpa [v, ← mul_assoc, csH.simple_mul_simple_self] using this)
        have hv_val : v.val = a.val * u.val := by
          change (csH.simple a * u).val = a.val * u.val
          rw [Subgroup.coe_mul, cs.reflectionSubgroupSystem_simple hH.1.1 a]
        have hv_γc : cs.geometricRepresentation v.val γc.val = α.val := by
          have : cs.geometricRepresentation u.val γc.val = -α.val := by
            have := congrArg Neg.neg hβα; simpa [β] using this
          rw [hv_val, map_mul, mul_apply_eq_comp, this, map_neg, ← hα_coe,
            cs.geometricRepresentation_reflectionOfPosRoot_apply α α.val,
            cs.geometricForm_self_of_mem_geometricRoots (cs.mem_posGeometricRoots.mp α.property).1]
          module
        have hv_γd_neg : cs.geometricRepresentation v.val γd.val < 0 := by
          have hroot : cs.geometricRepresentation v.val γd.val ∈ cs.geometricRoots :=
            (cs.geometricRepresentation_apply_mem_geometricRoots_iff v.val).mpr
              (cs.mem_posGeometricRoots.mp γd.property).1
          refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_left fun hpos ↦ hv_ne ?_
          have hvinv_min : v.val⁻¹ ∈ cs.minRightCosetReps H := by
            rw [cs.mem_minRightCosetReps_iff_forall_canonicalGenerators hH.1.1]
            intro s hs
            let ξ := cs.reflectionOfPosRoot.symm ⟨s, (cs.mem_canonicalGenerators.mp hs).1⟩
            have hξ : (cs.reflectionOfPosRoot ξ).val = s := by simp [ξ]
            have hξΔ : ξ.val ∈ cs.canonicalSimpleRoots H :=
              (cs.mem_canonicalSimpleRoots_iff ξ).mpr (hξ.symm ▸ hs)
            rw [hΔ_c] at hξΔ
            have hvξ_pos : cs.geometricRepresentation v.val ξ.val ∈ cs.posGeometricRoots := by
              rcases hξΔ with h | h
              · rw [h, hv_γc]; exact α.property
              · rw [h]; exact cs.mem_posGeometricRoots.mpr ⟨hroot, hpos⟩
            have hnot_inv : ξ.val ∉ cs.rootInversions v.val⁻¹ := fun hinv ↦ by
              have hn := (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hinv).2).2
              rw [inv_inv] at hn
              exact lt_asymm (cs.mem_posGeometricRoots.mp hvξ_pos).2 hn
            rcases lt_or_gt_of_ne
                ((cs.mem_canonicalGenerators.mp hs).1.length_mul_right_ne v.val⁻¹) with h | h
            · exact absurd ((cs.mem_leftInversions_reflectionOfPosRoot_iff v.val⁻¹ ξ).mp
                (hξ.symm ▸ cs.mem_leftInversions.mpr
                  ⟨(cs.mem_canonicalGenerators.mp hs).1, h⟩))
                hnot_inv
            · exact h
          have hlen0 : csH.length v⁻¹ = 0 := by
            rw [cs.reflectionSubgroupSystem_length]
            change (cs.subLeftInversions H v.val⁻¹).ncard = 0
            rw [cs.mem_minRightCosetReps.mp hvinv_min, Set.ncard_empty]
          exact inv_eq_one.mp (csH.length_eq_zero_iff.mp hlen0)
        have hneg_vγd_H : -cs.geometricRepresentation v.val γd.val ∈ cs.posSubRoots H := by
          have h := hneg_inv_mem v⁻¹ (cs.canonicalSimpleRoots_subset_posSubRoots H hγdΔ)
            (by simpa using hv_γd_neg)
          simpa using h
        have hneg_vγd_ne : -cs.geometricRepresentation v.val γd.val ≠ α.val := fun heq ↦ by
          rw [← hv_γc, ← map_neg] at heq
          have h := congrArg (cs.geometricRepresentation v.val⁻¹) heq
          simp only [Representation.inv_self_apply] at h
          exact lt_asymm (cs.mem_posGeometricRoots.mp γc.property).2
            (h ▸ neg_lt_zero.mpr (cs.mem_posGeometricRoots.mp γd.property).2)
        have hu_γd_neg : cs.geometricRepresentation u.val γd.val < 0 := by
          have hs_pos :
              0 < cs.geometricRepresentation a.val (-cs.geometricRepresentation v.val γd.val) := by
            have hroot :
                cs.geometricRepresentation a.val (-cs.geometricRepresentation v.val γd.val) ∈
                  cs.geometricRoots :=
              (cs.geometricRepresentation_apply_mem_geometricRoots_iff a.val).mpr
                (cs.mem_posGeometricRoots.mp hneg_vγd_H.1).1
            refine (cs.pos_or_neg_of_mem_geometricRoots hroot).resolve_right fun hneg ↦ ?_
            have hinv : -cs.geometricRepresentation v.val γd.val ∈
                cs.rootInversions a.val ∩ cs.posSubRoots H :=
              ⟨cs.mem_rootInversions.mpr ⟨hneg_vγd_H.1, cs.mem_negGeometricRoots.mpr
                ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff a.val⁻¹).mpr
                  (cs.mem_posGeometricRoots.mp hneg_vγd_H.1).1,
                  by rwa [(cs.mem_canonicalGenerators.mp a.property).1.inv]⟩⟩, hneg_vγd_H⟩
            have hEq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter α).mp hαΔ
            rw [hα_coe] at hEq
            rw [hEq, Set.mem_singleton_iff] at hinv
            exact hneg_vγd_ne hinv
          have hu_eq : u.val = a.val * v.val := by
            rw [hv_val, ← mul_assoc, (cs.mem_canonicalGenerators.mp a.property).1.mul_self, one_mul]
          rw [hu_eq, map_mul, mul_apply_eq_comp]
          have : -(cs.geometricRepresentation a.val (cs.geometricRepresentation v.val γd.val)) =
              cs.geometricRepresentation a.val (-cs.geometricRepresentation v.val γd.val) := by
            rw [map_neg]
          exact neg_pos.mp (this.symm ▸ hs_pos)
        have huinv_both : ∀ k : cs.canonicalGenerators H, csH.IsLeftDescent u⁻¹ k := by
          intro k
          let ξ := cs.reflectionOfPosRoot.symm ⟨k.val, (cs.mem_canonicalGenerators.mp k.property).1⟩
          have hξ : (cs.reflectionOfPosRoot ξ).val = k.val := by simp [ξ]
          have hξΔ : ξ.val ∈ cs.canonicalSimpleRoots H :=
            (cs.mem_canonicalSimpleRoots_iff ξ).mpr (hξ.symm ▸ k.property)
          rw [hΔ_c] at hξΔ
          have hξneg : cs.geometricRepresentation u.val ξ.val < 0 := by
            rcases hξΔ with h | h <;> [exact h ▸ hu_γc_neg; exact h ▸ hu_γd_neg]
          have hξinv : ξ.val ∈ cs.rootInversions u.val⁻¹ :=
            cs.mem_rootInversions.mpr ⟨ξ.property, cs.mem_negGeometricRoots.mpr
              ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff (u.val⁻¹)⁻¹).mpr
                (cs.mem_posGeometricRoots.mp ξ.property).1, by simpa using hξneg⟩⟩
          have hk_sub : k.val ∈ cs.subLeftInversions H (u⁻¹).val :=
            cs.mem_subLeftInversions.mpr
              ⟨hξ ▸ (cs.mem_leftInversions_reflectionOfPosRoot_iff u.val⁻¹ ξ).mpr hξinv,
                (cs.mem_canonicalGenerators.mp k.property).2.1⟩
          rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 u⁻¹] at hk_sub
          obtain ⟨t, ht_inv, ht_eq⟩ := hk_sub
          have ht_k : t = csH.simple k :=
            Subtype.ext (ht_eq.trans (cs.reflectionSubgroupSystem_simple hH.1.1 k).symm)
          rw [ht_k, csH.mem_leftInversions] at ht_inv
          exact csH.isLeftDescent_iff.mpr (by
            have hlt := ht_inv.2
            rcases csH.length_simple_mul u⁻¹ k with h | h <;> omega)
        have hpar : u⁻¹ ∈ csH.parabolic {i₁, i₂} := by
          have : ({i₁, i₂} : Set (cs.canonicalGenerators H)) = Set.univ := by
            ext k; simp [hB k]
          rw [this, csH.parabolic_univ]; trivial
        have hboth_alt := csH.wordProd_alternatingWord_eq_of_isLeftDescent_pair hpar
          (huinv_both i₁) (huinv_both i₂)
        have hu_both (k : cs.canonicalGenerators H) : csH.IsLeftDescent u k := by
          rw [← csH.isRightDescent_inv_iff]
          have hpos_len : 0 < csH.length u⁻¹ := by
            rw [csH.length_inv]; exact Nat.pos_of_ne_zero (mt csH.length_eq_zero_iff.mp hu)
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos_len.ne'
          rcases hB k with rfl | rfl
          · have hred1 : csH.IsReduced (alternatingWord i₂ i₁ (csH.length u⁻¹)) :=
              csH.isReduced_of_length_eq (by rw [hboth_alt.2, length_alternatingWord])
            rw [hm, alternatingWord_succ, List.concat_eq_append] at hred1
            have heq1 : u⁻¹ = csH.wordProd (alternatingWord i₁ i₂ m) * csH.simple i₁ := by
              have h := hboth_alt.2
              rw [hm, alternatingWord_succ, List.concat_eq_append, csH.wordProd_append,
                csH.wordProd_singleton] at h
              exact h.symm
            rw [csH.isRightDescent_iff, heq1, csH.simple_mul_simple_cancel_right]
            have h1 := hred1.eq
            have h2 := (hred1.take m).eq
            simp only [List.take_left' (length_alternatingWord i₁ i₂ m)] at h2
            rw [csH.wordProd_append, csH.wordProd_singleton, List.length_append,
              length_alternatingWord, List.length_singleton] at h1
            rw [length_alternatingWord] at h2
            omega
          · have hred2 : csH.IsReduced (alternatingWord i₁ i₂ (csH.length u⁻¹)) :=
              csH.isReduced_of_length_eq (by rw [hboth_alt.1, length_alternatingWord])
            rw [hm, alternatingWord_succ, List.concat_eq_append] at hred2
            have heq2 : u⁻¹ = csH.wordProd (alternatingWord i₂ i₁ m) * csH.simple i₂ := by
              have h := hboth_alt.1
              rw [hm, alternatingWord_succ, List.concat_eq_append, csH.wordProd_append,
                csH.wordProd_singleton] at h
              exact h.symm
            rw [csH.isRightDescent_iff, heq2, csH.simple_mul_simple_cancel_right]
            have h1 := hred2.eq
            have h2 := (hred2.take m).eq
            simp only [List.take_left' (length_alternatingWord i₂ i₁ m)] at h2
            rw [csH.wordProd_append, csH.wordProd_singleton, List.length_append,
              length_alternatingWord, List.length_singleton] at h1
            rw [length_alternatingWord] at h2
            omega
        have hmem_inv (k : cs.canonicalGenerators H) (δ : cs.posGeometricRoots)
            (hδ : (cs.reflectionOfPosRoot δ).val = k.val) : δ.val ∈ cs.rootInversions u.val := by
          have hkL := hu_both k
          have hk_sub : k.val ∈ cs.subLeftInversions H u.val := by
            rw [cs.subLeftInversions_eq_image_reflectionSubgroupSystem hH.1.1 u]
            exact ⟨csH.simple k, csH.mem_leftInversions.mpr ⟨csH.isReflection_simple k,
              by have := csH.isLeftDescent_iff.mp hkL; omega⟩,
              cs.reflectionSubgroupSystem_simple hH.1.1 k⟩
          exact (cs.mem_leftInversions_reflectionOfPosRoot_iff u.val δ).mp
            (hδ.symm ▸ (cs.mem_subLeftInversions.mp hk_sub).1)
        exact hboth ⟨hmem_inv i₁ δ₁ hδ₁, hmem_inv i₂ δ₂ hδ₂⟩
      have hEq := (cs.mem_canonicalSimpleRoots_iff_rootInversions_inter α).mp hαΔ
      have hu_val : u.val = (cs.reflectionOfPosRoot α).val := by
        rw [hu_eq_a, cs.reflectionSubgroupSystem_simple, hα_coe]
      have hγeq : γ = α.val := by
        have hm : γ ∈ cs.rootInversions (cs.reflectionOfPosRoot α).val ∩ cs.posSubRoots H :=
          ⟨hu_val ▸ hγinv, hγH⟩
        rwa [hEq, Set.mem_singleton_iff] at hm
      rw [hγeq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · -- Main non-degenerate case: `β ≠ α`.
      have hγcone' : γ ∈ Submodule.span ℝ≥0 ({α.val, α'.val} : Set (B →₀ ℝ)) :=
        hΔ_α ▸ hcone_H hγH
      have hβcone' : β ∈ Submodule.span ℝ≥0 ({α.val, α'.val} : Set (B →₀ ℝ)) :=
        hΔ_α ▸ hcone_H hβH
      rw [Submodule.mem_span_pair] at hγcone' hβcone'
      obtain ⟨x, y, hxy⟩ := hγcone'
      obtain ⟨x₀, y₀, hx₀y₀⟩ := hβcone'
      have hy₀_pos : (0 : ℝ) < (y₀ : ℝ) := by
        refine lt_of_le_of_ne (NNReal.coe_nonneg y₀) (fun h0 ↦ hβα ?_)
        have hcol : β = (x₀ : ℝ) • α.val := by
          rw [← hx₀y₀]
          change (x₀ : ℝ) • α.val + (y₀ : ℝ) • α'.val = (x₀ : ℝ) • α.val
          simp [← h0]
        by_contra hne
        exact cs.not_collinear_of_posGeometricRoots_ne α.property hβH.1
            (Ne.symm hne) ⟨(x₀ : ℝ), hcol⟩
      set q : ℝ := (y : ℝ) / (y₀ : ℝ)
      set p : ℝ := (x : ℝ) - q * (x₀ : ℝ)
      have hq_nn : 0 ≤ q := div_nonneg (NNReal.coe_nonneg y) hy₀_pos.le
      have hγ_pq : γ = p • α.val + q • β := by
        have hy_eq : (y : ℝ) = q * (y₀ : ℝ) := (div_mul_cancel₀ _ hy₀_pos.ne').symm
        change (x : ℝ) • α.val + (y : ℝ) • α'.val = γ at hxy
        change (x₀ : ℝ) • α.val + (y₀ : ℝ) • α'.val = β at hx₀y₀
        rw [← hxy, ← hx₀y₀, hy_eq]
        dsimp only [p]
        module
      have hneg_uinv_α_H : -cs.geometricRepresentation u.val⁻¹ α.val ∈ cs.posSubRoots H :=
        hneg_inv_mem u (cs.canonicalSimpleRoots_subset_posSubRoots H hαΔ) huinv_α_neg
      have hneg_uinv_γ_H : -cs.geometricRepresentation u.val⁻¹ γ ∈ cs.posSubRoots H :=
        hneg_inv_mem u hγH (cs.mem_negGeometricRoots.mp (cs.mem_rootInversions.mp hγinv).2).2
      have hα_c : -cs.geometricRepresentation u.val⁻¹ α.val ∈
          Submodule.span ℝ≥0 ({γc.val, γd.val} : Set (B →₀ ℝ)) := hΔ_c ▸ hcone_H hneg_uinv_α_H
      have hγ_c : -cs.geometricRepresentation u.val⁻¹ γ ∈
          Submodule.span ℝ≥0 ({γc.val, γd.val} : Set (B →₀ ℝ)) := hΔ_c ▸ hcone_H hneg_uinv_γ_H
      rw [Submodule.mem_span_pair] at hα_c hγ_c
      obtain ⟨m, n, hmn⟩ := hα_c
      obtain ⟨r, s, hrs⟩ := hγ_c
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        refine lt_of_le_of_ne (NNReal.coe_nonneg n) (fun h0 ↦ hβα ?_)
        have hcol : -cs.geometricRepresentation u.val⁻¹ α.val = (m : ℝ) • γc.val := by
          rw [← hmn]
          change (m : ℝ) • γc.val + (n : ℝ) • γd.val = (m : ℝ) • γc.val
          simp [← h0]
        have heq_γc : -cs.geometricRepresentation u.val⁻¹ α.val = γc.val := by
          by_contra hne
          exact cs.not_collinear_of_posGeometricRoots_ne γc.property hneg_uinv_α_H.1 (Ne.symm hne)
            ⟨(m : ℝ), hcol⟩
        have h := congrArg (fun v ↦ -cs.geometricRepresentation u.val v) heq_γc
        simpa [β, map_neg, Representation.self_inv_apply] using h.symm
      have hcomb :
          (p * (m : ℝ) + q - (r : ℝ)) • γc.val + (p * (n : ℝ) - (s : ℝ)) • γd.val = 0 := by
        have h1 : -cs.geometricRepresentation u.val⁻¹ γ =
            p • (-cs.geometricRepresentation u.val⁻¹ α.val) + q • γc.val := by
          rw [hγ_pq, map_add, map_smul, map_smul, huinv_β_eq]; module
        change (m : ℝ) • γc.val + (n : ℝ) • γd.val =
            -cs.geometricRepresentation u.val⁻¹ α.val at hmn
        change (r : ℝ) • γc.val + (s : ℝ) • γd.val = -cs.geometricRepresentation u.val⁻¹ γ at hrs
        rw [← hrs, ← hmn] at h1
        calc
          (p * (m : ℝ) + q - (r : ℝ)) • γc.val + (p * (n : ℝ) - (s : ℝ)) • γd.val
              = (p • ((m : ℝ) • γc.val + (n : ℝ) • γd.val) + q • γc.val) -
                  ((r : ℝ) • γc.val + (s : ℝ) • γd.val) := by module
          _ = 0 := by rw [← h1, sub_self]
      have hps : p * (n : ℝ) = (s : ℝ) := by
        by_contra hne
        refine cs.not_collinear_of_posGeometricRoots_ne γc.property γd.property hγc_ne_γd
          ⟨-((p * (m : ℝ) + q - (r : ℝ)) / (p * (n : ℝ) - (s : ℝ))), ?_⟩
        have hsub0 : p * (n : ℝ) - (s : ℝ) ≠ 0 := sub_ne_zero.mpr hne
        have := congrArg (fun v : B →₀ ℝ ↦ (p * (n : ℝ) - (s : ℝ))⁻¹ • v) hcomb
        simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hsub0, one_smul] at this
        rw [eq_neg_of_add_eq_zero_right this, ← neg_smul]
        congr 1
        ring
      have hp_nn : 0 ≤ p := by nlinarith [NNReal.coe_nonneg s]
      rw [SetLike.mem_coe, hγ_pq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (⟨p, hp_nn⟩ : ℝ≥0) (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ (⟨q, hq_nn⟩ : ℝ≥0)
          (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · -- Direction `⇐`: `γ ∈ Φ^+ ∩ span ℝ≥0 {α, β} → γ ∈ rootInversions u.1 ∩ posSubRoots H`.
    rw [SetLike.mem_coe, Submodule.mem_span_pair] at hγcone
    obtain ⟨p, q, hpq⟩ := hγcone
    change (p : ℝ) • α.val + (q : ℝ) • β = γ at hpq
    have hβspan : β ∈ Submodule.span ℝ (cs.canonicalSimpleRoots H) :=
      (hmax_pos ▸ hβH).2
    have hγspan : γ ∈ Submodule.span ℝ (cs.canonicalSimpleRoots H) := by
      rw [← hpq]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ (p : ℝ) (Submodule.subset_span hαΔ))
        (Submodule.smul_mem _ (q : ℝ) hβspan)
    have hγH : γ ∈ cs.posSubRoots H := by rw [hmax_pos]; exact ⟨hγpos, hγspan⟩
    refine ⟨cs.mem_rootInversions.mpr ⟨hγpos, cs.mem_negGeometricRoots.mpr
      ⟨(cs.geometricRepresentation_apply_mem_geometricRoots_iff u.val⁻¹).mpr
        (cs.mem_posGeometricRoots.mp hγpos).1, ?_⟩⟩, hγH⟩
    rw [← hpq, map_add, map_smul, map_smul]
    rcases eq_or_lt_of_le (NNReal.coe_nonneg p) with hp0 | hppos
    · rcases eq_or_lt_of_le (NNReal.coe_nonneg q) with hq0 | hqpos
      · exfalso
        have : γ = 0 := by rw [← hpq]; simp [← hp0, ← hq0]
        exact (cs.mem_posGeometricRoots.mp hγpos).2.ne' this
      · rw [← hp0, zero_smul, zero_add]; exact smul_neg_of_pos_of_neg hqpos huinv_β_neg
    · exact add_neg_of_neg_of_nonpos (smul_neg_of_pos_of_neg hppos huinv_α_neg)
        (smul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg q) huinv_β_neg.le)

/-- Root-cone formulation of `exists_rootInversions_inter_posSubRoots_eq_nnrealSpan`
(`prop:InvMDRG`): for a maximal dihedral reflection subgroup `H` and `u : H` with `u ≠ 1`,
`cs.rootInversions u.1 ∩ cs.posSubRoots H = cs.rootCone {α, β}` for some
`α ∈ cs.canonicalSimpleRoots H` and `β ∈ cs.posSubRoots H`. -/
theorem exists_rootInversions_inter_posSubRoots_eq_rootCone {H : Subgroup W}
    (hH : cs.IsMaxDihedralReflectionSubgroup H) {u : H} (hu : u ≠ 1) :
    ∃ α ∈ cs.canonicalSimpleRoots H, ∃ β ∈ cs.posSubRoots H,
      cs.rootInversions u.val ∩ cs.posSubRoots H = cs.rootCone {α, β} := by
  simpa only [cs.rootCone_def] using
    cs.exists_rootInversions_inter_posSubRoots_eq_nnrealSpan hH hu

/-- Bruhat-chain criterion (`lem:BruhatKey`): if `z : W`, `s : B`, and a reflection `t = s_β`
satisfy `z < s_s z < t s_s z < s_s t s_s z` in Bruhat order and
`cs.length (t * (cs.simple s * z)) = cs.length (cs.simple s * z) + 1`, then
`cs.canonicalGenerators (cs.maxDihedralSubgroup (Finsupp.single s 1) β.1) = {cs.simple s, t}` and
`cs.length (cs.simple s * t * cs.simple s) + 2 ≠ cs.length t`. -/
theorem canonicalGenerators_maxDihedralSubgroup_of_bruhat_chain {z : W} {s : B}
    (β : cs.posGeometricRoots)
    (h1 : cs.BruhatLT z (cs.simple s * z))
    (h2 : cs.BruhatLT (cs.simple s * z) ((cs.reflectionOfPosRoot β).val * (cs.simple s * z)))
    (h3 : cs.BruhatLT ((cs.reflectionOfPosRoot β).val * (cs.simple s * z))
      (cs.simple s * ((cs.reflectionOfPosRoot β).val * (cs.simple s * z))))
    (hlen : cs.length ((cs.reflectionOfPosRoot β).val * (cs.simple s * z)) =
      cs.length (cs.simple s * z) + 1) :
    cs.canonicalGenerators (cs.maxDihedralSubgroup (Finsupp.single s 1) β.val) =
        {cs.simple s, (cs.reflectionOfPosRoot β).val} ∧
      cs.length (cs.simple s * (cs.reflectionOfPosRoot β).val * cs.simple s) + 2 ≠
        cs.length (cs.reflectionOfPosRoot β).val := by
  set t := (cs.reflectionOfPosRoot β).val
  have htR : cs.IsReflection t := (cs.reflectionOfPosRoot β).property
  have hst_ne : cs.simple s ≠ t := by
    intro heq
    have h2' := (cs.bruhatLT_iff.mp h2).1.length_le
    have h1' := (cs.bruhatLT_iff.mp h1).1.length_lt_of_ne (cs.bruhatLT_iff.mp h1).2
    rw [← heq, cs.simple_mul_simple_cancel_left] at h2'
    omega
  have hβ_ne : β.val ≠ Finsupp.single s 1 := fun h ↦ hst_ne (by
    dsimp only [t]
    rw [show β = ⟨Finsupp.single s 1, cs.single_mem_posGeometricRoots s⟩ from Subtype.ext h,
      cs.reflectionOfPosRoot_single])
  set H := cs.maxDihedralSubgroup (Finsupp.single s 1) β.val
  have hHmax : cs.IsMaxDihedralReflectionSubgroup H :=
    cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup
      (cs.single_mem_geometricRoots s) (cs.mem_posGeometricRoots.mp β.property).1
      (cs.not_collinear_of_posGeometricRoots_ne
          (cs.single_mem_posGeometricRoots s) β.property hβ_ne.symm)
  let csH := cs.reflectionSubgroupSystem hHmax.1.1
  have hsH : cs.simple s ∈ H := by
    have hmem : Finsupp.single s 1 ∈ cs.posSubRoots H := by
      rw [cs.posSubRoots_maxDihedralSubgroup]
      exact ⟨cs.single_mem_posGeometricRoots s, Submodule.subset_span (Set.mem_insert _ _)⟩
    simpa [cs.reflectionOfPosRoot_single] using hmem.2
  have htH : t ∈ H := by
    have hmem : β.val ∈ cs.posSubRoots H := by
      rw [cs.posSubRoots_maxDihedralSubgroup]
      exact ⟨β.property, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    exact hmem.2
  have hs_can : cs.simple s ∈ cs.canonicalGenerators H := by
    refine cs.mem_canonicalGenerators.mpr ⟨cs.isReflection_simple s, hsH, ?_⟩
    ext x
    simp only [cs.mem_subLeftInversions, cs.leftInversions_simple, Set.mem_singleton_iff]
    exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ by subst hx; exact ⟨rfl, hsH⟩⟩
  obtain ⟨r₁, r₂, hr12, hcan⟩ := Set.ncard_eq_two.mp hHmax.1.2
  have hex_r : ∃ r : W, cs.simple s ≠ r ∧ cs.canonicalGenerators H = {cs.simple s, r} := by
    have hm : cs.simple s ∈ ({r₁, r₂} : Set W) := hcan ▸ hs_can
    rcases hm with rfl | rfl
    · exact ⟨r₂, hr12, hcan⟩
    · exact ⟨r₁, hr12.symm, by rw [hcan, Set.pair_comm]⟩
  obtain ⟨r, hsr_ne, hcan_sr⟩ := hex_r
  have hr_can : r ∈ cs.canonicalGenerators H := by rw [hcan_sr]; simp
  let i_s : cs.canonicalGenerators H := ⟨cs.simple s, hs_can⟩
  let i_r : cs.canonicalGenerators H := ⟨r, hr_can⟩
  have hsr_i : i_s ≠ i_r := fun h ↦ hsr_ne (congrArg Subtype.val h)
  have hB : ∀ k : cs.canonicalGenerators H, k = i_s ∨ k = i_r := fun k ↦ by
    have hk : k.val ∈ ({cs.simple s, r} : Set W) := hcan_sr ▸ k.property
    rcases hk with h | h <;> [exact Or.inl (Subtype.ext h); exact Or.inr (Subtype.ext h)]
  obtain ⟨⟨z', ⟨z'', hz''⟩⟩, hz_eq, -⟩ :=
    cs.existsUnique_mul_mem_minRightCosetReps hHmax.1.1 z
  dsimp only at hz_eq
  let sH : H := csH.simple i_s
  let rH : H := csH.simple i_r
  let tH : H := ⟨t, htH⟩
  have hsH_val : sH.val = cs.simple s := cs.reflectionSubgroupSystem_simple hHmax.1.1 i_s
  have hrH_val : rH.val = r := cs.reflectionSubgroupSystem_simple hHmax.1.1 i_r
  have htH_R : csH.IsReflection tH :=
    (cs.reflectionSubgroupSystem_isReflection_iff hHmax.1.1 tH).mpr htR
  have h1_lt : cs.length z < cs.length (cs.simple s * z) :=
    (cs.bruhatLT_iff.mp h1).1.length_lt_of_ne (cs.bruhatLT_iff.mp h1).2
  have h2_lt : cs.length (cs.simple s * z) < cs.length (t * (cs.simple s * z)) :=
    (cs.bruhatLT_iff.mp h2).1.length_lt_of_ne (cs.bruhatLT_iff.mp h2).2
  have h3_lt :
      cs.length (t * (cs.simple s * z)) < cs.length (cs.simple s * (t * (cs.simple s * z))) :=
    (cs.bruhatLT_iff.mp h3).1.length_lt_of_ne (cs.bruhatLT_iff.mp h3).2
  have h1H : csH.length z' < csH.length (sH * z') := by
    have := (cs.length_mul_lt_iff_reflectionSubgroupSystem hHmax.1.1 (sH * z') hz''
      (csH.isReflection_simple i_s)).mp (by
        have hmul1 : (csH.simple i_s).val * ((sH * z').val * z'') = z := by
          rw [Subgroup.coe_mul, hsH_val, ← mul_assoc, cs.simple_mul_simple_cancel_left, hz_eq]
        have hmul2 : (sH * z').val * z'' = cs.simple s * z := by
          rw [Subgroup.coe_mul, hsH_val, mul_assoc, hz_eq]
        rwa [hmul1, hmul2])
    rwa [← mul_assoc, csH.simple_mul_simple_self, one_mul] at this
  have h2H : csH.length (sH * z') < csH.length (tH * (sH * z')) := by
    have := (cs.length_mul_lt_iff_reflectionSubgroupSystem hHmax.1.1 (tH * (sH * z')) hz''
      htH_R).mp (by
        have hmul1 : tH.val * ((tH * (sH * z')).val * z'') = cs.simple s * z := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, hsH_val, ← mul_assoc, ← mul_assoc,
            show tH.val = t from rfl, htR.mul_self, one_mul, mul_assoc, hz_eq]
        have hmul2 : (tH * (sH * z')).val * z'' = t * (cs.simple s * z) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, hsH_val, mul_assoc, mul_assoc, hz_eq]
        rwa [hmul1, hmul2])
    rwa [← mul_assoc, htH_R.mul_self, one_mul] at this
  have h3H : csH.length (tH * (sH * z')) < csH.length (sH * (tH * (sH * z'))) := by
    have := (cs.length_mul_lt_iff_reflectionSubgroupSystem hHmax.1.1 (sH * (tH * (sH * z'))) hz''
      (csH.isReflection_simple i_s)).mp (by
        have hmul1 : (csH.simple i_s).val * ((sH * (tH * (sH * z'))).val * z'') =
            t * (cs.simple s * z) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, hsH_val,
            ← mul_assoc, ← mul_assoc, ← mul_assoc, cs.simple_mul_simple_self, one_mul,
            mul_assoc, mul_assoc, hz_eq]
        have hmul2 :
            (sH * (tH * (sH * z'))).val * z'' = cs.simple s * (t * (cs.simple s * z)) := by
          rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, hsH_val,
            mul_assoc, mul_assoc, mul_assoc, hz_eq]
        rwa [hmul1, hmul2])
    rwa [← mul_assoc, csH.simple_mul_simple_self, one_mul] at this
  have h2H_cov : csH.length (tH * (sH * z')) = csH.length (sH * z') + 1 := by
    by_contra hne
    have hge2 : csH.length (sH * z') + 2 ≤ csH.length (tH * (sH * z')) := by omega
    obtain ⟨ω, hred, hprod⟩ := csH.exists_isReduced (tH * (sH * z'))
    have hωlen : ω.length = csH.length (tH * (sH * z')) := by rw [hprod, hred.eq]
    rcases List.eq_nil_or_concat ω with rfl | ⟨σ, a, rfl⟩
    · simp at hωlen; omega
    rw [List.concat_eq_append] at hred hωlen hprod
    let y : H := csH.wordProd σ
    have hy_red : csH.IsReduced σ := by
      have htake := hred.take σ.length
      rwa [List.take_left] at htake
    have hy_len : csH.length y = σ.length := hy_red.eq
    have hsz_lt_y : csH.length (sH * z') < csH.length y := by
      rw [List.length_append, List.length_singleton] at hωlen; omega
    have hy_lt_tsz : csH.length y < csH.length (tH * (sH * z')) := by
      rw [List.length_append, List.length_singleton] at hωlen; omega
    have hlt1 := cs.bruhatLT_mul_of_reflectionSubgroupSystem hHmax.1.1 hz''
      (csH.rankTwo_bruhatLT_of_length_lt hsr_i hB hsz_lt_y)
    have hlt2 := cs.bruhatLT_mul_of_reflectionSubgroupSystem hHmax.1.1 hz''
      (csH.rankTwo_bruhatLT_of_length_lt hsr_i hB hy_lt_tsz)
    have hl1 := (cs.bruhatLT_iff.mp hlt1).1.length_lt_of_ne (cs.bruhatLT_iff.mp hlt1).2
    have hl2 := (cs.bruhatLT_iff.mp hlt2).1.length_lt_of_ne (cs.bruhatLT_iff.mp hlt2).2
    have hm1 : (sH * z').val * z'' = cs.simple s * z := by simp [hsH_val, ← hz_eq, mul_assoc]
    have hm2 : (tH * (sH * z')).val * z'' = t * (cs.simple s * z) := by
      simp [hsH_val, tH, ← hz_eq, mul_assoc]
    rw [hm1] at hl1; rw [hm2] at hl2
    omega
  have hsH_sz_len : csH.length (sH * z') = csH.length z' + 1 := by
    have h1H' : csH.length z' < csH.length (csH.simple i_s * z') := h1H
    rcases csH.length_simple_mul z' i_s with h | h <;> omega
  have hnotL_r_sz : ¬ csH.IsLeftDescent (sH * z') i_r := by
    intro hrL
    have hsL : csH.IsLeftDescent (sH * z') i_s := csH.isLeftDescent_iff.mpr (by
      rw [← mul_assoc, csH.simple_mul_simple_self, one_mul]; omega)
    have hpar : sH * z' ∈ csH.parabolic {i_s, i_r} := by
      have : ({i_s, i_r} : Set (cs.canonicalGenerators H)) = Set.univ := by ext k; simp [hB k]
      rw [this, csH.parabolic_univ]; trivial
    have hord := csH.length_eq_orderOf_of_isLeftDescent_pair hpar hsL hrL
    have hMpos : 0 < orderOf (csH.simple i_s * csH.simple i_r) := by omega
    obtain ⟨ω, hred, hprod⟩ := csH.exists_isReduced (tH * (sH * z'))
    have hωlen : ω.length = csH.length (tH * (sH * z')) := by rw [hprod, hred.eq]
    have hle_M : ω.length ≤ cs.reflectionSubgroupMatrix H i_s i_r := by
      have hM : cs.reflectionSubgroupMatrix H i_s i_r =
          orderOf (csH.simple i_s * csH.simple i_r) :=
        (csH.orderOf_simple_mul_simple i_s i_r).symm
      by_contra hgt; push Not at hgt
      rcases csH.eq_alternatingWord_or_of_isReduced hred (fun k _ ↦ hB k) with hω | hω
      · rw [hω] at hred
        exact csH.not_isReduced_alternatingWord i_s i_r (by omega) hgt hred
      · rw [hω] at hred
        have hsym := (cs.reflectionSubgroupMatrix H).symmetric i_s i_r
        exact csH.not_isReduced_alternatingWord i_r i_s (by omega) (by omega) hred
    have hM := csH.orderOf_simple_mul_simple i_s i_r
    omega
  have hfirst_eq (w : H) (k k' : cs.canonicalGenerators H) (hkk' : k ≠ k')
      (hw : 0 < csH.length w) (hnotL : ¬ csH.IsLeftDescent w k) :
      ∃ σ : List (cs.canonicalGenerators H), csH.IsReduced (k' :: σ) ∧
        csH.wordProd (k' :: σ) = w := by
    have hw_ne : w ≠ 1 := fun h1 ↦ by rw [h1, csH.length_one] at hw; omega
    obtain ⟨a, haL⟩ := csH.exists_leftDescent_of_ne_one hw_ne
    have ha_eq : a = k' := by
      rcases hB k with rfl | rfl <;> rcases hB k' with rfl | rfl <;> rcases hB a with rfl | rfl
      · exact absurd rfl hkk'
      · exact absurd rfl hkk'
      · exact absurd haL hnotL
      · rfl
      · rfl
      · exact absurd haL hnotL
      · exact absurd rfl hkk'
      · exact absurd rfl hkk'
    subst ha_eq
    obtain ⟨σ, hσred, hσprod⟩ := csH.exists_isReduced (csH.simple a * w)
    have hdrop := csH.isLeftDescent_iff.mp haL
    refine ⟨σ, csH.isReduced_of_length_eq ?_, ?_⟩
    · rw [csH.wordProd_cons, ← hσprod, ← mul_assoc, csH.simple_mul_simple_self, one_mul,
        List.length_cons, ← hσred.eq, ← hσprod]
      omega
    · rw [csH.wordProd_cons, ← hσprod, ← mul_assoc, csH.simple_mul_simple_self, one_mul]
  have hnotL_s_tsz : ¬ csH.IsLeftDescent (tH * (sH * z')) i_s := by
    rw [csH.isLeftDescent_iff]
    have h3H' : csH.length (tH * (sH * z')) < csH.length (csH.simple i_s * (tH * (sH * z'))) := h3H
    omega
  obtain ⟨σ₁, hred₁, hprod₁⟩ := hfirst_eq (sH * z') i_r i_s hsr_i.symm (by omega) hnotL_r_sz
  obtain ⟨σ₂, hred₂, hprod₂⟩ := hfirst_eq (tH * (sH * z')) i_s i_r hsr_i (by omega) hnotL_s_tsz
  have hσ₂_red : csH.IsReduced σ₂ := by simpa [List.drop_one] using hred₂.drop 1
  have hσ₂_len : σ₂.length = csH.length (sH * z') := by
    have h := hred₂.eq
    rw [hprod₂, List.length_cons] at h
    omega
  rcases σ₂ with _ | ⟨b₂, τ₂⟩
  · simp at hσ₂_len; omega
  have hb₂_eq : b₂ = i_s := by
    have hne := (List.isChain_cons_cons.mp hred₂.isChain_ne).1
    rcases hB b₂ with rfl | rfl
    · rfl
    · exact absurd rfl hne
  subst hb₂_eq
  have hsz_eq : csH.wordProd (i_s :: τ₂) = sH * z' :=
    csH.rankTwo_eq_of_length_eq_of_isReduced_cons hB (hσ₂_red.eq.trans hσ₂_len)
      ⟨τ₂, hσ₂_red, rfl⟩ ⟨σ₁, hred₁, hprod₁⟩
  have hrt : rH = tH := by
    have h : rH * (sH * z') = tH * (sH * z') := by
      rw [← hprod₂, csH.wordProd_cons, hsz_eq]
    exact mul_right_cancel h
  have hrt_val : r = t := by
    rw [← hrH_val, hrt]
  refine ⟨by rw [hcan_sr, hrt_val], ?_⟩
  intro hdrop2
  have hB_le : M.geometricForm (Finsupp.single s 1) β.val ≤ 0 :=
    cs.geometricForm_le_zero_of_mem_canonicalSimpleRoots
      ⟨cs.single_mem_posGeometricRoots s, by rwa [cs.reflectionOfPosRoot_single]⟩
      ⟨β.property, by rw [hcan_sr, hrt_val]; exact Or.inr rfl⟩ hβ_ne.symm
  have hnotL : ¬ cs.IsLeftDescent t s := fun hL ↦
    not_lt_of_ge hB_le ((cs.isLeftDescent_reflectionOfPosRoot_iff β hβ_ne).mp hL)
  have hinc : cs.length (cs.simple s * t) = cs.length t + 1 := by
    rcases cs.length_simple_mul t s with h | h
    · exact h
    · exact absurd (cs.isLeftDescent_iff.mpr h) hnotL
  have hle := cs.length_mul_le (cs.simple s * t * cs.simple s) (cs.simple s)
  rw [cs.simple_mul_simple_cancel_right, cs.length_simple] at hle
  omega

end MaximalDihedralInversions

section Witnesses

/-- Non-vacuity witness on `CoxeterMatrix.infiniteDihedral`:
1. `CoxeterMatrix.infiniteDihedral.Group` is `Nontrivial`, and `H = cs.maxDihedralSubgroup α₀ α₁`
   is a maximal dihedral reflection subgroup containing the non-identity element
   `u = cs.simple 0 * cs.simple 1`, witnessing
   `exists_rootInversions_inter_posSubRoots_eq_nnrealSpan` and
   `exists_rootInversions_inter_posSubRoots_eq_rootCone`.
2. The Bruhat chain `1 < s₀ < s₁ s₀ < s₀ s₁ s₀` with `ℓ(s₁ s₀) = ℓ(s₀) + 1` satisfies all
   hypotheses of `canonicalGenerators_maxDihedralSubgroup_of_bruhat_chain`, yielding
   `cs.canonicalGenerators H = {s₀, s₁}` and `ℓ(s₀ s₁ s₀) + 2 ≠ ℓ(s₁)`. -/
theorem maxDihedralInversions_infiniteDihedral_witness :
    let cs := CoxeterMatrix.infiniteDihedral.toCoxeterSystem
    let α₀ : Fin 2 →₀ ℝ := Finsupp.single 0 1
    let α₁ : Fin 2 →₀ ℝ := Finsupp.single 1 1
    let H := cs.maxDihedralSubgroup α₀ α₁
    Nontrivial CoxeterMatrix.infiniteDihedral.Group ∧
      cs.IsMaxDihedralReflectionSubgroup H ∧
      (∃ u : H, u ≠ 1 ∧
        ∃ α ∈ cs.canonicalSimpleRoots H, ∃ β ∈ cs.posSubRoots H,
          cs.rootInversions u.val ∩ cs.posSubRoots H = cs.rootCone {α, β}) ∧
      cs.canonicalGenerators H = {cs.simple 0, cs.simple 1} ∧
      cs.length (cs.simple 0 * cs.simple 1 * cs.simple 0) + 2 ≠ cs.length (cs.simple 1) := by
  intro cs α₀ α₁ H
  have hM01 : CoxeterMatrix.infiniteDihedral 0 1 = 0 := by
    simp [CoxeterMatrix.infiniteDihedral_apply]
  have hM10 : CoxeterMatrix.infiniteDihedral 1 0 = 0 := by
    simp [CoxeterMatrix.infiniteDihedral_apply]
  have hne : α₀ ≠ α₁ := fun h ↦ by
    have := DFunLike.congr_fun h 0
    simp [α₀, α₁] at this
  have hmax : cs.IsMaxDihedralReflectionSubgroup H :=
    cs.isMaxDihedralReflectionSubgroup_maxDihedralSubgroup
      (cs.single_mem_geometricRoots 0) (cs.single_mem_geometricRoots 1)
      (cs.not_collinear_of_posGeometricRoots_ne
        (cs.single_mem_posGeometricRoots 0) (cs.single_mem_posGeometricRoots 1) hne)
  have htop : H = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← cs.subgroupClosure_range_simple, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change cs.simple 0 ∈ H
      rw [← cs.reflectionOfPosRoot_single 0]
      exact Subgroup.subset_closure ⟨⟨α₀, cs.single_mem_posGeometricRoots 0⟩,
        Submodule.subset_span (Set.mem_insert _ _), rfl⟩
    · change cs.simple 1 ∈ H
      rw [← cs.reflectionOfPosRoot_single 1]
      exact Subgroup.subset_closure ⟨⟨α₁, cs.single_mem_posGeometricRoots 1⟩,
        Submodule.subset_span (Set.mem_insert_of_mem _ rfl), rfl⟩
  let u : H := ⟨cs.simple 0 * cs.simple 1, htop.symm ▸ Subgroup.mem_top _⟩
  have hred2 : cs.IsReduced (alternatingWord (0 : Fin 2) 1 2) :=
    cs.isReduced_alternatingWord (.inr hM01)
  have hlen2 : cs.length (cs.simple 0 * cs.simple 1) = 2 := by
    simpa [alternatingWord, cs.wordProd_cons, cs.wordProd_nil] using hred2.eq
  have hu_ne : u ≠ 1 := fun h ↦ by
    have h1 : cs.simple 0 * cs.simple 1 = 1 := congrArg Subtype.val h
    rw [h1, cs.length_one] at hlen2
    omega
  obtain ⟨α, hα, β, hβ, hinv⟩ := cs.exists_rootInversions_inter_posSubRoots_eq_rootCone hmax hu_ne
  -- Bruhat chain `1 < s₀ < s₁ s₀ < s₀ s₁ s₀` in `CoxeterMatrix.infiniteDihedral`.
  have hred_s1s0 : cs.IsReduced (alternatingWord (1 : Fin 2) 0 2) :=
    cs.isReduced_alternatingWord (.inr hM10)
  have hred_s0s1s0 : cs.IsReduced (alternatingWord (1 : Fin 2) 0 3) :=
    cs.isReduced_alternatingWord (.inr hM10)
  have hlen_s1s0 : cs.length (cs.simple 1 * cs.simple 0) = 2 := by
    simpa [alternatingWord, cs.wordProd_cons, cs.wordProd_nil] using hred_s1s0.eq
  have hlen_s0s1s0 : cs.length (cs.simple 0 * (cs.simple 1 * cs.simple 0)) = 3 := by
    simpa [alternatingWord, cs.wordProd_cons, cs.wordProd_nil, mul_assoc] using hred_s0s1s0.eq
  have hstep_lt : ∀ {x : CoxeterMatrix.infiniteDihedral.Group} (i : Fin 2),
      cs.length x < cs.length (cs.simple i * x) → cs.BruhatLT x (cs.simple i * x) := by
    intro x i hlt
    refine cs.bruhatLT_iff.mpr ⟨(cs.bruhatStep_simple_mul i hlt).bruhatLE,
      fun h ↦ by rw [← h] at hlt; exact lt_irrefl _ hlt⟩
  have h1 : cs.BruhatLT 1 (cs.simple 0 * 1) :=
    hstep_lt 0 (by rw [mul_one, cs.length_one, cs.length_simple]; omega)
  let β₁ : cs.posGeometricRoots := ⟨α₁, cs.single_mem_posGeometricRoots 1⟩
  have hβ₁_ref : (cs.reflectionOfPosRoot β₁).val = cs.simple 1 := cs.reflectionOfPosRoot_single 1
  have h2 : cs.BruhatLT (cs.simple 0 * 1) ((cs.reflectionOfPosRoot β₁).val *
      (cs.simple 0 * 1)) := by
    rw [mul_one, hβ₁_ref]
    exact hstep_lt 1 (by rw [cs.length_simple, hlen_s1s0]; omega)
  have h3 :
      cs.BruhatLT ((cs.reflectionOfPosRoot β₁).val * (cs.simple 0 * 1))
        (cs.simple 0 * ((cs.reflectionOfPosRoot β₁).val * (cs.simple 0 * 1))) := by
    rw [mul_one, hβ₁_ref]
    exact hstep_lt 0 (by rw [hlen_s1s0, hlen_s0s1s0]; omega)
  have hlen_cov :
      cs.length ((cs.reflectionOfPosRoot β₁).val * (cs.simple 0 * 1)) =
        cs.length (cs.simple 0 * 1) + 1 := by
    rw [mul_one, hβ₁_ref, hlen_s1s0, cs.length_simple]
  have hchain := cs.canonicalGenerators_maxDihedralSubgroup_of_bruhat_chain β₁ h1 h2 h3 hlen_cov
  rw [hβ₁_ref] at hchain
  exact ⟨⟨1, cs.simple 0, (cs.simple_ne_one 0).symm⟩, hmax, ⟨u, hu_ne, α, hα, β, hβ, hinv⟩,
    hchain.1, hchain.2⟩

end Witnesses

end CoxeterSystem

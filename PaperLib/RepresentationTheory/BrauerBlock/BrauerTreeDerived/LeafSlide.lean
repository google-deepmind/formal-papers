/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.BrauerBlock.BrauerTreeDerived.StarTree

/-!
# Kauer Leaf-Slide Combinatorics and Tree-Distance Descent on Brauer Trees

This module formalizes the ribbon-angle Kauer leaf-slide move on a Brauer tree `Γ`:
1. `IsLeafSlideAngle`: datum at an angle `h₀ : H` whose vertex `v = Γ.s h₀` has
   valency `≥ 2` and multiplicity `1` and whose successor `h₁ = Γ.σ h₀` has partner at a truncated
   leaf `u = Γ.s (Γ.partner h₁)` (`valency u = 1`, `m u = 1`).
2. `leafSlidePerm`, `leafSlideToVertex`,
   `leafSlideConfig`, and `leafSlideVertexEquiv`: the
   modified Brauer configuration detaching `h₁` from `v` and inserting `h₁` immediately before
   `h_p = Γ.partner h₀` at `p = Γ.s h_p`, preserving `Polygon`, `partner`, and `exceptionalMult`,
   and satisfying `IsBrauerTree`.
3. `brauerTreeTotalDist` and
   `star_or_exists_leafSlideDatum_lt`: around a canonical root `w₀` outside
   which all multiplicities equal `1`, every Brauer tree is either star-shaped around `w₀` or admits
   a leaf-slide move strictly decreasing `brauerTreeTotalDist`.

## References

* Yanbo Li, Zeren Zheng, *Derivations and Hochschild cohomology of zigzag algebras*,
  arXiv:2303.00349 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace PaperLib.BrauerTreeDerived

open BrauerConfiguration

section LeafSlideConfig

/-- Datum at an angle `h₀` of a Brauer configuration `Γ` witnessing a Kauer leaf-slide move:
`v = Γ.s h₀` has valency `≥ 2` and multiplicity `1`, while `u = Γ.s (Γ.partner (Γ.σ h₀))` is a
truncated leaf of valency `1` and multiplicity `1`. -/
structure IsLeafSlideAngle {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) (h₀ : H) : Prop where
  /-- The pivot vertex `v = Γ.s h₀` has valency at least `2`. -/
  two_le_valency : 2 ≤ Γ.valency (Γ.s h₀)
  /-- The pivot vertex `v = Γ.s h₀` has multiplicity `1`. -/
  m_s_eq_one : Γ.m (Γ.s h₀) = 1
  /-- The leaf vertex `u = Γ.s (Γ.partner (Γ.σ h₀))` has valency `1`. -/
  valency_partner_σ_eq_one : Γ.valency (Γ.s (Γ.partner (Γ.σ h₀))) = 1
  /-- The leaf vertex `u = Γ.s (Γ.partner (Γ.σ h₀))` has multiplicity `1`. -/
  m_partner_σ_eq_one : Γ.m (Γ.s (Γ.partner (Γ.σ h₀))) = 1

private theorem eq_of_s_eq_of_valency_eq_one {H : Type u} {Γ : BrauerConfiguration H}
    {a x : H} (hval : Γ.valency (Γ.s a) = 1) (hs : Γ.s x = Γ.s a) : x = a := by
  have hfix : Γ.σ a = a := by
    have hp := Γ.σ_pow_valency_apply a
    rwa [hval, pow_one] at hp
  obtain ⟨z, rfl⟩ := (Γ.s_eq_iff).mp hs.symm
  exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix z

namespace IsLeafSlideAngle

variable {H : Type u} [Fintype H] {Γ : BrauerConfiguration H} {h₀ : H}

theorem σ_ne_self (hd : IsLeafSlideAngle Γ h₀) : Γ.σ h₀ ≠ h₀ := by
  intro heq
  have hp : (Γ.σ ^ 1) h₀ = h₀ := by
    rw [pow_one]
    exact heq
  have hdvd := (Γ.σ_pow_apply_eq_self_iff h₀ 1).mp hp
  have hle := Nat.le_of_dvd Nat.one_pos hdvd
  have h2 := hd.two_le_valency
  omega

theorem not_isTruncated_s (hd : IsLeafSlideAngle Γ h₀) : ¬ Γ.IsTruncated (Γ.s h₀) := by
  rw [Γ.isTruncated_iff, hd.m_s_eq_one, one_mul]
  have h2 := hd.two_le_valency
  omega

theorem isTruncated_partner_σ (hd : IsLeafSlideAngle Γ h₀) :
    Γ.IsTruncated (Γ.s (Γ.partner (Γ.σ h₀))) := by
  rw [Γ.isTruncated_iff, hd.valency_partner_σ_eq_one, hd.m_partner_σ_eq_one]

theorem eq_partner_σ_of_s_eq (hd : IsLeafSlideAngle Γ h₀) {x : H}
    (hx : Γ.s x = Γ.s (Γ.partner (Γ.σ h₀))) : x = Γ.partner (Γ.σ h₀) :=
  eq_of_s_eq_of_valency_eq_one hd.valency_partner_σ_eq_one hx

theorem s_partner_ne_s [Γ.IsBrauerTree] (_hd : IsLeafSlideAngle Γ h₀) :
    Γ.s (Γ.partner h₀) ≠ Γ.s h₀ :=
  ((Γ.isBrauerTree_iff).mp inferInstance).2.1 h₀

theorem s_partner_σ_ne_s [Γ.IsBrauerTree] (_hd : IsLeafSlideAngle Γ h₀) :
    Γ.s (Γ.partner (Γ.σ h₀)) ≠ Γ.s h₀ := by
  have hl := ((Γ.isBrauerTree_iff).mp inferInstance).2.1 (Γ.σ h₀)
  rwa [Γ.s_σ] at hl

theorem s_partner_ne_s_partner_σ [Γ.IsBrauerTree] (hd : IsLeafSlideAngle Γ h₀) :
    Γ.s (Γ.partner h₀) ≠ Γ.s (Γ.partner (Γ.σ h₀)) := by
  intro heq
  have hunique := ((Γ.isBrauerTree_iff).mp inferInstance).2.2.1
  exact hd.σ_ne_self (hunique (Γ.s_σ h₀) heq.symm)

theorem symm_partner_ne_h₀ [Γ.IsBrauerTree] (hd : IsLeafSlideAngle Γ h₀) :
    Γ.σ.symm (Γ.partner h₀) ≠ h₀ := by
  intro heq
  apply hd.s_partner_ne_s
  have hs := congrArg Γ.s heq
  rwa [Γ.s_σ_symm] at hs

theorem symm_partner_ne_σ [Γ.IsBrauerTree] (hd : IsLeafSlideAngle Γ h₀) :
    Γ.σ.symm (Γ.partner h₀) ≠ Γ.σ h₀ := by
  intro heq
  apply hd.s_partner_ne_s
  have hs := congrArg Γ.s heq
  rwa [Γ.s_σ_symm, Γ.s_σ] at hs

theorem partner_ne_σ [Γ.IsBrauerTree] (hd : IsLeafSlideAngle Γ h₀) :
    Γ.partner h₀ ≠ Γ.σ h₀ := by
  intro heq
  apply hd.s_partner_ne_s
  have hs := congrArg Γ.s heq
  rwa [Γ.s_σ] at hs

theorem polygonOf_σ_ne_polygonOf [Γ.IsBrauerTree] (hd : IsLeafSlideAngle Γ h₀) :
    Γ.polygonOf (Γ.σ h₀) ≠ Γ.polygonOf h₀ := by
  intro hp
  have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf h₀)
  exact hd.partner_ne_σ.symm (hedge.eq_partner_of_ne hp hd.σ_ne_self)

theorem polygonOf_symm_partner_ne_polygonOf_σ [Γ.IsBrauerTree]
    (hd : IsLeafSlideAngle Γ h₀) :
    Γ.polygonOf (Γ.σ.symm (Γ.partner h₀)) ≠ Γ.polygonOf (Γ.σ h₀) := by
  intro hp
  have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf (Γ.σ h₀))
  by_cases hEq : Γ.σ.symm (Γ.partner h₀) = Γ.σ h₀
  · exact hd.symm_partner_ne_σ hEq
  · have hpart := hedge.eq_partner_of_ne hp hEq
    have hs := congrArg Γ.s hpart
    rw [Γ.s_σ_symm] at hs
    exact hd.s_partner_ne_s_partner_σ hs

end IsLeafSlideAngle

private theorem partner_ne_of_isBrauerTree {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (x : H) : Γ.partner x ≠ x :=
  fun hEq ↦ ((Γ.isBrauerTree_iff).mp inferInstance).2.1 x (congrArg Γ.s hEq)

/-- Leaf-slide vertex permutation `Γ.σ * swap h₀ (Γ.σ.symm (Γ.partner h₀)) * swap h₀ (Γ.σ h₀)`,
detaching `Γ.σ h₀` from `Γ.s h₀` and inserting it before `Γ.partner h₀` at `Γ.s (Γ.partner h₀)`. -/
noncomputable def leafSlidePerm {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ : H) : Equiv.Perm H :=
  Γ.σ * Equiv.swap h₀ (Γ.σ.symm (Γ.partner h₀)) * Equiv.swap h₀ (Γ.σ h₀)

/-- Vertex-orbit classifier for `leafSlidePerm Γ h₀`, sending `Γ.σ h₀` to `Γ.s (Γ.partner h₀)` and
every other angle `x` to `Γ.s x`. -/
noncomputable def leafSlideToVertex {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ x : H) : Γ.Vertex :=
  if x = Γ.σ h₀ then Γ.s (Γ.partner h₀) else Γ.s x

@[simp]
theorem leafSlideToVertex_σ {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ : H) :
    leafSlideToVertex Γ h₀ (Γ.σ h₀) = Γ.s (Γ.partner h₀) := by
  unfold leafSlideToVertex
  exact ite_eq_left rfl

theorem leafSlideToVertex_of_ne {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ : H) {x : H}
    (hx : x ≠ Γ.σ h₀) : leafSlideToVertex Γ h₀ x = Γ.s x := by
  unfold leafSlideToVertex
  exact ite_eq_right hx

theorem leafSlidePerm_apply_σ {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ : H) :
    leafSlidePerm Γ h₀ (Γ.σ h₀) = Γ.partner h₀ := by
  unfold leafSlidePerm
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
    Equiv.apply_symm_apply]

theorem leafSlidePerm_apply_of_ne {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ : H) {x : H}
    (hx₀ : x ≠ h₀) (hx₁ : x ≠ Γ.σ h₀) (hxp : x ≠ Γ.σ.symm (Γ.partner h₀)) :
    leafSlidePerm Γ h₀ x = Γ.σ x := by
  unfold leafSlidePerm
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hx₀ hx₁, Equiv.swap_apply_of_ne_of_ne hx₀ hxp]

theorem leafSlidePerm_pow_of_ne_vp {H : Type u} [Fintype H] [DecidableEq H]
    {Γ : BrauerConfiguration H} {h₀ x : H}
    (hxv : Γ.s x ≠ Γ.s h₀) (hxp : Γ.s x ≠ Γ.s (Γ.partner h₀)) :
    ∀ j : ℕ, (leafSlidePerm Γ h₀ ^ j) x = (Γ.σ ^ j) x
  | 0 => rfl
  | j + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, leafSlidePerm_pow_of_ne_vp hxv hxp j]
    let y := (Γ.σ ^ j) x
    have hsy : Γ.s y = Γ.s x := Γ.s_σ_pow j x
    have hne₀ : y ≠ h₀ := fun h ↦ hxv (hsy.symm.trans (congrArg Γ.s h))
    have hne₁ : y ≠ Γ.σ h₀ := fun h ↦ hxv (hsy.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ h₀)))
    have hnep : y ≠ Γ.σ.symm (Γ.partner h₀) :=
      fun h ↦ hxp (hsy.symm.trans ((congrArg Γ.s h).trans (Γ.s_σ_symm (Γ.partner h₀))))
    change leafSlidePerm Γ h₀ y = (Γ.σ ^ (j + 1)) x
    rw [leafSlidePerm_apply_of_ne Γ h₀ hne₀ hne₁ hnep]
    dsimp only [y]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']

section PermProps

variable {H : Type u} [Fintype H] [DecidableEq H]
  {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H}

theorem leafSlidePerm_apply_h₀ (hd : IsLeafSlideAngle Γ h₀) :
    leafSlidePerm Γ h₀ h₀ = Γ.σ (Γ.σ h₀) := by
  unfold leafSlidePerm
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  rw [Equiv.swap_apply_of_ne_of_ne hd.σ_ne_self hd.symm_partner_ne_σ.symm]

theorem leafSlidePerm_apply_symm_partner (hd : IsLeafSlideAngle Γ h₀) :
    leafSlidePerm Γ h₀ (Γ.σ.symm (Γ.partner h₀)) = Γ.σ h₀ := by
  unfold leafSlidePerm
  simp only [Equiv.Perm.mul_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hd.symm_partner_ne_h₀ hd.symm_partner_ne_σ,
    Equiv.swap_apply_right]

private theorem leafSlideToVertex_perm (hd : IsLeafSlideAngle Γ h₀) (x : H) :
    leafSlideToVertex Γ h₀ (leafSlidePerm Γ h₀ x) = leafSlideToVertex Γ h₀ x := by
  by_cases hx₀ : x = h₀
  · subst x
    rw [leafSlidePerm_apply_h₀ hd, leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm]
    have hne : Γ.σ (Γ.σ h₀) ≠ Γ.σ h₀ := fun heq ↦ hd.σ_ne_self (Γ.σ.injective heq)
    rw [leafSlideToVertex_of_ne Γ h₀ hne, Γ.s_σ, Γ.s_σ]
  · by_cases hx₁ : x = Γ.σ h₀
    · subst x
      rw [leafSlidePerm_apply_σ, leafSlideToVertex_σ,
        leafSlideToVertex_of_ne Γ h₀ hd.partner_ne_σ]
    · by_cases hxp : x = Γ.σ.symm (Γ.partner h₀)
      · subst x
        rw [leafSlidePerm_apply_symm_partner hd, leafSlideToVertex_σ,
          leafSlideToVertex_of_ne Γ h₀ hd.symm_partner_ne_σ, Γ.s_σ_symm]
      · rw [leafSlidePerm_apply_of_ne Γ h₀ hx₀ hx₁ hxp,
          leafSlideToVertex_of_ne Γ h₀ hx₁]
        have hne : Γ.σ x ≠ Γ.σ h₀ := fun heq ↦ hx₀ (Γ.σ.injective heq)
        rw [leafSlideToVertex_of_ne Γ h₀ hne, Γ.s_σ]

private theorem leafSlideToVertex_perm_pow (hd : IsLeafSlideAngle Γ h₀) :
    ∀ (n : ℕ) (x : H),
      leafSlideToVertex Γ h₀ ((leafSlidePerm Γ h₀ ^ n) x) = leafSlideToVertex Γ h₀ x
  | 0, _ => rfl
  | n + 1, x => by
    rw [pow_succ', Equiv.Perm.mul_apply, leafSlideToVertex_perm hd,
      leafSlideToVertex_perm_pow hd n x]

theorem leafSlidePerm_pow_h₀ (hd : IsLeafSlideAngle Γ h₀) :
    ∀ j : ℕ, 1 ≤ j → j ≤ Γ.valency (Γ.s h₀) - 1 →
      (leafSlidePerm Γ h₀ ^ j) h₀ = (Γ.σ ^ (j + 1)) h₀
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, _ => by
    rw [pow_one, pow_two, Equiv.Perm.mul_apply]
    exact leafSlidePerm_apply_h₀ hd
  | j + 2, _, hj => by
    have h2 := hd.two_le_valency
    have ih := leafSlidePerm_pow_h₀ hd (j + 1) (by omega) (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    have hne₀ : (Γ.σ ^ (j + 2)) h₀ ≠ h₀ := by
      intro heq
      have hdvd := (Γ.σ_pow_apply_eq_self_iff h₀ (j + 2)).mp heq
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hne₁ : (Γ.σ ^ (j + 2)) h₀ ≠ Γ.σ h₀ := by
      intro heq
      rw [← pow_one Γ.σ] at heq
      have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency h₀ (j + 2) 1).mp heq
      have heq' := hmod.eq_of_lt_of_lt (by omega) (by omega)
      omega
    have hnep : (Γ.σ ^ (j + 2)) h₀ ≠ Γ.σ.symm (Γ.partner h₀) := by
      intro heq
      have hs := congrArg Γ.s heq
      rw [Γ.s_σ_pow, Γ.s_σ_symm] at hs
      exact hd.s_partner_ne_s hs.symm
    rw [leafSlidePerm_apply_of_ne Γ h₀ hne₀ hne₁ hnep, ← Equiv.Perm.mul_apply, ← pow_succ']

theorem leafSlidePerm_pow_σ (hd : IsLeafSlideAngle Γ h₀) :
    ∀ j : ℕ, 1 ≤ j → j ≤ Γ.valency (Γ.s (Γ.partner h₀)) →
      (leafSlidePerm Γ h₀ ^ j) (Γ.σ h₀) = (Γ.σ ^ (j - 1)) (Γ.partner h₀)
  | 0, hj, _ => absurd hj (by omega)
  | 1, _, _ => by
    rw [pow_one, Nat.sub_self, pow_zero, Equiv.Perm.coe_one, id_eq]
    exact leafSlidePerm_apply_σ Γ h₀
  | j + 2, _, hj => by
    have ih := leafSlidePerm_pow_σ hd (j + 1) (by omega) (by omega)
    rw [pow_succ', Equiv.Perm.mul_apply, ih, show j + 1 - 1 = j by omega]
    let y := (Γ.σ ^ j) (Γ.partner h₀)
    have hne₀ : y ≠ h₀ := by
      intro heq
      have hs := congrArg Γ.s heq
      rw [Γ.s_σ_pow] at hs
      exact hd.s_partner_ne_s hs
    have hne₁ : y ≠ Γ.σ h₀ := by
      intro heq
      have hs := congrArg Γ.s heq
      rw [Γ.s_σ_pow, Γ.s_σ] at hs
      exact hd.s_partner_ne_s hs
    have hqp : Γ.σ.symm (Γ.partner h₀) =
        (Γ.σ ^ (Γ.valency (Γ.s (Γ.partner h₀)) - 1)) (Γ.partner h₀) := by
      apply Γ.σ.injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ']
      have hpos := Γ.valency_pos (Γ.s (Γ.partner h₀))
      rw [show Γ.valency (Γ.s (Γ.partner h₀)) - 1 + 1 =
        Γ.valency (Γ.s (Γ.partner h₀)) by omega]
      exact (Γ.σ_pow_valency_apply (Γ.partner h₀)).symm
    have hnep : y ≠ Γ.σ.symm (Γ.partner h₀) := by
      intro heq
      rw [hqp] at heq
      have hmod := (Γ.σ_pow_eq_pow_iff_modeq_valency (Γ.partner h₀) j
        (Γ.valency (Γ.s (Γ.partner h₀)) - 1)).mp heq
      have heq' := hmod.eq_of_lt_of_lt (by omega) (by omega)
      omega
    change leafSlidePerm Γ h₀ y = (Γ.σ ^ (j + 1)) (Γ.partner h₀)
    rw [leafSlidePerm_apply_of_ne Γ h₀ hne₀ hne₁ hnep]
    dsimp only [y]
    rw [← Equiv.Perm.mul_apply, ← pow_succ']

theorem leafSlidePerm_sameCycle_iff (hd : IsLeafSlideAngle Γ h₀) (x y : H) :
    (leafSlidePerm Γ h₀).SameCycle x y ↔
      leafSlideToVertex Γ h₀ x = leafSlideToVertex Γ h₀ y := by
  constructor
  · rintro ⟨z, rfl⟩
    cases z with
    | ofNat n => exact (leafSlideToVertex_perm_pow hd n x).symm
    | negSucc n =>
      let w := (leafSlidePerm Γ h₀ ^ Int.negSucc n) x
      have hback : (leafSlidePerm Γ h₀ ^ (n + 1)) w = x := by
        dsimp only [w]
        rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
        have hz : (↑(n + 1) : ℤ) + Int.negSucc n = 0 := by omega
        rw [hz, zpow_zero, Equiv.Perm.coe_one, id_eq]
      have hw := leafSlideToVertex_perm_pow hd (n + 1) w
      rwa [hback] at hw
  · intro hfv
    let w := leafSlideToVertex Γ h₀ x
    by_cases hwv : w = Γ.s h₀
    · have hsc : ∀ z : H, leafSlideToVertex Γ h₀ z = Γ.s h₀ →
          (leafSlidePerm Γ h₀).SameCycle h₀ z := by
        intro z hz
        have hne₁ : z ≠ Γ.σ h₀ := by
          intro hEq
          rw [hEq, leafSlideToVertex_σ] at hz
          exact hd.s_partner_ne_s hz
        rw [leafSlideToVertex_of_ne Γ h₀ hne₁] at hz
        have hspec := Γ.stepExponent_spec h₀ z hz.symm
        let m := Γ.stepExponent h₀ z hz.symm
        have hm1 : 1 ≤ m := hspec.1
        have hmle : m ≤ Γ.valency (Γ.s h₀) := hspec.2.1
        have hmpow : (Γ.σ ^ m) h₀ = z := hspec.2.2
        by_cases hmk : m = Γ.valency (Γ.s h₀)
        · rw [hmk, Γ.σ_pow_valency_apply] at hmpow
          subst hmpow
          exact Equiv.Perm.SameCycle.rfl
        · have hm1ne : m ≠ 1 := by
            intro hm_eq
            rw [hm_eq, pow_one] at hmpow
            exact hne₁ hmpow.symm
          refine ⟨((m - 1 : ℕ) : ℤ), ?_⟩
          rw [zpow_natCast, leafSlidePerm_pow_h₀ hd (m - 1) (by omega) (by omega),
            show m - 1 + 1 = m by omega, hmpow]
      exact (hsc x hwv).symm.trans (hsc y (hfv.symm.trans hwv))
    · by_cases hwp : w = Γ.s (Γ.partner h₀)
      · have hsc : ∀ z : H, leafSlideToVertex Γ h₀ z = Γ.s (Γ.partner h₀) →
            (leafSlidePerm Γ h₀).SameCycle (Γ.σ h₀) z := by
          intro z hz
          by_cases hz₁ : z = Γ.σ h₀
          · subst hz₁
            exact Equiv.Perm.SameCycle.rfl
          · rw [leafSlideToVertex_of_ne Γ h₀ hz₁] at hz
            have hspec := Γ.stepExponent_spec (Γ.partner h₀) z hz.symm
            let m := Γ.stepExponent (Γ.partner h₀) z hz.symm
            have hm1 : 1 ≤ m := hspec.1
            have hmle : m ≤ Γ.valency (Γ.s (Γ.partner h₀)) := hspec.2.1
            have hmpow : (Γ.σ ^ m) (Γ.partner h₀) = z := hspec.2.2
            by_cases hmk : m = Γ.valency (Γ.s (Γ.partner h₀))
            · rw [hmk, Γ.σ_pow_valency_apply] at hmpow
              subst hmpow
              refine ⟨1, ?_⟩
              rw [zpow_one]
              exact leafSlidePerm_apply_σ Γ h₀
            · refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
              rw [zpow_natCast, leafSlidePerm_pow_σ hd (m + 1) (by omega) (by omega),
                Nat.add_sub_cancel, hmpow]
        exact (hsc x hwp).symm.trans (hsc y (hfv.symm.trans hwp))
      · have hx₁ : x ≠ Γ.σ h₀ := by
          intro hEq
          apply hwp
          dsimp only [w]
          rw [hEq, leafSlideToVertex_σ]
        have hy₁ : y ≠ Γ.σ h₀ := by
          intro hEq
          apply hwp
          dsimp only [w]
          rw [hfv, hEq, leafSlideToVertex_σ]
        have hsx : Γ.s x = w := (leafSlideToVertex_of_ne Γ h₀ hx₁).symm
        have hsy : Γ.s y = w := (leafSlideToVertex_of_ne Γ h₀ hy₁).symm.trans hfv.symm
        have hspec := Γ.stepExponent_spec x y (hsx.trans hsy.symm)
        let m := Γ.stepExponent x y (hsx.trans hsy.symm)
        refine ⟨(m : ℤ), ?_⟩
        rw [zpow_natCast,
          leafSlidePerm_pow_of_ne_vp (hsx.symm ▸ hwv) (hsx.symm ▸ hwp) m]
        exact hspec.2.2

end PermProps

/-- Modified Brauer configuration obtained from `Γ` by Kauer leaf-sliding along a datum `h₀`. -/
noncomputable def leafSlideConfig {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (h₀ : H) (hd : IsLeafSlideAngle Γ h₀) :
    BrauerConfiguration H where
  σ := leafSlidePerm Γ h₀
  ψ := Γ.ψ
  m := Quotient.lift (fun x : H ↦ Γ.m (leafSlideToVertex Γ h₀ x)) fun x y hsc ↦ by
    have hsc' : (leafSlidePerm Γ h₀).SameCycle x y := hsc
    rw [(leafSlidePerm_sameCycle_iff hd x y).mp hsc']
  nonempty_angle := Γ.nonempty_angle
  m_pos w := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep w
    exact Γ.m_pos (leafSlideToVertex Γ h₀ x)
  exists_ne_ψ := Γ.exists_ne_ψ

private theorem leafSlideToVertex_surjective {H : Type u} [Fintype H] [DecidableEq H]
    {Γ : BrauerConfiguration H} {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) :
    Function.Surjective (leafSlideToVertex Γ h₀) := by
  intro w
  by_cases hw : w = Γ.s h₀
  · subst hw
    exact ⟨h₀, leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm⟩
  · obtain ⟨x, rfl⟩ := Γ.s_surjective w
    have hx₁ : x ≠ Γ.σ h₀ := fun h ↦ hw (h ▸ Γ.s_σ h₀)
    exact ⟨x, leafSlideToVertex_of_ne Γ h₀ hx₁⟩

section ConfigAPI

variable {H : Type u} [Fintype H] [DecidableEq H]
  {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H}

@[simp]
theorem leafSlideConfig_σ (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).σ = leafSlidePerm Γ h₀ := by
  unfold leafSlideConfig
  rfl

@[simp]
theorem leafSlideConfig_ψ (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).ψ = Γ.ψ := by
  unfold leafSlideConfig
  rfl

@[simp]
theorem leafSlideConfig_m_s (hd : IsLeafSlideAngle Γ h₀) (x : H) :
    (leafSlideConfig Γ h₀ hd).m ((leafSlideConfig Γ h₀ hd).s x) =
      Γ.m (leafSlideToVertex Γ h₀ x) := by
  unfold leafSlideConfig
  rfl

theorem s_leafSlideConfig_eq_iff (hd : IsLeafSlideAngle Γ h₀) (x y : H) :
    (leafSlideConfig Γ h₀ hd).s x = (leafSlideConfig Γ h₀ hd).s y ↔
      leafSlideToVertex Γ h₀ x = leafSlideToVertex Γ h₀ y := by
  rw [(leafSlideConfig Γ h₀ hd).s_eq_iff, leafSlideConfig_σ]
  exact leafSlidePerm_sameCycle_iff hd x y

theorem polygonOf_leafSlideConfig_eq_iff (hd : IsLeafSlideAngle Γ h₀) (x y : H) :
    (leafSlideConfig Γ h₀ hd).polygonOf x = (leafSlideConfig Γ h₀ hd).polygonOf y ↔
      Γ.polygonOf x = Γ.polygonOf y := by
  rw [(leafSlideConfig Γ h₀ hd).polygonOf_eq_iff, leafSlideConfig_ψ, Γ.polygonOf_eq_iff]

theorem isEdge_leafSlideConfig (hd : IsLeafSlideAngle Γ h₀)
    (U : (leafSlideConfig Γ h₀ hd).Polygon) : (leafSlideConfig Γ h₀ hd).IsEdge U := by
  obtain ⟨x, rfl⟩ := (leafSlideConfig Γ h₀ hd).exists_polygonOf_eq U
  have hedge := ((Γ.isBrauerTree_iff).mp inferInstance).1 (Γ.polygonOf x)
  rw [isEdge_iff, polygonSize_def] at hedge ⊢
  have hfin : (leafSlideConfig Γ h₀ hd).polygonFinset ((leafSlideConfig Γ h₀ hd).polygonOf x) =
      Γ.polygonFinset (Γ.polygonOf x) := by
    ext z
    rw [mem_polygonFinset_iff, mem_polygonFinset_iff, polygonOf_leafSlideConfig_eq_iff]
  rwa [hfin]

@[simp]
theorem partner_leafSlideConfig (hd : IsLeafSlideAngle Γ h₀) (x : H) :
    (leafSlideConfig Γ h₀ hd).partner x = Γ.partner x := by
  symm
  refine (isEdge_leafSlideConfig hd ((leafSlideConfig Γ h₀ hd).polygonOf x)).eq_partner_of_ne
    ?_ (partner_ne_of_isBrauerTree Γ x)
  rw [polygonOf_leafSlideConfig_eq_iff]
  exact Γ.polygonOf_partner x

/-- Canonical polygon bijection `(leafSlideConfig Γ h₀ hd).Polygon ≃ Γ.Polygon` (identity on
half-edge representatives). -/
noncomputable def leafSlidePolygonEquiv (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).Polygon ≃ Γ.Polygon where
  toFun := Quotient.lift Γ.polygonOf fun _ _ hψ ↦ (Γ.polygonOf_eq_iff).mpr hψ
  invFun := Quotient.lift (leafSlideConfig Γ h₀ hd).polygonOf fun _ _ hψ ↦
    ((leafSlideConfig Γ h₀ hd).polygonOf_eq_iff).mpr hψ
  left_inv U := by
    obtain ⟨x, rfl⟩ := (leafSlideConfig Γ h₀ hd).exists_polygonOf_eq U
    rfl
  right_inv U := by
    obtain ⟨x, rfl⟩ := Γ.exists_polygonOf_eq U
    rfl

@[simp]
theorem leafSlidePolygonEquiv_polygonOf (hd : IsLeafSlideAngle Γ h₀) (x : H) :
    leafSlidePolygonEquiv hd ((leafSlideConfig Γ h₀ hd).polygonOf x) = Γ.polygonOf x := by
  unfold leafSlidePolygonEquiv
  rfl

@[simp]
theorem card_polygon_leafSlideConfig (hd : IsLeafSlideAngle Γ h₀) :
    Nat.card (leafSlideConfig Γ h₀ hd).Polygon = Nat.card Γ.Polygon :=
  Nat.card_congr (leafSlidePolygonEquiv hd)

/-- Canonical vertex bijection `(leafSlideConfig Γ h₀ hd).Vertex ≃ Γ.Vertex` induced by
`leafSlideToVertex Γ h₀`. -/
noncomputable def leafSlideVertexEquiv (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).Vertex ≃ Γ.Vertex :=
  Equiv.ofBijective
    (Quotient.lift (leafSlideToVertex Γ h₀) fun x y hsc ↦ by
      have hsc' : (leafSlidePerm Γ h₀).SameCycle x y := hsc
      exact (leafSlidePerm_sameCycle_iff hd x y).mp hsc')
    ⟨fun w₁ w₂ hEq ↦ by
      obtain ⟨x, rfl⟩ := (leafSlideConfig Γ h₀ hd).s_surjective w₁
      obtain ⟨y, rfl⟩ := (leafSlideConfig Γ h₀ hd).s_surjective w₂
      exact (s_leafSlideConfig_eq_iff hd x y).mpr hEq,
    fun w ↦ by
      obtain ⟨x, hx⟩ := leafSlideToVertex_surjective hd w
      exact ⟨(leafSlideConfig Γ h₀ hd).s x, hx⟩⟩

@[simp]
theorem leafSlideVertexEquiv_s (hd : IsLeafSlideAngle Γ h₀) (x : H) :
    leafSlideVertexEquiv hd ((leafSlideConfig Γ h₀ hd).s x) = leafSlideToVertex Γ h₀ x := by
  unfold leafSlideVertexEquiv
  rfl

theorem m_leafSlideConfig_eq (hd : IsLeafSlideAngle Γ h₀)
    (w : (leafSlideConfig Γ h₀ hd).Vertex) :
    (leafSlideConfig Γ h₀ hd).m w = Γ.m (leafSlideVertexEquiv hd w) := by
  obtain ⟨x, rfl⟩ := (leafSlideConfig Γ h₀ hd).s_surjective w
  rw [leafSlideConfig_m_s, leafSlideVertexEquiv_s]

@[simp]
theorem exceptionalMult_leafSlideConfig (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).exceptionalMult = Γ.exceptionalMult := by
  let _ : Fintype Γ.Vertex := Fintype.ofFinite Γ.Vertex
  let _ : Fintype (leafSlideConfig Γ h₀ hd).Vertex :=
    Fintype.ofFinite (leafSlideConfig Γ h₀ hd).Vertex
  rw [exceptionalMult_def, exceptionalMult_def, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype]
  congr 1
  exact Fintype.sum_equiv (leafSlideVertexEquiv hd) _ _ fun w ↦ by
    rw [m_leafSlideConfig_eq]

theorem valency_leafSlideConfig_s_h₀ (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s h₀) =
      Γ.valency (Γ.s h₀) - 1 := by
  have h2 := hd.two_le_valency
  have hfix : ((leafSlideConfig Γ h₀ hd).σ ^ (Γ.valency (Γ.s h₀) - 1)) h₀ = h₀ := by
    rw [leafSlideConfig_σ, leafSlidePerm_pow_h₀ hd (Γ.valency (Γ.s h₀) - 1) (by omega) le_rfl,
      show Γ.valency (Γ.s h₀) - 1 + 1 = Γ.valency (Γ.s h₀) by omega]
    exact Γ.σ_pow_valency_apply h₀
  have hle : (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s h₀) ≤
      Γ.valency (Γ.s h₀) - 1 :=
    Nat.le_of_dvd (by omega) (((leafSlideConfig Γ h₀ hd).σ_pow_apply_eq_self_iff h₀ _).mp hfix)
  by_contra hne
  have hpos := (leafSlideConfig Γ h₀ hd).valency_pos ((leafSlideConfig Γ h₀ hd).s h₀)
  have hlt : (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s h₀) <
      Γ.valency (Γ.s h₀) - 1 := by omega
  have hper := (leafSlideConfig Γ h₀ hd).σ_pow_valency_apply h₀
  rw [leafSlideConfig_σ, leafSlidePerm_pow_h₀ hd _ (by omega) (by omega)] at hper
  have hdvd := (Γ.σ_pow_apply_eq_self_iff h₀ _).mp hper
  have hge := Nat.le_of_dvd (by omega) hdvd
  omega

theorem valency_leafSlideConfig_s_σ (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s (Γ.σ h₀)) =
      Γ.valency (Γ.s (Γ.partner h₀)) + 1 := by
  have hpos := Γ.valency_pos (Γ.s (Γ.partner h₀))
  have hfix : ((leafSlideConfig Γ h₀ hd).σ ^ (Γ.valency (Γ.s (Γ.partner h₀)) + 1)) (Γ.σ h₀) =
      Γ.σ h₀ := by
    rw [leafSlideConfig_σ, pow_succ', Equiv.Perm.mul_apply,
      leafSlidePerm_pow_σ hd (Γ.valency (Γ.s (Γ.partner h₀))) (by omega) le_rfl]
    have hqp : (Γ.σ ^ (Γ.valency (Γ.s (Γ.partner h₀)) - 1)) (Γ.partner h₀) =
        Γ.σ.symm (Γ.partner h₀) := by
      apply Γ.σ.injective
      rw [Equiv.apply_symm_apply, ← Equiv.Perm.mul_apply, ← pow_succ',
        show Γ.valency (Γ.s (Γ.partner h₀)) - 1 + 1 =
          Γ.valency (Γ.s (Γ.partner h₀)) by omega]
      exact Γ.σ_pow_valency_apply (Γ.partner h₀)
    rw [hqp]
    exact leafSlidePerm_apply_symm_partner hd
  have hle : (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s (Γ.σ h₀)) ≤
      Γ.valency (Γ.s (Γ.partner h₀)) + 1 :=
    Nat.le_of_dvd (by omega)
      (((leafSlideConfig Γ h₀ hd).σ_pow_apply_eq_self_iff (Γ.σ h₀) _).mp hfix)
  by_contra hne
  have hpos' := (leafSlideConfig Γ h₀ hd).valency_pos ((leafSlideConfig Γ h₀ hd).s (Γ.σ h₀))
  have hlt : (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s (Γ.σ h₀)) ≤
      Γ.valency (Γ.s (Γ.partner h₀)) := by omega
  have hper := (leafSlideConfig Γ h₀ hd).σ_pow_valency_apply (Γ.σ h₀)
  rw [leafSlideConfig_σ, leafSlidePerm_pow_σ hd _ (by omega) hlt] at hper
  have hs := congrArg Γ.s hper
  rw [Γ.s_σ_pow, Γ.s_σ] at hs
  exact hd.s_partner_ne_s hs

theorem valency_leafSlideConfig_s_of_ne_vp (hd : IsLeafSlideAngle Γ h₀) {x : H}
    (hxv : Γ.s x ≠ Γ.s h₀) (hxp : Γ.s x ≠ Γ.s (Γ.partner h₀)) :
    (leafSlideConfig Γ h₀ hd).valency ((leafSlideConfig Γ h₀ hd).s x) =
      Γ.valency (Γ.s x) := by
  rw [valency_s, anglePeriod_def, leafSlideConfig_σ, valency_s, anglePeriod_def]
  have hper : ∀ n : ℕ, (leafSlidePerm Γ h₀ ^ n) x = x ↔ (Γ.σ ^ n) x = x := fun n ↦ by
    rw [leafSlidePerm_pow_of_ne_vp hxv hxp n]
  have hdvd₁ : Function.minimalPeriod (leafSlidePerm Γ h₀) x ∣
      Function.minimalPeriod Γ.σ x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact (hper _).mpr (Function.isPeriodicPt_minimalPeriod Γ.σ x)
  have hdvd₂ : Function.minimalPeriod Γ.σ x ∣
      Function.minimalPeriod (leafSlidePerm Γ h₀) x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd]
    exact (hper _).mp (Function.isPeriodicPt_minimalPeriod (leafSlidePerm Γ h₀) x)
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

theorem isTruncated_leafSlideConfig_partner_σ (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).IsTruncated
      ((leafSlideConfig Γ h₀ hd).s (Γ.partner (Γ.σ h₀))) := by
  rw [isTruncated_iff, leafSlideConfig_m_s,
    valency_leafSlideConfig_s_of_ne_vp hd hd.s_partner_σ_ne_s hd.s_partner_ne_s_partner_σ.symm]
  have hne : Γ.partner (Γ.σ h₀) ≠ Γ.σ h₀ := partner_ne_of_isBrauerTree Γ (Γ.σ h₀)
  rw [leafSlideToVertex_of_ne Γ h₀ hne, hd.valency_partner_σ_eq_one, hd.m_partner_σ_eq_one]

theorem not_isTruncated_leafSlideConfig_s_σ (hd : IsLeafSlideAngle Γ h₀) :
    ¬ (leafSlideConfig Γ h₀ hd).IsTruncated ((leafSlideConfig Γ h₀ hd).s (Γ.σ h₀)) := by
  rw [isTruncated_iff, valency_leafSlideConfig_s_σ hd, leafSlideConfig_m_s, leafSlideToVertex_σ]
  have hv := Γ.valency_pos (Γ.s (Γ.partner h₀))
  have hm := Γ.m_pos (Γ.s (Γ.partner h₀))
  have hmul : 1 * (Γ.valency (Γ.s (Γ.partner h₀)) + 1) ≤
      Γ.m (Γ.s (Γ.partner h₀)) * (Γ.valency (Γ.s (Γ.partner h₀)) + 1) :=
    Nat.mul_le_mul_right _ hm
  have hgt : 1 < Γ.m (Γ.s (Γ.partner h₀)) * (Γ.valency (Γ.s (Γ.partner h₀)) + 1) :=
    lt_of_lt_of_le (by omega) hmul
  exact Nat.ne_of_gt hgt

theorem isTruncated_leafSlideConfig_s_h₀_iff (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).IsTruncated ((leafSlideConfig Γ h₀ hd).s h₀) ↔
      Γ.valency (Γ.s h₀) = 2 := by
  have h2 := hd.two_le_valency
  rw [isTruncated_iff, valency_leafSlideConfig_s_h₀ hd, leafSlideConfig_m_s,
    leafSlideToVertex_of_ne Γ h₀ hd.σ_ne_self.symm, hd.m_s_eq_one, one_mul]
  omega

end ConfigAPI

section IsBrauerTreeSlide

private noncomputable def leafSlideTargetGraph {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) (h₀ : H) :
    SimpleGraph Γ.Vertex :=
  Γ.underlyingSimpleGraph.deleteEdges {s(Γ.s h₀, Γ.s (Γ.partner (Γ.σ h₀)))} ⊔
    SimpleGraph.edge (Γ.s (Γ.partner h₀)) (Γ.s (Γ.partner (Γ.σ h₀)))

private theorem adj_leaf_eq_s {H : Type u} [Fintype H]
    {Γ : BrauerConfiguration H} {h₀ : H} (hd : IsLeafSlideAngle Γ h₀) {z : Γ.Vertex}
    (hadj : Γ.underlyingSimpleGraph.Adj (Γ.s (Γ.partner (Γ.σ h₀))) z) :
    z = Γ.s h₀ := by
  obtain ⟨_, y, hsy, hsp⟩ := (Γ.underlyingSimpleGraph_adj _ _).mp hadj
  have hy := hd.eq_partner_σ_of_s_eq hsy
  rw [← hsp, hy, Γ.partner_partner, Γ.s_σ]

private theorem path_not_mem_leaf_of_ne {H : Type u} [Fintype H]
    {Γ : BrauerConfiguration H} {h₀ : H} (hd : IsLeafSlideAngle Γ h₀)
    {a b : Γ.Vertex} (ha : a ≠ Γ.s (Γ.partner (Γ.σ h₀)))
    (hb : b ≠ Γ.s (Γ.partner (Γ.σ h₀)))
    (q : Γ.underlyingSimpleGraph.Walk a b) (hq : q.IsPath) :
    Γ.s (Γ.partner (Γ.σ h₀)) ∉ q.support := by
  induction q with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact ha.symm
  | @cons x y z hadj q' ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hq
    have hy : y ≠ Γ.s (Γ.partner (Γ.σ h₀)) := by
      intro hy_eq
      subst hy_eq
      cases q' with
      | nil => exact hb rfl
      | @cons _ d _ hadj₂ q'' =>
        have hx_v : x = Γ.s h₀ := adj_leaf_eq_s hd hadj.symm
        have hd_v : d = Γ.s h₀ := adj_leaf_eq_s hd hadj₂
        have hxd : x = d := hx_v.trans hd_v.symm
        subst hxd
        have hmem_x : x ∈ (SimpleGraph.Walk.cons hadj₂ q'').support := by
          rw [SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q'')
        exact hq.2 hmem_x
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (hEq | hmem)
    · exact ha hEq.symm
    · exact ih hy hb hq.1 hmem

private theorem edges_mem_target_of_not_mem_leaf {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) (h₀ : H)
    {a b : Γ.Vertex} (q : Γ.underlyingSimpleGraph.Walk a b)
    (hnot : Γ.s (Γ.partner (Γ.σ h₀)) ∉ q.support) :
    ∀ e ∈ q.edges, e ∈ (leafSlideTargetGraph Γ h₀).edgeSet := by
  intro e he
  have hsub : e ∈ Γ.underlyingSimpleGraph.edgeSet := q.edges_subset_edgeSet he
  induction e using Sym2.ind with
  | _ x y =>
    rw [SimpleGraph.mem_edgeSet] at hsub ⊢
    unfold leafSlideTargetGraph
    rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
    refine Or.inl ⟨hsub, ?_⟩
    intro hEq
    have hmem_y : y ∈ q.support := q.snd_mem_support_of_mem_edges he
    have hmem_x : x ∈ q.support := q.fst_mem_support_of_mem_edges he
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hnot hmem_y
    · exact hnot hmem_x

private theorem isTree_leafSlideTargetGraph {H : Type u} [Fintype H]
    {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H}
    (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideTargetGraph Γ h₀).IsTree := by
  have hTree := ((Γ.isBrauerTree_iff).mp inferInstance).2.2.2.1
  let G₁ := Γ.underlyingSimpleGraph.deleteEdges {s(Γ.s h₀, Γ.s (Γ.partner (Γ.σ h₀)))}
  have hacyc₁ : G₁.IsAcyclic := hTree.isAcyclic.anti (SimpleGraph.deleteEdges_le _)
  have hnreach : ¬ G₁.Reachable (Γ.s (Γ.partner h₀)) (Γ.s (Γ.partner (Γ.σ h₀))) := by
    rintro ⟨w⟩
    have haux : ∀ (a b : Γ.Vertex), G₁.Walk a b →
        a = Γ.s (Γ.partner (Γ.σ h₀)) → a = b := by
      intro a b q ha
      cases q with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        subst ha
        rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hadj
        have hz := adj_leaf_eq_s hd hadj.1
        subst hz
        exact absurd Sym2.eq_swap hadj.2
    exact hd.s_partner_ne_s_partner_σ (haux _ _ w.reverse rfl).symm
  have hacyc₂ : (leafSlideTargetGraph Γ h₀).IsAcyclic :=
    hacyc₁.sup_edge_of_not_reachable hnreach
  have hreach_p : ∀ w : Γ.Vertex,
      (leafSlideTargetGraph Γ h₀).Reachable (Γ.s (Γ.partner h₀)) w := by
    intro w
    by_cases hwu : w = Γ.s (Γ.partner (Γ.σ h₀))
    · subst hwu
      refine SimpleGraph.Adj.reachable ?_
      unfold leafSlideTargetGraph
      rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hd.s_partner_ne_s_partner_σ⟩
    · obtain ⟨q, hq, _⟩ := hTree.existsUnique_path (Γ.s (Γ.partner h₀)) w
      have hnot := path_not_mem_leaf_of_ne hd hd.s_partner_ne_s_partner_σ hwu q hq
      exact ⟨q.transfer (leafSlideTargetGraph Γ h₀)
        (edges_mem_target_of_not_mem_leaf Γ h₀ q hnot)⟩
  have : Nonempty Γ.Vertex := ⟨Γ.s h₀⟩
  exact ⟨⟨fun w₁ w₂ ↦ (hreach_p w₁).symm.trans (hreach_p w₂)⟩, hacyc₂⟩

variable {H : Type u} [Fintype H] [DecidableEq H]
  {Γ : BrauerConfiguration H} [Γ.IsBrauerTree] {h₀ : H}

private noncomputable def leafSlideUnderlyingIso (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).underlyingSimpleGraph ≃g leafSlideTargetGraph Γ h₀ where
  toEquiv := leafSlideVertexEquiv hd
  map_rel_iff' := @fun w₁' w₂' ↦ by
    obtain ⟨x₁, rfl⟩ := (leafSlideConfig Γ h₀ hd).s_surjective w₁'
    obtain ⟨x₂, rfl⟩ := (leafSlideConfig Γ h₀ hd).s_surjective w₂'
    rw [(leafSlideConfig Γ h₀ hd).underlyingSimpleGraph_adj, leafSlideVertexEquiv_s,
      leafSlideVertexEquiv_s]
    let w₁ := leafSlideToVertex Γ h₀ x₁
    let w₂ := leafSlideToVertex Γ h₀ x₂
    change (leafSlideTargetGraph Γ h₀).Adj w₁ w₂ ↔
      (leafSlideConfig Γ h₀ hd).s x₁ ≠ (leafSlideConfig Γ h₀ hd).s x₂ ∧
        ∃ x : H, (leafSlideConfig Γ h₀ hd).s x = (leafSlideConfig Γ h₀ hd).s x₁ ∧
          (leafSlideConfig Γ h₀ hd).s ((leafSlideConfig Γ h₀ hd).partner x) =
            (leafSlideConfig Γ h₀ hd).s x₂
    simp only [ne_eq, s_leafSlideConfig_eq_iff hd, partner_leafSlideConfig hd]
    change (leafSlideTargetGraph Γ h₀).Adj w₁ w₂ ↔
      w₁ ≠ w₂ ∧ ∃ x : H, leafSlideToVertex Γ h₀ x = w₁ ∧
        leafSlideToVertex Γ h₀ (Γ.partner x) = w₂
    unfold leafSlideTargetGraph
    rw [SimpleGraph.sup_adj, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      SimpleGraph.edge_adj]
    constructor
    · rintro (⟨hadjG, hne_edge⟩ | ⟨hpair, hne⟩)
      · obtain ⟨hne, x, hsx, hsp⟩ := (Γ.underlyingSimpleGraph_adj w₁ w₂).mp hadjG
        have hx₁ : x ≠ Γ.σ h₀ := by
          intro hEq
          apply hne_edge
          rw [← hsx, ← hsp, hEq, Γ.s_σ]
        have hpx₁ : Γ.partner x ≠ Γ.σ h₀ := by
          intro hEq
          have hx_eq : x = Γ.partner (Γ.σ h₀) := by
            rw [← hEq, Γ.partner_partner]
          apply hne_edge
          rw [← hsx, ← hsp, hx_eq, Γ.partner_partner, Γ.s_σ, Sym2.eq_swap]
        exact ⟨hne, x, (leafSlideToVertex_of_ne Γ h₀ hx₁).trans hsx,
          (leafSlideToVertex_of_ne Γ h₀ hpx₁).trans hsp⟩
      · refine ⟨hne, ?_⟩
        have hne_u : Γ.partner (Γ.σ h₀) ≠ Γ.σ h₀ := partner_ne_of_isBrauerTree Γ (Γ.σ h₀)
        rcases hpair with ⟨hw₁, hw₂⟩ | ⟨hw₁, hw₂⟩
        · exact ⟨Γ.σ h₀, (leafSlideToVertex_σ Γ h₀).trans hw₁.symm,
            (leafSlideToVertex_of_ne Γ h₀ hne_u).trans hw₂.symm⟩
        · exact ⟨Γ.partner (Γ.σ h₀), (leafSlideToVertex_of_ne Γ h₀ hne_u).trans hw₁.symm,
            by rw [Γ.partner_partner, leafSlideToVertex_σ, hw₂]⟩
    · rintro ⟨hne, x, hx₁, hx₂⟩
      by_cases hx_eq : x = Γ.σ h₀
      · subst x
        have hne_u : Γ.partner (Γ.σ h₀) ≠ Γ.σ h₀ := partner_ne_of_isBrauerTree Γ (Γ.σ h₀)
        rw [leafSlideToVertex_σ] at hx₁
        rw [leafSlideToVertex_of_ne Γ h₀ hne_u] at hx₂
        exact Or.inr ⟨Or.inl ⟨hx₁.symm, hx₂.symm⟩, hne⟩
      · by_cases hpx_eq : Γ.partner x = Γ.σ h₀
        · have hx_part : x = Γ.partner (Γ.σ h₀) := by
            rw [← hpx_eq, Γ.partner_partner]
          subst x
          rw [leafSlideToVertex_of_ne Γ h₀ hx_eq] at hx₁
          rw [Γ.partner_partner, leafSlideToVertex_σ] at hx₂
          exact Or.inr ⟨Or.inr ⟨hx₁.symm, hx₂.symm⟩, hne⟩
        · rw [leafSlideToVertex_of_ne Γ h₀ hx_eq] at hx₁
          rw [leafSlideToVertex_of_ne Γ h₀ hpx_eq] at hx₂
          refine Or.inl ⟨(Γ.underlyingSimpleGraph_adj _ _).mpr
            ⟨hne, x, hx₁, hx₂⟩, ?_⟩
          intro hedge
          rw [← hx₁, ← hx₂, Sym2.eq_iff] at hedge
          rcases hedge with ⟨_, hsp⟩ | ⟨hsx, _⟩
          · have hpx_u := hd.eq_partner_σ_of_s_eq hsp
            have hx_s := Γ.partner_injective hpx_u
            exact hx_eq hx_s
          · have hx_u := hd.eq_partner_σ_of_s_eq hsx
            rw [hx_u, Γ.partner_partner] at hpx_eq
            exact hpx_eq rfl

/-- Kauer leaf-sliding preserves the `IsBrauerTree` class. -/
theorem IsLeafSlideAngle.isBrauerTree_leafSlideConfig (hd : IsLeafSlideAngle Γ h₀) :
    (leafSlideConfig Γ h₀ hd).IsBrauerTree := by
  obtain ⟨_, hloop, hunique, _, hatMost⟩ := (Γ.isBrauerTree_iff).mp inferInstance
  refine ((leafSlideConfig Γ h₀ hd).isBrauerTree_iff).mpr
    ⟨isEdge_leafSlideConfig hd, ?_, ?_, ?_, ?_⟩
  · intro x hs
    rw [partner_leafSlideConfig, s_leafSlideConfig_eq_iff] at hs
    by_cases hx₁ : x = Γ.σ h₀
    · subst x
      have hne_u : Γ.partner (Γ.σ h₀) ≠ Γ.σ h₀ := partner_ne_of_isBrauerTree Γ (Γ.σ h₀)
      rw [leafSlideToVertex_of_ne Γ h₀ hne_u, leafSlideToVertex_σ] at hs
      exact hd.s_partner_ne_s_partner_σ hs.symm
    · by_cases hpx₁ : Γ.partner x = Γ.σ h₀
      · have hx_u : x = Γ.partner (Γ.σ h₀) := by
          rw [← hpx₁, Γ.partner_partner]
        subst x
        rw [Γ.partner_partner, leafSlideToVertex_σ, leafSlideToVertex_of_ne Γ h₀ hx₁] at hs
        exact hd.s_partner_ne_s_partner_σ hs
      · rw [leafSlideToVertex_of_ne Γ h₀ hpx₁, leafSlideToVertex_of_ne Γ h₀ hx₁] at hs
        exact hloop x hs
  · intro x₁ x₂ hs₁ hs₂
    rw [s_leafSlideConfig_eq_iff] at hs₁
    rw [partner_leafSlideConfig, partner_leafSlideConfig, s_leafSlideConfig_eq_iff] at hs₂
    have hne_u : Γ.partner (Γ.σ h₀) ≠ Γ.σ h₀ := partner_ne_of_isBrauerTree Γ (Γ.σ h₀)
    by_cases hx₁ : x₁ = Γ.σ h₀
    · subst x₁
      rw [leafSlideToVertex_of_ne Γ h₀ hne_u] at hs₂
      have hpx₂_ne : Γ.partner x₂ ≠ Γ.σ h₀ := by
        intro hEq
        rw [hEq, leafSlideToVertex_σ] at hs₂
        exact hd.s_partner_ne_s_partner_σ hs₂.symm
      rw [leafSlideToVertex_of_ne Γ h₀ hpx₂_ne] at hs₂
      exact (Γ.partner_injective (hd.eq_partner_σ_of_s_eq hs₂.symm)).symm
    · by_cases hx₂ : x₂ = Γ.σ h₀
      · subst x₂
        rw [leafSlideToVertex_of_ne Γ h₀ hne_u] at hs₂
        have hpx₁_ne : Γ.partner x₁ ≠ Γ.σ h₀ := by
          intro hEq
          rw [hEq, leafSlideToVertex_σ] at hs₂
          exact hd.s_partner_ne_s_partner_σ hs₂
        rw [leafSlideToVertex_of_ne Γ h₀ hpx₁_ne] at hs₂
        exact Γ.partner_injective (hd.eq_partner_σ_of_s_eq hs₂)
      · rw [leafSlideToVertex_of_ne Γ h₀ hx₁, leafSlideToVertex_of_ne Γ h₀ hx₂] at hs₁
        by_cases hpx₁ : Γ.partner x₁ = Γ.σ h₀
        · have hx₁_eq : x₁ = Γ.partner (Γ.σ h₀) := by
            rw [← hpx₁, Γ.partner_partner]
          subst hx₁_eq
          exact (hd.eq_partner_σ_of_s_eq hs₁.symm).symm
        · by_cases hpx₂ : Γ.partner x₂ = Γ.σ h₀
          · have hx₂_eq : x₂ = Γ.partner (Γ.σ h₀) := by
              rw [← hpx₂, Γ.partner_partner]
            subst hx₂_eq
            exact hd.eq_partner_σ_of_s_eq hs₁
          · rw [leafSlideToVertex_of_ne Γ h₀ hpx₁, leafSlideToVertex_of_ne Γ h₀ hpx₂] at hs₂
            exact hunique hs₁ hs₂
  · exact (leafSlideUnderlyingIso hd).symm.isTree_iff.mp (isTree_leafSlideTargetGraph hd)
  · intro w₁ w₂ hw₁ hw₂
    rw [m_leafSlideConfig_eq] at hw₁ hw₂
    exact (leafSlideVertexEquiv hd).injective (hatMost hw₁ hw₂)

end IsBrauerTreeSlide

end LeafSlideConfig

section TreeDistanceDescent

/-- Every Brauer tree `Γ` possesses a vertex `w₀` outside which all vertices have multiplicity
`1`. -/
theorem exists_root_forall_ne_m_eq_one {H : Type u} [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] :
    ∃ w₀ : Γ.Vertex, ∀ w : Γ.Vertex, w ≠ w₀ → Γ.m w = 1 := by
  by_cases hex : ∃ w₀ : Γ.Vertex, 1 < Γ.m w₀
  · obtain ⟨w₀, hw₀⟩ := hex
    refine ⟨w₀, fun w hne ↦ ?_⟩
    by_contra hne1
    have hgt : 1 < Γ.m w := by
      have := Γ.m_pos w
      omega
    exact hne (IsBrauerTree.atMostOne_exceptional hgt hw₀)
  · obtain ⟨h⟩ := Γ.nonempty
    refine ⟨Γ.s h, fun w _ ↦ ?_⟩
    have hle : ¬ (1 < Γ.m w) := fun hw ↦ hex ⟨w, hw⟩
    have := Γ.m_pos w
    omega

private noncomputable def treeDist {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (w₀ w : V) : ℕ :=
  (hT.existsUnique_path w₀ w).choose.length

private theorem treeDist_eq_iff {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {w₀ w : V} {d : ℕ} (q : G.Walk w₀ w) (hq : q.IsPath) :
    treeDist hT w₀ w = d ↔ q.length = d := by
  have hunique := (hT.existsUnique_path w₀ w).choose_spec.2 q hq
  unfold treeDist
  rw [← hunique]

private theorem treeDist_self {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (w₀ : V) :
    treeDist hT w₀ w₀ = 0 :=
  (treeDist_eq_iff hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).mpr rfl

private theorem treeDist_eq_zero_iff {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (w₀ w : V) : treeDist hT w₀ w = 0 ↔ w = w₀ := by
  refine ⟨fun h0 ↦ ?_, fun hEq ↦ hEq ▸ treeDist_self hT w₀⟩
  change (hT.existsUnique_path w₀ w).choose.length = 0 at h0
  generalize (hT.existsUnique_path w₀ w).choose = q at h0
  cases q with
  | nil => rfl
  | cons _ _ => simp at h0

private theorem adj_of_treeDist_eq_one {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    {w₀ w : V} (h1 : treeDist hT w₀ w = 1) : G.Adj w₀ w := by
  change (hT.existsUnique_path w₀ w).choose.length = 1 at h1
  generalize (hT.existsUnique_path w₀ w).choose = q at h1
  cases q with
  | nil => simp at h1
  | @cons _ z _ hadj q' =>
    cases q' with
    | nil => exact hadj
    | cons _ _ => simp at h1

/-- Sum of unique tree-path distances from `w₀` to all vertices of a Brauer tree `Γ`. -/
noncomputable def brauerTreeTotalDist {H : Type u} [Fintype H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (w₀ : Γ.Vertex) : ℕ :=
  let _ : Fintype Γ.Vertex := Fintype.ofFinite Γ.Vertex
  ∑ w : Γ.Vertex, treeDist ((Γ.isBrauerTree_iff).mp inferInstance).2.2.2.1 w₀ w

private theorem treeDist_congr_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (iso : G₁ ≃g G₂) (hT₁ : G₁.IsTree) (hT₂ : G₂.IsTree) (w₀ w : V₁) :
    treeDist hT₁ w₀ w = treeDist hT₂ (iso w₀) (iso w) := by
  let q := (hT₁.existsUnique_path w₀ w).choose
  have hq : q.IsPath := (hT₁.existsUnique_path w₀ w).choose_spec.1
  have hmap : (q.map iso.toHom).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
    exact hq.support_nodup.map iso.injective
  have heq : treeDist hT₂ (iso.toHom w₀) (iso.toHom w) = q.length :=
    (treeDist_eq_iff hT₂ (q.map iso.toHom) hmap).mpr (SimpleGraph.Walk.length_map _ _)
  exact heq.symm

/-- **Star-or-Slide Dichotomy**: around any vertex `w₀` of a Brauer tree `Γ` outside which all
multiplicities equal `1`, either `Γ` is star-shaped around `w₀` or there exists a leaf-slide datum
`h₀` whose leaf-slid Brauer tree strictly decreases `brauerTreeTotalDist`. -/
theorem star_or_exists_leafSlideDatum_lt {H : Type u} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [Γ.IsBrauerTree] (w₀ : Γ.Vertex)
    (hm_other : ∀ w : Γ.Vertex, w ≠ w₀ → Γ.m w = 1) :
    (∀ h : H, Γ.s h ≠ w₀ → Γ.s (Γ.partner h) = w₀) ∨
      ∃ (h₀ : H) (hd : IsLeafSlideAngle Γ h₀) (w₀' : (leafSlideConfig Γ h₀ hd).Vertex),
        let _ : (leafSlideConfig Γ h₀ hd).IsBrauerTree := hd.isBrauerTree_leafSlideConfig
        (∀ w' : (leafSlideConfig Γ h₀ hd).Vertex, w' ≠ w₀' →
          (leafSlideConfig Γ h₀ hd).m w' = 1) ∧
          brauerTreeTotalDist (leafSlideConfig Γ h₀ hd) w₀' < brauerTreeTotalDist Γ w₀ := by
  classical
  let _ : Fintype Γ.Vertex := Fintype.ofFinite Γ.Vertex
  obtain ⟨_, hloop, hunique, hTree, _⟩ := (Γ.isBrauerTree_iff).mp inferInstance
  by_cases hstar : ∀ h : H, Γ.s h ≠ w₀ → Γ.s (Γ.partner h) = w₀
  · exact Or.inl hstar
  · refine Or.inr ?_
    push Not at hstar
    obtain ⟨h_bad, hs_bad, hsp_bad⟩ := hstar
    have hex_ge2 : ∃ x : Γ.Vertex, 2 ≤ treeDist hTree w₀ x := by
      by_contra hall
      push Not at hall
      let x := Γ.s h_bad
      let y := Γ.s (Γ.partner h_bad)
      have hx0 : treeDist hTree w₀ x ≠ 0 :=
        mt (treeDist_eq_zero_iff hTree w₀ x).mp hs_bad
      have hy0 : treeDist hTree w₀ y ≠ 0 :=
        mt (treeDist_eq_zero_iff hTree w₀ y).mp hsp_bad
      have hx_lt := hall x
      have hy_lt := hall y
      have hx1 : treeDist hTree w₀ x = 1 := by omega
      have hy1 : treeDist hTree w₀ y = 1 := by omega
      have hadj_wx : Γ.underlyingSimpleGraph.Adj w₀ x := adj_of_treeDist_eq_one hTree hx1
      have hadj_xy : Γ.underlyingSimpleGraph.Adj x y :=
        (Γ.underlyingSimpleGraph_adj x y).mpr ⟨(hloop h_bad).symm, h_bad, rfl, rfl⟩
      let p2 : Γ.underlyingSimpleGraph.Walk w₀ y :=
        SimpleGraph.Walk.cons hadj_wx (SimpleGraph.Walk.cons hadj_xy SimpleGraph.Walk.nil)
      have hp2 : p2.IsPath := by
        rw [SimpleGraph.Walk.isPath_def]
        dsimp only [p2]
        simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          List.nodup_nil, and_true]
        exact ⟨not_or.mpr ⟨hs_bad.symm, hsp_bad.symm⟩, (hloop h_bad).symm, not_false⟩
      have h2 := (treeDist_eq_iff hTree p2 hp2).mpr rfl
      change treeDist hTree w₀ y = 2 at h2
      omega
    obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image Finset.univ (treeDist hTree w₀)
      ⟨w₀, Finset.mem_univ w₀⟩
    obtain ⟨x₂, hx₂⟩ := hex_ge2
    have hD_ge2 : 2 ≤ treeDist hTree w₀ u₀ := hx₂.trans (hu₀_max x₂ (Finset.mem_univ x₂))
    let D := treeDist hTree w₀ u₀
    let P₀ := (hTree.existsUnique_path w₀ u₀).choose
    have hP₀ : P₀.IsPath := (hTree.existsUnique_path w₀ u₀).choose_spec.1
    have hP₀_len : P₀.reverse.length = D := by
      rw [SimpleGraph.Walk.length_reverse]
      rfl
    have hP₀_rev : P₀.reverse.IsPath := P₀.isPath_reverse_iff.mpr hP₀
    cases hrev : P₀.reverse with
    | nil =>
      rw [hrev, SimpleGraph.Walk.length_nil] at hP₀_len
      omega
    | @cons _ v _ hadj_u₀v Q₁ =>
      cases hq1 : Q₁ with
      | nil =>
        rw [hrev, hq1, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hP₀_len
        omega
      | @cons _ p _ hadj_vp Q₂ =>
        rw [hq1] at hrev
        rw [hrev] at hP₀_rev hP₀_len
        simp only [SimpleGraph.Walk.length_cons] at hP₀_len
        have hQ₁_path : (SimpleGraph.Walk.cons hadj_vp Q₂).IsPath := hP₀_rev.of_cons
        have hQ₂_path : Q₂.IsPath := hQ₁_path.of_cons
        have hdist_v : treeDist hTree w₀ v = D - 1 := by
          refine (treeDist_eq_iff hTree (SimpleGraph.Walk.cons hadj_vp Q₂).reverse
            ((SimpleGraph.Walk.cons hadj_vp Q₂).isPath_reverse_iff.mpr hQ₁_path)).mpr ?_
          rw [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons]
          omega
        have hdist_p : treeDist hTree w₀ p = D - 2 := by
          refine (treeDist_eq_iff hTree Q₂.reverse (Q₂.isPath_reverse_iff.mpr hQ₂_path)).mpr ?_
          rw [SimpleGraph.Walk.length_reverse]
          omega
        have hv_ne_w₀ : v ≠ w₀ := by
          intro hEq
          rw [hEq, treeDist_self] at hdist_v
          omega
        have hm_v : Γ.m v = 1 := hm_other v hv_ne_w₀
        obtain ⟨_, h₀, hs_h₀, hsp_h₀⟩ := (Γ.underlyingSimpleGraph_adj v p).mp hadj_vp
        obtain ⟨_, b, hs_b, hsp_b⟩ := (Γ.underlyingSimpleGraph_adj v u₀).mp hadj_u₀v.symm
        have hb_ne_h₀ : b ≠ h₀ := by
          intro hEq
          rw [hEq, hsp_h₀] at hsp_b
          rw [← hsp_b, hdist_p] at hD_ge2
          have hlt : D - 2 < D := by omega
          have heqD : treeDist hTree w₀ u₀ = D := rfl
          rw [← hsp_b, hdist_p] at heqD
          omega
        have hval_v : 2 ≤ Γ.valency (Γ.s h₀) := by
          by_contra hlt2
          have hpos := Γ.valency_pos (Γ.s h₀)
          have h1 : Γ.valency (Γ.s h₀) = 1 := by omega
          exact hb_ne_h₀ (eq_of_s_eq_of_valency_eq_one h1 (hs_b.trans hs_h₀.symm))
        have hσ_ne : Γ.σ h₀ ≠ h₀ := by
          intro hEq
          have hp : (Γ.σ ^ 1) h₀ = h₀ := by
            rw [pow_one]
            exact hEq
          have hdvd := (Γ.σ_pow_apply_eq_self_iff h₀ 1).mp hp
          have hle := Nat.le_of_dvd Nat.one_pos hdvd
          omega
        let u := Γ.s (Γ.partner (Γ.σ h₀))
        have hu_ne_p : u ≠ p := by
          intro hEq
          exact hσ_ne (hunique ((Γ.s_σ h₀).trans rfl) (hEq.trans hsp_h₀.symm))
        have hu_ne_v : u ≠ v := by
          rw [← hs_h₀, ← Γ.s_σ h₀]
          exact hloop (Γ.σ h₀)
        have hadj_vu : Γ.underlyingSimpleGraph.Adj v u :=
          (Γ.underlyingSimpleGraph_adj v u).mpr
            ⟨hu_ne_v.symm, Γ.σ h₀, (Γ.s_σ h₀).trans hs_h₀, rfl⟩
        have hu_not_Q₁ : u ∉ (SimpleGraph.Walk.cons hadj_vp Q₂).support := by
          intro hmem
          have heq_up := hTree.isAcyclic.eq_snd_of_adj_start hQ₁_path hadj_vu hmem
          rw [SimpleGraph.Walk.snd_cons] at heq_up
          exact hu_ne_p heq_up
        let R_u : Γ.underlyingSimpleGraph.Walk u w₀ :=
          SimpleGraph.Walk.cons hadj_vu.symm (SimpleGraph.Walk.cons hadj_vp Q₂)
        have hR_u : R_u.IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff hadj_vu.symm _).mpr ⟨hQ₁_path, hu_not_Q₁⟩
        have hdist_u : treeDist hTree w₀ u = D := by
          refine (treeDist_eq_iff hTree R_u.reverse (R_u.isPath_reverse_iff.mpr hR_u)).mpr ?_
          rw [SimpleGraph.Walk.length_reverse]
          dsimp only [R_u]
          simp only [SimpleGraph.Walk.length_cons]
          omega
        have hu_ne_w₀ : u ≠ w₀ := by
          intro hEq
          rw [hEq, treeDist_self] at hdist_u
          omega
        have hm_u : Γ.m u = 1 := hm_other u hu_ne_w₀
        have hu_unique_adj : ∀ z : Γ.Vertex, Γ.underlyingSimpleGraph.Adj u z → z = v := by
          intro z hadj_uz
          by_cases hz_mem : z ∈ R_u.support
          · have heq := hTree.isAcyclic.eq_snd_of_adj_start hR_u hadj_uz hz_mem
            dsimp only [R_u] at heq
            rwa [SimpleGraph.Walk.snd_cons] at heq
          · let R_z : Γ.underlyingSimpleGraph.Walk z w₀ :=
              SimpleGraph.Walk.cons hadj_uz.symm R_u
            have hR_z : R_z.IsPath :=
              (SimpleGraph.Walk.cons_isPath_iff hadj_uz.symm R_u).mpr ⟨hR_u, hz_mem⟩
            have hdist_z : treeDist hTree w₀ z = D + 1 := by
              refine (treeDist_eq_iff hTree R_z.reverse
                (R_z.isPath_reverse_iff.mpr hR_z)).mpr ?_
              rw [SimpleGraph.Walk.length_reverse]
              dsimp only [R_z, R_u]
              simp only [SimpleGraph.Walk.length_cons]
              omega
            have hle_max := hu₀_max z (Finset.mem_univ z)
            change treeDist hTree w₀ z ≤ D at hle_max
            omega
        have hval_u : Γ.valency u = 1 := by
          have hs₁ : Γ.s (Γ.σ (Γ.partner (Γ.σ h₀))) = u := Γ.s_σ _
          have hadj₁ : Γ.underlyingSimpleGraph.Adj u
              (Γ.s (Γ.partner (Γ.σ (Γ.partner (Γ.σ h₀))))) :=
            (Γ.underlyingSimpleGraph_adj _ _).mpr
              ⟨(hs₁ ▸ hloop _).symm, Γ.σ (Γ.partner (Γ.σ h₀)), hs₁, rfl⟩
          have hsp₁ := hu_unique_adj _ hadj₁
          have hfix_u : (Γ.σ ^ 1) (Γ.partner (Γ.σ h₀)) = Γ.partner (Γ.σ h₀) := by
            rw [pow_one]
            exact hunique hs₁ (hsp₁.trans (hs_h₀.symm.trans
              ((Γ.s_σ h₀).symm.trans (congrArg Γ.s (Γ.partner_partner (Γ.σ h₀)).symm))))
          have hdvd_u := (Γ.σ_pow_apply_eq_self_iff (Γ.partner (Γ.σ h₀)) 1).mp hfix_u
          have hle_u := Nat.le_of_dvd Nat.one_pos hdvd_u
          have hpos_u := Γ.valency_pos u
          dsimp only [u] at hpos_u ⊢
          omega
        have hd : IsLeafSlideAngle Γ h₀ :=
          { two_le_valency := hval_v
            m_s_eq_one := hs_h₀ ▸ hm_v
            valency_partner_σ_eq_one := hval_u
            m_partner_σ_eq_one := hm_u }
        let Γ' := leafSlideConfig Γ h₀ hd
        let _ : Γ'.IsBrauerTree := hd.isBrauerTree_leafSlideConfig
        let e := leafSlideVertexEquiv hd
        let w₀' := e.symm w₀
        refine ⟨h₀, hd, w₀', ?_, ?_⟩
        · intro w' hne'
          rw [m_leafSlideConfig_eq]
          refine hm_other (e w') fun hEq ↦ hne' ?_
          exact e.injective (hEq.trans (e.apply_symm_apply w₀).symm)
        · have hTree' := ((Γ'.isBrauerTree_iff).mp inferInstance).2.2.2.1
          have hTree₂ := isTree_leafSlideTargetGraph hd
          let _ : Fintype Γ'.Vertex := Fintype.ofFinite Γ'.Vertex
          change ∑ w' : Γ'.Vertex, treeDist hTree' w₀' w' <
            ∑ w : Γ.Vertex, treeDist hTree w₀ w
          have hsum_eq : ∑ w' : Γ'.Vertex, treeDist hTree' w₀' w' =
              ∑ w : Γ.Vertex, treeDist hTree₂ w₀ w := by
            refine Fintype.sum_equiv e _ _ fun w' ↦ ?_
            have hiso := treeDist_congr_iso (leafSlideUnderlyingIso hd) hTree' hTree₂ w₀' w'
            change treeDist hTree' w₀' w' = treeDist hTree₂ w₀ (e w')
            have hw₀_eq : leafSlideUnderlyingIso hd w₀' = w₀ := e.apply_symm_apply w₀
            rwa [hw₀_eq] at hiso
          rw [hsum_eq]
          have hp_ne_u : p ≠ u := hu_ne_p.symm
          have hnot_Q₂ := path_not_mem_leaf_of_ne hd hu_ne_w₀.symm
            hp_ne_u Q₂.reverse (Q₂.isPath_reverse_iff.mpr hQ₂_path)
          let Q₂' := Q₂.reverse.transfer (leafSlideTargetGraph Γ h₀)
            (edges_mem_target_of_not_mem_leaf Γ h₀ Q₂.reverse hnot_Q₂)
          have hQ₂'_path : Q₂'.IsPath := (Q₂.isPath_reverse_iff.mpr hQ₂_path).transfer _
          have hadj_pu : (leafSlideTargetGraph Γ h₀).Adj p u := by
            unfold leafSlideTargetGraph
            rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
            exact Or.inr ⟨Or.inl ⟨hsp_h₀.symm, rfl⟩, hp_ne_u⟩
          have hu_not_Q₂' : u ∉ Q₂'.support := by
            rw [SimpleGraph.Walk.support_transfer]
            exact hnot_Q₂
          have hcat : (Q₂'.concat hadj_pu).IsPath := hQ₂'_path.concat hu_not_Q₂' hadj_pu
          have hdist₂_u : treeDist hTree₂ w₀ u = D - 1 := by
            refine (treeDist_eq_iff hTree₂ (Q₂'.concat hadj_pu) hcat).mpr ?_
            rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_transfer,
              SimpleGraph.Walk.length_reverse]
            omega
          refine Finset.sum_lt_sum (fun w _ ↦ ?_) ⟨u, Finset.mem_univ u, ?_⟩
          · by_cases hwu : w = u
            · subst hwu
              rw [hdist₂_u, hdist_u]
              omega
            · obtain ⟨qw, hqw, _⟩ := hTree.existsUnique_path w₀ w
              have hnot_w := path_not_mem_leaf_of_ne hd hu_ne_w₀.symm hwu qw hqw
              let qw' := qw.transfer (leafSlideTargetGraph Γ h₀)
                (edges_mem_target_of_not_mem_leaf Γ h₀ qw hnot_w)
              have hqw'_path : qw'.IsPath := hqw.transfer _
              have heq_len : treeDist hTree₂ w₀ w = treeDist hTree w₀ w := by
                refine (treeDist_eq_iff hTree₂ qw' hqw'_path).mpr ?_
                rw [SimpleGraph.Walk.length_transfer]
                exact (treeDist_eq_iff hTree qw hqw).mp rfl
              rw [heq_len]
          · rw [hdist₂_u, hdist_u]
            omega

end TreeDistanceDescent

end PaperLib.BrauerTreeDerived

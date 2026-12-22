module

public import PaperLib.GroupTheory.Growth.Basic
public import PaperLib.GroupTheory.AsymptoticRigidity.BassGuivarch.Theorem
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.GroupTheory.Nilpotent.Gruenberg

/-!
# Spherical-Growth Lower Bounds, Finite-Torsion Reduction, and Bass–Guivarc'h Degree Matching

This module provides three foundational reductions for polynomial spherical-growth bounds on
finitely generated nilpotent groups, all proved under standard Lean axioms:

1. **Coulhon–Saloff-Coste spherical lower bound**
   (`PaperLib.GroupTheory.Growth.sphericalGrowth_lower_of_growthEquiv_pow`):
   from `Group.GrowthEquiv (Group.wordGrowth S) (fun n ↦ n ^ d)` (`d ≥ 1`), every finite generating
   set satisfies `C₁ * n ^ (d - 1) ≤ σ_S(n)` for all `n ≥ 1`.
2. **Finite normal quotient reduction**
   (`PaperLib.GroupTheory.Growth.sphericalGrowth_le_of_quotient_finite_normal`,
   `PaperLib.GroupTheory.Growth.lowerCentralSeries_quotient_eq_bot`, and
   `PaperLib.GroupTheory.Growth.growthEquiv_wordGrowth_quotient_of_finite`):
   quotienting by a finite normal subgroup preserves `lowerCentralSeries r = ⊥`, preserves
   `GrowthEquiv (wordGrowth S) (fun n ↦ n ^ d)`, and transfers upper bounds
   `σ_{S̄}(n) ≤ C₂ * n ^ α` back to `G`.
3. **Bass–Guivarc'h degree matching**
   (`PaperLib.GroupTheory.Growth.bassGuivarchStepSum_eq_of_growthEquiv`):
   `Group.GrowthEquiv (Group.wordGrowth S) (fun n ↦ n ^ d)` together with
   `(⊤ : Subgroup G).lowerCentralSeries r = ⊥` forces `Group.bassGuivarchStepSum G r = d`.

## References

- T. Coulhon and L. Saloff-Coste, *Isopérimétrie pour les groupes et les variétés*,
  Rev. Mat. Iberoam. 9(2) (1993), 293–314, Théorème 1.
- H. Bass, *The degree of polynomial growth of finitely generated nilpotent groups*,
  Proc. London Math. Soc. (3) 25 (1972), 603–614.
-/

public section

open scoped BigOperators Pointwise

namespace PaperLib.GroupTheory.Growth

section LowerBound

private lemma exists_wordGrowth_lower_of_growthLe_pow {G : Type*} [Group G] (S : Finset G)
    {d : ℕ} (hlow : Group.GrowthLe (fun n ↦ n ^ d) (Group.wordGrowth S)) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ r : ℕ, 1 ≤ r → c₁ * (r : ℝ) ^ d ≤ (Group.wordGrowth S r : ℝ) := by
  obtain ⟨C, hC, hbound⟩ := Group.growthLe_iff.mp hlow
  let c₁ : ℝ := 1 / ((C : ℝ) * (2 * (C : ℝ)) ^ d)
  refine ⟨c₁, by positivity, fun r hr ↦ ?_⟩
  by_cases hrC : C ≤ r
  · set m : ℕ := r / C
    have hm1 : 1 ≤ m := Nat.div_pos hrC hC
    have hCm_le : C * m ≤ r := Nat.mul_div_le r C
    have hr_lt : r < C * (m + 1) := by
      have := Nat.lt_div_mul_add (a := r) hC
      rw [Nat.mul_add, mul_one, mul_comm C m]
      exact this
    have hr_le : r ≤ 2 * C * m := by
      have : m + 1 ≤ 2 * m := by omega
      calc r ≤ C * (m + 1) := hr_lt.le
        _ ≤ C * (2 * m) := Nat.mul_le_mul_left C this
        _ = 2 * C * m := by ring
    have hstep : m ^ d ≤ C * Group.wordGrowth S r :=
      (hbound m hm1).trans (Nat.mul_le_mul_left C (Group.wordGrowth_mono hCm_le))
    have hstep_r : (m : ℝ) ^ d ≤ (C : ℝ) * (Group.wordGrowth S r : ℝ) := by
      exact_mod_cast hstep
    have hr_le_r : (r : ℝ) ≤ (2 * (C : ℝ)) * (m : ℝ) := by exact_mod_cast hr_le
    have hr_pow : (r : ℝ) ^ d ≤ (2 * (C : ℝ)) ^ d * (m : ℝ) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hr_le_r d
    have hdenom_pos : (0 : ℝ) < (C : ℝ) * (2 * (C : ℝ)) ^ d := by positivity
    dsimp only [c₁]
    rw [one_div_mul_eq_div, div_le_iff₀ hdenom_pos]
    calc (r : ℝ) ^ d ≤ (2 * (C : ℝ)) ^ d * (m : ℝ) ^ d := hr_pow
      _ ≤ (2 * (C : ℝ)) ^ d * ((C : ℝ) * (Group.wordGrowth S r : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep_r (by positivity)
      _ = (Group.wordGrowth S r : ℝ) * ((C : ℝ) * (2 * (C : ℝ)) ^ d) := by ring
  · push Not at hrC
    have hw1 : (1 : ℝ) ≤ (Group.wordGrowth S r : ℝ) := by
      exact_mod_cast Group.one_le_wordGrowth S r
    have hr_le : (r : ℝ) ≤ 2 * (C : ℝ) := by
      have : r ≤ 2 * C := by omega
      exact_mod_cast this
    have hr_pow : (r : ℝ) ^ d ≤ (2 * (C : ℝ)) ^ d := pow_le_pow_left₀ (by positivity) hr_le d
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC
    have hdenom_pos : (0 : ℝ) < (C : ℝ) * (2 * (C : ℝ)) ^ d := by positivity
    dsimp only [c₁]
    rw [one_div_mul_eq_div, div_le_iff₀ hdenom_pos]
    nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 * (C : ℝ) by positivity) d]

private lemma wordGrowth_le_two_mul_radius_mul_sphericalGrowth {G : Type*} [Group G]
    (S : Finset G) (m r : ℕ)
    (hvol : 2 * Group.wordGrowth S m ≤ Group.wordGrowth S r) :
    Group.wordGrowth S m ≤ 2 * r * Group.sphericalGrowth S (m + 1) := by
  classical
  let F : Finset G := Group.wordBall S m
  let B : Finset G := Group.wordBall S r
  let Sph : Finset G := Group.wordSphereFinset S (m + 1)
  have hmul : ∀ g₁ g₂ : G,
      (F.filter fun x ↦ x * (g₁ * g₂) ∉ F).card ≤
        (F.filter fun x ↦ x * g₁ ∉ F).card + (F.filter fun y ↦ y * g₂ ∉ F).card := by
    intro g₁ g₂
    have hsub : (F.filter fun x ↦ x * (g₁ * g₂) ∉ F) ⊆
        (F.filter fun x ↦ x * g₁ ∉ F) ∪
          (F.filter fun x ↦ x * g₁ ∈ F ∧ (x * g₁) * g₂ ∉ F) := by
      intro x hx
      obtain ⟨hxF, hxnot⟩ := Finset.mem_filter.mp hx
      rw [Finset.mem_union]
      by_cases h1 : x * g₁ ∈ F
      · right
        exact Finset.mem_filter.mpr ⟨hxF, h1, by rwa [mul_assoc]⟩
      · left
        exact Finset.mem_filter.mpr ⟨hxF, h1⟩
    have hinj : (F.filter fun x ↦ x * g₁ ∈ F ∧ (x * g₁) * g₂ ∉ F).card ≤
        (F.filter fun y ↦ y * g₂ ∉ F).card :=
      Finset.card_le_card_of_injOn (fun x ↦ x * g₁)
        (fun x hx ↦ by
          obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_filter.mpr ⟨h1, h2⟩)
        (fun x₁ _ x₂ _ h ↦ mul_right_cancel h)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left hinj _))
  have hgen : ∀ s ∈ Group.symmUnitFinset S,
      (F.filter fun x ↦ x * s ∉ F).card ≤ Sph.card := by
    intro s hs
    refine Finset.card_le_card_of_injOn (fun x ↦ x * s) (fun x hx ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ mul_right_cancel h)
    obtain ⟨hxF, hxs⟩ := Finset.mem_filter.mp hx
    have hball : x * s ∈ Group.wordBall S (m + 1) := by
      rw [Group.wordBall_add, Group.wordBall_one]
      exact Finset.mul_mem_mul hxF hs
    obtain ⟨hcl, hle⟩ := Group.mem_wordBall_iff.mp hball
    have hnotle : ¬ Group.wordLength (S : Set G) (x * s) ≤ m := fun h ↦
      hxs (Group.mem_wordBall_iff.mpr ⟨hcl, h⟩)
    have hlen : Group.wordLength (S : Set G) (x * s) = m + 1 := by omega
    exact Finset.mem_coe.mpr (Group.mem_wordSphereFinset_iff.mpr ⟨hcl, hlen⟩)
  have hball_step : ∀ k : ℕ, ∀ g ∈ Group.wordBall S k,
      (F.filter fun x ↦ x * g ∉ F).card ≤ k * Sph.card := by
    intro k
    induction k with
    | zero =>
      intro g hg
      rw [Group.wordBall_zero, Finset.mem_singleton] at hg
      subst hg
      simp
    | succ k ih =>
      intro g hg
      rw [Group.wordBall_add, Group.wordBall_one] at hg
      obtain ⟨g₁, hg₁, s, hs, rfl⟩ := Finset.mem_mul.mp hg
      calc (F.filter fun x ↦ x * (g₁ * s) ∉ F).card
          ≤ (F.filter fun x ↦ x * g₁ ∉ F).card + (F.filter fun y ↦ y * s ∉ F).card := hmul g₁ s
        _ ≤ k * Sph.card + Sph.card := Nat.add_le_add (ih g₁ hg₁) (hgen s hs)
        _ = (k + 1) * Sph.card := by ring
  have hsum_upper : (∑ g ∈ B, (F.filter fun x ↦ x * g ∉ F).card) ≤ B.card * (r * Sph.card) :=
    (Finset.sum_le_sum fun g hg ↦ hball_step r g hg).trans
      (by rw [Finset.sum_const, smul_eq_mul])
  have hsum_swap : (∑ g ∈ B, (F.filter fun x ↦ x * g ∉ F).card) =
      ∑ x ∈ F, (B.filter fun g ↦ x * g ∉ F).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hrow_lower : ∀ x ∈ F, B.card - F.card ≤ (B.filter fun g ↦ x * g ∉ F).card := by
    intro x _
    have hpart : (B.filter fun g ↦ x * g ∈ F).card + (B.filter fun g ↦ x * g ∉ F).card =
        B.card := Finset.card_filter_add_card_filter_not (s := B) (fun g ↦ x * g ∈ F)
    have hin : (B.filter fun g ↦ x * g ∈ F).card ≤ F.card :=
      Finset.card_le_card_of_injOn (fun g ↦ x * g)
        (fun g hg ↦ (Finset.mem_filter.mp hg).2)
        (fun g₁ _ g₂ _ h ↦ mul_left_cancel h)
    omega
  have hsum_lower : F.card * (B.card - F.card) ≤ ∑ g ∈ B, (F.filter fun x ↦ x * g ∉ F).card := by
    rw [hsum_swap]
    calc F.card * (B.card - F.card) = ∑ _x ∈ F, (B.card - F.card) := by simp
      _ ≤ ∑ x ∈ F, (B.filter fun g ↦ x * g ∉ F).card := Finset.sum_le_sum hrow_lower
  have hBpos : 0 < B.card := Finset.card_pos.mpr ⟨1, Group.one_mem_wordBall S r⟩
  have h2F : 2 * F.card ≤ B.card := by
    simpa only [F, B, Group.card_wordBall] using hvol
  have hprod : F.card * B.card ≤ (2 * r * Sph.card) * B.card := by
    have h1 : F.card * B.card ≤ 2 * (F.card * (B.card - F.card)) := by
      have : B.card ≤ 2 * (B.card - F.card) := by omega
      nlinarith
    have h2 : 2 * (F.card * (B.card - F.card)) ≤ 2 * (B.card * (r * Sph.card)) :=
      Nat.mul_le_mul_left 2 (hsum_lower.trans hsum_upper)
    linarith
  have hF_le : F.card ≤ 2 * r * Sph.card := Nat.le_of_mul_le_mul_right hprod hBpos
  simpa only [F, Sph, Group.card_wordBall, Group.card_wordSphereFinset] using hF_le

private lemma one_le_sphericalGrowth_one_of_infinite {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) (hinf : Infinite G) :
    1 ≤ Group.sphericalGrowth S 1 := by
  classical
  have hne : ∃ s ∈ S, s ≠ 1 := by
    by_contra! hall
    have htop : (⊤ : Subgroup G) = ⊥ := by
      rw [← hS, eq_bot_iff, Subgroup.closure_le]
      exact fun x hx ↦ Subgroup.mem_bot.mpr (hall x hx)
    have : Subsingleton G := ⟨fun a b ↦ by
      have ha : a = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top a)
      have hb : b = 1 := Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top b)
      exact ha.trans hb.symm⟩
    exact false_of_nontrivial_of_subsingleton G
  obtain ⟨s, hsS, hs1⟩ := hne
  have hs_cl : s ∈ Subgroup.closure (S : Set G) := hS ▸ Subgroup.mem_top s
  have hs_le : Group.wordLength (S : Set G) s ≤ 1 := by
    have : s ∈ Group.wordBall S 1 := by
      rw [Group.wordBall_one]
      exact Group.subset_symmUnitFinset S hsS
    exact (Group.mem_wordBall_iff.mp this).2
  have hs_pos : 1 ≤ Group.wordLength (S : Set G) s := by
    by_contra! h0
    exact hs1 ((Group.wordLength_eq_zero_iff hs_cl).mp (Nat.lt_one_iff.mp h0))
  rw [← Group.card_wordSphereFinset]
  exact Finset.card_pos.mpr ⟨s, Group.mem_wordSphereFinset_iff.mpr ⟨hs_cl, by omega⟩⟩

/-- **Coulhon–Saloff-Coste spherical-growth lower bound**: any group generated by a finite subset
`S` with polynomial word-ball growth of degree `d ≥ 1` satisfies
`C₁ * n ^ (d - 1) ≤ σ_S(n)` for all `n ≥ 1`. -/
theorem sphericalGrowth_lower_of_growthEquiv_pow {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {d : ℕ} (hd : 1 ≤ d)
    (hdeg : Group.GrowthEquiv (Group.wordGrowth S) (fun n ↦ n ^ d)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 1 ≤ n →
      C₁ * (n : ℝ) ^ ((d : ℝ) - 1) ≤ (Group.sphericalGrowth S n : ℝ) := by
  classical
  have hinf : Infinite G := by
    by_contra! hnotInf
    let _ : Fintype G := Fintype.ofFinite G
    have hdeg0 : Group.GrowthEquiv (Group.wordGrowth S) (fun n ↦ n ^ 0) := by
      rw [Group.growthEquiv_iff]
      refine ⟨Group.growthLe_iff.mpr ⟨max 1 (Fintype.card G), le_max_left 1 _, fun n _ ↦ ?_⟩,
        Group.growthLe_iff.mpr ⟨1, le_rfl, fun n _ ↦ ?_⟩⟩
      · rw [pow_zero, mul_one, ← Group.card_wordBall]
        exact (Finset.card_le_univ _).trans (le_max_right 1 _)
      · rw [pow_zero, one_mul, one_mul]
        exact Group.one_le_wordGrowth S n
    have hd0 : d = 0 := Group.growthEquiv_pow_iff.mp (hdeg.symm.trans hdeg0)
    omega
  obtain ⟨c₁, hc₁, hlow⟩ :=
    exists_wordGrowth_lower_of_growthLe_pow S (Group.growthEquiv_iff.mp hdeg).2
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  let exp : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  have hexp_nn : 0 ≤ exp := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    exact div_nonneg (by linarith) hd_pos.le
  let C₀ : ℝ := max 1 ((2 / c₁) ^ (1 / (d : ℝ))) + 1
  have hC₀_pos : 0 < C₀ := by
    have : (0 : ℝ) ≤ max 1 ((2 / c₁) ^ (1 / (d : ℝ))) := le_max_of_le_left zero_le_one
    linarith
  let c₂ : ℝ := (1 / (2 * C₀)) * (c₁ / (2 : ℝ) ^ d) ^ exp
  have hc₂_pos : 0 < c₂ :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (div_pos hc₁ (by positivity)) _)
  let C₁ : ℝ := min 1 c₂
  refine ⟨C₁, lt_min zero_lt_one hc₂_pos, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 : (1 : ℝ) ≤ (Group.sphericalGrowth S 1 : ℝ) := by
      exact_mod_cast one_le_sphericalGrowth_one_of_infinite hS hinf
    simpa only [Nat.cast_one, Real.one_rpow, mul_one] using (min_le_left 1 c₂).trans h1
  · set m : ℕ := n - 1
    have hm1 : 1 ≤ m := by omega
    have hnm : n = m + 1 := by omega
    set V : ℕ := Group.wordGrowth S m
    have hV1 : 1 ≤ V := Group.one_le_wordGrowth S m
    have hV_r : (1 : ℝ) ≤ (V : ℝ) := Nat.one_le_cast.mpr hV1
    have hV_pos : (0 : ℝ) < (V : ℝ) := by positivity
    let α : ℝ := ((2 * (V : ℝ)) / c₁) ^ (1 / (d : ℝ))
    let r : ℕ := max 1 ⌈α⌉₊
    have hr1 : 1 ≤ r := le_max_left 1 _
    have hα_nn : 0 ≤ α := by positivity
    have hα_le_r : α ≤ (r : ℝ) :=
      (Nat.le_ceil α).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hvol_r : 2 * (V : ℝ) ≤ (Group.wordGrowth S r : ℝ) := by
      have hpow : α ^ d ≤ (r : ℝ) ^ d := pow_le_pow_left₀ hα_nn hα_le_r d
      have hαd : α ^ d = (2 * (V : ℝ)) / c₁ := by
        rw [← Real.rpow_natCast α d, ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hd_pos.ne', Real.rpow_one]
      have h1 : 2 * (V : ℝ) ≤ c₁ * (r : ℝ) ^ d := by
        rw [← div_le_iff₀' hc₁, ← hαd]
        exact hpow
      exact h1.trans (hlow r hr1)
    have hvol : 2 * Group.wordGrowth S m ≤ Group.wordGrowth S r := by exact_mod_cast hvol_r
    have hcsc : (V : ℝ) ≤ 2 * (r : ℝ) * (Group.sphericalGrowth S n : ℝ) := by
      rw [hnm]
      exact_mod_cast wordGrowth_le_two_mul_radius_mul_sphericalGrowth S m r hvol
    have hV_rpow_ge1 : (1 : ℝ) ≤ (V : ℝ) ^ (1 / (d : ℝ)) :=
      Real.one_le_rpow hV_r (by positivity)
    have hr_upper : (r : ℝ) ≤ C₀ * (V : ℝ) ^ (1 / (d : ℝ)) := by
      have hceil_le : (⌈α⌉₊ : ℝ) ≤ α + 1 := (Nat.ceil_lt_add_one hα_nn).le
      have hα_eq : α = (2 / c₁) ^ (1 / (d : ℝ)) * (V : ℝ) ^ (1 / (d : ℝ)) := by
        change ((2 * (V : ℝ)) / c₁) ^ (1 / (d : ℝ)) = _
        rw [show (2 * (V : ℝ)) / c₁ = (2 / c₁) * (V : ℝ) by ring,
          Real.mul_rpow (by positivity) (by positivity)]
      rcases le_total 1 ⌈α⌉₊ with h | h
      · have hr_eq : r = ⌈α⌉₊ := max_eq_right h
        rw [hr_eq]
        calc (⌈α⌉₊ : ℝ) ≤ α + 1 := hceil_le
          _ ≤ max 1 ((2 / c₁) ^ (1 / (d : ℝ))) * (V : ℝ) ^ (1 / (d : ℝ)) +
              1 * (V : ℝ) ^ (1 / (d : ℝ)) := by
              rw [hα_eq, one_mul]
              exact add_le_add
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hV_rpow_ge1
          _ = C₀ * (V : ℝ) ^ (1 / (d : ℝ)) := by ring
      · have hr_eq : r = 1 := max_eq_left h
        rw [hr_eq, Nat.cast_one]
        have hC1 : (1 : ℝ) ≤ C₀ := by
          have : (1 : ℝ) ≤ max 1 ((2 / c₁) ^ (1 / (d : ℝ))) := le_max_left _ _
          linarith
        nlinarith
    have hexp_sum : (V : ℝ) ^ exp * (V : ℝ) ^ (1 / (d : ℝ)) = (V : ℝ) := by
      rw [← Real.rpow_add hV_pos,
        show exp + 1 / (d : ℝ) = 1 by dsimp only [exp]; field_simp [hd_pos.ne']; ring,
        Real.rpow_one]
    have hisop : (1 / (2 * C₀)) * (V : ℝ) ^ exp ≤ (Group.sphericalGrowth S n : ℝ) := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
      have h1 : (V : ℝ) / (2 * (r : ℝ)) ≤ (Group.sphericalGrowth S n : ℝ) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]
        linarith
      refine le_trans ?_ h1
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (V : ℝ) ^ exp * (2 * (r : ℝ))
          ≤ (V : ℝ) ^ exp * (2 * (C₀ * (V : ℝ) ^ (1 / (d : ℝ)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * C₀ * ((V : ℝ) ^ exp * (V : ℝ) ^ (1 / (d : ℝ))) := by ring
        _ = (V : ℝ) * (2 * C₀) := by rw [hexp_sum]; ring
    have hn_div : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have : n ≤ 2 * m := by omega
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
      linarith
    have hV_low : (c₁ / (2 : ℝ) ^ d) * (n : ℝ) ^ d ≤ (V : ℝ) := calc
      (c₁ / (2 : ℝ) ^ d) * (n : ℝ) ^ d = c₁ * ((n : ℝ) / 2) ^ d := by rw [div_pow]; ring
      _ ≤ c₁ * (m : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_div d) hc₁.le
      _ ≤ (V : ℝ) := hlow m hm1
    have hV_rpow : (c₁ / (2 : ℝ) ^ d) ^ exp * (n : ℝ) ^ ((d : ℝ) - 1) ≤ (V : ℝ) ^ exp := by
      have h1 := Real.rpow_le_rpow (by positivity) hV_low hexp_nn
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) d,
        ← Real.rpow_mul (by positivity)] at h1
      have hmul : (d : ℝ) * exp = (d : ℝ) - 1 := by
        dsimp only [exp]; field_simp [hd_pos.ne']
      rwa [hmul] at h1
    have hc₂_le : c₂ * (n : ℝ) ^ ((d : ℝ) - 1) ≤ (Group.sphericalGrowth S n : ℝ) := by
      calc c₂ * (n : ℝ) ^ ((d : ℝ) - 1)
          = (1 / (2 * C₀)) * ((c₁ / (2 : ℝ) ^ d) ^ exp * (n : ℝ) ^ ((d : ℝ) - 1)) := by
            dsimp only [c₂]; ring
        _ ≤ (1 / (2 * C₀)) * (V : ℝ) ^ exp :=
            mul_le_mul_of_nonneg_left hV_rpow (by positivity)
        _ ≤ (Group.sphericalGrowth S n : ℝ) := hisop
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 c₂) (by positivity)).trans hc₂_le

end LowerBound

section FiniteQuotient

/-- Quotienting preserves nilpotency class bounds `(⊤ : Subgroup G).lowerCentralSeries r = ⊥`. -/
theorem lowerCentralSeries_quotient_eq_bot {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    {r : ℕ} (hr : (⊤ : Subgroup G).lowerCentralSeries r = ⊥) :
    (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries r = ⊥ := by
  have hmap : ∀ k : ℕ, ((⊤ : Subgroup G).lowerCentralSeries k).map (QuotientGroup.mk' N) =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k := by
    intro k
    induction k with
    | zero =>
      simp only [Subgroup.lowerCentralSeries_zero]
      exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
    | succ k ih =>
      rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
        Subgroup.map_commutator, ih,
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  rw [← hmap r, hr, Subgroup.map_bot]

private lemma exists_wordLength_le_of_finite_subgroup {G : Type*} [Group G] (S : Finset G)
    (N : Subgroup G) [Finite N] :
    ∃ L : ℕ, ∀ x ∈ N, Group.wordLength (S : Set G) x ≤ L := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let vals : Finset ℕ := Finset.univ.image fun x : N ↦ Group.wordLength (S : Set G) x.val
  refine ⟨vals.sup id, fun x hx ↦ ?_⟩
  exact Finset.le_sup (f := id)
    (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩)

private lemma wordLength_quotient_le {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)] (S : Finset G) (g : G) (hg : g ∈ Subgroup.closure (S : Set G)) :
    Group.wordLength ((S.image (QuotientGroup.mk' N) : Finset (G ⧸ N)) : Set (G ⧸ N))
        (QuotientGroup.mk' N g) ≤ Group.wordLength (S : Set G) g := by
  classical
  let π := QuotientGroup.mk' N
  let Sbar : Finset (G ⧸ N) := S.image π
  have hg_ball : g ∈ Group.wordBall S (Group.wordLength (S : Set G) g) :=
    Group.mem_wordBall_iff.mpr ⟨hg, le_rfl⟩
  have hmap_ball : ∀ k : ℕ, ∀ x ∈ Group.wordBall S k, π x ∈ Group.wordBall Sbar k := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [Group.wordBall_zero, Finset.mem_singleton] at hx
      subst hx
      simp [π]
    | succ k ih =>
      intro x hx
      rw [Group.wordBall_add, Group.wordBall_one] at hx ⊢
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
      rw [map_mul]
      refine Finset.mul_mem_mul (ih a ha) ?_
      rw [Group.mem_symmUnitFinset_iff] at hb ⊢
      rcases hb with hbS | hbinv | rfl
      · exact Or.inl (Finset.mem_image_of_mem π hbS)
      · refine Or.inr (Or.inl ?_)
        rw [← map_inv]
        exact Finset.mem_image_of_mem π hbinv
      · exact Or.inr (Or.inr (map_one π))
  exact (Group.mem_wordBall_iff.mp (hmap_ball _ g hg_ball)).2

private lemma exists_lift_wordBall_quotient {G : Type*} [Group G] [DecidableEq G]
    (N : Subgroup G) [N.Normal] [DecidableEq (G ⧸ N)] (S : Finset G) :
    ∀ k : ℕ, ∀ q ∈ Group.wordBall (S.image (QuotientGroup.mk' N)) k,
      ∃ g ∈ Group.wordBall S k, QuotientGroup.mk' N g = q := by
  intro k
  induction k with
  | zero =>
    intro q hq
    rw [Group.wordBall_zero, Finset.mem_singleton] at hq
    subst hq
    exact ⟨1, Group.one_mem_wordBall S 0, map_one _⟩
  | succ k ih =>
    intro q hq
    rw [Group.wordBall_add, Group.wordBall_one] at hq
    obtain ⟨q₁, hq₁, q₂, hq₂, rfl⟩ := Finset.mem_mul.mp hq
    obtain ⟨g₁, hg₁, rfl⟩ := ih q₁ hq₁
    have hq₂_lift : ∃ g₂ ∈ Group.symmUnitFinset S, QuotientGroup.mk' N g₂ = q₂ := by
      rw [Group.mem_symmUnitFinset_iff] at hq₂
      rcases hq₂ with hmem | hinv | rfl
      · obtain ⟨s, hsS, rfl⟩ := Finset.mem_image.mp hmem
        exact ⟨s, Group.subset_symmUnitFinset S hsS, rfl⟩
      · obtain ⟨s, hsS, hs_eq⟩ := Finset.mem_image.mp hinv
        refine ⟨s⁻¹, Group.mem_symmUnitFinset_iff.mpr (Or.inr (Or.inl (by simpa using hsS))), ?_⟩
        rw [map_inv, hs_eq, inv_inv]
      · exact ⟨1, Group.one_mem_symmUnitFinset S, map_one _⟩
    obtain ⟨g₂, hg₂, rfl⟩ := hq₂_lift
    refine ⟨g₁ * g₂, ?_, map_mul _ g₁ g₂⟩
    rw [Group.wordBall_add, Group.wordBall_one]
    exact Finset.mul_mem_mul hg₁ hg₂

private lemma wordLength_le_quotient_add {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [DecidableEq (G ⧸ N)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    {L : ℕ} (hL : ∀ x ∈ N, Group.wordLength (S : Set G) x ≤ L) (g : G) :
    Group.wordLength (S : Set G) g ≤
      Group.wordLength ((S.image (QuotientGroup.mk' N) : Finset (G ⧸ N)) : Set (G ⧸ N))
        (QuotientGroup.mk' N g) + L := by
  classical
  let π := QuotientGroup.mk' N
  let Sbar : Finset (G ⧸ N) := S.image π
  have hSbar : Subgroup.closure (Sbar : Set (G ⧸ N)) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
  set k : ℕ := Group.wordLength (Sbar : Set (G ⧸ N)) (π g)
  have hq_ball : π g ∈ Group.wordBall Sbar k :=
    Group.mem_wordBall_iff.mpr ⟨hSbar ▸ Subgroup.mem_top _, le_rfl⟩
  obtain ⟨g₀, hg₀_ball, hg₀_eq⟩ := exists_lift_wordBall_quotient N S k (π g) hq_ball
  have hdiff_mem : g₀⁻¹ * g ∈ N := by
    have : π (g₀⁻¹ * g) = 1 := by rw [map_mul, map_inv, hg₀_eq, inv_mul_cancel]
    exact (QuotientGroup.eq_one_iff _).mp this
  have hdiff_ball : g₀⁻¹ * g ∈ Group.wordBall S L :=
    Group.mem_wordBall_iff.mpr ⟨hS ▸ Subgroup.mem_top _, hL _ hdiff_mem⟩
  have hg_ball : g ∈ Group.wordBall S (k + L) := by
    rw [Group.wordBall_add]
    exact Finset.mem_mul.mpr ⟨g₀, hg₀_ball, g₀⁻¹ * g, hdiff_ball, mul_inv_cancel_left g₀ g⟩
  exact (Group.mem_wordBall_iff.mp hg_ball).2

/-- Quotienting by a finite normal subgroup `N ⊲ G` preserves word-ball growth equivalence. -/
theorem growthEquiv_wordGrowth_quotient_of_finite {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    [Finite N] [DecidableEq (G ⧸ N)] {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) :
    Group.GrowthEquiv (Group.wordGrowth (S.image (QuotientGroup.mk' N))) (Group.wordGrowth S) := by
  classical
  let π := QuotientGroup.mk' N
  let Sbar : Finset (G ⧸ N) := S.image π
  rw [Group.growthEquiv_iff]
  refine ⟨Group.growthLe_wordGrowth_image π S, Group.growthLe_iff.mpr ?_⟩
  let _ : Fintype N := Fintype.ofFinite N
  let Nfin : Finset G := (Finset.univ : Finset N).image Subtype.val
  have hNfin_card : Nfin.card ≤ Fintype.card N := Finset.card_image_le
  let K : ℕ := max 1 (Fintype.card N)
  refine ⟨K, le_max_left 1 _, fun n _ ↦ ?_⟩
  have hball_le : Group.wordGrowth S n ≤ Fintype.card N * Group.wordGrowth Sbar n := by
    rw [← Group.card_wordBall, ← Group.card_wordBall]
    let B := Group.wordBall S n
    let Bbar := Group.wordBall Sbar n
    have hmap : ∀ g ∈ B, π g ∈ Bbar := fun g hg ↦ by
      obtain ⟨hg_cl, hg_le⟩ := Group.mem_wordBall_iff.mp hg
      refine Group.mem_wordBall_iff.mpr ⟨?_, (wordLength_quotient_le N S g hg_cl).trans hg_le⟩
      rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
      exact (Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)) ▸ Subgroup.mem_top _
    have hfib : ∀ q ∈ Bbar, (B.filter fun g ↦ π g = q).card ≤ Fintype.card N := by
      intro q _
      by_cases hne : (B.filter fun g ↦ π g = q).Nonempty
      · obtain ⟨g₀, hg₀⟩ := hne
        have hg₀_eq : π g₀ = q := (Finset.mem_filter.mp hg₀).2
        refine (Finset.card_le_card_of_injOn (fun g ↦ g₀⁻¹ * g) (fun g hg ↦ ?_)
          (fun g₁ _ g₂ _ h ↦ mul_left_cancel h)).trans hNfin_card
        have hpg : π g = q := (Finset.mem_filter.mp hg).2
        have hmem : g₀⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp <| by
          change π (g₀⁻¹ * g) = 1
          rw [map_mul, map_inv, hg₀_eq, hpg, inv_mul_cancel]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨g₀⁻¹ * g, hmem⟩, Finset.mem_univ _, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    calc B.card = ∑ q ∈ Bbar, (B.filter fun g ↦ π g = q).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _q ∈ Bbar, Fintype.card N := Finset.sum_le_sum hfib
      _ = Fintype.card N * Bbar.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  calc Group.wordGrowth S n
      ≤ Fintype.card N * Group.wordGrowth Sbar n := hball_le
    _ ≤ K * Group.wordGrowth Sbar (K * n) :=
        Nat.mul_le_mul (le_max_right 1 _)
          (Group.wordGrowth_mono (Nat.le_mul_of_pos_left n (le_max_left 1 _)))

/-- Transfer of spherical-growth upper bounds from a quotient `G ⧸ N` by a finite normal subgroup
`N ⊲ G` back to `G`. -/
theorem sphericalGrowth_le_of_quotient_finite_normal {G : Type*} [Group G] (N : Subgroup G)
    [N.Normal] [Finite N] [DecidableEq (G ⧸ N)] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {α : ℝ} (hα : 0 ≤ α)
    (hquot : ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n : ℕ, 1 ≤ n →
      (Group.sphericalGrowth (S.image (QuotientGroup.mk' N)) n : ℝ) ≤ C₂ * (n : ℝ) ^ α) :
    ∃ C₂' : ℝ, 0 < C₂' ∧ ∀ n : ℕ, 1 ≤ n →
      (Group.sphericalGrowth S n : ℝ) ≤ C₂' * (n : ℝ) ^ α := by
  classical
  let π := QuotientGroup.mk' N
  let Sbar : Finset (G ⧸ N) := S.image π
  obtain ⟨L, hL⟩ := exists_wordLength_le_of_finite_subgroup S N
  obtain ⟨C₂, hC₂, hqbound⟩ := hquot
  let _ : Fintype N := Fintype.ofFinite N
  let Nfin : Finset G := (Finset.univ : Finset N).image Subtype.val
  have hNfin_card : Nfin.card ≤ Fintype.card N := Finset.card_image_le
  have hSbar : Subgroup.closure (Sbar : Set (G ⧸ N)) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hS]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)
  have hpoint : ∀ n : ℕ, Group.sphericalGrowth S n ≤
      Fintype.card N * ∑ k ∈ Finset.Icc (n - L) n, Group.sphericalGrowth Sbar k := by
    intro n
    rw [← Group.card_wordSphereFinset]
    let Sph := Group.wordSphereFinset S n
    let T := (Finset.Icc (n - L) n).biUnion (Group.wordSphereFinset Sbar)
    have hmap : ∀ g ∈ Sph, π g ∈ T := fun g hg ↦ by
      obtain ⟨hg_cl, hg_len⟩ := Group.mem_wordSphereFinset_iff.mp hg
      have hle : Group.wordLength (Sbar : Set (G ⧸ N)) (π g) ≤ n :=
        hg_len ▸ wordLength_quotient_le N S g hg_cl
      have hge : n ≤ Group.wordLength (Sbar : Set (G ⧸ N)) (π g) + L :=
        hg_len ▸ wordLength_le_quotient_add N hS hL g
      refine Finset.mem_biUnion.mpr ⟨Group.wordLength (Sbar : Set (G ⧸ N)) (π g),
        Finset.mem_Icc.mpr ⟨by omega, hle⟩,
        Group.mem_wordSphereFinset_iff.mpr ⟨hSbar ▸ Subgroup.mem_top _, rfl⟩⟩
    have hfib : ∀ q ∈ T, (Sph.filter fun g ↦ π g = q).card ≤ Fintype.card N := by
      intro q _
      by_cases hne : (Sph.filter fun g ↦ π g = q).Nonempty
      · obtain ⟨g₀, hg₀⟩ := hne
        have hg₀_eq : π g₀ = q := (Finset.mem_filter.mp hg₀).2
        refine (Finset.card_le_card_of_injOn (fun g ↦ g₀⁻¹ * g) (fun g hg ↦ ?_)
          (fun g₁ _ g₂ _ h ↦ mul_left_cancel h)).trans hNfin_card
        have hpg : π g = q := (Finset.mem_filter.mp hg).2
        have hmem : g₀⁻¹ * g ∈ N := (QuotientGroup.eq_one_iff _).mp <| by
          change π (g₀⁻¹ * g) = 1
          rw [map_mul, map_inv, hg₀_eq, hpg, inv_mul_cancel]
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨g₀⁻¹ * g, hmem⟩, Finset.mem_univ _, rfl⟩)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
    have hT_card : T.card ≤ ∑ k ∈ Finset.Icc (n - L) n, Group.sphericalGrowth Sbar k := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [Group.card_wordSphereFinset]
    calc Sph.card = ∑ q ∈ T, (Sph.filter fun g ↦ π g = q).card :=
          Finset.card_eq_sum_card_fiberwise hmap
      _ ≤ ∑ _q ∈ T, Fintype.card N := Finset.sum_le_sum hfib
      _ = Fintype.card N * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ Fintype.card N * ∑ k ∈ Finset.Icc (n - L) n, Group.sphericalGrowth Sbar k :=
          Nat.mul_le_mul_left _ hT_card
  let C_eff : ℝ := max 1 C₂
  have hC_eff_pos : 0 < C_eff := lt_of_lt_of_le zero_lt_one (le_max_left 1 C₂)
  refine ⟨(Fintype.card N : ℝ) * ((L + 1 : ℕ) : ℝ) * C_eff,
    by have : 0 < Fintype.card N := Fintype.card_pos_iff.mpr ⟨1⟩; positivity, fun n hn ↦ ?_⟩
  have hterm : ∀ k ∈ Finset.Icc (n - L) n,
      (Group.sphericalGrowth Sbar k : ℝ) ≤ C_eff * (n : ℝ) ^ α := by
    intro k hk
    have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [Group.sphericalGrowth_zero, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow (Nat.one_le_cast.mpr hn) hα
      have hC1 : (1 : ℝ) ≤ C_eff := le_max_left 1 C₂
      nlinarith
    · calc (Group.sphericalGrowth Sbar k : ℝ)
          ≤ C₂ * (k : ℝ) ^ α := hqbound k hkpos
        _ ≤ C_eff * (k : ℝ) ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right 1 C₂) (by positivity)
        _ ≤ C_eff * (n : ℝ) ^ α :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr hkn) hα) hC_eff_pos.le
  have hsum_r : ((∑ k ∈ Finset.Icc (n - L) n, Group.sphericalGrowth Sbar k : ℕ) : ℝ) ≤
      ((L + 1 : ℕ) : ℝ) * (C_eff * (n : ℝ) ^ α) := by
    rw [Nat.cast_sum]
    calc ∑ k ∈ Finset.Icc (n - L) n, (Group.sphericalGrowth Sbar k : ℝ)
        ≤ ∑ _k ∈ Finset.Icc (n - L) n, (C_eff * (n : ℝ) ^ α) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc (n - L) n).card : ℝ) * (C_eff * (n : ℝ) ^ α) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L + 1 : ℕ) : ℝ) * (C_eff * (n : ℝ) ^ α) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : (Finset.Icc (n - L) n).card ≤ L + 1 := by
            rw [Nat.card_Icc]; omega
          exact_mod_cast hcard_le
  have hpt_r : (Group.sphericalGrowth S n : ℝ) ≤
      (Fintype.card N : ℝ) *
        ((∑ k ∈ Finset.Icc (n - L) n, Group.sphericalGrowth Sbar k : ℕ) : ℝ) := by
    exact_mod_cast hpoint n
  calc (Group.sphericalGrowth S n : ℝ)
      ≤ (Fintype.card N : ℝ) * (((L + 1 : ℕ) : ℝ) * (C_eff * (n : ℝ) ^ α)) :=
        hpt_r.trans (mul_le_mul_of_nonneg_left hsum_r (Nat.cast_nonneg _))
    _ = (Fintype.card N : ℝ) * ((L + 1 : ℕ) : ℝ) * C_eff * (n : ℝ) ^ α := by ring

end FiniteQuotient

section DegreeMatching

/-- For a finitely generated nilpotent group `G = ⟨S⟩` with
`(⊤ : Subgroup G).lowerCentralSeries r = ⊥` and `GrowthEquiv (wordGrowth S) (n ↦ n ^ d)`,
the Bass–Guivarc'h step sum `Group.bassGuivarchStepSum G r` equals `d`. -/
theorem bassGuivarchStepSum_eq_of_growthEquiv {G : Type*} [Group G] {S : Finset G}
    (hS : Subgroup.closure (S : Set G) = ⊤) {r d : ℕ}
    (hr : (⊤ : Subgroup G).lowerCentralSeries r = ⊥)
    (hdeg : Group.GrowthEquiv (Group.wordGrowth S) (fun n ↦ n ^ d)) :
    Group.bassGuivarchStepSum G r = d := by
  classical
  let T : Set G := (Group.symmUnitFinset S : Set G)
  have hT : Group.IsFiniteSymmGenSet T := by
    refine ⟨Finset.finite_toSet _, ?_, ?_, ?_⟩
    · rw [Finset.mem_coe]; exact Group.one_mem_symmUnitFinset S
    · dsimp only [T]; rw [Group.coe_symmUnitFinset, Group.inv_symmUnit]
    · dsimp only [T]
      rw [Group.coe_symmUnitFinset]
      exact top_unique (hS.symm.le.trans (Subgroup.closure_mono (Group.subset_symmUnit _)))
  have hstep : Group.IsNilpotentOfStep (⊤ : Subgroup G) r :=
    ((Group.isNilpotentOfStep_iff_lowerCentralSeries_eq_bot G r).mpr hr).subgroup ⊤
  obtain ⟨c₁, c₂, hc₁, _, hbg⟩ :=
    Group.exists_cayleyGrowth_bounds_bassGuivarchStepSum hT (⊤ : Subgroup G) hstep
  have hcw : ∀ n : ℕ, Group.cayleyGrowth T n = Group.wordGrowth S n := fun n ↦ by
    dsimp only [T]
    rw [Group.cayleyGrowth_def, ← Group.card_wordBall, ← Set.ncard_coe_finset, Group.coe_wordBall,
      Group.coe_symmUnitFinset]
  set D : ℕ := Group.bassGuivarchStepSum (⊤ : Subgroup G) r
  have hD_eq : D = Group.bassGuivarchStepSum G r := by
    dsimp only [D]
    exact Group.bassGuivarchStepSum_congr (Subgroup.topEquiv (G := G)) r
  have hbg_equiv : Group.GrowthEquiv (Group.wordGrowth S) (fun n ↦ n ^ D) := by
    rw [Group.growthEquiv_iff]
    refine ⟨Group.growthLe_iff.mpr ?_, Group.growthLe_iff.mpr ?_⟩
    · let K : ℕ := max 1 ⌈c₂⌉₊
      refine ⟨K, le_max_left 1 _, fun n hn ↦ ?_⟩
      have h1 : (Group.wordGrowth S n : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ D := by
        rw [← hcw n]
        have hc2K : c₂ ≤ (K : ℝ) := (Nat.le_ceil c₂).trans (Nat.cast_le.mpr (le_max_right 1 _))
        exact (hbg n hn).2.trans (mul_le_mul_of_nonneg_right hc2K (by positivity))
      have h1n : Group.wordGrowth S n ≤ K * n ^ D := by exact_mod_cast h1
      exact h1n.trans (Nat.mul_le_mul_left K
        (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left n (le_max_left 1 _)) D))
    · let K : ℕ := max 1 ⌈1 / c₁⌉₊
      refine ⟨K, le_max_left 1 _, fun n hn ↦ ?_⟩
      have hK_ge : 1 / c₁ ≤ (K : ℝ) :=
        (Nat.le_ceil (1 / c₁)).trans (Nat.cast_le.mpr (le_max_right 1 _))
      have h1 : (n : ℝ) ^ D ≤ (K : ℝ) * (Group.wordGrowth S n : ℝ) := by
        rw [← hcw n]
        have hlo := (hbg n hn).1
        have hdiv : (n : ℝ) ^ D ≤ (1 / c₁) * (Group.cayleyGrowth T n : ℝ) := by
          rw [one_div_mul_eq_div, le_div_iff₀ hc₁]
          linarith
        exact hdiv.trans (mul_le_mul_of_nonneg_right hK_ge (by positivity))
      have h1n : n ^ D ≤ K * Group.wordGrowth S n := by exact_mod_cast h1
      exact h1n.trans (Nat.mul_le_mul_left K
        (Group.wordGrowth_mono (Nat.le_mul_of_pos_left n (le_max_left 1 _))))
  rw [← hD_eq]
  exact Group.growthEquiv_pow_iff.mp (hbg_equiv.symm.trans hdeg)

end DegreeMatching

end PaperLib.GroupTheory.Growth

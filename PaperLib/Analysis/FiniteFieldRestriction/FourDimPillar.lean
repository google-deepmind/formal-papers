/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction

import PaperLib.Analysis.HarmonicAnalysis.FiniteFieldRestriction.Paraboloid.EndpointThree
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.Positivity

/-!
# Four-Dimensional Prime-Field Paraboloid Restriction Theorem and Sharpness

Unconditional formalization of the Rudnev--Shkredov four-dimensional prime-field paraboloid Fourier
restriction theorem (`L^2(P_4, dσ) → L^3(𝔽_p^4)` uniformly over odd prime fields), its
best-constant and extended-exponent corollaries, explicit finite-field estimates over `ZMod 3` and
`ZMod 5`, and an isotropic-line sharpness theorem proving that no uniform
`L^2(P_4, dσ) → L^r(𝔽_p^4)` extension bound holds over odd prime fields for any exponent
`0 < r < 3`.

## Main declarations

* `FiniteFieldRestriction.rudnev_shkredov_paraboloid_four_dim_prime`: Rudnev--Shkredov
  four-dimensional prime-field paraboloid extension theorem (`L^2 → L^3`).
* `FiniteFieldRestriction.paraboloidExt_dim_four_prime_three_le`,
  `FiniteFieldRestriction.extensionBestConst_paraboloidFinset_dim_four_prime_three_le`,
  `FiniteFieldRestriction.extensionBestConst_paraboloidFinset_dim_four_prime_le`:
  universe-polymorphic, best-constant, and `3 ≤ r` corollaries.
* `FiniteFieldRestriction.paraboloidExt_le_sqrt_card_of_two_le`,
  `FiniteFieldRestriction.paraboloidExt_dim_four_zmod3_three_le`,
  `FiniteFieldRestriction.paraboloidExt_dim_four_zmod5_three_le`: explicit single-field bounds over
  finite commutative rings and over `ZMod 3` and `ZMod 5`.
* `FiniteFieldRestriction.not_bddAbove_paraboloidExt_dim_four_prime_of_lt_three`: sharpness
  theorem showing unboundedness of `R*_{P_4}(2 → r)` over odd prime fields whenever `0 < r < 3`.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal

namespace FiniteFieldRestriction

/-! ### 1. Rudnev--Shkredov Four-Dimensional Prime-Field Paraboloid Extension Theorem -/

universe u in
/-- **Rudnev--Shkredov four-dimensional prime-field paraboloid restriction theorem**
(M. Rudnev and I. D. Shkredov, *Adv. Math.* 339 (2018), 657--671, Theorem 1): over prime fields
$\mathbb{F}_p$ of odd characteristic, the Fourier extension operator on $P_4 \subset \mathbb{F}_p^3
\times \mathbb{F}_p$ is bounded from $L^2(P_4, d\sigma)$ to $L^3(\mathbb{F}_p^3 \times
\mathbb{F}_p)$ uniformly in $p$. -/
theorem rudnev_shkredov_paraboloid_four_dim_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ (e : AddChar F ℂ), e.IsPrimitive →
      ∀ f : (Fin 3 → F) × F → ℂ, ffLpNorm 3 (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := PaperLib.FiniteFieldRestriction.paraboloidExt_dim_four_three_le
  exact ⟨C, hC, fun F _ _ _ _ h2 e he f ↦ hbound h2 he f⟩

/-- Universe-polymorphic Rudnev--Shkredov $L^2(P_4, d\sigma) \to L^3(\mathbb{F}_p^4)$
paraboloid extension estimate over odd prime fields. -/
theorem paraboloidExt_dim_four_prime_three_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 3 → F) × F → ℂ, ffLpNorm 3 (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := rudnev_shkredov_paraboloid_four_dim_prime
  exact ⟨C, hC, fun {F} _ _ _ hp h2 {e} he f ↦ hbound F hp h2 e he f⟩

/-- Best-constant formulation of the Rudnev--Shkredov four-dimensional prime-field paraboloid
extension bound at $p = 2, r = 3$. -/
theorem extensionBestConst_paraboloidFinset_dim_four_prime_three_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
        extensionBestConst e (paraboloidFinset F 3) 2 3 ≤ C := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_four_prime_three_le
  refine ⟨C, hC, fun {F} _ _ _ hp h2 {e} he ↦ ?_⟩
  have hiff := extensionBestConst_paraboloidFinset_le_iff (m := 3) e (p := 2) (r := 3) (C := C)
    (by norm_num) (by norm_num) hC.le
  simp only [ENNReal.ofReal_ofNat] at hiff
  exact hiff.mpr fun f ↦ hbound hp h2 he f

/-- Extended-exponent best-constant bound $R^*_{P_4^{\mathrm{fin}}}(2 \to r) \le C$ over odd
prime fields for all $3 \le r \le \infty$. -/
theorem extensionBestConst_paraboloidFinset_dim_four_prime_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      (Fintype.card F).Prime → ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ {r : ℝ≥0∞}, 3 ≤ r → extensionBestConst e (paraboloidFinset F 3) 2 r ≤ C := by
  obtain ⟨C, hC, hbound⟩ := extensionBestConst_paraboloidFinset_dim_four_prime_three_le
  exact ⟨C, hC, fun {F} _ _ _ hp h2 {e} he {r} hr ↦
    (extensionBestConst_anti_right e (paraboloidFinset_nonempty F 3) (p := 2) (r₁ := r) (r₂ := 3)
      (by norm_num) (by norm_num) hr).trans (hbound hp h2 he)⟩

/-! ### 2. Elementary Single-Field Bounds and `r < 3` Sharpness -/

/-- Elementary Plancherel--monotonicity extension bound: for every finite commutative ring $F$,
primitive additive character $e$, and real $r \ge 2$,
$\|(f\,d\sigma)^\vee\|_{L^r(F^m \times F)} \le |F|^{1 / 2}\,\|f\|_{L^2(P_{m + 1}, d\sigma)}$. -/
theorem paraboloidExt_le_sqrt_card_of_two_le {F : Type*} [CommRing F] [Fintype F] [DecidableEq F]
    {m : ℕ} {e : AddChar F ℂ} (he : e.IsPrimitive) {r : ℝ} (hr : 2 ≤ r)
    (f : (Fin m → F) × F → ℂ) :
    ffLpNorm r (paraboloidExt e f) ≤ Real.sqrt (Fintype.card F : ℝ) * paraboloidLpNorm 2 f := by
  have hr_pos : 0 < r := by linarith
  have h2 : ffLpNorm 2 (paraboloidExt e f) ≤
      Real.sqrt (Fintype.card F : ℝ) * paraboloidLpNorm 2 f := by
    rw [Real.sqrt_eq_rpow]
    exact paraboloidExt_bound_of_ffFourier_bound e Real.HolderConjugate.two_two
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (paraboloidLpNorm_two_ffFourier_le he) f
  let g : (Fin (m + 1) → F) → ℂ := fun x ↦ paraboloidExt e f ((coordSplitEquiv F m).symm x)
  have hle : ambientLpNorm (ENNReal.ofReal r) g ≤ ambientLpNorm 2 g :=
    ambientLpNorm_anti_exp (by norm_num) (by simpa using ENNReal.ofReal_le_ofReal hr) g
  rw [ambientLpNorm_comp_coordSplitEquiv hr_pos,
    show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ambientLpNorm_comp_coordSplitEquiv (by norm_num)] at hle
  exact hle.trans h2

/-- Elementary $L^2(P_4, d\sigma) \to L^3(\mathbb{F}_3^4)$ paraboloid extension bound over
$\mathbb{F}_3$ with explicit constant $\sqrt{3}$ under standard Lean axioms. -/
theorem paraboloidExt_dim_four_zmod3_three_le (f : (Fin 3 → ZMod 3) × ZMod 3 → ℂ) :
    ffLpNorm 3 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
      Real.sqrt 3 * paraboloidLpNorm 2 f := by
  simpa [ZMod.card] using
    paraboloidExt_le_sqrt_card_of_two_le (ZMod.isPrimitive_stdAddChar 3) (by norm_num) f

/-- Elementary $L^2(P_4, d\sigma) \to L^3(\mathbb{F}_5^4)$ paraboloid extension bound over
$\mathbb{F}_5$ with explicit constant $\sqrt{5}$ under standard Lean axioms. -/
theorem paraboloidExt_dim_four_zmod5_three_le (f : (Fin 3 → ZMod 5) × ZMod 5 → ℂ) :
    ffLpNorm 3 (paraboloidExt (ZMod.stdAddChar (N := 5)) f) ≤
      Real.sqrt 5 * paraboloidLpNorm 2 f := by
  simpa [ZMod.card] using
    paraboloidExt_le_sqrt_card_of_two_le (ZMod.isPrimitive_stdAddChar 5) (by norm_num) f

private theorem exists_sq_add_sq_add_one_eq_zero (p : ℕ) [Fact p.Prime] :
    ∃ a b : ZMod p, a ^ 2 + b ^ 2 + 1 = 0 := by
  let S₁ : Finset (ZMod p) := Finset.univ.image (fun x : ZMod p ↦ x ^ 2)
  let S₂ : Finset (ZMod p) := S₁.image (fun z : ZMod p ↦ -1 - z)
  have hS₁_zero : (0 : ZMod p) ∈ S₁ :=
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hfib_zero : (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = 0)).card = 1 := by
    have hset : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = 0) = ({0} : Finset (ZMod p)) := by
      ext x
      simp
    rw [hset, Finset.card_singleton]
  have hfib_nz : ∀ z ∈ S₁.erase 0,
      (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card ≤ 2 := by
    intro z hz
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hz)
    have hsub : Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = x₀ ^ 2) ⊆ {x₀, -x₀} := by
      intro x hx
      have hsq : x ^ 2 = x₀ ^ 2 := (Finset.mem_filter.mp hx).2
      have hfac : (x - x₀) * (x + x₀) = 0 := by linear_combination hsq
      rcases mul_eq_zero.mp hfac with h1 | h2
      · simp [sub_eq_zero.mp h1]
      · simp [eq_neg_of_add_eq_zero_left h2]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hsum_card : p = ∑ z ∈ S₁, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card := by
    have hmaps : ∀ x ∈ (Finset.univ : Finset (ZMod p)), x ^ 2 ∈ S₁ := fun x hx ↦
      Finset.mem_image_of_mem _ hx
    have h := Finset.card_eq_sum_card_fiberwise hmaps
    simpa [Finset.card_univ, ZMod.card] using h
  have hp_le : p ≤ 1 + 2 * (S₁.erase 0).card := by
    calc
      p = ∑ z ∈ S₁, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card := hsum_card
      _ = (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = 0)).card +
            ∑ z ∈ S₁.erase 0, (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card :=
          (Finset.add_sum_erase _ _ hS₁_zero).symm
      _ ≤ 1 + 2 * (S₁.erase 0).card := by
          rw [hfib_zero]
          have hsum_le : ∑ z ∈ S₁.erase 0,
                (Finset.univ.filter (fun x : ZMod p ↦ x ^ 2 = z)).card ≤
              ∑ _z ∈ S₁.erase 0, 2 := Finset.sum_le_sum hfib_nz
          simp only [Finset.sum_const, smul_eq_mul, mul_comm _ 2] at hsum_le
          omega
  have hS₁_pos : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨0, hS₁_zero⟩
  have hS₁_erase : (S₁.erase 0).card = S₁.card - 1 := Finset.card_erase_of_mem hS₁_zero
  have hS₂_card : S₂.card = S₁.card := by
    refine Finset.card_image_of_injective _ fun z₁ z₂ h ↦ ?_
    linear_combination -h
  have hnot_disj : ¬ Disjoint S₁ S₂ := by
    intro hdisj
    have hunion : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint hdisj
    have hle_p : (S₁ ∪ S₂).card ≤ p := by
      simpa [ZMod.card] using (S₁ ∪ S₂).card_le_univ
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  rcases hnot_disj with ⟨z, hz₁, hz₂⟩
  rcases Finset.mem_image.mp hz₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hz₂ with ⟨w, hw, hzw⟩
  rcases Finset.mem_image.mp hw with ⟨b, _, rfl⟩
  refine ⟨a, b, ?_⟩
  linear_combination -hzw

private theorem extensionBestConst_paraboloidFinset_dim_four_ge (p : ℕ) [Fact p.Prime]
    (e : AddChar (ZMod p) ℂ) {p₀ r : ℝ≥0∞} (hp₀ : 1 ≤ p₀) (hr1 : 1 ≤ r) (hrtop : r ≠ ⊤) :
    (p : ℝ) ^ (3 / r.toReal - 2 * (1 - (p₀⁻¹).toReal)) ≤
      extensionBestConst e (paraboloidFinset (ZMod p) 3) p₀ r := by
  obtain ⟨a, b, hab⟩ := exists_sq_add_sq_add_one_eq_zero p
  let v : Fin 3 → ZMod p := ![a, b, 1]
  have hv_dot : dotProd v v = 0 := by
    rw [dotProd_def, Fin.sum_univ_three]
    simpa [v, sq] using hab
  let w₀ : Fin 4 → ZMod p := coordSplitEquiv (ZMod p) 3 (v, 0)
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    let idx2 : Fin 3 := ⟨2, by norm_num⟩
    have h2 : w₀ (Fin.castSucc idx2) = 0 := by
      rw [h]
      rfl
    have hv2 : w₀ (Fin.castSucc idx2) = 1 := by
      simp [w₀, coordSplitEquiv_apply, v, idx2]
    exact one_ne_zero (hv2.symm.trans h2)
  let W : Submodule (ZMod p) (Fin 4 → ZMod p) := Submodule.span (ZMod p) {w₀}
  let H : Finset (Fin 4 → ZMod p) := Finset.univ.image fun t : ZMod p ↦ t • w₀
  have hH_eq : ∀ x : Fin 4 → ZMod p, x ∈ H ↔ x - 0 ∈ W := fun x ↦ by
    simp only [H, W, sub_zero, Finset.mem_image, Finset.mem_univ, true_and,
      Submodule.mem_span_singleton]
  have hHV : H ⊆ paraboloidFinset (ZMod p) 3 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨t, _, rfl⟩
    rw [mem_paraboloidFinset_iff, mem_paraboloid_iff]
    have hsmul : t • w₀ = coordSplitEquiv (ZMod p) 3 (t • v, 0) := by
      ext i
      induction i using Fin.lastCases with
      | last =>
        simp only [Pi.smul_apply, smul_eq_mul, w₀, coordSplitEquiv_apply]
        rw [Fin.snoc_last, Fin.snoc_last, mul_zero]
      | cast j =>
        simp only [Pi.smul_apply, smul_eq_mul, w₀, coordSplitEquiv_apply, Fin.snoc_castSucc]
    rw [hsmul, Equiv.symm_apply_apply]
    simp [dotProd_smul_left, dotProd_smul_right, hv_dot]
  have hH_inj : Function.Injective (fun t : ZMod p ↦ t • w₀) := fun t₁ t₂ h ↦ by
    dsimp only at h
    have hsub : (t₁ - t₂) • w₀ = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hw
    · exact sub_eq_zero.mp h0
    · exact (hw₀_ne hw).elim
  have hH_card : H.card = p := by
    rw [Finset.card_image_of_injective _ hH_inj, Finset.card_univ, ZMod.card]
  have hsub := extensionBestConst_ge_affineSubspace e (paraboloidFinset_nonempty (ZMod p) 3)
    W 0 H hH_eq hHV hp₀ hr1 hrtop
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hpow_eq : ((Fintype.card (ZMod p) : ℝ) ^ 4 / (H.card : ℝ)) ^ (1 / r.toReal) *
        ((H.card : ℝ) / ((paraboloidFinset (ZMod p) 3).card : ℝ)) ^ (1 - (p₀⁻¹).toReal) =
      (p : ℝ) ^ (3 / r.toReal - 2 * (1 - (p₀⁻¹).toReal)) := by
    rw [card_paraboloidFinset, ZMod.card, hH_card, Nat.cast_pow]
    have h1 : (p : ℝ) ^ 4 / (p : ℝ) = (p : ℝ) ^ (3 : ℝ) := by
      have : (p : ℝ) ≠ 0 := hp_pos.ne'
      field_simp
      norm_cast
    have h2 : (p : ℝ) / (p : ℝ) ^ 3 = (p : ℝ) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg hp_pos.le, show ((2 : ℝ)) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      have : (p : ℝ) ≠ 0 := hp_pos.ne'
      field_simp
    rw [h1, h2, ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, ← Real.rpow_add hp_pos]
    congr 1
    ring
  exact hpow_eq ▸ hsub

private theorem ffLpNorm_anti_of_pos {α : Type*} [Fintype α] {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) (g : α → ℂ) : ffLpNorm r₂ g ≤ ffLpNorm r₁ g := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hle
  rcases eq_or_lt_of_le (ffLpNorm_nonneg r₁ g) with h0 | hpos
  · have hg : g = 0 := (ffLpNorm_eq_zero_iff hr₁ g).mp h0.symm
    subst hg
    simp [ffLpNorm_zero hr₁.ne', ffLpNorm_zero hr₂.ne']
  · have hsum : ∑ x : α, ‖g x‖ ^ r₂ ≤ ffLpNorm r₁ g ^ r₂ := by
      calc
        ∑ x : α, ‖g x‖ ^ r₂
          = ∑ x : α, ‖g x‖ ^ (r₂ - r₁) * ‖g x‖ ^ r₁ :=
            Finset.sum_congr rfl fun x _ ↦ by
              by_cases hx : g x = 0
              · simp [hx, hr₂.ne', hr₁.ne']
              · rw [← Real.rpow_add (norm_pos_iff.mpr hx), sub_add_cancel]
        _ ≤ ∑ x : α, ffLpNorm r₁ g ^ (r₂ - r₁) * ‖g x‖ ^ r₁ :=
            Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) (norm_le_ffLpNorm hr₁ g x) (sub_nonneg.mpr hle))
              (Real.rpow_nonneg (norm_nonneg _) _)
        _ = ffLpNorm r₁ g ^ (r₂ - r₁) * ffLpNorm r₁ g ^ r₁ := by
            rw [← Finset.mul_sum, ← ffLpNorm_rpow hr₁.ne']
        _ = ffLpNorm r₁ g ^ r₂ := by rw [← Real.rpow_add hpos, sub_add_cancel]
    calc
      ffLpNorm r₂ g = (∑ x : α, ‖g x‖ ^ r₂) ^ (1 / r₂) := ffLpNorm_def r₂ g
      _ ≤ (ffLpNorm r₁ g ^ r₂) ^ (1 / r₂) :=
          Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            hsum (by positivity)
      _ = ffLpNorm r₁ g := by
          rw [← Real.rpow_mul hpos.le, mul_one_div_cancel hr₂.ne', Real.rpow_one]

/-- **Sharpness at $r = 3$ for the Rudnev--Shkredov 4D prime-field theorem (standard Lean
axioms)**: for every $0 < r < 3$ and $C > 0$, there exist an odd prime $p$ and a function
$f : \mathbb{F}_p^3 \times \mathbb{F}_p \to \mathbb{C}$ such that
$C\,\|f\|_{L^2(P_4, d\sigma)} < \|(f\,d\sigma)^\vee\|_{L^r(\mathbb{F}_p^3 \times \mathbb{F}_p)}$.
-/
theorem not_bddAbove_paraboloidExt_dim_four_prime_of_lt_three {r C : ℝ}
    (hr0 : 0 < r) (hr3 : r < 3) (hC : 0 < C) :
    ∃ (p : ℕ) (_ : Fact p.Prime),
      ringChar (ZMod p) ≠ 2 ∧
      ∃ f : (Fin 3 → ZMod p) × ZMod p → ℂ,
        C * paraboloidLpNorm 2 f < ffLpNorm r (paraboloidExt (ZMod.stdAddChar (N := p)) f) := by
  let r₀ : ℝ := max r 1
  have hr₀_ge1 : 1 ≤ r₀ := le_max_right r 1
  have hr₀_lt3 : r₀ < 3 := max_lt hr3 (by norm_num)
  have hr_le : r ≤ r₀ := le_max_left r 1
  let α : ℝ := 3 / r₀ - 1
  have hα_pos : 0 < α := by
    dsimp only [α]
    have h1 : (1 : ℝ) < 3 / r₀ := (one_lt_div (by linarith)).mpr hr₀_lt3
    linarith
  let B : ℝ := max 3 ((C + 1) ^ α⁻¹ + 1)
  obtain ⟨N, hN⟩ := exists_nat_gt B
  obtain ⟨p, hp_gt, hp_prime, hp_mod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq N (by norm_num : (2 : ℕ) ≠ 0)
      (by norm_num : Nat.Coprime 1 2)
  have hfact : Fact p.Prime := ⟨hp_prime⟩
  have hpB : B < (p : ℝ) := hN.trans (by exact_mod_cast hp_gt)
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    intro h
    rw [h] at hp_mod
    change 2 % 2 = 1 % 2 at hp_mod
    omega
  have hC_lt : C < (p : ℝ) ^ α := by
    have h1 : (C + 1) ^ α⁻¹ < (p : ℝ) := by linarith [le_max_right (3 : ℝ) ((C + 1) ^ α⁻¹ + 1)]
    have h2 : ((C + 1) ^ α⁻¹) ^ α < (p : ℝ) ^ α :=
      Real.rpow_lt_rpow (by positivity) h1 hα_pos
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hα_pos.ne', Real.rpow_one] at h2
    linarith
  have hge := extensionBestConst_paraboloidFinset_dim_four_ge p (ZMod.stdAddChar (N := p))
    (p₀ := 2) (r := ENNReal.ofReal r₀) (by norm_num)
    (ENNReal.one_le_ofReal.mpr hr₀_ge1) ENNReal.ofReal_ne_top
  have hexp : 3 / (ENNReal.ofReal r₀).toReal - 2 * (1 - ((2 : ℝ≥0∞)⁻¹).toReal) = α := by
    rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_inv]
    norm_num [α]
  rw [hexp] at hge
  have hlt_best : C < extensionBestConst (ZMod.stdAddChar (N := p))
      (paraboloidFinset (ZMod p) 3) (ENNReal.ofReal 2) (ENNReal.ofReal r₀) := by
    have := hC_lt.trans_le hge
    simpa [ENNReal.ofReal_ofNat] using this
  have hnot : ¬ ∀ f : (Fin 3 → ZMod p) × ZMod p → ℂ,
      ffLpNorm r₀ (paraboloidExt (ZMod.stdAddChar (N := p)) f) ≤ C * paraboloidLpNorm 2 f := by
    rw [← extensionBestConst_paraboloidFinset_le_iff (ZMod.stdAddChar (N := p))
      (by norm_num) hr₀_ge1 hC.le]
    exact not_le_of_gt hlt_best
  push Not at hnot
  rcases hnot with ⟨f, hf⟩
  refine ⟨p, hfact, hchar, f, hf.trans_le (ffLpNorm_anti_of_pos hr0 hr_le _)⟩

end FiniteFieldRestriction

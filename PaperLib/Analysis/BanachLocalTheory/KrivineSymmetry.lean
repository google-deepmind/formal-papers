module

public import PaperLib.Analysis.BanachLocalTheory.SpreadingModel

import PaperLib.Analysis.BanachLocalTheory.DiscreteConcentration
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators

/-!
# Krivine Symmetrization via Discrete Efron--Stein Concentration (Link 5)

This module proves **Link 5 (`exists_symmetric_power_spreadingNorm`)**: given a spreading norm `ν`
finitely representable in `X`, `ζ`-unconditional, and satisfying the exact power law
`ν (indicatorVec 𝕜 S) = |S| ^ (1 / p)` (`1 ≤ p`), there exists a **symmetric** spreading norm
`ν_sym` preserving finite representability in `X`, `ζ`-unconditionality, and the exact power law.

Using the discrete Efron--Stein Hamming/frequency concentration and permutation-invariant lower
median from `DiscreteConcentration`, we establish a `4 * B * |S|^(1/p)` Lipschitz bound for
random-assignment blocks `symBlock ω a`, take a union bound over a permutation-closed sphere net,
and extract `ν_sym` as a pointwise ultrafilter limit.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

/-! ### Section 1: Power-law Lipschitz bound, random-assignment blocks, and net union bound -/

section Symmetrization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `ν (indicatorVec S) = |S|^(1/p)` then any `v` supported in `S` with `‖v k‖ ≤ B`
satisfies `ν v ≤ 4 * B * |S|^(1/p)`. -/
private lemma le_four_mul_card_rpow (ν : SpreadingNorm 𝕜) {p : ℝ}
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {v : ℕ →₀ 𝕜} {S : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hsupp : v.support ⊆ S) (hbound : ∀ k, ‖v k‖ ≤ B) :
    ν v ≤ 4 * B * (S.card : ℝ) ^ (1 / p) := by
  let vpR : ℕ →₀ ℝ := v.mapRange (fun z ↦ max (RCLike.re z) 0) (by simp)
  let vnR : ℕ →₀ ℝ := v.mapRange (fun z ↦ max (-RCLike.re z) 0) (by simp)
  let vpI : ℕ →₀ ℝ := v.mapRange (fun z ↦ max (RCLike.im z) 0) (by simp)
  let vnI : ℕ →₀ ℝ := v.mapRange (fun z ↦ max (-RCLike.im z) 0) (by simp)
  have hdecomp : v = (ofRealVec 𝕜 vpR - ofRealVec 𝕜 vnR) +
      (RCLike.I : 𝕜) • (ofRealVec 𝕜 vpI - ofRealVec 𝕜 vnI) := by
    ext k
    simp only [add_apply, sub_apply, smul_apply, ofRealVec_apply,
      Finsupp.mapRange_apply, smul_eq_mul, vpR, vnR, vpI, vnI]
    have hre : max (RCLike.re (v k)) 0 - max (-RCLike.re (v k)) 0 = RCLike.re (v k) := by
      rcases le_total 0 (RCLike.re (v k)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    have him : max (RCLike.im (v k)) 0 - max (-RCLike.im (v k)) 0 = RCLike.im (v k) := by
      rcases le_total 0 (RCLike.im (v k)) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    rw [← map_sub, ← map_sub, hre, him, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]
  have hpiece : ∀ u : ℕ →₀ ℝ, (∀ k, 0 ≤ u k) → (∀ k, u k ≤ B * indicatorVec ℝ S k) →
      ν (ofRealVec 𝕜 u) ≤ B * (S.card : ℝ) ^ (1 / p) := by
    intro u hu0 huB
    have hle := ν.mono_ofRealVec (g := B • indicatorVec ℝ S) hu0 (fun k ↦ by
      simpa [smul_apply] using huB k)
    have hof : ofRealVec 𝕜 (B • indicatorVec ℝ S) = (B : 𝕜) • indicatorVec 𝕜 S := by
      ext k
      simp only [ofRealVec_apply, smul_apply, smul_eq_mul, indicatorVec_apply]
      split_ifs <;> simp
    rw [hof, ν.smul, RCLike.norm_ofReal, abs_of_nonneg hB, hpow S] at hle
    exact hle
  have hB_ind : ∀ k, (∀ x : ℝ, |x| ≤ ‖v k‖ → max x 0 ≤ B * indicatorVec ℝ S k) := by
    intro k x hx
    rw [indicatorVec_apply]
    split_ifs with hk
    · rw [mul_one]
      exact max_le ((le_abs_self x).trans (hx.trans (hbound k))) hB
    · have hv0 : v k = 0 := Finsupp.notMem_support_iff.1 fun hmem ↦ hk (hsupp hmem)
      rw [hv0, norm_zero] at hx
      have hx0 : x = 0 := abs_nonpos_iff.1 hx
      simp [hx0]
  have hpR : ν (ofRealVec 𝕜 vpR) ≤ B * (S.card : ℝ) ^ (1 / p) :=
    hpiece vpR (fun k ↦ by simp [vpR]) (fun k ↦ hB_ind k _ (RCLike.abs_re_le_norm (v k)))
  have hnR : ν (ofRealVec 𝕜 vnR) ≤ B * (S.card : ℝ) ^ (1 / p) :=
    hpiece vnR (fun k ↦ by simp [vnR])
      (fun k ↦ hB_ind k _ (by rw [abs_neg]; exact RCLike.abs_re_le_norm (v k)))
  have hpI : ν (ofRealVec 𝕜 vpI) ≤ B * (S.card : ℝ) ^ (1 / p) :=
    hpiece vpI (fun k ↦ by simp [vpI]) (fun k ↦ hB_ind k _ (RCLike.abs_im_le_norm (v k)))
  have hnI : ν (ofRealVec 𝕜 vnI) ≤ B * (S.card : ℝ) ^ (1 / p) :=
    hpiece vnI (fun k ↦ by simp [vnI])
      (fun k ↦ hB_ind k _ (by rw [abs_neg]; exact RCLike.abs_im_le_norm (v k)))
  have hI : ‖(RCLike.I : 𝕜)‖ ≤ 1 := by
    rcases RCLike.I_mul_I_ax (K := 𝕜) with h0 | h1
    · simp [h0]
    · have hsq : ‖(RCLike.I : 𝕜)‖ * ‖(RCLike.I : 𝕜)‖ = 1 := by
        rw [← norm_mul, h1, norm_neg, norm_one]
      nlinarith [norm_nonneg (RCLike.I : 𝕜)]
  have hsumI : 0 ≤ ν (ofRealVec 𝕜 vpI - ofRealVec 𝕜 vnI) := ν.nonneg _
  rw [hdecomp]
  calc ν ((ofRealVec 𝕜 vpR - ofRealVec 𝕜 vnR) +
          (RCLike.I : 𝕜) • (ofRealVec 𝕜 vpI - ofRealVec 𝕜 vnI))
      ≤ ν (ofRealVec 𝕜 vpR - ofRealVec 𝕜 vnR) +
          ν ((RCLike.I : 𝕜) • (ofRealVec 𝕜 vpI - ofRealVec 𝕜 vnI)) := ν.triangle _ _
    _ = ν (ofRealVec 𝕜 vpR - ofRealVec 𝕜 vnR) +
          ‖(RCLike.I : 𝕜)‖ * ν (ofRealVec 𝕜 vpI - ofRealVec 𝕜 vnI) := by rw [ν.smul]
    _ ≤ ν (ofRealVec 𝕜 vpR - ofRealVec 𝕜 vnR) +
          1 * ν (ofRealVec 𝕜 vpI - ofRealVec 𝕜 vnI) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hI hsumI)
    _ ≤ (ν (ofRealVec 𝕜 vpR) + ν (ofRealVec 𝕜 vnR)) +
          (ν (ofRealVec 𝕜 vpI) + ν (ofRealVec 𝕜 vnI)) := by
        rw [one_mul]; exact add_le_add (ν.sub_le _ _) (ν.sub_le _ _)
    _ ≤ 4 * B * (S.card : ℝ) ^ (1 / p) := by linarith

/-- Block vector in `ℕ →₀ 𝕜` induced by an assignment `ω : Fin M → Fin m` and tuple
`a : Fin m → 𝕜`. -/
private def symBlock {M m : ℕ} (ω : Fin M → Fin m) (a : Fin m → 𝕜) : ℕ →₀ 𝕜 :=
  ∑ r : Fin M, a (ω r) • Finsupp.single (r : ℕ) (1 : 𝕜)

private lemma symBlock_apply {M m : ℕ} (ω : Fin M → Fin m) (a : Fin m → 𝕜) (k : ℕ) :
    symBlock ω a k = if hk : k < M then a (ω ⟨k, hk⟩) else 0 := by
  simp only [symBlock, sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
  split_ifs with hk
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro r _ hr
      have hne : k ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (mem_univ _) h
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    have hne : k ≠ (r : ℕ) := by omega
    simp [hne]

private lemma symBlock_zero {M m : ℕ} (ω : Fin M → Fin m) : symBlock ω (0 : Fin m → 𝕜) = 0 := by
  ext k; simp [symBlock_apply]

private lemma symBlock_add {M m : ℕ} (ω : Fin M → Fin m) (a b : Fin m → 𝕜) :
    symBlock ω (a + b) = symBlock ω a + symBlock ω b := by
  ext k; simp only [symBlock_apply, add_apply, Pi.add_apply]; split_ifs <;> simp

private lemma symBlock_sub {M m : ℕ} (ω : Fin M → Fin m) (a b : Fin m → 𝕜) :
    symBlock ω (a - b) = symBlock ω a - symBlock ω b := by
  ext k; simp only [symBlock_apply, sub_apply, Pi.sub_apply]; split_ifs <;> simp

private lemma symBlock_smul {M m : ℕ} (ω : Fin M → Fin m) (c : 𝕜) (a : Fin m → 𝕜) :
    symBlock ω (c • a) = c • symBlock ω a := by
  ext k; simp only [symBlock_apply, smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma symBlock_comp {M m : ℕ} (ω : Fin M → Fin m) (a : Fin m → 𝕜) (τ : Equiv.Perm (Fin m)) :
    symBlock ω (a ∘ τ) = symBlock (τ ∘ ω) a := by
  ext k; simp [symBlock_apply]

/-- Normalized assignment seminorm `ν (symBlock ω a) / (M / m)^(1 / p)`. -/
private def symNorm (ν : SpreadingNorm 𝕜) (p : ℝ) {M m : ℕ}
    (ω : Fin M → Fin m) (a : Fin m → 𝕜) : ℝ :=
  ν (symBlock ω a) / ((M : ℝ) / (m : ℝ)) ^ (1 / p)

private lemma symNorm_sub_ω_le (ν : SpreadingNorm 𝕜) {p : ℝ} (_hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {M m : ℕ} (hM : 0 < M) (hm : 0 < m) (ω ω' : Fin M → Fin m) (a : Fin m → 𝕜) :
    |symNorm ν p ω a - symNorm ν p ω' a| ≤
      8 * ‖a‖ * (m : ℝ) ^ (1 / p) * ((hammingDist ω ω' : ℝ) / (M : ℝ)) ^ (1 / p) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hden_pos : (0 : ℝ) < ((M : ℝ) / (m : ℝ)) ^ (1 / p) :=
    Real.rpow_pos_of_pos (div_pos hM_pos hm_pos) _
  let S : Finset ℕ := (univ.filter fun r : Fin M ↦ ω r ≠ ω' r).image Fin.val
  have hS_card : S.card = hammingDist ω ω' := by
    rw [card_image_of_injective _ Fin.val_injective]; rfl
  have hsupp : (symBlock ω a - symBlock ω' a).support ⊆ S := by
    intro k hk
    rw [Finsupp.mem_support_iff, sub_apply, symBlock_apply, symBlock_apply] at hk
    by_cases hkM : k < M
    · simp only [hkM, ↓reduceDIte] at hk
      have hne : ω ⟨k, hkM⟩ ≠ ω' ⟨k, hkM⟩ := fun h ↦ hk (by simp [h])
      exact mem_image.2 ⟨⟨k, hkM⟩, mem_filter.2 ⟨mem_univ _, hne⟩, rfl⟩
    · simp only [hkM, ↓reduceDIte, sub_self, ne_eq, not_true_eq_false] at hk
  have hbound : ∀ k, ‖(symBlock ω a - symBlock ω' a) k‖ ≤ 2 * ‖a‖ := by
    intro k
    rw [sub_apply, symBlock_apply, symBlock_apply]
    split_ifs with hkM
    · calc ‖a (ω ⟨k, hkM⟩) - a (ω' ⟨k, hkM⟩)‖
          ≤ ‖a (ω ⟨k, hkM⟩)‖ + ‖a (ω' ⟨k, hkM⟩)‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + ‖a‖ := add_le_add (norm_le_pi_norm a _) (norm_le_pi_norm a _)
        _ = 2 * ‖a‖ := by ring
    · simp
  have hnum : |ν (symBlock ω a) - ν (symBlock ω' a)| ≤
      8 * ‖a‖ * (hammingDist ω ω' : ℝ) ^ (1 / p) := by
    have h1 := le_four_mul_card_rpow ν hpow (by positivity : 0 ≤ 2 * ‖a‖) hsupp hbound
    rw [hS_card] at h1
    exact (ν.abs_sub_le _ _).trans (by linarith)
  have hdiv : symNorm ν p ω a - symNorm ν p ω' a =
      (ν (symBlock ω a) - ν (symBlock ω' a)) / ((M : ℝ) / (m : ℝ)) ^ (1 / p) := by
    dsimp only [symNorm]; ring
  rw [hdiv, abs_div, abs_of_pos hden_pos]
  calc |ν (symBlock ω a) - ν (symBlock ω' a)| / ((M : ℝ) / (m : ℝ)) ^ (1 / p)
      ≤ (8 * ‖a‖ * (hammingDist ω ω' : ℝ) ^ (1 / p)) / ((M : ℝ) / (m : ℝ)) ^ (1 / p) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 8 * ‖a‖ * (m : ℝ) ^ (1 / p) * ((hammingDist ω ω' : ℝ) / (M : ℝ)) ^ (1 / p) := by
        rw [Real.div_rpow hM_pos.le hm_pos.le, Real.div_rpow (Nat.cast_nonneg _) hM_pos.le]
        have hM_rpow : (M : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
        have hm_rpow : (m : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp [hM_rpow, hm_rpow]

private lemma symNorm_sub_vec_le (ν : SpreadingNorm 𝕜) {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {M m : ℕ} (hM : 0 < M) (hm : 0 < m) (ω : Fin M → Fin m) (a b : Fin m → 𝕜) :
    |symNorm ν p ω a - symNorm ν p ω b| ≤ 4 * (m : ℝ) * ‖a - b‖ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hden_pos : (0 : ℝ) < ((M : ℝ) / (m : ℝ)) ^ (1 / p) :=
    Real.rpow_pos_of_pos (div_pos hM_pos hm_pos) _
  have hsupp : (symBlock ω (a - b)).support ⊆ range M := by
    intro k hk
    rw [Finsupp.mem_support_iff, symBlock_apply] at hk
    by_cases hkM : k < M
    · exact mem_range.2 hkM
    · simp only [hkM, ↓reduceDIte, ne_eq, not_true_eq_false] at hk
  have hbound : ∀ k, ‖symBlock ω (a - b) k‖ ≤ ‖a - b‖ := by
    intro k
    rw [symBlock_apply]
    split_ifs with hkM
    · exact norm_le_pi_norm (a - b) _
    · simp
  have hnum : |ν (symBlock ω a) - ν (symBlock ω b)| ≤ 4 * ‖a - b‖ * (M : ℝ) ^ (1 / p) := by
    have h1 := le_four_mul_card_rpow ν hpow (norm_nonneg _) hsupp hbound
    rw [card_range] at h1
    exact (ν.abs_sub_le _ _).trans (by rw [← symBlock_sub]; exact h1)
  have hdiv : symNorm ν p ω a - symNorm ν p ω b =
      (ν (symBlock ω a) - ν (symBlock ω b)) / ((M : ℝ) / (m : ℝ)) ^ (1 / p) := by
    dsimp only [symNorm]; ring
  have hm_rpow_le : (m : ℝ) ^ (1 / p) ≤ (m : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hinv : 1 / p ≤ 1 := div_le_one_of_le₀ hp (by linarith)
    calc (m : ℝ) ^ (1 / p) ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hinv
      _ = (m : ℝ) := Real.rpow_one _
  rw [hdiv, abs_div, abs_of_pos hden_pos]
  calc |ν (symBlock ω a) - ν (symBlock ω b)| / ((M : ℝ) / (m : ℝ)) ^ (1 / p)
      ≤ (4 * ‖a - b‖ * (M : ℝ) ^ (1 / p)) / ((M : ℝ) / (m : ℝ)) ^ (1 / p) :=
        div_le_div_of_nonneg_right hnum hden_pos.le
    _ = 4 * (m : ℝ) ^ (1 / p) * ‖a - b‖ := by
        rw [Real.div_rpow hM_pos.le hm_pos.le]
        have hM_rpow : (M : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
        have hm_rpow : (m : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
        field_simp [hM_rpow, hm_rpow]
    _ ≤ 4 * (m : ℝ) * ‖a - b‖ := by
        have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
        nlinarith

/-- For every `m ≥ 1`, there exist `M ≥ 1` and `ω : Fin M → Fin m` whose normalized block seminorm
is `(1/m)`-symmetric on `Fin m → 𝕜` and whose coordinate frequencies lie within `1/(4m)` of `M/m`.
-/
private lemma exists_good_assignment (ν : SpreadingNorm 𝕜) {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {m : ℕ} (hm : 0 < m) :
    ∃ (M : ℕ) (ω : Fin M → Fin m), 0 < M ∧
      (∀ (a : Fin m → 𝕜) (τ : Equiv.Perm (Fin m)),
        |symNorm ν p ω (a ∘ τ) - symNorm ν p ω a| ≤ ‖a‖ / (m : ℝ)) ∧
      (∀ i : Fin m, |coordFreq i ω - (M : ℝ) / (m : ℝ)| <
        (1 / (4 * (m : ℝ))) * ((M : ℝ) / (m : ℝ))) := by
  classical
  have hne_m : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp_pos : 0 < p := by linarith
  set η : ℝ := 1 / (64 * (m : ℝ) ^ 2)
  have hη : 0 < η := by positivity
  have hS_comp : IsCompact (Metric.sphere (0 : Fin m → 𝕜) 1) :=
    @isCompact_sphere _ _ (FiniteDimensional.proper_rclike 𝕜 (Fin m → 𝕜)) 0 1
  obtain ⟨Net₀S, hNet₀_sub, hNet₀_fin, hNet₀_cov⟩ :=
    hS_comp.elim_finite_subcover_image (b := Metric.sphere (0 : Fin m → 𝕜) 1)
      (c := fun y ↦ Metric.ball y η) (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hη))
  let Net₀ : Finset (Fin m → 𝕜) := hNet₀_fin.toFinset
  let Net : Finset (Fin m → 𝕜) :=
    (univ : Finset (Equiv.Perm (Fin m))).biUnion fun τ ↦ Net₀.image fun b ↦ b ∘ τ
  have hnorm_comp : ∀ (b : Fin m → 𝕜) (τ : Equiv.Perm (Fin m)), ‖b ∘ τ‖ = ‖b‖ := fun b τ ↦ by
    apply le_antisymm
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg b)]
      intro i; exact norm_le_pi_norm b (τ i)
    · rw [pi_norm_le_iff_of_nonneg (norm_nonneg (b ∘ τ))]
      intro i
      have h := norm_le_pi_norm (b ∘ τ) (τ.symm i)
      simpa using h
  have hNet_norm : ∀ b ∈ Net, ‖b‖ = 1 := by
    intro b hb
    obtain ⟨τ, _, hb'⟩ := mem_biUnion.1 hb
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb'
    rw [hnorm_comp]
    have hmem : b₀ ∈ Metric.sphere (0 : Fin m → 𝕜) 1 := hNet₀_sub (hNet₀_fin.mem_toFinset.1 hb₀)
    simpa [Metric.mem_sphere] using hmem
  have hNet_perm : ∀ b ∈ Net, ∀ τ : Equiv.Perm (Fin m), b ∘ τ ∈ Net := by
    intro b hb τ
    obtain ⟨σ, _, hb'⟩ := mem_biUnion.1 hb
    obtain ⟨b₀, hb₀, rfl⟩ := mem_image.1 hb'
    refine mem_biUnion.2 ⟨σ * τ, mem_univ _, mem_image.2 ⟨b₀, hb₀, ?_⟩⟩
    ext i; rfl
  have hNet₀_sub_Net : Net₀ ⊆ Net := fun b hb ↦
    mem_biUnion.2 ⟨1, mem_univ _, mem_image.2 ⟨b, hb, rfl⟩⟩
  set K : ℝ := Real.sqrt (6 * (Net.card : ℝ) + (m : ℝ) + 2)
  have hK_sq : K ^ 2 = 6 * (Net.card : ℝ) + (m : ℝ) + 2 :=
    Real.sq_sqrt (by positivity)
  have hK_pos : 0 < K := Real.sqrt_pos.2 (by positivity)
  set C₁ : ℝ := K ^ 2 * (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ (2 * p)
  set C₂ : ℝ := (4 * (m : ℝ) ^ 2 * K) ^ 2
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max C₁ C₂) 1)
  have hM_pos_r : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
  have hM : 0 < M := by
    have : (1 : ℝ) ≤ (M : ℝ) := hM_pos_r.le
    exact_mod_cast this
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hM_gt1 : C₁ < (M : ℝ) := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hM_gt
  have hM_gt2 : C₂ < (M : ℝ) := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hM_gt
  have hstep_ham : 8 * (m : ℝ) ^ (1 / p) * (K / Real.sqrt (M : ℝ)) ^ (1 / p) <
      1 / (4 * (m : ℝ)) := by
    have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.2 hM_rpos
    have hbase : K * (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ p < Real.sqrt (M : ℝ) := by
      have hsq : (K * (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ p) ^ 2 < (M : ℝ) := by
        calc (K * (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ p) ^ 2
            = K ^ 2 * ((32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ p) ^ (2 : ℝ) := by
              rw [mul_pow, Real.rpow_two]
          _ = K ^ 2 * (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ (2 * p) := by
              rw [← Real.rpow_mul (by positivity), mul_comm p 2]
          _ = C₁ := rfl
          _ < (M : ℝ) := hM_gt1
      have h2 := Real.sqrt_lt_sqrt (by positivity) hsq
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hdiv_lt : K / Real.sqrt (M : ℝ) < (1 / (32 * (m : ℝ) * (m : ℝ) ^ (1 / p))) ^ p := by
      rw [div_lt_iff₀ hsqrt_pos, one_div, Real.inv_rpow (by positivity)]
      have hpos_pow : 0 < (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) ^ p := by positivity
      rw [← div_eq_inv_mul, lt_div_iff₀ hpos_pow]
      linarith
    have hrpow_lt : (K / Real.sqrt (M : ℝ)) ^ (1 / p) <
        1 / (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) := by
      calc (K / Real.sqrt (M : ℝ)) ^ (1 / p)
          < ((1 / (32 * (m : ℝ) * (m : ℝ) ^ (1 / p))) ^ p) ^ (1 / p) :=
            Real.rpow_lt_rpow (by positivity) hdiv_lt (by positivity)
        _ = 1 / (32 * (m : ℝ) * (m : ℝ) ^ (1 / p)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    have hmul := mul_lt_mul_of_pos_left hrpow_lt (by positivity : 0 < 8 * (m : ℝ) ^ (1 / p))
    have hsimp : 8 * (m : ℝ) ^ (1 / p) * (1 / (32 * (m : ℝ) * (m : ℝ) ^ (1 / p))) =
        1 / (4 * (m : ℝ)) := by
      have hmr : (m : ℝ) ^ (1 / p) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp [hm_pos.ne', hmr]
      ring
    linarith
  have hstep_freq : K * Real.sqrt (M : ℝ) < (1 / (4 * (m : ℝ))) * ((M : ℝ) / (m : ℝ)) := by
    have hsqrt_gt : 4 * (m : ℝ) ^ 2 * K < Real.sqrt (M : ℝ) := by
      have h2 := Real.sqrt_lt_sqrt (by positivity) hM_gt2
      rwa [Real.sqrt_sq (by positivity)] at h2
    have hmul := mul_lt_mul_of_pos_right hsqrt_gt (Real.sqrt_pos.2 hM_rpos)
    rw [Real.mul_self_sqrt hM_rpos.le] at hmul
    have hgoal : (4 * (m : ℝ) ^ 2) * (K * Real.sqrt (M : ℝ)) < (M : ℝ) := by linarith
    have h4m : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
    have hdiv := (lt_div_iff₀' h4m).2 hgoal
    calc K * Real.sqrt (M : ℝ) < (M : ℝ) / (4 * (m : ℝ) ^ 2) := hdiv
      _ = (1 / (4 * (m : ℝ))) * ((M : ℝ) / (m : ℝ)) := by field_simp [hm_pos.ne']
  set t : ℝ := K * Real.sqrt (M : ℝ)
  have ht : 0 < t := mul_pos hK_pos (Real.sqrt_pos.2 hM_rpos)
  have ht_sq : t ^ 2 = K ^ 2 * (M : ℝ) := by
    dsimp only [t]; rw [mul_pow, Real.sq_sqrt hM_rpos.le]
  let med : (Fin m → 𝕜) → ℝ := fun b ↦ lowerMedian (fun ω : Fin M → Fin m ↦ symNorm ν p ω b)
  let A_le : (Fin m → 𝕜) → Finset (Fin M → Fin m) := fun b ↦
    univ.filter fun α : Fin M → Fin m ↦ symNorm ν p α b ≤ med b
  let A_ge : (Fin m → 𝕜) → Finset (Fin M → Fin m) := fun b ↦
    univ.filter fun α : Fin M → Fin m ↦ med b ≤ symNorm ν p α b
  let BadLo : (Fin m → 𝕜) → Finset (Fin M → Fin m) := fun b ↦
    univ.filter fun ω : Fin M → Fin m ↦ ∀ α ∈ A_le b, t ≤ (hammingDist ω α : ℝ)
  let BadHi : (Fin m → 𝕜) → Finset (Fin M → Fin m) := fun b ↦
    univ.filter fun ω : Fin M → Fin m ↦ ∀ α ∈ A_ge b, t ≤ (hammingDist ω α : ℝ)
  let BadFreq : Fin m → Finset (Fin M → Fin m) := fun i ↦
    univ.filter fun ω : Fin M → Fin m ↦ t ≤ |coordFreq i ω - (M : ℝ) / (m : ℝ)|
  let Bad : Finset (Fin M → Fin m) :=
    (Net.biUnion BadLo ∪ Net.biUnion BadHi) ∪ (univ : Finset (Fin m)).biUnion BadFreq
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin M → Fin m) : ℝ) :=
    Nat.cast_pos.2 Fintype.card_pos
  have hBadLo_le : ∀ b ∈ Net,
      ((BadLo b).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ) ≤ (3 / 2 : ℝ) / K ^ 2 := by
    intro b _
    have h1 := hamming_dist_concentration hm (A_le b) (lowerMedian_le_half _) ht
    calc ((BadLo b).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)
        ≤ (3 / 2 : ℝ) * (M : ℝ) / t ^ 2 := h1
      _ = (3 / 2 : ℝ) / K ^ 2 := by rw [ht_sq]; field_simp [hM_rpos.ne', hK_pos.ne']
  have hBadHi_le : ∀ b ∈ Net,
      ((BadHi b).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ) ≤ (3 / 2 : ℝ) / K ^ 2 := by
    intro b _
    have h1 := hamming_dist_concentration hm (A_ge b) (lowerMedian_ge_half _) ht
    calc ((BadHi b).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)
        ≤ (3 / 2 : ℝ) * (M : ℝ) / t ^ 2 := h1
      _ = (3 / 2 : ℝ) / K ^ 2 := by rw [ht_sq]; field_simp [hM_rpos.ne', hK_pos.ne']
  have hBadFreq_le : ∀ i : Fin m,
      ((BadFreq i).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ) ≤ (1 / 2 : ℝ) / K ^ 2 := by
    intro i
    have h1 := coordFreq_concentration (M := M) hm i ht
    calc ((BadFreq i).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)
        ≤ ((M : ℝ) / 2) / t ^ 2 := h1
      _ = (1 / 2 : ℝ) / K ^ 2 := by rw [ht_sq]; field_simp [hM_rpos.ne', hK_pos.ne']
  have hBad_lt : (Bad.card : ℝ) < (Fintype.card (Fin M → Fin m) : ℝ) := by
    have hcard_u : Bad.card ≤
        (∑ b ∈ Net, (BadLo b).card) + (∑ b ∈ Net, (BadHi b).card) +
          ∑ i : Fin m, (BadFreq i).card := by
      have h1 := card_union_le (Net.biUnion BadLo ∪ Net.biUnion BadHi)
        ((univ : Finset (Fin m)).biUnion BadFreq)
      have h2 := card_union_le (Net.biUnion BadLo) (Net.biUnion BadHi)
      have h3 := card_biUnion_le (s := Net) (t := BadLo)
      have h4 := card_biUnion_le (s := Net) (t := BadHi)
      have h5 := card_biUnion_le (s := (univ : Finset (Fin m))) (t := BadFreq)
      dsimp only [Bad]; omega
    have hdiv_lt : (Bad.card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ) < 1 := by
      have hcast : (Bad.card : ℝ) ≤
          (∑ b ∈ Net, ((BadLo b).card : ℝ)) + (∑ b ∈ Net, ((BadHi b).card : ℝ)) +
            ∑ i : Fin m, ((BadFreq i).card : ℝ) := by exact_mod_cast hcard_u
      calc (Bad.card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)
          ≤ ((∑ b ∈ Net, ((BadLo b).card : ℝ)) + (∑ b ∈ Net, ((BadHi b).card : ℝ)) +
              ∑ i : Fin m, ((BadFreq i).card : ℝ)) / (Fintype.card (Fin M → Fin m) : ℝ) :=
            div_le_div_of_nonneg_right hcast hcard_pos.le
        _ = (∑ b ∈ Net, ((BadLo b).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)) +
            (∑ b ∈ Net, ((BadHi b).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)) +
            (∑ i : Fin m, ((BadFreq i).card : ℝ) / (Fintype.card (Fin M → Fin m) : ℝ)) := by
            simp only [add_div, Finset.sum_div]
        _ ≤ (∑ _b ∈ Net, (3 / 2 : ℝ) / K ^ 2) + (∑ _b ∈ Net, (3 / 2 : ℝ) / K ^ 2) +
            (∑ _i : Fin m, (1 / 2 : ℝ) / K ^ 2) :=
            add_le_add (add_le_add (sum_le_sum hBadLo_le) (sum_le_sum hBadHi_le))
              (sum_le_sum fun i _ ↦ hBadFreq_le i)
        _ = (3 * (Net.card : ℝ) + (m : ℝ) / 2) / K ^ 2 := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ < 1 := by
            rw [div_lt_one (by rw [hK_sq]; positivity), hK_sq]
            linarith [show (0 : ℝ) ≤ (Net.card : ℝ) by positivity]
    exact (div_lt_one hcard_pos).1 hdiv_lt
  have hex_good : ∃ ω : Fin M → Fin m, ω ∉ Bad := by
    by_contra hall
    push Not at hall
    have hsub : (univ : Finset (Fin M → Fin m)) ⊆ Bad := fun ω _ ↦ hall ω
    have hle : Fintype.card (Fin M → Fin m) ≤ Bad.card := by
      rw [← card_univ]; exact card_le_card hsub
    have : (Fintype.card (Fin M → Fin m) : ℝ) ≤ (Bad.card : ℝ) := Nat.cast_le.2 hle
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  have hω_lo : ∀ b ∈ Net, ∃ α ∈ A_le b, (hammingDist ω α : ℝ) < t := by
    intro b hb
    have hnot : ω ∉ BadLo b := fun hmem ↦
      hω (mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨b, hb, hmem⟩)))
    simp only [BadLo, mem_filter, mem_univ, true_and] at hnot
    push Not at hnot; exact hnot
  have hω_hi : ∀ b ∈ Net, ∃ α ∈ A_ge b, (hammingDist ω α : ℝ) < t := by
    intro b hb
    have hnot : ω ∉ BadHi b := fun hmem ↦
      hω (mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨b, hb, hmem⟩)))
    simp only [BadHi, mem_filter, mem_univ, true_and] at hnot
    push Not at hnot; exact hnot
  have hω_freq : ∀ i : Fin m, |coordFreq i ω - (M : ℝ) / (m : ℝ)| < t := by
    intro i
    have hnot : ω ∉ BadFreq i := fun hmem ↦
      hω (mem_union_right _ (mem_biUnion.2 ⟨i, mem_univ _, hmem⟩))
    simp only [BadFreq, mem_filter, mem_univ, true_and] at hnot
    exact not_le.1 hnot
  have hNet_close : ∀ b ∈ Net, |symNorm ν p ω b - med b| ≤ 1 / (4 * (m : ℝ)) := by
    intro b hb
    have hb1 : ‖b‖ = 1 := hNet_norm b hb
    have hrat : t / (M : ℝ) = K / Real.sqrt (M : ℝ) := by
      dsimp only [t]
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hM_rpos.le
      have hs0 : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.2 hM_rpos).ne'
      field_simp [hM_rpos.ne', hs0]
      linarith
    rw [abs_le]; constructor
    · obtain ⟨α, hα, hdist⟩ := hω_hi b hb
      have hα_ge : med b ≤ symNorm ν p α b := (mem_filter.1 hα).2
      have hlip := symNorm_sub_ω_le ν hp hpow hM hm ω α b
      rw [hb1, mul_one] at hlip
      have hpow_le : ((hammingDist ω α : ℝ) / (M : ℝ)) ^ (1 / p) ≤
          (K / Real.sqrt (M : ℝ)) ^ (1 / p) := by
        rw [← hrat]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hdist.le hM_rpos.le) (by positivity)
      have hbound : |symNorm ν p ω b - symNorm ν p α b| ≤ 1 / (4 * (m : ℝ)) := by
        calc |symNorm ν p ω b - symNorm ν p α b|
            ≤ 8 * (m : ℝ) ^ (1 / p) * ((hammingDist ω α : ℝ) / (M : ℝ)) ^ (1 / p) := hlip
          _ ≤ 8 * (m : ℝ) ^ (1 / p) * (K / Real.sqrt (M : ℝ)) ^ (1 / p) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ 1 / (4 * (m : ℝ)) := hstep_ham.le
      linarith [(abs_le.1 hbound).1]
    · obtain ⟨α, hα, hdist⟩ := hω_lo b hb
      have hα_le : symNorm ν p α b ≤ med b := (mem_filter.1 hα).2
      have hlip := symNorm_sub_ω_le ν hp hpow hM hm ω α b
      rw [hb1, mul_one] at hlip
      have hpow_le : ((hammingDist ω α : ℝ) / (M : ℝ)) ^ (1 / p) ≤
          (K / Real.sqrt (M : ℝ)) ^ (1 / p) := by
        rw [← hrat]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_right hdist.le hM_rpos.le) (by positivity)
      have hbound : |symNorm ν p ω b - symNorm ν p α b| ≤ 1 / (4 * (m : ℝ)) := by
        calc |symNorm ν p ω b - symNorm ν p α b|
            ≤ 8 * (m : ℝ) ^ (1 / p) * ((hammingDist ω α : ℝ) / (M : ℝ)) ^ (1 / p) := hlip
          _ ≤ 8 * (m : ℝ) ^ (1 / p) * (K / Real.sqrt (M : ℝ)) ^ (1 / p) :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ ≤ 1 / (4 * (m : ℝ)) := hstep_ham.le
      linarith [(abs_le.1 hbound).2]
  have hmed_perm : ∀ (b : Fin m → 𝕜) (τ : Equiv.Perm (Fin m)), med (b ∘ τ) = med b := by
    intro b τ
    let e : (Fin M → Fin m) ≃ (Fin M → Fin m) :=
      { toFun := fun α ↦ τ ∘ α
        invFun := fun α ↦ τ.symm ∘ α
        left_inv := fun α ↦ by ext r; simp
        right_inv := fun α ↦ by ext r; simp }
    have hcomp : (fun α : Fin M → Fin m ↦ symNorm ν p α (b ∘ τ)) =
        (fun α : Fin M → Fin m ↦ symNorm ν p α b) ∘ e := by
      ext α; dsimp only [Function.comp_apply, symNorm]; rw [symBlock_comp]; rfl
    dsimp only [med]
    rw [hcomp]
    exact lowerMedian_comp_equiv _ e
  refine ⟨M, ω, hM, fun a τ ↦ ?_, fun i ↦ (hω_freq i).trans hstep_freq⟩
  by_cases ha0 : a = 0
  · subst ha0
    have h0 : (0 : Fin m → 𝕜) ∘ τ = 0 := rfl
    simp [h0, symNorm, symBlock_zero, ν.map_zero]
  · have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
    let u : Fin m → 𝕜 := ((‖a‖⁻¹ : ℝ) : 𝕜) • a
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hna), inv_mul_cancel₀ hna.ne']
    have hu_sph : u ∈ Metric.sphere (0 : Fin m → 𝕜) 1 := by simp [hu_norm]
    have hcov := hNet₀_cov hu_sph
    simp only [Set.mem_iUnion, exists_prop] at hcov
    obtain ⟨b, hb₀, hdist_ub⟩ := hcov
    have hb : b ∈ Net := hNet₀_sub_Net (hNet₀_fin.mem_toFinset.2 hb₀)
    have hub_lt : ‖u - b‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hdist_ub
    have hub_τ : ‖u ∘ τ - b ∘ τ‖ < η := by
      have heq : u ∘ τ - b ∘ τ = (u - b) ∘ τ := rfl
      rw [heq, hnorm_comp]; exact hub_lt
    have h1 := symNorm_sub_vec_le ν hp hpow hM hm ω (u ∘ τ) (b ∘ τ)
    have h2 : |symNorm ν p ω (b ∘ τ) - symNorm ν p ω b| ≤ 1 / (2 * (m : ℝ)) := by
      have hA := hNet_close (b ∘ τ) (hNet_perm b hb τ)
      rw [hmed_perm b τ] at hA
      have hB := hNet_close b hb
      have htri := abs_sub_le (symNorm ν p ω (b ∘ τ)) (med b) (symNorm ν p ω b)
      rw [abs_sub_comm (med b)] at htri
      have hadd : (1 : ℝ) / (4 * (m : ℝ)) + 1 / (4 * (m : ℝ)) = 1 / (2 * (m : ℝ)) := by ring
      linarith
    have h3 := symNorm_sub_vec_le ν hp hpow hM hm ω b u
    rw [norm_sub_rev] at h3
    have hu_err : |symNorm ν p ω (u ∘ τ) - symNorm ν p ω u| ≤ 1 / (m : ℝ) := by
      have htri1 := abs_sub_le (symNorm ν p ω (u ∘ τ)) (symNorm ν p ω (b ∘ τ)) (symNorm ν p ω u)
      have htri2 := abs_sub_le (symNorm ν p ω (b ∘ τ)) (symNorm ν p ω b) (symNorm ν p ω u)
      have h4mη : 4 * (m : ℝ) * η = 1 / (16 * (m : ℝ)) := by
        dsimp only [η]; field_simp [hm_pos.ne']; ring
      have h1' : |symNorm ν p ω (u ∘ τ) - symNorm ν p ω (b ∘ τ)| ≤ 1 / (16 * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hub_τ.le (by positivity : 0 ≤ 4 * (m : ℝ))
        linarith
      have h3' : |symNorm ν p ω b - symNorm ν p ω u| ≤ 1 / (16 * (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hub_lt.le (by positivity : 0 ≤ 4 * (m : ℝ))
        linarith
      have hsum : 1 / (16 * (m : ℝ)) + 1 / (2 * (m : ℝ)) + 1 / (16 * (m : ℝ)) ≤ 1 / (m : ℝ) := by
        have : 1 / (16 * (m : ℝ)) + 1 / (2 * (m : ℝ)) + 1 / (16 * (m : ℝ)) = 5 / (8 * (m : ℝ)) := by
          field_simp [hm_pos.ne']; ring
        rw [this]
        exact (div_le_div_iff₀ (by positivity) hm_pos).2 (by nlinarith)
      linarith
    have hscale : ∀ v : Fin m → 𝕜, symNorm ν p ω (((‖a‖⁻¹ : ℝ) : 𝕜) • v) =
        ‖a‖⁻¹ * symNorm ν p ω v := fun v ↦ by
      dsimp only [symNorm]
      rw [symBlock_smul, ν.smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hna), mul_div_assoc]
    have huτ : u ∘ τ = ((‖a‖⁻¹ : ℝ) : 𝕜) • (a ∘ τ) := rfl
    rw [huτ, hscale (a ∘ τ), hscale a, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hna)] at hu_err
    have hmul := mul_le_mul_of_nonneg_left hu_err hna.le
    rw [← mul_assoc, mul_inv_cancel₀ hna.ne', one_mul] at hmul
    simpa [div_eq_mul_inv] using hmul

end Symmetrization

/-! ### Section 4: Ultrafilter limit and Link 5 (`exists_symmetric_power_spreadingNorm`) -/

section UltrafilterSymmetrization

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Extending an injection `f : ℕ → ℕ` on `a.support` to a permutation `τ : Equiv.Perm (Fin m)`
when both `a.support` and `a.support.image f` lie inside `range m`. -/
private lemma exists_perm_fin_mapDomain_eq {m : ℕ} (a : ℕ →₀ 𝕜) {f : ℕ → ℕ}
    (hf : Function.Injective f)
    (ha : a.support ⊆ range m) (hfa : a.support.image f ⊆ range m) :
    ∃ τ : Equiv.Perm (Fin m),
      (fun j : Fin m ↦ (a.mapDomain f) j.val) = (fun i : Fin m ↦ a i.val) ∘ τ.symm := by
  classical
  let A : Finset (Fin m) := univ.filter fun i : Fin m ↦ i.val ∈ a.support
  let g : Fin m → Fin m := fun i ↦
    if h : i ∈ A then
      ⟨f i.val, mem_range.1 (hfa (mem_image_of_mem f (mem_filter.1 h).2))⟩
    else i
  let B : Finset (Fin m) := A.image g
  have hg_inj : Set.InjOn g A := by
    intro i₁ hi₁ i₂ hi₂ heq
    have h1 : i₁ ∈ A := hi₁
    have h2 : i₂ ∈ A := hi₂
    dsimp only [g] at heq
    simp only [h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
    exact Fin.ext (hf heq)
  have hcardAB : A.card = B.card := (card_image_of_injOn hg_inj).symm
  let eAB : {x : Fin m // x ∈ A} ≃ {y : Fin m // y ∈ B} :=
    Equiv.ofBijective (fun x ↦ ⟨g x.val, mem_image_of_mem g x.property⟩)
      ⟨fun x₁ x₂ h ↦ Subtype.ext (hg_inj x₁.property x₂.property (congrArg Subtype.val h)),
       fun y ↦ by
         obtain ⟨x, hx, hgx⟩ := mem_image.1 y.property
         exact ⟨⟨x, hx⟩, Subtype.ext hgx⟩⟩
  let eCompl : {x : Fin m // x ∉ A} ≃ {y : Fin m // y ∉ B} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
        Fintype.card_coe, Fintype.card_coe, hcardAB])
  let τ : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ A)).symm.trans ((Equiv.sumCongr eAB eCompl).trans (Equiv.sumCompl (· ∈ B)))
  have hτ_on_A : ∀ i ∈ A, (τ i).val = f i.val := by
    intro i hi
    have hval : τ i = (eAB ⟨i, hi⟩).val := by
      change (Equiv.sumCompl (· ∈ B))
        ((Equiv.sumCongr eAB eCompl) ((Equiv.sumCompl (· ∈ A)).symm i)) = _
      simp [Equiv.sumCompl_symm_apply_of_pos hi]
    rw [hval]
    change (g i).val = f i.val
    simp only [g, hi, ↓reduceDIte]
  have hτ_mem_B : ∀ j : Fin m, τ.symm j ∈ A ↔ j ∈ B := by
    intro j
    constructor
    · intro hA
      have hval : τ (τ.symm j) = (eAB ⟨τ.symm j, hA⟩).val := by
        change (Equiv.sumCompl (· ∈ B))
          ((Equiv.sumCongr eAB eCompl) ((Equiv.sumCompl (· ∈ A)).symm (τ.symm j))) = _
        simp [Equiv.sumCompl_symm_apply_of_pos hA]
      rw [Equiv.apply_symm_apply] at hval
      rw [hval]; exact (eAB ⟨τ.symm j, hA⟩).property
    · intro hB
      have hval : τ.symm j = (eAB.symm ⟨j, hB⟩).val := by
        change (Equiv.sumCompl (· ∈ A))
          ((Equiv.sumCongr eAB.symm eCompl.symm) ((Equiv.sumCompl (· ∈ B)).symm j)) = _
        simp [Equiv.sumCompl_symm_apply_of_pos hB]
      rw [hval]; exact (eAB.symm ⟨j, hB⟩).property
  refine ⟨τ, funext fun j ↦ ?_⟩
  dsimp only [Function.comp_apply]
  by_cases hjB : j ∈ B
  · have hiA : τ.symm j ∈ A := (hτ_mem_B j).2 hjB
    have hfj : f (τ.symm j).val = j.val := by
      have h := hτ_on_A (τ.symm j) hiA
      simpa using h.symm
    rw [← hfj, Finsupp.mapDomain_apply_of_injective hf]
  · have hi_notA : τ.symm j ∉ A := fun h ↦ hjB ((hτ_mem_B j).1 h)
    have ha0 : a (τ.symm j).val = 0 := by
      by_contra hne
      exact hi_notA (mem_filter.2 ⟨mem_univ _, Finsupp.mem_support_iff.2 hne⟩)
    have hmap0 : (a.mapDomain f) j.val = 0 := by
      by_contra hne
      have hmem : j.val ∈ (a.mapDomain f).support := Finsupp.mem_support_iff.2 hne
      have hsub := Finsupp.mapDomain_support hmem
      obtain ⟨k, hk, hfk⟩ := mem_image.1 hsub
      have hkm : k < m := mem_range.1 (ha hk)
      have hkA : ⟨k, hkm⟩ ∈ A := mem_filter.2 ⟨mem_univ _, hk⟩
      have hgk : g ⟨k, hkm⟩ = j := by
        apply Fin.ext
        simp only [g, hkA, ↓reduceDIte]
        exact hfk
      exact hjB (hgk ▸ mem_image_of_mem g hkA)
    rw [hmap0, ha0]

private def restrFin (m : ℕ) (a : ℕ →₀ 𝕜) : Fin (m + 1) → 𝕜 := fun i ↦ a i.val

private lemma symNorm_restrFin_le (ν : SpreadingNorm 𝕜) {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {m M : ℕ} (hM : 0 < M) (ω : Fin M → Fin (m + 1))
    (hfreq : ∀ i : Fin (m + 1), |coordFreq i ω - (M : ℝ) / ((m + 1 : ℕ) : ℝ)| <
      (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)))
    (a : ℕ →₀ 𝕜) :
    symNorm ν p ω (restrFin m a) ≤ 2 * ∑ i ∈ a.support, ‖a i‖ := by
  classical
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 / p := by positivity
  have h1p_le1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp hp_pos.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 hM
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos m)
  have hrat_pos : 0 < (M : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hM_pos hm_pos
  have hden_pos : 0 < ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) :=
    Real.rpow_pos_of_pos hrat_pos _
  have hdecomp : symBlock ω (restrFin m a) =
      ∑ i : Fin (m + 1), a i.val • indicatorVec 𝕜
        ((univ.filter fun r : Fin M ↦ ω r = i).image Fin.val) := by
    ext k
    rw [symBlock_apply, sum_apply]
    simp only [smul_apply, indicatorVec_apply, smul_eq_mul]
    split_ifs with hk
    · rw [Finset.sum_eq_single (ω ⟨k, hk⟩)]
      · have hmem : k ∈ (univ.filter fun r : Fin M ↦ ω r = ω ⟨k, hk⟩).image Fin.val :=
          mem_image.2 ⟨⟨k, hk⟩, mem_filter.2 ⟨mem_univ _, rfl⟩, rfl⟩
        simp [hmem, restrFin]
      · intro i _ hi
        have hnot : k ∉ (univ.filter fun r : Fin M ↦ ω r = i).image Fin.val := by
          intro hmem
          obtain ⟨r, hr, hrk⟩ := mem_image.1 hmem
          have hreq : r = ⟨k, hk⟩ := Fin.ext hrk
          exact hi (hreq ▸ (mem_filter.1 hr).2).symm
        simp [hnot]
      · intro h; exact absurd (mem_univ _) h
    · symm
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : k ∉ (univ.filter fun r : Fin M ↦ ω r = i).image Fin.val := by
        intro hmem; obtain ⟨r, _, hrk⟩ := mem_image.1 hmem; omega
      simp [hnot]
  have htri : ν (symBlock ω (restrFin m a)) ≤
      ∑ i : Fin (m + 1), ‖a i.val‖ * (coordFreq i ω) ^ (1 / p) := by
    rw [hdecomp]
    refine (ν.sum_le _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [ν.smul, hpow, card_image_of_injective _ Fin.val_injective]
    rfl
  have hfreq_le : ∀ i : Fin (m + 1),
      (coordFreq i ω) ^ (1 / p) ≤ 2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) := by
    intro i
    have hfi := (abs_lt.1 (hfreq i)).2
    have h14 : 1 / (4 * ((m + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      linarith
    have hle2 : coordFreq i ω ≤ 2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) := by nlinarith
    have h2p : (2 : ℝ) ^ (1 / p) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / p) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h1p_le1
        _ = 2 := Real.rpow_one _
    calc (coordFreq i ω) ^ (1 / p)
        ≤ (2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (1 / p) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle2 h1p_pos.le
      _ = (2 : ℝ) ^ (1 / p) * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) :=
          Real.mul_rpow (by norm_num) hrat_pos.le
      _ ≤ 2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) :=
          mul_le_mul_of_nonneg_right h2p hden_pos.le
  have hsum_fin : ∑ i : Fin (m + 1), ‖a i.val‖ ≤ ∑ k ∈ a.support, ‖a k‖ := by
    calc ∑ i : Fin (m + 1), ‖a i.val‖
        = ∑ k ∈ range (m + 1), ‖a k‖ := Fin.sum_univ_eq_sum_range (fun k ↦ ‖a k‖) (m + 1)
      _ = ∑ k ∈ range (m + 1) ∩ a.support, ‖a k‖ := by
          symm
          refine sum_subset inter_subset_left fun k hk hnot ↦ ?_
          have hnot_s : k ∉ a.support := fun hs ↦ hnot (mem_inter.2 ⟨hk, hs⟩)
          simp [Finsupp.notMem_support_iff.1 hnot_s]
      _ ≤ ∑ k ∈ a.support, ‖a k‖ :=
          sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ ↦ norm_nonneg _
  dsimp only [symNorm]
  rw [div_le_iff₀ hden_pos]
  calc ν (symBlock ω (restrFin m a))
      ≤ ∑ i : Fin (m + 1), ‖a i.val‖ * (2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p)) :=
        htri.trans (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hfreq_le i) (norm_nonneg _))
    _ = (∑ i : Fin (m + 1), ‖a i.val‖) * (2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p)) := by
        rw [← Finset.sum_mul]
    _ ≤ (∑ k ∈ a.support, ‖a k‖) * (2 * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p)) :=
        mul_le_mul_of_nonneg_right hsum_fin (by positivity)
    _ = 2 * (∑ k ∈ a.support, ‖a k‖) * ((M : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p) := by ring

private lemma sym_limit_ind (ν : SpreadingNorm 𝕜) {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    (Ms : ℕ → ℕ) (ωs : ∀ m : ℕ, Fin (Ms m) → Fin (m + 1))
    (hMs_pos : ∀ m, 0 < Ms m)
    (hω_freq : ∀ (m : ℕ) (i : Fin (m + 1)),
      |coordFreq i (ωs m) - (Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)| <
        (1 / (4 * ((m + 1 : ℕ) : ℝ))) * ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)))
    (𝒰 : Ultrafilter ℕ) (h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop)
    {L : (ℕ →₀ 𝕜) → ℝ}
    (hL_tendsto : ∀ a, Tendsto (fun m ↦ symNorm ν p (ωs m) (restrFin m a)) (𝒰 : Filter ℕ) (𝓝 (L a)))
    (S : Finset ℕ) :
    L (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p) := by
  classical
  have h1p_pos : 0 < 1 / p := by positivity
  rcases Nat.eq_zero_or_pos S.card with h0 | hSc_pos
  · have hSe : S = ∅ := card_eq_zero.1 h0
    subst hSe
    have hzero : indicatorVec 𝕜 ∅ = 0 := by ext k; simp [indicatorVec_apply]
    rw [hzero, card_empty, Nat.cast_zero, Real.zero_rpow h1p_pos.ne']
    refine tendsto_nhds_unique (hL_tendsto 0) ?_
    have hF0 : (fun m ↦ symNorm ν p (ωs m) (restrFin m 0)) = fun _ ↦ 0 := funext fun m ↦ by
      dsimp only [symNorm]
      have hr0 : restrFin m (0 : ℕ →₀ 𝕜) = 0 := rfl
      rw [hr0, symBlock_zero, ν.map_zero, zero_div]
    rw [hF0]; exact tendsto_const_nhds
  · let m₀ : ℕ := S.sup id + 1
    have hratio_tend : Tendsto
        (fun m ↦ ((univ.filter fun r : Fin (Ms m) ↦ (ωs m r).val ∈ S).card : ℝ) /
          ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ))) (𝒰 : Filter ℕ) (𝓝 (S.card : ℝ)) := by
      refine Tendsto.mono_left ?_ h𝒰_le
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt ((S.card : ℝ) / (4 * ε))
      refine ⟨max m₀ N, fun m hm ↦ ?_⟩
      have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
      have hm_N : N ≤ m := le_trans (le_max_right _ _) hm
      have hS_lt : ∀ k ∈ S, k < m + 1 := fun k hk ↦ by
        have hle : k ≤ S.sup id := Finset.le_sup (f := id) hk
        dsimp only [m₀] at hm_m0; omega
      let S_fin : Finset (Fin (m + 1)) := univ.filter fun i : Fin (m + 1) ↦ i.val ∈ S
      have hSfin_card : S_fin.card = S.card := by
        refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
        · intro i hi; exact (mem_filter.1 hi).2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk; exact ⟨⟨k, hS_lt k hk⟩, mem_filter.2 ⟨mem_univ _, hk⟩, rfl⟩
      have hpart : (univ.filter fun r : Fin (Ms m) ↦ (ωs m r).val ∈ S) =
          S_fin.biUnion fun i ↦ univ.filter fun r : Fin (Ms m) ↦ ωs m r = i := by
        ext r; simp [S_fin]
      have hdisj : Set.PairwiseDisjoint (S_fin : Set (Fin (m + 1)))
          (fun i ↦ univ.filter fun r : Fin (Ms m) ↦ ωs m r = i) := by
        intro i₁ _ i₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr₁ hr₂
        simp only [mem_filter] at hr₁ hr₂
        exact hne (hr₁.2.symm.trans hr₂.2)
      have hcard_sum : ((univ.filter fun r : Fin (Ms m) ↦ (ωs m r).val ∈ S).card : ℝ) =
          ∑ i ∈ S_fin, coordFreq i (ωs m) := by
        rw [hpart, card_biUnion hdisj, Nat.cast_sum]; rfl
      have hrat_pos : 0 < (Ms m : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.2 (hMs_pos m)) (Nat.cast_pos.2 (Nat.succ_pos m))
      rw [Real.dist_eq, hcard_sum]
      have hdiff : (∑ i ∈ S_fin, coordFreq i (ωs m)) / ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)) -
          (S.card : ℝ) =
          ∑ i ∈ S_fin, ((coordFreq i (ωs m) - (Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)) /
            ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
        rw [Finset.sum_div, ← hSfin_card]
        have h1 : (S_fin.card : ℝ) = ∑ _i ∈ S_fin, (1 : ℝ) := by simp
        rw [h1, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sub_div, div_self hrat_pos.ne']
      rw [hdiff]
      calc |∑ i ∈ S_fin, ((coordFreq i (ωs m) - (Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)) /
            ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)))|
          ≤ ∑ i ∈ S_fin, |(coordFreq i (ωs m) - (Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)) /
              ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ))| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ S_fin, (1 / (4 * ((m + 1 : ℕ) : ℝ))) := by
            refine sum_le_sum fun i _ ↦ ?_
            rw [abs_div, abs_of_pos hrat_pos, div_le_iff₀ hrat_pos]
            exact (hω_freq m i).le
        _ = (S.card : ℝ) / (4 * ((m + 1 : ℕ) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul, hSfin_card]; ring
        _ < ε := by
            have hN_le : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm_N
            have h1 : (S.card : ℝ) / (4 * ε) < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
            rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * ε)).1 h1
            linarith
    have hF_ind : ∀ m, symNorm ν p (ωs m) (restrFin m (indicatorVec 𝕜 S)) =
        (((univ.filter fun r : Fin (Ms m) ↦ (ωs m r).val ∈ S).card : ℝ) /
          ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (1 / p) := by
      intro m
      have hvec : symBlock (ωs m) (restrFin m (indicatorVec 𝕜 S)) =
          indicatorVec 𝕜 ((univ.filter fun r : Fin (Ms m) ↦ (ωs m r).val ∈ S).image Fin.val) := by
        ext k
        rw [symBlock_apply, indicatorVec_apply]
        split_ifs with hk hmem hmem
        · simp only [restrFin, indicatorVec_apply]
          obtain ⟨r, hr, hrk⟩ := mem_image.1 hmem
          have hreq : r = ⟨k, hk⟩ := Fin.ext hrk
          simp [hreq ▸ (mem_filter.1 hr).2]
        · simp only [restrFin, indicatorVec_apply]
          have hnot : (ωs m ⟨k, hk⟩).val ∉ S := fun hin ↦
            hmem (mem_image.2 ⟨⟨k, hk⟩, mem_filter.2 ⟨mem_univ _, hin⟩, rfl⟩)
          simp [hnot]
        · exfalso; obtain ⟨r, _, hrk⟩ := mem_image.1 hmem; omega
        · rfl
      have hrat_pos : 0 < (Ms m : ℝ) / ((m + 1 : ℕ) : ℝ) :=
        div_pos (Nat.cast_pos.2 (hMs_pos m)) (Nat.cast_pos.2 (Nat.succ_pos m))
      dsimp only [symNorm]
      rw [hvec, hpow, card_image_of_injective _ Fin.val_injective,
        Real.div_rpow (Nat.cast_nonneg _) hrat_pos.le]
    refine tendsto_nhds_unique (hL_tendsto (indicatorVec 𝕜 S)) ?_
    have hcont := (Real.continuousAt_rpow_const (S.card : ℝ) (1 / p)
      (Or.inl (Nat.cast_pos.2 hSc_pos).ne')).tendsto
    have hcomp := hcont.comp hratio_tend
    simpa only [Function.comp_def, ← hF_ind] using hcomp

private lemma sym_limit_inj (ν : SpreadingNorm 𝕜) {p : ℝ}
    (Ms : ℕ → ℕ) (ωs : ∀ m : ℕ, Fin (Ms m) → Fin (m + 1))
    (hω_sym : ∀ (m : ℕ) (a : Fin (m + 1) → 𝕜) (τ : Equiv.Perm (Fin (m + 1))),
      |symNorm ν p (ωs m) (a ∘ τ) - symNorm ν p (ωs m) a| ≤ ‖a‖ / ((m + 1 : ℕ) : ℝ))
    (𝒰 : Ultrafilter ℕ) (h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop)
    {L : (ℕ →₀ 𝕜) → ℝ}
    (hL_tendsto : ∀ a, Tendsto (fun m ↦ symNorm ν p (ωs m) (restrFin m a)) (𝒰 : Filter ℕ) (𝓝 (L a)))
    {f : ℕ → ℕ} (hf : Function.Injective f) (a : ℕ →₀ 𝕜) :
    L (a.mapDomain f) = L a := by
  classical
  have hdiff_tend : Tendsto
      (fun m ↦ symNorm ν p (ωs m) (restrFin m (a.mapDomain f)) -
        symNorm ν p (ωs m) (restrFin m a)) (𝒰 : Filter ℕ) (𝓝 0) := by
    refine Tendsto.mono_left ?_ h𝒰_le
    rw [Metric.tendsto_atTop]
    intro ε hε
    let B : ℝ := ∑ k ∈ a.support, ‖a k‖
    have hB_nn : 0 ≤ B := sum_nonneg fun _ _ ↦ norm_nonneg _
    let m₀ : ℕ := max (a.support.sup id) ((a.support.image f).sup id) + 1
    obtain ⟨N, hN⟩ := exists_nat_gt (B / ε)
    refine ⟨max m₀ N, fun m hm ↦ ?_⟩
    have hm_m0 : m₀ ≤ m := le_trans (le_max_left _ _) hm
    have hm_N : N ≤ m := le_trans (le_max_right _ _) hm
    have ha_sub : a.support ⊆ range (m + 1) := fun k hk ↦ by
      have h1 : k ≤ a.support.sup id := Finset.le_sup (f := id) hk
      have h2 : k ≤ max (a.support.sup id) ((a.support.image f).sup id) :=
        le_trans h1 (le_max_left _ _)
      exact mem_range.2 (by dsimp only [m₀] at hm_m0; omega)
    have hfa_sub : a.support.image f ⊆ range (m + 1) := fun k hk ↦ by
      have h1 : k ≤ (a.support.image f).sup id := Finset.le_sup (f := id) hk
      have h2 : k ≤ max (a.support.sup id) ((a.support.image f).sup id) :=
        le_trans h1 (le_max_right _ _)
      exact mem_range.2 (by dsimp only [m₀] at hm_m0; omega)
    obtain ⟨τ, hτ⟩ := exists_perm_fin_mapDomain_eq a hf ha_sub hfa_sub
    have hnorm_le : ‖restrFin m a‖ ≤ B := by
      rw [pi_norm_le_iff_of_nonneg hB_nn]
      intro i
      dsimp only [restrFin, B]
      by_cases hi : i.val ∈ a.support
      · exact single_le_sum (fun _ _ ↦ norm_nonneg _) hi
      · rw [Finsupp.notMem_support_iff.1 hi, norm_zero]; exact hB_nn
    rw [Real.dist_eq, sub_zero]
    have h1 : |symNorm ν p (ωs m) (restrFin m (a.mapDomain f)) -
        symNorm ν p (ωs m) (restrFin m a)| ≤ ‖restrFin m a‖ / ((m + 1 : ℕ) : ℝ) := by
      have hτ' : restrFin m (a.mapDomain f) = restrFin m a ∘ τ.symm := hτ
      rw [hτ']
      exact hω_sym m (restrFin m a) τ.symm
    have h2 : B / ((m + 1 : ℕ) : ℝ) < ε := by
      have hN_le : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.2 hm_N
      have hgt : B / ε < ((m + 1 : ℕ) : ℝ) := by push_cast; linarith
      rw [div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hε).1 hgt
      linarith
    exact lt_of_le_of_lt (h1.trans (div_le_div_of_nonneg_right hnorm_le (by positivity))) h2
  have hsub := tendsto_nhds_unique ((hL_tendsto (a.mapDomain f)).sub (hL_tendsto a)) hdiff_tend
  linarith

private lemma sym_limit_finRepIn {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ν ν_sym : SpreadingNorm 𝕜) (hFR : ν.FinRepIn X) {p : ℝ}
    (Ms : ℕ → ℕ) (ωs : ∀ m : ℕ, Fin (Ms m) → Fin (m + 1))
    (hMs_pos : ∀ m, 0 < Ms m)
    (hF_le : ∀ m a, symNorm ν p (ωs m) (restrFin m a) ≤ 2 * ∑ i ∈ a.support, ‖a i‖)
    (𝒰 : Ultrafilter ℕ) (h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop)
    (hL_tendsto : ∀ a, Tendsto (fun m ↦ symNorm ν p (ωs m) (restrFin m a))
      (𝒰 : Filter ℕ) (𝓝 (ν_sym a))) :
    ν_sym.FinRepIn X := by
  classical
  intro n ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨Fin.elim0, fun a ↦ by
      have ha : finToFinsupp a = 0 := by ext k; simp [finToFinsupp_apply]
      simp [ha, SpreadingNorm.map_zero]⟩
  set ε' : ℝ := min ε 1
  have hε'0 : 0 < ε' := lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le : ε' ≤ ε := min_le_left _ _
  set η : ℝ := ε' / (36 * (n : ℝ))
  have hη : 0 < η := by positivity
  have hS_comp : IsCompact (Metric.sphere (0 : Fin n → 𝕜) 1) :=
    @isCompact_sphere _ _ (FiniteDimensional.proper_rclike 𝕜 (Fin n → 𝕜)) 0 1
  obtain ⟨NetS, _, hNet_fin, hNet_cov⟩ :=
    hS_comp.elim_finite_subcover_image (b := Metric.sphere (0 : Fin n → 𝕜) 1)
      (c := fun y ↦ Metric.ball y η) (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hη))
  let F : ℕ → (ℕ →₀ 𝕜) → ℝ := fun m a ↦ symNorm ν p (ωs m) (restrFin m a)
  have hmem_b (b : Fin n → 𝕜) :
      {m : ℕ | |F m (finToFinsupp b) - ν_sym (finToFinsupp b)| < ε' / 12} ∈ (𝒰 : Filter ℕ) :=
    Metric.tendsto_nhds.1 (hL_tendsto (finToFinsupp b)) (ε' / 12) (by positivity)
  have hall : {m : ℕ | n ≤ m + 1 ∧ ∀ b ∈ NetS,
      |F m (finToFinsupp b) - ν_sym (finToFinsupp b)| < ε' / 12} ∈ (𝒰 : Filter ℕ) := by
    have hge : {m : ℕ | n ≤ m + 1} ∈ (𝒰 : Filter ℕ) :=
      h𝒰_le (Filter.mem_atTop_sets.2 ⟨n, fun m hm ↦ Nat.le_succ_of_le hm⟩)
    have hfin : {m : ℕ | ∀ b ∈ NetS,
        |F m (finToFinsupp b) - ν_sym (finToFinsupp b)| < ε' / 12} ∈ (𝒰 : Filter ℕ) := by
      have hEq : {m : ℕ | ∀ b ∈ NetS,
          |F m (finToFinsupp b) - ν_sym (finToFinsupp b)| < ε' / 12} =
          ⋂ b ∈ NetS, {m : ℕ | |F m (finToFinsupp b) - ν_sym (finToFinsupp b)| < ε' / 12} := by
        ext m; simp
      rw [hEq]
      exact (Filter.biInter_mem hNet_fin).2 fun b _ ↦ hmem_b b
    exact Filter.inter_mem hge hfin
  obtain ⟨m, _hm_ge, hm_net⟩ := Filter.nonempty_of_mem hall
  have hF_approx : ∀ a : Fin n → 𝕜,
      |F m (finToFinsupp a) - ν_sym (finToFinsupp a)| ≤ (ε' / 4) * ν_sym (finToFinsupp a) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have h0 : finToFinsupp (0 : Fin n → 𝕜) = 0 := finToFinsupp_zero n
      rw [h0, ν_sym.map_zero, mul_zero]
      have hF0 : F m 0 = 0 := by
        dsimp only [F, symNorm]
        have hr0 : restrFin m (0 : ℕ →₀ 𝕜) = 0 := rfl
        rw [hr0, symBlock_zero, ν.map_zero, zero_div]
      rw [hF0]; simp
    · have hna : 0 < ‖a‖ := norm_pos_iff.2 ha0
      let u : Fin n → 𝕜 := ((‖a‖⁻¹ : ℝ) : 𝕜) • a
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hna), inv_mul_cancel₀ hna.ne']
      have hu_sph : u ∈ Metric.sphere (0 : Fin n → 𝕜) 1 := by simp [hu_norm]
      have hcov := hNet_cov hu_sph
      simp only [Set.mem_iUnion, exists_prop] at hcov
      obtain ⟨b, hbNet, hub_ball⟩ := hcov
      have hub : ‖u - b‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hub_ball
      have hsum_ub : ∑ k ∈ (finToFinsupp (u - b)).support, ‖finToFinsupp (u - b) k‖ ≤
          (n : ℝ) * ‖u - b‖ := by
        calc ∑ k ∈ (finToFinsupp (u - b)).support, ‖finToFinsupp (u - b) k‖
            ≤ ∑ k ∈ range n, ‖finToFinsupp (u - b) k‖ :=
              sum_le_sum_of_subset_of_nonneg (finToFinsupp_support_subset _)
                fun _ _ _ ↦ norm_nonneg _
          _ = ∑ i : Fin n, ‖(u - b) i‖ := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine sum_congr rfl fun i _ ↦ ?_
              simp [finToFinsupp_apply, i.isLt]
          _ ≤ ∑ _i : Fin n, ‖u - b‖ := sum_le_sum fun i _ ↦ norm_le_pi_norm (u - b) i
          _ = (n : ℝ) * ‖u - b‖ := by simp
      have hlip_ν : |ν_sym (finToFinsupp u) - ν_sym (finToFinsupp b)| ≤ (n : ℝ) * η := by
        calc |ν_sym (finToFinsupp u) - ν_sym (finToFinsupp b)|
            ≤ ν_sym (finToFinsupp u - finToFinsupp b) := ν_sym.abs_sub_le _ _
          _ = ν_sym (finToFinsupp (u - b)) := by rw [finToFinsupp_sub]
          _ ≤ ∑ k ∈ (finToFinsupp (u - b)).support, ‖finToFinsupp (u - b) k‖ :=
              ν_sym.le_sum_norm _
          _ ≤ (n : ℝ) * ‖u - b‖ := hsum_ub
          _ ≤ (n : ℝ) * η := mul_le_mul_of_nonneg_left hub.le (Nat.cast_nonneg n)
      have hlip_F : |F m (finToFinsupp u) - F m (finToFinsupp b)| ≤ 2 * (n : ℝ) * η := by
        have htri : |F m (finToFinsupp u) - F m (finToFinsupp b)| ≤
            F m (finToFinsupp (u - b)) := by
          dsimp only [F, symNorm]
          have hsub : symBlock (ωs m) (restrFin m (finToFinsupp u)) -
              symBlock (ωs m) (restrFin m (finToFinsupp b)) =
              symBlock (ωs m) (restrFin m (finToFinsupp (u - b))) := by
            rw [← symBlock_sub]; congr 1; ext i; simp [restrFin, finToFinsupp_sub]
          rw [← sub_div, abs_div, abs_of_pos (Real.rpow_pos_of_pos
            (div_pos (Nat.cast_pos.2 (hMs_pos m)) (Nat.cast_pos.2 (Nat.succ_pos m))) _)]
          exact div_le_div_of_nonneg_right ((ν.abs_sub_le _ _).trans (le_of_eq (by rw [hsub])))
            (by positivity)
        calc |F m (finToFinsupp u) - F m (finToFinsupp b)|
            ≤ F m (finToFinsupp (u - b)) := htri
          _ ≤ 2 * ∑ k ∈ (finToFinsupp (u - b)).support, ‖finToFinsupp (u - b) k‖ := hF_le m _
          _ ≤ 2 * ((n : ℝ) * ‖u - b‖) := mul_le_mul_of_nonneg_left hsum_ub (by norm_num)
          _ ≤ 2 * ((n : ℝ) * η) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub.le (Nat.cast_nonneg n))
                (by norm_num)
          _ = 2 * (n : ℝ) * η := by ring
      have hu_ge1 : 1 ≤ ν_sym (finToFinsupp u) := by
        obtain ⟨i, hi⟩ : ∃ i : Fin n, 1 ≤ ‖u i‖ := by
          by_contra hlt; push Not at hlt
          have hle : ‖u‖ < 1 := by rw [pi_norm_lt_iff one_pos]; exact hlt
          linarith
        have hle := ν_sym.norm_apply_le (finToFinsupp u) i.val
        simp only [finToFinsupp_apply, i.isLt, ↓reduceDIte] at hle
        exact hi.trans hle
      have h3nη : 3 * (n : ℝ) * η = ε' / 12 := by
        dsimp only [η]; field_simp [(Nat.cast_pos.2 hn).ne']; ring
      have hu_err : |F m (finToFinsupp u) - ν_sym (finToFinsupp u)| ≤
          (ε' / 4) * ν_sym (finToFinsupp u) := by
        have htri1 := abs_sub_le (F m (finToFinsupp u)) (F m (finToFinsupp b))
          (ν_sym (finToFinsupp u))
        have htri2 := abs_sub_le (F m (finToFinsupp b)) (ν_sym (finToFinsupp b))
          (ν_sym (finToFinsupp u))
        rw [abs_sub_comm (ν_sym (finToFinsupp b))] at htri2
        have hmb := (hm_net b hbNet).le
        have hle : |F m (finToFinsupp u) - ν_sym (finToFinsupp u)| ≤ ε' / 4 := by linarith
        nlinarith [hε'0]
      have hF_smul : F m (finToFinsupp u) = ‖a‖⁻¹ * F m (finToFinsupp a) := by
        dsimp only [F, symNorm, u]
        have hr : restrFin m (finToFinsupp (((‖a‖⁻¹ : ℝ) : 𝕜) • a)) =
            ((‖a‖⁻¹ : ℝ) : 𝕜) • restrFin m (finToFinsupp a) := by
          ext i; simp [restrFin, finToFinsupp_smul]
        rw [hr, symBlock_smul, ν.smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hna),
          mul_div_assoc]
      have hν_smul : ν_sym (finToFinsupp u) = ‖a‖⁻¹ * ν_sym (finToFinsupp a) := by
        dsimp only [u]
        rw [finToFinsupp_smul, ν_sym.smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hna)]
      rw [hF_smul, hν_smul, ← mul_sub, abs_mul, abs_of_pos (inv_pos.2 hna)] at hu_err
      have hmul := mul_le_mul_of_nonneg_left hu_err hna.le
      have hsimp1 : ‖a‖ * (‖a‖⁻¹ * |F m (finToFinsupp a) - ν_sym (finToFinsupp a)|) =
          |F m (finToFinsupp a) - ν_sym (finToFinsupp a)| := by
        rw [← mul_assoc, mul_inv_cancel₀ hna.ne', one_mul]
      have hsimp2 : ‖a‖ * (ε' / 4 * (‖a‖⁻¹ * ν_sym (finToFinsupp a))) =
          ε' / 4 * ν_sym (finToFinsupp a) := by
        rw [mul_left_comm (‖a‖), ← mul_assoc (‖a‖), mul_inv_cancel₀ hna.ne', one_mul]
      linarith
  set scale : ℝ := ((Ms m : ℝ) / ((m + 1 : ℕ) : ℝ)) ^ (1 / p)
  have hscale_pos : 0 < scale :=
    Real.rpow_pos_of_pos
      (div_pos (Nat.cast_pos.2 (hMs_pos m)) (Nat.cast_pos.2 (Nat.succ_pos m))) _
  obtain ⟨x, hx⟩ := hFR (Ms m) (show 0 < ε' / 4 by positivity)
  let y : Fin n → X := fun i ↦
    ((scale⁻¹ : ℝ) : 𝕜) • ∑ r ∈ univ.filter (fun r : Fin (Ms m) ↦ (ωs m r).val = i.val), x r
  refine ⟨y, fun a ↦ ?_⟩
  let c : Fin (Ms m) → 𝕜 := fun r ↦ ((scale⁻¹ : ℝ) : 𝕜) * (finToFinsupp a) (ωs m r).val
  have hsum_eq : ∑ i : Fin n, a i • y i = ∑ r : Fin (Ms m), c r • x r := by
    have hpart : ∀ r : Fin (Ms m),
        c r • x r = ∑ i : Fin n, if (ωs m r).val = i.val then
          (a i * ((scale⁻¹ : ℝ) : 𝕜)) • x r else 0 := by
      intro r
      by_cases hlt : (ωs m r).val < n
      · rw [Finset.sum_eq_single ⟨(ωs m r).val, hlt⟩]
        · simp [c, finToFinsupp_apply, hlt, mul_comm]
        · intro i _ hi
          have hne : (ωs m r).val ≠ i.val := fun h ↦ hi (Fin.ext h.symm)
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      · have h0 : c r = 0 := by simp [c, finToFinsupp_apply, hlt]
        rw [h0, zero_smul]
        symm
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : (ωs m r).val ≠ i.val := by omega
        simp [hne]
    calc ∑ i : Fin n, a i • y i
        = ∑ i : Fin n, ∑ r ∈ univ.filter (fun r : Fin (Ms m) ↦ (ωs m r).val = i.val),
            (a i * ((scale⁻¹ : ℝ) : 𝕜)) • x r := by
          refine sum_congr rfl fun i _ ↦ ?_
          simp only [y, smul_smul, smul_sum]
      _ = ∑ i : Fin n, ∑ r : Fin (Ms m),
            if (ωs m r).val = i.val then (a i * ((scale⁻¹ : ℝ) : 𝕜)) • x r else 0 := by
          refine sum_congr rfl fun i _ ↦ by rw [Finset.sum_filter]
      _ = ∑ r : Fin (Ms m), ∑ i : Fin n,
            if (ωs m r).val = i.val then (a i * ((scale⁻¹ : ℝ) : 𝕜)) • x r else 0 :=
          Finset.sum_comm
      _ = ∑ r : Fin (Ms m), c r • x r := sum_congr rfl fun r _ ↦ (hpart r).symm
  have hvec_c : finToFinsupp c =
      ((scale⁻¹ : ℝ) : 𝕜) • symBlock (ωs m) (restrFin m (finToFinsupp a)) := by
    ext k
    rw [finToFinsupp_apply, smul_apply, symBlock_apply, smul_eq_mul]
    split_ifs with hk
    · simp [c, restrFin]
    · simp
  have hnorm_c : ν (finToFinsupp c) = F m (finToFinsupp a) := by
    rw [hvec_c, ν.smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hscale_pos)]
    dsimp only [F, symNorm, scale]
    ring
  have hx_c := hx c
  rw [← hsum_eq, hnorm_c] at hx_c
  have hF_lo : (1 - ε' / 4) * ν_sym (finToFinsupp a) ≤ F m (finToFinsupp a) := by
    linarith [(abs_le.1 (hF_approx a)).1]
  have hF_hi : F m (finToFinsupp a) ≤ (1 + ε' / 4) * ν_sym (finToFinsupp a) := by
    linarith [(abs_le.1 (hF_approx a)).2]
  have hν_nn : 0 ≤ ν_sym (finToFinsupp a) := ν_sym.nonneg _
  constructor
  · calc (1 - ε) * ν_sym (finToFinsupp a)
        ≤ (1 - ε') * ν_sym (finToFinsupp a) := mul_le_mul_of_nonneg_right (by linarith) hν_nn
      _ ≤ (1 - ε' / 4) * ((1 - ε' / 4) * ν_sym (finToFinsupp a)) := by nlinarith
      _ ≤ (1 - ε' / 4) * F m (finToFinsupp a) :=
          mul_le_mul_of_nonneg_left hF_lo (by linarith)
      _ ≤ ‖∑ i : Fin n, a i • y i‖ := hx_c.1
  · calc ‖∑ i : Fin n, a i • y i‖
        ≤ (1 + ε' / 4) * F m (finToFinsupp a) := hx_c.2
      _ ≤ (1 + ε' / 4) * ((1 + ε' / 4) * ν_sym (finToFinsupp a)) :=
          mul_le_mul_of_nonneg_left hF_hi (by linarith)
      _ ≤ (1 + ε') * ν_sym (finToFinsupp a) := by nlinarith
      _ ≤ (1 + ε) * ν_sym (finToFinsupp a) := mul_le_mul_of_nonneg_right (by linarith) hν_nn

/-- **Link 5 (Krivine symmetrization)**: given a `ζ`-unconditional spreading norm `ν` finitely
representable in `X` satisfying the exact power law `ν (indicatorVec 𝕜 S) = |S|^(1/p)` (`1 ≤ p`),
there exists a **symmetric** `ζ`-unconditional spreading norm `ν_sym` finitely representable in `X`
satisfying the same exact power law. -/
theorem exists_symmetric_power_spreadingNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (ν : SpreadingNorm 𝕜) (hFR : ν.FinRepIn X) {ζ : 𝕜} (hζ : ν.IsPhaseUncond ζ)
    {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p)) :
    ∃ ν_sym : SpreadingNorm 𝕜,
      ν_sym.FinRepIn X ∧ ν_sym.IsPhaseUncond ζ ∧ ν_sym.IsSymmetric ∧
      ∀ S : Finset ℕ, ν_sym (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p) := by
  classical
  have hgood (m : ℕ) := exists_good_assignment ν hp hpow (Nat.succ_pos m)
  let Ms : ℕ → ℕ := fun m ↦ Classical.choose (hgood m)
  let ωs : ∀ m : ℕ, Fin (Ms m) → Fin (m + 1) :=
    fun m ↦ Classical.choose (Classical.choose_spec (hgood m))
  have hMs_pos (m : ℕ) : 0 < Ms m := (Classical.choose_spec (Classical.choose_spec (hgood m))).1
  have hω_sym (m : ℕ) := (Classical.choose_spec (Classical.choose_spec (hgood m))).2.1
  have hω_freq (m : ℕ) := (Classical.choose_spec (Classical.choose_spec (hgood m))).2.2
  let F : ℕ → (ℕ →₀ 𝕜) → ℝ := fun m a ↦ symNorm ν p (ωs m) (restrFin m a)
  have hF_nonneg : ∀ m a, 0 ≤ F m a := fun m a ↦
    div_nonneg (ν.nonneg _) (Real.rpow_pos_of_pos
      (div_pos (Nat.cast_pos.2 (hMs_pos m)) (Nat.cast_pos.2 (Nat.succ_pos m))) _).le
  have hF_le : ∀ m a, F m a ≤ 2 * ∑ i ∈ a.support, ‖a i‖ := fun m a ↦
    symNorm_restrFin_le ν hp hpow (hMs_pos m) (ωs m) (hω_freq m) a
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hlim (a : ℕ →₀ 𝕜) :=
    exists_ultrafilter_limit_Icc (fun m ↦ F m a) 𝒰 fun m ↦ ⟨hF_nonneg m a, hF_le m a⟩
  let L : (ℕ →₀ 𝕜) → ℝ := fun a ↦ Classical.choose (hlim a)
  have hL_tendsto (a : ℕ →₀ 𝕜) : Tendsto (fun m ↦ F m a) (𝒰 : Filter ℕ) (𝓝 (L a)) :=
    (Classical.choose_spec (hlim a)).2
  have hL_ind : ∀ S : Finset ℕ, L (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p) :=
    sym_limit_ind ν hp hpow Ms ωs hMs_pos hω_freq 𝒰 h𝒰_le hL_tendsto
  have hL_inj : ∀ {f : ℕ → ℕ}, Function.Injective f → ∀ a : ℕ →₀ 𝕜, L (a.mapDomain f) = L a :=
    fun hf a ↦ sym_limit_inj ν Ms ωs hω_sym 𝒰 h𝒰_le hL_tendsto hf a
  let ν_sym : SpreadingNorm 𝕜 :=
    { toFun := L
      nonneg' := fun a ↦ (Classical.choose_spec (hlim a)).1.1
      zero' := tendsto_nhds_unique (hL_tendsto 0) (by
        have hF0 : (fun m ↦ F m 0) = fun _ ↦ 0 := funext fun m ↦ by
          dsimp only [F, symNorm]
          have hr0 : restrFin m (0 : ℕ →₀ 𝕜) = 0 := rfl
          rw [hr0, symBlock_zero, ν.map_zero, zero_div]
        rw [hF0]; exact tendsto_const_nhds)
      triangle' := fun a b ↦
        le_of_tendsto_of_tendsto' (hL_tendsto (a + b)) ((hL_tendsto a).add (hL_tendsto b))
          fun m ↦ by
          dsimp only [F, symNorm]
          rw [← add_div]
          have hr : restrFin m (a + b) = restrFin m a + restrFin m b := rfl
          rw [hr, symBlock_add]
          exact div_le_div_of_nonneg_right (ν.triangle _ _) (by positivity)
      smul' := fun c a ↦
        tendsto_nhds_unique (hL_tendsto (c • a)) (by
          have hEq : (fun m ↦ F m (c • a)) = (fun m ↦ ‖c‖ * F m a) := funext fun m ↦ by
            dsimp only [F, symNorm]
            have hr : restrFin m (c • a) = c • restrFin m a := rfl
            rw [hr, symBlock_smul, ν.smul, mul_div_assoc]
          rw [hEq]
          exact (hL_tendsto a).const_mul ‖c‖)
      single_one' := by
        have h1 : Finsupp.single 0 (1 : 𝕜) = indicatorVec 𝕜 {0} := by
          ext k; simp [indicatorVec_apply, Finsupp.single_apply]
        rw [h1, hL_ind {0}]; simp
      spreading' := fun φ hφ a ↦ hL_inj hφ.injective a
      suppression' := fun S a ↦
        le_of_tendsto_of_tendsto' (hL_tendsto (a.filter (· ∈ S))) (hL_tendsto a) fun m ↦ by
          dsimp only [F, symNorm]
          let T : Finset ℕ := (univ.filter fun r : Fin (Ms m) ↦ (ωs m r).val ∈ S).image Fin.val
          have hfilt : symBlock (ωs m) (restrFin m (a.filter (· ∈ S))) =
              (symBlock (ωs m) (restrFin m a)).filter (· ∈ T) := by
            ext k
            rw [symBlock_apply, Finsupp.filter_apply, symBlock_apply]
            split_ifs with hk hT hT
            · simp only [restrFin, Finsupp.filter_apply]
              obtain ⟨r, hr, hrk⟩ := mem_image.1 hT
              have hreq : r = ⟨k, hk⟩ := Fin.ext hrk
              simp [hreq ▸ (mem_filter.1 hr).2]
            · simp only [restrFin, Finsupp.filter_apply]
              have hnot : (ωs m ⟨k, hk⟩).val ∉ S := fun hin ↦
                hT (mem_image.2 ⟨⟨k, hk⟩, mem_filter.2 ⟨mem_univ _, hin⟩, rfl⟩)
              simp [hnot]
            · rfl
            · rfl
          rw [hfilt]
          exact div_le_div_of_nonneg_right (ν.suppression T _) (by positivity) }
  have hν_phase : ν_sym.IsPhaseUncond ζ := by
    intro s a
    refine tendsto_nhds_unique (hL_tendsto (mulPhase ζ s a)) ?_
    have hEq : (fun m ↦ F m (mulPhase ζ s a)) = (fun m ↦ F m a) := funext fun m ↦ by
      dsimp only [F, symNorm]
      let s' : ℕ → ℕ := fun k ↦ if hk : k < Ms m then s (ωs m ⟨k, hk⟩).val else 0
      have hph : symBlock (ωs m) (restrFin m (mulPhase ζ s a)) =
          mulPhase ζ s' (symBlock (ωs m) (restrFin m a)) := by
        ext k
        rw [symBlock_apply, mulPhase_apply, symBlock_apply]
        split_ifs with hk
        · simp [restrFin, mulPhase_apply, s', hk]
        · simp
      rw [hph, hζ]
    rw [hEq]
    exact hL_tendsto a
  have hν_FR : ν_sym.FinRepIn X :=
    sym_limit_finRepIn ν ν_sym hFR Ms ωs hMs_pos hF_le 𝒰 h𝒰_le hL_tendsto
  exact ⟨ν_sym, hν_FR, hν_phase, fun e a ↦ hL_inj e.injective a, hL_ind⟩

end UltrafilterSymmetrization

end TauCeti

end


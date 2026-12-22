module

public import PaperLib.Analysis.BanachLocalTheory.SpreadingModel
public import PaperLib.Analysis.BanachLocalTheory.TwoThreeLattice

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Symmetric Two--Three Lattice Block Bounds

This module provides the symmetric-injection monotonicity lemma and two--three lattice scale
selection and sandwich bounds used by `KrivineSpreading` to approximate `ℓ_p` norms on
nonnegative tuples from a symmetric power-law spreading norm.
-/

public section

noncomputable section

open Filter Finset Real
open scoped BigOperators ENNReal NNReal Topology

namespace TauCeti

private lemma mul_add_div_eq {M i r : ℕ} (hM : 0 < M) (hr : r < M) : (i * M + r) / M = i := by
  rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_eq {M i r : ℕ} (hr : r < M) : (i * M + r) % M = r := by
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]

/-! ### Section 2: Symmetric injection monotonicity and prefix-sum partition -/

section SymInjection

variable {𝕜 : Type*} [RCLike 𝕜]

/-- If `ν` is symmetric and `f` injects `u₁.support` into `ℕ` with `u₁ k ≤ u₂ (f k)` for
nonnegative `u₁, u₂ : ℕ →₀ ℝ`, then `ν (ofRealVec 𝕜 u₁) ≤ ν (ofRealVec 𝕜 u₂)`. -/
private lemma le_of_injOn_ofRealVec_of_isSymmetric (ν : SpreadingNorm 𝕜)
    (hsym : ν.IsSymmetric) {u₁ u₂ : ℕ →₀ ℝ}
    (hu₁ : ∀ k, 0 ≤ u₁ k) (hu₂ : ∀ k, 0 ≤ u₂ k)
    {f : ℕ → ℕ} (hf : Set.InjOn f (u₁.support : Set ℕ))
    (hle : ∀ k ∈ u₁.support, u₁ k ≤ u₂ (f k)) :
    ν (ofRealVec 𝕜 u₁) ≤ ν (ofRealVec 𝕜 u₂) := by
  classical
  let S₁ : Finset ℕ := u₁.support
  let T : Finset ℕ := S₁.image f
  let U : Finset ℕ := S₁ ∪ T
  have hT_card : T.card = S₁.card := card_image_of_injOn hf
  have hS₁_sub : S₁ ⊆ U := subset_union_left
  have hT_sub : T ⊆ U := subset_union_right
  have hrem_card : (U \ S₁).card = (U \ T).card := by
    have h1 := card_sdiff_add_card_eq_card hS₁_sub
    have h2 := card_sdiff_add_card_eq_card hT_sub
    omega
  have hf_bij : Function.Bijective
      (fun x : {k // k ∈ S₁} ↦ (⟨f x.val, mem_image_of_mem f x.property⟩ : {k // k ∈ T})) := by
    constructor
    · intro x₁ x₂ h
      exact Subtype.ext (hf x₁.property x₂.property (congrArg Subtype.val h))
    · intro y
      obtain ⟨k, hk, hfk⟩ := mem_image.1 y.property
      exact ⟨⟨k, hk⟩, Subtype.ext hfk⟩
  let e₁ : {k // k ∈ S₁} ≃ {k // k ∈ T} := Equiv.ofBijective _ hf_bij
  let e₂ : {k // k ∈ U \ S₁} ≃ {k // k ∈ U \ T} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hrem_card])
  have he₁_val : ∀ (k : ℕ) (hk : k ∈ S₁), (e₁ ⟨k, hk⟩).val = f k := fun _ _ ↦ rfl
  let toF : ℕ → ℕ := fun k ↦
    if h1 : k ∈ S₁ then (e₁ ⟨k, h1⟩).val
    else if h2 : k ∈ U \ S₁ then (e₂ ⟨k, h2⟩).val
    else k
  let invF : ℕ → ℕ := fun k ↦
    if h1 : k ∈ T then (e₁.symm ⟨k, h1⟩).val
    else if h2 : k ∈ U \ T then (e₂.symm ⟨k, h2⟩).val
    else k
  have hleft : Function.LeftInverse invF toF := by
    intro k
    dsimp only [toF, invF]
    by_cases h1 : k ∈ S₁
    · simp only [h1, ↓reduceDIte]
      have hT1 : (e₁ ⟨k, h1⟩).val ∈ T := (e₁ ⟨k, h1⟩).property
      simp only [hT1, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.symm_apply_apply ⟨k, h1⟩)
    · by_cases h2 : k ∈ U \ S₁
      · simp only [h1, h2, ↓reduceDIte]
        have hUT : (e₂ ⟨k, h2⟩).val ∈ U \ T := (e₂ ⟨k, h2⟩).property
        have hnotT : (e₂ ⟨k, h2⟩).val ∉ T := (mem_sdiff.1 hUT).2
        simp only [hnotT, hUT, ↓reduceDIte]
        exact congrArg Subtype.val (e₂.symm_apply_apply ⟨k, h2⟩)
      · simp only [h1, h2, ↓reduceDIte]
        have hnotU : k ∉ U := fun hU ↦ h2 (mem_sdiff.2 ⟨hU, h1⟩)
        have hnotT : k ∉ T := fun hT ↦ hnotU (hT_sub hT)
        have hnotUT : k ∉ U \ T := fun hUT ↦ hnotU (mem_sdiff.1 hUT).1
        simp only [hnotT, hnotUT, ↓reduceDIte]
  have hright : Function.RightInverse invF toF := by
    intro k
    dsimp only [toF, invF]
    by_cases h1 : k ∈ T
    · simp only [h1, ↓reduceDIte]
      have hS1 : (e₁.symm ⟨k, h1⟩).val ∈ S₁ := (e₁.symm ⟨k, h1⟩).property
      simp only [hS1, ↓reduceDIte]
      exact congrArg Subtype.val (e₁.apply_symm_apply ⟨k, h1⟩)
    · by_cases h2 : k ∈ U \ T
      · simp only [h1, h2, ↓reduceDIte]
        have hUS : (e₂.symm ⟨k, h2⟩).val ∈ U \ S₁ := (e₂.symm ⟨k, h2⟩).property
        have hnotS : (e₂.symm ⟨k, h2⟩).val ∉ S₁ := (mem_sdiff.1 hUS).2
        simp only [hnotS, hUS, ↓reduceDIte]
        exact congrArg Subtype.val (e₂.apply_symm_apply ⟨k, h2⟩)
      · simp only [h1, h2, ↓reduceDIte]
        have hnotU : k ∉ U := fun hU ↦ h2 (mem_sdiff.2 ⟨hU, h1⟩)
        have hnotS : k ∉ S₁ := fun hS ↦ hnotU (hS₁_sub hS)
        have hnotUS : k ∉ U \ S₁ := fun hUS ↦ hnotU (mem_sdiff.1 hUS).1
        simp only [hnotS, hnotUS, ↓reduceDIte]
  let σ : Equiv.Perm ℕ := ⟨toF, invF, hleft, hright⟩
  have hσ_eq : ∀ k ∈ S₁, σ k = f k := fun k hk ↦ by
    change toF k = f k
    simp only [toF, hk, ↓reduceDIte]
    exact he₁_val k hk
  let v : ℕ →₀ ℝ := u₁.mapDomain σ
  have hv_ofReal : ofRealVec 𝕜 v = (ofRealVec 𝕜 u₁).mapDomain σ := by
    ext k
    rw [ofRealVec_apply, Finsupp.mapDomain_equiv_apply, Finsupp.mapDomain_equiv_apply,
      ofRealVec_apply]
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by
    rw [Finsupp.mapDomain_equiv_apply]; exact hu₁ _
  have hv_le : ∀ k, v k ≤ u₂ k := fun k ↦ by
    rw [Finsupp.mapDomain_equiv_apply]
    set j := σ.symm k
    by_cases hj : j ∈ S₁
    · have hfk : f j = k := by rw [← hσ_eq j hj]; exact σ.apply_symm_apply k
      rw [← hfk]; exact hle j hj
    · have hu0 : u₁ j = 0 := Finsupp.notMem_support_iff.1 hj
      rw [hu0]; exact hu₂ k
  rw [← hsym σ (ofRealVec 𝕜 u₁), ← hv_ofReal]
  exact ν.mono_ofRealVec hv_nn hv_le

/-- Prefix sum `∑_{j < k} w j` for a weight vector `w : Fin m → ℕ`. -/
private def prefixSum {m : ℕ} (w : Fin m → ℕ) (k : ℕ) : ℕ :=
  ∑ j ∈ (univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val < k), w j

private lemma prefixSum_zero {m : ℕ} (w : Fin m → ℕ) : prefixSum w 0 = 0 := by
  simp [prefixSum]

private lemma prefixSum_eq_sum {m : ℕ} (w : Fin m → ℕ) :
    prefixSum w m = ∑ j : Fin m, w j := by
  dsimp only [prefixSum]
  congr 1; ext j; simp

private lemma prefixSum_succ {m : ℕ} (w : Fin m → ℕ) (i : Fin m) :
    prefixSum w (i.val + 1) = prefixSum w i.val + w i := by
  dsimp only [prefixSum]
  have hins : (univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val < i.val + 1) =
      insert i ((univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val < i.val)) := by
    ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  have hnot : i ∉ (univ : Finset (Fin m)).filter (fun j : Fin m ↦ j.val < i.val) := by
    simp
  rw [hins, sum_insert hnot, add_comm]

private lemma prefixSum_mono {m : ℕ} (w : Fin m → ℕ) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    prefixSum w k₁ ≤ prefixSum w k₂ :=
  sum_le_sum_of_subset (fun j hj ↦ by simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega)

private lemma prefixSum_lt_sum {m : ℕ} (w : Fin m → ℕ) {i : Fin m} {r : ℕ} (hr : r < w i) :
    prefixSum w i.val + r < ∑ j : Fin m, w j := by
  calc prefixSum w i.val + r < prefixSum w i.val + w i := Nat.add_lt_add_left hr _
    _ = prefixSum w (i.val + 1) := (prefixSum_succ w i).symm
    _ ≤ prefixSum w m := prefixSum_mono w i.isLt
    _ = ∑ j : Fin m, w j := prefixSum_eq_sum w

private lemma prefixSum_unique {m : ℕ} (w : Fin m → ℕ) {i₁ i₂ : Fin m} {r₁ r₂ : ℕ}
    (hr₁ : r₁ < w i₁) (hr₂ : r₂ < w i₂)
    (heq : prefixSum w i₁.val + r₁ = prefixSum w i₂.val + r₂) :
    i₁ = i₂ ∧ r₁ = r₂ := by
  have hi : i₁ = i₂ := by
    rcases lt_trichotomy i₁.val i₂.val with hlt | he | hgt
    · exfalso
      have h1 : prefixSum w i₁.val + r₁ < prefixSum w (i₁.val + 1) := by
        rw [prefixSum_succ]; exact Nat.add_lt_add_left hr₁ _
      have h2 : prefixSum w (i₁.val + 1) ≤ prefixSum w i₂.val := prefixSum_mono w hlt
      omega
    · exact Fin.ext he
    · exfalso
      have h1 : prefixSum w i₂.val + r₂ < prefixSum w (i₂.val + 1) := by
        rw [prefixSum_succ]; exact Nat.add_lt_add_left hr₂ _
      have h2 : prefixSum w (i₂.val + 1) ≤ prefixSum w i₁.val := prefixSum_mono w hgt
      omega
  subst hi
  exact ⟨rfl, Nat.add_left_cancel heq⟩

private lemma exists_prefixSum_decomp {m : ℕ} (w : Fin m → ℕ) {s : ℕ}
    (hs : s < ∑ j : Fin m, w j) :
    ∃ (i : Fin m) (r : ℕ), r < w i ∧ s = prefixSum w i.val + r := by
  let A : Finset ℕ := (range (m + 1)).filter fun k ↦ prefixSum w k ≤ s
  have h0A : 0 ∈ A := mem_filter.2 ⟨mem_range.2 (Nat.succ_pos m), by rw [prefixSum_zero]; omega⟩
  let k₀ : ℕ := A.max' ⟨0, h0A⟩
  have hk₀_mem : k₀ ∈ A := max'_mem A ⟨0, h0A⟩
  have hk₀_le_m : k₀ ≤ m := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hk₀_mem).1)
  have hk₀_pref : prefixSum w k₀ ≤ s := (mem_filter.1 hk₀_mem).2
  have hk₀_lt : k₀ < m := by
    by_contra hge
    have heq : k₀ = m := by omega
    rw [heq, prefixSum_eq_sum] at hk₀_pref
    omega
  have hk₀_succ_gt : s < prefixSum w (k₀ + 1) := by
    by_contra hle
    push Not at hle
    have hmem : k₀ + 1 ∈ A := mem_filter.2 ⟨mem_range.2 (by omega), hle⟩
    have hmax := le_max' A (k₀ + 1) hmem
    omega
  refine ⟨⟨k₀, hk₀_lt⟩, s - prefixSum w k₀, ?_, (Nat.add_sub_cancel' hk₀_pref).symm⟩
  have hsucc := prefixSum_succ w ⟨k₀, hk₀_lt⟩
  dsimp only at hsucc
  omega

end SymInjection

/-! ### Section 3: Lattice scale selection and positive `ℓ_p` approximation -/

section LatticeApprox

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Diagonal cotype lower bound and cardinality upper bound on `ν (twoThreeVec L (1/p) _)`. -/
private lemma twoThreeVec_lower_upper (ν : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : ν.FinRepIn X)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    (L : ℕ) :
    (L : ℝ) ^ (1 / q₁) ≤ 2 * (C_q : ℝ) * ν (twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)) ∧
      ν (twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)) ≤ (L : ℝ) ^ 2 := by
  have hp_pos : 0 < p := by linarith
  have hslot_norm (z : ℕ × ℕ) :
      ν ((((twoThreeWeight z : ℝ) ^ (-(1 / p)) : ℝ) : 𝕜) •
        indicatorVec 𝕜 (twoThreeSlot L z)) = 1 := by
    have hw_pos : (0 : ℝ) < (twoThreeWeight z : ℝ) := Nat.cast_pos.2 (twoThreeWeight_pos z)
    rw [ν.smul, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos hw_pos _), hpow,
      twoThreeSlot_card, ← Real.rpow_add hw_pos, neg_add_cancel, Real.rpow_zero]
  constructor
  · let D : Finset (ℕ × ℕ) := (range L).image (fun a ↦ (a, 0))
    have hD_sub : D ⊆ twoThreeLattice L := by
      intro z hz
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
      rw [mem_twoThreeLattice_iff, twoThreeWeight_eq]
      simp only [pow_zero, mul_one]
      exact Nat.pow_lt_pow_right one_lt_two (mem_range.1 ha)
    let v : Fin L → ℕ →₀ 𝕜 := fun i ↦
      (((twoThreeWeight (i.val, 0) : ℝ) ^ (-(1 / p)) : ℝ) : 𝕜) •
        indicatorVec 𝕜 (twoThreeSlot L (i.val, 0))
    have hv_disj : Pairwise fun i j : Fin L ↦ Disjoint (v i).support (v j).support := by
      intro i j hij
      refine Finset.disjoint_left.2 fun k hk₁ hk₂ ↦ ?_
      have h1 : k ∈ twoThreeSlot L (i.val, 0) := by
        rw [Finsupp.mem_support_iff, smul_apply, indicatorVec_apply] at hk₁
        by_contra hnot; simp [hnot] at hk₁
      have h2 : k ∈ twoThreeSlot L (j.val, 0) := by
        rw [Finsupp.mem_support_iff, smul_apply, indicatorVec_apply] at hk₂
        by_contra hnot; simp [hnot] at hk₂
      have hdi := hD_sub (mem_image.2 ⟨i.val, mem_range.2 i.isLt, rfl⟩)
      have hdj := hD_sub (mem_image.2 ⟨j.val, mem_range.2 j.isLt, rfl⟩)
      exact Finset.disjoint_left.1
        (twoThreeSlot_disjoint hdi hdj fun h ↦ hij (Fin.ext (congrArg Prod.fst h))) h1 h2
    have hcot := ν.cotype_disjoint_sum hFR hq₁ hCq v hv_disj
    have hlhs : (∑ i : Fin L, ν (v i) ^ q₁) ^ (1 / q₁) = (L : ℝ) ^ (1 / q₁) := by
      have hv1 : ∀ i : Fin L, ν (v i) = 1 := fun i ↦ hslot_norm (i.val, 0)
      simp [hv1]
    have hsum_eq : ∑ i : Fin L, v i = twoThreeVec 𝕜 L (1 / p) D := by
      rw [twoThreeVec_eq_sum, sum_image (fun a _ b _ h ↦ congrArg Prod.fst h),
        ← Fin.sum_univ_eq_sum_range]
    rw [hlhs, hsum_eq] at hcot
    exact hcot.trans (mul_le_mul_of_nonneg_left
      (ν.twoThreeVec_mono_subset hD_sub Subset.rfl) (by positivity))
  · rw [twoThreeVec_eq_sum]
    calc ν (∑ z ∈ twoThreeLattice L,
          (((twoThreeWeight z : ℝ) ^ (-(1 / p)) : ℝ) : 𝕜) • indicatorVec 𝕜 (twoThreeSlot L z))
        ≤ ∑ z ∈ twoThreeLattice L,
            ν ((((twoThreeWeight z : ℝ) ^ (-(1 / p)) : ℝ) : 𝕜) •
              indicatorVec 𝕜 (twoThreeSlot L z)) :=
          ν.sum_le _ _
      _ = ((twoThreeLattice L).card : ℝ) := by
          rw [sum_congr rfl fun z _ ↦ hslot_norm z]; simp
      _ ≤ (((range L) ×ˢ (range L)).card : ℝ) :=
          Nat.cast_le.2 (card_le_card (twoThreeLattice_subset_prod L))
      _ = (L : ℝ) ^ 2 := by simp [sq]

/-- Polynomial `< 2^k` helper for large `k`. -/
private lemma exists_sq_lt_two_pow (a b : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ (((a + k * b : ℕ) : ℝ)) ^ 2 < (2 : ℝ) ^ k := by
  have h1 : ∀ n : ℕ, n ^ 3 ≤ 6 * 2 ^ (n + 4) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      match n with
      | 0 => norm_num
      | 1 => norm_num
      | 2 => norm_num
      | 3 => norm_num
      | m + 4 =>
        have hid : 2 * (m + 4) ^ 3 = (m + 4 + 1) ^ 3 + (m ^ 3 + 9 * m ^ 2 + 21 * m + 3) := by ring
        have hp : 6 * 2 ^ (m + 4 + 1 + 4) = 2 * (6 * 2 ^ (m + 4 + 4)) := by rw [pow_succ]; ring
        omega
  set C : ℕ := max 1 (a + b)
  set k : ℕ := 10 * C ^ 2 + 20
  refine ⟨k, by omega, ?_⟩
  have hnat : (a + k * b) ^ 2 < 2 ^ k := by
    have hk_le : a + k * b ≤ k * C := by
      have hab : a + b ≤ C := le_max_right _ _
      have hk1 : 1 ≤ k := by omega
      calc a + k * b ≤ k * a + k * b := Nat.add_le_add_right (Nat.le_mul_of_pos_left a hk1) _
        _ = k * (a + b) := (mul_add k a b).symm
        _ ≤ k * C := Nat.mul_le_mul_left k hab
    have hsq1 : (a + k * b) ^ 2 ≤ k ^ 2 * C ^ 2 := by
      simpa [mul_pow] using Nat.pow_le_pow_left hk_le 2
    have hkn : k - 4 = 10 * C ^ 2 + 16 := by omega
    have hpow := h1 (k - 4)
    have hadd4 : k - 4 + 4 = k := by omega
    rw [hadd4] at hpow
    have hlt : 6 * (k ^ 2 * C ^ 2) < (k - 4) ^ 3 := by
      have hk_eq : k = 10 * C ^ 2 + 20 := rfl
      rw [hkn, hk_eq]
      have hid : (10 * C ^ 2 + 16) ^ 3 =
          6 * ((10 * C ^ 2 + 20) ^ 2 * C ^ 2) +
            (400 * C ^ 6 + 2400 * C ^ 4 + 5280 * C ^ 2 + 4096) := by ring
      omega
    omega
  exact_mod_cast hnat

/-- Scale selection: for any `T ≥ 1` and `ε₂ > 0`, there exists `r ≥ 1` so that at scale
`L = (r + 1) * T` the combined norm of `EdgeA`, `EdgeB`, and `Shell` is `≤ ε₂ * F L`. -/
lemma exists_good_twoThree_scale (ν : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : ν.FinRepIn X)
    {q₁ : ℝ} (hq₁ : 1 ≤ q₁) {C_q : ℝ≥0} (hCq : HasCotype X (ENNReal.ofReal q₁) C_q)
    {p : ℝ} (hp : 1 ≤ p)
    (hpow : ∀ S : Finset ℕ, ν (indicatorVec 𝕜 S) = (S.card : ℝ) ^ (1 / p))
    {T : ℕ} (hT : 1 ≤ T) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∃ r : ℕ, 1 ≤ r ∧
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.1 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.2 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        (twoThreeLattice ((r + 1) * T) \ twoThreeLattice (r * T))) ≤
        ε₂ * ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p) (twoThreeLattice ((r + 1) * T))) := by
  have hq₁_pos : 0 < q₁ := by linarith
  have hp_pos : 0 < p := by linarith
  have hCq_pos : (0 : ℝ) < (C_q : ℝ) := by
    have h1 := ν.constBlock_ge_of_cotype hFR hq₁ hCq 1
    rw [constBlock_one, ν.single_one, Nat.cast_one, Real.one_rpow, mul_one] at h1
    linarith
  obtain ⟨B, hB_gt⟩ := exists_nat_gt (max ((36 * (C_q : ℝ) / ε₂) ^ q₁) 1)
  have hB1 : 1 ≤ B := by
    have : (1 : ℝ) < (B : ℝ) := lt_of_le_of_lt (le_max_right _ _) hB_gt
    exact_mod_cast this.le
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hB_bound : 6 * (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) ≤ ε₂ / 6 := by
    have hgt : (36 * (C_q : ℝ) / ε₂) ^ q₁ < (B : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hB_gt
    have hrpow : 36 * (C_q : ℝ) / ε₂ ≤ (B : ℝ) ^ (1 / q₁) := by
      have h1 := Real.rpow_le_rpow (by positivity) hgt.le (by positivity : 0 ≤ 1 / q₁)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hB_pos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hB_pos _)]
    rw [div_le_iff₀ hε₂] at hrpow
    linarith
  obtain ⟨C_A, hCA_nn, hEA⟩ :=
    ν.twoThreeVec_edgeA_bound hFR hq₁ hCq (by positivity : 0 ≤ 1 / p) hT hB1
  obtain ⟨C_B, hCB_nn, hEB⟩ :=
    ν.twoThreeVec_edgeB_bound hFR hq₁ hCq (by positivity : 0 ≤ 1 / p) hT hB1
  obtain ⟨r_min, hr_gt⟩ := exists_nat_gt
    (max ((6 * (C_q : ℝ) * (C_A + C_B) / ε₂) ^ q₁) 1)
  have hr_min1 : 1 ≤ r_min := by
    have : (1 : ℝ) < (r_min : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr_gt
    exact_mod_cast this.le
  have hCAB_le : ∀ L : ℕ, r_min * T ≤ L →
      C_A + C_B ≤ (ε₂ / 3) * ν (twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)) := by
    intro L hL
    have hrL : (r_min : ℝ) ≤ (L : ℝ) := by
      have : r_min ≤ L := le_trans (Nat.le_mul_of_pos_right r_min (by omega)) hL
      exact_mod_cast this
    have hgt : (6 * (C_q : ℝ) * (C_A + C_B) / ε₂) ^ q₁ ≤ (L : ℝ) :=
      (lt_of_le_of_lt (le_max_left _ _) hr_gt).le.trans hrL
    have hrpow : 6 * (C_q : ℝ) * (C_A + C_B) / ε₂ ≤ (L : ℝ) ^ (1 / q₁) := by
      have h1 := Real.rpow_le_rpow (by positivity) hgt (by positivity : 0 ≤ 1 / q₁)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one] at h1
    have hlow := (twoThreeVec_lower_upper ν hFR hq₁ hCq hp hpow L).1
    have hcomb : 6 * (C_q : ℝ) * (C_A + C_B) / ε₂ ≤
        2 * (C_q : ℝ) * ν (twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)) := hrpow.trans hlow
    rw [div_le_iff₀ hε₂] at hcomb
    nlinarith
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max ((12 * (C_q : ℝ) / ε₂) ^ q₁) 1)
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
    exact_mod_cast this.le
  have hMη : 4 * (C_q : ℝ) ≤ (M : ℝ) ^ (1 / q₁) * (ε₂ / 3) := by
    have hgt : (12 * (C_q : ℝ) / ε₂) ^ q₁ < (M : ℝ) :=
      lt_of_le_of_lt (le_max_left _ _) hM_gt
    have hrpow : 12 * (C_q : ℝ) / ε₂ ≤ (M : ℝ) ^ (1 / q₁) := by
      have h1 := Real.rpow_le_rpow (by positivity) hgt.le (by positivity : 0 ≤ 1 / q₁)
      rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq₁_pos.ne', Real.rpow_one] at h1
    rw [div_le_iff₀ hε₂] at hrpow
    linarith
  obtain ⟨k, hk1, hsq_lt⟩ := exists_sq_lt_two_pow (r_min * T) (M * T)
  have hgrowth :
      ν (twoThreeVec 𝕜 ((r_min + k * M) * T) (1 / p) (twoThreeLattice ((r_min + k * M) * T))) <
        (2 : ℝ) ^ k * ν (twoThreeVec 𝕜 (r_min * T) (1 / p) (twoThreeLattice (r_min * T))) := by
    have hup := (twoThreeVec_lower_upper ν hFR hq₁ hCq hp hpow ((r_min + k * M) * T)).2
    have hge1 : 1 ≤ ν (twoThreeVec 𝕜 (r_min * T) (1 / p) (twoThreeLattice (r_min * T))) :=
      ν.one_le_twoThreeVec_lattice (by nlinarith) (1 / p)
    have hrew : (r_min + k * M) * T = r_min * T + k * (M * T) := by ring
    calc ν (twoThreeVec 𝕜 ((r_min + k * M) * T) (1 / p) (twoThreeLattice ((r_min + k * M) * T)))
        ≤ (((r_min + k * M) * T : ℕ) : ℝ) ^ 2 := hup
      _ = (((r_min * T + k * (M * T) : ℕ) : ℝ)) ^ 2 := by rw [hrew]
      _ < (2 : ℝ) ^ k := hsq_lt
      _ ≤ (2 : ℝ) ^ k * ν (twoThreeVec 𝕜 (r_min * T) (1 / p) (twoThreeLattice (r_min * T))) :=
          le_mul_of_one_le_right (by positivity) hge1
  obtain ⟨r, hr_ge, _, hshell⟩ := ν.twoThreeVec_shell_exists hFR hq₁ hCq (1 / p)
    hT hM1 hr_min1 hk1 (by positivity : 0 < ε₂ / 3) hMη hgrowth
  refine ⟨r, le_trans hr_min1 hr_ge, ?_⟩
  set L := (r + 1) * T
  have hEA_L := hEA L
  have hEB_L := hEB L
  have hCAB_L := hCAB_le L (Nat.mul_le_mul_right T (by omega))
  have hF_nn := ν.nonneg (twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L))
  have hB4 : 4 * (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) ≤ ε₂ / 6 := by
    have : (0 : ℝ) ≤ (C_q : ℝ) * (B : ℝ) ^ (-(1 / q₁)) := by positivity
    linarith
  nlinarith

/-- For `c + 2 * d ≤ T`, the `(c, d)`-shift of `twoThreeLattice (r * T)` lies inside
`twoThreeLattice ((r + 1) * T)` with complement covered by `EdgeA ∪ EdgeB ∪ Shell`. -/
private lemma twoThree_shift_norm_bounds (ν : SpreadingNorm 𝕜) {γ ε₂ : ℝ} {r T c d : ℕ}
    (hcd : c + 2 * d ≤ T)
    (hbd :
      ν (twoThreeVec 𝕜 ((r + 1) * T) γ
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.1 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) γ
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.2 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) γ
        (twoThreeLattice ((r + 1) * T) \ twoThreeLattice (r * T))) ≤
        ε₂ * ν (twoThreeVec 𝕜 ((r + 1) * T) γ (twoThreeLattice ((r + 1) * T)))) :
    let L := (r + 1) * T
    let S_sh := (twoThreeLattice (r * T)).image fun z : ℕ × ℕ ↦ (z.1 + c, z.2 + d)
    S_sh ⊆ twoThreeLattice L ∧
    ν (twoThreeVec 𝕜 L γ (twoThreeLattice L \ S_sh)) ≤
      ε₂ * ν (twoThreeVec 𝕜 L γ (twoThreeLattice L)) ∧
    (1 - ε₂) * ν (twoThreeVec 𝕜 L γ (twoThreeLattice L)) ≤
      ν (twoThreeVec 𝕜 L γ S_sh) ∧
    ν (twoThreeVec 𝕜 L γ S_sh) ≤ ν (twoThreeVec 𝕜 L γ (twoThreeLattice L)) := by
  intro L S_sh
  have hpow_le : 2 ^ c * 3 ^ d ≤ 2 ^ T := by
    have h34 : 3 ^ d ≤ 2 ^ (2 * d) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) d
    calc 2 ^ c * 3 ^ d ≤ 2 ^ c * 2 ^ (2 * d) := Nat.mul_le_mul_left _ h34
      _ = 2 ^ (c + 2 * d) := (pow_add 2 c (2 * d)).symm
      _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hcd
  have hsub : S_sh ⊆ twoThreeLattice L := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    rw [mem_twoThreeLattice_iff, twoThreeWeight_add]
    have hz_lt := mem_twoThreeLattice_iff.1 hz
    calc 2 ^ c * 3 ^ d * twoThreeWeight z
        ≤ 2 ^ T * twoThreeWeight z := Nat.mul_le_mul_right _ hpow_le
      _ < 2 ^ T * 2 ^ (r * T) := Nat.mul_lt_mul_of_pos_left hz_lt (by positivity)
      _ = 2 ^ L := by rw [← pow_add]; congr 1; dsimp only [L]; ring
  let EdgeA := (twoThreeLattice L).filter fun z ↦ z.1 < T
  let EdgeB := (twoThreeLattice L).filter fun z ↦ z.2 < T
  let Shell := twoThreeLattice L \ twoThreeLattice (r * T)
  have hcov : twoThreeLattice L \ S_sh ⊆ EdgeA ∪ EdgeB ∪ Shell := by
    intro w hw
    obtain ⟨hwL, hnot⟩ := Finset.mem_sdiff.1 hw
    by_cases h1 : w.1 < T
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hwL, h1⟩))
    · by_cases h2 : w.2 < T
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hwL, h2⟩))
      · refine mem_union_right _ (Finset.mem_sdiff.2 ⟨hwL, fun hwin ↦ hnot ?_⟩)
        have hc_le : c ≤ w.1 := by omega
        have hd_le : d ≤ w.2 := by omega
        refine mem_image.2 ⟨(w.1 - c, w.2 - d), ?_, Prod.ext (Nat.sub_add_cancel hc_le)
          (Nat.sub_add_cancel hd_le)⟩
        rw [mem_twoThreeLattice_iff]
        have hwt : 2 ^ c * 3 ^ d * twoThreeWeight (w.1 - c, w.2 - d) = twoThreeWeight w := by
          rw [← twoThreeWeight_add, Nat.sub_add_cancel hc_le, Nat.sub_add_cancel hd_le]
        have hle_w : twoThreeWeight (w.1 - c, w.2 - d) ≤ twoThreeWeight w := by
          rw [← hwt]; exact Nat.le_mul_of_pos_left _ (by positivity)
        exact lt_of_le_of_lt hle_w (mem_twoThreeLattice_iff.1 hwin)
  have hrem_le : ν (twoThreeVec 𝕜 L γ (twoThreeLattice L \ S_sh)) ≤
      ε₂ * ν (twoThreeVec 𝕜 L γ (twoThreeLattice L)) := by
    have hU : EdgeA ∪ EdgeB ∪ Shell ⊆ twoThreeLattice L :=
      union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) sdiff_subset
    have h1 := ν.twoThreeVec_mono_subset (γ := γ) hcov hU
    have h2 : ν (twoThreeVec 𝕜 L γ (EdgeA ∪ EdgeB ∪ Shell)) ≤
        ν (twoThreeVec 𝕜 L γ EdgeA) + ν (twoThreeVec 𝕜 L γ EdgeB) +
          ν (twoThreeVec 𝕜 L γ Shell) := by
      have hAB : twoThreeVec 𝕜 L γ (EdgeA ∪ EdgeB) =
          twoThreeVec 𝕜 L γ EdgeA + twoThreeVec 𝕜 L γ (EdgeB \ EdgeA) := by
        have hEq : (EdgeA ∪ EdgeB) \ EdgeA = EdgeB \ EdgeA := by
          ext z; simp [Finset.mem_sdiff]
        rw [← hEq, twoThreeVec_add_sdiff L γ subset_union_left]
      have hABS : twoThreeVec 𝕜 L γ (EdgeA ∪ EdgeB ∪ Shell) =
          twoThreeVec 𝕜 L γ (EdgeA ∪ EdgeB) +
            twoThreeVec 𝕜 L γ (Shell \ (EdgeA ∪ EdgeB)) := by
        have hEq : (EdgeA ∪ EdgeB ∪ Shell) \ (EdgeA ∪ EdgeB) = Shell \ (EdgeA ∪ EdgeB) := by
          ext z; simp [Finset.mem_sdiff]; tauto
        rw [← hEq, twoThreeVec_add_sdiff L γ subset_union_left]
      have hb1 := ν.twoThreeVec_mono_subset (γ := γ) (sdiff_subset (s := EdgeB) (t := EdgeA))
        (filter_subset _ _)
      have hb2 := ν.twoThreeVec_mono_subset (γ := γ)
        (sdiff_subset (s := Shell) (t := EdgeA ∪ EdgeB))
        sdiff_subset
      rw [hABS, hAB]
      have ht1 := ν.triangle (twoThreeVec 𝕜 L γ EdgeA + twoThreeVec 𝕜 L γ (EdgeB \ EdgeA))
        (twoThreeVec 𝕜 L γ (Shell \ (EdgeA ∪ EdgeB)))
      have ht2 := ν.triangle (twoThreeVec 𝕜 L γ EdgeA) (twoThreeVec 𝕜 L γ (EdgeB \ EdgeA))
      linarith
    exact (h1.trans h2).trans hbd
  have hsplit := twoThreeVec_add_sdiff (𝕜 := 𝕜) L γ hsub
  have htri : ν (twoThreeVec 𝕜 L γ (twoThreeLattice L)) ≤
      ν (twoThreeVec 𝕜 L γ S_sh) + ν (twoThreeVec 𝕜 L γ (twoThreeLattice L \ S_sh)) := by
    rw [← hsplit]; exact ν.triangle _ _
  exact ⟨hsub, hrem_le, by linarith, ν.twoThreeVec_mono_subset hsub Subset.rfl⟩

/-- Simultaneous `2^c 3^d` approximation for a positive `ℓ_p`-unit vector `b : Fin m → ℝ`. -/
lemma exists_two_three_tuple_approx {m : ℕ} {p ε₁ : ℝ} (_hp : 1 ≤ p) (hε₁ : 0 < ε₁)
    (b : Fin m → ℝ) (hb_pos : ∀ i, 0 < b i) (hb_sum : ∑ i : Fin m, (b i) ^ p = 1) :
    ∃ (D : ℕ) (c₁ d₁ c₂ d₂ : Fin m → ℕ) (cL dL cU dU : ℕ),
      0 < D ∧
      (∀ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) ≤ (D : ℝ) * (b i) ^ p ∧
        (D : ℝ) * (b i) ^ p ≤ ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ)) ∧
      2 ^ cL * 3 ^ dL ≤ ∑ i : Fin m, 2 ^ c₁ i * 3 ^ d₁ i ∧
      ∑ i : Fin m, 2 ^ c₂ i * 3 ^ d₂ i ≤ 2 ^ cU * 3 ^ dU ∧
      (1 + ε₁) ^ (-2 : ℝ) * (D : ℝ) ≤ ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) ∧
      ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) ≤ (1 + ε₁) ^ (2 : ℝ) * (D : ℝ) := by
  have hsw (i : Fin m) := exists_two_three_sandwich (Real.rpow_pos_of_pos (hb_pos i) p) hε₁
  let Ai : Fin m → ℕ := fun i ↦ Classical.choose (hsw i)
  let Bi : Fin m → ℕ := fun i ↦ Classical.choose (Classical.choose_spec (hsw i))
  let c1i : Fin m → ℕ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hsw i)))
  let d1i : Fin m → ℕ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsw i))))
  let c2i : Fin m → ℕ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (hsw i)))))
  let d2i : Fin m → ℕ := fun i ↦
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (hsw i))))))
  have hspec (i : Fin m) :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hsw i))))))
  let A : ℕ := univ.sup Ai
  let B : ℕ := univ.sup Bi
  obtain ⟨E₁, F₁, p₁, q₁, p₂, q₂, hp1_le, hp2_ge, hp_rat⟩ :=
    exists_two_three_sandwich (inv_pos.2 (by linarith : (0 : ℝ) < 1 + ε₁)) hε₁
  obtain ⟨E₂, F₂, r₁, s₁, r₂, s₂, hr1_le, hr2_ge, hr_rat⟩ :=
    exists_two_three_sandwich (by linarith : (0 : ℝ) < 1 + ε₁) hε₁
  let D : ℕ := 2 ^ (A + E₁ + E₂) * 3 ^ (B + F₁ + F₂)
  let c₁ : Fin m → ℕ := fun i ↦ c1i i + (A - Ai i) + E₁ + E₂
  let d₁ : Fin m → ℕ := fun i ↦ d1i i + (B - Bi i) + F₁ + F₂
  let c₂ : Fin m → ℕ := fun i ↦ c2i i + (A - Ai i) + E₁ + E₂
  let d₂ : Fin m → ℕ := fun i ↦ d2i i + (B - Bi i) + F₁ + F₂
  let cL : ℕ := A + p₁ + E₂
  let dL : ℕ := B + q₁ + F₂
  let cU : ℕ := A + E₁ + r₂
  let dU : ℕ := B + F₁ + s₂
  have h1e_pos : 0 < 1 + ε₁ := by linarith
  have hbounds (i : Fin m) :
      ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) ≤ (D : ℝ) * (b i) ^ p ∧
      (D : ℝ) * (b i) ^ p ≤ ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) ∧
      ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) ≤ (1 + ε₁) * ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) := by
    have hA_le : Ai i ≤ A := le_sup (mem_univ i)
    have hB_le : Bi i ≤ B := le_sup (mem_univ i)
    set sc : ℝ := (2 : ℝ) ^ (A - Ai i + E₁ + E₂) * (3 : ℝ) ^ (B - Bi i + F₁ + F₂)
    have hsc_nn : 0 ≤ sc := by positivity
    have hD_eq : (D : ℝ) = sc * ((2 : ℝ) ^ Ai i * (3 : ℝ) ^ Bi i) := by
      dsimp only [D, sc]; push_cast
      have h1 : A + E₁ + E₂ = (A - Ai i + E₁ + E₂) + Ai i := by omega
      have h2 : B + F₁ + F₂ = (B - Bi i + F₁ + F₂) + Bi i := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    have hc1_eq : ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) =
        sc * ((2 : ℝ) ^ c1i i * (3 : ℝ) ^ d1i i) := by
      dsimp only [c₁, d₁, sc]; push_cast
      have h1 : c1i i + (A - Ai i) + E₁ + E₂ = (A - Ai i + E₁ + E₂) + c1i i := by omega
      have h2 : d1i i + (B - Bi i) + F₁ + F₂ = (B - Bi i + F₁ + F₂) + d1i i := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    have hc2_eq : ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) =
        sc * ((2 : ℝ) ^ c2i i * (3 : ℝ) ^ d2i i) := by
      dsimp only [c₂, d₂, sc]; push_cast
      have h1 : c2i i + (A - Ai i) + E₁ + E₂ = (A - Ai i + E₁ + E₂) + c2i i := by omega
      have h2 : d2i i + (B - Bi i) + F₁ + F₂ = (B - Bi i + F₁ + F₂) + d2i i := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    rw [hD_eq, hc1_eq, hc2_eq]
    refine ⟨by linarith [mul_le_mul_of_nonneg_left (hspec i).1 hsc_nn],
      by linarith [mul_le_mul_of_nonneg_left (hspec i).2.1 hsc_nn], ?_⟩
    calc sc * ((2 : ℝ) ^ c2i i * (3 : ℝ) ^ d2i i)
        ≤ sc * ((1 + ε₁) * ((2 : ℝ) ^ c1i i * (3 : ℝ) ^ d1i i)) :=
          mul_le_mul_of_nonneg_left (hspec i).2.2 hsc_nn
      _ = (1 + ε₁) * (sc * ((2 : ℝ) ^ c1i i * (3 : ℝ) ^ d1i i)) := by ring
  have hsum1_le : (∑ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ)) ≤ (D : ℝ) := by
    calc ∑ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ)
        ≤ ∑ i : Fin m, (D : ℝ) * (b i) ^ p := sum_le_sum fun i _ ↦ (hbounds i).1
      _ = (D : ℝ) * ∑ i : Fin m, (b i) ^ p := (mul_sum _ _ _).symm
      _ = (D : ℝ) := by rw [hb_sum, mul_one]
  have hD_le_sum2 : (D : ℝ) ≤ ∑ i : Fin m, ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) := by
    calc (D : ℝ) = (D : ℝ) * ∑ i : Fin m, (b i) ^ p := by rw [hb_sum, mul_one]
      _ = ∑ i : Fin m, (D : ℝ) * (b i) ^ p := mul_sum _ _ _
      _ ≤ ∑ i : Fin m, ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) := sum_le_sum fun i _ ↦ (hbounds i).2.1
  have hsum2_le_rat : ∑ i : Fin m, ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) ≤
      (1 + ε₁) * ∑ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ ↦ (hbounds i).2.2
  have hL_le_Dinv : ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) ≤ (1 + ε₁)⁻¹ * (D : ℝ) := by
    set sL : ℝ := (2 : ℝ) ^ (A + E₂) * (3 : ℝ) ^ (B + F₂)
    have hL_eq : ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) = sL * ((2 : ℝ) ^ p₁ * (3 : ℝ) ^ q₁) := by
      dsimp only [cL, dL, sL]; push_cast
      have h1 : A + p₁ + E₂ = (A + E₂) + p₁ := by omega
      have h2 : B + q₁ + F₂ = (B + F₂) + q₁ := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    have hD_eq : (D : ℝ) = sL * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁) := by
      dsimp only [D, sL]; push_cast
      have h1 : A + E₁ + E₂ = (A + E₂) + E₁ := by omega
      have h2 : B + F₁ + F₂ = (B + F₂) + F₁ := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    rw [hL_eq, hD_eq]
    calc sL * ((2 : ℝ) ^ p₁ * (3 : ℝ) ^ q₁)
        ≤ sL * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁ * (1 + ε₁)⁻¹) :=
          mul_le_mul_of_nonneg_left hp1_le (by positivity)
      _ = (1 + ε₁)⁻¹ * (sL * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁)) := by ring
  have hL_ge : (1 + ε₁) ^ (-2 : ℝ) * (D : ℝ) ≤ ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) := by
    set sL : ℝ := (2 : ℝ) ^ (A + E₂) * (3 : ℝ) ^ (B + F₂)
    have hL_eq : ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) = sL * ((2 : ℝ) ^ p₁ * (3 : ℝ) ^ q₁) := by
      dsimp only [cL, dL, sL]; push_cast
      have h1 : A + p₁ + E₂ = (A + E₂) + p₁ := by omega
      have h2 : B + q₁ + F₂ = (B + F₂) + q₁ := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    have hD_eq : (D : ℝ) = sL * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁) := by
      dsimp only [D, sL]; push_cast
      have h1 : A + E₁ + E₂ = (A + E₂) + E₁ := by omega
      have h2 : B + F₁ + F₂ = (B + F₂) + F₁ := by omega
      rw [h1, h2, pow_add, pow_add]; ring
    have hbase : (1 + ε₁) ^ (-2 : ℝ) * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁) ≤
        (2 : ℝ) ^ p₁ * (3 : ℝ) ^ q₁ := by
      have hcomb := hp2_ge.trans hp_rat
      have hneg2 : (1 + ε₁) ^ (-2 : ℝ) = ((1 + ε₁) ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg h1e_pos.le, Real.rpow_two]
      rw [hneg2, inv_mul_le_iff₀ (pow_pos h1e_pos 2)]
      have hmul := mul_le_mul_of_nonneg_left hcomb h1e_pos.le
      have hlhs : (1 + ε₁) * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁ * (1 + ε₁)⁻¹) =
          (2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁ := by field_simp [h1e_pos.ne']
      linarith
    rw [hL_eq, hD_eq]
    calc (1 + ε₁) ^ (-2 : ℝ) * (sL * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁))
        = sL * ((1 + ε₁) ^ (-2 : ℝ) * ((2 : ℝ) ^ E₁ * (3 : ℝ) ^ F₁)) := by ring
      _ ≤ sL * ((2 : ℝ) ^ p₁ * (3 : ℝ) ^ q₁) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
  have hU_ge_D : (1 + ε₁) * (D : ℝ) ≤ ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) := by
    set sU : ℝ := (2 : ℝ) ^ (A + E₁) * (3 : ℝ) ^ (B + F₁)
    have hU_eq : ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) = sU * ((2 : ℝ) ^ r₂ * (3 : ℝ) ^ s₂) := by
      dsimp only [cU, dU, sU]; push_cast; rw [pow_add, pow_add]; ring
    have hD_eq : (D : ℝ) = sU * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂) := by
      dsimp only [D, sU]; push_cast; rw [pow_add, pow_add]; ring
    rw [hU_eq, hD_eq]
    calc (1 + ε₁) * (sU * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂))
        = sU * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂ * (1 + ε₁)) := by ring
      _ ≤ sU * ((2 : ℝ) ^ r₂ * (3 : ℝ) ^ s₂) :=
          mul_le_mul_of_nonneg_left hr2_ge (by positivity)
  have hU_le : ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) ≤ (1 + ε₁) ^ (2 : ℝ) * (D : ℝ) := by
    set sU : ℝ := (2 : ℝ) ^ (A + E₁) * (3 : ℝ) ^ (B + F₁)
    have hU_eq : ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) = sU * ((2 : ℝ) ^ r₂ * (3 : ℝ) ^ s₂) := by
      dsimp only [cU, dU, sU]; push_cast; rw [pow_add, pow_add]; ring
    have hD_eq : (D : ℝ) = sU * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂) := by
      dsimp only [D, sU]; push_cast; rw [pow_add, pow_add]; ring
    rw [hU_eq, hD_eq, Real.rpow_two]
    have hbase : (2 : ℝ) ^ r₂ * (3 : ℝ) ^ s₂ ≤
        (1 + ε₁) ^ 2 * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂) := by
      have h1 := mul_le_mul_of_nonneg_left hr1_le h1e_pos.le
      nlinarith
    calc sU * ((2 : ℝ) ^ r₂ * (3 : ℝ) ^ s₂)
        ≤ sU * ((1 + ε₁) ^ 2 * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂)) :=
          mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = (1 + ε₁) ^ 2 * (sU * ((2 : ℝ) ^ E₂ * (3 : ℝ) ^ F₂)) := by ring
  refine ⟨D, c₁, d₁, c₂, d₂, cL, dL, cU, dU, by positivity,
    fun i ↦ ⟨(hbounds i).1, (hbounds i).2.1⟩, ?_, ?_, hL_ge, hU_le⟩
  · have hr : ((2 ^ cL * 3 ^ dL : ℕ) : ℝ) ≤ ∑ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) := by
      have h1 : (1 + ε₁)⁻¹ * (D : ℝ) ≤ ∑ i : Fin m, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) := by
        rw [inv_mul_le_iff₀ h1e_pos]
        exact hD_le_sum2.trans hsum2_le_rat
      exact hL_le_Dinv.trans h1
    exact_mod_cast hr
  · have hr : (∑ i : Fin m, ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ)) ≤ ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) := by
      have h1 : ∑ i : Fin m, ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ) ≤ (1 + ε₁) * (D : ℝ) :=
        hsum2_le_rat.trans (mul_le_mul_of_nonneg_left hsum1_le h1e_pos.le)
      exact h1.trans hU_ge_D
    exact_mod_cast hr

/-- Lower bound for `ν.interleaveNorm u_full` at a positive `b : Fin m → ℝ` from a `2^c 3^d`
lower sandwich via `le_of_injOn_ofRealVec_of_isSymmetric` and `stretchBlock_twoThreeVec`. -/
lemma interleaveNorm_pos_lower_of_sandwich (ν : SpreadingNorm 𝕜)
    (hsym : ν.IsSymmetric) {p ε₁ ε₂ : ℝ} (hp : 1 ≤ p) (hε₁ : 0 < ε₁)
    {m r T D cL dL : ℕ} (hm : 1 ≤ m) (_hr : 1 ≤ r) (hT : 1 ≤ T) (hD : 0 < D)
    (b : Fin m → ℝ) (hb_nn : ∀ i, 0 ≤ b i)
    (c₁ d₁ : Fin m → ℕ)
    (hc₁_le : ∀ i, c₁ i + 2 * d₁ i ≤ T) (hcL_le : cL + 2 * dL ≤ T)
    (hb_lo : ∀ i, ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) ≤ (D : ℝ) * (b i) ^ p)
    (hL_le_sum : 2 ^ cL * 3 ^ dL ≤ ∑ i : Fin m, 2 ^ c₁ i * 3 ^ d₁ i)
    (hL_ge : (1 + ε₁) ^ (-2 : ℝ) * (D : ℝ) ≤ ((2 ^ cL * 3 ^ dL : ℕ) : ℝ))
    (hbd :
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.1 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.2 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        (twoThreeLattice ((r + 1) * T) \ twoThreeLattice (r * T))) ≤
        ε₂ * ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p) (twoThreeLattice ((r + 1) * T)))) :
    let L := (r + 1) * T
    let u := twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)
    ∀ (hu0 : 0 < ν u),
      (1 + ε₁) ^ (-(2 / p)) * (1 - ε₂) ≤
        ν.interleaveNorm u hu0 (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) := by
  intro L u hu0
  have hp_pos : 0 < p := by linarith
  have h1e_pos : 0 < 1 + ε₁ := by linarith
  have hm_pos : 0 < m := by omega
  have hL_pos : 0 < L := by dsimp only [L]; nlinarith
  have h2L_pos : 0 < 2 ^ L := by positivity
  let S_in := twoThreeLattice (r * T)
  let S_full := twoThreeLattice L
  have hSin_sub : S_in ⊆ S_full := twoThreeLattice_mono (Nat.mul_le_mul_right T (Nat.le_succ r))
  let m₁ : Fin m → ℕ := fun i ↦ 2 ^ c₁ i * 3 ^ d₁ i
  let Lb : ℕ := 2 ^ cL * 3 ^ dL
  have hLb_pos : 0 < Lb := by positivity
  have hshift_i (i : Fin m) := twoThree_shift_norm_bounds ν (γ := 1 / p) (hc₁_le i) hbd
  have hshift_L := twoThree_shift_norm_bounds ν (γ := 1 / p) hcL_le hbd
  let w_lo : ℕ →₀ ℝ :=
    ((D : ℝ) ^ (-(1 / p))) • stretchBlock Lb (twoThreeRealVec L (1 / p) S_in)
  let a_r : ℕ →₀ ℝ := finToFinsupp b
  let v_b : ℕ →₀ ℝ := contigBlock m a_r (twoThreeRealVec L (1 / p) S_full)
  have ha_r_supp : a_r.support ⊆ range m := finToFinsupp_support_subset b
  have ha_k_supp : (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)).support ⊆ range m :=
    finToFinsupp_support_subset _
  have hv_b_ofReal : ofRealVec 𝕜 v_b =
      contigBlock m (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) u := by
    ext k
    dsimp only [u, v_b]
    rw [ofRealVec_apply, contigBlock_apply ha_r_supp hm_pos,
      contigBlock_apply ha_k_supp hm_pos, twoThreeVec_eq_ofRealVec, ofRealVec_apply,
      RCLike.ofReal_mul]
    congr 1
    simp [a_r, finToFinsupp_apply, Nat.mod_lt k hm_pos]
  have hw_lo_nn : ∀ k, 0 ≤ w_lo k := fun k ↦ by
    dsimp only [w_lo]
    rw [smul_apply, smul_eq_mul, stretchBlock_apply hLb_pos]
    exact mul_nonneg (by positivity) (twoThreeRealVec_nonneg L (1 / p) S_in _)
  have hv_b_nn : ∀ k, 0 ≤ v_b k := fun k ↦ by
    dsimp only [v_b]
    rw [contigBlock_apply ha_r_supp hm_pos]
    refine mul_nonneg (twoThreeRealVec_nonneg L (1 / p) S_full _) ?_
    simp [a_r, finToFinsupp_apply, Nat.mod_lt k hm_pos, hb_nn]
  have hdec_s (s : ℕ) : s < Lb → ∃ p : Fin m × ℕ, p.2 < m₁ p.1 ∧ s = prefixSum m₁ p.1.val + p.2 :=
    fun hs ↦ by
      obtain ⟨i, r₀, hr₀, heq⟩ := exists_prefixSum_decomp m₁ (lt_of_lt_of_le hs hL_le_sum)
      exact ⟨(i, r₀), hr₀, heq⟩
  let dec : ℕ → Fin m × ℕ := fun s ↦
    if hs : s < Lb then Classical.choose (hdec_s s hs) else (⟨0, hm_pos⟩, 0)
  have hdec_spec {s : ℕ} (hs : s < Lb) :
      (dec s).2 < m₁ (dec s).1 ∧ s = prefixSum m₁ (dec s).1.val + (dec s).2 := by
    simp only [dec, hs, ↓reduceDIte]
    exact Classical.choose_spec (hdec_s s hs)
  let f_lo : ℕ → ℕ := fun k ↦
    let j := k / Lb
    let s := k % Lb
    let z₁ := (j / 2 ^ L) / L
    let z₂ := (j / 2 ^ L) % L
    let t := j % 2 ^ L
    let i := (dec s).1
    let r₀ := (dec s).2
    let z'₁ := z₁ + c₁ i
    let z'₂ := z₂ + d₁ i
    let q := r₀ * twoThreeWeight (z₁, z₂) + t
    ((z'₁ * L + z'₂) * 2 ^ L + q) * m + i.val
  have hw_mem_slot {k : ℕ} (hk : k ∈ w_lo.support) :
      ∃ z ∈ S_in, k / Lb ∈ twoThreeSlot L z := by
    rw [Finsupp.mem_support_iff] at hk
    have hj_mem : k / Lb ∈ (twoThreeRealVec L (1 / p) S_in).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      apply hk
      dsimp only [w_lo]
      rw [smul_apply, smul_eq_mul, stretchBlock_apply hLb_pos, h0, mul_zero]
    rw [twoThreeRealVec_support hSin_sub] at hj_mem
    exact mem_biUnion.1 hj_mem
  have hf_lo_slot {k : ℕ} (hk : k ∈ w_lo.support) :
      ∃ z ∈ S_in,
        let s := k % Lb
        let i := (dec s).1
        let z' := (z.1 + c₁ i, z.2 + d₁ i)
        k / Lb ∈ twoThreeSlot L z ∧
        z' ∈ S_full ∧
        f_lo k / m ∈ twoThreeSlot L z' ∧
        f_lo k % m = i.val ∧
        ((f_lo k / m) / 2 ^ L) / L = z'.1 ∧
        ((f_lo k / m) / 2 ^ L) % L = z'.2 ∧
        (f_lo k / m) % 2 ^ L = (dec s).2 * twoThreeWeight z + (k / Lb) % 2 ^ L := by
    obtain ⟨z, hz, hj⟩ := hw_mem_slot hk
    have hzd := twoThreeSlot_decode (hSin_sub hz) hj
    set s := k % Lb
    have hs : s < Lb := Nat.mod_lt k hLb_pos
    set i := (dec s).1
    set r₀ := (dec s).2
    have hr₀ : r₀ < m₁ i := (hdec_spec hs).1
    set z' := (z.1 + c₁ i, z.2 + d₁ i)
    have hz'_full : z' ∈ S_full := (hshift_i i).1 (mem_image_of_mem _ hz)
    have hq_lt : r₀ * twoThreeWeight z + (k / Lb) % 2 ^ L < twoThreeWeight z' := by
      rw [twoThreeWeight_add]
      have h1 : (r₀ + 1) * twoThreeWeight z ≤ m₁ i * twoThreeWeight z :=
        Nat.mul_le_mul_right _ hr₀
      have h2 := hzd.2.2
      dsimp only [m₁] at h1
      nlinarith
    have hzeq : (((k / Lb) / 2 ^ L) / L, ((k / Lb) / 2 ^ L) % L) = z :=
      Prod.ext hzd.1 hzd.2.1
    set j' := (z'.1 * L + z'.2) * 2 ^ L + (r₀ * twoThreeWeight z + (k / Lb) % 2 ^ L)
    have hf_eq : f_lo k = j' * m + i.val := by
      dsimp only [f_lo, j', z', s, i, r₀]
      rw [hzd.1, hzd.2.1]
    have hj'_mem : j' ∈ twoThreeSlot L z' :=
      mem_twoThreeSlot_iff.2 ⟨_, hq_lt, rfl⟩
    have hj'_div : f_lo k / m = j' := by
      rw [hf_eq, mul_add_div_eq hm_pos i.isLt]
    have hj'_mod : f_lo k % m = i.val := by
      rw [hf_eq, mul_add_mod_eq i.isLt]
    have hzd' := twoThreeSlot_decode hz'_full hj'_mem
    have hq_2L : r₀ * twoThreeWeight z + (k / Lb) % 2 ^ L < 2 ^ L :=
      lt_trans hq_lt (twoThreeLattice_weight_lt hz'_full)
    have hj'_mod2L : j' % 2 ^ L = r₀ * twoThreeWeight z + (k / Lb) % 2 ^ L :=
      mul_add_mod_eq hq_2L
    refine ⟨z, hz, hj, hz'_full, hj'_div ▸ hj'_mem, hj'_mod, hj'_div ▸ hzd'.1, hj'_div ▸ hzd'.2.1,
      hj'_div ▸ hj'_mod2L⟩
  have hf_inj : Set.InjOn f_lo (w_lo.support : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨z₁, hz₁, hj₁, _, _, hmod₁, hfst₁, hsnd₁, hq₁⟩ := hf_lo_slot hk₁
    obtain ⟨z₂, hz₂, hj₂, _, _, hmod₂, hfst₂, hsnd₂, hq₂⟩ := hf_lo_slot hk₂
    dsimp only at hfst₁ hfst₂ hsnd₁ hsnd₂
    have hi : (dec (k₁ % Lb)).1 = (dec (k₂ % Lb)).1 := Fin.ext (by rw [← hmod₁, heq, hmod₂])
    have hz1_eq : z₁.1 = z₂.1 := by
      have h : z₁.1 + c₁ (dec (k₁ % Lb)).1 = z₂.1 + c₁ (dec (k₂ % Lb)).1 := by
        rw [← hfst₁, heq, hfst₂]
      rw [hi] at h; omega
    have hz2_eq : z₁.2 = z₂.2 := by
      have h : z₁.2 + d₁ (dec (k₁ % Lb)).1 = z₂.2 + d₁ (dec (k₂ % Lb)).1 := by
        rw [← hsnd₁, heq, hsnd₂]
      rw [hi] at h; omega
    have hz_eq : z₁ = z₂ := Prod.ext hz1_eq hz2_eq
    have hzd₁ := twoThreeSlot_decode (hSin_sub hz₁) hj₁
    have hzd₂ := twoThreeSlot_decode (hSin_sub hz₂) hj₂
    have hq_eq : (dec (k₁ % Lb)).2 * twoThreeWeight z₁ + (k₁ / Lb) % 2 ^ L =
        (dec (k₂ % Lb)).2 * twoThreeWeight z₁ + (k₂ / Lb) % 2 ^ L := by
      rw [← hq₁, heq, hq₂, ← hz_eq]
    have hW_pos : 0 < twoThreeWeight z₁ := twoThreeWeight_pos z₁
    have hr_eq : (dec (k₁ % Lb)).2 = (dec (k₂ % Lb)).2 := by
      have h1 : ((dec (k₁ % Lb)).2 * twoThreeWeight z₁ + (k₁ / Lb) % 2 ^ L) /
          twoThreeWeight z₁ = (dec (k₁ % Lb)).2 := by
        rw [mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt hzd₁.2.2, add_zero]
      have h2 : ((dec (k₂ % Lb)).2 * twoThreeWeight z₁ + (k₂ / Lb) % 2 ^ L) /
          twoThreeWeight z₁ = (dec (k₂ % Lb)).2 := by
        rw [mul_comm, Nat.mul_add_div hW_pos, Nat.div_eq_of_lt (hz_eq ▸ hzd₂.2.2), add_zero]
      rw [← h1, hq_eq, h2]
    have ht_eq : (k₁ / Lb) % 2 ^ L = (k₂ / Lb) % 2 ^ L := by
      rw [hr_eq] at hq_eq; omega
    have hs_eq : k₁ % Lb = k₂ % Lb := by
      rw [(hdec_spec (Nat.mod_lt k₁ hLb_pos)).2, (hdec_spec (Nat.mod_lt k₂ hLb_pos)).2, hi, hr_eq]
    have hj_eq : k₁ / Lb = k₂ / Lb := by
      have hrec (k : ℕ) (z : ℕ × ℕ) (hz : z ∈ S_in) (hj : k / Lb ∈ twoThreeSlot L z) :
          k / Lb = (z.1 * L + z.2) * 2 ^ L + (k / Lb) % 2 ^ L := by
        obtain ⟨r, hr, hjeq⟩ := mem_twoThreeSlot_iff.1 hj
        have hr2L : r < 2 ^ L := lt_trans hr (twoThreeLattice_weight_lt (hSin_sub hz))
        rw [← hjeq, mul_add_mod_eq hr2L]
      rw [hrec k₁ z₁ hz₁ hj₁, hrec k₂ z₂ hz₂ hj₂, hz_eq, ht_eq]
    rw [← Nat.div_add_mod k₁ Lb, ← Nat.div_add_mod k₂ Lb, hj_eq, hs_eq]
  have hf_le : ∀ k ∈ w_lo.support, w_lo k ≤ v_b (f_lo k) := by
    intro k hk
    obtain ⟨z, hz, hj, hz'_full, hj'_slot, hmod, _, _, _⟩ := hf_lo_slot hk
    set i := (dec (k % Lb)).1
    set z' := (z.1 + c₁ i, z.2 + d₁ i)
    have hw_val : w_lo k = (D : ℝ) ^ (-(1 / p)) * (twoThreeWeight z : ℝ) ^ (-(1 / p)) := by
      dsimp only [w_lo]
      rw [smul_apply, smul_eq_mul, stretchBlock_apply hLb_pos,
        twoThreeRealVec_apply_of_mem hSin_sub hz hj]
    have hv_val : v_b (f_lo k) = (twoThreeWeight z' : ℝ) ^ (-(1 / p)) * b i := by
      dsimp only [v_b]
      rw [contigBlock_apply ha_r_supp hm_pos, twoThreeRealVec_apply_of_mem Subset.rfl hz'_full
        hj'_slot]
      congr 1
      simp only [a_r, finToFinsupp_apply, hmod, i.isLt, ↓reduceDIte]
    rw [hw_val, hv_val]
    have hwt' : (twoThreeWeight z' : ℝ) = (m₁ i : ℝ) * (twoThreeWeight z : ℝ) := by
      dsimp only [z', m₁]; rw [twoThreeWeight_add]; push_cast; rfl
    rw [hwt', Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hm1_pos : (0 : ℝ) < (m₁ i : ℝ) := Nat.cast_pos.2 (by positivity)
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
    have hbi_pos : 0 < b i := by
      by_contra h0
      have hbi0 : b i = 0 := le_antisymm (not_lt.1 h0) (hb_nn i)
      have hlo := hb_lo i
      rw [hbi0, Real.zero_rpow hp_pos.ne', mul_zero] at hlo
      have : (0 : ℝ) < ((2 ^ c₁ i * 3 ^ d₁ i : ℕ) : ℝ) := Nat.cast_pos.2 (by positivity)
      linarith
    have hstep : (m₁ i : ℝ) ^ (1 / p) ≤ (D : ℝ) ^ (1 / p) * b i := by
      have h1 := Real.rpow_le_rpow hm1_pos.le (hb_lo i) (by positivity : 0 ≤ 1 / p)
      rwa [Real.mul_rpow hD_pos.le (Real.rpow_nonneg hbi_pos.le p),
        ← Real.rpow_mul hbi_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hD_pos.le, Real.rpow_neg hm1_pos.le, inv_mul_eq_div,
      le_div_iff₀ (Real.rpow_pos_of_pos hm1_pos _), mul_comm, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
    linarith
  have hmain := le_of_injOn_ofRealVec_of_isSymmetric ν hsym hw_lo_nn hv_b_nn hf_inj hf_le
  rw [hv_b_ofReal] at hmain
  have hw_eval : ν (ofRealVec 𝕜 w_lo) =
      (D : ℝ) ^ (-(1 / p)) * (Lb : ℝ) ^ (1 / p) *
        ν (twoThreeVec 𝕜 L (1 / p) (S_in.image fun z ↦ (z.1 + cL, z.2 + dL))) := by
    have hof : ofRealVec 𝕜 w_lo =
        (((D : ℝ) ^ (-(1 / p)) : ℝ) : 𝕜) •
          stretchBlock Lb (twoThreeVec 𝕜 L (1 / p) S_in) := by
      ext k
      rw [ofRealVec_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        RCLike.ofReal_mul, stretchBlock_apply hLb_pos, stretchBlock_apply hLb_pos,
        twoThreeVec_eq_ofRealVec, ofRealVec_apply]
    rw [hof, ν.smul, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hD) _),
      ν.stretchBlock_twoThreeVec (1 / p) hSin_sub hshift_L.1]
    ring
  rw [hw_eval] at hmain
  rw [ν.interleaveNorm_apply u hu0 ha_k_supp hm_pos, le_div_iff₀ hu0]
  have hrat : (1 + ε₁) ^ (-(2 / p)) ≤ (D : ℝ) ^ (-(1 / p)) * (Lb : ℝ) ^ (1 / p) := by
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
    have h1 := Real.rpow_le_rpow (by positivity) hL_ge (by positivity : 0 ≤ 1 / p)
    rw [Real.mul_rpow (by positivity) hD_pos.le, ← Real.rpow_mul h1e_pos.le] at h1
    have hexp : (-2 : ℝ) * (1 / p) = -(2 / p) := by ring
    rw [hexp] at h1
    rw [Real.rpow_neg hD_pos.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
    exact h1
  have h1e_nn : 0 ≤ (1 + ε₁) ^ (-(2 / p)) := by positivity
  by_cases hε₂_le : ε₂ ≤ 1
  · calc (1 + ε₁) ^ (-(2 / p)) * (1 - ε₂) * ν u
        = (1 + ε₁) ^ (-(2 / p)) * ((1 - ε₂) * ν u) := by ring
      _ ≤ ((D : ℝ) ^ (-(1 / p)) * (Lb : ℝ) ^ (1 / p)) *
            ν (twoThreeVec 𝕜 L (1 / p) (S_in.image fun z ↦ (z.1 + cL, z.2 + dL))) :=
          mul_le_mul hrat hshift_L.2.2.1 (by nlinarith [hu0]) (by positivity)
      _ = (D : ℝ) ^ (-(1 / p)) * (Lb : ℝ) ^ (1 / p) *
            ν (twoThreeVec 𝕜 L (1 / p) (S_in.image fun z ↦ (z.1 + cL, z.2 + dL))) := by ring
      _ ≤ ν (contigBlock m (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) u) := hmain
  · have hneg : (1 + ε₁) ^ (-(2 / p)) * (1 - ε₂) * ν u ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1e_nn (by linarith)) hu0.le
    exact hneg.trans (ν.nonneg _)

private lemma sliceMap_mapDomain_apply {α : Type*} [AddCommMonoid α] {m : ℕ} (hm : 0 < m)
    (f : ℕ →₀ α) (i : Fin m) (k : ℕ) :
    f.mapDomain (fun j ↦ j * m + i.val) k = if k % m = i.val then f (k / m) else 0 := by
  have hinj : Function.Injective (fun j : ℕ ↦ j * m + i.val) := fun j₁ j₂ h ↦ by
    have := Nat.add_right_cancel h
    exact Nat.eq_of_mul_eq_mul_right hm this
  by_cases hmod : k % m = i.val
  · simp only [hmod, ↓reduceIte]
    have hk : (k / m) * m + i.val = k := by rw [← hmod, mul_comm, Nat.div_add_mod]
    conv_lhs => rw [← hk]
    exact Finsupp.mapDomain_apply_of_injective hinj f (k / m)
  · simp only [hmod, ↓reduceIte]
    refine Finsupp.mapDomain_of_notMem_range f k ?_
    rintro ⟨j, hj⟩
    apply hmod
    rw [← hj]; exact mul_add_mod_eq i.isLt

/-- Upper bound for `ν.interleaveNorm u_full` at a positive `b : Fin m → ℝ` from a `2^c 3^d`
upper sandwich via slice decomposition, `le_of_injOn_ofRealVec_of_isSymmetric`, and
`stretchBlock_twoThreeVec`. -/
lemma interleaveNorm_pos_upper_of_sandwich (ν : SpreadingNorm 𝕜)
    (hsym : ν.IsSymmetric) {p ε₁ ε₂ : ℝ} (hp : 1 ≤ p) (hε₁ : 0 < ε₁)
    {m r T D cU dU : ℕ} (hm : 1 ≤ m) (_hr : 1 ≤ r) (hT : 1 ≤ T) (hD : 0 < D)
    (b : Fin m → ℝ) (hb_nn : ∀ i, 0 ≤ b i) (hb_le1 : ∀ i, b i ≤ 1)
    (c₂ d₂ : Fin m → ℕ)
    (hc₂_le : ∀ i, c₂ i + 2 * d₂ i ≤ T) (hcU_le : cU + 2 * dU ≤ T)
    (hb_hi : ∀ i, (D : ℝ) * (b i) ^ p ≤ ((2 ^ c₂ i * 3 ^ d₂ i : ℕ) : ℝ))
    (hsum_le_U : ∑ i : Fin m, 2 ^ c₂ i * 3 ^ d₂ i ≤ 2 ^ cU * 3 ^ dU)
    (hU_le : ((2 ^ cU * 3 ^ dU : ℕ) : ℝ) ≤ (1 + ε₁) ^ (2 : ℝ) * (D : ℝ))
    (hbd :
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.1 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        ((twoThreeLattice ((r + 1) * T)).filter fun z ↦ z.2 < T)) +
      ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p)
        (twoThreeLattice ((r + 1) * T) \ twoThreeLattice (r * T))) ≤
        ε₂ * ν (twoThreeVec 𝕜 ((r + 1) * T) (1 / p) (twoThreeLattice ((r + 1) * T)))) :
    let L := (r + 1) * T
    let u := twoThreeVec 𝕜 L (1 / p) (twoThreeLattice L)
    ∀ (hu0 : 0 < ν u),
      ν.interleaveNorm u hu0 (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) ≤
        (1 + ε₁) ^ (2 / p) + (m : ℝ) * ε₂ := by
  intro L u hu0
  have hp_pos : 0 < p := by linarith
  have h1e_pos : 0 < 1 + ε₁ := by linarith
  have hm_pos : 0 < m := by omega
  have hL_pos : 0 < L := by dsimp only [L]; nlinarith
  have h2L_pos : 0 < 2 ^ L := by positivity
  let S_in := twoThreeLattice (r * T)
  let S_full := twoThreeLattice L
  have hSin_sub : S_in ⊆ S_full := twoThreeLattice_mono (Nat.mul_le_mul_right T (Nat.le_succ r))
  let m₂ : Fin m → ℕ := fun i ↦ 2 ^ c₂ i * 3 ^ d₂ i
  let Ub : ℕ := 2 ^ cU * 3 ^ dU
  have hUb_pos : 0 < Ub := by positivity
  let S_sh : Fin m → Finset (ℕ × ℕ) := fun i ↦
    S_in.image fun z : ℕ × ℕ ↦ (z.1 + c₂ i, z.2 + d₂ i)
  have hshift_i (i : Fin m) := twoThree_shift_norm_bounds ν (γ := 1 / p) (hc₂_le i) hbd
  have hshift_U := twoThree_shift_norm_bounds ν (γ := 1 / p) hcU_le hbd
  let sliceMap : Fin m → ℕ → ℕ := fun i j ↦ j * m + i.val
  have hslice_sm (i : Fin m) : StrictMono (sliceMap i) := fun j₁ j₂ h ↦ by
    dsimp only [sliceMap]; nlinarith
  let v_main : ℕ →₀ ℝ :=
    ∑ i : Fin m, (b i) • (twoThreeRealVec L (1 / p) (S_sh i)).mapDomain (sliceMap i)
  let v_err : ℕ →₀ 𝕜 :=
    ∑ i : Fin m, ((b i : ℝ) : 𝕜) •
      (twoThreeVec 𝕜 L (1 / p) (S_full \ S_sh i)).mapDomain (sliceMap i)
  have ha_k_supp : (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)).support ⊆ range m :=
    finToFinsupp_support_subset _
  have hdecomp : contigBlock m (finToFinsupp fun i : Fin m ↦ ((b i : ℝ) : 𝕜)) u =
      ofRealVec 𝕜 v_main + v_err := by
    ext k
    rw [contigBlock_apply ha_k_supp hm_pos, add_apply, ofRealVec_apply]
    set i₀ : Fin m := ⟨k % m, Nat.mod_lt k hm_pos⟩
    have hv_m : v_main k = b i₀ * twoThreeRealVec L (1 / p) (S_sh i₀) (k / m) := by
      dsimp only [v_main]
      rw [sum_apply, Finset.sum_eq_single i₀]
      · rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]; simp [i₀]
      · intro i _ hne
        rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]
        have : k % m ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ i₀) h
    have hv_e : v_err k =
        ((b i₀ : ℝ) : 𝕜) * twoThreeVec 𝕜 L (1 / p) (S_full \ S_sh i₀) (k / m) := by
      dsimp only [v_err]
      rw [sum_apply, Finset.sum_eq_single i₀]
      · rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]; simp [i₀]
      · intro i _ hne
        rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]
        have : k % m ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ i₀) h
    rw [hv_m, hv_e, RCLike.ofReal_mul, ← ofRealVec_apply (𝕜 := 𝕜), ← twoThreeVec_eq_ofRealVec,
      ← mul_add, ← add_apply, twoThreeVec_add_sdiff L (1 / p) (hshift_i i₀).1]
    simp only [finToFinsupp_apply, i₀, Nat.mod_lt k hm_pos, ↓reduceDIte]
    ring
  have herr_le : ν v_err ≤ (m : ℝ) * ε₂ * ν u := by
    dsimp only [v_err]
    calc ν (∑ i : Fin m, ((b i : ℝ) : 𝕜) •
          (twoThreeVec 𝕜 L (1 / p) (S_full \ S_sh i)).mapDomain (sliceMap i))
        ≤ ∑ i : Fin m, ν (((b i : ℝ) : 𝕜) •
            (twoThreeVec 𝕜 L (1 / p) (S_full \ S_sh i)).mapDomain (sliceMap i)) :=
          ν.sum_le _ _
      _ = ∑ i : Fin m, b i * ν (twoThreeVec 𝕜 L (1 / p) (S_full \ S_sh i)) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [ν.smul, RCLike.norm_ofReal, abs_of_nonneg (hb_nn i), ν.spreading (hslice_sm i)]
      _ ≤ ∑ _i : Fin m, (1 * (ε₂ * ν u)) := by
          refine sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul (hb_le1 i) (hshift_i i).2.1 (ν.nonneg _) zero_le_one
      _ = (m : ℝ) * ε₂ * ν u := by simp [mul_assoc]
  let w_hi : ℕ →₀ ℝ :=
    ((D : ℝ) ^ (-(1 / p))) • stretchBlock Ub (twoThreeRealVec L (1 / p) S_in)
  have hvm_nn : ∀ k, 0 ≤ v_main k := fun k ↦ by
    set i₀ : Fin m := ⟨k % m, Nat.mod_lt k hm_pos⟩
    have hv_m : v_main k = b i₀ * twoThreeRealVec L (1 / p) (S_sh i₀) (k / m) := by
      dsimp only [v_main]
      rw [sum_apply, Finset.sum_eq_single i₀]
      · rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]; simp [i₀]
      · intro i _ hne
        rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]
        have : k % m ≠ i.val := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ i₀) h
    rw [hv_m]
    exact mul_nonneg (hb_nn i₀) (twoThreeRealVec_nonneg L (1 / p) _ _)
  have hwh_nn : ∀ k, 0 ≤ w_hi k := fun k ↦ by
    dsimp only [w_hi]
    rw [smul_apply, smul_eq_mul, stretchBlock_apply hUb_pos]
    exact mul_nonneg (by positivity) (twoThreeRealVec_nonneg L (1 / p) S_in _)
  let f_hi : ℕ → ℕ := fun k ↦
    let i : Fin m := ⟨k % m, Nat.mod_lt k hm_pos⟩
    let j' := k / m
    let z'₁ := (j' / 2 ^ L) / L
    let z'₂ := (j' / 2 ^ L) % L
    let q := j' % 2 ^ L
    let z := (z'₁ - c₂ i, z'₂ - d₂ i)
    let W := twoThreeWeight z
    let r₀ := q / W
    let t := q % W
    let s := prefixSum m₂ i.val + r₀
    let j_in := (z.1 * L + z.2) * 2 ^ L + t
    j_in * Ub + s
  have hvm_slot {k : ℕ} (hk : k ∈ v_main.support) :
      let i : Fin m := ⟨k % m, Nat.mod_lt k hm_pos⟩
      ∃ z ∈ S_in,
        let z' := (z.1 + c₂ i, z.2 + d₂ i)
        k / m ∈ twoThreeSlot L z' ∧
        v_main k = b i * (twoThreeWeight z' : ℝ) ^ (-(1 / p)) ∧
        f_hi k / Ub ∈ twoThreeSlot L z ∧
        f_hi k % Ub = prefixSum m₂ i.val + ((k / m) % 2 ^ L) / twoThreeWeight z ∧
        ((k / m) % 2 ^ L) / twoThreeWeight z < m₂ i ∧
        ((f_hi k / Ub) / 2 ^ L) / L = z.1 ∧
        ((f_hi k / Ub) / 2 ^ L) % L = z.2 ∧
        (f_hi k / Ub) % 2 ^ L = ((k / m) % 2 ^ L) % twoThreeWeight z := by
    intro i
    have hv_m : v_main k = b i * twoThreeRealVec L (1 / p) (S_sh i) (k / m) := by
      dsimp only [v_main]
      rw [sum_apply, Finset.sum_eq_single i]
      · rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]; simp [i]
      · intro i' _ hne
        rw [smul_apply, smul_eq_mul, sliceMap_mapDomain_apply hm_pos]
        have : k % m ≠ i'.val := fun h ↦ hne (Fin.ext h.symm)
        simp [this]
      · intro h; exact absurd (mem_univ i) h
    have hj'_supp : k / m ∈ (twoThreeRealVec L (1 / p) (S_sh i)).support := by
      rw [Finsupp.mem_support_iff] at hk ⊢
      intro h0; apply hk; rw [hv_m, h0, mul_zero]
    rw [twoThreeRealVec_support (hshift_i i).1] at hj'_supp
    obtain ⟨z', hz', hj'_slot⟩ := mem_biUnion.1 hj'_supp
    obtain ⟨z, hz_in, rfl⟩ := mem_image.1 hz'
    have hz'_full : (z.1 + c₂ i, z.2 + d₂ i) ∈ S_full := (hshift_i i).1 hz'
    have hzd' := twoThreeSlot_decode hz'_full hj'_slot
    have hW_pos : 0 < twoThreeWeight z := twoThreeWeight_pos z
    set q := (k / m) % 2 ^ L
    have hq_lt : q < m₂ i * twoThreeWeight z := by
      have h := hzd'.2.2; rwa [twoThreeWeight_add] at h
    have hr₀_lt : q / twoThreeWeight z < m₂ i :=
      (Nat.div_lt_iff_lt_mul hW_pos).2 (by simpa [mul_comm] using hq_lt)
    have ht_lt : q % twoThreeWeight z < twoThreeWeight z := Nat.mod_lt q hW_pos
    have hs_lt : prefixSum m₂ i.val + q / twoThreeWeight z < Ub :=
      lt_of_lt_of_le (prefixSum_lt_sum m₂ hr₀_lt) hsum_le_U
    set j_in := (z.1 * L + z.2) * 2 ^ L + q % twoThreeWeight z
    have hsub1 : ((k / m) / 2 ^ L) / L - c₂ i = z.1 := by rw [hzd'.1]; omega
    have hsub2 : ((k / m) / 2 ^ L) % L - d₂ i = z.2 := by rw [hzd'.2.1]; omega
    have hf_eq : f_hi k = j_in * Ub + (prefixSum m₂ i.val + q / twoThreeWeight z) := by
      dsimp only [f_hi, j_in, q, i]
      rw [hsub1, hsub2]
    have hjin_slot : j_in ∈ twoThreeSlot L z := mem_twoThreeSlot_iff.2 ⟨_, ht_lt, rfl⟩
    have hzd_in := twoThreeSlot_decode (hSin_sub hz_in) hjin_slot
    have ht_2L : q % twoThreeWeight z < 2 ^ L :=
      lt_trans ht_lt (twoThreeLattice_weight_lt (hSin_sub hz_in))
    have hf_div : f_hi k / Ub = j_in := by rw [hf_eq, mul_add_div_eq hUb_pos hs_lt]
    have hf_mod : f_hi k % Ub = prefixSum m₂ i.val + q / twoThreeWeight z := by
      rw [hf_eq, mul_add_mod_eq hs_lt]
    refine ⟨z, hz_in, hj'_slot, ?_, hf_div ▸ hjin_slot, hf_mod, hr₀_lt, hf_div ▸ hzd_in.1,
      hf_div ▸ hzd_in.2.1, ?_⟩
    · rw [hv_m, twoThreeRealVec_apply_of_mem (hshift_i i).1 hz' hj'_slot]
    · rw [hf_div]; exact mul_add_mod_eq ht_2L
  have hf_inj : Set.InjOn f_hi (v_main.support : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    obtain ⟨z₁, hz₁, hj₁, _, _, hmod₁, hr₁, hfst₁, hsnd₁, ht₁⟩ := hvm_slot hk₁
    obtain ⟨z₂, hz₂, hj₂, _, _, hmod₂, hr₂, hfst₂, hsnd₂, ht₂⟩ := hvm_slot hk₂
    have hs_eq : prefixSum m₂ (⟨k₁ % m, Nat.mod_lt k₁ hm_pos⟩ : Fin m).val +
        ((k₁ / m) % 2 ^ L) / twoThreeWeight z₁ =
        prefixSum m₂ (⟨k₂ % m, Nat.mod_lt k₂ hm_pos⟩ : Fin m).val +
        ((k₂ / m) % 2 ^ L) / twoThreeWeight z₂ := by
      rw [← hmod₁, heq, hmod₂]
    obtain ⟨hi_eq, hr_eq⟩ := prefixSum_unique m₂ hr₁ hr₂ hs_eq
    have hkm_eq : k₁ % m = k₂ % m := congrArg Fin.val hi_eq
    have hz_eq : z₁ = z₂ := Prod.ext (by rw [← hfst₁, heq, hfst₂]) (by rw [← hsnd₁, heq, hsnd₂])
    have ht_eq : ((k₁ / m) % 2 ^ L) % twoThreeWeight z₁ =
        ((k₂ / m) % 2 ^ L) % twoThreeWeight z₁ := by
      rw [← ht₁, heq, ht₂, ← hz_eq]
    have hq_eq : (k₁ / m) % 2 ^ L = (k₂ / m) % 2 ^ L := by
      rw [← Nat.div_add_mod ((k₁ / m) % 2 ^ L) (twoThreeWeight z₁),
        ← Nat.div_add_mod ((k₂ / m) % 2 ^ L) (twoThreeWeight z₁), hr_eq, hz_eq, ← hz_eq, ht_eq]
    have hj_eq : k₁ / m = k₂ / m := by
      have hrec (k : ℕ) (z : ℕ × ℕ) (hz : z ∈ S_in)
          (hj : k / m ∈ twoThreeSlot L (z.1 + c₂ ⟨k % m, Nat.mod_lt k hm_pos⟩,
            z.2 + d₂ ⟨k % m, Nat.mod_lt k hm_pos⟩)) :
          k / m = ((z.1 + c₂ ⟨k % m, Nat.mod_lt k hm_pos⟩) * L +
            (z.2 + d₂ ⟨k % m, Nat.mod_lt k hm_pos⟩)) * 2 ^ L + (k / m) % 2 ^ L := by
        obtain ⟨r, hr, hjeq⟩ := mem_twoThreeSlot_iff.1 hj
        have hz' : (z.1 + c₂ ⟨k % m, Nat.mod_lt k hm_pos⟩,
            z.2 + d₂ ⟨k % m, Nat.mod_lt k hm_pos⟩) ∈ S_full :=
          (hshift_i _).1 (mem_image_of_mem _ hz)
        have hr2L : r < 2 ^ L := lt_trans hr (twoThreeLattice_weight_lt hz')
        rw [← hjeq, mul_add_mod_eq hr2L]
      rw [hrec k₁ z₁ hz₁ hj₁, hrec k₂ z₂ hz₂ hj₂, hz_eq, hi_eq, hq_eq]
    rw [← Nat.div_add_mod k₁ m, ← Nat.div_add_mod k₂ m, hj_eq, hkm_eq]
  have hf_le : ∀ k ∈ v_main.support, v_main k ≤ w_hi (f_hi k) := by
    intro k hk
    obtain ⟨z, hz_in, _, hvm_val, hjin_slot, _, _, _, _, _⟩ := hvm_slot hk
    set i : Fin m := ⟨k % m, Nat.mod_lt k hm_pos⟩
    rw [hvm_val]
    have hwh_val : w_hi (f_hi k) =
        (D : ℝ) ^ (-(1 / p)) * (twoThreeWeight z : ℝ) ^ (-(1 / p)) := by
      dsimp only [w_hi]
      rw [smul_apply, smul_eq_mul, stretchBlock_apply hUb_pos,
        twoThreeRealVec_apply_of_mem hSin_sub hz_in hjin_slot]
    rw [hwh_val]
    have hwt' : (twoThreeWeight (z.1 + c₂ i, z.2 + d₂ i) : ℝ) =
        (m₂ i : ℝ) * (twoThreeWeight z : ℝ) := by
      dsimp only [m₂]; rw [twoThreeWeight_add]; push_cast; rfl
    rw [hwt', Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hm2_pos : (0 : ℝ) < (m₂ i : ℝ) := Nat.cast_pos.2 (by positivity)
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
    have hstep : (D : ℝ) ^ (1 / p) * b i ≤ (m₂ i : ℝ) ^ (1 / p) := by
      have h1 := Real.rpow_le_rpow (mul_nonneg hD_pos.le (Real.rpow_nonneg (hb_nn i) p))
        (hb_hi i) (by positivity : 0 ≤ 1 / p)
      rwa [Real.mul_rpow hD_pos.le (Real.rpow_nonneg (hb_nn i) p),
        ← Real.rpow_mul (hb_nn i), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hm2_pos.le, Real.rpow_neg hD_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos hm2_pos _), mul_comm, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
    linarith
  have hmain := le_of_injOn_ofRealVec_of_isSymmetric ν hsym hvm_nn hwh_nn hf_inj hf_le
  have hwh_eval : ν (ofRealVec 𝕜 w_hi) ≤ (1 + ε₁) ^ (2 / p) * ν u := by
    have hof : ofRealVec 𝕜 w_hi =
        (((D : ℝ) ^ (-(1 / p)) : ℝ) : 𝕜) •
          stretchBlock Ub (twoThreeVec 𝕜 L (1 / p) S_in) := by
      ext k
      rw [ofRealVec_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        RCLike.ofReal_mul, stretchBlock_apply hUb_pos, stretchBlock_apply hUb_pos,
        twoThreeVec_eq_ofRealVec, ofRealVec_apply]
    rw [hof, ν.smul, RCLike.norm_ofReal, abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hD) _),
      ν.stretchBlock_twoThreeVec (1 / p) hSin_sub hshift_U.1]
    have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.2 hD
    have hrat : (D : ℝ) ^ (-(1 / p)) * (Ub : ℝ) ^ (1 / p) ≤ (1 + ε₁) ^ (2 / p) := by
      have h1 := Real.rpow_le_rpow (Nat.cast_nonneg Ub) hU_le (by positivity : 0 ≤ 1 / p)
      rw [Real.mul_rpow (by positivity) hD_pos.le, ← Real.rpow_mul h1e_pos.le] at h1
      have hexp : (2 : ℝ) * (1 / p) = 2 / p := by ring
      rw [hexp] at h1
      rw [Real.rpow_neg hD_pos.le, inv_mul_eq_div, div_le_iff₀ (Real.rpow_pos_of_pos hD_pos _)]
      linarith
    calc (D : ℝ) ^ (-(1 / p)) * ((Ub : ℝ) ^ (1 / p) *
            ν (twoThreeVec 𝕜 L (1 / p) (S_in.image fun z ↦ (z.1 + cU, z.2 + dU))))
        = ((D : ℝ) ^ (-(1 / p)) * (Ub : ℝ) ^ (1 / p)) *
            ν (twoThreeVec 𝕜 L (1 / p) (S_in.image fun z ↦ (z.1 + cU, z.2 + dU))) := by ring
      _ ≤ (1 + ε₁) ^ (2 / p) * ν u :=
          mul_le_mul hrat hshift_U.2.2.2 (ν.nonneg _) (by positivity)
  rw [ν.interleaveNorm_apply u hu0 ha_k_supp hm_pos, div_le_iff₀ hu0, hdecomp]
  have htri := ν.triangle (ofRealVec 𝕜 v_main) v_err
  nlinarith

end LatticeApprox

end TauCeti

end

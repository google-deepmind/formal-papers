module

public import PaperLib.Analysis.BanachLocalTheory.SpreadingModel

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Log

/-!
# Order-Embedding Helpers and Base-2 `2^a 3^b` Lattice Vectors

This module provides reusable infrastructure for Krivine's finite representability theorem
(multiplicative stabilization and `ℓ_p` extraction for spreading models):
1. Order-embedding spreading lemmas (`SpreadingNorm.eq_of_orderIso_support`,
   `SpreadingNorm.contigBlock_eq_of_orderIso_support`, `SpreadingNorm.le_of_orderEmb_ofRealVec`),
   block-norm bounds (`SpreadingNorm.contigBlock_le_sum_mul`, `SpreadingNorm.stretchBlock_le_mul`,
   `SpreadingNorm.stretchBlock_mono`), and multiplicative `2^c 3^d` approximation
   (`exists_two_three_approx`, `exists_two_three_sandwich`).
2. Base-2 `2^a 3^b` lattice constructions (`twoThreeWeight`, `twoThreeLattice`, `twoThreeSlot`,
   `twoThreeRealVec`, `twoThreeVec`) with lexicographic slot layout, edge and shell cotype bounds,
   and exact stretch-shift identities.
-/

public section

noncomputable section

open Finset Real
open scoped BigOperators NNReal

namespace TauCeti

private lemma mul_add_div_eq {M i r : ℕ} (hM : 0 < M) (hr : r < M) : (i * M + r) / M = i := by
  rw [mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hr, add_zero]

private lemma mul_add_mod_eq {M i r : ℕ} (hr : r < M) : (i * M + r) % M = r := by
  rw [Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hr]

/-! ### Section 1: Order-embedding spreading helpers and `2^c 3^d` approximation -/

section OrderEmbAndTwoThree

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Two finitely supported vectors whose supports are related by a strictly increasing bijection
preserving coordinates have identical spreading norm. -/
lemma SpreadingNorm.eq_of_orderIso_support (μ : SpreadingNorm 𝕜) {u₁ u₂ : ℕ →₀ 𝕜}
    {f : ℕ → ℕ} (hf : StrictMonoOn f (u₁.support : Set ℕ))
    (himg : u₁.support.image f = u₂.support)
    (hval : ∀ k ∈ u₁.support, u₂ (f k) = u₁ k) :
    μ u₁ = μ u₂ := by
  let S₁ := u₁.support
  let S₂ := u₂.support
  have hcard : S₁.card = S₂.card := by
    dsimp only [S₁, S₂]
    rw [← himg]
    exact (card_image_of_injOn hf.injOn).symm
  let e₁ : Fin S₁.card ↪o ℕ := S₁.orderEmbOfFin rfl
  let e₂ : Fin S₂.card ↪o ℕ := S₂.orderEmbOfFin rfl
  have hfe : ∀ i : Fin S₁.card, f (e₁ i) = e₂ (Fin.cast hcard i) := by
    have huniq := Finset.orderEmbOfFin_unique (s := S₂) rfl
      (f := fun i : Fin S₂.card ↦ f (e₁ (Fin.cast hcard.symm i)))
      (fun i ↦ by
        have hmem : f (e₁ (Fin.cast hcard.symm i)) ∈ u₁.support.image f :=
          mem_image_of_mem f (orderEmbOfFin_mem S₁ rfl _)
        rwa [himg] at hmem)
      (fun i j hij ↦ hf (orderEmbOfFin_mem S₁ rfl _) (orderEmbOfFin_mem S₁ rfl _)
        (e₁.strictMono (by simpa using hij)))
    intro i
    have h1 := congrFun huniq (Fin.cast hcard i)
    simpa [e₂] using h1
  let φ₁ : ℕ → ℕ := fun n ↦ if h : n < S₁.card then e₁ ⟨n, h⟩ else S₁.sup id + 1 + n
  let φ₂ : ℕ → ℕ := fun n ↦ if h : n < S₂.card then e₂ ⟨n, h⟩ else S₂.sup id + 1 + n
  have hφ₁ : StrictMono φ₁ := fun a b hab ↦ by
    dsimp [φ₁]
    split_ifs with ha hb hb
    · exact e₁.strictMono (Fin.mk_lt_mk.2 hab)
    · have hle : e₁ ⟨a, ha⟩ ≤ S₁.sup id := le_sup (f := id) (orderEmbOfFin_mem S₁ rfl _)
      omega
    · omega
    · omega
  have hφ₂ : StrictMono φ₂ := fun a b hab ↦ by
    dsimp [φ₂]
    split_ifs with ha hb hb
    · exact e₂.strictMono (Fin.mk_lt_mk.2 hab)
    · have hle : e₂ ⟨a, ha⟩ ≤ S₂.sup id := le_sup (f := id) (orderEmbOfFin_mem S₂ rfl _)
      omega
    · omega
    · omega
  let v : ℕ →₀ 𝕜 := ∑ i : Fin S₁.card, u₁ (e₁ i) • Finsupp.single i.val (1 : 𝕜)
  have hv_apply (n : ℕ) : v n = if h : n < S₁.card then u₁ (e₁ ⟨n, h⟩) else 0 := by
    simp only [v, sum_apply, smul_apply, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hn
    · rw [Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro i _ hne; simp [Fin.ext_iff.not.1 hne.symm]
      · intro h; exact absurd (mem_univ _) h
    · refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [show n ≠ (i : ℕ) by omega]
  have hmap₁ : v.mapDomain φ₁ = u₁ := by
    ext k
    by_cases hk : k ∈ S₁
    · have hk' : k ∈ Set.range e₁ := by rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨⟨i, hi⟩, rfl⟩ := hk'
      have hφi : φ₁ i = e₁ ⟨i, hi⟩ := by simp [φ₁, hi]
      rw [← hφi, Finsupp.mapDomain_apply_of_injective hφ₁.injective, hv_apply]
      simp [hi, hφi]
    · by_cases hrange : k ∈ Set.range φ₁
      · obtain ⟨i, rfl⟩ := hrange
        rw [Finsupp.mapDomain_apply_of_injective hφ₁.injective, hv_apply]
        have hi_ge : ¬i < S₁.card := fun hi ↦ by
          have hmem : e₁ ⟨i, hi⟩ ∈ S₁ := orderEmbOfFin_mem S₁ rfl ⟨i, hi⟩
          have hφi : φ₁ i = e₁ ⟨i, hi⟩ := by simp [φ₁, hi]
          exact hk (hφi.symm ▸ hmem)
        simp only [hi_ge, ↓reduceDIte]
        exact (Finsupp.notMem_support_iff.1 hk).symm
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hrange]
        exact (Finsupp.notMem_support_iff.1 hk).symm
  have hmap₂ : v.mapDomain φ₂ = u₂ := by
    ext k
    by_cases hk : k ∈ S₂
    · have hk' : k ∈ Set.range e₂ := by rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨⟨i, hi⟩, rfl⟩ := hk'
      have hi₁ : i < S₁.card := hcard ▸ hi
      have hφi : φ₂ i = e₂ ⟨i, hi⟩ := by simp [φ₂, hi]
      rw [← hφi, Finsupp.mapDomain_apply_of_injective hφ₂.injective, hv_apply]
      simp only [hi₁, ↓reduceDIte]
      have hfe' : f (e₁ ⟨i, hi₁⟩) = e₂ ⟨i, hi⟩ := hfe ⟨i, hi₁⟩
      rw [hφi, ← hfe', hval _ (orderEmbOfFin_mem S₁ rfl _)]
    · by_cases hrange : k ∈ Set.range φ₂
      · obtain ⟨i, rfl⟩ := hrange
        rw [Finsupp.mapDomain_apply_of_injective hφ₂.injective, hv_apply]
        have hi_ge : ¬i < S₁.card := fun hi ↦ by
          have hi₂ : i < S₂.card := hcard ▸ hi
          have hmem : e₂ ⟨i, hi₂⟩ ∈ S₂ := orderEmbOfFin_mem S₂ rfl ⟨i, hi₂⟩
          have hφi : φ₂ i = e₂ ⟨i, hi₂⟩ := by simp [φ₂, hi₂]
          exact hk (hφi.symm ▸ hmem)
        simp only [hi_ge, ↓reduceDIte]
        exact (Finsupp.notMem_support_iff.1 hk).symm
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hrange]
        exact (Finsupp.notMem_support_iff.1 hk).symm
  rw [← hmap₁, ← hmap₂, μ.spreading hφ₁, μ.spreading hφ₂]

/-- Interleaving preserves equality under strictly increasing support bijections. -/
lemma SpreadingNorm.contigBlock_eq_of_orderIso_support (μ : SpreadingNorm 𝕜) {n : ℕ} {a : ℕ →₀ 𝕜}
    (ha : a.support ⊆ range n) (hn : 0 < n) {u₁ u₂ : ℕ →₀ 𝕜} {f : ℕ → ℕ}
    (hf : StrictMonoOn f (u₁.support : Set ℕ))
    (himg : u₁.support.image f = u₂.support)
    (hval : ∀ k ∈ u₁.support, u₂ (f k) = u₁ k) :
    μ (contigBlock n a u₁) = μ (contigBlock n a u₂) := by
  let g : ℕ → ℕ := fun k ↦ f (k / n) * n + k % n
  have hmem_div : ∀ k ∈ (contigBlock n a u₁).support, k / n ∈ u₁.support := by
    intro k hk
    rw [Finsupp.mem_support_iff, contigBlock_apply ha hn] at hk
    exact Finsupp.mem_support_iff.2 fun h0 ↦ hk (by simp [h0])
  refine μ.eq_of_orderIso_support (f := g) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ hlt
    have hd₁ : k₁ / n ∈ u₁.support := hmem_div k₁ hk₁
    have hd₂ : k₂ / n ∈ u₁.support := hmem_div k₂ hk₂
    have hr₁ : k₁ % n < n := Nat.mod_lt k₁ hn
    have hr₂ : k₂ % n < n := Nat.mod_lt k₂ hn
    dsimp only [g]
    rcases lt_or_eq_of_le (Nat.div_le_div_right (c := n) hlt.le) with hdiv | hdiv
    · have hf_lt : f (k₁ / n) < f (k₂ / n) := hf hd₁ hd₂ hdiv
      have hmul : (f (k₁ / n) + 1) * n ≤ f (k₂ / n) * n := Nat.mul_le_mul_right n hf_lt
      rw [add_mul, one_mul] at hmul
      omega
    · have hmod : k₁ % n < k₂ % n := by
        have h1 : k₁ = (k₁ / n) * n + k₁ % n := by rw [mul_comm, Nat.div_add_mod]
        have h2 : k₂ = (k₂ / n) * n + k₂ % n := by rw [mul_comm, Nat.div_add_mod]
        rw [hdiv] at h1
        omega
      rw [hdiv]
      omega
  · ext j
    simp only [mem_image, Finsupp.mem_support_iff, contigBlock_apply ha hn]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hr : k % n < n := Nat.mod_lt k hn
      have hd : k / n ∈ u₁.support := Finsupp.mem_support_iff.2 fun h0 ↦ hk (by simp [h0])
      dsimp only [g]
      rw [mul_add_div_eq hn hr, mul_add_mod_eq hr, hval _ hd]
      exact hk
    · intro hj
      have hd₂ : j / n ∈ u₂.support := Finsupp.mem_support_iff.2 fun h0 ↦ hj (by simp [h0])
      rw [← himg, mem_image] at hd₂
      obtain ⟨r, hr_supp, hfr⟩ := hd₂
      have hm_lt : j % n < n := Nat.mod_lt j hn
      refine ⟨r * n + j % n, ?_, ?_⟩
      · rw [mul_add_div_eq hn hm_lt, mul_add_mod_eq hm_lt]
        have heq : u₂ (j / n) = u₁ r := by rw [← hfr, hval r hr_supp]
        rwa [← heq]
      · dsimp only [g]
        rw [mul_add_div_eq hn hm_lt, mul_add_mod_eq hm_lt, hfr, mul_comm, Nat.div_add_mod]
  · intro k hk
    have hr : k % n < n := Nat.mod_lt k hn
    have hd : k / n ∈ u₁.support := hmem_div k hk
    rw [contigBlock_apply ha hn, contigBlock_apply ha hn]
    dsimp only [g]
    rw [mul_add_div_eq hn hr, mul_add_mod_eq hr, hval _ hd]

/-- Coordinatewise order-embedding dominance on nonnegative real vectors. -/
lemma SpreadingNorm.le_of_orderEmb_ofRealVec (μ : SpreadingNorm 𝕜) {u₁ u₂ : ℕ →₀ ℝ}
    (hu₁ : ∀ k, 0 ≤ u₁ k) (hu₂ : ∀ k, 0 ≤ u₂ k)
    {f : ℕ → ℕ} (hf : StrictMonoOn f (u₁.support : Set ℕ))
    (hle : ∀ k ∈ u₁.support, u₁ k ≤ u₂ (f k)) :
    μ (ofRealVec 𝕜 u₁) ≤ μ (ofRealVec 𝕜 u₂) := by
  classical
  let w : ℕ →₀ ℝ := ∑ k ∈ u₁.support, Finsupp.single (f k) (u₁ k)
  have hw_apply (j : ℕ) :
      w j = if h : ∃ k ∈ u₁.support, f k = j then u₁ (Classical.choose h) else 0 := by
    simp only [w, sum_apply, Finsupp.single_apply]
    split_ifs with hex
    · set k₀ := Classical.choose hex
      have hk₀ : k₀ ∈ u₁.support := (Classical.choose_spec hex).1
      have hfk₀ : f k₀ = j := (Classical.choose_spec hex).2
      rw [Finset.sum_eq_single k₀]
      · simp [hfk₀]
      · intro k hk hne
        have hne' : j ≠ f k := fun hfj ↦
          hne (hf.injOn hk hk₀ (hfj.symm.trans hfk₀.symm))
        simp [hne']
      · intro h; exact absurd hk₀ h
    · refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : j ≠ f k := fun hfj ↦ hex ⟨k, hk, hfj.symm⟩
      simp [hne]
  have hw_at (k : ℕ) (hk : k ∈ u₁.support) : w (f k) = u₁ k := by
    have hex : ∃ k' ∈ u₁.support, f k' = f k := ⟨k, hk, rfl⟩
    rw [hw_apply]
    simp only [hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    exact congrArg u₁ (hf.injOn hspec.1 hk hspec.2)
  have hw_supp : w.support = u₁.support.image f := by
    ext j
    rw [Finsupp.mem_support_iff, mem_image, hw_apply]
    constructor
    · intro hne
      by_cases hex : ∃ k ∈ u₁.support, f k = j
      · exact hex
      · simp only [hex, ↓reduceDIte, ne_eq, not_true_eq_false] at hne
    · rintro ⟨k, hk, rfl⟩
      have hex : ∃ k' ∈ u₁.support, f k' = f k := ⟨k, hk, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec hex
      have heq : Classical.choose hex = k := hf.injOn hspec.1 hk hspec.2
      rw [heq]
      exact Finsupp.mem_support_iff.1 hk
  have hofReal_supp (u : ℕ →₀ ℝ) : (ofRealVec 𝕜 u).support = u.support := by
    ext k
    simp [Finsupp.mem_support_iff, ofRealVec_apply]
  have heq : μ (ofRealVec 𝕜 u₁) = μ (ofRealVec 𝕜 w) := by
    refine μ.eq_of_orderIso_support (f := f) ?_ ?_ ?_
    · rw [hofReal_supp]; exact hf
    · rw [hofReal_supp, hofReal_supp, hw_supp]
    · intro k hk
      rw [hofReal_supp] at hk
      rw [ofRealVec_apply, ofRealVec_apply, hw_at k hk]
  rw [heq]
  refine μ.mono_ofRealVec (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [hw_apply]
    split_ifs with hex
    · exact hu₁ _
    · exact le_rfl
  · rw [hw_apply]
    split_ifs with hex
    · have hspec := Classical.choose_spec hex
      have hle' := hle _ hspec.1
      rwa [hspec.2] at hle'
    · exact hu₂ j

/-- Triangle inequality for interleaved `contigBlock n a u`:
`μ (contigBlock n a u) ≤ (∑ ‖a i‖) * μ u`. -/
lemma SpreadingNorm.contigBlock_le_sum_mul (μ : SpreadingNorm 𝕜) {n : ℕ} {a : ℕ →₀ 𝕜}
    (ha : a.support ⊆ range n) (hn : 0 < n) (u : ℕ →₀ 𝕜) :
    μ (contigBlock n a u) ≤ (∑ i ∈ a.support, ‖a i‖) * μ u := by
  have hdecomp : contigBlock n a u =
      ∑ i ∈ a.support, a i • u.mapDomain (fun r : ℕ ↦ r * n + i) := by
    ext k
    rw [contigBlock_apply ha hn, sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hmod_lt : k % n < n := Nat.mod_lt k hn
    by_cases hmem : k % n ∈ a.support
    · rw [Finset.sum_eq_single (k % n)]
      · have hk_eq : (k / n) * n + k % n = k := by rw [mul_comm, Nat.div_add_mod]
        have hmap := Finsupp.mapDomain_apply_of_injective
          (f := fun r : ℕ ↦ r * n + k % n)
          (fun r₁ r₂ h ↦ Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel h)) u (k / n)
        rw [hk_eq] at hmap
        rw [hmap, mul_comm]
      · intro i hi hne
        have hi_lt : i < n := mem_range.1 (ha hi)
        have hnot : k ∉ Set.range (fun r : ℕ ↦ r * n + i) := by
          rintro ⟨r, hr⟩
          have hm : k % n = i := by rw [← hr]; exact mul_add_mod_eq hi_lt
          exact hne hm.symm
        rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, mul_zero]
      · intro h; exact absurd hmem h
    · rw [Finsupp.notMem_support_iff.1 hmem, mul_zero]
      refine (Finset.sum_eq_zero fun i hi ↦ ?_).symm
      have hi_lt : i < n := mem_range.1 (ha hi)
      have hnot : k ∉ Set.range (fun r : ℕ ↦ r * n + i) := by
        rintro ⟨r, hr⟩
        have hm : k % n = i := by rw [← hr]; exact mul_add_mod_eq hi_lt
        exact hmem (hm.symm ▸ hi)
      rw [Finsupp.mapDomain_of_notMem_range _ _ hnot, mul_zero]
  rw [hdecomp]
  refine (μ.sum_le _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have hmono : StrictMono (fun r : ℕ ↦ r * n + i) := fun r₁ r₂ hlt ↦
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right hlt hn) i
  rw [μ.smul, μ.spreading hmono]

/-- Stretching every coordinate `m` times multiplies the spreading norm by at most `m`. -/
lemma SpreadingNorm.stretchBlock_le_mul (μ : SpreadingNorm 𝕜) {m : ℕ} (hm : 0 < m)
    (u : ℕ →₀ 𝕜) :
    μ (stretchBlock m u) ≤ (m : ℝ) * μ u := by
  have hsupp : (constBlock 𝕜 m).support ⊆ range m := by rw [constBlock_support]
  have hst : stretchBlock m u = contigBlock m (constBlock 𝕜 m) u := by
    ext k
    rw [stretchBlock_apply hm, contigBlock_apply hsupp hm, constBlock_apply]
    simp only [Nat.mod_lt k hm, ↓reduceIte, mul_one]
  have h := μ.contigBlock_le_sum_mul hsupp hm u
  have hsum : ∑ i ∈ (constBlock 𝕜 m).support, ‖constBlock 𝕜 m i‖ = (m : ℝ) := by
    rw [constBlock_support]
    calc ∑ i ∈ range m, ‖constBlock 𝕜 m i‖
        = ∑ _i ∈ range m, (1 : ℝ) := sum_congr rfl fun i hi ↦ by
            rw [constBlock_apply]
            simp only [mem_range.1 hi, ↓reduceIte, norm_one]
      _ = (m : ℝ) := by simp
  rw [hst]
  rwa [hsum] at h

/-- Monotonicity of `stretchBlock m u` in the stretch factor `m`. -/
lemma SpreadingNorm.stretchBlock_mono (μ : SpreadingNorm 𝕜) {m₁ m₂ : ℕ} (hm₁ : 0 < m₁)
    (hle : m₁ ≤ m₂) (u : ℕ →₀ 𝕜) :
    μ (stretchBlock m₁ u) ≤ μ (stretchBlock m₂ u) := by
  have hm₂ : 0 < m₂ := lt_of_lt_of_le hm₁ hle
  let T : Finset ℕ := (stretchBlock m₂ u).support.filter (fun k ↦ k % m₂ < m₁)
  let f : ℕ → ℕ := fun k ↦ (k / m₁) * m₂ + k % m₁
  have hf : StrictMono f := strictMono_div_mod hm₁ strictMono_id strictMono_id
    fun r hr ↦ lt_of_lt_of_le hr hle
  have heq : μ (stretchBlock m₁ u) = μ ((stretchBlock m₂ u).filter (· ∈ T)) := by
    refine μ.eq_of_orderIso_support (f := f) (hf.strictMonoOn _) ?_ ?_
    · ext j
      simp only [mem_image, Finsupp.mem_support_iff, Finsupp.filter_apply, mem_filter, T]
      constructor
      · rintro ⟨k, hk, rfl⟩
        have hr : k % m₁ < m₁ := Nat.mod_lt k hm₁
        have hr₂ : k % m₁ < m₂ := lt_of_lt_of_le hr hle
        have hdiv : f k / m₂ = k / m₁ := mul_add_div_eq hm₂ hr₂
        have hmod : f k % m₂ = k % m₁ := mul_add_mod_eq hr₂
        rw [stretchBlock_apply hm₁] at hk
        rw [stretchBlock_apply hm₂, hdiv, hmod]
        simp [hk, hr]
      · intro hj
        split_ifs at hj with hT
        · have hj_supp : stretchBlock m₂ u j ≠ 0 := hT.1
          have hmod_lt : j % m₂ < m₁ := hT.2
          rw [stretchBlock_apply hm₂] at hj_supp
          refine ⟨(j / m₂) * m₁ + j % m₂, ?_, ?_⟩
          · rw [stretchBlock_apply hm₁, mul_add_div_eq hm₁ hmod_lt]
            exact hj_supp
          · dsimp [f]
            rw [mul_add_div_eq hm₁ hmod_lt, mul_add_mod_eq hmod_lt, mul_comm, Nat.div_add_mod]
        · exact absurd rfl hj
    · intro k hk
      have hr : k % m₁ < m₁ := Nat.mod_lt k hm₁
      have hr₂ : k % m₁ < m₂ := lt_of_lt_of_le hr hle
      have hdiv : f k / m₂ = k / m₁ := mul_add_div_eq hm₂ hr₂
      have hmod : f k % m₂ = k % m₁ := mul_add_mod_eq hr₂
      rw [Finsupp.mem_support_iff, stretchBlock_apply hm₁] at hk
      have hfT : f k ∈ T := by
        simp only [T, mem_filter, Finsupp.mem_support_iff, stretchBlock_apply hm₂, hdiv, hmod]
        exact ⟨hk, hr⟩
      rw [Finsupp.filter_apply]
      simp only [hfT, ↓reduceIte]
      rw [stretchBlock_apply hm₂, hdiv, stretchBlock_apply hm₁]
  rw [heq]
  exact μ.suppression T _

/-- Dirichlet approximation of `log 3 / log 2`: for every `δ > 0`, there exist positive integers
`c, d ≥ 1` with `0 < |d * log 3 - c * log 2| < δ`. -/
lemma exists_two_three_approx {δ : ℝ} (hδ : 0 < δ) :
    ∃ c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      0 < |(d : ℝ) * Real.log 3 - (c : ℝ) * Real.log 2| ∧
      |(d : ℝ) * Real.log 3 - (c : ℝ) * Real.log 2| < δ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set θ : ℝ := Real.log 3 / Real.log 2
  have hθ_gt1 : 1 < θ := (one_lt_div hlog2).2 (Real.log_lt_log (by norm_num) (by norm_num))
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (Real.log 2 / δ)
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by positivity) hN_gt
    exact Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at this
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN_pos
  let box : Fin (N + 1) → Fin N := fun i ↦
    ⟨⌊(N : ℝ) * Int.fract ((i.val : ℝ) * θ)⌋₊, by
      have hlt : (N : ℝ) * Int.fract ((i.val : ℝ) * θ) < (N : ℝ) := by
        have hfr := Int.fract_lt_one ((i.val : ℝ) * θ)
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hNr_pos.le (Int.fract_nonneg _))).2 hlt⟩
  obtain ⟨i₁, i₂, hne, hbox_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt box (by simp)
  have hex_lt : ∃ a b : Fin (N + 1), a.val < b.val ∧ box a = box b := by
    rcases lt_or_gt_of_ne (Fin.ext_iff.not.1 hne) with hlt | hgt
    · exact ⟨i₁, i₂, hlt, hbox_eq⟩
    · exact ⟨i₂, i₁, hgt, hbox_eq.symm⟩
  obtain ⟨a, b, hab, hbox⟩ := hex_lt
  set d : ℕ := b.val - a.val
  have hd1 : 1 ≤ d := by omega
  have hba_real : (b.val : ℝ) * θ - (a.val : ℝ) * θ = (d : ℝ) * θ := by
    have : (d : ℝ) = (b.val : ℝ) - (a.val : ℝ) := Nat.cast_sub hab.le
    rw [this]; ring
  set k : ℤ := ⌊(b.val : ℝ) * θ⌋ - ⌊(a.val : ℝ) * θ⌋
  have hdiff_fr : |Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ)| < 1 / (N : ℝ) := by
    have hfl_eq : ⌊(N : ℝ) * Int.fract ((a.val : ℝ) * θ)⌋₊ =
        ⌊(N : ℝ) * Int.fract ((b.val : ℝ) * θ)⌋₊ := congrArg Fin.val hbox
    have ha1 := Nat.floor_le (mul_nonneg hNr_pos.le (Int.fract_nonneg ((a.val : ℝ) * θ)))
    have ha2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract ((a.val : ℝ) * θ))
    have hb1 := Nat.floor_le (mul_nonneg hNr_pos.le (Int.fract_nonneg ((b.val : ℝ) * θ)))
    have hb2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract ((b.val : ℝ) * θ))
    have hcast : (⌊(N : ℝ) * Int.fract ((a.val : ℝ) * θ)⌋₊ : ℝ) =
        (⌊(N : ℝ) * Int.fract ((b.val : ℝ) * θ)⌋₊ : ℝ) := by exact_mod_cast hfl_eq
    have habs : |(N : ℝ) * (Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ))| < 1 := by
      rw [mul_sub, abs_lt]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hNr_pos] at habs
    rw [lt_div_iff₀ hNr_pos, mul_comm]
    exact habs
  have hdθ_sub : (d : ℝ) * θ - (k : ℝ) =
      Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ) := by
    have h1 : (b.val : ℝ) * θ = (⌊(b.val : ℝ) * θ⌋ : ℝ) + Int.fract ((b.val : ℝ) * θ) := by
      rw [Int.fract]; ring
    have h2 : (a.val : ℝ) * θ = (⌊(a.val : ℝ) * θ⌋ : ℝ) + Int.fract ((a.val : ℝ) * θ) := by
      rw [Int.fract]; ring
    have hk : (k : ℝ) = (⌊(b.val : ℝ) * θ⌋ : ℝ) - (⌊(a.val : ℝ) * θ⌋ : ℝ) := by
      dsimp [k]; push_cast; rfl
    linarith [hba_real]
  have hk_pos : 1 ≤ k := by
    have hdθ_gt1 : 1 < (d : ℝ) * θ := by
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
      nlinarith
    have hinv_le1 : 1 / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNr_pos]; exact_mod_cast hN_pos
    have hkr_gt0 : (0 : ℝ) < (k : ℝ) := by
      have hlt := (abs_lt.1 (hdθ_sub ▸ hdiff_fr)).2
      linarith
    have : (0 : ℤ) < k := by exact_mod_cast hkr_gt0
    omega
  set c : ℕ := k.toNat
  have hc1 : 1 ≤ c := by omega
  have hck : (c : ℝ) = (k : ℝ) := by
    have : (c : ℤ) = k := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hbound : |(d : ℝ) * Real.log 3 - (c : ℝ) * Real.log 2| < δ := by
    have heq : (d : ℝ) * Real.log 3 - (c : ℝ) * Real.log 2 =
        ((d : ℝ) * θ - (k : ℝ)) * Real.log 2 := by
      rw [hck]; dsimp [θ]; field_simp [hlog2.ne']
    rw [heq, abs_mul, abs_of_pos hlog2, hdθ_sub]
    calc |Int.fract ((b.val : ℝ) * θ) - Int.fract ((a.val : ℝ) * θ)| * Real.log 2
        < (1 / (N : ℝ)) * Real.log 2 := mul_lt_mul_of_pos_right hdiff_fr hlog2
      _ = Real.log 2 / (N : ℝ) := by ring
      _ < δ := (div_lt_iff₀ hNr_pos).2 (by
            have h1 := (div_lt_iff₀ hδ).1 hN_gt
            linarith)
  have hne0 : (d : ℝ) * Real.log 3 - (c : ℝ) * Real.log 2 ≠ 0 := by
    intro h0
    have hlog_eq : Real.log ((3 : ℝ) ^ d) = Real.log ((2 : ℝ) ^ c) := by
      rw [Real.log_pow, Real.log_pow]; linarith
    have hpow_real : (3 : ℝ) ^ d = (2 : ℝ) ^ c :=
      Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) hlog_eq
    have hpow_nat : 3 ^ d = 2 ^ c := by exact_mod_cast hpow_real
    have hodd : 3 ^ d % 2 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have heven : 2 ^ c % 2 = 0 := by
      have : 2 ∣ 2 ^ c := dvd_pow_self 2 (by omega)
      exact Nat.mod_eq_zero_of_dvd this
    omega
  exact ⟨c, d, hc1, hd1, abs_pos.2 hne0, hbound⟩

/-- Multiplicative sandwiching of any positive real `x` by `2^c 3^d` powers up to `1 + ε`. -/
lemma exists_two_three_sandwich {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ A B c₁ d₁ c₂ d₂ : ℕ,
      (2 : ℝ) ^ c₁ * (3 : ℝ) ^ d₁ ≤ (2 : ℝ) ^ A * (3 : ℝ) ^ B * x ∧
      (2 : ℝ) ^ A * (3 : ℝ) ^ B * x ≤ (2 : ℝ) ^ c₂ * (3 : ℝ) ^ d₂ ∧
      (2 : ℝ) ^ c₂ * (3 : ℝ) ^ d₂ ≤ (1 + ε) * ((2 : ℝ) ^ c₁ * (3 : ℝ) ^ d₁) := by
  have hlog_eps : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  obtain ⟨c, d, _, _, hpos, hlt⟩ := exists_two_three_approx hlog_eps
  set Δ : ℝ := (d : ℝ) * Real.log 3 - (c : ℝ) * Real.log 2
  have hlog_pow (u v : ℕ) :
      Real.log ((2 : ℝ) ^ u * (3 : ℝ) ^ v) = (u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  rcases lt_or_gt_of_ne (abs_pos.1 hpos) with hneg | hΔ_pos
  · set Δ' : ℝ := -Δ
    have hΔ'_pos : 0 < Δ' := neg_pos.2 hneg
    have hΔ'_lt : Δ' < Real.log (1 + ε) := by
      rw [abs_of_neg hneg] at hlt; exact hlt
    set k : ℤ := ⌊Real.log x / Δ'⌋
    set kp : ℕ := k.toNat
    set km : ℕ := (-k).toNat
    have hk_eq : (k : ℝ) = (kp : ℝ) - (km : ℝ) := by
      have : k = (kp : ℤ) - (km : ℤ) := by dsimp [kp, km]; omega
      exact_mod_cast this
    have hk_lo : ((kp : ℝ) - (km : ℝ)) * Δ' ≤ Real.log x := by
      rw [← hk_eq]
      exact (le_div_iff₀ hΔ'_pos).1 (Int.floor_le (Real.log x / Δ'))
    have hk_hi : Real.log x < (((kp : ℝ) - (km : ℝ)) + 1) * Δ' := by
      rw [← hk_eq]
      exact (div_lt_iff₀ hΔ'_pos).1 (Int.lt_floor_add_one (Real.log x / Δ'))
    refine ⟨km * c, (kp + 1) * d, kp * c, (km + 1) * d, (kp + 1) * c, km * d, ?_, ?_, ?_⟩
    · refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
      rw [hlog_pow, Real.log_mul (by positivity) hx.ne', hlog_pow]
      push_cast; dsimp [Δ', Δ] at hk_lo ⊢; linarith
    · refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
      rw [Real.log_mul (by positivity) hx.ne', hlog_pow, hlog_pow]
      push_cast; dsimp [Δ', Δ] at hk_hi ⊢; linarith
    · refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
      rw [hlog_pow, Real.log_mul (by positivity) (by positivity), hlog_pow]
      push_cast; dsimp [Δ', Δ] at hΔ'_lt ⊢; linarith
  · have hΔ_lt : Δ < Real.log (1 + ε) := by
      rw [abs_of_pos hΔ_pos] at hlt; exact hlt
    set k : ℤ := ⌊Real.log x / Δ⌋
    set kp : ℕ := k.toNat
    set km : ℕ := (-k).toNat
    have hk_eq : (k : ℝ) = (kp : ℝ) - (km : ℝ) := by
      have : k = (kp : ℤ) - (km : ℤ) := by dsimp [kp, km]; omega
      exact_mod_cast this
    have hk_lo : ((kp : ℝ) - (km : ℝ)) * Δ ≤ Real.log x := by
      rw [← hk_eq]
      exact (le_div_iff₀ hΔ_pos).1 (Int.floor_le (Real.log x / Δ))
    have hk_hi : Real.log x < (((kp : ℝ) - (km : ℝ)) + 1) * Δ := by
      rw [← hk_eq]
      exact (div_lt_iff₀ hΔ_pos).1 (Int.lt_floor_add_one (Real.log x / Δ))
    refine ⟨(kp + 1) * c, km * d, (km + 1) * c, kp * d, km * c, (kp + 1) * d, ?_, ?_, ?_⟩
    · refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
      rw [hlog_pow, Real.log_mul (by positivity) hx.ne', hlog_pow]
      push_cast; dsimp [Δ] at hk_lo ⊢; linarith
    · refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
      rw [Real.log_mul (by positivity) hx.ne', hlog_pow, hlog_pow]
      push_cast; dsimp [Δ] at hk_hi ⊢; linarith
    · refine (Real.log_le_log_iff (by positivity) (by positivity)).1 ?_
      rw [hlog_pow, Real.log_mul (by positivity) (by positivity), hlog_pow]
      push_cast; dsimp [Δ] at hΔ_lt ⊢; linarith

end OrderEmbAndTwoThree

/-! ### Section 2: Base-2 `2^a 3^b` lattice vectors, edge/shell bounds, and stretch shifts -/

section TwoThreeLatticeCore

/-- Multiplicative weight `2^a * 3^b` of a lattice point `(a, b) ∈ ℕ × ℕ`. -/
def twoThreeWeight (z : ℕ × ℕ) : ℕ := 2 ^ z.1 * 3 ^ z.2

lemma twoThreeWeight_eq (z : ℕ × ℕ) : twoThreeWeight z = 2 ^ z.1 * 3 ^ z.2 := by rfl

lemma twoThreeWeight_pos (z : ℕ × ℕ) : 0 < twoThreeWeight z := by
  dsimp [twoThreeWeight]; positivity

lemma twoThreeWeight_add (z : ℕ × ℕ) (c d : ℕ) :
    twoThreeWeight (z.1 + c, z.2 + d) = 2 ^ c * 3 ^ d * twoThreeWeight z := by
  dsimp [twoThreeWeight]
  rw [pow_add, pow_add]
  ring

/-- The base-2 `2^a 3^b` lattice of scale `L`: all pairs `(a, b)` with `2^a * 3^b < 2^L`. -/
def twoThreeLattice (L : ℕ) : Finset (ℕ × ℕ) :=
  ((range L) ×ˢ (range L)).filter (fun z ↦ twoThreeWeight z < 2 ^ L)

lemma twoThreeLattice_subset_prod (L : ℕ) : twoThreeLattice L ⊆ (range L) ×ˢ (range L) :=
  filter_subset _ _

lemma mem_twoThreeLattice_iff {L : ℕ} {z : ℕ × ℕ} :
    z ∈ twoThreeLattice L ↔ twoThreeWeight z < 2 ^ L := by
  simp only [twoThreeLattice, mem_filter, mem_product, mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro hlt
    refine ⟨⟨?_, ?_⟩, hlt⟩
    · have h1 : 2 ^ z.1 ≤ twoThreeWeight z :=
        Nat.le_mul_of_pos_right _ (by positivity)
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (lt_of_le_of_lt h1 hlt)
    · have h1 : 2 ^ z.2 ≤ 3 ^ z.2 := Nat.pow_le_pow_left (by norm_num) z.2
      have h2 : 3 ^ z.2 ≤ twoThreeWeight z :=
        Nat.le_mul_of_pos_left _ (by positivity)
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1
        (lt_of_le_of_lt (h1.trans h2) hlt)

lemma twoThreeLattice_fst_lt {L : ℕ} {z : ℕ × ℕ} (hz : z ∈ twoThreeLattice L) : z.1 < L := by
  simp only [twoThreeLattice, mem_filter, mem_product, mem_range] at hz
  exact hz.1.1

lemma twoThreeLattice_snd_lt {L : ℕ} {z : ℕ × ℕ} (hz : z ∈ twoThreeLattice L) : z.2 < L := by
  simp only [twoThreeLattice, mem_filter, mem_product, mem_range] at hz
  exact hz.1.2

lemma twoThreeLattice_weight_lt {L : ℕ} {z : ℕ × ℕ} (hz : z ∈ twoThreeLattice L) :
    twoThreeWeight z < 2 ^ L :=
  mem_twoThreeLattice_iff.1 hz

lemma twoThreeLattice_pos {L : ℕ} {z : ℕ × ℕ} (hz : z ∈ twoThreeLattice L) : 0 < L :=
  lt_of_le_of_lt (Nat.zero_le _) (twoThreeLattice_fst_lt hz)

lemma twoThreeLattice_mono {L₁ L₂ : ℕ} (h : L₁ ≤ L₂) :
    twoThreeLattice L₁ ⊆ twoThreeLattice L₂ := fun _ hz ↦
  mem_twoThreeLattice_iff.2 (lt_of_lt_of_le (mem_twoThreeLattice_iff.1 hz)
    (Nat.pow_le_pow_right (by norm_num) h))

lemma zero_mem_twoThreeLattice {L : ℕ} (hL : 1 ≤ L) : (0, 0) ∈ twoThreeLattice L := by
  rw [mem_twoThreeLattice_iff]
  have h1 : 2 ^ 1 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  dsimp [twoThreeWeight]; omega

/-- Lexicographic coordinate slot of length `twoThreeWeight z` inside scale `L`. -/
def twoThreeSlot (L : ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  (range (twoThreeWeight z)).image (fun r ↦ (z.1 * L + z.2) * 2 ^ L + r)

lemma mem_twoThreeSlot_iff {L : ℕ} {z : ℕ × ℕ} {k : ℕ} :
    k ∈ twoThreeSlot L z ↔
      ∃ r < twoThreeWeight z, (z.1 * L + z.2) * 2 ^ L + r = k := by
  simp [twoThreeSlot]

lemma twoThreeSlot_decode {L : ℕ} {z : ℕ × ℕ} (hz : z ∈ twoThreeLattice L)
    {k : ℕ} (hk : k ∈ twoThreeSlot L z) :
    (k / 2 ^ L) / L = z.1 ∧ (k / 2 ^ L) % L = z.2 ∧ k % 2 ^ L < twoThreeWeight z := by
  obtain ⟨r, hr, rfl⟩ := mem_twoThreeSlot_iff.1 hk
  have hL : 0 < L := twoThreeLattice_pos hz
  have h2L : 0 < 2 ^ L := by positivity
  have hr2L : r < 2 ^ L := lt_trans hr (twoThreeLattice_weight_lt hz)
  have hdiv1 : ((z.1 * L + z.2) * 2 ^ L + r) / 2 ^ L = z.1 * L + z.2 :=
    mul_add_div_eq h2L hr2L
  have hmod1 : ((z.1 * L + z.2) * 2 ^ L + r) % 2 ^ L = r := mul_add_mod_eq hr2L
  rw [hdiv1, hmod1, mul_add_div_eq hL (twoThreeLattice_snd_lt hz),
    mul_add_mod_eq (twoThreeLattice_snd_lt hz)]
  exact ⟨rfl, rfl, hr⟩

@[simp]
lemma twoThreeSlot_card (L : ℕ) (z : ℕ × ℕ) : (twoThreeSlot L z).card = twoThreeWeight z := by
  rw [twoThreeSlot, card_image_of_injective _ (fun _ _ h ↦ Nat.add_left_cancel h), card_range]

lemma twoThreeSlot_disjoint {L : ℕ} {z₁ z₂ : ℕ × ℕ} (hz₁ : z₁ ∈ twoThreeLattice L)
    (hz₂ : z₂ ∈ twoThreeLattice L) (hne : z₁ ≠ z₂) :
    Disjoint (twoThreeSlot L z₁) (twoThreeSlot L z₂) := by
  rw [Finset.disjoint_left]
  intro k hk₁ hk₂
  have hd₁ := twoThreeSlot_decode hz₁ hk₁
  have hd₂ := twoThreeSlot_decode hz₂ hk₂
  exact hne (Prod.ext (hd₁.1.symm.trans hd₂.1) (hd₁.2.1.symm.trans hd₂.2.1))

/-- Lexicographic order on `ℕ × ℕ` matches coordinate order on `twoThreeSlot L`. -/
lemma twoThreeSlot_lt_of_lex {L : ℕ} {z₁ z₂ : ℕ × ℕ} (hz₁ : z₁ ∈ twoThreeLattice L)
    (_hz₂ : z₂ ∈ twoThreeLattice L)
    (hlex : z₁.1 < z₂.1 ∨ (z₁.1 = z₂.1 ∧ z₁.2 < z₂.2))
    {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ twoThreeSlot L z₁) (hk₂ : k₂ ∈ twoThreeSlot L z₂) :
    k₁ < k₂ := by
  obtain ⟨r₁, hr₁, rfl⟩ := mem_twoThreeSlot_iff.1 hk₁
  obtain ⟨r₂, _, rfl⟩ := mem_twoThreeSlot_iff.1 hk₂
  have hidx : z₁.1 * L + z₁.2 < z₂.1 * L + z₂.2 := by
    rcases hlex with h1 | ⟨h1, h2⟩
    · have hmul : (z₁.1 + 1) * L ≤ z₂.1 * L := Nat.mul_le_mul_right L h1
      have hz₁2 : z₁.2 < L := twoThreeLattice_snd_lt hz₁
      nlinarith
    · rw [h1]; omega
  have hr₁_lt : r₁ < 2 ^ L := lt_trans hr₁ (twoThreeLattice_weight_lt hz₁)
  have hmul : (z₁.1 * L + z₁.2 + 1) * 2 ^ L ≤ (z₂.1 * L + z₂.2) * 2 ^ L :=
    Nat.mul_le_mul_right (2 ^ L) hidx
  nlinarith

/-- Real-valued lattice vector supported on `S ⊆ twoThreeLattice L` with weight `w^(-γ)` on each
slot. -/
def twoThreeRealVec (L : ℕ) (γ : ℝ) (S : Finset (ℕ × ℕ)) : ℕ →₀ ℝ :=
  ∑ z ∈ S, (twoThreeWeight z : ℝ) ^ (-γ) • indicatorVec ℝ (twoThreeSlot L z)

/-- `𝕜`-valued lattice vector `∑_{z ∈ S} w(z)^(-γ) • 1_{slot(L, z)}`. -/
def twoThreeVec (𝕜 : Type*) [RCLike 𝕜] (L : ℕ) (γ : ℝ) (S : Finset (ℕ × ℕ)) : ℕ →₀ 𝕜 :=
  ∑ z ∈ S, (((twoThreeWeight z : ℝ) ^ (-γ) : ℝ) : 𝕜) • indicatorVec 𝕜 (twoThreeSlot L z)

end TwoThreeLatticeCore

section TwoThreeLattice

variable {𝕜 : Type*} [RCLike 𝕜]

lemma twoThreeVec_eq_sum (L : ℕ) (γ : ℝ) (S : Finset (ℕ × ℕ)) :
    twoThreeVec 𝕜 L γ S =
      ∑ z ∈ S, (((twoThreeWeight z : ℝ) ^ (-γ) : ℝ) : 𝕜) • indicatorVec 𝕜 (twoThreeSlot L z) := by
  rfl

lemma twoThreeVec_eq_ofRealVec (L : ℕ) (γ : ℝ) (S : Finset (ℕ × ℕ)) :
    twoThreeVec 𝕜 L γ S = ofRealVec 𝕜 (twoThreeRealVec L γ S) := by
  ext k
  rw [ofRealVec_apply]
  simp only [twoThreeVec, twoThreeRealVec, sum_apply, smul_apply,
    indicatorVec_apply, smul_eq_mul, RCLike.ofReal_sum, RCLike.ofReal_mul]
  refine sum_congr rfl fun z _ ↦ ?_
  split_ifs <;> simp

lemma stretchBlock_ofRealVec {m : ℕ} (hm : 0 < m) (u : ℕ →₀ ℝ) :
    stretchBlock m (ofRealVec 𝕜 u) = ofRealVec 𝕜 (stretchBlock m u) := by
  ext k
  rw [stretchBlock_apply hm, ofRealVec_apply, ofRealVec_apply, stretchBlock_apply hm]

lemma twoThreeRealVec_nonneg (L : ℕ) (γ : ℝ) (S : Finset (ℕ × ℕ)) (k : ℕ) :
    0 ≤ twoThreeRealVec L γ S k := by
  simp only [twoThreeRealVec, sum_apply, smul_apply, indicatorVec_apply,
    smul_eq_mul]
  refine sum_nonneg fun z _ ↦ mul_nonneg (by positivity) ?_
  split_ifs <;> norm_num

lemma twoThreeRealVec_apply_of_mem {L : ℕ} {γ : ℝ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ twoThreeLattice L) {z : ℕ × ℕ} (hz : z ∈ S) {k : ℕ} (hk : k ∈ twoThreeSlot L z) :
    twoThreeRealVec L γ S k = (twoThreeWeight z : ℝ) ^ (-γ) := by
  simp only [twoThreeRealVec, sum_apply, smul_apply, indicatorVec_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single z]
  · simp [hk]
  · intro z' hz' hne
    have hdisj := twoThreeSlot_disjoint (hS hz') (hS hz) hne
    have hnot : k ∉ twoThreeSlot L z' := Finset.disjoint_right.1 hdisj hk
    simp [hnot]
  · intro h; exact absurd hz h

lemma twoThreeVec_apply_of_mem {L : ℕ} {γ : ℝ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ twoThreeLattice L) {z : ℕ × ℕ} (hz : z ∈ S) {k : ℕ} (hk : k ∈ twoThreeSlot L z) :
    twoThreeVec 𝕜 L γ S k = (((twoThreeWeight z : ℝ) ^ (-γ) : ℝ) : 𝕜) := by
  rw [twoThreeVec_eq_ofRealVec, ofRealVec_apply, twoThreeRealVec_apply_of_mem hS hz hk]

lemma twoThreeRealVec_support {L : ℕ} {γ : ℝ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ twoThreeLattice L) :
    (twoThreeRealVec L γ S).support = S.biUnion (twoThreeSlot L) := by
  ext k
  rw [Finsupp.mem_support_iff, mem_biUnion]
  constructor
  · intro hne
    by_contra hnot
    push Not at hnot
    apply hne
    simp only [twoThreeRealVec, sum_apply, smul_apply, indicatorVec_apply,
      smul_eq_mul]
    exact Finset.sum_eq_zero fun z hz ↦ by simp [hnot z hz]
  · rintro ⟨z, hz, hk⟩
    rw [twoThreeRealVec_apply_of_mem hS hz hk]
    have hw : (0 : ℝ) < (twoThreeWeight z : ℝ) := Nat.cast_pos.2 (twoThreeWeight_pos z)
    exact (Real.rpow_pos_of_pos hw (-γ)).ne'

lemma twoThreeVec_support {L : ℕ} {γ : ℝ} {S : Finset (ℕ × ℕ)} (hS : S ⊆ twoThreeLattice L) :
    (twoThreeVec 𝕜 L γ S).support = S.biUnion (twoThreeSlot L) := by
  ext k
  rw [twoThreeVec_eq_ofRealVec, Finsupp.mem_support_iff, ofRealVec_apply,
    RCLike.ofReal_ne_zero, ← Finsupp.mem_support_iff, twoThreeRealVec_support hS]

lemma twoThreeVec_add_sdiff (L : ℕ) (γ : ℝ) {S₁ S₂ : Finset (ℕ × ℕ)} (h : S₁ ⊆ S₂) :
    twoThreeVec 𝕜 L γ S₁ + twoThreeVec 𝕜 L γ (S₂ \ S₁) = twoThreeVec 𝕜 L γ S₂ := by
  simp only [twoThreeVec]
  rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset h]

lemma SpreadingNorm.twoThreeVec_mono_subset (μ : SpreadingNorm 𝕜) {L : ℕ} {γ : ℝ}
    {S₁ S₂ : Finset (ℕ × ℕ)} (hsub : S₁ ⊆ S₂) (hS₂ : S₂ ⊆ twoThreeLattice L) :
    μ (twoThreeVec 𝕜 L γ S₁) ≤ μ (twoThreeVec 𝕜 L γ S₂) := by
  rw [twoThreeVec_eq_ofRealVec, twoThreeVec_eq_ofRealVec]
  refine μ.mono_ofRealVec (twoThreeRealVec_nonneg L γ S₁) fun k ↦ ?_
  by_cases hk : k ∈ (twoThreeRealVec L γ S₁).support
  · rw [twoThreeRealVec_support (hsub.trans hS₂), mem_biUnion] at hk
    obtain ⟨z, hz, hk'⟩ := hk
    rw [twoThreeRealVec_apply_of_mem (hsub.trans hS₂) hz hk',
      twoThreeRealVec_apply_of_mem hS₂ (hsub hz) hk']
  · rw [Finsupp.notMem_support_iff.1 hk]
    exact twoThreeRealVec_nonneg L γ S₂ k

lemma SpreadingNorm.one_le_twoThreeVec_lattice (μ : SpreadingNorm 𝕜) {L : ℕ} (hL : 1 ≤ L)
    (γ : ℝ) :
    1 ≤ μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) := by
  have h0_mem : (0, 0) ∈ twoThreeLattice L := zero_mem_twoThreeLattice hL
  have hk0 : 0 ∈ twoThreeSlot L (0, 0) := by
    rw [mem_twoThreeSlot_iff]
    exact ⟨0, twoThreeWeight_pos (0, 0), by simp⟩
  have hval := twoThreeVec_apply_of_mem (𝕜 := 𝕜) (γ := γ) Subset.rfl h0_mem hk0
  have hle := μ.norm_apply_le (twoThreeVec 𝕜 L γ (twoThreeLattice L)) 0
  rw [hval] at hle
  have hw0 : (twoThreeWeight (0, 0) : ℝ) = 1 := by simp [twoThreeWeight]
  rw [hw0, Real.one_rpow] at hle
  simpa using hle

/-- Changing the ambient lattice scale `L₁ ≤ L₂` preserves the spreading norm of any subset
`S ⊆ twoThreeLattice L₁`. -/
lemma SpreadingNorm.twoThreeVec_scale_eq (μ : SpreadingNorm 𝕜) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂)
    (γ : ℝ) {S : Finset (ℕ × ℕ)} (hS : S ⊆ twoThreeLattice L₁) :
    μ (twoThreeVec 𝕜 L₁ γ S) = μ (twoThreeVec 𝕜 L₂ γ S) := by
  have hS₂ : S ⊆ twoThreeLattice L₂ := hS.trans (twoThreeLattice_mono hL)
  let f : ℕ → ℕ := fun k ↦
    (((k / 2 ^ L₁) / L₁) * L₂ + ((k / 2 ^ L₁) % L₁)) * 2 ^ L₂ + k % 2 ^ L₁
  have hf_at : ∀ z ∈ S, ∀ k ∈ twoThreeSlot L₁ z,
      f k = (z.1 * L₂ + z.2) * 2 ^ L₂ + k % 2 ^ L₁ ∧ f k ∈ twoThreeSlot L₂ z := by
    intro z hz k hk
    have hd := twoThreeSlot_decode (hS hz) hk
    have hfk : f k = (z.1 * L₂ + z.2) * 2 ^ L₂ + k % 2 ^ L₁ := by
      dsimp only [f]; rw [hd.1, hd.2.1]
    refine ⟨hfk, mem_twoThreeSlot_iff.2 ⟨k % 2 ^ L₁, hd.2.2, hfk.symm⟩⟩
  refine μ.eq_of_orderIso_support (f := f) ?_ ?_ ?_
  · intro k₁ hk₁ k₂ hk₂ hlt
    rw [Finset.mem_coe, twoThreeVec_support hS, mem_biUnion] at hk₁ hk₂
    obtain ⟨z₁, hz₁, hks₁⟩ := hk₁
    obtain ⟨z₂, hz₂, hks₂⟩ := hk₂
    have hf₁ := hf_at z₁ hz₁ k₁ hks₁
    have hf₂ := hf_at z₂ hz₂ k₂ hks₂
    by_cases hzeq : z₁ = z₂
    · subst hzeq
      obtain ⟨r₁, hr₁, rfl⟩ := mem_twoThreeSlot_iff.1 hks₁
      obtain ⟨r₂, hr₂, rfl⟩ := mem_twoThreeSlot_iff.1 hks₂
      have hr12 : r₁ < r₂ := by omega
      have h2L₁ : r₁ < 2 ^ L₁ := lt_trans hr₁ (twoThreeLattice_weight_lt (hS hz₁))
      have h2L₂ : r₂ < 2 ^ L₁ := lt_trans hr₂ (twoThreeLattice_weight_lt (hS hz₂))
      rw [hf₁.1, hf₂.1, mul_add_mod_eq h2L₁, mul_add_mod_eq h2L₂]
      omega
    · have hlex : z₁.1 < z₂.1 ∨ (z₁.1 = z₂.1 ∧ z₁.2 < z₂.2) := by
        by_contra hnot
        push Not at hnot
        have hlex' : z₂.1 < z₁.1 ∨ (z₂.1 = z₁.1 ∧ z₂.2 < z₁.2) := by
          rcases lt_or_eq_of_le hnot.1 with hlt' | heq'
          · exact Or.inl hlt'
          · exact Or.inr ⟨heq', lt_of_le_of_ne (hnot.2 heq'.symm)
              fun h2 ↦ hzeq (Prod.ext heq'.symm h2.symm)⟩
        have hgt := twoThreeSlot_lt_of_lex (hS hz₂) (hS hz₁) hlex' hks₂ hks₁
        omega
      exact twoThreeSlot_lt_of_lex (hS₂ hz₁) (hS₂ hz₂) hlex hf₁.2 hf₂.2
  · ext j
    rw [mem_image, twoThreeVec_support hS, twoThreeVec_support hS₂, mem_biUnion]
    constructor
    · rintro ⟨k, hk, rfl⟩
      rw [mem_biUnion] at hk
      obtain ⟨z, hz, hks⟩ := hk
      exact ⟨z, hz, (hf_at z hz k hks).2⟩
    · rintro ⟨z, hz, hjs⟩
      obtain ⟨r, hr, rfl⟩ := mem_twoThreeSlot_iff.1 hjs
      let k := (z.1 * L₁ + z.2) * 2 ^ L₁ + r
      have hks : k ∈ twoThreeSlot L₁ z := mem_twoThreeSlot_iff.2 ⟨r, hr, rfl⟩
      refine ⟨k, mem_biUnion.2 ⟨z, hz, hks⟩, ?_⟩
      have hr2L₁ : r < 2 ^ L₁ := lt_trans hr (twoThreeLattice_weight_lt (hS hz))
      rw [(hf_at z hz k hks).1, mul_add_mod_eq hr2L₁]
  · intro k hk
    rw [twoThreeVec_support hS, mem_biUnion] at hk
    obtain ⟨z, hz, hks⟩ := hk
    rw [twoThreeVec_apply_of_mem hS hz hks,
      twoThreeVec_apply_of_mem hS₂ hz (hf_at z hz k hks).2]

private lemma pow_clog_le_mul (b n : ℕ) (hb : 1 < b) (hn : 0 < n) :
    b ^ Nat.clog b n ≤ b * n := by
  cases h : Nat.clog b n with
  | zero =>
    have : 1 ≤ b * n := Nat.one_le_iff_ne_zero.2 (by positivity)
    simpa using this
  | succ d =>
    have hlt : b ^ d < n := by
      by_contra! hle
      have hclog : Nat.clog b n ≤ d := (Nat.clog_le_iff_le_pow hb).2 hle
      omega
    rw [pow_succ']
    exact Nat.mul_le_mul_left b hlt.le

private lemma twoThreeVec_le_sum_box (μ : SpreadingNorm 𝕜) (L : ℕ) (γ : ℝ)
    {H Box : Finset (ℕ × ℕ)} (hH : H ⊆ Box) :
    μ (twoThreeVec 𝕜 L γ H) ≤
      ∑ z ∈ Box, (twoThreeWeight z : ℝ) ^ (-γ) * (twoThreeWeight z : ℝ) := by
  refine (μ.sum_le H _).trans ?_
  calc ∑ z ∈ H, μ ((((twoThreeWeight z : ℝ) ^ (-γ) : ℝ) : 𝕜) • indicatorVec 𝕜 (twoThreeSlot L z))
      ≤ ∑ z ∈ H, (twoThreeWeight z : ℝ) ^ (-γ) * (twoThreeWeight z : ℝ) := by
        refine sum_le_sum fun z _ ↦ ?_
        have hw : (0 : ℝ) < (twoThreeWeight z : ℝ) := Nat.cast_pos.2 (twoThreeWeight_pos z)
        have hrpow : 0 < (twoThreeWeight z : ℝ) ^ (-γ) := Real.rpow_pos_of_pos hw (-γ)
        rw [μ.smul, RCLike.norm_ofReal, abs_of_pos hrpow]
        refine mul_le_mul_of_nonneg_left ?_ hrpow.le
        have hle := μ.le_sum_norm (indicatorVec 𝕜 (twoThreeSlot L z))
        rw [indicatorVec_support] at hle
        calc μ (indicatorVec 𝕜 (twoThreeSlot L z))
            ≤ ∑ k ∈ twoThreeSlot L z, ‖indicatorVec 𝕜 (twoThreeSlot L z) k‖ := hle
          _ = ∑ _k ∈ twoThreeSlot L z, (1 : ℝ) := sum_congr rfl fun k hk ↦ by
                rw [indicatorVec_apply]; simp only [hk, ↓reduceIte, norm_one]
          _ = (twoThreeWeight z : ℝ) := by simp
    _ ≤ ∑ z ∈ Box, (twoThreeWeight z : ℝ) ^ (-γ) * (twoThreeWeight z : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hH fun z _ _ ↦ by positivity

private lemma twoThreeVec_shift_cotype_bound (μ : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (hC : HasCotype X (ENNReal.ofReal q) C)
    {L m B : ℕ} (hm : 0 < m) (hB : 1 ≤ B) {γ : ℝ} (hγ : 0 ≤ γ)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ twoThreeLattice L)
    (shift : Fin B → ℕ × ℕ → ℕ × ℕ)
    (hweight : ∀ (t : Fin B) {z : ℕ × ℕ}, z ∈ S →
      twoThreeWeight (shift t z) ≤ twoThreeWeight z ∧
      twoThreeWeight z ≤ m * twoThreeWeight (shift t z))
    (hlex_mono : ∀ (t : Fin B) {z₁ z₂ : ℕ × ℕ}, z₁ ∈ S → z₂ ∈ S →
      (z₁.1 < z₂.1 ∨ (z₁.1 = z₂.1 ∧ z₁.2 < z₂.2)) →
      (shift t z₁).1 < (shift t z₂).1 ∨
        ((shift t z₁).1 = (shift t z₂).1 ∧ (shift t z₁).2 < (shift t z₂).2))
    (hV_disj : Pairwise fun t₁ t₂ : Fin B ↦ Disjoint (S.image (shift t₁)) (S.image (shift t₂))) :
    μ (twoThreeVec 𝕜 L γ S) ≤
      2 * (m : ℝ) * (C : ℝ) * (B : ℝ) ^ (-(1 / q)) *
        μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) := by
  let V : Fin B → Finset (ℕ × ℕ) := fun t ↦ S.image (shift t)
  have hV_sub : ∀ t : Fin B, V t ⊆ twoThreeLattice L := by
    intro t w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
    exact mem_twoThreeLattice_iff.2
      (lt_of_le_of_lt (hweight t hz).1 (twoThreeLattice_weight_lt (hS hz)))
  have hS_le_V : ∀ t : Fin B, μ (twoThreeVec 𝕜 L γ S) ≤ (m : ℝ) * μ (twoThreeVec 𝕜 L γ (V t)) := by
    intro t
    have hst : μ (twoThreeVec 𝕜 L γ S) ≤ μ (stretchBlock m (twoThreeVec 𝕜 L γ (V t))) := by
      rw [twoThreeVec_eq_ofRealVec, twoThreeVec_eq_ofRealVec, stretchBlock_ofRealVec hm]
      let f : ℕ → ℕ := fun k ↦
        let w := shift t ((k / 2 ^ L) / L, (k / 2 ^ L) % L)
        ((w.1 * L + w.2) * 2 ^ L) * m + k % 2 ^ L
      refine μ.le_of_orderEmb_ofRealVec (twoThreeRealVec_nonneg L γ S)
        (fun k ↦ by rw [stretchBlock_apply hm]; exact twoThreeRealVec_nonneg _ _ _ _)
        (f := f) ?_ ?_
      · intro k₁ hk₁ k₂ hk₂ hlt
        rw [Finset.mem_coe, twoThreeRealVec_support hS, mem_biUnion] at hk₁ hk₂
        obtain ⟨z₁, hz₁, hks₁⟩ := hk₁
        obtain ⟨z₂, hz₂, hks₂⟩ := hk₂
        have hd₁ := twoThreeSlot_decode (hS hz₁) hks₁
        have hd₂ := twoThreeSlot_decode (hS hz₂) hks₂
        have hf₁ : f k₁ = (((shift t z₁).1 * L + (shift t z₁).2) * 2 ^ L) * m + k₁ % 2 ^ L := by
          dsimp only [f]; rw [hd₁.1, hd₁.2.1]
        have hf₂ : f k₂ = (((shift t z₂).1 * L + (shift t z₂).2) * 2 ^ L) * m + k₂ % 2 ^ L := by
          dsimp only [f]; rw [hd₂.1, hd₂.2.1]
        rw [hf₁, hf₂]
        by_cases hzeq : z₁ = z₂
        · subst hzeq
          obtain ⟨r₁, hr₁, rfl⟩ := mem_twoThreeSlot_iff.1 hks₁
          obtain ⟨r₂, hr₂, rfl⟩ := mem_twoThreeSlot_iff.1 hks₂
          have h2L₁ : r₁ < 2 ^ L := lt_trans hr₁ (twoThreeLattice_weight_lt (hS hz₁))
          have h2L₂ : r₂ < 2 ^ L := lt_trans hr₂ (twoThreeLattice_weight_lt (hS hz₂))
          rw [mul_add_mod_eq h2L₁, mul_add_mod_eq h2L₂]
          omega
        · have hlex : z₁.1 < z₂.1 ∨ (z₁.1 = z₂.1 ∧ z₁.2 < z₂.2) := by
            by_contra hnot; push Not at hnot
            have hlex' : z₂.1 < z₁.1 ∨ (z₂.1 = z₁.1 ∧ z₂.2 < z₁.2) := by
              rcases lt_or_eq_of_le hnot.1 with h1 | h1
              · exact Or.inl h1
              · exact Or.inr ⟨h1, lt_of_le_of_ne (hnot.2 h1.symm)
                  fun h2 ↦ hzeq (Prod.ext h1.symm h2.symm)⟩
            have hgt := twoThreeSlot_lt_of_lex (hS hz₂) (hS hz₁) hlex' hks₂ hks₁
            omega
          have hidx : (shift t z₁).1 * L + (shift t z₁).2 <
              (shift t z₂).1 * L + (shift t z₂).2 := by
            have hsz₁_snd : (shift t z₁).2 < L :=
              twoThreeLattice_snd_lt (hV_sub t (mem_image_of_mem _ hz₁))
            rcases hlex_mono t hz₁ hz₂ hlex with h1 | ⟨h1, h2⟩
            · have hmul : ((shift t z₁).1 + 1) * L ≤ (shift t z₂).1 * L :=
                Nat.mul_le_mul_right L h1
              nlinarith
            · rw [h1]; omega
          have hr₁_lt : k₁ % 2 ^ L < 2 ^ L * m := by
            have h1 : k₁ % 2 ^ L < 2 ^ L := lt_trans hd₁.2.2 (twoThreeLattice_weight_lt (hS hz₁))
            have h2 : 2 ^ L * 1 ≤ 2 ^ L * m := Nat.mul_le_mul_left _ hm
            omega
          have hmul : ((shift t z₁).1 * L + (shift t z₁).2 + 1) * (2 ^ L * m) ≤
              ((shift t z₂).1 * L + (shift t z₂).2) * (2 ^ L * m) :=
            Nat.mul_le_mul_right _ hidx
          rw [add_mul, one_mul, ← mul_assoc, ← mul_assoc] at hmul
          omega
      · intro k hk
        rw [twoThreeRealVec_support hS, mem_biUnion] at hk
        obtain ⟨z, hz, hks⟩ := hk
        have hd := twoThreeSlot_decode (hS hz) hks
        have hfk : f k = (((shift t z).1 * L + (shift t z).2) * 2 ^ L) * m + k % 2 ^ L := by
          dsimp only [f]; rw [hd.1, hd.2.1]
        have hdivm : f k / m = ((shift t z).1 * L + (shift t z).2) * 2 ^ L + (k % 2 ^ L) / m := by
          rw [hfk, mul_comm _ m, Nat.mul_add_div hm]
        have hrm : (k % 2 ^ L) / m < twoThreeWeight (shift t z) := by
          have hlt : k % 2 ^ L < twoThreeWeight (shift t z) * m := by
            rw [mul_comm]; exact lt_of_lt_of_le hd.2.2 (hweight t hz).2
          exact (Nat.div_lt_iff_lt_mul hm).2 hlt
        have hmem_slot : f k / m ∈ twoThreeSlot L (shift t z) :=
          mem_twoThreeSlot_iff.2 ⟨(k % 2 ^ L) / m, hrm, hdivm.symm⟩
        rw [twoThreeRealVec_apply_of_mem hS hz hks, stretchBlock_apply hm,
          twoThreeRealVec_apply_of_mem (hV_sub t) (mem_image_of_mem _ hz) hmem_slot]
        exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.2 (twoThreeWeight_pos _))
          (Nat.cast_le.2 (hweight t hz).1) (neg_nonpos.2 hγ)
    exact hst.trans (μ.stretchBlock_le_mul hm _)
  have hvec_disj : Pairwise fun t₁ t₂ : Fin B ↦
      Disjoint (twoThreeVec 𝕜 L γ (V t₁)).support (twoThreeVec 𝕜 L γ (V t₂)).support := by
    intro t₁ t₂ hne
    rw [twoThreeVec_support (hV_sub t₁), twoThreeVec_support (hV_sub t₂), Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨w₁, hw₁, hks₁⟩ := mem_biUnion.1 hk₁
    obtain ⟨w₂, hw₂, hks₂⟩ := mem_biUnion.1 hk₂
    have hw_ne : w₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.1 (hV_disj hne) hw₁ (h ▸ hw₂)
    exact Finset.disjoint_left.1 (twoThreeSlot_disjoint (hV_sub t₁ hw₁) (hV_sub t₂ hw₂) hw_ne)
      hks₁ hks₂
  have hsum_eq : ∑ t : Fin B, twoThreeVec 𝕜 L γ (V t) =
      twoThreeVec 𝕜 L γ ((univ : Finset (Fin B)).biUnion V) := by
    simp only [twoThreeVec]
    rw [Finset.sum_biUnion fun t₁ _ t₂ _ hne ↦ hV_disj hne]
  have hcot := μ.cotype_disjoint_sum hFR hq hC (fun t : Fin B ↦ twoThreeVec 𝕜 L γ (V t)) hvec_disj
  rw [hsum_eq] at hcot
  have hsum_le : μ (twoThreeVec 𝕜 L γ ((univ : Finset (Fin B)).biUnion V)) ≤
      μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) :=
    μ.twoThreeVec_mono_subset (biUnion_subset.2 fun t _ ↦ hV_sub t) Subset.rfl
  have hq_pos : 0 < q := by linarith
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.2 (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hdiv_nonneg : 0 ≤ μ (twoThreeVec 𝕜 L γ S) / (m : ℝ) :=
    div_nonneg (μ.nonneg _) hm_pos.le
  have hlo : (B : ℝ) ^ (1 / q) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) ≤
      (∑ t : Fin B, μ (twoThreeVec 𝕜 L γ (V t)) ^ q) ^ (1 / q) := by
    have hterm : ∀ t : Fin B,
        (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) ^ q ≤ μ (twoThreeVec 𝕜 L γ (V t)) ^ q := fun t ↦
      Real.rpow_le_rpow hdiv_nonneg ((div_le_iff₀ hm_pos).2 (by linarith [hS_le_V t])) hq_pos.le
    calc (B : ℝ) ^ (1 / q) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ))
        = (B : ℝ) ^ (1 / q) * ((μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul hdiv_nonneg, mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ = ((B : ℝ) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow hB_pos.le (by positivity)]
      _ = (∑ _t : Fin B, (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) ^ q) ^ (1 / q) := by simp
      _ ≤ (∑ t : Fin B, μ (twoThreeVec 𝕜 L γ (V t)) ^ q) ^ (1 / q) :=
            Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ by positivity)
              (sum_le_sum fun t _ ↦ hterm t) (by positivity)
  have h1 : (B : ℝ) ^ (1 / q) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) ≤
      2 * (C : ℝ) * μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) :=
    hlo.trans (hcot.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
  have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (m : ℝ) * (B : ℝ) ^ (-(1 / q)))
  have hinv : (B : ℝ) ^ (-(1 / q)) * (B : ℝ) ^ (1 / q) = 1 := by
    rw [← Real.rpow_add hB_pos, neg_add_cancel, Real.rpow_zero]
  have hms : (m : ℝ) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ)) = μ (twoThreeVec 𝕜 L γ S) :=
    mul_div_cancel₀ _ hm_pos.ne'
  calc μ (twoThreeVec 𝕜 L γ S)
      = ((m : ℝ) * (B : ℝ) ^ (-(1 / q))) *
          ((B : ℝ) ^ (1 / q) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ))) := by
          calc μ (twoThreeVec 𝕜 L γ S)
              = 1 * ((m : ℝ) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ))) := by rw [one_mul, hms]
            _ = ((B : ℝ) ^ (-(1 / q)) * (B : ℝ) ^ (1 / q)) *
                  ((m : ℝ) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ))) := by rw [hinv]
            _ = ((m : ℝ) * (B : ℝ) ^ (-(1 / q))) *
                  ((B : ℝ) ^ (1 / q) * (μ (twoThreeVec 𝕜 L γ S) / (m : ℝ))) := by ring
    _ ≤ ((m : ℝ) * (B : ℝ) ^ (-(1 / q))) *
          (2 * (C : ℝ) * μ (twoThreeVec 𝕜 L γ (twoThreeLattice L))) := hmul
    _ = 2 * (m : ℝ) * (C : ℝ) * (B : ℝ) ^ (-(1 / q)) *
          μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) := by ring

/-- Edge-A cotype bound: the strip `z.1 < T` inside `twoThreeLattice L` has norm bounded by
`6 * C * B^(-1/q)` times the full lattice norm plus an `L`-independent constant. -/
lemma SpreadingNorm.twoThreeVec_edgeA_bound (μ : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (hC : HasCotype X (ENNReal.ofReal q) C)
    {γ : ℝ} (hγ : 0 ≤ γ) {T B : ℕ} (hT : 1 ≤ T) (hB : 1 ≤ B) :
    ∃ C_head : ℝ, 0 ≤ C_head ∧ ∀ L : ℕ,
      μ (twoThreeVec 𝕜 L γ ((twoThreeLattice L).filter (fun z ↦ z.1 < T))) ≤
        6 * (C : ℝ) * (B : ℝ) ^ (-(1 / q)) * μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) +
          C_head := by
  let b₀ : ℕ := Nat.clog 3 (2 ^ (B * T))
  let Box : Finset (ℕ × ℕ) := (range T) ×ˢ (range b₀)
  let C_head : ℝ := ∑ z ∈ Box, (twoThreeWeight z : ℝ) ^ (-γ) * (twoThreeWeight z : ℝ)
  refine ⟨C_head, sum_nonneg fun z _ ↦ by positivity, fun L ↦ ?_⟩
  let E : Finset (ℕ × ℕ) := (twoThreeLattice L).filter (fun z ↦ z.1 < T)
  let H : Finset (ℕ × ℕ) := E.filter (fun z ↦ z.2 < b₀)
  let S : Finset (ℕ × ℕ) := E.filter (fun z ↦ b₀ ≤ z.2)
  have hS_eq : E \ H = S := by
    ext z
    simp only [Finset.mem_sdiff, H, S, mem_filter]
    exact ⟨fun ⟨hE, hnot⟩ ↦ ⟨hE, by by_contra h; exact hnot ⟨hE, by omega⟩⟩,
      fun ⟨hE, hge⟩ ↦ ⟨hE, fun h ↦ by omega⟩⟩
  have hsplit : twoThreeVec 𝕜 L γ E = twoThreeVec 𝕜 L γ H + twoThreeVec 𝕜 L γ S := by
    rw [← hS_eq, twoThreeVec_add_sdiff L γ (filter_subset _ _)]
  have hH_le : μ (twoThreeVec 𝕜 L γ H) ≤ C_head :=
    twoThreeVec_le_sum_box μ L γ (fun z hz ↦ by
      simp only [H, E, mem_filter] at hz
      simp only [Box, mem_product, mem_range]
      exact ⟨hz.1.2, hz.2⟩)
  let d_of : Fin B → ℕ := fun t ↦ Nat.clog 3 (2 ^ (t.val * T))
  let shift : Fin B → ℕ × ℕ → ℕ × ℕ := fun t z ↦ (z.1 + t.val * T, z.2 - d_of t)
  have hd_le_b₀ : ∀ t : Fin B, d_of t ≤ b₀ := fun t ↦
    Nat.clog_mono_right 3 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right T t.isLt.le))
  have hS_sub : S ⊆ twoThreeLattice L := (filter_subset _ _).trans (filter_subset _ _)
  have hS_bound := twoThreeVec_shift_cotype_bound μ hFR hq hC (m := 3) (by norm_num) hB hγ
    hS_sub shift
    (fun t z hz ↦ by
      have hdz : d_of t ≤ z.2 := (hd_le_b₀ t).trans (mem_filter.1 hz).2
      have hid : twoThreeWeight (shift t z) * 3 ^ d_of t = 2 ^ (t.val * T) * twoThreeWeight z := by
        dsimp only [twoThreeWeight, shift]
        calc 2 ^ (z.1 + t.val * T) * 3 ^ (z.2 - d_of t) * 3 ^ d_of t
            = 2 ^ (z.1 + t.val * T) * (3 ^ (z.2 - d_of t) * 3 ^ d_of t) := by ring
          _ = 2 ^ (z.1 + t.val * T) * 3 ^ z.2 := by rw [← pow_add, Nat.sub_add_cancel hdz]
          _ = 2 ^ (t.val * T) * (2 ^ z.1 * 3 ^ z.2) := by rw [pow_add]; ring
      refine ⟨Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 3 ^ d_of t),
        Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ (t.val * T))⟩
      · rw [hid, mul_comm (twoThreeWeight z)]
        exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num : 1 < 3) _)
      · rw [← hid]
        calc twoThreeWeight (shift t z) * 3 ^ d_of t
            ≤ twoThreeWeight (shift t z) * (3 * 2 ^ (t.val * T)) :=
              Nat.mul_le_mul_left _ (pow_clog_le_mul 3 _ (by norm_num) (by positivity))
          _ = 2 ^ (t.val * T) * (3 * twoThreeWeight (shift t z)) := by ring)
    (fun t z₁ z₂ hz₁ hz₂ hlex ↦ by
      have hdz₁ : d_of t ≤ z₁.2 := (hd_le_b₀ t).trans (mem_filter.1 hz₁).2
      have hdz₂ : d_of t ≤ z₂.2 := (hd_le_b₀ t).trans (mem_filter.1 hz₂).2
      dsimp only [shift]
      rcases hlex with h1 | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩)
    (fun t₁ t₂ hne ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 hw₁
      obtain ⟨z₂, hz₂, heq⟩ := mem_image.1 hw₂
      have hz₁_lt : z₁.1 < T := (mem_filter.1 (mem_filter.1 hz₁).1).2
      have hz₂_lt : z₂.1 < T := (mem_filter.1 (mem_filter.1 hz₂).1).2
      have hf1 : z₂.1 + t₂.val * T = z₁.1 + t₁.val * T := congrArg Prod.fst heq
      have hd1 : (z₁.1 + t₁.val * T) / T = t₁.val := by
        rw [add_comm, mul_add_div_eq (by omega : 0 < T) hz₁_lt]
      have hd2 : (z₂.1 + t₂.val * T) / T = t₂.val := by
        rw [add_comm, mul_add_div_eq (by omega : 0 < T) hz₂_lt]
      exact hne (Fin.ext (by rw [← hd1, ← hf1, hd2])))
  rw [hsplit]
  exact (μ.triangle _ _).trans (by push_cast at hS_bound; linarith)

/-- Edge-B cotype bound: the strip `z.2 < T` inside `twoThreeLattice L` has norm bounded by
`4 * C * B^(-1/q)` times the full lattice norm plus an `L`-independent constant. -/
lemma SpreadingNorm.twoThreeVec_edgeB_bound (μ : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (hC : HasCotype X (ENNReal.ofReal q) C)
    {γ : ℝ} (hγ : 0 ≤ γ) {T B : ℕ} (hT : 1 ≤ T) (hB : 1 ≤ B) :
    ∃ C_head : ℝ, 0 ≤ C_head ∧ ∀ L : ℕ,
      μ (twoThreeVec 𝕜 L γ ((twoThreeLattice L).filter (fun z ↦ z.2 < T))) ≤
        4 * (C : ℝ) * (B : ℝ) ^ (-(1 / q)) * μ (twoThreeVec 𝕜 L γ (twoThreeLattice L)) +
          C_head := by
  let a₀ : ℕ := Nat.clog 2 (3 ^ (B * T))
  let Box : Finset (ℕ × ℕ) := (range a₀) ×ˢ (range T)
  let C_head : ℝ := ∑ z ∈ Box, (twoThreeWeight z : ℝ) ^ (-γ) * (twoThreeWeight z : ℝ)
  refine ⟨C_head, sum_nonneg fun z _ ↦ by positivity, fun L ↦ ?_⟩
  let E : Finset (ℕ × ℕ) := (twoThreeLattice L).filter (fun z ↦ z.2 < T)
  let H : Finset (ℕ × ℕ) := E.filter (fun z ↦ z.1 < a₀)
  let S : Finset (ℕ × ℕ) := E.filter (fun z ↦ a₀ ≤ z.1)
  have hS_eq : E \ H = S := by
    ext z
    simp only [Finset.mem_sdiff, H, S, mem_filter]
    exact ⟨fun ⟨hE, hnot⟩ ↦ ⟨hE, by by_contra h; exact hnot ⟨hE, by omega⟩⟩,
      fun ⟨hE, hge⟩ ↦ ⟨hE, fun h ↦ by omega⟩⟩
  have hsplit : twoThreeVec 𝕜 L γ E = twoThreeVec 𝕜 L γ H + twoThreeVec 𝕜 L γ S := by
    rw [← hS_eq, twoThreeVec_add_sdiff L γ (filter_subset _ _)]
  have hH_le : μ (twoThreeVec 𝕜 L γ H) ≤ C_head :=
    twoThreeVec_le_sum_box μ L γ (fun z hz ↦ by
      simp only [H, E, mem_filter] at hz
      simp only [Box, mem_product, mem_range]
      exact ⟨hz.2, hz.1.2⟩)
  let c_of : Fin B → ℕ := fun t ↦ Nat.clog 2 (3 ^ (t.val * T))
  let shift : Fin B → ℕ × ℕ → ℕ × ℕ := fun t z ↦ (z.1 - c_of t, z.2 + t.val * T)
  have hc_le_a₀ : ∀ t : Fin B, c_of t ≤ a₀ := fun t ↦
    Nat.clog_mono_right 2 (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right T t.isLt.le))
  have hS_sub : S ⊆ twoThreeLattice L := (filter_subset _ _).trans (filter_subset _ _)
  have hS_bound := twoThreeVec_shift_cotype_bound μ hFR hq hC (m := 2) (by norm_num) hB hγ
    hS_sub shift
    (fun t z hz ↦ by
      have hcz : c_of t ≤ z.1 := (hc_le_a₀ t).trans (mem_filter.1 hz).2
      have hid : twoThreeWeight (shift t z) * 2 ^ c_of t = 3 ^ (t.val * T) * twoThreeWeight z := by
        dsimp only [twoThreeWeight, shift]
        calc 2 ^ (z.1 - c_of t) * 3 ^ (z.2 + t.val * T) * 2 ^ c_of t
            = (2 ^ (z.1 - c_of t) * 2 ^ c_of t) * 3 ^ (z.2 + t.val * T) := by ring
          _ = 2 ^ z.1 * 3 ^ (z.2 + t.val * T) := by rw [← pow_add, Nat.sub_add_cancel hcz]
          _ = 3 ^ (t.val * T) * (2 ^ z.1 * 3 ^ z.2) := by rw [pow_add]; ring
      refine ⟨Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2 ^ c_of t),
        Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 3 ^ (t.val * T))⟩
      · rw [hid, mul_comm (twoThreeWeight z)]
        exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num : 1 < 2) _)
      · rw [← hid]
        calc twoThreeWeight (shift t z) * 2 ^ c_of t
            ≤ twoThreeWeight (shift t z) * (2 * 3 ^ (t.val * T)) :=
              Nat.mul_le_mul_left _ (pow_clog_le_mul 2 _ (by norm_num) (by positivity))
          _ = 3 ^ (t.val * T) * (2 * twoThreeWeight (shift t z)) := by ring)
    (fun t z₁ z₂ hz₁ hz₂ hlex ↦ by
      have hcz₁ : c_of t ≤ z₁.1 := (hc_le_a₀ t).trans (mem_filter.1 hz₁).2
      have hcz₂ : c_of t ≤ z₂.1 := (hc_le_a₀ t).trans (mem_filter.1 hz₂).2
      dsimp only [shift]
      rcases hlex with h1 | ⟨h1, h2⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨by omega, by omega⟩)
    (fun t₁ t₂ hne ↦ by
      dsimp only
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨z₁, hz₁, rfl⟩ := mem_image.1 hw₁
      obtain ⟨z₂, hz₂, heq⟩ := mem_image.1 hw₂
      have hz₁_lt : z₁.2 < T := (mem_filter.1 (mem_filter.1 hz₁).1).2
      have hz₂_lt : z₂.2 < T := (mem_filter.1 (mem_filter.1 hz₂).1).2
      have hf2 : z₂.2 + t₂.val * T = z₁.2 + t₁.val * T := congrArg Prod.snd heq
      have hd1 : (z₁.2 + t₁.val * T) / T = t₁.val := by
        rw [add_comm, mul_add_div_eq (by omega : 0 < T) hz₁_lt]
      have hd2 : (z₂.2 + t₂.val * T) / T = t₂.val := by
        rw [add_comm, mul_add_div_eq (by omega : 0 < T) hz₂_lt]
      exact hne (Fin.ext (by rw [← hd1, ← hf2, hd2])))
  rw [hsplit]
  exact (μ.triangle _ _).trans (by push_cast at hS_bound; linarith)

/-- Shell cotype pigeonhole: if `F ((r_min + k * M) * T) < 2^k * F (r_min * T)` with
`M^(1/q) * η ≥ 4 * C`, then some shell `twoThreeLattice ((r + 1) * T) \ twoThreeLattice (r * T)`
has norm at most `η * F ((r + 1) * T)`. -/
lemma SpreadingNorm.twoThreeVec_shell_exists (μ : SpreadingNorm 𝕜)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] (hFR : μ.FinRepIn X)
    {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (hC : HasCotype X (ENNReal.ofReal q) C)
    (γ : ℝ) {T M r_min k : ℕ} (hT : 1 ≤ T) (hM : 1 ≤ M) (hr_min : 1 ≤ r_min) (_hk : 1 ≤ k)
    {η : ℝ} (hη : 0 < η) (hMη : 4 * (C : ℝ) ≤ (M : ℝ) ^ (1 / q) * η)
    (hgrowth : μ (twoThreeVec 𝕜 ((r_min + k * M) * T) γ
        (twoThreeLattice ((r_min + k * M) * T))) <
      (2 : ℝ) ^ k * μ (twoThreeVec 𝕜 (r_min * T) γ (twoThreeLattice (r_min * T)))) :
    ∃ r : ℕ, r_min ≤ r ∧ r < r_min + k * M ∧
      μ (twoThreeVec 𝕜 ((r + 1) * T) γ
        (twoThreeLattice ((r + 1) * T) \ twoThreeLattice (r * T))) ≤
        η * μ (twoThreeVec 𝕜 ((r + 1) * T) γ (twoThreeLattice ((r + 1) * T))) := by
  let F : ℕ → ℝ := fun L ↦ μ (twoThreeVec 𝕜 L γ (twoThreeLattice L))
  have hF_mono : Monotone F := fun L₁ L₂ hL ↦ by
    dsimp only [F]
    rw [μ.twoThreeVec_scale_eq hL γ Subset.rfl]
    exact μ.twoThreeVec_mono_subset (twoThreeLattice_mono hL) Subset.rfl
  have hex_step : ∃ s < k, F ((r_min + (s + 1) * M) * T) ≤ 2 * F ((r_min + s * M) * T) := by
    by_contra hnot
    push Not at hnot
    have hind : ∀ s ≤ k, (2 : ℝ) ^ s * F (r_min * T) ≤ F ((r_min + s * M) * T) := by
      intro s
      induction s with
      | zero => intro _; simp
      | succ s ih =>
        intro hs
        have h1 := ih (by omega)
        have h2 := hnot s (by omega)
        calc (2 : ℝ) ^ (s + 1) * F (r_min * T)
            = 2 * ((2 : ℝ) ^ s * F (r_min * T)) := by rw [pow_succ']; ring
          _ ≤ 2 * F ((r_min + s * M) * T) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ F ((r_min + (s + 1) * M) * T) := h2.le
    exact (not_le.2 hgrowth) (hind k le_rfl)
  obtain ⟨s, hs_lt, hstep⟩ := hex_step
  set r₀ : ℕ := r_min + s * M
  set L_hi : ℕ := (r₀ + M) * T
  have hL_hi_eq : L_hi = (r_min + (s + 1) * M) * T := by
    dsimp only [L_hi, r₀]; ring
  let Sh : Fin M → Finset (ℕ × ℕ) := fun j ↦
    twoThreeLattice ((r₀ + j.val + 1) * T) \ twoThreeLattice ((r₀ + j.val) * T)
  have hSh_sub : ∀ j : Fin M, Sh j ⊆ twoThreeLattice L_hi := fun j ↦
    sdiff_subset.trans (twoThreeLattice_mono (Nat.mul_le_mul_right T (by omega)))
  have hSh_disj : Pairwise fun j₁ j₂ : Fin M ↦ Disjoint (Sh j₁) (Sh j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [Sh, Finset.mem_sdiff] at hz₁ hz₂
    rcases lt_or_gt_of_ne (Fin.ext_iff.not.1 hne) with hlt | hgt
    · exact hz₂.2 (twoThreeLattice_mono (Nat.mul_le_mul_right T (by omega)) hz₁.1)
    · exact hz₁.2 (twoThreeLattice_mono (Nat.mul_le_mul_right T (by omega)) hz₂.1)
  have hvec_disj : Pairwise fun j₁ j₂ : Fin M ↦
      Disjoint (twoThreeVec 𝕜 L_hi γ (Sh j₁)).support (twoThreeVec 𝕜 L_hi γ (Sh j₂)).support := by
    intro j₁ j₂ hne
    rw [twoThreeVec_support (hSh_sub j₁), twoThreeVec_support (hSh_sub j₂), Finset.disjoint_left]
    intro k hk₁ hk₂
    obtain ⟨z₁, hz₁, hks₁⟩ := mem_biUnion.1 hk₁
    obtain ⟨z₂, hz₂, hks₂⟩ := mem_biUnion.1 hk₂
    have hz_ne : z₁ ≠ z₂ := fun h ↦ Finset.disjoint_left.1 (hSh_disj hne) hz₁ (h ▸ hz₂)
    exact Finset.disjoint_left.1
      (twoThreeSlot_disjoint (hSh_sub j₁ hz₁) (hSh_sub j₂ hz₂) hz_ne) hks₁ hks₂
  have hsum_eq : ∑ j : Fin M, twoThreeVec 𝕜 L_hi γ (Sh j) =
      twoThreeVec 𝕜 L_hi γ ((univ : Finset (Fin M)).biUnion Sh) := by
    simp only [twoThreeVec]
    rw [Finset.sum_biUnion fun j₁ _ j₂ _ hne ↦ hSh_disj hne]
  have hcot := μ.cotype_disjoint_sum hFR hq hC (fun j : Fin M ↦ twoThreeVec 𝕜 L_hi γ (Sh j))
    hvec_disj
  rw [hsum_eq] at hcot
  have hsum_le : μ (twoThreeVec 𝕜 L_hi γ ((univ : Finset (Fin M)).biUnion Sh)) ≤ F L_hi :=
    μ.twoThreeVec_mono_subset (biUnion_subset.2 fun j _ ↦ hSh_sub j) Subset.rfl
  by_contra hnone
  push Not at hnone
  have hq_pos : 0 < q := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.2 (by omega)
  have hr₀_ge1 : 1 ≤ r₀ := by dsimp [r₀]; omega
  have hFr₀_pos : 0 < F (r₀ * T) :=
    lt_of_lt_of_le zero_lt_one (μ.one_le_twoThreeVec_lattice (by nlinarith) γ)
  have hj_gt : ∀ j : Fin M, η * F (r₀ * T) < μ (twoThreeVec 𝕜 L_hi γ (Sh j)) := by
    intro j
    have hlt_r : r₀ + j.val < r_min + k * M := by
      have hmul : (s + 1) * M ≤ k * M := Nat.mul_le_mul_right M hs_lt
      have := j.isLt
      dsimp only [r₀]; nlinarith
    have hgt := hnone (r₀ + j.val) (by dsimp [r₀]; omega) hlt_r
    have hscale : μ (twoThreeVec 𝕜 ((r₀ + j.val + 1) * T) γ (Sh j)) =
        μ (twoThreeVec 𝕜 L_hi γ (Sh j)) :=
      μ.twoThreeVec_scale_eq (Nat.mul_le_mul_right T (by omega)) γ sdiff_subset
    rw [hscale] at hgt
    have hleF : F (r₀ * T) ≤ F ((r₀ + j.val + 1) * T) :=
      hF_mono (Nat.mul_le_mul_right T (by omega))
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hleF hη.le) hgt
  have hstrict : (M : ℝ) ^ (1 / q) * (η * F (r₀ * T)) <
      (∑ j : Fin M, μ (twoThreeVec 𝕜 L_hi γ (Sh j)) ^ q) ^ (1 / q) := by
    have hterm : ∀ j : Fin M,
        (η * F (r₀ * T)) ^ q < μ (twoThreeVec 𝕜 L_hi γ (Sh j)) ^ q := fun j ↦
      Real.rpow_lt_rpow (by positivity) (hj_gt j) hq_pos
    have hne_univ : (univ : Finset (Fin M)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    have hsum_lt : (M : ℝ) * (η * F (r₀ * T)) ^ q <
        ∑ j : Fin M, μ (twoThreeVec 𝕜 L_hi γ (Sh j)) ^ q := by
      have : ∑ _j : Fin M, (η * F (r₀ * T)) ^ q = (M : ℝ) * (η * F (r₀ * T)) ^ q := by simp
      rw [← this]
      exact Finset.sum_lt_sum_of_nonempty hne_univ fun j _ ↦ hterm j
    calc (M : ℝ) ^ (1 / q) * (η * F (r₀ * T))
        = (M : ℝ) ^ (1 / q) * ((η * F (r₀ * T)) ^ q) ^ (1 / q) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
      _ = ((M : ℝ) * (η * F (r₀ * T)) ^ q) ^ (1 / q) := by
            rw [Real.mul_rpow hM_pos.le (by positivity)]
      _ < (∑ j : Fin M, μ (twoThreeVec 𝕜 L_hi γ (Sh j)) ^ q) ^ (1 / q) :=
            Real.rpow_lt_rpow (by positivity) hsum_lt (by positivity)
  have hchain : (M : ℝ) ^ (1 / q) * (η * F (r₀ * T)) < 4 * (C : ℝ) * F (r₀ * T) := by
    calc (M : ℝ) ^ (1 / q) * (η * F (r₀ * T))
        < 2 * (C : ℝ) * F L_hi :=
          hstrict.trans_le (hcot.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)))
      _ ≤ 2 * (C : ℝ) * (2 * F (r₀ * T)) :=
          mul_le_mul_of_nonneg_left (hL_hi_eq.symm ▸ hstep) (by positivity)
      _ = 4 * (C : ℝ) * F (r₀ * T) := by ring
  have hcontr : (M : ℝ) ^ (1 / q) * η < 4 * (C : ℝ) := by
    have : ((M : ℝ) ^ (1 / q) * η) * F (r₀ * T) < (4 * (C : ℝ)) * F (r₀ * T) := by linarith
    exact lt_of_mul_lt_mul_right this hFr₀_pos.le
  linarith

/-- Stretching a lattice vector by `2^c * 3^d` inside `contigBlock n a` shifts its support by
`(c, d)` and rescales its norm by `(2^c * 3^d)^γ`. -/
lemma SpreadingNorm.contigBlock_stretchBlock_twoThreeVec (μ : SpreadingNorm 𝕜)
    {n L c d : ℕ} {a : ℕ →₀ 𝕜} (ha : a.support ⊆ range n) (hn : 0 < n) (γ : ℝ)
    {S : Finset (ℕ × ℕ)} (hS : S ⊆ twoThreeLattice L)
    (hS' : S.image (fun z : ℕ × ℕ ↦ (z.1 + c, z.2 + d)) ⊆ twoThreeLattice L) :
    μ (contigBlock n a (stretchBlock (2 ^ c * 3 ^ d) (twoThreeVec 𝕜 L γ S))) =
      ((2 ^ c * 3 ^ d : ℕ) : ℝ) ^ γ *
        μ (contigBlock n a
          (twoThreeVec 𝕜 L γ (S.image (fun z : ℕ × ℕ ↦ (z.1 + c, z.2 + d))))) := by
  set m : ℕ := 2 ^ c * 3 ^ d
  have hm : 0 < m := by positivity
  let shift : ℕ × ℕ → ℕ × ℕ := fun z ↦ (z.1 + c, z.2 + d)
  let S' : Finset (ℕ × ℕ) := S.image shift
  let u₁ : ℕ →₀ 𝕜 := stretchBlock m (twoThreeVec 𝕜 L γ S)
  let u₂ : ℕ →₀ 𝕜 := (((m : ℝ) ^ γ : ℝ) : 𝕜) • twoThreeVec 𝕜 L γ S'
  have hu₂_supp : u₂.support = S'.biUnion (twoThreeSlot L) := by
    ext k
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ γ := Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) γ
    dsimp only [u₂]
    rw [Finsupp.mem_support_iff, smul_apply, smul_eq_mul, mul_ne_zero_iff]
    have hne0 : (((m : ℝ) ^ γ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hm_pos.ne'
    rw [and_iff_right hne0, ← Finsupp.mem_support_iff, twoThreeVec_support hS']
  have hu₁_supp : ∀ k, k ∈ u₁.support ↔
      ∃ z ∈ S, k / m ∈ twoThreeSlot L z := by
    intro k
    rw [Finsupp.mem_support_iff, stretchBlock_apply hm, ← Finsupp.mem_support_iff,
      twoThreeVec_support hS, mem_biUnion]
  let f : ℕ → ℕ := fun k ↦
    ((((k / m) / 2 ^ L) / L + c) * L + (((k / m) / 2 ^ L) % L + d)) * 2 ^ L +
      ((k / m) % 2 ^ L) * m + k % m
  have hf_at : ∀ z ∈ S, ∀ k, k / m ∈ twoThreeSlot L z →
      f k = ((shift z).1 * L + (shift z).2) * 2 ^ L + (((k / m) % 2 ^ L) * m + k % m) ∧
      ((k / m) % 2 ^ L) * m + k % m < twoThreeWeight (shift z) ∧
      f k ∈ twoThreeSlot L (shift z) := by
    intro z hz k hkm
    have hd := twoThreeSlot_decode (hS hz) hkm
    have hfk : f k = ((shift z).1 * L + (shift z).2) * 2 ^ L +
        (((k / m) % 2 ^ L) * m + k % m) := by
      dsimp only [f, shift]; rw [hd.1, hd.2.1]; ring
    have hr_lt : ((k / m) % 2 ^ L) * m + k % m < twoThreeWeight (shift z) := by
      have hw_add : twoThreeWeight (shift z) = m * twoThreeWeight z := twoThreeWeight_add z c d
      have hrm : k % m < m := Nat.mod_lt k hm
      have hmul : ((k / m) % 2 ^ L + 1) * m ≤ twoThreeWeight z * m :=
        Nat.mul_le_mul_right m hd.2.2
      rw [hw_add, mul_comm m]
      nlinarith
    exact ⟨hfk, hr_lt, mem_twoThreeSlot_iff.2 ⟨_, hr_lt, hfk.symm⟩⟩
  have heq : μ (contigBlock n a u₁) = μ (contigBlock n a u₂) := by
    refine μ.contigBlock_eq_of_orderIso_support ha hn (f := f) ?_ ?_ ?_
    · intro k₁ hk₁ k₂ hk₂ hlt
      obtain ⟨z₁, hz₁, hkm₁⟩ := (hu₁_supp k₁).1 hk₁
      obtain ⟨z₂, hz₂, hkm₂⟩ := (hu₁_supp k₂).1 hk₂
      have hf₁ := hf_at z₁ hz₁ k₁ hkm₁
      have hf₂ := hf_at z₂ hz₂ k₂ hkm₂
      by_cases hzeq : z₁ = z₂
      · subst hzeq
        rw [hf₁.1, hf₂.1]
        obtain ⟨r₁, hr₁, hslot₁⟩ := mem_twoThreeSlot_iff.1 hkm₁
        obtain ⟨r₂, hr₂, hslot₂⟩ := mem_twoThreeSlot_iff.1 hkm₂
        have h2L₁ : r₁ < 2 ^ L := lt_trans hr₁ (twoThreeLattice_weight_lt (hS hz₁))
        have h2L₂ : r₂ < 2 ^ L := lt_trans hr₂ (twoThreeLattice_weight_lt (hS hz₂))
        have hmod₁ : (k₁ / m) % 2 ^ L = r₁ := by rw [← hslot₁, mul_add_mod_eq h2L₁]
        have hmod₂ : (k₂ / m) % 2 ^ L = r₂ := by rw [← hslot₂, mul_add_mod_eq h2L₂]
        rw [hmod₁, hmod₂]
        have hdm₁ : k₁ = (k₁ / m) * m + k₁ % m := by rw [mul_comm, Nat.div_add_mod]
        have hdm₂ : k₂ = (k₂ / m) * m + k₂ % m := by rw [mul_comm, Nat.div_add_mod]
        have hrm₁ : k₁ % m < m := Nat.mod_lt k₁ hm
        have hrm₂ : k₂ % m < m := Nat.mod_lt k₂ hm
        rcases lt_or_eq_of_le (Nat.div_le_div_right (c := m) hlt.le) with hdiv | hdiv
        · have hr12 : r₁ < r₂ := by rw [← hslot₁, ← hslot₂] at hdiv; omega
          have hmul : (r₁ + 1) * m ≤ r₂ * m := Nat.mul_le_mul_right m hr12
          rw [add_mul, one_mul] at hmul
          omega
        · have hr12 : r₁ = r₂ := by rw [← hslot₁, ← hslot₂] at hdiv; omega
          have hm12 : k₁ % m < k₂ % m := by rw [hdiv] at hdm₁; omega
          rw [hr12]; omega
      · have hlex : z₁.1 < z₂.1 ∨ (z₁.1 = z₂.1 ∧ z₁.2 < z₂.2) := by
          by_contra hnot; push Not at hnot
          have hlex' : z₂.1 < z₁.1 ∨ (z₂.1 = z₁.1 ∧ z₂.2 < z₁.2) := by
            rcases lt_or_eq_of_le hnot.1 with h1 | h1
            · exact Or.inl h1
            · exact Or.inr ⟨h1, lt_of_le_of_ne (hnot.2 h1.symm)
                fun h2 ↦ hzeq (Prod.ext h1.symm h2.symm)⟩
          have hgt := twoThreeSlot_lt_of_lex (hS hz₂) (hS hz₁) hlex' hkm₂ hkm₁
          have hle_div : k₁ / m ≤ k₂ / m := Nat.div_le_div_right hlt.le
          omega
        have hlex' : (shift z₁).1 < (shift z₂).1 ∨
            ((shift z₁).1 = (shift z₂).1 ∧ (shift z₁).2 < (shift z₂).2) := by
          dsimp only [shift]
          rcases hlex with h1 | ⟨h1, h2⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, by omega⟩
        exact twoThreeSlot_lt_of_lex (hS' (mem_image_of_mem _ hz₁))
          (hS' (mem_image_of_mem _ hz₂)) hlex' hf₁.2.2 hf₂.2.2
    · ext j
      rw [mem_image, hu₂_supp, mem_biUnion]
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨z, hz, hkm⟩ := (hu₁_supp k).1 hk
        exact ⟨shift z, mem_image_of_mem _ hz, (hf_at z hz k hkm).2.2⟩
      · rintro ⟨w, hw, hjs⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hw
        obtain ⟨s, hs, rfl⟩ := mem_twoThreeSlot_iff.1 hjs
        have hw_add : twoThreeWeight (shift z) = m * twoThreeWeight z := twoThreeWeight_add z c d
        have hsm : s / m < twoThreeWeight z := by
          rw [hw_add, mul_comm] at hs
          exact (Nat.div_lt_iff_lt_mul hm).2 hs
        let k := ((z.1 * L + z.2) * 2 ^ L + s / m) * m + s % m
        have hk_div : k / m = (z.1 * L + z.2) * 2 ^ L + s / m :=
          mul_add_div_eq hm (Nat.mod_lt s hm)
        have hk_mod : k % m = s % m := mul_add_mod_eq (Nat.mod_lt s hm)
        have hkm : k / m ∈ twoThreeSlot L z := mem_twoThreeSlot_iff.2 ⟨s / m, hsm, hk_div.symm⟩
        refine ⟨k, (hu₁_supp k).2 ⟨z, hz, hkm⟩, ?_⟩
        have hs2L : s / m < 2 ^ L := lt_trans hsm (twoThreeLattice_weight_lt (hS hz))
        have hkm_mod : (k / m) % 2 ^ L = s / m := by rw [hk_div, mul_add_mod_eq hs2L]
        rw [(hf_at z hz k hkm).1, hkm_mod, hk_mod, mul_comm (s / m), Nat.div_add_mod]
    · intro k hk
      obtain ⟨z, hz, hkm⟩ := (hu₁_supp k).1 hk
      have hf' := hf_at z hz k hkm
      dsimp only [u₁, u₂]
      rw [smul_apply, smul_eq_mul, stretchBlock_apply hm,
        twoThreeVec_apply_of_mem hS hz hkm,
        twoThreeVec_apply_of_mem hS' (mem_image_of_mem _ hz) hf'.2.2,
        ← RCLike.ofReal_mul]
      congr 1
      have hw_add : (twoThreeWeight (shift z) : ℝ) = (m : ℝ) * (twoThreeWeight z : ℝ) := by
        exact_mod_cast twoThreeWeight_add z c d
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hw_pos : (0 : ℝ) < (twoThreeWeight z : ℝ) := Nat.cast_pos.2 (twoThreeWeight_pos z)
      rw [hw_add, Real.mul_rpow hm_pos.le hw_pos.le, ← mul_assoc, ← Real.rpow_add hm_pos,
        add_neg_cancel, Real.rpow_zero, one_mul]
  rw [heq]
  dsimp only [u₂]
  rw [contigBlock_smul_right ha hn, μ.smul, RCLike.norm_ofReal,
    abs_of_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 hm) γ)]

/-- Direct stretch-shift identity on `twoThreeVec` without interleaving. -/
lemma SpreadingNorm.stretchBlock_twoThreeVec (μ : SpreadingNorm 𝕜)
    {L c d : ℕ} (γ : ℝ) {S : Finset (ℕ × ℕ)} (hS : S ⊆ twoThreeLattice L)
    (hS' : S.image (fun z : ℕ × ℕ ↦ (z.1 + c, z.2 + d)) ⊆ twoThreeLattice L) :
    μ (stretchBlock (2 ^ c * 3 ^ d) (twoThreeVec 𝕜 L γ S)) =
      ((2 ^ c * 3 ^ d : ℕ) : ℝ) ^ γ *
        μ (twoThreeVec 𝕜 L γ (S.image (fun z : ℕ × ℕ ↦ (z.1 + c, z.2 + d)))) := by
  have h1 : ∀ u : ℕ →₀ 𝕜, contigBlock 1 (Finsupp.single 0 (1 : 𝕜)) u = u := fun u ↦ by
    ext k
    have hsupp : (Finsupp.single 0 (1 : 𝕜)).support ⊆ range 1 := by simp
    rw [contigBlock_apply hsupp one_pos]
    simp [Nat.mod_one]
  have hsupp : (Finsupp.single 0 (1 : 𝕜)).support ⊆ range 1 := by simp
  have h := μ.contigBlock_stretchBlock_twoThreeVec hsupp one_pos γ hS hS'
  rwa [h1, h1] at h

end TwoThreeLattice

end TauCeti

end

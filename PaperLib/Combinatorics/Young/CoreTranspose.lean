module

public import PaperLib.Combinatorics.Young.RunnerPerm

import TauCeti.Combinatorics.Young.BoxShuffle
import TauCeti.Data.Finset.Sort

/-!
# Complement-Reversal of Bounded Beta-Sets and Conjugate Duality of Cores and Quotients

This module establishes the complement-reversal partition of `{0, ..., N + M - 1}` induced by
bounded $\beta$-numbers of a Young diagram and its transpose, the arithmetic $\beta$-number
identities relating `YoungDiagram.betaNumber` on residue classes modulo $t$ to Macdonald's
$t$-quotients, and conjugate duality for `YoungDiagram.macdonaldCore`,
`YoungDiagram.macdonaldQuotient`, `YoungDiagram.macdonaldQuot`, and `YoungDiagram.runnerCount`.

## Main declarations

- `YoungDiagram.disjoint_image_betaNumber_image_sub_transpose`,
  `YoungDiagram.image_betaNumber_union_image_sub_transpose`: complement-reversal partition of
  `Finset.range (N + M)`.
- `YoungDiagram.colLen_macdonaldQuot_le_runnerCount`,
  `YoungDiagram.colLen_macdonaldCore_le_of_colLen_le`, `YoungDiagram.runnerCount_macdonaldCore`,
  `YoungDiagram.runnerCount_bot_mul`, `YoungDiagram.runnerCount_succ_mul`,
  `YoungDiagram.runner_betaNumber_eq`, `YoungDiagram.betaNumber_runnerSortPerm_block_offset_eq`:
  runner bounds, invariance under `macdonaldCore`, row-block shift, and runner $\beta$-enumeration.
- `YoungDiagram.runnerCount_add_transpose`, `YoungDiagram.macdonaldQuot_transpose`,
  `YoungDiagram.macdonaldQuotient_transpose`, `YoungDiagram.macdonaldCore_transpose`: conjugate
  duality for runner counts, Macdonald $t$-quotients, and $t$-cores.

## References

* Seamus P. Albion, *Universal characters twisted by roots of unity*, arXiv:2212.07343 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Finset

namespace YoungDiagram

section ComplementAndDuality

/-- Disjointness of bounded $\beta$-numbers and reflected transpose $\beta$-numbers:
when `μ.colLen 0 ≤ N`, the images of `Finset.range N` under `μ.betaNumber N` and
`Finset.range M` under `j ↦ N + M - 1 - μ.transpose.betaNumber M j` are disjoint. -/
theorem disjoint_image_betaNumber_image_sub_transpose {μ : YoungDiagram} {N M : ℕ}
    (hN : μ.colLen 0 ≤ N) :
    Disjoint ((Finset.range N).image (μ.betaNumber N))
      ((Finset.range M).image fun j ↦ N + M - 1 - μ.transpose.betaNumber M j) := by
  rw [Finset.disjoint_left]
  rintro x hx hy
  rw [Finset.mem_image] at hx hy
  obtain ⟨i, hi, rfl⟩ := hx
  obtain ⟨j, hj, hxy⟩ := hy
  rw [Finset.mem_range] at hi hj
  have hrow0 : μ.transpose.rowLen j = μ.colLen j := rowLen_transpose μ j
  have hcolj : μ.colLen j ≤ μ.colLen 0 := μ.colLen_anti 0 j j.zero_le
  have hle : μ.transpose.betaNumber M j ≤ N + M - 1 := by
    rw [betaNumber_def, hrow0]; omega
  have hne := μ.rowLen_add_colLen_ne_add_add_one i j
  rw [betaNumber_def, betaNumber_def, hrow0] at hxy
  omega

/-- Partition of `Finset.range (N + M)` into bounded $\beta$-numbers of `μ` and reflected
transpose $\beta$-numbers of `μ.transpose`, for `μ.colLen 0 ≤ N` and `μ.rowLen 0 ≤ M`. -/
theorem image_betaNumber_union_image_sub_transpose {μ : YoungDiagram} {N M : ℕ}
    (hN : μ.colLen 0 ≤ N) (hM : μ.rowLen 0 ≤ M) :
    (Finset.range N).image (μ.betaNumber N) ∪
        ((Finset.range M).image fun j ↦ N + M - 1 - μ.transpose.betaNumber M j) =
      Finset.range (N + M) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · rw [Finset.union_subset_iff]
    refine ⟨Finset.image_subset_iff.mpr fun i hi ↦ ?_, Finset.image_subset_iff.mpr fun j hj ↦ ?_⟩
    · rw [Finset.mem_range] at hi ⊢
      have hrow : μ.rowLen i ≤ M := (μ.rowLen_anti 0 i i.zero_le).trans hM
      rw [betaNumber_def]; omega
    · rw [Finset.mem_range] at hj ⊢
      have hpos : 0 < N + M := by omega
      omega
  · have hdisj := disjoint_image_betaNumber_image_sub_transpose (M := M) hN
    rw [Finset.card_union_of_disjoint hdisj]
    have hinj1 : Set.InjOn (μ.betaNumber N) (Finset.range N : Set ℕ) := fun a ha b hb h ↦
      μ.injOn_betaNumber N (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h
    have hinj2 : Set.InjOn (fun j ↦ N + M - 1 - μ.transpose.betaNumber M j)
        (Finset.range M : Set ℕ) := by
      intro a ha b hb h
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      have hcol_a : μ.transpose.rowLen a ≤ N := by
        rw [rowLen_transpose]; exact (μ.colLen_anti 0 a a.zero_le).trans hN
      have hcol_b : μ.transpose.rowLen b ≤ N := by
        rw [rowLen_transpose]; exact (μ.colLen_anti 0 b b.zero_le).trans hN
      have hle_a : μ.transpose.betaNumber M a ≤ N + M - 1 := by
        rw [betaNumber_def]
        have hM_pos : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
        omega
      have hle_b : μ.transpose.betaNumber M b ≤ N + M - 1 := by
        rw [betaNumber_def]
        have hM_pos : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
        omega
      have heq : μ.transpose.betaNumber M a = μ.transpose.betaNumber M b := by
        have hM_pos : 1 ≤ M := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
        have hNM_pos : 1 ≤ N + M := by omega
        have h_sub : N + M - 1 - μ.transpose.betaNumber M a =
            N + M - 1 - μ.transpose.betaNumber M b := h
        omega
      exact μ.transpose.injOn_betaNumber M ha hb heq
    rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
      Finset.card_range, Finset.card_range, Finset.card_range]

private theorem intBetaNumber_lt_zero_of_colLen_le {μ : YoungDiagram} {N i : ℕ}
    (hN : μ.colLen 0 ≤ N) (hi : N ≤ i) : μ.intBetaNumber i + (N : ℤ) - 1 < 0 := by
  rw [μ.intBetaNumber_eq_neg_of_colLen_le (hN.trans hi)]; omega

private theorem exists_lt_betaNumber_eq_mul_add_iff_mem_abacusRunner {t : ℕ}
    (μ : YoungDiagram) (n : ℕ) (hN : μ.colLen 0 ≤ n * t) (r : Fin t) (q : ℕ) :
    (∃ i < n * t, μ.betaNumber (n * t) i = t * q + r.val) ↔
      (q : ℤ) - (n : ℤ) + (if r.val + 1 = t then 1 else 0) ∈
        μ.abacusRunner t (macdonaldIdxEquiv t r).val := by
  have hr_lt : r.val < t := r.isLt
  have hm_eq : (macdonaldIdxEquiv t r).val = (r.val + 1) % t := rfl
  rw [mem_abacusRunner_iff]
  have hshift (i : ℕ) :
      ((t : ℤ) * ((q : ℤ) - (n : ℤ) + (if r.val + 1 = t then 1 else 0)) +
          ((macdonaldIdxEquiv t r).val : ℤ)) =
        ((t * q + r.val : ℕ) : ℤ) - (n : ℤ) * (t : ℤ) + 1 := by
    rw [hm_eq]
    split_ifs with hr1
    · have : (r.val + 1) % t = 0 := by rw [hr1, Nat.mod_self]
      rw [this, Nat.cast_zero, add_zero]
      have : (r.val : ℤ) + 1 = (t : ℤ) := by exact_mod_cast hr1
      push_cast; linarith
    · have : (r.val + 1) % t = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [this]
      push_cast; ring
  constructor
  · rintro ⟨i, hi, hβ⟩
    refine ⟨i, ?_⟩
    have h1 := μ.betaNumber_eq_intBetaNumber_add hi
    rw [hβ] at h1
    rw [hshift i]
    push_cast at h1 ⊢; linarith
  · rintro ⟨i, hi⟩
    rw [hshift i] at hi
    have hi_lt : i < n * t := by
      by_contra hge
      have hneg := intBetaNumber_lt_zero_of_colLen_le hN (Nat.not_lt.mp hge)
      have hpos : (0 : ℤ) ≤ ((t * q + r.val : ℕ) : ℤ) := Int.natCast_nonneg _
      have hcast : ((n * t : ℕ) : ℤ) = (n : ℤ) * (t : ℤ) := by push_cast; ring
      rw [hcast] at hneg
      linarith
    refine ⟨i, hi_lt, ?_⟩
    have h1 := μ.betaNumber_eq_intBetaNumber_add hi_lt
    zify
    push_cast at h1 hi ⊢
    linarith

/-- Shifted abacus runner charge `c_{(r + 1) mod t}(μ) + n - [r + 1 = t]` governing the finite
Macdonald runner count `μ.runnerCount t (n * t) r`. -/
noncomputable def macdonaldChargeShift {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (n : ℕ)
    (r : Fin t) : ℤ :=
  μ.pAbacusCharge t ht (macdonaldIdxEquiv t r) + (n : ℤ) - (if r.val + 1 = t then 1 else 0)

/-- Definitional formula for `YoungDiagram.macdonaldChargeShift`. -/
theorem macdonaldChargeShift_def {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (n : ℕ) (r : Fin t) :
    macdonaldChargeShift ht μ n r =
      μ.pAbacusCharge t ht (macdonaldIdxEquiv t r) + (n : ℤ) - (if r.val + 1 = t then 1 else 0) :=
  (rfl)

private theorem exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet {t : ℕ} (ht : 1 ≤ t)
    (μ : YoungDiagram) (n : ℕ) (hN : μ.colLen 0 ≤ n * t) (r : Fin t) (q : ℕ) :
    (∃ i < n * t, μ.betaNumber (n * t) i = t * q + r.val) ↔
      (q : ℤ) ∈ (μ.macdonaldQuotient t r).shiftedBetaSet (macdonaldChargeShift ht μ n r) := by
  rw [exists_lt_betaNumber_eq_mul_add_iff_mem_abacusRunner μ n hN r q,
    abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ (macdonaldIdxEquiv t r),
    mem_shiftedBetaSet_iff, mem_shiftedBetaSet_iff, macdonaldQuotient_def]
  simp only [macdonaldChargeShift]
  constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by linarith⟩

private theorem neg_mem_shiftedBetaSet_macdonaldChargeShift {t : ℕ} (ht : 1 ≤ t)
    (μ : YoungDiagram) (n : ℕ) (hN : μ.colLen 0 ≤ n * t) (r : Fin t) {z : ℤ} (hz : z < 0) :
    z ∈ (μ.macdonaldQuotient t r).shiftedBetaSet (macdonaldChargeShift ht μ n r) := by
  have hz_le : z ≤ -1 := by omega
  have hmem_run : z - (n : ℤ) + (if r.val + 1 = t then 1 else 0) ∈
      μ.abacusRunner t (macdonaldIdxEquiv t r).val := by
    rw [mem_abacusRunner_iff]
    let M : ℤ := (t : ℤ) * (z - (n : ℤ) + (if r.val + 1 = t then 1 else 0)) +
      ((macdonaldIdxEquiv t r).val : ℤ)
    have hM_neg : M < -(n : ℤ) * (t : ℤ) + 1 := by
      have hr_lt : r.val < t := r.isLt
      have hm_eq : (macdonaldIdxEquiv t r).val = (r.val + 1) % t := rfl
      dsimp [M]; rw [hm_eq]
      split_ifs with hr1
      · have hmod0 : (r.val + 1) % t = 0 := by rw [hr1, Nat.mod_self]
        rw [hmod0, Nat.cast_zero, add_zero]
        have hlt : (t : ℤ) * (z - (n : ℤ) + 1) ≤ (t : ℤ) * (-(n : ℤ)) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        linarith
      · have hmod : (r.val + 1) % t = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hlt : (t : ℤ) * (z - (n : ℤ)) ≤ (t : ℤ) * (-1 - (n : ℤ)) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hrt : (r.val : ℤ) + 1 < t := by exact_mod_cast (by omega : r.val + 1 < t)
        have ht_le : (t : ℤ) * (-1 - (n : ℤ)) = -(n : ℤ) * (t : ℤ) - (t : ℤ) := by ring
        have hcast : ((r.val + 1 : ℕ) : ℤ) = (r.val : ℤ) + 1 := by push_cast; ring
        have hzero : (if r.val + 1 = t then (1 : ℤ) else 0) = 0 :=
          ite_eq_right (fun h ↦ absurd h hr1)
        have hmul0 : (t : ℤ) * (z - (n : ℤ) + (if r.val + 1 = t then (1 : ℤ) else 0)) =
            (t : ℤ) * (z - (n : ℤ)) := by rw [hzero, add_zero]
        have hmul1 : (t : ℤ) * (z - (n : ℤ) + 0) = (t : ℤ) * (z - (n : ℤ)) := by ring
        rw [hmul1, hcast]; linarith
    have hM_lt : M ≤ -((n * t : ℕ) : ℤ) := by
      have hcast : ((n * t : ℕ) : ℤ) = (n : ℤ) * (t : ℤ) := by push_cast; ring
      linarith
    have hge : n * t ≤ (-M).toNat := by
      have hcast : ((n * t : ℕ) : ℤ) = (n : ℤ) * (t : ℤ) := by push_cast; ring
      have hle : ((n * t : ℕ) : ℤ) ≤ -M := by linarith
      exact (Int.le_toNat (Int.le_trans (Int.natCast_nonneg _) hle)).mpr hle
    refine ⟨(-M).toNat, ?_⟩
    rw [μ.intBetaNumber_eq_neg_of_colLen_le (hN.trans hge)]
    have hM0 : M ≤ 0 := by
      have : (0 : ℤ) ≤ ((n * t : ℕ) : ℤ) := Int.natCast_nonneg _
      omega
    have hneg_toNat : ((-M).toNat : ℤ) = -M := Int.toNat_of_nonneg (by omega)
    dsimp [M] at hneg_toNat ⊢
    linarith
  rw [abacusRunner_eq_shiftedBetaSet_pCoreQuotientEquiv t ht μ (macdonaldIdxEquiv t r),
    mem_shiftedBetaSet_iff] at hmem_run
  obtain ⟨k, hk⟩ := hmem_run
  rw [mem_shiftedBetaSet_iff, macdonaldQuotient_def, macdonaldChargeShift]
  exact ⟨k, by linarith⟩

private theorem shiftedBetaSet_neg_eq_Iio {ν : YoungDiagram} {c : ℤ}
    (hneg : ∀ z : ℤ, z < 0 → z ∈ ν.shiftedBetaSet c) :
    ν.colLen 0 ≤ (c + 1).toNat ∧ 0 ≤ c + 1 ∧
      ∀ k : ℕ, k < (c + 1).toNat ↔ 0 ≤ ν.intBetaNumber k + c := by
  classical
  have hex : ∃ L : ℕ, ν.intBetaNumber L + c < 0 := ⟨ν.colLen 0 + c.toNat + 1, by
    rw [ν.intBetaNumber_eq_neg_of_colLen_le (by omega)]; omega⟩
  let L := Nat.find hex
  have hL : ν.intBetaNumber L + c < 0 := Nat.find_spec hex
  have hlt_L : ∀ k < L, 0 ≤ ν.intBetaNumber k + c := fun k hk ↦
    not_lt.mp (Nat.find_min hex hk)
  have hanti : ∀ {a b : ℕ}, a ≤ b → ν.intBetaNumber b + c ≤ ν.intBetaNumber a + c := fun hab ↦ by
    have := ν.strictAnti_intBetaNumber.antitone hab; linarith
  have hstrict : ∀ {a b : ℕ}, a < b → ν.intBetaNumber b + c < ν.intBetaNumber a + c := fun hab ↦ by
    have := ν.strictAnti_intBetaNumber hab; linarith
  have hge_L : ∀ k, L ≤ k → ν.intBetaNumber k + c < 0 := fun k hk ↦
    (hanti hk).trans_lt hL
  have hstep : ∀ m : ℕ, ν.intBetaNumber (L + m) + c = -((m : ℤ) + 1) := fun m ↦ by
    induction m with
    | zero =>
      rw [Nat.add_zero]
      obtain ⟨k₀, hk₀⟩ := (mem_shiftedBetaSet_iff).mp (hneg (-1) (by omega))
      have hk_ge : L ≤ k₀ := by
        by_contra hlt
        have := hlt_L k₀ (Nat.not_le.mp hlt)
        omega
      have hk_le : k₀ ≤ L := by
        by_contra hgt
        have := hstrict (Nat.not_le.mp hgt)
        omega
      obtain rfl : k₀ = L := le_antisymm hk_le hk_ge
      simpa using hk₀
    | succ m ih =>
      obtain ⟨k₀, hk₀⟩ := (mem_shiftedBetaSet_iff).mp (hneg (-((m : ℤ) + 2)) (by omega))
      have hk_gt : L + m < k₀ := by
        by_contra hle
        have := hanti (Nat.not_lt.mp hle)
        have h1 := ν.intBetaNumber (L + m) + c
        omega
      have hk_le : k₀ ≤ L + (m + 1) := by
        by_contra hgt
        have hlt_k := hstrict (Nat.not_le.mp hgt)
        have hge_step := hstrict (show L + m < L + (m + 1) by omega)
        omega
      have heq : k₀ = L + (m + 1) := by omega
      subst heq
      push_cast; linarith
  have hbig := hstep (ν.colLen 0)
  rw [ν.intBetaNumber_eq_neg_of_colLen_le (by omega)] at hbig
  have hc_ge : 0 ≤ c + 1 := by omega
  have hL_eq : L = (c + 1).toNat := by omega
  have hcol_le : ν.colLen 0 ≤ L := by
    by_contra hlt
    have hL_lt : L < ν.colLen 0 := Nat.not_le.mp hlt
    have hL_zero : ν.intBetaNumber L + c = -1 := by simpa using hstep 0
    have hrow : ν.rowLen L = 0 := by
      rw [intBetaNumber_apply] at hL_zero
      omega
    have hpos : 0 < ν.rowLen L := mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr hL_lt)
    omega
  refine ⟨hL_eq ▸ hcol_le, hc_ge, fun k ↦ ?_⟩
  rw [← hL_eq]
  exact ⟨fun hk ↦ hlt_L k hk, fun hk ↦ by_contra fun hge ↦ (hge_L k (Nat.not_lt.mp hge)).not_ge hk⟩

/-- Expresses `μ.runnerCount t (n * t) r` for `μ.colLen 0 ≤ n * t` as
`(macdonaldChargeShift ht μ n r + 1).toNat` with nonnegativity and quotient row-length bound. -/
theorem runnerCount_eq_toNat_macdonaldChargeShift {t : ℕ} (ht : 1 ≤ t)
    (μ : YoungDiagram) (n : ℕ) (hN : μ.colLen 0 ≤ n * t) (r : Fin t) :
    μ.runnerCount t (n * t) r.val = (macdonaldChargeShift ht μ n r + 1).toNat ∧
      (μ.macdonaldQuotient t r).colLen 0 ≤ μ.runnerCount t (n * t) r.val ∧
      0 ≤ macdonaldChargeShift ht μ n r + 1 := by
  set ν := μ.macdonaldQuotient t r
  set c := macdonaldChargeShift ht μ n r
  obtain ⟨hcol_le, hc_ge, hnonneg_iff⟩ := shiftedBetaSet_neg_eq_Iio
    (fun z hz ↦ neg_mem_shiftedBetaSet_macdonaldChargeShift ht μ n hN r hz)
  let m := (c + 1).toNat
  have hm_eq : (m : ℤ) = c + 1 := Int.toNat_of_nonneg hc_ge
  have hbij : μ.runnerCount t (n * t) r.val = m := by
    rw [runnerCount_def]
    symm
    have hcard_rng : m = (Finset.range m).card := (Finset.card_range m).symm
    rw [hcard_rng]
    refine Finset.card_bij
      (fun k hk ↦ (Classical.choose
        ((exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN r
          (ν.betaNumber m k)).mpr (by
            rw [mem_shiftedBetaSet_iff]
            have hkm : k < m := Finset.mem_range.mp hk
            have hβ := ν.betaNumber_eq_intBetaNumber_add hkm
            exact ⟨k, by rw [hβ, hm_eq]; ring⟩))))
      (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_range] at hk
      have hmem : (ν.betaNumber m k : ℤ) ∈ ν.shiftedBetaSet c :=
        mem_shiftedBetaSet_iff.mpr ⟨k, by rw [ν.betaNumber_eq_intBetaNumber_add hk, hm_eq]; ring⟩
      have hspec := Classical.choose_spec
        ((exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN r
          (ν.betaNumber m k)).mpr hmem)
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hspec.1, ?_⟩
      rw [hspec.2, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    · rw [Finset.mem_range] at hk₁ hk₂
      have hmem₁ : (ν.betaNumber m k₁ : ℤ) ∈ ν.shiftedBetaSet c :=
        mem_shiftedBetaSet_iff.mpr ⟨k₁, by rw [ν.betaNumber_eq_intBetaNumber_add hk₁, hm_eq]; ring⟩
      have hmem₂ : (ν.betaNumber m k₂ : ℤ) ∈ ν.shiftedBetaSet c :=
        mem_shiftedBetaSet_iff.mpr ⟨k₂, by rw [ν.betaNumber_eq_intBetaNumber_add hk₂, hm_eq]; ring⟩
      have hs₁ := Classical.choose_spec
        ((exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN r
          (ν.betaNumber m k₁)).mpr hmem₁)
      have hs₂ := Classical.choose_spec
        ((exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN r
          (ν.betaNumber m k₂)).mpr hmem₂)
      rw [heq, hs₂.2] at hs₁
      have hmul_eq : t * ν.betaNumber m k₁ = t * ν.betaNumber m k₂ := by
        have := hs₁.2; omega
      have hq_eq : ν.betaNumber m k₁ = ν.betaNumber m k₂ :=
        Nat.eq_of_mul_eq_mul_left ht hmul_eq
      exact ν.injOn_betaNumber m hk₁ hk₂ hq_eq
    · obtain ⟨hiN, hmod⟩ := Finset.mem_filter.mp hi
      rw [Finset.mem_range] at hiN
      have hdiv := Nat.div_add_mod (μ.betaNumber (n * t) i) t
      rw [hmod] at hdiv
      have hex : ∃ i' < n * t, μ.betaNumber (n * t) i' = t * (μ.betaNumber (n * t) i / t) + r.val :=
        ⟨i, hiN, hdiv.symm⟩
      obtain ⟨k, hk⟩ := (mem_shiftedBetaSet_iff).mp
        ((exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN r _).mp hex)
      have hk_lt : k < m := (hnonneg_iff k).mpr
        (by linarith [Int.natCast_nonneg (μ.betaNumber (n * t) i / t)])
      have hβ_eq : ν.betaNumber m k = μ.betaNumber (n * t) i / t := by
        have := ν.betaNumber_eq_intBetaNumber_add hk_lt
        have hcast : ((μ.betaNumber (n * t) i / t : ℕ) : ℤ) = ν.intBetaNumber k + c := hk.symm
        have hcast2 : ((ν.betaNumber m k : ℕ) : ℤ) = ((μ.betaNumber (n * t) i / t : ℕ) : ℤ) := by
          linarith
        exact_mod_cast hcast2
      refine ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
      have hmem : (ν.betaNumber m k : ℤ) ∈ ν.shiftedBetaSet c :=
        mem_shiftedBetaSet_iff.mpr ⟨k, by rw [ν.betaNumber_eq_intBetaNumber_add hk_lt, hm_eq]; ring⟩
      have hhex := (exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN r
        (ν.betaNumber m k)).mpr hmem
      have hs := Classical.choose_spec hhex
      have hbeq : μ.betaNumber (n * t) (Classical.choose hhex) = μ.betaNumber (n * t) i := by
        rw [hs.2, hβ_eq, hdiv]
      exact μ.injOn_betaNumber (n * t) hs.1 hiN hbeq
  exact ⟨hbij, hbij ▸ hcol_le, hc_ge⟩

/-- For `1 ≤ t`, `μ.colLen 0 ≤ n * t`, and `r < t`, the number of rows of `μ.macdonaldQuot t r`
is at most the finite runner count `μ.runnerCount t (n * t) r`. -/
theorem colLen_macdonaldQuot_le_runnerCount {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) {r : ℕ} (hr : r < t) :
    (μ.macdonaldQuot t r).colLen 0 ≤ μ.runnerCount t (n * t) r := by
  have h := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN ⟨r, hr⟩).2.1
  rwa [← macdonaldQuot_val t μ ⟨r, hr⟩] at h

/-- Taking `macdonaldCore t` preserves the $t$-abacus runner charge tuple `pAbacusCharge`. -/
@[simp, grind =]
theorem pAbacusCharge_macdonaldCore {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) :
    (μ.macdonaldCore t).pAbacusCharge t ht = μ.pAbacusCharge t ht := by
  funext s
  have hrun₁ := abacusRunner_pCoreQuotientEquiv_fst_eq_shiftedBetaSet_bot t ht μ s
  have hrun₂ := abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht (isCore_macdonaldCore ht μ) s
  have hcore_eq : (pCoreQuotientEquiv t ht μ).1.val = μ.macdonaldCore t := by
    rw [macdonaldCore_def, dite_eq_left ht]
  rw [hcore_eq] at hrun₁
  exact (shiftedBetaSet_inj.mp (hrun₂.symm.trans hrun₁)).1

/-- For `1 ≤ t` and `μ.colLen 0 ≤ n * t`, the core `μ.macdonaldCore t` also satisfies
`(μ.macdonaldCore t).colLen 0 ≤ n * t`. -/
theorem colLen_macdonaldCore_le_of_colLen_le {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) : (μ.macdonaldCore t).colLen 0 ≤ n * t := by
  by_contra hlt
  have hrow_pos : 0 < (μ.macdonaldCore t).rowLen (n * t) :=
    mem_iff_lt_rowLen.mp (mem_iff_lt_colLen.mpr (Nat.not_le.mp hlt))
  have hanti : ∀ i ≤ n * t, 1 - (n * t : ℤ) ≤ (μ.macdonaldCore t).intBetaNumber i := fun i hi ↦ by
    have := (μ.macdonaldCore t).strictAnti_intBetaNumber.antitone hi
    have hat : 1 - (n * t : ℤ) ≤ (μ.macdonaldCore t).intBetaNumber (n * t) := by
      rw [intBetaNumber_apply]; omega
    exact hat.trans this
  let S : Finset ((_ : Fin t) × ℕ) :=
    Finset.univ.sigma fun r : Fin t ↦ Finset.range (μ.runnerCount t (n * t) r.val)
  have hS_card : S.card = n * t := by
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ μ.runnerCount t (n * t) r) t,
      sum_runnerCount ht μ (n * t)]
  let f : ℕ → ((_ : Fin t) × ℕ) := fun i ↦
    let v : ℕ := ((μ.macdonaldCore t).intBetaNumber i + (n * t : ℤ) - 1).toNat
    ⟨⟨v % t, Nat.mod_lt _ ht⟩, v / t⟩
  have hf_mem : ∀ i ∈ Finset.range (n * t + 1), f i ∈ S := fun i hi ↦ by
    rw [Finset.mem_range] at hi
    have hi_le : i ≤ n * t := by omega
    have hge := hanti i hi_le
    let v : ℕ := ((μ.macdonaldCore t).intBetaNumber i + (n * t : ℤ) - 1).toNat
    have hv : (v : ℤ) = (μ.macdonaldCore t).intBetaNumber i + (n * t : ℤ) - 1 :=
      Int.toNat_of_nonneg (by omega)
    let r : Fin t := ⟨v % t, Nat.mod_lt _ ht⟩
    let Q : ℕ := v / t
    have hdiv : v = t * Q + r.val := by
      have := Nat.div_add_mod v t
      dsimp [Q, r]; omega
    have hmem_run : (Q : ℤ) - (n : ℤ) + (if r.val + 1 = t then 1 else 0) ∈
        (μ.macdonaldCore t).abacusRunner t (macdonaldIdxEquiv t r).val := by
      rw [mem_abacusRunner_iff]
      refine ⟨i, ?_⟩
      have hm_eq : (macdonaldIdxEquiv t r).val = (r.val + 1) % t := rfl
      have hr_lt : r.val < t := r.isLt
      rw [hm_eq]
      split_ifs with hr1
      · have hmod0 : (r.val + 1) % t = 0 := by rw [hr1, Nat.mod_self]
        rw [hmod0, Nat.cast_zero, add_zero]
        have : (r.val : ℤ) + 1 = (t : ℤ) := by exact_mod_cast hr1
        zify at hdiv; linarith
      · have hmod : (r.val + 1) % t = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have hzero : (if r.val + 1 = t then (1 : ℤ) else 0) = 0 :=
          ite_eq_right (fun h ↦ absurd h hr1)
        have hcast : ((r.val + 1 : ℕ) : ℤ) = (r.val : ℤ) + 1 := by push_cast; ring
        have hdiv' : (v : ℤ) = (t : ℤ) * (Q : ℤ) + (r.val : ℤ) := by exact_mod_cast hdiv
        have hmul0 : (t : ℤ) * ((Q : ℤ) - (n : ℤ) + 0) = (t : ℤ) * ((Q : ℤ) - (n : ℤ)) := by ring
        rw [hmul0, hcast]
        linarith
    rw [abacusRunner_eq_shiftedBetaSet_bot_of_isCore t ht (isCore_macdonaldCore ht μ),
      shiftedBetaSet_bot, pAbacusCharge_macdonaldCore ht μ] at hmem_run
    simp only [Set.mem_ofPred_eq] at hmem_run
    have hle_mc : (Q : ℤ) ≤ macdonaldChargeShift ht μ n r := by
      rw [macdonaldChargeShift]; linarith
    have hrc := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN r).1
    have hc_ge := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN r).2.2
    have hQ_lt : Q < μ.runnerCount t (n * t) r.val := by
      rw [hrc]; omega
    exact Finset.mem_sigma.mpr ⟨Finset.mem_univ r, Finset.mem_range.mpr hQ_lt⟩
  have hf_inj : Set.InjOn f (Finset.range (n * t + 1) : Set ℕ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.coe_range, Set.mem_Iio] at hi₁ hi₂
    have h1 := hanti i₁ (by omega)
    have h2 := hanti i₂ (by omega)
    simp only [f, Sigma.mk.inj_iff, Fin.mk.injEq] at heq
    have hmod_eq : ((μ.macdonaldCore t).intBetaNumber i₁ + (n * t : ℤ) - 1).toNat % t =
        ((μ.macdonaldCore t).intBetaNumber i₂ + (n * t : ℤ) - 1).toNat % t := heq.1
    have hdiv_eq : ((μ.macdonaldCore t).intBetaNumber i₁ + (n * t : ℤ) - 1).toNat / t =
        ((μ.macdonaldCore t).intBetaNumber i₂ + (n * t : ℤ) - 1).toNat / t := eq_of_heq heq.2
    have hv_eq : ((μ.macdonaldCore t).intBetaNumber i₁ + (n * t : ℤ) - 1).toNat =
        ((μ.macdonaldCore t).intBetaNumber i₂ + (n * t : ℤ) - 1).toNat := by
      rw [← Nat.div_add_mod (((μ.macdonaldCore t).intBetaNumber i₁ + (n * t : ℤ) - 1).toNat) t,
        ← Nat.div_add_mod (((μ.macdonaldCore t).intBetaNumber i₂ + (n * t : ℤ) - 1).toNat) t,
        hmod_eq, hdiv_eq]
    have hint : (μ.macdonaldCore t).intBetaNumber i₁ = (μ.macdonaldCore t).intBetaNumber i₂ := by
      omega
    exact (μ.macdonaldCore t).strictAnti_intBetaNumber.injective hint
  have hle := Finset.card_le_card_of_injOn f (fun i hi ↦ hf_mem i hi) hf_inj
  rw [Finset.card_range, hS_card] at hle
  omega

/-- For `1 ≤ t`, `μ.colLen 0 ≤ n * t`, and `r < t`, the runner count of `μ` at `(n * t)` equals
the runner count of its $t$-core `μ.macdonaldCore t` at `(n * t)`. -/
theorem runnerCount_macdonaldCore {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) {r : ℕ} (hr : r < t) :
    (μ.macdonaldCore t).runnerCount t (n * t) r = μ.runnerCount t (n * t) r := by
  have hcore := colLen_macdonaldCore_le_of_colLen_le ht hN
  have h1 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN ⟨r, hr⟩).1
  have h2 := (runnerCount_eq_toNat_macdonaldChargeShift ht (μ.macdonaldCore t) n hcore ⟨r, hr⟩).1
  have hch : macdonaldChargeShift ht (μ.macdonaldCore t) n ⟨r, hr⟩ =
      macdonaldChargeShift ht μ n ⟨r, hr⟩ := by
    simp only [macdonaldChargeShift, pAbacusCharge_macdonaldCore ht μ]
  rw [h2, hch, ← h1]

/-- For `1 ≤ t`, every residue `r < t` occurs `n` times in
`(⊥ : YoungDiagram).betaNumber (n * t)`. -/
@[simp]
theorem runnerCount_bot_mul {t : ℕ} (ht : 1 ≤ t) (n : ℕ) {r : ℕ} (hr : r < t) :
    (⊥ : YoungDiagram).runnerCount t (n * t) r = n := by
  rw [runnerCount_def, ← Finset.card_range n]
  refine Finset.card_bij (fun i _ ↦ i / t) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.card_range] at hi ⊢
    exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi.1)
  · simp only [Finset.mem_filter, Finset.mem_range, Finset.card_range] at hi₁ hi₂
    have hbeta (i : ℕ) : (⊥ : YoungDiagram).betaNumber (n * t) i = n * t - 1 - i := by
      rw [betaNumber_def, rowLen_bot, zero_add]
    have h1 := hi₁.2; have h2 := hi₂.2
    rw [hbeta i₁] at h1; rw [hbeta i₂] at h2
    have hres (i : ℕ) (hi : i < n * t) : (n * t - 1 - i) % t = t - 1 - i % t := by
      have hdm := Nat.div_add_mod' i t
      have hm : i % t < t := Nat.mod_lt _ ht
      have hq : i / t < n := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hi)
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ by subst hn0; simp at hi
      have hdiv : n * t - 1 - i = (n - 1 - i / t) * t + (t - 1 - i % t) := by
        zify [show i ≤ n * t - 1 by omega, show 1 ≤ n * t by exact Nat.mul_pos hn1 ht,
          show i / t ≤ n - 1 by omega, hn1, show i % t ≤ t - 1 by omega, ht]
        have : ((i / t : ℕ) : ℤ) * (t : ℤ) + ((i % t : ℕ) : ℤ) = (i : ℤ) := by exact_mod_cast hdm
        linarith
      rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hres i₁ hi₁.1] at h1; rw [hres i₂ hi₂.1] at h2
    have hm1 : i₁ % t < t := Nat.mod_lt _ ht
    have hm2 : i₂ % t < t := Nat.mod_lt _ ht
    have hm_eq : i₁ % t = i₂ % t := by omega
    rw [← Nat.div_add_mod i₁ t, ← Nat.div_add_mod i₂ t, h, hm_eq]
  · rw [Finset.mem_range] at hq
    let i := q * t + (t - 1 - r)
    have hi_lt : i < n * t := by
      have : q + 1 ≤ n := hq
      calc i < q * t + t := by omega
        _ = (q + 1) * t := by ring
        _ ≤ n * t := Nat.mul_le_mul_right t this
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simpa using hi_lt), ?_⟩, ?_⟩
    · simp only [Finset.card_range]
      rw [betaNumber_def, rowLen_bot, zero_add]
      have hsub : n * t - 1 - i = (n - 1 - q) * t + r := by
        zify [show i ≤ n * t - 1 by omega, show 1 ≤ n * t by exact Nat.mul_pos (by omega) ht,
          show q ≤ n - 1 by omega, show r ≤ t - 1 by omega, ht, show 1 ≤ n by omega]
        have : (i : ℤ) = (q : ℤ) * (t : ℤ) + ((t : ℤ) - 1 - (r : ℤ)) := by
          dsimp [i]; push_cast [show r ≤ t - 1 by omega, ht]; ring
        linarith
      rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    · have hi_eq : i = q * t + (t - 1 - r) := rfl
      rw [hi_eq, Nat.add_comm, Nat.add_mul_div_right _ _ ht,
        Nat.div_eq_of_lt (by omega : t - 1 - r < t), zero_add]

/-- Increasing `n` by `1` in `μ.runnerCount t (n * t) r` increases each runner count by `1`
(whenever `μ.colLen 0 ≤ n * t` and `r < t`). -/
theorem runnerCount_succ_mul {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) {r : ℕ} (hr : r < t) :
    μ.runnerCount t ((n + 1) * t) r = μ.runnerCount t (n * t) r + 1 := by
  have h1 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN ⟨r, hr⟩).1
  have h2 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ (n + 1)
    (hN.trans (Nat.mul_le_mul_right t (Nat.le_succ n))) ⟨r, hr⟩).1
  have hc1 := (runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN ⟨r, hr⟩).2.2
  have hshift : macdonaldChargeShift ht μ (n + 1) ⟨r, hr⟩ =
      macdonaldChargeShift ht μ n ⟨r, hr⟩ + 1 := by
    simp only [macdonaldChargeShift]; push_cast; ring
  rw [h2, hshift, h1]
  omega

/-- **Runner $\beta$-enumeration identity**: for `1 ≤ t`, `μ.colLen 0 ≤ n * t`, `r < t`, and
`k < μ.runnerCount t (n * t) r`, the `k`-th smallest index `i_k` in `μ.runnerIndexSet t (n * t) r`
satisfies
`μ.betaNumber (n * t) i_k = t * (μ.macdonaldQuot t r).betaNumber (μ.runnerCount t (n * t) r) k + r`.
-/
theorem runner_betaNumber_eq {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) {r : ℕ} (hr : r < t) {k : ℕ}
    (hk : k < μ.runnerCount t (n * t) r) :
    μ.betaNumber (n * t) ((μ.runnerIndexSet t (n * t) r).orderEmbOfFin
        (card_runnerIndexSet t μ (n * t) r) ⟨k, hk⟩) =
      t * (μ.macdonaldQuot t r).betaNumber (μ.runnerCount t (n * t) r) k + r := by
  let rfin : Fin t := ⟨r, hr⟩
  let ν := μ.macdonaldQuotient t rfin
  let c := macdonaldChargeShift ht μ n rfin
  have hrc := runnerCount_eq_toNat_macdonaldChargeShift ht μ n hN rfin
  let m := μ.runnerCount t (n * t) r
  have hm_eq : (m : ℤ) = c + 1 := by
    change (μ.runnerCount t (n * t) rfin.val : ℤ) = c + 1
    rw [hrc.1, Int.toNat_of_nonneg hrc.2.2]
  have hq_mem (j : Fin m) :
      ∃ i < n * t, μ.betaNumber (n * t) i = t * ν.betaNumber m j + r := by
    refine (exists_lt_betaNumber_eq_mul_add_iff_mem_shiftedBetaSet ht μ n hN rfin _).mpr ?_
    rw [mem_shiftedBetaSet_iff]
    exact ⟨j.val, by rw [ν.betaNumber_eq_intBetaNumber_add j.isLt, hm_eq]; ring⟩
  let g : Fin m → ℕ := fun j ↦ Classical.choose (hq_mem j)
  have hg_spec (j : Fin m) := Classical.choose_spec (hq_mem j)
  have hg_mem (j : Fin m) : g j ∈ μ.runnerIndexSet t (n * t) r := by
    rw [mem_runnerIndexSet_iff]
    refine ⟨(hg_spec j).1, ?_⟩
    rw [(hg_spec j).2, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have hg_sm : StrictMono g := fun j₁ j₂ hj ↦ by
    have hlt_β : ν.betaNumber m j₂ < ν.betaNumber m j₁ :=
      ν.betaNumber_lt_betaNumber hj j₂.isLt
    have hlt_μ : μ.betaNumber (n * t) (g j₂) < μ.betaNumber (n * t) (g j₁) := by
      rw [(hg_spec j₁).2, (hg_spec j₂).2]
      have hmul : t * ν.betaNumber m j₂ < t * ν.betaNumber m j₁ :=
        Nat.mul_lt_mul_of_pos_left hlt_β ht
      omega
    by_contra hge
    rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with heq | hgt
    · exact hlt_μ.ne (by rw [heq])
    · exact (μ.betaNumber_lt_betaNumber hgt (hg_spec j₁).1).not_gt hlt_μ
  have huniq : g =
      ⇑((μ.runnerIndexSet t (n * t) r).orderEmbOfFin (card_runnerIndexSet t μ (n * t) r)) :=
    Finset.orderEmbOfFin_unique (card_runnerIndexSet t μ (n * t) r) hg_mem hg_sm
  have hgk := congrFun huniq ⟨k, hk⟩
  change g ⟨k, hk⟩ = ((μ.runnerIndexSet t (n * t) r).orderEmbOfFin
    (card_runnerIndexSet t μ (n * t) r) ⟨k, hk⟩) at hgk
  rw [← hgk, (hg_spec ⟨k, hk⟩).2]
  have hq_eq : ν = μ.macdonaldQuot t r := (macdonaldQuot_val t μ rfin).symm
  rw [hq_eq]

/-- Block-offset form of `YoungDiagram.runner_betaNumber_eq` using `YoungDiagram.runnerSortPerm`. -/
theorem betaNumber_runnerSortPerm_block_offset_eq {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n : ℕ}
    (hN : μ.colLen 0 ≤ n * t) {r : ℕ} (hr : r < t) {k : ℕ}
    (hk : k < μ.runnerCount t (n * t) r) :
    μ.betaNumber (n * t) (μ.runnerSortPerm t (n * t)
        ⟨(∑ s ∈ Finset.range r, μ.runnerCount t (n * t) s) + k, by
          have := sum_runnerCount_le_of_lt ht μ (n * t) r hr
          rw [Finset.sum_range_succ] at this; omega⟩) =
      t * (μ.macdonaldQuot t r).betaNumber (μ.runnerCount t (n * t) r) k + r := by
  rw [runnerSortPerm_block_offset_eq_orderEmbOfFin_of_lt ht μ (n * t) r hr hk]
  exact runner_betaNumber_eq ht hN hr hk

/-- **Conjugate duality for runner counts**:
`μ.runnerCount t (n * t) r + μ.transpose.runnerCount t (m * t) (t - 1 - r) = n + m`. -/
theorem runnerCount_add_transpose {t : ℕ} (ht : 1 ≤ t) {μ : YoungDiagram} {n m : ℕ}
    (hn : μ.colLen 0 ≤ n * t) (hm : μ.rowLen 0 ≤ m * t) {r : ℕ} (hr : r < t) :
    μ.runnerCount t (n * t) r + μ.transpose.runnerCount t (m * t) (t - 1 - r) = n + m := by
  let N := n * t
  let M := m * t
  let U := Finset.range (N + M)
  let U_r := U.filter fun b ↦ b % t = r
  have hU_card : U_r.card = n + m := by
    dsimp [U_r, U, N, M]
    have hmul : n * t + m * t = (n + m) * t := by ring
    rw [hmul]
    refine (Finset.card_bij (fun b _ ↦ b / t) (fun b hb ↦ ?_) (fun b₁ hb₁ b₂ hb₂ h ↦ ?_)
      (fun q hq ↦ ?_)).trans (Finset.card_range (n + m))
    · rw [Finset.mem_filter, Finset.mem_range] at hb
      rw [Finset.mem_range]
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hb.1)
    · rw [Finset.mem_filter] at hb₁ hb₂
      rw [← Nat.div_add_mod b₁ t, ← Nat.div_add_mod b₂ t, h, hb₁.2, hb₂.2]
    · rw [Finset.mem_range] at hq
      refine ⟨q * t + r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
      · calc q * t + r < q * t + t := by omega
          _ = (q + 1) * t := by ring
          _ ≤ (n + m) * t := Nat.mul_le_mul_right t hq
      · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      · rw [Nat.add_comm, Nat.add_mul_div_right _ _ ht, Nat.div_eq_of_lt hr, zero_add]
  let A_r := ((Finset.range N).image (μ.betaNumber N)).filter fun b ↦ b % t = r
  let B_r := ((Finset.range M).image fun j ↦ N + M - 1 - μ.transpose.betaNumber M j).filter
    fun b ↦ b % t = r
  have hdisj : Disjoint A_r B_r :=
    Finset.disjoint_filter_filter (disjoint_image_betaNumber_image_sub_transpose (M := M) hn)
  have hunion : A_r ∪ B_r = U_r := by
    dsimp [A_r, B_r, U_r, U]
    rw [← Finset.filter_union, image_betaNumber_union_image_sub_transpose hn hm]
  have hA_card : A_r.card = μ.runnerCount t N r := by
    rw [runnerCount_def]
    symm
    refine Finset.card_bij (fun i _ ↦ μ.betaNumber N i) (fun i hi ↦ ?_)
      (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun b hb ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_range] at hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi.1), hi.2⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hi₁ hi₂
      exact μ.injOn_betaNumber N hi₁.1 hi₂.1 h
    · have hb' := Finset.mem_filter.mp hb
      obtain ⟨i, hi_rng, hi_eq⟩ := Finset.mem_image.mp hb'.1
      have hi : i < N := Finset.mem_range.mp hi_rng
      have hmod := hb'.2
      rw [← hi_eq] at hmod
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hmod⟩, hi_eq⟩
  have hB_card : B_r.card = μ.transpose.runnerCount t M (t - 1 - r) := by
    rw [runnerCount_def]
    symm
    refine Finset.card_bij (fun j _ ↦ N + M - 1 - μ.transpose.betaNumber M j)
      (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun b hb ↦ ?_)
    · have hj' := Finset.mem_filter.mp hj
      have hj_lt : j < M := Finset.mem_range.mp hj'.1
      have hcol : μ.transpose.rowLen j ≤ N := by
        rw [rowLen_transpose]; exact (μ.colLen_anti 0 j j.zero_le).trans hn
      have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hj_lt
      have hβle : μ.transpose.betaNumber M j ≤ N + M - 1 := by rw [betaNumber_def]; omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj_lt), ?_⟩
      have hlt_NM : μ.transpose.betaNumber M j < N + M := by
        by_cases hN0 : N = 0
        · have hN0' : μ.transpose.rowLen j = 0 := by omega
          rw [betaNumber_def, hN0', zero_add]; omega
        · rw [betaNumber_def]; omega
      have hsub : N + M - 1 - μ.transpose.betaNumber M j =
          (n + m - 1 - μ.transpose.betaNumber M j / t) * t +
            (t - 1 - μ.transpose.betaNumber M j % t) := by
        have hdm := Nat.div_add_mod (μ.transpose.betaNumber M j) t
        have hq : μ.transpose.betaNumber M j / t < n + m := by
          refine Nat.div_lt_of_lt_mul ?_
          rw [mul_comm, show (n + m) * t = N + M by dsimp [N, M]; ring]
          exact hlt_NM
        have hm0 : μ.transpose.betaNumber M j % t < t := Nat.mod_lt _ ht
        have hnm : 1 ≤ n + m := Nat.pos_of_ne_zero fun h0 ↦ by
          have : M = 0 := by dsimp [M]; rw [show m = 0 by omega, zero_mul]
          omega
        have hq_le : μ.transpose.betaNumber M j / t ≤ n + m - 1 := Nat.le_sub_one_of_lt hq
        have hm_le : μ.transpose.betaNumber M j % t ≤ t - 1 := Nat.le_sub_one_of_lt hm0
        have hNM_pos : 1 ≤ N + M := by omega
        zify [hβle, hNM_pos, hq_le, hnm, hm_le, ht]
        have hNMeq : (N + M : ℤ) = ((n : ℤ) + (m : ℤ)) * (t : ℤ) := by
          dsimp [N, M]; exact_mod_cast show n * t + m * t = (n + m) * t by ring
        have hdm' : ((t : ℤ) * ((μ.transpose.betaNumber M j / t : ℕ) : ℤ) +
            ((μ.transpose.betaNumber M j % t : ℕ) : ℤ)) = (μ.transpose.betaNumber M j : ℤ) := by
          exact_mod_cast hdm
        linarith
      rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), hj'.2]
      have hrt : r ≤ t - 1 := by omega
      exact Nat.sub_sub_self hrt
    · have hj₁' := Finset.mem_filter.mp hj₁
      have hj₂' := Finset.mem_filter.mp hj₂
      have hj₁_lt : j₁ < M := Finset.mem_range.mp hj₁'.1
      have hj₂_lt : j₂ < M := Finset.mem_range.mp hj₂'.1
      have hcol₁ : μ.transpose.rowLen j₁ ≤ N := by
        rw [rowLen_transpose]; exact (μ.colLen_anti 0 j₁ j₁.zero_le).trans hn
      have hcol₂ : μ.transpose.rowLen j₂ ≤ N := by
        rw [rowLen_transpose]; exact (μ.colLen_anti 0 j₂ j₂.zero_le).trans hn
      have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hj₁_lt
      have hβ₁ : μ.transpose.betaNumber M j₁ ≤ N + M - 1 := by rw [betaNumber_def]; omega
      have hβ₂ : μ.transpose.betaNumber M j₂ ≤ N + M - 1 := by rw [betaNumber_def]; omega
      have hbeq : μ.transpose.betaNumber M j₁ = μ.transpose.betaNumber M j₂ := by omega
      exact μ.transpose.injOn_betaNumber M hj₁_lt hj₂_lt hbeq
    · have hb' := Finset.mem_filter.mp hb
      obtain ⟨j, hj_rng, hj_eq⟩ := Finset.mem_image.mp hb'.1
      have hj : j < M := Finset.mem_range.mp hj_rng
      have hmod := hb'.2
      rw [← hj_eq] at hmod
      have hcol : μ.transpose.rowLen j ≤ N := by
        rw [rowLen_transpose]; exact (μ.colLen_anti 0 j j.zero_le).trans hn
      have hM_pos : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) hj
      have hβle : μ.transpose.betaNumber M j ≤ N + M - 1 := by rw [betaNumber_def]; omega
      have hlt_NM : μ.transpose.betaNumber M j < N + M := by
        by_cases hN0 : N = 0
        · have hrow0 : μ.transpose.rowLen j = 0 := by omega
          rw [betaNumber_def, hrow0, zero_add]; omega
        · rw [betaNumber_def]; omega
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, ?_⟩, hj_eq⟩
      have hdm := Nat.div_add_mod (μ.transpose.betaNumber M j) t
      have hq : μ.transpose.betaNumber M j / t < n + m := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [mul_comm, show (n + m) * t = N + M by dsimp [N, M]; ring]
        exact hlt_NM
      have hm0 : μ.transpose.betaNumber M j % t < t := Nat.mod_lt _ ht
      have hnm : 1 ≤ n + m := Nat.pos_of_ne_zero fun h0 ↦ by
        have : M = 0 := by dsimp [M]; rw [show m = 0 by omega, zero_mul]
        omega
      have hq_le : μ.transpose.betaNumber M j / t ≤ n + m - 1 := Nat.le_sub_one_of_lt hq
      have hm_le : μ.transpose.betaNumber M j % t ≤ t - 1 := Nat.le_sub_one_of_lt hm0
      have hNM_pos : 1 ≤ N + M := by omega
      have hsub : N + M - 1 - μ.transpose.betaNumber M j =
          (n + m - 1 - μ.transpose.betaNumber M j / t) * t +
            (t - 1 - μ.transpose.betaNumber M j % t) := by
        zify [hβle, hNM_pos, hq_le, hnm, hm_le, ht]
        have hNMeq : (N + M : ℤ) = ((n : ℤ) + (m : ℤ)) * (t : ℤ) := by
          dsimp [N, M]; exact_mod_cast show n * t + m * t = (n + m) * t by ring
        have hdm' : ((t : ℤ) * ((μ.transpose.betaNumber M j / t : ℕ) : ℤ) +
            ((μ.transpose.betaNumber M j % t : ℕ) : ℤ)) = (μ.transpose.betaNumber M j : ℤ) := by
          exact_mod_cast hdm
        linarith
      rw [hsub, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmod
      have hmod_le : μ.transpose.betaNumber M j % t ≤ t - 1 := by omega
      have hsub2 :
          t - 1 - (t - 1 - μ.transpose.betaNumber M j % t) = μ.transpose.betaNumber M j % t :=
        Nat.sub_sub_self hmod_le
      rw [← hsub2, hmod]
  rw [← hA_card, ← hB_card, ← Finset.card_union_of_disjoint hdisj, hunion, hU_card]

/-- **Conjugate duality for Macdonald $t$-quotients**: for `1 ≤ t` and `r < t`,
`μ.transpose.macdonaldQuot t r = (μ.macdonaldQuot t (t - 1 - r)).transpose`. -/
theorem macdonaldQuot_transpose {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) {r : ℕ} (hr : r < t) :
    μ.transpose.macdonaldQuot t r = (μ.macdonaldQuot t (t - 1 - r)).transpose := by
  let n := μ.colLen 0 + 1
  let m := μ.rowLen 0 + 1
  have hn : μ.colLen 0 ≤ n * t := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right n ht)
  have hm : μ.rowLen 0 ≤ m * t := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right m ht)
  let N := n * t
  let M := m * t
  let r' := t - 1 - r
  have hr' : r' < t := by omega
  let A := μ.runnerCount t N r'
  let B := μ.transpose.runnerCount t M r
  have hAB : A + B = n + m := by
    have h := runnerCount_add_transpose ht hn hm hr'
    rwa [show t - 1 - r' = r by omega] at h
  have hcol_q : (μ.macdonaldQuot t r').colLen 0 ≤ A :=
    colLen_macdonaldQuot_le_runnerCount ht hn hr'
  have hcol_qt : (μ.transpose.macdonaldQuot t r).colLen 0 ≤ B :=
    colLen_macdonaldQuot_le_runnerCount ht (by simpa [colLen_transpose] using hm) hr
  have hA_img (k : ℕ) (hk : k < A) :
      (μ.macdonaldQuot t r').betaNumber A k < A + B := by
    let ik := (μ.runnerIndexSet t N r').orderEmbOfFin (card_runnerIndexSet t μ N r') ⟨k, hk⟩
    have hik_mem :=
      (μ.runnerIndexSet t N r').orderEmbOfFin_mem (card_runnerIndexSet t μ N r') ⟨k, hk⟩
    have hik_lt : ik < N := (mem_runnerIndexSet_iff.mp hik_mem).1
    have hβ_lt : μ.betaNumber N ik < N + M := by
      have hrow := (μ.rowLen_anti 0 ik ik.zero_le).trans hm
      rw [betaNumber_def]; omega
    have hrun := runner_betaNumber_eq ht hn hr' hk
    change μ.betaNumber N ik = t * (μ.macdonaldQuot t r').betaNumber A k + r' at hrun
    have hNM : N + M = t * (A + B) := by
      dsimp [N, M]; rw [hAB]; ring
    have hlt_mul : t * (μ.macdonaldQuot t r').betaNumber A k < t * (A + B) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hB_img (l : ℕ) (hl : l < B) :
      (μ.transpose.macdonaldQuot t r).betaNumber B l < A + B := by
    let jl := (μ.transpose.runnerIndexSet t M r).orderEmbOfFin
      (card_runnerIndexSet t μ.transpose M r) ⟨l, hl⟩
    have hjl_mem := (μ.transpose.runnerIndexSet t M r).orderEmbOfFin_mem
      (card_runnerIndexSet t μ.transpose M r) ⟨l, hl⟩
    have hjl_lt : jl < M := (mem_runnerIndexSet_iff.mp hjl_mem).1
    have hβ_lt : μ.transpose.betaNumber M jl < N + M := by
      have hcol := (μ.colLen_anti 0 jl jl.zero_le).trans hn
      rw [betaNumber_def, rowLen_transpose]; omega
    have hrun := runner_betaNumber_eq ht (by simpa [colLen_transpose] using hm) hr hl
    change μ.transpose.betaNumber M jl =
      t * (μ.transpose.macdonaldQuot t r).betaNumber B l + r at hrun
    have hNM : N + M = t * (A + B) := by dsimp [N, M]; rw [hAB]; ring
    have hlt_mul : t * (μ.transpose.macdonaldQuot t r).betaNumber B l < t * (A + B) := by omega
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hrow_qt : (μ.macdonaldQuot t r').rowLen 0 ≤ B := by
    by_cases hA0 : A = 0
    · have : (μ.macdonaldQuot t r').colLen 0 = 0 := by omega
      have hbot : μ.macdonaldQuot t r' = ⊥ :=
        colLen_zero_eq_zero_iff.mp this
      rw [hbot, rowLen_bot]; exact Nat.zero_le _
    · have h0 := hA_img 0 (Nat.pos_of_ne_zero hA0)
      rw [betaNumber_def] at h0
      omega
  have hdisj_q := disjoint_image_betaNumber_image_sub_transpose (M := B) hcol_q
  have hunion_q := image_betaNumber_union_image_sub_transpose hcol_q hrow_qt
  have himg_eq :
      (Finset.range B).image (fun l ↦ A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B l) =
        (Finset.range B).image
          (fun l ↦ A + B - 1 - (μ.macdonaldQuot t r').transpose.betaNumber B l) := by
    let S₁ : Finset ℕ := (Finset.range A).image ((μ.macdonaldQuot t r').betaNumber A)
    let S₂ : Finset ℕ :=
      (Finset.range B).image fun l ↦ A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B l
    have hdisj12 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      rintro q hq1 hq2
      rw [Finset.mem_image] at hq1 hq2
      obtain ⟨k, hk, rfl⟩ := hq1
      obtain ⟨l, hl, hql⟩ := hq2
      rw [Finset.mem_range] at hk hl
      have hq_lt : (μ.macdonaldQuot t r').betaNumber A k < A + B := hA_img k hk
      have hq'_lt : (μ.transpose.macdonaldQuot t r).betaNumber B l < A + B := hB_img l hl
      have h1 := runner_betaNumber_eq ht hn hr' hk
      have h2 := runner_betaNumber_eq ht (by simpa [colLen_transpose] using hm) hr hl
      set ik := (μ.runnerIndexSet t N r').orderEmbOfFin
        (card_runnerIndexSet t μ N r') ⟨k, hk⟩
      set jl := (μ.transpose.runnerIndexSet t M r).orderEmbOfFin
        (card_runnerIndexSet t μ.transpose M r) ⟨l, hl⟩
      have hik_lt : ik < N := (mem_runnerIndexSet_iff.mp
        ((μ.runnerIndexSet t N r').orderEmbOfFin_mem (card_runnerIndexSet t μ N r') ⟨k, hk⟩)).1
      have hjl_lt : jl < M := (mem_runnerIndexSet_iff.mp
        ((μ.transpose.runnerIndexSet t M r).orderEmbOfFin_mem
          (card_runnerIndexSet t μ.transpose M r) ⟨l, hl⟩)).1
      have hNM : N + M = t * (A + B) := by dsimp [N, M]; rw [hAB]; ring
      have hβ_lt_jl : μ.transpose.betaNumber M jl < N + M := by
        have hcol := (μ.colLen_anti 0 jl jl.zero_le).trans hn
        rw [betaNumber_def, rowLen_transpose]
        have hM_pos : 0 < M := Nat.mul_pos (Nat.succ_pos _) ht
        have hN_pos : 0 < N := Nat.mul_pos (Nat.succ_pos _) ht
        omega
      have hβ_eq : μ.betaNumber N ik = N + M - 1 - μ.transpose.betaNumber M jl := by
        change μ.betaNumber N ik = t * (μ.macdonaldQuot t r').betaNumber A k + r' at h1
        change μ.transpose.betaNumber M jl =
          t * (μ.transpose.macdonaldQuot t r).betaNumber B l + r at h2
        have hle_sub1 : μ.transpose.betaNumber M jl ≤ N + M - 1 := Nat.le_sub_one_of_lt hβ_lt_jl
        have hle_sub2 : (μ.transpose.macdonaldQuot t r).betaNumber B l ≤ A + B - 1 :=
          Nat.le_sub_one_of_lt hq'_lt
        have hsum_eq : (μ.macdonaldQuot t r').betaNumber A k +
            (μ.transpose.macdonaldQuot t r).betaNumber B l = A + B - 1 := by omega
        have h1' : (μ.betaNumber N ik : ℤ) =
            (t : ℤ) * ((μ.macdonaldQuot t r').betaNumber A k : ℤ) + (r' : ℤ) := by
          exact_mod_cast h1
        have h2' : (μ.transpose.betaNumber M jl : ℤ) =
            (t : ℤ) * ((μ.transpose.macdonaldQuot t r).betaNumber B l : ℤ) + (r : ℤ) := by
          exact_mod_cast h2
        have hNM' : (N + M : ℤ) = (t : ℤ) * ((A : ℤ) + (B : ℤ)) := by exact_mod_cast hNM
        have hNMeq2 : (N : ℤ) + (M : ℤ) = (t : ℤ) * ((A : ℤ) + (B : ℤ)) := hNM'
        have hr'eq : (r' : ℤ) = (t : ℤ) - 1 - (r : ℤ) := by dsimp [r']; omega
        have hsum_eq' : ((μ.macdonaldQuot t r').betaNumber A k : ℤ) +
            ((μ.transpose.macdonaldQuot t r).betaNumber B l : ℤ) = (A : ℤ) + (B : ℤ) - 1 := by
          have h1pos : 1 ≤ A + B := by omega
          zify [h1pos] at hsum_eq; exact hsum_eq
        have h_eq : (μ.betaNumber N ik : ℤ) =
            (N : ℤ) + (M : ℤ) - 1 - (μ.transpose.betaNumber M jl : ℤ) := by
          calc (μ.betaNumber N ik : ℤ)
              = (t : ℤ) * ((μ.macdonaldQuot t r').betaNumber A k : ℤ) + (r' : ℤ) := h1'
            _ = (t : ℤ) * ((A : ℤ) + (B : ℤ) - 1 -
                  ((μ.transpose.macdonaldQuot t r).betaNumber B l : ℤ)) +
                  ((t : ℤ) - 1 - (r : ℤ)) := by
                rw [hr'eq, show ((μ.macdonaldQuot t r').betaNumber A k : ℤ) =
                  (A : ℤ) + (B : ℤ) - 1 -
                    ((μ.transpose.macdonaldQuot t r).betaNumber B l : ℤ) by linarith]
            _ = (t : ℤ) * ((A : ℤ) + (B : ℤ)) - 1 -
                  ((t : ℤ) * ((μ.transpose.macdonaldQuot t r).betaNumber B l : ℤ) + (r : ℤ)) := by
                ring
            _ = (N : ℤ) + (M : ℤ) - 1 - (μ.transpose.betaNumber M jl : ℤ) := by
                rw [← hNMeq2, ← h2']
        have hrhs : ((N + M - 1 - μ.transpose.betaNumber M jl : ℕ) : ℤ) =
            (N : ℤ) + (M : ℤ) - 1 - (μ.transpose.betaNumber M jl : ℤ) := by
          have hNM_pos : 1 ≤ N + M := by omega
          have hNM_ge : μ.transpose.betaNumber M jl ≤ N + M - 1 := hle_sub1
          have h1'' : ((N + M - 1 : ℕ) : ℤ) = (N : ℤ) + (M : ℤ) - 1 := by omega
          have h2'' : ((N + M - 1 - μ.transpose.betaNumber M jl : ℕ) : ℤ) =
              ((N + M - 1 : ℕ) : ℤ) - (μ.transpose.betaNumber M jl : ℤ) := by omega
          linarith
        have h_eq' :
            (μ.betaNumber N ik : ℤ) = ((N + M - 1 - μ.transpose.betaNumber M jl : ℕ) : ℤ) := by
          linarith only [h_eq, hrhs]
        exact_mod_cast h_eq'
      exact (Finset.disjoint_left.mp
        (disjoint_image_betaNumber_image_sub_transpose (M := M) hn))
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hik_lt))
        (hβ_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr hjl_lt))
    have hsub12 : S₁ ∪ S₂ ⊆ Finset.range (A + B) := by
      rw [Finset.union_subset_iff]
      refine ⟨Finset.image_subset_iff.mpr fun k hk ↦ Finset.mem_range.mpr
          (hA_img k (Finset.mem_range.mp hk)),
        Finset.image_subset_iff.mpr fun l hl ↦ Finset.mem_range.mpr ?_⟩
      have hBl := hB_img l (Finset.mem_range.mp hl)
      have hpos : 0 < A + B := Nat.lt_of_le_of_lt (Nat.zero_le _) hBl
      omega
    have hcard12 : (Finset.range (A + B)).card ≤ (S₁ ∪ S₂).card := by
      rw [Finset.card_union_of_disjoint hdisj12, Finset.card_range]
      have hinj1 : Set.InjOn ((μ.macdonaldQuot t r').betaNumber A) (Finset.range A : Set ℕ) :=
        fun a ha b hb h ↦
          (μ.macdonaldQuot t r').injOn_betaNumber A (Finset.mem_range.mp ha)
            (Finset.mem_range.mp hb) h
      have hinj2 : Set.InjOn (fun l ↦ A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B l)
          (Finset.range B : Set ℕ) := fun a ha b hb h ↦ by
        rw [Finset.coe_range, Set.mem_Iio] at ha hb
        have ha' := hB_img a ha
        have hb' := hB_img b hb
        have hpos : 1 ≤ A + B := Nat.lt_of_le_of_lt (Nat.zero_le _) ha'
        have ha_sub : A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B a =
            A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B b := h
        have hβ_eq : (μ.transpose.macdonaldQuot t r).betaNumber B a =
            (μ.transpose.macdonaldQuot t r).betaNumber B b := by omega
        exact (μ.transpose.macdonaldQuot t r).injOn_betaNumber B ha hb hβ_eq
      rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
        Finset.card_range, Finset.card_range]
    have hunion12 : S₁ ∪ S₂ = Finset.range (A + B) :=
      Finset.eq_of_subset_of_card_le hsub12 hcard12
    have hcompl1 : S₂ = Finset.range (A + B) \ S₁ := by
      rw [← hunion12, Finset.union_sdiff_cancel_left hdisj12]
    have hcompl2 : ((Finset.range B).image fun l ↦
          A + B - 1 - (μ.macdonaldQuot t r').transpose.betaNumber B l) =
        Finset.range (A + B) \ S₁ := by
      have hu := hunion_q
      dsimp only [S₁]
      rw [← hu, Finset.union_sdiff_cancel_left hdisj_q]
    exact hcompl1.trans hcompl2.symm
  have hrange_eq : Set.range (fun l : Fin B ↦ (μ.transpose.macdonaldQuot t r).betaNumber B l) =
      Set.range (fun l : Fin B ↦ (μ.macdonaldQuot t r').transpose.betaNumber B l) := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨l, rfl⟩
      have hl' := hB_img l.val l.isLt
      have hmem : A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B l ∈
          (Finset.range B).image
            (fun j ↦ A + B - 1 - (μ.macdonaldQuot t r').transpose.betaNumber B j) := by
        rw [← himg_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr l.isLt)
      rw [Finset.mem_image] at hmem
      obtain ⟨j, hj, hj_eq⟩ := hmem
      rw [Finset.mem_range] at hj
      have hj_lt : (μ.macdonaldQuot t r').transpose.betaNumber B j < A + B := by
        have hrow := ((μ.macdonaldQuot t r').transpose.rowLen_anti 0 j j.zero_le).trans
          (by simpa [rowLen_transpose] using hcol_q)
        have hB_pos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
        rw [betaNumber_def]; omega
      have heq_sub : (μ.macdonaldQuot t r').transpose.betaNumber B j =
          (μ.transpose.macdonaldQuot t r).betaNumber B l := by omega
      exact ⟨⟨j, hj⟩, heq_sub⟩
    · rintro ⟨l, rfl⟩
      have hl' : (μ.macdonaldQuot t r').transpose.betaNumber B l < A + B := by
        have hrow := ((μ.macdonaldQuot t r').transpose.rowLen_anti 0 l.val l.val.zero_le).trans
          (by simpa [rowLen_transpose] using hcol_q)
        have hB_pos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
        rw [betaNumber_def]; omega
      have hmem : A + B - 1 - (μ.macdonaldQuot t r').transpose.betaNumber B l ∈
          (Finset.range B).image
            (fun j ↦ A + B - 1 - (μ.transpose.macdonaldQuot t r).betaNumber B j) := by
        rw [himg_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr l.isLt)
      rw [Finset.mem_image] at hmem
      obtain ⟨j, hj, hj_eq⟩ := hmem
      rw [Finset.mem_range] at hj
      have hj_lt := hB_img j hj
      have heq_sub : (μ.transpose.macdonaldQuot t r).betaNumber B j =
          (μ.macdonaldQuot t r').transpose.betaNumber B l := by omega
      exact ⟨⟨j, hj⟩, heq_sub⟩
  have hfun := ((μ.transpose.macdonaldQuot t r).strictAnti_betaNumber B).range_inj_of_wellFoundedGT
    ((μ.macdonaldQuot t r').transpose.strictAnti_betaNumber B) |>.mp hrange_eq
  exact eq_of_betaNumber_eq hcol_qt (by simpa [colLen_transpose] using hrow_qt)
    fun l hl ↦ congrFun hfun ⟨l, hl⟩

/-- `Fin t` version of `YoungDiagram.macdonaldQuot_transpose`. -/
theorem macdonaldQuotient_transpose {t : ℕ} (ht : 1 ≤ t) (μ : YoungDiagram) (r : Fin t) :
    μ.transpose.macdonaldQuotient t r =
      (μ.macdonaldQuotient t ⟨t - 1 - r.val, by omega⟩).transpose := by
  have h := macdonaldQuot_transpose ht μ r.isLt
  rw [macdonaldQuot_val] at h
  have h' : μ.macdonaldQuot t (t - 1 - r.val) =
      μ.macdonaldQuotient t ⟨t - 1 - r.val, by omega⟩ :=
    macdonaldQuot_val t μ ⟨t - 1 - r.val, by omega⟩
  rwa [h'] at h

/-- **Conjugate duality for $t$-cores**: `μ.transpose.macdonaldCore t =
(μ.macdonaldCore t).transpose` for all `t : ℕ` and `μ : YoungDiagram`. -/
theorem macdonaldCore_transpose (t : ℕ) (μ : YoungDiagram) :
    μ.transpose.macdonaldCore t = (μ.macdonaldCore t).transpose := by
  by_cases ht : 1 ≤ t
  · let n := max (μ.colLen 0) (μ.rowLen 0) + 1
    have hn1 : μ.colLen 0 ≤ n * t := by
      have : μ.colLen 0 ≤ n := le_trans (le_max_left _ _) (Nat.le_succ _)
      exact this.trans (Nat.le_mul_of_pos_right n ht)
    have hn2 : μ.transpose.colLen 0 ≤ n * t := by
      rw [colLen_transpose]
      have : μ.rowLen 0 ≤ n := le_trans (le_max_right _ _) (Nat.le_succ _)
      exact this.trans (Nat.le_mul_of_pos_right n ht)
    let N := n * t
    let c₁ := μ.transpose.macdonaldCore t
    let c₂ := (μ.macdonaldCore t).transpose
    have hc₁_col : c₁.colLen 0 ≤ N := colLen_macdonaldCore_le_of_colLen_le ht hn2
    have hcore1 : (μ.macdonaldCore t).colLen 0 ≤ N := colLen_macdonaldCore_le_of_colLen_le ht hn1
    have hc₂_col : c₂.colLen 0 ≤ N := by
      rw [colLen_transpose]
      have h_img : ∀ r < t, ∀ k (hk : k < (μ.macdonaldCore t).runnerCount t N r),
          (μ.macdonaldCore t).betaNumber N (((μ.macdonaldCore t).runnerIndexSet t N r).orderEmbOfFin
            (card_runnerIndexSet t (μ.macdonaldCore t) N r) ⟨k, hk⟩) < 2 * N := by
        intro r hr k hk
        have hrun := runner_betaNumber_eq ht hcore1 hr hk
        rw [macdonaldQuot_of_isCore (isCore_macdonaldCore ht μ) r] at hrun
        have hβ_bot : (⊥ : YoungDiagram).betaNumber ((μ.macdonaldCore t).runnerCount t N r) k =
            (μ.macdonaldCore t).runnerCount t N r - 1 - k := by
          rw [betaNumber_def, rowLen_bot, zero_add]
        rw [hβ_bot] at hrun
        have hrc : (μ.macdonaldCore t).runnerCount t N r = μ.runnerCount t N r :=
          runnerCount_macdonaldCore ht hn1 hr
        have hle : μ.runnerCount t N r + μ.transpose.runnerCount t N (t - 1 - r) = n + n :=
          runnerCount_add_transpose ht hn1 (by simpa [rowLen_transpose] using hn2) hr
        have hk' : (μ.macdonaldCore t).runnerCount t N r ≤ n + n := by omega
        calc (μ.macdonaldCore t).betaNumber N
              (((μ.macdonaldCore t).runnerIndexSet t N r).orderEmbOfFin
                (card_runnerIndexSet t (μ.macdonaldCore t) N r) ⟨k, hk⟩)
            = t * ((μ.macdonaldCore t).runnerCount t N r - 1 - k) + r := hrun
          _ < t * (n + n) := by
              have hle_k : (μ.macdonaldCore t).runnerCount t N r - 1 - k + 1 ≤ n + n := by omega
              calc t * ((μ.macdonaldCore t).runnerCount t N r - 1 - k) + r
                  < t * ((μ.macdonaldCore t).runnerCount t N r - 1 - k) + t := by omega
                _ = t * ((μ.macdonaldCore t).runnerCount t N r - 1 - k + 1) := by ring
                _ ≤ t * (n + n) := Nat.mul_le_mul_left t hle_k
          _ = 2 * N := by dsimp [N]; ring
      have h0_lt : 0 < N := Nat.mul_pos (Nat.succ_pos _) ht
      let r₀ := (μ.macdonaldCore t).betaNumber N 0 % t
      have hr₀ : r₀ < t := Nat.mod_lt _ ht
      have h0_mem : 0 ∈ (μ.macdonaldCore t).runnerIndexSet t N r₀ :=
        mem_runnerIndexSet_iff.mpr ⟨h0_lt, rfl⟩
      have hk_pos : 0 < (μ.macdonaldCore t).runnerCount t N r₀ :=
        Finset.card_pos.mpr ⟨0, h0_mem⟩
      have hord0 : ((μ.macdonaldCore t).runnerIndexSet t N r₀).orderEmbOfFin
          (card_runnerIndexSet t (μ.macdonaldCore t) N r₀) ⟨0, hk_pos⟩ = 0 := by
        have hmin : ((μ.macdonaldCore t).runnerIndexSet t N r₀).orderEmbOfFin
            (card_runnerIndexSet t (μ.macdonaldCore t) N r₀) ⟨0, hk_pos⟩ ≤ 0 := by
          have := Finset.range_orderEmbOfFin ((μ.macdonaldCore t).runnerIndexSet t N r₀)
            (card_runnerIndexSet t (μ.macdonaldCore t) N r₀)
          have h0_range : (0 : ℕ) ∈ Set.range
              ⇑(((μ.macdonaldCore t).runnerIndexSet t N r₀).orderEmbOfFin
                (card_runnerIndexSet t (μ.macdonaldCore t) N r₀)) := by
            rw [this]; exact h0_mem
          obtain ⟨j, hj⟩ := h0_range
          have hj0 : (⟨0, hk_pos⟩ : Fin ((μ.macdonaldCore t).runnerCount t N r₀)) ≤ j :=
            Nat.zero_le _
          simpa [hj] using (((μ.macdonaldCore t).runnerIndexSet t N r₀).orderEmbOfFin
            (card_runnerIndexSet t (μ.macdonaldCore t) N r₀)).monotone hj0
        exact le_antisymm hmin (Nat.zero_le _)
      have hβ0 := h_img r₀ hr₀ 0 hk_pos
      rw [hord0, betaNumber_def, Nat.sub_zero] at hβ0
      omega
    have hcore_c₂ : c₂.IsCore t := isCore_transpose_iff.mpr (isCore_macdonaldCore ht μ)
    have hrc_eq (r : ℕ) (hr : r < t) : c₁.runnerCount t N r = c₂.runnerCount t N r := by
      have h1 : c₁.runnerCount t N r = μ.transpose.runnerCount t N r :=
        runnerCount_macdonaldCore ht hn2 hr
      have h2 : (μ.macdonaldCore t).runnerCount t N (t - 1 - r) = μ.runnerCount t N (t - 1 - r) :=
        runnerCount_macdonaldCore ht hn1 (by omega)
      have h3 : (μ.macdonaldCore t).runnerCount t N (t - 1 - r) +
          c₂.runnerCount t N (t - 1 - (t - 1 - r)) = n + n :=
        runnerCount_add_transpose ht hcore1
          (by simpa [rowLen_transpose] using (by simpa [c₂, colLen_transpose] using hc₂_col :
            (μ.macdonaldCore t).rowLen 0 ≤ N)) (by omega)
      have h4 : μ.runnerCount t N (t - 1 - r) +
          μ.transpose.runnerCount t N (t - 1 - (t - 1 - r)) = n + n :=
        runnerCount_add_transpose ht hn1 (by simpa [rowLen_transpose] using hn2) (by omega)
      rw [show t - 1 - (t - 1 - r) = r by omega] at h3 h4
      omega
    have himg_c (c : YoungDiagram) (hc_core : c.IsCore t) (hc_col : c.colLen 0 ≤ N) :
        (Finset.range N).image (c.betaNumber N) =
          (Finset.range t).biUnion fun r ↦
            (Finset.range (c.runnerCount t N r)).image fun k ↦ t * k + r := by
      ext b
      simp only [Finset.mem_image, Finset.mem_range, Finset.mem_biUnion]
      constructor
      · rintro ⟨i, hi, rfl⟩
        let r := c.betaNumber N i % t
        have hr : r < t := Nat.mod_lt _ ht
        have hi_mem : i ∈ c.runnerIndexSet t N r := mem_runnerIndexSet_iff.mpr ⟨hi, rfl⟩
        have hrange := Finset.range_orderEmbOfFin (c.runnerIndexSet t N r)
          (card_runnerIndexSet t c N r)
        have hi_range : i ∈ Set.range ⇑((c.runnerIndexSet t N r).orderEmbOfFin
            (card_runnerIndexSet t c N r)) := by
          rw [hrange]; exact hi_mem
        obtain ⟨k, hk_eq⟩ := hi_range
        have hrun := runner_betaNumber_eq ht hc_col hr k.isLt
        rw [macdonaldQuot_of_isCore hc_core r] at hrun
        have hβ_bot : (⊥ : YoungDiagram).betaNumber (c.runnerCount t N r) k.val =
            c.runnerCount t N r - 1 - k.val := by
          rw [betaNumber_def, rowLen_bot, zero_add]
        rw [hβ_bot] at hrun
        have hk_eq' : ((c.runnerIndexSet t N r).orderEmbOfFin
            (card_runnerIndexSet t c N r) ⟨k.val, k.isLt⟩) = i := hk_eq
        rw [hk_eq'] at hrun
        exact ⟨r, hr, c.runnerCount t N r - 1 - k.val, by omega, hrun.symm⟩
      · rintro ⟨r, hr, k, hk, rfl⟩
        let k' := c.runnerCount t N r - 1 - k
        have hk' : k' < c.runnerCount t N r := by omega
        have hrun' := runner_betaNumber_eq ht hc_col hr hk'
        rw [macdonaldQuot_of_isCore hc_core r] at hrun'
        have hβ_bot : (⊥ : YoungDiagram).betaNumber (c.runnerCount t N r) k' =
            c.runnerCount t N r - 1 - k' := by
          rw [betaNumber_def, rowLen_bot, zero_add]
        rw [hβ_bot] at hrun'
        have hsub : c.runnerCount t N r - 1 - k' = k := by omega
        rw [hsub] at hrun'
        let ik := (c.runnerIndexSet t N r).orderEmbOfFin (card_runnerIndexSet t c N r) ⟨k', hk'⟩
        have hik_mem := (c.runnerIndexSet t N r).orderEmbOfFin_mem
          (card_runnerIndexSet t c N r) ⟨k', hk'⟩
        exact ⟨ik, (mem_runnerIndexSet_iff.mp hik_mem).1, hrun'⟩
    have hset_c : (Finset.range N).image (c₁.betaNumber N) =
        (Finset.range N).image (c₂.betaNumber N) := by
      rw [himg_c c₁ (isCore_macdonaldCore ht μ.transpose) hc₁_col, himg_c c₂ hcore_c₂ hc₂_col]
      refine Finset.biUnion_congr rfl fun r hr ↦ ?_
      rw [hrc_eq r (Finset.mem_range.mp hr)]
    have hrange_c : Set.range (fun i : Fin N ↦ c₁.betaNumber N i) =
        Set.range (fun i : Fin N ↦ c₂.betaNumber N i) := by
      ext b
      have heq1 : b ∈ Set.range (fun i : Fin N ↦ c₁.betaNumber N i) ↔
          b ∈ (Finset.range N).image (c₁.betaNumber N) := by
        simp [Fin.exists_iff]
      have heq2 : b ∈ Set.range (fun i : Fin N ↦ c₂.betaNumber N i) ↔
          b ∈ (Finset.range N).image (c₂.betaNumber N) := by
        simp [Fin.exists_iff]
      exact heq1.trans ((Finset.ext_iff.mp hset_c b).trans heq2.symm)
    have hfun := ((c₁.strictAnti_betaNumber N).range_inj_of_wellFoundedGT
      (c₂.strictAnti_betaNumber N)).mp hrange_c
    exact eq_of_betaNumber_eq hc₁_col hc₂_col fun i hi ↦ congrFun hfun ⟨i, hi⟩
  · simp [macdonaldCore_def, ht]

end ComplementAndDuality

end YoungDiagram

end

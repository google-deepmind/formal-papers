module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.CyclicEvaluation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Vandermonde

/-!
# The BCH Bound for Cyclic Codes

This module establishes the Bose–Chaudhuri–Hocquenghem (BCH) minimum-distance bound for cyclic
codes over an arbitrary field `F` via consecutive powers of a primitive `n`-th root of unity in an
extension field `K`.

## Main declarations

* `TauCeti.add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero`: if `v : Fin n → F` is nonzero
  and its associated polynomial vanishes at `m` consecutive powers `α ^ b, …, α ^ (b + m - 1)` of
  a primitive `n`-th root of unity `α` in an extension field `K`, then `m + 1 ≤ hammingNorm v`.
* `TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero`: the BCH bound for a
  nontrivial generator-polynomial cyclic code `cyclicCodeOfGenPoly n g` whose generator `g` has
  `δ - 1` consecutive roots `α ^ b, …, α ^ (b + δ - 2)`.
* `TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero`: the BCH bound when
  `g ∣ X ^ n - 1` and `g.natDegree < n`.
* `TauCeti.le_hammingMinDist_cyclicCodeOfGenPoly_reverse_of_aeval_pow_eq_zero`: the corresponding
  BCH bound for the reciprocal generator polynomial `g.reverse`.

## References

* Mohammad Rowshan, *Single-Shot and Few-Shot Decoding via Stabilizer Redundancy in Bivariate
  Bicycle Codes*, arXiv:2601.01137 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti

open Polynomial
open scoped Matrix

section BCHBound

variable {F K : Type*} [Field F] [DecidableEq F] [Field K] [Algebra F K]

/-- If a nonzero word `v : Fin n → F` has associated polynomial `codewordToPoly v` vanishing at
`m` consecutive powers `α ^ (b + j)` (`0 ≤ j < m`) where `α ≠ 0` and `i ↦ α ^ (i : ℕ)` is
injective on `Fin n`, then `m + 1 ≤ hammingNorm v`. -/
theorem add_one_le_hammingNorm_of_pow_inj {n : ℕ} {α : K} (hα_ne : α ≠ 0)
    (hα_inj : ∀ i j : Fin n, α ^ (i : ℕ) = α ^ (j : ℕ) → i = j) {b m : ℕ} {v : Fin n → F}
    (hv : v ≠ 0)
    (hroots : ∀ j ∈ Finset.range m, aeval (α ^ (b + j)) (codewordToPoly v) = 0) :
    m + 1 ≤ hammingNorm v := by
  classical
  set S : Finset (Fin n) := Finset.univ.filter (fun i ↦ v i ≠ 0)
  have hScard : S.card = hammingNorm v := by
    simp [S, hammingNorm]
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  by_contra hlt
  have hle : S.card ≤ m := by omega
  set w : ℕ := S.card
  have hw_pos : 0 < w := Finset.Nonempty.card_pos hSne
  let e : Fin w ≃o S := Finset.orderIsoOfFin S rfl
  let x : Fin w → K := fun k ↦ α ^ ((e k : Fin n) : ℕ)
  let u : Fin w → K := fun k ↦ algebraMap F K (v (e k)) * α ^ (b * ((e k : Fin n) : ℕ))
  have hmulVec : (Matrix.vandermonde x)ᵀ *ᵥ u = 0 := by
    ext j
    have hj : (j : ℕ) < m := Nat.lt_of_lt_of_le j.isLt hle
    have hroot := hroots (j : ℕ) (Finset.mem_range.mpr hj)
    rw [aeval_codewordToPoly] at hroot
    have hsum_filter :
        ∑ i : Fin n, algebraMap F K (v i) * (α ^ (b + (j : ℕ))) ^ (i : ℕ) =
          ∑ i ∈ S, algebraMap F K (v i) * (α ^ (b + (j : ℕ))) ^ (i : ℕ) := by
      rw [← Finset.sum_filter_of_ne (p := fun i ↦ v i ≠ 0)]
      intro i _ hne h0
      simp [h0] at hne
    rw [hsum_filter, ← Finset.sum_coe_sort S] at hroot
    have hsum_equiv :
        ∑ i : S, algebraMap F K (v i) * (α ^ (b + (j : ℕ))) ^ ((i : Fin n) : ℕ) =
          ∑ k : Fin w, u k * x k ^ (j : ℕ) := by
      refine (Fintype.sum_equiv e.toEquiv _ _ fun k ↦ ?_).symm
      dsimp [u, x]
      rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
      congr 2
      ring
    rw [hsum_equiv] at hroot
    simpa [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, mul_comm] using hroot
  have hdet_ne : Matrix.det (Matrix.vandermonde x) ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun k₁ _ ↦ Finset.prod_ne_zero_iff.mpr fun k₂ hk₂ ↦ ?_
    rw [Finset.mem_Ioi] at hk₂
    apply sub_ne_zero.mpr
    intro heq
    have hlt_fin : (e k₁ : Fin n) < (e k₂ : Fin n) := e.strictMono hk₂
    have hinj := hα_inj (e k₁) (e k₂) heq.symm
    exact Fin.ne_of_lt hlt_fin hinj
  have hdet_t_ne : Matrix.det (Matrix.vandermonde x)ᵀ ≠ 0 := by
    rw [Matrix.det_transpose]
    exact hdet_ne
  have hu0 : u = 0 := by
    have h : ((Matrix.vandermonde x)ᵀ)⁻¹ *ᵥ ((Matrix.vandermonde x)ᵀ *ᵥ u) = 0 := by
      rw [hmulVec, Matrix.mulVec_zero]
    have hinv := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_t_ne)
    simpa [Matrix.mulVec_mulVec, hinv] using h
  let k₀ : Fin w := ⟨0, hw_pos⟩
  have huk₀ : u k₀ = 0 := congrFun hu0 k₀
  dsimp [u] at huk₀
  have hpow_ne : α ^ (b * ((e k₀ : Fin n) : ℕ)) ≠ 0 := pow_ne_zero _ hα_ne
  have hmap0 : algebraMap F K (v (e k₀)) = 0 :=
    (mul_eq_zero.mp huk₀).resolve_right hpow_ne
  have hv0 : v (e k₀) = 0 := (RingHom.injective (algebraMap F K)) (by simpa using hmap0)
  exact (Finset.mem_filter.mp (e k₀).property).2 hv0

/-- If a nonzero word `v : Fin n → F` has associated polynomial `codewordToPoly v` vanishing at
`m` consecutive powers `α ^ (b + j)` (`0 ≤ j < m`) of a primitive `n`-th root of unity `α` in an
extension field `K`, then `m + 1 ≤ hammingNorm v`. -/
theorem add_one_le_hammingNorm_of_aeval_primitiveRoot_pow_eq_zero {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {b m : ℕ} {v : Fin n → F} (hv : v ≠ 0)
    (hroots : ∀ j ∈ Finset.range m, aeval (α ^ (b + j)) (codewordToPoly v) = 0) :
    m + 1 ≤ hammingNorm v :=
  add_one_le_hammingNorm_of_pow_inj (hα.ne_zero (NeZero.ne n))
    (fun i j hij ↦ Fin.ext (hα.pow_inj i.isLt j.isLt hij)) hv hroots

/-- **BCH codeword weight bound** under power injectivity: if `g` vanishes at `δ - 1` consecutive
powers `α ^ b, …, α ^ (b + δ - 2)` where `α ≠ 0` and `i ↦ α ^ (i : ℕ)` is injective on `Fin n`,
then every nonzero codeword `v ∈ cyclicCodeOfGenPoly n g` satisfies `δ ≤ hammingNorm v`. -/
theorem le_hammingNorm_of_mem_cyclicCodeOfGenPoly_of_pow_inj {n : ℕ} {α : K} (hα_ne : α ≠ 0)
    (hα_inj : ∀ i j : Fin n, α ^ (i : ℕ) = α ^ (j : ℕ) → i = j) {b δ : ℕ} {g : F[X]}
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) g = 0)
    {v : Fin n → F} (hv : v ∈ cyclicCodeOfGenPoly n g) (hv0 : v ≠ 0) :
    δ ≤ hammingNorm v := by
  obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
  have hbound := add_one_le_hammingNorm_of_pow_inj hα_ne hα_inj hv0 fun j hj ↦ by
    rw [hq, map_mul, hroots j hj, zero_mul]
  omega

/-- **BCH bound** under power injectivity: if `α ≠ 0`, `i ↦ α ^ (i : ℕ)` is injective on `Fin n`,
`cyclicCodeOfGenPoly n g ≠ ⊥`, and `g` vanishes at `δ - 1` consecutive powers
`α ^ b, …, α ^ (b + δ - 2)`, then `δ ≤ (cyclicCodeOfGenPoly n g).hammingMinDist`. -/
theorem le_hammingMinDist_cyclicCodeOfGenPoly_of_pow_inj {n : ℕ} {α : K} (hα_ne : α ≠ 0)
    (hα_inj : ∀ i j : Fin n, α ^ (i : ℕ) = α ^ (j : ℕ) → i = j) {b δ : ℕ} {g : F[X]}
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) g = 0) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne' : (cyclicCodeOfGenPoly n g).toAddSubgroup ≠ ⊥ := fun hbot ↦
    hne (Submodule.ext fun v ↦
      by simpa [Submodule.mem_toAddSubgroup] using SetLike.ext_iff.mp hbot v)
  refine (Set.le_hammingMinDist_iff_hammingNorm hne').mpr fun v hv hv0 ↦ ?_
  exact le_hammingNorm_of_mem_cyclicCodeOfGenPoly_of_pow_inj hα_ne hα_inj hroots hv hv0

/-- **BCH bound**: if `α` is a primitive `n`-th root of unity in an extension field `K` of `F`,
`2 ≤ δ`, `cyclicCodeOfGenPoly n g ≠ ⊥`, and `g` vanishes at `δ - 1` consecutive powers
`α ^ b, …, α ^ (b + δ - 2)`, then the minimum Hamming distance of `cyclicCodeOfGenPoly n g` is at
least `δ`. -/
theorem le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero {n : ℕ} [NeZero n] {α : K}
    (hα : IsPrimitiveRoot α n) {b δ : ℕ} (hδ : 2 ≤ δ) {g : F[X]}
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) g = 0) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist :=
  let _ := hδ
  le_hammingMinDist_cyclicCodeOfGenPoly_of_pow_inj (hα.ne_zero (NeZero.ne n))
    (fun i j hij ↦ Fin.ext (hα.pow_inj i.isLt j.isLt hij)) hne hroots

/-- **BCH bound** for a divisor `g ∣ X ^ n - 1` with `g.natDegree < n`: if `α` is a primitive
`n`-th root of unity in an extension field `K` of `F`, `2 ≤ δ`, and `g` vanishes at
`α ^ b, …, α ^ (b + δ - 2)`, then `(cyclicCodeOfGenPoly n g).hammingMinDist ≥ δ`. -/
theorem le_hammingMinDist_cyclicCodeOfGenPoly_of_dvd_of_aeval_pow_eq_zero {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) {b δ : ℕ} (hδ : 2 ≤ δ) {g : F[X]}
    (hg : g ∣ X ^ n - 1) (hdeg : g.natDegree < n)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) g = 0) :
    δ ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  have hne : cyclicCodeOfGenPoly n g ≠ ⊥ := by
    intro hbot
    have hfr := finrank_cyclicCodeOfGenPoly hg
    rw [hbot, finrank_bot] at hfr
    omega
  exact le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero hα hδ hne hroots

/-- **BCH bound for the reciprocal generator polynomial**: if `g` vanishes at `δ - 1`
consecutive powers `α ^ b, …, α ^ (b + δ - 2)` of a primitive `n`-th root of unity `α` and
`cyclicCodeOfGenPoly n g.reverse ≠ ⊥`, then `cyclicCodeOfGenPoly n g.reverse` also has minimum
Hamming distance at least `δ`. -/
theorem le_hammingMinDist_cyclicCodeOfGenPoly_reverse_of_aeval_pow_eq_zero {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) {b δ : ℕ} (hδ : 2 ≤ δ) {g : F[X]}
    (hne : cyclicCodeOfGenPoly n g.reverse ≠ ⊥)
    (hroots : ∀ j ∈ Finset.range (δ - 1), aeval (α ^ (b + j)) g = 0) :
    δ ≤ (cyclicCodeOfGenPoly n g.reverse : Set (Fin n → F)).hammingMinDist := by
  have hα_inv : IsPrimitiveRoot α⁻¹ n := hα.inv
  have hα_ne : α ≠ 0 := hα.ne_zero (NeZero.ne n)
  have hinv_ne : α⁻¹ ≠ 0 := inv_ne_zero hα_ne
  refine le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero (b := b) hα_inv hδ hne ?_
  intro j hj
  have hpow_ne : (α⁻¹ ^ (b + j)) ≠ 0 := pow_ne_zero _ hinv_ne
  rw [aeval_reverse_eq_pow_mul g hpow_ne, inv_pow, inv_inv, hroots j hj, mul_zero]

/-- Base-case corollary (`δ = 2`): if `g` vanishes at a primitive `n`-th root of unity `α` (or any
power `α ^ b`) and `cyclicCodeOfGenPoly n g ≠ ⊥`, then the minimum Hamming distance is at least
`2`. -/
theorem two_le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero {n : ℕ} [NeZero n]
    {α : K} (hα : IsPrimitiveRoot α n) (b : ℕ) {g : F[X]}
    (hne : cyclicCodeOfGenPoly n g ≠ ⊥) (hroot : aeval (α ^ b) g = 0) :
    2 ≤ (cyclicCodeOfGenPoly n g : Set (Fin n → F)).hammingMinDist := by
  refine le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero (b := b) hα le_rfl hne ?_
  intro j hj
  rw [Finset.range_one, Finset.mem_singleton] at hj
  subst hj
  simpa using hroot

/-- Sharpness witness (`δ = 2`): for `n = 2` over `ℚ`, the repetition code generated by `X + 1`
has `X + 1` vanishing at `-1 = (-1) ^ 1` (a primitive `2`-nd root of unity) and attains exact
minimum Hamming distance `2`. -/
theorem hammingMinDist_cyclicCodeOfGenPoly_X_add_one_fin_two_rat :
    (cyclicCodeOfGenPoly (R := ℚ) 2 (X + 1) : Set (Fin 2 → ℚ)).hammingMinDist = 2 := by
  have hprim : IsPrimitiveRoot (-1 : ℚ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have hmem : (![1, 1] : Fin 2 → ℚ) ∈ cyclicCodeOfGenPoly (R := ℚ) 2 (X + 1) := by
    rw [mem_cyclicCodeOfGenPoly]
    refine ⟨1, ?_⟩
    simp [codewordToPoly_def, Fin.sum_univ_two, Polynomial.monomial_one_one_eq_X, add_comm]
  have hne : cyclicCodeOfGenPoly (R := ℚ) 2 (X + 1) ≠ ⊥ := by
    intro hbot
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  have hge : 2 ≤ (cyclicCodeOfGenPoly (R := ℚ) 2 (X + 1) : Set (Fin 2 → ℚ)).hammingMinDist :=
    two_le_hammingMinDist_cyclicCodeOfGenPoly_of_aeval_pow_eq_zero hprim 1 hne (by simp)
  have hle : (cyclicCodeOfGenPoly (R := ℚ) 2 (X + 1) : Set (Fin 2 → ℚ)).hammingMinDist ≤ 2 := by
    have hv0 : (![1, 1] : Fin 2 → ℚ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    calc
      (cyclicCodeOfGenPoly (R := ℚ) 2 (X + 1) : Set (Fin 2 → ℚ)).hammingMinDist
          ≤ hammingNorm (![1, 1] : Fin 2 → ℚ) :=
        Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hmem hv0
      _ = 2 := by decide
  exact le_antisymm hle hge

end BCHBound

end TauCeti

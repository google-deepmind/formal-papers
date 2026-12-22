module

public import PaperLib.Combinatorics.LegendrePair.FinSpectral
public import PaperLib.Combinatorics.Design.ComplementarySequence.Compression

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sequence Compression, Constant-PAF Predicate, and Cubic Cyclotomic Evaluation

This module develops sequence `m`-compression (`PeriodicSeq.compress` and
`PeriodicSeq.compressOfEq`), the constant off-zero periodic autocorrelation predicate
(`PeriodicSeq.IsConstPAF`), degree-`3` cyclotomic DFT/PSD evaluation at composite length
`ℓ = 3 * m`, and upstream bridges to `ZMod.cyclicPeriodize` and `PaperLib.ZMod.psd`:

1. Compression invariance for first power sums (`p₁`), folded periodic autocorrelation (`paf`),
   compressed Legendre pairs (`paf a' s + paf b' s = -2 * m`), and decimated DFT/PSD
   (`dft a (m * s) = dft (compress a) s` and `psd a (m * s) = psd (compress a) s`).
2. Exact cubic cyclotomic DFT and PSD evaluation at length `ℓ = 3 * m` (`primitiveRoot 3`,
   `dft a m`, `psd a m = powerSumTwo 𝒜 - elemSymmTwo 𝒜`, `cubicPsdNat`), together with positive
   and negative length-`3` benchmarks.
3. Upstream bridges (`PeriodicSeq.compress_eq_cyclicPeriodize`,
   `PeriodicSeq.compressOfEq_eq_cyclicPeriodize`, and
   `PeriodicSeq.psd_eq_zmod_psd_cyclicPeriodize`) transporting finite-index sequence compression
   and decimated PSD to `ZMod.cyclicPeriodize` and `PaperLib.ZMod.psd` along `ZMod.finEquiv`.

## Main declarations

- `PeriodicSeq.compress`, `PeriodicSeq.compressOfEq`, `PeriodicSeq.compress_def`,
  `PeriodicSeq.compress_apply`, `PeriodicSeq.compressOfEq_def`,
  `PeriodicSeq.compressOfEq_apply`, `PeriodicSeq.compressOfEq_rfl`,
  `PeriodicSeq.compressOfEq_eq_compress_cast`, `PeriodicSeq.compress_map`,
  `PeriodicSeq.compressOfEq_map`.
- `PeriodicSeq.IsConstPAF`, `PeriodicSeq.isConstPAF_def`, `PeriodicSeq.isConstPAF_iff`,
  `PeriodicSeq.isConstPAF_iff_le_half`, `PeriodicSeq.isConstPAF_iff_odd_le_half`,
  `PeriodicSeq.IsConstPAF.paf_of_not_dvd`.
- `PeriodicSeq.powerSumOne_compress`, `PeriodicSeq.powerSumOne_compressOfEq`,
  `PeriodicSeq.IsSignSeq.odd_compress`, `PeriodicSeq.IsSignSeq.odd_compressOfEq`,
  `PeriodicSeq.IsSignSeq.abs_compress_le`, `PeriodicSeq.IsSignSeq.abs_compressOfEq_le`,
  `PeriodicSeq.paf_compress_eq_sum`, `PeriodicSeq.paf_compressOfEq_eq_sum`,
  `PeriodicSeq.IsLegendrePair.odd_left_of_mul`,
  `PeriodicSeq.IsLegendrePair.odd_right_of_mul`,
  `PeriodicSeq.IsLegendrePair.pos_left_of_mul`,
  `PeriodicSeq.IsLegendrePair.pos_right_of_mul`,
  `PeriodicSeq.IsLegendrePair.odd_compressOfEq_left`,
  `PeriodicSeq.IsLegendrePair.odd_compressOfEq_right`,
  `PeriodicSeq.IsLegendrePair.powerSumOne_compressOfEq_sq_left`,
  `PeriodicSeq.IsLegendrePair.powerSumOne_compressOfEq_sq_right`,
  `PeriodicSeq.IsLegendrePair.powerSumOne_compressOfEq_eq_one_or_neg_one_left`,
  `PeriodicSeq.IsLegendrePair.powerSumOne_compressOfEq_eq_one_or_neg_one_right`,
  `PeriodicSeq.IsLegendrePair.paf_compressOfEq_add_eq_of_not_dvd`,
  `PeriodicSeq.IsLegendrePair.paf_compressOfEq_add_eq_of_lt`,
  `PeriodicSeq.IsLegendrePair.paf_compressOfEq_add_eq`,
  `PeriodicSeq.complexDft_mul_eq`, `PeriodicSeq.complexPsd_mul_eq`,
  `PeriodicSeq.dft_mul_eq_dft_compress`, `PeriodicSeq.psd_mul_eq_psd_compress`,
  `PeriodicSeq.dft_mul_eq_dft_compressOfEq`, `PeriodicSeq.psd_mul_eq_psd_compressOfEq`.
- `PeriodicSeq.primitiveRoot_three`, `PeriodicSeq.primitiveRoot_three_sq`,
  `PeriodicSeq.dft_eq_cubic_compress`, `PeriodicSeq.psd_eq_cubic_compress`,
  `PeriodicSeq.psd_eq_powerSumTwo_sub_elemSymmTwo_compress`, `PeriodicSeq.cubicPsdNat`,
  `PeriodicSeq.cubicPsdNat_def`, `PeriodicSeq.cast_cubicPsdNat_eq`,
  `PeriodicSeq.psd_div_three_eq_cubicPsdNat`, `PeriodicSeq.cubic_psd_fin_three_witness`,
  `PeriodicSeq.cubic_psd_all_ones_fin_three`.
- `PeriodicSeq.compress_eq_cyclicPeriodize`, `PeriodicSeq.compressOfEq_eq_cyclicPeriodize`,
  `PeriodicSeq.psd_eq_zmod_psd_cyclicPeriodize`.

## References

* Ilias Kotsireas, Christoph Koutschan, *Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)*,
  arXiv:2101.03116 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PeriodicSeq

section CompressionAndConstPAF

private lemma mul_add_lt_mul {n m : ℕ} (i : Fin m) (j : Fin n) :
    n * i.val + j.val < n * m := by
  calc
    n * i.val + j.val < n * i.val + n := Nat.add_lt_add_left j.isLt (n * i.val)
    _ = n * (i.val + 1) := by rw [Nat.mul_succ]
    _ ≤ n * m := Nat.mul_le_mul_left n i.isLt

private def mulAddFinEquiv (n m : ℕ) : Fin m × Fin n ≃ Fin (n * m) where
  toFun p := ⟨n * p.1.val + p.2.val, mul_add_lt_mul p.1 p.2⟩
  invFun u :=
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact absurd u.isLt (by simp)
      · exact hn
    (⟨u.val / n, Nat.div_lt_of_lt_mul u.isLt⟩, ⟨u.val % n, Nat.mod_lt u.val hn⟩)
  left_inv p := by
    have hn : 0 < n := Nat.zero_lt_of_lt p.2.isLt
    ext
    · dsimp only
      rw [Nat.mul_add_div hn, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv u := by
    ext
    dsimp only
    exact Nat.div_add_mod u.val n

private lemma mulAddFinEquiv_apply_val (n m : ℕ) (i : Fin m) (j : Fin n) :
    (mulAddFinEquiv n m (i, j)).val = n * i.val + j.val := rfl

/-- The `m`-compression of a sequence `a : Fin (n * m) → M` to length `n`, given at index `j`
by `∑ i : Fin m, a (n * i + j)`. -/
@[expose] def compress {n m : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin (n * m) → M) :
    Fin n → M :=
  fun j ↦ ∑ i : Fin m, a ⟨n * i.val + j.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n * i.val))
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩

/-- Definitional formula for `PeriodicSeq.compress`. -/
theorem compress_def {n m : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin (n * m) → M) :
    compress a = fun j ↦ ∑ i : Fin m, a ⟨n * i.val + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n * i.val))
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩ := rfl

/-- Pointwise evaluation formula for `PeriodicSeq.compress`. -/
@[simp, grind =] theorem compress_apply {n m : ℕ} {M : Type*} [AddCommMonoid M]
    (a : Fin (n * m) → M) (j : Fin n) :
    compress a j = ∑ i : Fin m, a ⟨n * i.val + j.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n * i.val))
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩ := rfl

/-- The `m`-compression of a sequence `a : Fin ℓ → M` along an explicit factorization `ℓ = n * m`,
avoiding `Fin.cast` boilerplate for callers. -/
@[expose] def compressOfEq {ℓ : ℕ} {M : Type*} [AddCommMonoid M] (n m : ℕ) (hℓ : ℓ = n * m)
    (a : Fin ℓ → M) : Fin n → M :=
  fun j ↦ ∑ i : Fin m, a ⟨n * i.val + j.val, hℓ ▸
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n * i.val))
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩

/-- Definitional formula for `PeriodicSeq.compressOfEq`. -/
theorem compressOfEq_def {ℓ : ℕ} {M : Type*} [AddCommMonoid M] (n m : ℕ) (hℓ : ℓ = n * m)
    (a : Fin ℓ → M) :
    compressOfEq n m hℓ a = fun j ↦ ∑ i : Fin m, a ⟨n * i.val + j.val, hℓ ▸
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n * i.val))
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩ := rfl

/-- Pointwise evaluation formula for `PeriodicSeq.compressOfEq`. -/
theorem compressOfEq_apply {ℓ : ℕ} {M : Type*} [AddCommMonoid M] (n m : ℕ) (hℓ : ℓ = n * m)
    (a : Fin ℓ → M) (j : Fin n) :
    compressOfEq n m hℓ a j = ∑ i : Fin m, a ⟨n * i.val + j.val, hℓ ▸
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt (n * i.val))
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n i.isLt)⟩ := rfl

@[simp] theorem compressOfEq_rfl {n m : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin (n * m) → M) :
    compressOfEq n m rfl a = compress a := rfl

/-- Characterization of `compressOfEq` as `compress` composed with `Fin.cast`. -/
theorem compressOfEq_eq_compress_cast {ℓ : ℕ} {M : Type*} [AddCommMonoid M] (n m : ℕ)
    (hℓ : ℓ = n * m) (a : Fin ℓ → M) :
    compressOfEq n m hℓ a = compress (fun u : Fin (n * m) ↦ a (u.cast hℓ.symm)) := rfl

/-- An additive homomorphism commutes with `compress`. -/
theorem compress_map {n m : ℕ} {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (a : Fin (n * m) → M) :
    compress (fun u ↦ f (a u)) = fun j ↦ f (compress a j) := by
  funext j
  simp [compress_apply]

/-- An additive homomorphism commutes with `compressOfEq`. -/
theorem compressOfEq_map {ℓ n m : ℕ} {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (hℓ : ℓ = n * m) (f : M →+ N) (a : Fin ℓ → M) :
    compressOfEq n m hℓ (fun u ↦ f (a u)) = fun j ↦ f (compressOfEq n m hℓ a j) := by
  funext j
  simp [compressOfEq_apply]

private lemma powerSumOne_cast {ℓ ℓ' : ℕ} {M : Type*} [AddCommMonoid M] (h : ℓ = ℓ')
    (a : Fin ℓ → M) : powerSumOne (fun u : Fin ℓ' ↦ a (u.cast h.symm)) = powerSumOne a := by
  subst h; rfl

private lemma paf_cast {ℓ ℓ' : ℕ} {R : Type*} [Semiring R] (h : ℓ = ℓ')
    (a : Fin ℓ → R) (s : ℕ) : paf (fun u : Fin ℓ' ↦ a (u.cast h.symm)) s = paf a s := by
  subst h; rfl

private lemma dft_cast {ℓ ℓ' : ℕ} {R : Type*} [CommSemiring R] [Algebra R ℝ] (h : ℓ = ℓ')
    (a : Fin ℓ → R) (s : ℕ) : dft (fun u : Fin ℓ' ↦ a (u.cast h.symm)) s = dft a s := by
  subst h; rfl

private lemma isSignSeq_cast {ℓ ℓ' : ℕ} (h : ℓ = ℓ') {a : Fin ℓ → ℤ} (ha : IsSignSeq a) :
    IsSignSeq (fun u : Fin ℓ' ↦ a (u.cast h.symm)) := by
  subst h; exact ha

/-- Constant off-zero periodic autocorrelation property: `paf a s = c` for all `1 ≤ s < n`. -/
def IsConstPAF {n : ℕ} {R : Type*} [Semiring R] (a : Fin n → R) (c : R) : Prop :=
  ∀ s, 1 ≤ s → s < n → paf a s = c

/-- Definitional formula for `PeriodicSeq.IsConstPAF`. -/
theorem isConstPAF_def {n : ℕ} {R : Type*} [Semiring R] (a : Fin n → R) (c : R) :
    IsConstPAF a c = ∀ s, 1 ≤ s → s < n → paf a s = c := by
  unfold IsConstPAF; rfl

/-- Characterization of `PeriodicSeq.IsConstPAF`. -/
theorem isConstPAF_iff {n : ℕ} {R : Type*} [Semiring R] {a : Fin n → R} {c : R} :
    IsConstPAF a c ↔ ∀ s, 1 ≤ s → s < n → paf a s = c := by
  rw [isConstPAF_def]

/-- Over a commutative semiring, `IsConstPAF a c` holds iff `paf a s = c` on `1 ≤ s ≤ n / 2`. -/
theorem isConstPAF_iff_le_half {n : ℕ} {R : Type*} [CommSemiring R] (a : Fin n → R) (c : R) :
    IsConstPAF a c ↔ ∀ s, 1 ≤ s → s ≤ n / 2 → paf a s = c := by
  rw [isConstPAF_iff]
  refine ⟨fun h s hs₁ hs₂ ↦ h s hs₁ (by omega), fun h s hs₁ hs₂ ↦ ?_⟩
  by_cases hle : s ≤ n / 2
  · exact h s hs₁ hle
  · rw [← paf_sub_self a (le_of_lt hs₂)]
    exact h (n - s) (by omega) (by omega)

/-- For odd length `n`, `IsConstPAF a c` holds iff `paf a s = c` on `1 ≤ s ≤ (n - 1) / 2`. -/
theorem isConstPAF_iff_odd_le_half {n : ℕ} (hn : Odd n) {R : Type*} [CommSemiring R]
    (a : Fin n → R) (c : R) :
    IsConstPAF a c ↔ ∀ s, 1 ≤ s → s ≤ (n - 1) / 2 → paf a s = c := by
  rcases hn with ⟨k, rfl⟩
  rw [isConstPAF_iff_le_half]
  have hdiv : (2 * k + 1) / 2 = (2 * k + 1 - 1) / 2 := by omega
  simp_rw [hdiv]

/-- When `0 < n` and `IsConstPAF a c`, `paf a s = c` at every lag `s` with `¬ n ∣ s`. -/
theorem IsConstPAF.paf_of_not_dvd {n : ℕ} (hn : 0 < n) {R : Type*} [Semiring R]
    {a : Fin n → R} {c : R} (h : IsConstPAF a c) {s : ℕ} (hs : ¬ n ∣ s) : paf a s = c := by
  rw [← paf_mod a s]
  exact (isConstPAF_iff.mp h) (s % n) (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hs))
    (Nat.mod_lt s hn)

end CompressionAndConstPAF

section CompressionInvariance

/-- Compression preserves the first power sum: `powerSumOne (compress a) = powerSumOne a`. -/
theorem powerSumOne_compress {n m : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin (n * m) → M) :
    powerSumOne (compress a) = powerSumOne a := by
  rw [powerSumOne_def, powerSumOne_def, ← (mulAddFinEquiv n m).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compress_apply]
  rfl

/-- Compression via `compressOfEq` preserves the first power sum. -/
theorem powerSumOne_compressOfEq {ℓ : ℕ} {M : Type*} [AddCommMonoid M] (n m : ℕ)
    (hℓ : ℓ = n * m) (a : Fin ℓ → M) :
    powerSumOne (compressOfEq n m hℓ a) = powerSumOne a := by
  rw [compressOfEq_eq_compress_cast, powerSumOne_compress, powerSumOne_cast hℓ]

/-- Compression of a sign sequence by an odd factor `m` has all entries odd. -/
theorem IsSignSeq.odd_compress {n m : ℕ} {a : Fin (n * m) → ℤ} (ha : IsSignSeq a)
    (hm : Odd m) (j : Fin n) : Odd (compress a j) := by
  have hdvd : (2 : ℤ) ∣ ∑ i : Fin m, (a ⟨n * i.val + j.val, mul_add_lt_mul i j⟩ - 1) :=
    Finset.dvd_sum fun i _ ↦ by
      rcases isSignSeq_iff.mp ha ⟨n * i.val + j.val, mul_add_lt_mul i j⟩ with h1 | hm1
      · simp [h1]
      · exact ⟨-1, by omega⟩
  rcases hdvd with ⟨d, hd⟩
  rcases hm with ⟨k, rfl⟩
  have hsum : ∑ i : Fin (2 * k + 1),
      (a ⟨n * i.val + j.val, mul_add_lt_mul i j⟩ - 1) = compress a j - (2 * (k : ℤ) + 1) := by
    rw [Finset.sum_sub_distrib, ← compress_apply]
    simp [mul_comm]
  exact ⟨d + k, by linarith⟩

/-- Compression via `compressOfEq` of a sign sequence by an odd factor `m` has all entries odd. -/
theorem IsSignSeq.odd_compressOfEq {ℓ : ℕ} {a : Fin ℓ → ℤ} (ha : IsSignSeq a)
    {n m : ℕ} (hℓ : ℓ = n * m) (hm : Odd m) (j : Fin n) :
    Odd (compressOfEq n m hℓ a j) := by
  rw [compressOfEq_eq_compress_cast]
  exact (isSignSeq_cast hℓ ha).odd_compress hm j

/-- Every entry of the `m`-compression of a sign sequence satisfies `|compress a j| ≤ m`. -/
theorem IsSignSeq.abs_compress_le {n m : ℕ} {a : Fin (n * m) → ℤ} (ha : IsSignSeq a)
    (j : Fin n) : |compress a j| ≤ m := by
  rw [compress_apply]
  calc
    |∑ i : Fin m, a ⟨n * i.val + j.val, mul_add_lt_mul i j⟩|
      ≤ ∑ i : Fin m, |a ⟨n * i.val + j.val, mul_add_lt_mul i j⟩| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ _i : Fin m, (1 : ℤ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases isSignSeq_iff.mp ha ⟨n * i.val + j.val, mul_add_lt_mul i j⟩ with h1 | hm1
        · simp [h1]
        · simp [hm1]
    _ = m := by simp

/-- Every entry of `compressOfEq n m hℓ a` of a sign sequence satisfies `|...| ≤ m`. -/
theorem IsSignSeq.abs_compressOfEq_le {ℓ : ℕ} {a : Fin ℓ → ℤ} (ha : IsSignSeq a)
    {n m : ℕ} (hℓ : ℓ = n * m) (j : Fin n) :
    |compressOfEq n m hℓ a j| ≤ m := by
  rw [compressOfEq_eq_compress_cast]
  exact (isSignSeq_cast hℓ ha).abs_compress_le j

/-- Folded periodic autocorrelation identity:
`paf (compress a) s = ∑ k : Fin m, paf a (s + n * k)`. -/
theorem paf_compress_eq_sum {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {R : Type*} [CommSemiring R]
    (a : Fin (n * m) → R) (s : ℕ) :
    paf (compress a) s = ∑ k : Fin m, paf a (s + n * k.val) := by
  rw [paf_eq_sum_cyclicAdd]
  have hshift_idx : ∀ (i : Fin m) (j : Fin n) (k : Fin m),
      cyclicAdd (mulAddFinEquiv n m (i, j)) (s + n * k.val) =
        mulAddFinEquiv n m (cyclicAdd (cyclicAdd k i.val) ((j.val + s) / n),
          cyclicAdd j s) := by
    intro i j k
    ext
    simp only [cyclicAdd_val, mulAddFinEquiv_apply_val]
    set q := (j.val + s) / n
    set r := (j.val + s) % n
    have hqr : n * q + r = j.val + s := Nat.div_add_mod (j.val + s) n
    have hr : r < n := Nat.mod_lt (j.val + s) hn
    have hk : ((k.val + i.val) % m + q) % m = (k.val + i.val + q) % m := Nat.mod_add_mod _ _ _
    rw [hk]
    have hsum : n * i.val + j.val + (s + n * k.val) = n * (k.val + i.val + q) + r := by
      linarith [hqr]
    rw [hsum]
    have hdiv := Nat.div_add_mod (k.val + i.val + q) m
    have hdecomp : n * (k.val + i.val + q) + r =
        n * m * ((k.val + i.val + q) / m) + (n * ((k.val + i.val + q) % m) + r) := by
      calc
        n * (k.val + i.val + q) + r
          = n * (m * ((k.val + i.val + q) / m) + (k.val + i.val + q) % m) + r := by rw [hdiv]
        _ = n * m * ((k.val + i.val + q) / m) + (n * ((k.val + i.val + q) % m) + r) := by ring
    have hlt : n * ((k.val + i.val + q) % m) + r < n * m := by
      have hm_lt : (k.val + i.val + q) % m < m := Nat.mod_lt _ hm
      calc
        n * ((k.val + i.val + q) % m) + r
          < n * ((k.val + i.val + q) % m) + n := Nat.add_lt_add_left hr _
        _ = n * ((k.val + i.val + q) % m + 1) := by rw [Nat.mul_succ]
        _ ≤ n * m := Nat.mul_le_mul_left n hm_lt
    rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  have hterm : ∀ j : Fin n,
      compress a j * compress a (cyclicAdd j s) =
        ∑ i : Fin m, ∑ k : Fin m,
          a (mulAddFinEquiv n m (i, j)) *
            a (cyclicAdd (mulAddFinEquiv n m (i, j)) (s + n * k.val)) := by
    intro j
    rw [compress_apply, compress_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    let e : Fin m ≃ Fin m :=
      (cyclicAddEquiv i.val).trans (cyclicAddEquiv ((j.val + s) / n))
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he_eq : e k = cyclicAdd (cyclicAdd k i.val) ((j.val + s) / n) := rfl
    rw [he_eq, hshift_idx i j k]
    rfl
  calc
    ∑ j : Fin n, compress a j * compress a (cyclicAdd j s)
      = ∑ j : Fin n, ∑ i : Fin m, ∑ k : Fin m,
          a (mulAddFinEquiv n m (i, j)) *
            a (cyclicAdd (mulAddFinEquiv n m (i, j)) (s + n * k.val)) :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin m,
          a (mulAddFinEquiv n m (i, j)) *
            a (cyclicAdd (mulAddFinEquiv n m (i, j)) (s + n * k.val)) := Finset.sum_comm
    _ = ∑ p : Fin m × Fin n, ∑ k : Fin m,
          a (mulAddFinEquiv n m p) *
            a (cyclicAdd (mulAddFinEquiv n m p) (s + n * k.val)) :=
        (Fintype.sum_prod_type (fun p : Fin m × Fin n ↦
          ∑ k : Fin m, a (mulAddFinEquiv n m p) *
            a (cyclicAdd (mulAddFinEquiv n m p) (s + n * k.val)))).symm
    _ = ∑ u : Fin (n * m), ∑ k : Fin m, a u * a (cyclicAdd u (s + n * k.val)) :=
        (mulAddFinEquiv n m).sum_comp
          (fun u ↦ ∑ k : Fin m, a u * a (cyclicAdd u (s + n * k.val)))
    _ = ∑ k : Fin m, ∑ u : Fin (n * m), a u * a (cyclicAdd u (s + n * k.val)) := Finset.sum_comm
    _ = ∑ k : Fin m, paf a (s + n * k.val) :=
        Finset.sum_congr rfl fun k _ ↦ (paf_eq_sum_cyclicAdd a (s + n * k.val)).symm

/-- Folded periodic autocorrelation identity for `compressOfEq`. -/
theorem paf_compressOfEq_eq_sum {ℓ : ℕ} {R : Type*} [CommSemiring R] (n m : ℕ)
    (hn : 0 < n) (hm : 0 < m) (hℓ : ℓ = n * m) (a : Fin ℓ → R) (s : ℕ) :
    paf (compressOfEq n m hℓ a) s = ∑ k : Fin m, paf a (s + n * k.val) := by
  rw [compressOfEq_eq_compress_cast, paf_compress_eq_sum hn hm]
  refine Finset.sum_congr rfl fun k _ ↦ paf_cast hℓ a (s + n * k.val)

/-- The left factor `n` of a composite Legendre pair length `ℓ = n * m` is odd. -/
theorem IsLegendrePair.odd_left_of_mul {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) : Odd n := by
  have hodd := h.odd_length
  rw [hℓ, Nat.odd_mul] at hodd
  exact hodd.1

/-- The right factor `m` of a composite Legendre pair length `ℓ = n * m` is odd. -/
theorem IsLegendrePair.odd_right_of_mul {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) : Odd m := by
  have hodd := h.odd_length
  rw [hℓ, Nat.odd_mul] at hodd
  exact hodd.2

/-- The left factor `n` of a composite Legendre pair length `ℓ = n * m` is positive. -/
theorem IsLegendrePair.pos_left_of_mul {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) : 0 < n := by
  rcases h.odd_left_of_mul hℓ with ⟨k, rfl⟩; omega

/-- The right factor `m` of a composite Legendre pair length `ℓ = n * m` is positive. -/
theorem IsLegendrePair.pos_right_of_mul {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) : 0 < m := by
  rcases h.odd_right_of_mul hℓ with ⟨k, rfl⟩; omega

/-- Every entry of the `m`-compression of the left component of a Legendre pair is odd. -/
theorem IsLegendrePair.odd_compressOfEq_left {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) (j : Fin n) :
    Odd (compressOfEq n m hℓ a j) :=
  h.sign_left.odd_compressOfEq hℓ (h.odd_right_of_mul hℓ) j

/-- Every entry of the `m`-compression of the right component of a Legendre pair is odd. -/
theorem IsLegendrePair.odd_compressOfEq_right {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) (j : Fin n) :
    Odd (compressOfEq n m hℓ b j) :=
  h.sign_right.odd_compressOfEq hℓ (h.odd_right_of_mul hℓ) j

/-- The compressed left component of a Legendre pair satisfies `powerSumOne 𝒜 ^ 2 = 1`. -/
theorem IsLegendrePair.powerSumOne_compressOfEq_sq_left {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) :
    powerSumOne (compressOfEq n m hℓ a) ^ 2 = 1 := by
  rw [powerSumOne_compressOfEq, h.powerSumOne_sq_left]

/-- The compressed right component of a Legendre pair satisfies `powerSumOne ℬ ^ 2 = 1`. -/
theorem IsLegendrePair.powerSumOne_compressOfEq_sq_right {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) :
    powerSumOne (compressOfEq n m hℓ b) ^ 2 = 1 := by
  rw [powerSumOne_compressOfEq, h.powerSumOne_sq_right]

/-- The compressed left component of a Legendre pair satisfies `powerSumOne 𝒜 ∈ {1, -1}`. -/
theorem IsLegendrePair.powerSumOne_compressOfEq_eq_one_or_neg_one_left {ℓ n m : ℕ}
    {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) (hℓ : ℓ = n * m) :
    powerSumOne (compressOfEq n m hℓ a) = 1 ∨ powerSumOne (compressOfEq n m hℓ a) = -1 := by
  rw [powerSumOne_compressOfEq]
  exact h.powerSumOne_eq_one_or_neg_one_left

/-- The compressed right component of a Legendre pair satisfies `powerSumOne ℬ ∈ {1, -1}`. -/
theorem IsLegendrePair.powerSumOne_compressOfEq_eq_one_or_neg_one_right {ℓ n m : ℕ}
    {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) (hℓ : ℓ = n * m) :
    powerSumOne (compressOfEq n m hℓ b) = 1 ∨ powerSumOne (compressOfEq n m hℓ b) = -1 :=
  h.symm.powerSumOne_compressOfEq_eq_one_or_neg_one_left hℓ

/-- Compressed Legendre pair autocorrelation identity at every frequency `s` with `¬ n ∣ s`. -/
theorem IsLegendrePair.paf_compressOfEq_add_eq_of_not_dvd {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) {s : ℕ} (hs : ¬ n ∣ s) :
    paf (compressOfEq n m hℓ a) s + paf (compressOfEq n m hℓ b) s = -2 * (m : ℤ) := by
  have hn := h.pos_left_of_mul hℓ
  have hm := h.pos_right_of_mul hℓ
  rw [paf_compressOfEq_eq_sum n m hn hm hℓ, paf_compressOfEq_eq_sum n m hn hm hℓ,
    ← Finset.sum_add_distrib]
  have hterm : ∀ k : Fin m, paf a (s + n * k.val) + paf b (s + n * k.val) = -2 := fun k ↦ by
    apply h.paf_add_eq_of_not_dvd
    intro hdvd
    rw [hℓ] at hdvd
    exact hs ((Nat.dvd_add_left ⟨k.val, rfl⟩).mp (dvd_trans (dvd_mul_right n m) hdvd))
  simp [hterm, mul_comm]

/-- Compressed Legendre pair autocorrelation identity on `1 ≤ s < n`. -/
theorem IsLegendrePair.paf_compressOfEq_add_eq_of_lt {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) {s : ℕ} (hs₁ : 1 ≤ s) (hs₂ : s < n) :
    paf (compressOfEq n m hℓ a) s + paf (compressOfEq n m hℓ b) s = -2 * (m : ℤ) :=
  h.paf_compressOfEq_add_eq_of_not_dvd hℓ (Nat.not_dvd_of_pos_of_lt hs₁ hs₂)

/-- Compressed Legendre pair autocorrelation identity on `1 ≤ s ≤ (n - 1) / 2`. -/
theorem IsLegendrePair.paf_compressOfEq_add_eq {ℓ n m : ℕ} {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (hℓ : ℓ = n * m) {s : ℕ} (hs₁ : 1 ≤ s)
    (hs₂ : s ≤ (n - 1) / 2) :
    paf (compressOfEq n m hℓ a) s + paf (compressOfEq n m hℓ b) s = -2 * (m : ℤ) := by
  have hn := h.pos_left_of_mul hℓ
  exact h.paf_compressOfEq_add_eq_of_lt hℓ hs₁ (by omega)

private lemma primitiveRoot_mul_pow_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    primitiveRoot (n * m) ^ m = primitiveRoot n := by
  rw [primitiveRoot_def, primitiveRoot_def, ← Complex.exp_natCast_mul]
  congr 1
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  push_cast
  field_simp [hm0, hn0]

/-- Decimated complex DFT invariance under compression:
`complexDft a (m * s) = complexDft (compress a) s`. -/
theorem complexDft_mul_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin (n * m) → ℂ) (s : ℕ) :
    complexDft a (m * s) = complexDft (compress a) s := by
  rw [complexDft_def, complexDft_def, ← (mulAddFinEquiv n m).sum_comp, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [compress_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : primitiveRoot (n * m) ^ (m * s * (mulAddFinEquiv n m (i, j)).val) =
      primitiveRoot n ^ (s * j.val) := by
    rw [mulAddFinEquiv_apply_val, mul_assoc m s _, pow_mul, primitiveRoot_mul_pow_eq hn hm,
      mul_add, pow_add, show s * (n * i.val) = n * (s * i.val) by ring, pow_mul,
      primitiveRoot_pow_self hn.ne', one_pow, one_mul]
  rw [hpow]
  rfl

/-- Decimated complex PSD invariance under compression. -/
theorem complexPsd_mul_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (a : Fin (n * m) → ℂ) (s : ℕ) :
    complexPsd a (m * s) = complexPsd (compress a) s := by
  rw [complexPsd_def, complexPsd_def, complexDft_mul_eq hn hm]

/-- Decimated DFT invariance under compression over any `ℝ`-algebra `R`. -/
theorem dft_mul_eq_dft_compress {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {R : Type*}
    [CommSemiring R] [Algebra R ℝ] (a : Fin (n * m) → R) (s : ℕ) :
    dft a (m * s) = dft (compress a) s := by
  rw [dft_eq_complexDft, complexDft_mul_eq hn hm]
  let f : R →+ ℂ := (Complex.ofRealHom.toAddMonoidHom).comp (algebraMap R ℝ).toAddMonoidHom
  have hmap := compress_map f a
  have hfun : (fun j ↦ ((algebraMap R ℝ (a j) : ℝ) : ℂ)) = fun j ↦ f (a j) := rfl
  rw [hfun, hmap, dft_eq_complexDft]
  rfl

/-- Decimated PSD invariance under compression over any `ℝ`-algebra `R`. -/
theorem psd_mul_eq_psd_compress {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {R : Type*}
    [CommSemiring R] [Algebra R ℝ] (a : Fin (n * m) → R) (s : ℕ) :
    psd a (m * s) = psd (compress a) s := by
  rw [psd_def, psd_def, dft_mul_eq_dft_compress hn hm]

/-- Decimated DFT invariance for `compressOfEq`. -/
theorem dft_mul_eq_dft_compressOfEq {ℓ n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hℓ : ℓ = n * m)
    {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    dft a (m * s) = dft (compressOfEq n m hℓ a) s := by
  rw [compressOfEq_eq_compress_cast, ← dft_cast hℓ a (m * s), dft_mul_eq_dft_compress hn hm]

/-- Decimated PSD invariance for `compressOfEq`. -/
theorem psd_mul_eq_psd_compressOfEq {ℓ n m : ℕ} (hn : 0 < n) (hm : 0 < m) (hℓ : ℓ = n * m)
    {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin ℓ → R) (s : ℕ) :
    psd a (m * s) = psd (compressOfEq n m hℓ a) s := by
  rw [psd_def, psd_def, dft_mul_eq_dft_compressOfEq hn hm hℓ]

end CompressionInvariance

section CubicCyclotomicEvaluation

/-- Exact value of the primitive cube root of unity `primitiveRoot 3 = -1 / 2 + (√3 / 2) * I`. -/
theorem primitiveRoot_three :
    primitiveRoot 3 = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [primitiveRoot_eq_cos_add_sin_mul_I 3]
  have harg : (2 * Real.pi / ((3 : ℕ) : ℝ)) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

/-- Exact value of `primitiveRoot 3 ^ 2 = -1 / 2 - (√3 / 2) * I`. -/
theorem primitiveRoot_three_sq :
    primitiveRoot 3 ^ 2 = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
  rw [primitiveRoot_three]
  have hsq : ((Real.sqrt 3 : ℂ)) ^ 2 = 3 := by
    norm_cast
    exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  calc
    ((-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I) ^ 2
      = (1 / 4 : ℂ) - ((Real.sqrt 3 : ℂ)) ^ 2 / 4 * (-(Complex.I ^ 2)) -
          ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    _ = (1 / 4 : ℂ) - 3 / 4 * (-(-1)) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
        rw [hsq, Complex.I_sq]
    _ = (-1 / 2 : ℂ) - ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by ring

/-- Exact cubic cyclotomic DFT evaluation at frequency `m` when `ℓ = 3 * m`. -/
theorem dft_eq_cubic_compress {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m) {R : Type*}
    [CommRing R] [Algebra R ℝ] (a : Fin ℓ → R) :
    dft a m =
      ((algebraMap R ℝ (compressOfEq 3 m hℓ a 0) -
          algebraMap R ℝ (compressOfEq 3 m hℓ a 1) / 2 -
          algebraMap R ℝ (compressOfEq 3 m hℓ a 2) / 2 : ℝ) : ℂ) +
        ((Real.sqrt 3 / 2 *
            (algebraMap R ℝ (compressOfEq 3 m hℓ a 1) -
              algebraMap R ℝ (compressOfEq 3 m hℓ a 2)) : ℝ) : ℂ) * Complex.I := by
  have hdft := dft_mul_eq_dft_compressOfEq (by decide : 0 < 3) hm hℓ a 1
  rw [mul_one] at hdft
  rw [hdft, dft_def, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, mul_zero, one_mul, pow_zero, pow_one]
  rw [primitiveRoot_three_sq, primitiveRoot_three]
  push_cast; ring

/-- Exact cubic cyclotomic PSD evaluation at frequency `m` when `ℓ = 3 * m`. -/
theorem psd_eq_cubic_compress {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m) {R : Type*}
    [CommRing R] [Algebra R ℝ] (a : Fin ℓ → R) :
    psd a m = algebraMap R ℝ
      (compressOfEq 3 m hℓ a 0 ^ 2 + compressOfEq 3 m hℓ a 1 ^ 2 +
        compressOfEq 3 m hℓ a 2 ^ 2 -
        compressOfEq 3 m hℓ a 0 * compressOfEq 3 m hℓ a 1 -
        compressOfEq 3 m hℓ a 0 * compressOfEq 3 m hℓ a 2 -
        compressOfEq 3 m hℓ a 1 * compressOfEq 3 m hℓ a 2) := by
  rw [psd_eq_re_sq_add_im_sq, dft_eq_cubic_compress hm hℓ a]
  set x0 : ℝ := algebraMap R ℝ (compressOfEq 3 m hℓ a 0)
  set x1 : ℝ := algebraMap R ℝ (compressOfEq 3 m hℓ a 1)
  set x2 : ℝ := algebraMap R ℝ (compressOfEq 3 m hℓ a 2)
  have hre : (((x0 - x1 / 2 - x2 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 * (x1 - x2) : ℝ) : ℂ) * Complex.I).re = x0 - x1 / 2 - x2 / 2 := by
    simp
  have him : (((x0 - x1 / 2 - x2 / 2 : ℝ) : ℂ) +
      ((Real.sqrt 3 / 2 * (x1 - x2) : ℝ) : ℂ) * Complex.I).im =
      Real.sqrt 3 / 2 * (x1 - x2) := by
    simp
  rw [hre, him]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hcalc : (x0 - x1 / 2 - x2 / 2) ^ 2 + (Real.sqrt 3 / 2 * (x1 - x2)) ^ 2 =
      x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - x0 * x1 - x0 * x2 - x1 * x2 := by
    calc
      (x0 - x1 / 2 - x2 / 2) ^ 2 + (Real.sqrt 3 / 2 * (x1 - x2)) ^ 2
        = (x0 - x1 / 2 - x2 / 2) ^ 2 + Real.sqrt 3 ^ 2 / 4 * (x1 - x2) ^ 2 := by ring
      _ = (x0 - x1 / 2 - x2 / 2) ^ 2 + 3 / 4 * (x1 - x2) ^ 2 := by rw [hsq]
      _ = x0 ^ 2 + x1 ^ 2 + x2 ^ 2 - x0 * x1 - x0 * x2 - x1 * x2 := by ring
  rw [hcalc]
  simp [x0, x1, x2]

/-- Symmetric-function form `psd a m = powerSumTwo 𝒜 - elemSymmTwo 𝒜` at `ℓ = 3 * m`. -/
theorem psd_eq_powerSumTwo_sub_elemSymmTwo_compress {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m)
    {R : Type*} [CommRing R] [Algebra R ℝ] (a : Fin ℓ → R) :
    psd a m = algebraMap R ℝ
      (powerSumTwo (compressOfEq 3 m hℓ a) - elemSymmTwo (compressOfEq 3 m hℓ a)) := by
  rw [psd_eq_cubic_compress hm hℓ a, powerSumTwo_fin_three, elemSymmTwo_fin_three]
  congr 1; ring

/-- Exact nonnegative integer value `A_0^2 + A_1^2 + A_2^2 - A_0 A_1 - A_0 A_2 - A_1 A_2` of the
cubic PSD for `𝒜 : Fin 3 → ℤ`. -/
@[expose] def cubicPsdNat (𝒜 : Fin 3 → ℤ) : ℕ :=
  (𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2).toNat

/-- Definitional formula for `PeriodicSeq.cubicPsdNat`. -/
theorem cubicPsdNat_def (𝒜 : Fin 3 → ℤ) :
    cubicPsdNat 𝒜 =
      (𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2).toNat := rfl

private lemma cubic_form_nonneg (x y z : ℤ) :
    0 ≤ x ^ 2 + y ^ 2 + z ^ 2 - x * y - x * z - y * z := by
  have h2 : 2 * (x ^ 2 + y ^ 2 + z ^ 2 - x * y - x * z - y * z) =
      (x - y) ^ 2 + (x - z) ^ 2 + (y - z) ^ 2 := by ring
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

/-- Integer cast of `cubicPsdNat 𝒜` recovers the quadratic cubic form without truncation. -/
theorem cast_cubicPsdNat_eq (𝒜 : Fin 3 → ℤ) :
    (cubicPsdNat 𝒜 : ℤ) =
      𝒜 0 ^ 2 + 𝒜 1 ^ 2 + 𝒜 2 ^ 2 - 𝒜 0 * 𝒜 1 - 𝒜 0 * 𝒜 2 - 𝒜 1 * 𝒜 2 := by
  rw [cubicPsdNat_def]
  exact Int.toNat_of_nonneg (cubic_form_nonneg (𝒜 0) (𝒜 1) (𝒜 2))

/-- For `ℓ = 3 * m` and `0 < m`, `psd a m` equals the natural number `cubicPsdNat` of the
`m`-compression of `a`. -/
theorem psd_div_three_eq_cubicPsdNat {ℓ m : ℕ} (hm : 0 < m) (hℓ : ℓ = 3 * m)
    (a : Fin ℓ → ℤ) :
    psd a m = (cubicPsdNat (compressOfEq 3 m hℓ a) : ℝ) := by
  rw [psd_eq_cubic_compress hm hℓ a]
  have hcast : ((cubicPsdNat (compressOfEq 3 m hℓ a) : ℕ) : ℝ) =
      ((cubicPsdNat (compressOfEq 3 m hℓ a) : ℤ) : ℝ) := by norm_cast
  rw [hcast, cast_cubicPsdNat_eq]
  simp

/-- Concrete length-`3` benchmark (`a = ![1, 1, -1]`): verifies `psd a 1 = 4` and
`cubicPsdNat (compressOfEq 3 1 rfl a) = 4`. -/
theorem cubic_psd_fin_three_witness :
    let a : Fin 3 → ℤ := ![1, 1, -1]
    IsLegendrePair a a ∧
      psd a 1 = 4 ∧
      cubicPsdNat (compressOfEq 3 1 rfl a) = 4 := by
  have ha : IsLegendrePair (![1, 1, -1] : Fin 3 → ℤ) ![1, 1, -1] := isLegendrePair_fin_three
  have hcomp : compressOfEq 3 1 rfl (![1, 1, -1] : Fin 3 → ℤ) = ![1, 1, -1] := by
    ext i; fin_cases i <;> decide
  have hnat : cubicPsdNat (compressOfEq 3 1 rfl (![1, 1, -1] : Fin 3 → ℤ)) = 4 := by
    rw [hcomp, cubicPsdNat_def]
    decide
  have hpsd : psd (![1, 1, -1] : Fin 3 → ℤ) 1 = 4 := by
    rw [psd_div_three_eq_cubicPsdNat one_pos rfl, hnat]
    norm_num
  exact ⟨ha, hpsd, hnat⟩

/-- Negative length-`3` comparison witness: for `a = ![1, 1, 1]`, `psd a 1 = 0`. -/
theorem cubic_psd_all_ones_fin_three :
    psd (![1, 1, 1] : Fin 3 → ℤ) 1 = 0 ∧
      cubicPsdNat (compressOfEq 3 1 rfl (![1, 1, 1] : Fin 3 → ℤ)) = 0 := by
  have hcomp : compressOfEq 3 1 rfl (![1, 1, 1] : Fin 3 → ℤ) = ![1, 1, 1] := by
    ext i; fin_cases i <;> decide
  have hnat : cubicPsdNat (compressOfEq 3 1 rfl (![1, 1, 1] : Fin 3 → ℤ)) = 0 := by
    rw [hcomp, cubicPsdNat_def]
    decide
  have hpsd : psd (![1, 1, 1] : Fin 3 → ℤ) 1 = 0 := by
    rw [psd_div_three_eq_cubicPsdNat one_pos rfl, hnat]
    norm_num
  exact ⟨hpsd, hnat⟩

end CubicCyclotomicEvaluation

section UpstreamCompressionBridges

private lemma finEquiv_eq_natCast {ℓ : ℕ} [NeZero ℓ] (u : Fin ℓ) :
    ZMod.finEquiv ℓ u = (u.val : ZMod ℓ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne ℓ)
  apply ZMod.val_injective
  have hval : (ZMod.finEquiv (k + 1) u).val = u.val := rfl
  rw [hval, ZMod.val_natCast, Nat.mod_eq_of_lt u.isLt]

/-- Transport of `PeriodicSeq.compress` to `ZMod.cyclicPeriodize` along `ZMod.finEquiv`. -/
theorem compress_eq_cyclicPeriodize {n m : ℕ} [NeZero n] [NeZero m] {M : Type*}
    [AddCommMonoid M] (a : Fin (n * m) → M) (j : Fin n) :
    compress a j =
      ZMod.cyclicPeriodize (dvd_mul_left m n) (a ∘ (ZMod.finEquiv (n * m)).symm)
        (j.val : ZMod ((n * m) / m)) := by
  have hm : 0 < m := NeZero.pos m
  have hdiv : (n * m) / m = n := Nat.mul_div_left n hm
  have : NeZero ((n * m) / m) := ⟨by rw [hdiv]; exact NeZero.ne n⟩
  rw [compress_apply, ZMod.cyclicPeriodize_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hj_val : (j.val : ZMod ((n * m) / m)).val = j.val := by
    rw [ZMod.val_natCast, hdiv, Nat.mod_eq_of_lt j.isLt]
  have hidx :
      ZMod.finEquiv (n * m) ⟨n * i.val + j.val, mul_add_lt_mul i j⟩ =
        ((j.val : ZMod ((n * m) / m)).val : ZMod (n * m)) +
          (i.val : ZMod (n * m)) * (((n * m) / m : ℕ) : ZMod (n * m)) := by
    rw [finEquiv_eq_natCast, hj_val, hdiv]
    push_cast
    ring
  dsimp only [Function.comp_apply]
  rw [← hidx, (ZMod.finEquiv (n * m)).symm_apply_apply]

/-- Transport of `PeriodicSeq.compressOfEq` to `ZMod.cyclicPeriodize` along `ZMod.finEquiv`. -/
theorem compressOfEq_eq_cyclicPeriodize {ℓ n m : ℕ} [NeZero ℓ] [NeZero n] [NeZero m]
    (hℓ : ℓ = n * m) {M : Type*} [AddCommMonoid M] (a : Fin ℓ → M) (j : Fin n) :
    compressOfEq n m hℓ a j =
      ZMod.cyclicPeriodize (hℓ ▸ dvd_mul_left m n : m ∣ ℓ)
        (a ∘ (ZMod.finEquiv ℓ).symm) (j.val : ZMod (ℓ / m)) := by
  subst hℓ
  rw [compressOfEq_rfl, compress_eq_cyclicPeriodize]

/-- Transport of the decimated power spectral density `psd a (m * k.val)` to `PaperLib.ZMod.psd`
of the cyclic periodization along `ZMod.finEquiv`. -/
theorem psd_eq_zmod_psd_cyclicPeriodize {n m : ℕ} [NeZero n] [NeZero m]
    {R : Type*} [CommSemiring R] [Algebra R ℝ] (a : Fin (n * m) → R) (k : Fin n) :
    psd a (m * k.val) =
      @PaperLib.ZMod.psd ((n * m) / m)
        ⟨by rw [Nat.mul_div_left n (NeZero.pos m)]; exact NeZero.ne n⟩
        (fun q : ZMod ((n * m) / m) ↦
          ((algebraMap R ℝ (ZMod.cyclicPeriodize (dvd_mul_left m n)
            (a ∘ (ZMod.finEquiv (n * m)).symm) q) : ℝ) : ℂ))
        (k.val : ZMod ((n * m) / m)) := by
  have hm : 0 < m := NeZero.pos m
  have hdiv : (n * m) / m = n := Nat.mul_div_left n hm
  have : NeZero ((n * m) / m) := ⟨by rw [hdiv]; exact NeZero.ne n⟩
  have hs_lt : m * k.val < n * m := by
    rw [mul_comm n m]
    exact Nat.mul_lt_mul_of_pos_left k.isLt hm
  let s : Fin (n * m) := ⟨m * k.val, hs_lt⟩
  let f : R →+ ℂ := (Complex.ofRealHom.toAddMonoidHom).comp (algebraMap R ℝ).toAddMonoidHom
  have hmap :
      (fun q : ZMod ((n * m) / m) ↦
        ((algebraMap R ℝ (ZMod.cyclicPeriodize (dvd_mul_left m n)
          (a ∘ (ZMod.finEquiv (n * m)).symm) q) : ℝ) : ℂ)) =
      fun q ↦ f (ZMod.cyclicPeriodize (dvd_mul_left m n) (a ∘ (ZMod.finEquiv (n * m)).symm) q) :=
    rfl
  have hk_val : (k.val : ZMod ((n * m) / m)).val = k.val := by
    rw [ZMod.val_natCast, hdiv, Nat.mod_eq_of_lt k.isLt]
  have hfreq :
      ZMod.finEquiv (n * m) s =
        (m : ZMod (n * m)) * ((k.val : ZMod ((n * m) / m)).val : ZMod (n * m)) := by
    rw [finEquiv_eq_natCast, hk_val]
    change ((m * k.val : ℕ) : ZMod (n * m)) = (m : ZMod (n * m)) * (k.val : ZMod (n * m))
    rw [Nat.cast_mul]
  change psd a s.val = _
  rw [psd_eq_zmod_psd a s, hmap,
    PaperLib.ZMod.psd_cyclicPeriodize_map (dvd_mul_left m n) f (a ∘ (ZMod.finEquiv (n * m)).symm)
      (k.val : ZMod ((n * m) / m)),
    hfreq]
  rfl

end UpstreamCompressionBridges

end PeriodicSeq

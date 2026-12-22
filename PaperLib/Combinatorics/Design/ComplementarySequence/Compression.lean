module

public import PaperLib.Combinatorics.Design.ComplementarySequence.Basic
public import PaperLib.Analysis.Fourier.CyclicDecimation

import Mathlib.Tactic.Linarith

/-!
# Djokovic–Kotsireas Cyclic-Periodization Compression of Complementary Sequences

This module develops the theory of cyclic-periodization (Djokovic–Kotsireas) compression on
`ZMod N` (`[NeZero N]`, `hd : d ∣ N`) building directly on `ZMod.cyclicPeriodize` from
`PaperLib.Analysis.Fourier.CyclicDecimation` and `PaperLib.ZMod.paf`, `PaperLib.ZMod.psd`,
`PaperLib.ZMod.IsComplementaryPAF`, `PaperLib.ZMod.IsLegendrePair` from
`PaperLib.Combinatorics.Design.ComplementarySequence.Basic`:

1. **Sum, PAF, PSD, and alphabet bounds under compression**:
   total-sum conservation `PaperLib.ZMod.sum_cyclicPeriodize`, periodic autocorrelation compression
   identities `PaperLib.ZMod.paf_cyclicPeriodize`, `PaperLib.ZMod.paf_cyclicPeriodize_eq`, and
   `PaperLib.ZMod.paf_cyclicPeriodize_apply`, spectral decimation identities
   `PaperLib.ZMod.psd_cyclicPeriodize`, `PaperLib.ZMod.psd_cyclicPeriodize_intCast`, and
   `PaperLib.ZMod.psd_cyclicPeriodize_natCast`, and compressed binary `±1` alphabet bounds
   `PaperLib.ZMod.abs_cyclicPeriodize_le_of_pmOne`,
   `PaperLib.ZMod.even_cyclicPeriodize_sub_of_pmOne`,
   `PaperLib.ZMod.odd_cyclicPeriodize_of_pmOne`, and
   `PaperLib.ZMod.sq_eq_one_or_nine_of_cyclicPeriodize_three`.
2. **Compression of complementary sequences and Legendre pairs**:
   constant off-zero PAF preservation `PaperLib.ZMod.IsComplementaryPAF.cyclicPeriodize`,
   compressed Legendre pair PAF and zero-lag square-sum laws
   (`PaperLib.ZMod.IsLegendrePair.isComplementaryPAF_cyclicPeriodize`,
   `PaperLib.ZMod.IsLegendrePair.paf_cyclicPeriodize_add`,
   `PaperLib.ZMod.IsLegendrePair.paf_cyclicPeriodize_zero_add`,
   `PaperLib.ZMod.IsLegendrePair.sum_sq_cyclicPeriodize_add`), compressed PSD laws
   (`PaperLib.ZMod.IsLegendrePair.psd_cyclicPeriodize_zero_add`,
   `PaperLib.ZMod.IsLegendrePair.psd_cyclicPeriodize_add`), and exact `3`-compression entry
   counts (`PaperLib.ZMod.IsLegendrePair.three_compression_abs_three_count`,
   `PaperLib.ZMod.IsLegendrePair.two_mul_three_compression_abs_three_count_add_one`,
   `PaperLib.ZMod.IsLegendrePair.eight_mul_three_compression_abs_three_count`).
3. **Concrete compression witnesses and sharpness**:
   a non-trivial balanced length-`15` Legendre pair witness (`PaperLib.ZMod.zmodFifteenWitnessA`,
   `PaperLib.ZMod.zmodFifteenWitnessB`) and its `3`-compression onto `ZMod 5` illustrating PAF
   sum `-6`, zero-lag PAF sum `26`, nonzero-frequency PSD sum `32`, and `3`-count `2`, together
   with an even-factor sharpness example.

## Main definitions

* `PaperLib.ZMod.zmodFifteenWitnessA`, `PaperLib.ZMod.zmodFifteenWitnessB`:
  balanced length-`15` Legendre pair witness sequences on `ZMod 15`.

## Main results

* `PaperLib.ZMod.sum_cyclicPeriodize`, `PaperLib.ZMod.paf_cyclicPeriodize`,
  `PaperLib.ZMod.paf_cyclicPeriodize_eq`, `PaperLib.ZMod.paf_cyclicPeriodize_apply`,
  `PaperLib.ZMod.psd_cyclicPeriodize_map`, `PaperLib.ZMod.psd_cyclicPeriodize_complex`,
  `PaperLib.ZMod.psd_cyclicPeriodize`, `PaperLib.ZMod.psd_cyclicPeriodize_intCast`,
  `PaperLib.ZMod.psd_cyclicPeriodize_natCast`,
  `PaperLib.ZMod.psd_cyclicPeriodize_intCast_natCast`: sum, PAF, and PSD under cyclic
  periodization.
* `PaperLib.ZMod.abs_cyclicPeriodize_le_of_pmOne`,
  `PaperLib.ZMod.even_cyclicPeriodize_sub_of_pmOne`,
  `PaperLib.ZMod.odd_cyclicPeriodize_of_pmOne`,
  `PaperLib.ZMod.sq_eq_one_or_nine_of_cyclicPeriodize_three`,
  `PaperLib.ZMod.cyclicPeriodize_three_mem_of_pmOne`: compressed binary `±1` alphabet bounds.
* `PaperLib.ZMod.IsComplementaryPAF.cyclicPeriodize`,
  `PaperLib.ZMod.IsLegendrePair.isComplementaryPAF_cyclicPeriodize`,
  `PaperLib.ZMod.IsLegendrePair.paf_cyclicPeriodize_add`,
  `PaperLib.ZMod.IsLegendrePair.paf_cyclicPeriodize_zero_add`,
  `PaperLib.ZMod.IsLegendrePair.sum_sq_cyclicPeriodize_add`,
  `PaperLib.ZMod.IsLegendrePair.psd_cyclicPeriodize_zero_add`,
  `PaperLib.ZMod.IsLegendrePair.psd_cyclicPeriodize_add`,
  `PaperLib.ZMod.IsLegendrePair.eight_mul_three_compression_abs_three_count`,
  `PaperLib.ZMod.IsLegendrePair.two_mul_three_compression_abs_three_count_add_one`,
  `PaperLib.ZMod.IsLegendrePair.three_compression_abs_three_count`,
  `PaperLib.ZMod.IsLegendrePair.three_compression_abs_one_count`: compression of complementary
  sequences and Legendre pairs.
* `PaperLib.ZMod.isLegendrePair_zmodFifteenWitness`,
  `PaperLib.ZMod.cyclicPeriodize_three_zmodFifteenWitnessA`,
  `PaperLib.ZMod.cyclicPeriodize_three_zmodFifteenWitnessB`,
  `PaperLib.ZMod.paf_cyclicPeriodize_three_zmodFifteenWitness_add`,
  `PaperLib.ZMod.psd_cyclicPeriodize_three_zmodFifteenWitness_add`,
  `PaperLib.ZMod.three_compression_abs_three_count_zmodFifteenWitness`: length-`15` witness
  results (alongside an even-factor sharpness example showing `Odd d` is necessary).

## References

* D. Ž. Đoković and I. S. Kotsireas, *Compression of periodic complementary sequences and
  applications*, Des. Codes Cryptogr. **74** (2015), 365–377 (online 2013),
  DOI `10.1007/s10623-013-9862-z`.
* M. J. E. Golay, *Complementary series*, IRE Trans. Inf. Theory **7** (1961), 82–87,
  DOI `10.1109/tit.1961.1057620`.
* R. J. Turyn, *Hadamard matrices, Baumert–Hall units, four-symbol sequences, pulse compression,
  and surface wave encodings*, J. Combin. Theory Ser. A **16** (1974), 313–333,
  DOI `10.1016/0097-3165(74)90056-9`.
* T. Beth, D. Jungnickel, and H. Lenz, *Design Theory*, 2nd ed., Cambridge University Press,
  1999, DOI `10.1017/cbo9780511549533`.
* T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics
  **105**, Cambridge University Press, 2006, DOI `10.1017/cbo9780511755149`.
* Ilias Kotsireas, Christoph Koutschan, Dursun Bulutoglu, David Arquette, Jonathan Turner, et
  al., *Legendre pairs of lengths $\ell\equiv0$ (mod 5)*, arXiv:2111.02105 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace PaperLib.ZMod

open _root_.ZMod

private lemma castHom_stride {N d : ℕ} [NeZero (N / d)] (hd : d ∣ N)
    (s : ZMod (N / d)) (t : Fin d) :
    castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d))
      ((s.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) = s := by
  rw [map_add, map_mul, map_natCast, map_natCast, map_natCast, natCast_self, mul_zero, add_zero,
    natCast_zmod_val]

private lemma mul_val_ne_zero_of_ne_zero {N d : ℕ} [NeZero N] [NeZero (N / d)] (hd : d ∣ N)
    {k : ZMod (N / d)} (hk : k ≠ 0) : (d : ZMod N) * (k.val : ZMod N) ≠ 0 := by
  intro h0
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hd
  have hkval0 : k.val ≠ 0 := by
    intro hv
    exact hk (by rw [← natCast_zmod_val k, hv, Nat.cast_zero])
  have hlt : d * k.val < N := by
    calc
      d * k.val < d * (N / d) := Nat.mul_lt_mul_of_pos_left k.val_lt (Nat.pos_of_ne_zero hd0)
      _ = N := Nat.mul_div_cancel' hd
  have hdvd : N ∣ d * k.val := by
    rw [← natCast_eq_zero_iff, Nat.cast_mul]
    exact h0
  have heq0 : d * k.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  rcases mul_eq_zero.mp heq0 with h | h
  · exact hd0 h
  · exact hkval0 h

/-! ### Sum, PAF, and PSD Laws under Cyclic Periodization -/

section CompressionBasic

variable {N d : ℕ} [NeZero N]

/-- Total-sum conservation under cyclic periodization: summing `cyclicPeriodize hd x m` over
`ZMod (N / d)` equals `∑ n : ZMod N, x n`. -/
theorem sum_cyclicPeriodize [NeZero (N / d)] (hd : d ∣ N) {M : Type*} [AddCommMonoid M]
    (x : ZMod N → M) :
    ∑ m : ZMod (N / d), cyclicPeriodize hd x m = ∑ n : ZMod N, x n := by
  simp_rw [congrFun (cyclicPeriodize_def hd x)]
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) x

/-- Periodic autocorrelation of a cyclic periodization as a fiber sum of the ambient PAF:
`paf (cyclicPeriodize hd x) s` equals the sum of `paf x δ` over all `δ : ZMod N` projecting to
`s : ZMod (N / d)`. -/
theorem paf_cyclicPeriodize [NeZero (N / d)] (hd : d ∣ N) {R : Type*} [CommSemiring R]
    (x : ZMod N → R) (s : ZMod (N / d)) :
    paf (cyclicPeriodize hd x) s =
      ∑ δ ∈ Finset.univ.filter
        (fun δ : ZMod N ↦ castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d)) δ = s), paf x δ := by
  rw [paf_apply]
  simp_rw [congrFun (cyclicPeriodize_def hd x)]
  set π : ZMod N →+* ZMod (N / d) := castHom (Nat.div_dvd_of_dvd hd) (ZMod (N / d))
  have hterm (m : ZMod (N / d)) :
      (∑ i ∈ Finset.univ.filter (fun i : ZMod N ↦ π i = m), x i) *
          (∑ j ∈ Finset.univ.filter (fun j : ZMod N ↦ π j = m + s), x j) =
        ∑ i ∈ Finset.univ.filter (fun i : ZMod N ↦ π i = m),
          x i * ∑ j ∈ Finset.univ.filter (fun j : ZMod N ↦ π j = π i + s), x j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)
    (fun i : ZMod N ↦ x i * ∑ j ∈ Finset.univ.filter (fun j : ZMod N ↦ π j = π i + s), x j)]
  have hshift (i : ZMod N) :
      x i * ∑ j ∈ Finset.univ.filter (fun j : ZMod N ↦ π j = π i + s), x j =
        ∑ δ : ZMod N, if π δ = s then x i * x (i + δ) else 0 := by
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    simp only [Equiv.subRight_apply]
    have hij : (π j = π i + s) ↔ (π (j - i) = s) := by
      rw [map_sub, sub_eq_iff_eq_add, add_comm s (π i)]
    simp only [hij]
    split_ifs
    · rw [add_sub_cancel]
    · rw [mul_zero]
  simp_rw [hshift]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  split_ifs with hδ
  · rw [paf_apply]
  · simp

/-- Periodic autocorrelation commutes with cyclic periodization:
`paf (cyclicPeriodize hd x) s = cyclicPeriodize hd (paf x) s`. -/
theorem paf_cyclicPeriodize_eq [NeZero (N / d)] (hd : d ∣ N) {R : Type*} [CommSemiring R]
    (x : ZMod N → R) (s : ZMod (N / d)) :
    paf (cyclicPeriodize hd x) s = cyclicPeriodize hd (paf x) s := by
  rw [paf_cyclicPeriodize, congrFun (cyclicPeriodize_def hd (paf x)) s]

/-- Explicit stride-sum formula for the periodic autocorrelation of a cyclic periodization:
`paf (cyclicPeriodize hd x) s = ∑ t : Fin d, paf x (s.val + t.val * (N / d))`. -/
theorem paf_cyclicPeriodize_apply [NeZero (N / d)] (hd : d ∣ N) {R : Type*} [CommSemiring R]
    (x : ZMod N → R) (s : ZMod (N / d)) :
    paf (cyclicPeriodize hd x) s =
      ∑ t : Fin d, paf x ((s.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) := by
  rw [paf_cyclicPeriodize_eq, cyclicPeriodize_apply]

/-- Power spectral density decimation along any additive homomorphism `f : M →+ ℂ`:
`psd (fun m ↦ f (cyclicPeriodize hd x m)) k = psd (fun n ↦ f (x n)) (d * k.val)`. -/
theorem psd_cyclicPeriodize_map [NeZero (N / d)] (hd : d ∣ N) {M : Type*} [AddCommMonoid M]
    (f : M →+ ℂ) (x : ZMod N → M) (k : ZMod (N / d)) :
    psd (fun m ↦ f (cyclicPeriodize hd x m)) k =
      psd (fun n ↦ f (x n)) ((d : ZMod N) * (k.val : ZMod N)) := by
  have hmap :
      (fun m ↦ f (cyclicPeriodize hd x m)) = cyclicPeriodize hd (fun n ↦ f (x n)) :=
    funext fun m ↦ (cyclicPeriodize_map hd f x m).symm
  rw [hmap, psd_apply, psd_apply, dft_cyclicPeriodize]

/-- Power spectral density decimation for complex signals:
`psd (cyclicPeriodize hd x) k = psd x (d * k.val)`. -/
theorem psd_cyclicPeriodize_complex [NeZero (N / d)] (hd : d ∣ N) (x : ZMod N → ℂ)
    (k : ZMod (N / d)) :
    psd (cyclicPeriodize hd x) k = psd x ((d : ZMod N) * (k.val : ZMod N)) := by
  rw [psd_apply, psd_apply, dft_cyclicPeriodize]

/-- Power spectral density decimation for real signals:
`psd (fun m ↦ ((cyclicPeriodize hd x m : ℝ) : ℂ)) k = psd (fun n ↦ (x n : ℂ)) (d * k.val)`. -/
theorem psd_cyclicPeriodize [NeZero (N / d)] (hd : d ∣ N) (x : ZMod N → ℝ)
    (k : ZMod (N / d)) :
    psd (fun m ↦ ((cyclicPeriodize hd x m : ℝ) : ℂ)) k =
      psd (fun n ↦ (x n : ℂ)) ((d : ZMod N) * (k.val : ZMod N)) :=
  psd_cyclicPeriodize_map hd Complex.ofRealHom.toAddMonoidHom x k

/-- Power spectral density decimation for integer signals:
`psd (fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℂ)) k = psd (fun n ↦ (x n : ℂ)) (d * k.val)`. -/
theorem psd_cyclicPeriodize_intCast [NeZero (N / d)] (hd : d ∣ N) (x : ZMod N → ℤ)
    (k : ZMod (N / d)) :
    psd (fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℂ)) k =
      psd (fun n ↦ (x n : ℂ)) ((d : ZMod N) * (k.val : ZMod N)) :=
  psd_cyclicPeriodize_map hd (Int.castAddHom ℂ) x k

/-- Natural-number frequency form of `PaperLib.ZMod.psd_cyclicPeriodize` for real signals. -/
theorem psd_cyclicPeriodize_natCast [NeZero (N / d)] (hd : d ∣ N) (x : ZMod N → ℝ) (k : ℕ) :
    psd (fun m ↦ ((cyclicPeriodize hd x m : ℝ) : ℂ)) (k : ZMod (N / d)) =
      psd (fun n ↦ (x n : ℂ)) ((d * k : ℕ) : ZMod N) := by
  have hmap :
      (fun m ↦ ((cyclicPeriodize hd x m : ℝ) : ℂ)) = cyclicPeriodize hd (fun n ↦ (x n : ℂ)) :=
    funext fun m ↦ (cyclicPeriodize_map hd Complex.ofRealHom.toAddMonoidHom x m).symm
  rw [hmap, psd_apply, psd_apply, dft_cyclicPeriodize_natCast]

/-- Natural-number frequency form of `PaperLib.ZMod.psd_cyclicPeriodize_intCast` for integer
signals. -/
theorem psd_cyclicPeriodize_intCast_natCast [NeZero (N / d)] (hd : d ∣ N) (x : ZMod N → ℤ)
    (k : ℕ) :
    psd (fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℂ)) (k : ZMod (N / d)) =
      psd (fun n ↦ (x n : ℂ)) ((d * k : ℕ) : ZMod N) := by
  have hmap :
      (fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℂ)) = cyclicPeriodize hd (fun n ↦ (x n : ℂ)) :=
    funext fun m ↦ (cyclicPeriodize_map hd (Int.castAddHom ℂ) x m).symm
  rw [hmap, psd_apply, psd_apply, dft_cyclicPeriodize_natCast]

end CompressionBasic

/-! ### Alphabet Bounds for Compressed Binary `±1` Sequences -/

section AlphabetBounds

variable {N d : ℕ} [NeZero N]

/-- Entries of the `d`-compression of any `±1` sequence `x : ZMod N → ℤ` have absolute value at
most `d`. -/
theorem abs_cyclicPeriodize_le_of_pmOne (hd : d ∣ N) {x : ZMod N → ℤ}
    (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) (m : ZMod (N / d)) :
    |cyclicPeriodize hd x m| ≤ (d : ℤ) := by
  rw [cyclicPeriodize_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have habs (t : Fin d) :
      |x ((m.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N))| = 1 := by
    rcases hx ((m.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) with hi | hi <;>
      simp [hi]
  simp [habs]

/-- Every entry of the `d`-compression of a `±1` sequence `x : ZMod N → ℤ` has the same parity
as `d`: `Even (cyclicPeriodize hd x m - (d : ℤ))`. -/
theorem even_cyclicPeriodize_sub_of_pmOne (hd : d ∣ N) {x : ZMod N → ℤ}
    (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) (m : ZMod (N / d)) :
    Even (cyclicPeriodize hd x m - (d : ℤ)) := by
  rw [Int.even_iff, Int.emod_eq_zero_of_dvd]
  rw [cyclicPeriodize_apply]
  have hd_sum : (d : ℤ) = ∑ _t : Fin d, (1 : ℤ) := by simp
  rw [hd_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun t _ ↦ ?_
  rcases hx ((m.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) with hi | hi <;>
    simp [hi]

/-- When `d` is odd, every entry of the `d`-compression of a `±1` sequence `x : ZMod N → ℤ` is
odd. -/
theorem odd_cyclicPeriodize_of_pmOne (hd : d ∣ N) {x : ZMod N → ℤ}
    (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) (m : ZMod (N / d)) (hd_odd : Odd d) :
    Odd (cyclicPeriodize hd x m) := by
  have hev := even_cyclicPeriodize_sub_of_pmOne hd hx m
  have hodd_d : Odd (d : ℤ) := by
    obtain ⟨k, hk⟩ := hd_odd
    exact ⟨k, by omega⟩
  simpa [sub_add_cancel] using hev.add_odd hodd_d

/-- When `d = 3`, every entry of the `3`-compression of a `±1` sequence `x : ZMod N → ℤ` belongs
to `{-3, -1, 1, 3}`. -/
theorem cyclicPeriodize_three_mem_of_pmOne (hd : 3 ∣ N) {x : ZMod N → ℤ}
    (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) (m : ZMod (N / 3)) :
    cyclicPeriodize hd x m ∈ ({-3, -1, 1, 3} : Set ℤ) := by
  set c : ℤ := cyclicPeriodize hd x m
  have habs : |c| ≤ (3 : ℤ) := abs_cyclicPeriodize_le_of_pmOne hd hx m
  have habs' : -3 ≤ c ∧ c ≤ 3 := abs_le.mp habs
  obtain ⟨k, hk⟩ := odd_cyclicPeriodize_of_pmOne hd hx m (by decide)
  have hcases : c = -3 ∨ c = -1 ∨ c = 1 ∨ c = 3 := by omega
  rcases hcases with h | h | h | h <;> (rw [h]; simp)

/-- When `d = 3`, every entry `c` of the `3`-compression of a `±1` sequence `x : ZMod N → ℤ`
satisfies `c ^ 2 = 1 ∨ c ^ 2 = 9`. -/
theorem sq_eq_one_or_nine_of_cyclicPeriodize_three (hd : 3 ∣ N) {x : ZMod N → ℤ}
    (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) (m : ZMod (N / 3)) :
    cyclicPeriodize hd x m ^ 2 = 1 ∨ cyclicPeriodize hd x m ^ 2 = 9 := by
  have hmem := cyclicPeriodize_three_mem_of_pmOne hd hx m
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h
  · rw [h]; right; norm_num
  · rw [h]; left; norm_num
  · rw [h]; left; norm_num
  · rw [h]; right; norm_num

end AlphabetBounds

/-! ### Compression of Complementary Sequences and Legendre Pairs -/

section ComplementaryCompression

variable {N : ℕ} [NeZero N]

/-- Cyclic periodization preserves complementary periodic autocorrelation, scaling the constant
off-zero PAF sum `c` by the compression factor `d`. -/
theorem IsComplementaryPAF.cyclicPeriodize {R : Type*} [CommRing R] {A B : ZMod N → R} {c : R}
    (h : IsComplementaryPAF A B c) {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) :
    IsComplementaryPAF (cyclicPeriodize hd A) (cyclicPeriodize hd B) ((d : R) * c) := by
  rw [isComplementaryPAF_iff] at h ⊢
  intro s hs
  rw [paf_cyclicPeriodize_apply, paf_cyclicPeriodize_apply, ← Finset.sum_add_distrib]
  have hterm (t : Fin d) :
      paf A ((s.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) +
          paf B ((s.val : ZMod N) + (t.val : ZMod N) * ((N / d : ℕ) : ZMod N)) = c := by
    apply h
    intro h0
    have hcast := castHom_stride hd s t
    rw [h0, map_zero] at hcast
    exact hs hcast.symm
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- The `d`-compression of a Legendre pair has complementary periodic autocorrelation with constant
off-zero sum `-2 * (d : ℤ)`. -/
theorem IsLegendrePair.isComplementaryPAF_cyclicPeriodize {A B : ZMod N → ℤ}
    (h : IsLegendrePair A B) {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) :
    IsComplementaryPAF (cyclicPeriodize hd A) (cyclicPeriodize hd B) (-2 * (d : ℤ)) := by
  rw [isLegendrePair_iff] at h
  have hcomp := h.2.2.cyclicPeriodize hd
  rwa [mul_comm (d : ℤ) (-2)] at hcomp

/-- At every nonzero lag `s ≠ 0` in `ZMod (N / d)`, the PAF sum of the `d`-compression of a
Legendre pair equals `-2 * (d : ℤ)`. -/
theorem IsLegendrePair.paf_cyclicPeriodize_add {A B : ZMod N → ℤ} (h : IsLegendrePair A B)
    {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) {s : ZMod (N / d)} (hs : s ≠ 0) :
    paf (cyclicPeriodize hd A) s + paf (cyclicPeriodize hd B) s = -2 * (d : ℤ) := by
  have hc := h.isComplementaryPAF_cyclicPeriodize hd
  rw [isComplementaryPAF_iff] at hc
  exact hc s hs

/-- At lag `0`, the PAF sum of the `d`-compression of a Legendre pair of length `N` equals
`2 * (N : ℤ) - 2 * (d : ℤ) + 2`. -/
theorem IsLegendrePair.paf_cyclicPeriodize_zero_add {A B : ZMod N → ℤ} (h : IsLegendrePair A B)
    {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) :
    paf (cyclicPeriodize hd A) 0 + paf (cyclicPeriodize hd B) 0 =
      2 * (N : ℤ) - 2 * (d : ℤ) + 2 := by
  have htot :
      ∑ s : ZMod (N / d), (paf (cyclicPeriodize hd A) s + paf (cyclicPeriodize hd B) s) = 2 := by
    rw [Finset.sum_add_distrib, sum_paf, sum_paf, sum_cyclicPeriodize, sum_cyclicPeriodize]
    exact h.sum_sq_add_sum_sq
  rw [← Finset.add_sum_erase Finset.univ
    (fun s : ZMod (N / d) ↦ paf (cyclicPeriodize hd A) s + paf (cyclicPeriodize hd B) s)
    (Finset.mem_univ (0 : ZMod (N / d)))] at htot
  have hoff :
      ∑ s ∈ Finset.univ.erase (0 : ZMod (N / d)),
          (paf (cyclicPeriodize hd A) s + paf (cyclicPeriodize hd B) s) =
        -2 * (N : ℤ) + 2 * (d : ℤ) := by
    have hconst :
        ∑ s ∈ Finset.univ.erase (0 : ZMod (N / d)),
            (paf (cyclicPeriodize hd A) s + paf (cyclicPeriodize hd B) s) =
          ∑ _s ∈ Finset.univ.erase (0 : ZMod (N / d)), (-2 * (d : ℤ)) :=
      Finset.sum_congr rfl fun s hs ↦
        h.paf_cyclicPeriodize_add hd (Finset.ne_of_mem_erase hs)
    rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod (N / d))),
      Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_sub NeZero.one_le, Nat.cast_one]
    have hNd : ((N / d : ℕ) : ℤ) * (d : ℤ) = (N : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    linear_combination -2 * hNd
  linarith

/-- Total sum of squares of the `d`-compression of a Legendre pair of length `N`:
`∑ m, (cyclicPeriodize hd A m ^ 2 + cyclicPeriodize hd B m ^ 2) = 2 * N - 2 * d + 2`. -/
theorem IsLegendrePair.sum_sq_cyclicPeriodize_add {A B : ZMod N → ℤ} (h : IsLegendrePair A B)
    {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) :
    ∑ m : ZMod (N / d), (cyclicPeriodize hd A m ^ 2 + cyclicPeriodize hd B m ^ 2) =
      2 * (N : ℤ) - 2 * (d : ℤ) + 2 := by
  rw [Finset.sum_add_distrib, ← paf_zero, ← paf_zero]
  exact h.paf_cyclicPeriodize_zero_add hd

/-- At frequency `0`, the sum of the PSDs of the `d`-compression of a Legendre pair equals `2`. -/
theorem IsLegendrePair.psd_cyclicPeriodize_zero_add {A B : ZMod N → ℤ} (h : IsLegendrePair A B)
    {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) :
    psd (fun m ↦ ((cyclicPeriodize hd A m : ℤ) : ℂ)) 0 +
      psd (fun m ↦ ((cyclicPeriodize hd B m : ℤ) : ℂ)) 0 = 2 := by
  rw [psd_cyclicPeriodize_intCast, psd_cyclicPeriodize_intCast, val_zero, Nat.cast_zero, mul_zero]
  exact h.psd_zero_add_psd_zero

/-- At every nonzero frequency `k ≠ 0` in `ZMod (N / d)`, the sum of the PSDs of the
`d`-compression of a Legendre pair of length `N` equals `2 * (N : ℝ) + 2`. -/
theorem IsLegendrePair.psd_cyclicPeriodize_add {A B : ZMod N → ℤ} (h : IsLegendrePair A B)
    {d : ℕ} [NeZero (N / d)] (hd : d ∣ N) {k : ZMod (N / d)} (hk : k ≠ 0) :
    psd (fun m ↦ ((cyclicPeriodize hd A m : ℤ) : ℂ)) k +
      psd (fun m ↦ ((cyclicPeriodize hd B m : ℤ) : ℂ)) k = 2 * (N : ℝ) + 2 := by
  rw [psd_cyclicPeriodize_intCast, psd_cyclicPeriodize_intCast]
  exact h.psd_add_psd (mul_val_ne_zero_of_ne_zero hd hk)

private lemma sum_sq_cyclicPeriodize_three [NeZero (N / 3)] (hd : 3 ∣ N)
    {x : ZMod N → ℤ} (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) :
    ∑ m : ZMod (N / 3), cyclicPeriodize hd x m ^ 2 =
      ((N / 3 : ℕ) : ℤ) +
        8 * ((Finset.univ.filter
          (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd x m| = 3)).card : ℤ) := by
  have hterm (m : ZMod (N / 3)) :
      cyclicPeriodize hd x m ^ 2 =
        (1 : ℤ) + if |cyclicPeriodize hd x m| = 3 then 8 else 0 := by
    have hmem := cyclicPeriodize_three_mem_of_pmOne hd hx m
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with hmem | hmem | hmem | hmem <;> (rw [hmem]; norm_num)
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, mul_one, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- In the `3`-compression of a Legendre pair `(A, B)` of length `N` (`3 ∣ N`), the numbers `cA`
and `cB` of entries of absolute value `3` in the compressed sequences satisfy
`8 * (cA + cB) + 2 * (N / 3) = 2 * N - 4`. -/
theorem IsLegendrePair.eight_mul_three_compression_abs_three_count {A B : ZMod N → ℤ}
    (h : IsLegendrePair A B) [NeZero (N / 3)] (hd : 3 ∣ N) :
    8 * ((Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd A m| = 3)).card +
        (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd B m| = 3)).card) +
      2 * (N / 3) = 2 * N - 4 := by
  have htot := h.sum_sq_cyclicPeriodize_add hd
  rw [isLegendrePair_iff] at h
  have hsqA := sum_sq_cyclicPeriodize_three hd h.1
  have hsqB := sum_sq_cyclicPeriodize_three hd h.2.1
  rw [Finset.sum_add_distrib, hsqA, hsqB] at htot
  have hle : 4 ≤ 2 * N := by
    have : 3 ≤ N := Nat.le_of_dvd (NeZero.pos N) hd
    omega
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]
  norm_num at htot ⊢
  linarith

/-- In the `3`-compression of a Legendre pair `(A, B)` of length `N` (`3 ∣ N`), the numbers `cA`
and `cB` of entries of absolute value `3` satisfy `2 * (cA + cB) + 1 = N / 3`. -/
theorem IsLegendrePair.two_mul_three_compression_abs_three_count_add_one {A B : ZMod N → ℤ}
    (h : IsLegendrePair A B) [NeZero (N / 3)] (hd : 3 ∣ N) :
    2 * ((Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd A m| = 3)).card +
        (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd B m| = 3)).card) + 1 =
      N / 3 := by
  have := h.eight_mul_three_compression_abs_three_count hd
  have : 3 * (N / 3) = N := Nat.mul_div_cancel' hd
  have : 1 ≤ N / 3 := NeZero.one_le
  omega

/-- In the `3`-compression of a Legendre pair `(A, B)` of length `N` (`3 ∣ N`), the total number
of entries of absolute value `3` across both compressed sequences equals `(N / 3 - 1) / 2`. -/
theorem IsLegendrePair.three_compression_abs_three_count {A B : ZMod N → ℤ}
    (h : IsLegendrePair A B) [NeZero (N / 3)] (hd : 3 ∣ N) :
    (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd A m| = 3)).card +
      (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd B m| = 3)).card =
      (N / 3 - 1) / 2 := by
  have h2 := h.two_mul_three_compression_abs_three_count_add_one hd
  omega

/-- In the `3`-compression of a Legendre pair `(A, B)` of length `N` (`3 ∣ N`), the numbers `uA`
and `uB` of entries of absolute value `1` satisfy `2 * (uA + uB) = 3 * (N / 3) + 1`. -/
theorem IsLegendrePair.three_compression_abs_one_count {A B : ZMod N → ℤ}
    (h : IsLegendrePair A B) [NeZero (N / 3)] (hd : 3 ∣ N) :
    2 * ((Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd A m| = 1)).card +
        (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd B m| = 1)).card) =
      3 * (N / 3) + 1 := by
  have hpart (x : ZMod N → ℤ) (hx : ∀ n : ZMod N, x n = 1 ∨ x n = -1) :
      (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd x m| = 1)).card +
        (Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd x m| = 3)).card =
        N / 3 := by
    have heq :
        Finset.univ.filter (fun m : ZMod (N / 3) ↦ |cyclicPeriodize hd x m| = 1) =
          Finset.univ.filter (fun m : ZMod (N / 3) ↦ ¬ |cyclicPeriodize hd x m| = 3) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmem := cyclicPeriodize_three_mem_of_pmOne hd hx m
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with hmem | hmem | hmem | hmem <;> (rw [hmem]; norm_num)
    rw [heq, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  have h3 := h.two_mul_three_compression_abs_three_count_add_one hd
  rw [isLegendrePair_iff] at h
  have hpA := hpart A h.1
  have hpB := hpart B h.2.1
  omega

end ComplementaryCompression

/-! ### Concrete Compression Witnesses and Sharpness -/

section CompressionWitnesses

/-- First sequence of a balanced length-`15` Legendre pair witness on `ZMod 15` (`-1` at
`{0, 1, 2, 3, 5, 8, 11}`). -/
def zmodFifteenWitnessA (i : ZMod 15) : ℤ :=
  if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 8 ∨ i = 11 then -1 else 1

/-- Definitional formula for `PaperLib.ZMod.zmodFifteenWitnessA`. -/
theorem zmodFifteenWitnessA_def :
    zmodFifteenWitnessA = fun i : ZMod 15 ↦
      if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 8 ∨ i = 11 then (-1 : ℤ) else 1 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.zmodFifteenWitnessA`. -/
@[grind =]
theorem zmodFifteenWitnessA_apply (i : ZMod 15) :
    zmodFifteenWitnessA i =
      if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 8 ∨ i = 11 then -1 else 1 := by
  rfl

/-- Second sequence of a balanced length-`15` Legendre pair witness on `ZMod 15` (`-1` at
`{0, 1, 2, 4, 5, 9, 11}`). -/
def zmodFifteenWitnessB (i : ZMod 15) : ℤ :=
  if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 11 then -1 else 1

/-- Definitional formula for `PaperLib.ZMod.zmodFifteenWitnessB`. -/
theorem zmodFifteenWitnessB_def :
    zmodFifteenWitnessB = fun i : ZMod 15 ↦
      if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 11 then (-1 : ℤ) else 1 := by
  rfl

/-- Pointwise evaluation formula for `PaperLib.ZMod.zmodFifteenWitnessB`. -/
@[grind =]
theorem zmodFifteenWitnessB_apply (i : ZMod 15) :
    zmodFifteenWitnessB i =
      if i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ i = 11 then -1 else 1 := by
  rfl

/-- `(PaperLib.ZMod.zmodFifteenWitnessA, PaperLib.ZMod.zmodFifteenWitnessB)` is a Legendre pair on
`ZMod 15`. -/
theorem isLegendrePair_zmodFifteenWitness :
    IsLegendrePair zmodFifteenWitnessA zmodFifteenWitnessB := by
  rw [isLegendrePair_iff, isComplementaryPAF_iff]
  simp only [paf_apply, zmodFifteenWitnessA_apply, zmodFifteenWitnessB_apply]
  decide

/-- The first length-`15` Legendre witness sequence has entry sum `1`. -/
theorem sum_zmodFifteenWitnessA : ∑ i : ZMod 15, zmodFifteenWitnessA i = 1 := by
  simp only [zmodFifteenWitnessA_apply]
  decide

/-- The second length-`15` Legendre witness sequence has entry sum `1`. -/
theorem sum_zmodFifteenWitnessB : ∑ i : ZMod 15, zmodFifteenWitnessB i = 1 := by
  simp only [zmodFifteenWitnessB_apply]
  decide

/-- Explicit entries `[-1, -1, 1, -1, 3]` of the `3`-compression of
`PaperLib.ZMod.zmodFifteenWitnessA` on `ZMod 5`. -/
theorem cyclicPeriodize_three_zmodFifteenWitnessA (hd : 3 ∣ 15) :
    cyclicPeriodize hd zmodFifteenWitnessA 0 = -1 ∧
      cyclicPeriodize hd zmodFifteenWitnessA 1 = -1 ∧
      cyclicPeriodize hd zmodFifteenWitnessA 2 = 1 ∧
      cyclicPeriodize hd zmodFifteenWitnessA 3 = -1 ∧
      cyclicPeriodize hd zmodFifteenWitnessA 4 = 3 := by
  simp only [cyclicPeriodize_apply, zmodFifteenWitnessA_apply]
  decide

/-- Explicit entries `[-1, -1, 1, 3, -1]` of the `3`-compression of
`PaperLib.ZMod.zmodFifteenWitnessB` on `ZMod 5`. -/
theorem cyclicPeriodize_three_zmodFifteenWitnessB (hd : 3 ∣ 15) :
    cyclicPeriodize hd zmodFifteenWitnessB 0 = -1 ∧
      cyclicPeriodize hd zmodFifteenWitnessB 1 = -1 ∧
      cyclicPeriodize hd zmodFifteenWitnessB 2 = 1 ∧
      cyclicPeriodize hd zmodFifteenWitnessB 3 = 3 ∧
      cyclicPeriodize hd zmodFifteenWitnessB 4 = -1 := by
  simp only [cyclicPeriodize_apply, zmodFifteenWitnessB_apply]
  decide

/-- At every nonzero lag `s ≠ 0` in `ZMod 5`, the PAF sum of the `3`-compressed length-`15`
witness equals `-6`. -/
theorem paf_cyclicPeriodize_three_zmodFifteenWitness_add (hd : 3 ∣ 15) {s : ZMod 5} (hs : s ≠ 0) :
    paf (cyclicPeriodize hd zmodFifteenWitnessA : ZMod 5 → ℤ) s +
      paf (cyclicPeriodize hd zmodFifteenWitnessB : ZMod 5 → ℤ) s = -6 := by
  have : NeZero (15 / 3) := inferInstanceAs (NeZero 5)
  simpa using isLegendrePair_zmodFifteenWitness.paf_cyclicPeriodize_add hd hs

/-- At lag `0`, the PAF sum of the `3`-compressed length-`15` witness equals `26`. -/
theorem paf_cyclicPeriodize_three_zmodFifteenWitness_zero (hd : 3 ∣ 15) :
    paf (cyclicPeriodize hd zmodFifteenWitnessA : ZMod 5 → ℤ) 0 +
      paf (cyclicPeriodize hd zmodFifteenWitnessB : ZMod 5 → ℤ) 0 = 26 := by
  have : NeZero (15 / 3) := inferInstanceAs (NeZero 5)
  simpa using isLegendrePair_zmodFifteenWitness.paf_cyclicPeriodize_zero_add hd

/-- At frequency `0`, the PSD sum of the `3`-compressed length-`15` witness equals `2`. -/
theorem psd_cyclicPeriodize_three_zmodFifteenWitness_zero (hd : 3 ∣ 15) :
    psd (fun m : ZMod 5 ↦
        (((cyclicPeriodize hd zmodFifteenWitnessA : ZMod 5 → ℤ) m : ℤ) : ℂ)) 0 +
      psd (fun m : ZMod 5 ↦
        (((cyclicPeriodize hd zmodFifteenWitnessB : ZMod 5 → ℤ) m : ℤ) : ℂ)) 0 = 2 := by
  have : NeZero (15 / 3) := inferInstanceAs (NeZero 5)
  exact isLegendrePair_zmodFifteenWitness.psd_cyclicPeriodize_zero_add hd

/-- At every nonzero frequency `k ≠ 0` in `ZMod 5`, the PSD sum of the `3`-compressed
length-`15` witness equals `32`. -/
theorem psd_cyclicPeriodize_three_zmodFifteenWitness_add (hd : 3 ∣ 15) {k : ZMod 5} (hk : k ≠ 0) :
    psd (fun m : ZMod 5 ↦
        (((cyclicPeriodize hd zmodFifteenWitnessA : ZMod 5 → ℤ) m : ℤ) : ℂ)) k +
      psd (fun m : ZMod 5 ↦
        (((cyclicPeriodize hd zmodFifteenWitnessB : ZMod 5 → ℤ) m : ℤ) : ℂ)) k = 32 := by
  have : NeZero (15 / 3) := inferInstanceAs (NeZero 5)
  rw [isLegendrePair_zmodFifteenWitness.psd_cyclicPeriodize_add hd hk]
  norm_num

/-- The `3`-compressed length-`15` witness has exactly `2` total entries of absolute value `3`
across the two compressed sequences (`1` in each). -/
theorem three_compression_abs_three_count_zmodFifteenWitness (hd : 3 ∣ 15) :
    (Finset.univ.filter (fun m : ZMod 5 ↦
        |(cyclicPeriodize hd zmodFifteenWitnessA : ZMod 5 → ℤ) m| = 3)).card +
      (Finset.univ.filter (fun m : ZMod 5 ↦
        |(cyclicPeriodize hd zmodFifteenWitnessB : ZMod 5 → ℤ) m| = 3)).card = 2 := by
  have : NeZero (15 / 3) := inferInstanceAs (NeZero 5)
  simpa using isLegendrePair_zmodFifteenWitness.three_compression_abs_three_count hd

/- Sharpness of the `Odd d` hypothesis in `PaperLib.ZMod.odd_cyclicPeriodize_of_pmOne`: for
`N = 4` and `d = 2`, the `±1` sequence `[1, 1, -1, -1]` has `2`-compression entry `0` at
`0 : ZMod 2`, which is even rather than odd. -/
example (hd : 2 ∣ 4) :
    let x : ZMod 4 → ℤ := fun i ↦ if i = 0 ∨ i = 1 then 1 else -1
    (∀ n : ZMod 4, x n = 1 ∨ x n = -1) ∧ ¬ Odd (cyclicPeriodize hd x 0) := by
  intro x
  refine ⟨fun n ↦ ?_, ?_⟩
  · by_cases h : n = 0 ∨ n = 1 <;> simp [x, h]
  · simp only [cyclicPeriodize_apply, x]
    have h0 :
        ∑ t : Fin 2,
            (if ((0 : ZMod (4 / 2)).val : ZMod 4) + (t.val : ZMod 4) * ((4 / 2 : ℕ) : ZMod 4) = 0 ∨
                ((0 : ZMod (4 / 2)).val : ZMod 4) +
                  (t.val : ZMod 4) * ((4 / 2 : ℕ) : ZMod 4) = 1
              then (1 : ℤ) else -1) = 0 := by
      decide
    rw [h0]
    decide

end CompressionWitnesses

end PaperLib.ZMod

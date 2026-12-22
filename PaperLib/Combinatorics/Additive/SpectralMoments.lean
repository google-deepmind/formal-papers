module

public import PaperLib.Combinatorics.Additive.BohrConvolution

import Mathlib.Data.Nat.Choose.Basic

/-!
# Spectral Moment Unbalancing and Dependent Random Choice Sifting

This module formalizes two foundational lemmas of Bloom and Sisask (2023) on finite additive
abelian groups `G`:

1. **Spectral nonnegativity of pointwise products and moments**:
   - `AddChar.isSpectrallyNonneg_mul` and `AddChar.isSpectrallyNonneg_pow`: pointwise products
     and positive integer powers of spectrally nonnegative functions are spectrally nonnegative.
   - `AddChar.expectInner_nonneg_of_isSpectrallyNonneg` and
     `AddChar.expect_mul_pow_nonneg_of_isSpectrallyNonneg`: expectation inner products and
     weighted moments $\mathbb{E}_{x \in G}[\nu(x) f(x)^k]$ of spectrally nonnegative functions
     are nonnegative for all integers $k \ge 1$.
2. **Upward $L^p(\nu)$ unbalancing** (Bloom–Sisask 2023, Lemma 7,
   `AddChar.exists_expectLpNormWeighted_add_one_ge`): for every $\varepsilon \in (0, 1)$, there
   exists $C_\varepsilon \ge 1$ such that if $\nu$ is a spectrally nonnegative probability
   distribution, $f$ is spectrally nonnegative, and $\|f\|_{p(\nu)} \ge \varepsilon$ for some
   $p \ge 1$, then $\|f + 1\|_{p'(\nu)} \ge 1 + \varepsilon / 2$ for some integer
   $1 \le p' \le C_\varepsilon p$.
3. **Dependent random choice sifting** (Bloom–Sisask 2023, Lemma 8,
   `AddChar.exists_sifted_subsets`): for all $\varepsilon, \delta \in (0, 1)$, there exists
   $C_{\varepsilon, \delta} \ge 1$ such that for nonempty $B_1, B_2 \subseteq G$ with
   $\nu = \mu_{B_1} \circ \mu_{B_2}$ and any $A \subseteq G$ with
   $L := \|\mu_A \circ \mu_A\|_{p(\nu)} > 0$, there exist nonempty $M_1 \subseteq B_1$ and
   $M_2 \subseteq B_2$ such that $\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \delta$
   on $S = \{x \in G : (\mu_A \circ \mu_A)(x) > (1 - \varepsilon) L\}$ and
   $\min(|M_1| / |B_1|, |M_2| / |B_2|) \ge
     (\mathbb{E}[1_A] \cdot \min(1, L))^{(C_{\varepsilon, \delta} + 2) p}$.

## Main declarations

- `AddChar.isSpectrallyNonneg_mul`
- `AddChar.isSpectrallyNonneg_pow`
- `AddChar.expectInner_nonneg_of_isSpectrallyNonneg`
- `AddChar.expect_mul_pow_nonneg_of_isSpectrallyNonneg`
- `AddChar.exists_expectLpNormWeighted_add_one_ge`
- `AddChar.exists_sifted_subsets`

## References

* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped BigOperators

namespace AddChar

/-! ### Spectral Nonnegativity Algebra -/

section SpectralNonneg

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Pointwise products of spectrally nonnegative functions are spectrally nonnegative. -/
theorem isSpectrallyNonneg_mul {f g : G → ℝ}
    (hf : IsSpectrallyNonneg f) (hg : IsSpectrallyNonneg g) :
    IsSpectrallyNonneg (fun x ↦ f x * g x) := by
  rw [isSpectrallyNonneg_def]
  intro χ
  choose r₁ hr₁_nn hr₁_eq using fun ψ ↦ (isSpectrallyNonneg_def f).mp hf ψ
  choose r₂ hr₂_nn hr₂_eq using fun ψ ↦ (isSpectrallyNonneg_def g).mp hg (χ - ψ)
  refine ⟨∑ ψ : AddChar G ℂ, r₁ ψ * r₂ ψ,
    Finset.sum_nonneg fun ψ _ ↦ mul_nonneg (hr₁_nn ψ) (hr₂_nn ψ), ?_⟩
  have hfn : (fun x : G ↦ ((f x * g x : ℝ) : ℂ)) =
      (fun x : G ↦ (f x : ℂ)) * (fun x : G ↦ (g x : ℂ)) := by
    ext x
    simp
  rw [hfn, fourierTransform_mul]
  push_cast
  exact Finset.sum_congr rfl fun ψ _ ↦ by rw [hr₁_eq ψ, hr₂_eq ψ]

/-- Positive integer powers of spectrally nonnegative functions are spectrally nonnegative. -/
theorem isSpectrallyNonneg_pow {f : G → ℝ} (hf : IsSpectrallyNonneg f) :
    ∀ {k : ℕ}, 1 ≤ k → IsSpectrallyNonneg (fun x ↦ f x ^ k)
  | 0, hk => by omega
  | 1, _ => by simpa using hf
  | k + 2, _ => by
      have hpow : (fun x ↦ f x ^ (k + 2)) = fun x ↦ f x * f x ^ (k + 1) := by
        ext x
        rw [pow_succ']
      rw [hpow]
      exact isSpectrallyNonneg_mul hf (isSpectrallyNonneg_pow hf (by omega))

/-- The expectation inner product of two spectrally nonnegative functions is nonnegative. -/
theorem expectInner_nonneg_of_isSpectrallyNonneg {f g : G → ℝ}
    (hf : IsSpectrallyNonneg f) (hg : IsSpectrallyNonneg g) :
    0 ≤ expectInner f g := by
  obtain ⟨r, hr0, hreq⟩ := (isSpectrallyNonneg_def _).mp (isSpectrallyNonneg_mul hf hg) 0
  rw [fourierTransform_zero_char] at hreq
  have hcast : ((expectInner f g : ℝ) : ℂ) = (r : ℂ) := by
    simpa [expectInner_def] using hreq
  exact Complex.ofReal_injective hcast ▸ hr0

/-- All positive integer moments $\mathbb{E}_{x \in G}[\nu(x) f(x)^k]$ of a spectrally
nonnegative function `f` under a spectrally nonnegative weight `ν` are nonnegative. -/
theorem expect_mul_pow_nonneg_of_isSpectrallyNonneg {ν f : G → ℝ}
    (hν : IsSpectrallyNonneg ν) (hf : IsSpectrallyNonneg f) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ 𝔼 x : G, ν x * f x ^ k := by
  simpa [expectInner_def] using
    expectInner_nonneg_of_isSpectrallyNonneg hν (isSpectrallyNonneg_pow hf hk)

end SpectralNonneg

/-! ### Upward $L^p(\nu)$ Unbalancing (Bloom–Sisask, Lemma 7) -/

private lemma lower_tail_choose_pow_le (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ a : ℕ, a ≤ n → 4 * (a : ℝ) ≤ ((n : ℝ) - (a : ℝ)) * ε →
      ∑ k ∈ Finset.range a, (Nat.choose n k : ℝ) * ε ^ k ≤
        (1 / 3 : ℝ) * ((Nat.choose n a : ℝ) * ε ^ a)
  | 0, _, _ => by simp
  | a + 1, han, hdom => by
      have ha_le : a ≤ n := by omega
      have hdom_a : 4 * (a : ℝ) ≤ ((n : ℝ) - (a : ℝ)) * ε := by
        have hstep : 4 * (a : ℝ) ≤ 4 * ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
        have hsub : ((n : ℝ) - ((a + 1 : ℕ) : ℝ)) * ε ≤ ((n : ℝ) - (a : ℝ)) * ε := by
          push_cast
          nlinarith
        exact hstep.trans (hdom.trans hsub)
      have ih := lower_tail_choose_pow_le n hε a ha_le hdom_a
      have hrec : ((a + 1 : ℕ) : ℝ) * (Nat.choose n (a + 1) : ℝ) =
          ((n - a : ℕ) : ℝ) * (Nat.choose n a : ℝ) := by
        have hnat : (a + 1) * Nat.choose n (a + 1) = (n - a) * Nat.choose n a := by
          linarith [Nat.choose_succ_right_eq n a]
        exact_mod_cast hnat
      have hsub_cast : ((n - a : ℕ) : ℝ) = (n : ℝ) - (a : ℝ) := Nat.cast_sub ha_le
      have hstep_dom : 4 * ((a + 1 : ℕ) : ℝ) ≤ ((n - a : ℕ) : ℝ) * ε := by
        rw [hsub_cast]
        have hsub : ((n : ℝ) - ((a + 1 : ℕ) : ℝ)) * ε ≤ ((n : ℝ) - (a : ℝ)) * ε := by
          push_cast
          nlinarith
        exact hdom.trans hsub
      have hterm_nn : 0 ≤ (Nat.choose n a : ℝ) * ε ^ a := by positivity
      have hmul : 4 * (((a + 1 : ℕ) : ℝ) * ((Nat.choose n a : ℝ) * ε ^ a)) ≤
          ((a + 1 : ℕ) : ℝ) * ((Nat.choose n (a + 1) : ℝ) * ε ^ (a + 1)) := by
        calc
          4 * (((a + 1 : ℕ) : ℝ) * ((Nat.choose n a : ℝ) * ε ^ a))
            = (4 * ((a + 1 : ℕ) : ℝ)) * ((Nat.choose n a : ℝ) * ε ^ a) := by ring
          _ ≤ (((n - a : ℕ) : ℝ) * ε) * ((Nat.choose n a : ℝ) * ε ^ a) :=
              mul_le_mul_of_nonneg_right hstep_dom hterm_nn
          _ = (((n - a : ℕ) : ℝ) * (Nat.choose n a : ℝ)) * (ε ^ a * ε) := by ring
          _ = ((a + 1 : ℕ) : ℝ) * ((Nat.choose n (a + 1) : ℝ) * ε ^ (a + 1)) := by
              rw [← hrec, ← pow_succ]
              ring
      have hapos : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
      have hnext : 4 * ((Nat.choose n a : ℝ) * ε ^ a) ≤
          (Nat.choose n (a + 1) : ℝ) * ε ^ (a + 1) :=
        le_of_mul_le_mul_left (by linarith) hapos
      rw [Finset.sum_range_succ]
      linarith

private lemma half_add_pow_even_le_sum_even (ε : ℝ) (m : ℕ) :
    (1 + ε) ^ (2 * m) / 2 ≤
      ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) := by
  have h1 : (1 + ε) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ) * ε ^ k := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have h2 : (1 - ε) ^ (2 * m) =
      ∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ) * (-ε) ^ k := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hsum : (1 + ε) ^ (2 * m) + (1 - ε) ^ (2 * m) =
      2 * ∑ j ∈ Finset.range (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) := by
    rw [h1, h2, ← Finset.sum_add_distrib]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.range (2 * m + 1)) Even
      (fun k ↦ (Nat.choose (2 * m) k : ℝ) * ε ^ k +
        (Nat.choose (2 * m) k : ℝ) * (-ε) ^ k)).symm
    rw [hsplit]
    have hodd : ∑ k ∈ (Finset.range (2 * m + 1)).filter (fun k ↦ ¬ Even k),
        ((Nat.choose (2 * m) k : ℝ) * ε ^ k + (Nat.choose (2 * m) k : ℝ) * (-ε) ^ k) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hodd_k : Odd k := Nat.not_even_iff_odd.mp (Finset.mem_filter.mp hk).2
      rw [hodd_k.neg_pow]
      ring
    rw [hodd, add_zero, Finset.mul_sum]
    refine Finset.sum_nbij' (fun k ↦ k / 2) (fun j ↦ 2 * j) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      omega
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨by omega, even_two_mul j⟩
    · intro k hk
      rcases (Finset.mem_filter.mp hk).2 with ⟨r, rfl⟩
      omega
    · intro j _
      omega
    · intro k hk
      have hev : Even k := (Finset.mem_filter.mp hk).2
      have hdiv : 2 * (k / 2) = k := by
        rcases hev with ⟨r, rfl⟩
        omega
      rw [hev.neg_pow, hdiv]
      ring
  have hnn : 0 ≤ (1 - ε) ^ (2 * m) := Even.pow_nonneg (even_two_mul m) (1 - ε)
  linarith

/-- **Upward $L^p(\nu)$ unbalancing for spectrally nonnegative functions** (Bloom–Sisask 2023,
Lemma 7): for every $\varepsilon \in (0, 1)$, there exists a constant $C_\varepsilon \ge 1$ such
that for every finite additive abelian group `G`, every spectrally nonnegative probability
distribution `ν` on `G`, every spectrally nonnegative function `f : G → ℝ`, and every integer
$p \ge 1$ with $\|f\|_{p(\nu)} \ge \varepsilon$, there exists an integer
$1 \le p' \le C_\varepsilon p$ such that $\|f + 1\|_{p'(\nu)} \ge 1 + \varepsilon / 2$. -/
theorem exists_expectLpNormWeighted_add_one_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {ν : G → ℝ}, IsProbDist ν → IsSpectrallyNonneg ν →
      ∀ {f : G → ℝ}, IsSpectrallyNonneg f →
      ∀ {p : ℕ}, 1 ≤ p → ε ≤ expectLpNormWeighted ν p f →
      ∃ p' : ℕ, 1 ≤ p' ∧ p' ≤ C * p ∧
        1 + ε / 2 ≤ expectLpNormWeighted ν p' (fun x ↦ f x + 1) := by
  set K : ℕ := ⌈4 / ε⌉₊ + 2
  set K₁ : ℕ := ⌈6 / ε⌉₊ + 1
  set M : ℕ := max K K₁
  refine ⟨2 * M, by positivity, ?_⟩
  intro G _ _ ν hν_prob hν_spec f hf_spec p hp hfp
  have hν_nn : ∀ x : G, 0 ≤ ν x := ((isProbDist_def ν).mp hν_prob).1
  have hν_exp : 𝔼 x : G, ν x = 1 := ((isProbDist_def ν).mp hν_prob).2
  set m : ℕ := M * p
  have hm_pos : 1 ≤ m := Nat.mul_pos (by positivity) hp
  refine ⟨2 * m, by omega, (mul_assoc 2 M p).symm.le, ?_⟩
  have h1_ratio : 3 ≤ ((1 + ε) / (1 + ε / 2)) ^ m := by
    have hden_pos : 0 < 1 + ε / 2 := by linarith
    have hge : 1 + ε / 3 ≤ (1 + ε) / (1 + ε / 2) := by
      rw [le_div_iff₀ hden_pos]
      nlinarith
    have hbern : 1 + (K₁ : ℝ) * (ε / 3) ≤ (1 + ε / 3) ^ K₁ :=
      one_add_mul_le_pow (by linarith) K₁
    have hK₁_ge : 6 / ε ≤ (K₁ : ℝ) := by
      have hceil : 6 / ε ≤ (⌈6 / ε⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [K₁]
      linarith
    have hmulK₁ : 2 ≤ (K₁ : ℝ) * (ε / 3) := by
      have h6 : 6 ≤ (K₁ : ℝ) * ε := (div_le_iff₀ hε0).mp hK₁_ge
      linarith
    have hK₁_le_m : K₁ ≤ m :=
      (le_max_right K K₁).trans (Nat.le_mul_of_pos_right M hp)
    calc
      (3 : ℝ) ≤ (1 + ε / 3) ^ K₁ := by linarith
      _ ≤ (1 + ε / 3) ^ m := pow_le_pow_right₀ (by linarith) hK₁_le_m
      _ ≤ ((1 + ε) / (1 + ε / 2)) ^ m := pow_le_pow_left₀ (by linarith) hge m
  have hexp_dom : (1 + ε / 2) ^ (2 * m) ≤ (1 + ε) ^ (2 * m) / 6 := by
    have hden_pos : 0 < 1 + ε / 2 := by linarith
    have hsq : 9 ≤ ((1 + ε) / (1 + ε / 2)) ^ (2 * m) := by
      rw [two_mul, pow_add]
      nlinarith [pow_nonneg (div_nonneg (by linarith : 0 ≤ 1 + ε) hden_pos.le) m]
    rw [div_pow, le_div_iff₀ (pow_pos hden_pos (2 * m))] at hsq
    linarith [pow_pos hden_pos (2 * m)]
  set a : ℕ := (p + 1) / 2
  have ha_ge : 1 ≤ a := by omega
  have ha_le_p : a ≤ p := by omega
  have h2a_ge : p ≤ 2 * a := by omega
  have h2a_le_2p : 2 * a ≤ 2 * p := by omega
  have h2p_le_m : 2 * p ≤ m := by
    have h2K : 2 ≤ K := by dsimp [K]; omega
    have h2M : 2 ≤ M := h2K.trans (le_max_left K K₁)
    exact Nat.mul_le_mul_right p h2M
  have ha_le_m : a ≤ m := by omega
  have h2a_le_2m : 2 * a ≤ 2 * m := by omega
  have htail_dom :
      ∑ j ∈ Finset.range a, (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) ≤
        (1 / 3 : ℝ) * (1 + ε) ^ (2 * m) := by
    have hdom_cond : 4 * ((2 * a : ℕ) : ℝ) ≤ (((2 * m : ℕ) : ℝ) - ((2 * a : ℕ) : ℝ)) * ε := by
      have hK_ge : 4 / ε ≤ ((K - 1 : ℕ) : ℝ) := by
        have hceil : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
        have hK_sub : ((K - 1 : ℕ) : ℝ) = (⌈4 / ε⌉₊ : ℝ) + 1 := by
          dsimp [K]
          push_cast
          ring
        linarith
      have hK_mul : 4 ≤ ((K - 1 : ℕ) : ℝ) * ε := (div_le_iff₀ hε0).mp hK_ge
      have hKm : (K - 1) * p ≤ m - p := by
        have hKM : K ≤ M := le_max_left K K₁
        have h1 : (K - 1) * p + p = K * p := by
          have : 1 ≤ K := by dsimp [K]; omega
          calc
            (K - 1) * p + p = (K - 1 + 1) * p := by ring
            _ = K * p := by rw [Nat.sub_add_cancel this]
        have h2 : K * p ≤ m := Nat.mul_le_mul_right p hKM
        omega
      have hsub_ge : 2 * ((K - 1 : ℕ) : ℝ) * (p : ℝ) ≤
          ((2 * m : ℕ) : ℝ) - ((2 * a : ℕ) : ℝ) := by
        have h1 : (2 * ((K - 1) * p) : ℕ) ≤ 2 * m - 2 * a := by omega
        have h1r : ((2 * ((K - 1) * p) : ℕ) : ℝ) ≤ ((2 * m - 2 * a : ℕ) : ℝ) :=
          Nat.cast_le.mpr h1
        rw [Nat.cast_sub h2a_le_2m] at h1r
        push_cast at h1r ⊢
        linarith
      have h2a_cast : ((2 * a : ℕ) : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h2a_le_2p
      calc
        4 * ((2 * a : ℕ) : ℝ) ≤ 4 * (2 * (p : ℝ)) := by linarith
        _ = (2 * 4) * (p : ℝ) := by ring
        _ ≤ (2 * (((K - 1 : ℕ) : ℝ) * ε)) * (p : ℝ) := by
              nlinarith [show (0 : ℝ) ≤ p from Nat.cast_nonneg p]
        _ = (2 * ((K - 1 : ℕ) : ℝ) * (p : ℝ)) * ε := by ring
        _ ≤ (((2 * m : ℕ) : ℝ) - ((2 * a : ℕ) : ℝ)) * ε :=
            mul_le_mul_of_nonneg_right hsub_ge hε0.le
    have htail := lower_tail_choose_pow_le (2 * m) hε0 (2 * a) h2a_le_2m hdom_cond
    have hsingle : (Nat.choose (2 * m) (2 * a) : ℝ) * ε ^ (2 * a) ≤ (1 + ε) ^ (2 * m) := by
      have h1 : (1 + ε) ^ (2 * m) =
          ∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ) * ε ^ k := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [mul_comm]
      rw [h1]
      exact Finset.single_le_sum (f := fun k ↦ (Nat.choose (2 * m) k : ℝ) * ε ^ k)
        (fun k _ ↦ by positivity) (Finset.mem_range.mpr (by omega))
    have hsub_map :
        ∑ j ∈ Finset.range a, (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) ≤
          ∑ k ∈ Finset.range (2 * a), (Nat.choose (2 * m) k : ℝ) * ε ^ k := by
      have hinj : ∀ j₁ ∈ Finset.range a, ∀ j₂ ∈ Finset.range a, 2 * j₁ = 2 * j₂ → j₁ = j₂ :=
        fun _ _ _ _ h ↦ by omega
      have himg :
          ∑ j ∈ Finset.range a, (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) =
            ∑ k ∈ (Finset.range a).image (2 * ·), (Nat.choose (2 * m) k : ℝ) * ε ^ k :=
        (Finset.sum_image (f := fun k ↦ (Nat.choose (2 * m) k : ℝ) * ε ^ k) hinj).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at hj ⊢
          omega)
        (fun k _ _ ↦ by positivity)
    exact hsub_map.trans (htail.trans (mul_le_mul_of_nonneg_left hsingle (by norm_num)))
  have hlower_even :
      (1 + ε / 2) ^ (2 * m) ≤
        ∑ j ∈ Finset.Ico a (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) := by
    have hsplit := Finset.sum_range_add_sum_Ico
      (fun j ↦ (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j)) (by omega : a ≤ m + 1)
    have hhalf := half_add_pow_even_le_sum_even ε m
    linarith
  have hmom_ge : ∀ j ∈ Finset.Ico a (m + 1), ε ^ (2 * j) ≤ 𝔼 x : G, ν x * f x ^ (2 * j) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hp_le_2j : p ≤ 2 * j := by omega
    have hmono := (hfp.trans (expectLpNormWeighted_mono hν_prob hp hp_le_2j f))
    rw [expectLpNormWeighted_def] at hmono
    have h2j_pos : (0 : ℝ) < ((2 * j : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * j)
    have hbase_nn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ (2 * j) := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
        (Nat.cast_nonneg _)
    have hrpow := Real.rpow_le_rpow hε0.le hmono h2j_pos.le
    rw [← Real.rpow_mul hbase_nn, inv_mul_cancel₀ h2j_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at hrpow
    have habs_eq : 𝔼 x : G, ν x * |f x| ^ (2 * j) = 𝔼 x : G, ν x * f x ^ (2 * j) := by
      refine Finset.expect_congr rfl fun x _ ↦ ?_
      rw [(even_two_mul j).pow_abs]
    rwa [habs_eq] at hrpow
  have hexp_expand :
      𝔼 x : G, ν x * (f x + 1) ^ (2 * m) =
        ∑ k ∈ Finset.range (2 * m + 1),
          (Nat.choose (2 * m) k : ℝ) * (𝔼 x : G, ν x * f x ^ k) := by
    have hpt : ∀ x : G, ν x * (f x + 1) ^ (2 * m) =
        ∑ k ∈ Finset.range (2 * m + 1), (Nat.choose (2 * m) k : ℝ) * (ν x * f x ^ k) := by
      intro x
      rw [add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [one_pow, mul_one]
      ring
    simp_rw [hpt, Fintype.expect_eq_sum_div_card]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum, ← mul_div_assoc]
  have hsum_nn : ∀ k ∈ Finset.range (2 * m + 1),
      0 ≤ (Nat.choose (2 * m) k : ℝ) * (𝔼 x : G, ν x * f x ^ k) := by
    intro k _
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [pow_zero, mul_one, hν_exp, zero_le_one]
    · exact expect_mul_pow_nonneg_of_isSpectrallyNonneg hν_spec hf_spec hk
  have hinj_even : ∀ j₁ ∈ Finset.Ico a (m + 1), ∀ j₂ ∈ Finset.Ico a (m + 1),
      2 * j₁ = 2 * j₂ → j₁ = j₂ := fun _ _ _ _ h ↦ by omega
  have hge_main : (1 + ε / 2) ^ (2 * m) ≤ 𝔼 x : G, ν x * (f x + 1) ^ (2 * m) := by
    rw [hexp_expand]
    have hsub1 :
        ∑ j ∈ Finset.Ico a (m + 1), (Nat.choose (2 * m) (2 * j) : ℝ) * ε ^ (2 * j) ≤
          ∑ j ∈ Finset.Ico a (m + 1),
            (Nat.choose (2 * m) (2 * j) : ℝ) * (𝔼 x : G, ν x * f x ^ (2 * j)) :=
      Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (hmom_ge j hj) (Nat.cast_nonneg _)
    have hsub2 :
        ∑ j ∈ Finset.Ico a (m + 1),
          (Nat.choose (2 * m) (2 * j) : ℝ) * (𝔼 x : G, ν x * f x ^ (2 * j)) ≤
          ∑ k ∈ Finset.range (2 * m + 1),
            (Nat.choose (2 * m) k : ℝ) * (𝔼 x : G, ν x * f x ^ k) := by
      have himg :
          ∑ j ∈ Finset.Ico a (m + 1),
            (Nat.choose (2 * m) (2 * j) : ℝ) * (𝔼 x : G, ν x * f x ^ (2 * j)) =
            ∑ k ∈ (Finset.Ico a (m + 1)).image (2 * ·),
              (Nat.choose (2 * m) k : ℝ) * (𝔼 x : G, ν x * f x ^ k) :=
        (Finset.sum_image (f := fun k ↦ (Nat.choose (2 * m) k : ℝ) * (𝔼 x : G, ν x * f x ^ k))
          hinj_even).symm
      rw [himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_Ico] at hj
          exact Finset.mem_range.mpr (by omega))
        (fun k hk _ ↦ hsum_nn k hk)
    exact hlower_even.trans (hsub1.trans hsub2)
  rw [expectLpNormWeighted_def]
  have habs_f1 : 𝔼 x : G, ν x * |f x + 1| ^ (2 * m) = 𝔼 x : G, ν x * (f x + 1) ^ (2 * m) := by
    refine Finset.expect_congr rfl fun x _ ↦ ?_
    rw [(even_two_mul m).pow_abs]
  rw [habs_f1]
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have hrpow := Real.rpow_le_rpow (by positivity) hge_main (inv_pos.mpr h2m_pos).le
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    mul_inv_cancel₀ h2m_pos.ne', Real.rpow_one] at hrpow

/-! ### Dependent Random Choice Sifting (Bloom–Sisask, Lemma 8) -/

private lemma sum_diff_div_card_eq_expect_diffConv {G : Type*} [AddCommGroup G] [Fintype G]
    (X₁ X₂ : Finset G) (φ : G → ℝ) :
    (∑ b₁ ∈ X₁, ∑ b₂ ∈ X₂, φ (b₂ - b₁)) / ((#X₁ : ℝ) * (#X₂ : ℝ)) =
      𝔼 x : G, diffConv (normalizedIndicator X₁) (normalizedIndicator X₂) x * φ x := by
  classical
  rcases X₁.eq_empty_or_nonempty with rfl | hX₁
  · simp [diffConv_apply, normalizedIndicator_apply]
  rcases X₂.eq_empty_or_nonempty with rfl | hX₂
  · simp [diffConv_apply, normalizedIndicator_apply]
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hX₁_pos : (0 : ℝ) < #X₁ := Nat.cast_pos.mpr hX₁.card_pos
  have hX₂_pos : (0 : ℝ) < #X₂ := Nat.cast_pos.mpr hX₂.card_pos
  have hrhs :
      𝔼 x : G, diffConv (normalizedIndicator X₁) (normalizedIndicator X₂) x * φ x =
        (∑ y : G, ∑ z : G, indicatorFun X₁ y * indicatorFun X₂ z * φ (z - y)) /
          ((#X₁ : ℝ) * (#X₂ : ℝ)) := by
    have h1 : ∀ x : G,
        diffConv (normalizedIndicator X₁) (normalizedIndicator X₂) x * φ x =
          ∑ y : G, normalizedIndicator X₁ y * normalizedIndicator X₂ (x + y) /
            Fintype.card G * φ x := by
      intro x
      rw [diffConv_apply, Fintype.expect_eq_sum_div_card, Finset.sum_div, Finset.sum_mul]
    conv_lhs => simp only [h1, Fintype.expect_eq_sum_div_card, Finset.sum_div]
    rw [Finset.sum_comm]
    have hinner : ∀ y : G,
        ∑ x : G, normalizedIndicator X₁ y * normalizedIndicator X₂ (x + y) /
            Fintype.card G * φ x / Fintype.card G =
          (∑ z : G, indicatorFun X₁ y * indicatorFun X₂ z * φ (z - y)) /
            ((#X₁ : ℝ) * (#X₂ : ℝ)) := by
      intro y
      rw [Finset.sum_div]
      refine Fintype.sum_equiv (Equiv.addRight y) _ _ fun x ↦ ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right, normalizedIndicator_apply]
      field_simp [hG_pos.ne', hX₁_pos.ne', hX₂_pos.ne']
    simp_rw [hinner]
    rw [← Finset.sum_div]
  rw [hrhs]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ X₁) (fun y _ hy ↦
    Finset.sum_eq_zero fun z _ ↦ by rw [indicatorFun_eq_zero_of_notMem hy, zero_mul, zero_mul])]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ X₂) (fun z _ hz ↦ by
    rw [indicatorFun_eq_zero_of_notMem hz, mul_zero, zero_mul])]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [indicatorFun_eq_one_of_mem hy, indicatorFun_eq_one_of_mem hz, one_mul, one_mul]

private lemma expect_double_sum_mul_eq_expect_diffConv {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (B₁ B₂ : Finset G) (M₁ M₂ : (Fin k → G) → Finset G)
    (hsub₁ : ∀ s, M₁ s ⊆ B₁) (hsub₂ : ∀ s, M₂ s ⊆ B₂) (F ψ : G → ℝ)
    (hpair : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂,
      𝔼 s : Fin k → G, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ = F (b₂ - b₁)) :
    𝔼 s : Fin k → G,
        (∑ b₁ ∈ M₁ s, ∑ b₂ ∈ M₂ s, ψ (b₂ - b₁)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) =
      𝔼 x : G, diffConv (normalizedIndicator B₁) (normalizedIndicator B₂) x * (F x * ψ x) := by
  have hrewrite : ∀ s : Fin k → G,
      ∑ b₁ ∈ M₁ s, ∑ b₂ ∈ M₂ s, ψ (b₂ - b₁) =
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁) := by
    intro s
    rw [← Finset.sum_subset (hsub₁ s) (fun b₁ _ hb₁ ↦
      Finset.sum_eq_zero fun _ _ ↦ by rw [indicatorFun_eq_zero_of_notMem hb₁, zero_mul, zero_mul])]
    refine Finset.sum_congr rfl fun b₁ hb₁ ↦ ?_
    rw [← Finset.sum_subset (hsub₂ s) (fun b₂ _ hb₂ ↦ by
      rw [indicatorFun_eq_zero_of_notMem hb₂, mul_zero, zero_mul])]
    refine Finset.sum_congr rfl fun b₂ hb₂ ↦ ?_
    rw [indicatorFun_eq_one_of_mem hb₁, indicatorFun_eq_one_of_mem hb₂, one_mul, one_mul]
  conv_lhs => simp only [hrewrite, Fintype.expect_eq_sum_div_card]
  have hcomm :
      (∑ s : Fin k → G, ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
        indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
          (Fintype.card (Fin k → G) : ℝ) =
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          (𝔼 s : Fin k → G, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂) *
            ψ (b₂ - b₁) := by
    have hstep :
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          (𝔼 s : Fin k → G, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂) *
            ψ (b₂ - b₁) =
          (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, ∑ s : Fin k → G,
            indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
            (Fintype.card (Fin k → G) : ℝ) := by
      simp_rw [Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, Finset.sum_mul,
        ← Finset.sum_div]
    rw [hstep]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_comm]
  have hdiv_swap :
      (∑ s : Fin k → G,
        (∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
          indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
          ((#B₁ : ℝ) * (#B₂ : ℝ))) / (Fintype.card (Fin k → G) : ℝ) =
      ((∑ s : Fin k → G, ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
        indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ * ψ (b₂ - b₁)) /
          (Fintype.card (Fin k → G) : ℝ)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) := by
    rw [← Finset.sum_div, div_div, mul_comm ((#B₁ : ℝ) * (#B₂ : ℝ)), ← div_div]
  rw [hdiv_swap, hcomm]
  have hsub :
      ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂,
        (𝔼 s : Fin k → G, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂) *
          ψ (b₂ - b₁) =
        ∑ b₁ ∈ B₁, ∑ b₂ ∈ B₂, (F (b₂ - b₁) * ψ (b₂ - b₁)) :=
    Finset.sum_congr rfl fun b₁ hb₁ ↦ Finset.sum_congr rfl fun b₂ hb₂ ↦ by
      rw [hpair b₁ hb₁ b₂ hb₂]
  rw [hsub]
  exact sum_diff_div_card_eq_expect_diffConv B₁ B₂ (fun x ↦ F x * ψ x)


private lemma diffConv_normalized_basics {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty) (A : Finset G) :
    let ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
    let f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
    IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) := by
  have hν_prob : IsProbDist (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) :=
    isProbDist_diffConv (isProbDist_normalizedIndicator hB₁) (isProbDist_normalizedIndicator hB₂)
  exact ⟨hν_prob, ((isProbDist_def _).mp hν_prob).1, ((isProbDist_def _).mp hν_prob).2,
    diffConv_nonneg (normalizedIndicator_nonneg A) (normalizedIndicator_nonneg A)⟩

private lemma sifting_close_case {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset G} {p : ℕ} (hp : 1 ≤ p)
    (hL : 0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
      (diffConv (normalizedIndicator A) (normalizedIndicator A)))
    (hα_pos : 0 < 𝔼 x : G, indicatorFun A x)
    (hf_le_inv : ∀ x : G, diffConv (normalizedIndicator A) (normalizedIndicator A) x ≤
      (𝔼 x : G, indicatorFun A x)⁻¹)
    (hclose : 1 - ε * δ / (4 * (p : ℝ)) ≤ (𝔼 x : G, indicatorFun A x) *
      min 1 (expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)))) :
    1 - δ ≤ expectInner
      (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂))
      (indicatorFun (Finset.univ.filter fun x : G ↦
        (1 - ε) * expectLpNormWeighted
          (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
          (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
          diffConv (normalizedIndicator A) (normalizedIndicator A) x)) := by
  classical
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  set L₀ : ℝ := min 1 L
  set S : Finset G := Finset.univ.filter fun x : G ↦ (1 - ε) * L < f x
  obtain ⟨_, hν_nn, hν_exp, hf_nn⟩ :
      IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) :=
    diffConv_normalized_basics hB₁ hB₂ A
  set q : ℝ := expectInner ν (indicatorFun S)
  have hq_def : q = 𝔼 x : G, ν x * indicatorFun S x := expectInner_def ν (indicatorFun S)
  have hq_nn : 0 ≤ q := expectInner_nonneg hν_nn (indicatorFun_nonneg S)
  have hLp_eq : L ^ p = 𝔼 x : G, ν x * f x ^ p := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
        (Nat.cast_nonneg _)
    dsimp only [L]
    rw [expectLpNormWeighted_def, ← Real.rpow_natCast, ← Real.rpow_mul hnn,
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    exact Finset.expect_congr rfl fun x _ ↦ by rw [abs_of_nonneg (hf_nn x)]
  have hsplit_pt : ∀ x : G, ν x * f x ^ p ≤
      (α⁻¹) ^ p * (ν x * indicatorFun S x) +
        ((1 - ε) * L) ^ p * (ν x * (1 - indicatorFun S x)) := by
    intro x
    by_cases hxS : x ∈ S
    · rw [indicatorFun_eq_one_of_mem hxS, sub_self, mul_zero, mul_zero, add_zero, mul_one]
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hf_nn x) (hf_le_inv x) p) (hν_nn x)).trans_eq (mul_comm _ _)
    · rw [indicatorFun_eq_zero_of_notMem hxS, mul_zero, mul_zero, zero_add, sub_zero, mul_one]
      have hfx_le : f x ≤ (1 - ε) * L := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxS
        exact hxS
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hf_nn x) hfx_le p) (hν_nn x)).trans_eq (mul_comm _ _)
  have hsub_eq : 𝔼 x : G, ν x * (1 - indicatorFun S x) = 1 - q := by
    have hpt : ∀ x : G, ν x * (1 - indicatorFun S x) = ν x - ν x * indicatorFun S x :=
      fun x ↦ by ring
    simp_rw [hpt]
    rw [Finset.expect_sub_distrib Finset.univ ν (fun x ↦ ν x * indicatorFun S x),
      hν_exp, ← hq_def]
  have hLp_bound : L ^ p ≤ (α⁻¹) ^ p * q + ((1 - ε) * L) ^ p * (1 - q) := by
    rw [hLp_eq]
    calc
      𝔼 x : G, ν x * f x ^ p
        ≤ 𝔼 x : G, ((α⁻¹) ^ p * (ν x * indicatorFun S x) +
            ((1 - ε) * L) ^ p * (ν x * (1 - indicatorFun S x))) :=
          Finset.expect_le_expect fun x _ ↦ hsplit_pt x
      _ = (𝔼 x : G, (α⁻¹) ^ p * (ν x * indicatorFun S x)) +
            (𝔼 x : G, ((1 - ε) * L) ^ p * (ν x * (1 - indicatorFun S x))) :=
          Finset.expect_add_distrib Finset.univ _ _
      _ = (α⁻¹) ^ p * q + ((1 - ε) * L) ^ p * (1 - q) := by
          rw [← Finset.mul_expect, ← Finset.mul_expect, ← hq_def, hsub_eq]
  have hαL_nonneg : 0 ≤ 1 - ε * δ / (4 * (p : ℝ)) := by
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hαLp_ge : 1 - ε * δ / 4 ≤ (α * L) ^ p := by
    have hstep : 1 - ε * δ / 4 ≤ (1 - ε * δ / (4 * (p : ℝ))) ^ p := by
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
      have hsmall : (-2 : ℝ) ≤ -(ε * δ / (4 * (p : ℝ))) := by linarith
      have hbern := one_add_mul_le_pow hsmall p
      have hprod : (p : ℝ) * -(ε * δ / (4 * (p : ℝ))) = -(ε * δ / 4) := by
        field_simp [hp_pos.ne']
      rw [← sub_eq_add_neg, hprod] at hbern
      linarith
    have hL₀_le_L : L₀ ≤ L := min_le_right 1 L
    have hαL_ge : 1 - ε * δ / (4 * (p : ℝ)) ≤ α * L :=
      hclose.trans (mul_le_mul_of_nonneg_left hL₀_le_L hα_pos.le)
    exact hstep.trans (pow_le_pow_left₀ hαL_nonneg hαL_ge p)
  have h1_minus_pos : 0 < 1 - ε * δ / 4 := by nlinarith
  have h1me_pow : (1 - ε) ^ p ≤ 1 - ε := by
    have : (1 - ε) ^ p ≤ (1 - ε) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hp
    simpa using this
  have hLp_pos : 0 < L ^ p := pow_pos hL p
  have hdiv : 1 ≤ ((α * L) ^ p)⁻¹ * q + (1 - ε) ^ p * (1 - q) := by
    have hmul_inv := mul_le_mul_of_nonneg_right hLp_bound (inv_nonneg.mpr hLp_pos.le)
    rw [mul_inv_cancel₀ hLp_pos.ne'] at hmul_inv
    have hterm1 : (α⁻¹) ^ p * q * (L ^ p)⁻¹ = ((α * L) ^ p)⁻¹ * q := by
      rw [mul_pow, mul_inv, inv_pow]
      ring
    have hterm2 : ((1 - ε) * L) ^ p * (1 - q) * (L ^ p)⁻¹ = (1 - ε) ^ p * (1 - q) := by
      rw [mul_pow]
      have : L ^ p * (L ^ p)⁻¹ = 1 := mul_inv_cancel₀ hLp_pos.ne'
      calc
        (1 - ε) ^ p * L ^ p * (1 - q) * (L ^ p)⁻¹
          = (1 - ε) ^ p * (1 - q) * (L ^ p * (L ^ p)⁻¹) := by ring
        _ = (1 - ε) ^ p * (1 - q) := by rw [this, mul_one]
    linarith
  have hq_le_one : q ≤ 1 := by
    calc
      q = 𝔼 x : G, ν x * indicatorFun S x := hq_def
      _ ≤ 𝔼 x : G, ν x * 1 := Finset.expect_le_expect fun x _ ↦
            mul_le_mul_of_nonneg_left (indicatorFun_le_one S x) (hν_nn x)
      _ = 1 := by simp [hν_exp]
  have hinv_le : ((α * L) ^ p)⁻¹ ≤ (1 - ε * δ / 4)⁻¹ :=
    inv_anti₀ h1_minus_pos hαLp_ge
  have hcomb : 1 ≤ (1 - ε * δ / 4)⁻¹ * q + (1 - ε) * (1 - q) := by
    nlinarith
  have hmul_c : 1 - ε * δ / 4 ≤ q + (1 - ε) * (1 - ε * δ / 4) * (1 - q) := by
    have := mul_le_mul_of_nonneg_left hcomb h1_minus_pos.le
    rw [mul_one, mul_add, ← mul_assoc, mul_inv_cancel₀ h1_minus_pos.ne', one_mul] at this
    linarith
  have h1mq_le : 1 - q ≤ δ := by
    have hnonneg : 0 ≤ (1 - q) * (1 - ε) * (ε * δ / 4) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hid : q + (1 - ε) * (1 - ε * δ / 4) * (1 - q) =
        1 - (1 - q) * ε - (1 - q) * (1 - ε) * (ε * δ / 4) := by ring
    rw [hid] at hmul_c
    have hmul_eps : (1 - q) * ε ≤ ε * δ / 4 := by linarith
    have hmul_delta : (1 - q) * ε ≤ δ * ε := by
      refine hmul_eps.trans ?_
      nlinarith
    exact le_of_mul_le_mul_right hmul_delta hε0
  linarith

private lemma sifting_far_alpha_dom {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hδ0 : 0 < δ) {p : ℕ} (hp : 1 ≤ p) {α L : ℝ} (hα_pos : 0 < α) (hL : 0 < L)
    (hαL₀_le_one : α * min 1 L ≤ 1)
    (hclose : α * min 1 L < 1 - ε * δ / (4 * (p : ℝ))) :
    let m : ℕ := ⌈4 / (ε * δ)⌉₊ + 1
    let C₂ : ℕ := ⌈2 / (ε * δ)⌉₊ + 1
    let k : ℕ := p + m
    (1 - ε) ^ k ≤ δ / 4 ∧
      (α * min 1 L) ^ ((2 * m + 2 * C₂ + 2) * p) ≤ (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k := by
  intro m C₂ k
  set L₀ : ℝ := min 1 L
  have hL₀_pos : 0 < L₀ := lt_min zero_lt_one hL
  have hL₀_le_one : L₀ ≤ 1 := min_le_left 1 L
  have hL₀_le_L : L₀ ≤ L := min_le_right 1 L
  have h1me_m : (1 - ε) ^ m ≤ δ / 4 := by
    have hprod : (1 - ε) * (1 + ε) ≤ 1 := by nlinarith
    have hle_inv : 1 - ε ≤ (1 + ε)⁻¹ := by
      rw [← one_div, le_div_iff₀ (by linarith)]
      exact hprod
    have hbern : 1 + (m : ℝ) * ε ≤ (1 + ε) ^ m := one_add_mul_le_pow (by linarith) m
    have hm_ge : 4 / (ε * δ) ≤ (m : ℝ) := by
      have hceil : 4 / (ε * δ) ≤ (⌈4 / (ε * δ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [m]
      linarith
    have hm_mul : 4 / δ ≤ (m : ℝ) * ε := by
      rw [div_le_iff₀ hδ0]
      have h1 := (div_le_iff₀ (mul_pos hε0 hδ0)).mp hm_ge
      linarith
    have hpow_ge : 4 / δ ≤ (1 + ε) ^ m := by linarith
    calc
      (1 - ε) ^ m ≤ ((1 + ε)⁻¹) ^ m := pow_le_pow_left₀ (by linarith) hle_inv m
      _ = ((1 + ε) ^ m)⁻¹ := inv_pow _ m
      _ ≤ (4 / δ)⁻¹ := inv_anti₀ (by positivity) hpow_ge
      _ = δ / 4 := by field_simp
  have h1me_k : (1 - ε) ^ k ≤ δ / 4 := by
    have hle : (1 - ε) ^ k ≤ (1 - ε) ^ m :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_add_left m p)
    exact hle.trans h1me_m
  refine ⟨h1me_k, ?_⟩
  have hstep_base : α * L₀ ≤ (1 + ε * δ / (4 * (p : ℝ)))⁻¹ := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hprod : (1 + ε * δ / (4 * (p : ℝ))) * (α * L₀) ≤ 1 := by
      have h1 : (1 + ε * δ / (4 * (p : ℝ))) * (1 - ε * δ / (4 * (p : ℝ))) ≤ 1 := by
        nlinarith [sq_nonneg (ε * δ / (4 * (p : ℝ)))]
      have h2 : (1 + ε * δ / (4 * (p : ℝ))) * (α * L₀) ≤
          (1 + ε * δ / (4 * (p : ℝ))) * (1 - ε * δ / (4 * (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hclose.le (by positivity)
      exact h2.trans h1
    rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hprod
  have hbern2p : 1 + ε * δ / 2 ≤ (1 + ε * δ / (4 * (p : ℝ))) ^ (2 * p) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hpos : 0 ≤ ε * δ / (4 * (p : ℝ)) := by positivity
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε * δ / (4 * (p : ℝ))) (2 * p)
    have hprod : ((2 * p : ℕ) : ℝ) * (ε * δ / (4 * (p : ℝ))) = ε * δ / 2 := by
      push_cast
      field_simp [hp_pos.ne']
      ring
    linarith
  have hbernC₂ : 2 ≤ (1 + ε * δ / 2) ^ C₂ := by
    have hpos : 0 ≤ ε * δ / 2 := by positivity
    have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ ε * δ / 2) C₂
    have hC₂_ge : 2 / (ε * δ) ≤ (C₂ : ℝ) := by
      have hceil : 2 / (ε * δ) ≤ (⌈2 / (ε * δ)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [C₂]
      linarith
    have hprod : 1 ≤ (C₂ : ℝ) * (ε * δ / 2) := by
      have h2 := (div_le_iff₀ (mul_pos hε0 hδ0)).mp hC₂_ge
      linarith
    linarith
  have h34 : (α * L₀) ^ (2 * C₂ * p) ≤ 3 / 4 := by
    have hpow_eq : (α * L₀) ^ (2 * C₂ * p) = ((α * L₀) ^ (2 * p)) ^ C₂ := by
      rw [← pow_mul]
      congr 1
      ring
    rw [hpow_eq]
    have h2p_le : (α * L₀) ^ (2 * p) ≤ (1 + ε * δ / 2)⁻¹ := by
      calc
        (α * L₀) ^ (2 * p) ≤ ((1 + ε * δ / (4 * (p : ℝ)))⁻¹) ^ (2 * p) :=
            pow_le_pow_left₀ (by positivity) hstep_base (2 * p)
        _ = ((1 + ε * δ / (4 * (p : ℝ))) ^ (2 * p))⁻¹ := inv_pow _ _
        _ ≤ (1 + ε * δ / 2)⁻¹ := inv_anti₀ (by positivity) hbern2p
    calc
      ((α * L₀) ^ (2 * p)) ^ C₂ ≤ ((1 + ε * δ / 2)⁻¹) ^ C₂ :=
          pow_le_pow_left₀ (by positivity) h2p_le C₂
      _ = ((1 + ε * δ / 2) ^ C₂)⁻¹ := inv_pow _ _
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hbernC₂
      _ ≤ 3 / 4 := by norm_num
  have hexp_le : 2 * k + 2 * C₂ * p ≤ (2 * m + 2 * C₂ + 2) * p := by
    have h2m : 2 * m ≤ 2 * m * p := Nat.le_mul_of_pos_right (2 * m) hp
    dsimp [k]
    calc
      2 * (p + m) + 2 * C₂ * p = 2 * m + (2 * C₂ + 2) * p := by ring
      _ ≤ 2 * m * p + (2 * C₂ + 2) * p := Nat.add_le_add_right h2m _
      _ = (2 * m + 2 * C₂ + 2) * p := by ring
  have hpow_mono : (α * L₀) ^ ((2 * m + 2 * C₂ + 2) * p) ≤
      (α * L₀) ^ (2 * k + 2 * C₂ * p) :=
    pow_le_pow_of_le_one (by positivity) hαL₀_le_one hexp_le
  have hL_compare : (α * L₀) ^ (2 * k) ≤ α ^ (2 * k) * L ^ k := by
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc
      L₀ ^ (2 * k) ≤ L₀ ^ k :=
          pow_le_pow_of_le_one hL₀_pos.le hL₀_le_one (by omega)
      _ ≤ L ^ k := pow_le_pow_left₀ hL₀_pos.le hL₀_le_L k
  calc
    (α * L₀) ^ ((2 * m + 2 * C₂ + 2) * p)
      ≤ (α * L₀) ^ (2 * k + 2 * C₂ * p) := hpow_mono
    _ = (α * L₀) ^ (2 * C₂ * p) * (α * L₀) ^ (2 * k) := by
          rw [add_comm, pow_add]
    _ ≤ (3 / 4 : ℝ) * (α ^ (2 * k) * L ^ k) :=
          mul_le_mul h34 hL_compare (by positivity) (by norm_num)
    _ = (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k := by ring

private lemma sifting_far_case {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ)
    {G : Type*} [AddCommGroup G] [Fintype G]
    {B₁ B₂ : Finset G} (hB₁ : B₁.Nonempty) (hB₂ : B₂.Nonempty)
    {A : Finset G} {p : ℕ} (hp : 1 ≤ p)
    (hL : 0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
      (diffConv (normalizedIndicator A) (normalizedIndicator A)))
    (hα_eq : 𝔼 x : G, indicatorFun A x = (#A : ℝ) / Fintype.card G)
    (hα_pos : 0 < 𝔼 x : G, indicatorFun A x)
    (hαL₀_le_one : (𝔼 x : G, indicatorFun A x) *
      min 1 (expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A))) ≤ 1)
    (hclose : (𝔼 x : G, indicatorFun A x) *
      min 1 (expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A))) <
      1 - ε * δ / (4 * (p : ℝ))) :
    let m : ℕ := ⌈4 / (ε * δ)⌉₊ + 1
    let C₂ : ℕ := ⌈2 / (ε * δ)⌉₊ + 1
    ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
      1 - δ ≤ expectInner
        (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
        (indicatorFun (Finset.univ.filter fun x : G ↦
          (1 - ε) * expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
            diffConv (normalizedIndicator A) (normalizedIndicator A) x)) ∧
      ((𝔼 x : G, indicatorFun A x) * min 1 (expectLpNormWeighted
          (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
          (diffConv (normalizedIndicator A) (normalizedIndicator A)))) ^
          ((2 * m + 2 * C₂ + 2) * p) ≤
        min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  classical
  intro m C₂
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  set S : Finset G := Finset.univ.filter fun x : G ↦ (1 - ε) * L < f x
  obtain ⟨hν_prob, hν_nn, hν_exp, hf_nn⟩ :
      IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) :=
    diffConv_normalized_basics hB₁ hB₂ A
  have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hB₂_pos : (0 : ℝ) < #B₂ := Nat.cast_pos.mpr hB₂.card_pos
  set k : ℕ := p + m
  have hk_ge_p : p ≤ k := Nat.le_add_right p m
  obtain ⟨h1me_k, hαL₀_dom⟩ :=
    sifting_far_alpha_dom hε0 hε1 hδ0 hp hα_pos hL hαL₀_le_one hclose
  let M₁ : (Fin k → G) → Finset G := fun s ↦ B₁.filter fun b₁ ↦ ∀ i : Fin k, s i + b₁ ∈ A
  let M₂ : (Fin k → G) → Finset G := fun s ↦ B₂.filter fun b₂ ↦ ∀ i : Fin k, s i + b₂ ∈ A
  let W : (Fin k → G) → ℝ := fun s ↦ ((# (M₁ s) : ℝ) / (#B₁ : ℝ)) * ((# (M₂ s) : ℝ) / (#B₂ : ℝ))
  let Wbad : (Fin k → G) → ℝ := fun s ↦
    (∑ b₁ ∈ M₁ s, ∑ b₂ ∈ M₂ s, indicatorFun (Finset.univ \ S) (b₂ - b₁)) /
      ((#B₁ : ℝ) * (#B₂ : ℝ))
  have hpt_pair : ∀ (b₁ b₂ : G),
      𝔼 s : Fin k → G,
        (∏ i : Fin k, indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂)) =
      (α ^ 2 * f (b₂ - b₁)) ^ k := by
    intro b₁ b₂
    have hprod_expect :
        𝔼 s : Fin k → G, (∏ i : Fin k, indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂)) =
          ∏ _i : Fin k, (𝔼 g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂)) := by
      rw [Fintype.expect_eq_sum_div_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.expect_eq_sum_div_card, div_pow, ← Nat.cast_pow, Fintype.card_fun,
        Fintype.card_fin]
      congr 1
      symm
      calc
        (∑ g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂)) ^ k
          = ∏ _i : Fin k, ∑ g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = ∑ s : Fin k → G, ∏ i : Fin k,
              indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂) := by
              rw [Fintype.prod_sum]
    rw [hprod_expect, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    have hshift : 𝔼 g : G, indicatorFun A (g + b₁) * indicatorFun A (g + b₂) =
        𝔼 y : G, indicatorFun A y * indicatorFun A ((b₂ - b₁) + y) := by
      refine Fintype.expect_equiv (Equiv.addRight b₁) _ _ fun g ↦ ?_
      simp only [Equiv.coe_addRight]
      congr 2
      abel
    dsimp only [f]
    rw [hshift, diffConv_apply, Finset.mul_expect]
    refine Finset.expect_congr rfl fun y _ ↦ ?_
    rw [normalizedIndicator_apply, normalizedIndicator_apply, ← hα_eq]
    field_simp [hα_pos.ne']
  have hmem_prod : ∀ (s : Fin k → G) (b₁ b₂ : G),
      indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ =
        indicatorFun B₁ b₁ * indicatorFun B₂ b₂ *
          ∏ i : Fin k, indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂) := by
    intro s b₁ b₂
    by_cases hb₁ : b₁ ∈ B₁
    · by_cases hb₂ : b₂ ∈ B₂
      · by_cases ha₁ : ∀ i : Fin k, s i + b₁ ∈ A
        · by_cases ha₂ : ∀ i : Fin k, s i + b₂ ∈ A
          · have hm₁ : b₁ ∈ M₁ s := Finset.mem_filter.mpr ⟨hb₁, ha₁⟩
            have hm₂ : b₂ ∈ M₂ s := Finset.mem_filter.mpr ⟨hb₂, ha₂⟩
            rw [indicatorFun_eq_one_of_mem hm₁, indicatorFun_eq_one_of_mem hm₂,
              indicatorFun_eq_one_of_mem hb₁, indicatorFun_eq_one_of_mem hb₂, one_mul, one_mul]
            exact (Finset.prod_eq_one fun i _ ↦ by
              rw [indicatorFun_eq_one_of_mem (ha₁ i), indicatorFun_eq_one_of_mem (ha₂ i),
                mul_one]).symm
          · have hm₂ : b₂ ∉ M₂ s := fun h ↦ ha₂ (Finset.mem_filter.mp h).2
            push Not at ha₂
            obtain ⟨i₀, hi₀⟩ := ha₂
            have hz : ∏ i : Fin k, indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀)
                (by rw [indicatorFun_eq_zero_of_notMem hi₀, mul_zero])
            rw [indicatorFun_eq_zero_of_notMem hm₂, mul_zero, hz, mul_zero]
        · have hm₁ : b₁ ∉ M₁ s := fun h ↦ ha₁ (Finset.mem_filter.mp h).2
          push Not at ha₁
          obtain ⟨i₀, hi₀⟩ := ha₁
          have hz : ∏ i : Fin k, indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ i₀)
              (by rw [indicatorFun_eq_zero_of_notMem hi₀, zero_mul])
          rw [indicatorFun_eq_zero_of_notMem hm₁, zero_mul, hz, mul_zero]
      · have hm₂ : b₂ ∉ M₂ s := fun h ↦ hb₂ (Finset.mem_filter.mp h).1
        rw [indicatorFun_eq_zero_of_notMem hm₂, mul_zero,
          indicatorFun_eq_zero_of_notMem hb₂, mul_zero, zero_mul]
    · have hm₁ : b₁ ∉ M₁ s := fun h ↦ hb₁ (Finset.mem_filter.mp h).1
      rw [indicatorFun_eq_zero_of_notMem hm₁, zero_mul,
        indicatorFun_eq_zero_of_notMem hb₁, zero_mul, zero_mul]
  have hprod_eq : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂,
      𝔼 s : Fin k → G, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ =
        (α ^ 2 * f (b₂ - b₁)) ^ k := by
    intro b₁ hb₁ b₂ hb₂
    have hpt' : ∀ s : Fin k → G, indicatorFun (M₁ s) b₁ * indicatorFun (M₂ s) b₂ =
        ∏ i : Fin k, indicatorFun A (s i + b₁) * indicatorFun A (s i + b₂) := by
      intro s
      rw [hmem_prod, indicatorFun_eq_one_of_mem hb₁, indicatorFun_eq_one_of_mem hb₂,
        mul_one, one_mul]
    simp_rw [hpt']
    exact hpt_pair b₁ b₂
  have hW_eq_sum : ∀ s : Fin k → G,
      W s = (∑ _b₁ ∈ M₁ s, ∑ _b₂ ∈ M₂ s, (1 : ℝ)) / ((#B₁ : ℝ) * (#B₂ : ℝ)) := by
    intro s
    dsimp [W]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [div_mul_div_comm]
  have hEW : 𝔼 s : Fin k → G, W s = 𝔼 x : G, ν x * (α ^ 2 * f x) ^ k := by
    simp_rw [hW_eq_sum]
    simpa only [mul_one] using
      expect_double_sum_mul_eq_expect_diffConv B₁ B₂ M₁ M₂
        (fun s ↦ Finset.filter_subset _ _) (fun s ↦ Finset.filter_subset _ _)
        (fun x ↦ (α ^ 2 * f x) ^ k) (fun _ ↦ (1 : ℝ)) hprod_eq
  have hEWbad : 𝔼 s : Fin k → G, Wbad s =
      𝔼 x : G, ν x * ((α ^ 2 * f x) ^ k * indicatorFun (Finset.univ \ S) x) :=
    expect_double_sum_mul_eq_expect_diffConv B₁ B₂ M₁ M₂
      (fun s ↦ Finset.filter_subset _ _) (fun s ↦ Finset.filter_subset _ _)
      (fun x ↦ (α ^ 2 * f x) ^ k) (indicatorFun (Finset.univ \ S)) hprod_eq
  have hEW_ge : α ^ (2 * k) * L ^ k ≤ 𝔼 s : Fin k → G, W s := by
    rw [hEW]
    have hmono := expectLpNormWeighted_mono hν_prob hp hk_ge_p f
    have hLk_le : L ^ k ≤ 𝔼 x : G, ν x * f x ^ k := by
      have hmono_k : L ≤ (𝔼 x : G, ν x * |f x| ^ k) ^ ((k : ℝ)⁻¹) := by
        calc
          L = expectLpNormWeighted ν p f := rfl
          _ ≤ expectLpNormWeighted ν k f := hmono
          _ = (𝔼 x : G, ν x * |f x| ^ k) ^ ((k : ℝ)⁻¹) := expectLpNormWeighted_def ν k f
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hp.trans hk_ge_p)
      have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ k := by
        rw [Fintype.expect_eq_sum_div_card]
        exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
          (Nat.cast_nonneg _)
      have hrpow := Real.rpow_le_rpow hL.le hmono_k hk_pos.le
      rw [← Real.rpow_mul hnn, inv_mul_cancel₀ hk_pos.ne', Real.rpow_one,
        Real.rpow_natCast] at hrpow
      refine hrpow.trans_eq (Finset.expect_congr rfl fun x _ ↦ ?_)
      rw [abs_of_nonneg (hf_nn x)]
    calc
      α ^ (2 * k) * L ^ k ≤ α ^ (2 * k) * (𝔼 x : G, ν x * f x ^ k) :=
          mul_le_mul_of_nonneg_left hLk_le (by positivity)
      _ = 𝔼 x : G, α ^ (2 * k) * (ν x * f x ^ k) := Finset.mul_expect Finset.univ _ _
      _ = 𝔼 x : G, ν x * (α ^ 2 * f x) ^ k := Finset.expect_congr rfl fun x _ ↦ by
            rw [mul_pow, ← pow_mul]
            ring
  have hEWbad_le : 𝔼 s : Fin k → G, Wbad s ≤ (δ / 4) * (α ^ (2 * k) * L ^ k) := by
    rw [hEWbad]
    have hpt_bad : ∀ x : G,
        ν x * ((α ^ 2 * f x) ^ k * indicatorFun (Finset.univ \ S) x) ≤
          ν x * ((1 - ε) ^ k * (α ^ (2 * k) * L ^ k)) := by
      intro x
      refine mul_le_mul_of_nonneg_left ?_ (hν_nn x)
      by_cases hxS : x ∈ S
      · have hx_not : x ∉ Finset.univ \ S := fun h ↦ (Finset.mem_sdiff.mp h).2 hxS
        rw [indicatorFun_eq_zero_of_notMem hx_not, mul_zero]
        have h1me_nn : 0 ≤ 1 - ε := by linarith
        positivity
      · have hx_mem : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxS⟩
        rw [indicatorFun_eq_one_of_mem hx_mem, mul_one]
        have hfx_le : f x ≤ (1 - ε) * L := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hxS
          exact hxS
        have hpow1 : (α ^ 2 * f x) ^ k ≤ (α ^ 2 * ((1 - ε) * L)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg (sq_nonneg α) (hf_nn x))
            (mul_le_mul_of_nonneg_left hfx_le (sq_nonneg α)) k
        have hpow2 : (α ^ 2 * ((1 - ε) * L)) ^ k = (1 - ε) ^ k * (α ^ (2 * k) * L ^ k) := by
          rw [mul_pow, mul_pow, ← pow_mul]
          ring
        exact hpow1.trans_eq hpow2
    calc
      𝔼 x : G, ν x * ((α ^ 2 * f x) ^ k * indicatorFun (Finset.univ \ S) x)
        ≤ 𝔼 x : G, ν x * ((1 - ε) ^ k * (α ^ (2 * k) * L ^ k)) :=
            Finset.expect_le_expect fun x _ ↦ hpt_bad x
      _ = (𝔼 x : G, ν x) * ((1 - ε) ^ k * (α ^ (2 * k) * L ^ k)) :=
            (Finset.expect_mul Finset.univ ν _).symm
      _ = (1 - ε) ^ k * (α ^ (2 * k) * L ^ k) := by rw [hν_exp, one_mul]
      _ ≤ (δ / 4) * (α ^ (2 * k) * L ^ k) :=
            mul_le_mul_of_nonneg_right h1me_k (by positivity)
  have hscore_avg :
      (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k ≤ 𝔼 s : Fin k → G, (W s - δ⁻¹ * Wbad s) := by
    rw [Finset.expect_sub_distrib Finset.univ W (fun s ↦ δ⁻¹ * Wbad s),
      ← Finset.mul_expect Finset.univ Wbad δ⁻¹]
    have hdiv_eq : δ⁻¹ * (𝔼 s : Fin k → G, Wbad s) ≤ (1 / 4 : ℝ) * (α ^ (2 * k) * L ^ k) := by
      calc
        δ⁻¹ * (𝔼 s : Fin k → G, Wbad s)
          ≤ δ⁻¹ * ((δ / 4) * (α ^ (2 * k) * L ^ k)) :=
            mul_le_mul_of_nonneg_left hEWbad_le (inv_nonneg.mpr hδ0.le)
        _ = (1 / 4 : ℝ) * (α ^ (2 * k) * L ^ k) := by
            field_simp [hδ0.ne']
    linarith
  have hexists_s : ∃ s₀ : Fin k → G,
      (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k ≤ W s₀ - δ⁻¹ * Wbad s₀ := by
    by_contra hnone
    push Not at hnone
    have hlt_avg : 𝔼 s : Fin k → G, (W s - δ⁻¹ * Wbad s) <
        (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k := by
      rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
      have hsum_lt : ∑ s : Fin k → G, (W s - δ⁻¹ * Wbad s) <
          ∑ _s : Fin k → G, ((3 / 4 : ℝ) * α ^ (2 * k) * L ^ k) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ hnone s
      simpa [mul_comm] using hsum_lt
    linarith
  obtain ⟨s₀, hs₀⟩ := hexists_s
  have hWbad_nn : 0 ≤ Wbad s₀ := by
    dsimp [Wbad]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      indicatorFun_nonneg _ _) (by positivity)
  have hWs₀_ge : (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k ≤ W s₀ := by
    have : 0 ≤ δ⁻¹ * Wbad s₀ := mul_nonneg (inv_nonneg.mpr hδ0.le) hWbad_nn
    linarith
  have hWs₀_pos : 0 < W s₀ := lt_of_lt_of_le (by positivity) hWs₀_ge
  have hM₁_ne : (M₁ s₀).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    simp [W, hemp] at hWs₀_pos
  have hM₂_ne : (M₂ s₀).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    simp [W, hemp] at hWs₀_pos
  refine ⟨M₁ s₀, Finset.filter_subset _ _, M₂ s₀, Finset.filter_subset _ _,
    hM₁_ne, hM₂_ne, ?_, ?_⟩
  · have hWbad_le : Wbad s₀ ≤ δ * W s₀ := by
      have hpos : 0 < (3 / 4 : ℝ) * α ^ (2 * k) * L ^ k :=
        mul_pos (mul_pos (by norm_num) (pow_pos hα_pos _)) (pow_pos hL _)
      have h1 : δ⁻¹ * Wbad s₀ ≤ W s₀ := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hδ0.le
      rwa [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at h2
    have hinner_eq :
        expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
          (indicatorFun S) = 1 - Wbad s₀ / W s₀ := by
      have hM₁_pos : (0 : ℝ) < #(M₁ s₀) := Nat.cast_pos.mpr hM₁_ne.card_pos
      have hM₂_pos : (0 : ℝ) < #(M₂ s₀) := Nat.cast_pos.mpr hM₂_ne.card_pos
      have hprob_M := isProbDist_diffConv (isProbDist_normalizedIndicator hM₁_ne)
        (isProbDist_normalizedIndicator hM₂_ne)
      have htot :
          expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
            (indicatorFun S) +
          expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
            (indicatorFun (Finset.univ \ S)) = 1 := by
        simp only [expectInner_def]
        rw [← Finset.expect_add_distrib Finset.univ]
        have hpt1 : ∀ x : G,
            diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)) x *
              indicatorFun S x +
            diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)) x *
              indicatorFun (Finset.univ \ S) x =
            diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)) x := by
          intro x
          by_cases hxS : x ∈ S <;> simp [hxS]
        simp_rw [hpt1]
        exact ((isProbDist_def _).mp hprob_M).2
      have hbad_inner :
          expectInner (diffConv (normalizedIndicator (M₁ s₀)) (normalizedIndicator (M₂ s₀)))
            (indicatorFun (Finset.univ \ S)) = Wbad s₀ / W s₀ := by
        rw [expectInner_def,
          ← sum_diff_div_card_eq_expect_diffConv (M₁ s₀) (M₂ s₀) (indicatorFun (Finset.univ \ S))]
        dsimp [Wbad, W]
        field_simp [hM₁_pos.ne', hM₂_pos.ne', hB₁_pos.ne', hB₂_pos.ne']
      linarith
    have hdiv_le : Wbad s₀ / W s₀ ≤ δ := (div_le_iff₀ hWs₀_pos).mpr hWbad_le
    linarith
  · have h1_le : (#(M₁ s₀) : ℝ) / (#B₁ : ℝ) ≤ 1 := by
      rw [div_le_one hB₁_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2_le : (#(M₂ s₀) : ℝ) / (#B₂ : ℝ) ≤ 1 := by
      rw [div_le_one hB₂_pos]
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hmin_ge : W s₀ ≤ min ((#(M₁ s₀) : ℝ) / (#B₁ : ℝ)) ((#(M₂ s₀) : ℝ) / (#B₂ : ℝ)) := by
      refine le_min ?_ ?_
      · dsimp [W]
        nlinarith [show (0 : ℝ) ≤ (#(M₁ s₀) : ℝ) / (#B₁ : ℝ) by positivity]
      · dsimp [W]
        nlinarith [show (0 : ℝ) ≤ (#(M₂ s₀) : ℝ) / (#B₂ : ℝ) by positivity]
    exact hαL₀_dom.trans (hWs₀_ge.trans hmin_ge)

/-- **Dependent random choice sifting** (Bloom–Sisask 2023, Lemma 8): for all
$\varepsilon, \delta \in (0, 1)$, there exists a constant $C_{\varepsilon, \delta} \ge 1$ such that
for every finite additive abelian group `G`, every integer $p \ge 1$, all nonempty subsets
$B_1, B_2 \subseteq G$ with $\nu = \mu_{B_1} \circ \mu_{B_2}$, and every subset $A \subseteq G$
with $L := \|\mu_A \circ \mu_A\|_{p(\nu)} > 0$, letting
$S = \{x \in G : (\mu_A \circ \mu_A)(x) > (1 - \varepsilon) L\}$, there exist nonempty subsets
$M_1 \subseteq B_1$ and $M_2 \subseteq B_2$ such that
$\langle \mu_{M_1} \circ \mu_{M_2}, 1_S \rangle \ge 1 - \delta$ and
$\min(|M_1| / |B_1|, |M_2| / |B_2|) \ge
  (\mathbb{E}[1_A] \cdot \min(1, L))^{(C_{\varepsilon, \delta} + 2) p}$. -/
theorem exists_sifted_subsets {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ {G : Type*} [AddCommGroup G] [Fintype G]
      {B₁ B₂ : Finset G}, B₁.Nonempty → B₂.Nonempty →
      ∀ {A : Finset G} {p : ℕ}, 1 ≤ p →
      0 < expectLpNormWeighted (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
        (diffConv (normalizedIndicator A) (normalizedIndicator A)) →
      ∃ M₁ ⊆ B₁, ∃ M₂ ⊆ B₂, M₁.Nonempty ∧ M₂.Nonempty ∧
        1 - δ ≤ expectInner
          (diffConv (normalizedIndicator M₁) (normalizedIndicator M₂))
          (indicatorFun (Finset.univ.filter fun x : G ↦
            (1 - ε) * expectLpNormWeighted
              (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
              (diffConv (normalizedIndicator A) (normalizedIndicator A)) <
              diffConv (normalizedIndicator A) (normalizedIndicator A) x)) ∧
        ((𝔼 x : G, indicatorFun A x) * min 1 (expectLpNormWeighted
            (diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)) p
            (diffConv (normalizedIndicator A) (normalizedIndicator A)))) ^ ((C + 2) * p) ≤
          min ((#M₁ : ℝ) / (#B₁ : ℝ)) ((#M₂ : ℝ) / (#B₂ : ℝ)) := by
  classical
  set m : ℕ := ⌈4 / (ε * δ)⌉₊ + 1
  set C₂ : ℕ := ⌈2 / (ε * δ)⌉₊ + 1
  refine ⟨2 * m + 2 * C₂, by positivity, ?_⟩
  intro G _ _ B₁ B₂ hB₁ hB₂ A p hp hL
  set ν : G → ℝ := diffConv (normalizedIndicator B₁) (normalizedIndicator B₂)
  set f : G → ℝ := diffConv (normalizedIndicator A) (normalizedIndicator A)
  set L : ℝ := expectLpNormWeighted ν p f
  obtain ⟨_, hν_nn, hν_exp, hf_nn⟩ :
      IsProbDist ν ∧ (∀ x : G, 0 ≤ ν x) ∧ (𝔼 x : G, ν x = 1) ∧ (∀ x : G, 0 ≤ f x) :=
    diffConv_normalized_basics hB₁ hB₂ A
  have hG_ne : Nonempty G := ⟨hB₁.choose⟩
  have hA : A.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    have hp_ne : p ≠ 0 := by omega
    intro hemp
    have hf0 : f = 0 := by
      ext x
      simp [f, hemp, diffConv_apply, normalizedIndicator_apply]
    have hL0 : L = 0 := by
      have h0 : 𝔼 x : G, ν x * |f x| ^ p = 0 := by
        simp [hf0, hp_ne]
      dsimp only [L]
      rw [expectLpNormWeighted_def, h0]
      exact Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hp_ne))
    linarith
  have hB₁_pos : (0 : ℝ) < #B₁ := Nat.cast_pos.mpr hB₁.card_pos
  have hB₂_pos : (0 : ℝ) < #B₂ := Nat.cast_pos.mpr hB₂.card_pos
  set α : ℝ := 𝔼 x : G, indicatorFun A x
  have hα_eq : α = (#A : ℝ) / Fintype.card G := expect_indicatorFun A
  have hα_pos : 0 < α := by
    have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
    have hG_pos : (0 : ℝ) < Fintype.card G :=
      Nat.cast_pos.mpr (@Fintype.card_pos G _ hG_ne)
    rw [hα_eq]
    exact div_pos hA_pos hG_pos
  have hf_le_inv : ∀ x : G, f x ≤ α⁻¹ := by
    intro x
    have hinv_eq : (Fintype.card G : ℝ) / (#A : ℝ) = α⁻¹ := by
      rw [hα_eq, inv_div]
    calc
      f x = 𝔼 y : G, normalizedIndicator A y * normalizedIndicator A (x + y) :=
          diffConv_apply _ _ x
      _ ≤ 𝔼 y : G, normalizedIndicator A y * α⁻¹ :=
          Finset.expect_le_expect fun y _ ↦ mul_le_mul_of_nonneg_left
            (hinv_eq ▸ normalizedIndicator_le_div (x + y)) (normalizedIndicator_nonneg A y)
      _ = (𝔼 y : G, normalizedIndicator A y) * α⁻¹ :=
          (Finset.expect_mul Finset.univ (normalizedIndicator A) α⁻¹).symm
      _ = α⁻¹ := by rw [expect_normalizedIndicator_eq_one hA, one_mul]
  have hL_le_inv : L ≤ α⁻¹ := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hLp_le : 𝔼 x : G, ν x * |f x| ^ p ≤ (α⁻¹) ^ p := by
      calc
        𝔼 x : G, ν x * |f x| ^ p
          = 𝔼 x : G, ν x * f x ^ p := Finset.expect_congr rfl fun x _ ↦ by
              rw [abs_of_nonneg (hf_nn x)]
        _ ≤ 𝔼 x : G, ν x * (α⁻¹) ^ p := Finset.expect_le_expect fun x _ ↦
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (hf_nn x) (hf_le_inv x) p) (hν_nn x)
        _ = (𝔼 x : G, ν x) * (α⁻¹) ^ p :=
              (Finset.expect_mul Finset.univ ν ((α⁻¹) ^ p)).symm
        _ = (α⁻¹) ^ p := by rw [hν_exp, one_mul]
    have hnn : 0 ≤ 𝔼 x : G, ν x * |f x| ^ p := by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν_nn x) (by positivity))
        (Nat.cast_nonneg _)
    calc
      L = (𝔼 x : G, ν x * |f x| ^ p) ^ ((p : ℝ)⁻¹) := expectLpNormWeighted_def ν p f
      _ ≤ ((α⁻¹) ^ p) ^ ((p : ℝ)⁻¹) := Real.rpow_le_rpow hnn hLp_le (inv_nonneg.mpr hp_pos.le)
      _ = α⁻¹ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hα_pos.le),
            mul_inv_cancel₀ hp_pos.ne', Real.rpow_one]
  set L₀ : ℝ := min 1 L
  have hαL_le_one : α * L ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hL_le_inv hα_pos.le
    rwa [mul_inv_cancel₀ hα_pos.ne'] at this
  have hαL₀_le_one : α * L₀ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (min_le_right 1 L) hα_pos.le).trans hαL_le_one
  by_cases hclose : 1 - ε * δ / (4 * (p : ℝ)) ≤ α * L₀
  · refine ⟨B₁, Finset.Subset.rfl, B₂, Finset.Subset.rfl, hB₁, hB₂, ?_, ?_⟩
    · exact sifting_close_case hε0 hε1 hδ0 hδ1 hB₁ hB₂ hp hL hα_pos hf_le_inv hclose
    · rw [div_self hB₁_pos.ne', div_self hB₂_pos.ne', min_self]
      exact pow_le_one₀ (by positivity) hαL₀_le_one
  · push Not at hclose
    exact sifting_far_case hε0 hε1 hδ0 hB₁ hB₂ hp hL hα_eq hα_pos hαL₀_le_one hclose

end AddChar

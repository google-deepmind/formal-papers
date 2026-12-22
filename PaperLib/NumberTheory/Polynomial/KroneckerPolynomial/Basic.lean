module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Kronecker Polynomials, Divisibility Criteria, and Borwein Multiples

This module develops the theory of Kronecker polynomials (monic integer polynomials whose complex
roots lie in the closed unit disk), Kronecker's theorem on roots of unity, cyclotomic
factorization, the divisibility characterization of Kronecker polynomials with nonzero constant
term, restricted-coefficient integer polynomials (including Newman and Borwein polynomials), and
lacunary Borwein multiples of cyclotomic products and Kronecker polynomials.

## Main definitions

- `PaperLib.Polynomial.IsKronecker`: monic integer polynomials whose complex roots lie in the
  closed unit disk.
- `PaperLib.Polynomial.HasCoeffsIn`: nonzero polynomials over a semiring whose coefficients up to
  the natural degree lie in a given subset.
- `PaperLib.Polynomial.IsBorweinPoly`: nonzero integer polynomials with coefficients in
  `{-1, 0, 1}` and nonzero constant term.
- `PaperLib.Polynomial.IsNewmanPoly`: nonzero integer polynomials with coefficients in `{0, 1}`
  and constant term `1`.

## Main results

- `PaperLib.Polynomial.isKronecker_def`, `PaperLib.Polynomial.isKronecker_iff`,
  `PaperLib.Polynomial.IsKronecker.monic`, `PaperLib.Polynomial.IsKronecker.ne_zero`,
  `PaperLib.Polynomial.IsKronecker.norm_le_one_of_isRoot`, `PaperLib.Polynomial.isKronecker_one`,
  `PaperLib.Polynomial.isKronecker_X`, `PaperLib.Polynomial.IsKronecker.mul`,
  `PaperLib.Polynomial.IsKronecker.pow`, `PaperLib.Polynomial.isKronecker_prod`,
  `PaperLib.Polynomial.isKronecker_cyclotomic`, `PaperLib.Polynomial.isKronecker_X_pow_sub_one`,
  `PaperLib.Polynomial.IsKronecker.of_monic_dvd`, `PaperLib.Polynomial.isKronecker_X_sub_one`,
  `PaperLib.Polynomial.not_isKronecker_X_sub_two`: API, closure, and witness lemmas for
  Kronecker polynomials.
- `PaperLib.Polynomial.IsKronecker.exists_pow_eq_one_of_aeval_eq_zero`,
  `PaperLib.Polynomial.IsKronecker.isPrimitiveRoot_of_aeval_eq_zero`: Kronecker's theorem that
  every nonzero complex root of a Kronecker polynomial is a root of unity.
- `PaperLib.Polynomial.IsKronecker.exists_eq_X_pow_mul_prod_cyclotomic`,
  `PaperLib.Polynomial.IsKronecker.exists_eq_prod_cyclotomic`: cyclotomic factorization of
  Kronecker polynomials in `ℤ[X]`.
- `PaperLib.Polynomial.cyclotomic_dvd_comp_X_pow`, `PaperLib.Polynomial.isKronecker_tfae`,
  `PaperLib.Polynomial.not_X_dvd_X_pow_sub_one_pow`: cyclotomic power-composition divisibility and
  the equivalence between being a Kronecker polynomial, dividing `K.comp (X ^ t)` for some
  `t > 1`, and dividing `(X ^ N - 1) ^ s` for some `N > 1`, `s ≥ 1` (for monic `K : ℤ[X]` with
  `K.coeff 0 ≠ 0`), together with a sharpness witness at `K = X`.
- `PaperLib.Polynomial.hasCoeffsIn_def`, `PaperLib.Polynomial.hasCoeffsIn_iff`,
  `PaperLib.Polynomial.isBorweinPoly_def`, `PaperLib.Polynomial.isBorweinPoly_iff`,
  `PaperLib.Polynomial.isNewmanPoly_def`, `PaperLib.Polynomial.isNewmanPoly_iff`,
  `PaperLib.Polynomial.IsNewmanPoly.isBorweinPoly`: API, closure, and witness lemmas for
  restricted-coefficient, Borwein, and Newman polynomials.
- `PaperLib.Polynomial.prod_X_pow_sub_one_eq_sum_powerset`,
  `PaperLib.Polynomial.monic_prod_X_pow_sub_one`,
  `PaperLib.Polynomial.isBorweinPoly_prod_X_pow_sub_one`: powerset expansion and Borwein property
  for strictly lacunary products `∏ s, (X ^ N s - 1)`.
- `PaperLib.Polynomial.prod_cyclotomic_pow_dvd_prod_X_pow_sub_one`,
  `PaperLib.Polynomial.exists_borwein_prod_X_pow_sub_one_of_prod_cyclotomic_pow`,
  `PaperLib.Polynomial.IsKronecker.exists_dvd_isBorweinPoly`,
  `PaperLib.Polynomial.not_exists_isBorweinPoly_of_coeff_zero_eq_zero`: explicit lacunary Borwein
  multiples of cyclotomic products and of Kronecker polynomials with nonzero constant term, with
  sharpness at zero constant term.

## References

- L. Kronecker, *Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten*, Journal für die
  reine und angewandte Mathematik (1857), DOI: `10.1515/crll.1857.53.173`.
- S. Lang, *Algebra*, Springer (2002), DOI: `10.1007/978-1-4613-0041-0`.
- P. Borwein, *Computational Excursions in Analysis and Number Theory*, Springer (2002),
  DOI: `10.1007/978-0-387-21652-2`.
- E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  DOI: `10.1017/cbo9780511542879`.
- G. Everest and T. Ward, *Heights of Polynomials and Entropy in Algebraic Dynamics*, Springer
  (1999), DOI: `10.1007/978-1-4471-3898-3`.
- P. Borwein, T. Erdélyi, and G. Kós, *Littlewood-Type Problems on [0,1]*, Proceedings of the
  London Mathematical Society (1999), DOI: `10.1112/s0024611599011831`.
- A. M. Odlyzko and B. Poonen, *Zeros of polynomials with 0, 1 coefficients*, L'Enseignement
  Mathématique (1993), DOI: `10.5169/seals-60430`.
* Katie Anders, Madeline Locus Dawsey, Bruce Reznick, Simone Sisneros-Thiry, *Representations of
  integers as quotients of sums of distinct powers of three*, arXiv:2308.07252 (2023) (source
  licensed under CC BY 4.0).

## Tags

Kronecker polynomial, cyclotomic polynomial, root of unity, Borwein polynomial, Newman polynomial
-/

public section

open Polynomial

namespace PaperLib.Polynomial

/-! ### Kronecker Polynomials and Kronecker's Theorem -/

section Kronecker

/-- A polynomial $K \in \mathbb{Z}[X]$ is a **Kronecker polynomial** if it is monic and every
complex root $z \in \mathbb{C}$ of $K$ satisfies $\|z\| \le 1$. -/
def IsKronecker (K : ℤ[X]) : Prop :=
  K.Monic ∧ ∀ z : ℂ, K.aeval z = 0 → ‖z‖ ≤ 1

/-- Unfolding equation for `PaperLib.Polynomial.IsKronecker`. -/
theorem isKronecker_def (K : ℤ[X]) :
    IsKronecker K ↔ K.Monic ∧ ∀ z : ℂ, K.aeval z = 0 → ‖z‖ ≤ 1 := Iff.rfl

/-- Characterization of `PaperLib.Polynomial.IsKronecker` in terms of `Polynomial.IsRoot` of the
complex image polynomial. -/
theorem isKronecker_iff (K : ℤ[X]) :
    IsKronecker K ↔ K.Monic ∧ ∀ z : ℂ, (K.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≤ 1 := by
  simp only [isKronecker_def, IsRoot.def, aeval_def, eval₂_eq_eval_map]
  rfl

/-- Every Kronecker polynomial is monic. -/
theorem IsKronecker.monic {K : ℤ[X]} (hK : IsKronecker K) : K.Monic := hK.1

/-- Every Kronecker polynomial is nonzero. -/
theorem IsKronecker.ne_zero {K : ℤ[X]} (hK : IsKronecker K) : K ≠ 0 := hK.monic.ne_zero

/-- Every complex root of a Kronecker polynomial lies in the closed unit disk. -/
theorem IsKronecker.norm_le_one_of_aeval_eq_zero {K : ℤ[X]} (hK : IsKronecker K)
    {z : ℂ} (hz : K.aeval z = 0) : ‖z‖ ≤ 1 := hK.2 z hz

/-- Every complex root of the image of a Kronecker polynomial in $\mathbb{C}[X]$ lies in the
closed unit disk. -/
theorem IsKronecker.norm_le_one_of_isRoot {K : ℤ[X]} (hK : IsKronecker K)
    {z : ℂ} (hz : (K.map (Int.castRingHom ℂ)).IsRoot z) : ‖z‖ ≤ 1 :=
  (isKronecker_iff K).mp hK |>.2 z hz

/-- The constant polynomial $1$ is a Kronecker polynomial. -/
@[simp]
theorem isKronecker_one : IsKronecker (1 : ℤ[X]) := by
  refine ⟨monic_one, fun z hz ↦ ?_⟩
  simp at hz

/-- The indeterminate $X$ is a Kronecker polynomial. -/
@[simp]
theorem isKronecker_X : IsKronecker (X : ℤ[X]) := by
  refine ⟨monic_X, fun z hz ↦ ?_⟩
  simp only [aeval_X] at hz
  simp [hz]

/-- The product of two Kronecker polynomials is a Kronecker polynomial. -/
theorem IsKronecker.mul {K₁ K₂ : ℤ[X]} (h₁ : IsKronecker K₁) (h₂ : IsKronecker K₂) :
    IsKronecker (K₁ * K₂) := by
  refine ⟨h₁.monic.mul h₂.monic, fun z hz ↦ ?_⟩
  rw [map_mul, mul_eq_zero] at hz
  rcases hz with h | h
  · exact h₁.norm_le_one_of_aeval_eq_zero h
  · exact h₂.norm_le_one_of_aeval_eq_zero h

/-- Any natural-number power of a Kronecker polynomial is a Kronecker polynomial. -/
theorem IsKronecker.pow {K : ℤ[X]} (hK : IsKronecker K) (n : ℕ) : IsKronecker (K ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact ih.mul hK

/-- Any finite product of Kronecker polynomials is a Kronecker polynomial. -/
theorem isKronecker_prod {ι : Type*} {s : Finset ι} {f : ι → ℤ[X]}
    (hf : ∀ i ∈ s, IsKronecker (f i)) : IsKronecker (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every monic divisor of a Kronecker polynomial is a Kronecker polynomial. -/
theorem IsKronecker.of_monic_dvd {K P : ℤ[X]} (hP : IsKronecker P) (hK : K.Monic)
    (hdvd : K ∣ P) : IsKronecker K := by
  refine ⟨hK, fun z hz ↦ hP.norm_le_one_of_aeval_eq_zero ?_⟩
  obtain ⟨Q, rfl⟩ := hdvd
  simp [hz]

/-- For every $n > 0$, the binomial polynomial $X^n - 1$ is a Kronecker polynomial. -/
theorem isKronecker_X_pow_sub_one {n : ℕ} (hn : 0 < n) : IsKronecker (X ^ n - 1 : ℤ[X]) := by
  refine ⟨monic_X_pow_sub_C 1 hn.ne', fun z hz ↦ ?_⟩
  simp only [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at hz
  have hnorm : ‖z‖ ^ n = 1 := by
    rw [← norm_pow, hz, norm_one]
  have hle : ‖z‖ ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hpow : (1 : ℝ) < ‖z‖ ^ n := one_lt_pow₀ hgt hn.ne'
    linarith
  exact hle

/-- Every cyclotomic polynomial $\Phi_n \in \mathbb{Z}[X]$ is a Kronecker polynomial. -/
@[simp]
theorem isKronecker_cyclotomic (n : ℕ) : IsKronecker (cyclotomic n ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (isKronecker_X_pow_sub_one hn).of_monic_dvd (cyclotomic.monic n ℤ)
      (cyclotomic.dvd_X_pow_sub_one n ℤ)

/-- **Kronecker's theorem**: every nonzero complex root of a Kronecker polynomial is a root of
unity. -/
theorem IsKronecker.exists_pow_eq_one_of_aeval_eq_zero {K : ℤ[X]} (hK : IsKronecker K)
    {z : ℂ} (hz : K.aeval z = 0) (hz0 : z ≠ 0) : ∃ n > 0, z ^ n = 1 := by
  have hz_int : IsIntegral ℤ z := ⟨K, hK.monic, hz⟩
  let L := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  let : NumberField L :=
    { to_charZero := L.charZero
      to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hz_int.tower_top }
  let y : L := ⟨z, IntermediateField.mem_adjoin_simple_self ℚ z⟩
  suffices ∃ (n : ℕ), 0 < n ∧ y ^ n = 1 by
    obtain ⟨n, hn0, hn1⟩ := this
    exact ⟨n, hn0, congrArg (algebraMap L ℂ) hn1⟩
  have hy0 : y ≠ 0 := Subtype.coe_ne_coe.mp hz0
  have hcomm (ψ : L →+* ℂ) : ψ (K.aeval y) = K.aeval (ψ y) := by
    conv_rhs => rw [← map_id (p := K)]
    exact K.map_aeval_eq_aeval_map (by ext; simp) y
  have hy_root : K.aeval y = 0 := by
    apply FaithfulSMul.algebraMap_injective L ℂ
    rw [map_zero, hcomm (algebraMap L ℂ)]
    exact hz
  have hy_int : IsIntegral ℤ y := ⟨K, hK.monic, hy_root⟩
  have h_emb : ∀ φ : L →+* ℂ, ‖φ y‖ ≤ 1 := by
    intro φ
    refine hK.norm_le_one_of_aeval_eq_zero ?_
    rw [← hcomm φ, hy_root, map_zero]
  obtain ⟨n, hn0, hn1⟩ :=
    NumberField.Embeddings.pow_eq_one_of_norm_le_one (x := y) L ℂ hy0 hy_int h_emb
  exact ⟨n, hn0, hn1⟩

/-- Every nonzero complex root of a Kronecker polynomial is a primitive $n$-th root of unity for
some $n > 0$. -/
theorem IsKronecker.isPrimitiveRoot_of_aeval_eq_zero {K : ℤ[X]} (hK : IsKronecker K)
    {z : ℂ} (hz : K.aeval z = 0) (hz0 : z ≠ 0) : ∃ n > 0, IsPrimitiveRoot z n := by
  obtain ⟨n, hn0, hn1⟩ := hK.exists_pow_eq_one_of_aeval_eq_zero hz hz0
  exact IsPrimitiveRoot.exists_pos hn1 hn0.ne'

/-- **Cyclotomic factorization of Kronecker polynomials**: every Kronecker polynomial factors in
$\mathbb{Z}[X]$ as $X^r \prod_{d \in S} \Phi_d(X)^{b(d)}$ for some $r \in \mathbb{N}$, a finite
set $S$ of positive integers, and positive multiplicities $b(d) > 0$ for $d \in S$. -/
theorem IsKronecker.exists_eq_X_pow_mul_prod_cyclotomic {K : ℤ[X]} (hK : IsKronecker K) :
    ∃ (r : ℕ) (S : Finset ℕ) (b : ℕ → ℕ),
      0 ∉ S ∧ (∀ d ∈ S, 0 < b d) ∧ K = X ^ r * ∏ d ∈ S, cyclotomic d ℤ ^ b d := by
  classical
  induction hdeg : K.natDegree using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨0, ∅, fun _ ↦ 0, by simp, by simp, ?_⟩
      simpa using eq_one_of_monic_natDegree_zero hK.monic hdeg
    · by_cases hX : X ∣ K
      · obtain ⟨Q, rfl⟩ := hX
        have hQ_monic : Q.Monic := monic_X.of_mul_monic_left hK.monic
        have hQ_kron : IsKronecker Q := hK.of_monic_dvd hQ_monic ⟨X, mul_comm X Q⟩
        have hQ_deg : Q.natDegree < n := by
          rw [← hdeg, natDegree_mul X_ne_zero hQ_monic.ne_zero, natDegree_X]
          omega
        obtain ⟨r, S, b, hS0, hbpos, hQeq⟩ := ih Q.natDegree hQ_deg hQ_kron rfl
        refine ⟨r + 1, S, b, hS0, hbpos, ?_⟩
        rw [hQeq, pow_succ', mul_assoc]
      · have hdegC : (K.map (Int.castRingHom ℂ)).degree ≠ 0 := by
          rw [degree_map_eq_of_injective (Int.castRingHom ℂ).injective_int]
          intro h0
          have hnd : K.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr (le_of_eq h0)
          omega
        obtain ⟨z, hz_eval⟩ :=
          Splits.exists_eval_eq_zero (IsAlgClosed.splits (K.map (Int.castRingHom ℂ))) hdegC
        have hz : K.aeval z = 0 := by
          simpa [aeval_def, eval₂_eq_eval_map] using hz_eval
        have hz0 : z ≠ 0 := by
          intro h0
          apply hX
          rw [X_dvd_iff]
          have hc0 : (K.coeff 0 : ℂ) = 0 := by
            simpa [h0, aeval_def, eval₂_at_zero] using hz
          exact Int.cast_eq_zero.mp hc0
        obtain ⟨m, hmpos, hprim⟩ := hK.isPrimitiveRoot_of_aeval_eq_zero hz hz0
        have hz_int : IsIntegral ℤ z := ⟨K, hK.monic, hz⟩
        have hcyc_dvd : cyclotomic m ℤ ∣ K := by
          rw [cyclotomic_eq_minpoly hprim hmpos]
          exact minpoly.isIntegrallyClosed_dvd hz_int hz
        obtain ⟨Q, rfl⟩ := hcyc_dvd
        have hQ_monic : Q.Monic := (cyclotomic.monic m ℤ).of_mul_monic_left hK.monic
        have hQ_kron : IsKronecker Q :=
          hK.of_monic_dvd hQ_monic ⟨cyclotomic m ℤ, mul_comm (cyclotomic m ℤ) Q⟩
        have hcyc_deg : 0 < (cyclotomic m ℤ).natDegree := by
          rw [natDegree_cyclotomic]
          exact Nat.totient_pos.mpr hmpos
        have hQ_deg : Q.natDegree < n := by
          rw [← hdeg, natDegree_mul (cyclotomic_ne_zero m ℤ) hQ_monic.ne_zero]
          omega
        obtain ⟨r, S, b, hS0, hbpos, hQeq⟩ := ih Q.natDegree hQ_deg hQ_kron rfl
        by_cases hmS : m ∈ S
        · refine ⟨r, S, Function.update b m (b m + 1), hS0, ?_, ?_⟩
          · intro d hd
            by_cases hdm : d = m
            · subst hdm; simp
            · rw [Function.update_of_ne hdm]; exact hbpos d hd
          · rw [hQeq]
            have hprod :
                ∏ d ∈ S, cyclotomic d ℤ ^ Function.update b m (b m + 1) d =
                  cyclotomic m ℤ * ∏ d ∈ S, cyclotomic d ℤ ^ b d := by
              rw [← Finset.mul_prod_erase _ _ hmS, ← Finset.mul_prod_erase _ _ hmS]
              simp only [Function.update_self, pow_succ', mul_assoc]
              congr 2
              refine Finset.prod_congr rfl fun d hd ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hd)]
            rw [hprod]
            ring
        · refine ⟨r, insert m S, Function.update b m 1, ?_, ?_, ?_⟩
          · simp [hmpos.ne, hS0]
          · intro d hd
            rcases Finset.mem_insert.mp hd with rfl | hdS
            · simp
            · have hdm : d ≠ m := fun h ↦ hmS (h ▸ hdS)
              rw [Function.update_of_ne hdm]
              exact hbpos d hdS
          · rw [hQeq, Finset.prod_insert hmS]
            have hprod :
                ∏ d ∈ S, cyclotomic d ℤ ^ Function.update b m 1 d =
                  ∏ d ∈ S, cyclotomic d ℤ ^ b d := by
              refine Finset.prod_congr rfl fun d hd ↦ ?_
              have hdm : d ≠ m := fun h ↦ hmS (h ▸ hd)
              rw [Function.update_of_ne hdm]
            rw [Function.update_self, pow_one, hprod]
            ring

/-- Every Kronecker polynomial with nonzero constant term factors in $\mathbb{Z}[X]$ as a finite
product of positive powers of cyclotomic polynomials. -/
theorem IsKronecker.exists_eq_prod_cyclotomic {K : ℤ[X]} (hK : IsKronecker K)
    (hK0 : K.coeff 0 ≠ 0) :
    ∃ (S : Finset ℕ) (b : ℕ → ℕ),
      0 ∉ S ∧ (∀ d ∈ S, 0 < b d) ∧ K = ∏ d ∈ S, cyclotomic d ℤ ^ b d := by
  obtain ⟨r, S, b, hS0, hbpos, hKeq⟩ := hK.exists_eq_X_pow_mul_prod_cyclotomic
  have hr : r = 0 := by
    by_contra hr0
    have hX : X ∣ K := by
      rw [hKeq]
      exact dvd_mul_of_dvd_left (dvd_pow_self X hr0) _
    exact hK0 (X_dvd_iff.mp hX)
  subst hr
  exact ⟨S, b, hS0, hbpos, by simpa using hKeq⟩

/-- Positive witness: $X - 1$ is a Kronecker polynomial. -/
theorem isKronecker_X_sub_one : IsKronecker (X - 1 : ℤ[X]) := by
  simpa using isKronecker_X_pow_sub_one Nat.one_pos

/-- Negative witness: $X - 2$ is not a Kronecker polynomial, since its root $2$ has norm $2 > 1$.
-/
theorem not_isKronecker_X_sub_two : ¬ IsKronecker (X - 2 : ℤ[X]) := by
  intro h
  have hroot : (X - 2 : ℤ[X]).aeval (2 : ℂ) = 0 := by
    rw [map_sub, aeval_X, map_ofNat, sub_self]
  have hle := h.norm_le_one_of_aeval_eq_zero hroot
  norm_num at hle

end Kronecker

/-! ### Divisibility Characterization of Kronecker Polynomials -/

section Divisibility

/-- If $d > 0$, $t \ge 1$, and $d \mid (t - 1)$, then $\Phi_d(X)$ divides $\Phi_d(X^t)$ in
$\mathbb{Z}[X]$. -/
theorem cyclotomic_dvd_comp_X_pow {d t : ℕ} (hd : 0 < d) (ht : 1 ≤ t) (hdvd : d ∣ t - 1) :
    cyclotomic d ℤ ∣ (cyclotomic d ℤ).comp (X ^ t) := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hprim : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd.ne'
  have hζ_int : IsIntegral ℤ ζ :=
    ⟨X ^ d - 1, monic_X_pow_sub_C 1 hd.ne', by simp [hprim.pow_eq_one]⟩
  have hζ_pow : ζ ^ t = ζ := by
    obtain ⟨k, hk⟩ := hdvd
    have ht_eq : t = d * k + 1 := by omega
    rw [ht_eq, pow_succ, pow_mul, hprim.pow_eq_one, one_pow, one_mul]
  rw [cyclotomic_eq_minpoly hprim hd]
  apply minpoly.isIntegrallyClosed_dvd hζ_int
  rw [aeval_comp, aeval_X_pow, hζ_pow, ← cyclotomic_eq_minpoly hprim hd,
    aeval_def, eval₂_eq_eval_map, map_cyclotomic]
  exact hprim.isRoot_cyclotomic hd

/-- **Divisibility characterization of Kronecker polynomials**: for a monic integer polynomial
$K \in \mathbb{Z}[X]$ with $K(0) \neq 0$, the following are equivalent:
1. $K$ is a Kronecker polynomial;
2. there exists an integer $t > 1$ such that $K(X) \mid K(X^t)$;
3. there exist integers $N > 1$ and $s \ge 1$ such that $K(X) \mid (X^N - 1)^s$. -/
theorem isKronecker_tfae {K : ℤ[X]} (hK : K.Monic) (hK0 : K.coeff 0 ≠ 0) :
    List.TFAE
      [ IsKronecker K,
        ∃ t : ℕ, 1 < t ∧ K ∣ K.comp (X ^ t),
        ∃ N s : ℕ, 1 < N ∧ 1 ≤ s ∧ K ∣ (X ^ N - 1) ^ s ] := by
  have h12 : IsKronecker K → ∃ t : ℕ, 1 < t ∧ K ∣ K.comp (X ^ t) := by
    intro hKron
    obtain ⟨S, b, hS0, -, hKeq⟩ := hKron.exists_eq_prod_cyclotomic hK0
    set L : ℕ := S.lcm id
    have hL_ne : L ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨d, hdS, hd0⟩ := h0
      exact hS0 (hd0 ▸ hdS)
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
    refine ⟨L + 1, by omega, ?_⟩
    rw [hKeq, prod_comp]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun d hd ↦ ?_
    rw [pow_comp]
    refine pow_dvd_pow_of_dvd ?_ (b d)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hS0 (h0 ▸ hd)
    have hd_dvd : d ∣ L := Finset.dvd_lcm hd
    exact cyclotomic_dvd_comp_X_pow hd_pos (by omega) (by simpa using hd_dvd)
  have h21 : (∃ t : ℕ, 1 < t ∧ K ∣ K.comp (X ^ t)) → IsKronecker K := by
    rintro ⟨t, ht, hdvd⟩
    refine ⟨hK, fun z hz ↦ ?_⟩
    have hz0 : z ≠ 0 := by
      intro h0
      have hc0 : (K.coeff 0 : ℂ) = 0 := by
        simpa [h0, aeval_def, eval₂_at_zero] using hz
      exact hK0 (Int.cast_eq_zero.mp hc0)
    have hstep : ∀ w : ℂ, K.aeval w = 0 → K.aeval (w ^ t) = 0 := by
      intro w hw
      obtain ⟨Q, hQ⟩ := hdvd
      have hcomp : (K.comp (X ^ t)).aeval w = 0 := by
        rw [hQ, map_mul, hw, zero_mul]
      simpa [aeval_comp] using hcomp
    have hpow_root : ∀ m : ℕ, K.aeval (z ^ (t ^ m)) = 0 := by
      intro m
      induction m with
      | zero => simpa using hz
      | succ m ih =>
        rw [pow_succ, pow_mul]
        exact hstep _ ih
    have hKC_ne : K.map (Int.castRingHom ℂ) ≠ 0 :=
      (hK.map (Int.castRingHom ℂ)).ne_zero
    let R : Finset ℂ := (K.map (Int.castRingHom ℂ)).roots.toFinset
    have hmaps : ∀ m : ℕ, z ^ (t ^ m) ∈ R := by
      intro m
      rw [Multiset.mem_toFinset, mem_roots hKC_ne, IsRoot.def]
      simpa [aeval_def, eval₂_eq_eval_map] using hpow_root m
    let f : ℕ → R := fun m ↦ ⟨z ^ (t ^ m), hmaps m⟩
    obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
    have hzeq : z ^ (t ^ a) = z ^ (t ^ b) := congrArg Subtype.val hfab
    have hnorm_eq : ∀ u v : ℕ, u < v → z ^ (t ^ u) = z ^ (t ^ v) → ‖z‖ ≤ 1 := by
      intro u v huv huv_eq
      have hpow_lt : t ^ u < t ^ v := Nat.pow_lt_pow_right ht huv
      have hdiff_pos : 0 < t ^ v - t ^ u := Nat.sub_pos_of_lt hpow_lt
      have hmul : z ^ (t ^ u) * z ^ (t ^ v - t ^ u) = z ^ (t ^ u) * 1 := by
        rw [← pow_add, Nat.add_sub_of_le hpow_lt.le, mul_one, huv_eq]
      have hunit : z ^ (t ^ v - t ^ u) = 1 :=
        mul_left_cancel₀ (pow_ne_zero _ hz0) hmul
      have hnorm_pow : ‖z‖ ^ (t ^ v - t ^ u) = 1 := by
        rw [← norm_pow, hunit, norm_one]
      by_contra hgt
      push Not at hgt
      have hlt : (1 : ℝ) < ‖z‖ ^ (t ^ v - t ^ u) := one_lt_pow₀ hgt hdiff_pos.ne'
      linarith
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact hnorm_eq a b hlt hzeq
    · exact hnorm_eq b a hgt hzeq.symm
  have h13 : IsKronecker K → ∃ N s : ℕ, 1 < N ∧ 1 ≤ s ∧ K ∣ (X ^ N - 1) ^ s := by
    intro hKron
    obtain ⟨S, b, hS0, -, hKeq⟩ := hKron.exists_eq_prod_cyclotomic hK0
    set L : ℕ := S.lcm id
    have hL_ne : L ≠ 0 := by
      intro h0
      rw [Finset.lcm_eq_zero_iff] at h0
      obtain ⟨d, hdS, hd0⟩ := h0
      exact hS0 (hd0 ▸ hdS)
    have hL_pos : 0 < L := Nat.pos_of_ne_zero hL_ne
    set N : ℕ := 2 * L
    set s : ℕ := max 1 (S.sup b)
    have hN_pos : 0 < N := by omega
    refine ⟨N, s, by omega, le_max_left 1 _, ?_⟩
    rw [hKeq]
    have hsub : S ⊆ N.divisors := by
      intro d hd
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Finset.dvd_lcm hd) (dvd_mul_left L 2), hN_pos.ne'⟩
    have hprod_dvd : (∏ d ∈ S, cyclotomic d ℤ) ∣ X ^ N - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one hN_pos ℤ]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hpow_dvd : (∏ d ∈ S, cyclotomic d ℤ ^ b d) ∣ (∏ d ∈ S, cyclotomic d ℤ) ^ s := by
      rw [← Finset.prod_pow]
      refine Finset.prod_dvd_prod_of_dvd _ _ fun d hd ↦ ?_
      exact pow_dvd_pow _ (le_trans (Finset.le_sup hd) (le_max_right 1 _))
    exact dvd_trans hpow_dvd (pow_dvd_pow_of_dvd hprod_dvd s)
  have h31 : (∃ N s : ℕ, 1 < N ∧ 1 ≤ s ∧ K ∣ (X ^ N - 1) ^ s) → IsKronecker K := by
    rintro ⟨N, s, hN, -, hdvd⟩
    exact ((isKronecker_X_pow_sub_one (by omega)).pow s).of_monic_dvd hK hdvd
  tfae_have 1 → 2 := h12
  tfae_have 2 → 1 := h21
  tfae_have 1 → 3 := h13
  tfae_have 3 → 1 := h31
  tfae_finish

/-- Sharpness witness for the nonzero constant term hypothesis in
`PaperLib.Polynomial.isKronecker_tfae`: the Kronecker polynomial $X$ does not divide
$(X^N - 1)^s$ for any $N > 0$ and $s \in \mathbb{N}$. -/
theorem not_X_dvd_X_pow_sub_one_pow {N s : ℕ} (hN : 0 < N) : ¬ (X : ℤ[X]) ∣ (X ^ N - 1) ^ s := by
  intro hdvd
  have hc0 : ((X ^ N - 1 : ℤ[X]) ^ s).coeff 0 = 0 := X_dvd_iff.mp hdvd
  rw [coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_pow, eval_X, eval_one,
    zero_pow hN.ne', zero_sub] at hc0
  exact pow_ne_zero s (by norm_num : (-1 : ℤ) ≠ 0) hc0

end Divisibility

/-! ### Restricted-Coefficient, Borwein, and Newman Polynomials -/

section RestrictedCoeffs

/-- A nonzero polynomial $p \in R[X]$ **has coefficients in** a set $D \subseteq R$ if every
coefficient of degree at most $\mathrm{natDegree}(p)$ belongs to $D$. -/
def HasCoeffsIn {R : Type*} [Semiring R] (D : Set R) (p : R[X]) : Prop :=
  p ≠ 0 ∧ ∀ k ≤ p.natDegree, p.coeff k ∈ D

/-- Unfolding equation for `PaperLib.Polynomial.HasCoeffsIn`. -/
theorem hasCoeffsIn_def {R : Type*} [Semiring R] (D : Set R) (p : R[X]) :
    HasCoeffsIn D p ↔ p ≠ 0 ∧ ∀ k ≤ p.natDegree, p.coeff k ∈ D := Iff.rfl

/-- Characterization of `PaperLib.Polynomial.HasCoeffsIn` using `Finset.range`. -/
theorem hasCoeffsIn_iff {R : Type*} [Semiring R] (D : Set R) (p : R[X]) :
    HasCoeffsIn D p ↔ p ≠ 0 ∧ ∀ k ∈ Finset.range (p.natDegree + 1), p.coeff k ∈ D := by
  simp only [hasCoeffsIn_def, Finset.mem_range, Nat.lt_succ_iff]

/-- Every polynomial satisfying `PaperLib.Polynomial.HasCoeffsIn` is nonzero. -/
theorem HasCoeffsIn.ne_zero {R : Type*} [Semiring R] {D : Set R} {p : R[X]}
    (hp : HasCoeffsIn D p) : p ≠ 0 := hp.1

/-- Every coefficient of index at most `p.natDegree` lies in `D`. -/
theorem HasCoeffsIn.coeff_mem {R : Type*} [Semiring R] {D : Set R} {p : R[X]}
    (hp : HasCoeffsIn D p) {k : ℕ} (hk : k ≤ p.natDegree) : p.coeff k ∈ D := hp.2 k hk

/-- When $0 \in D$, every coefficient of a polynomial with coefficients in $D$ lies in $D$. -/
theorem HasCoeffsIn.coeff_mem_of_zero_mem {R : Type*} [Semiring R] {D : Set R} {p : R[X]}
    (hp : HasCoeffsIn D p) (h0 : (0 : R) ∈ D) (k : ℕ) : p.coeff k ∈ D := by
  by_cases hk : k ≤ p.natDegree
  · exact hp.coeff_mem hk
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hk)]
    exact h0

/-- When $0 \in D$, `PaperLib.Polynomial.HasCoeffsIn D p` is equivalent to $p \neq 0$ and all
coefficients lying in $D$. -/
theorem hasCoeffsIn_iff_of_zero_mem {R : Type*} [Semiring R] {D : Set R} (h0 : (0 : R) ∈ D)
    (p : R[X]) : HasCoeffsIn D p ↔ p ≠ 0 ∧ ∀ k, p.coeff k ∈ D :=
  ⟨fun hp ↦ ⟨hp.ne_zero, hp.coeff_mem_of_zero_mem h0⟩,
    fun ⟨hp0, hcoeff⟩ ↦ ⟨hp0, fun k _ ↦ hcoeff k⟩⟩

/-- Monotonicity of `PaperLib.Polynomial.HasCoeffsIn` with respect to the coefficient set. -/
theorem HasCoeffsIn.mono {R : Type*} [Semiring R] {D₁ D₂ : Set R} {p : R[X]}
    (hp : HasCoeffsIn D₁ p) (h : D₁ ⊆ D₂) : HasCoeffsIn D₂ p :=
  ⟨hp.ne_zero, fun _ hk ↦ h (hp.coeff_mem hk)⟩

/-- Positive witness: over a nontrivial semiring, the polynomial $1$ has coefficients in any set
containing $1$. -/
theorem hasCoeffsIn_one {R : Type*} [Semiring R] [Nontrivial R] {D : Set R} (h1 : (1 : R) ∈ D) :
    HasCoeffsIn D (1 : R[X]) := by
  refine ⟨one_ne_zero, fun k hk ↦ ?_⟩
  rw [natDegree_one, Nat.le_zero] at hk
  subst hk
  simpa using h1

/-- Negative witness: the zero polynomial never satisfies `PaperLib.Polynomial.HasCoeffsIn`. -/
theorem not_hasCoeffsIn_zero {R : Type*} [Semiring R] (D : Set R) :
    ¬ HasCoeffsIn D (0 : R[X]) := fun h ↦ h.ne_zero rfl

/-- Nonzero negative witness: a nonzero constant polynomial $C(a)$ with $a \notin D$ does not
have coefficients in $D$. -/
theorem not_hasCoeffsIn_C_of_not_mem {R : Type*} [Semiring R] {D : Set R} {a : R}
    (ha : a ∉ D) : ¬ HasCoeffsIn D (C a) := fun h ↦ ha (by simpa using h.coeff_mem (Nat.zero_le _))

/-- A **Borwein polynomial** is a nonzero integer polynomial with all coefficients in $\{-1, 0, 1\}$
and nonzero constant term. -/
def IsBorweinPoly (p : ℤ[X]) : Prop :=
  HasCoeffsIn ({-1, 0, 1} : Set ℤ) p ∧ p.coeff 0 ≠ 0

/-- Unfolding equation for `PaperLib.Polynomial.IsBorweinPoly`. -/
theorem isBorweinPoly_def (p : ℤ[X]) :
    IsBorweinPoly p ↔ HasCoeffsIn ({-1, 0, 1} : Set ℤ) p ∧ p.coeff 0 ≠ 0 := Iff.rfl

/-- Explicit coefficient characterization of `PaperLib.Polynomial.IsBorweinPoly`. -/
theorem isBorweinPoly_iff (p : ℤ[X]) :
    IsBorweinPoly p ↔ (∀ k, p.coeff k = -1 ∨ p.coeff k = 0 ∨ p.coeff k = 1) ∧ p.coeff 0 ≠ 0 := by
  have h0 : (0 : ℤ) ∈ ({-1, 0, 1} : Set ℤ) := by simp
  rw [isBorweinPoly_def, hasCoeffsIn_iff_of_zero_mem h0]
  constructor
  · rintro ⟨⟨-, hcoeff⟩, hc0⟩
    refine ⟨fun k ↦ ?_, hc0⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcoeff k
  · rintro ⟨hcoeff, hc0⟩
    refine ⟨⟨?_, fun k ↦ ?_⟩, hc0⟩
    · intro hp0
      rw [hp0, coeff_zero] at hc0
      exact hc0 rfl
    · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcoeff k

/-- Every Borwein polynomial is nonzero. -/
theorem IsBorweinPoly.ne_zero {p : ℤ[X]} (hp : IsBorweinPoly p) : p ≠ 0 := hp.1.ne_zero

/-- Every Borwein polynomial has nonzero constant term. -/
theorem IsBorweinPoly.coeff_zero_ne_zero {p : ℤ[X]} (hp : IsBorweinPoly p) : p.coeff 0 ≠ 0 := hp.2

/-- Every coefficient of a Borwein polynomial belongs to $\{-1, 0, 1\}$. -/
theorem IsBorweinPoly.coeff_mem {p : ℤ[X]} (hp : IsBorweinPoly p) (k : ℕ) :
    p.coeff k ∈ ({-1, 0, 1} : Set ℤ) :=
  hp.1.coeff_mem_of_zero_mem (by simp) k

/-- Every coefficient of a Borwein polynomial has absolute value at most $1$. -/
theorem IsBorweinPoly.abs_coeff_le_one {p : ℤ[X]} (hp : IsBorweinPoly p) (k : ℕ) :
    |p.coeff k| ≤ 1 := by
  rcases (isBorweinPoly_iff p).mp hp |>.1 k with h | h | h <;> simp [h]

/-- The constant polynomial $1$ is a Borwein polynomial. -/
@[simp]
theorem isBorweinPoly_one : IsBorweinPoly (1 : ℤ[X]) := by
  refine ⟨hasCoeffsIn_one (by simp), by simp⟩

/-- Positive witness: $X - 1$ is a Borwein polynomial. -/
theorem isBorweinPoly_X_sub_one : IsBorweinPoly (X - 1 : ℤ[X]) := by
  rw [isBorweinPoly_iff]
  refine ⟨fun k ↦ ?_, by simp⟩
  rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]

/-- Negative witness: $X$ is not a Borwein polynomial because its constant term vanishes. -/
theorem not_isBorweinPoly_X : ¬ IsBorweinPoly (X : ℤ[X]) := by
  intro h
  exact h.coeff_zero_ne_zero (by simp)

/-- Negative witness: the constant polynomial $2$ is not a Borwein polynomial. -/
theorem not_isBorweinPoly_C_two : ¬ IsBorweinPoly (C 2 : ℤ[X]) := by
  intro h
  have hmem := h.coeff_mem 0
  simp at hmem

/-- A **Newman polynomial** is a nonzero integer polynomial with all coefficients in $\{0, 1\}$
and constant term $1$. -/
def IsNewmanPoly (p : ℤ[X]) : Prop :=
  HasCoeffsIn ({0, 1} : Set ℤ) p ∧ p.coeff 0 = 1

/-- Unfolding equation for `PaperLib.Polynomial.IsNewmanPoly`. -/
theorem isNewmanPoly_def (p : ℤ[X]) :
    IsNewmanPoly p ↔ HasCoeffsIn ({0, 1} : Set ℤ) p ∧ p.coeff 0 = 1 := Iff.rfl

/-- Explicit coefficient characterization of `PaperLib.Polynomial.IsNewmanPoly`. -/
theorem isNewmanPoly_iff (p : ℤ[X]) :
    IsNewmanPoly p ↔ (∀ k, p.coeff k = 0 ∨ p.coeff k = 1) ∧ p.coeff 0 = 1 := by
  have h0 : (0 : ℤ) ∈ ({0, 1} : Set ℤ) := by simp
  rw [isNewmanPoly_def, hasCoeffsIn_iff_of_zero_mem h0]
  constructor
  · rintro ⟨⟨-, hcoeff⟩, hc0⟩
    refine ⟨fun k ↦ ?_, hc0⟩
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcoeff k
  · rintro ⟨hcoeff, hc0⟩
    refine ⟨⟨?_, fun k ↦ ?_⟩, hc0⟩
    · intro hp0
      rw [hp0, coeff_zero] at hc0
      exact zero_ne_one hc0
    · simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hcoeff k

/-- Every Newman polynomial is nonzero. -/
theorem IsNewmanPoly.ne_zero {p : ℤ[X]} (hp : IsNewmanPoly p) : p ≠ 0 := hp.1.ne_zero

/-- Every Newman polynomial has constant term $1$. -/
theorem IsNewmanPoly.coeff_zero_eq_one {p : ℤ[X]} (hp : IsNewmanPoly p) : p.coeff 0 = 1 := hp.2

/-- Every coefficient of a Newman polynomial belongs to $\{0, 1\}$. -/
theorem IsNewmanPoly.coeff_mem {p : ℤ[X]} (hp : IsNewmanPoly p) (k : ℕ) :
    p.coeff k ∈ ({0, 1} : Set ℤ) :=
  hp.1.coeff_mem_of_zero_mem (by simp) k

/-- Every Newman polynomial is a Borwein polynomial. -/
theorem IsNewmanPoly.isBorweinPoly {p : ℤ[X]} (hp : IsNewmanPoly p) : IsBorweinPoly p := by
  refine ⟨hp.1.mono ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  · rw [hp.coeff_zero_eq_one]; exact one_ne_zero

/-- The constant polynomial $1$ is a Newman polynomial. -/
@[simp]
theorem isNewmanPoly_one : IsNewmanPoly (1 : ℤ[X]) :=
  ⟨hasCoeffsIn_one (by simp), by simp⟩

/-- Positive witness: $X + 1$ is a Newman polynomial. -/
theorem isNewmanPoly_X_add_one : IsNewmanPoly (X + 1 : ℤ[X]) := by
  rw [isNewmanPoly_iff]
  refine ⟨fun k ↦ ?_, by simp⟩
  rcases k with _ | _ | k <;> simp [coeff_X, coeff_one]

/-- Negative witness: $X - 1$ is not a Newman polynomial because its constant term is $-1$. -/
theorem not_isNewmanPoly_X_sub_one : ¬ IsNewmanPoly (X - 1 : ℤ[X]) := by
  intro h
  have hc0 := h.coeff_zero_eq_one
  simp at hc0

/-- Negative witness: $X$ is not a Newman polynomial because its constant term is $0$. -/
theorem not_isNewmanPoly_X : ¬ IsNewmanPoly (X : ℤ[X]) := by
  intro h
  have hc0 := h.coeff_zero_eq_one
  simp at hc0

end RestrictedCoeffs

/-! ### Lacunary Borwein Multiples of Cyclotomic Products and Kronecker Polynomials -/

section BorweinMultiples

/-- Powerset expansion of a finite product of binomials $\prod_{s=0}^{n-1} (X^{N_s} - 1)$ over
any commutative ring. -/
theorem prod_X_pow_sub_one_eq_sum_powerset {R : Type*} [CommRing R] {n : ℕ} (N : Fin n → ℕ) :
    ∏ s : Fin n, (X ^ N s - 1 : R[X]) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        C ((-1 : R) ^ (n - A.card)) * X ^ (∑ s ∈ A, N s) := by
  have hsub :
      ∏ s : Fin n, (X ^ N s - 1 : R[X]) =
        ∏ s : Fin n, (X ^ N s + (-1 : R[X])) := by
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    ring
  rw [hsub, Finset.prod_add]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hcard : (Finset.univ \ A).card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hA), Finset.card_univ, Fintype.card_fin]
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_const, hcard, mul_comm]
  congr 1
  simp [map_pow]

/-- A finite product $\prod_{s=0}^{n-1} (X^{N_s} - 1)$ with all exponents positive is monic. -/
theorem monic_prod_X_pow_sub_one {R : Type*} [CommRing R] {n : ℕ} {N : Fin n → ℕ}
    (hpos : ∀ s : Fin n, 0 < N s) :
    (∏ s : Fin n, (X ^ N s - 1 : R[X])).Monic :=
  monic_prod_of_monic _ _ fun s _ ↦ monic_X_pow_sub_C 1 (hpos s).ne'

/-- Strictly lacunary sequences have distinct subset sums. -/
private lemma subset_sum_injective_of_lacunary {n : ℕ} {N : Fin n → ℕ}
    (hN : ∀ s : Fin n, (∑ i : Fin n, if i < s then N i else 0) < N s) :
    Function.Injective (fun A : Finset (Fin n) ↦ ∑ s ∈ A, N s) := by
  classical
  intro A B hAB
  by_contra hne
  have hsd_ne : (symmDiff A B).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    exact hne (symmDiff_eq_bot.mp h0)
  let m : Fin n := (symmDiff A B).max' hsd_ne
  have hm_mem : m ∈ symmDiff A B := Finset.max'_mem _ hsd_ne
  have hlt_eq : ∀ i : Fin n, m < i → (i ∈ A ↔ i ∈ B) := by
    intro i hi
    have hnot : i ∉ symmDiff A B := fun hmem ↦ not_le_of_gt hi (Finset.le_max' _ i hmem)
    rw [Finset.mem_symmDiff] at hnot
    tauto
  have htop_eq : A.filter (fun i ↦ m < i) = B.filter (fun i ↦ m < i) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hiA, hmi⟩; exact ⟨(hlt_eq i hmi).mp hiA, hmi⟩
    · rintro ⟨hiB, hmi⟩; exact ⟨(hlt_eq i hmi).mpr hiB, hmi⟩
  have hsplit (T : Finset (Fin n)) :
      ∑ i ∈ T, N i = ∑ i ∈ T.filter (fun i ↦ i ≤ m), N i + ∑ i ∈ T.filter (fun i ↦ m < i), N i := by
    have hcomp : T.filter (fun i ↦ ¬ i ≤ m) = T.filter (fun i ↦ m < i) := by
      ext i; simp [not_le]
    rw [← hcomp, Finset.sum_filter_add_sum_filter_not]
  have hlow_eq :
      ∑ i ∈ A.filter (fun i ↦ i ≤ m), N i = ∑ i ∈ B.filter (fun i ↦ i ≤ m), N i := by
    have h : ∑ i ∈ A, N i = ∑ i ∈ B, N i := hAB
    rw [hsplit A, hsplit B, htop_eq] at h
    exact Nat.add_right_cancel h
  have hcontra :
      ∀ X Y : Finset (Fin n),
        m ∈ X → m ∉ Y →
        ∑ i ∈ X.filter (fun i ↦ i ≤ m), N i = ∑ i ∈ Y.filter (fun i ↦ i ≤ m), N i →
        False := by
    intro X Y hmX hmY hXY
    have hge : N m ≤ ∑ i ∈ X.filter (fun i ↦ i ≤ m), N i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_filter.mpr ⟨hmX, le_rfl⟩)
    have hsub : Y.filter (fun i ↦ i ≤ m) ⊆ Finset.univ.filter (fun i : Fin n ↦ i < m) := by
      intro i hi
      obtain ⟨hiY, him⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, lt_of_le_of_ne him ?_⟩
      intro hEq
      exact hmY (hEq ▸ hiY)
    have hle :
        ∑ i ∈ Y.filter (fun i ↦ i ≤ m), N i ≤
          ∑ i : Fin n, if i < m then N i else 0 := by
      calc
        ∑ i ∈ Y.filter (fun i ↦ i ≤ m), N i
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i < m), N i :=
              Finset.sum_le_sum_of_subset hsub
        _ = ∑ i : Fin n, if i < m then N i else 0 := Finset.sum_filter _ _
    have hlt := hN m
    omega
  rw [Finset.mem_symmDiff] at hm_mem
  rcases hm_mem with ⟨hmA, hmB⟩ | ⟨hmB, hmA⟩
  · exact hcontra A B hmA hmB hlow_eq
  · exact hcontra B A hmB hmA hlow_eq.symm

/-- If $N : \mathrm{Fin}\ n \to \mathbb{N}$ is strictly lacunary, meaning
$\sum_{i < s} N(i) < N(s)$ for every $s$, then $\prod_{s} (X^{N(s)} - 1)$ is a Borwein polynomial.
-/
theorem isBorweinPoly_prod_X_pow_sub_one {n : ℕ} {N : Fin n → ℕ}
    (hN : ∀ s : Fin n, (∑ i : Fin n, if i < s then N i else 0) < N s) :
    IsBorweinPoly (∏ s : Fin n, (X ^ N s - 1 : ℤ[X])) := by
  classical
  have hpos : ∀ s : Fin n, 0 < N s := fun s ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (hN s)
  have hinj := subset_sum_injective_of_lacunary hN
  rw [isBorweinPoly_iff]
  constructor
  · intro k
    rw [prod_X_pow_sub_one_eq_sum_powerset, finsetSum_coeff]
    have hterm :
        ∀ A ∈ (Finset.univ : Finset (Fin n)).powerset,
          (C ((-1 : ℤ) ^ (n - A.card)) * X ^ (∑ s ∈ A, N s)).coeff k =
            if ∑ s ∈ A, N s = k then (-1 : ℤ) ^ (n - A.card) else 0 := by
      intro A _
      rw [coeff_C_mul, coeff_X_pow]
      by_cases h : ∑ s ∈ A, N s = k
      · simp [h]
      · simp [h, Ne.symm h]
    rw [Finset.sum_congr rfl hterm]
    by_cases hex : ∃ A : Finset (Fin n), ∑ s ∈ A, N s = k
    · obtain ⟨A₀, hA₀⟩ := hex
      have hsingle :
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
            (if ∑ s ∈ A, N s = k then (-1 : ℤ) ^ (n - A.card) else 0) =
              (-1 : ℤ) ^ (n - A₀.card) := by
        rw [Finset.sum_eq_single A₀]
        · simp [hA₀]
        · intro A _ hAne
          have hne : ∑ s ∈ A, N s ≠ k := fun h ↦ hAne (hinj (h.trans hA₀.symm))
          simp [hne]
        · intro hnot
          exact absurd (Finset.mem_powerset.mpr (Finset.subset_univ A₀)) hnot
      rw [hsingle]
      rcases neg_one_pow_eq_or ℤ (n - A₀.card) with h1 | hneg1
      · exact Or.inr (Or.inr h1)
      · exact Or.inl hneg1
    · push Not at hex
      have hzero :
          ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
            (if ∑ s ∈ A, N s = k then (-1 : ℤ) ^ (n - A.card) else 0) = 0 :=
        Finset.sum_eq_zero fun A _ ↦ ite_eq_right (hex A)
      exact Or.inr (Or.inl hzero)
  · rw [coeff_zero_eq_eval_zero, eval_prod]
    have heval : ∀ s : Fin n, eval 0 (X ^ N s - 1 : ℤ[X]) = -1 := by
      intro s
      rw [eval_sub, eval_pow, eval_X, eval_one, zero_pow (hpos s).ne', zero_sub]
    rw [Finset.prod_congr rfl fun s _ ↦ heval s, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact pow_ne_zero n (by norm_num)

/-- Layer-by-layer divisibility of a product of powers of cyclotomic polynomials into a product of
binomials $\prod_{s=0}^{n-1} (X^{N_s} - 1)$ over any commutative ring. -/
theorem prod_cyclotomic_pow_dvd_prod_X_pow_sub_one {R : Type*} [CommRing R]
    {S : Finset ℕ} {b : ℕ → ℕ} {n : ℕ} (hb : ∀ d ∈ S, b d ≤ n)
    {N : Fin n → ℕ} (hN_pos : ∀ s : Fin n, 0 < N s)
    (hN_dvd : ∀ s : Fin n, (S.filter (fun d ↦ s.val + 1 ≤ b d)).lcm id ∣ N s) :
    (∏ d ∈ S, cyclotomic d R ^ b d) ∣ (∏ s : Fin n, (X ^ N s - 1 : R[X])) := by
  have hlayer :
      ∏ d ∈ S, cyclotomic d R ^ b d =
        ∏ s : Fin n, ∏ d ∈ S.filter (fun d ↦ s.val + 1 ≤ b d), cyclotomic d R := by
    calc
      ∏ d ∈ S, cyclotomic d R ^ b d
          = ∏ d ∈ S, ∏ s : Fin n, if s.val + 1 ≤ b d then cyclotomic d R else 1 := by
              refine Finset.prod_congr rfl fun d hd ↦ ?_
              rw [← Finset.prod_filter, Finset.prod_const]
              congr 1
              have hcard :
                  (Finset.univ.filter (fun s : Fin n ↦ s.val + 1 ≤ b d)).card = b d := by
                have hbij :
                    (Finset.univ.filter (fun s : Fin n ↦ s.val + 1 ≤ b d)).card =
                      (Finset.range (b d)).card := by
                  refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
                  · intro s hs
                    rw [Finset.mem_filter] at hs
                    exact Finset.mem_range.mpr (Nat.lt_of_succ_le hs.2)
                  · intro s₁ _ s₂ _ hEq
                    exact Fin.ext hEq
                  · intro k hk
                    have hkb : k < b d := Finset.mem_range.mp hk
                    refine ⟨⟨k, lt_of_lt_of_le hkb (hb d hd)⟩, ?_, rfl⟩
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_le_of_lt hkb⟩
                rw [hbij, Finset.card_range]
              exact hcard.symm
      _ = ∏ s : Fin n, ∏ d ∈ S, if s.val + 1 ≤ b d then cyclotomic d R else 1 :=
            Finset.prod_comm
      _ = ∏ s : Fin n, ∏ d ∈ S.filter (fun d ↦ s.val + 1 ≤ b d), cyclotomic d R := by
            refine Finset.prod_congr rfl fun s _ ↦ ?_
            exact (Finset.prod_filter _ _).symm
  rw [hlayer]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun s _ ↦ ?_
  rw [← prod_cyclotomic_eq_X_pow_sub_one (hN_pos s) R]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun d hd ↦ ?_
  exact Nat.mem_divisors.mpr ⟨dvd_trans (Finset.dvd_lcm hd) (hN_dvd s), (hN_pos s).ne'⟩

/-- Recursive construction of a strictly lacunary sequence of multiples of `L : ℕ → ℕ`, tracking
`(N k, ∑ i ≤ k, N i)`. -/
private def lacunaryMultiplePair (L : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (L 0, L 0)
  | k + 1 =>
    let prevSum := (lacunaryMultiplePair L k).2
    let next := (prevSum / L (k + 1) + 1) * L (k + 1)
    (next, prevSum + next)

private lemma lacunaryMultiplePair_snd_eq_sum (L : ℕ → ℕ) (k : ℕ) :
    (lacunaryMultiplePair L k).2 = ∑ i ∈ Finset.range (k + 1), (lacunaryMultiplePair L i).1 := by
  induction k with
  | zero => simp [lacunaryMultiplePair]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

private lemma lacunaryMultiplePair_dvd (L : ℕ → ℕ) (k : ℕ) :
    L k ∣ (lacunaryMultiplePair L k).1 := by
  cases k with
  | zero => exact dvd_refl (L 0)
  | succ k => exact dvd_mul_left (L (k + 1)) _

private lemma lacunaryMultiplePair_sum_lt (L : ℕ → ℕ) (hL : ∀ k, 0 < L k) (k : ℕ) :
    (∑ i ∈ Finset.range k, (lacunaryMultiplePair L i).1) < (lacunaryMultiplePair L k).1 := by
  cases k with
  | zero => simpa [lacunaryMultiplePair] using hL 0
  | succ k =>
    rw [← lacunaryMultiplePair_snd_eq_sum]
    dsimp only [lacunaryMultiplePair]
    rw [mul_comm]
    exact Nat.lt_mul_div_succ _ (hL (k + 1))

/-- Every finite product of powers of cyclotomic polynomials $\prod_{d \in S} \Phi_d(X)^{b(d)}$
with $0 \notin S$ divides a monic Borwein polynomial of the form
$\prod_{s=0}^{n-1} (X^{N_s} - 1)$, where $n = \sup_{d \in S} b(d)$, $N_0 = L_0$, each $N_s$ is a
multiple of $L_s := \mathrm{lcm}\{d \in S : s + 1 \le b(d)\}$, and the sequence $N$ is strictly
lacunary. -/
theorem exists_borwein_prod_X_pow_sub_one_of_prod_cyclotomic_pow
    {S : Finset ℕ} {b : ℕ → ℕ} (hS : 0 ∉ S) :
    ∃ N : Fin (S.sup b) → ℕ,
      (∀ h : 0 < S.sup b, N ⟨0, h⟩ = (S.filter (fun d ↦ 1 ≤ b d)).lcm id) ∧
      (∀ s : Fin (S.sup b), (S.filter (fun d ↦ s.val + 1 ≤ b d)).lcm id ∣ N s) ∧
      (∀ s : Fin (S.sup b), (∑ i : Fin (S.sup b), if i < s then N i else 0) < N s) ∧
      (∏ s : Fin (S.sup b), (X ^ N s - 1 : ℤ[X])).Monic ∧
      IsBorweinPoly (∏ s : Fin (S.sup b), (X ^ N s - 1 : ℤ[X])) ∧
      (∏ d ∈ S, cyclotomic d ℤ ^ b d) ∣ (∏ s : Fin (S.sup b), (X ^ N s - 1 : ℤ[X])) := by
  let L : ℕ → ℕ := fun k ↦ (S.filter (fun d ↦ k + 1 ≤ b d)).lcm id
  have hL_pos : ∀ k : ℕ, 0 < L k := by
    intro k
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    rw [Finset.lcm_eq_zero_iff] at h0
    obtain ⟨d, hd, hd0⟩ := h0
    exact hS (hd0 ▸ (Finset.mem_filter.mp hd).1)
  let N : Fin (S.sup b) → ℕ := fun s ↦ (lacunaryMultiplePair L s.val).1
  have hN_dvd : ∀ s : Fin (S.sup b), L s.val ∣ N s := fun s ↦ lacunaryMultiplePair_dvd L s.val
  have hN_lac : ∀ s : Fin (S.sup b), (∑ i : Fin (S.sup b), if i < s then N i else 0) < N s := by
    intro s
    have hsum_eq :
        (∑ i : Fin (S.sup b), if i < s then N i else 0) =
          ∑ k ∈ Finset.range s.val, (lacunaryMultiplePair L k).1 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext hEq
      · intro k hk
        have hks : k < s.val := Finset.mem_range.mp hk
        refine ⟨⟨k, lt_trans hks s.isLt⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩
      · intro i _
        rfl
    rw [hsum_eq]
    exact lacunaryMultiplePair_sum_lt L hL_pos s.val
  have hN_pos : ∀ s : Fin (S.sup b), 0 < N s :=
    fun s ↦ Nat.lt_of_le_of_lt (Nat.zero_le _) (hN_lac s)
  refine ⟨N, fun _ ↦ rfl, hN_dvd, hN_lac,
    monic_prod_X_pow_sub_one hN_pos,
    isBorweinPoly_prod_X_pow_sub_one hN_lac,
    prod_cyclotomic_pow_dvd_prod_X_pow_sub_one (fun d hd ↦ Finset.le_sup hd) hN_pos hN_dvd⟩

/-- Every Kronecker polynomial with nonzero constant term divides a monic Borwein polynomial. -/
theorem IsKronecker.exists_dvd_isBorweinPoly {K : ℤ[X]} (hK : IsKronecker K)
    (hK0 : K.coeff 0 ≠ 0) :
    ∃ B : ℤ[X], B.Monic ∧ IsBorweinPoly B ∧ K ∣ B := by
  obtain ⟨S, b, hS0, -, rfl⟩ := hK.exists_eq_prod_cyclotomic hK0
  obtain ⟨N, -, -, -, hmonic, hBor, hdvd⟩ :=
    exists_borwein_prod_X_pow_sub_one_of_prod_cyclotomic_pow (b := b) hS0
  exact ⟨∏ s : Fin (S.sup b), (X ^ N s - 1), hmonic, hBor, hdvd⟩

/-- Sharpness witness for the nonzero constant term hypothesis in
`PaperLib.Polynomial.IsKronecker.exists_dvd_isBorweinPoly`: a polynomial with zero constant term
cannot divide any Borwein polynomial. -/
theorem not_exists_isBorweinPoly_of_coeff_zero_eq_zero {K : ℤ[X]} (hK0 : K.coeff 0 = 0) :
    ¬ ∃ B : ℤ[X], IsBorweinPoly B ∧ K ∣ B := by
  rintro ⟨B, hB, Q, rfl⟩
  apply hB.coeff_zero_ne_zero
  rw [mul_coeff_zero, hK0, zero_mul]

end BorweinMultiples

end PaperLib.Polynomial

module

public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Laurent
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary

import Mathlib.Tactic.LinearCombination

/-!
# Extended Complete Homogeneous Symmetric Laurent Polynomials

This module develops the extended complete homogeneous symmetric Laurent polynomials `hsymmFinset`
and `hsymmLaurent` in `AddMonoidAlgebra R (Fin n →₀ ℤ)` at arbitrary integer degrees `k : ℤ`
(together with integer-indexed elementary symmetric Laurent polynomials `esymmFinset` and
`esymmLaurent`), establishing their negative-degree extension, gap vanishing, reciprocity, full `ℤ`
Pascal deletion recurrence, prefix–suffix decomposition, and explicit Hankel-type elementary
symmetric matrix inverse.

## Main declarations

- `TauCeti.hsymmFinset`, `TauCeti.hsymmLaurent`: extended complete homogeneous symmetric Laurent
  polynomials on a variable subset `S : Finset (Fin n)` and in all `n` variables at `k : ℤ`.
- `TauCeti.hsymmFinset_eq_zero_of_neg_lt`, `TauCeti.hsymmLaurent_eq_zero_of_neg_lt`: vanishing in
  the negative gap `-#S < k < 0` (respectively `-n < k < 0`).
- `TauCeti.hsymmFinset_reciprocity`, `TauCeti.hsymmLaurent_reciprocity`: negative-degree
  reciprocity `h_k(S) = (-1)^{#S + 1} (∏_{j ∈ S} X_j⁻¹) h_{-k - #S}(X⁻¹)`.
- `TauCeti.hsymmFinset_insert`: Pascal deletion recurrence
  `h_k(insert i S) = h_k(S) + X_i h_{k - 1}(insert i S)` for nonempty `S`, `i ∉ S`, and all `k : ℤ`.
- `TauCeti.hsymmLaurent_eq_sum_suffix_mul_prefix` and
  `TauCeti.hsymmSuffixMatrix_mul_hsymmPrefixHankel`: prefix–suffix convolution decomposition of
  `hsymmLaurent` and its matrix product identity.
- `TauCeti.hsymmNegHankel_mul_esymmSignedHankel`, `TauCeti.esymmSignedHankel_mul_hsymmNegHankel`,
  `TauCeti.esymmSignedHankel_eq_mul`: explicit inverse of `(h_{-1 - i - j})_{i, j}` via signed
  elementary symmetric polynomials and its two-factor suffix/prefix decomposition.

## References

* Darij Grinberg, *The Pelletier-Ressayre hidden symmetry for Littlewood-Richardson
  coefficients*, arXiv:2008.06128 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace TauCeti

open Finset MvPolynomial

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

/-- The extended complete homogeneous symmetric Laurent polynomial `h_k(S)` on a subset of
variables `S : Finset (Fin n)` at an arbitrary integer degree `k : ℤ`:
- for `0 ≤ k`, `∑_{γ ∈ piAntidiag S k.toNat} ∏_{j ∈ S} X_j^{γ_j}`;
- for `k < 0` with `S` nonempty and `k ≤ -#S`,
  `(-1)^{#S + 1} ∑_{γ ∈ piAntidiag S (-k - #S).toNat} ∏_{j ∈ S} X_j^{-γ_j - 1}`;
- otherwise `0`. -/
noncomputable def hsymmFinset (S : Finset (Fin n)) (k : ℤ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  if 0 ≤ k then
    ∑ γ ∈ Finset.piAntidiag S k.toNat, ∏ j ∈ S, laurentVar (R := R) j (γ j : ℤ)
  else if S.Nonempty ∧ k ≤ -(#S : ℤ) then
    ((-1 : R) ^ (#S + 1)) •
      ∑ γ ∈ Finset.piAntidiag S (-k - (#S : ℤ)).toNat,
        ∏ j ∈ S, laurentVar (R := R) j (-(γ j : ℤ) - 1)
  else 0

/-- Unfolding lemma for `hsymmFinset`. -/
theorem hsymmFinset_def (S : Finset (Fin n)) (k : ℤ) :
    hsymmFinset (R := R) S k =
      if 0 ≤ k then
        ∑ γ ∈ Finset.piAntidiag S k.toNat, ∏ j ∈ S, laurentVar (R := R) j (γ j : ℤ)
      else if S.Nonempty ∧ k ≤ -(#S : ℤ) then
        ((-1 : R) ^ (#S + 1)) •
          ∑ γ ∈ Finset.piAntidiag S (-k - (#S : ℤ)).toNat,
            ∏ j ∈ S, laurentVar (R := R) j (-(γ j : ℤ) - 1)
      else 0 :=
  rfl

variable (n R) in
/-- The extended complete homogeneous symmetric Laurent polynomial `h_k(X_0, ..., X_{n-1})` in all
`n` variables `Fin n` at an arbitrary integer degree `k : ℤ`. -/
noncomputable def hsymmLaurent (k : ℤ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  hsymmFinset (Finset.univ : Finset (Fin n)) k

variable (n R) in
/-- Unfolding lemma for `hsymmLaurent`. -/
theorem hsymmLaurent_def (k : ℤ) :
    hsymmLaurent n R k = hsymmFinset (Finset.univ : Finset (Fin n)) k :=
  rfl

/-- Positive-degree expansion of `hsymmFinset` (`0 ≤ k`). -/
theorem hsymmFinset_of_nonneg (S : Finset (Fin n)) {k : ℤ} (hk : 0 ≤ k) :
    hsymmFinset (R := R) S k =
      ∑ γ ∈ Finset.piAntidiag S k.toNat, ∏ j ∈ S, laurentVar (R := R) j (γ j : ℤ) := by
  rw [hsymmFinset_def, ite_eq_left hk]

/-- Negative-degree expansion of `hsymmFinset` (`S.Nonempty` and `k ≤ -#S`). -/
theorem hsymmFinset_of_le_neg_card {S : Finset (Fin n)} (hS : S.Nonempty) {k : ℤ}
    (hk : k ≤ -(#S : ℤ)) :
    hsymmFinset (R := R) S k =
      ((-1 : R) ^ (#S + 1)) •
        ∑ γ ∈ Finset.piAntidiag S (-k - (#S : ℤ)).toNat,
          ∏ j ∈ S, laurentVar (R := R) j (-(γ j : ℤ) - 1) := by
  have hk0 : ¬ 0 ≤ k := by
    have hpos : 0 < #S := Finset.card_pos.mpr hS
    omega
  rw [hsymmFinset_def, ite_eq_right hk0, ite_eq_left ⟨hS, hk⟩]

/-- Gap vanishing for `hsymmFinset`: `h_k(S) = 0` whenever `-#S < k < 0`. -/
theorem hsymmFinset_eq_zero_of_neg_lt (S : Finset (Fin n)) {k : ℤ}
    (hk1 : -(#S : ℤ) < k) (hk2 : k < 0) :
    hsymmFinset (R := R) S k = 0 := by
  rw [hsymmFinset_def, ite_eq_right (not_le.mpr hk2), ite_eq_right]
  rintro ⟨_, hle⟩; omega

/-- At degree `0`, `hsymmFinset S 0 = 1`. -/
@[simp, grind =]
theorem hsymmFinset_zero (S : Finset (Fin n)) :
    hsymmFinset (R := R) S 0 = 1 := by
  rw [hsymmFinset_of_nonneg S le_rfl]; simp

/-- On the empty variable subset, `hsymmFinset ∅ k` is `1` at `k = 0` and `0` otherwise. -/
@[simp, grind =]
theorem hsymmFinset_empty (k : ℤ) :
    hsymmFinset (R := R) (∅ : Finset (Fin n)) k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hne : k ≠ 0 := ne_of_lt hk
    rw [ite_eq_right hne, hsymmFinset_def, ite_eq_right (not_le.mpr hk), ite_eq_right]
    rintro ⟨hne_emp, _⟩
    exact Finset.not_nonempty_empty hne_emp
  · simp
  · have hne : k ≠ 0 := ne_of_gt hk
    have hkne : k.toNat ≠ 0 := by omega
    rw [ite_eq_right hne, hsymmFinset_of_nonneg ∅ hk.le, Finset.piAntidiag_empty_of_ne_zero hkne,
      Finset.sum_empty]

/-- Nonnegative-degree expansion of `hsymmLaurent`. -/
theorem hsymmLaurent_of_nonneg {k : ℤ} (hk : 0 ≤ k) :
    hsymmLaurent n R k =
      ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k.toNat,
        ∏ j : Fin n, laurentVar (R := R) j (γ j : ℤ) := by
  rw [hsymmLaurent_def, hsymmFinset_of_nonneg _ hk]

/-- For `0 ≤ k`, `hsymmLaurent n R k` agrees with the canonical Laurent image of
`MvPolynomial.hsymm (Fin n) R k.toNat`. -/
theorem hsymmLaurent_eq_toLaurentAlgHom_hsymm {k : ℤ} (hk : 0 ≤ k) :
    hsymmLaurent n R k = toLaurentAlgHom (MvPolynomial.hsymm (Fin n) R k.toNat) := by
  rw [hsymmLaurent_of_nonneg hk, hsymm_eq_sum_piAntidiag, map_sum]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ (toLaurentAlgHom_X_pow j (γ j)).symm

/-- Natural-degree specialization of `hsymmLaurent_eq_toLaurentAlgHom_hsymm`. -/
theorem hsymmLaurent_natCast (d : ℕ) :
    hsymmLaurent n R d = toLaurentAlgHom (MvPolynomial.hsymm (Fin n) R d) := by
  simpa using hsymmLaurent_eq_toLaurentAlgHom_hsymm (n := n) (R := R) (Nat.cast_nonneg d)

/-- For every `k > -n`, `hsymmLaurent n R k` agrees with `toLaurentAlgHom (hsymmInt (Fin n) R k)`
(both vanish in the gap `-n < k < 0` and agree with `MvPolynomial.hsymm` for `0 ≤ k`). -/
theorem hsymmLaurent_eq_toLaurentAlgHom_hsymmInt {k : ℤ} (hk : -(n : ℤ) < k) :
    hsymmLaurent n R k = toLaurentAlgHom (hsymmInt (Fin n) R k) := by
  by_cases hk0 : 0 ≤ k
  · rw [hsymmLaurent_eq_toLaurentAlgHom_hsymm hk0, hsymmInt_of_nonneg hk0]
  · push Not at hk0
    rw [hsymmLaurent_eq_zero_of_neg_lt hk hk0, hsymmInt_of_neg hk0, map_zero]
where
  /-- Local forward helper before public export below. -/
  hsymmLaurent_eq_zero_of_neg_lt {k : ℤ} (hk1 : -(n : ℤ) < k) (hk2 : k < 0) :
      hsymmLaurent n R k = 0 :=
    hsymmFinset_eq_zero_of_neg_lt Finset.univ (by simpa using hk1) hk2

/-- At degree `0`, `hsymmLaurent n R 0 = 1`. -/
@[simp, grind =]
theorem hsymmLaurent_zero : hsymmLaurent n R 0 = 1 :=
  hsymmFinset_zero Finset.univ

/-- Negative-degree expansion of `hsymmLaurent` (`1 ≤ n` and `k ≤ -n`). -/
theorem hsymmLaurent_of_le_neg (hn : 1 ≤ n) {k : ℤ} (hk : k ≤ -(n : ℤ)) :
    hsymmLaurent n R k =
      ((-1 : R) ^ (n + 1)) •
        ∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) (-k - (n : ℤ)).toNat,
          ∏ j : Fin n, laurentVar (R := R) j (-(γ j : ℤ) - 1) := by
  have hS : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  simpa [hsymmLaurent_def] using hsymmFinset_of_le_neg_card (R := R) hS (by simpa using hk)

/-- **Vanishing in the gap**: for `-n < k < 0`, `hsymmLaurent n R k = 0`. -/
theorem hsymmLaurent_eq_zero_of_neg_lt {k : ℤ} (hk1 : -(n : ℤ) < k) (hk2 : k < 0) :
    hsymmLaurent n R k = 0 :=
  hsymmFinset_eq_zero_of_neg_lt Finset.univ (by simpa using hk1) hk2

/-- Change of coefficient ring preserves `hsymmFinset`. -/
@[simp, grind =]
theorem mapRingHom_hsymmFinset (f : R →+* S) (S_set : Finset (Fin n)) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (hsymmFinset S_set k) = hsymmFinset S_set k := by
  rw [hsymmFinset_def, hsymmFinset_def]
  split_ifs with h1 h2
  · simp [map_sum, map_prod]
  · rw [Algebra.smul_def, map_mul, Algebra.smul_def]
    congr 1
    · change AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f
          (AddMonoidAlgebra.single 0 ((-1 : R) ^ (#S_set + 1))) =
        AddMonoidAlgebra.single 0 ((-1 : S) ^ (#S_set + 1))
      simp
    · simp [map_sum, map_prod]
  · simp

/-- Change of coefficient ring preserves `hsymmLaurent`. -/
@[simp, grind =]
theorem mapRingHom_hsymmLaurent (f : R →+* S) (k : ℤ) :
    AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f (hsymmLaurent n R k) = hsymmLaurent n S k :=
  mapRingHom_hsymmFinset f Finset.univ k

/-- **Reciprocity law for `hsymmFinset`**: on any nonempty subset `S ⊆ Fin n` and for every
`k : ℤ`,
`h_k(S) = (-1)^{#S + 1} • (∏_{j ∈ S} X_j⁻¹) * invertLaurent (h_{-k - #S}(S))`. -/
theorem hsymmFinset_reciprocity {S : Finset (Fin n)} (hS : S.Nonempty) (k : ℤ) :
    hsymmFinset (R := R) S k =
      ((-1 : R) ^ (#S + 1)) •
        ((∏ j ∈ S, laurentVar (R := R) j (-1)) *
          invertLaurent (hsymmFinset (R := R) S (-k - (#S : ℤ)))) := by
  have hcard_pos : 0 < #S := Finset.card_pos.mpr hS
  have hsign_sq : ((-1 : R) ^ (#S + 1)) * ((-1 : R) ^ (#S + 1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  by_cases hk0 : 0 ≤ k
  · have h_dual_le : -k - (#S : ℤ) ≤ -(#S : ℤ) := by omega
    have h_shift : -(-k - (#S : ℤ)) - (#S : ℤ) = k := by omega
    rw [hsymmFinset_of_nonneg S hk0, hsymmFinset_of_le_neg_card hS h_dual_le, h_shift,
      map_smul, map_sum, mul_smul_comm, smul_smul, hsign_sq, one_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [invertLaurent_laurentVar, ← laurentVar_add]
    congr 1; omega
  · push Not at hk0
    by_cases hk_le : k ≤ -(#S : ℤ)
    · have h_dual_nonneg : 0 ≤ -k - (#S : ℤ) := by omega
      rw [hsymmFinset_of_le_neg_card hS hk_le, hsymmFinset_of_nonneg S h_dual_nonneg,
        map_sum, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      rw [map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [invertLaurent_laurentVar, ← laurentVar_add]
      congr 1; omega
    · push Not at hk_le
      have h1 : -(#S : ℤ) < -k - (#S : ℤ) := by omega
      have h2 : -k - (#S : ℤ) < 0 := by omega
      rw [hsymmFinset_eq_zero_of_neg_lt S hk_le hk0,
        hsymmFinset_eq_zero_of_neg_lt S h1 h2, map_zero, mul_zero, smul_zero]

/-- **Reciprocity law for `hsymmLaurent`**: for `1 ≤ n` and all `k : ℤ`,
`h_k(X_0, ..., X_{n-1}) = (-1)^{n + 1} • (∏ i, X_i⁻¹) * invertLaurent (h_{-k - n})`. -/
theorem hsymmLaurent_reciprocity (hn : 1 ≤ n) (k : ℤ) :
    hsymmLaurent n R k =
      ((-1 : R) ^ (n + 1)) •
        ((∏ j : Fin n, laurentVar (R := R) j (-1)) *
          invertLaurent (hsymmLaurent n R (-k - (n : ℤ)))) := by
  have hS : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  simpa [hsymmLaurent_def] using hsymmFinset_reciprocity (R := R) hS k

/-- Single-variable formula: for any `i : Fin n` and `k : ℤ`, `h_k({X_i}) = X_i^k`. -/
@[simp, grind =]
theorem hsymmFinset_singleton (i : Fin n) (k : ℤ) :
    hsymmFinset (R := R) ({i} : Finset (Fin n)) k = laurentVar i k := by
  by_cases hk : 0 ≤ k
  · rw [hsymmFinset_of_nonneg _ hk]
    have huniq : Finset.piAntidiag ({i} : Finset (Fin n)) k.toNat =
        {fun j ↦ if j = i then k.toNat else 0} := by
      ext γ
      simp only [Finset.mem_piAntidiag, Finset.sum_singleton, Finset.mem_singleton]
      refine ⟨fun ⟨hsum, hsupp⟩ ↦ ?_, fun h ↦ by subst h; simp +contextual⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hsum]
      · simp [hj, not_imp_comm.mp (hsupp j) hj]
    rw [huniq, Finset.sum_singleton, Finset.prod_singleton]
    simp [Int.toNat_of_nonneg hk]
  · push Not at hk
    have hle : k ≤ -(#({i} : Finset (Fin n)) : ℤ) := by simp; omega
    rw [hsymmFinset_of_le_neg_card (Finset.singleton_nonempty i) hle]
    simp only [Finset.card_singleton, Nat.reduceAdd, even_two, Even.neg_one_pow, one_smul,
      Nat.cast_one]
    have huniq : Finset.piAntidiag ({i} : Finset (Fin n)) (-k - 1).toNat =
        {fun j ↦ if j = i then (-k - 1).toNat else 0} := by
      ext γ
      simp only [Finset.mem_piAntidiag, Finset.sum_singleton, Finset.mem_singleton]
      refine ⟨fun ⟨hsum, hsupp⟩ ↦ ?_, fun h ↦ by subst h; simp +contextual⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [hsum]
      · simp [hj, not_imp_comm.mp (hsupp j) hj]
    rw [huniq, Finset.sum_singleton, Finset.prod_singleton]
    simp only [↓reduceIte]
    congr 1; omega

private theorem hsymmFinset_insert_nat_succ {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (d : ℕ) :
    hsymmFinset (R := R) (insert i S) ((d + 1 : ℕ) : ℤ) =
      hsymmFinset S ((d + 1 : ℕ) : ℤ) +
        laurentVar i 1 * hsymmFinset (insert i S) (d : ℤ) := by
  classical
  rw [hsymmFinset_of_nonneg _ (Nat.cast_nonneg _), hsymmFinset_of_nonneg _ (Nat.cast_nonneg _),
    hsymmFinset_of_nonneg _ (Nat.cast_nonneg _)]
  simp only [Int.toNat_natCast]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.piAntidiag (insert i S) (d + 1))
    (fun γ ↦ γ i = 0)]
  congr 1
  · refine Finset.sum_nbij' (fun γ ↦ γ) (fun γ ↦ γ) (fun γ hγ ↦ ?_) (fun γ hγ ↦ ?_)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun γ hγ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.sum_insert hi,
        Finset.mem_insert] at hγ ⊢
      refine ⟨by rw [hγ.2, zero_add] at hγ; exact hγ.1.1, fun j hj ↦ ?_⟩
      rcases hγ.1.2 j hj with rfl | hjS
      · exact absurd hγ.2 hj
      · exact hjS
    · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.sum_insert hi,
        Finset.mem_insert] at hγ ⊢
      have hγi : γ i = 0 := not_imp_comm.mp (hγ.2 i) hi
      exact ⟨⟨by rw [hγi, zero_add]; exact hγ.1, fun j hj ↦ Or.inr (hγ.2 j hj)⟩, hγi⟩
    · simp only [Finset.mem_filter] at hγ
      rw [Finset.prod_insert hi, hγ.2, Nat.cast_zero, laurentVar_zero, one_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun γ ↦ Function.update γ i (γ i - 1))
      (fun δ ↦ Function.update δ i (δ i + 1))
      (fun γ hγ ↦ ?_) (fun δ hδ ↦ ?_) (fun γ hγ ↦ ?_) (fun δ _ ↦ ?_) (fun γ hγ ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.sum_insert hi] at hγ ⊢
      have hsum_eq : ∑ j ∈ S, Function.update γ i (γ i - 1) j = ∑ j ∈ S, γ j :=
        Finset.sum_congr rfl fun j hj ↦
          Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj)) _ _
      have hpos : 1 ≤ γ i := Nat.pos_of_ne_zero hγ.2
      refine ⟨by rw [Function.update_self, hsum_eq]; have := hγ.1.1; omega, fun j hj ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; exact Finset.mem_insert_self j S
      · rw [Function.update_of_ne hji] at hj; exact hγ.1.2 j hj
    · simp only [Finset.mem_filter, Finset.mem_piAntidiag, Finset.sum_insert hi] at hδ ⊢
      have hsum_eq : ∑ j ∈ S, Function.update δ i (δ i + 1) j = ∑ j ∈ S, δ j :=
        Finset.sum_congr rfl fun j hj ↦
          Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj)) _ _
      refine ⟨⟨by rw [Function.update_self, hsum_eq]; have := hδ.1; omega, fun j hj ↦ ?_⟩, ?_⟩
      · by_cases hji : j = i
        · subst hji; exact Finset.mem_insert_self j S
        · rw [Function.update_of_ne hji] at hj; exact hδ.2 j hj
      · rw [Function.update_self]; omega
    · simp only [Finset.mem_filter] at hγ
      ext j
      by_cases hji : j = i
      · subst hji; simp; omega
      · simp [hji]
    · ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    · simp only [Finset.mem_filter] at hγ
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Function.update_self]
      have hprod_eq : (∏ j ∈ S, laurentVar (R := R) j (Function.update γ i (γ i - 1) j : ℤ)) =
          ∏ j ∈ S, laurentVar (R := R) j (γ j : ℤ) :=
        Finset.prod_congr rfl fun j hj ↦ by
          rw [Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj))]
      rw [hprod_eq, ← mul_assoc, ← laurentVar_add]
      congr 2; omega

/-- **Pascal deletion recurrence for `hsymmFinset`**: for any nonempty variable subset
`S : Finset (Fin n)`, any `i ∉ S`, and every integer `k : ℤ`,
`h_k(insert i S) = h_k(S) + X_i * h_{k - 1}(insert i S)`. -/
theorem hsymmFinset_insert {S : Finset (Fin n)} (hS : S.Nonempty) {i : Fin n} (hi : i ∉ S)
    (k : ℤ) :
    hsymmFinset (R := R) (insert i S) k =
      hsymmFinset S k + laurentVar i 1 * hsymmFinset (insert i S) (k - 1) := by
  have hcard_ins : #(insert i S) = #S + 1 := Finset.card_insert_of_notMem hi
  have hS_ins : (insert i S).Nonempty := Finset.insert_nonempty i S
  by_cases hk : 1 ≤ k
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = (d + 1 : ℕ) := ⟨(k - 1).toNat, by omega⟩
    have hk1 : (((d + 1 : ℕ) : ℤ) - 1) = (d : ℤ) := by omega
    rw [hk1]
    exact hsymmFinset_insert_nat_succ hi d
  · by_cases hk0 : k = 0
    · subst hk0
      have hneg1 : -( #(insert i S) : ℤ) < (-1 : ℤ) := by
        have := Finset.card_pos.mpr hS; omega
      rw [hsymmFinset_zero, hsymmFinset_zero, zero_sub,
        hsymmFinset_eq_zero_of_neg_lt (insert i S) hneg1 (by omega), mul_zero, add_zero]
    · have hk_neg : k ≤ -1 := by omega
      by_cases hk_gap : -(#S : ℤ) ≤ k
      · have hlhs : hsymmFinset (R := R) (insert i S) k = 0 := by
          refine hsymmFinset_eq_zero_of_neg_lt (insert i S) ?_ (by omega)
          rw [hcard_ins]; push_cast; omega
        rw [hlhs]
        by_cases hk_bot : k = -(#S : ℤ)
        · subst hk_bot
          rw [hsymmFinset_of_le_neg_card hS le_rfl]
          have hle_ins : -(#S : ℤ) - 1 ≤ -(#(insert i S) : ℤ) := by
            rw [hcard_ins]; push_cast; omega
          rw [hsymmFinset_of_le_neg_card hS_ins hle_ins]
          have hsub1 : -(-(#S : ℤ)) - (#S : ℤ) = 0 := by omega
          have hsub2 : -(-(#S : ℤ) - 1) - (#S + 1 : ℕ) = 0 := by push_cast; omega
          simp only [hcard_ins, hsub1, hsub2, Int.toNat_zero, Finset.piAntidiag_zero,
            Finset.sum_singleton, Pi.zero_apply, Nat.cast_zero, neg_zero, zero_sub,
            Finset.prod_insert hi]
          rw [mul_smul_comm, ← mul_assoc, laurentVar_mul_neg_self, one_mul,
            pow_succ (-1 : R) (#S + 1), mul_neg_one, neg_smul, add_neg_cancel]
        · have hrhs1 : hsymmFinset (R := R) S k = 0 :=
            hsymmFinset_eq_zero_of_neg_lt S (by omega) (by omega)
          have hrhs2 : hsymmFinset (R := R) (insert i S) (k - 1) = 0 :=
            hsymmFinset_eq_zero_of_neg_lt (insert i S) (by rw [hcard_ins]; push_cast; omega)
              (by omega)
          rw [hrhs1, hrhs2, mul_zero, add_zero]
      · push Not at hk_gap
        set m : ℕ := (-k - (#S : ℤ) - 1).toNat
        have hpos_rec := hsymmFinset_insert_nat_succ (R := R) hi m
        rw [hsymmFinset_reciprocity hS_ins k, hsymmFinset_reciprocity hS k,
          hsymmFinset_reciprocity hS_ins (k - 1)]
        have harg1 : -k - (#(insert i S) : ℤ) = (m : ℤ) := by rw [hcard_ins]; push_cast; omega
        have harg2 : -k - (#S : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; omega
        have harg3 : -(k - 1) - (#(insert i S) : ℤ) = ((m + 1 : ℕ) : ℤ) := by
          rw [hcard_ins]; push_cast; omega
        rw [harg1, harg2, harg3, hcard_ins, Finset.prod_insert hi]
        have hS_m1 : hsymmFinset (R := R) S ((m + 1 : ℕ) : ℤ) =
            hsymmFinset (insert i S) ((m + 1 : ℕ) : ℤ) -
              laurentVar i 1 * hsymmFinset (insert i S) (m : ℤ) :=
          eq_sub_of_add_eq hpos_rec.symm
        rw [hS_m1, map_sub, map_mul, invertLaurent_laurentVar,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
          map_pow, map_pow, map_neg, map_one]
        set sgn : AddMonoidAlgebra R (Fin n →₀ ℤ) := (-1) ^ (#S + 1)
        set P : AddMonoidAlgebra R (Fin n →₀ ℤ) := ∏ j ∈ S, laurentVar j (-1)
        set A1 : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
          invertLaurent (hsymmFinset (insert i S) ((m + 1 : ℕ) : ℤ))
        have hpow : (-1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) ^ (#S + 1 + 1) = -sgn := by
          rw [pow_succ, mul_neg_one]
        have hxi_inv : laurentVar (R := R) i 1 * laurentVar i (-1) = 1 :=
          laurentVar_mul_neg_self i 1
        rw [hpow]
        linear_combination (sgn * P * A1) * hxi_inv

private theorem renameLaurent_sum_piAntidiag (σ : Equiv.Perm (Fin n)) (S_set : Finset (Fin n))
    (d : ℕ) (e : ℕ → ℤ) :
    renameLaurent σ (∑ γ ∈ Finset.piAntidiag S_set d,
      ∏ j ∈ S_set, laurentVar (R := R) j (e (γ j))) =
      ∑ γ ∈ Finset.piAntidiag (S_set.map σ.toEmbedding) d,
        ∏ j ∈ S_set.map σ.toEmbedding, laurentVar (R := R) j (e (γ j)) := by
  rw [map_sum]
  refine Finset.sum_nbij' (fun γ ↦ γ ∘ σ.symm) (fun δ ↦ δ ∘ σ)
    (fun γ hγ ↦ ?_) (fun δ hδ ↦ ?_)
    (fun γ _ ↦ funext fun j ↦ by simp) (fun δ _ ↦ funext fun j ↦ by simp)
    (fun γ _ ↦ ?_)
  · simp only [Finset.mem_piAntidiag, Finset.sum_map, Equiv.coe_toEmbedding,
      Function.comp_apply, Equiv.symm_apply_apply, Finset.mem_map] at hγ ⊢
    exact ⟨hγ.1, fun j hj ↦ ⟨σ.symm j, hγ.2 _ hj, by simp⟩⟩
  · simp only [Finset.mem_piAntidiag, Finset.sum_map, Equiv.coe_toEmbedding,
      Finset.mem_map, Function.comp_apply] at hδ ⊢
    refine ⟨hδ.1, fun j hj ↦ ?_⟩
    obtain ⟨a, ha, ha_eq⟩ := hδ.2 (σ j) hj
    exact σ.injective ha_eq ▸ ha
  · rw [map_prod, Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by simp

/-- Permuting Laurent variables along `σ` maps `hsymmFinset S_set k` to
`hsymmFinset (S_set.map σ.toEmbedding) k`. -/
@[simp]
theorem renameLaurent_hsymmFinset (σ : Equiv.Perm (Fin n)) (S_set : Finset (Fin n)) (k : ℤ) :
    renameLaurent σ (hsymmFinset (R := R) S_set k) =
      hsymmFinset (S_set.map σ.toEmbedding) k := by
  have hcard : #(S_set.map σ.toEmbedding) = #S_set := Finset.card_map _
  by_cases hk : 0 ≤ k
  · rw [hsymmFinset_of_nonneg _ hk, hsymmFinset_of_nonneg _ hk,
      renameLaurent_sum_piAntidiag σ S_set k.toNat (fun x ↦ (x : ℤ))]
  · push Not at hk
    by_cases hneg : S_set.Nonempty ∧ k ≤ -(#S_set : ℤ)
    · have hneg' : (S_set.map σ.toEmbedding).Nonempty ∧
          k ≤ -(#(S_set.map σ.toEmbedding) : ℤ) :=
        ⟨Finset.map_nonempty.mpr hneg.1, by rw [hcard]; exact hneg.2⟩
      rw [hsymmFinset_of_le_neg_card hneg.1 hneg.2, hsymmFinset_of_le_neg_card hneg'.1 hneg'.2,
        hcard, map_smul,
        renameLaurent_sum_piAntidiag σ S_set (-k - (#S_set : ℤ)).toNat (fun x ↦ -(x : ℤ) - 1)]
    · rcases S_set.eq_empty_or_nonempty with rfl | hne
      · simp [ne_of_lt hk]
      · have hgt : -(#S_set : ℤ) < k := by
          have : ¬ k ≤ -(#S_set : ℤ) := fun h ↦ hneg ⟨hne, h⟩
          omega
        rw [hsymmFinset_eq_zero_of_neg_lt _ hgt hk,
          hsymmFinset_eq_zero_of_neg_lt _ (by rw [hcard]; exact hgt) hk, map_zero]

/-- `hsymmLaurent n R k` is symmetric under all permutations `σ : Equiv.Perm (Fin n)`. -/
@[simp]
theorem renameLaurent_hsymmLaurent (σ : Equiv.Perm (Fin n)) (k : ℤ) :
    renameLaurent σ (hsymmLaurent n R k) = hsymmLaurent n R k := by
  rw [hsymmLaurent_def, renameLaurent_hsymmFinset]
  congr 1; ext j; simp

/-- Suffix variable subset `{X_r, ..., X_{n-1}} = {j : Fin n | r ≤ j}` of `Fin n`. -/
def suffixFinset (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ)

/-- Unfolding lemma for `suffixFinset`. -/
theorem suffixFinset_def (n r : ℕ) :
    suffixFinset n r = Finset.univ.filter fun j : Fin n ↦ r ≤ (j : ℕ) :=
  rfl

/-- Prefix variable subset `{X_0, ..., X_r} = {j : Fin n | j ≤ r}` of `Fin n`. -/
def prefixFinset (n r : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ r

/-- Unfolding lemma for `prefixFinset`. -/
theorem prefixFinset_def (n r : ℕ) :
    prefixFinset n r = Finset.univ.filter fun j : Fin n ↦ (j : ℕ) ≤ r :=
  rfl

/-- Half-open interval variable subset `{X_a, ..., X_{b-1}} = {j : Fin n | a ≤ j ∧ j < b}`. -/
def icoFinset (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ a ≤ (j : ℕ) ∧ (j : ℕ) < b

/-- Unfolding lemma for `icoFinset`. -/
theorem icoFinset_def (n a b : ℕ) :
    icoFinset n a b = Finset.univ.filter fun j : Fin n ↦ a ≤ (j : ℕ) ∧ (j : ℕ) < b :=
  rfl

/-- Membership characterization for `suffixFinset`. -/
@[simp, grind =] theorem mem_suffixFinset {r : ℕ} {j : Fin n} :
    j ∈ suffixFinset n r ↔ r ≤ (j : ℕ) := by simp [suffixFinset]

/-- Membership characterization for `prefixFinset`. -/
@[simp, grind =] theorem mem_prefixFinset {r : ℕ} {j : Fin n} :
    j ∈ prefixFinset n r ↔ (j : ℕ) ≤ r := by simp [prefixFinset]

/-- Membership characterization for `icoFinset`. -/
@[simp, grind =] theorem mem_icoFinset {a b : ℕ} {j : Fin n} :
    j ∈ icoFinset n a b ↔ a ≤ (j : ℕ) ∧ (j : ℕ) < b := by simp [icoFinset]

/-- `suffixFinset n 0` is the full variable set `Finset.univ`. -/
@[simp, grind =] theorem suffixFinset_zero : suffixFinset n 0 = Finset.univ := by ext j; simp

/-- `suffixFinset n r` is empty whenever `n ≤ r`. -/
theorem suffixFinset_eq_empty_of_le {r : ℕ} (hr : n ≤ r) : suffixFinset n r = ∅ := by
  ext j; simp only [mem_suffixFinset, Finset.notMem_empty, iff_false]; have := j.isLt; omega

/-- Splitting `suffixFinset n r` into `⟨r, hr⟩` and `suffixFinset n (r + 1)`. -/
theorem suffixFinset_eq_insert {r : ℕ} (hr : r < n) :
    suffixFinset n r = insert ⟨r, hr⟩ (suffixFinset n (r + 1)) := by
  ext j; simp only [mem_suffixFinset, Finset.mem_insert, Fin.ext_iff]; omega

/-- `suffixFinset n (n - 1)` is the singleton `{⟨n - 1, _⟩}` for `1 ≤ n`. -/
theorem suffixFinset_pred_eq_singleton (hn : 1 ≤ n) :
    suffixFinset n (n - 1) = {⟨n - 1, by omega⟩} := by
  ext j; simp only [mem_suffixFinset, Finset.mem_singleton, Fin.ext_iff]; have := j.isLt; omega

/-- Cardinality of `suffixFinset n r` is `n - r`. -/
theorem card_suffixFinset (r : ℕ) : #(suffixFinset n r) = n - r := by
  have heq : suffixFinset n r =
      (Finset.Ico r n).attach.map
        ⟨fun x ↦ ⟨x.val, (Finset.mem_Ico.mp x.property).2⟩, fun a b h ↦ by
          ext; exact congrArg Fin.val h⟩ := by
    ext j
    simp only [mem_suffixFinset, Finset.mem_map, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_Ico, Fin.ext_iff]
    exact ⟨fun hj ↦ ⟨j, ⟨hj, j.isLt⟩, rfl⟩, fun ⟨k, hk, hkj⟩ ↦ hkj ▸ hk.1⟩
  rw [heq, Finset.card_map, Finset.card_attach, Nat.card_Ico]

/-- `prefixFinset n 0` is `{⟨0, _⟩}` for `1 ≤ n`. -/
theorem prefixFinset_zero (hn : 1 ≤ n) : prefixFinset n 0 = {⟨0, by omega⟩} := by
  ext j; simp only [mem_prefixFinset, Finset.mem_singleton, Fin.ext_iff]; omega

/-- Splitting `prefixFinset n (r + 1)` into `⟨r + 1, hr⟩` and `prefixFinset n r`. -/
theorem prefixFinset_succ_eq_insert {r : ℕ} (hr : r + 1 < n) :
    prefixFinset n (r + 1) = insert ⟨r + 1, hr⟩ (prefixFinset n r) := by
  ext j; simp only [mem_prefixFinset, Finset.mem_insert, Fin.ext_iff]; omega

/-- `icoFinset n a a` is empty. -/
@[simp] theorem icoFinset_self (a : ℕ) : icoFinset n a a = ∅ := by
  ext j; simp only [mem_icoFinset, Finset.notMem_empty, iff_false]; omega

/-- Splitting `icoFinset n a b` at its left endpoint `a < b`. -/
theorem icoFinset_eq_insert {a b : ℕ} (hab : a < b) (ha : a < n) :
    icoFinset n a b = insert ⟨a, ha⟩ (icoFinset n (a + 1) b) := by
  ext j; simp only [mem_icoFinset, Finset.mem_insert, Fin.ext_iff]; omega

/-- Order reversal `Fin.revPerm` maps `suffixFinset n r` to `prefixFinset n (n - 1 - r)`. -/
theorem map_revPerm_suffixFinset {r : ℕ} (hr : r < n) :
    (suffixFinset n r).map Fin.revPerm.toEmbedding = prefixFinset n (n - 1 - r) := by
  ext j
  simp only [Finset.mem_map, mem_suffixFinset, Equiv.coe_toEmbedding, mem_prefixFinset]
  refine ⟨fun ⟨a, ha, haj⟩ ↦ ?_, fun hj ↦ ⟨Fin.revPerm j, ?_, by simp⟩⟩
  · subst haj; simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  · simp only [Fin.revPerm_apply, Fin.val_rev]; have := j.isLt; omega

/-- Order reversal `Fin.revPerm` maps `prefixFinset n r` to `suffixFinset n (n - 1 - r)`. -/
theorem map_revPerm_prefixFinset {r : ℕ} (hr : r < n) :
    (prefixFinset n r).map Fin.revPerm.toEmbedding = suffixFinset n (n - 1 - r) := by
  ext j
  simp only [Finset.mem_map, mem_prefixFinset, Equiv.coe_toEmbedding, mem_suffixFinset]
  refine ⟨fun ⟨a, ha, haj⟩ ↦ ?_, fun hj ↦ ⟨Fin.revPerm j, ?_, by simp⟩⟩
  · subst haj; simp only [Fin.revPerm_apply, Fin.val_rev]; have := a.isLt; omega
  · simp only [Fin.revPerm_apply, Fin.val_rev]; have := j.isLt; omega

/-- **Prefix–suffix decomposition of `hsymmLaurent`**: for `1 ≤ b ≤ n` and any `a : ℤ`,
`h_a(X_0, ..., X_{n-1}) =
  ∑_{l < b} h_{a - l}(X_{b-1-l}, ..., X_{n-1}) * h_l(X_0, ..., X_{b-1-l})`. -/
theorem hsymmLaurent_eq_sum_suffix_mul_prefix {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n) (a : ℤ) :
    hsymmLaurent n R a =
      ∑ l ∈ Finset.range b,
        hsymmFinset (suffixFinset n (b - 1 - l)) (a - (l : ℤ)) *
          hsymmFinset (prefixFinset n (b - 1 - l)) (l : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = m + 1 := ⟨b - 1, by omega⟩
  induction m with
  | zero => simp [hsymmLaurent_def]
  | succ m ih =>
    have hm1 : m + 1 - 1 = m := rfl
    have hm2 : m + 1 + 1 - 1 = m + 1 := rfl
    rw [ih (Nat.succ_pos m) (by omega), hm1, hm2]
    have hstep : ∀ l ∈ Finset.range (m + 1),
        hsymmFinset (R := R) (suffixFinset n (m - l)) (a - (l : ℤ)) =
          hsymmFinset (suffixFinset n (m + 1 - l)) (a - (l : ℤ)) +
            laurentVar ⟨m - l, by omega⟩ 1 *
              hsymmFinset (suffixFinset n (m - l)) (a - (l : ℤ) - 1) := by
      intro l hl
      have hl_lt : l < m + 1 := Finset.mem_range.mp hl
      have hsub_succ : m - l + 1 = m + 1 - l := by omega
      have hne : (suffixFinset n (m + 1 - l)).Nonempty := ⟨⟨m + 1 - l, by omega⟩, by simp⟩
      have hnot : (⟨m - l, by omega⟩ : Fin n) ∉ suffixFinset n (m + 1 - l) := by simp; omega
      have hins : suffixFinset n (m - l) =
          insert ⟨m - l, by omega⟩ (suffixFinset n (m + 1 - l)) := by
        rw [suffixFinset_eq_insert (r := m - l) (by omega), hsub_succ]
      rw [hins]
      exact hsymmFinset_insert (R := R) hne hnot (a - (l : ℤ))
    rw [Finset.sum_congr rfl fun l hl ↦ by rw [hstep l hl, add_mul], Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun l ↦
      hsymmFinset (R := R) (suffixFinset n (m + 1 - l)) (a - (l : ℤ)) *
        hsymmFinset (prefixFinset n (m - l)) (l : ℤ)) m]
    rw [Finset.sum_range_succ' (fun l ↦
      hsymmFinset (R := R) (suffixFinset n (m + 1 - l)) (a - (l : ℤ)) *
        hsymmFinset (prefixFinset n (m + 1 - l)) (l : ℤ)) (m + 1)]
    simp only [Nat.sub_zero, Nat.cast_zero, sub_zero, hsymmFinset_zero, mul_one]
    rw [add_right_comm]
    congr 1
    rw [Finset.sum_range_succ (fun l ↦
      laurentVar (R := R) ⟨m - l, by omega⟩ 1 *
        hsymmFinset (suffixFinset n (m - l)) (a - (l : ℤ) - 1) *
        hsymmFinset (prefixFinset n (m - l)) (l : ℤ)) m]
    rw [Finset.sum_range_succ (fun k ↦
      hsymmFinset (R := R) (suffixFinset n (m + 1 - (k + 1))) (a - ((k + 1 : ℕ) : ℤ)) *
        hsymmFinset (prefixFinset n (m + 1 - (k + 1))) ((k + 1 : ℕ) : ℤ)) m]
    rw [← add_assoc]
    congr 1
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have hidx1 : m + 1 - (k + 1) = m - k := by omega
      have hins : prefixFinset n (m - k) =
          insert ⟨m - k, by omega⟩ (prefixFinset n (m - (k + 1))) := by
        ext j; simp only [mem_prefixFinset, Finset.mem_insert, Fin.ext_iff]; omega
      have hnot : (⟨m - k, by omega⟩ : Fin n) ∉ prefixFinset n (m - (k + 1)) := by simp; omega
      have hrec := hsymmFinset_insert_nat_succ (R := R) hnot k
      have harg : a - ((k + 1 : ℕ) : ℤ) = a - (k : ℤ) - 1 := by push_cast; ring
      rw [hidx1, harg, hins, hrec]
      ring
    · have harg : a - ((m + 1 : ℕ) : ℤ) = a - (m : ℤ) - 1 := by push_cast; ring
      have hv : (⟨m - m, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self m)
      have hexp : (1 : ℤ) + (m : ℤ) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hv, Nat.sub_self, Nat.sub_self, harg, prefixFinset_zero (by omega),
        hsymmFinset_singleton, hsymmFinset_singleton, mul_right_comm, ← laurentVar_add, hexp,
        mul_comm]

/-- **Suffix–prefix matrix product identity**: in `0`-indexed `Fin n` (corresponding to `1 ≤ i + 1,
j + 1 ≤ n`),
`(h_{j - i}(X_j, ..., X_{n-1}))_{i, j} * (h_{-1 - i - j}(X_0, ..., X_i))_{i, j}
  = (h_{-1 - i - j}(X_0, ..., X_{n-1}))_{i, j}`. -/
theorem hsymmSuffixMatrix_mul_hsymmPrefixHankel (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ hsymmFinset (R := R) (suffixFinset n j) ((j : ℤ) - (i : ℤ))) *
      (Matrix.of fun i j : Fin n ↦
        hsymmFinset (R := R) (prefixFinset n i) (-1 - (i : ℤ) - (j : ℤ))) =
      Matrix.of fun i j : Fin n ↦ hsymmLaurent n R (-1 - (i : ℤ) - (j : ℤ)) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  have hdec := congrArg (renameLaurent (R := R) Fin.revPerm)
    (hsymmLaurent_eq_sum_suffix_mul_prefix (R := R) (n := n) (b := n - i)
      (by omega) (by omega) (-1 - (i : ℤ) - (j : ℤ)))
  rw [renameLaurent_hsymmLaurent, map_sum] at hdec
  rw [hdec, Fin.sum_univ_eq_sum_range (fun k ↦
    hsymmFinset (R := R) (suffixFinset n k) ((k : ℤ) - (i : ℤ)) *
      hsymmFinset (prefixFinset n k) (-1 - (k : ℤ) - (j : ℤ))) n]
  have hsub : Finset.Ico (i : ℕ) n ⊆ Finset.range n := fun k hk ↦
    Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
  rw [← Finset.sum_subset hsub ?_]
  · rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hl_lt : l < n - (i : ℕ) := Finset.mem_range.mp hl
    have hidx : n - 1 - (n - (i : ℕ) - 1 - l) = (i : ℕ) + l := by omega
    rw [map_mul, renameLaurent_hsymmFinset, renameLaurent_hsymmFinset,
      map_revPerm_suffixFinset (by omega), map_revPerm_prefixFinset (by omega), hidx]
    have harg1 : (((i : ℕ) + l : ℕ) : ℤ) - (i : ℕ) = (l : ℤ) := by omega
    have harg2 : -1 - (((i : ℕ) + l : ℕ) : ℤ) - (j : ℕ) = -1 - (i : ℤ) - (j : ℤ) - (l : ℤ) := by
      omega
    rw [harg1, harg2, mul_comm]
  · intro k hk_range hk_not
    have hk_lt_n : k < n := Finset.mem_range.mp hk_range
    have hk_lt_i : k < (i : ℕ) := by rw [Finset.mem_Ico] at hk_not; omega
    have hzero : hsymmFinset (R := R) (suffixFinset n k) ((k : ℤ) - (i : ℤ)) = 0 := by
      refine hsymmFinset_eq_zero_of_neg_lt _ ?_ (by omega)
      rw [card_suffixFinset]; omega
    rw [hzero, zero_mul]

/-- Elementary symmetric Laurent polynomial `e_m(S)` on a subset `S : Finset (Fin n)` at an
integer degree `m : ℤ`: `∑_{T ∈ powersetCard m.toNat S} ∏_{j ∈ T} X_j` for `0 ≤ m`, and `0` for
`m < 0`. -/
noncomputable def esymmFinset (S : Finset (Fin n)) (m : ℤ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  if 0 ≤ m then ∑ T ∈ Finset.powersetCard m.toNat S, ∏ j ∈ T, laurentVar (R := R) j 1 else 0

/-- Unfolding lemma for `esymmFinset`. -/
theorem esymmFinset_def (S : Finset (Fin n)) (m : ℤ) :
    esymmFinset (R := R) S m =
      if 0 ≤ m then ∑ T ∈ Finset.powersetCard m.toNat S, ∏ j ∈ T, laurentVar (R := R) j 1
      else 0 :=
  rfl

variable (n R) in
/-- Elementary symmetric Laurent polynomial `e_m(X_0, ..., X_{n-1})` in all `n` variables at an
integer degree `m : ℤ`. -/
noncomputable def esymmLaurent (m : ℤ) :
    AddMonoidAlgebra R (Fin n →₀ ℤ) :=
  esymmFinset (Finset.univ : Finset (Fin n)) m

variable (n R) in
/-- Unfolding lemma for `esymmLaurent`. -/
theorem esymmLaurent_def (m : ℤ) :
    esymmLaurent n R m = esymmFinset (Finset.univ : Finset (Fin n)) m :=
  rfl

/-- Nonnegative-degree expansion of `esymmFinset`. -/
theorem esymmFinset_of_nonneg (S : Finset (Fin n)) {m : ℤ} (hm : 0 ≤ m) :
    esymmFinset (R := R) S m =
      ∑ T ∈ Finset.powersetCard m.toNat S, ∏ j ∈ T, laurentVar (R := R) j 1 := by
  rw [esymmFinset_def, ite_eq_left hm]

/-- Negative-degree vanishing of `esymmFinset`. -/
theorem esymmFinset_of_neg (S : Finset (Fin n)) {m : ℤ} (hm : m < 0) :
    esymmFinset (R := R) S m = 0 := by
  rw [esymmFinset_def, ite_eq_right (not_le.mpr hm)]

/-- Degree-above-cardinality vanishing of `esymmFinset`. -/
theorem esymmFinset_of_card_lt (S : Finset (Fin n)) {m : ℤ} (hm : (#S : ℤ) < m) :
    esymmFinset (R := R) S m = 0 := by
  by_cases hm0 : 0 ≤ m
  · rw [esymmFinset_of_nonneg S hm0, Finset.powersetCard_eq_empty.mpr (by omega), Finset.sum_empty]
  · exact esymmFinset_of_neg S (not_le.mp hm0)

/-- At degree `0`, `esymmFinset S 0 = 1`. -/
@[simp, grind =]
theorem esymmFinset_zero (S : Finset (Fin n)) : esymmFinset (R := R) S 0 = 1 := by
  rw [esymmFinset_of_nonneg S le_rfl]; simp

/-- `esymmLaurent n R m` agrees with `toLaurentAlgHom (esymmInt (Fin n) R m)` for all `m : ℤ`. -/
theorem esymmLaurent_eq_toLaurentAlgHom_esymmInt (m : ℤ) :
    esymmLaurent n R m = toLaurentAlgHom (esymmInt (Fin n) R m) := by
  by_cases hm : 0 ≤ m
  · rw [esymmLaurent_def, esymmFinset_of_nonneg _ hm, esymmInt_of_nonneg hm, MvPolynomial.esymm,
      map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_prod]
    exact Finset.prod_congr rfl fun j _ ↦ (toLaurentAlgHom_X j).symm
  · push Not at hm
    rw [esymmLaurent_def, esymmFinset_of_neg _ hm, esymmInt_of_neg hm, map_zero]

/-- Subset-insertion Pascal recurrence for `esymmFinset`: for any `S : Finset (Fin n)`, `i ∉ S`,
and `m : ℤ`, `e_m(insert i S) = e_m(S) + X_i * e_{m - 1}(S)`. -/
theorem esymmFinset_insert {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (m : ℤ) :
    esymmFinset (R := R) (insert i S) m =
      esymmFinset S m + laurentVar i 1 * esymmFinset S (m - 1) := by
  classical
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · rw [esymmFinset_of_neg _ hm, esymmFinset_of_neg _ hm,
      esymmFinset_of_neg _ (by omega), mul_zero, add_zero]
  · rw [esymmFinset_zero, esymmFinset_zero, zero_sub,
      esymmFinset_of_neg _ (by omega), mul_zero, add_zero]
  · obtain ⟨d, rfl⟩ : ∃ d : ℕ, m = (d + 1 : ℕ) := ⟨(m - 1).toNat, by omega⟩
    have hm1 : (((d + 1 : ℕ) : ℤ) - 1) = (d : ℤ) := by omega
    rw [hm1, esymmFinset_of_nonneg _ (Nat.cast_nonneg _),
      esymmFinset_of_nonneg _ (Nat.cast_nonneg _), esymmFinset_of_nonneg _ (Nat.cast_nonneg _)]
    simp only [Int.toNat_natCast]
    have hdisj : Disjoint (Finset.powersetCard (d + 1) S)
        ((Finset.powersetCard d S).image (insert i)) := by
      rw [Finset.disjoint_left]
      rintro T hT hTi
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hTi
      exact hi ((Finset.mem_powersetCard.mp hT).1 (Finset.mem_insert_self i U))
    rw [Finset.powersetCard_succ_insert hi, Finset.sum_union hdisj, Finset.sum_image
      fun T₁ hT₁ T₂ hT₂ heq ↦ by
        have h1 : i ∉ T₁ := fun h ↦ hi ((Finset.mem_powersetCard.mp hT₁).1 h)
        have h2 : i ∉ T₂ := fun h ↦ hi ((Finset.mem_powersetCard.mp hT₂).1 h)
        have her := congrArg (Finset.erase · i) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using her]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.prod_insert fun h ↦ hi ((Finset.mem_powersetCard.mp hT).1 h)]

/-- Contragredient duality for elementary symmetric Laurent polynomials:
`(∏ i, X_i) * invertLaurent (esymmLaurent n R m) = esymmLaurent n R (n - m)` for all `m : ℤ`. -/
theorem prod_laurentVar_mul_invertLaurent_esymmLaurent (m : ℤ) :
    (∏ j : Fin n, laurentVar (R := R) j 1) * invertLaurent (esymmLaurent n R m) =
      esymmLaurent n R ((n : ℤ) - m) := by
  classical
  by_cases hm0 : 0 ≤ m
  · by_cases hmn : m ≤ (n : ℤ)
    · rw [esymmLaurent_def, esymmLaurent_def, esymmFinset_of_nonneg _ hm0,
        esymmFinset_of_nonneg _ (by omega), map_sum, Finset.mul_sum]
      refine Finset.sum_nbij' (fun T ↦ Tᶜ) (fun T ↦ Tᶜ)
        (fun T hT ↦ ?_) (fun T hT ↦ ?_)
        (fun T _ ↦ compl_compl T) (fun T _ ↦ compl_compl T)
        (fun T _ ↦ ?_)
      · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
        rw [Finset.card_compl, Fintype.card_fin, hT]; omega
      · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢
        rw [Finset.card_compl, Fintype.card_fin, hT]; omega
      · rw [map_prod]
        have hsplit : (∏ j : Fin n, laurentVar (R := R) j 1) =
            (∏ j ∈ T, laurentVar (R := R) j 1) * (∏ j ∈ Tᶜ, laurentVar (R := R) j 1) := by
          rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
        rw [hsplit, mul_right_comm, ← Finset.prod_mul_distrib]
        have hone : (∏ j ∈ T, laurentVar (R := R) j 1 * invertLaurent (laurentVar j 1)) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by rw [invertLaurent_laurentVar, laurentVar_mul_neg_self]
        rw [hone, one_mul]
    · push Not at hmn
      rw [esymmLaurent_def, esymmLaurent_def,
        esymmFinset_of_card_lt _ (by simpa using hmn),
        esymmFinset_of_neg _ (by omega), map_zero, mul_zero]
  · push Not at hm0
    rw [esymmLaurent_def, esymmLaurent_def, esymmFinset_of_neg _ hm0,
      esymmFinset_of_card_lt _ (by simp; omega), map_zero, mul_zero]

/-- **Explicit Hankel-type matrix inverse**: in `0`-indexed `Fin n`,
`(h_{-1 - i - j}(X_0, ..., X_{n-1}))_{0 ≤ i, j < n}` and
`((-1)^{i + j} e_{i + j + 1}(X_0, ..., X_{n-1}))_{0 ≤ i, j < n}` are two-sided inverses. -/
theorem hsymmNegHankel_mul_esymmSignedHankel (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦ hsymmLaurent n R (-1 - (i : ℤ) - (j : ℤ))) *
      (Matrix.of fun i j : Fin n ↦
        ((-1 : R) ^ ((i : ℕ) + (j : ℕ))) •
          esymmLaurent n R (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ)) = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Matrix.ext fun i ↦ Fin.elim0 i
  · refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have hi := i.isLt
    have hj := j.isLt
    have hterm : ∀ k : Fin n,
        hsymmLaurent n R (-1 - (i : ℤ) - (k : ℤ)) *
          (((-1 : R) ^ ((k : ℕ) + (j : ℕ))) •
            esymmLaurent n R (((k : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ)) =
        invertLaurent (toLaurentAlgHom
          (hsymmInt (Fin n) R ((i : ℤ) + (k : ℤ) + 1 - (n : ℤ)) *
            ((-1 : MvPolynomial (Fin n) R) ^ ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)).toNat *
              esymmInt (Fin n) R ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ))))) := by
      intro k
      have hk := k.isLt
      by_cases hik : (i : ℤ) + (k : ℤ) + 1 - (n : ℤ) < 0
      · have hlhs : hsymmLaurent n R (-1 - (i : ℤ) - (k : ℤ)) = 0 :=
          hsymmLaurent_eq_zero_of_neg_lt (by omega) (by omega)
        rw [hlhs, zero_mul, hsymmInt_of_neg hik, zero_mul, map_zero, map_zero]
      · push Not at hik
        by_cases hkj : (n : ℤ) - 1 - (k : ℤ) - (j : ℤ) < 0
        · have hrhs : esymmLaurent n R (((k : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ) = 0 := by
            rw [esymmLaurent_def]; exact esymmFinset_of_card_lt _ (by simp; omega)
          rw [hrhs, smul_zero, mul_zero, esymmInt_of_neg hkj, mul_zero, mul_zero,
            map_zero, map_zero]
        · push Not at hkj
          rw [hsymmLaurent_reciprocity hn]
          have harg_h : -(-1 - (i : ℤ) - (k : ℤ)) - (n : ℤ) =
              (i : ℤ) + (k : ℤ) + 1 - (n : ℤ) := by omega
          rw [harg_h, hsymmLaurent_eq_toLaurentAlgHom_hsymm hik]
          have hes := prod_laurentVar_mul_invertLaurent_esymmLaurent (R := R) (n := n)
            ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ))
          have harg_e : (n : ℤ) - ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)) =
              (((k : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ) := by omega
          rw [harg_e] at hes
          rw [← hes, esymmLaurent_eq_toLaurentAlgHom_esymmInt, hsymmInt_of_nonneg hik]
          have hprod_cancel :
              (∏ l : Fin n, laurentVar (R := R) l (-1)) *
                (∏ l : Fin n, laurentVar (R := R) l 1) = 1 := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_eq_one fun l _ ↦ laurentVar_neg_mul_self l 1
          have hparity' : (-1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) ^ (n + 1) *
              (-1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) ^ ((k : ℕ) + (j : ℕ)) =
              (-1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) ^
                ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)).toNat := by
            set d : ℕ := ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)).toNat
            have hd : (n + 1) + ((k : ℕ) + (j : ℕ)) = d + 2 * ((k : ℕ) + (j : ℕ) + 1) := by omega
            rw [← pow_add, hd, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
          simp only [Algebra.smul_def, map_mul, map_pow, map_neg, map_one]
          set U := invertLaurent (toLaurentAlgHom (MvPolynomial.hsymm (Fin n) R
            ((i : ℤ) + (k : ℤ) + 1 - (n : ℤ)).toNat))
          set V := invertLaurent (toLaurentAlgHom (esymmInt (Fin n) R
            ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ))))
          calc ((-1 : AddMonoidAlgebra R (Fin n →₀ ℤ)) ^ (n + 1) *
                ((∏ l : Fin n, laurentVar l (-1)) * U)) *
                ((-1) ^ ((k : ℕ) + (j : ℕ)) * ((∏ l : Fin n, laurentVar l 1) * V))
              = ((-1) ^ (n + 1) * (-1) ^ ((k : ℕ) + (j : ℕ))) *
                  (((∏ l : Fin n, laurentVar l (-1)) * (∏ l : Fin n, laurentVar l 1)) *
                    (U * V)) := by ring
            _ = U * ((-1) ^ ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)).toNat * V) := by
                rw [hparity', hprod_cancel, one_mul]; ring
    simp_rw [hterm]
    rw [← map_sum, ← map_sum]
    let i_rev : Fin n := Fin.rev i
    let j_rev : Fin n := Fin.rev j
    have hsum_eq :
        (∑ k : Fin n,
          hsymmInt (Fin n) R ((i : ℤ) + (k : ℤ) + 1 - (n : ℤ)) *
            ((-1 : MvPolynomial (Fin n) R) ^ ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)).toNat *
              esymmInt (Fin n) R ((n : ℤ) - 1 - (k : ℤ) - (j : ℤ)))) =
        (hsymmToeplitz (Fin n) R n * esymmToeplitz (Fin n) R n) i_rev j_rev := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hsymmToeplitz_apply, esymmToeplitz_apply]
      have hi_rev : (i_rev : ℕ) = n - ((i : ℕ) + 1) := Fin.val_rev i
      have hj_rev : (j_rev : ℕ) = n - ((j : ℕ) + 1) := Fin.val_rev j
      have h1 : (i : ℤ) + (k : ℤ) + 1 - (n : ℤ) = (k : ℤ) - (i_rev : ℕ) := by omega
      have h2 : (n : ℤ) - 1 - (k : ℤ) - (j : ℤ) = (j_rev : ℕ) - (k : ℤ) := by omega
      rw [h1, h2]
    rw [hsum_eq, hsymmToeplitz_mul_esymmToeplitz_apply]
    by_cases hij : i = j
    · subst hij; simp [i_rev, j_rev]
    · have hrev_ne : i_rev ≠ j_rev := fun h ↦ hij (Fin.rev_inj.mp h)
      simp [hij, hrev_ne]

/-- Left-inverse form of `hsymmNegHankel_mul_esymmSignedHankel`. -/
theorem esymmSignedHankel_mul_hsymmNegHankel (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦
        ((-1 : R) ^ ((i : ℕ) + (j : ℕ))) •
          esymmLaurent n R (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ)) *
      (Matrix.of fun i j : Fin n ↦ hsymmLaurent n R (-1 - (i : ℤ) - (j : ℤ))) = 1 :=
  mul_eq_one_comm.mp (hsymmNegHankel_mul_esymmSignedHankel (R := R) n)

private theorem esymmFinset_suffix_split {r : ℕ} (hr : r ≤ n) (a b : ℕ) :
    esymmFinset (R := R) (suffixFinset n r) (((a + b + 1 : ℕ) : ℤ)) =
      ∑ m ∈ suffixFinset n r,
        esymmFinset (icoFinset n r m) (a : ℤ) *
          laurentVar m 1 *
          esymmFinset (suffixFinset n ((m : ℕ) + 1)) (b : ℤ) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, n - r = d := ⟨n - r, rfl⟩
  induction d generalizing r a with
  | zero =>
    have hrn : r = n := by omega
    subst hrn
    rw [suffixFinset_eq_empty_of_le le_rfl, esymmFinset_of_card_lt _ (by simp; omega),
      Finset.sum_empty]
  | succ d ih =>
    have hr_lt : r < n := by omega
    have hnot : (⟨r, hr_lt⟩ : Fin n) ∉ suffixFinset n (r + 1) := by simp
    have harg : (((a + b + 1 : ℕ) : ℤ) - 1) = ((a + b : ℕ) : ℤ) := by omega
    rw [suffixFinset_eq_insert hr_lt, esymmFinset_insert hnot, Finset.sum_insert hnot]
    cases a with
    | zero =>
      simp only [zero_add, Nat.cast_zero, icoFinset_self, esymmFinset_zero, one_mul]
      have hb1 : (((b + 1 : ℕ) : ℤ) - 1) = (b : ℤ) := by omega
      have ih0 := ih (r := r + 1) (by omega) 0 (by omega)
      simp only [zero_add, Nat.cast_zero] at ih0
      rw [hb1, ih0, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp
    | succ a' =>
      have hzero_first : esymmFinset (R := R) (icoFinset n r r) (((a' + 1 : ℕ) : ℤ)) = 0 := by
        rw [icoFinset_self]; exact esymmFinset_of_card_lt _ (by simp)
      have ha_add : a' + 1 + b = a' + b + 1 := by omega
      rw [Fin.val_mk, hzero_first, zero_mul, zero_mul, zero_add, harg,
        ih (r := r + 1) (by omega) (a' + 1) (by omega), ha_add,
        ih (r := r + 1) (by omega) a' (by omega),
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hrm : r < (m : ℕ) := by have := mem_suffixFinset.mp hm; omega
      have hnot_ico : (⟨r, hr_lt⟩ : Fin n) ∉ icoFinset n (r + 1) m := by simp
      have ha_sub : (((a' + 1 : ℕ) : ℤ) - 1) = (a' : ℤ) := by omega
      rw [icoFinset_eq_insert hrm hr_lt, esymmFinset_insert hnot_ico, ha_sub]
      ring

/-- **Two-factor decomposition of the signed elementary-symmetric Hankel inverse**:
in `0`-indexed `Fin n` (corresponding to `1 ≤ i + 1, j + 1 ≤ n`),
`((-1)^{i + j} e_{i + j + 1}(X_0, ..., X_{n-1}))_{i, j}
  = ((-1)^i e_i(X_0, ..., X_{n - 2 - j}) X_{n - 1 - j})_{i, j}
    * ((-1)^j e_j(X_{n - i}, ..., X_{n - 1}))_{i, j}`. -/
theorem esymmSignedHankel_eq_mul (n : ℕ) :
    (Matrix.of fun i j : Fin n ↦
        ((-1 : R) ^ ((i : ℕ) + (j : ℕ))) •
          esymmLaurent n R (((i : ℕ) + (j : ℕ) + 1 : ℕ) : ℤ)) =
      (Matrix.of fun i j : Fin n ↦
        ((-1 : R) ^ (i : ℕ)) •
          (esymmFinset (R := R) (icoFinset n 0 (n - 1 - (j : ℕ))) (i : ℤ) *
            laurentVar (R := R) (Fin.rev j) 1)) *
      (Matrix.of fun i j : Fin n ↦
        ((-1 : R) ^ (j : ℕ)) •
          esymmFinset (R := R) (suffixFinset n (n - (i : ℕ))) (j : ℤ)) := by
  refine Matrix.ext fun i j ↦ ?_
  rw [Matrix.mul_apply, Matrix.of_apply]
  simp only [Matrix.of_apply]
  rw [esymmLaurent_def, ← suffixFinset_zero, esymmFinset_suffix_split (Nat.zero_le n) i j,
    suffixFinset_zero, Finset.smul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ ?_
  have hk := k.isLt
  have hrev_val : (Fin.revPerm k : ℕ) = n - 1 - (k : ℕ) := by
    rw [Fin.revPerm_apply, Fin.val_rev]; omega
  have hico : n - 1 - (Fin.revPerm k : ℕ) = (k : ℕ) := by omega
  have hsuf : n - (Fin.revPerm k : ℕ) = (k : ℕ) + 1 := by omega
  have hrev_rev : (Fin.revPerm k).rev = k := by simp
  rw [hico, hsuf, hrev_rev, pow_add, ← smul_mul_smul_comm]

/-- Non-vacuity witness: over any nontrivial commutative ring `R`, `hsymmLaurent 2 R (-2)` is
nonzero (equal to `-X_0⁻¹ X_1⁻¹`), whereas `hsymmLaurent 2 R (-1) = 0` in the negative gap. -/
theorem exists_hsymmLaurent_witness [Nontrivial R] :
    hsymmLaurent 2 R (-2) ≠ 0 ∧ hsymmLaurent 2 R (-1) = 0 := by
  refine ⟨?_, hsymmLaurent_eq_zero_of_neg_lt (by omega) (by omega)⟩
  rw [hsymmLaurent_of_le_neg (by omega) (by omega)]
  simp only [show (-(-2 : ℤ) - ((2 : ℕ) : ℤ)).toNat = 0 by decide, Finset.piAntidiag_zero,
    Finset.sum_singleton, Pi.zero_apply, Nat.cast_zero, neg_zero, zero_sub,
    prod_laurentVar]
  have hpow : (-1 : R) ^ (2 + 1) = -1 := by ring
  rw [hpow, neg_one_smul, neg_ne_zero]
  intro h0
  have hc := congrArg (fun f : AddMonoidAlgebra R (Fin 2 →₀ ℤ) ↦
    f.coeff (Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (-1 : ℤ))) h0
  simp at hc

end TauCeti

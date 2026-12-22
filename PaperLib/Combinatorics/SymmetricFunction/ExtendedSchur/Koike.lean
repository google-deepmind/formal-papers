module

public import PaperLib.Combinatorics.SymmetricFunction.ExtendedSchur.Pieri

/-!
# Koike's Composite Jacobi–Trudi Identity for Extended Schur Laurent Polynomials

This module develops elementary symmetric Laurent polynomial identities, the all-integer `h`–`e`
convolution in `AddMonoidAlgebra R (Fin n →₀ ℤ)`, composite snake tuples `koikeTuple` (`b ⊖ a`),
the composite Jacobi–Trudi matrix `koikeMatrix`, and Koike's determinantal identity
`s_{b ⊖ a} = det M_{p,q}(b, a)` together with its `p = 0` polynomial reduction, its
`(p, q) = (1, 1)` two-by-two identity, contragredient duality, non-vacuity witness, and
sharpness counterexamples.

## Main declarations

- `ExtendedSchur.esymmLaurent_of_nonneg`, `ExtendedSchur.esymmLaurent_of_neg`,
  `ExtendedSchur.esymmLaurent_of_card_lt`, `ExtendedSchur.esymmLaurent_zero`,
  `ExtendedSchur.esymmLaurent_natCast`, `ExtendedSchur.esymmLaurent_top`: API lemmas for
  `esymmLaurent`.
- `ExtendedSchur.invertLaurent_esymmLaurent`: contragredient identity
  `invertLaurent (esymmLaurent n R m) = (∏ j, X_j⁻¹) * esymmLaurent n R (n - m)`.
- `ExtendedSchur.sum_esymmLaurent_mul_hsymmLaurent`: all-integer convolution
  `∑ k ∈ range (n + 1), ((-1 : R) ^ k) • (e_k * h_{m - k}) = 0` for `1 ≤ n` and all `m : ℤ`.
- `ExtendedSchur.koikeTuple`, `ExtendedSchur.antitone_koikeTuple`: composite snake
  `b ⊖ a : Fin n → ℤ` for `p + q ≤ n`.
- `ExtendedSchur.koikeMatrix`: the `(p + q) × (p + q)` composite Jacobi–Trudi matrix
  `M_{p,q}(b, a)`.
- `ExtendedSchur.schurLaurent_koikeTuple`: Koike's composite Jacobi–Trudi identity
  `schurLaurent n R (koikeTuple hpq a b) = (koikeMatrix n R a b).det`.
- `ExtendedSchur.schurLaurent_koikeTuple_zero_left`,
  `ExtendedSchur.schurLaurent_koikeTuple_zero_left_eq_toLaurentAlgHom`,
  `ExtendedSchur.schurLaurent_koikeTuple_zero_left_of_antitone`: `p = 0` polynomial reduction.
- `ExtendedSchur.schurLaurent_koikeTuple_one_one`: explicit `(p, q) = (1, 1)` identity
  `s_{(b, 0^{n-2}, -a)} = h^-_a * h^+_b - h^-_{a-1} * h^+_{b-1}` for `2 ≤ n`.
- `ExtendedSchur.invertLaurent_schurLaurent_koikeTuple`: contragredient duality
  `invertLaurent (s_{b ⊖ a}) = s_{a ⊖ b}`.
- `ExtendedSchur.exists_koike_witness`, `ExtendedSchur.exists_sum_esymm_mul_hsymm_zero_sharpness`,
  `ExtendedSchur.exists_koike_bound_sharpness`: non-vacuity and sharpness witnesses.

## References

* Darij Grinberg, *The Pelletier-Ressayre hidden symmetry for Littlewood-Richardson
  coefficients*, arXiv:2008.06128 (2020) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace ExtendedSchur

open Finset MvPolynomial TauCeti

/-! ### Elementary Symmetric Laurent API and All-Integer `h`–`e` Convolution -/

section ElementaryConvolution

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Nonnegative-degree expansion of `esymmLaurent`. -/
theorem esymmLaurent_of_nonneg {m : ℤ} (hm : 0 ≤ m) :
    esymmLaurent n R m =
      ∑ T ∈ Finset.powersetCard m.toNat (Finset.univ : Finset (Fin n)),
        ∏ j ∈ T, laurentVar (R := R) j 1 := by
  rw [esymmLaurent_def, esymmFinset_of_nonneg _ hm]

/-- Negative-degree vanishing of `esymmLaurent`. -/
theorem esymmLaurent_of_neg {m : ℤ} (hm : m < 0) :
    esymmLaurent n R m = 0 := by
  rw [esymmLaurent_def, esymmFinset_of_neg _ hm]

/-- Degree-above-`n` vanishing of `esymmLaurent`. -/
theorem esymmLaurent_of_card_lt {m : ℤ} (hm : (n : ℤ) < m) :
    esymmLaurent n R m = 0 := by
  rw [esymmLaurent_def]
  exact esymmFinset_of_card_lt Finset.univ (by simpa using hm)

/-- At degree `0`, `esymmLaurent n R 0 = 1`. -/
theorem esymmLaurent_zero : esymmLaurent n R 0 = 1 := by
  rw [esymmLaurent_def, esymmFinset_zero]

/-- Natural-degree specialization of `esymmLaurent`. -/
theorem esymmLaurent_natCast (d : ℕ) :
    esymmLaurent n R d = toLaurentAlgHom (MvPolynomial.esymm (Fin n) R d) := by
  rw [esymmLaurent_eq_toLaurentAlgHom_esymmInt, esymmInt_natCast]

/-- Top-degree elementary symmetric Laurent polynomial `e_n(X_0, ..., X_{n-1}) = ∏ i, X_i`. -/
theorem esymmLaurent_top :
    esymmLaurent n R n = ∏ j : Fin n, laurentVar (R := R) j 1 := by
  rw [esymmLaurent_of_nonneg (Nat.cast_nonneg n), Int.toNat_natCast]
  have hpow : Finset.powersetCard n (Finset.univ : Finset (Fin n)) = {Finset.univ} := by
    simpa [Finset.card_fin] using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow, Finset.sum_singleton]

/-- Contragredient identity for elementary symmetric Laurent polynomials:
`invertLaurent (esymmLaurent n R m) = (∏ j, X_j⁻¹) * esymmLaurent n R (n - m)` for all `m : ℤ`. -/
theorem invertLaurent_esymmLaurent (m : ℤ) :
    invertLaurent (esymmLaurent n R m) =
      (∏ j : Fin n, laurentVar (R := R) j (-1)) * esymmLaurent n R ((n : ℤ) - m) := by
  have hprod := prod_laurentVar_mul_invertLaurent_esymmLaurent (n := n) (R := R) m
  have hinv : (∏ j : Fin n, laurentVar (R := R) j (-1)) *
      (∏ j : Fin n, laurentVar (R := R) j 1) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ ↦ laurentVar_neg_mul_self j 1
  calc invertLaurent (esymmLaurent n R m)
      = ((∏ j : Fin n, laurentVar (R := R) j (-1)) *
          (∏ j : Fin n, laurentVar (R := R) j 1)) * invertLaurent (esymmLaurent n R m) := by
        rw [hinv, one_mul]
    _ = (∏ j : Fin n, laurentVar (R := R) j (-1)) *
          ((∏ j : Fin n, laurentVar (R := R) j 1) * invertLaurent (esymmLaurent n R m)) := by
        rw [mul_assoc]
    _ = (∏ j : Fin n, laurentVar (R := R) j (-1)) * esymmLaurent n R ((n : ℤ) - m) := by
        rw [hprod]

private theorem sum_esymmLaurent_mul_hsymmLaurent_pos {m : ℤ} (hm : 0 < m) :
    ∑ k ∈ Finset.range (n + 1),
      ((-1 : R) ^ k) • (esymmLaurent n R k * hsymmLaurent n R (m - (k : ℤ))) = 0 := by
  let g : ℕ → AddMonoidAlgebra R (Fin n →₀ ℤ) := fun k ↦
    ((-1 : R) ^ k) • (esymmLaurent n R k * hsymmLaurent n R (m - (k : ℤ)))
  change ∑ k ∈ Finset.range (n + 1), g k = 0
  have hsub1 : Finset.range (min n m.toNat + 1) ⊆ Finset.range (n + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hsub2 : Finset.range (min n m.toNat + 1) ⊆ Finset.range (m.toNat + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hleft : ∑ k ∈ Finset.range (n + 1), g k =
      ∑ k ∈ Finset.range (min n m.toNat + 1), g k := by
    refine (Finset.sum_subset hsub1 fun k hk_range hk_not ↦ ?_).symm
    rw [Finset.mem_range] at hk_range hk_not
    have hk_gt : m.toNat < k := by omega
    have hgap1 : -(n : ℤ) < m - (k : ℤ) := by omega
    have hgap2 : m - (k : ℤ) < 0 := by omega
    simp [g, hsymmLaurent_eq_zero_of_neg_lt hgap1 hgap2]
  have hright : ∑ k ∈ Finset.range (m.toNat + 1), g k =
      ∑ k ∈ Finset.range (min n m.toNat + 1), g k := by
    refine (Finset.sum_subset hsub2 fun k hk_range hk_not ↦ ?_).symm
    rw [Finset.mem_range] at hk_range hk_not
    have hk_gt : (n : ℤ) < (k : ℤ) := by omega
    simp [g, esymmLaurent_of_card_lt hk_gt]
  rw [hleft, ← hright]
  have hpoly := congrArg (toLaurentAlgHom (R := R) (n := n))
    (sum_range_hsymm_mul_neg_one_pow_mul_esymm (σ := Fin n) R m.toNat)
  have hne0 : m.toNat ≠ 0 := by omega
  rw [ite_eq_right hne0, map_zero, map_sum, ← Finset.sum_range_reflect] at hpoly
  rw [← hpoly]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hk_le : k ≤ m.toNat := by omega
  have hsub_nat : m.toNat + 1 - 1 - k = m.toNat - k := by omega
  have hsub_rev : m.toNat - (m.toNat - k) = k := by omega
  have hsub_int : m - (k : ℤ) = ((m.toNat - k : ℕ) : ℤ) := by omega
  simp only [g, hsub_nat, hsub_rev, map_mul, map_pow, map_neg, map_one, ← hsymmLaurent_natCast,
    ← esymmLaurent_natCast, ← hsub_int]
  rw [Algebra.smul_def]
  change (AddMonoidAlgebra.single (0 : Fin n →₀ ℤ) ((-1 : R) ^ k)) *
      (esymmLaurent n R k * hsymmLaurent n R (m - (k : ℤ))) =
    hsymmLaurent n R (m - (k : ℤ)) * ((-1) ^ k * esymmLaurent n R k)
  have hneg1 : (AddMonoidAlgebra.single (0 : Fin n →₀ ℤ) ((-1 : R) ^ k)) = (-1) ^ k := by
    change algebraMap R (AddMonoidAlgebra R (Fin n →₀ ℤ)) ((-1 : R) ^ k) = (-1) ^ k
    rw [map_pow, map_neg, map_one]
  rw [hneg1]
  ring

/-- **All-integer `h`–`e` convolution**: whenever `1 ≤ n`, for every integer `m : ℤ`,
`∑ k ∈ Finset.range (n + 1), ((-1 : R) ^ k) • (e_k * h_{m - k}) = 0`. -/
theorem sum_esymmLaurent_mul_hsymmLaurent (hn : 1 ≤ n) (m : ℤ) :
    ∑ k ∈ Finset.range (n + 1),
      ((-1 : R) ^ k) • (esymmLaurent n R k * hsymmLaurent n R (m - (k : ℤ))) = 0 := by
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · apply (invertLaurent (R := R) (n := n)).injective
    rw [map_zero, map_sum]
    have hinv_prod : (∏ j : Fin n, laurentVar (R := R) j (-1)) *
        (∏ j : Fin n, laurentVar (R := R) j 1) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ ↦ laurentVar_neg_mul_self j 1
    have hterm : ∀ k ∈ Finset.range (n + 1),
        invertLaurent (((-1 : R) ^ k) •
          (esymmLaurent n R k * hsymmLaurent n R (m - (k : ℤ)))) =
        - (((-1 : R) ^ (n - k)) •
          (esymmLaurent n R (n - k : ℕ) *
            hsymmLaurent n R (-m - ((n - k : ℕ) : ℤ)))) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hrec := congrArg (invertLaurent (R := R) (n := n))
        (hsymmLaurent_reciprocity (R := R) hn (m - (k : ℤ)))
      have hinv_p : invertLaurent (∏ j : Fin n, laurentVar (R := R) j (-1)) =
          ∏ j : Fin n, laurentVar (R := R) j 1 := by
        rw [map_prod]
        exact Finset.prod_congr rfl fun j _ ↦ by rw [invertLaurent_laurentVar, neg_neg]
      rw [map_smul, map_mul, hinv_p, invertLaurent_invertLaurent] at hrec
      rw [map_smul, map_mul, invertLaurent_esymmLaurent, hrec]
      have hcast_sub : (n : ℤ) - (k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
      have hcast_arg : -(m - (k : ℤ)) - (n : ℤ) = -m - ((n - k : ℕ) : ℤ) := by omega
      rw [hcast_sub, hcast_arg, mul_smul_comm, smul_smul]
      have hpow : (-1 : R) ^ k * (-1 : R) ^ (n + 1) = -((-1 : R) ^ (n - k)) := by
        have hexp : k + (n + 1) = (n - k) + 1 + 2 * k := by omega
        rw [← pow_add, hexp, pow_add, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, mul_one,
          mul_neg_one]
      rw [hpow, neg_smul]
      congr 2
      calc ((∏ j : Fin n, laurentVar (R := R) j (-1)) * esymmLaurent n R (n - k : ℕ)) *
            ((∏ j : Fin n, laurentVar (R := R) j 1) *
              hsymmLaurent n R (-m - ((n - k : ℕ) : ℤ)))
          = ((∏ j : Fin n, laurentVar (R := R) j (-1)) *
              (∏ j : Fin n, laurentVar (R := R) j 1)) *
            (esymmLaurent n R (n - k : ℕ) *
              hsymmLaurent n R (-m - ((n - k : ℕ) : ℤ))) := by ring
        _ = esymmLaurent n R (n - k : ℕ) *
              hsymmLaurent n R (-m - ((n - k : ℕ) : ℤ)) := by rw [hinv_prod, one_mul]
    have hsum_refl := Finset.sum_range_reflect (fun k ↦ ((-1 : R) ^ k) •
      (esymmLaurent n R k * hsymmLaurent n R (-m - (k : ℤ)))) (n + 1)
    simp only [Nat.add_sub_cancel] at hsum_refl
    rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, neg_eq_zero, hsum_refl]
    exact sum_esymmLaurent_mul_hsymmLaurent_pos (by omega)
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : (∑ k ∈ Finset.range n',
        ((-1 : R) ^ (k + 1)) •
          (esymmLaurent (n' + 1) R (k + 1 : ℕ) *
            hsymmLaurent (n' + 1) R (0 - ((k + 1 : ℕ) : ℤ)))) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_lt : k < n' := Finset.mem_range.mp hk
      have h1 : -((n' + 1 : ℕ) : ℤ) < 0 - ((k + 1 : ℕ) : ℤ) := by omega
      have h2 : 0 - ((k + 1 : ℕ) : ℤ) < 0 := by omega
      rw [hsymmLaurent_eq_zero_of_neg_lt h1 h2, mul_zero, smul_zero]
    have hzero : ((-1 : R) ^ 0) •
        (esymmLaurent (n' + 1) R (0 : ℕ) * hsymmLaurent (n' + 1) R (0 - (0 : ℕ))) = 1 := by
      simp [esymmLaurent_zero]
    have htop : ((-1 : R) ^ (n' + 1)) •
        (esymmLaurent (n' + 1) R (n' + 1 : ℕ) *
          hsymmLaurent (n' + 1) R (0 - ((n' + 1 : ℕ) : ℤ))) = -1 := by
      have harg : (0 : ℤ) - ((n' + 1 : ℕ) : ℤ) = -((n' + 1 : ℕ) : ℤ) := zero_sub _
      rw [harg, esymmLaurent_top, hsymmLaurent_reciprocity hn]
      have hsub : -(-((n' + 1 : ℕ) : ℤ)) - ((n' + 1 : ℕ) : ℤ) = 0 := by omega
      rw [hsub, hsymmLaurent_zero, map_one, mul_one, mul_smul_comm, smul_smul]
      have hpow : (-1 : R) ^ (n' + 1) * (-1 : R) ^ (n' + 1 + 1) = -1 := by
        rw [← pow_add, show (n' + 1) + (n' + 1 + 1) = 1 + 2 * (n' + 1) by omega,
          pow_add, pow_one, pow_mul, neg_one_sq, one_pow, mul_one]
      have hprod : (∏ j : Fin (n' + 1), laurentVar (R := R) j 1) *
          (∏ j : Fin (n' + 1), laurentVar (R := R) j (-1)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ ↦ laurentVar_mul_neg_self j 1
      rw [hpow, hprod, neg_one_smul]
    rw [hmid, zero_add, hzero, htop, add_neg_cancel]
  · exact sum_esymmLaurent_mul_hsymmLaurent_pos hm

end ElementaryConvolution

/-! ### Composite Snakes and the Koike Matrix -/

section CompositeSnakes

/-- **Composite snake** `b ⊖ a : Fin n → ℤ` associated with nonnegative integer tuples
`a : Fin p → ℕ` and `b : Fin q → ℕ` satisfying `p + q ≤ n`:
`(b_0, ..., b_{q-1}, 0^{n - p - q}, -a_{p-1}, ..., -a_0)`. -/
def koikeTuple {n p q : ℕ} (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ) : Fin n → ℤ :=
  fun r ↦
    if h1 : (r : ℕ) < q then (b ⟨r, h1⟩ : ℤ)
    else if h2 : (r : ℕ) < n - p then 0
    else -(a ⟨n - 1 - (r : ℕ), by omega⟩ : ℤ)

/-- Unfolding lemma for `koikeTuple`. -/
theorem koikeTuple_def {n p q : ℕ} (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ)
    (r : Fin n) :
    koikeTuple hpq a b r =
      if h1 : (r : ℕ) < q then (b ⟨r, h1⟩ : ℤ)
      else if h2 : (r : ℕ) < n - p then 0
      else -(a ⟨n - 1 - (r : ℕ), by omega⟩ : ℤ) :=
  rfl

/-- Evaluation of `koikeTuple` in the leading `b`-block (`r < q`). -/
theorem koikeTuple_of_lt {n p q : ℕ} (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ)
    {r : Fin n} (hr : (r : ℕ) < q) :
    koikeTuple hpq a b r = (b ⟨r, hr⟩ : ℤ) := by
  simp only [koikeTuple_def, hr, ↓reduceDIte]

/-- Evaluation of `koikeTuple` in the middle zero block (`q ≤ r < n - p`). -/
theorem koikeTuple_of_le_of_lt {n p q : ℕ} (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ)
    {r : Fin n} (hq : q ≤ (r : ℕ)) (hp : (r : ℕ) < n - p) :
    koikeTuple hpq a b r = 0 := by
  have h1 : ¬ (r : ℕ) < q := not_lt.mpr hq
  simp only [koikeTuple_def, h1, hp, ↓reduceDIte]

/-- Evaluation of `koikeTuple` in the trailing negated-`a` block (`n - p ≤ r`). -/
theorem koikeTuple_of_sub_le {n p q : ℕ} (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ)
    {r : Fin n} (hr : n - p ≤ (r : ℕ)) :
    koikeTuple hpq a b r = -(a ⟨n - 1 - (r : ℕ), by have := r.isLt; omega⟩ : ℤ) := by
  have h1 : ¬ (r : ℕ) < q := by omega
  have h2 : ¬ (r : ℕ) < n - p := not_lt.mpr hr
  simp only [koikeTuple_def, h1, h2, ↓reduceDIte]

/-- Order-reversing and negating `koikeTuple hpq a b` yields `koikeTuple (by omega) b a`. -/
theorem koikeTuple_rev_neg {n p q : ℕ} (hpq : p + q ≤ n) (a : Fin p → ℕ) (b : Fin q → ℕ) :
    (fun r : Fin n ↦ -(koikeTuple hpq a b (Fin.rev r))) =
      koikeTuple (by omega : q + p ≤ n) b a := by
  ext r
  have hr := r.isLt
  have hrev_val : (Fin.rev r : ℕ) = n - 1 - (r : ℕ) := by rw [Fin.val_rev]; omega
  by_cases h1 : (r : ℕ) < p
  · have hsub : n - p ≤ (Fin.rev r : ℕ) := by omega
    rw [koikeTuple_of_sub_le hpq a b hsub, koikeTuple_of_lt (by omega) b a h1, neg_neg]
    exact congrArg (fun x : ℕ ↦ (x : ℤ)) (congrArg a (Fin.ext (by dsimp only; omega)))
  · by_cases h2 : (r : ℕ) < n - q
    · have hq' : q ≤ (Fin.rev r : ℕ) := by omega
      have hp' : (Fin.rev r : ℕ) < n - p := by omega
      rw [koikeTuple_of_le_of_lt hpq a b hq' hp',
        koikeTuple_of_le_of_lt (by omega) b a (not_lt.mp h1) h2, neg_zero]
    · have hlt : (Fin.rev r : ℕ) < q := by omega
      have hsub : n - q ≤ (r : ℕ) := not_lt.mp h2
      rw [koikeTuple_of_lt hpq a b hlt, koikeTuple_of_sub_le (by omega) b a hsub]
      exact congrArg (fun x : ℕ ↦ -(x : ℤ)) (congrArg b (Fin.ext (by dsimp only; omega)))

/-- If `b` and `a` are weakly decreasing (`Antitone`), then `koikeTuple hpq a b` is weakly
decreasing (`Antitone`). -/
theorem antitone_koikeTuple {n p q : ℕ} {hpq : p + q ≤ n} {a : Fin p → ℕ} {b : Fin q → ℕ}
    (hb : Antitone b) (ha : Antitone a) : Antitone (koikeTuple hpq a b) := by
  intro i j hij
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := hij
  have hi_lt := i.isLt
  have hj_lt := j.isLt
  by_cases hi1 : (i : ℕ) < q
  · rw [koikeTuple_of_lt hpq a b hi1]
    by_cases hj1 : (j : ℕ) < q
    · rw [koikeTuple_of_lt hpq a b hj1]
      exact Int.ofNat_le.mpr (hb (Fin.le_def.mpr hij_nat))
    · by_cases hj2 : (j : ℕ) < n - p
      · rw [koikeTuple_of_le_of_lt hpq a b (not_lt.mp hj1) hj2]
        exact Int.natCast_nonneg _
      · rw [koikeTuple_of_sub_le hpq a b (not_lt.mp hj2)]
        omega
  · by_cases hi2 : (i : ℕ) < n - p
    · rw [koikeTuple_of_le_of_lt hpq a b (not_lt.mp hi1) hi2]
      by_cases hj2 : (j : ℕ) < n - p
      · rw [koikeTuple_of_le_of_lt hpq a b (by omega) hj2]
      · rw [koikeTuple_of_sub_le hpq a b (not_lt.mp hj2)]
        omega
    · have hi_ge : n - p ≤ (i : ℕ) := not_lt.mp hi2
      have hj_ge : n - p ≤ (j : ℕ) := hi_ge.trans hij_nat
      rw [koikeTuple_of_sub_le hpq a b hi_ge, koikeTuple_of_sub_le hpq a b hj_ge, neg_le_neg_iff]
      refine Int.ofNat_le.mpr (ha (Fin.le_def.mpr ?_))
      dsimp only
      omega

end CompositeSnakes

section KoikeMatrixDef

variable {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]

variable (n R) in
/-- **Koike's composite Jacobi–Trudi matrix** `M_{p,q}(b, a)` of size `(p + q) × (p + q)` over
`AddMonoidAlgebra R (Fin n →₀ ℤ)`: its `(i, j)`-entry is
`h^-_{a_{p - 1 - i} + i - j}` for `i < p` and `h^+_{b_{i - p} - i + j}` for `p ≤ i < p + q`. -/
noncomputable def koikeMatrix {p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ) :
    Matrix (Fin (p + q)) (Fin (p + q)) (AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < p then
      hMinusLaurent n R ((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ))
    else
      hPlusLaurent n R ((b ⟨(i : ℕ) - p, by omega⟩ : ℤ) - (i : ℤ) + (j : ℤ))

variable (n R) in
/-- Unfolding lemma for `koikeMatrix`. -/
theorem koikeMatrix_def {p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    (i j : Fin (p + q)) :
    koikeMatrix n R a b i j =
      if hi : (i : ℕ) < p then
        hMinusLaurent n R ((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ))
      else
        hPlusLaurent n R ((b ⟨(i : ℕ) - p, by omega⟩ : ℤ) - (i : ℤ) + (j : ℤ)) :=
  rfl

/-- Evaluation of `koikeMatrix` in the top `p` rows (`i < p`). -/
theorem koikeMatrix_apply_of_lt {p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    {i j : Fin (p + q)} (hi : (i : ℕ) < p) :
    koikeMatrix n R a b i j =
      hMinusLaurent n R ((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)) := by
  simp only [koikeMatrix_def, hi, ↓reduceDIte]

/-- Evaluation of `koikeMatrix` in the bottom `q` rows (`p ≤ i`). -/
theorem koikeMatrix_apply_of_le {p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ)
    {i j : Fin (p + q)} (hi : p ≤ (i : ℕ)) :
    koikeMatrix n R a b i j =
      hPlusLaurent n R ((b ⟨(i : ℕ) - p, by have := i.isLt; omega⟩ : ℤ) - (i : ℤ) + (j : ℤ)) := by
  have hnot : ¬ (i : ℕ) < p := not_lt.mpr hi
  simp only [koikeMatrix_def, hnot, ↓reduceDIte]

/-- Change of coefficient ring preserves `koikeMatrix`. -/
@[simp, grind =]
theorem map_koikeMatrix (f : R →+* S) {p q : ℕ} (a : Fin p → ℕ) (b : Fin q → ℕ) :
    (koikeMatrix n R a b).map (AddMonoidAlgebra.mapRingHom (Fin n →₀ ℤ) f) =
      koikeMatrix n S a b := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, koikeMatrix_def]
  split_ifs <;> simp [mapRingHom_hMinusLaurent, mapRingHom_hPlusLaurent]

end KoikeMatrixDef

/-! ### Koike's Composite Jacobi–Trudi Identity and Corollaries -/

section KoikeIdentity

variable {n : ℕ} {R : Type*} [CommRing R]

/-- For every integer `k > -(n : ℤ)`, `hsymmLaurent n R k = hPlusLaurent n R k`. -/
theorem hsymmLaurent_eq_hPlusLaurent {k : ℤ} (hk : -(n : ℤ) < k) :
    hsymmLaurent n R k = hPlusLaurent n R k := by
  by_cases hk0 : 0 ≤ k
  · exact (hPlusLaurent_of_nonneg hk0).symm
  · push Not at hk0
    rw [hsymmLaurent_eq_zero_of_neg_lt hk hk0, hPlusLaurent_of_neg hk0]

private def koikeColOffset (n t : ℕ) (c : Fin n) : ℤ :=
  if (c : ℕ) < n - t then (c : ℤ) else (c : ℤ) - (n : ℤ)

variable (n R) in
private noncomputable def koikeStepMatrix (d : Fin n → ℤ) (t : ℕ) :
    Matrix (Fin n) (Fin n) (AddMonoidAlgebra R (Fin n →₀ ℤ)) :=
  Matrix.of fun r c ↦ hsymmLaurent n R (d r - (r : ℤ) + koikeColOffset n t c)

private theorem koikeColOffset_zero (c : Fin n) : koikeColOffset n 0 c = (c : ℤ) := by
  have hc := c.isLt
  simp [koikeColOffset, hc]

private theorem koikeColOffset_step_ne {t : ℕ} (ht : t < n) {c : Fin n}
    (hc : c ≠ ⟨n - 1 - t, by omega⟩) :
    koikeColOffset n (t + 1) c = koikeColOffset n t c := by
  have hne : (c : ℕ) ≠ n - 1 - t := fun h ↦ hc (Fin.ext h)
  by_cases hlt : (c : ℕ) < n - 1 - t
  · have h1 : (c : ℕ) < n - (t + 1) := by omega
    have h2 : (c : ℕ) < n - t := by omega
    simp [koikeColOffset, h1, h2]
  · have h1 : ¬ (c : ℕ) < n - (t + 1) := by omega
    have h2 : ¬ (c : ℕ) < n - t := by omega
    simp [koikeColOffset, h1, h2]

private theorem det_koikeStepMatrix_step (hn : 1 ≤ n) (d : Fin n → ℤ) {t : ℕ} (ht : t < n) :
    (koikeStepMatrix n R d t).det =
      (((-1 : R) ^ (n + 1)) • ∏ j : Fin n, laurentVar (R := R) j 1) *
        (koikeStepMatrix n R d (t + 1)).det := by
  let piv : Fin n := ⟨n - 1 - t, by omega⟩
  have hpiv_val : koikeColOffset n t piv = (n - 1 - t : ℕ) := by
    have hlt : (piv : ℕ) < n - t := by simp only [piv]; omega
    simp [koikeColOffset, piv, hlt]
  have hpiv_succ : koikeColOffset n (t + 1) piv = koikeColOffset n t piv - (n : ℤ) := by
    have hnot : ¬ (piv : ℕ) < n - (t + 1) := by simp only [piv]; omega
    rw [koikeColOffset, ite_eq_right hnot, hpiv_val]
  let jIdx : Fin n → ℕ := fun k ↦ (koikeColOffset n t piv - koikeColOffset n t k).toNat
  have hj_bounds : ∀ k : Fin n, 0 ≤ koikeColOffset n t piv - koikeColOffset n t k ∧
      koikeColOffset n t piv - koikeColOffset n t k < (n : ℤ) := fun k ↦ by
    have hk := k.isLt
    rw [hpiv_val]
    by_cases hlt : (k : ℕ) < n - t
    · rw [koikeColOffset, ite_eq_left hlt]; omega
    · rw [koikeColOffset, ite_eq_right hlt]; omega
  have hj_cast : ∀ k : Fin n, (jIdx k : ℤ) = koikeColOffset n t piv - koikeColOffset n t k :=
    fun k ↦ Int.toNat_of_nonneg (hj_bounds k).1
  have hj_lt : ∀ k : Fin n, jIdx k < n := fun k ↦ by
    have := (hj_bounds k).2; have := hj_cast k; omega
  have hj_inj : Function.Injective jIdx := by
    intro k₁ k₂ heq
    have h1 := hj_cast k₁
    have h2 := hj_cast k₂
    have hoff : koikeColOffset n t k₁ = koikeColOffset n t k₂ := by omega
    by_cases hk1 : (k₁ : ℕ) < n - t <;> by_cases hk2 : (k₂ : ℕ) < n - t
    · simp only [koikeColOffset, hk1, hk2, ↓reduceIte] at hoff
      exact Fin.ext (by omega)
    · simp only [koikeColOffset, hk1, hk2, ↓reduceIte] at hoff
      have := k₁.isLt; have := k₂.isLt; omega
    · simp only [koikeColOffset, hk1, hk2, ↓reduceIte] at hoff
      have := k₁.isLt; have := k₂.isLt; omega
    · simp only [koikeColOffset, hk1, hk2, ↓reduceIte] at hoff
      exact Fin.ext (by omega)
  have hj_img : Finset.univ.image jIdx = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (hj_lt k)
    · rw [Finset.card_image_of_injective _ hj_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_range]
  let c : Fin n → AddMonoidAlgebra R (Fin n →₀ ℤ) := fun k ↦
    ((-1 : R) ^ jIdx k) • esymmLaurent n R (jIdx k)
  have hc_piv : c piv = 1 := by
    have hj0 : jIdx piv = 0 := by simp [jIdx]
    simp [c, hj0, esymmLaurent_zero]
  have hdet_col := Matrix.det_updateCol_sum (koikeStepMatrix n R d t) piv c
  rw [hc_piv, one_smul] at hdet_col
  let α : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
    ((-1 : R) ^ (n + 1)) • ∏ j : Fin n, laurentVar (R := R) j 1
  have hcol_eq : ∀ r : Fin n,
      (∑ k : Fin n, c k • koikeStepMatrix n R d t r k) =
        α * koikeStepMatrix n R d (t + 1) r piv := by
    intro r
    have hconv := sum_esymmLaurent_mul_hsymmLaurent (R := R) hn
      (d r - (r : ℤ) + koikeColOffset n t piv)
    rw [Finset.sum_range_succ, ← hj_img, Finset.sum_image (fun x _ y _ h ↦ hj_inj h)] at hconv
    have hsum_eq : (∑ k : Fin n, c k • koikeStepMatrix n R d t r k) =
        ∑ x : Fin n, ((-1 : R) ^ jIdx x) •
          (esymmLaurent n R (jIdx x) *
            hsymmLaurent n R (d r - (r : ℤ) + koikeColOffset n t piv - (jIdx x : ℤ))) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [c, koikeStepMatrix, Matrix.of_apply, smul_eq_mul, smul_mul_assoc]
      congr 3
      rw [hj_cast k]
      ring
    rw [hsum_eq, eq_neg_of_add_eq_zero_left hconv, esymmLaurent_top]
    have harg : d r - (r : ℤ) + koikeColOffset n t piv - (n : ℤ) =
        d r - (r : ℤ) + koikeColOffset n (t + 1) piv := by
      rw [hpiv_succ]; ring
    rw [koikeStepMatrix, Matrix.of_apply, ← harg]
    dsimp only [α]
    rw [smul_mul_assoc, ← neg_smul, ← mul_neg_one, ← pow_succ]
  let v : Fin n → AddMonoidAlgebra R (Fin n →₀ ℤ) := fun col ↦ if col = piv then α else 1
  have hmat : (koikeStepMatrix n R d t).updateCol piv
      (fun r ↦ ∑ k : Fin n, c k • koikeStepMatrix n R d t r k) =
      Matrix.of fun r col ↦ v col * koikeStepMatrix n R d (t + 1) r col := by
    refine Matrix.ext fun r col ↦ ?_
    by_cases hcol : col = piv
    · subst hcol
      simp only [Matrix.updateCol_self, v, ↓reduceIte, Matrix.of_apply, smul_eq_mul]
      exact hcol_eq r
    · simp only [Matrix.updateCol_ne hcol, Matrix.of_apply, v, ite_eq_right hcol, one_mul,
        koikeStepMatrix]
      rw [koikeColOffset_step_ne ht hcol]
  rw [← hdet_col, hmat, Matrix.det_mul_row]
  congr 1
  simp [v, α]

private theorem det_koikeStepMatrix_zero_eq_pow_mul (hn : 1 ≤ n) (d : Fin n → ℤ)
    {p : ℕ} (hp : p ≤ n) :
    (koikeStepMatrix n R d 0).det =
      ((((-1 : R) ^ (n + 1)) • ∏ j : Fin n, laurentVar (R := R) j 1) ^ p) *
        (koikeStepMatrix n R d p).det := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [ih (by omega), det_koikeStepMatrix_step hn d (by omega), ← mul_assoc, ← pow_succ]

private def koikeShiftPerm (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n) : Equiv.Perm (Fin n) where
  toFun r' := ⟨((r' : ℕ) + (n - p)) % n, Nat.mod_lt _ hn⟩
  invFun r := ⟨((r : ℕ) + p) % n, Nat.mod_lt _ hn⟩
  left_inv r' := by
    ext; dsimp only
    rw [Nat.mod_add_mod, show (r' : ℕ) + (n - p) + p = (r' : ℕ) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r'.isLt]
  right_inv r := by
    ext; dsimp only
    rw [Nat.mod_add_mod, show (r : ℕ) + p + (n - p) = (r : ℕ) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]

private theorem koikeColOffset_koikeShiftPerm (hn : 1 ≤ n) {p : ℕ} (hp : p ≤ n) (c' : Fin n) :
    koikeColOffset n p (koikeShiftPerm hn hp c') = (c' : ℤ) - (p : ℤ) := by
  have hc' := c'.isLt
  by_cases h1 : (c' : ℕ) < p
  · have hmod : ((c' : ℕ) + (n - p)) % n = (c' : ℕ) + (n - p) :=
      Nat.mod_eq_of_lt (by omega)
    have hnot : ¬ (koikeShiftPerm hn hp c' : ℕ) < n - p := by
      change ¬ ((c' : ℕ) + (n - p)) % n < n - p
      rw [hmod]; omega
    rw [koikeColOffset, ite_eq_right hnot]
    change (((((c' : ℕ) + (n - p)) % n : ℕ) : ℤ)) - (n : ℤ) = (c' : ℤ) - (p : ℤ)
    rw [hmod]
    omega
  · have hge : p ≤ (c' : ℕ) := not_lt.mp h1
    have hmod : ((c' : ℕ) + (n - p)) % n = (c' : ℕ) - p := by
      have heq : (c' : ℕ) + (n - p) = ((c' : ℕ) - p) + n := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hlt : (koikeShiftPerm hn hp c' : ℕ) < n - p := by
      change ((c' : ℕ) + (n - p)) % n < n - p
      rw [hmod]; omega
    rw [koikeColOffset, ite_eq_left hlt]
    change (((((c' : ℕ) + (n - p)) % n : ℕ) : ℤ)) = (c' : ℤ) - (p : ℤ)
    rw [hmod]
    omega

/-- **Koike's composite Jacobi–Trudi identity**: for any `p, q : ℕ` with `p + q ≤ n` and any
tuples `a : Fin p → ℕ`, `b : Fin q → ℕ` (without assuming monotonicity),
`schurLaurent n R (koikeTuple hpq a b) = (koikeMatrix n R a b).det`. -/
theorem schurLaurent_koikeTuple {p q : ℕ} (hpq : p + q ≤ n)
    (a : Fin p → ℕ) (b : Fin q → ℕ) :
    schurLaurent n R (koikeTuple hpq a b) = (koikeMatrix n R a b).det := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0 hq0
    have : IsEmpty (Fin (0 + 0)) := ⟨fun i ↦ Fin.elim0 i⟩
    rw [schurLaurent_eq_det_hsymmLaurent, Matrix.det_isEmpty, Matrix.det_isEmpty]
  · let d := koikeTuple hpq a b
    have hstep0 : schurLaurent n R d = (koikeStepMatrix n R d 0).det := by
      rw [schurLaurent_eq_det_hsymmLaurent]
      congr 1
      refine Matrix.ext fun r c ↦ ?_
      simp [koikeStepMatrix, koikeColOffset_zero]
    rw [hstep0, det_koikeStepMatrix_zero_eq_pow_mul hn d (p := p) (by omega)]
    let τ := koikeShiftPerm hn (by omega : p ≤ n)
    let M := (koikeStepMatrix n R d p).submatrix τ τ
    have hperm_det : (koikeStepMatrix n R d p).det = M.det :=
      (Matrix.det_submatrix_equiv_self τ _).symm
    let e : Fin (p + q) ⊕ Fin (n - (p + q)) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    have he_inl : ∀ i : Fin (p + q), (e (Sum.inl i) : ℕ) = (i : ℕ) := fun i ↦ by
      simp [e]
    have he_inr : ∀ i : Fin (n - (p + q)), (e (Sum.inr i) : ℕ) = p + q + (i : ℕ) := fun i ↦ by
      simp [e]
    let B := M.submatrix e e
    have hB_det : M.det = B.det := (Matrix.det_submatrix_equiv_self e M).symm
    have hτ_ge : ∀ r' : Fin n, p ≤ (r' : ℕ) → (τ r' : ℕ) = (r' : ℕ) - p := fun r' hr' ↦ by
      have hr'_lt := r'.isLt
      change ((r' : ℕ) + (n - p)) % n = (r' : ℕ) - p
      have heq : (r' : ℕ) + (n - p) = ((r' : ℕ) - p) + n := by omega
      rw [heq, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    have hτ_lt : ∀ r' : Fin n, (r' : ℕ) < p → (τ r' : ℕ) = (r' : ℕ) + (n - p) := fun r' hr' ↦ by
      change ((r' : ℕ) + (n - p)) % n = (r' : ℕ) + (n - p)
      exact Nat.mod_eq_of_lt (by omega)
    have hM_tail : ∀ r' c' : Fin n, p + q ≤ (r' : ℕ) →
        M r' c' = hsymmLaurent n R ((c' : ℤ) - (r' : ℤ)) := fun r' c' hr' ↦ by
      have hτr := hτ_ge r' (by omega)
      have hq_le : q ≤ (τ r' : ℕ) := by omega
      have hnp_lt : (τ r' : ℕ) < n - p := by have := r'.isLt; omega
      have hdr : d (τ r') = 0 := koikeTuple_of_le_of_lt hpq a b hq_le hnp_lt
      simp only [M, Matrix.submatrix_apply, koikeStepMatrix, Matrix.of_apply, hdr, zero_sub]
      dsimp only [τ]
      rw [koikeColOffset_koikeShiftPerm]
      have hτr_int : ((τ r' : ℕ) : ℤ) = (r' : ℤ) - (p : ℤ) := by omega
      congr 1; rw [hτr_int]; ring
    let B11 := B.submatrix Sum.inl Sum.inl
    let B12 := B.submatrix Sum.inl Sum.inr
    let B22 := B.submatrix Sum.inr Sum.inr
    have hB_blocks : B = Matrix.fromBlocks B11 B12 0 B22 := by
      refine Matrix.ext fun x y ↦ ?_
      rcases x with i | i <;> rcases y with j | j
      · rfl
      · rfl
      · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, B, Matrix.submatrix_apply]
        rw [hM_tail _ _ (by rw [he_inr]; omega), he_inr, he_inl]
        have hi := (e (Sum.inr i)).isLt
        have hi' : p + q + (i : ℕ) < n := by rw [← he_inr]; exact hi
        refine hsymmLaurent_eq_zero_of_neg_lt ?_ ?_ <;> omega
      · rfl
    have hB22_det : B22.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular (M := B22) fun i j (hij : j < i) ↦ ?_]
      · refine Finset.prod_eq_one fun i _ ↦ ?_
        simp only [B22, B, Matrix.submatrix_apply]
        rw [hM_tail _ _ (by rw [he_inr]; omega), sub_self, hsymmLaurent_zero]
      · simp only [B22, B, Matrix.submatrix_apply]
        rw [hM_tail _ _ (by rw [he_inr]; omega), he_inr, he_inr]
        have hi' : p + q + (i : ℕ) < n := by rw [← he_inr]; exact (e (Sum.inr i)).isLt
        have hij_nat : (j : ℕ) < (i : ℕ) := hij
        refine hsymmLaurent_eq_zero_of_neg_lt ?_ ?_ <;> omega
    let α : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
      ((-1 : R) ^ (n + 1)) • ∏ j : Fin n, laurentVar (R := R) j 1
    let αInv : AddMonoidAlgebra R (Fin n →₀ ℤ) :=
      ((-1 : R) ^ (n + 1)) • ∏ j : Fin n, laurentVar (R := R) j (-1)
    let w : Fin (p + q) → AddMonoidAlgebra R (Fin n →₀ ℤ) := fun i ↦
      if (i : ℕ) < p then αInv else 1
    have hB11_eq : B11 = Matrix.of fun i j : Fin (p + q) ↦ w i * koikeMatrix n R a b i j := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [B11, B, M, Matrix.submatrix_apply, koikeStepMatrix, Matrix.of_apply]
      dsimp only [τ]
      rw [koikeColOffset_koikeShiftPerm, he_inl]
      have hj_lt : (j : ℕ) < n := by omega
      by_cases hi : (i : ℕ) < p
      · have hτi : (τ (e (Sum.inl i)) : ℕ) = (i : ℕ) + (n - p) := hτ_lt _ (by rw [he_inl]; exact hi)
        have hsub : n - p ≤ (τ (e (Sum.inl i)) : ℕ) := by omega
        have hdi : d (τ (e (Sum.inl i))) = -(a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) := by
          dsimp only [d]
          rw [koikeTuple_of_sub_le hpq a b hsub]
          exact congrArg (fun x : ℕ ↦ -(x : ℤ)) (congrArg a (Fin.ext (by dsimp only; omega)))
        have hk_gt : -(n : ℤ) < (a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ) := by
          omega
        have hrec := hsymmLaurent_of_le_neg_eq_hMinusLaurent (R := R) hn
          (k := (a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ))
        have hrec' : hsymmLaurent n R
            (-((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)) - (n : ℤ)) =
            αInv * hMinusLaurent n R ((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)) := by
          by_cases hk0 : 0 ≤ (a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)
          · rw [hrec hk0]
            dsimp only [αInv]
            rw [smul_mul_assoc]
          · push Not at hk0
            have hgap1 : -(n : ℤ) <
                -((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)) - (n : ℤ) := by omega
            have hgap2 :
                -((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)) - (n : ℤ) < 0 := by omega
            rw [hsymmLaurent_eq_zero_of_neg_lt hgap1 hgap2, hMinusLaurent_of_neg hk0, mul_zero]
        have harg : d (τ (e (Sum.inl i))) - (τ (e (Sum.inl i)) : ℤ) + ((j : ℤ) - (p : ℤ)) =
            -((a ⟨p - 1 - (i : ℕ), by omega⟩ : ℤ) + (i : ℤ) - (j : ℤ)) - (n : ℤ) := by
          rw [hdi, hτi]
          have : (n - p : ℕ) ≤ n := Nat.sub_le n p
          omega
        change hsymmLaurent n R
            (d (τ (e (Sum.inl i))) - (τ (e (Sum.inl i)) : ℤ) + ((j : ℤ) - (p : ℤ))) =
          w i * koikeMatrix n R a b i j
        rw [harg, hrec', koikeMatrix_apply_of_lt a b hi]
        simp [w, hi]
      · have hi_ge : p ≤ (i : ℕ) := not_lt.mp hi
        have hτi : (τ (e (Sum.inl i)) : ℕ) = (i : ℕ) - p := hτ_ge _ (by rw [he_inl]; exact hi_ge)
        have hlt_q : (τ (e (Sum.inl i)) : ℕ) < q := by have := i.isLt; omega
        have hdi : d (τ (e (Sum.inl i))) =
            (b ⟨(i : ℕ) - p, by have := i.isLt; omega⟩ : ℤ) := by
          dsimp only [d]
          rw [koikeTuple_of_lt hpq a b hlt_q]
          exact congrArg (fun x : ℕ ↦ (x : ℤ)) (congrArg b (Fin.ext (by dsimp only; omega)))
        have harg : d (τ (e (Sum.inl i))) - (τ (e (Sum.inl i)) : ℤ) + ((j : ℤ) - (p : ℤ)) =
            (b ⟨(i : ℕ) - p, by have := i.isLt; omega⟩ : ℤ) - (i : ℤ) + (j : ℤ) := by
          rw [hdi, hτi]; omega
        have hgt : -(n : ℤ) <
            (b ⟨(i : ℕ) - p, by have := i.isLt; omega⟩ : ℤ) - (i : ℤ) + (j : ℤ) := by
          have := i.isLt; omega
        change hsymmLaurent n R
            (d (τ (e (Sum.inl i))) - (τ (e (Sum.inl i)) : ℤ) + ((j : ℤ) - (p : ℤ))) =
          w i * koikeMatrix n R a b i j
        rw [harg, hsymmLaurent_eq_hPlusLaurent hgt, koikeMatrix_apply_of_le a b hi_ge]
        simp [w, hi]
    have hprod_w : (∏ i : Fin (p + q), w i) = αInv ^ p := by
      rw [Fin.prod_univ_add]
      have h1 : (∏ i : Fin p, w (Fin.castAdd q i)) = αInv ^ p := by
        have hconst : (∏ i : Fin p, w (Fin.castAdd q i)) = ∏ _ : Fin p, αInv :=
          Finset.prod_congr rfl fun i _ ↦ by simp [w, i.isLt]
        rw [hconst, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : (∏ i : Fin q, w (Fin.natAdd p i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by simp [w]
      rw [h1, h2, mul_one]
    have hcancel : α * αInv = 1 := by
      have hpow : (-1 : R) ^ (n + 1) * (-1 : R) ^ (n + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hprod : (∏ j : Fin n, laurentVar (R := R) j 1) *
          (∏ j : Fin n, laurentVar (R := R) j (-1)) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ ↦ laurentVar_mul_neg_self j 1
      rw [smul_mul_smul_comm, hpow, hprod, one_smul]
    rw [hperm_det, hB_det, hB_blocks, Matrix.det_fromBlocks_zero₂₁, hB22_det, mul_one,
      hB11_eq, Matrix.det_mul_column, hprod_w, ← mul_assoc, ← mul_pow, hcancel, one_pow, one_mul]

/-- **`p = 0` recovery**: for `q ≤ n`, `schurLaurent n R (koikeTuple (p := 0) (by omega) a b)`
equals the `q × q` Jacobi–Trudi determinant in `hPlusLaurent`. -/
theorem schurLaurent_koikeTuple_zero_left {q : ℕ} (hq : q ≤ n)
    (a : Fin 0 → ℕ) (b : Fin q → ℕ) :
    schurLaurent n R (koikeTuple (p := 0) (by omega) a b) =
      (Matrix.of fun i j : Fin q ↦ hPlusLaurent n R ((b i : ℤ) - (i : ℤ) + (j : ℤ))).det := by
  rw [schurLaurent_koikeTuple,
    ← Matrix.det_submatrix_equiv_self (finCongr (Nat.zero_add q)).symm]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.submatrix_apply, finCongr_symm, finCongr_apply, Matrix.of_apply]
  rw [koikeMatrix_apply_of_le a b (Nat.zero_le _)]
  simp

/-- **`p = 0` polynomial recovery**: `schurLaurent n R (koikeTuple (p := 0) (by omega) a b)`
is the canonical Laurent image of the polynomial Jacobi–Trudi determinant in `hsymmInt`. -/
theorem schurLaurent_koikeTuple_zero_left_eq_toLaurentAlgHom {q : ℕ} (hq : q ≤ n)
    (a : Fin 0 → ℕ) (b : Fin q → ℕ) :
    schurLaurent n R (koikeTuple (p := 0) (by omega) a b) =
      toLaurentAlgHom ((Matrix.of fun i j : Fin q ↦
        hsymmInt (Fin n) R ((b i : ℤ) - (i : ℤ) + (j : ℤ))).det) := by
  rw [schurLaurent_koikeTuple_zero_left hq a b, AlgHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hPlusLaurent_def]

/-- When `b : Fin q → ℕ` is weakly decreasing (`Antitone`) and `q ≤ n`, the `p = 0` composite
snake recovers the polynomial Schur function
`diagramSchurPoly n R (YoungDiagram.ofRowLensFin b hb)`. -/
theorem schurLaurent_koikeTuple_zero_left_of_antitone {q : ℕ} (hq : q ≤ n)
    (a : Fin 0 → ℕ) {b : Fin q → ℕ} (hb : Antitone b) :
    schurLaurent n R (koikeTuple (p := 0) (by omega) a b) =
      toLaurentAlgHom (diagramSchurPoly n R (YoungDiagram.ofRowLensFin b hb)) := by
  rw [schurLaurent_koikeTuple_zero_left_eq_toLaurentAlgHom hq a b,
    diagramSchurPoly_eq_det_hsymmInt n (YoungDiagram.ofRowLensFin b hb)
      (YoungDiagram.colLen_zero_ofRowLensFin_le b hb)]
  congr 2
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.of_apply, YoungDiagram.rowLen_ofRowLensFin]

/-- **`(p, q) = (1, 1)` two-by-two identity**: for `2 ≤ n` and `a, b : ℕ`,
`s_{(b, 0^{n-2}, -a)} = h^-_a * h^+_b - h^-_{a-1} * h^+_{b-1}`. -/
theorem schurLaurent_koikeTuple_one_one (hn2 : 2 ≤ n) (a b : ℕ) :
    schurLaurent n R (koikeTuple (p := 1) (q := 1) hn2 ![a] ![b]) =
      hMinusLaurent n R a * hPlusLaurent n R b -
        hMinusLaurent n R ((a : ℤ) - 1) * hPlusLaurent n R ((b : ℤ) - 1) := by
  rw [schurLaurent_koikeTuple, Matrix.det_fin_two]
  have h00 : koikeMatrix n R ![a] ![b] 0 0 = hMinusLaurent n R a := by
    rw [koikeMatrix_apply_of_lt ![a] ![b] (by decide)]
    simp
  have h01 : koikeMatrix n R ![a] ![b] 0 1 = hMinusLaurent n R ((a : ℤ) - 1) := by
    rw [koikeMatrix_apply_of_lt ![a] ![b] (by decide)]
    simp
  have h10 : koikeMatrix n R ![a] ![b] 1 0 = hPlusLaurent n R ((b : ℤ) - 1) := by
    rw [koikeMatrix_apply_of_le ![a] ![b] (by decide)]
    simp
  have h11 : koikeMatrix n R ![a] ![b] 1 1 = hPlusLaurent n R b := by
    rw [koikeMatrix_apply_of_le ![a] ![b] (by decide)]
    simp
  rw [h00, h01, h10, h11]

/-- **Contragredient duality for composite snakes**:
`invertLaurent (schurLaurent n R (koikeTuple hpq a b)) = schurLaurent n R (koikeTuple _ b a)`. -/
theorem invertLaurent_schurLaurent_koikeTuple {p q : ℕ} (hpq : p + q ≤ n)
    (a : Fin p → ℕ) (b : Fin q → ℕ) :
    invertLaurent (schurLaurent n R (koikeTuple hpq a b)) =
      schurLaurent n R (koikeTuple (by omega : q + p ≤ n) b a) := by
  rw [invertLaurent_schurLaurent, koikeTuple_rev_neg]

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: at `n = 2`, `p = 1`, `q = 1`, `a = ![1]`, `b = ![1]`, Koike's
composite Jacobi–Trudi identity holds with nonzero value over any nontrivial commutative ring
`R`. -/
theorem exists_koike_witness [Nontrivial R] :
    schurLaurent 2 R (koikeTuple (p := 1) (q := 1) (by decide : 1 + 1 ≤ 2) ![1] ![1]) =
      (koikeMatrix 2 R ![1] ![1]).det ∧
    (koikeMatrix 2 R ![1] ![1]).det ≠ 0 := by
  have heq := schurLaurent_koikeTuple (n := 2) (R := R) (p := 1) (q := 1)
    (by decide : 1 + 1 ≤ 2) ![1] ![1]
  refine ⟨heq, ?_⟩
  rw [← heq]
  have ha : Antitone (![1] : Fin 1 → ℕ) := fun i j _ ↦ by
    fin_cases i; fin_cases j; exact le_rfl
  have hanti : Antitone (koikeTuple (p := 1) (q := 1) (by decide : 1 + 1 ≤ 2) ![1] ![1]) :=
    antitone_koikeTuple ha ha
  exact (linearIndependent_schurLaurent (n := 2) (R := R)).ne_zero ⟨_, hanti⟩

/-- Hypothesis-sharpness witness for `sum_esymmLaurent_mul_hsymmLaurent`: the hypothesis `1 ≤ n`
cannot be dropped, because at `n = 0` and `m = 0` the single `k = 0` term evaluates to `1 ≠ 0`
over any nontrivial commutative ring `R`. -/
theorem exists_sum_esymm_mul_hsymm_zero_sharpness [Nontrivial R] :
    (∑ k ∈ Finset.range (0 + 1),
      ((-1 : R) ^ k) • (esymmLaurent 0 R k * hsymmLaurent 0 R (0 - (k : ℤ)))) = 1 ∧
    (∑ k ∈ Finset.range (0 + 1),
      ((-1 : R) ^ k) • (esymmLaurent 0 R k * hsymmLaurent 0 R (0 - (k : ℤ)))) ≠ 0 := by
  have hsum : (∑ k ∈ Finset.range (0 + 1),
      ((-1 : R) ^ k) • (esymmLaurent 0 R k * hsymmLaurent 0 R (0 - (k : ℤ)))) = 1 := by
    simp [esymmLaurent_zero]
  exact ⟨hsum, by rw [hsum]; exact one_ne_zero⟩

/-- Hypothesis-sharpness witness for `schurLaurent_koikeTuple`: the bound `p + q ≤ n` cannot be
dropped. At `n = 1`, `p = 1`, `q = 1`, `a = ![1]`, `b = ![2]`, `¬ (1 + 1 ≤ 1)`, and the Koike
determinant `(koikeMatrix 1 R ![1] ![2]).det` vanishes whereas `schurLaurent 1 R ![2 - 1] ≠ 0`
over any nontrivial commutative ring `R`. -/
theorem exists_koike_bound_sharpness [Nontrivial R] :
    ¬ (1 + 1 ≤ 1) ∧
    (koikeMatrix 1 R ![1] ![2]).det = 0 ∧
    (koikeMatrix 1 R ![1] ![2]).det ≠ schurLaurent 1 R ![2 - 1] := by
  have h00 : koikeMatrix 1 R ![1] ![2] 0 0 = hMinusLaurent 1 R 1 := by
    rw [koikeMatrix_apply_of_lt ![1] ![2] (by decide)]; simp
  have h01 : koikeMatrix 1 R ![1] ![2] 0 1 = hMinusLaurent 1 R 0 := by
    rw [koikeMatrix_apply_of_lt ![1] ![2] (by decide)]; simp
  have h10 : koikeMatrix 1 R ![1] ![2] 1 0 = hPlusLaurent 1 R 1 := by
    rw [koikeMatrix_apply_of_le ![1] ![2] (by decide)]; simp
  have h11 : koikeMatrix 1 R ![1] ![2] 1 1 = hPlusLaurent 1 R 2 := by
    rw [koikeMatrix_apply_of_le ![1] ![2] (by decide)]; simp
  have hplus1 : hPlusLaurent 1 R 1 = laurentVar (0 : Fin 1) 1 := by
    rw [hPlusLaurent_of_nonneg (by decide), hsymmLaurent_def,
      show (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} from rfl, hsymmFinset_singleton]
  have hplus2 : hPlusLaurent 1 R 2 = laurentVar (0 : Fin 1) 2 := by
    rw [hPlusLaurent_of_nonneg (by decide), hsymmLaurent_def,
      show (Finset.univ : Finset (Fin 1)) = {(0 : Fin 1)} from rfl, hsymmFinset_singleton]
  have hminus1 : hMinusLaurent 1 R 1 = laurentVar (0 : Fin 1) (-1) := by
    rw [hMinusLaurent_def, hplus1, invertLaurent_laurentVar]
  have hdet0 : (koikeMatrix 1 R ![1] ![2]).det = 0 := by
    rw [Matrix.det_fin_two, h00, h01, h10, h11, hminus1, hMinusLaurent_zero, hplus1, hplus2,
      one_mul, ← laurentVar_add]
    simp [sub_self]
  have hne : schurLaurent 1 R ![2 - 1] ≠ 0 := by
    have hanti : Antitone (![2 - 1] : Fin 1 → ℤ) := fun i j _ ↦ by
      fin_cases i; fin_cases j; exact le_rfl
    exact (linearIndependent_schurLaurent (n := 1) (R := R)).ne_zero ⟨_, hanti⟩
  refine ⟨by decide, hdet0, ?_⟩
  rw [hdet0]
  exact hne.symm

end KoikeIdentity

end ExtendedSchur

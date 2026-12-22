module

public import PaperLib.LinearAlgebra.LeonardPair.CommutatorSpan

/-!
# Tridiagonal Commutator Relations for Leonard Pairs

Spectral characterization, existence, and uniqueness of the cubic tridiagonal commutator relations
for Leonard pairs $(A, A^*)$:

- Equivalence between `IsTridiagonalRelation` / `IsTridiagonalRelationPair` and vanishing of
  $P_{\beta, \gamma, \varrho}(\theta_{i-1}, \theta_i)$ and
  $P_{\beta, \gamma^*, \varrho^*}(\theta^*_{i-1}, \theta^*_i)$ for $1 \le i \le d$.
- Existence of a scalar $5$-tuple $(\beta, \gamma, \gamma^*, \varrho, \varrho^*) \in K^5$
  satisfying both tridiagonal commutator relations for every Leonard pair, and uniqueness when
  $d \ge 3$.

## Main declarations

- `Module.End.FormsLeonardPair.exists_isTridiagonalRelationPair`,
  `Module.End.FormsLeonardPair.eq_of_isTridiagonalRelationPair`,
  `Module.End.FormsLeonardPair.existsUnique_isTridiagonalRelationPair`.
- `Module.End.exists_formsLeonardPair_fin_two_not_unique_tridiagonal`.
-/

@[expose] public section

open Finset Polynomial

namespace Module.End

section TridiagonalRelations

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma sandwich_pow_commutator_zero {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {m : ℕ} {k : Fin (d + 1)} (hmk : m < (k : ℕ)) :
    basisIdempotent Astar bstar k * (A ^ m * Astar - Astar * A ^ m) *
      basisIdempotent Astar bstar 0 = 0 := by
  have h1 : basisIdempotent Astar bstar k * (A ^ m * Astar) *
      basisIdempotent Astar bstar 0 = 0 := by
    have hlt : (m : ℤ) + (0 : ℤ) < |(k : ℤ) - ((0 : Fin (d + 1)) : ℤ)| := by
      simp only [add_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, sub_zero,
        Nat.abs_cast, Nat.cast_lt]
      exact hmk
    simpa [mul_assoc] using
      basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := m) (s := 0) hlt
  have h2 : basisIdempotent Astar bstar k * (Astar * A ^ m) *
      basisIdempotent Astar bstar 0 = 0 := by
    have hlt : (0 : ℤ) + (m : ℤ) < |(k : ℤ) - ((0 : Fin (d + 1)) : ℤ)| := by
      simp only [zero_add, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero, sub_zero,
        Nat.abs_cast, Nat.cast_lt]
      exact hmk
    simpa [mul_assoc] using
      basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 0) (s := m) hlt
  rw [mul_sub, sub_mul, h1, h2, sub_zero]

private lemma sandwich_pow_commutator_self {d : ℕ} {A Astar : Module.End K V}
    {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    (k : Fin (d + 1)) :
    basisIdempotent Astar bstar k * (A ^ (k : ℕ) * Astar - Astar * A ^ (k : ℕ)) *
      basisIdempotent Astar bstar 0 =
      (basisDiag Astar bstar 0 - basisDiag Astar bstar k) •
        (basisIdempotent Astar bstar k * A ^ (k : ℕ) * basisIdempotent Astar bstar 0) := by
  have h1 : basisIdempotent Astar bstar k * (A ^ (k : ℕ) * Astar) *
      basisIdempotent Astar bstar 0 =
      basisDiag Astar bstar 0 •
        (basisIdempotent Astar bstar k * A ^ (k : ℕ) * basisIdempotent Astar bstar 0) := by
    have hsub : (k : ℤ) - ((0 : Fin (d + 1)) : ℤ) = ((k : ℕ) : ℤ) + (0 : ℤ) := by simp
    simpa [mul_assoc] using
      basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := k) (s := 0) hsub
  have h2 : basisIdempotent Astar bstar k * (Astar * A ^ (k : ℕ)) *
      basisIdempotent Astar bstar 0 =
      basisDiag Astar bstar k •
        (basisIdempotent Astar bstar k * A ^ (k : ℕ) * basisIdempotent Astar bstar 0) := by
    have hsub : (k : ℤ) - ((0 : Fin (d + 1)) : ℤ) = (0 : ℤ) + ((k : ℕ) : ℤ) := by simp
    simpa [mul_assoc] using
      basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 0) (s := k) hsub
  rw [mul_sub, sub_mul, h1, h2, ← sub_smul]

private lemma mul_tridiagonalExpr_sub_comm (A Astar : Module.End K V) (β γ ϱ : K) :
    A * tridiagonalExpr A Astar β γ ϱ - tridiagonalExpr A Astar β γ ϱ * A =
      (A ^ 3 * Astar - (β + 1) • (A ^ 2 * Astar * A) +
        (β + 1) • (A * Astar * A ^ 2) - Astar * A ^ 3) -
      γ • (A ^ 2 * Astar - Astar * A ^ 2) -
      ϱ • (A * Astar - Astar * A) := by
  rw [tridiagonalExpr_def]
  have hA3 : A * (A ^ 2 * Astar) = A ^ 3 * Astar := by rw [← mul_assoc, ← pow_succ']
  have hA3' : (Astar * A ^ 2) * A = Astar * A ^ 3 := by rw [mul_assoc, ← pow_succ]
  have h1 : A * (A * Astar * A) = A ^ 2 * Astar * A := by simp only [sq, mul_assoc]
  have h2 : (A * Astar * A) * A = A * Astar * A ^ 2 := by simp only [sq, mul_assoc]
  have h3 : A * (Astar * A ^ 2) = A * Astar * A ^ 2 := by rw [mul_assoc]
  have h4 : A * (A * Astar) = A ^ 2 * Astar := by rw [← mul_assoc, ← sq]
  have h5 : A * (Astar * A) = A * Astar * A := by rw [mul_assoc]
  have h6 : (Astar * A) * A = Astar * A ^ 2 := by rw [mul_assoc, ← sq]
  simp only [mul_sub, sub_mul, mul_add, add_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, hA3, hA3', h1, h2, h3, h4, h5, h6, add_smul, one_smul,
    smul_sub, smul_add]
  abel

private lemma exists_first_tridiagonal_of_ge_three {d : ℕ} (hd3 : 3 ≤ d)
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar) :
    ∃ β γ ϱ : K, IsTridiagonalRelation A Astar β γ ϱ := by
  have hθ := injective_basisDiag_of_isLeonardBasis hb hbstar
  have hact := apply_basis_of_isLeonardBasis hb
  have hθs := injective_basisDiag_of_isLeonardBasis hbstar hb
  have hA2_mem : A ^ 2 ∈ Algebra.adjoin K ({A} : Set (Module.End K V)) :=
    Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton K A) 2
  have hA_mem : A ∈ Algebra.adjoin K ({A} : Set (Module.End K V)) :=
    Algebra.self_mem_adjoin_singleton K A
  rcases exists_mem_adjoin_commutator_of_mem_adjoin hb hbstar hA2_mem hA_mem with ⟨Z, hZ, hZA⟩
  rcases exists_poly_degree_le_of_mem_adjoin hθ hact hZ with ⟨p, hp_deg, rfl⟩
  have hp_sum : ∀ N : ℕ, p.natDegree < N →
      Polynomial.aeval A p * Astar - Astar * Polynomial.aeval A p =
        ∑ m ∈ Finset.range N, p.coeff m • (A ^ m * Astar - Astar * A ^ m) := by
    intro N hN
    conv_lhs => rw [as_sum_range' p N hN]
    simp only [map_sum, aeval_monomial, ← Algebra.smul_def, Finset.sum_mul, Finset.mul_sum,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_sub, ← Finset.sum_sub_distrib]
  have hk_le3 : p.natDegree ≤ 3 := by
    by_contra hk_gt
    have hk_le_d : p.natDegree ≤ d := natDegree_le_of_degree_le hp_deg
    have hp_ne : p ≠ 0 := by
      intro hp0; rw [hp0, natDegree_zero] at hk_gt; omega
    let kf : Fin (d + 1) := ⟨p.natDegree, by omega⟩
    have hLHS : basisIdempotent Astar bstar kf * (A ^ 2 * Astar * A - A * Astar * A ^ 2) *
        basisIdempotent Astar bstar 0 = 0 := by
      have hlt1 : (2 : ℤ) + (1 : ℤ) < |(kf : ℤ) - ((0 : Fin (d + 1)) : ℤ)| := by
        simp [kf]; omega
      have hlt2 : (1 : ℤ) + (2 : ℤ) < |(kf : ℤ) - ((0 : Fin (d + 1)) : ℤ)| := by
        simp [kf]; omega
      rw [mul_sub, sub_mul]
      have z1 := basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 2) (s := 1) hlt1
      have z2 := basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 1) (s := 2) hlt2
      simp only [pow_one, mul_assoc] at z1 z2 ⊢
      rw [z1, z2, sub_zero]
    have hRHS : basisIdempotent Astar bstar kf *
        (Polynomial.aeval A p * Astar - Astar * Polynomial.aeval A p) *
        basisIdempotent Astar bstar 0 =
        (p.coeff p.natDegree * (basisDiag Astar bstar 0 - basisDiag Astar bstar kf)) •
          (basisIdempotent Astar bstar kf * A ^ p.natDegree *
            basisIdempotent Astar bstar 0) := by
      rw [hp_sum (p.natDegree + 1) (Nat.lt_succ_self _), Finset.mul_sum, Finset.sum_mul,
        Finset.sum_eq_single p.natDegree]
      · rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          sandwich_pow_commutator_self hb hbstar kf, smul_smul]
      · intro m hm hmk
        have hmlt : m < (kf : ℕ) := by
          have := Finset.mem_range.mp hm; simp [kf]; omega
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          sandwich_pow_commutator_zero hb hbstar hmlt, smul_zero]
      · simp
    rw [hZA, hRHS] at hLHS
    have hpow_ne : basisIdempotent Astar bstar kf * A ^ p.natDegree *
        basisIdempotent Astar bstar 0 ≠ 0 :=
      basisIdempotent_pow_ne_zero_of_eq hb hbstar (by simp [kf])
    have hsc0 := (smul_eq_zero.mp hLHS).resolve_right hpow_ne
    have hc_ne : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp_ne
    have hdiff_ne : basisDiag Astar bstar 0 - basisDiag Astar bstar kf ≠ 0 :=
      sub_ne_zero.mpr (hθs.ne (by
        intro heq; have := congr_arg Fin.val heq; simp only [Fin.val_zero, kf] at this; omega))
    exact mul_ne_zero hc_ne hdiff_ne hsc0
  have hc3_ne : p.coeff 3 ≠ 0 := by
    intro hc3
    let f3 : Fin (d + 1) := ⟨3, by omega⟩
    have hLHS : basisIdempotent Astar bstar f3 * (A ^ 2 * Astar * A - A * Astar * A ^ 2) *
        basisIdempotent Astar bstar 0 =
        (basisDiag Astar bstar ⟨1, by omega⟩ - basisDiag Astar bstar ⟨2, by omega⟩) •
          (basisIdempotent Astar bstar f3 * A ^ 3 * basisIdempotent Astar bstar 0) := by
      have hs1 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 2) (s := 1)
        (i := f3) (j := 0) (by simp [f3])
      have hs2 := basisIdempotent_pow_mul_pow_of_sub_eq hb hbstar (r := 1) (s := 2)
        (i := f3) (j := 0) (by simp [f3])
      rw [mul_sub, sub_mul]
      simp only [pow_one, Fin.val_zero, zero_add, mul_assoc] at hs1 hs2 ⊢
      rw [hs1, hs2, ← sub_smul]
    have hRHS : basisIdempotent Astar bstar f3 *
        (Polynomial.aeval A p * Astar - Astar * Polynomial.aeval A p) *
        basisIdempotent Astar bstar 0 = 0 := by
      rw [hp_sum 4 (by omega), Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm4 : m < 4 := Finset.mem_range.mp hm
      by_cases hm3 : m = 3
      · subst hm3; simp [hc3]
      · have hmlt : m < (f3 : ℕ) := by simp [f3]; omega
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          sandwich_pow_commutator_zero hb hbstar hmlt, smul_zero]
    rw [hZA, hRHS] at hLHS
    have hpow_ne : basisIdempotent Astar bstar f3 * A ^ 3 *
        basisIdempotent Astar bstar 0 ≠ 0 :=
      basisIdempotent_pow_ne_zero_of_eq hb hbstar (by simp [f3])
    have hsc0 := (smul_eq_zero.mp hLHS.symm).resolve_right hpow_ne
    have hdiff_ne : basisDiag Astar bstar ⟨1, by omega⟩ -
        basisDiag Astar bstar ⟨2, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (hθs.ne (by intro heq; have := congr_arg Fin.val heq; simp at this))
    exact hdiff_ne hsc0
  let c3 := p.coeff 3
  let β : K := c3⁻¹ - 1
  let γ : K := -c3⁻¹ * p.coeff 2
  let ϱ : K := -c3⁻¹ * p.coeff 1
  refine ⟨β, γ, ϱ, ?_⟩
  have hexp := hp_sum 4 (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hexp
  have h0 : A ^ 0 * Astar - Astar * A ^ 0 = 0 := by simp
  rw [h0, smul_zero, zero_add, pow_one] at hexp
  rw [hexp] at hZA
  have hscaled := congr_arg (c3⁻¹ • ·) hZA
  have hc3_inv : c3⁻¹ * p.coeff 3 = 1 := inv_mul_cancel₀ hc3_ne
  rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, hc3_inv, one_smul] at hscaled
  rw [isTridiagonalRelation_def, mul_tridiagonalExpr_sub_comm]
  have hβ1 : β + 1 = c3⁻¹ := by simp [β]
  have hng : γ = -(c3⁻¹ * p.coeff 2) := by simp [γ]
  have hnr : ϱ = -(c3⁻¹ * p.coeff 1) := by simp [ϱ]
  have hrearr :
      A ^ 3 * Astar - c3⁻¹ • (A ^ 2 * Astar * A) + c3⁻¹ • (A * Astar * A ^ 2) - Astar * A ^ 3 =
        (A ^ 3 * Astar - Astar * A ^ 3) - c3⁻¹ • (A ^ 2 * Astar * A - A * Astar * A ^ 2) := by
    rw [smul_sub]; abel
  rw [hβ1, hng, hnr, hrearr, neg_smul, neg_smul, hscaled]
  abel

private lemma isBetaRecurrent_dual_of_isTridiagonalRelation {d : ℕ}
    {A Astar : Module.End K V} {b bstar : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis A Astar b) (hbstar : IsLeonardBasis Astar A bstar)
    {β γ ϱ : K} (hrel1 : IsTridiagonalRelation A Astar β γ ϱ) :
    IsBetaRecurrent β (basisDiag Astar bstar) := by
  intro i hi
  let fi : Fin (d + 1) := ⟨i, by omega⟩
  let fi3 : Fin (d + 1) := ⟨i + 3, by omega⟩
  have h0 : basisIdempotent Astar bstar fi *
      (A * tridiagonalExpr A Astar β γ ϱ - tridiagonalExpr A Astar β γ ϱ * A) *
      basisIdempotent Astar bstar fi3 = 0 := by
    have hrel1_eq := hrel1
    rw [isTridiagonalRelation_def] at hrel1_eq
    rw [hrel1_eq, mul_zero, zero_mul]
  rw [mul_tridiagonalExpr_sub_comm] at h0
  have hlow2 : basisIdempotent Astar bstar fi * (A ^ 2 * Astar - Astar * A ^ 2) *
      basisIdempotent Astar bstar fi3 = 0 := by
    have hlt1 : (2 : ℤ) + (0 : ℤ) < |(fi : ℤ) - (fi3 : ℤ)| := by simp [fi, fi3]
    have hlt2 : (0 : ℤ) + (2 : ℤ) < |(fi : ℤ) - (fi3 : ℤ)| := by simp [fi, fi3]
    rw [mul_sub, sub_mul]
    have z1 := basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 2) (s := 0) hlt1
    have z2 := basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 0) (s := 2) hlt2
    simp only [pow_zero, mul_one, mul_assoc] at z1 z2 ⊢
    rw [z1, z2, sub_zero]
  have hlow1 : basisIdempotent Astar bstar fi * (A * Astar - Astar * A) *
      basisIdempotent Astar bstar fi3 = 0 := by
    have hlt1 : (1 : ℤ) + (0 : ℤ) < |(fi : ℤ) - (fi3 : ℤ)| := by simp [fi, fi3]
    have hlt2 : (0 : ℤ) + (1 : ℤ) < |(fi : ℤ) - (fi3 : ℤ)| := by simp [fi, fi3]
    rw [mul_sub, sub_mul]
    have z1 := basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 1) (s := 0) hlt1
    have z2 := basisIdempotent_pow_mul_pow_eq_zero_of_gt hb hbstar (r := 0) (s := 1) hlt2
    simp only [pow_zero, pow_one, mul_one, mul_assoc] at z1 z2 ⊢
    rw [z1, z2, sub_zero]
  have ht30 := basisIdempotent_pow_mul_pow_of_rev_sub_eq hb hbstar (r := 3) (s := 0)
    (i := fi) (j := fi3) (by simp [fi, fi3])
  have ht21 := basisIdempotent_pow_mul_pow_of_rev_sub_eq hb hbstar (r := 2) (s := 1)
    (i := fi) (j := fi3) (by simp [fi, fi3])
  have ht12 := basisIdempotent_pow_mul_pow_of_rev_sub_eq hb hbstar (r := 1) (s := 2)
    (i := fi) (j := fi3) (by simp [fi, fi3])
  have ht03 := basisIdempotent_pow_mul_pow_of_rev_sub_eq hb hbstar (r := 0) (s := 3)
    (i := fi) (j := fi3) (by simp [fi, fi3])
  have hdrop : ∀ X Y Z : Module.End K V,
      basisIdempotent Astar bstar fi * (X - γ • Y - ϱ • Z) *
        basisIdempotent Astar bstar fi3 =
      basisIdempotent Astar bstar fi * X * basisIdempotent Astar bstar fi3 -
        γ • (basisIdempotent Astar bstar fi * Y * basisIdempotent Astar bstar fi3) -
        ϱ • (basisIdempotent Astar bstar fi * Z * basisIdempotent Astar bstar fi3) := by
    intro X Y Z
    simp only [mul_sub, sub_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [hdrop, hlow2, hlow1, smul_zero, sub_zero, smul_zero, sub_zero] at h0
  simp only [mul_sub, sub_mul, mul_add, add_mul, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc] at h0
  simp only [pow_zero, mul_one, pow_one, Nat.add_zero] at ht30 ht21 ht12 ht03
  have ht30' : basisIdempotent Astar bstar fi * (A ^ 3 * Astar) *
      basisIdempotent Astar bstar fi3 =
      basisDiag Astar bstar ⟨i + 3, by omega⟩ •
        (basisIdempotent Astar bstar fi * A ^ 3 * basisIdempotent Astar bstar fi3) := by
    simpa [fi3, mul_assoc] using ht30
  have ht21' : basisIdempotent Astar bstar fi * (A ^ 2 * Astar * A) *
      basisIdempotent Astar bstar fi3 =
      basisDiag Astar bstar ⟨i + 2, by omega⟩ •
        (basisIdempotent Astar bstar fi * A ^ 3 * basisIdempotent Astar bstar fi3) := by
    simpa [fi3, mul_assoc] using ht21
  have ht12' : basisIdempotent Astar bstar fi * (A * Astar * A ^ 2) *
      basisIdempotent Astar bstar fi3 =
      basisDiag Astar bstar ⟨i + 1, by omega⟩ •
        (basisIdempotent Astar bstar fi * A ^ 3 * basisIdempotent Astar bstar fi3) := by
    simpa [fi3, mul_assoc] using ht12
  have ht03' : basisIdempotent Astar bstar fi * (Astar * A ^ 3) *
      basisIdempotent Astar bstar fi3 =
      basisDiag Astar bstar ⟨i, by omega⟩ •
        (basisIdempotent Astar bstar fi * A ^ 3 * basisIdempotent Astar bstar fi3) := by
    simpa [fi3, mul_assoc] using ht03
  rw [ht30', ht21', ht12', ht03'] at h0
  simp only [smul_smul, ← sub_smul, ← add_smul] at h0
  have hpow_ne : basisIdempotent Astar bstar fi * A ^ 3 *
      basisIdempotent Astar bstar fi3 ≠ 0 :=
    basisIdempotent_pow_ne_zero_of_eq hb hbstar (by simp [fi, fi3])
  have hsc0 := (smul_eq_zero.mp h0).resolve_right hpow_ne
  linear_combination -hsc0

/-- For every Leonard pair `(A, Astar)` on `V`, there exists a scalar sequence
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*)$ satisfying both tridiagonal commutator
relations. -/
theorem FormsLeonardPair.exists_isTridiagonalRelationPair {A Astar : Module.End K V}
    (hLP : FormsLeonardPair A Astar) :
    ∃ β γ γstar ϱ ϱstar : K, IsTridiagonalRelationPair A Astar β γ γstar ϱ ϱstar := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  by_cases hd3 : 3 ≤ d
  · rcases exists_first_tridiagonal_of_ge_three hd3 hb hbstar with ⟨β, γ, ϱ, hrel1⟩
    have hβrec_star := isBetaRecurrent_dual_of_isTridiagonalRelation hb hbstar hrel1
    rcases (isBetaRecurrent_iff_exists_isBetaGammaRecurrent β (basisDiag Astar bstar)).mp
      hβrec_star with ⟨γstar, hγstar⟩
    rcases exists_askeyWilsonPoly_eq_zero_of_isBetaGammaRecurrent hγstar with ⟨ϱstar, hϱstar⟩
    have hrel2 : IsTridiagonalRelation Astar A β γstar ϱstar := by
      rw [isTridiagonalRelation_iff_askeyWilsonPoly_eq_zero hbstar hb]
      intro m
      rw [askeyWilsonPoly_def, hϱstar m, sub_self]
    exact ⟨β, γ, γstar, ϱ, ϱstar, hrel1, hrel2⟩
  · have hβ_theta : IsBetaRecurrent 0 (basisDiag A b) := fun i hi ↦ by omega
    have hβ_star : IsBetaRecurrent 0 (basisDiag Astar bstar) := fun i hi ↦ by omega
    rcases (isBetaRecurrent_iff_exists_isBetaGammaRecurrent 0 (basisDiag A b)).mp hβ_theta with
      ⟨γ, hγ⟩
    rcases (isBetaRecurrent_iff_exists_isBetaGammaRecurrent 0 (basisDiag Astar bstar)).mp
      hβ_star with ⟨γstar, hγstar⟩
    rcases exists_askeyWilsonPoly_eq_zero_of_isBetaGammaRecurrent hγ with ⟨ϱ, hϱ⟩
    rcases exists_askeyWilsonPoly_eq_zero_of_isBetaGammaRecurrent hγstar with ⟨ϱstar, hϱstar⟩
    refine ⟨0, γ, γstar, ϱ, ϱstar, ?_⟩
    rw [isTridiagonalRelationPair_iff_askeyWilsonPoly_eq_zero hb hbstar]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · rw [askeyWilsonPoly_def, hϱ m, sub_self]
    · rw [askeyWilsonPoly_def, hϱstar m, sub_self]

/-- When $\dim_K V \ge 4$ (`(4 : Cardinal) ≤ Module.rank K V`), the scalar sequence
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*)$ satisfying both tridiagonal relations is uniquely
determined by `(A, Astar)`. -/
theorem FormsLeonardPair.eq_of_isTridiagonalRelationPair {A Astar : Module.End K V}
    (hLP : FormsLeonardPair A Astar) (hrank : (4 : Cardinal) ≤ Module.rank K V)
    {β₁ γ₁ γstar₁ ϱ₁ ϱstar₁ β₂ γ₂ γstar₂ ϱ₂ ϱstar₂ : K}
    (h₁ : IsTridiagonalRelationPair A Astar β₁ γ₁ γstar₁ ϱ₁ ϱstar₁)
    (h₂ : IsTridiagonalRelationPair A Astar β₂ γ₂ γstar₂ ϱ₂ ϱstar₂) :
    β₁ = β₂ ∧ γ₁ = γ₂ ∧ γstar₁ = γstar₂ ∧ ϱ₁ = ϱ₂ ∧ ϱstar₁ = ϱstar₂ := by
  rcases formsLeonardPair_iff_exists_isLeonardBasis.mp hLP with ⟨d, ⟨bstar, hbstar⟩, ⟨b, hb⟩⟩
  have hcard : Module.rank K V = ((d + 1 : ℕ) : Cardinal) := by
    have : Module.Finite K V := Module.Finite.of_basis b
    rw [← Module.finrank_eq_rank K V, Module.finrank_eq_card_basis b, Fintype.card_fin]
  rw [hcard] at hrank
  have hd4 : 4 ≤ d + 1 := by exact_mod_cast hrank
  have hd3 : 3 ≤ d := by omega
  have hβ1 := h₁.ratio_basisDiag_eq hb hbstar 0 hd3
  have hβ2 := h₂.ratio_basisDiag_eq hb hbstar 0 hd3
  have hβ : β₁ = β₂ := by linear_combination -hβ1 + hβ2
  subst hβ
  have hγ1 := h₁.gamma_eq hb hbstar 0 (by omega)
  have hγ2 := h₂.gamma_eq hb hbstar 0 (by omega)
  have hγ : γ₁ = γ₂ := hγ1.trans hγ2.symm
  subst hγ
  have hγs1 := h₁.gamma_star_eq hb hbstar 0 (by omega)
  have hγs2 := h₂.gamma_star_eq hb hbstar 0 (by omega)
  have hγs : γstar₁ = γstar₂ := hγs1.trans hγs2.symm
  subst hγs
  have hϱ1 := h₁.rho_eq hb hbstar ⟨0, by omega⟩
  have hϱ2 := h₂.rho_eq hb hbstar ⟨0, by omega⟩
  have hϱ : ϱ₁ = ϱ₂ := hϱ1.trans hϱ2.symm
  have hϱs1 := h₁.rho_star_eq hb hbstar ⟨0, by omega⟩
  have hϱs2 := h₂.rho_star_eq hb hbstar ⟨0, by omega⟩
  have hϱs : ϱstar₁ = ϱstar₂ := hϱs1.trans hϱs2.symm
  exact ⟨rfl, rfl, rfl, hϱ, hϱs⟩

/-- When `(4 : Cardinal) ≤ Module.rank K V`, there exist unique tridiagonal scalars
$(\beta, \gamma, \gamma^*, \varrho, \varrho^*)$ for any Leonard pair `(A, Astar)`. -/
theorem FormsLeonardPair.existsUnique_isTridiagonalRelationPair {A Astar : Module.End K V}
    (hLP : FormsLeonardPair A Astar) (hrank : (4 : Cardinal) ≤ Module.rank K V) :
    ∃! s : K × K × K × K × K,
      IsTridiagonalRelationPair A Astar s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 := by
  rcases hLP.exists_isTridiagonalRelationPair with ⟨β, γ, γstar, ϱ, ϱstar, hs⟩
  refine ⟨(β, γ, γstar, ϱ, ϱstar), hs, ?_⟩
  rintro ⟨β', γ', γstar', ϱ', ϱstar'⟩ hs'
  rcases hLP.eq_of_isTridiagonalRelationPair hrank hs' hs with ⟨rfl, rfl, rfl, rfl, rfl⟩
  rfl

/-- Dimension-bound sharpness witness: on `Fin 2 → ℚ` ($\dim V = 2 < 4$), a Leonard pair
admits distinct tridiagonal scalar sequences with different values of $\beta$. -/
theorem exists_formsLeonardPair_fin_two_not_unique_tridiagonal :
    ∃ (A Astar : Module.End ℚ (Fin 2 → ℚ)),
      FormsLeonardPair A Astar ∧
      (∃ γ₁ γstar₁ ϱ₁ ϱstar₁ : ℚ, IsTridiagonalRelationPair A Astar 0 γ₁ γstar₁ ϱ₁ ϱstar₁) ∧
      (∃ γ₂ γstar₂ ϱ₂ ϱstar₂ : ℚ, IsTridiagonalRelationPair A Astar 1 γ₂ γstar₂ ϱ₂ ϱstar₂) := by
  let b₀ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, -1]
  let Mstar : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℚ)) (fun _ ↦ 0) (fun _ ↦ 1) 2
  let P : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦
      if j = 0 then 1 else if i = 0 then 1 else -1
  let Pinv : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (1 / 2 : ℚ) else if j = 0 then (1 / 2 : ℚ) else -(1 / 2 : ℚ)
  have hPP : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [P, Pinv, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply] <;> norm_num
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [P, Pinv, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply] <;> norm_num
  let eP : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    LinearEquiv.ofLinearMap P.mulVecLin Pinv.mulVecLin
      (by rw [← Matrix.mulVecLin_mul, hPP, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, hPinvP, Matrix.mulVecLin_one])
  let b₁ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.map eP
  have htoMat : ∀ X : Matrix (Fin 2) (Fin 2) ℚ,
      LinearMap.toMatrix b₁ b₁ X.mulVecLin = Pinv * X * P := by
    intro X; ext i j; fin_cases i <;> fin_cases j <;>
      simp [b₁, b₀, eP, LinearMap.toMatrix_apply, Matrix.mul_apply, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two]
  have hb : IsLeonardBasis M.mulVecLin Mstar.mulVecLin b₀ := by
    refine ⟨?_, ?_⟩
    · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin]
      exact Matrix.isDiag_diagonal _
    · rw [LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
        Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
      exact ⟨fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
  have hbstar : IsLeonardBasis Mstar.mulVecLin M.mulVecLin b₁ := by
    refine ⟨?_, ?_⟩
    · rw [htoMat Mstar]
      have hval : Pinv * Mstar * P = Matrix.diagonal ![1, -1] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [P, Pinv, Mstar, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.tridiagonalMatrix_apply, Matrix.diagonal_apply] <;> norm_num
      rw [hval]
      exact Matrix.isDiag_diagonal _
    · rw [htoMat M]
      have hval : Pinv * M * P = Mstar := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [P, Pinv, M, Mstar, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
            Matrix.tridiagonalMatrix_apply, Matrix.diagonal_apply] <;> norm_num
      rw [hval, Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
      exact ⟨fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
  have hLP : FormsLeonardPair M.mulVecLin Mstar.mulVecLin :=
    formsLeonardPair_iff_exists_isLeonardBasis.mpr ⟨1, ⟨b₁, hbstar⟩, ⟨b₀, hb⟩⟩
  refine ⟨M.mulVecLin, Mstar.mulVecLin, hLP, ?_, ?_⟩
  · refine ⟨0, 0, 2, 2, ?_⟩
    rw [isTridiagonalRelationPair_iff_askeyWilsonPoly_eq_zero hb hbstar]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      simp only [askeyWilsonPoly_def, basisDiag_apply, b₀, LinearMap.toMatrix_eq_toMatrix',
        Matrix.toMatrix'_mulVecLin, M, Matrix.diagonal_apply]
      norm_num
    · fin_cases i
      have hd0 : basisDiag Mstar.mulVecLin b₁ 0 = 1 := by
        simp only [basisDiag_def, htoMat Mstar, P, Pinv, Mstar, Matrix.of_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]; norm_num
      have hd1 : basisDiag Mstar.mulVecLin b₁ 1 = -1 := by
        simp only [basisDiag_def, htoMat Mstar, P, Pinv, Mstar, Matrix.of_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]; norm_num
      change askeyWilsonPoly 0 0 2 (basisDiag Mstar.mulVecLin b₁ 0)
        (basisDiag Mstar.mulVecLin b₁ 1) = 0
      rw [hd0, hd1, askeyWilsonPoly_def]
      norm_num
  · refine ⟨0, 0, 3, 3, ?_⟩
    rw [isTridiagonalRelationPair_iff_askeyWilsonPoly_eq_zero hb hbstar]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      simp only [askeyWilsonPoly_def, basisDiag_apply, b₀, LinearMap.toMatrix_eq_toMatrix',
        Matrix.toMatrix'_mulVecLin, M, Matrix.diagonal_apply]
      norm_num
    · fin_cases i
      have hd0 : basisDiag Mstar.mulVecLin b₁ 0 = 1 := by
        simp only [basisDiag_def, htoMat Mstar, P, Pinv, Mstar, Matrix.of_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]; norm_num
      have hd1 : basisDiag Mstar.mulVecLin b₁ 1 = -1 := by
        simp only [basisDiag_def, htoMat Mstar, P, Pinv, Mstar, Matrix.of_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]; norm_num
      change askeyWilsonPoly 1 0 3 (basisDiag Mstar.mulVecLin b₁ 0)
        (basisDiag Mstar.mulVecLin b₁ 1) = 0
      rw [hd0, hd1, askeyWilsonPoly_def]
      norm_num

end TridiagonalRelations

end Module.End

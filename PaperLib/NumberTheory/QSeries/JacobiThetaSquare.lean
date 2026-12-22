module

public import PaperLib.NumberTheory.QSeries.JacobiThetaZ

/-!
# Quadratic Squaring of the Bilateral Jacobi Theta Series

This module isolates the quadratic squaring identity for the bilateral Jacobi theta series
$\Theta(z, q) = \sum_{r \in \mathbb{Z}} z^r q^{r(r+1)/2}$:
\[
  \Theta(z, q)^2 = \varphi(q)\,\Theta(z^2, q^2) +
    2\,\psi(q^2)\sum_{r \in \mathbb{Z}} z^{2r+1} q^{(r+1)^2},
\]
over an arbitrary commutative ring $R$, together with its even-exponent constant-term
extraction lemma and characteristic-$2$ specialization.

## Main declarations

* `PowerSeries.thetaZSqOdd`: the odd-$z$ series $\sum_{r \in \mathbb{Z}} z^{2r+1} q^{(r+1)^2}$.
* `PowerSeries.thetaZ_sq`: Jacobi's squaring identity for $\Theta(z, q)^2$.
* `PowerSeries.constantTermZ_thetaZ_sq_mul_laurentMulPow_two`: evaluation of
  $\mathrm{CT}_z(\Theta(z, q)^2 g(z^2, q))$.
* `PowerSeries.thetaZ_sq_of_two_eq_zero`: simplification of $\Theta(z, q)^2$ when $2 = 0$ in $R$.

## References

* Manjil P. Saikia, *Generalized Frobenius Partitions Modulo Powers of $2$*, arXiv:2609.11813
  (2026) (source licensed under CC0 1.0).
-/

public section

namespace PowerSeries

private lemma two_dvd_int_mul_succ_sq (r : ℤ) : 2 ∣ r * (r + 1) := by
  rcases Int.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (2 * k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma int_tri_nonneg_sq (r : ℤ) : 0 ≤ r * (r + 1) / 2 := by
  rcases le_or_gt 0 r with hr | hr
  · exact Int.ediv_nonneg (by positivity) (by omega)
  · exact Int.ediv_nonneg (by nlinarith) (by omega)

private lemma mem_Icc_of_tri_le_sq {r : ℤ} {n : ℕ} (h : r * (r + 1) / 2 ≤ (n : ℤ)) :
    r ∈ Finset.Icc (-(n : ℤ) - 1) n := by
  have h2 := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq r)
  have hmul : r * (r + 1) ≤ 2 * (n : ℤ) := by linarith
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  rw [Finset.mem_Icc]
  constructor <;> by_contra hlt <;> nlinarith

private lemma laurent_coeff_finset_sum_sq {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → LaurentPolynomial R) (m : ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddMonoidAlgebra.coeff_add,
      add_apply, ih]

private lemma coeff_T_apply_sq {R : Type*} [Semiring R] (a b : ℤ) :
    (LaurentPolynomial.T a : LaurentPolynomial R).coeff b = if a = b then 1 else 0 := by
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

private lemma card_sum_Icc_eq_filter_sq {R : Type*} [Semiring R] (S : Finset ℤ) (P : ℤ → Prop)
    [DecidablePred P] :
    (∑ a ∈ S, if P a then (1 : R) else 0) = ((S.filter P).card : R) := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp

/-- Auxiliary series $\sum_{r \in \mathbb{Z}} z^{2r+1} q^{(r+1)^2}$ appearing in the odd part of
$\Theta(z, q)^2$. -/
@[expose] noncomputable def thetaZSqOdd (R : Type*) [Semiring R] : (LaurentPolynomial R)⟦X⟧ :=
  mk fun n ↦
    ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
      if (r + 1) ^ 2 = (n : ℤ) then LaurentPolynomial.T (2 * r + 1) else 0

lemma thetaZSqOdd_def (R : Type*) [Semiring R] :
    thetaZSqOdd R = mk fun n ↦
      ∑ r ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        if (r + 1) ^ 2 = (n : ℤ) then LaurentPolynomial.T (2 * r + 1) else 0 := rfl

lemma coeff_coeff_thetaZSqOdd {R : Type*} [Semiring R] (n : ℕ) (m : ℤ) :
    (coeff n (thetaZSqOdd R)).coeff m =
      if m % 2 = 1 ∧ ((m - 1) / 2 + 1) ^ 2 = (n : ℤ) then 1 else 0 := by
  rw [thetaZSqOdd_def, coeff_mk, laurent_coeff_finset_sum_sq]
  have hbound : ∀ r : ℤ, (r + 1) ^ 2 = (n : ℤ) → r ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1) := by
    intro r hr; rw [Finset.mem_Icc]
    have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    constructor <;> by_contra hlt <;> nlinarith
  by_cases hm : m % 2 = 1 ∧ ((m - 1) / 2 + 1) ^ 2 = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hm)]
    set r : ℤ := (m - 1) / 2
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hm.2), coeff_T_apply_sq,
        ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
    · intro j _ hjr; split_ifs
      · rw [coeff_T_apply_sq]; simp [show 2 * j + 1 ≠ m by omega]
      · rfl
    · intro hrmem; exact False.elim (hrmem (hbound r hm.2))
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hm)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hj
    · rw [coeff_T_apply_sq]; split_ifs with heq
      · exact False.elim (hm ⟨by omega, show ((m - 1) / 2 + 1) ^ 2 = (n : ℤ) by
          rw [show (m - 1) / 2 = j by omega]; exact hj⟩)
      · rfl
    · rfl

lemma coeff_thetaZSqOdd_mod_two {R : Type*} [Semiring R] (n : ℕ) (m : ℤ)
    (hm : (coeff n (thetaZSqOdd R)).coeff m ≠ 0) : m % 2 = 1 := by
  rw [coeff_coeff_thetaZSqOdd] at hm; split_ifs at hm with h
  · exact h.1
  · exact False.elim (hm rfl)

lemma coeffZ_thetaZSqOdd_of_mod_ne {R : Type*} [Semiring R] {m : ℤ} (hm : m % 2 ≠ 1) :
    laurentCoeffZ m (thetaZSqOdd R) = 0 := by
  apply coeffZ_eq_zero_of_forall; intro n
  rw [coeff_coeff_thetaZSqOdd]; split_ifs with h
  · exact False.elim (hm h.1)
  · rfl

lemma map_thetaZSqOdd {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    map (AddMonoidAlgebra.mapRingHom ℤ φ) (thetaZSqOdd R) = thetaZSqOdd S := by
  ext n r; rw [coeff_map, AddMonoidAlgebra.coeff_mapRingHom]
  change φ ((coeff n (thetaZSqOdd R)).coeff r) = (coeff n (thetaZSqOdd S)).coeff r
  simp only [coeff_coeff_thetaZSqOdd]; split_ifs <;> simp

private lemma coeff_ramanujanPhi_eq_sum (R : Type*) [Semiring R] (n : ℕ) :
    coeff n (ramanujanPhi R) =
      ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), if s ^ 2 = (n : ℤ) then (1 : R) else 0 := by
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hbound : ∀ s : ℤ, s ^ 2 = (n : ℤ) → s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1) := by
    intro s hs; rw [Finset.mem_Icc]
    constructor <;> by_contra hlt <;> nlinarith
  by_cases hsq : ∃ k : ℕ, k ^ 2 = n
  · obtain ⟨k, hk⟩ := hsq
    rcases k with _ | m
    · simp only [zero_pow (by decide : 2 ≠ 0)] at hk; subst hk
      rw [coeff_ramanujanPhi_zero]
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp
      · intro s _ hs0; split_ifs with hs <;> [exact False.elim (hs0 (sq_eq_zero_iff.mp hs)); rfl]
      · intro h0; exact False.elim (h0 (by decide))
    · have hkne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      have hcoeff : coeff n (ramanujanPhi R) = 2 := by
        rw [← hk, coeff_ramanujanPhi_sq R hkne]
      rw [hcoeff]
      have hk' : ((m + 1 : ℕ) : ℤ) ^ 2 = (n : ℤ) := by exact_mod_cast hk
      have hnegk : (-((m + 1 : ℕ) : ℤ)) ^ 2 = (n : ℤ) := by rw [neg_sq]; exact hk'
      have hpair : ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
          (if s ^ 2 = (n : ℤ) then (1 : R) else 0) =
          (if ((m + 1 : ℕ) : ℤ) ^ 2 = (n : ℤ) then 1 else 0) +
            (if (-((m + 1 : ℕ) : ℤ)) ^ 2 = (n : ℤ) then 1 else 0) := by
        refine Finset.sum_eq_add ((m + 1 : ℕ) : ℤ) (-((m + 1 : ℕ) : ℤ)) (by omega) ?_ ?_ ?_
        · intro s _ ⟨hs1, hs2⟩; split_ifs with hs
          · exfalso
            have hcast : s ^ 2 = ((m + 1 : ℕ) : ℤ) ^ 2 := hs.trans hk'.symm
            rcases eq_or_eq_neg_of_sq_eq_sq _ _ hcast with he | he <;>
              [exact hs1 he; exact hs2 he]
          · rfl
        · intro ha; exact False.elim (ha (hbound _ hk'))
        · intro hb; exact False.elim (hb (hbound _ hnegk))
      rw [hpair, ite_eq_left_of_eq_true _ _ (eq_true hk'),
        ite_eq_left_of_eq_true _ _ (eq_true hnegk), one_add_one_eq_two]
  · push Not at hsq
    have hcoeff : coeff n (ramanujanPhi R) = 0 :=
      coeff_ramanujanPhi_eq_zero R fun ⟨k, hk⟩ ↦ hsq k (by rw [sq]; exact hk.symm)
    rw [hcoeff]; symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs
    · exfalso; refine hsq s.natAbs ?_
      have hs' : ((s.natAbs ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        rw [Nat.cast_pow, Int.natAbs_sq]; exact hs
      exact Int.natCast_inj.mp hs'
    · rfl

private lemma coeff_expand_two_ramanujanPsi_eq_sum (R : Type*) [CommRing R] (n : ℕ) :
    2 • coeff n (expand 2 (NeZero.ne 2) (ramanujanPsi R)) =
      ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1), if s * (s + 1) = (n : ℤ) then (1 : R) else 0 := by
  have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
  have hbound : ∀ s : ℤ, s * (s + 1) = (n : ℤ) → s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1) := by
    intro s hs; rw [Finset.mem_Icc]
    constructor <;> by_contra hlt <;> nlinarith
  by_cases htri : ∃ k : ℕ, k * (k + 1) = n
  · obtain ⟨k, hk⟩ := htri
    have h2 : n = 2 * (k * (k + 1) / 2) := by
      rw [← hk, Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))]
    have hcoeff : coeff n (expand 2 (NeZero.ne 2) (ramanujanPsi R)) = 1 := by
      rw [h2, coeff_expand_mul, coeff_ramanujanPsi_tri]
    rw [hcoeff, two_smul]
    have hk' : (k : ℤ) * ((k : ℤ) + 1) = (n : ℤ) := by exact_mod_cast hk
    have hnegk : (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = (n : ℤ) := by linarith
    have hpair : ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
        (if s * (s + 1) = (n : ℤ) then (1 : R) else 0) =
        (if (k : ℤ) * ((k : ℤ) + 1) = (n : ℤ) then 1 else 0) +
          (if (-((k : ℤ) + 1)) * (-((k : ℤ) + 1) + 1) = (n : ℤ) then 1 else 0) := by
      refine Finset.sum_eq_add (k : ℤ) (-((k : ℤ) + 1)) (by omega) ?_ ?_ ?_
      · intro s _ ⟨hs1, hs2⟩; split_ifs with hs
        · exfalso
          have hcast : (2 * s + 1) ^ 2 = (2 * (k : ℤ) + 1) ^ 2 := by linarith
          rcases eq_or_eq_neg_of_sq_eq_sq _ _ hcast with he | he <;>
            [exact hs1 (by omega); exact hs2 (by omega)]
        · rfl
      · intro ha; exact False.elim (ha (hbound _ hk'))
      · intro hb; exact False.elim (hb (hbound _ hnegk))
    rw [hpair, ite_eq_left_of_eq_true _ _ (eq_true hk'), ite_eq_left_of_eq_true _ _ (eq_true hnegk)]
  · push Not at htri
    have hcoeff : coeff n (expand 2 (NeZero.ne 2) (ramanujanPsi R)) = 0 := by
      by_cases hd : 2 ∣ n
      · obtain ⟨m, rfl⟩ := hd
        rw [coeff_expand_mul]
        apply coeff_ramanujanPsi_eq_zero; intro k hk
        refine htri k ?_
        have := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
        omega
      · exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hd
    rw [hcoeff, smul_zero]; symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hs
    · exfalso
      rcases le_or_gt 0 s with hs0 | hs0
      · refine htri s.toNat ?_
        have hs' : ((s.toNat * (s.toNat + 1) : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg hs0]; exact hs
        exact Int.natCast_inj.mp hs'
      · refine htri (-s - 1).toNat ?_
        have hs' : (((-s - 1).toNat * ((-s - 1).toNat + 1) : ℕ) : ℤ) = (n : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega)]; linarith
        exact Int.natCast_inj.mp hs'
    · rfl

private lemma coeff_coeff_thetaZ_sq {R : Type*} [Semiring R] (n : ℕ) (r : ℤ) :
    (coeff n (thetaZ R ^ 2)).coeff r =
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
        if a + b = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (n : ℤ) then 1 else 0 := by
  rw [sq, coeff_mul, laurent_coeff_finset_sum_sq]
  have hwiden : ∀ x ∈ Finset.antidiagonal n,
      ((coeff x.1 (thetaZ R)) * (coeff x.2 (thetaZ R))).coeff r =
        ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
          if a + b = r ∧ a * (a + 1) / 2 = (x.1 : ℤ) ∧ b * (b + 1) / 2 = (x.2 : ℤ)
          then (1 : R) else 0 := by
    intro x hx
    have hx1 : x.1 ≤ n := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right x.1 x.2)
    have hx2 : x.2 ≤ n := (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left x.2 x.1)
    rw [thetaZ_def, coeff_mk, coeff_mk, Finset.sum_mul, laurent_coeff_finset_sum_sq]
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
        Finset.Icc (-(x.1 : ℤ) - 1) x.1 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, laurent_coeff_finset_sum_sq]
      rw [← Finset.sum_subset (Finset.Icc_subset_Icc (by omega) (by omega) :
          Finset.Icc (-(x.2 : ℤ) - 1) x.2 ⊆ Finset.Icc (-(n : ℤ) - 1) n)]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases ha : a * (a + 1) / 2 = (x.1 : ℤ) <;>
          by_cases hb : b * (b + 1) / 2 = (x.2 : ℤ)
        · simp only [ha, hb, ↓reduceIte, and_true]
          rw [← LaurentPolynomial.T_add, coeff_T_apply_sq]
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      · intro b _ hb; split_ifs with hb_eq
        · exact False.elim (hb (mem_Icc_of_tri_le_sq (le_of_eq hb_eq.2.2)))
        · rfl
    · intro a _ ha; refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with ha_eq
      · exact False.elim (ha (mem_Icc_of_tri_le_sq (le_of_eq ha_eq.2.1)))
      · rfl
  rw [Finset.sum_congr rfl hwiden, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hsum : a + b = r ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (n : ℤ)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum)]
    have ha0 := int_tri_nonneg_sq a; have hb0 := int_tri_nonneg_sq b
    set u : ℕ := (a * (a + 1) / 2).toNat
    set v : ℕ := (b * (b + 1) / 2).toNat
    have huv : (u, v) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
    rw [Finset.sum_eq_single (u, v)]
    · dsimp only
      have hc : a + b = r ∧ a * (a + 1) / 2 = (u : ℤ) ∧ b * (b + 1) / 2 = (v : ℤ) :=
        ⟨hsum.1, by omega, by omega⟩
      exact ite_eq_left_of_eq_true _ _ (eq_true hc)
    · intro x _ hx; split_ifs with h1
      · exfalso; apply hx; ext <;> omega
      · rfl
    · intro hmem; exact False.elim (hmem huv)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum)]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    split_ifs with h1
    · exfalso; apply hsum
      have hxn := Finset.mem_antidiagonal.mp hx
      exact ⟨h1.1, by omega⟩
    · rfl

/-- **Theta-squaring identity**:
$\Theta(z, q)^2 = \varphi(q)\,\Theta(z^2, q^2) + 2\,\psi(q^2)\sum_{r \in \mathbb{Z}} z^{2r+1}
q^{(r+1)^2}$. -/
theorem thetaZ_sq (R : Type*) [CommRing R] :
    thetaZ R ^ 2 =
      map LaurentPolynomial.C (ramanujanPhi R) *
          map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R)) +
        2 • (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
          thetaZSqOdd R) := by
  ext n r
  rw [coeff_coeff_thetaZ_sq, map_add, two_nsmul, map_add (coeff n), AddMonoidAlgebra.coeff_add,
    add_apply]
  have hcollapse : ∀ (c : ℤ) (p : ℤ → Prop) [DecidablePred p],
      (∑ a ∈ Finset.Icc (-(n : ℤ) - 1) n, ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) n,
        if a + b = c ∧ a * (a + 1) / 2 + b * (b + 1) / 2 = (n : ℤ) then (1 : R) else 0) =
      (((Finset.Icc (-(n : ℤ) - 1) n).filter fun a ↦
          (c - a) ∈ Finset.Icc (-(n : ℤ) - 1) n ∧
            a * (a + 1) / 2 + (c - a) * (c - a + 1) / 2 = (n : ℤ)).card : R) := by
    intro c _ _
    rw [← card_sum_Icc_eq_filter_sq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases hmem : (c - a) ∈ Finset.Icc (-(n : ℤ) - 1) n
    · rw [Finset.sum_eq_single (c - a)]
      · split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 ⟨hmem, h1.2⟩)
        · exact False.elim (h1 ⟨by omega, h2.2⟩)
        · rfl
      · intro b _ hbc; split_ifs with hab
        · exact False.elim (hbc (by omega))
        · rfl
      · intro hc; exact False.elim (hc hmem)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by rintro ⟨hm, _⟩; exact hmem hm))]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      split_ifs with hab
      · exfalso; apply hmem; have hba : c - a = b := (by omega); exact hba ▸ hb
      · rfl
  rcases Int.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hr2 : r = 2 * k := by omega
    subst hr2
    have hodd_zero : ((coeff n (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
          thetaZSqOdd R) +
        coeff n (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
          thetaZSqOdd R)).coeff (2 * k)) = 0 := by
      rw [AddMonoidAlgebra.coeff_add, add_apply, ← coeff_coeffZ, coeffZ_map_C_mul]
      have h0 : laurentCoeffZ (2 * k) (thetaZSqOdd R) = 0 :=
        coeffZ_thetaZSqOdd_of_mod_ne (by omega)
      rw [h0, mul_zero, map_zero (coeff n)]; simp
    rw [hodd_zero, add_zero]
    have heven : (coeff n (map LaurentPolynomial.C (ramanujanPhi R) *
        map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R)))).coeff (2 * k) =
        ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
          if s ^ 2 + k * (k + 1) = (n : ℤ) then 1 else 0 := by
      rw [← coeff_coeffZ, coeffZ_map_C_mul]
      have hc :
          laurentCoeffZ (2 * k) (map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R))) =
          X ^ (k * (k + 1)).toNat := by
        ext m; rw [coeff_coeffZ, coeff_map]
        by_cases hm : 2 ∣ m
        · obtain ⟨q, rfl⟩ := hm
          rw [coeff_expand_mul]
          have h2 : (laurentMulPow R 2 (coeff q (thetaZ R))).coeff (2 * k) =
              (coeff q (thetaZ R)).coeff k := by
            rw [thetaZ_def, coeff_mk, map_sum, laurent_coeff_finset_sum_sq,
              laurent_coeff_finset_sum_sq]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            split_ifs
            · rw [laurentMulPow_T, coeff_T_apply_sq, coeff_T_apply_sq]
              have hiff : j * 2 = 2 * k ↔ j = k := by omega
              rw [if_congr hiff rfl rfl]
            · simp
          rw [h2, coeff_coeff_thetaZ, coeff_X_pow]
          have h2k := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq k)
          have hk0 : 0 ≤ k * (k + 1) := by rcases le_or_gt 0 k with _ | _ <;> nlinarith
          have hiff : k * (k + 1) / 2 = (q : ℤ) ↔ (k * (k + 1)).toNat = 2 * q := by omega
          rw [if_congr hiff rfl rfl]
          split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 h1.symm);
            exact False.elim (h1 h2.symm); rfl]
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hm, map_zero, AddMonoidAlgebra.coeff_zero,
            FunLike.coe_zero, Pi.zero_apply, coeff_X_pow]
          split_ifs with hq
          · exfalso
            have hk0 : 0 ≤ k * (k + 1) := by rcases le_or_gt 0 k with _ | _ <;> nlinarith
            have hd : 2 ∣ k * (k + 1) := two_dvd_int_mul_succ_sq k
            exact hm (Int.natCast_dvd_natCast.mp
              (hq.symm ▸ by rw [Int.toNat_of_nonneg hk0]; exact hd))
          · rfl
      rw [hc, coeff_mul_X_pow']
      have hk0 : 0 ≤ k * (k + 1) := by rcases le_or_gt 0 k with _ | _ <;> nlinarith
      split_ifs with hle
      · rw [coeff_ramanujanPhi_eq_sum]
        have hsub : Finset.Icc (-((n - (k * (k + 1)).toNat : ℕ) : ℤ) - 1)
            ((n - (k * (k + 1)).toNat : ℕ) + 1) ⊆ Finset.Icc (-(n : ℤ) - 1) (n + 1) :=
          Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hiff : s ^ 2 = ((n - (k * (k + 1)).toNat : ℕ) : ℤ) ↔
              s ^ 2 + k * (k + 1) = (n : ℤ) := by omega
          rw [if_congr hiff rfl rfl]
        · intro s _ hs; split_ifs with hsq
          · exfalso; apply hs; rw [Finset.mem_Icc]
            have hcast : ((n - (k * (k + 1)).toNat : ℕ) : ℤ) = (n : ℤ) - k * (k + 1) := by omega
            have hsq0 : 0 ≤ s ^ 2 := sq_nonneg s
            constructor <;> by_contra hlt <;> nlinarith
          · rfl
      · symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hsq
        · have hs0 : 0 ≤ s ^ 2 := sq_nonneg s; omega
        · rfl
    rw [heven, hcollapse (2 * k) (fun _ ↦ True), card_sum_Icc_eq_filter_sq]
    congr 1
    refine Finset.card_nbij' (fun a ↦ a - k) (fun s ↦ k + s) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      obtain ⟨_, _, htri⟩ := ha
      have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq a)
      have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (2 * k - a))
      have hsq : (a - k) ^ 2 + k * (k + 1) = (n : ℤ) := by nlinarith
      have hk0 : 0 ≤ k * (k + 1) := by rcases le_or_gt 0 k with _ | _ <;> nlinarith
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      exact ⟨⟨by nlinarith, by nlinarith⟩, hsq⟩
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      obtain ⟨_, hsq⟩ := hs
      have h1 : (k + s) * (k + s + 1) / 2 ≤ (n : ℤ) := by
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k + s))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k - s))
        have h0b := int_tri_nonneg_sq (k - s)
        nlinarith
      have h2 : (k - s) * (k - s + 1) / 2 ≤ (n : ℤ) := by
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k + s))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k - s))
        have h0a := int_tri_nonneg_sq (k + s)
        nlinarith
      have htri : (k + s) * (k + s + 1) / 2 + (2 * k - (k + s)) * (2 * k - (k + s) + 1) / 2 =
          (n : ℤ) := by
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k + s))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k - s))
        have heq : 2 * k - (k + s) = k - s := by ring
        rw [heq]; linarith
      exact ⟨Finset.mem_Icc.mp (mem_Icc_of_tri_le_sq h1),
        (by rw [show 2 * k - (k + s) = k - s by ring]; exact mem_Icc_of_tri_le_sq h2),
        htri⟩
    · intro a _; ring
    · intro s _; ring
  · have hr2 : r = 2 * k + 1 := by omega
    subst hr2
    have heven_zero : (coeff n (map LaurentPolynomial.C (ramanujanPhi R) *
        map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R)))).coeff (2 * k + 1) = 0 := by
      rw [← coeff_coeffZ, coeffZ_map_C_mul]
      have h0 : laurentCoeffZ (2 * k + 1)
          (map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R))) = 0 := by
        apply coeffZ_eq_zero_of_forall; intro m
        rw [coeff_map]
        by_cases hm : 2 ∣ m
        · obtain ⟨q, rfl⟩ := hm; rw [coeff_expand_mul]
          rw [thetaZ_def, coeff_mk, map_sum, laurent_coeff_finset_sum_sq]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          split_ifs
          · rw [laurentMulPow_T, coeff_T_apply_sq]; simp [show j * 2 ≠ 2 * k + 1 by omega]
          · rfl
        · rw [coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ hm, map_zero,
            AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply]
      rw [h0, mul_zero, map_zero (coeff n)]
    rw [heven_zero, zero_add]
    have hodd : (coeff n (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
          thetaZSqOdd R) +
        coeff n (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
          thetaZSqOdd R)).coeff (2 * k + 1) =
        ∑ s ∈ Finset.Icc (-(n : ℤ) - 1) (n + 1),
          if s * (s + 1) + (k + 1) ^ 2 = (n : ℤ) then 1 else 0 := by
      rw [AddMonoidAlgebra.coeff_add, add_apply, ← coeff_coeffZ, coeffZ_map_C_mul]
      have hc : laurentCoeffZ (2 * k + 1) (thetaZSqOdd R) = X ^ ((k + 1) ^ 2).toNat := by
        ext m; rw [coeff_coeffZ, coeff_coeff_thetaZSqOdd, coeff_X_pow]
        have hmod : (2 * k + 1 : ℤ) % 2 = 1 := by omega
        have hquot : (2 * k + 1 - 1) / 2 = k := by omega
        have hk0 : 0 ≤ (k + 1) ^ 2 := sq_nonneg _
        have hiff : ((2 * k + 1 : ℤ) % 2 = 1 ∧ ((2 * k + 1 - 1) / 2 + 1) ^ 2 = (m : ℤ)) ↔
            ((k + 1) ^ 2).toNat = m := by
          rw [hmod, hquot]; simp only [true_and]; omega
        rw [if_congr hiff rfl rfl]
        split_ifs with h1 h2 h2 <;> [rfl; exact False.elim (h2 h1.symm);
          exact False.elim (h1 h2.symm); rfl]
      rw [hc, ← two_nsmul, coeff_mul_X_pow']
      split_ifs with hle
      · rw [coeff_expand_two_ramanujanPsi_eq_sum]
        have hsub : Finset.Icc (-((n - ((k + 1) ^ 2).toNat : ℕ) : ℤ) - 1)
            ((n - ((k + 1) ^ 2).toNat : ℕ) + 1) ⊆ Finset.Icc (-(n : ℤ) - 1) (n + 1) :=
          Finset.Icc_subset_Icc (by omega) (by omega)
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hk0 : 0 ≤ (k + 1) ^ 2 := sq_nonneg _
          have hiff : s * (s + 1) = ((n - ((k + 1) ^ 2).toNat : ℕ) : ℤ) ↔
              s * (s + 1) + (k + 1) ^ 2 = (n : ℤ) := by omega
          rw [if_congr hiff rfl rfl]
        · intro s _ hs; split_ifs with hsq
          · exfalso; apply hs; rw [Finset.mem_Icc]
            have hcast : ((n - ((k + 1) ^ 2).toNat : ℕ) : ℤ) = (n : ℤ) - (k + 1) ^ 2 := by
              have hk0 : 0 ≤ (k + 1) ^ 2 := sq_nonneg _; omega
            have hs0 : 0 ≤ s * (s + 1) := by rcases le_or_gt 0 s with _ | _ <;> nlinarith
            constructor <;> by_contra hlt <;> nlinarith
          · rfl
      · rw [smul_zero]; symm; refine Finset.sum_eq_zero fun s _ ↦ ?_
        split_ifs with hs
        · have hs0 : 0 ≤ s * (s + 1) := by rcases le_or_gt 0 s with _ | _ <;> nlinarith
          have hk0 : 0 ≤ (k + 1) ^ 2 := sq_nonneg _
          omega
        · rfl
    rw [hodd, hcollapse (2 * k + 1) (fun _ ↦ True), card_sum_Icc_eq_filter_sq]
    congr 1
    refine Finset.card_nbij' (fun a ↦ a - k - 1) (fun s ↦ k + 1 + s) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      obtain ⟨_, _, htri⟩ := ha
      have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq a)
      have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (2 * k + 1 - a))
      have hsq : (a - k - 1) * (a - k - 1 + 1) + (k + 1) ^ 2 = (n : ℤ) := by nlinarith
      have hk0 : 0 ≤ (k + 1) ^ 2 := sq_nonneg _
      have hn0 : (0 : ℤ) ≤ n := Int.natCast_nonneg n
      exact ⟨⟨by nlinarith, by nlinarith⟩, hsq⟩
    · intro s hs
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      obtain ⟨_, hsq⟩ := hs
      have h1 : (k + 1 + s) * (k + 1 + s + 1) / 2 ≤ (n : ℤ) := by
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k + 1 + s))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k - s))
        have h0b := int_tri_nonneg_sq (k - s)
        nlinarith
      have h2 : (k - s) * (k - s + 1) / 2 ≤ (n : ℤ) := by
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k + 1 + s))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k - s))
        have h0a := int_tri_nonneg_sq (k + 1 + s)
        nlinarith
      have htri : (k + 1 + s) * (k + 1 + s + 1) / 2 +
          (2 * k + 1 - (k + 1 + s)) * (2 * k + 1 - (k + 1 + s) + 1) / 2 = (n : ℤ) := by
        have h2a := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k + 1 + s))
        have h2b := Int.mul_ediv_cancel' (two_dvd_int_mul_succ_sq (k - s))
        have heq : 2 * k + 1 - (k + 1 + s) = k - s := by ring
        rw [heq]; linarith
      exact ⟨Finset.mem_Icc.mp (mem_Icc_of_tri_le_sq h1),
        (by rw [show 2 * k + 1 - (k + 1 + s) = k - s by ring]; exact mem_Icc_of_tri_le_sq h2),
        htri⟩
    · intro a _; ring
    · intro s _; ring

/-- Multiplication of $\Theta(z, q)^2$ by any series $g(z^2, q)$ supported only on even powers of
$z$ annihilates the odd-$z$ part on taking $\mathrm{CT}_z$. -/
theorem constantTermZ_thetaZ_sq_mul_laurentMulPow_two {R : Type*} [CommRing R]
    (g : (LaurentPolynomial R)⟦X⟧) :
    constantTermZ (thetaZ R ^ 2 * map (laurentMulPow R 2) g) =
      ramanujanPhi R * constantTermZ (expand 2 (NeZero.ne 2) (thetaZ R) * g) := by
  change laurentCoeffZ 0 (thetaZ R ^ 2 * map (laurentMulPow R 2) g) =
    ramanujanPhi R * laurentCoeffZ 0 (expand 2 (NeZero.ne 2) (thetaZ R) * g)
  rw [thetaZ_sq, add_mul, coeffZ_add, two_nsmul, add_mul, coeffZ_add]
  have hodd : laurentCoeffZ 0
      (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
        thetaZSqOdd R * map (laurentMulPow R 2) g) = 0 := by
    rw [mul_assoc, coeffZ_map_C_mul]
    have h0 : laurentCoeffZ 0 (thetaZSqOdd R * map (laurentMulPow R 2) g) = 0 := by
      refine coeffZ_mul_eq_zero_of_mod (m := 2) 1 0 0 (by decide)
        (fun n r hr ↦ coeff_thetaZSqOdd_mod_two n r hr) fun n r hr ↦ ?_
      rw [coeff_map] at hr
      by_contra hmod
      have hev : ∀ p : LaurentPolynomial R, (laurentMulPow R 2 p).coeff r = 0 := fun p ↦ by
        induction p using AddMonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => simp [map_add, AddMonoidAlgebra.coeff_add, hx, hy]
        | single a b =>
          rw [laurentMulPow_def, AddMonoidAlgebra.mapDomainRingHom_apply,
            AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.coeff_single,
            Finsupp.single_apply]
          change (if r = a * 2 then b else 0) = 0
          split_ifs with ha
          · exact False.elim (hmod (by omega))
          · rfl
      exact hr (hev _)
    rw [h0, mul_zero]
  rw [hodd, add_zero, add_zero, mul_assoc, ← map_mul, coeffZ_map_C_mul]
  change ramanujanPhi R * constantTermZ
      (map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R) * g)) =
    ramanujanPhi R * constantTermZ (expand 2 (NeZero.ne 2) (thetaZ R) * g)
  rw [constantTermZ_map_laurentMulPow (by decide : (2 : ℤ) ≠ 0)]

/-- Over any commutative ring with $2 = 0$, the odd-$z$ term of $\Theta(z, q)^2$ vanishes:
$\Theta(z, q)^2 = \varphi(q)\,\Theta(z^2, q^2)$. -/
theorem thetaZ_sq_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    thetaZ R ^ 2 =
      map LaurentPolynomial.C (ramanujanPhi R) *
        map (laurentMulPow R 2) (expand 2 (NeZero.ne 2) (thetaZ R)) := by
  have h := thetaZ_sq R
  have hzero : 2 • (map LaurentPolynomial.C (expand 2 (NeZero.ne 2) (ramanujanPsi R)) *
      thetaZSqOdd R) = 0 := by
    rw [two_nsmul, ← one_mul (map LaurentPolynomial.C _ * thetaZSqOdd R), ← add_mul,
      show (1 + 1 : (LaurentPolynomial R)⟦X⟧) = C (LaurentPolynomial.C (2 : R)) by
        rw [← one_add_one_eq_two, map_add, map_add, map_one, map_one],
      h2, map_zero, map_zero, zero_mul]
  rwa [hzero, add_zero] at h

end PowerSeries

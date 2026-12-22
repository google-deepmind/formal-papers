module

public import PaperLib.NumberTheory.QSeries.AndrewsGordon

/-!
# Andrews's 1966 Bivariate Series and Coupled Recurrences

This module develops George Andrews's bivariate formal power series $H_{r, i}(x, q)$ and
$J_{r, i}(x, q)$ in `(Polynomial R)⟦X⟧` over an arbitrary commutative ring `R`, together with the
bivariate shift endomorphism $f(x, q) \mapsto f(x q, q)$, the $x = 1$ specializations to
`PowerSeries.gordonProduct` and `PowerSeries.gordonProduct * Nat.Partition.partitionSeries`, and
Andrews's coupled $q$-difference recurrences.

## Main declarations

* `PowerSeries.shiftXQ`, `PowerSeries.shiftXQ_def`, `PowerSeries.coeff_coeff_shiftXQ`,
  `PowerSeries.shiftXQ_X`, `PowerSeries.shiftXQ_C_X`, `PowerSeries.shiftXQ_C_C`.
* `PowerSeries.qPochXQInf`, `PowerSeries.qPochXQInf_def`, `PowerSeries.constantCoeff_qPochXQInf`,
  `PowerSeries.hasProd_qPochXQInf`, `PowerSeries.qPochXQInf_eq_tprod`,
  `PowerSeries.qPochXQInf_eq_mul_shiftXQ`, `PowerSeries.map_eval_one_qPochXQInf`,
  `PowerSeries.map_eval_one_invOfUnit_qPochXQInf`.
* `PowerSeries.andrewsHTerm`, `PowerSeries.andrewsHTerm_def`, `PowerSeries.andrewsH`,
  `PowerSeries.andrewsH_def`, `PowerSeries.coeff_andrewsH`, `PowerSeries.andrewsH_zero`,
  `PowerSeries.constantCoeff_andrewsH`, `PowerSeries.hasSum_andrewsH`,
  `PowerSeries.andrewsH_eq_tsum`.
* `PowerSeries.andrewsJ`, `PowerSeries.andrewsJ_def`, `PowerSeries.andrewsJ_zero`,
  `PowerSeries.constantCoeff_andrewsJ`.
* `PowerSeries.map_eval_one_andrewsH`, `PowerSeries.map_eval_one_andrewsJ`,
  `PowerSeries.andrewsH_sub_pred`, `PowerSeries.andrewsJ_sub_pred`,
  `PowerSeries.andrewsJ_two_two_witness`.

## References

* Pooneh Afsharijoo, Hussein Mourtada, *Neighborly partitions, hypergraphs and Gordon's
  identities*, arXiv:2309.13334 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped PowerSeries.WithPiTopology

private lemma biv_le_tri (n : ℕ) : n ≤ n * (n + 1) / 2 := by
  have h : 2 * (n * (n + 1) / 2) = n * (n + 1) :=
    Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))
  rcases n with _ | m
  · simp
  · nlinarith

private lemma biv_two_mul_gordon_tri (r n : ℕ) :
    2 * ((2 * r + 1) * n * (n + 1) / 2) = (2 * r + 1) * n * (n + 1) := by
  rw [mul_assoc (2 * r + 1)]
  exact Nat.mul_div_cancel'
    (dvd_mul_of_dvd_right (even_iff_two_dvd.mp (Nat.even_mul_succ_self n)) _)

private lemma biv_gordonExp_ofNat (r i n : ℕ) :
    (2 * (r : ℤ) + 1) * (n : ℤ) * ((n : ℤ) + 1) / 2 - (i : ℤ) * n =
      (((2 * r + 1) * (n * (n + 1) / 2) : ℕ) : ℤ) - (i : ℤ) * n := by
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self n).two_dvd
  have hmz : (n : ℤ) * ((n : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
  rw [show n * (n + 1) / 2 = m by omega,
    show (2 * (r : ℤ) + 1) * (n : ℤ) * ((n : ℤ) + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
      linear_combination (2 * (r : ℤ) + 1) * hmz,
    Int.mul_ediv_cancel_left _ (by norm_num)]; push_cast; ring

private lemma biv_gordonExp_negSucc (r i n : ℕ) :
    (2 * (r : ℤ) + 1) * Int.negSucc n * (Int.negSucc n + 1) / 2 - (i : ℤ) * Int.negSucc n =
      (((2 * r + 1) * (n * (n + 1) / 2) + i * (n + 1) : ℕ) : ℤ) := by
  obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self n).two_dvd
  have hmz : (n : ℤ) * ((n : ℤ) + 1) = 2 * (m : ℤ) := by exact_mod_cast hm
  rw [show n * (n + 1) / 2 = m by omega,
    show (2 * (r : ℤ) + 1) * Int.negSucc n * (Int.negSucc n + 1) = 2 * ((2 * (r : ℤ) + 1) * m) by
      rw [Int.negSucc_eq]; linear_combination (2 * (r : ℤ) + 1) * hmz,
    Int.mul_ediv_cancel_left _ (by norm_num), Int.negSucc_eq]; push_cast; ring

namespace PowerSeries

section AndrewsBivariate

variable (R : Type*) [CommRing R]

private lemma biv_constantCoeff_qPochhammer_X (S : Type*) [CommRing S] (k : ℕ) :
    constantCoeff (QAnalogue.qPochhammer (X : S⟦X⟧) X k) = 1 := by
  rw [QAnalogue.qPochhammer_def, map_prod]; exact Finset.prod_eq_one fun _ _ ↦ by simp

private lemma biv_map_invOfUnit_one {S T : Type*} [CommRing S] [CommRing T] (φ : S →+* T)
    {f : S⟦X⟧} (hf : constantCoeff f = 1) : map φ (invOfUnit f 1) = invOfUnit (map φ f) 1 := by
  have h2 : constantCoeff (map φ f) = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff, hf, map_one]
  exact (isUnit_iff_constantCoeff.mpr (h2 ▸ isUnit_one)).mul_left_cancel
    (by rw [← map_mul, mul_invOfUnit f 1 hf, map_one, mul_invOfUnit _ 1 h2])

private lemma coeff_shiftXQFun_aux (f : (Polynomial R)⟦X⟧) (n k : ℕ) :
    (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j ((coeff (n - j) f).coeff j)).coeff k =
      if k ≤ n then (coeff (n - k) f).coeff k else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_apply]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hkn).elim, Finset.sum_eq_single k
      (fun j _ hjk ↦ ite_eq_right_iff.mpr fun h ↦ (hjk h.symm).elim)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hkn h).elim]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right_iff.mpr fun h ↦ by
      have := Finset.mem_range.mp hj; omega

/-- The bivariate shift ring endomorphism $f(x, q) \mapsto f(x q, q)$ on `(Polynomial R)⟦X⟧`. -/
noncomputable def shiftXQ : (Polynomial R)⟦X⟧ →+* (Polynomial R)⟦X⟧ where
  toFun f := mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k ((coeff (n - k) f).coeff k)
  map_one' := PowerSeries.ext fun n ↦ by
    ext k
    rw [coeff_mk, coeff_shiftXQFun_aux, coeff_one]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, coeff_one]; rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [show k = 0 by omega]
      · simp only [hn.ne', ↓reduceIte, Polynomial.coeff_zero]; split_ifs
        · rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
        · simp
    · simp only [hkn, ↓reduceIte]; rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [Polynomial.coeff_one, show k ≠ 0 by omega]
      · simp [hn.ne']
  map_mul' f g := PowerSeries.ext fun n ↦ by
    ext k
    rw [coeff_mk, coeff_shiftXQFun_aux]
    conv_rhs => rw [coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul, coeff_mk, coeff_shiftXQFun_aux]
    by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, coeff_mul, ← Polynomial.lcoeff_apply, map_sum]
      simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_of_injOn
        (fun p : Σ _ : ℕ × ℕ, ℕ × ℕ ↦ (⟨(p.1.1 + p.2.1, p.1.2 + p.2.2), p.2⟩ :
          Σ _ : ℕ × ℕ, ℕ × ℕ))
        (fun p₁ _ p₂ _ heq ↦ by
          have h2 : p₁.2 = p₂.2 := by simpa using congrArg Sigma.snd heq
          have h1 := Prod.mk.inj (congrArg Sigma.fst heq); dsimp only at h1
          have h21 : p₁.2.1 = p₂.2.1 := congrArg Prod.fst h2
          have h22 : p₁.2.2 = p₂.2.2 := congrArg Prod.snd h2
          exact Sigma.ext (Prod.ext (by omega) (by omega)) (heq_of_eq h2))
        (fun p hp ↦ by
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hp ⊢
          exact ⟨by omega, hp.2⟩)
        (fun q hq hnot ↦ by
          simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hq
          by_cases hle : q.2.1 ≤ q.1.1 ∧ q.2.2 ≤ q.1.2
          · exfalso; exact hnot ⟨⟨(q.1.1 - q.2.1, q.1.2 - q.2.2), q.2⟩,
              by simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
                 exact ⟨by omega, hq.2⟩,
              Sigma.ext (Prod.ext (by dsimp; omega) (by dsimp; omega)) (heq_of_eq rfl)⟩
          · rcases not_and_or.mp hle with h1 | h2
            · simp [h1]
            · simp [h2])
        (fun _ _ ↦ by simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel])
    · simp only [hkn, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun uv huv ↦ Finset.sum_eq_zero fun cd hcd ↦ ?_
      rw [Finset.mem_antidiagonal] at huv hcd
      by_cases h1 : cd.1 ≤ uv.1
      · simp [show ¬ cd.2 ≤ uv.2 by omega]
      · simp [h1]
  map_zero' := PowerSeries.ext fun _ ↦ by
    ext _
    rw [coeff_mk, coeff_shiftXQFun_aux]; simp
  map_add' f g := PowerSeries.ext fun n ↦ by
    ext k
    rw [coeff_mk, coeff_shiftXQFun_aux]
    conv_rhs => rw [map_add, coeff_mk, coeff_mk, Polynomial.coeff_add,
      coeff_shiftXQFun_aux, coeff_shiftXQFun_aux]
    rw [map_add, Polynomial.coeff_add]; split_ifs <;> simp

/-- Definitional coefficient formula for `PowerSeries.shiftXQ`. -/
theorem shiftXQ_def (f : (Polynomial R)⟦X⟧) : shiftXQ R f = mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), Polynomial.monomial k ((coeff (n - k) f).coeff k) := rfl

/-- Bivariate coefficient extraction for `PowerSeries.shiftXQ`. -/
@[simp] theorem coeff_coeff_shiftXQ (f : (Polynomial R)⟦X⟧) (n k : ℕ) :
    (coeff n (shiftXQ R f)).coeff k = if k ≤ n then (coeff (n - k) f).coeff k else 0 := by
  rw [shiftXQ_def, coeff_mk, coeff_shiftXQFun_aux]

/-- `PowerSeries.shiftXQ` fixes `X` (i.e., $q \mapsto q$). -/
@[simp, grind =] theorem shiftXQ_X : shiftXQ R (X : (Polynomial R)⟦X⟧) = X :=
  PowerSeries.ext fun n ↦ by
    ext k
    rw [coeff_coeff_shiftXQ, coeff_X]; by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, coeff_X]; by_cases hn1 : n = 1
      · subst hn1; rcases k with _ | _ | _ <;> simp [Polynomial.coeff_one]
      · simp only [hn1, ↓reduceIte, Polynomial.coeff_zero]; split_ifs
        · rw [Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
        · simp
    · simp only [hkn, ↓reduceIte]; rw [coeff_X]; by_cases hn1 : n = 1
      · subst hn1; simp only [↓reduceIte, Polynomial.coeff_one]; simp [show k ≠ 0 by omega]
      · simp [hn1]

/-- `PowerSeries.shiftXQ` maps `C Polynomial.X` to `C Polynomial.X * X` (i.e., $x \mapsto x q$). -/
@[simp, grind =] theorem shiftXQ_C_X :
    shiftXQ R (C (Polynomial.X : Polynomial R)) = C Polynomial.X * X :=
  PowerSeries.ext fun n ↦ by
    ext k
    rw [coeff_coeff_shiftXQ, coeff_C_mul, coeff_X]; by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, coeff_C]; by_cases hn1 : n = 1
      · subst hn1; rcases k with _ | _ | _ <;> simp
      · simp only [hn1, ↓reduceIte, mul_zero, Polynomial.coeff_zero]; split_ifs
        · rw [Polynomial.coeff_X]; simp [show k ≠ 1 by omega]
        · simp
    · simp only [hkn, ↓reduceIte]; by_cases hn1 : n = 1
      · subst hn1; simp [Polynomial.coeff_X, show k ≠ 1 by omega]
      · simp [hn1]

/-- `PowerSeries.shiftXQ` fixes scalar constants `C (Polynomial.C c)`. -/
@[simp] theorem shiftXQ_C_C (c : R) : shiftXQ R (C (Polynomial.C c)) = C (Polynomial.C c) :=
  PowerSeries.ext fun n ↦ by
    ext k
    rw [coeff_coeff_shiftXQ, coeff_C]; by_cases hkn : k ≤ n
    · simp only [hkn, ↓reduceIte, coeff_C]; rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [show k = 0 by omega]
      · simp only [hn.ne', ↓reduceIte, Polynomial.coeff_zero]; split_ifs
        · rw [Polynomial.coeff_C]; simp [show k ≠ 0 by omega]
        · simp
    · simp only [hkn, ↓reduceIte]; rw [coeff_C]; rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [↓reduceIte, Polynomial.coeff_C]; simp [show k ≠ 0 by omega]
      · simp [hn.ne']

/-- Formal infinite product $(x q; q)_\infty = \prod_{m=0}^{\infty} (1 - x q^{m+1})$. -/
noncomputable def qPochXQInf : (Polynomial R)⟦X⟧ := mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (m + 1)))

/-- Definitional formula for `PowerSeries.qPochXQInf`. -/
theorem qPochXQInf_def : qPochXQInf R = mk fun n ↦ coeff n (∏ m ∈ Finset.range n,
    (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (m + 1))) := rfl

/-- Constant coefficient of `PowerSeries.qPochXQInf` is `1`. -/
@[simp, grind =] theorem constantCoeff_qPochXQInf : constantCoeff (qPochXQInf R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, qPochXQInf_def, coeff_mk]; simp

/-- Infinite-product convergence of `PowerSeries.qPochXQInf`. -/
theorem hasProd_qPochXQInf [TopologicalSpace (Polynomial R)] :
    HasProd (fun m : ℕ ↦ 1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (m + 1))
      (qPochXQInf R) :=
  WithPiTopology.hasProd_of_X_pow_dvd_sub_one Finset.range fun _ _ hm ↦ by
    rw [sub_sub_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right
      (pow_dvd_pow X (by rw [Finset.mem_range] at hm; omega)) _)

/-- `tprod` representation of `PowerSeries.qPochXQInf` when `Polynomial R` is Hausdorff. -/
theorem qPochXQInf_eq_tprod [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)] :
    qPochXQInf R =
      ∏' m : ℕ, (1 - C (Polynomial.X : Polynomial R) * (X : (Polynomial R)⟦X⟧) ^ (m + 1)) :=
  (hasProd_qPochXQInf R).tprod_eq.symm

/-- Functional equation $(x q; q)_\infty = (1 - x q) (x q^2; q)_\infty$ for `qPochXQInf`. -/
theorem qPochXQInf_eq_mul_shiftXQ :
    qPochXQInf R = (1 - C Polynomial.X * X) * shiftXQ R (qPochXQInf R) := by
  refine PowerSeries.ext fun n ↦ ?_
  have hd : ∀ N : ℕ, n ≤ N → (X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣
      qPochXQInf R - ∏ m ∈ Finset.range N, (1 - C Polynomial.X * X ^ (m + 1)) := fun N hN ↦ by
    rw [X_pow_dvd_iff]; intro k hk; rw [map_sub, sub_eq_zero, qPochXQInf_def, coeff_mk]
    exact (coeff_prod_eq_coeff_prod_of_X_pow_dvd_sub_one
      (Finset.range_mono (by omega : k ≤ N)) fun m hm ↦ by
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hm; rw [sub_sub_cancel_left]
        exact dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_pow X (by omega)) _)).symm
  have hshift_dvd : (X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣ shiftXQ R (qPochXQInf R) -
      shiftXQ R (∏ m ∈ Finset.range n, (1 - C Polynomial.X * X ^ (m + 1))) := by
    have h := map_dvd (shiftXQ R) (hd n le_rfl); rwa [map_pow, shiftXQ_X, map_sub] at h
  have hprod_shift : (1 - C (Polynomial.X : Polynomial R) * X) *
        shiftXQ R (∏ m ∈ Finset.range n, (1 - C Polynomial.X * X ^ (m + 1))) =
      ∏ m ∈ Finset.range (n + 1), (1 - C Polynomial.X * X ^ (m + 1)) := by
    rw [Finset.prod_range_succ', map_prod, pow_one, mul_comm]; congr 1
    refine Finset.prod_congr rfl fun _ _ ↦ by
      rw [map_sub, map_one, map_mul, shiftXQ_C_X, map_pow, shiftXQ_X, mul_assoc, ← pow_succ']
  have hdiff : (X : (Polynomial R)⟦X⟧) ^ (n + 1) ∣
      qPochXQInf R - (1 - C Polynomial.X * X) * shiftXQ R (qPochXQInf R) := by
    rw [show qPochXQInf R - (1 - C Polynomial.X * X) * shiftXQ R (qPochXQInf R) =
        (qPochXQInf R - ∏ m ∈ Finset.range (n + 1), (1 - C Polynomial.X * X ^ (m + 1))) -
        (1 - C Polynomial.X * X) * (shiftXQ R (qPochXQInf R) -
          shiftXQ R (∏ m ∈ Finset.range n, (1 - C Polynomial.X * X ^ (m + 1)))) by
      rw [← hprod_shift]; ring]
    exact dvd_sub (hd (n + 1) (Nat.le_succ n)) (dvd_mul_of_dvd_right hshift_dvd _)
  have h0 := X_pow_dvd_iff.mp hdiff n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h0; exact h0

/-- Evaluating `qPochXQInf R` at `x = 1` recovers Euler's pentagonal series `pentagonalSeries R`. -/
theorem map_eval_one_qPochXQInf :
    map (Polynomial.evalRingHom (1 : R)) (qPochXQInf R) = pentagonalSeries R := by
  rw [← gordonProduct_one_one R]; ext n
  rw [coeff_map, qPochXQInf_def, coeff_mk, coeff_gordonProduct, ← coeff_map, map_prod]
  congr 1; exact Finset.prod_congr rfl fun _ _ ↦ by simp [gordonModCond_one_one]

/-- Evaluating `invOfUnit (qPochXQInf R) 1` at `x = 1` recovers `Nat.Partition.partitionSeries`. -/
theorem map_eval_one_invOfUnit_qPochXQInf :
    map (Polynomial.evalRingHom (1 : R)) (invOfUnit (qPochXQInf R) 1) =
      Nat.Partition.partitionSeries R := by
  have h1 : pentagonalSeries R *
      map (Polynomial.evalRingHom (1 : R)) (invOfUnit (qPochXQInf R) 1) = 1 := by
    rw [← map_eval_one_qPochXQInf R, ← map_mul, mul_invOfUnit _ 1 (constantCoeff_qPochXQInf R),
      map_one]
  exact (isUnit_iff_exists_inv.mpr ⟨Nat.Partition.partitionSeries R,
    Nat.Partition.pentagonalSeries_mul_partitionSeries R⟩).mul_left_cancel
      (h1.trans (Nat.Partition.pentagonalSeries_mul_partitionSeries R).symm)

private lemma le_andrewsH_exp {r i : ℕ} (hir : i ≤ r) (n : ℕ) :
    n ≤ (2 * r + 1) * n * (n + 1) / 2 - i * n := by
  rw [mul_assoc (2 * r + 1), Nat.mul_div_assoc _ (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))]
  have hle : (i + 1) * n ≤ (2 * r + 1) * (n * (n + 1) / 2) :=
    Nat.mul_le_mul (by omega) (biv_le_tri n)
  rw [add_mul, one_mul] at hle; omega

/-- The `n`-th summand of Andrews's bivariate series $H_{r, i}(x, q)$ in `(Polynomial R)⟦X⟧`. -/
noncomputable def andrewsHTerm (r i n : ℕ) : (Polynomial R)⟦X⟧ :=
  (-1 : (Polynomial R)⟦X⟧) ^ n * QAnalogue.qPochhammer (C Polynomial.X * X) X n *
    invOfUnit (QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X n) 1 *
    (C (Polynomial.X : Polynomial R)) ^ (r * n) * X ^ ((2 * r + 1) * n * (n + 1) / 2 - i * n) *
    (1 - (C (Polynomial.X : Polynomial R)) ^ i * X ^ ((2 * n + 1) * i))

/-- Definitional formula for `PowerSeries.andrewsHTerm`. -/
theorem andrewsHTerm_def (r i n : ℕ) : andrewsHTerm R r i n =
    (-1 : (Polynomial R)⟦X⟧) ^ n * QAnalogue.qPochhammer (C Polynomial.X * X) X n *
      invOfUnit (QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X n) 1 *
      (C (Polynomial.X : Polynomial R)) ^ (r * n) * X ^ ((2 * r + 1) * n * (n + 1) / 2 - i * n) *
      (1 - (C (Polynomial.X : Polynomial R)) ^ i * X ^ ((2 * n + 1) * i)) := rfl

/-- Andrews's 1966 bivariate power series $H_{r, i}(x, q)$ in `(Polynomial R)⟦X⟧`. -/
noncomputable def andrewsH (r i : ℕ) : (Polynomial R)⟦X⟧ :=
  mk fun m ↦ coeff m (∑ n ∈ Finset.range (m + 1), andrewsHTerm R r i n)

/-- Definitional formula for `PowerSeries.andrewsH`. -/
theorem andrewsH_def (r i : ℕ) :
    andrewsH R r i = mk fun m ↦ coeff m (∑ n ∈ Finset.range (m + 1), andrewsHTerm R r i n) := rfl

/-- Coefficient extraction for `PowerSeries.andrewsH`. -/
@[simp, grind =] theorem coeff_andrewsH (r i m : ℕ) :
    coeff m (andrewsH R r i) = coeff m (∑ n ∈ Finset.range (m + 1), andrewsHTerm R r i n) :=
  coeff_mk m _

/-- Initial vanishing condition: `andrewsH R r 0 = 0`. -/
@[simp, grind =] theorem andrewsH_zero (r : ℕ) : andrewsH R r 0 = 0 := PowerSeries.ext fun _ ↦ by
  rw [coeff_andrewsH, map_zero, Finset.sum_eq_zero (fun _ _ ↦ by simp [andrewsHTerm_def]), map_zero]

/-- Constant coefficient of `andrewsH R r i` is `1` for `1 ≤ i`. -/
@[simp, grind =] theorem constantCoeff_andrewsH {r i : ℕ} (hi1 : 1 ≤ i) :
    constantCoeff (andrewsH R r i) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_andrewsH]
  simp [andrewsHTerm_def, zero_pow (by omega : i ≠ 0)]

private lemma X_pow_dvd_andrewsHTerm {r i : ℕ} (hir : i ≤ r) (n : ℕ) :
    (X : (Polynomial R)⟦X⟧) ^ n ∣ andrewsHTerm R r i n := by
  rw [andrewsHTerm_def]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow X (le_andrewsH_exp hir n)) _) _

/-- Coefficientwise convergence of `PowerSeries.andrewsH` for `i ≤ r`. -/
theorem hasSum_andrewsH [TopologicalSpace (Polynomial R)] {r i : ℕ} (hir : i ≤ r) :
    HasSum (andrewsHTerm R r i) (andrewsH R r i) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]; intro m; rw [coeff_andrewsH, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun n hn ↦ X_pow_dvd_iff.mp
    ((pow_dvd_pow X (by rw [Finset.mem_range, not_lt] at hn; exact hn)).trans
      (X_pow_dvd_andrewsHTerm R hir n)) m (Nat.lt_succ_self m)

/-- `tsum` representation of `PowerSeries.andrewsH` when `i ≤ r` and `Polynomial R` is Hausdorff. -/
theorem andrewsH_eq_tsum [TopologicalSpace (Polynomial R)] [T2Space (Polynomial R)]
    {r i : ℕ} (hir : i ≤ r) : andrewsH R r i = ∑' n : ℕ, andrewsHTerm R r i n :=
  (hasSum_andrewsH R hir).tsum_eq.symm

/-- Andrews's 1966 bivariate power series $J_{r, i}(x, q) = H_{r, i}(x, q) / (x q; q)_\infty$. -/
noncomputable def andrewsJ (r i : ℕ) : (Polynomial R)⟦X⟧ :=
  andrewsH R r i * invOfUnit (qPochXQInf R) 1

/-- Definitional formula for `PowerSeries.andrewsJ`. -/
theorem andrewsJ_def (r i : ℕ) :
    andrewsJ R r i = andrewsH R r i * invOfUnit (qPochXQInf R) 1 := rfl

/-- Initial vanishing condition: `andrewsJ R r 0 = 0`. -/
@[simp, grind =] theorem andrewsJ_zero (r : ℕ) : andrewsJ R r 0 = 0 := by simp [andrewsJ_def]

/-- Constant coefficient of `andrewsJ R r i` is `1` for `1 ≤ i`. -/
@[simp, grind =] theorem constantCoeff_andrewsJ {r i : ℕ} (hi1 : 1 ≤ i) :
    constantCoeff (andrewsJ R r i) = 1 := by
  rw [andrewsJ_def, map_mul, constantCoeff_andrewsH R hi1, constantCoeff_invOfUnit]; simp

/-- Specialization of `PowerSeries.andrewsH` at `x = 1` for `1 ≤ i ≤ r`. -/
theorem map_eval_one_andrewsH {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsH R r i) = gordonProduct R r i := by
  let ev := Polynomial.evalRingHom (1 : R)
  let e : ℤ → ℕ := fun k ↦ ((2 * (r : ℤ) + 1) * k * (k + 1) / 2 - (i : ℤ) * k).toNat
  have hdiv : ∀ n : ℕ, (2 * r + 1) * n * (n + 1) / 2 = (2 * r + 1) * (n * (n + 1) / 2) := fun n ↦ by
    rw [mul_assoc (2 * r + 1), Nat.mul_div_assoc _ (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))]
  have hle_in : ∀ n : ℕ, i * n ≤ (2 * r + 1) * (n * (n + 1) / 2) := fun n ↦
    Nat.mul_le_mul (by omega) (biv_le_tri n)
  have he_pos : ∀ n : ℕ, e (n : ℤ) = (2 * r + 1) * (n * (n + 1) / 2) - i * n := fun n ↦ by
    dsimp only [e]; rw [biv_gordonExp_ofNat,
      show (((2 * r + 1) * (n * (n + 1) / 2) : ℕ) : ℤ) - (i : ℤ) * n =
        (((2 * r + 1) * (n * (n + 1) / 2) - i * n : ℕ) : ℤ) by
          rw [Nat.cast_sub (hle_in n)]; push_cast; ring, Int.toNat_natCast]
  have he_neg : ∀ n : ℕ, e (Int.negSucc n) = (2 * r + 1) * (n * (n + 1) / 2) + i * (n + 1) :=
    fun n ↦ by dsimp only [e]; rw [biv_gordonExp_negSucc, Int.toNat_natCast]
  have hev_c : ∀ m n : ℕ, coeff m (map (Polynomial.evalRingHom (1 : R)) (andrewsHTerm R r i n)) =
      (if m = e (n : ℤ) then (-1 : R) ^ n else 0) +
      (if m = e (Int.negSucc n) then (-1 : R) ^ (n + 1) else 0) := fun m n ↦ by
    have hterm : map ev (andrewsHTerm R r i n) = C ((-1 : R) ^ n) * (X : R⟦X⟧) ^ e (n : ℤ) +
        C ((-1 : R) ^ (n + 1)) * (X : R⟦X⟧) ^ e (Int.negSucc n) := by
      simp only [andrewsHTerm_def, map_mul, map_sub, map_pow, map_neg, map_one, map_C, map_X,
        QAnalogue.map_qPochhammer, biv_map_invOfUnit_one ev (biv_constantCoeff_qPochhammer_X _ n),
        show ev Polynomial.X = 1 by simp [ev], one_mul, one_pow, mul_one,
        mul_assoc ((-1 : R⟦X⟧) ^ n), mul_invOfUnit _ 1 (biv_constantCoeff_qPochhammer_X R n),
        hdiv n]
      rw [mul_sub, mul_one, ← pow_add,
        show (2 * r + 1) * (n * (n + 1) / 2) - i * n + (2 * n + 1) * i =
          (2 * r + 1) * (n * (n + 1) / 2) + i * (n + 1) by zify [hle_in n]; ring,
        ← he_pos n, ← he_neg n, pow_succ (-1 : R⟦X⟧) n]; ring
    rw [show Polynomial.evalRingHom (1 : R) = ev from rfl, hterm, map_add, coeff_C_mul_X_pow,
      coeff_C_mul_X_pow]
  have hinj : Function.Injective e := gordonExp_toNat_injective hi1 hir
  ext m; rw [coeff_map, coeff_andrewsH, ← coeff_map, map_sum, map_sum]
  simp_rw [hev_c m]; rw [Finset.sum_add_distrib]
  by_cases hm : ∃ k : ℤ, e k = m
  · obtain ⟨k, rfl⟩ := hm; rw [coeff_gordonProduct_gordonExp R hi1 hir k]
    cases k with
    | ofNat n =>
      rw [Int.ofNat_eq_natCast]
      have hn : n < e (n : ℤ) + 1 := by
        have h1 := le_andrewsH_exp hir n; rw [hdiv n, ← he_pos n] at h1; omega
      rw [Finset.sum_eq_single n (fun j _ hj ↦ by simp [show e (n : ℤ) ≠ e (j : ℤ) from fun h ↦
            hj (Int.ofNat.inj (hinj h.symm))]) (fun h ↦ absurd (Finset.mem_range.mpr hn) h),
        Finset.sum_eq_zero fun j _ ↦ by
          simp [show e (n : ℤ) ≠ e (Int.negSucc j) from fun h ↦ by cases hinj h]]; simp
    | negSucc n =>
      have hn : n < e (Int.negSucc n) + 1 := by
        rw [he_neg n]; have := Nat.mul_le_mul_right (n + 1) hi1; omega
      rw [Finset.sum_eq_zero fun j _ ↦ by
            simp [show e (Int.negSucc n) ≠ e (j : ℤ) from fun h ↦ by cases hinj h],
        zero_add, Finset.sum_eq_single n (fun j _ hj ↦ by
          simp [show e (Int.negSucc n) ≠ e (Int.negSucc j) from fun h ↦
            hj (Int.negSucc.inj (hinj h.symm))]) (fun h ↦ absurd (Finset.mem_range.mpr hn) h)]; simp
  · push Not at hm
    rw [coeff_gordonProduct_eq_zero R hi1 hir hm,
      Finset.sum_eq_zero fun j _ ↦ by simp [(hm (j : ℤ)).symm],
      Finset.sum_eq_zero fun j _ ↦ by simp [(hm (Int.negSucc j)).symm], add_zero]

/-- Specialization of `PowerSeries.andrewsJ` at `x = 1` for `1 ≤ i ≤ r`. -/
theorem map_eval_one_andrewsJ {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    map (Polynomial.evalRingHom (1 : R)) (andrewsJ R r i) =
      gordonProduct R r i * Nat.Partition.partitionSeries R := by
  rw [andrewsJ_def, map_mul, map_eval_one_andrewsH R hi1 hir, map_eval_one_invOfUnit_qPochXQInf R]

/-- **Andrews's 1966 recurrence for `andrewsH`**: for `1 ≤ i ≤ r`,
$H_{r, i}(x, q) - H_{r, i - 1}(x, q) = (x q)^{i - 1} (1 - x q) H_{r, r - i + 1}(x q, q)$. -/
theorem andrewsH_sub_pred {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    andrewsH R r i - andrewsH R r (i - 1) =
      (C Polynomial.X * X) ^ (i - 1) * (1 - C Polynomial.X * X) *
        shiftXQ R (andrewsH R r (r - i + 1)) := by
  let x : (Polynomial R)⟦X⟧ := C Polynomial.X
  let P : ℕ → (Polynomial R)⟦X⟧ := QAnalogue.qPochhammer (x * X) X
  let Q : ℕ → (Polynomial R)⟦X⟧ := QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X
  let QI : ℕ → (Polynomial R)⟦X⟧ := fun n ↦ invOfUnit (Q n) 1
  let A : ℕ → (Polynomial R)⟦X⟧ := fun n ↦ (-1 : (Polynomial R)⟦X⟧) ^ n * P n * QI n
  let T : ℕ → ℕ := fun n ↦ (2 * r + 1) * n * (n + 1) / 2
  let u : ℕ → (Polynomial R)⟦X⟧ := fun n ↦ A n * x ^ (r * n) * X ^ (T n - i * n) * (1 - X ^ n)
  let v : ℕ → (Polynomial R)⟦X⟧ := fun n ↦
    A n * x ^ (r * n + (i - 1)) * X ^ (T n + (i - 1) * (n + 1)) * (1 - x * X ^ (n + 1))
  have hle_exp : ∀ {k : ℕ}, k ≤ r → ∀ n : ℕ, k * n ≤ T n := fun {k} hkr n ↦ by
    dsimp only [T]; rw [mul_assoc (2 * r + 1),
      Nat.mul_div_assoc _ (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))]
    exact Nat.mul_le_mul (by omega) (biv_le_tri n)
  have hsub_term : ∀ n : ℕ, andrewsHTerm R r i n - andrewsHTerm R r (i - 1) n = u n + v n := by
    intro n; have hle1 := hle_exp hir n; have hle2 := hle_exp (by omega : i - 1 ≤ r) n
    have h1 : (X : (Polynomial R)⟦X⟧) ^ (T n - (i - 1) * n) = X ^ (T n - i * n) * X ^ n := by
      rw [← pow_add]; congr 1; zify [hle1, hle2, hi1]; ring
    have h2 : (X : (Polynomial R)⟦X⟧) ^ (T n - i * n) * X ^ ((2 * n + 1) * i) =
        X ^ (T n + (i - 1) * (n + 1)) * X ^ (n + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; zify [hle1, hi1]; ring
    have h3 : (X : (Polynomial R)⟦X⟧) ^ (T n - (i - 1) * n) * X ^ ((2 * n + 1) * (i - 1)) =
        X ^ (T n + (i - 1) * (n + 1)) := by rw [← pow_add]; congr 1; zify [hle2, hi1]; ring
    have hx1 : x ^ (r * n) * x ^ i = x ^ (r * n + (i - 1)) * x := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hx2 : x ^ (r * n) * x ^ (i - 1) = x ^ (r * n + (i - 1)) := by rw [← pow_add]
    change A n * x ^ (r * n) * X ^ (T n - i * n) * (1 - x ^ i * X ^ ((2 * n + 1) * i)) -
        A n * x ^ (r * n) * X ^ (T n - (i - 1) * n) *
          (1 - x ^ (i - 1) * X ^ ((2 * n + 1) * (i - 1))) = u n + v n
    dsimp only [u, v]
    calc _ = A n * x ^ (r * n) * (X ^ (T n - i * n) - X ^ (T n - (i - 1) * n)) +
          A n * ((x ^ (r * n) * x ^ (i - 1)) * (X ^ (T n - (i - 1) * n) *
            X ^ ((2 * n + 1) * (i - 1))) -
          (x ^ (r * n) * x ^ i) * (X ^ (T n - i * n) * X ^ ((2 * n + 1) * i))) := by ring
      _ = _ := by rw [h3, h1, hx2, hx1, h2]; ring
  have hshift_term : ∀ n : ℕ, (x * X) ^ (i - 1) * (1 - x * X) *
      shiftXQ R (andrewsHTerm R r (r - i + 1) n) = v n + u (n + 1) := by
    intro n
    have hP_shift : (1 - x * X) * shiftXQ R (P n) = P (n + 1) := by
      dsimp only [P]; rw [QAnalogue.qPochhammer_def, map_prod, QAnalogue.qPochhammer_def,
        Finset.prod_range_succ', pow_zero, mul_one, mul_comm (1 - x * X)]; congr 1
      refine Finset.prod_congr rfl fun k _ ↦ by
        simp only [map_sub, map_one, map_mul, map_pow, shiftXQ_X, x, shiftXQ_C_X]
        rw [show C (Polynomial.X : Polynomial R) * X * X * X ^ k =
          C Polynomial.X * X * X ^ (k + 1) by rw [pow_succ']; ring]
    have hQ_shift : shiftXQ R (Q n) = Q n := by
      dsimp only [Q]; rw [QAnalogue.qPochhammer_def, map_prod]
      exact Finset.prod_congr rfl fun _ _ ↦ by simp
    have hQI_shift : shiftXQ R (QI n) = QI n := by
      dsimp only [QI, Q]
      refine (isUnit_iff_constantCoeff.mpr
        (biv_constantCoeff_qPochhammer_X (Polynomial R) n ▸ isUnit_one)).mul_left_cancel ?_
      have hm := congrArg (shiftXQ R)
        (mul_invOfUnit (Q n) 1 (biv_constantCoeff_qPochhammer_X _ n))
      rw [map_mul, hQ_shift, map_one] at hm
      exact hm.trans (mul_invOfUnit (Q n) 1 (biv_constantCoeff_qPochhammer_X _ n)).symm
    have hQI_cancel : QI (n + 1) * (1 - X ^ (n + 1)) = QI n := by
      dsimp only [QI, Q]
      refine (isUnit_iff_constantCoeff.mpr
        (biv_constantCoeff_qPochhammer_X (Polynomial R) n ▸ isUnit_one)).mul_left_cancel ?_
      rw [mul_invOfUnit _ 1 (biv_constantCoeff_qPochhammer_X (Polynomial R) n),
        show QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X n *
          (invOfUnit (QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X (n + 1)) 1 *
            (1 - X ^ (n + 1))) = (QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X n *
            (1 - X * X ^ n)) * invOfUnit (QAnalogue.qPochhammer (X : (Polynomial R)⟦X⟧) X (n + 1)) 1
          by rw [← pow_succ']; ring, ← QAnalogue.qPochhammer_succ_right,
        mul_invOfUnit _ 1 (biv_constantCoeff_qPochhammer_X _ (n + 1))]
    set j := r - i + 1; have hle_j := hle_exp (by omega : j ≤ r) n
    have hle_i1 := hle_exp hir (n + 1); have hzj : (j : ℤ) = (r : ℤ) - i + 1 := by dsimp [j]; omega
    have he1 : r * n + (i - 1) + (T n - j * n) = T n + (i - 1) * (n + 1) := by
      zify [hle_j, hi1, hir]; linear_combination -(n : ℤ) * hzj
    have he2 : (T n + (i - 1) * (n + 1)) + (j + (2 * n + 1) * j) = T (n + 1) - i * (n + 1) := by
      refine Nat.eq_of_mul_eq_mul_left two_pos ?_
      dsimp only [T]; rw [Nat.mul_add, Nat.mul_add, Nat.mul_sub_left_distrib,
        biv_two_mul_gordon_tri r n, biv_two_mul_gordon_tri r (n + 1)]
      have h2le : 2 * (i * (n + 1)) ≤ (2 * r + 1) * (n + 1) * (n + 1 + 1) := by
        have h := Nat.mul_le_mul_left 2 hle_i1; dsimp only [T] at h
        rwa [biv_two_mul_gordon_tri] at h
      zify [h2le, hi1, hir]; linear_combination (4 * (n : ℤ) + 4) * hzj
    have hx_e2 : r * n + (i - 1) + j = r * (n + 1) := by zify [hi1]; linear_combination hzj
    change (x * X) ^ (i - 1) * (1 - x * X) * shiftXQ R (A n * x ^ (r * n) * X ^ (T n - j * n) *
      (1 - x ^ j * X ^ ((2 * n + 1) * j))) = v n + u (n + 1)
    simp only [A, map_mul, map_sub, map_pow, map_neg, map_one, hQI_shift, shiftXQ_X,
      show shiftXQ R x = x * X from shiftXQ_C_X R, mul_pow]; dsimp only [v, u, A]
    rw [show x ^ (i - 1) * X ^ (i - 1) * (1 - x * X) * ((-1) ^ n * shiftXQ R (P n) * QI n *
          (x ^ (r * n) * X ^ (r * n)) * X ^ (T n - j * n) *
          (1 - x ^ j * X ^ j * X ^ ((2 * n + 1) * j))) =
        (-1) ^ n * ((1 - x * X) * shiftXQ R (P n)) * QI n * (x ^ (r * n) * x ^ (i - 1)) *
          (X ^ (r * n) * X ^ (i - 1) * X ^ (T n - j * n)) *
          (1 - x ^ j * (X ^ j * X ^ ((2 * n + 1) * j))) by ring,
      hP_shift, ← pow_add, ← pow_add, ← pow_add, ← pow_add, he1, mul_sub, mul_one, sub_eq_add_neg]
    congr 1
    · dsimp only [P]; rw [QAnalogue.qPochhammer_succ_right, mul_assoc x, ← pow_succ']; ring
    · rw [pow_succ (-1 : (Polynomial R)⟦X⟧) n,
        show -((-1) ^ n * P (n + 1) * QI n * x ^ (r * n + (i - 1)) * X ^ (T n + (i - 1) * (n + 1)) *
            (x ^ j * X ^ (j + (2 * n + 1) * j))) =
          (-1) ^ n * (-1) * P (n + 1) * QI n * (x ^ (r * n + (i - 1)) * x ^ j) *
            (X ^ (T n + (i - 1) * (n + 1)) * X ^ (j + (2 * n + 1) * j)) by ring,
        ← pow_add, hx_e2, ← pow_add, he2, ← hQI_cancel]; ring
  refine PowerSeries.ext fun m ↦ ?_
  have hd_H : ∀ (k : ℕ), k ≤ r → (X : (Polynomial R)⟦X⟧) ^ (m + 1) ∣
      andrewsH R r k - ∑ n ∈ Finset.range (m + 1), andrewsHTerm R r k n := fun k hkr ↦ by
    rw [X_pow_dvd_iff]; intro d hd; rw [map_sub, sub_eq_zero, coeff_andrewsH, map_sum, map_sum]
    exact Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ m + 1)) fun n _ hnot ↦
      X_pow_dvd_iff.mp ((pow_dvd_pow X (by rw [Finset.mem_range, not_lt] at hnot; exact hnot)).trans
        (X_pow_dvd_andrewsHTerm R hkr n)) d (Nat.lt_succ_self d)
  have hshift_dvd : (X : (Polynomial R)⟦X⟧) ^ (m + 1) ∣ shiftXQ R (andrewsH R r (r - i + 1)) -
      ∑ n ∈ Finset.range (m + 1), shiftXQ R (andrewsHTerm R r (r - i + 1) n) := by
    rw [← map_sum]; have h := map_dvd (shiftXQ R) (hd_H (r - i + 1) (by omega))
    rwa [map_pow, shiftXQ_X, map_sub] at h
  have htel : (∑ n ∈ Finset.range (m + 1), (v n + u (n + 1))) -
      (∑ n ∈ Finset.range (m + 1), (u n + v n)) = u (m + 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      show (∑ n ∈ Finset.range (m + 1), v n) + (∑ n ∈ Finset.range (m + 1), u (n + 1)) -
        ((∑ n ∈ Finset.range (m + 1), u n) + ∑ n ∈ Finset.range (m + 1), v n) =
        ∑ n ∈ Finset.range (m + 1), (u (n + 1) - u n) by rw [Finset.sum_sub_distrib]; ring,
      Finset.sum_range_sub u (m + 1), show u 0 = 0 by simp [u], sub_zero]
  set S1 := ∑ n ∈ Finset.range (m + 1), andrewsHTerm R r i n
  set S2 := ∑ n ∈ Finset.range (m + 1), andrewsHTerm R r (i - 1) n
  set S3 := ∑ n ∈ Finset.range (m + 1), shiftXQ R (andrewsHTerm R r (r - i + 1) n)
  have htot : (X : (Polynomial R)⟦X⟧) ^ (m + 1) ∣ (andrewsH R r i - andrewsH R r (i - 1)) -
      (x * X) ^ (i - 1) * (1 - x * X) * shiftXQ R (andrewsH R r (r - i + 1)) := by
    rw [show (andrewsH R r i - andrewsH R r (i - 1)) -
        (x * X) ^ (i - 1) * (1 - x * X) * shiftXQ R (andrewsH R r (r - i + 1)) =
        (andrewsH R r i - S1) - (andrewsH R r (i - 1) - S2) -
        (x * X) ^ (i - 1) * (1 - x * X) * (shiftXQ R (andrewsH R r (r - i + 1)) - S3) -
        ((x * X) ^ (i - 1) * (1 - x * X) * S3 - (S1 - S2)) by ring]
    refine dvd_sub (dvd_sub (dvd_sub (hd_H i hir) (hd_H (i - 1) (by omega)))
      (dvd_mul_of_dvd_right hshift_dvd _)) ?_
    rw [show S1 - S2 = ∑ n ∈ Finset.range (m + 1), (u n + v n) by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun n _ ↦ hsub_term n,
      show (x * X) ^ (i - 1) * (1 - x * X) * S3 = ∑ n ∈ Finset.range (m + 1), (v n + u (n + 1)) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ hshift_term n, htel]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (pow_dvd_pow X (le_andrewsH_exp hir (m + 1))) _) _
  have h0 := X_pow_dvd_iff.mp htot m (Nat.lt_succ_self m)
  rw [map_sub, sub_eq_zero] at h0; exact h0

/-- **Andrews's 1966 recurrence for `andrewsJ`**: for `1 ≤ i ≤ r`,
$J_{r, i}(x, q) - J_{r, i - 1}(x, q) = (x q)^{i - 1} J_{r, r - i + 1}(x q, q)$. -/
theorem andrewsJ_sub_pred {r i : ℕ} (hi1 : 1 ≤ i) (hir : i ≤ r) :
    andrewsJ R r i - andrewsJ R r (i - 1) =
      (C Polynomial.X * X) ^ (i - 1) * shiftXQ R (andrewsJ R r (r - i + 1)) := by
  have hinv_shift : (1 - C (Polynomial.X : Polynomial R) * X) * invOfUnit (qPochXQInf R) 1 =
      shiftXQ R (invOfUnit (qPochXQInf R) 1) := by
    have hc : constantCoeff (shiftXQ R (qPochXQInf R)) = 1 := by
      rw [← coeff_zero_eq_constantCoeff]; ext k
      rw [coeff_coeff_shiftXQ]; rcases k with _ | k'
      · simp [coeff_zero_eq_constantCoeff]
      · simp [Polynomial.coeff_one]
    refine (isUnit_iff_constantCoeff.mpr (hc ▸ isUnit_one)).mul_left_cancel ?_
    rw [← map_mul, mul_invOfUnit _ 1 (constantCoeff_qPochXQInf R), map_one,
      show shiftXQ R (qPochXQInf R) * ((1 - C Polynomial.X * X) * invOfUnit (qPochXQInf R) 1) =
        ((1 - C Polynomial.X * X) * shiftXQ R (qPochXQInf R)) * invOfUnit (qPochXQInf R) 1 by ring,
      ← qPochXQInf_eq_mul_shiftXQ R, mul_invOfUnit _ 1 (constantCoeff_qPochXQInf R)]
  rw [andrewsJ_def, andrewsJ_def, andrewsJ_def, ← sub_mul, andrewsH_sub_pred R hi1 hir, map_mul]
  calc (C Polynomial.X * X) ^ (i - 1) * (1 - C Polynomial.X * X) *
          shiftXQ R (andrewsH R r (r - i + 1)) * invOfUnit (qPochXQInf R) 1
      = (C Polynomial.X * X) ^ (i - 1) * shiftXQ R (andrewsH R r (r - i + 1)) *
          ((1 - C Polynomial.X * X) * invOfUnit (qPochXQInf R) 1) := by ring
    _ = _ := by rw [hinv_shift]; ring

end AndrewsBivariate

/-- Non-vacuity witness for `PowerSeries.andrewsJ_sub_pred` at `r = 2`, `i = 2` over `ℤ`. -/
theorem andrewsJ_two_two_witness :
    andrewsJ ℤ 2 2 - andrewsJ ℤ 2 1 = (C Polynomial.X * X) * shiftXQ ℤ (andrewsJ ℤ 2 1) ∧
    constantCoeff (andrewsJ ℤ 2 2) = 1 := by
  have h := andrewsJ_sub_pred ℤ (r := 2) (i := 2) (by omega) (by omega)
  exact ⟨by simpa using h, constantCoeff_andrewsJ ℤ (r := 2) (i := 2) (by omega)⟩

end PowerSeries

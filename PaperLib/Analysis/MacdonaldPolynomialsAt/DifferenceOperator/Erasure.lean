module

public import PaperLib.Analysis.MacdonaldPolynomialsAt.DifferenceOperator.Basic

import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Elementary-Erasure Identity and Classical Parameter Limits of the Macdonald Operator

This module proves the classical parameter limits of the Vandermonde-cleared first Macdonald
difference operator `TauCeti.macdonaldClearedOp` over an arbitrary commutative ring: the $t = 1$
specialization (`TauCeti.macdonaldClearedOp_one_right`), the master $q = 0$ elementary-erasure
identity (`TauCeti.macdonaldClearedOp_zero_esymm`) via univariate polynomial induction in the last
variable over `Polynomial ℤ`, and the $q = 1$ limit (`TauCeti.macdonaldClearedOp_one_left`).

## Main declarations
- `TauCeti.macdonaldClearedOp_one_right`: $t = 1$ specialization collapsing weights to
  $\Delta_N(X) \sum_{i=0}^{N-1} T_{q, i}(f)$.
- `TauCeti.macdonaldClearedOp_zero_esymm`: master $q = 0$ elementary-erasure identity
  $\widetilde{D}_N^1(0, t)(e_r) = \left(\sum_{m=0}^{N - r - 1} t^m\right) \Delta_N(X) e_r$.
- `TauCeti.macdonaldClearedOp_one_left`: $q = 1$ specialization multiplying by
  $\left(\sum_{j=0}^{N-1} t^{N - 1 - j}\right) \Delta_N(X)$.

## Source correspondence
- `TauCeti.macdonaldClearedOp_one_right`,
  `TauCeti.macdonaldClearedOp_zero_esymm`, `TauCeti.macdonaldClearedOp_one_left`.

## References

* Masatoshi Noumi, Ayako Sano, *An infinite family of higher-order difference operators that
  commute with Ruijsenaars operators of type A*, arXiv:2012.03135 (2021) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open MvPolynomial Finset

section ErasureAndLimits

/-- **Specialization at $t = 1$.** Setting $t = 1$ collapses every weight of
`TauCeti.macdonaldClearedOp` to the full Vandermonde product $\Delta_N(X)$, yielding
$\widetilde{D}_N^1(q, 1)(f) = \Delta_N(X) \sum_{i=0}^{N-1} T_{q, i}(f)$. -/
theorem macdonaldClearedOp_one_right {N : ℕ} {R : Type*} [CommRing R]
    (q : R) (f : MvPolynomial (Fin N) R) :
    macdonaldClearedOp q 1 f = vandermondeProd N R * ∑ i : Fin N, MvPolynomial.qShift q i f := by
  rw [macdonaldClearedOp_apply, Finset.mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  simp only [map_one, one_mul]
  rw [← vandermondeProd_eq_mul_erase i]

/-! ### Private univariate-in-last-variable helpers for the elementary-erasure identity -/

private noncomputable def toLastPoly {n : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial (Fin (n + 1)) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
  MvPolynomial.aeval (Fin.snoc (fun k : Fin n ↦ Polynomial.C (MvPolynomial.X k)) Polynomial.X)

private theorem toLastPoly_injective {n : ℕ} {R : Type*} [CommRing R] :
    Function.Injective (toLastPoly (n := n) (R := R)) := by
  let inv : Polynomial (MvPolynomial (Fin n) R) →ₐ[R] MvPolynomial (Fin (n + 1)) R :=
    Polynomial.aevalTower (MvPolynomial.rename Fin.castSucc) (MvPolynomial.X (Fin.last n))
  have hleft : inv.comp toLastPoly = AlgHom.id R (MvPolynomial (Fin (n + 1)) R) := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [toLastPoly, inv]
  exact Function.LeftInverse.injective (fun p ↦ DFunLike.congr_fun hleft p)

private theorem toLastPoly_C {n : ℕ} {R : Type*} [CommRing R] (r : R) :
    toLastPoly (n := n) (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by simp [toLastPoly]

private theorem toLastPoly_X_castSucc {n : ℕ} {R : Type*} [CommRing R] (k : Fin n) :
    toLastPoly (MvPolynomial.X k.castSucc : MvPolynomial (Fin (n + 1)) R) =
      Polynomial.C (MvPolynomial.X k) := by simp [toLastPoly]

private theorem toLastPoly_X_last {n : ℕ} {R : Type*} [CommRing R] :
    toLastPoly (MvPolynomial.X (Fin.last n) : MvPolynomial (Fin (n + 1)) R) =
      Polynomial.X := by simp [toLastPoly]

private theorem toLastPoly_rename_castSucc {n : ℕ} {R : Type*} [CommRing R]
    (g : MvPolynomial (Fin n) R) :
    toLastPoly (MvPolynomial.rename Fin.castSucc g) = Polynomial.C g := by
  let φ : MvPolynomial (Fin n) R →ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
    { Polynomial.C with commutes' := fun _ ↦ rfl }
  have h : toLastPoly.comp (MvPolynomial.rename Fin.castSucc) = φ :=
    MvPolynomial.algHom_ext fun k ↦ by
      rw [AlgHom.comp_apply, MvPolynomial.rename_X, toLastPoly_X_castSucc]; rfl
  exact DFunLike.congr_fun h g

private theorem coeff_prod_C_sub_X {D ι : Type*} [CommRing D] (s : Finset ι) (a : ι → D) :
    (∀ m, s.card < m → (∏ k ∈ s, (Polynomial.C (a k) - Polynomial.X)).coeff m = 0) ∧
      (∏ k ∈ s, (Polynomial.C (a k) - Polynomial.X)).coeff s.card = (-1) ^ s.card := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨fun m hm ↦ ?_, by simp⟩
    rw [prod_empty]; rcases m with _ | m; · omega
    simp [Polynomial.coeff_one]
  | cons i t _ ih =>
    rw [prod_cons, card_cons]
    set P := ∏ k ∈ t, (Polynomial.C (a k) - Polynomial.X)
    have hstep : ∀ d, ((Polynomial.C (a i) - Polynomial.X) * P).coeff (d + 1) =
        a i * P.coeff (d + 1) - P.coeff d := fun d ↦ by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.X_mul,
        Polynomial.coeff_mul_X]
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rcases m with _ | d; · omega
      rw [hstep, ih.1 (d + 1) (by omega), ih.1 d (by omega), mul_zero, sub_self]
    · rw [hstep, ih.1 (t.card + 1) (Nat.lt_succ_self _), ih.2, mul_zero, zero_sub, pow_succ]; ring

private theorem coeff_prod_C_mul_X_sub_C {D ι : Type*} [CommRing D] (c : D) (s : Finset ι)
    (a : ι → D) :
    ∀ m, s.card < m →
      (∏ k ∈ s, (Polynomial.C c * Polynomial.X - Polynomial.C (a k))).coeff m = 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    intro m hm; rw [prod_empty]; rcases m with _ | m; · omega
    simp [Polynomial.coeff_one]
  | cons i t _ ih =>
    intro m hm; rw [prod_cons]; rw [card_cons] at hm
    rcases m with _ | d; · omega
    rw [sub_mul, Polynomial.coeff_sub, mul_assoc, Polynomial.coeff_C_mul, Polynomial.X_mul,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, ih d (by omega), ih (d + 1) (by omega),
      mul_zero, mul_zero, sub_self]

private theorem coeff_mul_linear_top_and_gt {D : Type*} [CommRing D] {n : ℕ}
    {A : Polynomial D} (hdeg : ∀ m, n < m → A.coeff m = 0) (htop : A.coeff n = (-1) ^ n)
    (c a b : D) :
    (A * Polynomial.C c * (Polynomial.C a + Polynomial.X * Polynomial.C b)).coeff (n + 1) =
        (-1) ^ n * (c * b) ∧
      ∀ m, n + 1 < m →
        (A * Polynomial.C c * (Polynomial.C a + Polynomial.X * Polynomial.C b)).coeff m = 0 := by
  have hexpand : A * Polynomial.C c * (Polynomial.C a + Polynomial.X * Polynomial.C b) =
      Polynomial.C (c * a) * A + Polynomial.C (c * b) * A * Polynomial.X := by
    simp only [Polynomial.C_mul]; ring
  rw [hexpand]
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hdeg (n + 1) (Nat.lt_succ_self n), mul_zero,
      zero_add, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, htop]; ring
  · rcases m with _ | d; · omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hdeg (d + 1) (by omega), mul_zero, zero_add,
      Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, hdeg d (by omega), mul_zero]

private theorem poly_eq_zero_of_coeff_and_eval {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    (P : Polynomial (MvPolynomial (Fin n) R))
    (hdeg : ∀ m, n < m → P.coeff m = 0)
    (heval0 : P.eval 0 = 0)
    (hevalX : ∀ k : Fin n, P.eval (MvPolynomial.X k) = 0) : P = 0 := by
  by_contra hP
  have hnd : P.natDegree ≤ n := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hdeg
  classical
  let S : Finset (MvPolynomial (Fin n) R) :=
    insert 0 (Finset.univ.image (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R))
  have h0not : (0 : MvPolynomial (Fin n) R) ∉
      Finset.univ.image (MvPolynomial.X : Fin n → MvPolynomial (Fin n) R) := by
    simp only [mem_image, mem_univ, true_and, not_exists]
    intro k hk
    have h1 := congrArg (fun p ↦ p.coeff (Finsupp.single k 1)) hk
    simp at h1
  have hScard : S.card = n + 1 := by
    rw [card_insert_of_notMem h0not, card_image_of_injective _ MvPolynomial.X_injective,
      card_univ, Fintype.card_fin]
  have hsub : S.val ≤ P.roots := Finset.val_le_iff_val_subset.mpr fun a ha ↦ by
    have ha' : a ∈ S := ha
    rw [Polynomial.mem_roots hP, Polynomial.IsRoot]
    rcases (by simpa [S] using ha' : a = 0 ∨ ∃ k : Fin n, X k = a) with rfl | ⟨k, rfl⟩
    · exact heval0
    · exact hevalX k
  have hcard : S.card ≤ P.natDegree := (Multiset.card_le_card hsub).trans (Polynomial.card_roots' P)
  omega

private theorem esymm_fin_succ_eq {n m : ℕ} {R : Type*} [CommSemiring R] :
    MvPolynomial.esymm (Fin (n + 1)) R (m + 1) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R (m + 1)) +
        MvPolynomial.X (Fin.last n) *
          MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R m) := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  have huniv : (univ : Finset (Fin (n + 1))) = insert (Fin.last n) (univ.map emb) := by
    ext i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [emb, (Fin.castSucc_lt_last _).ne]
  have hval : (univ : Finset (Fin (n + 1))).val.map
        (X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) R) =
      X (Fin.last n) ::ₘ (univ : Finset (Fin n)).val.map
        (fun k : Fin n ↦ (X k.castSucc : MvPolynomial (Fin (n + 1)) R)) := by
    rw [huniv, insert_val_of_notMem (by simp [emb, (Fin.castSucc_lt_last _).ne]), map_val,
      Multiset.map_cons, Multiset.map_map]; rfl
  have hesymm (k : ℕ) : ((univ : Finset (Fin n)).val.map
      (fun j : Fin n ↦ (X j.castSucc : MvPolynomial (Fin (n + 1)) R))).esymm k =
      rename Fin.castSucc (esymm (Fin n) R k) := by
    rw [rename_eq_aeval, aeval_esymm_eq_multiset_esymm]; rfl
  rw [congrFun (esymm_eq_multiset_esymm (Fin (n + 1)) R) (m + 1), hval, Multiset.esymm_cons,
    hesymm (m + 1), hesymm m]

private noncomputable def clearedWeight {n : ℕ} {R : Type*} [CommRing R] (t : R) (j : Fin n) :
    MvPolynomial (Fin n) R :=
  (-1) ^ (j : ℕ) *
    (∏ k : Fin n, ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ j ∧ l ≠ j), (X k - X l)) *
    ∏ u ∈ univ.erase j, (C t * X j - X u)

/-- Decomposition of `toLastPoly (macdonaldClearedOp 0 t F)` into `Fin n` summands and the
`Fin.last n` summand. -/
private theorem toLastPoly_macdonaldClearedOp_zero {n : ℕ} {R : Type*} [CommRing R] (t : R)
    (F : MvPolynomial (Fin (n + 1)) R) :
    toLastPoly (macdonaldClearedOp 0 t F) =
      (∑ j : Fin n,
        (∏ k : Fin n, (Polynomial.C (if k = j then C t * X j else X k) - Polynomial.X)) *
          Polynomial.C (clearedWeight t j) * toLastPoly (qShift 0 j.castSucc F)) +
        Polynomial.C ((-1) ^ n * vandermondeProd n R) *
          (∏ k : Fin n, (Polynomial.C (C t) * Polynomial.X - Polynomial.C (X k))) *
          toLastPoly (qShift 0 (Fin.last n) F) := by
  let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.castSucc, Fin.castSucc_injective n⟩
  rw [macdonaldClearedOp_apply, Fin.sum_univ_castSucc, map_add, map_sum]
  congr 1
  · refine sum_congr rfl fun j _ ↦ ?_
    have hfl : (Ioi (Fin.last n)).filter (fun l ↦ Fin.last n ≠ j.castSucc ∧ l ≠ j.castSucc) =
        ∅ := by ext l; simp [Fin.le_last]
    have hmid : (∏ k : Fin (n + 1),
        ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ j.castSucc ∧ l ≠ j.castSucc),
          (X k - X l : MvPolynomial (Fin (n + 1)) R)) =
        (∏ k ∈ univ.erase j, (X k.castSucc - X (Fin.last n))) *
          rename Fin.castSucc
            (∏ k : Fin n, ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ j ∧ l ≠ j),
              (X k - X l)) := by
      rw [Fin.prod_univ_castSucc, hfl, prod_empty, mul_one]
      simp only [map_prod, map_sub, rename_X]
      have hfac : ∀ k : Fin n,
          ∏ l ∈ (Ioi k.castSucc).filter
              (fun l ↦ k.castSucc ≠ j.castSucc ∧ l ≠ j.castSucc),
            (X k.castSucc - X l : MvPolynomial (Fin (n + 1)) R) =
          (if k = j then 1 else (X k.castSucc - X (Fin.last n))) *
            ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ j ∧ l ≠ j),
              (X k.castSucc - X l.castSucc) := by
        intro k
        by_cases hkj : k = j
        · subst hkj
          have hf1 : (Ioi k.castSucc).filter (fun l ↦ k.castSucc ≠ k.castSucc ∧ l ≠ k.castSucc) =
              ∅ := by ext l; simp
          rw [hf1, (by ext l; simp : (Ioi k).filter (fun l ↦ k ≠ k ∧ l ≠ k) = ∅)]; simp
        · rw [ite_eq_right hkj]
          have hset : (Ioi k.castSucc).filter
                (fun l ↦ k.castSucc ≠ j.castSucc ∧ l ≠ j.castSucc) =
              insert (Fin.last n) (((Ioi k).filter (fun l ↦ k ≠ j ∧ l ≠ j)).map emb) := by
            ext l; refine Fin.lastCases ?_ (fun m ↦ ?_) l
            · simp [emb, hkj, Fin.castSucc_lt_last, (Fin.castSucc_lt_last _).ne']
            · simp [emb, hkj, Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj,
                (Fin.castSucc_lt_last _).ne]
          have hnot : Fin.last n ∉ ((Ioi k).filter (fun l ↦ k ≠ j ∧ l ≠ j)).map emb := by
            simp [emb, (Fin.castSucc_lt_last _).ne]
          rw [hset, prod_insert hnot, prod_map]; rfl
      simp_rw [hfac, prod_mul_distrib]
      congr 1
      rw [← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl, one_mul]
      exact prod_congr rfl fun k hk ↦ ite_eq_right (ne_of_mem_erase hk)
    have herase : (∏ u ∈ (univ : Finset (Fin (n + 1))).erase j.castSucc,
          (C t * X j.castSucc - X u)) =
        (C t * X j.castSucc - X (Fin.last n)) *
          rename Fin.castSucc (∏ u ∈ univ.erase j, (C t * X j - X u)) := by
      have hset : (univ : Finset (Fin (n + 1))).erase j.castSucc =
          insert (Fin.last n) ((univ.erase j).map emb) := by
        ext u; refine Fin.lastCases (by simp [emb, (Fin.castSucc_lt_last _).ne'])
          (fun _ ↦ by simp [emb, Fin.castSucc_inj, (Fin.castSucc_lt_last _).ne]) u
      rw [hset, prod_insert (by simp [emb, (Fin.castSucc_lt_last _).ne]), prod_map]; simp [emb]
    have hsplit_term : (-1 : MvPolynomial (Fin (n + 1)) R) ^ (j.castSucc : ℕ) *
        (∏ k : Fin (n + 1), ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ j.castSucc ∧ l ≠ j.castSucc),
          (X k - X l)) *
        (∏ u ∈ (univ : Finset (Fin (n + 1))).erase j.castSucc, (C t * X j.castSucc - X u)) =
        (∏ k ∈ univ.erase j, (X k.castSucc - X (Fin.last n))) *
          (C t * X j.castSucc - X (Fin.last n)) *
          rename Fin.castSucc (clearedWeight t j) := by
      rw [hmid, herase]
      simp only [clearedWeight, Fin.val_castSucc, map_mul, map_pow, map_neg, map_one]; ring
    rw [map_mul, hsplit_term, map_mul, map_mul, toLastPoly_rename_castSucc]
    congr 2
    rw [map_prod, map_sub, map_mul, toLastPoly_C, toLastPoly_X_castSucc, toLastPoly_X_last,
      ← Polynomial.C_mul]
    rw [← mul_prod_erase univ (fun k : Fin n ↦
      Polynomial.C (if k = j then C t * X j else X k) - Polynomial.X) (mem_univ j),
      ite_eq_left rfl, mul_comm]
    congr 1
    refine prod_congr rfl fun k hk ↦ ?_
    rw [ite_eq_right (ne_of_mem_erase hk), map_sub, toLastPoly_X_castSucc, toLastPoly_X_last]
  · have hmid : (∏ k : Fin (n + 1),
        ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ Fin.last n ∧ l ≠ Fin.last n),
          (X k - X l : MvPolynomial (Fin (n + 1)) R)) =
        rename Fin.castSucc (vandermondeProd n R) := by
      rw [vandermondeProd_def, Fin.prod_univ_castSucc]
      have hfl : (Ioi (Fin.last n)).filter
          (fun l ↦ Fin.last n ≠ Fin.last n ∧ l ≠ Fin.last n) = ∅ := by ext l; simp
      rw [hfl, prod_empty, mul_one]; simp only [map_prod, map_sub, rename_X]
      refine prod_congr rfl fun k _ ↦ ?_
      have hset : (Ioi k.castSucc).filter (fun l ↦ k.castSucc ≠ Fin.last n ∧ l ≠ Fin.last n) =
          (Ioi k).map emb := by
        ext l; refine Fin.lastCases (by simp [emb, (Fin.castSucc_lt_last _).ne])
          (fun _ ↦ by simp [emb, Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last _).ne]) l
      rw [hset, prod_map]; rfl
    have herase : (∏ u ∈ (univ : Finset (Fin (n + 1))).erase (Fin.last n),
          (C t * X (Fin.last n) - X u)) =
        ∏ k : Fin n, (C t * X (Fin.last n) - X k.castSucc) := by
      have hset : (univ : Finset (Fin (n + 1))).erase (Fin.last n) = univ.map emb := by
        ext u; refine Fin.lastCases ?_ (fun _ ↦ ?_) u <;> simp [emb, (Fin.castSucc_lt_last _).ne]
      rw [hset, prod_map]; rfl
    rw [hmid, herase, Fin.val_last, map_mul, map_mul, map_mul, toLastPoly_rename_castSucc]
    congr 1; congr 1
    · rw [map_pow, map_neg, map_one, ← map_one Polynomial.C, ← map_neg Polynomial.C,
        ← map_pow Polynomial.C, ← Polynomial.C_mul]
    · rw [map_prod]
      exact prod_congr rfl fun k _ ↦ by
        rw [map_sub, map_mul, toLastPoly_C, toLastPoly_X_last, toLastPoly_X_castSucc]

private theorem qShift_zero_last_esymm {n r : ℕ} {R : Type*} [CommRing R] :
    MvPolynomial.qShift 0 (Fin.last n) (MvPolynomial.esymm (Fin (n + 1)) R r) =
      MvPolynomial.rename Fin.castSucc (MvPolynomial.esymm (Fin n) R r) := by
  have hfix : ∀ g : MvPolynomial (Fin n) R,
      qShift (0 : R) (Fin.last n) (rename Fin.castSucc g) = rename Fin.castSucc g := fun g ↦ by
    have h : (qShift (0 : R) (Fin.last n)).comp (rename Fin.castSucc) = rename Fin.castSucc :=
      algHom_ext fun k ↦ by simp [(Fin.castSucc_lt_last k).ne]
    exact DFunLike.congr_fun h g
  rcases r with _ | m
  · simp
  · rw [esymm_fin_succ_eq, map_add, map_mul, hfix, hfix, qShift_X_self, map_zero, zero_mul,
      zero_mul, add_zero]

private theorem toLastPoly_qShift_zero_esymm_eval {n r : ℕ} {R : Type*} [CommRing R]
    (j : Fin n) :
    (toLastPoly (MvPolynomial.qShift 0 j.castSucc (MvPolynomial.esymm (Fin (n + 1)) R r))).eval 0 =
        MvPolynomial.qShift 0 j (MvPolynomial.esymm (Fin n) R r) ∧
      (toLastPoly (MvPolynomial.qShift 0 j.castSucc
        (MvPolynomial.esymm (Fin (n + 1)) R r))).eval (MvPolynomial.X j) =
        MvPolynomial.esymm (Fin n) R r := by
  have heval_eq : ∀ (a : MvPolynomial (Fin n) R) (F : MvPolynomial (Fin (n + 1)) R),
      (toLastPoly F).eval a = MvPolynomial.aeval (Fin.snoc MvPolynomial.X a) F := fun a F ↦ by
    have h : (Polynomial.evalRingHom a).comp toLastPoly.toRingHom =
        (MvPolynomial.aeval (Fin.snoc MvPolynomial.X a)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp
      · intro i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp [toLastPoly]
    exact DFunLike.congr_fun h F
  have hren : ∀ (a g : MvPolynomial (Fin n) R),
      aeval (Fin.snoc X a) (rename Fin.castSucc g) = g := fun a g ↦ by
    have h : (aeval (Fin.snoc X a)).comp (rename Fin.castSucc) = AlgHom.id R _ :=
      algHom_ext fun k ↦ by simp
    exact DFunLike.congr_fun h g
  refine ⟨?_, ?_⟩
  · rcases r with _ | m
    · simp
    · rw [esymm_fin_succ_eq, map_add, map_mul, ← rename_qShift (Fin.castSucc_injective n),
        ← rename_qShift (Fin.castSucc_injective n),
        qShift_X_of_ne 0 (Fin.castSucc_lt_last j).ne', map_add, map_mul,
        toLastPoly_rename_castSucc, toLastPoly_rename_castSucc, toLastPoly_X_last]
      simp
  · rw [heval_eq]
    let φ : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
      aeval (Fin.snoc (X : Fin n → MvPolynomial (Fin n) R) (X j))
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap j.castSucc (Fin.last n)
    have hsym := esymm_isSymmetric (Fin (n + 1)) R r τ
    have hcomp : φ.comp ((qShift (0 : R) j.castSucc).comp (rename τ)) =
        φ.comp (qShift (0 : R) (Fin.last n)) :=
      algHom_ext fun i ↦ by
        rcases eq_or_ne i j.castSucc with rfl | hij
        · simp [φ, τ, (Fin.castSucc_lt_last j).ne']
        · rcases eq_or_ne i (Fin.last n) with rfl | hil
          · simp [φ, τ]
          · change φ (qShift (0 : R) j.castSucc (rename τ (X i : MvPolynomial (Fin (n + 1)) R))) =
              φ (qShift (0 : R) (Fin.last n) (X i : MvPolynomial (Fin (n + 1)) R))
            rw [rename_X]; dsimp [τ]
            rw [Equiv.swap_apply_of_ne_of_ne hij hil, qShift_X_of_ne 0 hij, qShift_X_of_ne 0 hil]
    calc φ (qShift 0 j.castSucc (esymm (Fin (n + 1)) R r))
        = (φ.comp ((qShift (0 : R) j.castSucc).comp (rename τ))) (esymm (Fin (n + 1)) R r) := by
            simp [hsym]
      _ = φ (qShift 0 (Fin.last n) (esymm (Fin (n + 1)) R r)) := DFunLike.congr_fun hcomp _
      _ = esymm (Fin n) R r := by rw [qShift_zero_last_esymm]; exact hren (X j) _

/-- Universal integral-domain case of `TauCeti.macdonaldClearedOp_zero_esymm` over `Polynomial ℤ`
at `t = Polynomial.X`. -/
private theorem macdonaldClearedOp_zero_esymm_polyInt (N : ℕ) :
    ∀ {r : ℕ}, r ≤ N →
      macdonaldClearedOp 0 (Polynomial.X : Polynomial ℤ)
          (MvPolynomial.esymm (Fin N) (Polynomial ℤ) r) =
        MvPolynomial.C (∑ m ∈ Finset.range (N - r), (Polynomial.X : Polynomial ℤ) ^ m) *
          vandermondeProd N (Polynomial ℤ) *
          MvPolynomial.esymm (Fin N) (Polynomial ℤ) r := by
  let t₀ : Polynomial ℤ := Polynomial.X
  induction N with
  | zero =>
    intro r hr; obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hr
    simp [macdonaldClearedOp_apply]
  | succ n ih =>
    intro r hr
    rcases eq_or_lt_of_le hr with rfl | hrlt
    · have htop : esymm (Fin (n + 1)) (Polynomial ℤ) (n + 1) = ∏ j : Fin (n + 1), X j := by
        rw [esymm]
        have hp : powersetCard (n + 1) (univ : Finset (Fin (n + 1))) = {univ} := by
          ext s; simp only [mem_powersetCard_univ, mem_singleton]
          exact ⟨fun hs ↦ eq_of_subset_of_card_le (subset_univ s) (by simp [hs]),
            fun hs ↦ by simp [hs]⟩
        rw [hp, sum_singleton]
      rw [Nat.sub_self, range_zero, sum_empty, map_zero, zero_mul, zero_mul,
        macdonaldClearedOp_apply, htop]
      refine sum_eq_zero fun i _ ↦ ?_
      have hqi : qShift (0 : Polynomial ℤ) i (∏ j : Fin (n + 1), X j) = 0 := by
        rw [map_prod]; exact prod_eq_zero (mem_univ i) (by simp)
      rw [hqi, mul_zero]
    · have hrn : r ≤ n := Nat.lt_succ_iff.mp hrlt
      set LHS := macdonaldClearedOp 0 t₀ (esymm (Fin (n + 1)) (Polynomial ℤ) r)
      set RHS := C (∑ m ∈ range (n + 1 - r), t₀ ^ m) *
        vandermondeProd (n + 1) (Polynomial ℤ) * esymm (Fin (n + 1)) (Polynomial ℤ) r
      suffices hP : toLastPoly (LHS - RHS) = 0 by
        exact sub_eq_zero.mp (toLastPoly_injective (hP.trans (map_zero _).symm))
      let L : Fin n → Polynomial (MvPolynomial (Fin n) (Polynomial ℤ)) := fun j ↦
        ∏ k : Fin n, (Polynomial.C (if k = j then C t₀ * X j else X k) - Polynomial.X)
      let V_poly : Polynomial (MvPolynomial (Fin n) (Polynomial ℤ)) :=
        ∏ k : Fin n, (Polynomial.C (X k : MvPolynomial (Fin n) (Polynomial ℤ)) - Polynomial.X)
      have hV_eq : toLastPoly (vandermondeProd (n + 1) (Polynomial ℤ)) =
          V_poly * Polynomial.C (vandermondeProd n (Polynomial ℤ)) := by
        rw [vandermondeProd_succ, map_mul, map_prod, toLastPoly_rename_castSucc]
        congr 1; exact prod_congr rfl fun k _ ↦ by
          rw [map_sub, toLastPoly_X_castSucc, toLastPoly_X_last]
      have hLHS_poly : toLastPoly LHS =
          (∑ j : Fin n, L j * Polynomial.C (clearedWeight t₀ j) *
            toLastPoly (qShift 0 j.castSucc (esymm (Fin (n + 1)) (Polynomial ℤ) r))) +
            Polynomial.C ((-1) ^ n * vandermondeProd n (Polynomial ℤ)) *
              (∏ k : Fin n, (Polynomial.C (C t₀) * Polynomial.X - Polynomial.C (X k))) *
              Polynomial.C (esymm (Fin n) (Polynomial ℤ) r) := by
        dsimp [LHS, L]
        rw [toLastPoly_macdonaldClearedOp_zero, qShift_zero_last_esymm, toLastPoly_rename_castSucc]
      have hev_sum : ∀ (a : MvPolynomial (Fin n) (Polynomial ℤ))
          (f : Fin n → Polynomial (MvPolynomial (Fin n) (Polynomial ℤ))),
          (∑ j : Fin n, f j).eval a = ∑ j : Fin n, (f j).eval a := fun a f ↦
        map_sum (Polynomial.evalRingHom a) f univ
      refine poly_eq_zero_of_coeff_and_eval _ ?_ ?_ ?_
      · intro m hm
        have hL_c := fun j : Fin n ↦ coeff_prod_C_sub_X (univ : Finset (Fin n)) (fun k : Fin n ↦
          if k = j then C t₀ * X j else (X k : MvPolynomial (Fin n) (Polynomial ℤ)))
        have hL_deg : ∀ j : Fin n, ∀ d, n < d → (L j).coeff d = 0 := fun j d hd ↦
          (hL_c j).1 d (by simpa using hd)
        have hL_top : ∀ j : Fin n, (L j).coeff n = (-1) ^ n := fun j ↦ by simpa using (hL_c j).2
        have hV_c := coeff_prod_C_sub_X (univ : Finset (Fin n))
          (fun k : Fin n ↦ (X k : MvPolynomial (Fin n) (Polynomial ℤ)))
        have hV_deg : ∀ d, n < d → V_poly.coeff d = 0 := fun d hd ↦ hV_c.1 d (by simpa using hd)
        have hV_top : V_poly.coeff n = (-1) ^ n := by simpa using hV_c.2
        have hP_last_deg : (Polynomial.C ((-1) ^ n * vandermondeProd n (Polynomial ℤ)) *
            (∏ k : Fin n, (Polynomial.C (C t₀) * Polynomial.X - Polynomial.C (X k))) *
            Polynomial.C (esymm (Fin n) (Polynomial ℤ) r)).coeff m = 0 := by
          rw [mul_right_comm, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
            coeff_prod_C_mul_X_sub_C (C t₀) univ (fun k : Fin n ↦ X k) m (by simpa using hm),
            mul_zero]
        have hsum_coeff : ∀ (f : Fin n →
            Polynomial (MvPolynomial (Fin n) (Polynomial ℤ))) (d : ℕ),
            (∑ j : Fin n, f j).coeff d = ∑ j : Fin n, (f j).coeff d := fun f d ↦ by
          rw [← Polynomial.lcoeff_apply, map_sum]; rfl
        rw [map_sub, Polynomial.coeff_sub, sub_eq_zero, hLHS_poly, Polynomial.coeff_add,
          hP_last_deg, add_zero, hsum_coeff]
        rcases r with _ | r'
        · simp only [esymm_zero, map_one, mul_one]
          have h1 : ∑ j : Fin n, (L j * Polynomial.C (clearedWeight t₀ j)).coeff m = 0 :=
            sum_eq_zero fun j _ ↦ by rw [mul_comm, Polynomial.coeff_C_mul, hL_deg j m hm, mul_zero]
          have h2 : (toLastPoly RHS).coeff m = 0 := by
            dsimp [RHS]
            rw [esymm_zero, mul_one, map_mul, toLastPoly_C, hV_eq, mul_comm V_poly, ← mul_assoc,
              ← Polynomial.C_mul, Polynomial.coeff_C_mul, hV_deg m hm, mul_zero]
          rw [h1, h2]
        · have hr'n : r' ≤ n := Nat.le_of_succ_le hrn
          have hq_succ : ∀ j : Fin n,
              toLastPoly (qShift 0 j.castSucc (esymm (Fin (n + 1)) (Polynomial ℤ) (r' + 1))) =
                Polynomial.C (qShift 0 j (esymm (Fin n) (Polynomial ℤ) (r' + 1))) +
                  Polynomial.X * Polynomial.C (qShift 0 j (esymm (Fin n) (Polynomial ℤ) r')) := by
            intro j
            rw [esymm_fin_succ_eq, map_add, map_mul, ← rename_qShift (Fin.castSucc_injective n),
              ← rename_qShift (Fin.castSucc_injective n),
              qShift_X_of_ne 0 (Fin.castSucc_lt_last j).ne', map_add, map_mul,
              toLastPoly_rename_castSucc, toLastPoly_rename_castSucc, toLastPoly_X_last]
          have hRHS_poly : toLastPoly RHS =
              V_poly * Polynomial.C (C (∑ k ∈ range (n - r'), t₀ ^ k) *
                vandermondeProd n (Polynomial ℤ)) *
                (Polynomial.C (esymm (Fin n) (Polynomial ℤ) (r' + 1)) +
                  Polynomial.X * Polynomial.C (esymm (Fin n) (Polynomial ℤ) r')) := by
            dsimp [RHS]
            rw [Nat.succ_sub_succ_eq_sub, map_mul, map_mul, toLastPoly_C, hV_eq, esymm_fin_succ_eq,
              map_add, map_mul, toLastPoly_rename_castSucc, toLastPoly_rename_castSucc,
              toLastPoly_X_last, Polynomial.C_mul]; ring
          simp_rw [hq_succ]; rw [hRHS_poly]
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
          · rw [sum_congr rfl fun j _ ↦
              (coeff_mul_linear_top_and_gt (hL_deg j) (hL_top j) (clearedWeight t₀ j) _ _).1,
              (coeff_mul_linear_top_and_gt hV_deg hV_top _ _ _).1, ← mul_sum]
            have hsumW : ∑ j : Fin n,
                clearedWeight t₀ j * qShift 0 j (esymm (Fin n) (Polynomial ℤ) r') =
                macdonaldClearedOp 0 t₀ (esymm (Fin n) (Polynomial ℤ) r') := by
              rw [macdonaldClearedOp_apply]; rfl
            rw [hsumW, ih hr'n]
          · rw [sum_eq_zero fun j _ ↦
                (coeff_mul_linear_top_and_gt (hL_deg j) (hL_top j) (clearedWeight t₀ j) _ _).2
                  m hm2,
              (coeff_mul_linear_top_and_gt hV_deg hV_top _ _ _).2 m hm2]
      · rw [map_sub, Polynomial.eval_sub, sub_eq_zero, hLHS_poly, Polynomial.eval_add, hev_sum]
        have hLeval0 : ∀ j : Fin n, (L j).eval 0 = C t₀ * ∏ k : Fin n, X k := fun j ↦ by
          dsimp [L]; rw [Polynomial.eval_prod]
          simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, sub_zero]
          rw [← mul_prod_erase univ _ (mem_univ j), ite_eq_left rfl, mul_assoc]
          congr 1
          rw [← mul_prod_erase univ (fun k : Fin n ↦ (X k : MvPolynomial (Fin n) (Polynomial ℤ)))
            (mem_univ j)]
          exact congrArg (X j * ·) (prod_congr rfl fun k hk ↦ ite_eq_right (ne_of_mem_erase hk))
        have hsum0 : ∑ j : Fin n, (L j * Polynomial.C (clearedWeight t₀ j) *
            toLastPoly (qShift 0 j.castSucc (esymm (Fin (n + 1)) (Polynomial ℤ) r))).eval 0 =
            C t₀ * (∏ k : Fin n, X k) *
              macdonaldClearedOp 0 t₀ (esymm (Fin n) (Polynomial ℤ) r) := by
          trans (∑ j : Fin n, C t₀ * (∏ k : Fin n, X k) *
            (clearedWeight t₀ j * qShift 0 j (esymm (Fin n) (Polynomial ℤ) r)))
          · refine sum_congr rfl fun j _ ↦ ?_
            rw [Polynomial.eval_mul, Polynomial.eval_mul, hLeval0 j, Polynomial.eval_C,
              (toLastPoly_qShift_zero_esymm_eval j).1, mul_assoc]
          · rw [← mul_sum, macdonaldClearedOp_apply]; rfl
        have hlast0 : (Polynomial.C ((-1) ^ n * vandermondeProd n (Polynomial ℤ)) *
            (∏ k : Fin n, (Polynomial.C (C t₀) * Polynomial.X - Polynomial.C (X k))) *
            Polynomial.C (esymm (Fin n) (Polynomial ℤ) r)).eval 0 =
            (∏ k : Fin n, X k) * vandermondeProd n (Polynomial ℤ) *
              esymm (Fin n) (Polynomial ℤ) r := by
          rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
            Polynomial.eval_prod]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, mul_zero, zero_sub]
          have hneg : ∏ k : Fin n, (-X k : MvPolynomial (Fin n) (Polynomial ℤ)) =
              (-1) ^ n * ∏ k : Fin n, X k := by
            trans (∏ k : Fin n, ((-1 : MvPolynomial (Fin n) (Polynomial ℤ)) * X k))
            · exact prod_congr rfl fun k _ ↦ by ring
            · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
          have h11 : (-1 : MvPolynomial (Fin n) (Polynomial ℤ)) * (-1) = 1 := by ring
          have h1 : (-1 : MvPolynomial (Fin n) (Polynomial ℤ)) ^ n * (-1) ^ n = 1 := by
            rw [← mul_pow, h11, one_pow]
          have hcomm : (-1 : MvPolynomial (Fin n) (Polynomial ℤ)) ^ n *
              vandermondeProd n (Polynomial ℤ) * ((-1) ^ n * ∏ k : Fin n, X k) *
              esymm (Fin n) (Polynomial ℤ) r =
              ((-1) ^ n * (-1) ^ n) * ((∏ k : Fin n, X k) * vandermondeProd n (Polynomial ℤ) *
                esymm (Fin n) (Polynomial ℤ) r) := by ring
          rw [hneg, hcomm, h1, one_mul]
        have he0 : (toLastPoly (esymm (Fin (n + 1)) (Polynomial ℤ) r)).eval 0 =
            esymm (Fin n) (Polynomial ℤ) r := by
          rcases r with _ | m; · simp
          rw [esymm_fin_succ_eq, map_add, map_mul, toLastPoly_rename_castSucc,
            toLastPoly_rename_castSucc, toLastPoly_X_last]; simp
        have hV0 : V_poly.eval 0 = ∏ k : Fin n, X k := by
          dsimp [V_poly]; rw [Polynomial.eval_prod]; simp
        have hrhs0 : (toLastPoly RHS).eval 0 =
            C (∑ m ∈ range (n + 1 - r), t₀ ^ m) *
              ((∏ k : Fin n, X k) * vandermondeProd n (Polynomial ℤ)) *
              esymm (Fin n) (Polynomial ℤ) r := by
          dsimp [RHS]
          rw [map_mul, map_mul, toLastPoly_C, hV_eq, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, hV0, he0]
        have hgeom : C (∑ m ∈ range (n + 1 - r), t₀ ^ m) =
            (C t₀ * C (∑ m ∈ range (n - r), t₀ ^ m) + 1 :
              MvPolynomial (Fin n) (Polynomial ℤ)) := by
          have hrange : n + 1 - r = (n - r) + 1 := by omega
          rw [hrange, sum_range_succ', pow_zero, map_add, map_one]; congr 1
          rw [← map_mul, Finset.mul_sum]
          exact congrArg C (sum_congr rfl fun m _ ↦ pow_succ' t₀ m)
        rw [hsum0, ih hrn, hlast0, hrhs0, hgeom]; ring
      · intro k₀
        rw [map_sub, Polynomial.eval_sub, sub_eq_zero]
        have hVX : V_poly.eval (X k₀) = 0 := by
          dsimp [V_poly]; rw [Polynomial.eval_prod]; exact prod_eq_zero (mem_univ k₀) (by simp)
        have hrhsX : (toLastPoly RHS).eval (X k₀) = 0 := by
          dsimp [RHS]; rw [map_mul, map_mul, hV_eq, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_mul, hVX, zero_mul, mul_zero, zero_mul]
        rw [hrhsX, hLHS_poly, Polynomial.eval_add, hev_sum, Finset.sum_eq_single k₀]
        · have hLk0 : (L k₀).eval (X k₀) =
              (C t₀ * X k₀ - X k₀) * (-1) ^ (n - 1) *
                ∏ k ∈ univ.erase k₀, (X k₀ - X k) := by
            dsimp [L]; rw [Polynomial.eval_prod, ← mul_prod_erase univ _ (mem_univ k₀)]
            simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, ite_true]
            have hrest : (∏ x ∈ univ.erase k₀,
                ((if x = k₀ then C t₀ * X k₀ else X x) - X k₀ :
                  MvPolynomial (Fin n) (Polynomial ℤ))) =
                (-1) ^ (n - 1) * ∏ k ∈ univ.erase k₀, (X k₀ - X k) := by
              have hcard_erase : (univ.erase k₀ : Finset (Fin n)).card = n - 1 := by
                rw [card_erase_of_mem (mem_univ k₀), card_univ, Fintype.card_fin]
              trans (∏ x ∈ univ.erase k₀,
                ((-1 : MvPolynomial (Fin n) (Polynomial ℤ)) * (X k₀ - X x)))
              · exact prod_congr rfl fun x hx ↦ by rw [ite_eq_right (ne_of_mem_erase hx)]; ring
              · rw [prod_mul_distrib, prod_const, hcard_erase]
            rw [hrest, mul_assoc]
          have hvan_k0 := (vandermondeProd_eq_mul_erase (R := Polynomial ℤ) k₀).symm
          have hfull_t :=
            mul_prod_erase univ (fun u : Fin n ↦ C t₀ * X k₀ - X u) (mem_univ k₀)
          have hsign_cancel :
              (-1 : MvPolynomial (Fin n) (Polynomial ℤ)) ^ (n - 1) + (-1) ^ n = 0 := by
            have hpow : (-1 : MvPolynomial (Fin n) (Polynomial ℤ)) ^ n =
                (-1) ^ (n - 1) * (-1) := by
              rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt k₀.isLt)]
            rw [hpow]; ring
          rw [Polynomial.eval_mul, Polynomial.eval_mul, hLk0, Polynomial.eval_C,
            (toLastPoly_qShift_zero_esymm_eval k₀).2, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_prod]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          dsimp [clearedWeight]
          set M₀ := ∏ k : Fin n, ∏ l ∈ (Ioi k).filter (fun l ↦ k ≠ k₀ ∧ l ≠ k₀),
            (X k - X l : MvPolynomial (Fin n) (Polynomial ℤ))
          set E₀ := ∏ u ∈ univ.erase k₀, (C t₀ * X k₀ - X u)
          have hrearr : (C t₀ * X k₀ - X k₀) * (-1) ^ (n - 1) *
              (∏ k ∈ univ.erase k₀, (X k₀ - X k)) * ((-1) ^ (k₀ : ℕ) * M₀ * E₀) =
              (-1) ^ (n - 1) * ((-1) ^ (k₀ : ℕ) * M₀ * ∏ k ∈ univ.erase k₀, (X k₀ - X k)) *
                ((C t₀ * X k₀ - X k₀) * E₀) := by ring
          rw [hrearr, hvan_k0, hfull_t]
          have hadd : (-1) ^ (n - 1) * vandermondeProd n (Polynomial ℤ) *
                (∏ k : Fin n, (C t₀ * X k₀ - X k)) * esymm (Fin n) (Polynomial ℤ) r +
              (-1) ^ n * vandermondeProd n (Polynomial ℤ) *
                (∏ k : Fin n, (C t₀ * X k₀ - X k)) * esymm (Fin n) (Polynomial ℤ) r =
              ((-1) ^ (n - 1) + (-1) ^ n) * (vandermondeProd n (Polynomial ℤ) *
                (∏ k : Fin n, (C t₀ * X k₀ - X k)) * esymm (Fin n) (Polynomial ℤ) r) := by ring
          rw [hadd, hsign_cancel, zero_mul]
        · intro j _ hjk0
          have hLj0 : (L j).eval (X k₀) = 0 := by
            dsimp [L]; rw [Polynomial.eval_prod]
            exact prod_eq_zero (mem_univ k₀) (by simp [hjk0.symm])
          rw [Polynomial.eval_mul, Polynomial.eval_mul, hLj0, zero_mul, zero_mul]
        · exact fun h ↦ absurd (mem_univ k₀) h

/-- **Master elementary-erasure identity.** At $q = 0$, the coordinate shift $T_{0, i}$ erases
$X_i$ ($X_i \mapsto 0$), and for every $r \le N$ over an arbitrary commutative ring $R$,
$\widetilde{D}_N^1(0, t)(e_r) = \left(\sum_{m=0}^{N - r - 1} t^m\right) \Delta_N(X)\, e_r$. -/
theorem macdonaldClearedOp_zero_esymm {N r : ℕ} {R : Type*} [CommRing R] (hr : r ≤ N) (t : R) :
    macdonaldClearedOp 0 t (MvPolynomial.esymm (Fin N) R r) =
      MvPolynomial.C (∑ m ∈ Finset.range (N - r), t ^ m) * vandermondeProd N R *
        MvPolynomial.esymm (Fin N) R r := by
  let φ : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) t
  have hX : φ Polynomial.X = t := by simp [φ]
  have huniv := congrArg (MvPolynomial.map φ) (macdonaldClearedOp_zero_esymm_polyInt N hr)
  simpa only [map_macdonaldClearedOp, map_esymm, map_vandermondeProd, map_mul, map_C,
    map_zero, map_sum, map_pow, hX] using huniv

/-- **Specialization at $q = 1$.** Setting $q = 1$ fixes every polynomial under coordinate shift
and multiplies by the Vandermonde-cleared constant-term sum
$\widetilde{D}_N^1(1, t)(f) = \left(\sum_{j=0}^{N-1} t^{N - 1 - j}\right) \Delta_N(X)\, f$. -/
theorem macdonaldClearedOp_one_left {N : ℕ} {R : Type*} [CommRing R]
    (t : R) (f : MvPolynomial (Fin N) R) :
    macdonaldClearedOp 1 t f =
      MvPolynomial.C (∑ j : Fin N, t ^ (N - 1 - (j : ℕ))) * vandermondeProd N R * f := by
  have hfactor : macdonaldClearedOp 1 t f =
      macdonaldClearedOp 0 t (esymm (Fin N) R 0) * f := by
    rw [macdonaldClearedOp_apply, macdonaldClearedOp_apply, esymm_zero, sum_mul]
    exact sum_congr rfl fun i _ ↦ by rw [qShift_one_left, map_one, mul_one]
  have hsum : ∑ m ∈ range N, t ^ m = ∑ j : Fin N, t ^ (N - 1 - (j : ℕ)) := by
    calc ∑ m ∈ range N, t ^ m
        = ∑ j : Fin N, t ^ (j : ℕ) := (Fin.sum_univ_eq_sum_range (fun m ↦ t ^ m) N).symm
      _ = ∑ j : Fin N, t ^ (Fin.rev j : ℕ) :=
          (Equiv.sum_comp Fin.revPerm (fun j : Fin N ↦ t ^ (j : ℕ))).symm
      _ = ∑ j : Fin N, t ^ (N - 1 - (j : ℕ)) :=
          sum_congr rfl fun j _ ↦ by rw [Fin.val_rev]; congr 1; omega
  rw [hfactor, macdonaldClearedOp_zero_esymm (Nat.zero_le N) t, Nat.sub_zero, esymm_zero,
    mul_one, hsum]

end ErasureAndLimits

end TauCeti

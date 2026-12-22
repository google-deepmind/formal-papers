module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.NicholsCoproduct
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AdjointReflection

/-!
# Quantum Leibniz Rules, Nilpotency, Finiteness Truncation, and Inverse Twists

This file develops the basic truncation and twist infrastructure on `NicholsAlgebra q`:

1. **Twist commutations & counit identity**: `nicholsSkewDeriv_rowTwist`,
   `nicholsSkewDeriv_colTwist`, twist commutativity, and
   `counit_nicholsSkewDeriv_eq_rightSkewDeriv`.
2. **$q$-Leibniz rules & $q$-binomial expansion**: `iterate_nicholsSkewDeriv_mul`,
   `r3_iter_nrsd_mul`, `iterate_nicholsRightSkewDeriv_ι_pow_self`, and
   `add_pow_of_qComm`.
3. **Field truncation consequences**: nilpotency of `(nicholsSkewDeriv q i)^[N]` and
   `(r3Nrsd q i)^[N]`, `ι_pow_eq_zero_of_quantumTruncOrder`,
   `quantumTruncOrder_ne_top_of_finite`, `isAdmissibleAt_of_finite`, and
   `rootStringLen_lt_quantumTruncOrder`.
4. **Inverse twists**: `nicholsInvRowTwist` and `nicholsInvColTwist` for unit braiding matrices
   `q : Matrix I I Kˣ`, together with their skew-derivation and twist commutation laws.
-/

@[expose] public section

namespace NicholsAlgebra

open QAnalogue

section SkewDerivComm

variable {I R : Type*} [CommRing R]

theorem nicholsSkewDeriv_rowTwist (q : Matrix I I R) (k i : I) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q k (nicholsRowTwist q i x) =
      q i k • nicholsRowTwist q i (nicholsSkewDeriv q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsRowTwist_mk, nicholsSkewDeriv_mk, skewDeriv_rowTwist, map_smul,
    ← nicholsRowTwist_mk, ← nicholsSkewDeriv_mk]

theorem nicholsSkewDeriv_colTwist (q : Matrix I I R) (k i : I) (x : NicholsAlgebra q) :
    nicholsSkewDeriv q k (nicholsColTwist q i x) =
      q k i • nicholsColTwist q i (nicholsSkewDeriv q k x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsColTwist_mk, nicholsSkewDeriv_mk, skewDeriv_colTwist, map_smul,
    ← nicholsColTwist_mk, ← nicholsSkewDeriv_mk]

theorem nicholsRowTwist_comm (q : Matrix I I R) (i j : I) (x : NicholsAlgebra q) :
    nicholsRowTwist q i (nicholsRowTwist q j x) =
      nicholsRowTwist q j (nicholsRowTwist q i x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul, mul_comm]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem nicholsColTwist_comm (q : Matrix I I R) (i j : I) (x : NicholsAlgebra q) :
    nicholsColTwist q i (nicholsColTwist q j x) =
      nicholsColTwist q j (nicholsColTwist q i x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul, mul_comm]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem nicholsRowTwist_colTwist_comm (q : Matrix I I R) (i j : I) (x : NicholsAlgebra q) :
    nicholsRowTwist q i (nicholsColTwist q j x) =
      nicholsColTwist q j (nicholsRowTwist q i x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul, mul_comm]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem counit_nicholsSkewDeriv_eq_rightSkewDeriv (q : Matrix I I R) (i : I)
    (x : NicholsAlgebra q) :
    counit q (nicholsSkewDeriv q i x) = counit q (r3Nrsd q i x) := by
  rcases mk_surjective q x with ⟨u, rfl⟩
  rw [nicholsSkewDeriv_mk, r3_nrsd_mk, counit_mk, counit_mk]
  refine LinearMap.congr_fun
    (f := FreeAlgebra.algebraMapInv.toLinearMap.comp (skewDeriv q i))
    (g := FreeAlgebra.algebraMapInv.toLinearMap.comp (r3Rsd q i))
    ((FreeAlgebra.basisFreeMonoid R I).ext fun w ↦ ?_) u
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  rcases hwl : w.toList with _ | ⟨a, l⟩
  · have hw1 : w = 1 := by rw [← FreeMonoid.ofList_toList w, hwl]; rfl
    subst hw1
    rw [TauCeti.basisFreeMonoid_apply]
    simp [FreeMonoid.toList_one]
  · cases l with
    | nil =>
      have hwa : w = FreeMonoid.of a := by rw [← FreeMonoid.ofList_toList w, hwl]; rfl
      subst hwa
      rw [TauCeti.basisFreeMonoid_apply, FreeMonoid.toList_of]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      by_cases hai : a = i
      · subst hai; simp
      · rw [skewDeriv_ι_of_ne q hai, r3_rsd_ι_of_ne q hai]
    | cons b l' =>
      have hw : FreeAlgebra.basisFreeMonoid R I w =
          FreeAlgebra.ι R a * (FreeAlgebra.ι R b * (l'.map (FreeAlgebra.ι R)).prod) := by
        rw [TauCeti.basisFreeMonoid_apply, hwl]
        simp [List.prod_cons]
      have hdeg : ∀ (v : FreeAlgebra R I), FreeAlgebra.algebraMapInv (FreeAlgebra.ι R a * v) = 0 :=
        fun v ↦ by simp [map_mul, FreeAlgebra.algebraMapInv]
      rw [hw, skewDeriv_mul, r3_rsd_mul]
      have h1 : FreeAlgebra.algebraMapInv
          (skewDeriv q i (FreeAlgebra.ι R a) *
            (FreeAlgebra.ι R b * (l'.map (FreeAlgebra.ι R)).prod)) = 0 := by
        rw [map_mul, map_mul, show FreeAlgebra.algebraMapInv (FreeAlgebra.ι R b) = 0 by
          simp [FreeAlgebra.algebraMapInv], zero_mul, mul_zero]
      have h2 : FreeAlgebra.algebraMapInv
          (colTwist q i (FreeAlgebra.ι R a) *
            skewDeriv q i (FreeAlgebra.ι R b * (l'.map (FreeAlgebra.ι R)).prod)) = 0 := by
        rw [colTwist_ι, Algebra.smul_mul_assoc, map_smul, hdeg, smul_zero]
      have h3 : FreeAlgebra.algebraMapInv
          (FreeAlgebra.ι R a *
            r3Rsd q i (FreeAlgebra.ι R b * (l'.map (FreeAlgebra.ι R)).prod)) = 0 :=
        hdeg _
      have h4 : FreeAlgebra.algebraMapInv
          (r3Rsd q i (FreeAlgebra.ι R a) *
            rowTwist q i (FreeAlgebra.ι R b * (l'.map (FreeAlgebra.ι R)).prod)) = 0 := by
        have hb0 : FreeAlgebra.algebraMapInv (FreeAlgebra.ι R b) = 0 := by
          simp [FreeAlgebra.algebraMapInv]
        rw [map_mul, map_mul, map_mul, rowTwist_ι, map_smul, hb0, smul_zero, zero_mul, mul_zero]
      rw [map_add, map_add, h1, h2, h3, h4]

end SkewDerivComm

section QLeibniz

variable {I R : Type*} [CommRing R]

private theorem iterate_map_smul {S M : Type*} [SMul S M] {f : M → M}
    (hf : ∀ (c : S) (x : M), f (c • x) = c • f x) (n : ℕ) (c : S) (x : M) :
    f^[n] (c • x) = c • f^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply']

private theorem iterate_map_zero {M : Type*} [Zero M] {f : M → M} (hf : f 0 = 0) (n : ℕ) :
    f^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hf]

private theorem iterate_map_add {M : Type*} [Add M] {f : M → M}
    (hf : ∀ x y, f (x + y) = f x + f y) (n : ℕ) (x y : M) :
    f^[n] (x + y) = f^[n] x + f^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

private theorem qPascal_sum_step {A : Type*} [Ring A] [Algebra R A]
    (v : R) (n : ℕ) (f : ℕ → A) :
    (∑ k ∈ Finset.range (n + 1), (qBinom v n k * v ^ k) • f k) +
      (∑ k ∈ Finset.range (n + 1), qBinom v n k • f (k + 1)) =
      ∑ k ∈ Finset.range (n + 2), qBinom v (n + 1) k • f k := by
  have hS1 : ∑ k ∈ Finset.range (n + 1), (qBinom v n k * v ^ k) • f k =
      f 0 + ∑ k ∈ Finset.range n, (qBinom v n (k + 1) * v ^ (k + 1)) • f (k + 1) := by
    rw [Finset.sum_range_succ']
    simp only [qBinom_zero_right, pow_zero, mul_one, one_smul, add_comm]
  have hS2 : ∑ k ∈ Finset.range (n + 1), qBinom v n k • f (k + 1) =
      (∑ k ∈ Finset.range n, qBinom v n k • f (k + 1)) + f (n + 1) := by
    rw [Finset.sum_range_succ, qBinom_self, one_smul]
  have hR : ∑ k ∈ Finset.range (n + 2), qBinom v (n + 1) k • f k =
      f 0 + (∑ k ∈ Finset.range n, qBinom v (n + 1) (k + 1) • f (k + 1)) + f (n + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [qBinom_zero_right, qBinom_self, one_smul]
    abel
  rw [hS1, hS2, hR]
  have hmid : (∑ k ∈ Finset.range n, (qBinom v n (k + 1) * v ^ (k + 1)) • f (k + 1)) +
      (∑ k ∈ Finset.range n, qBinom v n k • f (k + 1)) =
      ∑ k ∈ Finset.range n, qBinom v (n + 1) (k + 1) • f (k + 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← add_smul, qBinom_succ_succ, mul_comm (v ^ (k + 1))]
  rw [← hmid]
  abel

theorem iterate_colTwist_skewDeriv (q : Matrix I I R) (i : I) (n : ℕ) (x : NicholsAlgebra q) :
    (nicholsSkewDeriv q i) ((nicholsColTwist q i)^[n] x) =
      q i i ^ n • (nicholsColTwist q i)^[n] (nicholsSkewDeriv q i x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', nicholsSkewDeriv_colTwist, ih, map_smul, smul_smul,
      pow_succ', Function.iterate_succ_apply']

theorem iterate_rowTwist_rightSkewDeriv (q : Matrix I I R) (i : I) (n : ℕ) (x : NicholsAlgebra q) :
    (r3Nrsd q i) ((nicholsRowTwist q i)^[n] x) =
      q i i ^ n • (nicholsRowTwist q i)^[n] (r3Nrsd q i x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', r3_nrsd_rowTwist, ih, map_smul, smul_smul,
      pow_succ', Function.iterate_succ_apply']

/-- Left $q$-Leibniz rule for iterated left skew-derivations on `NicholsAlgebra q`. -/
theorem iterate_nicholsSkewDeriv_mul (q : Matrix I I R) (i : I) (n : ℕ)
    (x y : NicholsAlgebra q) :
    (nicholsSkewDeriv q i)^[n] (x * y) =
      ∑ k ∈ Finset.range (n + 1), qBinom (q i i) n k •
        ((nicholsColTwist q i)^[k] ((nicholsSkewDeriv q i)^[n - k] x) *
          (nicholsSkewDeriv q i)^[k] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    let f : ℕ → NicholsAlgebra q := fun k ↦
      (nicholsColTwist q i)^[k] ((nicholsSkewDeriv q i)^[n + 1 - k] x) *
        (nicholsSkewDeriv q i)^[k] y
    have hstep : ∀ k ∈ Finset.range (n + 1),
        nicholsSkewDeriv q i (qBinom (q i i) n k •
          ((nicholsColTwist q i)^[k] ((nicholsSkewDeriv q i)^[n - k] x) *
            (nicholsSkewDeriv q i)^[k] y)) =
        (qBinom (q i i) n k * q i i ^ k) • f k +
        qBinom (q i i) n k • f (k + 1) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [map_smul, nicholsSkewDeriv_mul, iterate_colTwist_skewDeriv, Algebra.smul_mul_assoc,
        smul_add, smul_smul, ← Function.iterate_succ_apply' (nicholsSkewDeriv q i) (n - k),
        show (n - k).succ = n + 1 - k by omega,
        ← Function.iterate_succ_apply' (nicholsColTwist q i) k,
        ← Function.iterate_succ_apply' (nicholsSkewDeriv q i) k,
        Nat.succ_sub_succ_eq_sub]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    exact qPascal_sum_step (q i i) n f

/-- Right $q$-Leibniz rule for iterated right skew-derivations on `NicholsAlgebra q`. -/
theorem r3_iter_nrsd_mul (q : Matrix I I R) (i : I) (n : ℕ)
    (x y : NicholsAlgebra q) :
    (r3Nrsd q i)^[n] (x * y) =
      ∑ k ∈ Finset.range (n + 1), qBinom (q i i) n k •
        ((r3Nrsd q i)^[k] x *
          (nicholsRowTwist q i)^[k] ((r3Nrsd q i)^[n - k] y)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    let f : ℕ → NicholsAlgebra q := fun k ↦
      (r3Nrsd q i)^[k] x *
        (nicholsRowTwist q i)^[k] ((r3Nrsd q i)^[n + 1 - k] y)
    have hstep : ∀ k ∈ Finset.range (n + 1),
        r3Nrsd q i (qBinom (q i i) n k •
          ((r3Nrsd q i)^[k] x *
            (nicholsRowTwist q i)^[k] ((r3Nrsd q i)^[n - k] y))) =
        (qBinom (q i i) n k * q i i ^ k) • f k +
        qBinom (q i i) n k • f (k + 1) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [map_smul, r3_nrsd_mul, iterate_rowTwist_rightSkewDeriv,
        Algebra.mul_smul_comm, smul_add, smul_smul,
        ← Function.iterate_succ_apply' (r3Nrsd q i) (n - k),
        show (n - k).succ = n + 1 - k by omega,
        ← Function.iterate_succ_apply' (nicholsRowTwist q i) k,
        ← Function.iterate_succ_apply' (r3Nrsd q i) k,
        Nat.succ_sub_succ_eq_sub]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    exact qPascal_sum_step (q i i) n f

theorem iterate_nicholsRightSkewDeriv_ι_pow_self (q : Matrix I I R) (i : I) (m : ℕ) :
    (r3Nrsd q i)^[m] (ι q i ^ m) = qFactorial (q i i) m • 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, r3_nrsd_ι_pow_self_succ,
      iterate_map_smul (fun c x ↦ map_smul (r3Nrsd q i) c x), ih, smul_smul,
      qFactorial_succ, mul_comm]

theorem iterate_nicholsRightSkewDeriv_ι_pow_of_lt (q : Matrix I I R) (i : I) {m k : ℕ}
    (h : m < k) : (r3Nrsd q i)^[k] (ι q i ^ m) = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show m + d + 1 = (d + 1) + m by omega, Function.iterate_add_apply,
    iterate_nicholsRightSkewDeriv_ι_pow_self, Function.iterate_succ_apply,
    map_smul, r3_nrsd_one, smul_zero, iterate_map_zero (map_zero _)]

/-- Noncommutative $q$-binomial expansion: if `x * y = v • (y * x)` in an `R`-algebra `A`, then
`(x + y)^n = ∑_{k=0}^n qBinom v n k • (y^k * x^(n - k))`. -/
theorem add_pow_of_qComm {A : Type*} [Ring A] [Algebra R A] {v : R} {x y : A}
    (hxy : x * y = v • (y * x)) (n : ℕ) :
    (x + y) ^ n = ∑ k ∈ Finset.range (n + 1), qBinom v n k • (y ^ k * x ^ (n - k)) := by
  have hxy_pow : ∀ k : ℕ, x * y ^ k = v ^ k • (y ^ k * x) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mul_assoc, hxy, Algebra.smul_mul_assoc, mul_assoc, ih,
        Algebra.mul_smul_comm, smul_smul, pow_succ', ← mul_assoc]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    let f : ℕ → A := fun k ↦ y ^ k * x ^ (n + 1 - k)
    have hL : ∀ k ∈ Finset.range (n + 1),
        x * (qBinom v n k • (y ^ k * x ^ (n - k))) = (qBinom v n k * v ^ k) • f k := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [f]
      rw [Algebra.mul_smul_comm, ← mul_assoc, hxy_pow, Algebra.smul_mul_assoc, smul_smul,
        mul_assoc, ← pow_succ', show n - k + 1 = n + 1 - k by omega]
    have hR : ∀ k ∈ Finset.range (n + 1),
        y * (qBinom v n k • (y ^ k * x ^ (n - k))) = qBinom v n k • f (k + 1) := by
      intro k _
      dsimp only [f]
      rw [Algebra.mul_smul_comm, ← mul_assoc, ← pow_succ', Nat.succ_sub_succ_eq_sub]
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    exact qPascal_sum_step v n f

end QLeibniz

section FieldTruncation

variable {I K : Type*} [Field K]

theorem r3_qBinom_eq_zero_trunc {v : K} {N k : ℕ}
    (hN : quantumTruncOrder v = (N : ℕ∞)) (hk0 : 0 < k) (hkN : k < N) :
    qBinom v N k = 0 := by
  have hfac := qBinom_mul_qFactorial_mul_qFactorial v (Nat.le_of_lt hkN)
  have hN0 : qFactorial v N = 0 :=
    (qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe hN N).mpr le_rfl
  have hk_ne : qFactorial v k ≠ 0 :=
    qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN hkN
  have hnk_ne : qFactorial v (N - k) ≠ 0 :=
    qFactorial_ne_zero_of_lt_of_quantumTruncOrder_eq_coe hN (by omega)
  rw [hN0] at hfac
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hnk_ne)).resolve_right hk_ne

theorem iterate_nicholsSkewDeriv_eq_zero_of_quantumTruncOrder (q : Matrix I I K) (i : I)
    {N : ℕ} (hN : quantumTruncOrder (q i i) = (N : ℕ∞)) (x : NicholsAlgebra q) :
    (nicholsSkewDeriv q i)^[N] x = 0 := by
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  rcases mk_surjective q x with ⟨u, rfl⟩
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    have h1 : N = (N - 1) + 1 := by omega
    rw [h1, Function.iterate_succ_apply, AlgHom.commutes, nicholsSkewDeriv_algebraMap,
      iterate_map_zero (map_zero _)]
  | grade1 a =>
    have h2 : N = (N - 2) + 2 := by omega
    rw [h2, Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one, mk_ι]
    by_cases hai : a = i
    · subst hai
      rw [nicholsSkewDeriv_ι_self, show (1 : NicholsAlgebra q) = algebraMap K _ 1 by simp,
        nicholsSkewDeriv_algebraMap, iterate_map_zero (map_zero _)]
    · rw [nicholsSkewDeriv_ι_of_ne q hai, map_zero, iterate_map_zero (map_zero _)]
  | mul u v ihu ihv =>
    rw [map_mul, iterate_nicholsSkewDeriv_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp [ihu]
    · by_cases hkeq : k = N
      · subst hkeq; simp [ihv]
      · rw [r3_qBinom_eq_zero_trunc hN (by omega) (by omega), zero_smul]
  | add u v ihu ihv =>
    rw [map_add, iterate_map_add (fun a b ↦ map_add (nicholsSkewDeriv q i) a b), ihu, ihv, add_zero]

theorem iterate_nicholsRightSkewDeriv_eq_zero_of_quantumTruncOrder (q : Matrix I I K) (i : I)
    {N : ℕ} (hN : quantumTruncOrder (q i i) = (N : ℕ∞)) (x : NicholsAlgebra q) :
    (r3Nrsd q i)^[N] x = 0 := by
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  rcases mk_surjective q x with ⟨u, rfl⟩
  induction u using FreeAlgebra.induction with
  | grade0 r =>
    have h1 : N = (N - 1) + 1 := by omega
    rw [h1, Function.iterate_succ_apply, AlgHom.commutes, r3_nrsd_algebraMap,
      iterate_map_zero (map_zero _)]
  | grade1 a =>
    have h2 : N = (N - 2) + 2 := by omega
    rw [h2, Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one, mk_ι]
    by_cases hai : a = i
    · subst hai
      rw [r3_nrsd_ι_self, r3_nrsd_one, iterate_map_zero (map_zero _)]
    · rw [r3_nrsd_ι_of_ne q hai, map_zero, iterate_map_zero (map_zero _)]
  | mul u v ihu ihv =>
    rw [map_mul, r3_iter_nrsd_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hk0 : k = 0
    · subst hk0; simp [ihv]
    · by_cases hkeq : k = N
      · subst hkeq; simp [ihu]
      · rw [r3_qBinom_eq_zero_trunc hN (by omega) (by omega), zero_smul]
  | add u v ihu ihv =>
    rw [map_add, iterate_map_add (fun a b ↦ map_add (r3Nrsd q i) a b), ihu, ihv,
      add_zero]

theorem ι_pow_eq_zero_of_quantumTruncOrder (q : Matrix I I K) (i : I)
    {N : ℕ} (hN : quantumTruncOrder (q i i) = (N : ℕ∞)) :
    ι q i ^ N = 0 := by
  let emb : Fin 1 → I := fun _ ↦ i
  have hemb : Function.Injective emb := fun a b _ ↦ Subsingleton.elim a b
  let q1 : Matrix (Fin 1) (Fin 1) K := q.submatrix emb emb
  have hN1 : quantumTruncOrder (q1 default default) = (N : ℕ∞) := hN
  have hbot : nicholsHomogeneousSubmodule q1 N = ⊥ :=
    nicholsHomogeneousSubmodule_eq_bot_of_le hN1 le_rfl
  have hpow_hom : (FreeAlgebra.ι K (default : Fin 1)) ^ N ∈
      FreeAlgebra.homogeneousSubmodule K (Fin 1) N :=
    mem_homogeneousSubmodule_unique_iff.mpr ⟨1, by simp⟩
  have hmem : ι q1 (default : Fin 1) ^ N ∈ nicholsHomogeneousSubmodule q1 N := by
    rw [ι_def, ← map_pow]
    exact mk_mem_nicholsHomogeneousSubmodule q1 hpow_hom
  have h0 : ι q1 (default : Fin 1) ^ N = 0 := by
    rw [hbot] at hmem; exact (Submodule.mem_bot K).mp hmem
  have hmap := congrArg (nicholsSubmatrixHom q hemb) h0
  have hι : nicholsSubmatrixHom q hemb (ι q1 (default : Fin 1)) = ι q i := by
    rw [ι_def]
    change mk q (freeSubmatrixHom K emb (FreeAlgebra.ι K default)) = ι q i
    rw [freeSubmatrixHom_ι, mk_ι]
  rw [map_pow, hι, map_zero] at hmap
  exact hmap

theorem quantumTruncOrder_ne_top_of_finite (q : Matrix I I K) (i : I)
    (hfin : Module.Finite K (NicholsAlgebra q)) :
    quantumTruncOrder (q i i) ≠ ⊤ := by
  let emb : Fin 1 → I := fun _ ↦ i
  have hemb : Function.Injective emb := fun a b _ ↦ Subsingleton.elim a b
  have hfin1 : Module.Finite K (NicholsAlgebra (q.submatrix emb emb)) :=
    finite_nicholsAlgebra_submatrix q hemb hfin
  exact (finite_nicholsAlgebra_unique_iff_ne_top (q := q.submatrix emb emb)).mp hfin1

theorem nicholsRootVector_mem_nicholsMultiDegSubmodule (q : Matrix I I K)
    (i j : I) (m : ℕ) :
    nicholsRootVector q i j m ∈
      nicholsMultiDegSubmodule q (m • Finsupp.single i 1 + Finsupp.single j 1) := by
  induction m with
  | zero => simpa using ι_mem_nicholsMultiDegSubmodule q j
  | succ m ih =>
    rw [nicholsRootVector_succ, nicholsBraidedAdjoint_apply]
    have hdeg : (m + 1) • Finsupp.single i 1 + Finsupp.single j 1 =
        Finsupp.single i 1 + (m • Finsupp.single i 1 + Finsupp.single j 1) := by
      rw [add_smul, one_smul]; abel
    have hdeg' : (m + 1) • Finsupp.single i 1 + Finsupp.single j 1 =
        (m • Finsupp.single i 1 + Finsupp.single j 1) + Finsupp.single i 1 := by
      rw [add_smul, one_smul]; abel
    have h1 : ι q i * nicholsRootVector q i j m ∈
        nicholsMultiDegSubmodule q ((m + 1) • Finsupp.single i 1 + Finsupp.single j 1) := by
      rw [hdeg]
      exact nicholsMultiDegSubmodule_mul q (ι_mem_nicholsMultiDegSubmodule q i) ih
    have h2 : nicholsRowTwist q i (nicholsRootVector q i j m) * ι q i ∈
        nicholsMultiDegSubmodule q ((m + 1) • Finsupp.single i 1 + Finsupp.single j 1) := by
      rw [hdeg', nicholsRowTwist_nicholsRootVector, Algebra.smul_mul_assoc]
      exact Submodule.smul_mem _ _
        (nicholsMultiDegSubmodule_mul q ih (ι_mem_nicholsMultiDegSubmodule q i))
    exact Submodule.sub_mem _ h1 h2

theorem isAdmissibleAt_of_finite (q : Matrix I I K) (i j : I)
    (hfin : Module.Finite K (NicholsAlgebra q)) : IsAdmissibleAt q i j := by
  classical
  by_cases hij : i = j
  · subst hij; exact isAdmissibleAt_self q i
  · by_contra hadm
    have hne : ∀ m : ℕ, nicholsRootVector q i j m ≠ 0 := by
      intro m hm
      rw [← mk_rootVector, mk_eq_zero_iff] at hm
      cases m with
      | zero => exact (linearIndependent_ι q).ne_zero j (mk_eq_zero_iff.mpr hm)
      | succ m =>
        have hsp : serreProd q i j m = 0 :=
          (rootVector_succ_mem_nicholsRadical_iff q hij m).mp hm
        rw [serreProd_def, Finset.prod_eq_zero_iff] at hsp
        rcases hsp with ⟨s, _, hs⟩
        exact hadm ((isAdmissibleAt_of_ne_iff hij).mpr ⟨s, hs⟩)
    let deg : ℕ → I →₀ ℕ := fun m ↦ m • Finsupp.single i 1 + Finsupp.single j 1
    have hdeg_inj : Function.Injective deg := by
      intro m₁ m₂ h
      have hi := congrArg (fun f : I →₀ ℕ ↦ f i) h
      simp only [deg, add_apply, smul_apply, smul_eq_mul,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij, mul_one, add_zero] at hi
      exact hi
    have hsup : Set.range deg ⊆ nicholsSupport q := by
      rintro _ ⟨m, rfl⟩
      exact (mem_nicholsSupport_iff q (deg m)).mpr
        ⟨nicholsRootVector q i j m, nicholsRootVector_mem_nicholsMultiDegSubmodule q i j m, hne m⟩
    have hinf : (Set.range deg).Infinite := Set.infinite_range_of_injective hdeg_inj
    exact hinf ((nicholsSupport_finite q hfin).subset hsup)

theorem rootStringLen_lt_quantumTruncOrder (q : Matrix I I K) (i j : I)
    {N : ℕ} (hN : quantumTruncOrder (q i i) = (N : ℕ∞)) :
    rootStringLen q i j < N := by
  have hN2 : 2 ≤ N := two_le_of_quantumTruncOrder_eq_coe hN
  have hsf : serreFactor q i j (N - 1) = 0 := by
    rw [serreFactor_def, show N - 1 + 1 = N by omega,
      qInt_eq_zero_of_quantumTruncOrder_eq_coe hN, zero_mul]
  have hle : rootStringLen q i j ≤ N - 1 := by
    by_contra hgt
    exact serreFactor_ne_zero_of_lt_rootStringLen (by omega) hsf
  omega

end FieldTruncation

section InverseTwists

variable {I K : Type*} [Field K]

/-- Inverse row twist `ι a ↦ (q i a)⁻¹ • ι a` on `FreeAlgebra K I`. -/
noncomputable def invRowTwist (q : Matrix I I Kˣ) (i : I) :
    FreeAlgebra K I →ₐ[K] FreeAlgebra K I :=
  FreeAlgebra.lift K fun a ↦ ((q i a)⁻¹ : Kˣ).val • FreeAlgebra.ι K a

@[simp] theorem invRowTwist_ι (q : Matrix I I Kˣ) (i a : I) :
    invRowTwist q i (FreeAlgebra.ι K a) = ((q i a)⁻¹ : Kˣ).val • FreeAlgebra.ι K a :=
  FreeAlgebra.lift_ι_apply _ a

/-- Inverse column twist `ι a ↦ (q a k)⁻¹ • ι a` on `FreeAlgebra K I`. -/
noncomputable def invColTwist (q : Matrix I I Kˣ) (k : I) :
    FreeAlgebra K I →ₐ[K] FreeAlgebra K I :=
  FreeAlgebra.lift K fun a ↦ ((q a k)⁻¹ : Kˣ).val • FreeAlgebra.ι K a

@[simp] theorem invColTwist_ι (q : Matrix I I Kˣ) (k a : I) :
    invColTwist q k (FreeAlgebra.ι K a) = ((q a k)⁻¹ : Kˣ).val • FreeAlgebra.ι K a :=
  FreeAlgebra.lift_ι_apply _ a

theorem invRowTwist_rowTwist (q : Matrix I I Kˣ) (i : I) (u : FreeAlgebra K I) :
    invRowTwist q i (rowTwist (valMatrix q) i u) = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem rowTwist_invRowTwist (q : Matrix I I Kˣ) (i : I) (u : FreeAlgebra K I) :
    rowTwist (valMatrix q) i (invRowTwist q i u) = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem invColTwist_colTwist (q : Matrix I I Kˣ) (k : I) (u : FreeAlgebra K I) :
    invColTwist q k (colTwist (valMatrix q) k u) = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem colTwist_invColTwist (q : Matrix I I Kˣ) (k : I) (u : FreeAlgebra K I) :
    colTwist (valMatrix q) k (invColTwist q k u) = u := by
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a => simp [smul_smul]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem invRowTwist_mem_nicholsRadical (q : Matrix I I Kˣ) (i : I) {u : FreeAlgebra K I}
    (hu : u ∈ nicholsRadical (valMatrix q)) :
    invRowTwist q i u ∈ nicholsRadical (valMatrix q) := by
  have h1 : ∀ (k : I) (v : FreeAlgebra K I),
      skewDeriv (valMatrix q) k (invRowTwist q i v) =
        ((q i k)⁻¹ : Kˣ).val • invRowTwist q i (skewDeriv (valMatrix q) k v) := by
    intro k v
    have hs := skewDeriv_rowTwist (valMatrix q) k i (invRowTwist q i v)
    rw [rowTwist_invRowTwist] at hs
    have hmul := congrArg (fun x ↦ ((q i k)⁻¹ : Kˣ).val • invRowTwist q i x) hs
    simp only [map_smul, invRowTwist_rowTwist, smul_smul] at hmul
    rw [valMatrix_apply, Units.inv_mul, one_smul] at hmul
    exact hmul.symm
  have hiter : ∀ (ws : List I) (v : FreeAlgebra K I),
      ∃ c : Kˣ, iteratedSkewDeriv (valMatrix q) ws (invRowTwist q i v) =
        c.val • invRowTwist q i (iteratedSkewDeriv (valMatrix q) ws v) := by
    intro ws
    induction ws with
    | nil => intro v; exact ⟨1, by simp⟩
    | cons k ws ih =>
      intro v
      rcases ih v with ⟨c, hc⟩
      refine ⟨(q i k)⁻¹ * c, ?_⟩
      rw [iteratedSkewDeriv_cons, LinearMap.comp_apply, LinearMap.comp_apply, hc, map_smul, h1,
        smul_smul, Units.val_mul, mul_comm]
  rw [mem_nicholsRadical_iff] at hu ⊢
  intro ws
  rcases hiter ws u with ⟨c, hc⟩
  rw [hc, map_smul]
  have haug : ∀ v, FreeAlgebra.algebraMapInv (invRowTwist q i v) =
      FreeAlgebra.algebraMapInv v := fun v ↦ by
    induction v using FreeAlgebra.induction with
    | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 a => simp [FreeAlgebra.algebraMapInv]
    | mul a b iha ihb => simp [map_mul, iha, ihb]
    | add a b iha ihb => simp [map_add, iha, ihb]
  rw [haug, hu ws, smul_zero]

theorem invColTwist_mem_nicholsRadical (q : Matrix I I Kˣ) (k : I) {u : FreeAlgebra K I}
    (hu : u ∈ nicholsRadical (valMatrix q)) :
    invColTwist q k u ∈ nicholsRadical (valMatrix q) := by
  have h1 : ∀ (a : I) (v : FreeAlgebra K I),
      skewDeriv (valMatrix q) a (invColTwist q k v) =
        ((q a k)⁻¹ : Kˣ).val • invColTwist q k (skewDeriv (valMatrix q) a v) := by
    intro a v
    have hs := skewDeriv_colTwist (valMatrix q) a k (invColTwist q k v)
    rw [colTwist_invColTwist] at hs
    have hmul := congrArg (fun x ↦ ((q a k)⁻¹ : Kˣ).val • invColTwist q k x) hs
    simp only [map_smul, invColTwist_colTwist, smul_smul] at hmul
    rw [valMatrix_apply, Units.inv_mul, one_smul] at hmul
    exact hmul.symm
  have hiter : ∀ (ws : List I) (v : FreeAlgebra K I),
      ∃ c : Kˣ, iteratedSkewDeriv (valMatrix q) ws (invColTwist q k v) =
        c.val • invColTwist q k (iteratedSkewDeriv (valMatrix q) ws v) := by
    intro ws
    induction ws with
    | nil => intro v; exact ⟨1, by simp⟩
    | cons a ws ih =>
      intro v
      rcases ih v with ⟨c, hc⟩
      refine ⟨(q a k)⁻¹ * c, ?_⟩
      rw [iteratedSkewDeriv_cons, LinearMap.comp_apply, LinearMap.comp_apply, hc, map_smul, h1,
        smul_smul, Units.val_mul, mul_comm]
  rw [mem_nicholsRadical_iff] at hu ⊢
  intro ws
  rcases hiter ws u with ⟨c, hc⟩
  rw [hc, map_smul]
  have haug : ∀ v, FreeAlgebra.algebraMapInv (invColTwist q k v) =
      FreeAlgebra.algebraMapInv v := fun v ↦ by
    induction v using FreeAlgebra.induction with
    | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
    | grade1 a => simp [FreeAlgebra.algebraMapInv]
    | mul a b iha ihb => simp [map_mul, iha, ihb]
    | add a b iha ihb => simp [map_add, iha, ihb]
  rw [haug, hu ws, smul_zero]

/-- Inverse row twist descended to `NicholsAlgebra (valMatrix q)`. -/
noncomputable def nicholsInvRowTwist (q : Matrix I I Kˣ) (i : I) :
    NicholsAlgebra (valMatrix q) →ₐ[K] NicholsAlgebra (valMatrix q) :=
  lift (valMatrix q) ((mk (valMatrix q)).comp (invRowTwist q i)) fun _ hu ↦
    mk_eq_zero_iff.mpr (invRowTwist_mem_nicholsRadical q i hu)

/-- Inverse column twist descended to `NicholsAlgebra (valMatrix q)`. -/
noncomputable def nicholsInvColTwist (q : Matrix I I Kˣ) (k : I) :
    NicholsAlgebra (valMatrix q) →ₐ[K] NicholsAlgebra (valMatrix q) :=
  lift (valMatrix q) ((mk (valMatrix q)).comp (invColTwist q k)) fun _ hu ↦
    mk_eq_zero_iff.mpr (invColTwist_mem_nicholsRadical q k hu)

@[simp] theorem nicholsInvRowTwist_mk (q : Matrix I I Kˣ) (i : I) (u : FreeAlgebra K I) :
    nicholsInvRowTwist q i (mk (valMatrix q) u) = mk (valMatrix q) (invRowTwist q i u) := rfl

@[simp] theorem nicholsInvColTwist_mk (q : Matrix I I Kˣ) (k : I) (u : FreeAlgebra K I) :
    nicholsInvColTwist q k (mk (valMatrix q) u) = mk (valMatrix q) (invColTwist q k u) := rfl

@[simp] theorem nicholsInvRowTwist_rowTwist (q : Matrix I I Kˣ) (i : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsInvRowTwist q i (nicholsRowTwist (valMatrix q) i x) = x := by
  rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
  rw [nicholsRowTwist_mk, nicholsInvRowTwist_mk, invRowTwist_rowTwist]

@[simp] theorem nicholsRowTwist_invRowTwist (q : Matrix I I Kˣ) (i : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsRowTwist (valMatrix q) i (nicholsInvRowTwist q i x) = x := by
  rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
  rw [nicholsInvRowTwist_mk, nicholsRowTwist_mk, rowTwist_invRowTwist]

@[simp] theorem nicholsInvColTwist_colTwist (q : Matrix I I Kˣ) (k : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsInvColTwist q k (nicholsColTwist (valMatrix q) k x) = x := by
  rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
  rw [nicholsColTwist_mk, nicholsInvColTwist_mk, invColTwist_colTwist]

@[simp] theorem nicholsColTwist_invColTwist (q : Matrix I I Kˣ) (k : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsColTwist (valMatrix q) k (nicholsInvColTwist q k x) = x := by
  rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
  rw [nicholsInvColTwist_mk, nicholsColTwist_mk, colTwist_invColTwist]

theorem nicholsSkewDeriv_invRowTwist (q : Matrix I I Kˣ) (k i : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsSkewDeriv (valMatrix q) k (nicholsInvRowTwist q i x) =
      ((q i k)⁻¹ : Kˣ).val • nicholsInvRowTwist q i (nicholsSkewDeriv (valMatrix q) k x) := by
  have hs := nicholsSkewDeriv_rowTwist (valMatrix q) k i (nicholsInvRowTwist q i x)
  rw [nicholsRowTwist_invRowTwist] at hs
  have h := congrArg (fun y ↦ ((q i k)⁻¹ : Kˣ).val • nicholsInvRowTwist q i y) hs
  simp only [map_smul, nicholsInvRowTwist_rowTwist, smul_smul, valMatrix_apply,
    Units.inv_mul, one_smul] at h
  exact h.symm

theorem r3_nrsd_invRowTwist (q : Matrix I I Kˣ) (k i : I)
    (x : NicholsAlgebra (valMatrix q)) :
    r3Nrsd (valMatrix q) k (nicholsInvRowTwist q i x) =
      ((q i k)⁻¹ : Kˣ).val • nicholsInvRowTwist q i (r3Nrsd (valMatrix q) k x) := by
  have hs := r3_nrsd_rowTwist (valMatrix q) k i (nicholsInvRowTwist q i x)
  rw [nicholsRowTwist_invRowTwist] at hs
  have h := congrArg (fun y ↦ ((q i k)⁻¹ : Kˣ).val • nicholsInvRowTwist q i y) hs
  simp only [map_smul, nicholsInvRowTwist_rowTwist, smul_smul, valMatrix_apply,
    Units.inv_mul, one_smul] at h
  exact h.symm

theorem nicholsSkewDeriv_invColTwist (q : Matrix I I Kˣ) (k i : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsSkewDeriv (valMatrix q) k (nicholsInvColTwist q i x) =
      ((q k i)⁻¹ : Kˣ).val • nicholsInvColTwist q i (nicholsSkewDeriv (valMatrix q) k x) := by
  have hs := nicholsSkewDeriv_colTwist (valMatrix q) k i (nicholsInvColTwist q i x)
  rw [nicholsColTwist_invColTwist] at hs
  have h := congrArg (fun y ↦ ((q k i)⁻¹ : Kˣ).val • nicholsInvColTwist q i y) hs
  simp only [map_smul, nicholsInvColTwist_colTwist, smul_smul, valMatrix_apply,
    Units.inv_mul, one_smul] at h
  exact h.symm

theorem r3_nrsd_invColTwist (q : Matrix I I Kˣ) (k i : I)
    (x : NicholsAlgebra (valMatrix q)) :
    r3Nrsd (valMatrix q) k (nicholsInvColTwist q i x) =
      ((q k i)⁻¹ : Kˣ).val • nicholsInvColTwist q i (r3Nrsd (valMatrix q) k x) := by
  have hs := r3_nrsd_colTwist (valMatrix q) k i (nicholsInvColTwist q i x)
  rw [nicholsColTwist_invColTwist] at hs
  have h := congrArg (fun y ↦ ((q k i)⁻¹ : Kˣ).val • nicholsInvColTwist q i y) hs
  simp only [map_smul, nicholsInvColTwist_colTwist, smul_smul, valMatrix_apply,
    Units.inv_mul, one_smul] at h
  exact h.symm

theorem nicholsInvRowTwist_colTwist_comm (q : Matrix I I Kˣ) (i j : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsInvRowTwist q i (nicholsColTwist (valMatrix q) j x) =
      nicholsColTwist (valMatrix q) j (nicholsInvRowTwist q i x) := by
  have h := congrArg (nicholsInvRowTwist q i)
    (nicholsRowTwist_colTwist_comm (valMatrix q) i j (nicholsInvRowTwist q i x))
  simpa using h.symm

theorem nicholsInvRowTwist_comm (q : Matrix I I Kˣ) (i j : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsInvRowTwist q i (nicholsInvRowTwist q j x) =
      nicholsInvRowTwist q j (nicholsInvRowTwist q i x) := by
  rcases mk_surjective (valMatrix q) x with ⟨u, rfl⟩
  rw [nicholsInvRowTwist_mk, nicholsInvRowTwist_mk, nicholsInvRowTwist_mk, nicholsInvRowTwist_mk]
  congr 1
  induction u using FreeAlgebra.induction with
  | grade0 r => simp [Algebra.algebraMap_eq_smul_one]
  | grade1 a =>
    rw [invRowTwist_ι, invRowTwist_ι, map_smul, map_smul, invRowTwist_ι, invRowTwist_ι, smul_comm]
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]

theorem nicholsInvRowTwist_rowTwist_comm (q : Matrix I I Kˣ) (i j : I)
    (x : NicholsAlgebra (valMatrix q)) :
    nicholsInvRowTwist q i (nicholsRowTwist (valMatrix q) j x) =
      nicholsRowTwist (valMatrix q) j (nicholsInvRowTwist q i x) := by
  have h := congrArg (nicholsInvRowTwist q i)
    (nicholsRowTwist_comm (valMatrix q) i j (nicholsInvRowTwist q i x))
  simpa using h.symm

end InverseTwists

end NicholsAlgebra

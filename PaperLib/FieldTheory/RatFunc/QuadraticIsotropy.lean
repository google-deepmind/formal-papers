module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.NumberTheory.FunctionField

import Mathlib.FieldTheory.ChevalleyWarning

/-!
# Global Quadratic Isotropy in Dimension at Least Five over Function Fields

This module proves the Lang–Tsen and Chevalley–Warning global quadratic isotropy theorem in
dimension at least five over finite extensions $K$ of the rational function field $\mathbb{F}_q(X)$
over a finite field $\mathbb{F}_q$ (in arbitrary characteristic, including characteristic $2$, and
without nondegeneracy or separability assumptions). As consequences, we deduce common nontrivial
zeros of systems of $d$ quadratic forms over $\mathbb{F}_q[X]$ and $\mathbb{F}_q(X)$ in $N > 4 d$
variables, global isotropy for general and diagonal quadratic forms
(`QuadraticMap.weightedSumSquares`) over function fields (`FunctionField`), denominator-clearing
for rational function coordinates, and sharpness via an explicit anisotropic four-dimensional
diagonal quadratic form over $\mathbb{F}_3(X)$.

## Main declarations

- `QuadraticMap.apply_eq_sum_toBilin`: characteristic-free upper-triangular coordinate expansion of
  any quadratic form on $\mathrm{Fin}\,n \to R$.
- `RatFunc.exists_algebraMap_mul_eq_of_denom_dvd`: clearing the denominator of a rational function
  $r \in F(X)$ after multiplying by any polynomial multiple of $r.\mathrm{denom}$.
- `Polynomial.exists_ne_zero_forall_sum_mul_eq_zero`,
  `RatFunc.exists_ne_zero_forall_quadraticForm_eq_zero`: nontrivial common zero of any $d$
  quadratic forms over $\mathbb{F}_q[X]$ or $\mathbb{F}_q(X)$ in $N > 4 d$ variables via the
  Chevalley–Warning theorem.
- `QuadraticMap.exists_ne_zero_eq_zero_fin_five`,
  `QuadraticMap.exists_ne_zero_eq_zero_of_rank_ge_five`,
  `QuadraticMap.not_anisotropic_of_rank_ge_five`,
  `QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five`,
  `QuadraticMap.not_anisotropic_of_finrank_ge_five`: global isotropy of every quadratic form of
  rank or dimension at least $5$ over any finite extension $K$ of $\mathbb{F}_q(X)$.
- `QuadraticMap.exists_ne_zero_eq_zero_pi_of_card_ge_five`,
  `QuadraticMap.not_anisotropic_pi_of_card_ge_five`,
  `QuadraticMap.exists_ne_zero_weightedSumSquares_eq_zero`,
  `QuadraticMap.not_anisotropic_weightedSumSquares`,
  `QuadraticMap.exists_ne_zero_weightedSumSquares_fin_eq_zero`,
  `FunctionField.exists_ne_zero_quadraticForm_eq_zero_of_rank_ge_five`,
  `FunctionField.not_anisotropic_quadraticForm_of_rank_ge_five`,
  `FunctionField.exists_ne_zero_quadraticForm_eq_zero`,
  `FunctionField.not_anisotropic_quadraticForm`: coordinate-space, diagonal
  (`QuadraticMap.weightedSumSquares`), and `FunctionField` specializations.
- `RatFunc.zmod3FourQuadWeights`, `RatFunc.zmod3FourQuadWeights_def`,
  `RatFunc.zmod3FourQuadWeights_apply`, `RatFunc.zmod3FourQuadWeights_zero`,
  `RatFunc.zmod3FourQuadWeights_one`, `RatFunc.zmod3FourQuadWeights_two`,
  `RatFunc.zmod3FourQuadWeights_three`,
  `RatFunc.anisotropic_weightedSumSquares_zmod3FourQuadWeights`,
  `RatFunc.exists_anisotropic_quadraticForm_fin_four`: sharpness of the bound $\dim \ge 5$ via an
  explicit anisotropic four-dimensional diagonal quadratic form over $\mathbb{F}_3(X)$.
-/

@[expose] public section

section UpperTriangularExpansion

open scoped Polynomial

/-- Characteristic-free coordinate expansion of any quadratic form $Q$ on $R^n$ in terms of the
upper-triangular bilinear form associated to the standard basis of $R^n$. -/
theorem QuadraticMap.apply_eq_sum_toBilin {R : Type*} [CommRing R] {n : ℕ}
    (Q : QuadraticForm R (Fin n → R)) (x : Fin n → R) :
    Q x = ∑ i : Fin n, ∑ j : Fin n,
      Q.toBilin (Pi.basisFun R (Fin n)) (Pi.single i 1) (Pi.single j 1) * x i * x j := by
  let b := Pi.basisFun R (Fin n)
  conv_lhs =>
    rw [← Q.toQuadraticMap_toBilin b, LinearMap.BilinMap.toQuadraticMap_apply, ← b.sum_repr x]
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.map_smul₂, map_smul, Pi.basisFun_repr, Pi.basisFun_repr, Pi.basisFun_apply,
    Pi.basisFun_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- Multiplying a rational function $r \in F(X)$ by any polynomial $D \in F[X]$ divisible by the
denominator $r.\mathrm{denom}$ clears its denominator, yielding the image of a polynomial in
$F(X)$. -/
theorem RatFunc.exists_algebraMap_mul_eq_of_denom_dvd {F : Type*} [Field F] {r : RatFunc F}
    {D : F[X]} (hdvd : r.denom ∣ D) :
    ∃ p : F[X], algebraMap F[X] (RatFunc F) D * r = algebraMap F[X] (RatFunc F) p := by
  rcases hdvd with ⟨q, hq⟩
  have hd0 : algebraMap F[X] (RatFunc F) r.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero r)
  refine ⟨r.num * q, ?_⟩
  conv_lhs =>
    lhs
    rw [hq, map_mul]
  conv_lhs =>
    rhs
    rw [← RatFunc.num_div_denom r]
  rw [map_mul]
  calc
    (algebraMap F[X] (RatFunc F) r.denom * algebraMap F[X] (RatFunc F) q) *
        (algebraMap F[X] (RatFunc F) r.num / algebraMap F[X] (RatFunc F) r.denom) =
        (algebraMap F[X] (RatFunc F) r.denom *
          (algebraMap F[X] (RatFunc F) r.num / algebraMap F[X] (RatFunc F) r.denom)) *
          algebraMap F[X] (RatFunc F) q := by ring
    _ = algebraMap F[X] (RatFunc F) r.num * algebraMap F[X] (RatFunc F) q := by
          rw [mul_div_cancel₀ _ hd0]

end UpperTriangularExpansion

section CommonQuadraticSystemOverRatFunc

open scoped Polynomial

/-- **Chevalley–Warning Common Zero Theorem over $\mathbb{F}_q[X]$**: Let $\mathbb{F}_q$ be a
finite field, let $d, N \in \mathbb{N}$ satisfy $4 d < N$, and let
$P_{l, i, j} \in \mathbb{F}_q[X]$ ($0 \le l < d$, $0 \le i, j < N$) be polynomials. Then there
exists a nonzero tuple $g \in \mathbb{F}_q[X]^N \setminus \{0\}$ such that
$\sum_{i, j} P_{l, i, j} g_i g_j = 0$ for every $0 \le l < d$. -/
theorem Polynomial.exists_ne_zero_forall_sum_mul_eq_zero {Fq : Type*} [Field Fq] [Finite Fq]
    {d N : ℕ} (hN : 4 * d < N) (P : Fin d → Fin N → Fin N → Fq[X]) :
    ∃ g : Fin N → Fq[X], g ≠ 0 ∧
      ∀ l : Fin d, ∑ i : Fin N, ∑ j : Fin N, P l i j * g i * g j = 0 := by
  cases nonempty_fintype Fq
  classical
  let c : ℕ := ∑ l : Fin d, ∑ i : Fin N, ∑ j : Fin N, (P l i j).natDegree
  have hc_le : ∀ (l : Fin d) (i j : Fin N), (P l i j).natDegree ≤ c := fun l i j ↦ by
    have h1 : (P l i j).natDegree ≤ ∑ k : Fin N, (P l i k).natDegree :=
      Finset.single_le_sum (f := fun k : Fin N ↦ (P l i k).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ k : Fin N, (P l i k).natDegree ≤
        ∑ i' : Fin N, ∑ k : Fin N, (P l i' k).natDegree :=
      Finset.single_le_sum (f := fun i' : Fin N ↦ ∑ k : Fin N, (P l i' k).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have h3 : ∑ i' : Fin N, ∑ k : Fin N, (P l i' k).natDegree ≤ c :=
      Finset.single_le_sum
        (f := fun l' : Fin d ↦ ∑ i' : Fin N, ∑ k : Fin N, (P l' i' k).natDegree)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ l)
    exact h1.trans (h2.trans h3)
  let m : ℕ := 2 * d * c
  let σ := Fin N × Fin (m + 1)
  let ι := Fin d × Fin (2 * m + c + 1)
  let polyOf : (σ → Fq) → Fin N → Fq[X] := fun u i ↦
    ∑ r : Fin (m + 1), Polynomial.C (u (i, r)) * Polynomial.X ^ (r : ℕ)
  let F : ι → MvPolynomial σ Fq := fun idx ↦
    ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
      if (r : ℕ) + (s : ℕ) ≤ (idx.2 : ℕ) then
        MvPolynomial.C ((P idx.1 i j).coeff ((idx.2 : ℕ) - ((r : ℕ) + (s : ℕ)))) *
          MvPolynomial.X (i, r) * MvPolynomial.X (j, s)
      else 0
  have hcoeff_eq : ∀ (u : σ → Fq) (l : Fin d) (t : ℕ),
      (∑ i : Fin N, ∑ j : Fin N, P l i j * polyOf u i * polyOf u j).coeff t =
        ∑ i : Fin N, ∑ j : Fin N, ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          if (r : ℕ) + (s : ℕ) ≤ t then
            (P l i j).coeff (t - ((r : ℕ) + (s : ℕ))) * u (i, r) * u (j, s)
          else 0 := by
    intro u l t
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : P l i j * polyOf u i * polyOf u j =
        ∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
          Polynomial.C (u (i, r) * u (j, s)) *
            (P l i j * Polynomial.X ^ ((r : ℕ) + (s : ℕ))) := by
      dsimp only [polyOf]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_mul, pow_add]
      ring
    rw [hexp, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_X_pow']
    split_ifs <;> ring
  have heval : ∀ (u : σ → Fq) (l : Fin d) (t : Fin (2 * m + c + 1)),
      MvPolynomial.eval u (F (l, t)) =
        (∑ i : Fin N, ∑ j : Fin N, P l i j * polyOf u i * polyOf u j).coeff (t : ℕ) := by
    intro u l t
    rw [hcoeff_eq]
    simp only [F, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [map_mul, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, MvPolynomial.eval_X]
    · simp
  have hdeg_each : ∀ idx : ι, (F idx).totalDegree ≤ 2 := by
    intro idx
    refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ ?_
    refine MvPolynomial.totalDegree_finsetSum_le fun s _ ↦ ?_
    split_ifs
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      refine (Nat.add_le_add (MvPolynomial.totalDegree_mul _ _) le_rfl).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
    · simp
  have hdeg_lt : (∑ idx : ι, (F idx).totalDegree) < Fintype.card σ := by
    have hsum_le : (∑ idx : ι, (F idx).totalDegree) ≤ 2 * (d * (2 * m + c + 1)) := by
      calc
        (∑ idx : ι, (F idx).totalDegree) ≤ ∑ _ : ι, 2 :=
          Finset.sum_le_sum fun idx _ ↦ hdeg_each idx
        _ = Fintype.card ι * 2 := by simp
        _ = 2 * (d * (2 * m + c + 1)) := by
          simp only [ι, Fintype.card_prod, Fintype.card_fin]
          ring
    have hcard_σ : Fintype.card σ = N * (m + 1) := by
      simp [σ, Fintype.card_prod, Fintype.card_fin]
    have h1 : (4 * d + 1) * (m + 1) ≤ N * (m + 1) := Nat.mul_le_mul_right (m + 1) hN
    have h2 : 2 * (d * (2 * m + c + 1)) < (4 * d + 1) * (m + 1) := by
      dsimp only [m]
      ring_nf
      omega
    rw [hcard_σ]
    exact (hsum_le.trans_lt h2).trans_le h1
  let p := ringChar Fq
  have hp_prime : Nat.Prime p := CharP.char_is_prime Fq p
  have hdvd := char_dvd_card_solutions_of_fintype_sum_lt (K := Fq) p hdeg_lt
  have h0_sol : ∀ idx : ι, MvPolynomial.eval (0 : σ → Fq) (F idx) = 0 := by
    intro idx
    simp only [F, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs <;> simp
  let sol₀ : {u : σ → Fq // ∀ idx : ι, MvPolynomial.eval u (F idx) = 0} := ⟨0, h0_sol⟩
  have hcard_pos : 0 < Fintype.card {u : σ → Fq // ∀ idx : ι, MvPolynomial.eval u (F idx) = 0} :=
    Fintype.card_pos_iff.mpr ⟨sol₀⟩
  have hp_le : p ≤ Fintype.card {u : σ → Fq // ∀ idx : ι, MvPolynomial.eval u (F idx) = 0} :=
    Nat.le_of_dvd hcard_pos hdvd
  have hone_lt : 1 < Fintype.card {u : σ → Fq // ∀ idx : ι, MvPolynomial.eval u (F idx) = 0} :=
    hp_prime.one_lt.trans_le hp_le
  obtain ⟨⟨u, hu⟩, hu_ne⟩ := Fintype.exists_ne_of_one_lt_card hone_lt sol₀
  have hu0 : u ≠ 0 := fun h ↦ hu_ne (Subtype.ext h)
  refine ⟨polyOf u, ?_, ?_⟩
  · intro hpoly0
    obtain ⟨⟨i₀, r₀⟩, hu_ir⟩ := Function.ne_iff.mp hu0
    have hcoeff0 : (polyOf u i₀).coeff (r₀ : ℕ) = 0 := by
      rw [hpoly0, Pi.zero_apply, Polynomial.coeff_zero]
    have hcoeff_val : (polyOf u i₀).coeff (r₀ : ℕ) = u (i₀, r₀) := by
      simp only [polyOf, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single r₀]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        simp
      · intro r _ hr
        have hne : (r₀ : ℕ) ≠ (r : ℕ) := fun h ↦ hr (Fin.ext h.symm)
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
      · exact fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀
    exact hu_ir (hcoeff_val.symm.trans hcoeff0)
  · intro l
    ext t
    rw [Polynomial.coeff_zero]
    by_cases ht : t < 2 * m + c + 1
    · rw [← heval u l ⟨t, ht⟩]
      exact hu (l, ⟨t, ht⟩)
    · rw [hcoeff_eq]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
        Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
      split_ifs with hrs
      · have hgt : (P l i j).natDegree < t - ((r : ℕ) + (s : ℕ)) := by
          have := hc_le l i j
          have := r.isLt
          have := s.isLt
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul, zero_mul]
      · rfl

/-- **Common Quadratic Isotropy over $\mathbb{F}_q(X)$**: Let $\mathbb{F}_q$ be a finite field and
let $d, N \in \mathbb{N}$ satisfy $4 d < N$. Any family of $d$ quadratic forms $q_0, \dots, q_{d-1}$
on $\mathbb{F}_q(X)^N$ admits a common nonzero isotropic vector
$y \in \mathbb{F}_q(X)^N \setminus \{0\}$. -/
theorem RatFunc.exists_ne_zero_forall_quadraticForm_eq_zero {Fq : Type*} [Field Fq] [Finite Fq]
    {d N : ℕ} (hN : 4 * d < N)
    (q : Fin d → QuadraticForm (RatFunc Fq) (Fin N → RatFunc Fq)) :
    ∃ y : Fin N → RatFunc Fq, y ≠ 0 ∧ ∀ l : Fin d, q l y = 0 := by
  let b := Pi.basisFun (RatFunc Fq) (Fin N)
  let C : Fin d → Fin N → Fin N → RatFunc Fq :=
    fun l i j ↦ (q l).toBilin b (Pi.single i 1) (Pi.single j 1)
  let D : Fq[X] := ∏ l : Fin d, ∏ i : Fin N, ∏ j : Fin N, (C l i j).denom
  have hD_ne : D ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun l _ ↦
      Finset.prod_ne_zero_iff.mpr fun i _ ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ RatFunc.denom_ne_zero (C l i j)
  have hD_rf : algebraMap Fq[X] (RatFunc Fq) D ≠ 0 := RatFunc.algebraMap_ne_zero hD_ne
  have hclear : ∀ (l : Fin d) (i j : Fin N),
      ∃ p : Fq[X], algebraMap Fq[X] (RatFunc Fq) D * C l i j =
        algebraMap Fq[X] (RatFunc Fq) p := by
    intro l i j
    have hdvd1 : (C l i j).denom ∣ ∏ k : Fin N, (C l i k).denom :=
      Finset.dvd_prod_of_mem (fun k ↦ (C l i k).denom) (Finset.mem_univ j)
    have hdvd2 : (∏ k : Fin N, (C l i k).denom) ∣ ∏ i' : Fin N, ∏ k : Fin N, (C l i' k).denom :=
      Finset.dvd_prod_of_mem (fun i' ↦ ∏ k : Fin N, (C l i' k).denom) (Finset.mem_univ i)
    have hdvd3 : (∏ i' : Fin N, ∏ k : Fin N, (C l i' k).denom) ∣ D :=
      Finset.dvd_prod_of_mem (fun l' ↦ ∏ i' : Fin N, ∏ k : Fin N, (C l' i' k).denom)
        (Finset.mem_univ l)
    exact RatFunc.exists_algebraMap_mul_eq_of_denom_dvd (dvd_trans hdvd1 (dvd_trans hdvd2 hdvd3))
  choose P hP using hclear
  obtain ⟨g, hg_ne, hg_zero⟩ := Polynomial.exists_ne_zero_forall_sum_mul_eq_zero hN P
  let y : Fin N → RatFunc Fq := fun i ↦ algebraMap Fq[X] (RatFunc Fq) (g i)
  refine ⟨y, ?_, ?_⟩
  · intro hy0
    apply hg_ne
    funext i
    exact IsFractionRing.injective Fq[X] (RatFunc Fq)
      ((congr_fun hy0 i).trans (map_zero _).symm)
  · intro l
    have hmul_eq : algebraMap Fq[X] (RatFunc Fq) D * q l y =
        algebraMap Fq[X] (RatFunc Fq) (∑ i : Fin N, ∑ j : Fin N, P l i j * g i * g j) := by
      rw [(q l).apply_eq_sum_toBilin y, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [y, map_mul]
      calc
        algebraMap Fq[X] (RatFunc Fq) D *
            (C l i j * algebraMap Fq[X] (RatFunc Fq) (g i) *
              algebraMap Fq[X] (RatFunc Fq) (g j)) =
            (algebraMap Fq[X] (RatFunc Fq) D * C l i j) *
              algebraMap Fq[X] (RatFunc Fq) (g i) *
              algebraMap Fq[X] (RatFunc Fq) (g j) := by ring
        _ = algebraMap Fq[X] (RatFunc Fq) (P l i j) *
              algebraMap Fq[X] (RatFunc Fq) (g i) *
              algebraMap Fq[X] (RatFunc Fq) (g j) := by rw [hP l i j]
    rw [hg_zero l, map_zero] at hmul_eq
    exact (mul_eq_zero.mp hmul_eq).resolve_left hD_rf

end CommonQuadraticSystemOverRatFunc

section FunctionFieldQuadraticIsotropy

/-- **Lang–Tsen / Chevalley–Warning Five-Variable Quadratic Isotropy Theorem**: Over any finite
field extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, every quadratic form on $K^5$
admits a nonzero isotropic vector. -/
theorem QuadraticMap.exists_ne_zero_eq_zero_fin_five {Fq K : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K]
    (Q : QuadraticForm K (Fin 5 → K)) :
    ∃ v : Fin 5 → K, v ≠ 0 ∧ Q v = 0 := by
  let d := Module.finrank (RatFunc Fq) K
  have hd_pos : 0 < d := Module.finrank_pos
  let b : Module.Basis (Fin d) (RatFunc Fq) K := Module.finBasis (RatFunc Fq) K
  let ψ : (Fin (5 * d) → RatFunc Fq) →ₗ[RatFunc Fq] (Fin 5 → K) :=
    { toFun := fun y i ↦ ∑ k : Fin d, y (finProdFinEquiv (i, k)) • b k
      map_add' := fun y₁ y₂ ↦ by
        funext i
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r y ↦ by
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_eq_mul, mul_smul] }
  have hψ_inj : Function.Injective ψ := by
    intro y₁ y₂ hy
    have hsub : ψ (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
    funext idx
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have hi : ψ (y₁ - y₂) i = 0 := by rw [hsub]; rfl
    simp only [ψ, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply] at hi
    have hcoord := congr_arg (fun z : K ↦ b.repr z k) hi
    rw [b.repr_sum_self, map_zero, zero_apply] at hcoord
    exact sub_eq_zero.mp hcoord
  let q : Fin d → QuadraticForm (RatFunc Fq) (Fin (5 * d) → RatFunc Fq) :=
    fun l ↦ ((b.coord l).compQuadraticMap' Q).comp ψ
  have hN : 4 * d < 5 * d := by omega
  obtain ⟨y, hy_ne, hy_q⟩ := RatFunc.exists_ne_zero_forall_quadraticForm_eq_zero hN q
  refine ⟨ψ y, fun h0 ↦ hy_ne (hψ_inj (h0.trans ψ.map_zero.symm)), ?_⟩
  apply b.repr.injective
  rw [map_zero]
  ext l
  exact hy_q l

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, every quadratic
form $Q$ on a $K$-vector space $M$ of rank at least $5$ admits a nonzero isotropic vector. -/
theorem QuadraticMap.exists_ne_zero_eq_zero_of_rank_ge_five {Fq K M : Type*} [Field Fq]
    [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K]
    [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)
    (hrank : (5 : Cardinal) ≤ Module.rank K M) :
    ∃ v : M, v ≠ 0 ∧ Q v = 0 := by
  obtain ⟨f, hf⟩ := (Module.le_rank_iff_exists_linearMap (R := K) (M := M) (n := 5)).mp hrank
  obtain ⟨x, hx_ne, hx_zero⟩ := QuadraticMap.exists_ne_zero_eq_zero_fin_five (Fq := Fq) (Q.comp f)
  exact ⟨f x, fun hfx ↦ hx_ne (hf (hfx.trans f.map_zero.symm)), hx_zero⟩

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, no quadratic
form on a $K$-vector space $M$ of rank at least $5$ is anisotropic. -/
theorem QuadraticMap.not_anisotropic_of_rank_ge_five {Fq K M : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K]
    [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)
    (hrank : (5 : Cardinal) ≤ Module.rank K M) :
    ¬ Q.Anisotropic := by
  intro haniso
  obtain ⟨v, hv_ne, hv_zero⟩ := QuadraticMap.exists_ne_zero_eq_zero_of_rank_ge_five (Fq := Fq) Q
    hrank
  exact hv_ne (haniso v hv_zero)

/-- **Global Quadratic Isotropy in Dimension at Least Five**: Over any finite extension $K$ of
$\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, every quadratic form $Q$ on a $K$-vector space $M$
satisfying $5 \le \mathrm{finrank}_K M$ admits a nonzero isotropic vector. -/
theorem QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five {Fq K M : Type*} [Field Fq]
    [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K]
    [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)
    (hdim : 5 ≤ Module.finrank K M) :
    ∃ v : M, v ≠ 0 ∧ Q v = 0 := by
  have hfin : Module.Finite K M := Module.finite_of_finrank_pos (by omega)
  refine QuadraticMap.exists_ne_zero_eq_zero_of_rank_ge_five (Fq := Fq) Q ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hdim

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, no quadratic
form on a $K$-vector space $M$ satisfying $5 \le \mathrm{finrank}_K M$ is anisotropic. -/
theorem QuadraticMap.not_anisotropic_of_finrank_ge_five {Fq K M : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K]
    [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)
    (hdim : 5 ≤ Module.finrank K M) :
    ¬ Q.Anisotropic := by
  intro haniso
  obtain ⟨v, hv_ne, hv_zero⟩ :=
    QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five (Fq := Fq) Q hdim
  exact hv_ne (haniso v hv_zero)

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, every quadratic
form on $K^\iota$ with $\lvert \iota \rvert \ge 5$ admits a nonzero isotropic vector. -/
theorem QuadraticMap.exists_ne_zero_eq_zero_pi_of_card_ge_five {Fq K ι : Type*} [Field Fq]
    [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K] [Fintype ι]
    (Q : QuadraticForm K (ι → K)) (hcard : 5 ≤ Fintype.card ι) :
    ∃ v : ι → K, v ≠ 0 ∧ Q v = 0 := by
  refine QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five (Fq := Fq) Q ?_
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, no quadratic
form on $K^\iota$ with $\lvert \iota \rvert \ge 5$ is anisotropic. -/
theorem QuadraticMap.not_anisotropic_pi_of_card_ge_five {Fq K ι : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K] [Fintype ι]
    (Q : QuadraticForm K (ι → K)) (hcard : 5 ≤ Fintype.card ι) :
    ¬ Q.Anisotropic := by
  refine QuadraticMap.not_anisotropic_of_finrank_ge_five (Fq := Fq) Q ?_
  simpa [Module.finrank_fintype_fun_eq_card] using hcard

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, every diagonal
quadratic form $\sum_{i \in \iota} a_i x_i^2$ in $\lvert \iota \rvert \ge 5$ variables admits a
nonzero isotropic vector. -/
theorem QuadraticMap.exists_ne_zero_weightedSumSquares_eq_zero {Fq K S ι : Type*} [Field Fq]
    [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K] [Fintype ι]
    [Monoid S] [DistribMulAction S K] [SMulCommClass S K K]
    (a : ι → S) (hcard : 5 ≤ Fintype.card ι) :
    ∃ v : ι → K, v ≠ 0 ∧ QuadraticMap.weightedSumSquares K a v = 0 :=
  QuadraticMap.exists_ne_zero_eq_zero_pi_of_card_ge_five (Fq := Fq)
    (QuadraticMap.weightedSumSquares K a) hcard

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, no diagonal
quadratic form $\sum_{i \in \iota} a_i x_i^2$ in $\lvert \iota \rvert \ge 5$ variables is
anisotropic. -/
theorem QuadraticMap.not_anisotropic_weightedSumSquares {Fq K S ι : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K] [Fintype ι]
    [Monoid S] [DistribMulAction S K] [SMulCommClass S K K]
    (a : ι → S) (hcard : 5 ≤ Fintype.card ι) :
    ¬ (QuadraticMap.weightedSumSquares K a).Anisotropic :=
  QuadraticMap.not_anisotropic_pi_of_card_ge_five (Fq := Fq)
    (QuadraticMap.weightedSumSquares K a) hcard

/-- Over any finite extension $K$ of $\mathbb{F}_q(X)$ with $\mathbb{F}_q$ finite, every diagonal
quadratic form $\sum_{i = 0}^{n - 1} a_i x_i^2$ on $K^n$ with $n \ge 5$ admits a nonzero isotropic
vector. -/
theorem QuadraticMap.exists_ne_zero_weightedSumSquares_fin_eq_zero {Fq K : Type*} [Field Fq]
    [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [Module.Finite (RatFunc Fq) K] {n : ℕ}
    (hn : 5 ≤ n) (a : Fin n → K) :
    ∃ v : Fin n → K, v ≠ 0 ∧ QuadraticMap.weightedSumSquares K a v = 0 :=
  QuadraticMap.exists_ne_zero_weightedSumSquares_eq_zero (Fq := Fq) a (by simpa using hn)

/-- Over any global function field $K$ in one variable over a finite field $\mathbb{F}_q$, every
quadratic form on a $K$-vector space $M$ of rank at least $5$ admits a nonzero isotropic
vector. -/
theorem FunctionField.exists_ne_zero_quadraticForm_eq_zero_of_rank_ge_five {Fq K M : Type*}
    [Field Fq] [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]
    [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)
    (hrank : (5 : Cardinal) ≤ Module.rank K M) :
    ∃ v : M, v ≠ 0 ∧ Q v = 0 :=
  QuadraticMap.exists_ne_zero_eq_zero_of_rank_ge_five (Fq := Fq) Q hrank

/-- Over any global function field $K$ in one variable over a finite field $\mathbb{F}_q$, no
quadratic form on a $K$-vector space $M$ of rank at least $5$ is anisotropic. -/
theorem FunctionField.not_anisotropic_quadraticForm_of_rank_ge_five {Fq K M : Type*} [Field Fq]
    [Finite Fq] [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K]
    [AddCommGroup M] [Module K M] (Q : QuadraticForm K M)
    (hrank : (5 : Cardinal) ≤ Module.rank K M) :
    ¬ Q.Anisotropic :=
  QuadraticMap.not_anisotropic_of_rank_ge_five (Fq := Fq) Q hrank

/-- Over any global function field $K$ in one variable over a finite field $\mathbb{F}_q$, every
quadratic form on a $K$-vector space $M$ satisfying $5 \le \mathrm{finrank}_K M$ admits a nonzero
isotropic vector. -/
theorem FunctionField.exists_ne_zero_quadraticForm_eq_zero {Fq K M : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K] [AddCommGroup M] [Module K M]
    (Q : QuadraticForm K M) (hdim : 5 ≤ Module.finrank K M) :
    ∃ v : M, v ≠ 0 ∧ Q v = 0 :=
  QuadraticMap.exists_ne_zero_eq_zero_of_finrank_ge_five (Fq := Fq) Q hdim

/-- Over any global function field $K$ in one variable over a finite field $\mathbb{F}_q$, no
quadratic form on a $K$-vector space $M$ satisfying $5 \le \mathrm{finrank}_K M$ is anisotropic. -/
theorem FunctionField.not_anisotropic_quadraticForm {Fq K M : Type*} [Field Fq] [Finite Fq]
    [Field K] [Algebra (RatFunc Fq) K] [FunctionField Fq K] [AddCommGroup M] [Module K M]
    (Q : QuadraticForm K M) (hdim : 5 ≤ Module.finrank K M) :
    ¬ Q.Anisotropic :=
  QuadraticMap.not_anisotropic_of_finrank_ge_five (Fq := Fq) Q hdim

end FunctionFieldQuadraticIsotropy

section FourDimSharpnessCounterexample

open scoped Polynomial

private lemma coeff_two_mul_sq_of_natDegree_le {R : Type*} [CommSemiring R] {p : R[X]} {d : ℕ}
    (hp : p.natDegree ≤ d) :
    (p ^ 2).coeff (2 * d) = (p.coeff d) ^ 2 := by
  rw [sq, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (d, d)]
  · rw [sq]
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    by_cases hi : d < i
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi), zero_mul]
    · have hj : d < j := by
        have hnot : ¬ (i = d ∧ j = d) := fun h ↦ hne (Prod.ext h.1 h.2)
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hj), mul_zero]
  · intro hmem
    exfalso
    apply hmem
    rw [Finset.mem_antidiagonal]
    omega

private lemma zmod3_coeff_two_mul_max_ne_zero {a b : (ZMod 3)[X]} (hab : a ≠ 0 ∨ b ≠ 0) :
    (a ^ 2 + b ^ 2).coeff (2 * max a.natDegree b.natDegree) ≠ 0 := by
  let d := max a.natDegree b.natDegree
  have hcoeff : (a ^ 2 + b ^ 2).coeff (2 * d) = (a.coeff d) ^ 2 + (b.coeff d) ^ 2 := by
    rw [Polynomial.coeff_add,
      coeff_two_mul_sq_of_natDegree_le (le_max_left a.natDegree b.natDegree),
      coeff_two_mul_sq_of_natDegree_le (le_max_right a.natDegree b.natDegree)]
  have hnot_both_zero : a.coeff d ≠ 0 ∨ b.coeff d ≠ 0 := by
    by_contra! hzero
    rcases hab with ha | hb
    · by_cases had : a.natDegree = d
      · exact Polynomial.leadingCoeff_ne_zero.mpr ha
          (by rw [Polynomial.leadingCoeff, had]; exact hzero.1)
      · have hbd : b.natDegree = d := by
          have := le_max_left a.natDegree b.natDegree
          have := le_max_right a.natDegree b.natDegree
          have : d = max a.natDegree b.natDegree := rfl
          omega
        have hb0 : b ≠ 0 := by
          intro hb0
          rw [hb0, Polynomial.natDegree_zero] at hbd
          have := le_max_left a.natDegree b.natDegree
          omega
        exact Polynomial.leadingCoeff_ne_zero.mpr hb0
          (by rw [Polynomial.leadingCoeff, hbd]; exact hzero.2)
    · by_cases hbd : b.natDegree = d
      · exact Polynomial.leadingCoeff_ne_zero.mpr hb
          (by rw [Polynomial.leadingCoeff, hbd]; exact hzero.2)
      · have had : a.natDegree = d := by
          have := le_max_left a.natDegree b.natDegree
          have := le_max_right a.natDegree b.natDegree
          have : d = max a.natDegree b.natDegree := rfl
          omega
        have ha0 : a ≠ 0 := by
          intro ha0
          rw [ha0, Polynomial.natDegree_zero] at had
          have := le_max_right a.natDegree b.natDegree
          omega
        exact Polynomial.leadingCoeff_ne_zero.mpr ha0
          (by rw [Polynomial.leadingCoeff, had]; exact hzero.1)
  have hz3 : ∀ u v : ZMod 3, u ^ 2 + v ^ 2 = 0 → u = 0 ∧ v = 0 := by decide
  rw [hcoeff]
  intro h0
  obtain ⟨hu0, hv0⟩ := hz3 (a.coeff d) (b.coeff d) h0
  rcases hnot_both_zero with h | h
  · exact h hu0
  · exact h hv0

private lemma zmod3_sq_add_sq_ne_zero {a b : (ZMod 3)[X]} (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 + b ^ 2 ≠ 0 :=
  fun h0 ↦ zmod3_coeff_two_mul_max_ne_zero hab (by rw [h0, Polynomial.coeff_zero])

private lemma zmod3_sq_add_sq_natDegree {a b : (ZMod 3)[X]} (hab : a ≠ 0 ∨ b ≠ 0) :
    (a ^ 2 + b ^ 2).natDegree = 2 * max a.natDegree b.natDegree := by
  refine le_antisymm ?_
    (Polynomial.le_natDegree_of_ne_zero (zmod3_coeff_two_mul_max_ne_zero hab))
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (le_max_left _ _))
  · exact Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left 2 (le_max_right _ _))

/-- Weight vector $(1, 1, X, X)$ defining a four-dimensional diagonal quadratic form over
$(\mathbb{Z}/3\mathbb{Z})(X)$. -/
noncomputable def RatFunc.zmod3FourQuadWeights : Fin 4 → RatFunc (ZMod 3) :=
  fun i ↦ if i.val < 2 then 1 else RatFunc.X

/-- Definitional unfolding of the four-dimensional weight vector
`RatFunc.zmod3FourQuadWeights`. -/
theorem RatFunc.zmod3FourQuadWeights_def :
    RatFunc.zmod3FourQuadWeights = fun i : Fin 4 ↦ if i.val < 2 then 1 else RatFunc.X :=
  rfl

/-- Entrywise evaluation of `RatFunc.zmod3FourQuadWeights` at index $i \in \mathrm{Fin}\,4$. -/
@[simp, grind =]
theorem RatFunc.zmod3FourQuadWeights_apply (i : Fin 4) :
    RatFunc.zmod3FourQuadWeights i = if i.val < 2 then 1 else RatFunc.X :=
  rfl

/-- The $0$-th weight of `RatFunc.zmod3FourQuadWeights` is $1$. -/
theorem RatFunc.zmod3FourQuadWeights_zero :
    RatFunc.zmod3FourQuadWeights 0 = 1 :=
  rfl

/-- The $1$-st weight of `RatFunc.zmod3FourQuadWeights` is $1$. -/
theorem RatFunc.zmod3FourQuadWeights_one :
    RatFunc.zmod3FourQuadWeights 1 = 1 :=
  rfl

/-- The $2$-nd weight of `RatFunc.zmod3FourQuadWeights` is $X$. -/
theorem RatFunc.zmod3FourQuadWeights_two :
    RatFunc.zmod3FourQuadWeights 2 = RatFunc.X :=
  rfl

/-- The $3$-rd weight of `RatFunc.zmod3FourQuadWeights` is $X$. -/
theorem RatFunc.zmod3FourQuadWeights_three :
    RatFunc.zmod3FourQuadWeights 3 = RatFunc.X :=
  rfl

/-- **Sharpness of Dimension Five**: Over $\mathbb{F}_3(X) = (\mathbb{Z}/3\mathbb{Z})(X)$, the
four-dimensional diagonal quadratic form $x_0^2 + x_1^2 + X x_2^2 + X x_3^2$ is anisotropic. -/
theorem RatFunc.anisotropic_weightedSumSquares_zmod3FourQuadWeights :
    (QuadraticMap.weightedSumSquares (RatFunc (ZMod 3))
      RatFunc.zmod3FourQuadWeights).Anisotropic := by
  intro x hx
  by_contra hx_ne
  let D : (ZMod 3)[X] := ∏ i : Fin 4, (x i).denom
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ RatFunc.denom_ne_zero (x i)
  have hclear : ∀ i : Fin 4,
      ∃ p : (ZMod 3)[X], algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D * x i =
        algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) p := fun i ↦
    RatFunc.exists_algebraMap_mul_eq_of_denom_dvd
      (Finset.dvd_prod_of_mem (fun j ↦ (x j).denom) (Finset.mem_univ i))
  choose p hp using hclear
  have hp_not_all_zero : ∃ i : Fin 4, p i ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx_ne
    refine ⟨i, fun hp0 ↦ hi ?_⟩
    have hmul0 : algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D * x i = 0 := by
      rw [hp i, hp0, map_zero]
    exact (mul_eq_zero.mp hmul0).resolve_left (RatFunc.algebraMap_ne_zero hD_ne)
  have hpoly_eq : p 0 ^ 2 + p 1 ^ 2 + Polynomial.X * (p 2 ^ 2 + p 3 ^ 2) = 0 := by
    apply IsFractionRing.injective (ZMod 3)[X] (RatFunc (ZMod 3))
    rw [map_zero]
    have hQ := congr_arg ((algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D ^ 2) * ·) hx
    rw [mul_zero] at hQ
    rw [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four] at hQ
    rw [RatFunc.zmod3FourQuadWeights_zero, RatFunc.zmod3FourQuadWeights_one,
      RatFunc.zmod3FourQuadWeights_two, RatFunc.zmod3FourQuadWeights_three] at hQ
    simp only [smul_eq_mul, one_mul] at hQ
    have h0 := hp 0
    have h1 := hp 1
    have h2 := hp 2
    have h3 := hp 3
    simp only [map_add, map_mul, map_pow, RatFunc.algebraMap_X]
    linear_combination (norm := ring_nf) hQ -
      ((algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D * x 0 +
          algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (p 0)) * h0) -
      ((algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D * x 1 +
          algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (p 1)) * h1) -
      (RatFunc.X * (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D * x 2 +
          algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (p 2)) * h2) -
      (RatFunc.X * (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) D * x 3 +
          algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)) (p 3)) * h3)
  by_cases h23 : p 2 ≠ 0 ∨ p 3 ≠ 0
  · have hq_ne := zmod3_sq_add_sq_ne_zero h23
    have hq_deg := zmod3_sq_add_sq_natDegree h23
    have hXq_ne : Polynomial.X * (p 2 ^ 2 + p 3 ^ 2) ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero hq_ne
    have h01_eq : p 0 ^ 2 + p 1 ^ 2 = -(Polynomial.X * (p 2 ^ 2 + p 3 ^ 2)) :=
      eq_neg_of_add_eq_zero_left hpoly_eq
    have h01_ne : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := by
      rw [h01_eq]
      exact neg_ne_zero.mpr hXq_ne
    have h01 : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨hp0, hp1⟩
      simp [hp0, hp1] at h01_ne
    have h01_deg := zmod3_sq_add_sq_natDegree h01
    have hXq_deg : (Polynomial.X * (p 2 ^ 2 + p 3 ^ 2)).natDegree =
        2 * max (p 2).natDegree (p 3).natDegree + 1 := by
      rw [mul_comm, Polynomial.natDegree_mul_X hq_ne, hq_deg]
    have hdeg_eq := congr_arg Polynomial.natDegree h01_eq
    rw [Polynomial.natDegree_neg, h01_deg, hXq_deg] at hdeg_eq
    omega
  · push Not at h23
    rcases h23 with ⟨hp2, hp3⟩
    rw [hp2, hp3] at hpoly_eq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero]
      at hpoly_eq
    have h01 : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
      rcases hp_not_all_zero with ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
      · exact absurd hp2 hi
      · exact absurd hp3 hi
    exact zmod3_sq_add_sq_ne_zero h01 hpoly_eq

/-- Non-tautology witness: there exist a finite field $\mathbb{F}_q$ and an anisotropic
four-dimensional quadratic form over $\mathbb{F}_q(X)$, showing that the dimension bound
$\dim \ge 5$ is sharp. -/
theorem RatFunc.exists_anisotropic_quadraticForm_fin_four :
    ∃ Q : QuadraticForm (RatFunc (ZMod 3)) (Fin 4 → RatFunc (ZMod 3)), Q.Anisotropic :=
  ⟨QuadraticMap.weightedSumSquares (RatFunc (ZMod 3)) RatFunc.zmod3FourQuadWeights,
    RatFunc.anisotropic_weightedSumSquares_zmod3FourQuadWeights⟩

end FourDimSharpnessCounterexample

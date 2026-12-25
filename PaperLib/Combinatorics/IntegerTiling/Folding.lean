module

public import PaperLib.Combinatorics.IntegerTiling.Cuboid

import PaperLib.Combinatorics.IntegerTiling.ArrayCoord

/-!
# Periodic Integer Tilings: Folding Templates, Cross-Scale Equivalences, and Multiscale Cuboids

This module develops the multiscale cuboid calculus for periodic integer tilings in
$\mathbb{Z}/M\mathbb{Z}$: elementary fiber polynomials $\Psi_{M/p^\nu}(X) = \Phi_p(X^{M/p^\nu})$
and fiber subsets, folding templates $T_N^M = N\mathbb{Z}/M\mathbb{Z}$ with their geometric-sum and
fiber-product factorizations modulo $X^M - 1$, the cross-scale folding equivalence between
$\Phi_N(X) \mid W(X)$, $\mathcal{T}_N^M$-nullity in $\mathbb{Z}/M\mathbb{Z}$, and $N$-nullity of
the induced multiset in $\mathbb{Z}/N\mathbb{Z}$, and multiscale cuboid criteria for consecutive and
gapped products of cyclotomic divisors.

## Main declarations

* `ZMod.scaleFiberPoly`, `ZMod.scaleFiberSet`, `ZMod.setMaskPoly_scaleFiberSet`,
  `ZMod.cyclotomic_dvd_scaleFiberPoly_iff`: elementary fiber polynomials $\Psi_{M/p^\nu}(X)$ and
  subsets $\{c(M/p^\nu) \bmod M : 0 \le c < p\}$, their cardinalities, mask polynomials, and exact
  cyclotomic divisor characterization.
* `ZMod.foldingTemplate`, `ZMod.setMaskPoly_foldingTemplate`,
  `ZMod.X_pow_sub_one_mul_setMaskPoly_foldingTemplate`,
  `ZMod.cyclotomic_dvd_setMaskPoly_foldingTemplate_iff`,
  `ZMod.X_pow_sub_one_dvd_setMaskPoly_foldingTemplate_sub_prod`,
  `ZMod.X_pow_sub_one_dvd_setMaskPoly_foldingTemplate_div_prime_pow_sub`: folding templates
  $T_N^M = N\mathbb{Z}/M\mathbb{Z}$, quotient identities, and factorizations into elementary fiber
  polynomials modulo $X^M - 1$.
* `ZMod.foldingExponents`, `ZMod.isCuboidExponents_foldingExponents`,
  `ZMod.inducedWeight_castHom_eq_sum_vadd_foldingTemplate`, `ZMod.cuboidEval_foldingTemplate_eq`,
  `ZMod.isClassicCuboid_inducedWeight_of_isCuboidOfType_foldingExponents`,
  `ZMod.exists_isCuboidOfType_foldingExponents_inducedWeight_eq`,
  `ZMod.folding_cyclotomic_dvd_maskPoly_tfae`: cross-scale folding step exponents, surjectivity of
  mod-$N$ cuboid projection, and the three-way equivalence between $\Phi_N \mid W$,
  $\mathcal{T}_N^M$-nullity, and $N$-nullity of `inducedWeight N w`.
* `ZMod.multiscaleExponents`, `ZMod.multiscale_prod_cyclotomic_dvd_iff_isCuboidTypeNull`,
  `ZMod.cyclotomic_div_prime_dvd_maskPoly_iff_isCuboidTypeNull`,
  `ZMod.cyclotomic_mul_cyclotomic_div_prime_dvd_maskPoly_iff`, `ZMod.skipExponents`,
  `ZMod.isCuboidTypeNull_of_cyclotomic_mul_cyclotomic_div_prime_sq_dvd`: multiscale cuboid
  equivalences for $\prod_{\nu=0}^\alpha \Phi_{M/p^\nu} \mid W$, the $\alpha = 1$ specializations,
  and the gapped criterion $\Phi_M \Phi_{M/p^2} \mid W$.
* `ZMod.isCuboidTypeNull_foldingTemplate_and_not_zmod_twelve`,
  `ZMod.isCuboidTypeNull_multiscale_and_not_zmod_twelve`,
  `ZMod.isCuboidTypeNull_skipExponents_and_not_zmod_twelve`: concrete `[Nontrivial]` positive and
  negative witnesses on $\mathbb{Z}/12\mathbb{Z}$.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

namespace ZMod

/-! ### Elementary Fiber Polynomials and Folding Templates -/

section FoldingTemplates

private lemma prod_cyclotomic_dvd_of_forall_dvd {S : Finset ℕ} {P : Polynomial ℤ}
    (hdvd : ∀ s ∈ S, Polynomial.cyclotomic s ℤ ∣ P) :
    (∏ s ∈ S, Polynomial.cyclotomic s ℤ) ∣ P := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hprim : ((Polynomial.cyclotomic a ℤ) * ∏ s ∈ S, Polynomial.cyclotomic s ℤ).IsPrimitive :=
      (Polynomial.cyclotomic.monic a ℤ |>.mul
        (monic_prod_of_monic _ _ fun s _ ↦ Polynomial.cyclotomic.monic s ℤ)).isPrimitive
    refine (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim).mpr ?_
    rw [Polynomial.map_mul]
    refine IsCoprime.mul_dvd ?_
      (map_dvd (Int.castRingHom ℚ) (hdvd a (Finset.mem_insert_self a S)))
      (map_dvd (Int.castRingHom ℚ) (ih fun s hs ↦ hdvd s (Finset.mem_insert_of_mem hs)))
    rw [Polynomial.map_prod]
    exact IsCoprime.prod_right fun s hs ↦ by
      simpa [Polynomial.map_cyclotomic] using
        Polynomial.cyclotomic.isCoprime_rat (show a ≠ s from fun h ↦ ha (h ▸ hs))

private lemma aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot {d : ℕ} (hd : 0 < d) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ d) (P : Polynomial ℤ) :
    Polynomial.aeval ζ P = 0 ↔ Polynomial.cyclotomic d ℤ ∣ P := by
  rw [Polynomial.cyclotomic_eq_minpoly hζ hd]
  exact ⟨fun h ↦ minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hd) h,
    fun ⟨Q, hQ⟩ ↦ by rw [hQ, map_mul, minpoly.aeval, zero_mul]⟩

private lemma cyclotomic_dvd_one_sub_X_pow_of_dvd {m s : ℕ} (hs : 0 < s) (hm : m ∣ s) :
    Polynomial.cyclotomic m ℤ ∣ 1 - (X : Polynomial ℤ) ^ s := by
  rw [← neg_sub, dvd_neg, ← prod_cyclotomic_eq_X_pow_sub_one hs ℤ]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hm, hs.ne'⟩)

/-- The elementary fiber polynomial $\Psi_{M / p^\nu}(X) := \Phi_p(X^{M / p^\nu}) \in
\mathbb{Z}[X]$. -/
noncomputable def scaleFiberPoly (M p ν : ℕ) : Polynomial ℤ :=
  (Polynomial.cyclotomic p ℤ).comp (X ^ (M / p ^ ν))

theorem scaleFiberPoly_def (M p ν : ℕ) :
    scaleFiberPoly M p ν = (Polynomial.cyclotomic p ℤ).comp (X ^ (M / p ^ ν)) := rfl

@[simp, grind =]
theorem scaleFiberPoly_zero (M p : ℕ) :
    scaleFiberPoly M p 0 = (Polynomial.cyclotomic p ℤ).comp (X ^ M) := by
  simp [scaleFiberPoly_def]

/-- Specialization of `scaleFiberPoly` at $\nu = 1$: $\Psi_{M / p}(X) = \Phi_p(X^{M/p})$. -/
theorem scaleFiberPoly_one (M p : ℕ) :
    scaleFiberPoly M p 1 = (Polynomial.cyclotomic p ℤ).comp (X ^ (M / p)) := by
  simp [scaleFiberPoly_def]

/-- Geometric-sum expansion of `scaleFiberPoly M p ν` for prime $p$. -/
theorem scaleFiberPoly_prime_eq_sum {p : ℕ} (hp : p.Prime) (M ν : ℕ) :
    scaleFiberPoly M p ν = ∑ c ∈ Finset.range p, X ^ (c * (M / p ^ ν)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [scaleFiberPoly_def, Polynomial.cyclotomic_prime ℤ p, Polynomial.sum_comp]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [pow_comp, X_comp, ← pow_mul, mul_comm]

/-- For prime $p$, $\nu \le v_p(M)$, and $s \mid M$ ($M \ne 0$), $\Phi_s(X) \mid
\Psi_{M / p^\nu}(X)$ if and only if $v_p(s) = v_p(M) + 1 - \nu$. -/
theorem cyclotomic_dvd_scaleFiberPoly_iff {M p ν s : ℕ} [NeZero M] (hp : p.Prime)
    (hν_le : ν ≤ M.factorization p) (hsM : s ∣ M) :
    Polynomial.cyclotomic s ℤ ∣ scaleFiberPoly M p ν ↔
      s.factorization p = M.factorization p + 1 - ν := by
  set α := M.factorization p + 1 - ν
  have hstep : M / p ^ ν = primeCofactor M p * p ^ (α - 1) := by
    refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos ν) ?_
    rw [Nat.div_mul_cancel ((pow_dvd_pow p hν_le).trans (Nat.ordProj_dvd M p)), mul_assoc,
      ← pow_add, show α - 1 + ν = M.factorization p by lia, primeCofactor_mul_pow_factorization]
  rw [scaleFiberPoly_def, hstep]
  exact cyclotomic_dvd_primeCofactor_fiber_iff hp (by lia) hsM
    (Nat.pos_of_dvd_of_pos hsM (NeZero.pos M))

/-- The elementary fiber subset $\{c (M / p^\nu) \bmod M : 0 \le c < p\} \subseteq
\mathbb{Z}/M\mathbb{Z}$. -/
def scaleFiberSet {M : ℕ} (p ν : ℕ) : Finset (ZMod M) :=
  (Finset.range p).image fun c ↦ ((c * (M / p ^ ν) : ℕ) : ZMod M)

theorem scaleFiberSet_def {M : ℕ} (p ν : ℕ) :
    scaleFiberSet (M := M) p ν =
      (Finset.range p).image fun c ↦ ((c * (M / p ^ ν) : ℕ) : ZMod M) := rfl

@[simp, grind =]
theorem mem_scaleFiberSet_iff {M p ν : ℕ} {x : ZMod M} :
    x ∈ scaleFiberSet p ν ↔ ∃ c < p, ((c * (M / p ^ ν) : ℕ) : ZMod M) = x := by
  simp [scaleFiberSet_def]

/-- Zero always belongs to `scaleFiberSet p ν` when $0 < p$. -/
theorem zero_mem_scaleFiberSet {M p ν : ℕ} (hp : 0 < p) : (0 : ZMod M) ∈ scaleFiberSet p ν :=
  mem_scaleFiberSet_iff.mpr ⟨0, hp, by simp⟩

@[simp, grind =]
theorem scaleFiberSet_one {M : ℕ} (p : ℕ) : scaleFiberSet (M := M) p 1 = stdFiber p := by
  simp [scaleFiberSet_def, stdFiber_def]

private lemma scaleFiberSet_injOn {M p ν : ℕ} [NeZero M] (hp : p.Prime) (hν : 1 ≤ ν)
    (hdvd : p ^ ν ∣ M) :
    Set.InjOn (fun c : ℕ ↦ ((c * (M / p ^ ν) : ℕ) : ZMod M)) (Finset.range p) := by
  have hQ_pos : 0 < M / p ^ ν :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hdvd) (pow_pos hp.pos ν)
  have hlt : ∀ c < p, c * (M / p ^ ν) < M := fun c hc ↦
    calc c * (M / p ^ ν) < p * (M / p ^ ν) := Nat.mul_lt_mul_of_pos_right hc hQ_pos
      _ ≤ p ^ ν * (M / p ^ ν) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by lia : ν ≠ 0) p)
      _ = M := Nat.mul_div_cancel' hdvd
  intro c₁ hc₁ c₂ hc₂ heq
  have hval := congrArg ZMod.val heq
  rw [val_natCast_of_lt (hlt c₁ (Finset.mem_range.mp hc₁)),
    val_natCast_of_lt (hlt c₂ (Finset.mem_range.mp hc₂))] at hval
  exact Nat.eq_of_mul_eq_mul_right hQ_pos hval

@[simp, grind =]
theorem card_scaleFiberSet {M p ν : ℕ} [NeZero M] (hp : p.Prime) (hν : 1 ≤ ν)
    (hdvd : p ^ ν ∣ M) : (scaleFiberSet (M := M) p ν).card = p := by
  rw [scaleFiberSet_def, Finset.card_image_of_injOn (scaleFiberSet_injOn hp hν hdvd),
    Finset.card_range]

/-- When $p$ is prime, $\nu \ge 1$, and $p^\nu \mid M$ ($M \ne 0$), `scaleFiberSet p ν` has mask
polynomial `scaleFiberPoly M p ν`. -/
theorem setMaskPoly_scaleFiberSet {M p ν : ℕ} [NeZero M] (hp : p.Prime) (hν : 1 ≤ ν)
    (hdvd : p ^ ν ∣ M) : setMaskPoly (scaleFiberSet (M := M) p ν) = scaleFiberPoly M p ν := by
  have hQ_pos : 0 < M / p ^ ν :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hdvd) (pow_pos hp.pos ν)
  have hlt : ∀ c < p, c * (M / p ^ ν) < M := fun c hc ↦
    calc c * (M / p ^ ν) < p * (M / p ^ ν) := Nat.mul_lt_mul_of_pos_right hc hQ_pos
      _ ≤ p ^ ν * (M / p ^ ν) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by lia : ν ≠ 0) p)
      _ = M := Nat.mul_div_cancel' hdvd
  rw [setMaskPoly_def, scaleFiberSet_def, Finset.sum_image (scaleFiberSet_injOn hp hν hdvd),
    scaleFiberPoly_prime_eq_sum hp]
  exact Finset.sum_congr rfl fun c hc ↦ by rw [val_natCast_of_lt (hlt c (Finset.mem_range.mp hc))]

/-- The folding template $T_N^M := N\mathbb{Z}/M\mathbb{Z} = \Lambda(0, N) \subseteq
\mathbb{Z}/M\mathbb{Z}$. -/
def foldingTemplate {M : ℕ} [NeZero M] (N : ℕ) : Finset (ZMod M) := grid 0 N

theorem foldingTemplate_def {M : ℕ} [NeZero M] (N : ℕ) :
    foldingTemplate (M := M) N = grid 0 N := rfl

@[simp, grind =]
theorem mem_foldingTemplate_iff {M N : ℕ} [NeZero M] {x : ZMod M} :
    x ∈ foldingTemplate N ↔ ∃ y : ZMod M, (N : ZMod M) * y = x := by
  simp [foldingTemplate_def, eq_comm]

/-- Zero always belongs to `foldingTemplate N`. -/
theorem zero_mem_foldingTemplate {M : ℕ} [NeZero M] (N : ℕ) :
    (0 : ZMod M) ∈ foldingTemplate N :=
  mem_foldingTemplate_iff.mpr ⟨0, mul_zero _⟩

@[simp, grind =]
theorem card_foldingTemplate {M N : ℕ} [NeZero M] (hN : N ∣ M) :
    (foldingTemplate (M := M) N).card = M / N := by
  rw [foldingTemplate_def, card_grid 0 hN]

/-- Translating `foldingTemplate N` by $x \in \mathbb{Z}/M\mathbb{Z}$ yields `grid x N`. -/
theorem vadd_foldingTemplate_eq_grid {M : ℕ} [NeZero M] (N : ℕ) (x : ZMod M) :
    x +ᵥ foldingTemplate N = grid x N := by
  ext y; simp only [Finset.mem_vadd_finset, mem_foldingTemplate_iff, mem_grid_iff, vadd_eq_add]
  exact ⟨fun ⟨_, ⟨z, rfl⟩, h⟩ ↦ ⟨z, h.symm⟩,
    fun ⟨z, h⟩ ↦ ⟨(N : ZMod M) * z, ⟨z, rfl⟩, h.symm⟩⟩

@[simp, grind =]
theorem foldingTemplate_self (M : ℕ) [NeZero M] :
    foldingTemplate (M := M) M = {0} := by
  ext x; simp [eq_comm]

@[simp, grind =]
theorem foldingTemplate_one (M : ℕ) [NeZero M] :
    foldingTemplate (M := M) 1 = Finset.univ := by
  ext x; simp only [mem_foldingTemplate_iff, Nat.cast_one, one_mul, Finset.mem_univ, iff_true]
  exact ⟨x, rfl⟩

/-- Explicit geometric-sum formula $T_N^M(X) = \sum_{j=0}^{M/N - 1} X^{jN}$ for $N \mid M$. -/
theorem setMaskPoly_foldingTemplate {M N : ℕ} [NeZero M] (hN : N ∣ M) :
    setMaskPoly (foldingTemplate (M := M) N) = ∑ j ∈ Finset.range (M / N), X ^ (j * N) := by
  have hN_pos : 0 < N := Nat.pos_of_dvd_of_pos hN (NeZero.pos M)
  have hlt : ∀ j < M / N, j * N < M := fun j hj ↦
    (Nat.mul_lt_mul_of_pos_right hj hN_pos).trans_eq (Nat.div_mul_cancel hN)
  have hinj : Set.InjOn (fun j : ℕ ↦ ((j * N : ℕ) : ZMod M)) (Finset.range (M / N)) :=
    fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hval := congrArg ZMod.val heq
      rw [val_natCast_of_lt (hlt j₁ (Finset.mem_range.mp hj₁)),
        val_natCast_of_lt (hlt j₂ (Finset.mem_range.mp hj₂))] at hval
      exact Nat.eq_of_mul_eq_mul_right hN_pos hval
  have himg : ((Finset.range (M / N)).image fun j ↦ ((j * N : ℕ) : ZMod M)) =
      foldingTemplate (M := M) N := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr fun j _ ↦
      mem_foldingTemplate_iff.mpr ⟨(j : ZMod M), by rw [← Nat.cast_mul, mul_comm]⟩) ?_
    rw [card_foldingTemplate hN, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [← himg, setMaskPoly_def, Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [val_natCast_of_lt (hlt j (Finset.mem_range.mp hj))]

/-- Polynomial quotient identity $(X^N - 1)\,T_N^M(X) = X^M - 1$ for $N \mid M$. -/
theorem X_pow_sub_one_mul_setMaskPoly_foldingTemplate {M N : ℕ} [NeZero M] (hN : N ∣ M) :
    ((X : Polynomial ℤ) ^ N - 1) * setMaskPoly (foldingTemplate (M := M) N) = X ^ M - 1 := by
  have hgeom : ∀ k : ℕ, ((X : Polynomial ℤ) ^ N - 1) * ∑ j ∈ Finset.range k, X ^ (j * N) =
      X ^ (k * N) - 1 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_mul, pow_add]; ring
  rw [setMaskPoly_foldingTemplate hN, hgeom, Nat.div_mul_cancel hN]

/-- For $N \mid M$ and $d \mid M$ ($M, N \ne 0$), $\Phi_d(X) \mid T_N^M(X)$ if and only if
$d \nmid N$. -/
theorem cyclotomic_dvd_setMaskPoly_foldingTemplate_iff {M N d : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) (hd : d ∣ M) :
    Polynomial.cyclotomic d ℤ ∣ setMaskPoly (foldingTemplate (M := M) N) ↔ ¬ d ∣ N := by
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (NeZero.pos M)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  rw [← aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd_pos hζ]
  constructor
  · intro hT hdN
    have hζN : ζ ^ N = 1 := (hζ.pow_eq_one_iff_dvd N).mpr hdN
    rw [setMaskPoly_foldingTemplate hN, map_sum, Finset.sum_congr rfl fun j _ ↦
      show aeval ζ ((X : Polynomial ℤ) ^ (j * N)) = (1 : ℂ) by
        rw [map_pow, aeval_X, mul_comm, pow_mul, hζN, one_pow]] at hT
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_eq_zero] at hT
    have hMN : 0 < M / N := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hN) (NeZero.pos N)
    exact hMN.ne' hT
  · intro hdN
    have hmul := congrArg (aeval ζ) (X_pow_sub_one_mul_setMaskPoly_foldingTemplate hN)
    rw [map_mul, map_sub, map_pow, aeval_X, map_one, map_sub, map_pow, aeval_X, map_one,
      (hζ.pow_eq_one_iff_dvd M).mpr hd, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (mt (hζ.pow_eq_one_iff_dvd N).mp hdN))

/-- Factorization of `setMaskPoly (foldingTemplate N)` into `scaleFiberPoly` modulo $X^M - 1$. -/
theorem X_pow_sub_one_dvd_setMaskPoly_foldingTemplate_sub_prod {M N : ℕ} [NeZero M]
    (hN : N ∣ M) :
    (X ^ M - 1 : Polynomial ℤ) ∣
      setMaskPoly (foldingTemplate (M := M) N) -
        ∏ p ∈ (M / N).primeFactors,
          ∏ ν ∈ Finset.Icc 1 (M.factorization p - N.factorization p), scaleFiberPoly M p ν := by
  have hN_pos : 0 < N := Nat.pos_of_dvd_of_pos hN (NeZero.pos M)
  have : NeZero N := ⟨hN_pos.ne'⟩
  set K := M / N
  have hK_pos : 0 < K := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hN) hN_pos
  set P : Polynomial ℤ := ∏ p ∈ K.primeFactors,
    ∏ ν ∈ Finset.Icc 1 (M.factorization p - N.factorization p), scaleFiberPoly M p ν
  rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
  refine prod_cyclotomic_dvd_of_forall_dvd fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_dvd : d ∣ M := Nat.dvd_of_mem_divisors hd
  set ζ := Complex.exp (2 * Real.pi * Complex.I / d)
  have hζ : IsPrimitiveRoot ζ d := Complex.isPrimitiveRoot_exp d hd_pos.ne'
  rw [← aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd_pos hζ]
  by_cases hdN : d ∣ N
  · have hζN : ζ ^ N = 1 := (hζ.pow_eq_one_iff_dvd N).mpr hdN
    have haeval_T : aeval ζ (setMaskPoly (foldingTemplate (M := M) N)) = (K : ℂ) := by
      rw [setMaskPoly_foldingTemplate hN, map_sum, Finset.sum_congr rfl fun j _ ↦
        show aeval ζ ((X : Polynomial ℤ) ^ (j * N)) = (1 : ℂ) by
          rw [map_pow, aeval_X, mul_comm, pow_mul, hζN, one_pow]]
      simp [K]
    have haeval_P : aeval ζ P = (K : ℂ) := by
      dsimp [P]; rw [map_prod]
      have hfac_prod : ∏ p ∈ K.primeFactors, p ^ K.factorization p = K := by
        have h := Nat.prod_factorization_pow_eq_self hK_pos.ne'
        rwa [Finsupp.prod, Nat.support_factorization] at h
      have hterm : ∀ p ∈ K.primeFactors,
          aeval ζ (∏ ν ∈ Finset.Icc 1 (M.factorization p - N.factorization p),
            scaleFiberPoly M p ν) = (p : ℂ) ^ K.factorization p := fun p hp ↦ by
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hKf : K.factorization p = M.factorization p - N.factorization p := by
          rw [Nat.factorization_div hN, Finsupp.tsub_apply]
        rw [map_prod, ← hKf, Finset.prod_congr rfl fun ν hν ↦
          show aeval ζ (scaleFiberPoly M p ν) = (p : ℂ) by
            have hpν_K : p ^ ν ∣ K :=
              (pow_dvd_pow p (Finset.mem_Icc.mp hν).2).trans (Nat.ordProj_dvd K p)
            have hpν_N : p ^ ν * N ∣ M := by
              rw [← Nat.div_mul_cancel hN]; exact mul_dvd_mul_right hpν_K N
            have hd_step : d ∣ M / p ^ ν :=
              hdN.trans (Nat.dvd_div_of_mul_dvd (mul_comm N (p ^ ν) ▸ hpν_N))
            have hζ_step : ζ ^ (M / p ^ ν) = 1 := (hζ.pow_eq_one_iff_dvd _).mpr hd_step
            rw [scaleFiberPoly_prime_eq_sum hp_prime, map_sum, Finset.sum_congr rfl fun c _ ↦
              show aeval ζ ((X : Polynomial ℤ) ^ (c * (M / p ^ ν))) = (1 : ℂ) by
                rw [map_pow, aeval_X, mul_comm, pow_mul, hζ_step, one_pow]]
            simp]
        simp
      rw [Finset.prod_congr rfl hterm]
      simp_rw [← Nat.cast_pow]
      rw [← Nat.cast_prod (f := fun p ↦ p ^ K.factorization p), hfac_prod]
    rw [map_sub, haeval_T, haeval_P, sub_self]
  · have haeval_T : aeval ζ (setMaskPoly (foldingTemplate (M := M) N)) = 0 :=
      (aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd_pos hζ _).mpr
        ((cyclotomic_dvd_setMaskPoly_foldingTemplate_iff hN hd_dvd).mpr hdN)
    have hex_p : ∃ p, N.factorization p < d.factorization p := by
      by_contra hle; push Not at hle
      exact hdN ((Nat.factorization_le_iff_dvd hd_pos.ne' hN_pos.ne').mp (Finsupp.le_def.mpr hle))
    obtain ⟨p, hp_lt⟩ := hex_p
    have hd_le_M : d.factorization p ≤ M.factorization p :=
      (Nat.factorization_le_iff_dvd hd_pos.ne' (NeZero.ne M)).mpr hd_dvd p
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors
      (by rw [← Nat.support_factorization (n := d), Finsupp.mem_support_iff]; lia)
    have hpK : p ∈ K.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div hN,
        Finsupp.tsub_apply]; lia
    set ν := M.factorization p + 1 - d.factorization p
    have hdvd_ν : Polynomial.cyclotomic d ℤ ∣ scaleFiberPoly M p ν :=
      (cyclotomic_dvd_scaleFiberPoly_iff hp_prime (by lia) hd_dvd).mpr (by lia)
    have hdvd_P : Polynomial.cyclotomic d ℤ ∣ P :=
      (hdvd_ν.trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by lia, by lia⟩))).trans
        (Finset.dvd_prod_of_mem _ hpK)
    rw [map_sub, haeval_T,
      (aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot hd_pos hζ P).mpr hdvd_P, sub_self]

/-- Step factorization of `foldingTemplate` when dividing $d \mid M$ ($p^{v_p(M)} \mid d$) by
$p^\alpha$ ($1 \le \alpha \le v_p(M)$). -/
theorem X_pow_sub_one_dvd_setMaskPoly_foldingTemplate_div_prime_pow_sub {M d p α : ℕ} [NeZero M]
    (hp : p.Prime) (hdM : d ∣ M) (hp_max : p ^ M.factorization p ∣ d) (hα : 1 ≤ α)
    (hα_le : α ≤ M.factorization p) :
    (X ^ M - 1 : Polynomial ℤ) ∣
      setMaskPoly (foldingTemplate (M := M) (d / p ^ α)) -
        setMaskPoly (foldingTemplate (M := M) d) *
          ∏ ν ∈ Finset.Icc 1 α, scaleFiberPoly M p ν := by
  have hd_ne : d ≠ 0 := (Nat.pos_of_dvd_of_pos hdM (NeZero.pos M)).ne'
  have hpα_d : p ^ α ∣ d := (pow_dvd_pow p hα_le).trans hp_max
  have hd'_M : d / p ^ α ∣ M := (Nat.div_dvd_of_dvd hpα_d).trans hdM
  have hd_fac_p : d.factorization p = M.factorization p := le_antisymm
    ((Nat.factorization_le_iff_dvd hd_ne (NeZero.ne M)).mpr hdM p)
    ((hp.pow_dvd_iff_le_factorization hd_ne).mp hp_max)
  have hp_not_Md : p ∉ (M / d).primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, Nat.factorization_div hdM,
      Finsupp.tsub_apply, hd_fac_p]; simp
  have hquot_eq : M / (d / p ^ α) = M / d * p ^ α := by
    refine Nat.eq_of_mul_eq_mul_right
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd_ne) hpα_d) (pow_pos hp.pos α)) ?_
    rw [Nat.div_mul_cancel hd'_M, mul_assoc, Nat.mul_div_cancel' hpα_d, Nat.div_mul_cancel hdM]
  have hpf_eq : (M / (d / p ^ α)).primeFactors = insert p (M / d).primeFactors := by
    have hMd_ne : M / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hdM) (Nat.pos_of_ne_zero hd_ne)).ne'
    rw [hquot_eq, Nat.primeFactors_mul hMd_ne (pow_ne_zero α hp.ne_zero),
      Nat.primeFactors_pow p (by lia : α ≠ 0), hp.primeFactors, Finset.union_comm,
      Finset.singleton_union]
  have hprod_eq : (∏ q ∈ (M / (d / p ^ α)).primeFactors,
        ∏ ν ∈ Finset.Icc 1 (M.factorization q - (d / p ^ α).factorization q),
          scaleFiberPoly M q ν) =
      (∏ q ∈ (M / d).primeFactors,
        ∏ ν ∈ Finset.Icc 1 (M.factorization q - d.factorization q), scaleFiberPoly M q ν) *
        ∏ ν ∈ Finset.Icc 1 α, scaleFiberPoly M p ν := by
    rw [hpf_eq, Finset.prod_insert hp_not_Md, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqp : p ≠ q := fun h ↦ hp_not_Md (h ▸ hq)
      have hfq : (d / p ^ α).factorization q = d.factorization q := by
        rw [Nat.factorization_div hpα_d, Finsupp.tsub_apply, hp.factorization_pow,
          Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hqp, Nat.sub_zero]
      rw [hfq]
    · have hfp : M.factorization p - (d / p ^ α).factorization p = α := by
        rw [Nat.factorization_div hpα_d, Finsupp.tsub_apply, hd_fac_p, hp.factorization_pow,
          Finsupp.single_eq_same]; lia
      rw [hfp]
  have h1 := X_pow_sub_one_dvd_setMaskPoly_foldingTemplate_sub_prod hd'_M
  have h2 := dvd_mul_of_dvd_left (X_pow_sub_one_dvd_setMaskPoly_foldingTemplate_sub_prod hdM)
    (∏ ν ∈ Finset.Icc 1 α, scaleFiberPoly M p ν)
  rw [hprod_eq] at h1; simpa [sub_mul] using dvd_sub h1 h2

end FoldingTemplates

/-! ### Cross-Scale Folding Equivalence -/

section FoldingEquivalence

/-- The cross-scale folding step-exponent function $\delta_N^M(p) = v_p(M) - v_p(N) + 1$ for
$p \in \mathrm{primeFactors}(N)$ and $0$ otherwise. -/
def foldingExponents (M N p : ℕ) : ℕ :=
  if p ∈ N.primeFactors then M.factorization p - N.factorization p + 1 else 0

theorem foldingExponents_def (M N p : ℕ) :
    foldingExponents M N p =
      if p ∈ N.primeFactors then M.factorization p - N.factorization p + 1 else 0 := rfl

@[simp, grind =]
theorem foldingExponents_apply (M N p : ℕ) :
    foldingExponents M N p =
      if p ∈ N.primeFactors then M.factorization p - N.factorization p + 1 else 0 := rfl

@[simp, grind =]
theorem activePrimes_foldingExponents {M N : ℕ} [NeZero M] (hN : N ∣ M) :
    activePrimes M (foldingExponents M N) = N.primeFactors := by
  ext p; simp only [mem_activePrimes_iff, foldingExponents_apply]
  exact ⟨fun ⟨_, hne⟩ ↦ by_contra fun hpN ↦ by simp [hpN] at hne, fun hpN ↦
    ⟨Nat.primeFactors_mono hN (NeZero.ne M) hpN, by simp [hpN]⟩⟩

/-- The folding step-exponent function satisfies $\delta_N^M(p) \le v_p(M)$ whenever
$N \mid M$ ($M \ne 0$). -/
theorem isCuboidExponents_foldingExponents {M N : ℕ} [NeZero M] (hN : N ∣ M) :
    IsCuboidExponents M (foldingExponents M N) := by
  rw [isCuboidExponents_iff]
  intro p
  rw [foldingExponents_apply]; split_ifs with hp
  · have hp_pos : 1 ≤ N.factorization p := Nat.Prime.factorization_pos_of_dvd
      (Nat.prime_of_mem_primeFactors hp) (Nat.mem_primeFactors.mp hp).2.2
      (Nat.dvd_of_mem_primeFactors hp)
    have hle := (Nat.factorization_le_iff_dvd (Nat.mem_primeFactors.mp hp).2.2 (NeZero.ne M)).mpr
      hN p
    lia
  · exact Nat.zero_le _

@[simp, grind =]
theorem foldingExponents_self (M : ℕ) : foldingExponents M M = classicCuboidExponents M := by
  ext p; simp [foldingExponents_apply, classicCuboidExponents_apply]

/-- Pointwise folding identity $\mathbb{W}^N_N[x \bmod N] = \mathbb{W}^M_M[x * T_N^M]$. -/
theorem inducedWeight_castHom_eq_sum_vadd_foldingTemplate {M N : ℕ} [NeZero M]
    (hN : N ∣ M) (w : ZMod M → ℤ) (x : ZMod M) :
    inducedWeight N w (ZMod.castHom hN (ZMod N) x) = ∑ y ∈ x +ᵥ foldingTemplate N, w y := by
  rw [vadd_foldingTemplate_eq_grid, grid_eq_filter_castHom x hN, inducedWeight_eq_sum_castHom hN]

/-- Cross-scale cuboid folding identity $\mathbb{W}^M_M[C * T_N^M] = \mathbb{W}^N_N[C^N]$. -/
theorem cuboidEval_foldingTemplate_eq {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (w C : ZMod M → ℤ) :
    cuboidEval M (setWeight (foldingTemplate N)) w C =
      cuboidEval N (setWeight ({0} : Finset (ZMod N))) w (inducedWeight N C) := by
  classical
  rw [cuboidEval_def, cuboidEval_setWeight_singleton_zero,
    weightConv_comm C (setWeight (foldingTemplate N))]
  simp_rw [inducedWeight_self, weightConv_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hlhs : (∑ y : ZMod M, ∑ z : ZMod M,
        w z * (setWeight (foldingTemplate N) (z - y) * C y)) =
      ∑ y : ZMod M, C y * inducedWeight N w (ZMod.castHom hN (ZMod N) y) := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [inducedWeight_castHom_eq_sum_vadd_foldingTemplate hN, Finset.mul_sum]
    have hmem : ∀ z : ZMod M, z - y ∈ foldingTemplate N ↔ z ∈ y +ᵥ foldingTemplate N := fun z ↦
      ⟨fun h ↦ Finset.mem_vadd_finset.mpr ⟨z - y, h, add_sub_cancel _ _⟩,
        fun h ↦ by rcases Finset.mem_vadd_finset.mp h with ⟨a, ha, rfl⟩; simpa using ha⟩
    simp_rw [setWeight_apply, hmem, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_mem, Finset.univ_inter]
    exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
  rw [hlhs]
  let π := ZMod.castHom hN (ZMod N)
  rw [← Finset.sum_fiberwise_of_maps_to (g := π) (fun x _ ↦ Finset.mem_univ (π x))]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hfiber : (∑ x ∈ Finset.univ.filter (fun x ↦ π x = y),
      C x * inducedWeight N w (π x)) =
      (∑ x ∈ Finset.univ.filter (fun x ↦ π x = y), C x) * inducedWeight N w y := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
  rw [hfiber, mul_comm, ← inducedWeight_eq_sum_castHom hN]

/-- Folding evaluation of a point indicator `{x}` reduces to the induced weight at $x \bmod N$. -/
theorem cuboidEval_foldingTemplate_singleton {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (w : ZMod M → ℤ) (x : ZMod M) :
    cuboidEval M (setWeight (foldingTemplate N)) w (setWeight ({x} : Finset (ZMod M))) =
      inducedWeight N w (ZMod.castHom hN (ZMod N) x) := by
  classical
  rw [cuboidEval_foldingTemplate_eq hN, cuboidEval_setWeight_singleton_zero]
  have hind : inducedWeight N (setWeight ({x} : Finset (ZMod M))) =
      setWeight ({ZMod.castHom hN (ZMod N) x} : Finset (ZMod N)) := by
    ext z; rw [inducedWeight_eq_sum_castHom hN, setWeight_apply]; simp only [Finset.mem_singleton]
    by_cases hz : z = ZMod.castHom hN (ZMod N) x
    · subst hz; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_eq_single x]
      · simp [setWeight_apply]
      · intro y _ hyx; simp [setWeight_apply, hyx]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      exact Finset.sum_eq_zero fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hz (h ▸ (Finset.mem_filter.mp hy).2.symm)
        simp [setWeight_apply, hyx]
  rw [hind, Finset.sum_eq_single (ZMod.castHom hN (ZMod N) x)]
  · simp [setWeight_apply]
  · intro z _ hzx
    rw [setWeight_apply]; simp only [Finset.mem_singleton]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hzx, mul_zero]
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

private lemma div_pow_foldingExponents_eq {M N p : ℕ} [NeZero M] (hN : N ∣ M)
    (hp : p ∈ N.primeFactors) :
    M / p ^ foldingExponents M N p = (N / p) * primeCofactor (M / N) p := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hfold : foldingExponents M N p = (M / N).factorization p + 1 := by
    rw [foldingExponents_apply, ite_eq_left_iff.mpr fun h ↦ absurd hp h, Nat.factorization_div hN,
      Finsupp.tsub_apply]
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hp_prime.pos (foldingExponents M N p)) ?_
  rw [Nat.div_mul_cancel ((isCuboidExponents_foldingExponents hN).pow_dvd p), hfold, pow_succ]
  calc M = (M / N) * N := (Nat.div_mul_cancel hN).symm
    _ = (p ^ (M / N).factorization p * primeCofactor (M / N) p) * (N / p * p) := by
        rw [pow_factorization_mul_primeCofactor, Nat.div_mul_cancel hpN]
    _ = (N / p * primeCofactor (M / N) p) * (p ^ (M / N).factorization p * p) := by ring

/-- Reducing a $\mathcal{T}_N^M$-cuboid modulo $N$ yields a classic $N$-cuboid in
$\mathbb{Z}/N\mathbb{Z}$. -/
theorem isClassicCuboid_inducedWeight_of_isCuboidOfType_foldingExponents {M N : ℕ} [NeZero M]
    [NeZero N] (hN : N ∣ M) {Δ : ZMod M → ℤ} (hΔ : IsCuboidOfType (foldingExponents M N) Δ) :
    IsClassicCuboid (inducedWeight N Δ) := by
  have : NeZero (M / N) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hN) (NeZero.pos N)).ne'⟩
  rcases hΔ with ⟨c, d, hgcd, rfl⟩
  rw [isClassicCuboid_iff, inducedWeight_cuboidWeight hN, activePrimes_foldingExponents hN]
  refine ⟨ZMod.castHom hN (ZMod N) c, fun p ↦ ZMod.castHom hN (ZMod N) (d p),
    fun p hp ↦ ?_, by rw [activePrimes_classicCuboidExponents]⟩
  rw [activePrimes_classicCuboidExponents] at hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  simp only [classicCuboidExponents_apply, hp, ↓reduceIte, pow_one]
  rw [← natCast_val_eq_castHom hN (d p), val_natCast]
  conv_lhs => rw [← Nat.gcd_rec, Nat.gcd_comm, ← Nat.gcd_eq_right hN, ← Nat.gcd_assoc,
    hgcd p (by rwa [activePrimes_foldingExponents hN]), div_pow_foldingExponents_eq hN hp]
  conv_lhs => arg 2; rw [← Nat.div_mul_cancel hpN]
  rw [Nat.gcd_mul_left, (coprime_primeCofactor_prime hp_prime).gcd_eq_one, mul_one]

/-- Surjectivity of the mod-$N$ projection from $\mathcal{T}_N^M$-cuboids to classic
$N$-cuboids. -/
theorem exists_isCuboidOfType_foldingExponents_inducedWeight_eq {M N : ℕ} [NeZero M] [NeZero N]
    (hN : N ∣ M) {Δ' : ZMod N → ℤ} (hΔ' : IsClassicCuboid Δ') :
    ∃ Δ : ZMod M → ℤ, IsCuboidOfType (foldingExponents M N) Δ ∧ inducedWeight N Δ = Δ' := by
  have : NeZero (M / N) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hN) (NeZero.pos N)).ne'⟩
  rcases hΔ' with ⟨c', d', hgcd', rfl⟩
  rw [activePrimes_classicCuboidExponents] at hgcd' ⊢
  let d : ℕ → ZMod M := fun p ↦
    if hp : p ∈ N.primeFactors then
      let u_p : (ZMod p)ˣ := ZMod.unitOfCoprime (primeCofactor (M / N) p)
        (coprime_primeCofactor_prime (Nat.prime_of_mem_primeFactors hp))
      let r'_p : ℕ := (d' p).val / (N / p)
      let k_p : ℕ := (((r'_p : ZMod p) * ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p) : ZMod p).val)
      ((k_p * (M / p ^ foldingExponents M N p) : ℕ) : ZMod M)
    else 0
  refine ⟨cuboidWeight N.primeFactors (c'.val : ZMod M) d, ?_, ?_⟩
  · rw [isCuboidOfType_iff, activePrimes_foldingExponents hN]
    refine ⟨(c'.val : ZMod M), d, fun p hp ↦ ?_, rfl⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have : Fact p.Prime := ⟨hp_prime⟩
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have hgcd_p : Nat.gcd (d' p).val N = N / p := by
      simpa [classicCuboidExponents_apply, hp] using hgcd' p hp
    set u_p : (ZMod p)ˣ :=
      ZMod.unitOfCoprime (primeCofactor (M / N) p) (coprime_primeCofactor_prime hp_prime)
    set r'_p : ℕ := (d' p).val / (N / p)
    have hr'_dvd : N / p ∣ (d' p).val := hgcd_p ▸ Nat.gcd_dvd_left _ _
    have hr'_cop : r'_p.Coprime p := by
      have hmul_val : r'_p * (N / p) = (d' p).val := Nat.div_mul_cancel hr'_dvd
      have hgcd1 : Nat.gcd r'_p p * (N / p) = 1 * (N / p) := by
        calc Nat.gcd r'_p p * (N / p) = Nat.gcd (r'_p * (N / p)) (p * (N / p)) :=
            (Nat.gcd_mul_right r'_p (N / p) p).symm
          _ = Nat.gcd (d' p).val N := by rw [hmul_val, Nat.mul_div_cancel' hpN]
          _ = 1 * (N / p) := by rw [hgcd_p, one_mul]
      exact Nat.eq_of_mul_eq_mul_right
        (Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hpN) hp_prime.pos) hgcd1
    set k_p : ℕ := (((r'_p : ZMod p) * ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p) : ZMod p).val)
    have hinv : ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p) * (u_p : ZMod p) = 1 := by
      exact_mod_cast Units.inv_mul u_p
    have hk_cop : k_p.Coprime p := Nat.Coprime.symm (hp_prime.coprime_iff_not_dvd.mpr fun hpk ↦ by
      have hk0 : ((r'_p : ZMod p) * ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p) : ZMod p) = 0 := by
        rw [← natCast_zmod_val ((r'_p : ZMod p) * ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p))]
        exact (ZMod.natCast_eq_zero_iff k_p p).mpr hpk
      have hr0 : (r'_p : ZMod p) = 0 := by
        calc (r'_p : ZMod p)
            = ((r'_p : ZMod p) * ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p)) * (u_p : ZMod p) := by
                rw [mul_assoc, hinv, mul_one]
          _ = 0 := by rw [hk0, zero_mul]
      have hp_dvd_r : p ∣ r'_p := (ZMod.natCast_eq_zero_iff r'_p p).mp hr0
      exact hp_prime.ne_one (Nat.dvd_one.mp (hr'_cop ▸ Nat.dvd_gcd hp_dvd_r dvd_rfl)))
    set S := M / p ^ foldingExponents M N p
    have hM_S : M = p ^ foldingExponents M N p * S :=
      (Nat.mul_div_cancel' ((isCuboidExponents_foldingExponents hN).pow_dvd p)).symm
    have hd_val : (d p).val = (k_p * S) % M := by
      simp only [d, hp, ↓reduceDIte, val_natCast]; rfl
    rw [hd_val, ← Nat.gcd_rec, Nat.gcd_comm, hM_S, Nat.gcd_mul_right,
      (hk_cop.pow_right _).gcd_eq_one, one_mul]
  · rw [inducedWeight_cuboidWeight hN, map_natCast, natCast_zmod_val]
    refine cuboidWeight_congr c' fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpN : p ∣ N := Nat.dvd_of_mem_primeFactors hp
    have : NeZero p := ⟨hp_prime.ne_zero⟩
    have hgcd_p : Nat.gcd (d' p).val N = N / p := by
      simpa [classicCuboidExponents_apply, hp] using hgcd' p hp
    have hr'_dvd : N / p ∣ (d' p).val := hgcd_p ▸ Nat.gcd_dvd_left _ _
    set u_p : (ZMod p)ˣ :=
      ZMod.unitOfCoprime (primeCofactor (M / N) p) (coprime_primeCofactor_prime hp_prime)
    set r'_p : ℕ := (d' p).val / (N / p)
    set k_p : ℕ := (((r'_p : ZMod p) * ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p) : ZMod p).val)
    have hinv : ((u_p⁻¹ : (ZMod p)ˣ) : ZMod p) * (u_p : ZMod p) = 1 := by
      exact_mod_cast Units.inv_mul u_p
    have hu_coe : (primeCofactor (M / N) p : ZMod p) = (u_p : ZMod p) :=
      (ZMod.coe_unitOfCoprime (primeCofactor (M / N) p) (coprime_primeCofactor_prime hp_prime)).symm
    have hcast_r : ((k_p * primeCofactor (M / N) p : ℕ) : ZMod p) = (r'_p : ZMod p) := by
      rw [Nat.cast_mul, natCast_zmod_val, hu_coe, mul_assoc, hinv, mul_one]
    have hmod_r : (k_p * primeCofactor (M / N) p) % p = r'_p % p := by
      rw [ZMod.natCast_eq_natCast_iff] at hcast_r
      exact hcast_r
    obtain ⟨t₁, t₂, ht⟩ : ∃ t₁ t₂ : ℕ,
        p * t₁ + (k_p * primeCofactor (M / N) p) = p * t₂ + r'_p := by
      refine ⟨r'_p / p, (k_p * primeCofactor (M / N) p) / p, ?_⟩
      have h1 := Nat.div_add_mod (k_p * primeCofactor (M / N) p) p
      have h2 := Nat.div_add_mod r'_p p
      lia
    have hmul_N : p * t₁ * (N / p) + k_p * (M / p ^ foldingExponents M N p) =
        p * t₂ * (N / p) + (d' p).val := by
      rw [div_pow_foldingExponents_eq hN hp]
      calc p * t₁ * (N / p) + k_p * (N / p * primeCofactor (M / N) p)
          = (p * t₁ + k_p * primeCofactor (M / N) p) * (N / p) := by ring
        _ = (p * t₂ + r'_p) * (N / p) := by rw [ht]
        _ = p * t₂ * (N / p) + r'_p * (N / p) := by ring
        _ = p * t₂ * (N / p) + (d' p).val := by rw [Nat.div_mul_cancel hr'_dvd]
    have hcast_eq := congrArg (Nat.cast : ℕ → ZMod N) hmul_N
    simp only [Nat.cast_add,
      show ((p * t₁ * (N / p) : ℕ) : ZMod N) = 0 from by
        rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm, ← Nat.cast_mul,
          Nat.mul_div_cancel' hpN, natCast_self, zero_mul],
      show ((p * t₂ * (N / p) : ℕ) : ZMod N) = 0 from by
        rw [Nat.cast_mul, Nat.cast_mul, mul_right_comm, ← Nat.cast_mul,
          Nat.mul_div_cancel' hpN, natCast_self, zero_mul],
      zero_add, natCast_zmod_val] at hcast_eq
    simpa only [d, hp, ↓reduceDIte, map_natCast] using hcast_eq

/-- **Folding Equivalence Across Scales $N \mid M$**: $\Phi_N(X) \mid W(X)$,
$\mathcal{T}_N^M$-nullity of $w$, and $N$-nullity of `inducedWeight N w` are equivalent. -/
theorem folding_cyclotomic_dvd_maskPoly_tfae {M N : ℕ} [NeZero M] [NeZero N] (hN : N ∣ M)
    (w : ZMod M → ℤ) :
    [Polynomial.cyclotomic N ℤ ∣ maskPoly w,
      IsCuboidTypeNull M (foldingExponents M N) (setWeight (foldingTemplate N)) w,
      IsCuboidNull N (inducedWeight N w)].TFAE := by
  tfae_have 1 ↔ 3 := by
    rw [cyclotomic_dvd_maskPoly_iff_isCuboidNull hN, isCuboidNull_iff, isCuboidNull_iff,
      isCuboidTypeNull_inducedWeight_iff]
  tfae_have 3 → 2 := fun hw Δ hΔ ↦ by
    rw [cuboidEval_foldingTemplate_eq hN, ← cuboidEval_inducedWeight]
    exact hw _ (isClassicCuboid_inducedWeight_of_isCuboidOfType_foldingExponents hN hΔ)
  tfae_have 2 → 3 := fun hw Δ' hΔ' ↦ by
    obtain ⟨Δ, hΔ, rfl⟩ := exists_isCuboidOfType_foldingExponents_inducedWeight_eq hN hΔ'
    rw [cuboidEval_inducedWeight, ← cuboidEval_foldingTemplate_eq hN]
    exact hw Δ hΔ
  tfae_finish

/-- For $N \mid M$ ($M, N \ne 0$), $\Phi_N(X) \mid W(X)$ iff $w$ is $\mathcal{T}_N^M$-null. -/
theorem cyclotomic_dvd_maskPoly_iff_isCuboidTypeNull_foldingTemplate {M N : ℕ} [NeZero M]
    [NeZero N] (hN : N ∣ M) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic N ℤ ∣ maskPoly w ↔
      IsCuboidTypeNull M (foldingExponents M N) (setWeight (foldingTemplate N)) w :=
  (folding_cyclotomic_dvd_maskPoly_tfae hN w).out 1 2

/-- Subset specialization of `cyclotomic_dvd_maskPoly_iff_isCuboidTypeNull_foldingTemplate`. -/
theorem cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull_foldingTemplate {M N : ℕ} [NeZero M]
    [NeZero N] (hN : N ∣ M) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic N ℤ ∣ setMaskPoly A ↔
      IsCuboidTypeNull M (foldingExponents M N) (setWeight (foldingTemplate N)) (setWeight A) := by
  rw [setMaskPoly_eq_maskPoly, cyclotomic_dvd_maskPoly_iff_isCuboidTypeNull_foldingTemplate hN]

/-- Equivalence between $\mathcal{T}_N^M$-nullity of $w$ and $N$-nullity of `inducedWeight N w`. -/
theorem isCuboidTypeNull_foldingTemplate_iff_isCuboidNull_inducedWeight {M N : ℕ} [NeZero M]
    [NeZero N] (hN : N ∣ M) (w : ZMod M → ℤ) :
    IsCuboidTypeNull M (foldingExponents M N) (setWeight (foldingTemplate N)) w ↔
      IsCuboidNull N (inducedWeight N w) :=
  (folding_cyclotomic_dvd_maskPoly_tfae hN w).out 2 3

end FoldingEquivalence

/-! ### Multiscale Cuboid Criteria -/

section MultiscaleCuboids

/-- The multiscale cuboid step-exponent function $\delta^{(\alpha)}$ at prime $p$ and scale $M$:
$\delta^{(\alpha)}(p) = \alpha + 1$ if $\alpha < v_p(M)$ and $0$ otherwise, and
$\delta^{(\alpha)}(q) = 1$ for $q \in \mathrm{primeFactors}(M) \setminus \{p\}$. -/
def multiscaleExponents (M p α q : ℕ) : ℕ :=
  if q = p then (if α < M.factorization p then α + 1 else 0)
  else if q ∈ M.primeFactors then 1 else 0

theorem multiscaleExponents_def (M p α q : ℕ) :
    multiscaleExponents M p α q =
      if q = p then (if α < M.factorization p then α + 1 else 0)
      else if q ∈ M.primeFactors then 1 else 0 := rfl

@[simp, grind =]
theorem multiscaleExponents_apply (M p α q : ℕ) :
    multiscaleExponents M p α q =
      if q = p then (if α < M.factorization p then α + 1 else 0)
      else if q ∈ M.primeFactors then 1 else 0 := rfl

/-- `multiscaleExponents M p α` is bounded by the prime factorization of $M$. -/
theorem isCuboidExponents_multiscaleExponents (M p α : ℕ) :
    IsCuboidExponents M (multiscaleExponents M p α) := by
  rw [isCuboidExponents_iff]
  intro q
  rw [multiscaleExponents_apply]
  by_cases hqp : q = p
  · subst hqp; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    by_cases hlt : α < M.factorization q
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]; exact Nat.succ_le_of_lt hlt
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]; exact Nat.zero_le _
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
    by_cases hqM : q ∈ M.primeFactors
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hqM h]
      exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hqM)
        (Nat.mem_primeFactors.mp hqM).2.2 (Nat.dvd_of_mem_primeFactors hqM)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hqM]; exact Nat.zero_le _

@[simp, grind =]
theorem activePrimes_multiscaleExponents (M p α : ℕ) :
    activePrimes M (multiscaleExponents M p α) =
      if α < M.factorization p then M.primeFactors else M.primeFactors.erase p := by
  have hpM : α < M.factorization p → p ∈ M.primeFactors := fun hlt ↦
    Nat.mem_primeFactors.mpr (by
      have hne : M ≠ 0 := fun h ↦ by simp [h] at hlt
      have hp : p.Prime := Nat.prime_of_mem_primeFactors
        (by rw [← Nat.support_factorization (n := M), Finsupp.mem_support_iff]; lia)
      exact ⟨hp, Nat.dvd_of_mem_primeFactors
        (by rw [← Nat.support_factorization (n := M), Finsupp.mem_support_iff]; lia), hne⟩)
  ext q; rw [mem_activePrimes_iff, multiscaleExponents_apply]
  by_cases hlt : α < M.factorization p <;> by_cases hqp : q = p <;>
    simp [hlt, hqp, hpM, Finset.mem_erase]

/-- For prime $p$ and $\alpha \le v_p(M)$, `multiscaleExponents M p α` coincides with
`foldingExponents M (M / p ^ α)`. -/
theorem multiscaleExponents_eq_foldingExponents {M p α : ℕ} (hp : p.Prime)
    (hα_le : α ≤ M.factorization p) :
    multiscaleExponents M p α = foldingExponents M (M / p ^ α) := by
  have hpα_M : p ^ α ∣ M := (pow_dvd_pow p hα_le).trans (Nat.ordProj_dvd M p)
  ext q
  rw [multiscaleExponents_apply, foldingExponents_apply]
  by_cases hqp : q = p
  · subst q
    have hfac : (M / p ^ α).factorization p = M.factorization p - α := by
      rw [Nat.factorization_div hpα_M, Finsupp.tsub_apply, hp.factorization_pow,
        Finsupp.single_eq_same]
    have hmem_iff : p ∈ (M / p ^ α).primeFactors ↔ α < M.factorization p := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac]; lia
    by_cases hlt : α < M.factorization p
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_left_iff.mpr fun h ↦ absurd (hmem_iff.mpr hlt) h, hfac]
      lia
    · simp [mt hmem_iff.mp hlt, hlt]
  · have hfac : (M / p ^ α).factorization q = M.factorization q := by
      rw [Nat.factorization_div hpα_M, Finsupp.tsub_apply, hp.factorization_pow,
        Finsupp.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp, Nat.sub_zero]
    have hmem_iff : q ∈ (M / p ^ α).primeFactors ↔ q ∈ M.primeFactors := by
      rw [← Nat.support_factorization, ← Nat.support_factorization, Finsupp.mem_support_iff,
        Finsupp.mem_support_iff, hfac]
    by_cases hqM : q ∈ M.primeFactors <;> simp [hqp, hqM, hmem_iff, hfac]

/-- When $2 \le v_p(M)$, `multiscaleExponents M p 1` assigns $2$ to $p$ and $1$ to every other
prime factor of $M$. -/
theorem multiscaleExponents_one_of_two_le {M p : ℕ} (hp2 : 2 ≤ M.factorization p) :
    multiscaleExponents M p 1 =
      fun q ↦ if q = p then 2 else if q ∈ M.primeFactors then 1 else 0 := by
  ext q; rw [multiscaleExponents_apply]
  by_cases hqp : q = p
  · rw [hqp, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
      ite_eq_left_iff.mpr fun h ↦ absurd (by lia : 1 < M.factorization p) h,
      ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · simp [hqp]

private lemma dvd_div_pow_foldingExponents_or_eq_div_prime_pow {M p β m : ℕ} [NeZero M]
    (hp : p.Prime) (hβ : 1 ≤ β) (hβ_le : β ≤ M.factorization p) (hm : m ∈ M.divisors) :
    (∃ ν ≤ β, m = M / p ^ ν) ∨
      ∃ q ∈ activePrimes M (multiscaleExponents M p β),
        Polynomial.cyclotomic m ℤ ∣
          1 - (X : Polynomial ℤ) ^ (M / q ^ multiscaleExponents M p β q) := by
  have hm_dvd : m ∣ M := Nat.dvd_of_mem_divisors hm
  have hm_ne : m ≠ 0 := (Nat.pos_of_mem_divisors hm).ne'
  have hle_all : ∀ r, m.factorization r ≤ M.factorization r :=
    (Nat.factorization_le_iff_dvd hm_ne (NeZero.ne M)).mpr hm_dvd
  by_cases hex : ∃ q ∈ M.primeFactors, q ≠ p ∧ m.factorization q < M.factorization q
  · obtain ⟨q, hqM, hqp, hq_lt⟩ := hex
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hqM
    have hq_dvd : q ∣ M := Nat.dvd_of_mem_primeFactors hqM
    have hMq_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hq_dvd) hq_prime.pos
    have hmq : m ∣ M / q := (Nat.factorization_le_iff_dvd hm_ne hMq_pos.ne').mp <|
      Finsupp.le_def.mpr fun r ↦ by
        rw [Nat.factorization_div hq_dvd, Finsupp.tsub_apply, hq_prime.factorization,
          Finsupp.single_apply]
        rcases eq_or_ne q r with rfl | hqr
        · simp only [↓reduceIte]; lia
        · simp only [hqr.symm, ↓reduceIte, Nat.sub_zero]; exact hle_all r
    refine Or.inr ⟨q, ?_, ?_⟩
    · rw [mem_activePrimes_iff, multiscaleExponents_apply]; simp [hqM, hqp]
    · rw [multiscaleExponents_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp,
        ite_eq_left_iff.mpr fun h ↦ absurd hqM h, pow_one]
      exact cyclotomic_dvd_one_sub_X_pow_of_dvd hMq_pos hmq
  · push Not at hex
    set ν := M.factorization p - m.factorization p
    have hν_le : ν ≤ M.factorization p := Nat.sub_le _ _
    have hpν_M : p ^ ν ∣ M := (pow_dvd_pow p hν_le).trans (Nat.ordProj_dvd M p)
    have hquot_ne : M / p ^ ν ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpν_M) (pow_pos hp.pos ν)).ne'
    have hm_eq : m = M / p ^ ν := Nat.factorization_inj hm_ne hquot_ne <| Finsupp.ext fun r ↦ by
      rw [Nat.factorization_div hpν_M, Finsupp.tsub_apply, hp.factorization_pow,
        Finsupp.single_apply]
      rcases eq_or_ne p r with rfl | hpr
      · simp only [↓reduceIte]; have := hle_all p; lia
      · simp only [hpr.symm, ↓reduceIte, Nat.sub_zero]
        by_cases hrM : r ∈ M.primeFactors
        · exact le_antisymm (hle_all r) (hex r hrM hpr.symm)
        · have h0 : M.factorization r = 0 :=
            Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
          have := hle_all r; lia
    by_cases hνβ : ν ≤ β
    · exact Or.inl ⟨ν, hνβ, hm_eq⟩
    · right
      have hlt : β < M.factorization p := by lia
      have hp_M : p ∣ M :=
        (pow_one p ▸ pow_dvd_pow p (hβ.trans hβ_le)).trans (Nat.ordProj_dvd M p)
      have hpβ1_M : p ^ (β + 1) ∣ M :=
        (pow_dvd_pow p (by lia : β + 1 ≤ ν)).trans hpν_M
      have hstep_dvd : M / p ^ ν ∣ M / p ^ (β + 1) :=
        ⟨p ^ (ν - (β + 1)), Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (β + 1)) (by
          rw [Nat.div_mul_cancel hpβ1_M, mul_assoc, ← pow_add,
            show ν - (β + 1) + (β + 1) = ν by lia, Nat.div_mul_cancel hpν_M])⟩
      refine ⟨p, ?_, ?_⟩
      · rw [mem_activePrimes_iff, multiscaleExponents_apply]
        exact ⟨Nat.mem_primeFactors.mpr ⟨hp, hp_M, NeZero.ne M⟩, by simp [hlt]⟩
      · rw [hm_eq, multiscaleExponents_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
        exact cyclotomic_dvd_one_sub_X_pow_of_dvd
          (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpβ1_M) (pow_pos hp.pos _)) hstep_dvd

/-- **Multiscale Cuboid Divisibility Criterion**: for prime $p$ and $1 \le \alpha \le v_p(M)$
($M \ne 0$), $\prod_{\nu = 0}^\alpha \Phi_{M / p^\nu}(X) \mid W(X)$ if and only if $w$ is
$\mathcal{T}_\alpha$-null for $\mathcal{T}_\alpha = (M, \mathrm{multiscaleExponents}(M, p,
\alpha), \{0\})$. -/
theorem multiscale_prod_cyclotomic_dvd_iff_isCuboidTypeNull {M p α : ℕ} [NeZero M] (hp : p.Prime)
    (hα : 1 ≤ α) (hα_le : α ≤ M.factorization p) (w : ZMod M → ℤ) :
    (∏ ν ∈ Finset.range (α + 1), Polynomial.cyclotomic (M / p ^ ν) ℤ) ∣ maskPoly w ↔
      IsCuboidTypeNull M (multiscaleExponents M p α) (setWeight ({0} : Finset (ZMod M))) w := by
  have hpα_M : p ^ α ∣ M := (pow_dvd_pow p hα_le).trans (Nat.ordProj_dvd M p)
  refine ⟨fun hdvd ↦ ?_, fun hnull ↦ ?_⟩
  · refine isCuboidTypeNull_of_forall_divisor_cyclotomic_dvd dvd_rfl _ w fun m hm ↦ ?_
    rcases dvd_div_pow_foldingExponents_or_eq_div_prime_pow hp hα hα_le hm with
      ⟨ν, hνα, rfl⟩ | hstep
    · exact Or.inl ((Finset.dvd_prod_of_mem (fun k ↦ Polynomial.cyclotomic (M / p ^ k) ℤ)
        (Finset.mem_range.mpr (by lia))).trans hdvd)
    · exact Or.inr (Or.inr hstep)
  · have hinj : Set.InjOn (fun ν : ℕ ↦ M / p ^ ν) (Finset.range (α + 1)) :=
      fun ν₁ hν₁ ν₂ hν₂ heq ↦ by
        have h1 : ν₁ ≤ M.factorization p := by have := Finset.mem_range.mp hν₁; lia
        have h2 : ν₂ ≤ M.factorization p := by have := Finset.mem_range.mp hν₂; lia
        have hf := congrArg (fun n : ℕ ↦ n.factorization p) heq
        simp only [Nat.factorization_div ((pow_dvd_pow p h1).trans (Nat.ordProj_dvd M p)),
          Nat.factorization_div ((pow_dvd_pow p h2).trans (Nat.ordProj_dvd M p)),
          Finsupp.tsub_apply, hp.factorization_pow, Finsupp.single_eq_same] at hf
        lia
    have hprod_img : (∏ s ∈ (Finset.range (α + 1)).image (fun ν ↦ M / p ^ ν),
        Polynomial.cyclotomic s ℤ) =
      ∏ ν ∈ Finset.range (α + 1), Polynomial.cyclotomic (M / p ^ ν) ℤ := Finset.prod_image hinj
    rw [← hprod_img]
    refine prod_cyclotomic_dvd_of_forall_dvd fun s hs ↦ ?_
    rcases Finset.mem_image.mp hs with ⟨ν, hν_range, rfl⟩
    have hνα : ν ≤ α := Nat.lt_succ_iff.mp (Finset.mem_range.mp hν_range)
    have hν_le : ν ≤ M.factorization p := hνα.trans hα_le
    have hpν_M : p ^ ν ∣ M := (pow_dvd_pow p hν_le).trans (Nat.ordProj_dvd M p)
    have : NeZero (M / p ^ ν) :=
      ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpν_M) (pow_pos hp.pos ν)).ne'⟩
    rw [cyclotomic_dvd_maskPoly_iff_isCuboidTypeNull_foldingTemplate (Nat.div_dvd_of_dvd hpν_M),
      ← multiscaleExponents_eq_foldingExponents hp hν_le]
    refine IsCuboidTypeNull.of_singleton_zero ?_ _
    rw [isCuboidTypeNull_iff_forall_canonicalStep (isCuboidExponents_multiscaleExponents M p ν)]
    intro c
    have hpM : p ∈ M.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p (by lia : α ≠ 0)).trans hpα_M, NeZero.ne M⟩
    set s_ν : ℕ → ZMod M := fun q ↦ ((M / q ^ multiscaleExponents M p ν q : ℕ) : ZMod M)
    set s_α : ℕ → ZMod M := fun q ↦ ((M / q ^ multiscaleExponents M p α q : ℕ) : ZMod M)
    have hs_off : ∀ q ∈ M.primeFactors.erase p, s_ν q = s_α q := fun q hq ↦ by
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      simp only [s_ν, s_α, multiscaleExponents_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hqp]
    have hnull_α := (isCuboidTypeNull_iff_forall_canonicalStep
      (isCuboidExponents_multiscaleExponents M p α) _ w).mp hnull
    rcases lt_or_eq_of_le hα_le with hα_lt | hα_eq
    · have hν_lt : ν < M.factorization p := hνα.trans_lt hα_lt
      have hmul_p : s_ν p = p ^ (α - ν) • s_α p := by
        simp only [s_ν, s_α, multiscaleExponents_apply, ↓reduceIte, hν_lt, hα_lt, nsmul_eq_mul,
          ← Nat.cast_mul]
        congr 1
        refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (ν + 1)) ?_
        have hpν1_M : p ^ (ν + 1) ∣ M :=
          (pow_dvd_pow p (Nat.succ_le_of_lt hν_lt)).trans (Nat.ordProj_dvd M p)
        have hpα1_M : p ^ (α + 1) ∣ M :=
          (pow_dvd_pow p (Nat.succ_le_of_lt hα_lt)).trans (Nat.ordProj_dvd M p)
        rw [Nat.div_mul_cancel hpν1_M, mul_comm (p ^ (α - ν)), mul_assoc, ← pow_add,
          show α - ν + (ν + 1) = α + 1 by lia, Nat.div_mul_cancel hpα1_M]
      have hpf_ins : M.primeFactors = insert p (M.primeFactors.erase p) :=
        (Finset.insert_erase hpM).symm
      rw [activePrimes_multiscaleExponents, ite_eq_left_iff.mpr fun h ↦ absurd hν_lt h, hpf_ins,
        cuboidWeight_mul_step (Finset.notMem_erase p _) c s_ν (s_α p) (p ^ (α - ν)) hmul_p,
        ← hpf_ins, cuboidEval_sum_right]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hupd : cuboidWeight M.primeFactors (c + j • s_α p) (Function.update s_ν p (s_α p)) =
          cuboidWeight (activePrimes M (multiscaleExponents M p α)) (c + j • s_α p) s_α := by
        rw [activePrimes_multiscaleExponents, ite_eq_left_iff.mpr fun h ↦ absurd hα_lt h]
        refine cuboidWeight_congr _ fun q hq ↦ ?_
        rcases eq_or_ne q p with rfl | hqp
        · simp
        · rw [Function.update_of_ne hqp]; exact hs_off q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
      rw [hupd]; exact hnull_α _
    · have hact_α : activePrimes M (multiscaleExponents M p α) = M.primeFactors.erase p := by
        rw [activePrimes_multiscaleExponents, ite_eq_right_iff.mpr (by lia)]
      have hface_zero : ∀ y : ZMod M, cuboidEval M (setWeight ({0} : Finset (ZMod M))) w
          (cuboidWeight (M.primeFactors.erase p) y s_ν) = 0 := fun y ↦ by
        rw [cuboidWeight_congr y hs_off, ← hact_α]; exact hnull_α y
      rcases lt_or_eq_of_le hν_le with hν_lt | hν_eq
      · rw [activePrimes_multiscaleExponents, ite_eq_left_iff.mpr fun h ↦ absurd hν_lt h,
          (Finset.insert_erase hpM).symm, cuboidWeight_insert_eq_sub_add (Finset.notMem_erase p _),
          cuboidEval_sub_right, hface_zero, hface_zero, sub_self]
      · rw [activePrimes_multiscaleExponents, ite_eq_right_iff.mpr (by lia)]
        exact hface_zero c

/-- Subset specialization of `multiscale_prod_cyclotomic_dvd_iff_isCuboidTypeNull`. -/
theorem multiscale_prod_cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull {M p α : ℕ} [NeZero M]
    (hp : p.Prime) (hα : 1 ≤ α) (hα_le : α ≤ M.factorization p) (A : Finset (ZMod M)) :
    (∏ ν ∈ Finset.range (α + 1), Polynomial.cyclotomic (M / p ^ ν) ℤ) ∣ setMaskPoly A ↔
      IsCuboidTypeNull M (multiscaleExponents M p α)
        (setWeight ({0} : Finset (ZMod M))) (setWeight A) := by
  rw [setMaskPoly_eq_maskPoly, multiscale_prod_cyclotomic_dvd_iff_isCuboidTypeNull hp hα hα_le]

/-- Specialization of folding nullity at $N = M / p$ when $v_p(M) \ge 2$. -/
theorem cyclotomic_div_prime_dvd_maskPoly_iff_isCuboidTypeNull {M p : ℕ} [NeZero M] (hp : p.Prime)
    (hp2 : 2 ≤ M.factorization p) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic (M / p) ℤ ∣ maskPoly w ↔
      IsCuboidTypeNull M (fun q ↦ if q = p then 2 else if q ∈ M.primeFactors then 1 else 0)
        (setWeight (foldingTemplate (M / p))) w := by
  have hpM : p ∣ M :=
    (pow_one p ▸ pow_dvd_pow p (by lia : 1 ≤ M.factorization p)).trans (Nat.ordProj_dvd M p)
  have : NeZero (M / p) := ⟨(Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hpM) hp.pos).ne'⟩
  have hfold := multiscaleExponents_eq_foldingExponents hp (by lia : 1 ≤ M.factorization p)
  rw [pow_one] at hfold
  have hδ : (fun q ↦ if q = p then 2 else if q ∈ M.primeFactors then 1 else 0) =
      foldingExponents M (M / p) := (multiscaleExponents_one_of_two_le hp2).symm.trans hfold
  rw [hδ, cyclotomic_dvd_maskPoly_iff_isCuboidTypeNull_foldingTemplate (Nat.div_dvd_of_dvd hpM)]

/-- Subset specialization of `cyclotomic_div_prime_dvd_maskPoly_iff_isCuboidTypeNull`. -/
theorem cyclotomic_div_prime_dvd_setMaskPoly_iff_isCuboidTypeNull {M p : ℕ} [NeZero M]
    (hp : p.Prime) (hp2 : 2 ≤ M.factorization p) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic (M / p) ℤ ∣ setMaskPoly A ↔
      IsCuboidTypeNull M (fun q ↦ if q = p then 2 else if q ∈ M.primeFactors then 1 else 0)
        (setWeight (foldingTemplate (M / p))) (setWeight A) := by
  rw [setMaskPoly_eq_maskPoly, cyclotomic_div_prime_dvd_maskPoly_iff_isCuboidTypeNull hp hp2]

/-- Specialization of `multiscale_prod_cyclotomic_dvd_iff_isCuboidTypeNull` at $\alpha = 1$ when
$v_p(M) \ge 2$. -/
theorem cyclotomic_mul_cyclotomic_div_prime_dvd_maskPoly_iff {M p : ℕ} [NeZero M] (hp : p.Prime)
    (hp2 : 2 ≤ M.factorization p) (w : ZMod M → ℤ) :
    Polynomial.cyclotomic M ℤ * Polynomial.cyclotomic (M / p) ℤ ∣ maskPoly w ↔
      IsCuboidTypeNull M (fun q ↦ if q = p then 2 else if q ∈ M.primeFactors then 1 else 0)
        (setWeight ({0} : Finset (ZMod M))) w := by
  have hprod : (∏ ν ∈ Finset.range 2, Polynomial.cyclotomic (M / p ^ ν) ℤ) =
      Polynomial.cyclotomic M ℤ * Polynomial.cyclotomic (M / p) ℤ := by
    rw [Finset.prod_range_succ, Finset.prod_range_one, pow_zero, Nat.div_one, pow_one]
  rw [← hprod, ← multiscaleExponents_one_of_two_le hp2]
  exact multiscale_prod_cyclotomic_dvd_iff_isCuboidTypeNull hp le_rfl (by lia) w

/-- Subset specialization of `cyclotomic_mul_cyclotomic_div_prime_dvd_maskPoly_iff`. -/
theorem cyclotomic_mul_cyclotomic_div_prime_dvd_setMaskPoly_iff {M p : ℕ} [NeZero M]
    (hp : p.Prime) (hp2 : 2 ≤ M.factorization p) (A : Finset (ZMod M)) :
    Polynomial.cyclotomic M ℤ * Polynomial.cyclotomic (M / p) ℤ ∣ setMaskPoly A ↔
      IsCuboidTypeNull M (fun q ↦ if q = p then 2 else if q ∈ M.primeFactors then 1 else 0)
        (setWeight ({0} : Finset (ZMod M))) (setWeight A) := by
  rw [setMaskPoly_eq_maskPoly, cyclotomic_mul_cyclotomic_div_prime_dvd_maskPoly_iff hp hp2]

/-- The gapped two-scale step-exponent function $\delta^*$ at prime $p$ and scale $M$:
$\delta^*(p) = 3$ if $v_p(M) \ge 3$ and $0$ otherwise, and $\delta^*(q) = 1$ for
$q \in \mathrm{primeFactors}(M) \setminus \{p\}$. -/
def skipExponents (M p q : ℕ) : ℕ :=
  if q = p then (if 3 ≤ M.factorization p then 3 else 0)
  else if q ∈ M.primeFactors then 1 else 0

theorem skipExponents_def (M p q : ℕ) :
    skipExponents M p q =
      if q = p then (if 3 ≤ M.factorization p then 3 else 0)
      else if q ∈ M.primeFactors then 1 else 0 := rfl

@[simp, grind =]
theorem skipExponents_apply (M p q : ℕ) :
    skipExponents M p q =
      if q = p then (if 3 ≤ M.factorization p then 3 else 0)
      else if q ∈ M.primeFactors then 1 else 0 := rfl

/-- `skipExponents M p` coincides with `multiscaleExponents M p 2`. -/
theorem skipExponents_eq_multiscaleExponents (M p : ℕ) :
    skipExponents M p = multiscaleExponents M p 2 := by
  ext q; rw [skipExponents_apply, multiscaleExponents_apply]
  by_cases hqp : q = p <;> simp [hqp, show 2 < M.factorization p ↔ 3 ≤ M.factorization p by lia]

/-- `skipExponents M p` is bounded by the prime factorization of $M$. -/
theorem isCuboidExponents_skipExponents (M p : ℕ) : IsCuboidExponents M (skipExponents M p) := by
  rw [skipExponents_eq_multiscaleExponents]; exact isCuboidExponents_multiscaleExponents M p 2

/-- For prime $p$ with $2 \le v_p(M)$, `skipExponents M p` coincides with
`foldingExponents M (M / p ^ 2)`. -/
theorem skipExponents_eq_foldingExponents {M p : ℕ} (hp : p.Prime)
    (hp2 : 2 ≤ M.factorization p) :
    skipExponents M p = foldingExponents M (M / p ^ 2) := by
  rw [skipExponents_eq_multiscaleExponents]
  exact multiscaleExponents_eq_foldingExponents hp hp2

/-- **Gapped Two-Scale Cuboid Criterion**: when $v_p(M) \ge 2$ ($M \ne 0$), if
$\Phi_M(X)\Phi_{M / p^2}(X) \mid W(X)$, then $w$ is $\mathcal{T}_2^*$-null for
$\mathcal{T}_2^* = (M, \mathrm{skipExponents}(M, p), \mathrm{scaleFiberSet}(p, 2))$. -/
theorem isCuboidTypeNull_of_cyclotomic_mul_cyclotomic_div_prime_sq_dvd {M p : ℕ} [NeZero M]
    (hp : p.Prime) (hp2 : 2 ≤ M.factorization p) {w : ZMod M → ℤ}
    (hw : Polynomial.cyclotomic M ℤ * Polynomial.cyclotomic (M / p ^ 2) ℤ ∣ maskPoly w) :
    IsCuboidTypeNull M (skipExponents M p) (setWeight (scaleFiberSet p 2)) w := by
  have hp2_M : p ^ 2 ∣ M := (pow_dvd_pow p hp2).trans (Nat.ordProj_dvd M p)
  have hp_M : p ∣ M := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_M
  rw [skipExponents_eq_multiscaleExponents]
  refine isCuboidTypeNull_of_forall_divisor_cyclotomic_dvd dvd_rfl _ w fun m hm ↦ ?_
  rcases dvd_div_pow_foldingExponents_or_eq_div_prime_pow hp (by decide) hp2 hm with
    ⟨ν, hν2, rfl⟩ | hstep
  · rcases ν with _ | _ | _ | ν'
    · simpa [pow_zero, Nat.div_one] using Or.inl ((dvd_mul_right _ _).trans hw)
    · right; left
      rw [pow_one, ← setMaskPoly_eq_maskPoly, setMaskPoly_scaleFiberSet hp (by decide) hp2_M,
        cyclotomic_dvd_scaleFiberPoly_iff hp hp2 (Nat.div_dvd_of_dvd hp_M),
        Nat.factorization_div hp_M, Finsupp.tsub_apply, hp.factorization, Finsupp.single_eq_same]
      lia
    · exact Or.inl ((dvd_mul_left _ _).trans hw)
    · lia
  · exact Or.inr (Or.inr hstep)

/-- Subset specialization of `isCuboidTypeNull_of_cyclotomic_mul_cyclotomic_div_prime_sq_dvd`. -/
theorem isCuboidTypeNull_of_cyclotomic_mul_cyclotomic_div_prime_sq_dvd_setMaskPoly {M p : ℕ}
    [NeZero M] (hp : p.Prime) (hp2 : 2 ≤ M.factorization p) {A : Finset (ZMod M)}
    (hA : Polynomial.cyclotomic M ℤ * Polynomial.cyclotomic (M / p ^ 2) ℤ ∣ setMaskPoly A) :
    IsCuboidTypeNull M (skipExponents M p) (setWeight (scaleFiberSet p 2)) (setWeight A) :=
  isCuboidTypeNull_of_cyclotomic_mul_cyclotomic_div_prime_sq_dvd hp hp2
    ((setMaskPoly_eq_maskPoly A) ▸ hA)

end MultiscaleCuboids

/-! ### Concrete Nontrivial Witnesses on $\mathbb{Z}/12\mathbb{Z}$ -/

section FoldingWitnesses

private lemma factorization_twelve_two : (12 : ℕ).factorization 2 = 2 := by
  change (2 ^ 2 * 3 : ℕ).factorization 2 = 2
  rw [Nat.factorization_mul (by decide) (by decide), add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization]
  simp

private lemma cyclotomic_dvd_foldingTemplate_two_zmod_twelve :
    Polynomial.cyclotomic 12 ℤ * Polynomial.cyclotomic 6 ℤ ∣
        setMaskPoly (foldingTemplate (M := 12) 2) ∧
      Polynomial.cyclotomic 12 ℤ * Polynomial.cyclotomic 3 ℤ ∣
        setMaskPoly (foldingTemplate (M := 12) 2) := by
  have hdiv : ∀ d ∈ ({12, 6, 3} : Finset ℕ),
      Polynomial.cyclotomic d ℤ ∣ setMaskPoly (foldingTemplate (M := 12) 2) := fun d hd ↦ by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact (cyclotomic_dvd_setMaskPoly_foldingTemplate_iff (M := 12) (N := 2) (by decide)
        (by decide)).mpr (by decide)
    · rcases Finset.mem_insert.mp hd with rfl | hd
      · exact (cyclotomic_dvd_setMaskPoly_foldingTemplate_iff (M := 12) (N := 2) (by decide)
          (by decide)).mpr (by decide)
      · rw [Finset.mem_singleton.mp hd]
        exact (cyclotomic_dvd_setMaskPoly_foldingTemplate_iff (M := 12) (N := 2) (by decide)
          (by decide)).mpr (by decide)
  refine ⟨?_, ?_⟩
  · simpa using prod_cyclotomic_dvd_of_forall_dvd (S := {12, 6}) fun s hs ↦
      hdiv s (by rcases Finset.mem_insert.mp hs with rfl | hs6 <;> simp_all)
  · simpa using prod_cyclotomic_dvd_of_forall_dvd (S := {12, 3}) fun s hs ↦
      hdiv s (by rcases Finset.mem_insert.mp hs with rfl | hs3 <;> simp_all)

/-- Positive and negative witnesses for cross-scale folding nullity on $\mathbb{Z}/12\mathbb{Z}$
at $N = 6$: `setWeight (foldingTemplate 2)` is $\mathcal{T}_6^{12}$-null, whereas
`setWeight {0}` is not. -/
theorem isCuboidTypeNull_foldingTemplate_and_not_zmod_twelve :
    IsCuboidTypeNull 12 (foldingExponents 12 6) (setWeight (foldingTemplate 6))
        (setWeight (foldingTemplate (M := 12) 2)) ∧
      ¬ IsCuboidTypeNull 12 (foldingExponents 12 6) (setWeight (foldingTemplate 6))
        (setWeight ({0} : Finset (ZMod 12))) := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull_foldingTemplate (by decide)]
    exact (cyclotomic_dvd_setMaskPoly_foldingTemplate_iff (M := 12) (N := 2) (by decide)
      (by decide)).mpr (by decide)
  · rw [← cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull_foldingTemplate (by decide),
      setMaskPoly_singleton, val_zero, pow_zero] at h
    have hdeg := Polynomial.natDegree_le_of_dvd h one_ne_zero
    have hcyc_deg : (Polynomial.cyclotomic 6 ℤ).natDegree = 2 := by
      rw [Polynomial.natDegree_cyclotomic]; decide
    rw [hcyc_deg, natDegree_one] at hdeg
    lia

/-- Positive and negative witnesses for `multiscaleExponents` on $\mathbb{Z}/12\mathbb{Z}$ at
$p = 2, \alpha = 1$: `setWeight (foldingTemplate 2)` is $\mathcal{T}_1$-null, whereas
`setWeight {0}` is not. -/
theorem isCuboidTypeNull_multiscale_and_not_zmod_twelve :
    IsCuboidTypeNull 12 (multiscaleExponents 12 2 1) (setWeight ({0} : Finset (ZMod 12)))
        (setWeight (foldingTemplate (M := 12) 2)) ∧
      ¬ IsCuboidTypeNull 12 (multiscaleExponents 12 2 1) (setWeight ({0} : Finset (ZMod 12)))
        (setWeight ({0} : Finset (ZMod 12))) := by
  have hprod : (∏ ν ∈ Finset.range 2, Polynomial.cyclotomic (12 / 2 ^ ν) ℤ) =
      Polynomial.cyclotomic 12 ℤ * Polynomial.cyclotomic 6 ℤ := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; rfl
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [← multiscale_prod_cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull Nat.prime_two le_rfl
      (by rw [factorization_twelve_two]; decide), hprod]
    exact cyclotomic_dvd_foldingTemplate_two_zmod_twelve.1
  · rw [← multiscale_prod_cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull Nat.prime_two le_rfl
      (by rw [factorization_twelve_two]; decide), hprod, setMaskPoly_singleton, val_zero,
      pow_zero] at h
    have hcyc : Polynomial.cyclotomic 12 ℤ ∣ (1 : Polynomial ℤ) := (dvd_mul_right _ _).trans h
    have hdeg := Polynomial.natDegree_le_of_dvd hcyc one_ne_zero
    have hcyc_deg : (Polynomial.cyclotomic 12 ℤ).natDegree = 4 := by
      rw [Polynomial.natDegree_cyclotomic]; decide
    rw [hcyc_deg, natDegree_one] at hdeg
    lia

private lemma primeFactors_twelve : (12 : ℕ).primeFactors = {2, 3} := by
  change (2 ^ 2 * 3 : ℕ).primeFactors = {2, 3}
  rw [Nat.primeFactors_mul (by decide) (by decide), Nat.primeFactors_pow 2 (by decide),
    Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
  rfl

/-- Active positive and negative witnesses for the gapped two-scale criterion on
$\mathbb{Z}/12\mathbb{Z}$ ($p = 2$): $A = \{0, 1, 2, 6, 7, 8\}$ satisfies $\Phi_{12} \Phi_3 \mid
A(X)$ and hence is $\mathcal{T}_2^*$-null for template `scaleFiberSet 2 2` even though
$\Phi_6 \nmid A(X)$ (so $A$ is not $\mathcal{T}_1$-null), whereas $\{0\}$ is not
$\mathcal{T}_2^*$-null. -/
theorem isCuboidTypeNull_skipExponents_and_not_zmod_twelve :
    let A : Finset (ZMod 12) := {0, 1, 2, 6, 7, 8}
    IsCuboidTypeNull 12 (skipExponents 12 2) (setWeight (scaleFiberSet 2 2)) (setWeight A) ∧
      ¬ IsCuboidTypeNull 12 (multiscaleExponents 12 2 1) (setWeight ({0} : Finset (ZMod 12)))
        (setWeight A) ∧
      ¬ IsCuboidTypeNull 12 (skipExponents 12 2) (setWeight (scaleFiberSet 2 2))
        (setWeight ({0} : Finset (ZMod 12))) := by
  dsimp only
  let A : Finset (ZMod 12) := {0, 1, 2, 6, 7, 8}
  have hA_eq : setMaskPoly A = (1 + X + X ^ 2) * (1 + X ^ 6) := by
    rw [setMaskPoly_def]
    have hsum : ∑ x ∈ A, (X : Polynomial ℤ) ^ x.val =
        1 + X + X ^ 2 + X ^ 6 + X ^ 7 + X ^ 8 := by
      dsimp [A]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      rw [show (0 : ZMod 12).val = 0 by decide, show (1 : ZMod 12).val = 1 by decide,
        show (2 : ZMod 12).val = 2 by decide, show (6 : ZMod 12).val = 6 by decide,
        show (7 : ZMod 12).val = 7 by decide, show (8 : ZMod 12).val = 8 by decide]
      ring
    rw [hsum]; ring
  have h12_dvd : Polynomial.cyclotomic 12 ℤ ∣ setMaskPoly A := by
    rw [hA_eq]
    have h12 : Polynomial.cyclotomic 12 ℤ ∣ (1 + X ^ 6 : Polynomial ℤ) := by
      set ζ := Complex.exp (2 * Real.pi * Complex.I / 12)
      have hζ : IsPrimitiveRoot ζ 12 := Complex.isPrimitiveRoot_exp 12 (by decide)
      rw [← aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot (by decide) hζ]
      have hmul : (ζ ^ 6 - 1) * (1 + ζ ^ 6) = 0 := by
        calc (ζ ^ 6 - 1) * (1 + ζ ^ 6) = ζ ^ 12 - 1 := by ring
          _ = 0 := sub_eq_zero.mpr hζ.pow_eq_one
      have h6_ne : ζ ^ 6 - 1 ≠ 0 := sub_ne_zero.mpr fun h1 ↦ by
        have := hζ.dvd_of_pow_eq_one 6 h1; norm_num at this
      simpa [map_add, map_one, map_pow, aeval_X] using (mul_eq_zero.mp hmul).resolve_left h6_ne
    exact dvd_mul_of_dvd_right h12 _
  have h3_dvd : Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly A := by
    rw [hA_eq]
    have h3 : Polynomial.cyclotomic 3 ℤ = 1 + X + X ^ 2 := by
      have := Polynomial.cyclotomic_prime ℤ 3
      simpa [Finset.sum_range_succ] using this
    rw [← h3]; exact dvd_mul_right _ _
  have h12_3 : Polynomial.cyclotomic 12 ℤ * Polynomial.cyclotomic 3 ℤ ∣ setMaskPoly A := by
    simpa using prod_cyclotomic_dvd_of_forall_dvd (S := {12, 3}) fun s hs ↦ by
      rcases Finset.mem_insert.mp hs with rfl | hs3
      · exact h12_dvd
      · rw [Finset.mem_singleton.mp hs3]; exact h3_dvd
  refine ⟨isCuboidTypeNull_of_cyclotomic_mul_cyclotomic_div_prime_sq_dvd_setMaskPoly
      Nat.prime_two (by rw [factorization_twelve_two]) h12_3, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hprod : (∏ ν ∈ Finset.range 2, Polynomial.cyclotomic (12 / 2 ^ ν) ℤ) =
        Polynomial.cyclotomic 12 ℤ * Polynomial.cyclotomic 6 ℤ := by
      rw [Finset.prod_range_succ, Finset.prod_range_one]; rfl
    rw [← multiscale_prod_cyclotomic_dvd_setMaskPoly_iff_isCuboidTypeNull Nat.prime_two le_rfl
      (by rw [factorization_twelve_two]; decide), hprod] at h
    have h6_dvd : Polynomial.cyclotomic 6 ℤ ∣ setMaskPoly A := (dvd_mul_left _ _).trans h
    set ζ := Complex.exp (2 * Real.pi * Complex.I / 6)
    have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
    have haeval := (aeval_eq_zero_iff_cyclotomic_dvd_of_isPrimitiveRoot (by decide) hζ
      (setMaskPoly A)).mpr h6_dvd
    rw [hA_eq, map_mul] at haeval
    have hζ6 : ζ ^ 6 = 1 := hζ.pow_eq_one
    have h1_ne : (aeval ζ (1 + X + X ^ 2 : Polynomial ℤ)) ≠ 0 := by
      rw [map_add, map_add, map_one, aeval_X, map_pow, aeval_X]
      intro h0
      have : ζ ^ 3 - 1 = 0 := by linear_combination (ζ - 1) * h0
      have h3dvd : 6 ∣ 3 := hζ.dvd_of_pow_eq_one 3 (sub_eq_zero.mp this)
      norm_num at h3dvd
    have h2_ne : (aeval ζ (1 + X ^ 6 : Polynomial ℤ)) ≠ 0 := by
      rw [map_add, map_one, map_pow, aeval_X, hζ6]; norm_num
    exact mul_ne_zero h1_ne h2_ne haeval
  · have hact : activePrimes 12 (skipExponents 12 2) = {3} := by
      rw [skipExponents_eq_multiscaleExponents, activePrimes_multiscaleExponents,
        factorization_twelve_two, primeFactors_twelve]
      decide
    let s : ℕ → ZMod 12 := fun q ↦ ((12 / q : ℕ) : ZMod 12)
    have hcub : IsCuboidOfType (skipExponents 12 2) (cuboidWeight {3} (0 : ZMod 12) s) := by
      rw [isCuboidOfType_iff, hact]
      refine ⟨0, s, fun q hq ↦ ?_, rfl⟩
      rw [Finset.mem_singleton.mp hq]
      have hskip3 : skipExponents 12 2 3 = 1 := by
        rw [skipExponents_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
          ite_eq_left_iff.mpr fun h ↦ absurd (by rw [primeFactors_twelve]; decide) h]
      rw [hskip3, pow_one]; decide
    have heval := h _ hcub
    rw [cuboidEval_setWeight_cuboidWeight,
      show ({3} : Finset ℕ).powerset = {∅, {3}} by decide] at heval
    have hsum : (∑ S ∈ ({∅, {3}} : Finset (Finset ℕ)), (-1 : ℤ) ^ S.card *
          ∑ t ∈ scaleFiberSet (M := 12) 2 2,
            inducedWeight 12 (setWeight ({0} : Finset (ZMod 12)))
              ((0 + ∑ p ∈ S, s p) + t)) = 1 := by
      rw [Finset.sum_pair (by decide : (∅ : Finset ℕ) ≠ {3})]
      simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, add_zero, zero_add,
        Finset.card_singleton, pow_one, neg_one_mul, Finset.sum_singleton, inducedWeight_self,
        scaleFiberSet_def, s]
      decide
    exact one_ne_zero (hsum ▸ heval)

end FoldingWitnesses

end ZMod

module

public import PaperLib.NumberTheory.MultipleZeta.RegularizedAsymptotics

import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Kaneko--Zagier Symmetric Multiple Zeta Values

This module constructs the symmetric multiple zeta value $\mathbb{Q}$-algebra
$\mathcal{Z}_{\mathcal{S}} = \mathcal{Z} / \pi^2 \mathcal{Z}$, the pre-quotient
harmonic-regularized symmetric sum $\zeta_{\mathcal{S}}^*(k_1, \dots, k_r) \in \mathcal{Z}$, the
symmetric multiple zeta values $\zeta_{\mathcal{S}}(k_1, \dots, k_r) \in \mathcal{Z}_{\mathcal{S}}$,
and the symmetric Riemann zeta analogue $Z_{\mathcal{S}}(n) \in \mathcal{Z}_{\mathcal{S}}$, and
establishes their fundamental evaluations and harmonic stuffle relation:

1. **Symmetric MZV quotient algebra**:
   - `MultipleZeta.piSqInMzvSubalgebra`: $\pi^2 \in \mathcal{Z}$.
   - `MultipleZeta.piSqIdeal`: the principal ideal $\pi^2 \mathcal{Z} \subseteq \mathcal{Z}$.
   - `MultipleZeta.SymmetricMZVQuot`: $\mathcal{Z}_{\mathcal{S}} := \mathcal{Z} / \pi^2 \mathcal{Z}$
     as a commutative $\mathbb{Q}$-algebra.
   - `MultipleZeta.mkSymmetricMZV`: canonical surjective $\mathbb{Q}$-algebra homomorphism
     $\pi_{\mathcal{S}} : \mathcal{Z} \to \mathcal{Z}_{\mathcal{S}}$.
2. **Pre-quotient and quotient symmetric multiple zeta values**:
   - `MultipleZeta.symmetricMZVPre`:
     $\zeta_{\mathcal{S}}^*(k_1, \dots, k_r) = \sum_{i=0}^r (-1)^{k_{i+1}+\dots+k_r}
       \zeta^*(k_1, \dots, k_i)\,\zeta^*(k_r, \dots, k_{i+1}) \in \mathcal{Z}$
     (returning $0$ if some $k_j = 0$).
   - `MultipleZeta.symmetricMultipleZeta`: $\zeta_{\mathcal{S}} = \pi_{\mathcal{S}} \circ
     \zeta_{\mathcal{S}}^* : \mathrm{List}\,\mathbb{N} \to \mathcal{Z}_{\mathcal{S}}$.
   - `MultipleZeta.symmetricRiemannZeta`: $Z_{\mathcal{S}}(0) = -1/2$, $Z_{\mathcal{S}}(1) = 0$,
     and $Z_{\mathcal{S}}(n) = \pi_{\mathcal{S}}(\zeta(n))$ for $n \ge 2$.
3. **Vanishing and Kaneko's depth-two identity**:
   - `MultipleZeta.riemannZeta_two_mul_mem_piSqIdeal`, `MultipleZeta.symmetricRiemannZeta_two_mul`:
     $Z_{\mathcal{S}}(2k) = 0$ for $k \ge 1$.
   - `MultipleZeta.symmetricMultipleZeta_singleton`: $\zeta_{\mathcal{S}}(k) = 0$ for all
     $k \in \mathbb{N}$.
   - `MultipleZeta.symmetricMultipleZeta_one_sub_one`: $\zeta_{\mathcal{S}}(1, n - 1) =
     n\,Z_{\mathcal{S}}(n)$ for $n \ge 2$.
4. **Harmonic stuffle relation**:
   - `MultipleZeta.hoffmanSignedRev_stuffle`: $\rho(f * g) = \rho(f) * \rho(g)$ on
     $\mathfrak{H}^1$.
   - `MultipleZeta.hoffmanEval_symmetricMZVPre_stuffle` and
     `MultipleZeta.hoffmanEval_symmetricMultipleZeta_stuffle`:
     $\zeta_{\mathcal{S}}^*(f * g) = \zeta_{\mathcal{S}}^*(f)\,\zeta_{\mathcal{S}}^*(g)$ in
     $\mathcal{Z}$ and $\zeta_{\mathcal{S}}(f * g) = \zeta_{\mathcal{S}}(f)\,\zeta_{\mathcal{S}}(g)$
     in $\mathcal{Z}_{\mathcal{S}}$ for all $f, g \in \mathfrak{H}^1$.

## Main declarations

- `MultipleZeta.piSqInMzvSubalgebra`, `MultipleZeta.piSqIdeal`, `MultipleZeta.SymmetricMZVQuot`,
  `MultipleZeta.mkSymmetricMZV`, `MultipleZeta.mkSymmetricMZVₐ`
- `MultipleZeta.symmetricMZVPre`, `MultipleZeta.symmetricMultipleZeta`,
  `MultipleZeta.symmetricRiemannZeta`
- `MultipleZeta.riemannZeta_two_mul_mem_piSqIdeal`,
  `MultipleZeta.symmetricRiemannZeta_two_mul`, `MultipleZeta.symmetricMultipleZeta_singleton`,
  `MultipleZeta.symmetricMultipleZeta_one_sub_one`
- `MultipleZeta.hoffmanSignedRev_stuffle`,
  `MultipleZeta.hoffmanEval_symmetricMZVPre_stuffle`,
  `MultipleZeta.hoffmanEval_symmetricMultipleZeta_stuffle`
-/

@[expose] public section

namespace MultipleZeta

open Finset

/-! ### Section 1: Symmetric MZV Quotient Algebra $\mathcal{Z}_{\mathcal{S}}$ -/

section SymmetricMZVQuotient

/-- The element $\pi^2 = 6\,\zeta(2)$ in the MZV subalgebra `mzvSubalgebra`. -/
noncomputable def piSqInMzvSubalgebra : mzvSubalgebra :=
  ⟨Real.pi ^ 2, pi_sq_mem_mzvSubalgebra⟩

lemma piSqInMzvSubalgebra_def :
    piSqInMzvSubalgebra = ⟨Real.pi ^ 2, pi_sq_mem_mzvSubalgebra⟩ := rfl

@[simp, grind =]
lemma coe_piSqInMzvSubalgebra : ((piSqInMzvSubalgebra : mzvSubalgebra) : ℝ) = Real.pi ^ 2 := rfl

/-- The principal ideal $\pi^2 \mathcal{Z} \subseteq \mathcal{Z}$. -/
noncomputable def piSqIdeal : Ideal mzvSubalgebra :=
  Ideal.span {piSqInMzvSubalgebra}

lemma piSqIdeal_def : piSqIdeal = Ideal.span {piSqInMzvSubalgebra} := rfl

@[simp, grind =]
lemma mem_piSqIdeal_iff {x : mzvSubalgebra} :
    x ∈ piSqIdeal ↔ ∃ y : mzvSubalgebra, x = piSqInMzvSubalgebra * y := by
  rw [piSqIdeal_def, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]

lemma piSqInMzvSubalgebra_mem_piSqIdeal : piSqInMzvSubalgebra ∈ piSqIdeal :=
  mem_piSqIdeal_iff.mpr ⟨1, (mul_one _).symm⟩

/-- Non-vacuity witness: `piSqIdeal` contains the nonzero element `piSqInMzvSubalgebra`. -/
theorem exists_ne_zero_mem_piSqIdeal : ∃ x : mzvSubalgebra, x ≠ 0 ∧ x ∈ piSqIdeal :=
  ⟨piSqInMzvSubalgebra, fun h ↦ by
    have hr := congrArg (Subalgebra.val mzvSubalgebra) h
    simp only [coe_piSqInMzvSubalgebra, Subalgebra.coe_val, ZeroMemClass.coe_zero,
      sq_eq_zero_iff] at hr
    exact Real.pi_ne_zero hr, piSqInMzvSubalgebra_mem_piSqIdeal⟩

/-- The Kaneko--Zagier symmetric MZV $\mathbb{Q}$-algebra
$\mathcal{Z}_{\mathcal{S}} = \mathcal{Z} / \pi^2 \mathcal{Z}$. -/
abbrev SymmetricMZVQuot : Type := mzvSubalgebra ⧸ piSqIdeal

/-- The canonical quotient ring homomorphism $\pi_{\mathcal{S}} : \mathcal{Z} \to
\mathcal{Z}_{\mathcal{S}}$. -/
noncomputable def mkSymmetricMZV : mzvSubalgebra →+* SymmetricMZVQuot :=
  Ideal.Quotient.mk piSqIdeal

/-- The canonical quotient $\mathbb{Q}$-algebra homomorphism $\pi_{\mathcal{S}} : \mathcal{Z} \to
\mathcal{Z}_{\mathcal{S}}$. -/
noncomputable def mkSymmetricMZVₐ : mzvSubalgebra →ₐ[ℚ] SymmetricMZVQuot :=
  Ideal.Quotient.mkₐ ℚ piSqIdeal

lemma mkSymmetricMZV_def : mkSymmetricMZV = Ideal.Quotient.mk piSqIdeal := rfl

lemma mkSymmetricMZVₐ_def : mkSymmetricMZVₐ = Ideal.Quotient.mkₐ ℚ piSqIdeal := rfl

@[simp, grind =]
lemma mkSymmetricMZVₐ_apply (x : mzvSubalgebra) : mkSymmetricMZVₐ x = mkSymmetricMZV x := rfl

lemma mkSymmetricMZV_surjective : Function.Surjective mkSymmetricMZV :=
  Ideal.Quotient.mk_surjective

@[simp, grind =]
lemma mkSymmetricMZV_eq_zero_iff {x : mzvSubalgebra} :
    mkSymmetricMZV x = 0 ↔ x ∈ piSqIdeal :=
  Ideal.Quotient.eq_zero_iff_mem

@[simp, grind =]
lemma mkSymmetricMZV_eq_iff {x y : mzvSubalgebra} :
    mkSymmetricMZV x = mkSymmetricMZV y ↔ x - y ∈ piSqIdeal :=
  Ideal.Quotient.eq

@[simp, grind =]
lemma mkSymmetricMZV_pi_sq : mkSymmetricMZV piSqInMzvSubalgebra = 0 :=
  mkSymmetricMZV_eq_zero_iff.mpr piSqInMzvSubalgebra_mem_piSqIdeal

end SymmetricMZVQuotient

/-! ### Section 2: Symmetric Multiple Zeta Values and Evaluations -/

section SymmetricMZVEval

/-- The harmonic-regularized symmetric sum in $\mathcal{Z}$, defined on positive tuples
$(k_1, \dots, k_r)$ by
$$\zeta_{\mathcal{S}}^*(k_1, \dots, k_r)
  = \sum_{i=0}^r (-1)^{k_{i+1}+\dots+k_r}\,\zeta^*(k_1, \dots, k_i)\,\zeta^*(k_r, \dots, k_{i+1})$$
and totalized to $0$ if some entry is $0$. -/
noncomputable def symmetricMZVPre (k : List ℕ) : mzvSubalgebra :=
  if ∀ c ∈ k, 1 ≤ c then
    ∑ i ∈ Finset.range (k.length + 1),
      ((-1 : mzvSubalgebra) ^ (k.drop i).sum) *
        harmonicRegList (k.take i) * harmonicRegList (k.drop i).reverse
  else 0

lemma symmetricMZVPre_def (k : List ℕ) :
    symmetricMZVPre k =
      if ∀ c ∈ k, 1 ≤ c then
        ∑ i ∈ Finset.range (k.length + 1),
          ((-1 : mzvSubalgebra) ^ (k.drop i).sum) *
            harmonicRegList (k.take i) * harmonicRegList (k.drop i).reverse
      else 0 := rfl

lemma symmetricMZVPre_of_exists_zero {k : List ℕ} (h : ¬ ∀ c ∈ k, 1 ≤ c) :
    symmetricMZVPre k = 0 := by
  rw [symmetricMZVPre_def, ite_eq_right h]

@[simp, grind =]
theorem symmetricMZVPre_nil : symmetricMZVPre [] = 1 := by
  rw [symmetricMZVPre_def, ite_eq_left (by simp)]
  simp

theorem symmetricMZVPre_singleton {k : ℕ} (hk : 1 ≤ k) :
    symmetricMZVPre [k] = (1 + (-1 : mzvSubalgebra) ^ k) * harmonicRegList [k] := by
  rw [symmetricMZVPre_def, ite_eq_left (by simpa using hk)]
  rw [List.length_singleton, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [List.take_zero, List.drop_zero, List.sum_cons, List.sum_nil, add_zero,
    harmonicRegList_nil, mul_one, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.take_succ_cons, List.take_nil, List.drop_succ_cons, List.drop_nil, pow_zero, one_mul]
  ring

theorem symmetricMZVPre_pair {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    symmetricMZVPre [a, b] =
      (-1 : mzvSubalgebra) ^ (a + b) * harmonicRegList [b, a] +
        (-1 : mzvSubalgebra) ^ b * harmonicRegList [a] * harmonicRegList [b] +
        harmonicRegList [a, b] := by
  rw [symmetricMZVPre_def, ite_eq_left (fun c hc ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> assumption)]
  change ∑ i ∈ Finset.range 3, _ = _
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [List.take_zero, List.drop_zero, List.sum_cons, List.sum_nil, add_zero,
    harmonicRegList_nil, mul_one, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.take_succ_cons, List.drop_succ_cons, List.take_nil, List.drop_nil,
    pow_zero, one_mul]

/-- The Kaneko--Zagier symmetric multiple zeta value $\zeta_{\mathcal{S}}(k_1, \dots, k_r) \in
\mathcal{Z}_{\mathcal{S}}$, defined as $\pi_{\mathcal{S}}(\zeta_{\mathcal{S}}^*(k_1, \dots, k_r))$
(with totalized convention $0$ if some $k_j = 0$). -/
noncomputable def symmetricMultipleZeta (k : List ℕ) : SymmetricMZVQuot :=
  mkSymmetricMZV (symmetricMZVPre k)

lemma symmetricMultipleZeta_def (k : List ℕ) :
    symmetricMultipleZeta k = mkSymmetricMZV (symmetricMZVPre k) := rfl

lemma symmetricMultipleZeta_of_exists_zero {k : List ℕ} (h : ¬ ∀ c ∈ k, 1 ≤ c) :
    symmetricMultipleZeta k = 0 := by
  rw [symmetricMultipleZeta_def, symmetricMZVPre_of_exists_zero h, map_zero]

@[simp, grind =]
theorem symmetricMultipleZeta_nil : symmetricMultipleZeta [] = 1 := by
  rw [symmetricMultipleZeta_def, symmetricMZVPre_nil, map_one]

/-- The symmetric Riemann zeta analogue $Z_{\mathcal{S}}(n) \in \mathcal{Z}_{\mathcal{S}}$,
defined by $Z_{\mathcal{S}}(0) = -1/2$, $Z_{\mathcal{S}}(1) = 0$, and
$Z_{\mathcal{S}}(n) = \pi_{\mathcal{S}}(\zeta(n))$ for $n \ge 2$. -/
noncomputable def symmetricRiemannZeta (n : ℕ) : SymmetricMZVQuot :=
  if n = 0 then (-1 / 2 : ℚ) • 1 else mkSymmetricMZV (harmonicRegList [n])

lemma symmetricRiemannZeta_def (n : ℕ) :
    symmetricRiemannZeta n =
      if n = 0 then (-1 / 2 : ℚ) • 1 else mkSymmetricMZV (harmonicRegList [n]) := rfl

@[simp, grind =]
theorem symmetricRiemannZeta_zero : symmetricRiemannZeta 0 = (-1 / 2 : ℚ) • 1 := by
  rw [symmetricRiemannZeta_def, ite_eq_left rfl]

@[simp, grind =]
theorem symmetricRiemannZeta_one : symmetricRiemannZeta 1 = 0 := by
  rw [symmetricRiemannZeta_def, ite_eq_right one_ne_zero, harmonicRegList_singleton_one, map_zero]

lemma symmetricRiemannZeta_of_pos {n : ℕ} (hn : 1 ≤ n) :
    symmetricRiemannZeta n = mkSymmetricMZV (harmonicRegList [n]) := by
  rw [symmetricRiemannZeta_def, ite_eq_right (by omega)]

/-- For $n \ge 2$, `symmetricRiemannZeta n` equals
`mkSymmetricMZV ⟨(riemannZeta n).re, riemannZeta_re_mem_mzvSubalgebra hn⟩`. -/
theorem symmetricRiemannZeta_eq_mk_riemannZeta_re {n : ℕ} (hn : 2 ≤ n) :
    symmetricRiemannZeta n =
      mkSymmetricMZV ⟨(riemannZeta n).re, riemannZeta_re_mem_mzvSubalgebra hn⟩ := by
  rw [symmetricRiemannZeta_of_pos (by omega)]
  congr 1
  apply Subtype.ext
  rw [coe_harmonicRegList_of_admissible (by simpa using (by omega : 1 ≤ n)) (by simpa using hn),
    mzv_singleton_eq_riemannZeta_re hn]

/-- Euler's even-zeta divisibility in $\mathcal{Z}$: for every $k \ge 1$,
$\zeta^*(2k) = \zeta(2k) \in \pi^2 \mathcal{Z}$. -/
theorem riemannZeta_two_mul_mem_piSqIdeal {k : ℕ} (hk : 1 ≤ k) :
    harmonicRegList [2 * k] ∈ piSqIdeal := by
  rw [mem_piSqIdeal_iff]
  let q : ℚ :=
    (-1 : ℚ) ^ (k + 1) * (2 : ℚ) ^ (2 * k - 1) * bernoulli (2 * k) / ((2 * k).factorial : ℚ)
  let y : mzvSubalgebra := q • piSqInMzvSubalgebra ^ (k - 1)
  refine ⟨y, ?_⟩
  apply Subtype.ext
  have h2k : 2 ≤ 2 * k := by omega
  have hpos2k : ∀ c ∈ [2 * k], 1 ≤ c := by simpa using (by omega : 1 ≤ 2 * k)
  have hlast2k : ∀ hne : [2 * k] ≠ [], 2 ≤ ([2 * k]).getLast hne := by simpa using h2k
  rw [Subalgebra.coe_mul, coe_piSqInMzvSubalgebra,
    coe_harmonicRegList_of_admissible hpos2k hlast2k, mzv_singleton_eq_riemannZeta_re h2k]
  have hz := riemannZeta_two_mul_nat (k := k) (by omega)
  have hre := congrArg Complex.re hz
  have hq_real :
      ((-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
          (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)).re =
        (q : ℝ) * Real.pi ^ (2 * k) := by
    have hcoeff :
        (-1 : ℂ) ^ (k + 1) * (2 : ℂ) ^ (2 * k - 1) * (Real.pi : ℂ) ^ (2 * k) *
            (bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ) =
          (((q : ℝ) * Real.pi ^ (2 * k) : ℝ) : ℂ) := by
      dsimp only [q]
      push_cast
      ring
    rw [hcoeff, Complex.ofReal_re]
  push_cast
  rw [hre, hq_real]
  have hy_coe : (y : ℝ) = (q : ℝ) * (Real.pi ^ 2) ^ (k - 1) := by
    dsimp only [y]
    rw [SetLike.val_smul, SubmonoidClass.coe_pow, coe_piSqInMzvSubalgebra, Rat.smul_def]
  rw [hy_coe]
  have hpow_pi : Real.pi ^ 2 * (Real.pi ^ 2) ^ (k - 1) = Real.pi ^ (2 * k) := by
    rw [← pow_succ', Nat.sub_add_cancel hk, ← pow_mul]
  rw [← mul_assoc, mul_comm (Real.pi ^ 2) (q : ℝ), mul_assoc, hpow_pi]

/-- **Even-weight vanishing**: for every $k \ge 1$, $Z_{\mathcal{S}}(2k) = 0$ in
$\mathcal{Z}_{\mathcal{S}}$. -/
theorem symmetricRiemannZeta_two_mul {k : ℕ} (hk : 1 ≤ k) :
    symmetricRiemannZeta (2 * k) = 0 := by
  rw [symmetricRiemannZeta_of_pos (by omega), mkSymmetricMZV_eq_zero_iff]
  exact riemannZeta_two_mul_mem_piSqIdeal hk

/-- **Depth-one vanishing**: for every $k \in \mathbb{N}$, $\zeta_{\mathcal{S}}(k) = 0$ in
$\mathcal{Z}_{\mathcal{S}}$. -/
@[simp, grind =]
theorem symmetricMultipleZeta_singleton (k : ℕ) : symmetricMultipleZeta [k] = 0 := by
  by_cases hk0 : k = 0
  · subst hk0
    exact symmetricMultipleZeta_of_exists_zero (by simp)
  · rw [symmetricMultipleZeta_def, symmetricMZVPre_singleton (Nat.one_le_iff_ne_zero.mpr hk0)]
    rcases Nat.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hj_pos : 1 ≤ j := by omega
      have hk_eq : k = 2 * j := by omega
      rw [hk_eq, map_mul,
        mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal hj_pos), mul_zero]
    · have hk_eq : k = 2 * j + 1 := by omega
      rw [hk_eq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, add_neg_cancel,
        zero_mul, map_zero]

private lemma harmonicRegList_one_sub_one_add_rev (n : ℕ) (hn : 2 ≤ n) :
    harmonicRegList [1, n - 1] + harmonicRegList [n - 1, 1] + harmonicRegList [n] = 0 := by
  have hz1 : hoffmanZ 1 ∈ HoffmanOne := hoffmanZ_mem_hoffmanOne 1
  have hz_nm1 : hoffmanZ (n - 1) ∈ HoffmanOne := hoffmanZ_mem_hoffmanOne (n - 1)
  have h1 : hoffmanZ 1 = MonoidAlgebra.single (hoffmanWordOfIndex [1]) 1 := by
    rw [hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.single_mul_single, one_mul, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil,
      mul_one]
  have h2 : hoffmanZ (n - 1) = MonoidAlgebra.single (hoffmanWordOfIndex [n - 1]) 1 := by
    rw [hoffmanZ_def, hoffmanY_def, hoffmanX_def, MonoidAlgebra.single_pow, one_pow,
      MonoidAlgebra.single_mul_single, one_mul, hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil,
      mul_one]
  have hst :
      hoffmanStuffle (hoffmanZ 1) (hoffmanZ (n - 1)) =
        MonoidAlgebra.single (hoffmanWordOfIndex [1, n - 1]) 1 +
          MonoidAlgebra.single (hoffmanWordOfIndex [n - 1, 1]) 1 +
          MonoidAlgebra.single (hoffmanWordOfIndex [n]) 1 := by
    let p1 : ℕ+ := ⟨1, Nat.succ_pos 0⟩
    let p2 : ℕ+ := ⟨n - 1, by omega⟩
    have h1' : hoffmanZ 1 = MonoidAlgebra.single (hoffmanPosIndexEquiv [p1]).val 1 := by
      rw [h1, hoffmanPosIndexEquiv_apply]; rfl
    have h2' : hoffmanZ (n - 1) = MonoidAlgebra.single (hoffmanPosIndexEquiv [p2]).val 1 := by
      rw [h2, hoffmanPosIndexEquiv_apply]; rfl
    rw [h1', h2', hoffmanStuffle_posIndex_single, indexStuffle_cons_cons,
      indexStuffle_nil_left, indexStuffle_nil_right, indexStuffle_nil_left]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hp12 : p1 + p2 = ⟨n, by omega⟩ := PNat.eq (by change 1 + (n - 1) = n; omega)
    rw [hp12]
    simp only [hoffmanPosIndexEquiv_apply, List.map_cons, List.map_nil]
    rfl
  have hreg := congrArg harmonicReg hst
  rw [harmonicReg_stuffle hz1 hz_nm1] at hreg
  have hev (l : List ℕ) (hl : ∀ c ∈ l, 1 ≤ c) :
      harmonicReg (MonoidAlgebra.single (hoffmanWordOfIndex l) 1) = harmonicRegList l := by
    rw [harmonicRegList_def, ite_eq_left hl]
  have hreg1 : harmonicReg (hoffmanZ 1) = 0 := by
    rw [h1, hev [1] (by simp), harmonicRegList_singleton_one]
  rw [hreg1, zero_mul, map_add, map_add] at hreg
  rw [hev [1, n - 1] (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega),
      hev [n - 1, 1] (fun c hc ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl <;> omega),
      hev [n] (by simpa using (by omega : 1 ≤ n))] at hreg
  exact hreg.symm

/-- **Kaneko's symmetric depth-two evaluation**: for every $n \ge 2$,
$\zeta_{\mathcal{S}}(1, n - 1) = n\,Z_{\mathcal{S}}(n)$ in $\mathcal{Z}_{\mathcal{S}}$. -/
theorem symmetricMultipleZeta_one_sub_one {n : ℕ} (hn : 2 ≤ n) :
    symmetricMultipleZeta [1, n - 1] = (n : SymmetricMZVQuot) * symmetricRiemannZeta n := by
  rw [symmetricMultipleZeta_def, symmetricMZVPre_pair (le_refl 1) (by omega),
    harmonicRegList_singleton_one, mul_zero, zero_mul, add_zero]
  have hrev := harmonicRegList_one_sub_one_add_rev n hn
  have hrev' :
      harmonicRegList [n - 1, 1] = -(harmonicRegList [1, n - 1] + harmonicRegList [n]) := by
    rw [← sub_eq_zero, sub_neg_eq_add]
    linear_combination hrev
  rw [hrev', mul_neg]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk_pos : 1 ≤ k := by omega
    have hn_eq : n = 2 * k := by omega
    have hpow : (-1 : mzvSubalgebra) ^ (1 + (n - 1)) = 1 := by
      rw [show 1 + (n - 1) = 2 * k by omega, pow_mul, neg_one_sq, one_pow]
    have hsum_even :
        -(harmonicRegList [1, n - 1] + harmonicRegList [n]) + harmonicRegList [1, n - 1] =
          -harmonicRegList [n] := by abel
    rw [hpow, one_mul, hsum_even, map_neg, hn_eq,
      mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal hk_pos), neg_zero,
      symmetricRiemannZeta_two_mul hk_pos, mul_zero]
  · have hn3 : 3 ≤ n := by omega
    have hpow : (-1 : mzvSubalgebra) ^ (1 + (n - 1)) = -1 := by
      rw [show 1 + (n - 1) = 2 * k + 1 by omega, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
    have hpre :
        -((-1 : mzvSubalgebra) ^ (1 + (n - 1)) *
            (harmonicRegList [1, n - 1] + harmonicRegList [n])) +
            harmonicRegList [1, n - 1] =
          2 * harmonicRegList [1, n - 1] + harmonicRegList [n] := by
      rw [hpow]; ring
    rw [hpre, two_mul_harmonicRegList_one_sub_one_add hn3, map_sub, map_mul, map_natCast,
      symmetricRiemannZeta_of_pos (by omega)]
    have hsum0 :
        mkSymmetricMZV
            (∑ j ∈ Finset.Icc 2 (n - 2), harmonicRegList [j] * harmonicRegList [n - j]) =
          0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [map_mul]
      rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm_pos : 1 ≤ m := by omega
        rw [show j = 2 * m by omega,
          mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal hm_pos), zero_mul]
      · obtain ⟨m', hm'⟩ : ∃ m', n - j = 2 * m' := ⟨(n - j) / 2, by omega⟩
        have hm'_pos : 1 ≤ m' := by omega
        rw [hm', mkSymmetricMZV_eq_zero_iff.mpr (riemannZeta_two_mul_mem_piSqIdeal hm'_pos),
          mul_zero]
    rw [hsum0, sub_zero]

end SymmetricMZVEval

/-! ### Section 3: Harmonic Stuffle Relation in $\mathcal{Z}$ and $\mathcal{Z}_{\mathcal{S}}$ -/

section SymmetricMZVStuffle

private lemma indexStuffle_reverse (u v : List ℕ+) :
    List.Perm ((indexStuffle u v).map List.reverse) (indexStuffle u.reverse v.reverse) := by
  have hconcat (x y : List ℕ+) (c d : ℕ+) :
      List.Perm (indexStuffle (x ++ [c]) (y ++ [d]))
        ((indexStuffle x (y ++ [d])).map (· ++ [c]) ++
          (indexStuffle (x ++ [c]) y).map (· ++ [d]) ++
          (indexStuffle x y).map (· ++ [c + d])) := by
    induction x generalizing y with
    | nil =>
      induction y with
      | nil =>
        simp only [List.nil_append, indexStuffle_cons_cons, indexStuffle_nil_left,
          indexStuffle_nil_right, List.map_singleton, List.cons_append]
        exact List.Perm.swap [d, c] [c, d] [[c + d]]
      | cons e y ihy =>
        have h1 := ((List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))).append
          (List.Perm.refl [(c + e) :: (y ++ [d])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
          indexStuffle_nil_left, List.map_singleton] at h1 ⊢
        rw [h1]
        simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def,
          List.cons_append, ← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
    | cons e x ihx =>
      induction y with
      | nil =>
        have h1 := (((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])).append
          (List.Perm.refl [(e + d) :: (x ++ [c])])
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.nil_append, List.cons_append, indexStuffle_cons_cons,
          indexStuffle_nil_right, List.map_singleton, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      | cons f y ihy =>
        have h1 := (((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))).append
          ((ihx y).map ((e + f) :: ·))
        rw [← Multiset.coe_eq_coe] at h1 ⊢
        simp only [List.cons_append, indexStuffle_cons_cons, List.map_append, List.map_map,
          Function.comp_def] at h1 ⊢
        rw [h1]
        simp only [← Multiset.coe_add]
        abel
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (hconcat u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [indexStuffle_cons_cons]
      have hA : List.Perm ((indexStuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((indexStuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((indexStuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((indexStuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append,
          List.reverse_singleton, List.singleton_append] using ihv.map (b :: ·)
      have hC : List.Perm ((indexStuffle u v).map fun x ↦ (a + b) :: x.reverse)
          ((indexStuffle u.reverse v.reverse).map ((a + b) :: ·)) := by
        simpa only [List.map_map, Function.comp_def] using ihu v |>.map ((a + b) :: ·)
      exact h1.trans ((hA.append hB).append hC)

private lemma toList_length_wordOfIndex (k : List ℕ) (hk : ∀ c ∈ k, 1 ≤ c) :
    (hoffmanWordOfIndex k).toList.length = k.sum := by
  induction k with
  | nil => rfl
  | cons a as ih =>
    have ha : 1 ≤ a := hk a List.mem_cons_self
    have has : ∀ c ∈ as, 1 ≤ c := fun c hc ↦ hk c (List.mem_cons_of_mem a hc)
    have hxpow : (FreeMonoid.of HoffmanLetter.x ^ (a - 1)).toList.length = a - 1 := by
      induction (a - 1) with
      | zero => rfl
      | succ m ihm =>
        rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
          List.length_singleton, ihm]; omega
    rw [hoffmanWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, List.length_append, List.length_append, List.length_singleton,
      hxpow, ih has, List.sum_cons]
    omega

private lemma mem_indexStuffle_sum {u v w : List ℕ+} (hw : w ∈ indexStuffle u v) :
    (w.map PNat.val).sum = (u.map PNat.val).sum + (v.map PNat.val).sum := by
  induction u generalizing v w with
  | nil => simp only [indexStuffle_nil_left, List.mem_singleton] at hw; subst hw; simp
  | cons a u ihu =>
    induction v generalizing w with
    | nil => simp only [indexStuffle_nil_right, List.mem_singleton] at hw; subst hw; simp
    | cons b v ihv =>
      simp only [indexStuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
      · have hz' := ihu hz; simp only [List.map_cons, List.sum_cons] at hz' ⊢; omega
      · have hz' := ihv hz; simp only [List.map_cons, List.sum_cons] at hz' ⊢; omega
      · have hz' := ihu hz
        simp only [List.map_cons, List.sum_cons, PNat.add_coe] at hz' ⊢; omega

private lemma hoffmanSignedRev_posIndex_single (ks : List ℕ+) :
    hoffmanSignedRev (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).val 1) =
      ((-1 : ℚ) ^ (ks.map PNat.val).sum) •
        MonoidAlgebra.single (hoffmanPosIndexEquiv ks.reverse).val 1 := by
  have hpos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [hoffmanSignedRev_single, ite_eq_left (hoffmanPosIndexEquiv ks).property, one_mul,
    hoffmanPosIndexEquiv_apply, hoffmanOneWordRev_wordOfIndex, ← List.map_reverse,
    ← hoffmanPosIndexEquiv_apply, toList_length_wordOfIndex _ hpos, MonoidAlgebra.smul_single,
    smul_eq_mul, mul_one]

/-- Signed index-reversal $\rho$ is an algebra endomorphism of $(\mathfrak{H}^1, *)$:
$\rho(f * g) = \rho(f) * \rho(g)$ for all $f, g \in \mathfrak{H}^1$. -/
theorem hoffmanSignedRev_stuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanSignedRev (hoffmanStuffle f g) =
      hoffmanStuffle (hoffmanSignedRev f) (hoffmanSignedRev g) := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hu1 := mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv1 := mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  have hku : (hoffmanPosIndexEquiv ku).val = u :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨u, hu1⟩)
  have hkv : (hoffmanPosIndexEquiv kv).val = v :=
    congr_arg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply ⟨v, hv1⟩)
  have hcu : MonoidAlgebra.single u (f.coeff u) =
      f.coeff u • MonoidAlgebra.single (hoffmanPosIndexEquiv ku).val 1 := by
    rw [hku, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hcv : MonoidAlgebra.single v (g.coeff v) =
      g.coeff v • MonoidAlgebra.single (hoffmanPosIndexEquiv kv).val 1 := by
    rw [hkv, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hcu, hcv]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [mul_comm (g.coeff v) (f.coeff u)]
  congr 1
  rw [hoffmanStuffle_posIndex_single, hoffmanSignedRev_posIndex_single,
    hoffmanSignedRev_posIndex_single]
  simp only [map_smul, LinearMap.smul_apply, smul_smul]
  rw [hoffmanStuffle_posIndex_single, mul_comm ((-1 : ℚ) ^ (kv.map PNat.val).sum), ← pow_add]
  have hlist_rev :
      hoffmanSignedRev (((indexStuffle ku kv).map fun ms ↦
        MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum) =
      (((-1 : ℚ) ^ ((ku.map PNat.val).sum + (kv.map PNat.val).sum)) •
        (((indexStuffle ku kv).map List.reverse).map fun ms ↦
          MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum) := by
    have hmap : ∀ L : List (List ℕ+),
        (∀ w ∈ L, (w.map PNat.val).sum = (ku.map PNat.val).sum + (kv.map PNat.val).sum) →
        hoffmanSignedRev
            (L.map fun ms ↦ MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum =
          ((-1 : ℚ) ^ ((ku.map PNat.val).sum + (kv.map PNat.val).sum)) •
            ((L.map List.reverse).map fun ms ↦
              MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons w ws ih =>
        rw [List.map_cons, List.sum_cons, map_add, hoffmanSignedRev_posIndex_single,
          hL w List.mem_cons_self, ih (fun z hz ↦ hL z (List.mem_cons_of_mem w hz)),
          List.map_cons, List.map_cons, List.sum_cons, smul_add]
    exact hmap _ fun w hw ↦ mem_indexStuffle_sum hw
  rw [hlist_rev]
  congr 1
  exact (((indexStuffle_reverse ku kv).map fun ms ↦
    MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum_eq)

private lemma harmonicReg_posIndex (ks : List ℕ+) :
    harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv ks).val 1) =
      harmonicRegList (ks.map PNat.val) := by
  have hpos : ∀ c ∈ ks.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [hoffmanPosIndexEquiv_apply, harmonicRegList_def, ite_eq_left hpos]

private def indexDeconcat (w : List ℕ+) : List (List ℕ+ × List ℕ+) :=
  (List.range (w.length + 1)).map fun i ↦ (w.take i, w.drop i)

private lemma indexDeconcat_nil : indexDeconcat [] = [([], [])] := rfl

private lemma indexDeconcat_cons (c : ℕ+) (w : List ℕ+) :
    indexDeconcat (c :: w) = ([], c :: w) :: (indexDeconcat w).map fun p ↦ (c :: p.1, p.2) := by
  simp only [indexDeconcat, List.length_cons, List.range_succ_eq_map, List.map_cons,
    List.take_zero, List.drop_zero, List.map_map, Function.comp_def, List.take_succ_cons,
    List.drop_succ_cons]

private noncomputable def evalTensor (p : List ℕ+ × List ℕ+) : mzvSubalgebra :=
  harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv p.1).val 1) *
    harmonicReg (hoffmanSignedRev (MonoidAlgebra.single (hoffmanPosIndexEquiv p.2).val 1))

private lemma evalTensor_sum_eq_symmetricMZVPre (w : List ℕ+) :
    ((indexDeconcat w).map evalTensor).sum = symmetricMZVPre (w.map PNat.val) := by
  have hsum_range : ∀ n : ℕ, ∀ f : ℕ → mzvSubalgebra,
      ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
    intro n f
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [indexDeconcat, List.map_map, hsum_range]
  have hpos : ∀ c ∈ w.map PNat.val, 1 ≤ c := fun c hc ↦ by
    rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [symmetricMZVPre_def, ite_eq_left hpos, List.length_map]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [Function.comp_apply, evalTensor]
  rw [harmonicReg_posIndex, hoffmanSignedRev_posIndex_single, map_smul, Algebra.smul_def,
    map_pow, map_neg, map_one, harmonicReg_posIndex, List.map_take, List.map_reverse,
    List.map_drop]
  ring

private def splitPair (p q : List ℕ+ × List ℕ+) : List (List ℕ+ × List ℕ+) :=
  (indexStuffle p.1 q.1).flatMap fun x ↦ (indexStuffle p.2 q.2).map fun y ↦ (x, y)

private lemma splitPair_nil_right (p : List ℕ+ × List ℕ+) :
    splitPair p ([], []) = [p] := by
  simp [splitPair]

private lemma splitPair_nil_left (q : List ℕ+ × List ℕ+) :
    splitPair ([], []) q = [q] := by
  simp [splitPair]

private lemma splitPair_cons_cons (a b : ℕ+) (p₁ p₂ q₁ q₂ : List ℕ+) :
    (splitPair (a :: p₁, p₂) (b :: q₁, q₂) : Multiset (List ℕ+ × List ℕ+)) =
      (((splitPair (p₁, p₂) (b :: q₁, q₂)).map fun r ↦ (a :: r.1, r.2)) : Multiset _) +
      (((splitPair (a :: p₁, p₂) (q₁, q₂)).map fun r ↦ (b :: r.1, r.2)) : Multiset _) +
      (((splitPair (p₁, p₂) (q₁, q₂)).map fun r ↦ ((a + b) :: r.1, r.2)) :
        Multiset _) := by
  simp only [splitPair, indexStuffle_cons_cons, List.flatMap_append, ← Multiset.coe_add]
  have hmap (c : ℕ+) (L L₂ : List (List ℕ+)) :
      ((L.map (c :: ·)).flatMap fun x ↦ L₂.map fun y ↦ (x, y)) =
        (L.flatMap fun x ↦ L₂.map fun y ↦ (x, y)).map fun r ↦ (c :: r.1, r.2) := by
    induction L with
    | nil => simp
    | cons x xs ih => simp [List.map_append, List.map_map, Function.comp_def, ih]
  rw [hmap a, hmap b, hmap (a + b)]

private def stuffleSplit (u v : List ℕ+) : List (List ℕ+ × List ℕ+) :=
  (indexDeconcat u).flatMap fun p ↦ (indexDeconcat v).flatMap (splitPair p)

private lemma stuffleSplit_nil_right (u : List ℕ+) :
    stuffleSplit u [] = indexDeconcat u := by
  simp [stuffleSplit, indexDeconcat_nil, splitPair_nil_right]

private lemma stuffleSplit_nil_left (v : List ℕ+) :
    stuffleSplit [] v = indexDeconcat v := by
  simp only [stuffleSplit, indexDeconcat_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  induction (indexDeconcat v) with
  | nil => simp
  | cons q qs ih => simp [splitPair_nil_left, ih]

private lemma map_flatMap_comm {α β γ : Type*}
    (L : List α) (f : α → List β) (g : β → γ) :
    (L.flatMap f).map g = L.flatMap fun x ↦ (f x).map g := by
  induction L with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, ih]

private lemma flatMap_map_comp {α β γ : Type*}
    (L : List α) (g : α → β) (f : β → List γ) :
    (L.map g).flatMap f = L.flatMap fun x ↦ f (g x) :=
  List.flatMap_map g f L

private lemma multiset_flatMap_add {α β : Type*} (L : List α) (f g : α → List β) :
    ((L.flatMap fun x ↦ f x ++ g x : List β) : Multiset β) =
      (L.flatMap f : Multiset β) + (L.flatMap g : Multiset β) := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, ← Multiset.coe_add]
    rw [ih]; abel

private lemma stuffleSplit_step (a b : ℕ+) (u v : List ℕ+) :
    (stuffleSplit (a :: u) (b :: v) : Multiset (List ℕ+ × List ℕ+)) =
      ((((indexStuffle u (b :: v)).map fun w ↦ (([] : List ℕ+), a :: w)) : Multiset _) +
        (((stuffleSplit u (b :: v)).map fun p ↦ (a :: p.1, p.2)) : Multiset _)) +
      ((((indexStuffle (a :: u) v).map fun w ↦ (([] : List ℕ+), b :: w)) : Multiset _) +
        (((stuffleSplit (a :: u) v).map fun p ↦ (b :: p.1, p.2)) : Multiset _)) +
      ((((indexStuffle u v).map fun w ↦ (([] : List ℕ+), (a + b) :: w)) : Multiset _) +
        (((stuffleSplit u v).map fun p ↦ ((a + b) :: p.1, p.2)) : Multiset _)) := by
  let L₁ := (indexDeconcat u).map fun p ↦ (a :: p.1, p.2)
  let L₂ := (indexDeconcat v).map fun q ↦ (b :: q.1, q.2)
  have hgrid :
      (stuffleSplit (a :: u) (b :: v) : Multiset (List ℕ+ × List ℕ+)) =
        (splitPair ([], a :: u) ([], b :: v) : Multiset _) +
        (L₂.flatMap (splitPair ([], a :: u)) : Multiset _) +
        (L₁.flatMap (fun p ↦ splitPair p ([], b :: v)) : Multiset _) +
        (L₁.flatMap (fun p ↦ L₂.flatMap (splitPair p)) : Multiset _) := by
    dsimp only [stuffleSplit]
    rw [indexDeconcat_cons a u, List.flatMap_cons, indexDeconcat_cons b v, List.flatMap_cons,
      ← Multiset.coe_add, ← Multiset.coe_add]
    have hsplitL := multiset_flatMap_add L₁ (fun p ↦ splitPair p ([], b :: v))
      (fun p ↦ L₂.flatMap (splitPair p))
    simp only [List.flatMap_cons]
    rw [hsplitL]; abel
  have h00 :
      (splitPair ([], a :: u) ([], b :: v) : Multiset (List ℕ+ × List ℕ+)) =
        (((indexStuffle u (b :: v)).map fun w ↦ (([] : List ℕ+), a :: w)) : Multiset _) +
        (((indexStuffle (a :: u) v).map fun w ↦ (([] : List ℕ+), b :: w)) : Multiset _) +
        (((indexStuffle u v).map fun w ↦ (([] : List ℕ+), (a + b) :: w)) : Multiset _) := by
    simp only [splitPair, indexStuffle_nil_left, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, indexStuffle_cons_cons, List.map_append, List.map_map, Function.comp_def,
      ← Multiset.coe_add]
  have hrow0 :
      L₂.flatMap (splitPair ([], a :: u)) =
        ((indexDeconcat v).flatMap (splitPair ([], a :: u))).map fun r ↦ (b :: r.1, r.2) := by
    dsimp only [L₂]
    rw [flatMap_map_comp, map_flatMap_comm]
    congr 1; funext q
    simp [splitPair, List.map_map, Function.comp_def]
  have hcol0 :
      L₁.flatMap (fun p ↦ splitPair p ([], b :: v)) =
        ((indexDeconcat u).flatMap fun p ↦ splitPair p ([], b :: v)).map
          fun r ↦ (a :: r.1, r.2) := by
    dsimp only [L₁]
    rw [flatMap_map_comp, map_flatMap_comm]
    congr 1; funext p
    simp [splitPair, List.map_map, Function.comp_def]
  have hinner_v (p : List ℕ+ × List ℕ+) :
      (L₂.flatMap (splitPair (a :: p.1, p.2)) : Multiset (List ℕ+ × List ℕ+)) =
        (((L₂.flatMap (splitPair p)).map fun r ↦ (a :: r.1, r.2)) : Multiset _) +
        ((((indexDeconcat v).flatMap (splitPair (a :: p.1, p.2))).map
          fun r ↦ (b :: r.1, r.2)) : Multiset _) +
        ((((indexDeconcat v).flatMap (splitPair p)).map
          fun r ↦ ((a + b) :: r.1, r.2)) : Multiset _) := by
    dsimp only [L₂]
    induction (indexDeconcat v) with
    | nil => simp
    | cons q qs ihq =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
      rw [ihq, splitPair_cons_cons]; abel
  have hinner :
      (L₁.flatMap (fun p ↦ L₂.flatMap (splitPair p)) : Multiset (List ℕ+ × List ℕ+)) =
        ((((indexDeconcat u).flatMap fun p ↦ L₂.flatMap (splitPair p)).map
          fun r ↦ (a :: r.1, r.2)) : Multiset _) +
        (((L₁.flatMap fun p ↦ (indexDeconcat v).flatMap (splitPair p)).map
          fun r ↦ (b :: r.1, r.2)) : Multiset _) +
        ((((indexDeconcat u).flatMap fun p ↦ (indexDeconcat v).flatMap (splitPair p)).map
          fun r ↦ ((a + b) :: r.1, r.2)) : Multiset _) := by
    dsimp only [L₁]
    induction (indexDeconcat u) with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
      rw [ih, hinner_v p]; abel
  have hs1 :
      (((stuffleSplit u (b :: v)).map fun r ↦ (a :: r.1, r.2)) :
          Multiset (List ℕ+ × List ℕ+)) =
        ((((indexDeconcat u).flatMap fun p ↦ splitPair p ([], b :: v)).map
          fun r ↦ (a :: r.1, r.2)) : Multiset _) +
        ((((indexDeconcat u).flatMap fun p ↦ L₂.flatMap (splitPair p)).map
          fun r ↦ (a :: r.1, r.2)) : Multiset _) := by
    dsimp only [stuffleSplit, L₂]
    rw [indexDeconcat_cons b v, map_flatMap_comm, map_flatMap_comm, map_flatMap_comm,
      ← multiset_flatMap_add]
    congr 1; congr 1; funext p; simp [List.flatMap_cons, List.map_append]
  have hs2 :
      (((stuffleSplit (a :: u) v).map fun r ↦ (b :: r.1, r.2)) :
          Multiset (List ℕ+ × List ℕ+)) =
        ((((indexDeconcat v).flatMap (splitPair ([], a :: u))).map
          fun r ↦ (b :: r.1, r.2)) : Multiset _) +
        (((L₁.flatMap fun p ↦ (indexDeconcat v).flatMap (splitPair p)).map
          fun r ↦ (b :: r.1, r.2)) : Multiset _) := by
    dsimp only [stuffleSplit, L₁]
    rw [indexDeconcat_cons a u, List.flatMap_cons, List.map_append, ← Multiset.coe_add]
  rw [hgrid, h00, hrow0, hcol0, hinner, hs1, hs2]
  dsimp only [stuffleSplit]
  abel

private lemma indexDeconcat_stuffle_perm (u v : List ℕ+) :
    List.Perm ((indexStuffle u v).flatMap indexDeconcat) (stuffleSplit u v) := by
  rw [← Multiset.coe_eq_coe]
  induction u generalizing v with
  | nil => simp [stuffleSplit_nil_left]
  | cons a u ihu =>
    induction v with
    | nil => simp [stuffleSplit_nil_right]
    | cons b v ihv =>
      have hmap_deconcat (c : ℕ+) (L : List (List ℕ+)) :
          (((L.map (c :: ·)).flatMap indexDeconcat) : Multiset (List ℕ+ × List ℕ+)) =
            ((L.map fun w ↦ (([] : List ℕ+), c :: w)) : Multiset _) +
              (((L.flatMap indexDeconcat).map fun p ↦ (c :: p.1, p.2)) : Multiset _) := by
        induction L with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.flatMap_cons, indexDeconcat_cons, List.cons_append,
            List.map_append, ← Multiset.cons_coe, ← Multiset.coe_add,
            ← Multiset.singleton_add]
          rw [ih]; abel
      have hmap_mset (f : List ℕ+ × List ℕ+ → List ℕ+ × List ℕ+)
          {L₁ L₂ : List (List ℕ+ × List ℕ+)}
          (h : (L₁ : Multiset (List ℕ+ × List ℕ+)) = L₂) :
          ((L₁.map f) : Multiset (List ℕ+ × List ℕ+)) = L₂.map f :=
        Multiset.coe_eq_coe.mpr ((Multiset.coe_eq_coe.mp h).map f)
      rw [indexStuffle_cons_cons, List.flatMap_append, List.flatMap_append, ← Multiset.coe_add,
        ← Multiset.coe_add, hmap_deconcat a _, hmap_deconcat b _, hmap_deconcat (a + b) _,
        hmap_mset _ (ihu (b :: v)), hmap_mset _ ihv, hmap_mset _ (ihu v),
        ← stuffleSplit_step a b u v]

private lemma symmetricMZVPre_stuffle_posIndex (u v : List ℕ+) :
    ((indexStuffle u v).map fun w ↦ symmetricMZVPre (w.map PNat.val)).sum =
      symmetricMZVPre (u.map PNat.val) * symmetricMZVPre (v.map PNat.val) := by
  have hmap_lhs :
      ((indexStuffle u v).map fun w ↦ symmetricMZVPre (w.map PNat.val)).sum =
        (((indexStuffle u v).flatMap indexDeconcat).map evalTensor).sum := by
    have hgen : ∀ L : List (List ℕ+),
        (L.map fun w ↦ symmetricMZVPre (w.map PNat.val)).sum =
          ((L.flatMap indexDeconcat).map evalTensor).sum := by
      intro L
      induction L with
      | nil => simp
      | cons w ws ih =>
        rw [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih,
          evalTensor_sum_eq_symmetricMZVPre]
    exact hgen (indexStuffle u v)
  have hperm_sum :
      (((indexStuffle u v).flatMap indexDeconcat).map evalTensor).sum =
        ((stuffleSplit u v).map evalTensor).sum :=
    ((indexDeconcat_stuffle_perm u v).map evalTensor).sum_eq
  have hsplitPair_sum (p q : List ℕ+ × List ℕ+) :
      ((splitPair p q).map evalTensor).sum = evalTensor p * evalTensor q := by
    have hsub : ∀ L₁ L₂ : List (List ℕ+),
        ((L₁.flatMap fun x ↦ L₂.map fun y ↦ (x, y)).map evalTensor).sum =
          (L₁.map fun x ↦ harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv x).val 1)).sum *
            (L₂.map fun y ↦
              harmonicReg (hoffmanSignedRev (MonoidAlgebra.single
                (hoffmanPosIndexEquiv y).val 1))).sum := by
      intro L₁ L₂
      induction L₁ with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
          List.sum_cons, add_mul]
        congr 1
        rw [List.map_map]
        clear ih
        induction L₂ with
        | nil => simp
        | cons y ys ih2 =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, ih2]
          rfl
    dsimp only [splitPair]
    rw [hsub]
    have ha :
        ((indexStuffle p.1 q.1).map fun x ↦
            harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv x).val 1)).sum =
          harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv p.1).val 1) *
            harmonicReg (MonoidAlgebra.single (hoffmanPosIndexEquiv q.1).val 1) := by
      rw [← harmonicReg_stuffle (single_mem_hoffmanOne (hoffmanPosIndexEquiv p.1).property 1)
        (single_mem_hoffmanOne (hoffmanPosIndexEquiv q.1).property 1),
        hoffmanStuffle_posIndex_single, map_list_sum, List.map_map]
      rfl
    have hb :
        ((indexStuffle p.2 q.2).map fun y ↦
            harmonicReg (hoffmanSignedRev (MonoidAlgebra.single
              (hoffmanPosIndexEquiv y).val 1))).sum =
          harmonicReg (hoffmanSignedRev (MonoidAlgebra.single (hoffmanPosIndexEquiv p.2).val 1)) *
            harmonicReg (hoffmanSignedRev (MonoidAlgebra.single
              (hoffmanPosIndexEquiv q.2).val 1)) := by
      rw [← harmonicReg_stuffle (hoffmanSignedRev_mem_hoffmanOne _)
          (hoffmanSignedRev_mem_hoffmanOne _),
        ← hoffmanSignedRev_stuffle (single_mem_hoffmanOne (hoffmanPosIndexEquiv p.2).property 1)
          (single_mem_hoffmanOne (hoffmanPosIndexEquiv q.2).property 1),
        hoffmanStuffle_posIndex_single, map_list_sum, map_list_sum, List.map_map, List.map_map]
      rfl
    rw [ha, hb]
    dsimp only [evalTensor]
    ring
  have hrhs_split :
      ((stuffleSplit u v).map evalTensor).sum =
        ((indexDeconcat u).map evalTensor).sum * ((indexDeconcat v).map evalTensor).sum := by
    dsimp only [stuffleSplit]
    induction (indexDeconcat u) with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons,
        List.sum_cons, add_mul]
      congr 1
      clear ih
      induction (indexDeconcat v) with
      | nil => simp
      | cons q qs ihq =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, ihq, List.map_cons,
          List.sum_cons, mul_add, hsplitPair_sum p q]
  rw [hmap_lhs, hperm_sum, hrhs_split, evalTensor_sum_eq_symmetricMZVPre,
    evalTensor_sum_eq_symmetricMZVPre]

/-- **Pre-quotient harmonic stuffle relation**: for all $f, g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{S}}^*(f * g) = \zeta_{\mathcal{S}}^*(f)\,\zeta_{\mathcal{S}}^*(g)
  \quad \text{in } \mathcal{Z}.$$ -/
theorem hoffmanEval_symmetricMZVPre_stuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanEval symmetricMZVPre (hoffmanStuffle f g) =
      hoffmanEval symmetricMZVPre f * hoffmanEval symmetricMZVPre g := by
  conv_lhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
    simp only [Finsupp.sum, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
  have hu1 := mem_hoffmanOne_iff.mp hf u (Finsupp.mem_support_iff.mp hu)
  have hv1 := mem_hoffmanOne_iff.mp hg v (Finsupp.mem_support_iff.mp hv)
  let ku := hoffmanPosIndexEquiv.symm ⟨u, hu1⟩
  let kv := hoffmanPosIndexEquiv.symm ⟨v, hv1⟩
  rw [hoffmanStuffle_single, hoffmanEval_single, hoffmanEval_single,
    dite_eq_left hu1, dite_eq_left hv1, map_smul, smul_mul_smul_comm]
  congr 1
  rw [wordStuffle_of_isHoffmanOneWord hu1 hv1]
  simp only [List.map_map, Function.comp_def]
  have hmap_sum :
      hoffmanEval symmetricMZVPre
        (((indexStuffle ku kv).map fun ms ↦
          MonoidAlgebra.single (hoffmanPosIndexEquiv ms).val (1 : ℚ)).sum) =
      ((indexStuffle ku kv).map fun ms ↦ symmetricMZVPre (ms.map PNat.val)).sum := by
    induction (indexStuffle ku kv) with
    | nil => simp
    | cons ms rest ihr =>
      simp only [List.map_cons, List.sum_cons, map_add, ihr]; congr 1
      rw [hoffmanPosIndexEquiv_apply]
      exact hoffmanEval_wordOfIndex _ fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨p, _, rfl⟩; exact p.pos
  rw [hmap_sum]
  exact symmetricMZVPre_stuffle_posIndex ku kv

private lemma hoffmanEval_symmetricMultipleZeta_eq (f : HoffmanAlgebra) :
    hoffmanEval symmetricMultipleZeta f =
      mkSymmetricMZV (hoffmanEval symmetricMZVPre f) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hoffmanEval_single, hoffmanEval_single]
  split_ifs with hw
  · rw [← mkSymmetricMZVₐ_apply, map_smul, mkSymmetricMZVₐ_apply, symmetricMultipleZeta_def]
  · simp

/-- **Harmonic stuffle relation for symmetric multiple zeta values**: for all
$f, g \in \mathfrak{H}^1$,
$$\zeta_{\mathcal{S}}(f * g) = \zeta_{\mathcal{S}}(f)\,\zeta_{\mathcal{S}}(g)
  \quad \text{in } \mathcal{Z}_{\mathcal{S}}.$$ -/
theorem hoffmanEval_symmetricMultipleZeta_stuffle {f g : HoffmanAlgebra} (hf : f ∈ HoffmanOne)
    (hg : g ∈ HoffmanOne) :
    hoffmanEval symmetricMultipleZeta (hoffmanStuffle f g) =
      hoffmanEval symmetricMultipleZeta f * hoffmanEval symmetricMultipleZeta g := by
  simp only [hoffmanEval_symmetricMultipleZeta_eq]
  rw [hoffmanEval_symmetricMZVPre_stuffle hf hg, map_mul]

end SymmetricMZVStuffle

end MultipleZeta

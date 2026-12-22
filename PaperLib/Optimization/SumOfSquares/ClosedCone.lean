module

public import PaperLib.Optimization.SumOfSquares.SOSConvex

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Closedness of Bounded-Degree Sum-of-Squares Cones and Gram-Norm Coercivity

This module establishes the topological closedness of bounded-degree multivariate real
sum-of-squares (SOS) cones and realizes them as `ProperCone`s in coefficient space:

1. **Even total degree of globally nonnegative and SOS polynomials**:
   `MvPolynomial.even_totalDegree_of_forall_eval_nonneg`,
   `Optimization.SumOfSquares.even_totalDegree_of_isSumSq`, and
   `Optimization.SumOfSquares.totalDegree_le_two_mul_div_two_of_isSumSq` (with the resulting
   half-degree ceiling `IsBoundedDegreeSOS (D / 2) p`).
2. **Coordinate-space polynomial maps**: `Optimization.SumOfSquares.coeffPoly` and
   `Optimization.SumOfSquares.coeffVec` identifying polynomials of total degree at most `D` with
   coefficient vectors on `BoundedDegreeIndex σ D`.
3. **Gram-norm coercivity on positive semidefinite matrices**: injectivity of `gramPoly` on
   `Matrix.PosSemidef` (`eq_zero_of_posSemidef_of_gramPoly_eq_zero`) and uniform Frobenius-norm
   coercivity against a finite separating evaluation grid
   (`exists_pos_norm_le_sum_eval_gramPoly`).
4. **Closedness and `ProperCone` structure**:
   `isClosed_setOf_isBoundedDegreeSOS_of_continuous_coeff`,
   `isClosed_setOf_isBoundedDegreeSOS_coeffPoly`, `isClosed_setOf_isSumSq_coeffPoly`,
   `boundedDegreeSOSProperCone`, salience `isSalient_boundedDegreeSOSProperCone`, and nontrivial
   `Fin 2` witnesses.

## Main declarations

- `MvPolynomial.even_totalDegree_of_forall_eval_nonneg`.
- `Optimization.SumOfSquares.even_totalDegree_of_isSumSq`,
  `Optimization.SumOfSquares.totalDegree_le_two_mul_div_two_of_isSumSq`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_div_two_of_isSumSq_of_totalDegree_le`,
  `Optimization.SumOfSquares.isBoundedDegreeSOS_div_two_iff_isSumSq_and_totalDegree_le`.
- `Optimization.SumOfSquares.coeffVec`, `Optimization.SumOfSquares.coeffPoly`,
  `Optimization.SumOfSquares.coeff_coeffPoly`, `Optimization.SumOfSquares.coeffPoly_totalDegree_le`,
  `Optimization.SumOfSquares.coeffPoly_injective`,
  `Optimization.SumOfSquares.coeffPoly_coeff_eq_self`, `Optimization.SumOfSquares.eval_coeffPoly`.
- `Optimization.SumOfSquares.eq_zero_of_posSemidef_of_gramPoly_eq_zero`,
  `Optimization.SumOfSquares.exists_pos_norm_le_sum_eval_gramPoly`.
- `Optimization.SumOfSquares.isClosed_setOf_isBoundedDegreeSOS_coeffPoly`,
  `Optimization.SumOfSquares.isClosed_setOf_isBoundedDegreeSOS_of_continuous_coeff`,
  `Optimization.SumOfSquares.isClosed_setOf_isSumSq_coeffPoly`,
  `Optimization.SumOfSquares.isClosed_setOf_isSumSq_of_continuous_coeff`,
  `Optimization.SumOfSquares.boundedDegreeSOSProperCone`,
  `Optimization.SumOfSquares.isSalient_boundedDegreeSOSProperCone`.
- `Optimization.SumOfSquares.coeffVec_X_zero_sq_add_X_one_sq_mem_boundedDegreeSOSProperCone`,
  `Optimization.SumOfSquares.coeffVec_neg_one_notMem_boundedDegreeSOSProperCone`,
  `Optimization.SumOfSquares.coeffVec_X_zero_notMem_boundedDegreeSOSProperCone`,
  `Optimization.SumOfSquares.coeffVec_X_zero_mul_X_one_notMem_boundedDegreeSOSProperCone`,
  `Optimization.SumOfSquares.not_isSumSq_X_zero_cube_add_X_one_sq`.

## References

* Albert Alcalde, Giovanni Fantuzzi, *Data-driven discovery of polynomial ODEs with provably
  bounded solutions*, arXiv:2604.26933 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MvPolynomial
open scoped Matrix

/-! ### Even degree of globally nonnegative polynomials -/

namespace MvPolynomial

/-- Every multivariate real polynomial that is everywhere nonnegative on `σ → ℝ` has even total
degree. -/
theorem even_totalDegree_of_forall_eval_nonneg {σ : Type*} {p : MvPolynomial σ ℝ}
    (hp : ∀ x : σ → ℝ, 0 ≤ eval x p) : Even p.totalDegree := by
  classical
  by_cases hp0 : p = 0
  · simp [hp0]
  by_contra hnot
  obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hnot
  set n : ℕ := p.totalDegree
  have hn : n = 2 * m + 1 := hm
  have hsupp : p.support.Nonempty := support_nonempty.mpr hp0
  obtain ⟨s₀, hs₀, hs₀_deg⟩ := Finset.exists_mem_eq_sup p.support hsupp Finsupp.degree
  have hs₀_eq : s₀.degree = n := hs₀_deg.symm
  let hom : MvPolynomial σ ℝ := homogeneousComponent n p
  have hhom_ne : hom ≠ 0 := by
    intro h0
    have hc0 : hom.coeff s₀ = 0 := by simp [h0]
    rw [coeff_homogeneousComponent] at hc0
    split_ifs at hc0 with h
    · exact mem_support_iff.mp hs₀ hc0
    · exact h hs₀_eq
  have hhom_deg : hom.IsHomogeneous n := homogeneousComponent_isHomogeneous n p
  have hex : ∃ x₀ : σ → ℝ, eval x₀ hom ≠ 0 := by
    by_contra! hall
    exact hhom_ne (hhom_deg.eq_zero_of_forall_eval_eq_zero hall)
  obtain ⟨x₀, hx₀⟩ := hex
  let c : ℕ → ℝ := fun k ↦ eval x₀ (homogeneousComponent k p)
  have hcn_ne : c n ≠ 0 := hx₀
  have hcn_pos : 0 < |c n| := abs_pos.mpr hcn_ne
  let A : ℝ := ∑ k ∈ Finset.range n, |c k|
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let R : ℝ := max 1 ((A + 1) / |c n|)
  have hR1 : 1 ≤ R := le_max_left 1 _
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hRA : A + 1 ≤ R * |c n| := by
    rw [← div_le_iff₀ hcn_pos]
    exact le_max_right 1 _
  let t : ℝ := if 0 < c n then -R else R
  have ht_abs : |t| = R := by
    dsimp [t]
    split_ifs <;> simp [abs_of_pos hR0]
  have ht_lead : t ^ n * c n = -(R ^ n * |c n|) := by
    dsimp [t]
    split_ifs with hpos
    · have hpow : (-R) ^ n = -(R ^ n) := by
        rw [hn]
        exact Odd.neg_pow ⟨m, rfl⟩ R
      rw [hpow, abs_of_pos hpos]
      ring
    · have hneg : c n < 0 := lt_of_le_of_ne (not_lt.mp hpos) hcn_ne
      rw [abs_of_neg hneg]
      ring
  have heval_sum : eval (t • x₀) p = (∑ k ∈ Finset.range n, t ^ k * c k) + t ^ n * c n := by
    have hp_sum := sum_homogeneousComponent p
    conv_lhs => rw [← hp_sum, map_sum]
    have hterm : ∀ k, eval (t • x₀) (homogeneousComponent k p) = t ^ k * c k := fun k ↦
      (homogeneousComponent_isHomogeneous k p).eval_smul t x₀
    simp_rw [hterm]
    exact Finset.sum_range_succ _ n
  have hlow_bound : ∑ k ∈ Finset.range n, t ^ k * c k ≤ R ^ (n - 1) * A := by
    calc ∑ k ∈ Finset.range n, t ^ k * c k
        ≤ ∑ k ∈ Finset.range n, |t ^ k * c k| :=
          Finset.sum_le_sum fun k _ ↦ le_abs_self _
      _ = ∑ k ∈ Finset.range n, R ^ k * |c k| := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_pow, ht_abs]
      _ ≤ ∑ k ∈ Finset.range n, R ^ (n - 1) * |c k| := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hklt : k < n := Finset.mem_range.mp hk
          have hpow : R ^ k ≤ R ^ (n - 1) := pow_le_pow_right₀ hR1 (by omega)
          exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
      _ = R ^ (n - 1) * A := (Finset.mul_sum _ _ _).symm
  have hRn_eq : R ^ n = R ^ (n - 1) * R := by
    have hsucc : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hsucc, pow_succ]
  have hpow_pos : 0 < R ^ (n - 1) := pow_pos hR0 _
  have hlead_bound : R ^ (n - 1) * (A + 1) ≤ R ^ n * |c n| := by
    rw [hRn_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hRA hpow_pos.le
  have hev_neg : eval (t • x₀) p < 0 := by
    rw [heval_sum, ht_lead]
    linarith
  exact absurd (hp (t • x₀)) (not_le.mpr hev_neg)

end MvPolynomial

namespace Optimization.SumOfSquares

section EvenDegreeSOS

variable {σ : Type*}

/-- Every real sum-of-squares polynomial has even total degree. -/
theorem even_totalDegree_of_isSumSq {p : MvPolynomial σ ℝ} (hp : IsSumSq p) :
    Even p.totalDegree :=
  MvPolynomial.even_totalDegree_of_forall_eval_nonneg (MvPolynomial.isSumSq_eval_nonneg hp)

/-- If a real sum-of-squares polynomial `p` has `p.totalDegree ≤ D`, then
`p.totalDegree ≤ 2 * (D / 2)`. -/
theorem totalDegree_le_two_mul_div_two_of_isSumSq {D : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSumSq p) (hdeg : p.totalDegree ≤ D) : p.totalDegree ≤ 2 * (D / 2) := by
  obtain ⟨k, hk⟩ := even_totalDegree_of_isSumSq hp
  omega

/-- Every real sum-of-squares polynomial `p` with `p.totalDegree ≤ D` is a bounded-degree sum of
squares of half-degree at most `D / 2`. -/
theorem isBoundedDegreeSOS_div_two_of_isSumSq_of_totalDegree_le {D : ℕ} {p : MvPolynomial σ ℝ}
    (hp : IsSumSq p) (hdeg : p.totalDegree ≤ D) : IsBoundedDegreeSOS (D / 2) p :=
  isBoundedDegreeSOS_of_isSumSq_of_totalDegree_le hp
    (totalDegree_le_two_mul_div_two_of_isSumSq hp hdeg)

/-- Over `ℝ`, a multivariate polynomial satisfies `IsBoundedDegreeSOS (D / 2) p` if and only if
it is a sum of squares and has total degree at most `D`. -/
theorem isBoundedDegreeSOS_div_two_iff_isSumSq_and_totalDegree_le {D : ℕ} {p : MvPolynomial σ ℝ} :
    IsBoundedDegreeSOS (D / 2) p ↔ IsSumSq p ∧ p.totalDegree ≤ D :=
  ⟨fun hp ↦ ⟨hp.isSumSq, hp.totalDegree_le.trans (by omega)⟩,
    fun ⟨hp, hdeg⟩ ↦ isBoundedDegreeSOS_div_two_of_isSumSq_of_totalDegree_le hp hdeg⟩

end EvenDegreeSOS

/-! ### Coordinate-space polynomial reconstruction and truncation maps -/

section CoordPoly

variable {σ : Type*}

/-- Coefficient extraction linear map `p ↦ (α ↦ p.coeff α.1)` from `MvPolynomial σ ℝ` to
`BoundedDegreeIndex σ D → ℝ`. -/
noncomputable def coeffVec (D : ℕ) : MvPolynomial σ ℝ →ₗ[ℝ] (BoundedDegreeIndex σ D → ℝ) where
  toFun p α := p.coeff α.val
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

/-- Definitional formula for `Optimization.SumOfSquares.coeffVec`. -/
theorem coeffVec_def (D : ℕ) (p : MvPolynomial σ ℝ) :
    coeffVec D p = fun α ↦ p.coeff α.val := rfl

/-- Component evaluation formula for `Optimization.SumOfSquares.coeffVec`. -/
@[simp, grind =] lemma coeffVec_apply (D : ℕ) (p : MvPolynomial σ ℝ)
    (α : BoundedDegreeIndex σ D) :
    coeffVec D p α = p.coeff α.val := rfl

/-- Linear map `c ↦ ∑ α : BoundedDegreeIndex σ D, C (c α) * monomial α.1 1` reconstructing a
polynomial of total degree at most `D` from its coefficient vector on `BoundedDegreeIndex σ D`. -/
noncomputable def coeffPoly [Finite σ] (D : ℕ) :
    (BoundedDegreeIndex σ D → ℝ) →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun c :=
    ∑ α ∈ (Finsupp.finite_of_degree_le D (σ := σ)).fintype.elems, C (c α) * monomial α.val 1
  map_add' _ _ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_eq_C_mul, ← mul_assoc, ← map_mul]

/-- Definitional formula for `Optimization.SumOfSquares.coeffPoly` when `[Fintype σ]`. -/
theorem coeffPoly_def [Fintype σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ) :
    coeffPoly D c = ∑ α : BoundedDegreeIndex σ D, C (c α) * monomial α.val 1 := by
  dsimp only [coeffPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (Finsupp.finite_of_degree_le D (σ := σ)).fintype =
    instFintypeBoundedDegreeIndex D from Subsingleton.elim _ _]
  rfl

/-- Evaluation formula for `Optimization.SumOfSquares.coeffPoly`. -/
@[simp] theorem coeffPoly_apply [Fintype σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ) :
    coeffPoly D c = ∑ α : BoundedDegreeIndex σ D, C (c α) * monomial α.val 1 :=
  coeffPoly_def D c

/-- Extracting the `α`-th monomial coefficient of `coeffPoly D c` recovers `c ⟨α, _⟩` when
`α.degree ≤ D` and `0` otherwise. -/
@[simp] theorem coeff_coeffPoly [Finite σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ)
    (α : σ →₀ ℕ) :
    (coeffPoly D c).coeff α = if h : α.degree ≤ D then c ⟨α, h⟩ else 0 := by
  cases nonempty_fintype σ
  classical
  rw [coeffPoly_apply, coeff_sum]
  simp only [coeff_C_mul, coeff_monomial, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨α, h⟩]
    · simp
    · intro β _ hβα
      simp only [ite_eq_right_iff]
      exact fun heq ↦ absurd (Subtype.ext heq.symm) hβα
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun β _ ↦ ?_
    have hne : α ≠ β.val := fun heq ↦ h (heq.symm ▸ β.property)
    simp [hne]

/-- Every polynomial in the range of `coeffPoly D` has total degree at most `D`. -/
theorem coeffPoly_totalDegree_le [Finite σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ) :
    (coeffPoly D c).totalDegree ≤ D := by
  cases nonempty_fintype σ
  rw [coeffPoly_apply]
  refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans (Finset.sup_le fun α _ ↦ ?_)
  exact (totalDegree_mul _ _).trans <| by
    rw [totalDegree_C, zero_add]
    exact (totalDegree_monomial_le α.val 1).trans α.property

/-- `Optimization.SumOfSquares.coeffPoly D` is injective. -/
theorem coeffPoly_injective [Finite σ] (D : ℕ) :
    Function.Injective (coeffPoly (σ := σ) D) := by
  intro c₁ c₂ h
  ext α
  have hα := congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff α.val) h
  rw [coeff_coeffPoly, coeff_coeffPoly] at hα
  split_ifs at hα with hdeg
  · exact hα
  · exact absurd α.property hdeg

/-- Reconstructing a polynomial `p` of total degree at most `D` from its coefficient vector
recovers `p`. -/
theorem coeffPoly_coeff_eq_self [Finite σ] {D : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ D) :
    coeffPoly D (fun α ↦ p.coeff α.val) = p := by
  ext α
  rw [coeff_coeffPoly]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (Nat.lt_of_not_ge h))).symm

/-- `coeffVec D` is a left inverse of `coeffPoly D`. -/
@[simp] theorem coeffVec_coeffPoly [Finite σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ) :
    coeffVec D (coeffPoly D c) = c := by
  ext α
  rw [coeffVec_apply, coeff_coeffPoly]
  split_ifs with hdeg
  · rfl
  · exact absurd α.property hdeg

/-- Reconstructing `coeffPoly D (coeffVec D p)` recovers `p` whenever `p.totalDegree ≤ D`. -/
theorem coeffPoly_coeffVec_eq_self [Finite σ] {D : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p.totalDegree ≤ D) :
    coeffPoly D (coeffVec D p) = p :=
  coeffPoly_coeff_eq_self hp

/-- Pointwise evaluation formula for `Optimization.SumOfSquares.coeffPoly`. -/
theorem eval_coeffPoly [Fintype σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ) (x : σ → ℝ) :
    eval x (coeffPoly D c) =
      ∑ α : BoundedDegreeIndex σ D, c α * eval x (monomial α.val 1) := by
  simp [coeffPoly_apply]

/-- Pointwise evaluation of `coeffPoly D c` equals the dot product against `monomialVec D x`. -/
theorem eval_coeffPoly_eq_dotProduct [Fintype σ] (D : ℕ) (c : BoundedDegreeIndex σ D → ℝ)
    (x : σ → ℝ) :
    eval x (coeffPoly D c) = dotProduct c (monomialVec D x) := by
  rw [eval_coeffPoly]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [eval_monomial_eq_monomialVec]

end CoordPoly

/-! ### Gram-norm coercivity on positive semidefinite matrices -/

section GramCoercivity

variable {σ : Type*} [Fintype σ]

/-- **Injectivity of `gramPoly` on positive semidefinite matrices**: if `Q.PosSemidef` and
`gramPoly Q = 0`, then `Q = 0`. -/
theorem eq_zero_of_posSemidef_of_gramPoly_eq_zero {d : ℕ}
    {Q : Matrix (BoundedDegreeIndex σ d) (BoundedDegreeIndex σ d) ℝ}
    (hQ : Q.PosSemidef) (hgram : gramPoly Q = 0) : Q = 0 := by
  have hmul : ∀ x : σ → ℝ, Q.mulVec (monomialVec d x) = 0 := fun x ↦ by
    have hdot : star (monomialVec d x) ⬝ᵥ Q.mulVec (monomialVec d x) = 0 := by
      rw [star_trivial, ← eval_gramPoly Q x, hgram, map_zero]
    exact hQ.dotProduct_mulVec_zero_iff.mp hdot
  ext α β
  have hpoly : (∑ γ : BoundedDegreeIndex σ d, C (Q α γ) * monomial γ.val (1 : ℝ)) = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    have hrow := congrFun (hmul x) α
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    simp only [map_sum, map_mul, eval_C, eval_monomial_eq_monomialVec, map_zero]
    exact hrow
  have hcoeff : (coeffPoly d (fun γ ↦ Q α γ)).coeff β.val = 0 := by
    rw [coeffPoly_apply, hpoly]
    simp
  rw [coeff_coeffPoly] at hcoeff
  split_ifs at hcoeff with hdeg
  · exact hcoeff
  · exact absurd β.property hdeg

/-- **Gram-Norm Coercivity on PSD Matrices**: for every `d : ℕ` and `[Fintype σ]`, there exists a
finite evaluation grid `T : Finset (σ → ℝ)` and a constant `c > 0` such that
`c * ‖Q‖ ≤ ∑ x ∈ T, eval x (gramPoly Q.toMatrix)` for all
`Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d)`. -/
theorem exists_pos_norm_le_sum_eval_gramPoly (d : ℕ) :
    ∃ (T : Finset (σ → ℝ)) (c : ℝ), 0 < c ∧
      ∀ Q ∈ ProperCone.psdCone (BoundedDegreeIndex σ d),
        c * ‖Q‖ ≤ ∑ x ∈ T, eval x (gramPoly Q.toMatrix) := by
  classical
  let T : Finset (σ → ℝ) :=
    (Fintype.piFinset fun _ : σ ↦ Finset.range (2 * d + 1)).image (fun x i ↦ (x i : ℝ))
  have hT : ∀ p : MvPolynomial σ ℝ, p.totalDegree ≤ 2 * d →
      (∀ x ∈ T, eval x p = 0) → p = 0 := fun p hdeg hzero ↦ by
    by_contra hp
    obtain ⟨x, hx, hne⟩ := MvPolynomial.exists_natCast_eval_ne_zero_of_degreeOf_le hp
      (B := fun _ ↦ 2 * d) (fun i ↦ (MvPolynomial.degreeOf_le_totalDegree p i).trans hdeg)
    exact hne (hzero _ (Finset.mem_image.mpr ⟨x, Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hx i)), rfl⟩))
  let E := Matrix.SymmFrobenius (BoundedDegreeIndex σ d)
  let K := ProperCone.psdCone (BoundedDegreeIndex σ d)
  let Φ : E →ₗ[ℝ] ℝ :=
    { toFun := fun Q ↦ ∑ x ∈ T, eval x (gramPoly Q.toMatrix)
      map_add' := fun Q₁ Q₂ ↦ by
        simp only [map_add, gramPoly_add, Finset.sum_add_distrib]
      map_smul' := fun r Q ↦ by
        simp only [map_smul, gramPoly_smul, smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply,
          smul_eq_mul, Finset.mul_sum] }
  let S : Set E := Metric.sphere (0 : E) 1 ∩ (K : Set E)
  let α₀ : BoundedDegreeIndex σ d := ⟨0, Nat.zero_le d⟩
  let Q₀ : E := Matrix.SymmFrobenius.symmSingle α₀ α₀
  have hQ₀_norm : ‖Q₀‖ = 1 := by
    have hsq : ‖Q₀‖ ^ 2 = 1 ^ 2 := by
      rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
      simp only [Q₀, Matrix.SymmFrobenius.toMatrix_symmSingle_self, Matrix.single_apply]
      rw [Finset.sum_eq_single α₀]
      · rw [Finset.sum_eq_single α₀]
        · simp
        · intro β _ hβα; simp [hβα.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro γ _ hγα
        refine Finset.sum_eq_zero fun β _ ↦ ?_
        simp [hγα.symm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hS_ne : S.Nonempty :=
    ⟨Q₀, by rw [Metric.mem_sphere, dist_zero_right, hQ₀_norm],
      ProperCone.symmSingle_self_mem_psdCone α₀⟩
  have hS_comp : IsCompact S := (isCompact_sphere (0 : E) 1).inter_right K.isClosed
  have hΦ_cont : ContinuousOn Φ S := Φ.continuous_of_finiteDimensional.continuousOn
  obtain ⟨Q_min, hQ_min_mem, hQ_min⟩ := hS_comp.exists_isMinOn hS_ne hΦ_cont
  have hQ_min_psd : Q_min.toMatrix.PosSemidef := ProperCone.mem_psdCone_iff.mp hQ_min_mem.2
  have hΦ_nonneg : ∀ Q ∈ K, 0 ≤ Φ Q := fun Q hQ ↦
    Finset.sum_nonneg fun x _ ↦
      (isBoundedDegreeSOS_gramPoly_of_posSemidef (ProperCone.mem_psdCone_iff.mp hQ)).eval_nonneg x
  have hc_pos : 0 < Φ Q_min := by
    refine lt_of_le_of_ne (hΦ_nonneg Q_min hQ_min_mem.2) fun h0 ↦ ?_
    have hsum0 : ∑ x ∈ T, eval x (gramPoly Q_min.toMatrix) = 0 := h0.symm
    have hzero_on_T : ∀ x ∈ T, eval x (gramPoly Q_min.toMatrix) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
        (isBoundedDegreeSOS_gramPoly_of_posSemidef hQ_min_psd).eval_nonneg x).mp hsum0
    have hgram0 : gramPoly Q_min.toMatrix = 0 :=
      hT (gramPoly Q_min.toMatrix) (gramPoly_totalDegree_le _) hzero_on_T
    have hmat0 : Q_min.toMatrix = 0 := eq_zero_of_posSemidef_of_gramPoly_eq_zero hQ_min_psd hgram0
    have hQ0 : Q_min = 0 := Matrix.SymmFrobenius.toMatrix_eq_zero_iff.mp hmat0
    have hnorm1 := hQ_min_mem.1
    rw [Metric.mem_sphere, dist_zero_right, hQ0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1
  refine ⟨T, Φ Q_min, hc_pos, fun Q hQ ↦ ?_⟩
  by_cases hQ0 : Q = 0
  · simp [hQ0, Φ]
  · have hnorm_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
    have hunit : (‖Q‖⁻¹ • Q) ∈ S := by
      refine ⟨?_, K.smul_mem hQ (inv_nonneg.mpr hnorm_pos.le)⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hnorm_pos.le), inv_mul_cancel₀ hnorm_pos.ne']
    have hle : Φ Q_min ≤ Φ (‖Q‖⁻¹ • Q) := hQ_min hunit
    rw [map_smul, smul_eq_mul, le_inv_mul_iff₀' hnorm_pos] at hle
    exact hle

end GramCoercivity

/-! ### Closedness and `ProperCone` structure of bounded-degree SOS cones -/

section ClosedCone

private lemma isClosed_setOf_isBoundedDegreeSOS_coeffPoly_of_le {σ : Type*} [Finite σ]
    {d N : ℕ} (hN : 2 * d ≤ N) :
    IsClosed {c : BoundedDegreeIndex σ N → ℝ | IsBoundedDegreeSOS d (coeffPoly N c)} := by
  cases nonempty_fintype σ
  classical
  let E_N := BoundedDegreeIndex σ N → ℝ
  let E_mat := Matrix.SymmFrobenius (BoundedDegreeIndex σ d)
  let K_mat := ProperCone.psdCone (BoundedDegreeIndex σ d)
  let S_N : Set E_N := {c | IsBoundedDegreeSOS d (coeffPoly N c)}
  obtain ⟨T, c₀, hc₀_pos, hcoerc⟩ := exists_pos_norm_le_sum_eval_gramPoly (σ := σ) d
  let Ψ : E_mat →ₗ[ℝ] E_N :=
    { toFun := fun Q ↦ coeffVec N (gramPoly Q.toMatrix)
      map_add' := fun Q₁ Q₂ ↦ by simp only [map_add, gramPoly_add]
      map_smul' := fun r Q ↦ by simp only [map_smul, gramPoly_smul, RingHom.id_apply] }
  have hΨ_poly : ∀ Q : E_mat, coeffPoly N (Ψ Q) = gramPoly Q.toMatrix := fun Q ↦
    coeffPoly_coeffVec_eq_self ((gramPoly_totalDegree_le Q.toMatrix).trans hN)
  have hS_eq : S_N = Ψ '' (K_mat : Set E_mat) := by
    ext u
    simp only [S_N, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe,
      isBoundedDegreeSOS_iff_exists_mem_psdCone]
    refine ⟨fun ⟨Q, hQ, hQp⟩ ↦ ⟨Q, hQ, ?_⟩, fun ⟨Q, hQ, hQu⟩ ↦ ⟨Q, hQ, ?_⟩⟩
    · dsimp [Ψ]
      rw [hQp, coeffVec_coeffPoly]
    · rw [← hQu, hΨ_poly Q]
  let g : E_N →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∑ x ∈ T, eval x (coeffPoly N u)
      map_add' := fun u₁ u₂ ↦ by simp only [map_add, Finset.sum_add_distrib]
      map_smul' := fun r u ↦ by
        simp only [map_smul, smul_eq_C_mul, map_mul, eval_C, RingHom.id_apply, smul_eq_mul,
          Finset.mul_sum] }
  have hg_cont : Continuous g := g.continuous_of_finiteDimensional
  have hΨ_cont : Continuous Ψ := Ψ.continuous_of_finiteDimensional
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro u₀ hu₀
  let R : ℝ := g u₀ + 1
  let U : Set E_N := g ⁻¹' Set.Iio R
  have hU_open : IsOpen U := isOpen_Iio.preimage hg_cont
  have hu₀_U : u₀ ∈ U := by change g u₀ < g u₀ + 1; linarith
  let C_mat : Set E_mat := Metric.closedBall (0 : E_mat) (R / c₀) ∩ (K_mat : Set E_mat)
  have hC_comp : IsCompact C_mat := (isCompact_closedBall (0 : E_mat) _).inter_right K_mat.isClosed
  have hIm_closed : IsClosed (Ψ '' C_mat) := (hC_comp.image hΨ_cont).isClosed
  have hIm_sub : Ψ '' C_mat ⊆ S_N := by
    rw [hS_eq]
    exact Set.image_mono Set.inter_subset_right
  have hu₀_not_Im : u₀ ∉ Ψ '' C_mat := fun h ↦ hu₀ (hIm_sub h)
  refine ⟨U ∩ (Ψ '' C_mat)ᶜ, fun u ⟨hu_U, hu_not_Im⟩ hu_S ↦ ?_,
    hU_open.inter hIm_closed.isOpen_compl, ⟨hu₀_U, hu₀_not_Im⟩⟩
  change u ∈ S_N at hu_S
  rw [hS_eq] at hu_S
  obtain ⟨Q, hQ, rfl⟩ := hu_S
  have hnorm_le : ‖Q‖ ≤ R / c₀ := by
    rw [le_div_iff₀ hc₀_pos, mul_comm]
    refine (hcoerc Q hQ).trans ?_
    have hgu : g (Ψ Q) = ∑ x ∈ T, eval x (gramPoly Q.toMatrix) := by
      dsimp [g]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [hΨ_poly Q]
    rw [← hgu]
    exact (Set.mem_preimage.mp hu_U : g (Ψ Q) < R).le
  exact hu_not_Im ⟨Q, ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hnorm_le, hQ⟩, rfl⟩

/-- **Closedness of Coefficient-Space Bounded-Degree SOS Cones**: for any finite variable type `σ`
and degrees `d, D : ℕ`, `{c : BoundedDegreeIndex σ D → ℝ | IsBoundedDegreeSOS d (coeffPoly D c)}`
is closed in `BoundedDegreeIndex σ D → ℝ`. -/
theorem isClosed_setOf_isBoundedDegreeSOS_coeffPoly (σ : Type*) [Finite σ] (d D : ℕ) :
    IsClosed {c : BoundedDegreeIndex σ D → ℝ | IsBoundedDegreeSOS d (coeffPoly D c)} := by
  cases nonempty_fintype σ
  let N : ℕ := max D (2 * d)
  let ι : (BoundedDegreeIndex σ D → ℝ) →ₗ[ℝ] (BoundedDegreeIndex σ N → ℝ) :=
    (coeffVec N).comp (coeffPoly D)
  have hι_poly : ∀ c, coeffPoly N (ι c) = coeffPoly D c := fun c ↦
    coeffPoly_coeffVec_eq_self ((coeffPoly_totalDegree_le D c).trans (le_max_left D (2 * d)))
  have hpre :
      {c : BoundedDegreeIndex σ D → ℝ | IsBoundedDegreeSOS d (coeffPoly D c)} =
        ι ⁻¹' {u : BoundedDegreeIndex σ N → ℝ | IsBoundedDegreeSOS d (coeffPoly N u)} := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hι_poly c]
  rw [hpre]
  exact (isClosed_setOf_isBoundedDegreeSOS_coeffPoly_of_le (le_max_right D (2 * d))).preimage
    ι.continuous_of_finiteDimensional

/-- **Closedness of Continuous-Coefficient Bounded-Degree SOS Families**: if `p : X → MvPolynomial
σ ℝ` is a family of polynomials over finitely many variables (`[Finite σ]`) of uniformly bounded
total degree `≤ D` whose coefficients on `BoundedDegreeIndex σ D` depend continuously on `x : X`,
then `{x : X | IsBoundedDegreeSOS d (p x)}` is closed in `X`. -/
theorem isClosed_setOf_isBoundedDegreeSOS_of_continuous_coeff {X σ : Type*} [TopologicalSpace X]
    [Finite σ] (d D : ℕ) {p : X → MvPolynomial σ ℝ} (hdeg : ∀ x, (p x).totalDegree ≤ D)
    (hcont : ∀ α : BoundedDegreeIndex σ D, Continuous fun x ↦ (p x).coeff α.val) :
    IsClosed {x : X | IsBoundedDegreeSOS d (p x)} := by
  let F : X → (BoundedDegreeIndex σ D → ℝ) := fun x ↦ coeffVec D (p x)
  have hF_cont : Continuous F := continuous_pi hcont
  have hpre :
      {x : X | IsBoundedDegreeSOS d (p x)} =
        F ⁻¹' {c : BoundedDegreeIndex σ D → ℝ | IsBoundedDegreeSOS d (coeffPoly D c)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, F, coeffPoly_coeffVec_eq_self (hdeg x)]
  rw [hpre]
  exact (isClosed_setOf_isBoundedDegreeSOS_coeffPoly σ d D).preimage hF_cont

/-- For any finite variable type `σ` and degree bound `D : ℕ`, the cone of coefficient vectors
`c : BoundedDegreeIndex σ D → ℝ` whose polynomial `coeffPoly D c` is a sum of squares is closed. -/
theorem isClosed_setOf_isSumSq_coeffPoly (σ : Type*) [Finite σ] (D : ℕ) :
    IsClosed {c : BoundedDegreeIndex σ D → ℝ | IsSumSq (coeffPoly D c)} := by
  have heq :
      {c : BoundedDegreeIndex σ D → ℝ | IsSumSq (coeffPoly D c)} =
        {c : BoundedDegreeIndex σ D → ℝ | IsBoundedDegreeSOS (D / 2) (coeffPoly D c)} := by
    ext c
    simp only [Set.mem_ofPred_eq, isBoundedDegreeSOS_div_two_iff_isSumSq_and_totalDegree_le,
      coeffPoly_totalDegree_le D c, and_true]
  rw [heq]
  exact isClosed_setOf_isBoundedDegreeSOS_coeffPoly σ (D / 2) D

/-- For any family `p : X → MvPolynomial σ ℝ` of uniformly bounded total degree `≤ D` with
continuous coefficients on `BoundedDegreeIndex σ D`, `{x : X | IsSumSq (p x)}` is closed in `X`. -/
theorem isClosed_setOf_isSumSq_of_continuous_coeff {X σ : Type*} [TopologicalSpace X] [Finite σ]
    (D : ℕ) {p : X → MvPolynomial σ ℝ} (hdeg : ∀ x, (p x).totalDegree ≤ D)
    (hcont : ∀ α : BoundedDegreeIndex σ D, Continuous fun x ↦ (p x).coeff α.val) :
    IsClosed {x : X | IsSumSq (p x)} := by
  have heq :
      {x : X | IsSumSq (p x)} = {x : X | IsBoundedDegreeSOS (D / 2) (p x)} := by
    ext x
    simp only [Set.mem_ofPred_eq, isBoundedDegreeSOS_div_two_iff_isSumSq_and_totalDegree_le,
      hdeg x, and_true]
  rw [heq]
  exact isClosed_setOf_isBoundedDegreeSOS_of_continuous_coeff (D / 2) D hdeg hcont

/-- The bounded-degree sum-of-squares proper cone in coefficient space
`BoundedDegreeIndex σ (2 * d) → ℝ`. -/
noncomputable def boundedDegreeSOSProperCone (σ : Type*) [Finite σ] (d : ℕ) :
    ProperCone ℝ (BoundedDegreeIndex σ (2 * d) → ℝ) where
  carrier := {c | IsBoundedDegreeSOS d (coeffPoly (2 * d) c)}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢
    exact ha.add hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, map_zero]
    exact isBoundedDegreeSOS_zero d
  smul_mem' r {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    change IsBoundedDegreeSOS d (coeffPoly (2 * d) ((r : ℝ) • a))
    rw [map_smul]
    exact ha.smul r.val_nonneg
  isClosed' := isClosed_setOf_isBoundedDegreeSOS_coeffPoly σ d (2 * d)

/-- Definitional carrier equality for `Optimization.SumOfSquares.boundedDegreeSOSProperCone`. -/
theorem boundedDegreeSOSProperCone_def (σ : Type*) [Finite σ] (d : ℕ) :
    (boundedDegreeSOSProperCone σ d : Set (BoundedDegreeIndex σ (2 * d) → ℝ)) =
      {c | IsBoundedDegreeSOS d (coeffPoly (2 * d) c)} := rfl

/-- Characterization of membership in `Optimization.SumOfSquares.boundedDegreeSOSProperCone`. -/
@[simp, grind =] theorem mem_boundedDegreeSOSProperCone_iff {σ : Type*} [Finite σ] {d : ℕ}
    {c : BoundedDegreeIndex σ (2 * d) → ℝ} :
    c ∈ boundedDegreeSOSProperCone σ d ↔ IsBoundedDegreeSOS d (coeffPoly (2 * d) c) := Iff.rfl

/-- Coefficient vectors of polynomials of total degree at most `2 * d` belong to
`boundedDegreeSOSProperCone σ d` if and only if the polynomial satisfies `IsBoundedDegreeSOS d`. -/
theorem coeffVec_mem_boundedDegreeSOSProperCone_iff {σ : Type*} [Finite σ] {d : ℕ}
    {p : MvPolynomial σ ℝ} (hdeg : p.totalDegree ≤ 2 * d) :
    coeffVec (2 * d) p ∈ boundedDegreeSOSProperCone σ d ↔ IsBoundedDegreeSOS d p := by
  rw [mem_boundedDegreeSOSProperCone_iff, coeffPoly_coeffVec_eq_self hdeg]

/-- The bounded-degree sum-of-squares proper cone `boundedDegreeSOSProperCone σ d` is salient
(pointed, containing no nontrivial line). -/
theorem isSalient_boundedDegreeSOSProperCone (σ : Type*) [Finite σ] (d : ℕ) :
    (boundedDegreeSOSProperCone σ d).IsSalient := by
  intro c hc hnc
  have hp1 : ∀ x : σ → ℝ, 0 ≤ eval x (coeffPoly (2 * d) c) :=
    (mem_boundedDegreeSOSProperCone_iff.mp hc).eval_nonneg
  have hp2 : ∀ x : σ → ℝ, 0 ≤ eval x (coeffPoly (2 * d) (-c)) :=
    (mem_boundedDegreeSOSProperCone_iff.mp hnc).eval_nonneg
  have hpoly0 : coeffPoly (2 * d) c = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    have h1 := hp1 x
    have h2 := hp2 x
    rw [map_neg, map_neg] at h2
    rw [map_zero]
    linarith
  exact coeffPoly_injective (2 * d) (hpoly0.trans (map_zero (coeffPoly (2 * d))).symm)

end ClosedCone

/-! ### Nontrivial `Fin 2` witnesses -/

section Witnesses

/-- Any polynomial taking a strictly negative value at some point `x : σ → ℝ` cannot satisfy
`IsBoundedDegreeSOS d p`. -/
theorem not_isBoundedDegreeSOS_of_eval_neg {σ : Type*} {d : ℕ} {p : MvPolynomial σ ℝ}
    {x : σ → ℝ} (hx : eval x p < 0) : ¬ IsBoundedDegreeSOS d p := fun h ↦
  not_le.mpr hx (h.eval_nonneg x)

/-- Active positive witness on `Fin 2`: the coefficient vector of `X 0 ^ 2 + X 1 ^ 2` belongs
to `boundedDegreeSOSProperCone (Fin 2) 1`. -/
theorem coeffVec_X_zero_sq_add_X_one_sq_mem_boundedDegreeSOSProperCone :
    coeffVec 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2) ∈
      boundedDegreeSOSProperCone (Fin 2) 1 := by
  have hdeg : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 2 + X 1 ^ 2).totalDegree ≤ 2 * 1 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  exact (coeffVec_mem_boundedDegreeSOSProperCone_iff hdeg).mpr
    isBoundedDegreeSOS_X_zero_sq_add_X_one_sq

/-- Sharpness witness on `Fin 2`: the coefficient vector of `-1` does not belong to
`boundedDegreeSOSProperCone (Fin 2) d` for any `d : ℕ`. -/
theorem coeffVec_neg_one_notMem_boundedDegreeSOSProperCone (d : ℕ) :
    coeffVec (2 * d) (-1 : MvPolynomial (Fin 2) ℝ) ∉ boundedDegreeSOSProperCone (Fin 2) d := by
  have hdeg : (-1 : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 * d := by
    have hC : (-1 : MvPolynomial (Fin 2) ℝ) = C (-1) := by simp
    rw [hC, totalDegree_C]
    exact Nat.zero_le _
  rw [coeffVec_mem_boundedDegreeSOSProperCone_iff hdeg]
  exact not_isBoundedDegreeSOS_neg_one d

/-- Sharpness witness on `Fin 2`: for `1 ≤ d`, the coefficient vector of `X 0` does not belong
to `boundedDegreeSOSProperCone (Fin 2) d`. -/
theorem coeffVec_X_zero_notMem_boundedDegreeSOSProperCone {d : ℕ} (hd : 1 ≤ d) :
    coeffVec (2 * d) (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ∉
      boundedDegreeSOSProperCone (Fin 2) d := by
  have hdeg : (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ).totalDegree ≤ 2 * d := by
    rw [totalDegree_X]
    omega
  rw [coeffVec_mem_boundedDegreeSOSProperCone_iff hdeg]
  exact not_isBoundedDegreeSOS_X_zero d

/-- Sharpness witness on `Fin 2`: even total degree alone does not suffice for SOS membership; the
degree-`2` coefficient vector of `X 0 * X 1` is outside `boundedDegreeSOSProperCone (Fin 2) 1`. -/
theorem coeffVec_X_zero_mul_X_one_notMem_boundedDegreeSOSProperCone :
    coeffVec 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X 1) ∉
      boundedDegreeSOSProperCone (Fin 2) 1 := by
  have hdeg : ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) * X 1).totalDegree ≤ 2 * 1 := by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [totalDegree_X]
  rw [coeffVec_mem_boundedDegreeSOSProperCone_iff hdeg]
  refine not_isBoundedDegreeSOS_of_eval_neg (x := ![1, -1]) ?_
  simp only [map_mul, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

/-- Sharpness witness on `Fin 2` for even degree: `X 0 ^ 3 + X 1 ^ 2` has odd total degree `3`,
hence cannot be a sum of squares. -/
theorem not_isSumSq_X_zero_cube_add_X_one_sq :
    ¬ IsSumSq ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2) := by
  intro h
  have hev := even_totalDegree_of_isSumSq h
  let p : MvPolynomial (Fin 2) ℝ := (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) ^ 3 + X 1 ^ 2
  have hdeg_le : p.totalDegree ≤ 3 := by
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (MvPolynomial.totalDegree_pow _ 3).trans (by simp [totalDegree_X])
    · exact (MvPolynomial.totalDegree_pow _ 2).trans (by simp [totalDegree_X])
  have hdeg_ge : 3 ≤ p.totalDegree := by
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 3
    have hcoeff : p.coeff α = 1 := by
      have hne : α ≠ Finsupp.single (1 : Fin 2) 2 := by
        intro hcon
        have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) hcon
        simp [α] at h0
      dsimp only [p]
      rw [AddMonoidAlgebra.coeff_add, add_apply, X_pow_eq_monomial, X_pow_eq_monomial,
        coeff_monomial, coeff_monomial, ite_eq_left rfl, ite_eq_right hne, add_zero]
    have hsupp : α ∈ p.support := mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hsupp
    simpa [α] using hle
  have hdeg : p.totalDegree = 3 := le_antisymm hdeg_le hdeg_ge
  rw [hdeg] at hev
  obtain ⟨k, hk⟩ := hev
  omega

end Witnesses

end Optimization.SumOfSquares

module

public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Conic.SecondOrderCone
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Complex Kim–Kojima–Yamashita Semidefinite-to-Second-Order-Cone Relaxation

This module develops the complex Hermitian generalization of the Kim–Kojima–Yamashita
semidefinite-to-second-order-cone (SOC) relaxation. Given a partitioned complex Hermitian positive
semidefinite matrix
$$M = \begin{pmatrix} \alpha & a^* \\ a & A \end{pmatrix} \succeq 0$$
with $\alpha \in \mathbb{R}$, $a \in \mathbb{C}^n$, $A \in \mathbb{C}^{n \times n}$, and any
complex parameter matrix $c \in \mathbb{C}^{n \times q}$ (or positive semidefinite matrix
$C \in \mathbb{C}^{n \times n}$):
1. The scalar corner satisfies $\alpha \ge 0$, the trailing block satisfies $A \succeq 0$, and
   every complex positive semidefinite matrix $C$ factors as $C = c c^*$.
2. The complex Kim–Kojima–Yamashita inequality holds:
   $$\|c^* a\|_2^2 = \sum_{k \in q} |(c^* a)_k|^2 \le \alpha \, \mathrm{Re}\,\mathrm{tr}(c c^* A),$$
   stated via `Matrix.hermTraceInner`, the Frobenius inner product `inner ℂ (c * cᴴ) A`, the
   matrix-parameter quadratic bound $\mathrm{Re}(a^* C a) \le \alpha \, \mathrm{Re}\,\mathrm{tr}(C
   A)$,
   and the complex order inequality $(c^* a)^* (c^* a) \le \alpha \langle c c^*, A \rangle_F$.
3. The inequality embeds losslessly into `ProperCone.rotatedSecondOrderCone` and, via
   `ProperCone.rotatedSecondOrderEquiv`, into `ProperCone.secondOrderCone`.
4. Permuting any diagonal pivot $k \in \iota$ of $M \succeq 0$ (or $M \in \mathbb{H}_+^\iota$) to
   the top-left corner yields an arbitrary-pivot SOC relaxation, and rank-one outer products
   $M = \tilde{u}\tilde{u}^*$ attain exact equality for every $c \in \mathbb{C}^{n \times q}$.

## Main declarations

- `Matrix.hermBlockPartition`, `Matrix.isHermitian_hermBlockPartition_iff`,
  `Matrix.alpha_nonneg_of_posSemidef_hermBlockPartition`,
  `Matrix.posSemidef_block_of_posSemidef_hermBlockPartition`, `Matrix.hermBlockPartition_quadForm`.
- `Matrix.normSq_dotProduct_le_of_posSemidef_hermBlockPartition`,
  `Matrix.posSemidef_mul_conjTranspose_self`, `Matrix.exists_eq_mul_conjTranspose_of_posSemidef`.
- `Matrix.kimKojima_ineq`, `Matrix.kimKojima_ineq_inner`, `Matrix.kimKojima_ineq_of_posSemidef`,
  `Matrix.kimKojima_ineq_complex`.
- `Matrix.kimKojimaRotatedVec`, `Matrix.mem_rotatedSecondOrderCone_kimKojimaRotatedVec_iff`,
  `Matrix.kimKojima_mem_rotatedSecondOrderCone`, `Matrix.kimKojima_mem_secondOrderCone`.
- `Matrix.posSemidef_hermBlockPartition_pivot`, `Matrix.kimKojima_ineq_diag`,
  `Matrix.kimKojima_ineq_hermPsdCone_diag`, `Matrix.kimKojima_eq_of_outer`.

## Source notes

None.

## References

* Frederik Geth, James Foster, *Improving Optimal Power Flow Relaxations Using 3-Cycle
  Second-Order Cone Constraints*, arXiv:2104.06695 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace Matrix

/-! ### Hermitian block partition and complex Schur inequality -/

section BlockPartition

variable {n : Type*}

/-- Block-partitioned Hermitian matrix `[[α, aᴴ], [a, A]]` on `Unit ⊕ n`. -/
@[expose] def hermBlockPartition (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) :
    Matrix (Unit ⊕ n) (Unit ⊕ n) ℂ :=
  Matrix.fromBlocks (Matrix.of fun _ _ ↦ (α : ℂ)) (Matrix.of fun _ j ↦ star (a j))
    (Matrix.of fun i _ ↦ a i) A

/-- Definitional formula for `Matrix.hermBlockPartition`. -/
lemma hermBlockPartition_def (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) :
    hermBlockPartition α a A =
      Matrix.fromBlocks (Matrix.of fun _ _ ↦ (α : ℂ)) (Matrix.of fun _ j ↦ star (a j))
        (Matrix.of fun i _ ↦ a i) A := rfl

/-- Top-left scalar corner entry of `Matrix.hermBlockPartition`. -/
@[simp, grind =] lemma hermBlockPartition_inl_inl (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ)
    (u v : Unit) : hermBlockPartition α a A (Sum.inl u) (Sum.inl v) = (α : ℂ) := rfl

/-- Top-right row entry of `Matrix.hermBlockPartition`. -/
@[simp, grind =] lemma hermBlockPartition_inl_inr (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ)
    (u : Unit) (j : n) : hermBlockPartition α a A (Sum.inl u) (Sum.inr j) = star (a j) := rfl

/-- Bottom-left column entry of `Matrix.hermBlockPartition`. -/
@[simp, grind =] lemma hermBlockPartition_inr_inl (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ)
    (i : n) (v : Unit) : hermBlockPartition α a A (Sum.inr i) (Sum.inl v) = a i := rfl

/-- Bottom-right trailing block entry of `Matrix.hermBlockPartition`. -/
@[simp, grind =] lemma hermBlockPartition_inr_inr (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ)
    (i j : n) : hermBlockPartition α a A (Sum.inr i) (Sum.inr j) = A i j := rfl

/-- `Matrix.hermBlockPartition α a A` is Hermitian if and only if `A` is Hermitian. -/
@[simp] theorem isHermitian_hermBlockPartition_iff (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) :
    (hermBlockPartition α a A).IsHermitian ↔ A.IsHermitian := by
  constructor
  · intro h
    ext i j
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun h (Sum.inr i)) (Sum.inr j)
  · intro h
    ext x y
    cases x <;> cases y
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h _) _

/-- If `Matrix.hermBlockPartition α a A` is positive semidefinite, then `0 ≤ α`. -/
theorem alpha_nonneg_of_posSemidef_hermBlockPartition
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) : 0 ≤ α := by
  have h := hM.diag_nonneg (i := Sum.inl ())
  simpa only [hermBlockPartition_inl_inl, Complex.zero_le_real] using h

/-- If `Matrix.hermBlockPartition α a A` is positive semidefinite, then the trailing block `A` is
positive semidefinite. -/
theorem posSemidef_block_of_posSemidef_hermBlockPartition
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) : A.PosSemidef := by
  have hsub := hM.submatrix (Sum.inr : n → Unit ⊕ n)
  have heq : (hermBlockPartition α a A).submatrix Sum.inr Sum.inr = A := by
    ext i j
    rfl
  rwa [heq] at hsub

/-- Quadratic form expansion of `Matrix.hermBlockPartition α a A` on a block vector `(t, x)`. -/
theorem hermBlockPartition_quadForm [Fintype n]
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (t : ℂ) (x : n → ℂ) :
    let v : Unit ⊕ n → ℂ := Sum.elim (fun _ ↦ t) x
    star v ⬝ᵥ (hermBlockPartition α a A *ᵥ v) =
      (α : ℂ) * (star t * t) + star t * (star a ⬝ᵥ x) + (star x ⬝ᵥ a) * t +
        star x ⬝ᵥ (A *ᵥ x) := by
  intro v
  have h1 : star v ⬝ᵥ (hermBlockPartition α a A *ᵥ v) =
      star t * ((α : ℂ) * t + star a ⬝ᵥ x) +
        ∑ i : n, star (x i) * (a i * t + (A *ᵥ x) i) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
      v, Sum.elim_inl, Sum.elim_inr, Pi.star_apply, hermBlockPartition_inl_inl,
      hermBlockPartition_inl_inr, hermBlockPartition_inr_inl, hermBlockPartition_inr_inr]
  have h2 : ∑ i : n, star (x i) * (a i * t + (A *ᵥ x) i) =
      (star x ⬝ᵥ a) * t + star x ⬝ᵥ (A *ᵥ x) := by
    simp only [mul_add, Finset.sum_add_distrib, dotProduct, Pi.star_apply, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2]
  ring

/-- Core one-column complex Cauchy–Schwarz / Schur inequality for a partitioned Hermitian positive
semidefinite matrix: `Complex.normSq (star x ⬝ᵥ a) ≤ α * (star x ⬝ᵥ (A *ᵥ x)).re`. -/
theorem normSq_dotProduct_le_of_posSemidef_hermBlockPartition [Fintype n]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (x : n → ℂ) :
    Complex.normSq (star x ⬝ᵥ a) ≤ α * (star x ⬝ᵥ (A *ᵥ x)).re := by
  have hα : 0 ≤ α := alpha_nonneg_of_posSemidef_hermBlockPartition hM
  set z : ℂ := star x ⬝ᵥ a
  set q : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re
  have hconj_z : star a ⬝ᵥ x = star z := by
    simp only [z, dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hmul_z : z * star z = ((Complex.normSq z : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj]
  have hquad : ∀ s : ℝ, 0 ≤ α * (s ^ 2 * Complex.normSq z) + 2 * s * Complex.normSq z + q := by
    intro s
    let t : ℂ := (s : ℂ) * star z
    let v : Unit ⊕ n → ℂ := Sum.elim (fun _ ↦ t) x
    have hnn : 0 ≤ (star v ⬝ᵥ (hermBlockPartition α a A *ᵥ v)).re :=
      (RCLike.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    have hval := hermBlockPartition_quadForm α a A t x
    have hre := congrArg Complex.re hval
    have hst : star t = (s : ℂ) * z := by
      rw [show t = (s : ℂ) * star z from rfl, star_mul', star_star, Complex.star_def,
        Complex.conj_ofReal, mul_comm]
    have htz : star t * star z = ((s * Complex.normSq z : ℝ) : ℂ) := by
      rw [hst]
      calc (s : ℂ) * z * star z = (s : ℂ) * (z * star z) := by ring
        _ = (s : ℂ) * ((Complex.normSq z : ℝ) : ℂ) := by rw [hmul_z]
        _ = ((s * Complex.normSq z : ℝ) : ℂ) := by push_cast; rfl
    have hzt : z * t = ((s * Complex.normSq z : ℝ) : ℂ) := by
      calc z * ((s : ℂ) * star z) = (s : ℂ) * (z * star z) := by ring
        _ = (s : ℂ) * ((Complex.normSq z : ℝ) : ℂ) := by rw [hmul_z]
        _ = ((s * Complex.normSq z : ℝ) : ℂ) := by push_cast; rfl
    have htt : star t * t = ((s ^ 2 * Complex.normSq z : ℝ) : ℂ) := by
      rw [hst]
      calc (s : ℂ) * z * ((s : ℂ) * star z) = (s : ℂ) ^ 2 * (z * star z) := by ring
        _ = (s : ℂ) ^ 2 * ((Complex.normSq z : ℝ) : ℂ) := by rw [hmul_z]
        _ = ((s ^ 2 * Complex.normSq z : ℝ) : ℂ) := by push_cast; rfl
    have hv_re : (star v ⬝ᵥ (hermBlockPartition α a A *ᵥ v)).re =
        α * (s ^ 2 * Complex.normSq z) + 2 * s * Complex.normSq z + q := by
      rw [hre, hconj_z, htt, htz, hzt]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, q]
      ring
    linarith
  by_cases hα0 : α = 0
  · subst hα0
    by_cases hz : Complex.normSq z = 0
    · linarith
    · have hz_pos : 0 < Complex.normSq z :=
        lt_of_le_of_ne (Complex.normSq_nonneg z) (Ne.symm hz)
      have hneg := hquad (-(q + 1) / (2 * Complex.normSq z))
      have h2 : 2 * (-(q + 1) / (2 * Complex.normSq z)) * Complex.normSq z = -(q + 1) := by
        field_simp
      nlinarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have hopt := hquad (-(1 / α))
    have hsimp : α * ((-(1 / α)) ^ 2 * Complex.normSq z) + 2 * (-(1 / α)) * Complex.normSq z =
        -(Complex.normSq z / α) := by
      field_simp
      ring
    rw [hsimp] at hopt
    have hdiv : Complex.normSq z / α ≤ q := by linarith
    have hle := (div_le_iff₀ hα_pos).mp hdiv
    linarith

end BlockPartition

/-! ### Complex Kim–Kojima–Yamashita inequalities -/

section KimKojimaInequality

variable {n : Type*}

/-- Every Gram product `c * cᴴ` of a complex matrix `c` is positive semidefinite. -/
theorem posSemidef_mul_conjTranspose_self [Finite n] {q : Type*} [Fintype q]
    (c : Matrix n q ℂ) : (c * cᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_conjTranspose] using Matrix.posSemidef_conjTranspose_mul_self cᴴ

/-- Every complex positive semidefinite matrix `C` factors as `C = c * cᴴ` for a square complex
matrix `c`. -/
theorem exists_eq_mul_conjTranspose_of_posSemidef [Fintype n] {C : Matrix n n ℂ}
    (hC : C.PosSemidef) : ∃ c : Matrix n n ℂ, C = c * cᴴ := by
  classical
  open scoped MatrixOrder in
  let c : Matrix n n ℂ := CFC.sqrt C
  have hc : c.IsHermitian := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg C)).isHermitian
  refine ⟨c, ?_⟩
  rw [hc.eq, CFC.sqrt_mul_sqrt_self C hC.nonneg]

private lemma hermTraceInner_mul_conjTranspose [Fintype n] {q : Type*} [Fintype q]
    (c : Matrix n q ℂ) (A : Matrix n n ℂ) :
    hermTraceInner (c * cᴴ) A = ((cᴴ * A * c).trace).re := by
  rw [hermTraceInner_def, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

open scoped Matrix.Norms.Frobenius in
private lemma inner_mul_conjTranspose_eq_ofReal_hermTraceInner [Fintype n] {q : Type*} [Fintype q]
    (c : Matrix n q ℂ) {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    inner ℂ (c * cᴴ) A = ((hermTraceInner (c * cᴴ) A : ℝ) : ℂ) := by
  have hC : (c * cᴴ).IsHermitian := (posSemidef_mul_conjTranspose_self c).isHermitian
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hC.eq, hermTraceInner_def]
  have him : ((c * cᴴ * A).trace).im = 0 := by
    have hconj : star (c * cᴴ * A).trace = (c * cᴴ * A).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hC.eq,
        Matrix.trace_mul_comm]
    have him' : -(c * cᴴ * A).trace.im = (c * cᴴ * A).trace.im := by
      simpa [RCLike.star_def, Complex.conj_im] using congrArg Complex.im hconj
    linarith
  exact Complex.ext rfl (by simp [him])

private lemma star_dotProduct_conjTranspose_mulVec_eq [Fintype n] {q : Type*} [Fintype q]
    (c : Matrix n q ℂ) (a : n → ℂ) :
    (star (cᴴ *ᵥ a) ⬝ᵥ (cᴴ *ᵥ a)).re =
      ∑ k : q, (((cᴴ *ᵥ a) k).re ^ 2 + ((cᴴ *ᵥ a) k).im ^ 2) := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add, sq]

/-- **Complex Kim–Kojima–Yamashita inequality**: for any partitioned complex Hermitian positive
semidefinite matrix `[[α, aᴴ], [a, A]] ⪰ 0` and any complex parameter matrix `c : Matrix n q ℂ`,
`∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * hermTraceInner (c * cᴴ) A`. -/
theorem kimKojima_ineq [Fintype n] {q : Type*} [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * hermTraceInner (c * cᴴ) A := by
  have htr : hermTraceInner (c * cᴴ) A =
      ∑ k : q, (star (fun i ↦ c i k) ⬝ᵥ (A *ᵥ fun i ↦ c i k)).re := by
    rw [hermTraceInner_mul_conjTranspose, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk : (cᴴ *ᵥ a) k = star (fun i ↦ c i k) ⬝ᵥ a := by
    simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
  rw [hk]
  exact normSq_dotProduct_le_of_posSemidef_hermBlockPartition hM (fun i ↦ c i k)

open scoped Matrix.Norms.Frobenius in
/-- Frobenius inner product form of the complex Kim–Kojima–Yamashita inequality:
`∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * (inner ℂ (c * cᴴ) A).re`. -/
theorem kimKojima_ineq_inner [Fintype n] {q : Type*} [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * (inner ℂ (c * cᴴ) A).re := by
  have hA : A.IsHermitian := (posSemidef_block_of_posSemidef_hermBlockPartition hM).isHermitian
  rw [inner_mul_conjTranspose_eq_ofReal_hermTraceInner c hA, Complex.ofReal_re]
  exact kimKojima_ineq hM c

/-- Matrix-parameter form of the complex Kim–Kojima–Yamashita inequality: for any partitioned
positive semidefinite matrix `[[α, aᴴ], [a, A]] ⪰ 0` and any positive semidefinite matrix
`C : Matrix n n ℂ`, `(star a ⬝ᵥ (C *ᵥ a)).re ≤ α * hermTraceInner C A`. -/
theorem kimKojima_ineq_of_posSemidef [Fintype n]
    {α : ℝ} {a : n → ℂ} {A C : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (hC : C.PosSemidef) :
    (star a ⬝ᵥ (C *ᵥ a)).re ≤ α * hermTraceInner C A := by
  obtain ⟨c, rfl⟩ := exists_eq_mul_conjTranspose_of_posSemidef hC
  have hquad : (star a ⬝ᵥ ((c * cᴴ) *ᵥ a)).re = ∑ k : n, Complex.normSq ((cᴴ *ᵥ a) k) := by
    simp_rw [Complex.normSq_apply, ← sq]
    rw [← star_dotProduct_conjTranspose_mulVec_eq c a]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Pi.star_apply, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_rhs => arg 2; ext k; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  exact kimKojima_ineq hM c

open scoped Matrix.Norms.Frobenius in
/-- Complex-ordered Kim–Kojima–Yamashita inequality in `ℂ`:
`star (cᴴ *ᵥ a) ⬝ᵥ (cᴴ *ᵥ a) ≤ (α : ℂ) * inner ℂ (c * cᴴ) A`. -/
theorem kimKojima_ineq_complex [Fintype n] {q : Type*} [Fintype q]
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    star (cᴴ *ᵥ a) ⬝ᵥ (cᴴ *ᵥ a) ≤ (α : ℂ) * inner ℂ (c * cᴴ) A := by
  have hA : A.IsHermitian := (posSemidef_block_of_posSemidef_hermBlockPartition hM).isHermitian
  have hlhs : star (cᴴ *ᵥ a) ⬝ᵥ (cᴴ *ᵥ a) =
      ((∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  have hrhs : (α : ℂ) * inner ℂ (c * cᴴ) A =
      ((α * hermTraceInner (c * cᴴ) A : ℝ) : ℂ) := by
    rw [inner_mul_conjTranspose_eq_ofReal_hermTraceInner c hA]
    push_cast
    rfl
  rw [hlhs, hrhs, Complex.real_le_real]
  exact kimKojima_ineq hM c

end KimKojimaInequality

/-! ### Rotated and Lorentz second-order cone formulations -/

section SecondOrderConeForm

variable {n q : Type*} [Fintype n] [Fintype q]

/-- Embedding of the Kim–Kojima–Yamashita constraint into `ProperCone.rotatedSecondOrderCone`:
the triple `((α, hermTraceInner (c * cᴴ) A / 2), (Re(cᴴ *ᵥ a), Im(cᴴ *ᵥ a)))`. -/
@[expose] noncomputable def kimKojimaRotatedVec
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    WithLp 2 (WithLp 2 (ℝ × ℝ) × EuclideanSpace ℝ (q × Bool)) :=
  WithLp.toLp 2
    (WithLp.toLp 2 (α, hermTraceInner (c * cᴴ) A / 2),
      WithLp.toLp 2 fun kb : q × Bool ↦
        if kb.2 then ((cᴴ *ᵥ a) kb.1).im else ((cᴴ *ᵥ a) kb.1).re)

/-- Definitional formula for `Matrix.kimKojimaRotatedVec`. -/
lemma kimKojimaRotatedVec_def
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    kimKojimaRotatedVec α a A c =
      WithLp.toLp 2
        (WithLp.toLp 2 (α, hermTraceInner (c * cᴴ) A / 2),
          WithLp.toLp 2 fun kb : q × Bool ↦
            if kb.2 then ((cᴴ *ᵥ a) kb.1).im else ((cᴴ *ᵥ a) kb.1).re) := rfl

/-- First scalar coordinate of `Matrix.kimKojimaRotatedVec`. -/
@[simp, grind =] lemma kimKojimaRotatedVec_fst_fst
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    (kimKojimaRotatedVec α a A c).fst.fst = α := rfl

/-- Second scalar coordinate of `Matrix.kimKojimaRotatedVec`. -/
@[simp, grind =] lemma kimKojimaRotatedVec_fst_snd
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    (kimKojimaRotatedVec α a A c).fst.snd = hermTraceInner (c * cᴴ) A / 2 := rfl

/-- Spatial coordinate evaluation of `Matrix.kimKojimaRotatedVec`. -/
@[simp, grind =] lemma kimKojimaRotatedVec_snd_apply
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) (kb : q × Bool) :
    (kimKojimaRotatedVec α a A c).snd.ofLp kb =
      if kb.2 then ((cᴴ *ᵥ a) kb.1).im else ((cᴴ *ᵥ a) kb.1).re := rfl

/-- Membership in `ProperCone.rotatedSecondOrderCone` is equivalent to `0 ≤ α`,
`0 ≤ hermTraceInner (c * cᴴ) A`, and the Kim–Kojima–Yamashita quadratic inequality. -/
theorem mem_rotatedSecondOrderCone_kimKojimaRotatedVec_iff
    (α : ℝ) (a : n → ℂ) (A : Matrix n n ℂ) (c : Matrix n q ℂ) :
    kimKojimaRotatedVec α a A c ∈
        ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (q × Bool)) ↔
      0 ≤ α ∧ 0 ≤ hermTraceInner (c * cᴴ) A ∧
        ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) ≤ α * hermTraceInner (c * cᴴ) A := by
  rw [ProperCone.mem_rotatedSecondOrderCone_iff]
  have hnorm :
      ‖(kimKojimaRotatedVec α a A c).snd‖ ^ 2 = ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fintype.sum_bool]
    have ht : (kimKojimaRotatedVec α a A c).snd.ofLp (k, true) = ((cᴴ *ᵥ a) k).im := rfl
    have hf : (kimKojimaRotatedVec α a A c).snd.ofLp (k, false) = ((cᴴ *ᵥ a) k).re := rfl
    rw [ht, hf, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, Complex.normSq_apply, sq, sq]
    ring
  rw [hnorm, kimKojimaRotatedVec_fst_fst, kimKojimaRotatedVec_fst_snd]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

/-- Every positive semidefinite partitioned matrix `[[α, aᴴ], [a, A]] ⪰ 0` satisfies the rotated
second-order cone constraint `kimKojimaRotatedVec α a A c ∈ ProperCone.rotatedSecondOrderCone`. -/
theorem kimKojima_mem_rotatedSecondOrderCone
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    kimKojimaRotatedVec α a A c ∈
      ProperCone.rotatedSecondOrderCone (EuclideanSpace ℝ (q × Bool)) := by
  rw [mem_rotatedSecondOrderCone_kimKojimaRotatedVec_iff]
  exact ⟨alpha_nonneg_of_posSemidef_hermBlockPartition hM,
    (posSemidef_mul_conjTranspose_self c).hermTraceInner_nonneg
      (posSemidef_block_of_posSemidef_hermBlockPartition hM),
    kimKojima_ineq hM c⟩

/-- Equivalent Lorentz second-order cone membership via `ProperCone.rotatedSecondOrderEquiv`. -/
theorem kimKojima_mem_secondOrderCone
    {α : ℝ} {a : n → ℂ} {A : Matrix n n ℂ}
    (hM : (hermBlockPartition α a A).PosSemidef) (c : Matrix n q ℂ) :
    ProperCone.rotatedSecondOrderEquiv (EuclideanSpace ℝ (q × Bool))
        (kimKojimaRotatedVec α a A c) ∈
      ProperCone.secondOrderCone (WithLp 2 (ℝ × EuclideanSpace ℝ (q × Bool))) :=
  ProperCone.rotatedSecondOrderEquiv_mem_secondOrderCone_iff.mpr
    (kimKojima_mem_rotatedSecondOrderCone hM c)

end SecondOrderConeForm

/-! ### Arbitrary diagonal pivots and rank-one sharpness -/

section PivotAndSharpness

/-- For any positive semidefinite matrix `M : Matrix ι ι ℂ` and any diagonal pivot `k : ι`, the
permuted block partition placing `M k k` in the top-left corner is positive semidefinite. -/
theorem posSemidef_hermBlockPartition_pivot {ι : Type*}
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (k : ι) :
    (hermBlockPartition (M k k).re (fun i : {i : ι // i ≠ k} ↦ M i.val k)
      (M.submatrix Subtype.val Subtype.val)).PosSemidef := by
  let e : Unit ⊕ {i : ι // i ≠ k} → ι := Sum.elim (fun _ ↦ k) Subtype.val
  have hsub : (M.submatrix e e).PosSemidef := hM.submatrix e
  have heq : M.submatrix e e =
      hermBlockPartition (M k k).re (fun i : {i : ι // i ≠ k} ↦ M i.val k)
        (M.submatrix Subtype.val Subtype.val) := by
    ext x y
    cases x <;> cases y
    · simp only [Matrix.submatrix_apply, e, Sum.elim_inl, hermBlockPartition_inl_inl]
      have hkk : star (M k k) = M k k := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM.isHermitian.eq k) k
      have him : (M k k).im = 0 := by
        have h' := congrArg Complex.im hkk
        simp only [RCLike.star_def, Complex.conj_im] at h'
        linarith
      exact Complex.ext rfl (by simp [him])
    · simp only [Matrix.submatrix_apply, e, Sum.elim_inl, Sum.elim_inr, hermBlockPartition_inl_inr]
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq k) _).symm
    · simp [e]
    · simp [e]
  rwa [← heq]

/-- Arbitrary-pivot Kim–Kojima–Yamashita inequality after permuting diagonal pivot `k` to the
top-left corner. -/
theorem kimKojima_ineq_diag {ι q : Type*} [Fintype ι] [DecidableEq ι] [Fintype q]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (k : ι) (c : Matrix {i : ι // i ≠ k} q ℂ) :
    ∑ l : q, Complex.normSq ((cᴴ *ᵥ fun i : {i : ι // i ≠ k} ↦ M i.val k) l) ≤
      (M k k).re * hermTraceInner (c * cᴴ) (M.submatrix Subtype.val Subtype.val) :=
  kimKojima_ineq (posSemidef_hermBlockPartition_pivot hM k) c

/-- Arbitrary-pivot Kim–Kojima–Yamashita inequality for an element
`M ∈ ProperCone.hermPsdCone ι`. -/
theorem kimKojima_ineq_hermPsdCone_diag {ι q : Type*} [Fintype ι] [DecidableEq ι] [Fintype q]
    {M : Matrix.HermFrobenius ι} (hM : M ∈ ProperCone.hermPsdCone ι)
    (k : ι) (c : Matrix {i : ι // i ≠ k} q ℂ) :
    ∑ l : q, Complex.normSq ((cᴴ *ᵥ fun i : {i : ι // i ≠ k} ↦ M.toMatrix i.val k) l) ≤
      (M.toMatrix k k).re *
        hermTraceInner (c * cᴴ) (M.toMatrix.submatrix Subtype.val Subtype.val) :=
  kimKojima_ineq_diag (ProperCone.mem_hermPsdCone_iff.mp hM) k c

/-- For any rank-one outer product partitioned with `α = Complex.normSq u₀`,
`a i = u i * star u₀`, and `A = Matrix.vecMulVec u (star u)`, equality holds in the
Kim–Kojima–Yamashita inequality for every `c`. -/
theorem kimKojima_eq_of_outer {n q : Type*} [Fintype n] [Fintype q]
    (u₀ : ℂ) (u : n → ℂ) (c : Matrix n q ℂ) :
    let α : ℝ := Complex.normSq u₀
    let a : n → ℂ := fun i ↦ u i * star u₀
    let A : Matrix n n ℂ := Matrix.vecMulVec u (star u)
    ∑ k : q, Complex.normSq ((cᴴ *ᵥ a) k) = α * hermTraceInner (c * cᴴ) A := by
  intro α a A
  have htr : hermTraceInner (c * cᴴ) A = ∑ k : q, Complex.normSq ((cᴴ *ᵥ u) k) := by
    rw [hermTraceInner_mul_conjTranspose, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiag : (cᴴ * A * c) k k = (cᴴ *ᵥ u) k * star ((cᴴ *ᵥ u) k) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        A, Matrix.vecMulVec_apply, Pi.star_apply, star_sum, star_mul', star_star,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [Matrix.diag_apply, hdiag, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (cᴴ *ᵥ a) k = (cᴴ *ᵥ u) k * star u₀ := by
    simp only [Matrix.mulVec, dotProduct, a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hmul, map_mul, RCLike.star_def, Complex.normSq_conj]
  ring

end PivotAndSharpness

end Matrix

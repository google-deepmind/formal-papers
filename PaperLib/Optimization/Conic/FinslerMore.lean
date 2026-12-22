module

public import PaperLib.Optimization.Conic.YakubovichSLemma

import PaperLib.Analysis.Matrix.CongruenceDiag
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Finsler's Lemma, 2D Cone Separation, Moré's Theorem, and Definite-Pencil Diagonalization

For real finite-dimensional symmetric matrices `Matrix n n ℝ` (`[Fintype n]`), this module develops
indefinite null-cone spanning, Finsler's theorem for strict quadratic positivity on a null cone,
elementary two-dimensional convex cone multiplier separation, Moré's global optimality
characterization for equality-constrained generalized trust-region subproblems (together with its
homogeneous unit-quadratic specialization), and simultaneous congruence diagonalization of definite
matrix pencils:

1. **Indefinite quadratic null-cone spanning (Peng--Yuan 1997, Lemma 3.10)**:
   whenever a real symmetric matrix `C` takes both strictly positive and strictly negative quadratic
   values, its null cone `{v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0}` spans the entire ambient space
   (`Matrix.span_quadForm_eq_zero_eq_top`).
2. **Finsler's lemma (1936)**:
   for symmetric real matrices `A` and `B`, strict positivity `0 < x ⬝ᵥ A *ᵥ x` on all nonzero `x`
   satisfying `x ⬝ᵥ B *ᵥ x = 0` holds if and only if `∃ μ : ℝ, (A + μ • B).PosDef`
   (`Matrix.finsler_iff`), proved via compactness of the convex hull of the unit-sphere joint
   quadratic range, intermediate-value orthogonal pairing, and Hahn--Banach separation.
3. **Two-dimensional convex cone separation**:
   elementary multiplier separation lemmas for additive, positively homogeneous sets
   `T : Set (ℝ × ℝ)` satisfying `0 ≤ p.1` on `p.2 = 0` (`Matrix.exists_multiplier_of_cone_eq_zero`)
   or `0 ≤ p.1` on `p.2 ≤ 0` (`Matrix.exists_nonneg_multiplier_of_cone_nonpos`).
4. **Moré's theorem (1993, Theorem 3.2) and homogeneous QQ1 specialization**:
   under `B ≠ 0` and two-sided strict feasibility `∃ x₀, inhomogQuad B b β x₀ < 0` and
   `∃ x₁, 0 < inhomogQuad B b β x₁`, global optimality of `xStar` for `inhomogQuad A a α` on
   `{x | inhomogQuad B b β x = 0}` holds if and only if `inhomogQuad B b β xStar = 0` and there
   exists `lam : ℝ` with `(A + lam • B) *ᵥ xStar + (a + lam • b) = 0` and `(A + lam • B).PosSemidef`
   (`Matrix.isGlobalMin_inhomogQuad_eq_zero_iff`, with homogeneous specialization
   `Matrix.isGlobalMin_quadForm_eq_one_iff`).
5. **Simultaneous congruence diagonalization of a definite pencil**:
   if symmetric matrices `A₁` and `A₂` admit a positive-definite linear combination
   `μ₁ • A₁ + μ₂ • A₂`, then an invertible matrix `P` simultaneously diagonalizes both by
   congruence (`Matrix.exists_simultaneous_congruence_diag_of_pencil_posDef`).
6. **Non-vacuity and sharpness witnesses on `Fin 2`**:
   explicit two-dimensional witnesses demonstrating null-cone spanning, Finsler's lemma, failure of
   non-strict Finsler semidefiniteness, Moré's global optimality characterization, and failure of
   Moré's theorem when `B = 0` or strict feasibility fails.

## Main declarations

- `Matrix.span_quadForm_eq_zero_eq_top`: Peng--Yuan indefinite quadratic null-cone spanning.
- `Matrix.finsler_iff`: Finsler's theorem characterizing `∃ μ, (A + μ • B).PosDef`.
- `Matrix.exists_multiplier_of_cone_eq_zero`, `Matrix.exists_nonneg_multiplier_of_cone_nonpos`:
  two-dimensional convex cone multiplier separation lemmas.
- `Matrix.isGlobalMin_inhomogQuad_eq_zero_iff`, `Matrix.isGlobalMin_quadForm_eq_one_iff`:
  Moré's equality-constrained generalized trust-region global optimality theorem and homogeneous
  single-constraint corollary.
- `Matrix.exists_simultaneous_congruence_diag_of_pencil_posDef`: simultaneous congruence
  diagonalization of a real symmetric pencil admitting a positive-definite combination.
- `Matrix.exists_span_quadForm_eq_zero_witness_fin_two`,
  `Matrix.exists_finsler_witness_and_nonstrict_sharpness_fin_two`,
  `Matrix.exists_isGlobalMin_inhomogQuad_witness_and_sharpness_fin_two`,
  `Matrix.exists_simultaneous_congruence_diag_of_pencil_posDef_witness_fin_two`: concrete `Fin 2`
  non-vacuity and hypothesis-sharpness witnesses.

## References

* Mengmeng Song, Hongying Liu, Yong Xia, *On Local Minimizers of Quadratically Constrained
  Nonconvex Homogeneous Quadratic Optimization with at Most Two Constraints*, arXiv:2107.05816
  (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set
open scoped Matrix MatrixOrder InnerProductSpace

namespace Matrix

private lemma dotProduct_mulVec_comm_of_isSymm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x y : n → ℝ) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma quadForm_linearComb {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (a b : ℝ) (u w : n → ℝ) :
    (a • u + b • w) ⬝ᵥ M *ᵥ (a • u + b • w) =
      a ^ 2 * (u ⬝ᵥ M *ᵥ u) + 2 * a * b * (u ⬝ᵥ M *ᵥ w) + b ^ 2 * (w ⬝ᵥ M *ᵥ w) := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  rw [dotProduct_mulVec_comm_of_isSymm hM w u]
  ring

private lemma sqrt_smul_dotProduct_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) {r : ℝ}
    (hr : 0 ≤ r) (x : n → ℝ) :
    (Real.sqrt r • x) ⬝ᵥ M *ᵥ (Real.sqrt r • x) = r * (x ⬝ᵥ M *ᵥ x) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← mul_assoc, Real.mul_self_sqrt hr]

/-! ### Indefinite Quadratic Null-Cone Spanning (Peng--Yuan 1997, Lemma 3.10) -/

section NullConeSpan

private lemma quadForm_eigenvector_pair {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (hH : C.IsHermitian) (i j : n) (hij : i ≠ j)
    (α β : ℝ) :
    let u : n → ℝ := (hH.eigenvectorBasis i).ofLp
    let w : n → ℝ := (hH.eigenvectorBasis j).ofLp
    (α • u + β • w) ⬝ᵥ C *ᵥ (α • u + β • w) =
      α ^ 2 * hH.eigenvalues i + β ^ 2 * hH.eigenvalues j := by
  intro u w
  have hu_mul : C *ᵥ u = hH.eigenvalues i • u := hH.mulVec_eigenvectorBasis i
  have hw_mul : C *ᵥ w = hH.eigenvalues j • w := hH.mulVec_eigenvectorBasis j
  have huu : u ⬝ᵥ u = 1 := by
    change (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis i).ofLp = 1
    rw [← star_trivial (hH.eigenvectorBasis i).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i i).trans (by simp)
  have hww : w ⬝ᵥ w = 1 := by
    change (hH.eigenvectorBasis j).ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = 1
    rw [← star_trivial (hH.eigenvectorBasis j).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal j j).trans (by simp)
  have huw : u ⬝ᵥ w = 0 := by
    change (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis j).ofLp = 0
    rw [dotProduct_comm, ← star_trivial (hH.eigenvectorBasis i).ofLp,
      ← EuclideanSpace.inner_eq_star_dotProduct]
    exact (orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal i j).trans (by simp [hij])
  rw [quadForm_linearComb hC, hu_mul, hw_mul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, huu, hww, huw]
  ring

private lemma eigenvector_pair_mem_span {n : Type*} [Fintype n] [DecidableEq n]
    {C : Matrix n n ℝ} (hC : C.IsSymm) (hH : C.IsHermitian) {i j : n}
    (hi : 0 < hH.eigenvalues i) (hj : hH.eigenvalues j < 0) :
    let S := Submodule.span ℝ {v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0}
    (hH.eigenvectorBasis i).ofLp ∈ S ∧ (hH.eigenvectorBasis j).ofLp ∈ S := by
  intro S
  have hij : i ≠ j := fun h ↦ by linarith [h ▸ hi]
  let u : n → ℝ := (hH.eigenvectorBasis i).ofLp
  let w : n → ℝ := (hH.eigenvectorBasis j).ofLp
  let α : ℝ := Real.sqrt (-hH.eigenvalues j)
  let β : ℝ := Real.sqrt (hH.eigenvalues i)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hi
  have hα_sq : α ^ 2 = -hH.eigenvalues j := Real.sq_sqrt (by linarith)
  have hβ_sq : β ^ 2 = hH.eigenvalues i := Real.sq_sqrt (le_of_lt hi)
  have hv₁ : α • u + β • w ∈ {v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0} := by
    change (α • u + β • w) ⬝ᵥ C *ᵥ (α • u + β • w) = 0
    rw [quadForm_eigenvector_pair hC hH i j hij α β, hα_sq, hβ_sq]; ring
  have hv₂ : α • u + (-β) • w ∈ {v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0} := by
    change (α • u + (-β) • w) ⬝ᵥ C *ᵥ (α • u + (-β) • w) = 0
    rw [quadForm_eigenvector_pair hC hH i j hij α (-β), neg_sq, hα_sq, hβ_sq]; ring
  have hS₁ : α • u + β • w ∈ S := Submodule.subset_span hv₁
  have hS₂ : α • u + (-β) • w ∈ S := Submodule.subset_span hv₂
  have hsum : (2 * α) • u ∈ S := by
    have heq : (2 * α) • u = (α • u + β • w) + (α • u + (-β) • w) := by
      rw [two_mul, add_smul, neg_smul]; abel
    exact heq ▸ S.add_mem hS₁ hS₂
  have hdiff : (2 * β) • w ∈ S := by
    have heq : (2 * β) • w = (α • u + β • w) - (α • u + (-β) • w) := by
      rw [two_mul, add_smul, neg_smul]; abel
    exact heq ▸ S.sub_mem hS₁ hS₂
  refine ⟨?_, ?_⟩
  · have hinv : (2 * α)⁻¹ • ((2 * α) • u) = u := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    change u ∈ S
    rw [← hinv]
    exact S.smul_mem _ hsum
  · have hinv : (2 * β)⁻¹ • ((2 * β) • w) = w := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    change w ∈ S
    rw [← hinv]
    exact S.smul_mem _ hdiff

/-- **Indefinite quadratic null-cone spanning (Peng--Yuan 1997, Lemma 3.10)**: if a real
symmetric matrix `C` takes both strictly positive and strictly negative quadratic values, then the
linear span of `{v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0}` is the entire space `ℝⁿ`. -/
theorem span_quadForm_eq_zero_eq_top {n : Type*} [Fintype n] {C : Matrix n n ℝ}
    (hC : C.IsSymm) (hpos : ∃ x : n → ℝ, 0 < x ⬝ᵥ C *ᵥ x)
    (hneg : ∃ y : n → ℝ, y ⬝ᵥ C *ᵥ y < 0) :
    Submodule.span ℝ {v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0} = ⊤ := by
  classical
  have hH : C.IsHermitian := isHermitian_iff_isSymm.mpr hC
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have horth : ∀ i j : n, (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := fun i j ↦ by
    rw [dotProduct_comm, ← star_trivial (b i).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hquad_expand : ∀ x : n → ℝ,
      x ⬝ᵥ C *ᵥ x = ∑ i : n, ev i * ⟪b i, WithLp.toLp 2 x⟫_ℝ ^ 2 := fun x ↦ by
    let xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
    let c : n → ℝ := fun i ↦ ⟪b i, xe⟫_ℝ
    have hx_eq : x = ∑ i : n, c i • (b i).ofLp := by
      have hrepr := congr_arg WithLp.ofLp (b.sum_repr' xe)
      simpa [xe, c, WithLp.ofLp_sum, WithLp.ofLp_smul] using hrepr.symm
    have hCx : C *ᵥ x = ∑ j : n, (c j * ev j) • (b j).ofLp := by
      rw [hx_eq, mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mulVec_smul, hH.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
    calc x ⬝ᵥ C *ᵥ x
        = (∑ i : n, c i • (b i).ofLp) ⬝ᵥ (∑ j : n, (c j * ev j) • (b j).ofLp) := by
            conv_lhs => arg 2; rw [hCx]
            conv_lhs => arg 1; rw [hx_eq]
      _ = ∑ i : n, c i * ∑ j : n, (c j * ev j) * ((b i).ofLp ⬝ᵥ (b j).ofLp) := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul]
      _ = ∑ i : n, c i * (c i * ev i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [horth i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
      _ = ∑ i : n, ev i * c i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
  obtain ⟨x, hx⟩ := hpos
  obtain ⟨iPos, hiPos⟩ : ∃ i : n, 0 < ev i := by
    by_contra! hle
    have hnonpos : x ⬝ᵥ C *ᵥ x ≤ 0 := by
      rw [hquad_expand x]
      exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (sq_nonneg _)
    linarith
  obtain ⟨y, hy⟩ := hneg
  obtain ⟨iNeg, hiNeg⟩ : ∃ j : n, ev j < 0 := by
    by_contra! hge
    have hnonneg : 0 ≤ y ⬝ᵥ C *ᵥ y := by
      rw [hquad_expand y]
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hge i) (sq_nonneg _)
    linarith
  let S := Submodule.span ℝ {v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0}
  have hbasis_mem : ∀ k : n, (b k).ofLp ∈ S := fun k ↦ by
    rcases lt_trichotomy (ev k) 0 with hk_neg | hk_zero | hk_pos
    · exact (eigenvector_pair_mem_span hC hH hiPos hk_neg).2
    · refine Submodule.subset_span ?_
      change (b k).ofLp ⬝ᵥ C *ᵥ (b k).ofLp = 0
      rw [hH.mulVec_eigenvectorBasis k, dotProduct_smul, smul_eq_mul, horth k k]
      change ev k * (if k = k then 1 else 0) = 0
      simp [hk_zero]
    · exact (eigenvector_pair_mem_span hC hH hk_pos hiNeg).1
  rw [eq_top_iff]
  intro x _
  let xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hx_eq : x = ∑ k : n, ⟪b k, xe⟫_ℝ • (b k).ofLp := by
    have hrepr := congr_arg WithLp.ofLp (b.sum_repr' xe)
    simpa [xe, WithLp.ofLp_sum, WithLp.ofLp_smul] using hrepr.symm
  rw [hx_eq]
  exact Submodule.sum_mem S fun k _ ↦ S.smul_mem _ (hbasis_mem k)

end NullConeSpan

/-! ### Finsler's Lemma (1936) -/

section Finsler

private lemma continuous_euclideanSpace_quadForm {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    Continuous fun x : EuclideanSpace ℝ n ↦ x.ofLp ⬝ᵥ M *ᵥ x.ofLp := by
  have hof : Continuous (WithLp.ofLp : EuclideanSpace ℝ n → n → ℝ) := PiLp.continuous_ofLp 2 _
  exact hof.dotProduct (continuous_const.matrix_mulVec hof)

private lemma sum_smul_mem_range_quadFormPair {n ι : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (s : Finset ι) (c : ι → ℝ) (z : ι → ℝ × ℝ)
    (hc : ∀ i ∈ s, 0 ≤ c i)
    (hz : ∀ i ∈ s, z i ∈ Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x)) :
    (∑ i ∈ s, c i • z i) ∈ Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i t hit ih =>
    rw [Finset.sum_insert hit]
    obtain ⟨xᵢ, hxᵢ⟩ := hz i (Finset.mem_insert_self i t)
    have hci : 0 ≤ c i := hc i (Finset.mem_insert_self i t)
    obtain ⟨y, hy⟩ := ih (fun j hj ↦ hc j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))
    obtain ⟨w, hwA, hwB⟩ := add_mem_range_quadFormPair hA hB (Real.sqrt (c i) • xᵢ) y
    refine ⟨w, Prod.ext ?_ ?_⟩
    · have hxᵢA : xᵢ ⬝ᵥ A *ᵥ xᵢ = (z i).1 := congrArg Prod.fst hxᵢ
      have hyA : y ⬝ᵥ A *ᵥ y = (∑ j ∈ t, c j • z j).1 := congrArg Prod.fst hy
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hwA, sqrt_smul_dotProduct_mulVec A hci, hxᵢA, hyA]
    · have hxᵢB : xᵢ ⬝ᵥ B *ᵥ xᵢ = (z i).2 := congrArg Prod.snd hxᵢ
      have hyB : y ⬝ᵥ B *ᵥ y = (∑ j ∈ t, c j • z j).2 := congrArg Prod.snd hy
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hwB, sqrt_smul_dotProduct_mulVec B hci, hxᵢB, hyB]

private lemma quadForm_trig_pair_sum {n : Type*} [Fintype n] {M : Matrix n n ℝ} (hM : M.IsSymm)
    (x y : n → ℝ) (t : ℝ) :
    let z : ℝ → n → ℝ := fun s ↦ Real.cos s • x + Real.sin s • y
    z t ⬝ᵥ M *ᵥ z t + z (t + Real.pi / 2) ⬝ᵥ M *ᵥ z (t + Real.pi / 2) =
      x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y := by
  intro z
  have hz1 := quadForm_linearComb hM (Real.cos t) (Real.sin t) x y
  have hz2 := quadForm_linearComb hM (Real.cos (t + Real.pi / 2)) (Real.sin (t + Real.pi / 2)) x y
  change z t ⬝ᵥ M *ᵥ z t = _ at hz1
  change z (t + Real.pi / 2) ⬝ᵥ M *ᵥ z (t + Real.pi / 2) = _ at hz2
  rw [hz1, hz2, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, neg_sq]
  linear_combination (x ⬝ᵥ M *ᵥ x + y ⬝ᵥ M *ᵥ y) * Real.cos_sq_add_sin_sq t

private lemma finsler_exists_opposite_pair {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : n → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x)
    {q : ℝ × ℝ}
    (hqK : q ∈ convexHull ℝ
      ((fun x : EuclideanSpace ℝ n ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)) ''
        Metric.sphere (0 : EuclideanSpace ℝ n) 1))
    (hq1 : q.1 ≤ 0) (hq2 : q.2 = 0) :
    ∃ x y : n → ℝ, 0 < x ⬝ᵥ B *ᵥ x ∧ y ⬝ᵥ B *ᵥ y < 0 ∧
      x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y = 0 ∧ x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y ≤ 0 := by
  classical
  let φ : EuclideanSpace ℝ n → ℝ × ℝ := fun x ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)
  obtain ⟨ι, _, z, w, hzS, -, hw_pos, hw_sum, hq_eq⟩ := eq_pos_convex_span_of_mem_convexHull hqK
  have hz_mem : ∀ i : ι, ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧ φ u = z i := fun i ↦ by
    obtain ⟨u, hu, hu_eq⟩ := hzS (mem_range_self i)
    exact ⟨u, mem_sphere_zero_iff_norm.mp hu, hu_eq⟩
  choose u hu_norm hu_eq using hz_mem
  have hu_ne : ∀ i : ι, (u i).ofLp ≠ 0 := fun i hi0 ↦ by
    have hue : u i = 0 := WithLp.ofLp_injective 2 hi0
    have := hu_norm i
    rw [hue, norm_zero] at this
    exact zero_ne_one this
  have hz_range : ∀ i : ι,
      z i ∈ Set.range fun x : n → ℝ ↦ (x ⬝ᵥ A *ᵥ x, x ⬝ᵥ B *ᵥ x) := fun i ↦
    ⟨(u i).ofLp, hu_eq i⟩
  let sPos : Finset ι := Finset.univ.filter fun i ↦ 0 < (z i).2
  let sNeg : Finset ι := Finset.univ.filter fun i ↦ (z i).2 < 0
  let sZero : Finset ι := Finset.univ.filter fun i ↦ (z i).2 = 0
  have hsum_part (f : ι → ℝ × ℝ) :
      (∑ i : ι, f i) = (∑ i ∈ sPos, f i) + (∑ i ∈ sNeg, f i) + (∑ i ∈ sZero, f i) := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ 0 < (z i).2) f).symm
    have hfil : Finset.univ.filter (fun i ↦ ¬ (0 < (z i).2)) = sNeg ∪ sZero := by
      ext i; simp only [sNeg, sZero, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and, not_lt]; exact le_iff_lt_or_eq
    have hdisj : Disjoint sNeg sZero := Finset.disjoint_left.mpr fun i hi1 hi2 ↦ by
      simp only [sNeg, sZero, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2; linarith
    rw [hsplit1, hfil, Finset.sum_union hdisj, add_assoc]
  have hsZero_pos : ∀ i ∈ sZero, 0 < (z i).1 := fun i hi ↦ by
    have hzi2 : (u i).ofLp ⬝ᵥ B *ᵥ (u i).ofLp = 0 := by
      have := congrArg Prod.snd (hu_eq i)
      simpa only [sZero, Finset.mem_filter, Finset.mem_univ, true_and] using
        this.trans (Finset.mem_filter.mp hi).2
    simpa only [← congrArg Prod.fst (hu_eq i)] using h (u i).ofLp (hu_ne i) hzi2
  have hnot_both_empty : sPos.Nonempty ∨ sNeg.Nonempty := by
    by_contra! h_empty
    have hpart := congrArg Prod.fst ((hsum_part fun i ↦ w i • z i).symm.trans hq_eq)
    simp only [h_empty.1, h_empty.2, Finset.sum_empty, zero_add] at hpart
    have hι : Nonempty ι := by
      by_contra hno; have : IsEmpty ι := not_nonempty_iff.mp hno; simp at hw_sum
    obtain ⟨i₀⟩ := hι
    have hi₀ : i₀ ∈ sZero := by
      by_contra hne
      simp only [sZero, Finset.mem_filter, Finset.mem_univ, true_and] at hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Finset.notMem_empty i₀ (h_empty.2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hlt⟩)
      · exact Finset.notMem_empty i₀ (h_empty.1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hgt⟩)
    have hsum_pos : 0 < (∑ i ∈ sZero, w i • z i).1 := by
      rw [Prod.fst_sum]
      exact Finset.sum_pos (fun i hi ↦ by
        simp only [Prod.smul_fst, smul_eq_mul]; exact mul_pos (hw_pos i) (hsZero_pos i hi))
        ⟨i₀, hi₀⟩
    linarith
  have hpart2 := congrArg Prod.snd ((hsum_part fun i ↦ w i • z i).symm.trans hq_eq)
  have hsZero_snd : (∑ i ∈ sZero, w i • z i).2 = 0 := by
    rw [Prod.snd_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp only [Prod.smul_snd, smul_eq_mul, (Finset.mem_filter.mp hi).2, mul_zero]
  rw [Prod.snd_add, Prod.snd_add, hsZero_snd, add_zero, hq2] at hpart2
  have hsPos_ne : sPos.Nonempty := by
    rcases hnot_both_empty with h1 | h2
    · exact h1
    · by_contra hsPos_empty
      rw [Finset.not_nonempty_iff_eq_empty.mp hsPos_empty, Finset.sum_empty, Prod.snd_zero,
        zero_add, Prod.snd_sum] at hpart2
      have hneg : ∑ i ∈ sNeg, (w i • z i).2 < 0 := Finset.sum_neg (fun i hi ↦ by
        simp only [Prod.smul_snd, smul_eq_mul]
        exact mul_neg_of_pos_of_neg (hw_pos i) (Finset.mem_filter.mp hi).2) h2
      linarith
  have hsNeg_ne : sNeg.Nonempty := by
    by_contra hsNeg_empty
    rw [Finset.not_nonempty_iff_eq_empty.mp hsNeg_empty, Finset.sum_empty, Prod.snd_zero,
      add_zero, Prod.snd_sum] at hpart2
    have hpos : 0 < ∑ i ∈ sPos, (w i • z i).2 := Finset.sum_pos (fun i hi ↦ by
      simp only [Prod.smul_snd, smul_eq_mul]
      exact mul_pos (hw_pos i) (Finset.mem_filter.mp hi).2) hsPos_ne
    linarith
  obtain ⟨x, hx⟩ := sum_smul_mem_range_quadFormPair hA hB sPos w z (fun i _ ↦ (hw_pos i).le)
    fun i _ ↦ hz_range i
  obtain ⟨y, hy⟩ := sum_smul_mem_range_quadFormPair hA hB sNeg w z (fun i _ ↦ (hw_pos i).le)
    fun i _ ↦ hz_range i
  have hxA : x ⬝ᵥ A *ᵥ x = (∑ i ∈ sPos, w i • z i).1 := congrArg Prod.fst hx
  have hxB : x ⬝ᵥ B *ᵥ x = (∑ i ∈ sPos, w i • z i).2 := congrArg Prod.snd hx
  have hyA : y ⬝ᵥ A *ᵥ y = (∑ i ∈ sNeg, w i • z i).1 := congrArg Prod.fst hy
  have hyB : y ⬝ᵥ B *ᵥ y = (∑ i ∈ sNeg, w i • z i).2 := congrArg Prod.snd hy
  have hsZero_fst : 0 ≤ (∑ i ∈ sZero, w i • z i).1 := by
    rw [Prod.fst_sum]
    exact Finset.sum_nonneg fun i hi ↦ by
      simp only [Prod.smul_fst, smul_eq_mul]
      exact mul_nonneg (hw_pos i).le (hsZero_pos i hi).le
  have hpart1 := congrArg Prod.fst ((hsum_part fun i ↦ w i • z i).symm.trans hq_eq)
  rw [Prod.fst_add, Prod.fst_add] at hpart1
  refine ⟨x, y, ?_, ?_, ?_, ?_⟩
  · rw [hxB, Prod.snd_sum]
    exact Finset.sum_pos (fun i hi ↦ by
      simp only [Prod.smul_snd, smul_eq_mul]
      exact mul_pos (hw_pos i) (Finset.mem_filter.mp hi).2) hsPos_ne
  · rw [hyB, Prod.snd_sum]
    exact Finset.sum_neg (fun i hi ↦ by
      simp only [Prod.smul_snd, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (hw_pos i) (Finset.mem_filter.mp hi).2) hsNeg_ne
  · rw [hxB, hyB, hpart2]
  · rw [hxA, hyA]; linarith

private lemma finsler_convexHull_disjoint {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : n → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x) :
    let φ : EuclideanSpace ℝ n → ℝ × ℝ := fun x ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)
    Disjoint (convexHull ℝ (φ '' Metric.sphere (0 : EuclideanSpace ℝ n) 1))
      {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0} := by
  intro φ
  rw [Set.disjoint_left]
  rintro q hqK ⟨hq1, hq2⟩
  obtain ⟨x, y, hxB_pos, hyB_neg, hxyB, hxyA⟩ :=
    finsler_exists_opposite_pair hA hB h hqK hq1 hq2
  let zt : ℝ → n → ℝ := fun t ↦ Real.cos t • x + Real.sin t • y
  have hzt_ne : ∀ t : ℝ, zt t ≠ 0 := fun t ht0 ↦ by
    by_cases hc0 : Real.cos t = 0
    · have hs_sq : Real.sin t ^ 2 = 1 := by simpa [hc0] using Real.cos_sq_add_sin_sq t
      have hs_ne : Real.sin t ≠ 0 := fun hs0 ↦ by rw [hs0] at hs_sq; norm_num at hs_sq
      have hy0 : y = 0 := (smul_eq_zero.mp (by simpa [zt, hc0] using ht0)).resolve_left hs_ne
      rw [hy0, mulVec_zero, dotProduct_zero] at hyB_neg
      exact lt_irrefl 0 hyB_neg
    · have hx_eq : x = (-(Real.sin t / Real.cos t)) • y := by
        have h1 : Real.cos t • x = (-Real.sin t) • y := by
          have h0 : Real.cos t • x + Real.sin t • y = 0 := ht0
          calc Real.cos t • x = (Real.cos t • x + Real.sin t • y) - Real.sin t • y := by abel
            _ = (-Real.sin t) • y := by rw [h0, zero_sub, neg_smul]
        calc x = (Real.cos t)⁻¹ • (Real.cos t • x) := by
                rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
          _ = (-(Real.sin t / Real.cos t)) • y := by rw [h1, smul_smul]; congr 1; ring
      have hxB_nonpos : x ⬝ᵥ B *ᵥ x ≤ 0 := by
        rw [hx_eq, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg _) hyB_neg.le
      linarith
  let f : ℝ → ℝ := fun t ↦ zt t ⬝ᵥ B *ᵥ zt t
  have hf_cont : Continuous f := by
    have hzt_cont : Continuous zt :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact hzt_cont.dotProduct (continuous_const.matrix_mulVec hzt_cont)
  have hf0 : 0 < f 0 := by simpa [f, zt] using hxB_pos
  have hfpi : f (Real.pi / 2) < 0 := by simpa [f, zt] using hyB_neg
  obtain ⟨t₁, -, ht₁⟩ := intermediate_value_uIcc hf_cont.continuousOn
    (Set.mem_uIcc.mpr (Or.inr ⟨hfpi.le, hf0.le⟩))
  have ht₁_half : f (t₁ + Real.pi / 2) = 0 := by
    have hsum := quadForm_trig_pair_sum hB x y t₁
    change f t₁ + f (t₁ + Real.pi / 2) = x ⬝ᵥ B *ᵥ x + y ⬝ᵥ B *ᵥ y at hsum
    linarith
  have hA1 : 0 < zt t₁ ⬝ᵥ A *ᵥ zt t₁ := h (zt t₁) (hzt_ne t₁) ht₁
  have hA2 : 0 < zt (t₁ + Real.pi / 2) ⬝ᵥ A *ᵥ zt (t₁ + Real.pi / 2) :=
    h (zt (t₁ + Real.pi / 2)) (hzt_ne (t₁ + Real.pi / 2)) ht₁_half
  have hAsum := quadForm_trig_pair_sum hA x y t₁
  change zt t₁ ⬝ᵥ A *ᵥ zt t₁ + zt (t₁ + Real.pi / 2) ⬝ᵥ A *ᵥ zt (t₁ + Real.pi / 2) =
    x ⬝ᵥ A *ᵥ x + y ⬝ᵥ A *ᵥ y at hAsum
  linarith

private lemma finsler_sphere_pos_of_disjoint {n : Type*} [Fintype n] [Nonempty n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ x : n → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x) :
    ∃ μ : ℝ, ∀ x : EuclideanSpace ℝ n, x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 →
      0 < x.ofLp ⬝ᵥ (A + μ • B) *ᵥ x.ofLp := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  let φ : EuclideanSpace ℝ n → ℝ × ℝ :=
    fun x ↦ (x.ofLp ⬝ᵥ A *ᵥ x.ofLp, x.ofLp ⬝ᵥ B *ᵥ x.ofLp)
  have hφ_cont : Continuous φ :=
    (continuous_euclideanSpace_quadForm A).prodMk (continuous_euclideanSpace_quadForm B)
  let S : Set (ℝ × ℝ) := φ '' Metric.sphere (0 : EuclideanSpace ℝ n) 1
  have hK_comp : IsCompact (convexHull ℝ S) :=
    ((isCompact_sphere (0 : EuclideanSpace ℝ n) 1).image hφ_cont).convexHull
  let L : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 = 0}
  have hL_conv : Convex ℝ L := by
    rintro ⟨a₁, b₁⟩ ⟨ha₁, hb₁⟩ ⟨a₂, b₂⟩ ⟨ha₂, hb₂⟩ s t hs ht _
    change b₁ = 0 at hb₁
    change b₂ = 0 at hb₂
    refine ⟨by change s * a₁ + t * a₂ ≤ 0; nlinarith,
      by change s * b₁ + t * b₂ = 0; rw [hb₁, hb₂, mul_zero, mul_zero, add_zero]⟩
  have hL_closed : IsClosed L :=
    (isClosed_le continuous_fst continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  obtain ⟨g, u, v, hgK, huv, hgL⟩ := geometric_hahn_banach_compact_closed
    (convex_convexHull ℝ S) hK_comp hL_conv hL_closed (finsler_convexHull_disjoint hA hB h)
  let c₁ : ℝ := g (1, 0)
  let c₂ : ℝ := g (0, 1)
  have hg_eval : ∀ a b : ℝ, g (a, b) = c₁ * a + c₂ * b := fun a b ↦ by
    have hpair : (a, b) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hpair]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; dsimp [c₁, c₂]; ring
  have hv_neg : v < 0 := by simpa using hgL (0 : ℝ × ℝ) ⟨le_rfl, rfl⟩
  have hgS_neg : ∀ x : EuclideanSpace ℝ n, x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 →
      c₁ * (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) + c₂ * (x.ofLp ⬝ᵥ B *ᵥ x.ofLp) < 0 := fun x hx ↦ by
    have hgx := hgK (φ x) (subset_convexHull ℝ S ⟨x, hx, rfl⟩)
    rw [hg_eval] at hgx
    exact lt_trans hgx (lt_trans huv hv_neg)
  have hc₁_nonpos : c₁ ≤ 0 := by
    by_contra! hc₁_pos
    let r : ℝ := (|v| + 1) / c₁
    have hlt := hgL (-r, 0) ⟨neg_nonpos.mpr (div_nonneg (by positivity) hc₁_pos.le), rfl⟩
    rw [hg_eval] at hlt
    have hcancel : c₁ * (-r) = -(|v| + 1) := by dsimp [r]; field_simp [hc₁_pos.ne']
    linarith [neg_abs_le v]
  rcases lt_or_eq_of_le hc₁_nonpos with hc₁_neg | hc₁_zero
  · refine ⟨c₂ / c₁, fun x hx ↦ ?_⟩
    have hlt := hgS_neg x hx
    have hmul : c₁ * (x.ofLp ⬝ᵥ (A + (c₂ / c₁) • B) *ᵥ x.ofLp) =
        c₁ * (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) + c₂ * (x.ofLp ⬝ᵥ B *ᵥ x.ofLp) := by
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      field_simp [hc₁_neg.ne]
    by_contra! hle
    have : 0 ≤ c₁ * (x.ofLp ⬝ᵥ (A + (c₂ / c₁) • B) *ᵥ x.ofLp) :=
      mul_nonneg_of_nonpos_of_nonpos hc₁_neg.le hle
    linarith
  · have hB_sphere_pos : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1,
        0 < (-c₂) * (x.ofLp ⬝ᵥ B *ᵥ x.ofLp) := fun x hx ↦ by
      have hlt := hgS_neg x hx
      rw [hc₁_zero, zero_mul, zero_add] at hlt
      linarith
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
      ⟨EuclideanSpace.single i₀ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by
        simp [PiLp.norm_single])⟩
    obtain ⟨xA, -, hxA_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
      hsphere_ne (continuous_euclideanSpace_quadForm A).continuousOn
    obtain ⟨xB, hxB_mem, hxB_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
      hsphere_ne (continuous_const.mul (continuous_euclideanSpace_quadForm B)).continuousOn
    let mA : ℝ := xA.ofLp ⬝ᵥ A *ᵥ xA.ofLp
    let mB : ℝ := (-c₂) * (xB.ofLp ⬝ᵥ B *ᵥ xB.ofLp)
    have hmB_pos : 0 < mB := hB_sphere_pos xB hxB_mem
    let t : ℝ := (|mA| + 1) / mB
    have ht_pos : 0 < t := div_pos (by positivity) hmB_pos
    refine ⟨t * (-c₂), fun x hx ↦ ?_⟩
    have hxA_ge : mA ≤ x.ofLp ⬝ᵥ A *ᵥ x.ofLp := hxA_min hx
    have hxB_ge : mB ≤ (-c₂) * (x.ofLp ⬝ᵥ B *ᵥ x.ofLp) := hxB_min hx
    have htmB : t * mB = |mA| + 1 := by dsimp [t]; field_simp [hmB_pos.ne']
    have hmA_bound : 0 < mA + (|mA| + 1) := by linarith [neg_abs_le mA]
    simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    nlinarith

/-- **Finsler's Lemma (1936)**: for real symmetric matrices `A` and `B`, strict positivity
`0 < x ⬝ᵥ A *ᵥ x` on every nonzero vector `x` satisfying `x ⬝ᵥ B *ᵥ x = 0` holds if and only if
there exists `μ : ℝ` such that `A + μ • B` is positive definite. -/
theorem finsler_iff {n : Type*} [Fintype n] {A B : Matrix n n ℝ} (hA : A.IsSymm)
    (hB : B.IsSymm) :
    (∀ x : n → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x) ↔
      ∃ μ : ℝ, (A + μ • B).PosDef := by
  refine ⟨fun h ↦ ?_, fun ⟨μ, hPD⟩ x hx hBx ↦ ?_⟩
  · rcases isEmpty_or_nonempty n with hEmpty | hNe
    · refine ⟨0, PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr (by simpa using hA))
        fun x hx ↦ ?_⟩
      exact absurd (funext fun i ↦ isEmptyElim i) hx
    · obtain ⟨μ, hμ⟩ := finsler_sphere_pos_of_disjoint hA hB h
      refine ⟨μ, PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (hA.add (hB.smul μ))) fun x hx ↦ ?_⟩
      let xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
      have hxe_norm : 0 < ‖xe‖ := norm_pos_iff.mpr fun h0 ↦ hx (congr_arg WithLp.ofLp h0)
      let u : EuclideanSpace ℝ n := ‖xe‖⁻¹ • xe
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxe_norm.ne']
      have hu_pos := hμ u hu_mem
      have hu_eq : u.ofLp ⬝ᵥ (A + μ • B) *ᵥ u.ofLp =
          (‖xe‖⁻¹) ^ 2 * (x ⬝ᵥ (A + μ • B) *ᵥ x) := by
        change (‖xe‖⁻¹ • x) ⬝ᵥ (A + μ • B) *ᵥ (‖xe‖⁻¹ • x) = _
        simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      rw [hu_eq] at hu_pos
      simpa only [star_trivial] using
        (mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr hxe_norm))).mp hu_pos
  · have hpos := hPD.dotProduct_mulVec_pos hx
    simpa only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      hBx, mul_zero, add_zero] using hpos

end Finsler

/-! ### 2D Convex Cone Separation Lemmas -/

section TwoDimConeSeparation

/-- **Two-dimensional convex cone multiplier separation (equality form)**: if `T ⊆ ℝ × ℝ` is closed
under addition and positive scalar multiplication, contains points with `p.2 < 0` and `0 < q.2`,
and satisfies `0 ≤ p.1` whenever `p.2 = 0`, then there exists `β : ℝ` such that `0 ≤ p.1 + β * p.2`
for every `p ∈ T`. -/
theorem exists_multiplier_of_cone_eq_zero {T : Set (ℝ × ℝ)}
    (hadd : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ p ∈ T, r • p ∈ T)
    (hneg : ∃ p ∈ T, p.2 < 0)
    (hpos : ∃ q ∈ T, 0 < q.2)
    (hzero : ∀ p ∈ T, p.2 = 0 → 0 ≤ p.1) :
    ∃ β : ℝ, ∀ p ∈ T, 0 ≤ p.1 + β * p.2 := by
  let Spos : Set ℝ := (fun q : ℝ × ℝ ↦ q.1 / q.2) '' {q ∈ T | 0 < q.2}
  have hcross : ∀ p ∈ T, p.2 < 0 → ∀ q ∈ T, 0 < q.2 → p.1 / p.2 ≤ q.1 / q.2 :=
    fun p hp hp2 q hq hq2 ↦ by
      have hmem : (-p.2) • q + q.2 • p ∈ T :=
        hadd _ (hsmul (-p.2) (by linarith) q hq) _ (hsmul q.2 hq2 p hp)
      have hz2 : ((-p.2) • q + q.2 • p).2 = 0 := by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
      have hz1 : 0 ≤ ((-p.2) • q + q.2 • p).1 := hzero _ hmem hz2
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hz1
      rw [← sub_nonneg]
      have hdiff : q.1 / q.2 - p.1 / p.2 = (-p.2 * q.1 + q.2 * p.1) / (q.2 * (-p.2)) := by
        field_simp [hp2.ne, hq2.ne']; ring
      rw [hdiff]
      exact div_nonneg hz1 (mul_pos hq2 (by linarith)).le
  have hSpos_ne : Spos.Nonempty := by
    obtain ⟨q, hq, hq2⟩ := hpos
    exact ⟨q.1 / q.2, q, ⟨hq, hq2⟩, rfl⟩
  have hSpos_bdd : BddBelow Spos := by
    obtain ⟨p₀, hp₀, hp₀2⟩ := hneg
    refine ⟨p₀.1 / p₀.2, ?_⟩
    rintro _ ⟨q, ⟨hq, hq2⟩, rfl⟩
    exact hcross p₀ hp₀ hp₀2 q hq hq2
  let γ : ℝ := sInf Spos
  refine ⟨-γ, fun p hp ↦ ?_⟩
  rcases lt_trichotomy p.2 0 with hp2 | hp2 | hp2
  · have hle : p.1 / p.2 ≤ γ := by
      refine le_csInf hSpos_ne ?_
      rintro _ ⟨q, ⟨hq, hq2⟩, rfl⟩
      exact hcross p hp hp2 q hq hq2
    have hmul : γ * p.2 ≤ p.1 := (div_le_iff_of_neg hp2).mp hle
    linarith
  · rw [hp2, mul_zero, add_zero]
    exact hzero p hp hp2
  · have hmem : p.1 / p.2 ∈ Spos := ⟨p, ⟨hp, hp2⟩, rfl⟩
    have hmul : γ * p.2 ≤ p.1 := (le_div_iff₀ hp2).mp (csInf_le hSpos_bdd hmem)
    linarith

/-- **Two-dimensional convex cone multiplier separation (inequality form)**: if `T ⊆ ℝ × ℝ` is
closed under addition and positive scalar multiplication, contains a point with `p.2 < 0`, and
satisfies `0 ≤ p.1` whenever `p.2 ≤ 0`, then there exists `β ≥ 0` such that `0 ≤ p.1 + β * p.2`
for every `p ∈ T`. -/
theorem exists_nonneg_multiplier_of_cone_nonpos {T : Set (ℝ × ℝ)}
    (hadd : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T)
    (hsmul : ∀ r : ℝ, 0 < r → ∀ p ∈ T, r • p ∈ T)
    (hneg : ∃ p ∈ T, p.2 < 0)
    (hle : ∀ p ∈ T, p.2 ≤ 0 → 0 ≤ p.1) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ p ∈ T, 0 ≤ p.1 + β * p.2 := by
  by_cases hpos : ∃ q ∈ T, 0 < q.2
  · obtain ⟨β₀, hβ₀⟩ := exists_multiplier_of_cone_eq_zero hadd hsmul hneg hpos
      (fun p hp hp2 ↦ hle p hp (le_of_eq hp2))
    refine ⟨max 0 β₀, le_max_left 0 β₀, fun p hp ↦ ?_⟩
    rcases le_or_gt p.2 0 with hp2 | hp2
    · have hp1 : 0 ≤ p.1 := hle p hp hp2
      have hβ₀p := hβ₀ p hp
      rcases max_cases (0 : ℝ) β₀ with ⟨hmax, _⟩ | ⟨hmax, _⟩
      · rw [hmax, zero_mul, add_zero]; exact hp1
      · rw [hmax]; exact hβ₀p
    · have hβ₀p := hβ₀ p hp
      have hle_max : β₀ ≤ max 0 β₀ := le_max_right 0 β₀
      nlinarith
  · push Not at hpos
    refine ⟨0, le_rfl, fun p hp ↦ ?_⟩
    rw [zero_mul, add_zero]
    exact hle p hp (hpos p hp)

end TwoDimConeSeparation

/-! ### Moré's Theorem (1993, Theorem 3.2) and Homogeneous Specialization -/

section MoreTheorem

private lemma nonneg_of_forall_nonneg_quad {a₂ a₁ a₀ : ℝ}
    (h : ∀ s : ℝ, 0 ≤ a₂ * s ^ 2 + a₁ * s + a₀) : 0 ≤ a₂ := by
  by_contra! ha₂
  let p : ℝ := -a₂
  have hp : 0 < p := neg_pos.mpr ha₂
  let s : ℝ := max 1 ((|a₁| + |a₀| + 1) / p)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs0 : 0 ≤ s := by linarith
  have hps : |a₁| + |a₀| + 1 ≤ p * s := by
    have hdiv : (|a₁| + |a₀| + 1) / p ≤ s := le_max_right _ _
    linarith [(div_le_iff₀ hp).mp hdiv]
  have ha₁ : a₁ ≤ |a₁| := le_abs_self a₁
  have ha₀ : a₀ ≤ |a₀| := le_abs_self a₀
  have hval := h s
  have h1 : |a₀| + 1 ≤ p * s - a₁ := by linarith
  have h2 : s * (|a₀| + 1) ≤ s * (p * s - a₁) := mul_le_mul_of_nonneg_left h1 hs0
  have h3 : 1 ≤ s * (|a₀| + 1) - |a₀| := by nlinarith [abs_nonneg a₀]
  nlinarith

private lemma exists_quadForm_ne_zero_of_isSymm_ne_zero {n : Type*} [Fintype n]
    {B : Matrix n n ℝ} (hB : B.IsSymm) (hBne : B ≠ 0) :
    ∃ u : n → ℝ, u ⬝ᵥ B *ᵥ u ≠ 0 := by
  classical
  by_contra! hzero
  apply hBne
  ext i j
  have hpol : ∀ u v : n → ℝ, u ⬝ᵥ B *ᵥ v = 0 := fun u v ↦ by
    have huv : ((1 : ℝ) • u + (1 : ℝ) • v) ⬝ᵥ B *ᵥ ((1 : ℝ) • u + (1 : ℝ) • v) = 0 := by
      simpa only [one_smul] using hzero (u + v)
    rw [quadForm_linearComb hB 1 1 u v, hzero u, hzero v] at huv
    linarith
  simpa using hpol (Pi.single i 1) (Pi.single j 1)

private lemma quadForm_nonneg_of_eq_zero_at_min_mulVec_zero {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hBne : B ≠ 0)
    {gA gB : n → ℝ}
    (hmin_v : ∀ v : n → ℝ, v ⬝ᵥ B *ᵥ v + 2 * (gB ⬝ᵥ v) = 0 →
      0 ≤ v ⬝ᵥ A *ᵥ v + 2 * (gA ⬝ᵥ v))
    {d : n → ℝ} (hdB : d ⬝ᵥ B *ᵥ d = 0) (hgBd : gB ⬝ᵥ d ≠ 0) (hBd0 : B *ᵥ d = 0) :
    0 ≤ d ⬝ᵥ A *ᵥ d := by
  obtain ⟨u, huB⟩ := exists_quadForm_ne_zero_of_isSymm_ne_zero hB hBne
  let c_u : ℝ := u ⬝ᵥ B *ᵥ u
  let b_u : ℝ := gB ⬝ᵥ u
  let c_g : ℝ := gB ⬝ᵥ d
  have hduB : d ⬝ᵥ B *ᵥ u = 0 := by
    rw [dotProduct_mulVec_comm_of_isSymm hB d u, hBd0, dotProduct_zero]
  let G : ℝ → ℝ := fun ε ↦
    (-(c_u + 2 * ε * b_u) / (2 * c_g)) ^ 2 * (d ⬝ᵥ A *ᵥ d) +
      2 * (-(c_u + 2 * ε * b_u) / (2 * c_g)) * (ε * (d ⬝ᵥ A *ᵥ u) + ε ^ 2 * (gA ⬝ᵥ d)) +
      (ε ^ 2 * (u ⬝ᵥ A *ᵥ u) + 2 * ε ^ 3 * (gA ⬝ᵥ u))
  have hG_nonneg : ∀ k : ℕ, 0 ≤ G (1 / ((k : ℝ) + 1)) := fun k ↦ by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε_pos : 0 < ε := by positivity
    let r : ℝ := ε⁻¹
    let s : ℝ := -(r ^ 2 * c_u + 2 * r * b_u) / (2 * c_g)
    have hvB : (s • d + r • u) ⬝ᵥ B *ᵥ (s • d + r • u) + 2 * (gB ⬝ᵥ (s • d + r • u)) = 0 := by
      rw [quadForm_linearComb hB s r d u, hdB, hduB, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp [s, c_u, b_u, c_g]; field_simp [hgBd]; ring
    have hvA := hmin_v (s • d + r • u) hvB
    rw [quadForm_linearComb hA s r d u, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hvA
    have hε_s : ε ^ 2 * s = -(c_u + 2 * ε * b_u) / (2 * c_g) := by
      dsimp [s, r]; field_simp [hε_pos.ne', hgBd]
    have hG_eq : G ε = ε ^ 4 * ((s ^ 2 * (d ⬝ᵥ A *ᵥ d) + 2 * s * r * (d ⬝ᵥ A *ᵥ u) +
        r ^ 2 * (u ⬝ᵥ A *ᵥ u)) + 2 * (s * (gA ⬝ᵥ d) + r * (gA ⬝ᵥ u))) := by
      dsimp [G]; rw [← hε_s]; dsimp [r]; field_simp [hε_pos.ne']; ring
    rw [hG_eq]
    exact mul_nonneg (pow_nonneg hε_pos.le 4) hvA
  have hG_cont : Continuous G := by dsimp [G]; fun_prop
  have hG0 : 0 ≤ G 0 :=
    ge_of_tendsto (hG_cont.continuousAt.tendsto.comp
      tendsto_one_div_add_atTop_nhds_zero_nat) (Filter.Eventually.of_forall hG_nonneg)
  have hG0_val : G 0 = (-c_u / (2 * c_g)) ^ 2 * (d ⬝ᵥ A *ᵥ d) := by dsimp [G]; ring
  rw [hG0_val] at hG0
  have hcoeff_pos : 0 < (-c_u / (2 * c_g)) ^ 2 :=
    sq_pos_of_ne_zero (div_ne_zero (neg_ne_zero.mpr huB) (mul_ne_zero two_ne_zero hgBd))
  exact nonneg_of_mul_nonneg_right hG0 hcoeff_pos

private lemma quadForm_nonneg_of_eq_zero_at_min_mulVec_ne_zero {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {gA gB : n → ℝ}
    (hmin_v : ∀ v : n → ℝ, v ⬝ᵥ B *ᵥ v + 2 * (gB ⬝ᵥ v) = 0 →
      0 ≤ v ⬝ᵥ A *ᵥ v + 2 * (gA ⬝ᵥ v))
    {d : n → ℝ} (hdB : d ⬝ᵥ B *ᵥ d = 0) (hBd0 : B *ᵥ d ≠ 0) :
    0 ≤ d ⬝ᵥ A *ᵥ d := by
  classical
  obtain ⟨i, hi⟩ : ∃ i : n, (B *ᵥ d) i ≠ 0 := by
    by_contra! hall; exact hBd0 (funext hall)
  let u : n → ℝ := Pi.single i 1
  have hduB : d ⬝ᵥ B *ᵥ u ≠ 0 := by
    rw [dotProduct_mulVec_comm_of_isSymm hB d u]; simpa [u] using hi
  let c_du : ℝ := d ⬝ᵥ B *ᵥ u
  have hc_du : c_du ≠ 0 := hduB
  let c_g : ℝ := gB ⬝ᵥ d
  let t₀ : ℝ := -c_g / c_du
  let P : ℝ → ℝ := fun t ↦ t ^ 2 * (u ⬝ᵥ B *ᵥ u) + 2 * t * (gB ⬝ᵥ u)
  by_cases hPt₀ : P t₀ = 0
  · refine nonneg_of_forall_nonneg_quad
        (a₁ := 2 * (t₀ * (d ⬝ᵥ A *ᵥ u) + gA ⬝ᵥ d))
        (a₀ := t₀ ^ 2 * (u ⬝ᵥ A *ᵥ u) + 2 * t₀ * (gA ⬝ᵥ u)) fun s ↦ ?_
    have hvB : (s • d + t₀ • u) ⬝ᵥ B *ᵥ (s • d + t₀ • u) + 2 * (gB ⬝ᵥ (s • d + t₀ • u)) = 0 := by
      rw [quadForm_linearComb hB s t₀ d u, hdB, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
      have ht₀_eq : t₀ * c_du + c_g = 0 := by dsimp [t₀]; field_simp [hc_du]; ring
      have hP_eq : t₀ ^ 2 * (u ⬝ᵥ B *ᵥ u) + 2 * (t₀ * (gB ⬝ᵥ u)) = 0 := by
        simpa [P, mul_assoc] using hPt₀
      linear_combination 2 * s * ht₀_eq + hP_eq
    have hvA := hmin_v (s • d + t₀ • u) hvB
    rw [quadForm_linearComb hA s t₀ d u, dotProduct_add, dotProduct_smul, dotProduct_smul,
      smul_eq_mul, smul_eq_mul] at hvA
    linarith
  · let F : ℝ → ℝ := fun ε ↦
      (-P (t₀ + ε)) ^ 2 * (d ⬝ᵥ A *ᵥ d) +
        2 * (-P (t₀ + ε)) * (2 * ε * c_du) * ((t₀ + ε) * (d ⬝ᵥ A *ᵥ u) + gA ⬝ᵥ d) +
        (2 * ε * c_du) ^ 2 * ((t₀ + ε) ^ 2 * (u ⬝ᵥ A *ᵥ u) + 2 * (t₀ + ε) * (gA ⬝ᵥ u))
    have hF_nonneg : ∀ k : ℕ, 0 ≤ F (1 / ((k : ℝ) + 1)) := fun k ↦ by
      let ε : ℝ := 1 / ((k : ℝ) + 1)
      have hε_ne : ε ≠ 0 := by positivity
      let t : ℝ := t₀ + ε
      let s : ℝ := -P t / (2 * ε * c_du)
      have hvB : (s • d + t • u) ⬝ᵥ B *ᵥ (s • d + t • u) + 2 * (gB ⬝ᵥ (s • d + t • u)) = 0 := by
        rw [quadForm_linearComb hB s t d u, hdB, dotProduct_add, dotProduct_smul, dotProduct_smul,
          smul_eq_mul, smul_eq_mul]
        change s ^ 2 * 0 + 2 * s * t * c_du + t ^ 2 * (u ⬝ᵥ B *ᵥ u) +
          2 * (s * c_g + t * (gB ⬝ᵥ u)) = 0
        have hlin : t * c_du + c_g = ε * c_du := by dsimp [t, t₀]; field_simp [hc_du]; ring
        have hclear : s ^ 2 * 0 + 2 * s * t * c_du + t ^ 2 * (u ⬝ᵥ B *ᵥ u) +
            2 * (s * c_g + t * (gB ⬝ᵥ u)) = 2 * s * (t * c_du + c_g) + P t := by
          dsimp [P]; ring
        rw [hclear, hlin]
        dsimp [s]
        field_simp [hε_ne, hc_du]
        ring
      have hvA := hmin_v (s • d + t • u) hvB
      rw [quadForm_linearComb hA s t d u, dotProduct_add, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul] at hvA
      have hF_eq : F ε = (2 * ε * c_du) ^ 2 *
          ((s ^ 2 * (d ⬝ᵥ A *ᵥ d) + 2 * s * t * (d ⬝ᵥ A *ᵥ u) + t ^ 2 * (u ⬝ᵥ A *ᵥ u)) +
            2 * (s * (gA ⬝ᵥ d) + t * (gA ⬝ᵥ u))) := by
        dsimp [F, s, t]; field_simp [hε_ne, hc_du]; ring
      rw [hF_eq]
      exact mul_nonneg (sq_nonneg _) hvA
    have hF_cont : Continuous F := by dsimp [F, P]; fun_prop
    have hF0 : 0 ≤ F 0 :=
      ge_of_tendsto (hF_cont.continuousAt.tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat) (Filter.Eventually.of_forall hF_nonneg)
    have hF0_val : F 0 = P t₀ ^ 2 * (d ⬝ᵥ A *ᵥ d) := by dsimp [F]; ring
    rw [hF0_val] at hF0
    exact nonneg_of_mul_nonneg_right hF0 (sq_pos_of_ne_zero hPt₀)

private lemma quadForm_nonneg_of_eq_zero_at_min {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {α β : ℝ}
    (hBne : B ≠ 0) {xStar : n → ℝ} (hxStar : inhomogQuad B b β xStar = 0)
    (hmin : ∀ x : n → ℝ, inhomogQuad B b β x = 0 → inhomogQuad A a α xStar ≤ inhomogQuad A a α x)
    (d : n → ℝ) (hdB : d ⬝ᵥ B *ᵥ d = 0) :
    0 ≤ d ⬝ᵥ A *ᵥ d := by
  let gA : n → ℝ := A *ᵥ xStar + a
  let gB : n → ℝ := B *ᵥ xStar + b
  have hexpandA : ∀ v : n → ℝ,
      inhomogQuad A a α (xStar + v) - inhomogQuad A a α xStar =
        v ⬝ᵥ A *ᵥ v + 2 * (gA ⬝ᵥ v) := fun v ↦ by
    have h := inhomogQuad_add_smul hA a α xStar v 1
    simp only [one_smul, one_pow, mul_one] at h
    rw [h]
    have hcomm : v ⬝ᵥ A *ᵥ xStar + a ⬝ᵥ v = gA ⬝ᵥ v := by
      simp only [gA, add_dotProduct, dotProduct_comm v (A *ᵥ xStar), dotProduct_comm a v]
    rw [hcomm]; ring
  have hexpandB : ∀ v : n → ℝ,
      inhomogQuad B b β (xStar + v) = v ⬝ᵥ B *ᵥ v + 2 * (gB ⬝ᵥ v) := fun v ↦ by
    have h := inhomogQuad_add_smul hB b β xStar v 1
    simp only [one_smul, one_pow, mul_one, hxStar, add_zero] at h
    rw [h]
    have hcomm : v ⬝ᵥ B *ᵥ xStar + b ⬝ᵥ v = gB ⬝ᵥ v := by
      simp only [gB, add_dotProduct, dotProduct_comm v (B *ᵥ xStar), dotProduct_comm b v]
    rw [hcomm]
  have hmin_v : ∀ v : n → ℝ, v ⬝ᵥ B *ᵥ v + 2 * (gB ⬝ᵥ v) = 0 →
      0 ≤ v ⬝ᵥ A *ᵥ v + 2 * (gA ⬝ᵥ v) := fun v hv ↦ by
    rw [← hexpandB v] at hv; rw [← hexpandA v]; linarith [hmin (xStar + v) hv]
  by_cases hgBd : gB ⬝ᵥ d = 0
  · refine nonneg_of_forall_nonneg_quad (a₁ := 2 * (gA ⬝ᵥ d)) (a₀ := 0) fun s ↦ ?_
    have hvA := hmin_v (s • d) (by
      simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hdB, hgBd,
        mul_zero, add_zero])
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hvA
    linarith
  · by_cases hBd0 : B *ᵥ d = 0
    · exact quadForm_nonneg_of_eq_zero_at_min_mulVec_zero hA hB hBne hmin_v hdB hgBd hBd0
    · exact quadForm_nonneg_of_eq_zero_at_min_mulVec_ne_zero hA hB hmin_v hdB hBd0

/-- **Moré's Theorem (1993, Theorem 3.2) — Equality-Constrained Generalized Trust-Region Problem**:
for symmetric matrices `A` and `B` with `B ≠ 0` and two-sided strict feasibility
`∃ x₀, inhomogQuad B b β x₀ < 0` and `∃ x₁, 0 < inhomogQuad B b β x₁`, a vector `xStar` is a
global minimizer of `inhomogQuad A a α` on `{x | inhomogQuad B b β x = 0}` if and only if
`inhomogQuad B b β xStar = 0` and there exists `lam : ℝ` satisfying the stationarity equation
`(A + lam • B) *ᵥ xStar + (a + lam • b) = 0` and the second-order condition
`(A + lam • B).PosSemidef`. -/
theorem isGlobalMin_inhomogQuad_eq_zero_iff {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {a b : n → ℝ} {α β : ℝ}
    (hBne : B ≠ 0) (hlt : ∃ x₀ : n → ℝ, inhomogQuad B b β x₀ < 0)
    (hgt : ∃ x₁ : n → ℝ, 0 < inhomogQuad B b β x₁) (xStar : n → ℝ) :
    (inhomogQuad B b β xStar = 0 ∧
      ∀ x : n → ℝ, inhomogQuad B b β x = 0 → inhomogQuad A a α xStar ≤ inhomogQuad A a α x) ↔
      inhomogQuad B b β xStar = 0 ∧
        ∃ lam : ℝ, (A + lam • B) *ᵥ xStar + (a + lam • b) = 0 ∧ (A + lam • B).PosSemidef := by
  refine and_congr_right fun hxStar ↦ ⟨fun hmin ↦ ?_, fun ⟨lam, hstat, hPSD⟩ x hx ↦ ?_⟩
  · let gA : n → ℝ := A *ᵥ xStar + a
    let gB : n → ℝ := B *ᵥ xStar + b
    let MA : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := homogQuadMatrix A gA 0
    let MB : Matrix (n ⊕ Unit) (n ⊕ Unit) ℝ := homogQuadMatrix B gB 0
    have hMA : MA.IsSymm := hA.homogQuadMatrix gA 0
    have hMB : MB.IsSymm := hB.homogQuadMatrix gB 0
    let T : Set (ℝ × ℝ) := Set.range fun z : n ⊕ Unit → ℝ ↦ (z ⬝ᵥ MA *ᵥ z, z ⬝ᵥ MB *ᵥ z)
    have hadd : ∀ p ∈ T, ∀ q ∈ T, p + q ∈ T := by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩
      obtain ⟨z, hzA, hzB⟩ := add_mem_range_quadFormPair hMA hMB z₁ z₂
      exact ⟨z, Prod.ext hzA hzB⟩
    have hsmul : ∀ r : ℝ, 0 < r → ∀ p ∈ T, r • p ∈ T := by
      rintro r hr _ ⟨z, rfl⟩
      refine ⟨Real.sqrt r • z, Prod.ext ?_ ?_⟩
      · simpa only [Prod.smul_fst, smul_eq_mul] using sqrt_smul_dotProduct_mulVec MA hr.le z
      · simpa only [Prod.smul_snd, smul_eq_mul] using sqrt_smul_dotProduct_mulVec MB hr.le z
    have hMA_eval : ∀ (d : n → ℝ) (t : ℝ),
        (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MA *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t) =
          d ⬝ᵥ A *ᵥ d + 2 * t * (gA ⬝ᵥ d) := fun d t ↦ by
      rw [sumElim_dotProduct_homogQuadMatrix_mulVec, zero_mul, add_zero]
    have hMB_eval : ∀ (d : n → ℝ) (t : ℝ),
        (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MB *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t) =
          d ⬝ᵥ B *ᵥ d + 2 * t * (gB ⬝ᵥ d) := fun d t ↦ by
      rw [sumElim_dotProduct_homogQuadMatrix_mulVec, zero_mul, add_zero]
    have hexpandA : ∀ v : n → ℝ,
        inhomogQuad A a α (xStar + v) - inhomogQuad A a α xStar =
          v ⬝ᵥ A *ᵥ v + 2 * (gA ⬝ᵥ v) := fun v ↦ by
      have h := inhomogQuad_add_smul hA a α xStar v 1
      simp only [one_smul, one_pow, mul_one] at h
      have hcomm : v ⬝ᵥ A *ᵥ xStar + a ⬝ᵥ v = gA ⬝ᵥ v := by
        simp only [gA, add_dotProduct, dotProduct_comm v (A *ᵥ xStar), dotProduct_comm a v]
      rw [h, hcomm]; ring
    have hexpandB : ∀ v : n → ℝ,
        inhomogQuad B b β (xStar + v) = v ⬝ᵥ B *ᵥ v + 2 * (gB ⬝ᵥ v) := fun v ↦ by
      have h := inhomogQuad_add_smul hB b β xStar v 1
      simp only [one_smul, one_pow, mul_one, hxStar, add_zero] at h
      have hcomm : v ⬝ᵥ B *ᵥ xStar + b ⬝ᵥ v = gB ⬝ᵥ v := by
        simp only [gB, add_dotProduct, dotProduct_comm v (B *ᵥ xStar), dotProduct_comm b v]
      rw [h, hcomm]
    obtain ⟨x₀, hx₀⟩ := hlt
    have hneg : ∃ p ∈ T, p.2 < 0 := by
      refine ⟨_, ⟨(x₀ - xStar) ⊕ᵥ fun _ : Unit ↦ 1, rfl⟩, ?_⟩
      change ((x₀ - xStar) ⊕ᵥ fun _ : Unit ↦ 1) ⬝ᵥ MB *ᵥ ((x₀ - xStar) ⊕ᵥ fun _ : Unit ↦ 1) < 0
      rw [hMB_eval, mul_one, ← hexpandB, add_sub_cancel]; exact hx₀
    obtain ⟨x₁, hx₁⟩ := hgt
    have hpos : ∃ q ∈ T, 0 < q.2 := by
      refine ⟨_, ⟨(x₁ - xStar) ⊕ᵥ fun _ : Unit ↦ 1, rfl⟩, ?_⟩
      change 0 < ((x₁ - xStar) ⊕ᵥ fun _ : Unit ↦ 1) ⬝ᵥ MB *ᵥ ((x₁ - xStar) ⊕ᵥ fun _ : Unit ↦ 1)
      rw [hMB_eval, mul_one, ← hexpandB, add_sub_cancel]; exact hx₁
    have hzero : ∀ p ∈ T, p.2 = 0 → 0 ≤ p.1 := by
      rintro _ ⟨z, rfl⟩ hzB
      let d : n → ℝ := z ∘ Sum.inl
      let t : ℝ := z (Sum.inr ())
      have hz_eq : z = d ⊕ᵥ fun _ : Unit ↦ t := by ext (i | ⟨⟩) <;> rfl
      rw [hz_eq] at hzB ⊢
      change (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MB *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t) = 0 at hzB
      change 0 ≤ (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MA *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t)
      by_cases ht : t = 0
      · rw [ht, hMB_eval, mul_zero, zero_mul, add_zero] at hzB
        rw [ht, hMA_eval, mul_zero, zero_mul, add_zero]
        exact quadForm_nonneg_of_eq_zero_at_min hA hB hBne hxStar hmin d hzB
      · have htsq : 0 < t ^ 2 := sq_pos_of_ne_zero ht
        have hBscaled : (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MB *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t) =
            t ^ 2 * inhomogQuad B b β (xStar + t⁻¹ • d) := by
          rw [hMB_eval, hexpandB]
          simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          field_simp [ht]
        have hAscaled : (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MA *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t) =
            t ^ 2 * (inhomogQuad A a α (xStar + t⁻¹ • d) - inhomogQuad A a α xStar) := by
          rw [hMA_eval, hexpandA]
          simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          field_simp [ht]
        rw [hBscaled] at hzB
        rw [hAscaled]
        exact mul_nonneg htsq.le
          (sub_nonneg.mpr (hmin _ ((mul_eq_zero.mp hzB).resolve_left htsq.ne')))
    obtain ⟨lam, hlam⟩ := exists_multiplier_of_cone_eq_zero hadd hsmul hneg hpos hzero
    have hcomb : ∀ (d : n → ℝ) (t : ℝ),
        0 ≤ d ⬝ᵥ (A + lam • B) *ᵥ d + 2 * t * (((A + lam • B) *ᵥ xStar + (a + lam • b)) ⬝ᵥ d) :=
      fun d t ↦ by
        have h := hlam _ ⟨d ⊕ᵥ fun _ : Unit ↦ t, rfl⟩
        change 0 ≤ (d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MA *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t) +
          lam * ((d ⊕ᵥ fun _ : Unit ↦ t) ⬝ᵥ MB *ᵥ (d ⊕ᵥ fun _ : Unit ↦ t)) at h
        rw [hMA_eval, hMB_eval] at h
        have h1 : d ⬝ᵥ (A + lam • B) *ᵥ d = d ⬝ᵥ A *ᵥ d + lam * (d ⬝ᵥ B *ᵥ d) := by
          simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
        have h2 : ((A + lam • B) *ᵥ xStar + (a + lam • b)) ⬝ᵥ d = gA ⬝ᵥ d + lam * (gB ⬝ᵥ d) := by
          simp only [gA, gB, add_mulVec, smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul]
          ring
        rw [h1, h2]; linarith
    have hPSD : (A + lam • B).PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hA.add (hB.smul lam))) fun d ↦ by
      simpa only [star_trivial, mul_zero, zero_mul, add_zero] using hcomb d 0
    let v : n → ℝ := (A + lam • B) *ᵥ xStar + (a + lam • b)
    have hv0 : v = 0 := by
      by_contra hv_ne
      obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := by by_contra! hall; exact hv_ne (funext hall)
      have hvv_pos : 0 < v ⬝ᵥ v :=
        Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      let Q : ℝ := v ⬝ᵥ (A + lam • B) *ᵥ v
      have hQ_nonneg : 0 ≤ Q := by simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg v
      let R : ℝ := v ⬝ᵥ v
      let s : ℝ := -R / (Q + 1)
      have htest := hcomb (s • v) 1
      have htest_eq : (s • v) ⬝ᵥ (A + lam • B) *ᵥ (s • v) + 2 * 1 * (v ⬝ᵥ (s • v)) =
          s ^ 2 * Q + 2 * s * R := by
        simp only [Q, R, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
      have hneg_val : s ^ 2 * Q + 2 * s * R = -(R ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
        dsimp [s]; field_simp [show Q + 1 ≠ 0 by linarith]; ring
      rw [htest_eq, hneg_val] at htest
      have hlt0 : -(R ^ 2 * (Q + 2)) / (Q + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by have hR2 := sq_pos_of_pos hvv_pos; nlinarith) (by positivity)
      linarith
    exact ⟨lam, hv0, hPSD⟩
  · let L := inhomogQuad (A + lam • B) (a + lam • b) (α + lam * β)
    have hLx : L x - L xStar = (x - xStar) ⬝ᵥ (A + lam • B) *ᵥ (x - xStar) := by
      dsimp [L]
      have hexp := inhomogQuad_add_smul (hA.add (hB.smul lam)) (a + lam • b) (α + lam * β)
        xStar (x - xStar) 1
      simp only [one_smul, add_sub_cancel, one_pow, mul_one] at hexp
      have hlin : (x - xStar) ⬝ᵥ (A + lam • B) *ᵥ xStar + (a + lam • b) ⬝ᵥ (x - xStar) = 0 := by
        rw [dotProduct_comm (x - xStar), ← add_dotProduct, hstat, zero_dotProduct]
      rw [hexp, hlin, mul_zero, add_zero]; ring
    have hL_diff : 0 ≤ L x - L xStar := by
      rw [hLx]; simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (x - xStar)
    have hLx_eq : L x = inhomogQuad A a α x := by
      dsimp [L]; rw [inhomogQuad_add, inhomogQuad_smul, hx, mul_zero, add_zero]
    have hLxStar_eq : L xStar = inhomogQuad A a α xStar := by
      dsimp [L]; rw [inhomogQuad_add, inhomogQuad_smul, hxStar, mul_zero, add_zero]
    linarith

/-- **Homogeneous single-constraint quadratic global optimality (QQ1, Song--Liu--Xia)**:
for real symmetric matrices `A₀` and `A₁`, a vector `xStar` is a global minimizer of
`x ⬝ᵥ A₀ *ᵥ x` subject to `x ⬝ᵥ A₁ *ᵥ x = 1` if and only if `xStar ⬝ᵥ A₁ *ᵥ xStar = 1` and there
exists `α : ℝ` with `(A₀ + α • A₁) *ᵥ xStar = 0` and `(A₀ + α • A₁).PosSemidef`. -/
theorem isGlobalMin_quadForm_eq_one_iff {n : Type*} [Fintype n] {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (xStar : n → ℝ) :
    (xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧
      ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ↔
      xStar ⬝ᵥ A₁ *ᵥ xStar = 1 ∧
        ∃ α : ℝ, (A₀ + α • A₁) *ᵥ xStar = 0 ∧ (A₀ + α • A₁).PosSemidef := by
  refine and_congr_right fun hxStar ↦ ?_
  have hA₁ne : A₁ ≠ 0 := fun h0 ↦ by simp [h0] at hxStar
  have hlt : ∃ x₀ : n → ℝ, inhomogQuad A₁ 0 (-1) x₀ < 0 := ⟨0, by simp⟩
  have hgt : ∃ x₁ : n → ℝ, 0 < inhomogQuad A₁ 0 (-1) x₁ := by
    refine ⟨(2 : ℝ) • xStar, ?_⟩
    simp only [inhomogQuad_apply, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      hxStar]
    norm_num
  have hmore := isGlobalMin_inhomogQuad_eq_zero_iff hA₀ hA₁ (a := 0) (b := 0) (α := 0) (β := -1)
    hA₁ne hlt hgt xStar
  have hxStar' : inhomogQuad A₁ 0 (-1) xStar = 0 := by simp [inhomogQuad_apply, hxStar]
  have hiff : (∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → xStar ⬝ᵥ A₀ *ᵥ xStar ≤ x ⬝ᵥ A₀ *ᵥ x) ↔
      (inhomogQuad A₁ 0 (-1) xStar = 0 ∧
        ∀ x : n → ℝ, inhomogQuad A₁ 0 (-1) x = 0 →
          inhomogQuad A₀ 0 0 xStar ≤ inhomogQuad A₀ 0 0 x) := by
    have hB_eq : ∀ x : n → ℝ, inhomogQuad A₁ 0 (-1) x = 0 ↔ x ⬝ᵥ A₁ *ᵥ x = 1 := fun x ↦ by
      simp only [inhomogQuad_apply, zero_dotProduct, mul_zero, add_zero]
      constructor <;> intro h <;> linarith
    have hA_eq : ∀ x : n → ℝ, inhomogQuad A₀ 0 0 x = x ⬝ᵥ A₀ *ᵥ x := fun x ↦ inhomogQuad_homog A₀ x
    simp only [hB_eq, hA_eq, hxStar, true_and]
  rw [hiff, hmore, and_iff_right hxStar']
  simp

end MoreTheorem

/-! ### Simultaneous Congruence Diagonalization of a Definite Pencil -/

section DefinitePencil

/-- **Simultaneous congruence diagonalization of a definite real symmetric pencil**: if real
symmetric matrices `A₁` and `A₂` admit a positive-definite linear combination
`μ₁ • A₁ + μ₂ • A₂`, then there exist an invertible matrix `P` and vectors `d₁ d₂ : n → ℝ` such
that `Pᵀ * A₁ * P = diagonal d₁` and `Pᵀ * A₂ * P = diagonal d₂`. -/
theorem exists_simultaneous_congruence_diag_of_pencil_posDef {n : Type*} [Fintype n]
    [DecidableEq n] {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) :
    ∃ (P : Matrix n n ℝ) (d₁ d₂ : n → ℝ),
      IsUnit P ∧ Pᵀ * A₁ * P = diagonal d₁ ∧ Pᵀ * A₂ * P = diagonal d₂ := by
  obtain ⟨μ₁, μ₂, hS⟩ := hPD
  by_cases hμ₂ : μ₂ = 0
  · by_cases hμ₁ : μ₁ = 0
    · have hEmpty : IsEmpty n := by
        by_contra hne
        obtain ⟨i⟩ := not_isEmpty_iff.mp hne
        have h0 : (0 : Matrix n n ℝ).PosDef := by simpa [hμ₁, hμ₂] using hS
        have hpos := h0.dotProduct_mulVec_pos (x := Pi.single i (1 : ℝ))
          fun h ↦ by have hi := congr_fun h i; simp at hi
        simp at hpos
      refine ⟨1, 0, 0, isUnit_one, ?_, ?_⟩ <;> ext i <;> exact isEmptyElim i
    · obtain ⟨P, d₂, hP, hPSP, hPA₂P⟩ := hS.exists_simultaneous_congruence_diag hA₂
      refine ⟨P, fun _ ↦ μ₁⁻¹, d₂, hP, ?_, hPA₂P⟩
      have hA₁_eq : A₁ = μ₁⁻¹ • (μ₁ • A₁ + μ₂ • A₂) := by
        rw [hμ₂, zero_smul, add_zero, smul_smul, inv_mul_cancel₀ hμ₁, one_smul]
      rw [hA₁_eq, Matrix.mul_smul, Matrix.smul_mul, hPSP, Matrix.smul_one_eq_diagonal]
  · obtain ⟨P, d₁, hP, hPSP, hPA₁P⟩ := hS.exists_simultaneous_congruence_diag hA₁
    refine ⟨P, d₁, fun i ↦ μ₂⁻¹ * (1 - μ₁ * d₁ i), hP, hPA₁P, ?_⟩
    have hA₂_eq : A₂ = μ₂⁻¹ • ((μ₁ • A₁ + μ₂ • A₂) - μ₁ • A₁) := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hμ₂, one_smul]
    rw [hA₂_eq, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, hPSP, hPA₁P]
    ext i j
    by_cases hij : i = j <;> simp [hij]

end DefinitePencil

/-! ### Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

/-- Nontrivial `Fin 2` witness for `Matrix.span_quadForm_eq_zero_eq_top`: for the indefinite
diagonal matrix `C = diagonal ![1, -1]`, the null cone `{v | v ⬝ᵥ C *ᵥ v = 0}` spans `ℝ²`. -/
theorem exists_span_quadForm_eq_zero_witness_fin_two :
    ∃ C : Matrix (Fin 2) (Fin 2) ℝ,
      C.IsSymm ∧ (∃ x : Fin 2 → ℝ, 0 < x ⬝ᵥ C *ᵥ x) ∧
        (∃ y : Fin 2 → ℝ, y ⬝ᵥ C *ᵥ y < 0) ∧
        Submodule.span ℝ {v : Fin 2 → ℝ | v ⬝ᵥ C *ᵥ v = 0} = ⊤ := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  have hC : C.IsSymm := isSymm_diagonal _
  have hpos : ∃ x : Fin 2 → ℝ, 0 < x ⬝ᵥ C *ᵥ x :=
    ⟨![1, 0], by simp [C, dotProduct, mulVec_diagonal, Fin.sum_univ_two]⟩
  have hneg : ∃ y : Fin 2 → ℝ, y ⬝ᵥ C *ᵥ y < 0 :=
    ⟨![0, 1], by simp [C, dotProduct, mulVec_diagonal, Fin.sum_univ_two]⟩
  exact ⟨C, hC, hpos, hneg, span_quadForm_eq_zero_eq_top hC hpos hneg⟩

/-- Nontrivial `Fin 2` witness for `Matrix.finsler_iff` together with a sharpness witness showing
that weakening `0 < x ⬝ᵥ A *ᵥ x` to `0 ≤ x ⬝ᵥ A *ᵥ x` fails to guarantee
`∃ μ, (A + μ • B).PosSemidef`: for `A₀ = diagonal ![1, -1]`, `B₀ = diagonal ![0, 1]`,
`(A₀ + 2 • B₀).PosDef`; whereas for `A₁ = Matrix.of fun i j ↦ if i = j then 0 else 1` (`2 x₀ x₁`)
and `B₁ = diagonal ![1, 0]` (`x₀²`), `x ⬝ᵥ B₁ *ᵥ x = 0 → 0 ≤ x ⬝ᵥ A₁ *ᵥ x` holds for all `x`, yet
`A₁ + μ • B₁` is indefinite for every `μ : ℝ`. -/
theorem exists_finsler_witness_and_nonstrict_sharpness_fin_two :
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x) ∧
      ∃ μ : ℝ, (A + μ • B).PosDef) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A.IsSymm ∧ B.IsSymm ∧
      (∀ x : Fin 2 → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 ≤ x ⬝ᵥ A *ᵥ x) ∧
      ¬ ∃ μ : ℝ, (A + μ • B).PosSemidef) := by
  refine ⟨?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
    have hA : A.IsSymm := isSymm_diagonal _
    have hB : B.IsSymm := isSymm_diagonal _
    have himp : ∀ x : Fin 2 → ℝ, x ≠ 0 → x ⬝ᵥ B *ᵥ x = 0 → 0 < x ⬝ᵥ A *ᵥ x :=
      fun x hx hBx ↦ by
        simp only [A, B, dotProduct, mulVec_diagonal, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, mul_zero, zero_add,
          one_mul] at hBx ⊢
        have hx1 : x 1 = 0 := mul_self_eq_zero.mp hBx
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        simp only [hx1, mul_zero, add_zero]
        exact mul_self_pos.mpr hx0
    exact ⟨A, B, hA, hB, himp, (finsler_iff hA hB).mp himp⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 0 else 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
    have hA : A.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A]
    have hB : B.IsSymm := isSymm_diagonal _
    have hQuadA : ∀ x : Fin 2 → ℝ, x ⬝ᵥ A *ᵥ x = 2 * x 0 * x 1 := fun x ↦ by
      simp [A, dotProduct, mulVec, Fin.sum_univ_two]; ring
    have hQuadB : ∀ x : Fin 2 → ℝ, x ⬝ᵥ B *ᵥ x = x 0 ^ 2 := fun x ↦ by
      simp [B, dotProduct, mulVec_diagonal, Fin.sum_univ_two, sq]
    refine ⟨A, B, hA, hB, fun x _ hBx ↦ ?_, ?_⟩
    · rw [hQuadB] at hBx
      rw [hQuadA, sq_eq_zero_iff.mp hBx]
      norm_num
    · rintro ⟨μ, hPSD⟩
      let x : Fin 2 → ℝ := ![1, -(μ + 1) / 2]
      have hx_nonneg : 0 ≤ x ⬝ᵥ (A + μ • B) *ᵥ x := by
        simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg x
      simp only [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
        hQuadA, hQuadB, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        at hx_nonneg
      linarith

/-- Nontrivial `Fin 2` witness for `Matrix.isGlobalMin_inhomogQuad_eq_zero_iff` together with
sharpness witnesses showing necessity of both `B ≠ 0` and two-sided strict feasibility:
1. On the unit circle `x₀² + x₁² - 1 = 0`, `xStar = ![1, 0]` globally minimizes `x₀² + 2 x₁²` with
   multiplier `lam = -1`.
2. When `B = 0` (`x₀ = 0`), `xStar = 0` minimizes `-x₀² + x₁²` even though `-x₀² + x₁²` is
   indefinite for all multipliers.
3. When strict negativity `∃ x₀, inhomogQuad B b β x₀ < 0` fails (`x₀² + x₁² = 0`), `xStar = 0`
   minimizes `-(x₀² + x₁²) + x₀`, yet stationarity `(A + lam • B) *ᵥ 0 + a = 0` fails for all
   multipliers. -/
theorem exists_isGlobalMin_inhomogQuad_witness_and_sharpness_fin_two :
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (α β : ℝ) (xStar : Fin 2 → ℝ),
      A.IsSymm ∧ B.IsSymm ∧ B ≠ 0 ∧
      (∃ x₀ : Fin 2 → ℝ, inhomogQuad B b β x₀ < 0) ∧
      (∃ x₁ : Fin 2 → ℝ, 0 < inhomogQuad B b β x₁) ∧
      inhomogQuad B b β xStar = 0 ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b β x = 0 →
        inhomogQuad A a α xStar ≤ inhomogQuad A a α x) ∧
      ∃ lam : ℝ, (A + lam • B) *ᵥ xStar + (a + lam • b) = 0 ∧ (A + lam • B).PosSemidef) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (α β : ℝ) (xStar : Fin 2 → ℝ),
      A.IsSymm ∧ B.IsSymm ∧ B = 0 ∧
      (∃ x₀ : Fin 2 → ℝ, inhomogQuad B b β x₀ < 0) ∧
      (∃ x₁ : Fin 2 → ℝ, 0 < inhomogQuad B b β x₁) ∧
      inhomogQuad B b β xStar = 0 ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b β x = 0 →
        inhomogQuad A a α xStar ≤ inhomogQuad A a α x) ∧
      ¬ ∃ lam : ℝ, (A + lam • B) *ᵥ xStar + (a + lam • b) = 0 ∧ (A + lam • B).PosSemidef) ∧
    (∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 2 → ℝ) (α β : ℝ) (xStar : Fin 2 → ℝ),
      A.IsSymm ∧ B.IsSymm ∧ B ≠ 0 ∧
      (¬ ∃ x₀ : Fin 2 → ℝ, inhomogQuad B b β x₀ < 0) ∧
      inhomogQuad B b β xStar = 0 ∧
      (∀ x : Fin 2 → ℝ, inhomogQuad B b β x = 0 →
        inhomogQuad A a α xStar ≤ inhomogQuad A a α x) ∧
      ¬ ∃ lam : ℝ, (A + lam • B) *ᵥ xStar + (a + lam • b) = 0 ∧ (A + lam • B).PosSemidef) := by
  refine ⟨?_, ?_, ?_⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let xStar : Fin 2 → ℝ := ![1, 0]
    have hA : A.IsSymm := isSymm_diagonal _
    have hB : B.IsSymm := isSymm_one
    have hBne : B ≠ 0 := one_ne_zero
    have hlt : ∃ x₀ : Fin 2 → ℝ, inhomogQuad B 0 (-1) x₀ < 0 := ⟨0, by simp⟩
    have hgt : ∃ x₁ : Fin 2 → ℝ, 0 < inhomogQuad B 0 (-1) x₁ :=
      ⟨![2, 0], by simp [B, inhomogQuad_apply, dotProduct, Fin.sum_univ_two]; norm_num⟩
    have hxStar : inhomogQuad B 0 (-1) xStar = 0 := by
      simp [B, xStar, inhomogQuad_apply, dotProduct, Fin.sum_univ_two]
    have hmin : ∀ x : Fin 2 → ℝ, inhomogQuad B 0 (-1) x = 0 →
        inhomogQuad A 0 0 xStar ≤ inhomogQuad A 0 0 x := fun x hx ↦ by
      simp only [A, B, xStar, inhomogQuad_apply, one_mulVec, mulVec_diagonal, dotProduct,
        Pi.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero] at hx ⊢
      nlinarith [sq_nonneg (x 1)]
    exact ⟨A, B, 0, 0, 0, -1, xStar, hA, hB, hBne, hlt, hgt, hxStar, hmin,
      ((isGlobalMin_inhomogQuad_eq_zero_iff hA hB hBne hlt hgt xStar).mp ⟨hxStar, hmin⟩).2⟩
  · let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![-1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 0
    let b : Fin 2 → ℝ := ![1 / 2, 0]
    refine ⟨A, B, 0, b, 0, 0, 0, isSymm_diagonal _, isSymm_zero, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨![-1, 0], by simp [B, b, inhomogQuad_apply, dotProduct, Fin.sum_univ_two]⟩
    · exact ⟨![1, 0], by simp [B, b, inhomogQuad_apply, dotProduct, Fin.sum_univ_two]⟩
    · simp
    · intro x hx
      simp only [A, B, b, inhomogQuad_apply, zero_mulVec, mulVec_diagonal, dotProduct,
        Pi.zero_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, zero_mul, add_zero] at hx ⊢
      have hx0 : x 0 = 0 := by linarith
      rw [hx0]
      nlinarith [sq_nonneg (x 1)]
    · rintro ⟨lam, -, hPSD⟩
      have h0 : 0 ≤ ![1, 0] ⬝ᵥ (A + lam • B) *ᵥ ![1, 0] := by
        simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg ![1, 0]
      simp only [A, B, smul_zero, add_zero, dotProduct, mulVec_diagonal, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero,
        add_zero] at h0
      norm_num at h0
  · let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let a : Fin 2 → ℝ := ![1 / 2, 0]
    refine ⟨A, B, a, 0, 0, 0, 0, isSymm_one.neg, isSymm_one, one_ne_zero, ?_, ?_, ?_, ?_⟩
    · rintro ⟨x₀, hx₀⟩
      simp only [B, inhomogQuad_apply, one_mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_two,
        add_zero] at hx₀
      nlinarith [sq_nonneg (x₀ 0), sq_nonneg (x₀ 1)]
    · simp
    · intro x hx
      simp only [B, inhomogQuad_apply, one_mulVec, dotProduct, Pi.zero_apply, Fin.sum_univ_two,
        add_zero] at hx
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx_eq : x = 0 := funext fun i ↦ by fin_cases i <;> assumption
      rw [hx_eq]
    · rintro ⟨lam, hstat, -⟩
      have h0 := congr_fun hstat 0
      simp [a] at h0

/-- Nontrivial `Fin 2` witness for `Matrix.exists_simultaneous_congruence_diag_of_pencil_posDef`
using a coupled indefinite symmetric matrix `A₁` and positive-definite matrix `A₂`. -/
theorem exists_simultaneous_congruence_diag_of_pencil_posDef_witness_fin_two :
    ∃ (A₁ A₂ P : Matrix (Fin 2) (Fin 2) ℝ) (d₁ d₂ : Fin 2 → ℝ),
      A₁.IsSymm ∧ A₂.IsSymm ∧ (∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef) ∧
      IsUnit P ∧ Pᵀ * A₁ * P = diagonal d₁ ∧ Pᵀ * A₂ * P = diagonal d₂ := by
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₂]
  have hA₂_PD : A₂.PosDef := by
    refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA₂) fun x hx ↦ ?_
    simp only [star_trivial, A₂, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Fin.isValue, ↓reduceIte, Fin.reduceEq, one_ne_zero]
    have hsum_pos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
      rcases ne_or_eq (x 0) 0 with h0 | h0
      · positivity
      · have h1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> assumption)
        positivity
    have hcalc : x 0 * (2 * x 0 + 1 * x 1) + x 1 * (1 * x 0 + 2 * x 1) =
        (x 0 + x 1) ^ 2 + (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [hcalc]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have hPD : ∃ μ₁ μ₂ : ℝ, (μ₁ • A₁ + μ₂ • A₂).PosDef :=
    ⟨0, 1, by simpa only [zero_smul, one_smul, zero_add] using hA₂_PD⟩
  obtain ⟨P, d₁, d₂, hP, h1, h2⟩ := exists_simultaneous_congruence_diag_of_pencil_posDef hA₁ hA₂ hPD
  exact ⟨A₁, A₂, P, d₁, d₂, hA₁, hA₂, hPD, hP, h1, h2⟩

end Witnesses

end Matrix

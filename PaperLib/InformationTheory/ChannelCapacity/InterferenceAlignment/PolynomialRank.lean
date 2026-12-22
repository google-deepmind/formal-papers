module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Polynomial Nonvanishing and Interference Alignment Reduced Matrix Rank

This module develops multivariate polynomial specialization nonvanishing, matrix left inverses and
submatrix rank characterizations, Kronecker-product injectivity and multivariate Vandermonde grids,
a row-independent polynomial determinant criterion, and full-rank witnesses for the Gou–Jafar Case 1
and Case 2 reduced interference-alignment matrices.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace InformationTheory

open scoped Matrix BigOperators Polynomial

/-! ### 1. Multivariate polynomial specialization nonvanishing -/

/-- A nonzero multivariate polynomial in variables `σ ⊕ τ` over an infinite integral domain
remains nonzero as a polynomial in `σ` after specializing `τ` at a suitable point. -/
theorem exists_mvPolynomial_eval_snd_ne_zero {σ τ R : Type*}
    [CommRing R] [IsDomain R] [Infinite R] {p : MvPolynomial (σ ⊕ τ) R} (hp : p ≠ 0) :
    ∃ y : τ → R,
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (y t))) p ≠ 0 := by
  let q := MvPolynomial.sumAlgEquiv R σ τ p
  have hq : q ≠ 0 :=
    fun h0 ↦ hp ((MvPolynomial.sumAlgEquiv R σ τ).injective (by simpa [q] using h0))
  obtain ⟨d, hd⟩ : ∃ d : σ →₀ ℕ, q.coeff d ≠ 0 := by
    by_contra hall; push Not at hall; exact hq (MvPolynomial.ext _ _ fun d ↦ by simp [hall d])
  obtain ⟨y, hy⟩ := MvPolynomial.exists_eval_ne_zero hd
  refine ⟨y, fun h0 ↦ hy ?_⟩
  have hmap : MvPolynomial.map (MvPolynomial.eval y) q =
      MvPolynomial.eval₂ MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (y t))) p := by
    have h1 : ((MvPolynomial.map (MvPolynomial.eval y)).comp
        (MvPolynomial.sumAlgEquiv R σ τ).toRingHom :
          MvPolynomial (σ ⊕ τ) R →+* MvPolynomial σ R) =
        MvPolynomial.eval₂Hom MvPolynomial.C
          (Sum.elim MvPolynomial.X (fun t ↦ MvPolynomial.C (y t))) := by
      apply MvPolynomial.ringHom_ext (fun r ↦ by simp [MvPolynomial.sumAlgEquiv_C_inl])
      rintro (s | t) <;> simp [MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
    exact RingHom.congr_fun h1 p
  rw [← hmap] at h0
  have hc : (MvPolynomial.map (MvPolynomial.eval y) q).coeff d = 0 := by simp [h0]
  rwa [MvPolynomial.coeff_map] at hc

/-! ### 2. Matrix rank, left inverses, Kronecker products, and Vandermonde grids -/

/-- An injective matrix over a field admits a left inverse matrix. -/
theorem exists_leftInverse_of_mulVec_injective {m n K : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Field K]
    {A : Matrix m n K} (hA : Function.Injective A.mulVec) :
    ∃ L : Matrix n m K, L * A = 1 := by
  classical
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective A.mulVecLin
    (LinearMap.ker_eq_bot.mpr hA)
  refine ⟨LinearMap.toMatrix' g, Matrix.mulVec_injective ?_⟩
  funext x
  have hgx : g (A *ᵥ x) = x := LinearMap.congr_fun hg x
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix', hgx,
    Matrix.one_mulVec]

/-- A matrix over a field has injective `mulVec` if and only if some square row submatrix
has nonzero determinant. -/
theorem mulVec_injective_iff_exists_submatrix_det_ne_zero {m n K : Type*}
    [Fintype n] [DecidableEq n] [Field K] (A : Matrix m n K) :
    Function.Injective A.mulVec ↔ ∃ ι : n → m, (A.submatrix ι id).det ≠ 0 := by
  classical
  constructor
  · intro hA
    have hspan : Submodule.span K (Set.range (fun i : m ↦ A i)) = ⊤ := by
      by_contra hne
      obtain ⟨φ, hφ0, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
      let v : n → K := fun j ↦ φ (Pi.single j 1)
      have hv0 : A *ᵥ v = 0 := by
        ext i
        have hAi : A i = ∑ j : n, A i j • Pi.single j (1 : K) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        have hz : φ (A i) = 0 := hφ_ker (Submodule.subset_span ⟨i, rfl⟩)
        rw [hAi, map_sum] at hz
        simpa [v, Matrix.mulVec, dotProduct, map_smul, smul_eq_mul] using hz
      have hv : v = 0 := hA (by simpa using hv0)
      apply hφ0; apply LinearMap.ext; intro x
      have hx : x = ∑ j : n, x j • Pi.single j (1 : K) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hx, map_sum]
      simp [map_smul, show ∀ j, φ (Pi.single j 1) = 0 from fun j ↦ congr_fun hv j]
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ :=
      exists_linearIndependent K (Set.range (fun i : m ↦ A i))
    have : Finite s := hs_li.finite
    let : Fintype s := Fintype.ofFinite s
    let b : Module.Basis s K (n → K) := Module.Basis.mk hs_li (show ⊤ ≤ _ by simp [hs_span, hspan])
    have hcard : Fintype.card n = Fintype.card s := by
      rw [← Module.finrank_pi K, Module.finrank_eq_card_basis b]
    let e : n ≃ s := Fintype.equivOfCardEq hcard
    choose ι hι using fun j : n ↦ hs_sub (e j).property
    refine ⟨ι, fun hdet ↦ ?_⟩
    have hli : LinearIndependent K (fun j : n ↦ A (ι j)) := by
      convert hs_li.comp e e.injective using 1; ext j k; exact congr_fun (hι j) k
    have hinjT : Function.Injective (A.submatrix ι id)ᵀ.mulVec := fun u v huv ↦ by
      have hsub : (A.submatrix ι id)ᵀ *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
      have hcomb : ∑ j : n, (u j - v j) • A (ι j) = 0 := by
        ext k; simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          mul_comm] using congr_fun hsub k
      ext j; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hcomb j)
    obtain ⟨M, hM⟩ := exists_leftInverse_of_mulVec_injective hinjT
    have h1 : M.det * (A.submatrix ι id)ᵀ.det = 1 := by rw [← Matrix.det_mul, hM, Matrix.det_one]
    rw [Matrix.det_transpose, hdet, mul_zero] at h1; exact zero_ne_one h1
  · rintro ⟨ι, hdet⟩ v₁ v₂ hv
    have hsub : (A.submatrix ι id) *ᵥ v₁ = (A.submatrix ι id) *ᵥ v₂ := by
      ext j; simpa [Matrix.mulVec, dotProduct] using congr_fun hv (ι j)
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)] using
      congr_arg ((A.submatrix ι id)⁻¹ *ᵥ ·) hsub

/-- The Kronecker product of two matrices with injective `mulVec` over a commutative ring
has injective `mulVec`. -/
theorem kronecker_mulVec_injective {m₁ n₁ m₂ n₂ R : Type*} [Fintype n₁] [Fintype n₂]
    [CommRing R] {A : Matrix m₁ n₁ R} {B : Matrix m₂ n₂ R}
    (hA : Function.Injective A.mulVec) (hB : Function.Injective B.mulVec) :
    Function.Injective (Matrix.kroneckerMap (· * ·) A B).mulVec := by
  intro v₁ v₂ hv
  let v : n₁ × n₂ → R := v₁ - v₂
  have hv0 : (Matrix.kroneckerMap (· * ·) A B) *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  let w : m₂ → n₁ → R := fun i₂ j₁ ↦ ∑ j₂ : n₂, B i₂ j₂ * v (j₁, j₂)
  have hw0 : ∀ i₂, w i₂ = 0 := fun i₂ ↦ hA <| by
    rw [Matrix.mulVec_zero]; ext i₁
    simpa [w, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc] using
      congr_fun hv0 (i₁, i₂)
  refine sub_eq_zero.mp ?_; ext ⟨j₁, j₂⟩
  have hB0 : B *ᵥ (fun k₂ ↦ v (j₁, k₂)) = B *ᵥ 0 := by
    rw [Matrix.mulVec_zero]; ext i₂; exact congr_fun (hw0 i₂) j₁
  exact congr_fun (hB hB0) j₂

/-- The multivariate monomial evaluation matrix on the integer grid `{0, 1, ..., n}^ι`. -/
def monomialGridMatrix (ι : Type*) [Fintype ι] (n : ℕ) :
    Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) ℂ :=
  Matrix.of fun q k ↦ ∏ e : ι, ((q e).val : ℂ) ^ (k e).val

/-- Entry formula for `monomialGridMatrix`. -/
@[simp]
theorem monomialGridMatrix_apply (ι : Type*) [Fintype ι] (n : ℕ) (q k : ι → Fin (n + 1)) :
    monomialGridMatrix ι n q k = ∏ e : ι, ((q e).val : ℂ) ^ (k e).val := by
  rfl

private theorem monomialGridMatrix_mulVec_injective_fin :
    ∀ (d n : ℕ), Function.Injective (monomialGridMatrix (Fin d) n).mulVec
  | 0, n => fun v₁ v₂ hv ↦ by
      ext q
      have hsum : ∀ v : (Fin 0 → Fin (n + 1)) → ℂ,
          (monomialGridMatrix (Fin 0) n *ᵥ v) q = v q := fun v ↦ by
        simp only [monomialGridMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
          Finset.univ_eq_empty, Finset.prod_empty, one_mul, Finset.univ_unique,
          Finset.sum_singleton]
        exact congr_arg v (Subsingleton.elim _ _)
      have h1 := congr_fun hv q; rwa [hsum, hsum] at h1
  | d + 1, n => fun v₁ v₂ hv ↦ by
      let e : (Fin (d + 1) → Fin (n + 1)) ≃ Fin (n + 1) × (Fin d → Fin (n + 1)) :=
        { toFun := fun f ↦ (f 0, Fin.tail f), invFun := fun p ↦ Fin.cons p.1 p.2
          left_inv := Fin.cons_self_tail, right_inv := fun ⟨_, _⟩ ↦ by simp [Fin.tail_cons] }
      let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.vandermonde fun i ↦ (i.val : ℂ)
      have hV_inj : Function.Injective V.mulVec := by
        rw [mulVec_injective_iff_exists_submatrix_det_ne_zero]; refine ⟨id, ?_⟩
        rw [Matrix.submatrix_id_id, Matrix.det_vandermonde_ne_zero_iff]
        intro i j hij; exact Fin.ext (Nat.cast_injective hij)
      have hK_inj := kronecker_mulVec_injective hV_inj (monomialGridMatrix_mulVec_injective_fin d n)
      have hmul : ∀ (v : (Fin (d + 1) → Fin (n + 1)) → ℂ)
          (p : Fin (n + 1) × (Fin d → Fin (n + 1))),
          (Matrix.kroneckerMap (· * ·) V (monomialGridMatrix (Fin d) n) *ᵥ (v ∘ e.symm)) p =
          (monomialGridMatrix (Fin (d + 1)) n *ᵥ v) (e.symm p) := fun v ⟨q₀, q'⟩ ↦ by
        simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Function.comp_apply]
        rw [← e.symm.sum_comp]; refine Finset.sum_congr rfl fun ⟨k₀, k'⟩ _ ↦ ?_
        congr 1; simp [V, monomialGridMatrix, Matrix.vandermonde, e, Fin.prod_univ_succ]
      have hre : Matrix.kroneckerMap (· * ·) V (monomialGridMatrix (Fin d) n) *ᵥ (v₁ ∘ e.symm) =
          Matrix.kroneckerMap (· * ·) V (monomialGridMatrix (Fin d) n) *ᵥ (v₂ ∘ e.symm) := by
        ext p; rw [hmul v₁ p, hmul v₂ p]; exact congr_fun hv (e.symm p)
      ext q; simpa using congr_fun (hK_inj hre) (e q)

/-- The multivariate monomial grid matrix on `{0, 1, ..., n}^ι` has injective `mulVec`. -/
theorem monomialGridMatrix_mulVec_injective (ι : Type*) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Function.Injective (monomialGridMatrix ι n).mulVec := by
  let e := Fintype.equivFin ι
  let ePi := Equiv.piCongrLeft' (fun _ ↦ Fin (n + 1)) e
  intro v₁ v₂ hv
  have hmul : ∀ (v : (ι → Fin (n + 1)) → ℂ) q,
      (monomialGridMatrix (Fin (Fintype.card ι)) n *ᵥ (v ∘ ePi.symm)) q =
      (monomialGridMatrix ι n *ᵥ v) (ePi.symm q) := fun v q ↦ by
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply]
    rw [← ePi.symm.sum_comp]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; simp only [monomialGridMatrix, Matrix.of_apply]; rw [← e.prod_comp]; simp [ePi]
  have hre : monomialGridMatrix (Fin (Fintype.card ι)) n *ᵥ (v₁ ∘ ePi.symm) =
      monomialGridMatrix (Fin (Fintype.card ι)) n *ᵥ (v₂ ∘ ePi.symm) := by
    ext q; rw [hmul v₁ q, hmul v₂ q]; exact congr_fun hv (ePi.symm q)
  ext q; simpa using congr_fun (monomialGridMatrix_mulVec_injective_fin (Fintype.card ι) n hre)
    (ePi q)

/-! ### 3. Row-independent determinant criterion -/

/-- If each row of an `m × m` matrix consists of polynomials in distinct row-indexed copies of
variables `τ`, with nonzero diagonal entries and `R`-linearly independent nonzero entries in
each row, then the matrix has nonzero determinant. -/
theorem det_independentRow_ne_zero {m : ℕ} {τ R : Type*}
    [CommRing R] [IsDomain R] [Infinite R]
    (f : Fin m → Fin m → MvPolynomial τ R)
    (hdiag : ∀ i, f i i ≠ 0)
    (hlin : ∀ i, LinearIndependent R (fun j : {j : Fin m // f i j ≠ 0} ↦ f i j.val)) :
    (Matrix.of fun i j ↦ MvPolynomial.rename (fun t : τ ↦ (i, t)) (f i j)).det ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      classical
      let A : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin (m + 1) × τ) R) :=
        Matrix.of fun i j ↦ MvPolynomial.rename (fun t : τ ↦ (i, t)) (f i j)
      let f' : Fin m → Fin m → MvPolynomial τ R := fun i j ↦ f i.castSucc j.castSucc
      have hih : (Matrix.of fun i j : Fin m ↦
          MvPolynomial.rename (fun t : τ ↦ (i, t)) (f' i j)).det ≠ 0 :=
        ih f' (fun i ↦ hdiag i.castSucc) fun i ↦
          (hlin i.castSucc).comp (fun j : {j : Fin m // f' i j ≠ 0} ↦ ⟨j.val.castSucc, j.property⟩)
            fun j₁ j₂ h ↦ Subtype.ext (Fin.castSucc_injective m (congr_arg Subtype.val h))
      obtain ⟨a, ha⟩ := MvPolynomial.exists_eval_ne_zero hih
      let C : Fin (m + 1) → Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × τ) R) :=
        fun j ↦ Matrix.of fun i k ↦
          MvPolynomial.rename (fun t : τ ↦ (i, t)) (f i.castSucc (j.succAbove k))
      let φ : MvPolynomial (Fin (m + 1) × τ) R →ₐ[R] MvPolynomial τ R :=
        MvPolynomial.aeval fun p ↦
          Fin.lastCases (MvPolynomial.X p.2) (fun k ↦ MvPolynomial.C (a (k, p.2))) p.1
      have hφ_last : ∀ p : MvPolynomial τ R,
          φ (MvPolynomial.rename (fun t : τ ↦ (Fin.last m, t)) p) = p := fun p ↦ by
        induction p using MvPolynomial.induction_on with
        | C _ => simp [φ] | add _ _ hp hq => simp [map_add, hp, hq]
        | mul_X _ _ hp => simp [φ, map_mul, hp]
      have hφ_cast : ∀ q : MvPolynomial (Fin m × τ) R,
          φ (MvPolynomial.rename (Prod.map Fin.castSucc id) q) =
            MvPolynomial.C (MvPolynomial.eval a q) := fun q ↦ by
        induction q using MvPolynomial.induction_on with
        | C _ => simp [φ] | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
        | mul_X _ p hq => rcases p with ⟨k, t⟩; simp [φ, map_mul, hq]
      intro hdet0
      have hφ0 : φ A.det = 0 := by rw [hdet0, map_zero]
      rw [Matrix.det_succ_row A (Fin.last m), map_sum] at hφ0
      let c : Fin (m + 1) → R := fun j ↦ (-1 : R) ^ (m + j.val) * MvPolynomial.eval a (C j).det
      have hterm : ∀ j : Fin (m + 1),
          φ ((-1) ^ ((Fin.last m : ℕ) + (j : ℕ)) * A (Fin.last m) j *
            (A.submatrix (Fin.last m).succAbove j.succAbove).det) =
          c j • f (Fin.last m) j := fun j ↦ by
        have hsub : A.submatrix (Fin.last m).succAbove j.succAbove =
            (MvPolynomial.rename (Prod.map Fin.castSucc id)).toRingHom.mapMatrix (C j) := by
          ext i k; simp [A, C, Fin.succAbove_last, MvPolynomial.rename_rename, Function.comp_def]
        rw [hsub, ← RingHom.map_det]
        simp only [map_mul, map_pow, map_neg, map_one, Fin.val_last, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe]
        rw [hφ_cast (C j).det]
        have hA_last : φ (A (Fin.last m) j) = f (Fin.last m) j := hφ_last (f (Fin.last m) j)
        rw [hA_last, MvPolynomial.smul_eq_C_mul]
        simp only [c, map_mul, map_pow, map_neg, map_one]; ring
      simp_rw [hterm] at hφ0
      have hsum_sub :
          ∑ j : {j : Fin (m + 1) // f (Fin.last m) j ≠ 0}, c j.val • f (Fin.last m) j.val = 0 := by
        trans ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ f (Fin.last m) j ≠ 0),
            c j • f (Fin.last m) j
        · exact (Finset.sum_subtype _ (p := fun j ↦ f (Fin.last m) j ≠ 0)
            (fun _ ↦ by simp) (fun j ↦ c j • f (Fin.last m) j)).symm
        · trans ∑ j : Fin (m + 1), c j • f (Fin.last m) j
          · refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hj; simp [hj]
          · exact hφ0
      have hz := Fintype.linearIndependent_iff.mp (hlin (Fin.last m)) (fun j ↦ c j.val) hsum_sub
        ⟨Fin.last m, hdiag (Fin.last m)⟩
      have hC_last : C (Fin.last m) =
          Matrix.of fun i k : Fin m ↦ MvPolynomial.rename (fun t : τ ↦ (i, t)) (f' i k) := by
        ext i k; simp [C, f', Fin.succAbove_last]
      simp only [c, Fin.val_last, hC_last] at hz
      have hsign : (-1 : R) ^ (m + m) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul] at hz; exact ha hz

/-! ### 4. Gou–Jafar Case 1 and Case 2 reduced matrix full-rank witnesses -/

/-- The Gou–Jafar Case 1 reduced interference-alignment matrix. -/
def gouJafarCase1ReducedMatrix (R : ℕ) (D W : Fin R → Fin (R + 1) → ℂ) :
    Matrix (Fin R × Fin (R + 1)) ((Fin R × Fin R) ⊕ Fin R) ℂ :=
  Matrix.of fun (r, p) c ↦
    match c with
    | Sum.inl (a, b) => if r = a then W b p else 0
    | Sum.inr b => D r p * W b p

/-- Entry formula for the left block of `gouJafarCase1ReducedMatrix`. -/
@[simp]
theorem gouJafarCase1ReducedMatrix_apply_inl (R : ℕ) (D W : Fin R → Fin (R + 1) → ℂ)
    (r : Fin R) (p : Fin (R + 1)) (a b : Fin R) :
    gouJafarCase1ReducedMatrix R D W (r, p) (Sum.inl (a, b)) =
      if r = a then W b p else 0 := by
  rfl

/-- Entry formula for the right block of `gouJafarCase1ReducedMatrix`. -/
@[simp]
theorem gouJafarCase1ReducedMatrix_apply_inr (R : ℕ) (D W : Fin R → Fin (R + 1) → ℂ)
    (r : Fin R) (p : Fin (R + 1)) (b : Fin R) :
    gouJafarCase1ReducedMatrix R D W (r, p) (Sum.inr b) = D r p * W b p := by
  rfl

/-- For every `R : ℕ`, there exist parameters `D, W` making `gouJafarCase1ReducedMatrix`
injective. -/
theorem exists_gouJafarCase1ReducedMatrix_mulVec_injective (R : ℕ) :
    ∃ (D W : Fin R → Fin (R + 1) → ℂ),
      Function.Injective (gouJafarCase1ReducedMatrix R D W).mulVec := by
  let W : Fin R → Fin (R + 1) → ℂ := fun b p ↦ if p.val = b.val ∨ p.val = R then 1 else 0
  let D : Fin R → Fin (R + 1) → ℂ := fun r p ↦ if p.val = r.val then 1 else 0
  refine ⟨D, W, fun v₁ v₂ hv ↦ ?_⟩
  let v := v₁ - v₂
  have hv0 : gouJafarCase1ReducedMatrix R D W *ᵥ v = 0 := by rw [Matrix.mulVec_sub, hv, sub_self]
  have hlast : ∀ r : Fin R, ∑ b : Fin R, v (Sum.inl (r, b)) = 0 := fun r ↦ by
    have h := congr_fun hv0 (r, Fin.last R)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      gouJafarCase1ReducedMatrix_apply_inl, gouJafarCase1ReducedMatrix_apply_inr,
      Pi.zero_apply, W, D, Fin.val_last, show ∀ b : Fin R, R ≠ b.val from fun b ↦ ne_of_gt b.isLt,
      ite_false, zero_mul, Finset.sum_const_zero, add_zero, or_true, ite_true, ite_mul,
      one_mul] at h
    simpa [Finset.sum_ite_eq] using h
  have hcast : ∀ r b : Fin R,
      v (Sum.inl (r, b)) + (if r = b then v (Sum.inr b) else 0) = 0 := fun r b ↦ by
    have h := congr_fun hv0 (r, b.castSucc)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      gouJafarCase1ReducedMatrix_apply_inl, gouJafarCase1ReducedMatrix_apply_inr,
      Pi.zero_apply, W, D, Fin.val_castSucc] at h
    have hne_R : b.val ≠ R := ne_of_lt b.isLt
    have hsum1 : ∑ a : Fin R, ∑ b' : Fin R,
        (if r = a then if b.val = b'.val ∨ b.val = R then (1 : ℂ) else 0 else 0) *
          v (Sum.inl (a, b')) = v (Sum.inl (r, b)) := by
      have h1 : ∀ a b' : Fin R,
          (if r = a then if b.val = b'.val ∨ b.val = R then (1 : ℂ) else 0 else 0) *
            v (Sum.inl (a, b')) =
          if r = a then if b = b' then v (Sum.inl (a, b')) else 0 else 0 := fun a b' ↦ by
        by_cases hra : r = a <;> by_cases hbb : b = b'
        · subst hra hbb; simp
        · simp [hra, hbb, show b.val ≠ b'.val from fun heq ↦ hbb (Fin.ext heq), hne_R]
        · simp [hra]
        · simp [hra]
      simp [h1]
    have hsum2 : ∑ b' : Fin R,
        (if b.val = r.val then (1 : ℂ) else 0) *
          (if b.val = b'.val ∨ b.val = R then 1 else 0) * v (Sum.inr b') =
        if r = b then v (Sum.inr b) else 0 := by
      by_cases hrb : r = b
      · subst hrb
        have h2 : ∀ b' : Fin R,
            (if r.val = r.val then (1 : ℂ) else 0) *
              (if r.val = b'.val ∨ r.val = R then 1 else 0) * v (Sum.inr b') =
            if r = b' then v (Sum.inr b') else 0 := fun b' ↦ by
          by_cases hrb' : r = b'
          · subst hrb'; simp
          · simp [hrb', show r.val ≠ b'.val from fun heq ↦ hrb' (Fin.ext heq), hne_R]
        rw [Finset.sum_congr rfl fun b' _ ↦ h2 b']; simp
      · simp [hrb, show b.val ≠ r.val from fun heq ↦ hrb (Fin.ext heq.symm)]
    rwa [hsum1, hsum2] at h
  have hinr : ∀ r : Fin R, v (Sum.inr r) = 0 := fun r ↦ by
    have hsum : ∑ b : Fin R, (v (Sum.inl (r, b)) + if r = b then v (Sum.inr b) else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ hcast r b
    rw [Finset.sum_add_distrib, hlast r, zero_add] at hsum; simpa using hsum
  have hvz : v = 0 := by
    ext c; rcases c with ⟨r, b⟩ | b
    · have h := hcast r b
      by_cases hrb : r = b
      · subst hrb; simpa [hinr r] using h
      · simpa [hrb] using h
    · exact hinr b
  exact sub_eq_zero.mp hvz

/-- Column index type for the Gou–Jafar Case 2 reduced interference-alignment matrix. -/
abbrev GouJafarReducedCol (R n : ℕ) : Type :=
  (Fin R × Fin R × (Fin R → Fin (n + 1))) ⊕
    (Fin R × {e : Fin R → Fin (n + 1) // ∃ i, e i = Fin.last n}) ⊕
    (Fin R × (Fin R → Fin n))

/-- The Gou–Jafar Case 2 reduced interference-alignment matrix. -/
def gouJafarReducedMatrix (R n : ℕ) (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ) :
    Matrix (Fin R × Fin ((R + 1) * (n + 1) ^ R)) (GouJafarReducedCol R n) ℂ :=
  Matrix.of fun (r, t) c ↦
    match c with
    | Sum.inl (a, b, e) => if r = a then W b t * ∏ i : Fin R, B i t ^ (e i).val else 0
    | Sum.inr (Sum.inl (b, e)) => B r t * W b t * ∏ i : Fin R, B i t ^ (e.val i).val
    | Sum.inr (Sum.inr (b, e)) => D r t * W b t * ∏ i : Fin R, B i t ^ (e i).val

/-- Entry formula for the first column block of `gouJafarReducedMatrix`. -/
@[simp]
theorem gouJafarReducedMatrix_apply_inl (R n : ℕ)
    (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ)
    (r : Fin R) (t : Fin ((R + 1) * (n + 1) ^ R))
    (a b : Fin R) (e : Fin R → Fin (n + 1)) :
    gouJafarReducedMatrix R n B D W (r, t) (Sum.inl (a, b, e)) =
      if r = a then W b t * ∏ i : Fin R, B i t ^ (e i).val else 0 := by rfl

/-- Entry formula for the second column block of `gouJafarReducedMatrix`. -/
@[simp]
theorem gouJafarReducedMatrix_apply_inr_inl (R n : ℕ)
    (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ)
    (r : Fin R) (t : Fin ((R + 1) * (n + 1) ^ R))
    (b : Fin R) (e : {e : Fin R → Fin (n + 1) // ∃ i, e i = Fin.last n}) :
    gouJafarReducedMatrix R n B D W (r, t) (Sum.inr (Sum.inl (b, e))) =
      B r t * W b t * ∏ i : Fin R, B i t ^ (e.val i).val := by rfl

/-- Entry formula for the third column block of `gouJafarReducedMatrix`. -/
@[simp]
theorem gouJafarReducedMatrix_apply_inr_inr (R n : ℕ)
    (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ)
    (r : Fin R) (t : Fin ((R + 1) * (n + 1) ^ R))
    (b : Fin R) (e : Fin R → Fin n) :
    gouJafarReducedMatrix R n B D W (r, t) (Sum.inr (Sum.inr (b, e))) =
      D r t * W b t * ∏ i : Fin R, B i t ^ (e i).val := by rfl

/-! #### Private combinatorics and polynomial-rank helpers for Case 2 -/

private abbrev BdyIdx (R n : ℕ) : Type := {e : Fin R → Fin (n + 1) // ∃ i, e i = Fin.last n}

private abbrev IntIdx (R n : ℕ) : Type := Fin R → Fin n

private abbrev AllIdx (R n : ℕ) : Type := Fin R → Fin (n + 1)

private abbrev SlotIdx (R n : ℕ) : Type :=
  (Fin R × IntIdx R n) ⊕ (Fin R × BdyIdx R n) ⊕ AllIdx R n

private abbrev SlotVar (R : ℕ) : Type := Fin R ⊕ Fin R

private abbrev Row1Slot (R n : ℕ) (r : Fin R) : Type :=
  ({r₀ : Fin R // r₀ ≠ r} × BdyIdx R n) ⊕ ({r₀ : Fin R // r₀ ≠ r} × IntIdx R n) ⊕ AllIdx R n

private abbrev QIdx (R n : ℕ) : Type := ((Fin R × AllIdx R n) × Fin R) ⊕ (Fin R × BdyIdx R n)

private abbrev FullIdx (R n : ℕ) : Type := QIdx R n ⊕ (Fin R × IntIdx R n)

private def bdyOrIntEquiv (R n : ℕ) : BdyIdx R n ⊕ IntIdx R n ≃ AllIdx R n where
  toFun | Sum.inl e => e.val | Sum.inr e => fun i ↦ (e i).castSucc
  invFun e := if h : ∃ i, e i = Fin.last n then Sum.inl ⟨e, h⟩
    else Sum.inr fun i ↦ ⟨(e i).val, by
      have hi := (e i).isLt; have hne : (e i).val ≠ n := fun heq ↦ h ⟨i, Fin.ext heq⟩; omega⟩
  left_inv | Sum.inl e => by simp [e.property]
           | Sum.inr e => by
              have hnot : ¬ ∃ i, (e i).castSucc = Fin.last n :=
                fun ⟨i, hi⟩ ↦ (ne_of_lt (e i).isLt) (congr_arg Fin.val hi)
              simp only [hnot, ↓reduceDIte]; rfl
  right_inv e := by by_cases h : ∃ i, e i = Fin.last n <;> simp [h]

private def cycShift {R : ℕ} (hR : 0 < R) (s i : Fin R) : Fin R :=
    ⟨(i.val + s.val) % R, Nat.mod_lt _ hR⟩

private def cycUnshift {R : ℕ} (hR : 0 < R) (s i : Fin R) : Fin R :=
  ⟨(i.val + R - s.val) % R, Nat.mod_lt _ hR⟩

private theorem cycShift_cycUnshift {R : ℕ} (hR : 0 < R) (s i : Fin R) :
    cycShift hR s (cycUnshift hR s i) = i := by
  apply Fin.ext; dsimp [cycShift, cycUnshift]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show i.val + R - s.val + s.val = i.val + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

private theorem cycUnshift_cycShift {R : ℕ} (hR : 0 < R) (s i : Fin R) :
    cycUnshift hR s (cycShift hR s i) = i := by
  apply Fin.ext; dsimp [cycShift, cycUnshift]
  by_cases hlt : i.val + s.val < R
  · rw [Nat.mod_eq_of_lt hlt, show i.val + s.val + R - s.val = i.val + R by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hmod : (i.val + s.val) % R = i.val + s.val - R := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show i.val + s.val - R + R - s.val = i.val by omega, Nat.mod_eq_of_lt i.isLt]

private theorem firstMaxIdx_exists {R n : ℕ} (hR : 0 < R) (b : Fin R) (e : BdyIdx R n) :
    ∃ k : ℕ, e.val ⟨(b.val + k) % R, Nat.mod_lt _ hR⟩ = Fin.last n := by
  obtain ⟨i, hi⟩ := e.property; refine ⟨(i.val + R - b.val) % R, ?_⟩
  have hfin : (⟨(b.val + (i.val + R - b.val) % R) % R, Nat.mod_lt _ hR⟩ : Fin R) = i := by
    apply Fin.ext; change (b.val + (i.val + R - b.val) % R) % R = i.val
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show b.val + (i.val + R - b.val) =
        i.val + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  rwa [hfin]

private def firstMaxIdx {R n : ℕ} (hR : 0 < R) (b : Fin R) (e : BdyIdx R n) : Fin R :=
  ⟨(b.val + Nat.find (firstMaxIdx_exists hR b e)) % R, Nat.mod_lt _ hR⟩

private theorem firstMaxIdx_spec {R n : ℕ} (hR : 0 < R) (b : Fin R) (e : BdyIdx R n) :
    e.val (firstMaxIdx hR b e) = Fin.last n := Nat.find_spec (firstMaxIdx_exists hR b e)

private def cycBdyEquiv {R n : ℕ} (hR : 0 < R) (s : Fin R) :
    Fin R × BdyIdx R n ≃ Fin R × BdyIdx R n where
  toFun p := (cycShift hR s p.1, ⟨fun i ↦ p.2.val (cycUnshift hR s i), by
    obtain ⟨i, hi⟩ :=
      p.2.property; exact ⟨cycShift hR s i, by dsimp; rw [cycUnshift_cycShift]; exact hi⟩⟩)
  invFun p := (cycUnshift hR s p.1, ⟨fun i ↦ p.2.val (cycShift hR s i), by
    obtain ⟨i, hi⟩ :=
      p.2.property; exact ⟨cycUnshift hR s i, by dsimp; rw [cycShift_cycUnshift]; exact hi⟩⟩)
  left_inv := fun ⟨b, ⟨e, _⟩⟩ ↦ Prod.ext (cycUnshift_cycShift hR s b)
    (Subtype.ext (funext fun i ↦ by dsimp; rw [cycUnshift_cycShift]))
  right_inv := fun ⟨b, ⟨e, _⟩⟩ ↦ Prod.ext (cycShift_cycUnshift hR s b)
    (Subtype.ext (funext fun i ↦ by dsimp; rw [cycShift_cycUnshift]))

private theorem firstMaxIdx_cycBdyEquiv {R n : ℕ} (hR : 0 < R) (s : Fin R)
    (p : Fin R × BdyIdx R n) :
    firstMaxIdx hR (cycBdyEquiv hR s p).1 (cycBdyEquiv hR s p).2 =
      cycShift hR s (firstMaxIdx hR p.1 p.2) := by
  have hmod_add : ∀ a b c : ℕ, ((a + b) % R + c) % R = (a + b + c) % R := fun a b c ↦ by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hidx : ∀ k : ℕ, cycUnshift hR s ⟨((p.1.val + s.val) % R + k) % R, Nat.mod_lt _ hR⟩ =
      ⟨(p.1.val + k) % R, Nat.mod_lt _ hR⟩ := fun k ↦ by
    have h1 : (⟨((p.1.val + s.val) % R + k) % R, Nat.mod_lt _ hR⟩ : Fin R) =
        cycShift hR s ⟨(p.1.val + k) % R, Nat.mod_lt _ hR⟩ := by
      apply Fin.ext; dsimp [cycShift]; rw [hmod_add, hmod_add]; congr 1; omega
    rw [h1, cycUnshift_cycShift]
  apply Fin.ext
  have hfind : Nat.find (firstMaxIdx_exists hR (cycBdyEquiv hR s p).1 (cycBdyEquiv hR s p).2) =
      Nat.find (firstMaxIdx_exists hR p.1 p.2) :=
    Nat.find_congr' fun {k} ↦ by
      change p.2.val (cycUnshift hR s ⟨((p.1.val + s.val) % R + k) % R, Nat.mod_lt _ hR⟩) =
        Fin.last n ↔
        p.2.val ⟨(p.1.val + k) % R, Nat.mod_lt _ hR⟩ = Fin.last n
      rw [hidx k]
  change ((p.1.val + s.val) % R +
      Nat.find (firstMaxIdx_exists hR (cycBdyEquiv hR s p).1 (cycBdyEquiv hR s p).2)) % R =
    ((p.1.val + Nat.find (firstMaxIdx_exists hR p.1 p.2)) % R + s.val) % R
  rw [hfind, hmod_add, hmod_add]; congr 1; omega

private abbrev BdyFiber (R n : ℕ) (hR : 0 < R) (r₀ : Fin R) : Type :=
  {p : Fin R × BdyIdx R n // firstMaxIdx hR p.1 p.2 = r₀}

private theorem card_bdyFiber {R n : ℕ} (hR : 0 < R) (r₀ : Fin R) :
    Fintype.card (BdyFiber R n hR r₀) = Fintype.card (BdyIdx R n) := by
  classical
  have hsame : ∀ r₁ r₂ : Fin R,
      Fintype.card (BdyFiber R n hR r₁) = Fintype.card (BdyFiber R n hR r₂) := fun r₁ r₂ ↦ by
    let s := cycUnshift hR r₁ r₂
    have hs : cycShift hR s r₁ = r₂ := by
      apply Fin.ext; dsimp [s, cycShift, cycUnshift]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show r₁.val + (r₂.val + R - r₁.val) =
          r₂.val + R by omega, Nat.add_mod_right, Nat.mod_eq_of_lt r₂.isLt]
    exact Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨cycBdyEquiv hR s p, by rw [firstMaxIdx_cycBdyEquiv, hp, hs]⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨(cycBdyEquiv hR s).symm p, by
          have h1 := firstMaxIdx_cycBdyEquiv hR s ((cycBdyEquiv hR s).symm p)
          rw [(cycBdyEquiv hR s).apply_symm_apply, hp] at h1
          have h2 := congr_arg (cycUnshift hR s) h1
          rw [cycUnshift_cycShift, ← hs, cycUnshift_cycShift] at h2; exact h2.symm⟩
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((cycBdyEquiv hR s).symm_apply_apply p)
        right_inv := fun ⟨p, _⟩ ↦ Subtype.ext ((cycBdyEquiv hR s).apply_symm_apply p) }
  have hsum : ∑ r : Fin R, Fintype.card (BdyFiber R n hR r) =
      Fintype.card (Fin R × BdyIdx R n) := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv fun p : Fin R × BdyIdx R n ↦
      firstMaxIdx hR p.1 p.2)
  rw [Finset.sum_congr rfl fun r _ ↦ hsame r r₀, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, Fintype.card_prod, Fintype.card_fin] at hsum
  exact Nat.eq_of_mul_eq_mul_left hR hsum

private def bdyFiberEquiv {R n : ℕ} (hR : 0 < R) (r₀ : Fin R) :
    BdyFiber R n hR r₀ ≃ BdyIdx R n := Fintype.equivOfCardEq (card_bdyFiber hR r₀)

private def slotEquiv (R n : ℕ) : SlotIdx R n ≃ Fin ((R + 1) * (n + 1) ^ R) :=
  Fintype.equivOfCardEq <| by
    classical
    have hbi : Fintype.card (BdyIdx R n) + Fintype.card (IntIdx R n) =
      Fintype.card (AllIdx R n) := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (bdyOrIntEquiv R n)
    have hall : Fintype.card (AllIdx R n) = (n + 1) ^ R := by simp [AllIdx]
    simp only [SlotIdx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hcomb : R * Fintype.card (IntIdx R n) +
        (R * Fintype.card (BdyIdx R n) + Fintype.card (AllIdx R n)) =
        R * (Fintype.card (BdyIdx R n) + Fintype.card (IntIdx R n)) +
          Fintype.card (AllIdx R n) := by ring
    rw [hcomb, hbi, hall]; ring

private def monomExp {R : ℕ} (b : Fin R) (e : Fin R → ℕ) : SlotVar R →₀ ℕ :=
  Finsupp.single (Sum.inr b) 1 + ∑ i : Fin R, Finsupp.single (Sum.inl i) (e i)

private theorem monomBW_eq_monomial {R : ℕ} (b : Fin R) (e : Fin R → ℕ) :
    (MvPolynomial.X (Sum.inr b) * ∏ i : Fin R, MvPolynomial.X (Sum.inl i) ^ e i :
      MvPolynomial (SlotVar R) ℂ) = MvPolynomial.monomial (monomExp b e) (1 : ℂ) := by
  have hfin : ∀ s : Finset (Fin R),
      ∏ i ∈ s, (MvPolynomial.X (Sum.inl i) : MvPolynomial (SlotVar R) ℂ) ^ e i =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (Sum.inl i : SlotVar R) (e i)) (1 : ℂ) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
          MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hfin Finset.univ, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]; rfl

private theorem monomExp_injective {R : ℕ} {b₁ b₂ : Fin R} {e₁ e₂ : Fin R → ℕ}
    (h : monomExp b₁ e₁ = monomExp b₂ e₂) : b₁ = b₂ ∧ e₁ = e₂ := by
  have hsum_apply : ∀ (e : Fin R → ℕ) (v : SlotVar R),
      (∑ i : Fin R, Finsupp.single (Sum.inl i : SlotVar R) (e i)) v =
        ∑ i : Fin R, (Finsupp.single (Sum.inl i : SlotVar R) (e i)) v := fun e v ↦ by simp
  have hb : b₁ = b₂ := by
    have hv := Finsupp.ext_iff.mp h (Sum.inr b₁)
    simp only [monomExp, add_apply, Finsupp.single_eq_same, hsum_apply] at hv
    have hz : ∀ e : Fin R → ℕ,
        ∑ i : Fin R, (Finsupp.single (Sum.inl i : SlotVar R) (e i)) (Sum.inr b₁) = 0 := fun e ↦
      Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by simp)
    rw [hz e₁, hz e₂, add_zero, add_zero] at hv
    by_contra hne
    rw [Finsupp.single_eq_of_ne (show (Sum.inr b₁ : SlotVar R) ≠ Sum.inr b₂ from
      fun heq ↦ hne (Sum.inr.inj heq))] at hv
    exact one_ne_zero hv
  subst hb; refine ⟨rfl, funext fun i ↦ ?_⟩
  have hv := Finsupp.ext_iff.mp h (Sum.inl i)
  simp only [monomExp, add_apply, hsum_apply] at hv
  rw [Finsupp.single_eq_of_ne (by simp), zero_add, zero_add] at hv
  have hval : ∀ e : Fin R → ℕ,
      ∑ j : Fin R, (Finsupp.single (Sum.inl j : SlotVar R) (e j)) (Sum.inl i) = e i := fun e ↦ by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; exact Finsupp.single_eq_of_ne (fun heq ↦ hji (Sum.inl.inj heq).symm)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rwa [hval e₁, hval e₂] at hv

private theorem det_monomSlotMatrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {R n : ℕ}
    (slot : ι → SlotIdx R n) (hslot : Function.Injective slot)
    (p : ι → ι → Prop) [∀ i j, Decidable (p i j)]
    (b : ι → ι → Fin R) (e : ι → ι → Fin R → ℕ)
    (hdiag : ∀ i, p i i)
    (hinj : ∀ i, Function.Injective fun j : {j // p i j} ↦ (b i j.val, e i j.val)) :
    (Matrix.of fun i j ↦
      if p i j then MvPolynomial.X (slot i, Sum.inr (b i j)) *
        ∏ k : Fin R, MvPolynomial.X (slot i, Sum.inl k) ^ e i j k
      else (0 : MvPolynomial (SlotIdx R n × SlotVar R) ℂ)).det ≠ 0 := by
  classical
  let eFin := Fintype.equivFin ι
  let f : Fin (Fintype.card ι) → Fin (Fintype.card ι) → MvPolynomial (SlotVar R) ℂ :=
    fun i j ↦ if p (eFin.symm i) (eFin.symm j) then
      MvPolynomial.monomial (monomExp (b (eFin.symm i) (eFin.symm j))
        (e (eFin.symm i) (eFin.symm j))) (1 : ℂ) else 0
  have hdet := det_independentRow_ne_zero f
    (fun i ↦ by
      simp only [f, ite_eq_left_iff.mpr fun h ↦ absurd (hdiag (eFin.symm i)) h]
      exact MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero)
    fun i ↦ by
      rw [Fintype.linearIndependent_iff]; intro g hg j
      have hpj : p (eFin.symm i) (eFin.symm j.val) := by_contra fun hn ↦ j.property (by simp [f,
        hn])
      let mj := monomExp (b (eFin.symm i) (eFin.symm j.val)) (e (eFin.symm i) (eFin.symm j.val))
      have hc := congr_arg (fun q : MvPolynomial (SlotVar R) ℂ ↦ q.coeff mj) hg
      simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_smul, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, AddMonoidAlgebra.coeff_zero, zero_apply] at hc
      rw [Finset.sum_eq_single j] at hc
      · simpa [f, hpj, MvPolynomial.coeff_monomial, mj] using hc
      · intro k _ hkj
        have hpk : p (eFin.symm i) (eFin.symm k.val) := by_contra fun hn ↦ k.property (by simp [f,
          hn])
        have hne : monomExp (b (eFin.symm i) (eFin.symm k.val))
            (e (eFin.symm i) (eFin.symm k.val)) ≠ mj := fun heq ↦ by
          rcases monomExp_injective heq with ⟨hb, he⟩
          have hsub : (⟨eFin.symm k.val, hpk⟩ : {x // p (eFin.symm i) x}) =
            ⟨eFin.symm j.val, hpj⟩ :=
            hinj (eFin.symm i) (Prod.ext hb he)
          exact hkj (Subtype.ext (eFin.symm.injective (congr_arg Subtype.val hsub)))
        simp [f, hpk, MvPolynomial.coeff_monomial, hne.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  let emb : Fin (Fintype.card ι) × SlotVar R → SlotIdx R n × SlotVar R :=
    fun q ↦ (slot (eFin.symm q.1), q.2)
  have hemb : Function.Injective emb := fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by
    simp only [emb, Prod.mk.injEq] at h; exact Prod.ext (eFin.symm.injective (hslot h.1)) h.2
  let M : Matrix ι ι (MvPolynomial (SlotIdx R n × SlotVar R) ℂ) := Matrix.of fun i j ↦
    if p i j then MvPolynomial.X (slot i, Sum.inr (b i j)) *
      ∏ k : Fin R, MvPolynomial.X (slot i, Sum.inl k) ^ e i j k else 0
  have hre : M.reindex eFin eFin = (MvPolynomial.rename emb).toRingHom.mapMatrix
      (Matrix.of fun i j ↦ MvPolynomial.rename (fun t ↦ (i, t)) (f i j)) := by
    ext i j
    simp only [M, f, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hp : p (eFin.symm i) (eFin.symm j)
    · simp only [hp, ite_true, ← monomBW_eq_monomial, map_mul, map_prod, map_pow,
        MvPolynomial.rename_X, emb]
    · simp [hp]
  intro h0
  have h1 : (M.reindex eFin eFin).det = 0 := by rw [Matrix.det_reindex_self]; exact h0
  rw [hre, ← RingHom.map_det] at h1
  exact hdet (MvPolynomial.rename_injective emb hemb (by simpa using h1))

private def row1ToSlot {R n : ℕ} {r : Fin R} : Row1Slot R n r → SlotIdx R n
  | Sum.inl (r₀, e₀) => Sum.inr (Sum.inl (r₀.val, e₀))
  | Sum.inr (Sum.inl (r₀, e₀)) => Sum.inl (r₀.val, e₀)
  | Sum.inr (Sum.inr e₀) => Sum.inr (Sum.inr e₀)

private theorem row1ToSlot_injective {R n : ℕ} {r : Fin R} :
    Function.Injective (row1ToSlot (R := R) (n := n) (r := r)) := by
  intro x y h
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> rcases y with ⟨_, _⟩ | ⟨_, _⟩ | _ <;>
    simp only [row1ToSlot, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h
  · exact congrArg Sum.inl (Prod.ext (Subtype.ext h.1) h.2)
  · exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Subtype.ext h.1) h.2)
  · exact congrArg (Sum.inr ∘ Sum.inr) h

private def case2M3 (R n : ℕ) :
    Matrix (Fin R × IntIdx R n) (Fin R × IntIdx R n) (MvPolynomial (SlotIdx R n × SlotVar R) ℂ) :=
  Matrix.of fun (r₀, e₀) (b, e) ↦
    MvPolynomial.X (Sum.inl (r₀, e₀), Sum.inr b) *
      ∏ i : Fin R, MvPolynomial.X (Sum.inl (r₀, e₀), Sum.inl i) ^ (e i).val

private def case2M2 (R n : ℕ) :
    Matrix (Fin R × BdyIdx R n) (Fin R × BdyIdx R n) (MvPolynomial (SlotIdx R n × SlotVar R) ℂ) :=
  Matrix.of fun (r₀, e₀) (b, e) ↦
    if e.val r₀ = Fin.last n then
      MvPolynomial.X (Sum.inr (Sum.inl (r₀, e₀)), Sum.inl r₀) *
        MvPolynomial.X (Sum.inr (Sum.inl (r₀, e₀)), Sum.inr b) *
        ∏ i : Fin R, MvPolynomial.X (Sum.inr (Sum.inl (r₀, e₀)), Sum.inl i) ^ (e.val i).val
    else 0

private def case2M1 (R n : ℕ) (r : Fin R) :
    Matrix (Row1Slot R n r) (Fin R × AllIdx R n) (MvPolynomial (SlotIdx R n × SlotVar R) ℂ) :=
  Matrix.of fun s (b, e) ↦
    match s with
    | Sum.inl (r₀, e₀) =>
        if e r₀.val = Fin.last n then
          MvPolynomial.X (Sum.inr (Sum.inl (r₀.val, e₀)), Sum.inr b) *
            ∏ i : Fin R, MvPolynomial.X (Sum.inr (Sum.inl (r₀.val, e₀)), Sum.inl i) ^ (e i).val
        else 0
    | Sum.inr (Sum.inl (r₀, e₀)) =>
        MvPolynomial.X (Sum.inl (r₀.val, e₀), Sum.inr b) *
          ∏ i : Fin R, MvPolynomial.X (Sum.inl (r₀.val, e₀), Sum.inl i) ^ (e i).val
    | Sum.inr (Sum.inr e₀) =>
        MvPolynomial.X (Sum.inr (Sum.inr e₀), Sum.inr b) *
          ∏ i : Fin R, MvPolynomial.X (Sum.inr (Sum.inr e₀), Sum.inl i) ^ (e i).val

private theorem det_map_ringHom {n R S : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [CommRing S] (f : R →+* S) (M : Matrix n n R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

private theorem det_map_polyEval {n R : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] (z : R) (M : Matrix n n (Polynomial R)) :
    (M.map (Polynomial.eval z)).det = M.det.eval z :=
  det_map_ringHom (Polynomial.evalRingHom z) M

private theorem case2M3_det_ne_zero (R n : ℕ) : (case2M3 R n).det ≠ 0 := by
  classical
  have h := det_monomSlotMatrix_ne_zero (n := n) (slot := fun p : Fin R × IntIdx R n ↦ Sum.inl p)
    (fun _ _ h ↦ Sum.inl.inj h) (p := fun _ _ ↦ True) (b := fun _ q ↦ q.1)
    (e := fun _ q i ↦ (q.2 i).val) (fun _ ↦ trivial)
    fun _ ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 (funext fun i ↦ Fin.ext (congr_fun h.2 i)))
  convert h using 2; ext ⟨_, _⟩ ⟨_, _⟩; simp [case2M3]

private theorem case2M2_det_ne_zero {R n : ℕ} (hR : 0 < R) : (case2M2 R n).det ≠ 0 := by
  classical
  let e2 : (Fin R × BdyIdx R n) ≃ (Fin R × BdyIdx R n) :=
    (Equiv.sigmaEquivProdOfEquiv (fun r₀ : Fin R ↦ bdyFiberEquiv hR r₀)).symm.trans
      (Equiv.sigmaFiberEquiv fun p : Fin R × BdyIdx R n ↦ firstMaxIdx hR p.1 p.2)
  have hdet := det_monomSlotMatrix_ne_zero (n := n)
    (slot := fun p : Fin R × BdyIdx R n ↦ Sum.inr (Sum.inl (e2.symm p)))
    (fun _ _ h ↦ e2.symm.injective (Sum.inl.inj (Sum.inr.inj h)))
    (p := fun p q ↦ q.2.val (e2.symm p).1 = Fin.last n)
    (b := fun _ q ↦ q.1)
    (e := fun p q ↦ Function.update (fun i ↦ (q.2.val i).val) (e2.symm p).1 (n + 1))
    (fun p ↦ firstMaxIdx_spec hR p.1 p.2)
    fun p ⟨_, h₁⟩ ⟨_, h₂⟩ h ↦ by
      simp only [Prod.mk.injEq] at h
      refine Subtype.ext (Prod.ext h.1 (Subtype.ext (funext fun i ↦ ?_)))
      by_cases hi : i = (e2.symm p).1
      · subst hi; rw [h₁, h₂]
      · have hv := congr_fun h.2 i; simp only [Function.update_of_ne hi] at hv; exact Fin.ext hv
  have hM2' : (case2M2 R n).reindex e2 (Equiv.refl _) = Matrix.of fun p q ↦
      if q.2.val (e2.symm p).1 = Fin.last n then
        MvPolynomial.X (Sum.inr (Sum.inl (e2.symm p)), Sum.inr q.1) *
          ∏ k : Fin R, MvPolynomial.X (Sum.inr (Sum.inl (e2.symm p)), Sum.inl k) ^
            Function.update (fun i ↦ (q.2.val i).val) (e2.symm p).1 (n + 1) k else 0 := by
    ext p q
    simp only [case2M2, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.refl_symm, Equiv.refl_apply]
    set s := e2.symm p
    by_cases hq : q.2.val s.1 = Fin.last n
    · simp only [hq, ite_true]
      rw [← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (MvPolynomial.X (Sum.inr (Sum.inl s), Sum.inl k) :
            MvPolynomial (SlotIdx R n × SlotVar R) ℂ) ^
              Function.update (fun i ↦ (q.2.val i).val) s.1 (n + 1) k) (Finset.mem_univ s.1),
        ← Finset.mul_prod_erase Finset.univ
          (fun k ↦ (MvPolynomial.X (Sum.inr (Sum.inl s), Sum.inl k) :
            MvPolynomial (SlotIdx R n × SlotVar R) ℂ) ^ (q.2.val k).val) (Finset.mem_univ s.1),
        Function.update_self, congr_arg Fin.val hq, Fin.val_last, pow_succ']
      have hrest :
          ∏ k ∈ Finset.univ.erase s.1,
            (MvPolynomial.X (Sum.inr (Sum.inl s), Sum.inl k) :
              MvPolynomial (SlotIdx R n × SlotVar R) ℂ) ^
              Function.update (fun i ↦ (q.2.val i).val) s.1 (n + 1) k =
          ∏ k ∈ Finset.univ.erase s.1,
            MvPolynomial.X (Sum.inr (Sum.inl s), Sum.inl k) ^ (q.2.val k).val :=
        Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [hrest]; ring
    · simp [hq]
  intro h0
  have h1 : ((case2M2 R n).reindex e2 (Equiv.refl _)).det = 0 := by
    rw [Matrix.det_reindex, h0, mul_zero]
  rw [hM2'] at h1; exact hdet h1

private theorem case2M1_exists_reindex_det_ne_zero {R n : ℕ} (hR : 0 < R) (r : Fin R) :
    ∃ e1 : Row1Slot R n r ≃ (Fin R × AllIdx R n),
      ((case2M1 R n r).reindex e1 (Equiv.refl _)).det ≠ 0 := by
  classical
  let splitFin : (Σ r₀ : Fin R, BdyFiber R n hR r₀) ≃
      (Σ r₀ : {r₀ : Fin R // r₀ ≠ r}, BdyFiber R n hR r₀.val) ⊕ BdyFiber R n hR r :=
    { toFun := fun ⟨r₀, x⟩ ↦
        if h : r₀ ≠ r then Sum.inl ⟨⟨r₀, h⟩, x⟩ else Sum.inr (by rw [not_not.mp h] at x; exact x)
      invFun | Sum.inl ⟨r₀, x⟩ => ⟨r₀.val, x⟩ | Sum.inr x => ⟨r, x⟩
      left_inv := fun ⟨r₀, x⟩ ↦ by
        by_cases h : r₀ ≠ r
        · simp [h]
        · have heq := not_not.mp h; subst heq; simp
      right_inv | Sum.inl ⟨⟨_, h⟩, _⟩ => by simp [h] | Sum.inr _ => by simp }
  let eColSplit : (Fin R × AllIdx R n) ≃
      (Σ r₀ : {r₀ : Fin R // r₀ ≠ r}, BdyFiber R n hR r₀.val) ⊕
        (BdyFiber R n hR r ⊕ (Fin R × IntIdx R n)) :=
    (Equiv.prodCongr (Equiv.refl _) (bdyOrIntEquiv R n).symm).trans
      ((Equiv.prodSumDistrib _ _ _).trans
        ((Equiv.sumCongr ((Equiv.sigmaFiberEquiv fun p : Fin R × BdyIdx R n ↦
            firstMaxIdx hR p.1 p.2).symm.trans splitFin) (Equiv.refl _)).trans
          (Equiv.sumAssoc _ _ _)))
  let eLeft : ({r₀ : Fin R // r₀ ≠ r} × BdyIdx R n) ≃
      (Σ r₀ : {r₀ : Fin R // r₀ ≠ r}, BdyFiber R n hR r₀.val) :=
    { toFun := fun ⟨r₀, e₀⟩ ↦ ⟨r₀, (bdyFiberEquiv hR r₀.val).symm e₀⟩
      invFun := fun ⟨r₀, x⟩ ↦ ⟨r₀, bdyFiberEquiv hR r₀.val x⟩
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  have hcard_right :
      Fintype.card (({r₀ : Fin R // r₀ ≠ r} × IntIdx R n) ⊕ AllIdx R n) =
      Fintype.card (BdyFiber R n hR r ⊕ (Fin R × IntIdx R n)) := by
    have hbi : Fintype.card (BdyIdx R n) + Fintype.card (IntIdx R n) =
      Fintype.card (AllIdx R n) := by
      rw [← Fintype.card_sum]; exact Fintype.card_congr (bdyOrIntEquiv R n)
    have hne_card : Fintype.card {r₀ : Fin R // r₀ ≠ r} = R - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_bdyFiber hR r, hne_card]
    have h1 : (R - 1) * Fintype.card (IntIdx R n) + Fintype.card (IntIdx R n) =
        R * Fintype.card (IntIdx R n) := by
      cases R with | zero => omega | succ _ => simp [Nat.add_one_mul]
    omega
  let e1 : Row1Slot R n r ≃ (Fin R × AllIdx R n) :=
    (Equiv.sumCongr eLeft (Fintype.equivOfCardEq hcard_right)).trans eColSplit.symm
  refine ⟨e1, ?_⟩
  let cond : (Fin R × AllIdx R n) → (Fin R × AllIdx R n) → Prop := fun c₁ c₂ ↦
    match e1.symm c₁ with | Sum.inl (r₀, _) => c₂.2 r₀.val = Fin.last n | Sum.inr _ => True
  have hdiag1 : ∀ c, cond c c := fun c ↦ by
    dsimp only [cond]
    cases hs : e1.symm c with
    | inr _ => trivial
    | inl p =>
        rcases p with ⟨r₀, e₀⟩
        have hc : c = e1 (Sum.inl (r₀, e₀)) := by rw [← hs, e1.apply_symm_apply]
        have hstep : e1 (Sum.inl (r₀, e₀)) =
            (((bdyFiberEquiv hR r₀.val).symm e₀).val.1,
              ((bdyFiberEquiv hR r₀.val).symm e₀).val.2.val) := by
          simp [e1, eLeft, eColSplit, splitFin, bdyOrIntEquiv]
        rw [hc, hstep]
        have h := firstMaxIdx_spec hR ((bdyFiberEquiv hR r₀.val).symm e₀).val.1
          ((bdyFiberEquiv hR r₀.val).symm e₀).val.2
        rwa [((bdyFiberEquiv hR r₀.val).symm e₀).property] at h
  have hinj1 : ∀ c : Fin R × AllIdx R n,
      Function.Injective fun j : {j // cond c j} ↦ (j.val.1, fun i ↦ (j.val.2 i).val) := by
    intro _ ⟨⟨b₁, e₁⟩, _⟩ ⟨⟨b₂, e₂⟩, _⟩ h
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 (funext fun i ↦ Fin.ext (congr_fun h.2 i)))
  have hdet := det_monomSlotMatrix_ne_zero (n := n)
    (slot := fun c : Fin R × AllIdx R n ↦ row1ToSlot (e1.symm c))
    (fun _ _ h ↦ e1.symm.injective (row1ToSlot_injective h))
    (p := cond) (b := fun _ q ↦ q.1) (e := fun _ q i ↦ (q.2 i).val) hdiag1 hinj1
  have hM1_eq : (case2M1 R n r).reindex e1 (Equiv.refl _) = Matrix.of fun c₁ c₂ ↦
      if cond c₁ c₂ then
        MvPolynomial.X (row1ToSlot (e1.symm c₁), Sum.inr c₂.1) *
          ∏ k : Fin R, MvPolynomial.X (row1ToSlot (e1.symm c₁), Sum.inl k) ^ (c₂.2 k).val
      else 0 := by
    apply Matrix.ext; intro c₁ c₂
    have hentry : ∀ (s : Row1Slot R n r), case2M1 R n r s c₂ =
        if (match s with | Sum.inl (r₀, _) => c₂.2 r₀.val = Fin.last n | Sum.inr _ => True) then
          MvPolynomial.X (row1ToSlot s, Sum.inr c₂.1) *
            ∏ k : Fin R, MvPolynomial.X (row1ToSlot s, Sum.inl k) ^ (c₂.2 k).val
        else 0 := fun s ↦ by rcases s with ⟨_, _⟩ | ⟨_, _⟩ | _ <;> simp [case2M1, row1ToSlot]
    simpa [Matrix.reindex_apply, Matrix.submatrix_apply, cond] using hentry (e1.symm c₁)
  rw [hM1_eq]; exact hdet

private def case2ColEquiv (R n : ℕ) : GouJafarReducedCol R n ≃ FullIdx R n where
  toFun | Sum.inl (a, b, e) => Sum.inl (Sum.inl ((b, e), a))
        | Sum.inr (Sum.inl (b, e)) => Sum.inl (Sum.inr (b, e))
        | Sum.inr (Sum.inr (b, e)) => Sum.inr (b, e)
  invFun | Sum.inl (Sum.inl ((b, e), a)) => Sum.inl (a, b, e)
         | Sum.inl (Sum.inr (b, e)) => Sum.inr (Sum.inl (b, e))
         | Sum.inr (b, e) => Sum.inr (Sum.inr (b, e))
  left_inv x := by rcases x with ⟨_, _, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
  right_inv x := by rcases x with (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩) | ⟨_, _⟩ <;> rfl

private def case2RowEquiv {R n : ℕ} (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n) :
    FullIdx R n ≃ (Fin R × SlotIdx R n) where
  toFun | Sum.inl (Sum.inl (p, r)) => (r, row1ToSlot ((e1 r).symm p))
        | Sum.inl (Sum.inr (r₀, e₀)) => (r₀, Sum.inr (Sum.inl (r₀, e₀)))
        | Sum.inr (r₀, e₀) => (r₀, Sum.inl (r₀, e₀))
  invFun
    | (r, Sum.inl (r₀, e₀)) => if h : r₀ = r then Sum.inr (r₀, e₀)
        else Sum.inl (Sum.inl (e1 r (Sum.inr (Sum.inl (⟨r₀, h⟩, e₀))), r))
    | (r, Sum.inr (Sum.inl (r₀, e₀))) => if h : r₀ = r then Sum.inl (Sum.inr (r₀, e₀))
        else Sum.inl (Sum.inl (e1 r (Sum.inl (⟨r₀, h⟩, e₀)), r))
    | (r, Sum.inr (Sum.inr e₀)) => Sum.inl (Sum.inl (e1 r (Sum.inr (Sum.inr e₀)), r))
  left_inv x := by
    rcases x with (⟨p, r⟩ | ⟨_, _⟩) | ⟨_, _⟩
    · dsimp only; generalize hs : (e1 r).symm p = s
      have hp : e1 r s = p := by rw [← hs, Equiv.apply_symm_apply]
      rcases s with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | _ <;> simp [row1ToSlot, *]
    · simp
    · simp
  right_inv := fun ⟨r, s⟩ ↦ by
    rcases s with ⟨r₀, _⟩ | ⟨r₀, _⟩ | _
    · by_cases h : r₀ = r
      · subst h; simp
      · simp [h, row1ToSlot]
    · by_cases h : r₀ = r
      · subst h; simp
      · simp [h, row1ToSlot]
    · simp [row1ToSlot]

private def BpPoly {R n : ℕ} (B0 : Fin R → SlotIdx R n → ℂ)
    (s : SlotIdx R n) (i : Fin R) : Polynomial ℂ :=
  match s with
  | Sum.inr (Sum.inl (r₀, _)) =>
      if i = r₀ then Polynomial.C (B0 i s) * Polynomial.X else Polynomial.C (B0 i s)
  | _ => Polynomial.C (B0 i s)

private theorem prod_BpPoly_eq {R n : ℕ} (B0 : Fin R → SlotIdx R n → ℂ)
    (s : SlotIdx R n) (e : Fin R → Fin (n + 1)) :
    (∏ i : Fin R, BpPoly B0 s i ^ (e i).val) =
    match s with
    | Sum.inr (Sum.inl (r₀, _)) =>
        Polynomial.C (∏ i : Fin R, B0 i s ^ (e i).val) * Polynomial.X ^ (e r₀).val
    | _ => Polynomial.C (∏ i : Fin R, B0 i s ^ (e i).val) := by
  rcases s with _ | ⟨r₀, e₀⟩ | _
  · simp [BpPoly, map_prod, map_pow]
  · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
      ← Finset.mul_prod_erase Finset.univ
        (fun i ↦ B0 i (Sum.inr (Sum.inl (r₀, e₀))) ^ (e i).val) (Finset.mem_univ r₀)]
    simp only [BpPoly, ite_true, mul_pow, map_mul, map_pow, map_prod]
    have hrest : ∏ i ∈ Finset.univ.erase r₀,
        (if i = r₀ then Polynomial.C (B0 i (Sum.inr (Sum.inl (r₀, e₀)))) * Polynomial.X
          else Polynomial.C (B0 i (Sum.inr (Sum.inl (r₀, e₀))))) ^ (e i).val =
        ∏ i ∈ Finset.univ.erase r₀,
          Polynomial.C (B0 i (Sum.inr (Sum.inl (r₀, e₀)))) ^ (e i).val :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.ne_of_mem_erase hi)]
    rw [hrest]; ring
  · simp [BpPoly, map_prod, map_pow]

private def case2QPoly {R n : ℕ} (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (B0 W0 : Fin R → SlotIdx R n → ℂ) : Matrix (QIdx R n) (QIdx R n) (Polynomial ℂ) :=
  Matrix.of fun row col ↦
    let p := case2RowEquiv e1 (Sum.inl row)
    match col with
    | Sum.inl ((b, e), a') =>
        if p.1 = a' then Polynomial.C (W0 b p.2) * ∏ i : Fin R, BpPoly B0 p.2 i ^ (e i).val else 0
    | Sum.inr (b, e) =>
        BpPoly B0 p.2 p.1 * Polynomial.C (W0 b p.2) * ∏ i : Fin R, BpPoly B0 p.2 i ^ (e.val i).val

private def case2DQ {R n : ℕ} (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n) :
    QIdx R n → ℕ
  | Sum.inl (p, r) => match (e1 r).symm p with | Sum.inl _ => n | Sum.inr _ => 0
  | Sum.inr _ => n + 1

private theorem poly_C3_X_pow (c₁ c₂ c₃ : ℂ) (k : ℕ) :
    Polynomial.C c₁ * Polynomial.C c₂ * (Polynomial.C c₃ * Polynomial.X ^ k) =
      Polynomial.C (c₁ * c₂ * c₃) * Polynomial.X ^ k := by simp only [map_mul]; ring

private theorem poly_C3_X_succ (c₁ c₂ c₃ : ℂ) (k : ℕ) :
    Polynomial.C c₁ * Polynomial.X * Polynomial.C c₂ * (Polynomial.C c₃ * Polynomial.X ^ k) =
      Polynomial.C (c₁ * c₂ * c₃) * Polynomial.X ^ (k + 1) := by simp only [map_mul, pow_succ]; ring

private theorem case2QPoly_natDegree_le {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (B0 W0 : Fin R → SlotIdx R n → ℂ) (row col : QIdx R n) :
    (case2QPoly e1 B0 W0 row col).natDegree ≤ case2DQ e1 row := by
  rcases row with ⟨p, r⟩ | ⟨r₀, _⟩
  · simp only [case2QPoly, Matrix.of_apply, case2RowEquiv, Equiv.coe_fn_mk, case2DQ]
    rcases (e1 r).symm p with ⟨⟨r₀, hr₀⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | _
    · rcases col with ⟨⟨_, e⟩, _⟩ | ⟨_, e⟩
      · simp only [row1ToSlot]; split_ifs
        · rw [prod_BpPoly_eq, ← mul_assoc, ← map_mul]
          exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (e r₀).isLt)
        · simp
      · simp only [row1ToSlot]; rw [prod_BpPoly_eq]
        simp only [BpPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hr₀.symm]
        rw [poly_C3_X_pow]
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ (e.val r₀).isLt)
    · rcases col with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩
      · simp only [row1ToSlot]; split_ifs
        · rw [prod_BpPoly_eq, ← map_mul]; exact le_of_eq (Polynomial.natDegree_C _)
        · simp
      · simp only [row1ToSlot]; rw [prod_BpPoly_eq]
        simp only [BpPoly, ← map_mul]; exact le_of_eq (Polynomial.natDegree_C _)
    · rcases col with ⟨⟨_, _⟩, _⟩ | ⟨_, _⟩
      · simp only [row1ToSlot]; split_ifs
        · rw [prod_BpPoly_eq, ← map_mul]; exact le_of_eq (Polynomial.natDegree_C _)
        · simp
      · simp only [row1ToSlot]; rw [prod_BpPoly_eq]
        simp only [BpPoly, ← map_mul]; exact le_of_eq (Polynomial.natDegree_C _)
  · rcases col with ⟨⟨_, e⟩, _⟩ | ⟨_, e⟩
    · simp only [case2QPoly, Matrix.of_apply, case2RowEquiv, Equiv.coe_fn_mk, case2DQ]
      split_ifs
      · rw [prod_BpPoly_eq, ← mul_assoc, ← map_mul]
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
          ((Nat.le_of_lt_succ (e r₀).isLt).trans (Nat.le_succ n))
      · simp
    · simp only [case2QPoly, Matrix.of_apply, case2RowEquiv, Equiv.coe_fn_mk, case2DQ]
      rw [prod_BpPoly_eq]; simp only [BpPoly, ite_true]; rw [poly_C3_X_succ]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
        (Nat.add_le_add_right (Nat.le_of_lt_succ (e.val r₀).isLt) 1)

private theorem case2QPoly_det_ne_zero {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (a : SlotIdx R n × SlotVar R → ℂ)
    (hM2 : MvPolynomial.eval a (case2M2 R n).det ≠ 0)
    (hM1 : ∀ r : Fin R, MvPolynomial.eval a
      ((case2M1 R n r).reindex (e1 r) (Equiv.refl _)).det ≠ 0) :
    (case2QPoly e1 (fun i t ↦ a (t, Sum.inl i)) (fun b t ↦ a (t, Sum.inr b))).det ≠ 0 := by
  let B0 : Fin R → SlotIdx R n → ℂ := fun i t ↦ a (t, Sum.inl i)
  let W0 : Fin R → SlotIdx R n → ℂ := fun b t ↦ a (t, Sum.inr b)
  intro h0
  have hcoeff : ((case2QPoly e1 B0 W0)ᵀ.det).coeff (∑ i, case2DQ e1 i) = 0 := by
    rw [Matrix.det_transpose, h0]; simp
  rw [Matrix.coeff_det_sum_eq_of_natDegree_le (case2QPoly e1 B0 W0)ᵀ (case2DQ e1)
      (fun i j ↦ case2QPoly_natDegree_le e1 B0 W0 j i),
    show (Matrix.of fun i j ↦ ((case2QPoly e1 B0 W0)ᵀ i j).coeff (case2DQ e1 j)) =
      (Matrix.of fun i j ↦ (case2QPoly e1 B0 W0 i j).coeff (case2DQ e1 i))ᵀ from rfl,
    Matrix.det_transpose] at hcoeff
  let A_blk := Matrix.blockDiagonal fun r : Fin R ↦
    ((case2M1 R n r).reindex (e1 r) (Equiv.refl _)).map (MvPolynomial.eval a)
  let D_blk := (case2M2 R n).map (MvPolynomial.eval a)
  let B_blk : Matrix ((Fin R × AllIdx R n) × Fin R) (Fin R × BdyIdx R n) ℂ :=
    Matrix.of fun i j ↦ (case2QPoly e1 B0 W0 (Sum.inl i) (Sum.inr j)).coeff (case2DQ e1 (Sum.inl i))
  have hmat : (Matrix.of fun i j ↦ (case2QPoly e1 B0 W0 i j).coeff (case2DQ e1 i)) =
      Matrix.fromBlocks A_blk B_blk 0 D_blk := by
    ext row col
    rcases row with ⟨p, r⟩ | ⟨r₀, _⟩ <;> rcases col with ⟨⟨_, e⟩, a'⟩ | ⟨_, e⟩
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, A_blk, Matrix.blockDiagonal_apply,
        case2QPoly, case2RowEquiv, Equiv.coe_fn_mk, case2DQ]
      by_cases hra : r = a'
      · subst hra
        simp only [ite_true, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Equiv.refl_apply, case2M1, Matrix.of_apply]
        rcases (e1 r).symm p with ⟨⟨r₀, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | _
        · simp only [row1ToSlot]
          rw [prod_BpPoly_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
          by_cases he : e r₀ = Fin.last n
          · simp [he, B0, W0, map_mul, map_prod, map_pow]
          · simp [he, show n ≠ (e r₀).val from fun h ↦ he (Fin.ext h.symm)]
        · simp only [row1ToSlot]; rw [prod_BpPoly_eq, ← map_mul, Polynomial.coeff_C_zero]
          simp [B0, W0, map_mul, map_prod, map_pow]
        · simp only [row1ToSlot]; rw [prod_BpPoly_eq, ← map_mul, Polynomial.coeff_C_zero]
          simp [B0, W0, map_mul, map_prod, map_pow]
      · simp [hra]
    · rfl
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, case2QPoly,
        case2RowEquiv, Equiv.coe_fn_mk, case2DQ]
      split_ifs
      · rw [prod_BpPoly_eq, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
        simp [ne_of_gt (e r₀).isLt]
      · simp
    · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, D_blk, Matrix.map_apply, case2QPoly,
        case2RowEquiv, Equiv.coe_fn_mk, case2DQ, case2M2]
      rw [prod_BpPoly_eq]; simp only [BpPoly, ite_true]; rw [poly_C3_X_succ,
        Polynomial.coeff_C_mul_X_pow]
      by_cases he : e.val r₀ = Fin.last n
      · simp [he, B0, W0, map_mul, map_prod, map_pow]
      · simp [he, show n ≠ (e.val r₀).val from fun h ↦ he (Fin.ext h.symm)]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_blockDiagonal] at hcoeff
  have hA : (∏ r : Fin R, (((case2M1 R n r).reindex (e1 r) (Equiv.refl _)).map
      (MvPolynomial.eval a)).det) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ by rw [det_map_ringHom]; exact hM1 r
  exact mul_ne_zero hA (by rw [det_map_ringHom]; exact hM2) hcoeff

private def case2GPoly {R n : ℕ} (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (B1 W0 : Fin R → SlotIdx R n → ℂ) : Matrix (FullIdx R n) (FullIdx R n) (Polynomial ℂ) :=
  Matrix.of fun row col ↦
    let p := case2RowEquiv e1 row
    match col with
    | Sum.inl (Sum.inl ((b, e), a')) =>
        if p.1 = a' then Polynomial.C (W0 b p.2 * ∏ i : Fin R, B1 i p.2 ^ (e i).val) else 0
    | Sum.inl (Sum.inr (b, e)) =>
        Polynomial.C (B1 p.1 p.2 * W0 b p.2 * ∏ i : Fin R, B1 i p.2 ^ (e.val i).val)
    | Sum.inr (b, e) =>
        (match p.2 with | Sum.inl (r₀, _) => if p.1 = r₀ then Polynomial.X else 0 | _ => 0) *
          Polynomial.C (W0 b p.2 * ∏ i : Fin R, B1 i p.2 ^ (e i).val)

private def case2DG {R n : ℕ} : FullIdx R n → ℕ | Sum.inl _ => 0 | Sum.inr _ => 1

private theorem case2GPoly_D0_inl {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n) (r12 : QIdx R n) :
    (match (case2RowEquiv e1 (Sum.inl r12)).2 with
    | Sum.inl (r₀, _) => if (case2RowEquiv e1 (Sum.inl r12)).1 = r₀ then Polynomial.X else 0
    | _ => (0 : Polynomial ℂ)) = 0 := by
  rcases r12 with ⟨p, r⟩ | ⟨_, _⟩
  · simp only [case2RowEquiv, Equiv.coe_fn_mk]
    rcases (e1 r).symm p with ⟨⟨_, _⟩, _⟩ | ⟨⟨_, hr₀⟩, _⟩ | _
    · rfl
    · simp [row1ToSlot, hr₀.symm]
    · rfl
  · rfl

private theorem case2GPoly_natDegree_le {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (B1 W0 : Fin R → SlotIdx R n → ℂ) (row col : FullIdx R n) :
    (case2GPoly e1 B1 W0 row col).natDegree ≤ case2DG row := by
  rcases row with r12 | ⟨_, _⟩ <;> rcases col with (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩) | ⟨_, _⟩
  · simp only [case2GPoly, Matrix.of_apply, case2DG]
    split_ifs <;> simp only [Polynomial.natDegree_C, Polynomial.natDegree_zero, le_refl]
  · simp only [case2GPoly, Matrix.of_apply, case2DG, Polynomial.natDegree_C, le_refl]
  · simp only [case2GPoly, Matrix.of_apply, case2DG, case2GPoly_D0_inl e1 r12, zero_mul,
      Polynomial.natDegree_zero, le_refl]
  · simp only [case2GPoly, Matrix.of_apply, case2DG]
    split_ifs <;> simp only [Polynomial.natDegree_C, Polynomial.natDegree_zero, Nat.zero_le]
  · simp only [case2GPoly, Matrix.of_apply, case2DG, Polynomial.natDegree_C, Nat.zero_le]
  · simp only [case2GPoly, Matrix.of_apply, case2DG, case2RowEquiv, Equiv.coe_fn_mk, ite_true]
    rw [mul_comm]; exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private def scaledB1 {R n : ℕ} (a : SlotIdx R n × SlotVar R → ℂ) (z₂ : ℂ) :
    Fin R → SlotIdx R n → ℂ := fun i s ↦
  match s with
  | Sum.inr (Sum.inl (r₀, _)) => if i = r₀ then a (s, Sum.inl i) * z₂ else a (s, Sum.inl i)
  | _ => a (s, Sum.inl i)

private theorem case2GPoly_coeff_matrix_eq {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (a : SlotIdx R n × SlotVar R → ℂ) (z₂ : ℂ) :
    (Matrix.of fun i j ↦
        (case2GPoly e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b)) i j).coeff (case2DG i)) =
      Matrix.fromBlocks
        ((case2QPoly e1 (fun i t ↦ a (t, Sum.inl i)) (fun b t ↦ a (t, Sum.inr b))).map
          (Polynomial.eval z₂))
        0 0 ((case2M3 R n).map (MvPolynomial.eval a)) := by
  have hBp_ev : ∀ (s : SlotIdx R n) (i : Fin R),
      Polynomial.eval z₂ (BpPoly (fun i t ↦ a (t, Sum.inl i)) s i) = scaledB1 a z₂ i s := by
    intro s i; rcases s with _ | ⟨r₀, _⟩ | _
    · simp [BpPoly, scaledB1]
    · by_cases hi : i = r₀ <;> simp [BpPoly, scaledB1, hi]
    · simp [BpPoly, scaledB1]
  apply Matrix.ext; intro row col
  rcases row with r12 | ⟨_, _⟩ <;> rcases col with (⟨⟨_, _⟩, _⟩ | ⟨_, _⟩) | ⟨_, _⟩
  · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, case2GPoly,
      case2DG, case2QPoly]
    split_ifs
    · rw [Polynomial.coeff_C_zero, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.eval_pow, hBp_ev]
    · simp
  · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₁₁, Matrix.map_apply, case2GPoly,
      case2DG, case2QPoly, Polynomial.coeff_C_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod, hBp_ev]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ by rw [Polynomial.eval_pow, hBp_ev]
  · simp [case2GPoly, case2DG, case2GPoly_D0_inl e1 r12]
  · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, case2GPoly, case2DG]
    split_ifs <;> simp only [Polynomial.coeff_C_succ, Polynomial.coeff_zero]
  · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, case2GPoly, case2DG,
      Polynomial.coeff_C_succ]
  · simp only [Matrix.of_apply, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, case2GPoly, case2DG,
      case2RowEquiv, Equiv.coe_fn_mk, ite_true, case2M3]
    rw [mul_comm, Polynomial.coeff_C_mul_X]; simp [scaledB1, map_mul, map_prod, map_pow]

private theorem case2GPoly_det_ne_zero {R n : ℕ}
    [DecidableEq (QIdx R n)] [DecidableEq (Fin R × IntIdx R n)]
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (a : SlotIdx R n × SlotVar R → ℂ) (z₂ : ℂ)
    (hz₂ : (case2QPoly e1 (fun i t ↦ a (t, Sum.inl i))
      (fun b t ↦ a (t, Sum.inr b))).det.eval z₂ ≠ 0)
    (hM3 : MvPolynomial.eval a (case2M3 R n).det ≠ 0) :
    (case2GPoly e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b))).det ≠ 0 := by
  intro h0
  have hcoeff : ((case2GPoly e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b)))ᵀ.det).coeff
      (∑ i : FullIdx R n, case2DG i) = 0 := by rw [Matrix.det_transpose, h0]; simp
  rw [Matrix.coeff_det_sum_eq_of_natDegree_le
      (case2GPoly e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b)))ᵀ case2DG
      (fun i j ↦ case2GPoly_natDegree_le e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b)) j i)]
    at hcoeff
  have htr : (Matrix.of fun i j ↦
        ((case2GPoly e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b)))ᵀ i j).coeff (case2DG j)) =
      (Matrix.of fun i j ↦
        (case2GPoly e1 (scaledB1 a z₂) (fun b t ↦ a (t, Sum.inr b)) i j).coeff (case2DG i))ᵀ := by
    ext i j; rfl
  rw [htr, Matrix.det_transpose, case2GPoly_coeff_matrix_eq,
    Matrix.det_fromBlocks_zero₁₂, det_map_polyEval z₂, det_map_ringHom (MvPolynomial.eval a)]
    at hcoeff
  exact mul_ne_zero hz₂ hM3 hcoeff

private theorem exists_poly_eval_ne_zero {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ z : ℂ, p.eval z ≠ 0 := by
  classical
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset p.roots.toFinset
  exact ⟨z, fun h0 ↦ hz (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0))⟩

private theorem case2GPoly_eval_eq {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (B1 W0 : Fin R → SlotIdx R n → ℂ) (z₁ : ℂ) :
    let D1 : Fin R → SlotIdx R n → ℂ := fun r s ↦ match s with
      | Sum.inl (r₀, _) => if r = r₀ then z₁ else 0 | _ => 0
    let B : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ := fun i t ↦ B1 i ((slotEquiv R n).symm t)
    let D : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ := fun r t ↦ D1 r ((slotEquiv R n).symm t)
    let W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ := fun b t ↦ W0 b ((slotEquiv R n).symm t)
    let eSlotRow : (Fin R × Fin ((R + 1) * (n + 1) ^ R)) ≃ FullIdx R n :=
      (Equiv.prodCongr (Equiv.refl (Fin R)) (slotEquiv R n).symm).trans (case2RowEquiv e1).symm
    (case2GPoly e1 B1 W0).map (Polynomial.eval z₁) =
      (gouJafarReducedMatrix R n B D W).reindex eSlotRow (case2ColEquiv R n) := by
  intro D1 B D W eSlotRow
  apply Matrix.ext; intro row col
  simp only [Matrix.map_apply, case2GPoly, Matrix.of_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  have hslot : eSlotRow.symm row =
      ((case2RowEquiv e1 row).1, slotEquiv R n (case2RowEquiv e1 row).2) := by
    simp [eSlotRow]; rfl
  rw [hslot]
  rcases col with (⟨⟨_, _⟩, a'⟩ | ⟨_, _⟩) | ⟨_, _⟩
  · by_cases hra : (case2RowEquiv e1 row).1 = a' <;>
      simp only [case2ColEquiv, Equiv.coe_fn_symm_mk, gouJafarReducedMatrix_apply_inl,
        hra, ite_true, ite_false, Polynomial.eval_C, Polynomial.eval_zero, B, W,
        Equiv.symm_apply_apply]
  · simp only [case2ColEquiv, Equiv.coe_fn_symm_mk, gouJafarReducedMatrix_apply_inr_inl,
      Polynomial.eval_C, B, W, Equiv.symm_apply_apply]
  · simp only [case2ColEquiv, Equiv.coe_fn_symm_mk, gouJafarReducedMatrix_apply_inr_inr,
      B, D, W, D1, Equiv.symm_apply_apply, Polynomial.eval_mul, Polynomial.eval_C]
    cases (case2RowEquiv e1 row).2 with
    | inl p0 => by_cases hr : (case2RowEquiv e1 row).1 = p0.1 <;> simp [hr, mul_assoc]
    | inr _ => simp

private theorem mulVec_injective_of_reindex_det_ne_zero {m n α K : Type*}
    [Fintype n] [Fintype α] [DecidableEq α] [Field K]
    {A : Matrix m n K} (e₁ : m ≃ α) (e₂ : n ≃ α)
    (hdet : (A.reindex e₁ e₂).det ≠ 0) : Function.Injective A.mulVec := by
  intro v₁ v₂ h
  have hN : (A.reindex e₁ e₂).mulVec (v₁ ∘ e₂.symm) =
      (A.reindex e₁ e₂).mulVec (v₂ ∘ e₂.symm) := by
    ext i
    have hcomp : ∀ v : n → K, (v ∘ e₂.symm) ∘ e₂ = v := fun v ↦ by ext j; simp
    simpa [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, hcomp] using
      congr_fun h (e₁.symm i)
  have hinv := congr_arg (A.reindex e₁ e₂)⁻¹.mulVec hN
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at hinv
  funext j; simpa using congr_fun hinv (e₂ j)

private theorem case2_exists_witness_of_ev {R n : ℕ}
    (e1 : ∀ r : Fin R, Row1Slot R n r ≃ Fin R × AllIdx R n)
    (a : SlotIdx R n × SlotVar R → ℂ)
    (hM3 : MvPolynomial.eval a (case2M3 R n).det ≠ 0)
    (hM2 : MvPolynomial.eval a (case2M2 R n).det ≠ 0)
    (hM1 : ∀ r, MvPolynomial.eval a ((case2M1 R n r).reindex (e1 r) (Equiv.refl _)).det ≠ 0) :
    ∃ (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ),
      Function.Injective (gouJafarReducedMatrix R n B D W).mulVec := by
  obtain ⟨z₂, hz₂⟩ := exists_poly_eval_ne_zero (case2QPoly_det_ne_zero e1 a hM2 hM1)
  obtain ⟨z₁, hz₁⟩ := exists_poly_eval_ne_zero (case2GPoly_det_ne_zero e1 a z₂ hz₂ hM3)
  let B1 := scaledB1 a z₂
  let W0 : Fin R → SlotIdx R n → ℂ := fun b t ↦ a (t, Sum.inr b)
  let D1 : Fin R → SlotIdx R n → ℂ := fun r s ↦ match s with
    | Sum.inl (r₀, _) => if r = r₀ then z₁ else 0 | _ => 0
  let B : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ := fun i t ↦ B1 i ((slotEquiv R n).symm t)
  let D : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ := fun r t ↦ D1 r ((slotEquiv R n).symm t)
  let W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ := fun b t ↦ W0 b ((slotEquiv R n).symm t)
  refine ⟨B, D, W, ?_⟩
  let eSlotRow : (Fin R × Fin ((R + 1) * (n + 1) ^ R)) ≃ FullIdx R n :=
    (Equiv.prodCongr (Equiv.refl (Fin R)) (slotEquiv R n).symm).trans (case2RowEquiv e1).symm
  let : DecidableEq (FullIdx R n) :=
    @instDecidableEqSum (QIdx R n) (Fin R × IntIdx R n) inferInstance inferInstance
  refine mulVec_injective_of_reindex_det_ne_zero eSlotRow (case2ColEquiv R n) ?_
  rw [← case2GPoly_eval_eq e1 B1 W0 z₁, det_map_polyEval]; exact hz₁

/-- For every `R > 0` and `n : ℕ`, there exist complex parameters `B, D, W` making
`gouJafarReducedMatrix R n B D W` injective. -/
theorem exists_gouJafarReducedMatrix_mulVec_injective (R : ℕ) (hR : 0 < R) (n : ℕ) :
    ∃ (B D W : Fin R → Fin ((R + 1) * (n + 1) ^ R) → ℂ),
      Function.Injective (gouJafarReducedMatrix R n B D W).mulVec := by
  choose e1 he1 using fun r : Fin R ↦ case2M1_exists_reindex_det_ne_zero (n := n) hR r
  let d3 := (case2M3 R n).det
  let d2 := (case2M2 R n).det
  let d1 : Fin R → MvPolynomial (SlotIdx R n × SlotVar R) ℂ :=
    fun r ↦ ((case2M1 R n r).reindex (e1 r) (Equiv.refl _)).det
  have hP_all : d3 * d2 * ∏ r : Fin R, d1 r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (case2M3_det_ne_zero R n) (case2M2_det_ne_zero hR))
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ he1 r)
  obtain ⟨a, ha⟩ := MvPolynomial.exists_eval_ne_zero hP_all
  have hM3_ev : MvPolynomial.eval a d3 ≠ 0 := fun h0 ↦ ha (by simp only [map_mul, h0, zero_mul])
  have hM2_ev : MvPolynomial.eval a d2 ≠ 0 :=
    fun h0 ↦ ha (by simp only [map_mul, h0, mul_zero, zero_mul])
  have hM1_ev : ∀ r, MvPolynomial.eval a (d1 r) ≠ 0 := fun r h0 ↦ ha <| by
    simp only [map_mul, map_prod]; rw [Finset.prod_eq_zero (Finset.mem_univ r) h0, mul_zero]
  exact case2_exists_witness_of_ev e1 a hM3_ev hM2_ev hM1_ev

end InformationTheory

end

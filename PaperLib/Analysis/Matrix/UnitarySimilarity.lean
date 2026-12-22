module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Specht's, Pearcy's, and Murnaghan's Trace-Word Criteria for Unitary Similarity

Binary star-word evaluation in arbitrary star-monoids and the three classical trace-word criteria
for unitary similarity of complex square matrices: Specht (1940), Pearcy's $2n^2$ bound (1962), and
Murnaghan's $2 \times 2$ three-trace criterion (1954).

## Main declarations

- `Matrix.evalStarWord` and `@[simp]`/`_def` lemmas (
 ).
- `Matrix.exists_mem_unitaryGroup_conj_eq_iff_forall_trace_evalStarWord` and
  `Matrix.exists_mem_unitaryGroup_conj_eq_iff_forall_trace_evalStarWord_le`
.
- `Matrix.exists_mem_unitaryGroup_conj_eq_fin_two_iff` and `Fin 2` witnesses
.

## References

* Anton Montag, Flore K. Kunst, *Essential implications of similarities in non-Hermitian
  systems*, arXiv:2402.18249 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace Matrix

section StarWords

/-- Evaluation of a binary word `w : FreeMonoid Bool` in `(A, star A)` inside any star-monoid `R`,
mapping `false ↦ A` and `true ↦ star A`. -/
def evalStarWord {R : Type*} [Monoid R] [Star R] (A : R) : FreeMonoid Bool →* R :=
  FreeMonoid.lift fun b ↦ cond b (star A) A

/-- Definitional expansion of `Matrix.evalStarWord`. -/
lemma evalStarWord_def {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A = FreeMonoid.lift fun b ↦ cond b (star A) A := by rfl

@[simp, grind =] theorem evalStarWord_one {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A 1 = 1 := map_one _

@[simp, grind =] theorem evalStarWord_mul {R : Type*} [Monoid R] [Star R] (A : R)
    (w₁ w₂ : FreeMonoid Bool) : evalStarWord A (w₁ * w₂) = evalStarWord A w₁ * evalStarWord A w₂ :=
  map_mul _ _ _

@[simp, grind =] theorem evalStarWord_of_false {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A (FreeMonoid.of false) = A := by rfl

@[simp, grind =] theorem evalStarWord_of_true {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A (FreeMonoid.of true) = star A := by rfl

/-- Evaluating the length-two word `false * false` gives `A ^ 2`. -/
theorem evalStarWord_sq {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A (FreeMonoid.of false * FreeMonoid.of false) = A ^ 2 := by
  rw [evalStarWord_mul, evalStarWord_of_false, sq]

/-- Evaluating the length-two word `true * false` gives `star A * A`. -/
theorem evalStarWord_star_mul_self {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A (FreeMonoid.of true * FreeMonoid.of false) = star A * A := by
  rw [evalStarWord_mul, evalStarWord_of_true, evalStarWord_of_false]

/-- Evaluating the length-two word `false * true` gives `A * star A`. -/
theorem evalStarWord_self_mul_star {R : Type*} [Monoid R] [Star R] (A : R) :
    evalStarWord A (FreeMonoid.of false * FreeMonoid.of true) = A * star A := by
  rw [evalStarWord_mul, evalStarWord_of_false, evalStarWord_of_true]

/-- The `star` of a star-word evaluation equals evaluation on the reversed bit-flipped word. -/
theorem star_evalStarWord {R : Type*} [Monoid R] [StarMul R] (A : R) (w : FreeMonoid Bool) :
    star (evalStarWord A w) = evalStarWord A (FreeMonoid.ofList (w.toList.reverse.map (!·))) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of b => cases b <;> simp
  | mul w₁ w₂ ih₁ ih₂ =>
    rw [evalStarWord_mul, star_mul, ih₁, ih₂, FreeMonoid.toList_mul, List.reverse_append,
      List.map_append, FreeMonoid.ofList_append, evalStarWord_mul]

/-- Unitary conjugation commutes with binary star-word evaluation in any `StarMul` monoid. -/
theorem evalStarWord_conj_unitary {R : Type*} [Monoid R] [StarMul R] {U : R} (hU : U ∈ unitary R)
    (A : R) (w : FreeMonoid Bool) :
    evalStarWord (U * A * star U) w = U * evalStarWord A w * star U := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [Unitary.mul_star_self_of_mem hU]
  | of b => cases b <;> simp [mul_assoc]
  | mul _ _ ih₁ ih₂ =>
    rw [evalStarWord_mul, evalStarWord_mul, ih₁, ih₂]
    simp only [mul_assoc]; rw [← mul_assoc (star U) U, Unitary.star_mul_self_of_mem hU, one_mul]

/-- The trace of every binary star-word over a commutative star-ring is unitarily invariant. -/
theorem trace_evalStarWord_conj_unitary {R n : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] {U : Matrix n n R} (hU : U ∈ unitaryGroup n R) (A : Matrix n n R)
    (w : FreeMonoid Bool) :
    (evalStarWord (U * A * Uᴴ) w).trace = (evalStarWord A w).trace := by
  rw [← star_eq_conjTranspose, evalStarWord_conj_unitary hU, trace_mul_cycle,
    Unitary.star_mul_self_of_mem hU, Matrix.one_mul]

end StarWords

section Specht

variable {n : Type*} [Fintype n] [DecidableEq n]

private abbrev PairMat (n : Type*) := Matrix n n ℂ × Matrix n n ℂ

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℂ n) :
    (1 : Matrix n n ℂ).toEuclideanLin x = x := by simp [Matrix.toEuclideanLin]

private lemma mem_starWordSpan_closed (A B : Matrix n n ℂ) :
    let 𝒜 : Submodule ℂ (PairMat n) :=
      Submodule.span ℂ (Set.range fun w : FreeMonoid Bool ↦ (evalStarWord A w, evalStarWord B w))
    ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜 ∧ (A, B) ∈ 𝒜 ∧
      (∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜) ∧ (∀ p ∈ 𝒜, (star p.1, star p.2) ∈ 𝒜) := by
  intro 𝒜; have h0 : ((0 : Matrix n n ℂ), (0 : Matrix n n ℂ)) ∈ 𝒜 := 𝒜.zero_mem
  refine ⟨Submodule.subset_span ⟨1, by simp⟩,
    Submodule.subset_span ⟨FreeMonoid.of false, by simp⟩, ?_, ?_⟩
  · intro p hp; refine Submodule.span_induction ?_
      (fun _ _ ↦ by simpa only [Prod.fst_zero, Prod.snd_zero, Matrix.zero_mul] using h0)
      (fun _ _ _ _ hx hy q hq ↦ by simpa [Matrix.add_mul] using 𝒜.add_mem (hx q hq) (hy q hq))
      (fun c _ _ hx q hq ↦ by simpa [Matrix.smul_mul] using 𝒜.smul_mem c (hx q hq)) hp
    rintro _ ⟨w₁, rfl⟩ q hq; refine Submodule.span_induction
      (fun _ ⟨w₂, hw₂⟩ ↦ hw₂ ▸ Submodule.subset_span ⟨w₁ * w₂, by simp⟩)
      (by simpa only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero] using h0)
      (fun _ _ _ _ hx hy ↦ by simpa [Matrix.mul_add] using 𝒜.add_mem hx hy)
      (fun c _ _ hx ↦ by simpa [Matrix.mul_smul] using 𝒜.smul_mem c hx) hq
  · intro p hp; refine Submodule.span_induction ?_
      (by simpa only [Prod.fst_zero, Prod.snd_zero, star_zero] using h0)
      (fun _ _ _ _ hx hy ↦ by simpa [star_add] using 𝒜.add_mem hx hy)
      (fun c _ _ hx ↦ by simpa [star_smul] using 𝒜.smul_mem (star c) hx) hp
    rintro _ ⟨w, rfl⟩; exact Submodule.subset_span
      ⟨FreeMonoid.ofList (w.toList.reverse.map (!·)), by simp [star_evalStarWord]⟩

private lemma aeval_mem_starWordSpan {𝒜 : Submodule ℂ (PairMat n)}
    (hone : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜)
    (hmul : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜) {p : PairMat n} (hp : p ∈ 𝒜)
    (f : Polynomial ℂ) : (Polynomial.aeval p.1 f, Polynomial.aeval p.2 f) ∈ 𝒜 := by
  induction f using Polynomial.induction_on' with
  | add _ _ hf hg => simpa [map_add] using 𝒜.add_mem hf hg
  | monomial k c =>
    have hpow : ∀ m : ℕ, (p.1 ^ m, p.2 ^ m) ∈ 𝒜 := fun m ↦ by
      induction m with
      | zero => simpa using hone
      | succ _ ih => simpa [pow_succ] using hmul _ ih p hp
    simpa [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one] using 𝒜.smul_mem c (hpow k)

private lemma star_aeval_map_ofReal {H : Matrix n n ℂ} (hH : star H = H) (f : Polynomial ℝ) :
    star (Polynomial.aeval H (f.map Complex.ofRealHom)) =
      Polynomial.aeval H (f.map Complex.ofRealHom) := by
  induction f using Polynomial.induction_on' with
  | add _ _ hf hg => simp [Polynomial.map_add, hf, hg]
  | monomial k _ =>
    have hpow : star (H ^ k) = H ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, star_mul, hH, ih, ← pow_succ', pow_succ]
    simp [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow]

private noncomputable def projMat (W : Submodule ℂ (EuclideanSpace ℂ n)) : Matrix n n ℂ :=
  (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm W.starProjection

private lemma toEuclideanLin_projMat (W : Submodule ℂ (EuclideanSpace ℂ n))
    (x : EuclideanSpace ℂ n) : (projMat W).toEuclideanLin x = W.starProjection x := by
  rw [← Matrix.toEuclideanCLM_apply, projMat, StarAlgEquiv.apply_symm_apply]

private lemma projMat_top : projMat (⊤ : Submodule ℂ (EuclideanSpace ℂ n)) = 1 := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [projMat, StarAlgEquiv.apply_symm_apply, map_one]
  exact ContinuousLinearMap.ext fun _ ↦ Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top

private lemma projMat_sub_inf_orthogonal {U W : Submodule ℂ (EuclideanSpace ℂ n)} (hUW : U ≤ W) :
    projMat W = projMat U + projMat (W ⊓ Uᗮ) := by
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ))
  rw [map_add, projMat, projMat, projMat, StarAlgEquiv.apply_symm_apply,
    StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hmU : U.starProjection (W.starProjection x) ∈ U := U.starProjection_apply_mem _
  have hmW' : W.starProjection x - U.starProjection (W.starProjection x) ∈ W ⊓ Uᗮ :=
    ⟨W.sub_mem (W.starProjection_apply_mem x) (hUW hmU), U.sub_starProjection_mem_orthogonal _⟩
  have hU_eq : U.starProjection x = U.starProjection (W.starProjection x) :=
    Submodule.eq_starProjection_of_mem_orthogonal hmU <| by
      rw [show x - U.starProjection (W.starProjection x) = (x - W.starProjection x) +
          (W.starProjection x - U.starProjection (W.starProjection x)) by abel]
      exact Uᗮ.add_mem (Submodule.orthogonal_le hUW (W.sub_starProjection_mem_orthogonal x))
        (U.sub_starProjection_mem_orthogonal _)
  have hW'_eq : (W ⊓ Uᗮ).starProjection x =
      W.starProjection x - U.starProjection (W.starProjection x) :=
    Submodule.eq_starProjection_of_mem_orthogonal hmW' <| by
      rw [show x - (W.starProjection x - U.starProjection (W.starProjection x)) =
          (x - W.starProjection x) + U.starProjection (W.starProjection x) by abel]
      exact (W ⊓ Uᗮ)ᗮ.add_mem
        (Submodule.orthogonal_le inf_le_left (W.sub_starProjection_mem_orthogonal x))
        ((Submodule.mem_orthogonal _ _).mpr fun _ hy ↦
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy.2 _ hmU))
  change W.starProjection x = U.starProjection x + (W ⊓ Uᗮ).starProjection x
  rw [hU_eq, hW'_eq]; abel

private lemma trace_projMat_mul_eq_sum_inner {ι : Type*} [Fintype ι]
    (W : Submodule ℂ (EuclideanSpace ℂ n)) (b : OrthonormalBasis ι ℂ W) (M : Matrix n n ℂ) :
    (projMat W * M).trace = ∑ i : ι, ⟪(b i : EuclideanSpace ℂ n), M.toEuclideanLin (b i)⟫_ℂ := by
  have hproj : ∀ y : EuclideanSpace ℂ n, W.starProjection y =
      ∑ i : ι, ⟪(b i : EuclideanSpace ℂ n), y⟫_ℂ • (b i : EuclideanSpace ℂ n) := fun y ↦ by
    have hval := congrArg Subtype.val (b.sum_repr' (W.orthogonalProjectionOnto y))
    rw [Submodule.coe_sum] at hval; rw [Submodule.starProjection_apply, ← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Submodule.coe_smul]; congr 1
    have h1 : ⟪(b i : EuclideanSpace ℂ n), y - W.starProjection y⟫_ℂ = 0 := by
      rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero y _ (b i).property, map_zero]
    rw [inner_sub_right, sub_eq_zero] at h1
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply]; exact h1.symm
  have hdiag : ∀ k : n, (projMat W * M) k k = ⟪EuclideanSpace.single k (1 : ℂ),
      W.starProjection (M.toEuclideanLin (EuclideanSpace.single k (1 : ℂ)))⟫_ℂ := fun k ↦ by
    rw [← toEuclideanLin_projMat, ← toEuclideanLin_mul_apply]
    simp [PiLp.inner_apply, EuclideanSpace.single, Matrix.toLpLin_apply, mulVec, dotProduct,
      Matrix.mul_apply]
  rw [Matrix.trace]; change ∑ k : n, (projMat W * M) k k = _
  simp_rw [hdiag, hproj, inner_sum, inner_smul_right]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrecon : ∀ v : EuclideanSpace ℂ n,
      ∑ k : n, ⟪EuclideanSpace.single k (1 : ℂ), v⟫_ℂ • EuclideanSpace.single k (1 : ℂ) = v :=
    fun v ↦ by ext j; simp [PiLp.inner_apply, EuclideanSpace.single, Pi.single_apply]
  have hlin : ∑ k : n,
      ⟪(b i : EuclideanSpace ℂ n), M.toEuclideanLin (EuclideanSpace.single k (1 : ℂ))⟫_ℂ *
        ⟪EuclideanSpace.single k (1 : ℂ), (b i : EuclideanSpace ℂ n)⟫_ℂ =
      ⟪(b i : EuclideanSpace ℂ n), M.toEuclideanLin
        (∑ k : n, ⟪EuclideanSpace.single k (1 : ℂ), (b i : EuclideanSpace ℂ n)⟫_ℂ •
          EuclideanSpace.single k (1 : ℂ))⟫_ℂ := by
    rw [map_sum, inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_right, mul_comm]
  rw [hlin, hrecon]

private lemma trace_projMat_one (W : Submodule ℂ (EuclideanSpace ℂ n)) :
    (projMat W * 1).trace = (Module.finrank ℂ W : ℂ) := by
  let b := stdOrthonormalBasis ℂ W; rw [trace_projMat_mul_eq_sum_inner W b 1]
  have h1 : ∀ i : Fin (Module.finrank ℂ W),
      ⟪(b i : EuclideanSpace ℂ n), (1 : Matrix n n ℂ).toEuclideanLin (b i)⟫_ℂ = 1 := fun i ↦ by
    rw [toEuclideanLin_one_apply, ← Submodule.coe_inner, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i]; simp
  simp_rw [h1]; simp

private lemma trace_projMat_conjTranspose_mul_eq_zero_iff (W : Submodule ℂ (EuclideanSpace ℂ n))
    (M : Matrix n n ℂ) :
    (projMat W * (Mᴴ * M)).trace = 0 ↔ ∀ w ∈ W, M.toEuclideanLin w = 0 := by
  let b := stdOrthonormalBasis ℂ W; rw [trace_projMat_mul_eq_sum_inner W b (Mᴴ * M)]
  have hterm : ∀ i : Fin (Module.finrank ℂ W),
      ⟪(b i : EuclideanSpace ℂ n), (Mᴴ * M).toEuclideanLin (b i)⟫_ℂ =
        ((‖M.toEuclideanLin (b i)‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix n n ℂ) (b i)
    rw [Matrix.mul_one, toEuclideanLin_one_apply] at h; rw [← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h w hw ↦ ?_, fun h i _ ↦ by rw [h (b i)
      (b i).property, norm_zero, zero_pow two_ne_zero]⟩
  have hval : ∑ i, ⟪b i, ⟨w, hw⟩⟫_ℂ • (b i : EuclideanSpace ℂ n) = w := by
    simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩)
  rw [← hval, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
    rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))), smul_zero]

private lemma aeval_map_ofReal_eigenvectorBasis {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (f : Polynomial ℝ) (j : n) :
    (Polynomial.aeval H (f.map Complex.ofRealHom)).toEuclideanLin (hH.eigenvectorBasis j) =
      ((f.eval (hH.eigenvalues j) : ℝ) : ℂ) • hH.eigenvectorBasis j := by
  have heig : H.toEuclideanLin (hH.eigenvectorBasis j) =
      ((hH.eigenvalues j : ℝ) : ℂ) • hH.eigenvectorBasis j := by
    ext k; simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hH.mulVec_eigenvectorBasis j) k
  induction f using Polynomial.induction_on' with
  | add _ _ hf hg =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hf, hg, Polynomial.eval_add,
      Complex.ofReal_add, add_smul]
  | monomial k _ =>
    have hpow : ∀ m : ℕ, (H ^ m).toEuclideanLin (hH.eigenvectorBasis j) =
        (((hH.eigenvalues j) ^ m : ℝ) : ℂ) • hH.eigenvectorBasis j := fun m ↦ by
      induction m with
      | zero => simp
      | succ _ ih =>
        rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul, heig, smul_smul, pow_succ',
          Complex.ofReal_mul, mul_comm]
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofRealHom_eq_coe, Matrix.smul_mul,
      Matrix.one_mul, map_smul, LinearMap.smul_apply, hpow, smul_smul]

private lemma exists_scalar_of_minimal_proj_hermitian {𝒜 : Submodule ℂ (PairMat n)}
    (hone : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜)
    (hmul : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜)
    (hinj : ∀ p ∈ 𝒜, p.1 = 0 → p.2 = 0) {W₁ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    {p : PairMat n} (hp_mem : p ∈ 𝒜) (hp_idem : p.1 * p.1 = p.1 ∧ p.2 * p.2 = p.2)
    (hp_star : star p.1 = p.1 ∧ star p.2 = p.2)
    (hp_min : ∀ q ∈ 𝒜, q.1 * q.1 = q.1 → q.2 * q.2 = q.2 → star q.1 = q.1 → star q.2 = q.2 →
      0 < Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)) →
      Module.finrank ℂ (LinearMap.range (p.1.toEuclideanLin.comp W₁.subtype)) ≤
        Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)))
    {x : PairMat n} (hx_mem : x ∈ 𝒜) (hx_star : star x.1 = x.1 ∧ star x.2 = x.2) :
    ∃ μ : ℝ, ∀ w ∈ W₁, (p.1 * x.1 * p.1).toEuclideanLin w = (μ : ℂ) • p.1.toEuclideanLin w := by
  let h : PairMat n := (p.1 * x.1 * p.1, p.2 * x.2 * p.2)
  have hh_mem : h ∈ 𝒜 := hmul _ (hmul p hp_mem x hx_mem) p hp_mem
  have hh_star1 : star h.1 = h.1 := by simp [h, star_mul, hp_star.1, hx_star.1, Matrix.mul_assoc]
  have hh_star2 : star h.2 = h.2 := by simp [h, star_mul, hp_star.2, hx_star.2, Matrix.mul_assoc]
  have hh_herm : h.1.IsHermitian := by simpa [IsHermitian, star_eq_conjTranspose] using hh_star1
  have hp_mul_h1 : p.1 * h.1 = h.1 := by simp only [h, ← Matrix.mul_assoc, hp_idem.1]
  have hh_mul_p1 : h.1 * p.1 = h.1 := by simp only [h, Matrix.mul_assoc, hp_idem.1]
  let Vp := LinearMap.range (p.1.toEuclideanLin.comp W₁.subtype)
  by_cases hzero : ∀ v ∈ Vp, h.1.toEuclideanLin v = 0
  · refine ⟨0, fun w hw ↦ ?_⟩
    have h1 : h.1.toEuclideanLin (p.1.toEuclideanLin w) = 0 := hzero _ ⟨⟨w, hw⟩, rfl⟩
    rw [← toEuclideanLin_mul_apply, hh_mul_p1] at h1; simpa [h] using h1
  · push Not at hzero; obtain ⟨v, ⟨⟨w₀, hw₀⟩, rfl⟩, hv_ne⟩ := hzero
    have hv_W₁ : p.1.toEuclideanLin w₀ ∈ W₁ := hW₁_inv p hp_mem w₀ hw₀
    let u := hh_herm.eigenvectorBasis; let ev := hh_herm.eigenvalues
    have heig : ∀ i : n, h.1.toEuclideanLin (u i) = (ev i : ℂ) • u i := fun i ↦ by
      simpa [u, ev, Polynomial.map_X, Polynomial.aeval_X, Polynomial.eval_X] using
        aeval_map_ofReal_eigenvectorBasis hh_herm Polynomial.X i
    obtain ⟨i₀, hμ_ne, hinner_ne⟩ : ∃ i₀ : n, ev i₀ ≠ 0 ∧ ⟪u i₀, p.1.toEuclideanLin w₀⟫_ℂ ≠ 0 := by
      by_contra hno; push Not at hno; apply hv_ne
      change h.1.toEuclideanLin (p.1.toEuclideanLin w₀) = 0
      rw [(u.sum_repr' (p.1.toEuclideanLin w₀)).symm, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [map_smul, heig, smul_smul]
      by_cases hev : ev i = 0 <;> [simp [hev]; simp [hno i hev]]
    set μ : ℝ := ev i₀; let s : Finset ℝ := insert 0 (Finset.univ.image ev)
    let f : Polynomial ℝ := Lagrange.basis s id μ
    have hf_ev : ∀ i : n, f.eval (ev i) = if ev i = μ then 1 else 0 := fun i ↦ by
      split_ifs with hi
      · rw [hi]; simpa [f] using Lagrange.eval_basis_self (v := id) (Set.injOn_id (s : Set ℝ))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ev (Finset.mem_univ i₀)))
      · simpa [f] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm hi)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ev (Finset.mem_univ i)))
    have hf0 : f.IsRoot 0 := Lagrange.eval_basis_of_ne (s := s) (v := id) hμ_ne
      (Finset.mem_insert_self 0 (Finset.univ.image ev))
    obtain ⟨g, hfg⟩ : Polynomial.X ∣ f := by simpa using Polynomial.dvd_iff_isRoot.mpr hf0
    let q : PairMat n := (Polynomial.aeval h.1 (f.map Complex.ofRealHom),
      Polynomial.aeval h.2 (f.map Complex.ofRealHom))
    have hq_mem : q ∈ 𝒜 := aeval_mem_starWordSpan hone hmul hh_mem (f.map Complex.ofRealHom)
    have hq_star1 : star q.1 = q.1 := star_aeval_map_ofReal hh_star1 f
    have hq_star2 : star q.2 = q.2 := star_aeval_map_ofReal hh_star2 f
    have hq_ev (i : n) : q.1.toEuclideanLin (u i) = (if ev i = μ then (1 : ℂ) else 0) • u i := by
      have h1 := aeval_map_ofReal_eigenvectorBasis hh_herm f i
      change q.1.toEuclideanLin (u i) = ((f.eval (ev i) : ℝ) : ℂ) • u i at h1
      rw [h1, hf_ev i]; split_ifs <;> simp
    have hq_idem1 : q.1 * q.1 = q.1 := Matrix.toEuclideanLin.injective <| u.toBasis.ext fun i ↦ by
      simp only [OrthonormalBasis.coe_toBasis, toEuclideanLin_mul_apply, hq_ev, map_smul, smul_smul]
      split_ifs <;> simp
    have hq_idem2 : q.2 * q.2 = q.2 := sub_eq_zero.mp <|
      hinj _ (𝒜.sub_mem (hmul q hq_mem q hq_mem) hq_mem) (sub_eq_zero.mpr hq_idem1)
    have hp_mul_q1 : p.1 * q.1 = q.1 := by
      rw [show q.1 = h.1 * Polynomial.aeval h.1 (g.map Complex.ofRealHom) by
        simp [q, hfg, Polynomial.map_mul], ← Matrix.mul_assoc, hp_mul_h1]
    have hq_ne : q.1.toEuclideanLin (p.1.toEuclideanLin w₀) ≠ 0 := fun hqv ↦ hinner_ne <| by
      rw [← show ⟪u i₀, q.1.toEuclideanLin (p.1.toEuclideanLin w₀)⟫_ℂ =
          ⟪u i₀, p.1.toEuclideanLin w₀⟫_ℂ by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← star_eq_conjTranspose, hq_star1, hq_ev i₀]; simp [μ], hqv, inner_zero_right]
    let Vq := LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)
    have hVq_le_Vp : Vq ≤ Vp := by
      rintro y ⟨⟨w, hw⟩, rfl⟩; refine ⟨⟨q.1.toEuclideanLin w, hW₁_inv q hq_mem w hw⟩, ?_⟩
      change p.1.toEuclideanLin (q.1.toEuclideanLin w) = q.1.toEuclideanLin w
      rw [← toEuclideanLin_mul_apply, hp_mul_q1]
    have hVq_pos : 0 < Module.finrank ℂ Vq := Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨_, ⟨⟨p.1.toEuclideanLin w₀, hv_W₁⟩, rfl⟩⟩, fun h0 ↦ hq_ne (congrArg Subtype.val h0)⟩
    have hVq_eq_Vp : Vq = Vp := Submodule.eq_of_le_of_finrank_le hVq_le_Vp
      (hp_min q hq_mem hq_idem1 hq_idem2 hq_star1 hq_star2 hVq_pos)
    have hh_mul_q1 : h.1 * q.1 = (μ : ℂ) • q.1 :=
      Matrix.toEuclideanLin.injective <| u.toBasis.ext fun i ↦ by
        simp only [OrthonormalBasis.coe_toBasis, toEuclideanLin_mul_apply, map_smul,
          LinearMap.smul_apply, hq_ev, heig, smul_smul]; split_ifs with hi <;> simp [hi]
    refine ⟨μ, fun w hw ↦ ?_⟩
    obtain ⟨⟨w', _⟩, hw'⟩ : p.1.toEuclideanLin w ∈ Vq := hVq_eq_Vp ▸ ⟨⟨w, hw⟩, rfl⟩
    have hq_fix : q.1.toEuclideanLin (p.1.toEuclideanLin w) = p.1.toEuclideanLin w := by
      change q.1.toEuclideanLin w' = p.1.toEuclideanLin w at hw'
      rw [← hw', ← toEuclideanLin_mul_apply, hq_idem1]
    calc (p.1 * x.1 * p.1).toEuclideanLin w = h.1.toEuclideanLin (p.1.toEuclideanLin w) := by
          change h.1.toEuclideanLin w = _; rw [← toEuclideanLin_mul_apply, hh_mul_p1]
      _ = (h.1 * q.1).toEuclideanLin (p.1.toEuclideanLin w) := by
          conv_rhs => rw [toEuclideanLin_mul_apply, hq_fix]
      _ = (μ : ℂ) • p.1.toEuclideanLin w := by
          rw [hh_mul_q1, map_smul, LinearMap.smul_apply, hq_fix]

private lemma exists_scalar_of_minimal_proj {𝒜 : Submodule ℂ (PairMat n)}
    (hone : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜)
    (hmul : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜)
    (hstar : ∀ p ∈ 𝒜, (star p.1, star p.2) ∈ 𝒜) (hinj : ∀ p ∈ 𝒜, p.1 = 0 → p.2 = 0)
    {W₁ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    {p : PairMat n} (hp_mem : p ∈ 𝒜) (hp_idem : p.1 * p.1 = p.1 ∧ p.2 * p.2 = p.2)
    (hp_star : star p.1 = p.1 ∧ star p.2 = p.2)
    (hp_min : ∀ q ∈ 𝒜, q.1 * q.1 = q.1 → q.2 * q.2 = q.2 → star q.1 = q.1 → star q.2 = q.2 →
      0 < Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)) →
      Module.finrank ℂ (LinearMap.range (p.1.toEuclideanLin.comp W₁.subtype)) ≤
        Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)))
    {a : PairMat n} (ha_mem : a ∈ 𝒜) :
    ∃ c : ℂ, ∀ w ∈ W₁, (p.1 * a.1 * p.1).toEuclideanLin w = c • p.1.toEuclideanLin w := by
  let x₁ : PairMat n := ((2 : ℂ)⁻¹ • (a.1 + star a.1), (2 : ℂ)⁻¹ • (a.2 + star a.2))
  let x₂ : PairMat n :=
    ((-(Complex.I * (2 : ℂ)⁻¹)) • (a.1 - star a.1), (-(Complex.I * (2 : ℂ)⁻¹)) • (a.2 - star a.2))
  have hx₁_mem : x₁ ∈ 𝒜 := 𝒜.smul_mem _ (𝒜.add_mem ha_mem (hstar a ha_mem))
  have hx₂_mem : x₂ ∈ 𝒜 := 𝒜.smul_mem _ (𝒜.sub_mem ha_mem (hstar a ha_mem))
  have hx₁_star : star x₁.1 = x₁.1 ∧ star x₁.2 = x₁.2 :=
    ⟨by simp [x₁, star_smul, star_add, add_comm], by simp [x₁, star_smul, star_add, add_comm]⟩
  have hx₂_star : star x₂.1 = x₂.1 ∧ star x₂.2 = x₂.2 := by
    constructor <;> ext i j <;>
      simp only [x₂, star_smul, star_sub, star_neg, star_mul, star_star, Complex.star_def,
        Complex.conj_I, map_inv₀, map_ofNat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] <;>
      ring
  obtain ⟨μ₁, hμ₁⟩ := exists_scalar_of_minimal_proj_hermitian hone hmul hinj hW₁_inv
    hp_mem hp_idem hp_star hp_min hx₁_mem hx₁_star
  obtain ⟨μ₂, hμ₂⟩ := exists_scalar_of_minimal_proj_hermitian hone hmul hinj hW₁_inv
    hp_mem hp_idem hp_star hp_min hx₂_mem hx₂_star
  have ha_eq : a.1 = x₁.1 + Complex.I • x₂.1 := by
    ext i j; simp only [x₁, x₂, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    have hI : Complex.I * -(Complex.I * (2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      rw [mul_neg, ← mul_assoc, Complex.I_mul_I]; ring
    linear_combination (a.1 i j - (star a.1) i j) * hI.symm
  refine ⟨(μ₁ : ℂ) + Complex.I * (μ₂ : ℂ), fun w hw ↦ ?_⟩
  rw [show p.1 * a.1 * p.1 = p.1 * x₁.1 * p.1 + Complex.I • (p.1 * x₂.1 * p.1) by
    simp [ha_eq, Matrix.mul_add, Matrix.add_mul], map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, hμ₁ w hw, hμ₂ w hw, smul_smul, add_smul]

private noncomputable def evalLeftLin (𝒜 : Submodule ℂ (PairMat n)) (v : EuclideanSpace ℂ n) :
    𝒜 →ₗ[ℂ] EuclideanSpace ℂ n :=
  { toFun a := a.val.1.toEuclideanLin v, map_add' _ _ := by simp, map_smul' _ _ := by simp }

private noncomputable def evalRightLin (𝒜 : Submodule ℂ (PairMat n)) (v : EuclideanSpace ℂ n) :
    𝒜 →ₗ[ℂ] EuclideanSpace ℂ n :=
  { toFun a := a.val.2.toEuclideanLin v, map_add' _ _ := by simp, map_smul' _ _ := by simp }

private lemma cyclic_intertwiner {𝒜 : Submodule ℂ (PairMat n)} {v₁ v₂ : EuclideanSpace ℂ n}
    (hinner : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜,
      ⟪a.1.toEuclideanLin v₁, b.1.toEuclideanLin v₁⟫_ℂ =
        ⟪a.2.toEuclideanLin v₂, b.2.toEuclideanLin v₂⟫_ℂ) :
    ∃ L : LinearMap.range (evalLeftLin 𝒜 v₁) ≃ₗᵢ[ℂ] LinearMap.range (evalRightLin 𝒜 v₂),
      ∀ a : 𝒜, (L ⟨evalLeftLin 𝒜 v₁ a, ⟨a, rfl⟩⟩ : EuclideanSpace ℂ n) =
        evalRightLin 𝒜 v₂ a := by
  let φ₁ := evalLeftLin 𝒜 v₁; let φ₂ := evalRightLin 𝒜 v₂
  have hnorm : ∀ a : 𝒜, ‖φ₁ a‖ = ‖φ₂ a‖ := fun a ↦ by
    have h := congrArg RCLike.re (hinner a.val a.property a.val a.property)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hker : ∀ a b : 𝒜, φ₁ a = φ₁ b → φ₂ a = φ₂ b := fun a b hab ↦ sub_eq_zero.mp <| by
    rw [← map_sub]
    exact norm_eq_zero.mp (by rw [← hnorm (a - b), map_sub, hab, sub_self, norm_zero])
  let toFun : LinearMap.range φ₁ → LinearMap.range φ₂ :=
    fun u ↦ ⟨φ₂ (Classical.choose u.property), ⟨Classical.choose u.property, rfl⟩⟩
  have hto : ∀ a : 𝒜, (toFun ⟨φ₁ a, ⟨a, rfl⟩⟩ : EuclideanSpace ℂ n) = φ₂ a := fun a ↦
    hker _ a (Classical.choose_spec (⟨a, rfl⟩ : φ₁ a ∈ LinearMap.range φ₁))
  let f : LinearMap.range φ₁ →ₗᵢ[ℂ] LinearMap.range φ₂ :=
    { toFun := toFun
      map_add' := by
        rintro ⟨_, a₁, rfl⟩ ⟨_, a₂, rfl⟩; exact Subtype.ext <| by
          rw [show (⟨φ₁ a₁, ⟨a₁, rfl⟩⟩ : LinearMap.range φ₁) + ⟨φ₁ a₂, ⟨a₂, rfl⟩⟩ =
            ⟨φ₁ (a₁ + a₂), ⟨a₁ + a₂, rfl⟩⟩ from Subtype.ext (map_add φ₁ a₁ a₂).symm,
            hto, Submodule.coe_add, hto, hto, map_add]
      map_smul' := by
        rintro c ⟨_, a, rfl⟩; exact Subtype.ext <| by
          rw [show c • (⟨φ₁ a, ⟨a, rfl⟩⟩ : LinearMap.range φ₁) = ⟨φ₁ (c • a), ⟨c • a, rfl⟩⟩ from
            Subtype.ext (map_smul φ₁ c a).symm, hto, RingHom.id_apply, Submodule.coe_smul, hto,
            map_smul]
      norm_map' := by
        rintro ⟨_, a, rfl⟩; exact (hnorm a).symm ▸
          show ‖(toFun ⟨φ₁ a, ⟨a, rfl⟩⟩ : EuclideanSpace ℂ n)‖ = ‖φ₂ a‖ by rw [hto] }
  exact ⟨LinearIsometryEquiv.ofSurjective f
    (by rintro ⟨_, a, rfl⟩; exact ⟨⟨φ₁ a, ⟨a, rfl⟩⟩, Subtype.ext (hto a)⟩), hto⟩

private lemma trace_projMat_eq_of_intertwiner {𝒜 : Submodule ℂ (PairMat n)}
    {U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hU₁_inv : ∀ p ∈ 𝒜, ∀ u ∈ U₁, p.1.toEuclideanLin u ∈ U₁) (L : U₁ ≃ₗᵢ[ℂ] U₂)
    (hL : ∀ p, ∀ hp : p ∈ 𝒜, ∀ u : U₁, p.2.toEuclideanLin (L u) =
      (L ⟨p.1.toEuclideanLin u, hU₁_inv p hp u u.property⟩ : EuclideanSpace ℂ n))
    {q : PairMat n} (hq : q ∈ 𝒜) :
    (projMat U₁ * q.1).trace = (projMat U₂ * q.2).trace := by
  let b₁ := stdOrthonormalBasis ℂ U₁
  rw [trace_projMat_mul_eq_sum_inner U₁ b₁ q.1, trace_projMat_mul_eq_sum_inner U₂ (b₁.map L) q.2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [OrthonormalBasis.map_apply]
  rw [hL q hq (b₁ i), ← Submodule.coe_inner, L.inner_map_map]; rfl

private lemma glue_intertwiners {𝒜 : Submodule ℂ (PairMat n)}
    {U₁ W₁ U₂ W₂ : Submodule ℂ (EuclideanSpace ℂ n)} (hU₁W₁ : U₁ ≤ W₁) (hU₂W₂ : U₂ ≤ W₂)
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    (hU₁_inv : ∀ p ∈ 𝒜, ∀ u ∈ U₁, p.1.toEuclideanLin u ∈ U₁)
    (hW₁'_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁ ⊓ U₁ᗮ, p.1.toEuclideanLin w ∈ W₁ ⊓ U₁ᗮ)
    (L_U : U₁ ≃ₗᵢ[ℂ] U₂) (L' : ↥(W₁ ⊓ U₁ᗮ) ≃ₗᵢ[ℂ] ↥(W₂ ⊓ U₂ᗮ))
    (hL_U : ∀ p, ∀ hp : p ∈ 𝒜, ∀ u : U₁,
      p.2.toEuclideanLin (L_U u) = L_U ⟨p.1.toEuclideanLin u, hU₁_inv p hp u u.property⟩)
    (hL' : ∀ p, ∀ hp : p ∈ 𝒜, ∀ w : ↥(W₁ ⊓ U₁ᗮ),
      p.2.toEuclideanLin (L' w) = L' ⟨p.1.toEuclideanLin w, hW₁'_inv p hp w w.property⟩) :
    ∃ L : W₁ ≃ₗᵢ[ℂ] W₂, ∀ p, ∀ hp : p ∈ 𝒜, ∀ w : W₁,
      p.2.toEuclideanLin (L w) = L ⟨p.1.toEuclideanLin w, hW₁_inv p hp w w.property⟩ := by
  have hdecomp : ∀ {U W : Submodule ℂ (EuclideanSpace ℂ n)}, U ≤ W → ∀ w : W,
      (w : EuclideanSpace ℂ n) =
        U.orthogonalProjectionOnto w + (W ⊓ Uᗮ).orthogonalProjectionOnto w := fun hUW w ↦ by
    have h := congrArg (fun M : Matrix n n ℂ ↦ M.toEuclideanLin (w : EuclideanSpace ℂ n))
      (projMat_sub_inf_orthogonal hUW)
    simp only [toEuclideanLin_projMat, map_add, LinearMap.add_apply] at h
    rw [Submodule.starProjection_eq_self_iff.mpr w.property] at h
    simpa only [Submodule.starProjection_apply] using h
  have hproj_add : ∀ {U W : Submodule ℂ (EuclideanSpace ℂ n)} (u : U) (v : ↥(W ⊓ Uᗮ)),
      U.orthogonalProjectionOnto ((u : EuclideanSpace ℂ n) + v) = u ∧
      (W ⊓ Uᗮ).orthogonalProjectionOnto ((u : EuclideanSpace ℂ n) + v) = v := fun u v ↦
    ⟨Subtype.ext (by rw [← Submodule.starProjection_apply]
                     exact Submodule.eq_starProjection_of_mem_orthogonal' u.property v.property.2
                         rfl),
      Subtype.ext (by
        rw [← Submodule.starProjection_apply]
        exact Submodule.eq_starProjection_of_mem_orthogonal' v.property
          ((Submodule.mem_orthogonal _ _).mpr fun _ hy ↦
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy.2 _ u.property))
                (add_comm _ _))⟩
  let f : W₁ →ₗᵢ[ℂ] W₂ :=
    { toFun w := ⟨(L_U (U₁.orthogonalProjectionOnto w) : EuclideanSpace ℂ n) +
        L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto w), W₂.add_mem (hU₂W₂ (L_U _).property)
            (L' _).property.1⟩
      map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
      map_smul' _ _ := Subtype.ext (by simp [smul_add])
      norm_map' x := by
        have hsq : ∀ a b : EuclideanSpace ℂ n, ⟪a, b⟫_ℂ = 0 → ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 :=
          fun a b hab ↦ by rw [norm_add_sq (𝕜 := ℂ), hab, map_zero, mul_zero, add_zero]
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖(L_U (U₁.orthogonalProjectionOnto x) : EuclideanSpace ℂ n) +
          L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto x)‖ ^ 2 = ‖(x : EuclideanSpace ℂ n)‖ ^ 2
        conv_rhs => rw [hdecomp hU₁W₁ x]
        rw [hsq _ _ ((Submodule.mem_orthogonal _ _).mp
            ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto x).property.2 _
                (U₁.orthogonalProjectionOnto x).property),
          hsq _ _ ((Submodule.mem_orthogonal _ _).mp (L' _).property.2 _ (L_U _).property),
          show ‖(L_U (U₁.orthogonalProjectionOnto x) : EuclideanSpace ℂ n)‖ =
            ‖(U₁.orthogonalProjectionOnto x : EuclideanSpace ℂ n)‖ from L_U.norm_map _,
          show ‖(L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto x) : EuclideanSpace ℂ n)‖ =
            ‖((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto x : EuclideanSpace ℂ n)‖ from L'.norm_map _] }
  have hsurj : Function.Surjective f := fun y ↦ by
    let u₀ := L_U.symm (U₂.orthogonalProjectionOnto y)
    let v₀ := L'.symm ((W₂ ⊓ U₂ᗮ).orthogonalProjectionOnto y)
    have hp := hproj_add u₀ v₀
    refine ⟨⟨(u₀ : EuclideanSpace ℂ n) +
        v₀, W₁.add_mem (hU₁W₁ u₀.property) v₀.property.1⟩, Subtype.ext ?_⟩
    change (L_U (U₁.orthogonalProjectionOnto ((u₀ : EuclideanSpace ℂ n) + v₀)) :
        EuclideanSpace ℂ n) +
      L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto ((u₀ : EuclideanSpace ℂ n) + v₀)) = y
    rw [hp.1, hp.2, L_U.apply_symm_apply, L'.apply_symm_apply, ← hdecomp hU₂W₂ y]
  refine ⟨LinearIsometryEquiv.ofSurjective f hsurj, fun p hp w ↦ ?_⟩
  change p.2.toEuclideanLin ((L_U (U₁.orthogonalProjectionOnto w) : EuclideanSpace ℂ n) +
      L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto w)) =
    (L_U (U₁.orthogonalProjectionOnto (p.1.toEuclideanLin w)) : EuclideanSpace ℂ n) +
      L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto (p.1.toEuclideanLin w))
  rw [map_add, hL_U p hp, hL' p hp]
  have hpw : p.1.toEuclideanLin w = p.1.toEuclideanLin (U₁.orthogonalProjectionOnto w) +
      p.1.toEuclideanLin ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto w) := by
    rw [← map_add, ← hdecomp hU₁W₁ w]
  have hproj := hproj_add
    (⟨p.1.toEuclideanLin (U₁.orthogonalProjectionOnto w),
      hU₁_inv p hp _ (U₁.orthogonalProjectionOnto w).property⟩ : U₁)
    (⟨p.1.toEuclideanLin ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto w),
      hW₁'_inv p hp _ ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto w).property⟩ : ↥(W₁ ⊓ U₁ᗮ))
  rw [hpw, hproj.1, hproj.2]

private lemma exists_cyclic_subspace_intertwiner {𝒜 : Submodule ℂ (PairMat n)}
    (hone : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜)
    (hmul : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜)
    (hstar : ∀ p ∈ 𝒜, (star p.1, star p.2) ∈ 𝒜) (hinj : ∀ p ∈ 𝒜, p.1 = 0 → p.2 = 0)
    {W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ n)} (hpos : 0 < Module.finrank ℂ W₁)
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    (hW₂_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₂, p.2.toEuclideanLin w ∈ W₂)
    (htr : ∀ p ∈ 𝒜, (projMat W₁ * p.1).trace = (projMat W₂ * p.2).trace) :
    ∃ (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ n)) (_ : U₁ ≤ W₁) (_ : U₂ ≤ W₂)
      (_ : ∃ v ∈ U₁, v ≠ 0) (hU₁_inv : ∀ p ∈ 𝒜, ∀ u ∈ U₁, p.1.toEuclideanLin u ∈ U₁)
      (_ : ∀ p ∈ 𝒜, ∀ u ∈ U₂, p.2.toEuclideanLin u ∈ U₂) (L_U : U₁ ≃ₗᵢ[ℂ] U₂),
      ∀ p, ∀ hp : p ∈ 𝒜, ∀ u : U₁,
        p.2.toEuclideanLin (L_U u) = L_U ⟨p.1.toEuclideanLin u, hU₁_inv p hp u u.property⟩ := by
  have hzero_iff : ∀ z ∈ 𝒜, (∀ w ∈ W₁, z.1.toEuclideanLin w = 0) ↔
      (∀ w ∈ W₂, z.2.toEuclideanLin w = 0) := fun z hz ↦ by
    have hzz : (z.1ᴴ * z.1, z.2ᴴ * z.2) ∈ 𝒜 := by
      simpa [star_eq_conjTranspose] using hmul (star z.1, star z.2) (hstar z hz) z hz
    rw [← trace_projMat_conjTranspose_mul_eq_zero_iff W₁,
      ← trace_projMat_conjTranspose_mul_eq_zero_iff W₂, htr (z.1ᴴ * z.1, z.2ᴴ * z.2) hzz]
  let P : ℕ → Prop := fun k ↦ 0 < k ∧ ∃ q ∈ 𝒜, q.1 * q.1 = q.1 ∧ q.2 * q.2 = q.2 ∧
    star q.1 = q.1 ∧ star q.2 = q.2 ∧
    Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)) = k
  have hP_ex : ∃ k, P k := ⟨Module.finrank ℂ W₁, hpos, (1, 1), hone, Matrix.one_mul 1,
    Matrix.one_mul 1, star_one _, star_one _, by
      rw [show LinearMap.range ((1 : Matrix n n ℂ).toEuclideanLin.comp W₁.subtype) = W₁ by
        ext x; simp]⟩
  classical
  obtain ⟨hk₀_pos, p, hp_mem, hp_id1, hp_id2, hp_st1, hp_st2, hp_rk⟩ := Nat.find_spec hP_ex
  have hp_min : ∀ q ∈ 𝒜, q.1 * q.1 = q.1 → q.2 * q.2 = q.2 → star q.1 = q.1 → star q.2 = q.2 →
      0 < Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)) →
      Module.finrank ℂ (LinearMap.range (p.1.toEuclideanLin.comp W₁.subtype)) ≤
        Module.finrank ℂ (LinearMap.range (q.1.toEuclideanLin.comp W₁.subtype)) :=
    fun q hqm hq1 hq2 hqs1 hqs2 hqpos ↦
      hp_rk ▸ Nat.find_min' hP_ex ⟨hqpos, q, hqm, hq1, hq2, hqs1, hqs2, rfl⟩
  obtain ⟨⟨_, ⟨⟨w₁, hw₁⟩, rfl⟩⟩, hy_ne⟩ :=
    Module.finrank_pos_iff_exists_ne_zero.mp (hp_rk.symm ▸ hk₀_pos)
  have hpw₁_ne : p.1.toEuclideanLin w₁ ≠ 0 := fun h0 ↦ hy_ne (Subtype.ext h0)
  obtain ⟨w₂, hw₂, hpw₂_ne⟩ : ∃ w ∈ W₂, p.2.toEuclideanLin w ≠ 0 := by
    by_contra hno; push Not at hno; exact hpw₁_ne ((hzero_iff p hp_mem).mpr hno w₁ hw₁)
  let v₁ : EuclideanSpace ℂ n := ((‖p.1.toEuclideanLin w₁‖⁻¹ : ℝ) : ℂ) • p.1.toEuclideanLin w₁
  let v₂ : EuclideanSpace ℂ n := ((‖p.2.toEuclideanLin w₂‖⁻¹ : ℝ) : ℂ) • p.2.toEuclideanLin w₂
  have hv₁_W₁ : v₁ ∈ W₁ := W₁.smul_mem _ (hW₁_inv p hp_mem w₁ hw₁)
  have hv₂_W₂ : v₂ ∈ W₂ := W₂.smul_mem _ (hW₂_inv p hp_mem w₂ hw₂)
  have hv₁_norm : ‖v₁‖ = 1 := by
    simp [v₁, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpw₁_ne)]
  have hv₂_norm : ‖v₂‖ = 1 := by
    simp [v₂, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hpw₂_ne)]
  have hpv₁ : p.1.toEuclideanLin v₁ = v₁ := by
    simp only [v₁, map_smul, ← toEuclideanLin_mul_apply, hp_id1]
  have hpv₂ : p.2.toEuclideanLin v₂ = v₂ := by
    simp only [v₂, map_smul, ← toEuclideanLin_mul_apply, hp_id2]
  have hinner_eq : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜,
      ⟪a.1.toEuclideanLin v₁, b.1.toEuclideanLin v₁⟫_ℂ =
        ⟪a.2.toEuclideanLin v₂, b.2.toEuclideanLin v₂⟫_ℂ := fun a ha b hb ↦ by
    let s : PairMat n := (star a.1 * b.1, star a.2 * b.2)
    have hs_mem : s ∈ 𝒜 := hmul (star a.1, star a.2) (hstar a ha) b hb
    obtain ⟨c, hc₁⟩ := exists_scalar_of_minimal_proj hone hmul hstar hinj hW₁_inv
      hp_mem ⟨hp_id1, hp_id2⟩ ⟨hp_st1, hp_st2⟩ hp_min hs_mem
    have hz_mem : (p.1 * s.1 * p.1 - c • p.1, p.2 * s.2 * p.2 - c • p.2) ∈ 𝒜 :=
      𝒜.sub_mem (hmul _ (hmul p hp_mem s hs_mem) p hp_mem) (𝒜.smul_mem c hp_mem)
    have hc₂ : ∀ w ∈ W₂, (p.2 * s.2 * p.2).toEuclideanLin w = c • p.2.toEuclideanLin w := by
      have h1 : ∀ w ∈ W₁, (p.1 * s.1 * p.1 - c • p.1).toEuclideanLin w = 0 := fun w hw ↦ by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hc₁ w hw, sub_self]
      intro w hw; have h2 := (hzero_iff _ hz_mem).mp h1 w hw
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h2; exact h2
    have hcalc : ∀ (M₁ M₂ P : Matrix n n ℂ) (v : EuclideanSpace ℂ n),
        star P = P → P.toEuclideanLin v = v → ‖v‖ = 1 →
        (P * (star M₁ * M₂) * P).toEuclideanLin v = c • P.toEuclideanLin v →
        ⟪M₁.toEuclideanLin v, M₂.toEuclideanLin v⟫_ℂ = c := fun M₁ M₂ P v hPs hPv hvn hPc ↦ by
      calc ⟪M₁.toEuclideanLin v, M₂.toEuclideanLin v⟫_ℂ
          = ⟪M₁.toEuclideanLin (P.toEuclideanLin v), M₂.toEuclideanLin (P.toEuclideanLin v)⟫_ℂ :=
            by rw [hPv]
        _ = ⟪v, (P * (star M₁ * M₂) * P).toEuclideanLin v⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
            ← star_eq_conjTranspose, ← star_eq_conjTranspose, hPs]
          simp only [toEuclideanLin_mul_apply]
        _ = c := by rw [hPc, hPv, inner_smul_right, inner_self_eq_norm_sq_to_K, hvn]; simp
    exact (hcalc a.1 b.1 p.1 v₁ hp_st1 hpv₁ hv₁_norm (hc₁ v₁ hv₁_W₁)).trans
      (hcalc a.2 b.2 p.2 v₂ hp_st2 hpv₂ hv₂_norm (hc₂ v₂ hv₂_W₂)).symm
  obtain ⟨L_U, hL_U_apply⟩ := cyclic_intertwiner hinner_eq
  refine ⟨LinearMap.range (evalLeftLin 𝒜 v₁), LinearMap.range (evalRightLin 𝒜 v₂),
    fun _ ⟨a, ha⟩ ↦ ha ▸ hW₁_inv a.val a.property v₁ hv₁_W₁,
    fun _ ⟨a, ha⟩ ↦ ha ▸ hW₂_inv a.val a.property v₂ hv₂_W₂,
    ⟨v₁, ⟨⟨(1, 1), hone⟩, by simp [evalLeftLin]⟩, fun h0 ↦ by simp [h0] at hv₁_norm⟩,
    fun q hq _ ⟨a, ha⟩ ↦ ⟨⟨(q.1 * a.val.1, q.2 * a.val.2), hmul q hq a.val a.property⟩,
      ha ▸ toEuclideanLin_mul_apply q.1 a.val.1 v₁⟩,
    fun q hq _ ⟨a, ha⟩ ↦ ⟨⟨(q.1 * a.val.1, q.2 * a.val.2), hmul q hq a.val a.property⟩,
      ha ▸ toEuclideanLin_mul_apply q.2 a.val.2 v₂⟩, L_U, ?_⟩
  rintro q hq ⟨_, a, rfl⟩
  let qa : 𝒜 := ⟨(q.1 * a.val.1, q.2 * a.val.2), hmul q hq a.val a.property⟩
  have h1 : (⟨q.1.toEuclideanLin (evalLeftLin 𝒜 v₁ a),
      ⟨qa, toEuclideanLin_mul_apply q.1 a.val.1 v₁⟩⟩ : LinearMap.range (evalLeftLin 𝒜 v₁)) =
      ⟨evalLeftLin 𝒜 v₁ qa, ⟨qa, rfl⟩⟩ := Subtype.ext (toEuclideanLin_mul_apply q.1 a.val.1 v₁).symm
  rw [hL_U_apply a, h1, hL_U_apply qa]; exact (toEuclideanLin_mul_apply q.2 a.val.2 v₂).symm

private lemma mem_inf_orthogonal_of_invariant {W U : Submodule ℂ (EuclideanSpace ℂ n)}
    {M : Matrix n n ℂ} (hW : ∀ w ∈ W, M.toEuclideanLin w ∈ W)
    (hU : ∀ u ∈ U, (star M).toEuclideanLin u ∈ U) {w : EuclideanSpace ℂ n} (hw : w ∈ W ⊓ Uᗮ) :
    M.toEuclideanLin w ∈ W ⊓ Uᗮ :=
  ⟨hW w hw.1, (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ by
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← star_eq_conjTranspose]
    exact (Submodule.mem_orthogonal _ _).mp hw.2 _ (hU u hu)⟩

private lemma exists_intertwiner_on_subspaces {𝒜 : Submodule ℂ (PairMat n)}
    (hone : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜)
    (hmul : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜)
    (hstar : ∀ p ∈ 𝒜, (star p.1, star p.2) ∈ 𝒜) (hinj : ∀ p ∈ 𝒜, p.1 = 0 → p.2 = 0) :
    ∀ (d : ℕ) (W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ n)), Module.finrank ℂ W₁ = d →
      ∀ (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁),
      (∀ p ∈ 𝒜, ∀ w ∈ W₂, p.2.toEuclideanLin w ∈ W₂) →
      (∀ p ∈ 𝒜, (projMat W₁ * p.1).trace = (projMat W₂ * p.2).trace) →
      ∃ L : W₁ ≃ₗᵢ[ℂ] W₂, ∀ p, ∀ hp : p ∈ 𝒜, ∀ w : W₁,
        p.2.toEuclideanLin (L w) = L ⟨p.1.toEuclideanLin w, hW₁_inv p hp w w.property⟩ := by
  intro d; induction d using Nat.strongRecOn with
  | ind d ih =>
    intro W₁ W₂ hd hW₁_inv hW₂_inv htr
    have hdim_eq : Module.finrank ℂ W₁ = Module.finrank ℂ W₂ := Nat.cast_injective <| by
      rw [← trace_projMat_one, ← trace_projMat_one]; exact htr (1, 1) hone
    by_cases hd0 : d = 0
    · have hW₁_bot : W₁ = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hd0)
      have hW₂_bot : W₂ = ⊥ := Submodule.finrank_eq_zero.mp (hdim_eq.symm.trans (hd.trans hd0))
      exact ⟨LinearIsometryEquiv.ofEq W₁ W₂ (hW₁_bot.trans hW₂_bot.symm), fun _ _ w ↦ by
        simp [(Submodule.mem_bot ℂ).mp (hW₁_bot ▸ w.property : (w : EuclideanSpace ℂ n) ∈ ⊥)]⟩
    · obtain ⟨U₁, U₂, hU₁W₁, hU₂W₂, ⟨v₁, hv₁_U₁, hv₁_ne⟩, hU₁_inv, hU₂_inv, L_U, hL_U⟩ :=
        exists_cyclic_subspace_intertwiner hone hmul hstar hinj
          (hd.symm ▸ Nat.pos_of_ne_zero hd0) hW₁_inv hW₂_inv htr
      have hW₁'_inv : ∀ q ∈ 𝒜, ∀ w ∈ W₁ ⊓ U₁ᗮ, q.1.toEuclideanLin w ∈ W₁ ⊓ U₁ᗮ := fun q hq _ hw ↦
        mem_inf_orthogonal_of_invariant (hW₁_inv q hq)
          (hU₁_inv (star q.1, star q.2) (hstar q hq)) hw
      have hW₂'_inv : ∀ q ∈ 𝒜, ∀ w ∈ W₂ ⊓ U₂ᗮ, q.2.toEuclideanLin w ∈ W₂ ⊓ U₂ᗮ := fun q hq _ hw ↦
        mem_inf_orthogonal_of_invariant (hW₂_inv q hq)
          (hU₂_inv (star q.1, star q.2) (hstar q hq)) hw
      have htr_W' : ∀ q ∈ 𝒜, (projMat (W₁ ⊓ U₁ᗮ) * q.1).trace =
          (projMat (W₂ ⊓ U₂ᗮ) * q.2).trace := fun q hq ↦ by
        have h1 := htr q hq
        rw [projMat_sub_inf_orthogonal hU₁W₁, projMat_sub_inf_orthogonal hU₂W₂, Matrix.add_mul,
          Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
          trace_projMat_eq_of_intertwiner hU₁_inv L_U hL_U hq] at h1
        exact add_left_cancel h1
      have hW₁'_lt : Module.finrank ℂ ↥(W₁ ⊓ U₁ᗮ) < d := hd ▸
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦ hv₁_ne <|
          inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
            (show v₁ ∈ W₁ ⊓ U₁ᗮ by rw [heq]; exact hU₁W₁ hv₁_U₁).2 v₁ hv₁_U₁))
      obtain ⟨L', hL'⟩ := ih _ hW₁'_lt (W₁ ⊓ U₁ᗮ) (W₂ ⊓ U₂ᗮ) rfl hW₁'_inv hW₂'_inv htr_W'
      exact glue_intertwiners hU₁W₁ hU₂W₂ hW₁_inv hU₁_inv hW₁'_inv L_U L' hL_U hL'

/-- **Specht's criterion (1940)** for unitary similarity of complex square matrices: `A` and `B`
are unitarily similar if and only if every binary star-word `W(A, Aᴴ)` has the same trace as
`W(B, Bᴴ)`. -/
theorem exists_mem_unitaryGroup_conj_eq_iff_forall_trace_evalStarWord (A B : Matrix n n ℂ) :
    (∃ U ∈ unitaryGroup n ℂ, U * A * Uᴴ = B) ↔
      ∀ w : FreeMonoid Bool, (evalStarWord A w).trace = (evalStarWord B w).trace := by
  refine ⟨fun ⟨U, hU, hUB⟩ w ↦ hUB ▸ (trace_evalStarWord_conj_unitary hU A w).symm, fun htr ↦ ?_⟩
  let 𝒜 : Submodule ℂ (PairMat n) :=
    Submodule.span ℂ (Set.range fun w : FreeMonoid Bool ↦ (evalStarWord A w, evalStarWord B w))
  obtain ⟨hone, hAB, hmul, hstar⟩ := mem_starWordSpan_closed A B
  have htr_𝒜 : ∀ p ∈ 𝒜, p.1.trace = p.2.trace := fun p hp ↦
    Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ htr w) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun c _ _ hx ↦ by simp [hx]) hp
  have hinj : ∀ p ∈ 𝒜, p.1 = 0 → p.2 = 0 := fun p hp hp1 ↦ by
    have hpp : (p.1ᴴ * p.1, p.2ᴴ * p.2) ∈ 𝒜 := by
      simpa [star_eq_conjTranspose] using hmul (star p.1, star p.2) (hstar p hp) p hp
    have h0 : (p.2ᴴ * p.2).trace = 0 := by
      rw [← htr_𝒜 _ hpp, hp1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero]
    have htop := (trace_projMat_conjTranspose_mul_eq_zero_iff ⊤ p.2).mp
      (by rwa [projMat_top, Matrix.one_mul])
    exact Matrix.toEuclideanLin.injective (LinearMap.ext fun w ↦ by
      rw [htop w Submodule.mem_top, map_zero, LinearMap.zero_apply])
  obtain ⟨L, hL⟩ := exists_intertwiner_on_subspaces hone hmul hstar hinj
    (Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ n))) ⊤ ⊤ rfl
    (fun _ _ _ _ ↦ Submodule.mem_top) (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun p hp ↦ by rw [projMat_top, Matrix.one_mul, Matrix.one_mul]; exact htr_𝒜 p hp)
  let eTop := LinearIsometryEquiv.ofTop (E := EuclideanSpace ℂ n) (R := ℂ) ⊤ rfl
  obtain ⟨U, hUg⟩ :=
    UnitaryGroup.toLinearIsometryEquiv.surjective (eTop.symm.trans (L.trans eTop))
  have hUA : U.val * A = B * U.val := Matrix.toEuclideanLin.injective <| by
    ext x i
    have hU_ap (y : EuclideanSpace ℂ n) :
        U.val.toEuclideanLin y = (L ⟨y, Submodule.mem_top⟩).val := by
      have hy : eTop.symm y = ⟨y, Submodule.mem_top⟩ := Subtype.ext rfl
      simpa [hy, eTop, UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply] using
        LinearIsometryEquiv.congr_fun hUg y
    have h2 : B.toEuclideanLin (U.val.toEuclideanLin x) =
        U.val.toEuclideanLin (A.toEuclideanLin x) := by
      rw [hU_ap, hU_ap]; exact hL (A, B) hAB ⟨x, Submodule.mem_top⟩
    simpa [toEuclideanLin_mul_apply] using congrFun (congrArg WithLp.ofLp h2.symm) i
  exact ⟨U.val, U.property, by rw [hUA, Matrix.mul_assoc, ← star_eq_conjTranspose,
    Unitary.mul_star_self_of_mem U.property, Matrix.mul_one]⟩

end Specht

section Pearcy

/-- **Pearcy's finite-degree unitary-similarity criterion (1962)**: complex $n \times n$ matrices
`A` and `B` are unitarily similar if and only if
`(evalStarWord A w).trace = (evalStarWord B w).trace` for every binary star-word `w` of length at
most `2 * (Fintype.card n) ^ 2`. -/
theorem exists_mem_unitaryGroup_conj_eq_iff_forall_trace_evalStarWord_le
    {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    (∃ U ∈ unitaryGroup n ℂ, U * A * Uᴴ = B) ↔
      ∀ w : FreeMonoid Bool, w.toList.length ≤ 2 * (Fintype.card n) ^ 2 →
        (evalStarWord A w).trace = (evalStarWord B w).trace := by
  rw [exists_mem_unitaryGroup_conj_eq_iff_forall_trace_evalStarWord]
  refine ⟨fun h w _ ↦ h w, fun hle ↦ ?_⟩
  let pair : FreeMonoid Bool → PairMat n := fun w ↦ (evalStarWord A w, evalStarWord B w)
  let V : ℕ → Submodule ℂ (PairMat n) := fun k ↦
    Submodule.span ℂ { p : PairMat n | ∃ w : FreeMonoid Bool, w.toList.length ≤ k ∧ p = pair w }
  have hV_mono : ∀ {k m : ℕ}, k ≤ m → V k ≤ V m := fun hkm ↦
    Submodule.span_mono fun _ ⟨w, hw, hp⟩ ↦ ⟨w, hw.trans hkm, hp⟩
  let D : ℕ := 2 * (Fintype.card n) ^ 2
  have hfinrank_D : Module.finrank ℂ (PairMat n) = D := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one]
    simp [D, sq, two_mul]
  obtain ⟨k, hkD, hk_stab⟩ : ∃ k ≤ D, V (k + 1) ≤ V k := by
    by_contra hno; push Not at hno
    have hlt : ∀ j ≤ D + 1, j ≤ Module.finrank ℂ (V j) := fun j ↦ by
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj; have hprev := ih (by omega)
        have hstrict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
          (hV_mono (Nat.le_add_right j 1)) fun heq ↦ hno j (by omega) (le_of_eq heq.symm))
        omega
    have h1 := hlt (D + 1) le_rfl; have h2 := (Submodule.finrank_le (V (D + 1))).trans hfinrank_D.le
    omega
  have hall_le : ∀ m : ℕ, V m ≤ V k := fun m ↦ by
    induction m with
    | zero => exact hV_mono (Nat.zero_le k)
    | succ m ih =>
      refine Submodule.span_le.mpr ?_; rintro _ ⟨w, hw, rfl⟩
      rcases hw_list : w.toList with _ | ⟨b, l⟩
      · exact (show w = 1 by rw [← FreeMonoid.ofList_toList w, hw_list]; rfl) ▸
          Submodule.subset_span ⟨1, Nat.zero_le k, rfl⟩
      · let w' : FreeMonoid Bool := FreeMonoid.ofList l
        have hw_eq : w = FreeMonoid.of b * w' := by
          rw [← FreeMonoid.ofList_toList w, hw_list, FreeMonoid.ofList_cons]
        have hw'_mem : pair w' ∈ V k := ih (Submodule.subset_span ⟨w', by
          rw [hw_list, List.length_cons] at hw; simpa [w'] using Nat.le_of_succ_le_succ hw, rfl⟩)
        have h0 : ((0 : Matrix n n ℂ), (0 : Matrix n n ℂ)) ∈ V (k + 1) := (V (k + 1)).zero_mem
        have hmul_mem : ∀ q ∈ V k, ((evalStarWord A (FreeMonoid.of b)) * q.1,
            (evalStarWord B (FreeMonoid.of b)) * q.2) ∈ V (k + 1) := fun q hq ↦ by
          refine Submodule.span_induction ?_
            (by simpa only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero] using h0)
            (fun _ _ _ _ hx hy ↦ by simpa [Matrix.mul_add] using (V (k + 1)).add_mem hx hy)
            (fun c _ _ hx ↦ by simpa [Matrix.mul_smul] using (V (k + 1)).smul_mem c hx) hq
          rintro _ ⟨u, hu, rfl⟩
          refine Submodule.subset_span ⟨FreeMonoid.of b * u, ?_, by simp [pair]⟩
          simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]; omega
        rw [hw_eq]; exact hk_stab (by simpa [pair] using hmul_mem (pair w') hw'_mem)
  have htr_VD : ∀ p ∈ V D, p.1.trace = p.2.trace := fun p hp ↦
    Submodule.span_induction (fun _ ⟨w, hw, hp'⟩ ↦ hp' ▸ hle w hw) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun c _ _ hx ↦ by simp [hx]) hp
  exact fun w ↦ htr_VD (pair w)
    (hV_mono hkD (hall_le w.toList.length (Submodule.subset_span ⟨w, le_rfl, rfl⟩)))

end Pearcy

section Murnaghan

private def upper2 (a₁ a₂ a₄ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then a₁ else if i = 0 ∧ j = 1 then a₂ else if i = 1 ∧ j = 1 then a₄ else 0

private lemma fin_two_upper_conj_same_diag {a₁ a₂ a₄ b₂ : ℂ} (hnorm : ‖a₂‖ = ‖b₂‖) :
    ∃ V ∈ unitaryGroup (Fin 2) ℂ, V * upper2 a₁ a₂ a₄ * Vᴴ = upper2 a₁ b₂ a₄ := by
  let u : ℂ := if a₂ = 0 then 1 else b₂ / a₂
  have hu_norm : ‖u‖ = 1 := by by_cases ha : a₂ = 0 <;> [simp [u, ha];
    simp [u, ha, norm_ne_zero_iff.mp (hnorm ▸ norm_ne_zero_iff.mpr ha : ‖b₂‖ ≠ 0), hnorm]]
  have hu_conj : u * conj u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
  have hu_a₂ : u * a₂ = b₂ := by by_cases ha : a₂ = 0 <;> [simp [u, ha,
    norm_eq_zero.mp (by rw [← hnorm, ha, norm_zero])]; simp [u, ha, div_mul_cancel₀ _ ha]]
  let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i : Fin 2 ↦ if i = 0 then u else 1
  refine ⟨V, (mem_unitaryGroup_iff).mpr (by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, hu_conj]), ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [V, upper2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one,
      one_ne_zero, and_self, and_false, false_and, ↓reduceIte, zero_mul, map_zero, mul_zero,
      add_zero, zero_add, one_mul, mul_one, map_one, Complex.star_def]
  · linear_combination a₁ * hu_conj
  · exact hu_a₂

private lemma fin_two_upper_swap_diag {a₁ a₂ a₄ : ℂ} (hne : a₁ ≠ a₄) :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℂ) (a₂' : ℂ), W ∈ unitaryGroup (Fin 2) ℂ ∧
      W * upper2 a₁ a₂ a₄ * Wᴴ = upper2 a₄ a₂' a₁ := by
  let rsq : ℝ := ‖a₂‖ ^ 2 + ‖a₁ - a₄‖ ^ 2
  have hrsq_pos : 0 < rsq := by
    linarith [sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)), sq_nonneg ‖a₂‖]
  let r : ℝ := Real.sqrt rsq
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hrsq_pos)
  have hr_sq : ((r : ℂ) ^ 2) = (rsq : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hrsq_pos.le]
  let c : ℂ := (-a₂) / (r : ℂ); let s : ℂ := (a₁ - a₄) / (r : ℂ)
  have hcs_sum : conj c * c + conj s * s = 1 := by
    have hdiv : ∀ z : ℂ, conj (z / (r : ℂ)) * (z / (r : ℂ)) = ((‖z‖ ^ 2 : ℝ) : ℂ) / (rsq : ℂ) :=
      fun z ↦ by simp only [map_div₀, Complex.conj_ofReal]; rw [div_mul_div_comm, ← sq, hr_sq,
        Complex.conj_mul', Complex.ofReal_pow]
    rw [show conj c * c = ((‖a₂‖ ^ 2 : ℝ) : ℂ) / (rsq : ℂ) by simpa [c] using hdiv (-a₂),
      hdiv (a₁ - a₄), ← add_div, ← Complex.ofReal_add]
    exact div_self (Complex.ofReal_ne_zero.mpr hrsq_pos.ne')
  have hsc_sum : c * conj c + s * conj s = 1 := by rw [mul_comm c, mul_comm s, hcs_sum]
  let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j : Fin 2 ↦
    if i = 0 ∧ j = 0 then conj c else if i = 0 ∧ j = 1 then conj s
    else if i = 1 ∧ j = 0 then -s else c
  have hW_mem : W ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [W, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.of_apply,
        Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ↓reduceIte, Complex.star_def, starRingEnd_self_apply,
        map_neg, mul_neg, neg_mul, neg_neg]
    · exact hcs_sum
    · ring
    · ring
    · linear_combination hsc_sum
  have heig : a₁ * c + a₂ * s = a₄ * c := by simp only [c, s]; field_simp [hr_ne]; ring
  have hconj_c_s : a₂ * s * conj c = -(a₁ - a₄) * (c * conj c) := by
    simp only [c, s]; field_simp [hr_ne]
  refine ⟨W, (W * upper2 a₁ a₂ a₄ * Wᴴ) 0 1, hW_mem, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply,
      W, upper2, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, add_zero, Complex.star_def,
      starRingEnd_self_apply, map_neg]
  · linear_combination conj c * heig + a₄ * hcs_sum
  · linear_combination -s * heig
  · linear_combination -hconj_c_s + a₁ * hsc_sum

/-- **Murnaghan's $2 \times 2$ unitary-similarity criterion (1954)**: two $2 \times 2$ complex
matrices `A` and `B` are unitarily similar if and only if they share the three traces
$\mathrm{tr}(A)$, $\mathrm{tr}(A^2)$, and $\mathrm{tr}(A^{\mathrm{H}} A)$. -/
theorem exists_mem_unitaryGroup_conj_eq_fin_two_iff (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (∃ U ∈ unitaryGroup (Fin 2) ℂ, U * A * Uᴴ = B) ↔
      A.trace = B.trace ∧ (A ^ 2).trace = (B ^ 2).trace ∧ (Aᴴ * A).trace = (Bᴴ * B).trace := by
  have hconj3 : ∀ {U X : Matrix (Fin 2) (Fin 2) ℂ}, U ∈ unitaryGroup (Fin 2) ℂ →
      (U * X * Uᴴ).trace = X.trace ∧ ((U * X * Uᴴ) ^ 2).trace = (X ^ 2).trace ∧
      ((U * X * Uᴴ)ᴴ * (U * X * Uᴴ)).trace = (Xᴴ * X).trace := fun {U X} hU ↦
    ⟨trace_evalStarWord_conj_unitary hU X (FreeMonoid.of false),
      by rw [← evalStarWord_sq, ← evalStarWord_sq]
         exact trace_evalStarWord_conj_unitary hU X (FreeMonoid.of false * FreeMonoid.of false),
      by simpa [evalStarWord_star_mul_self, star_eq_conjTranspose] using
           trace_evalStarWord_conj_unitary hU X (FreeMonoid.of true * FreeMonoid.of false)⟩
  refine ⟨fun ⟨U, hU, hUB⟩ ↦ hUB ▸ ⟨(hconj3 hU).1.symm, (hconj3 hU).2.1.symm, (hconj3 hU).2.2.symm⟩,
    fun ⟨htr1, htr2, htr3⟩ ↦ ?_⟩
  obtain ⟨U₁, hU₁, hT₁⟩ := exists_mem_unitaryGroup_isUpperTriangular A
  obtain ⟨U₂, hU₂, hT₂⟩ := exists_mem_unitaryGroup_isUpperTriangular B
  set T₁ := star U₁ * A * U₁; set T₂ := star U₂ * B * U₂; have h01 : (0 : Fin 2) < 1 := by decide
  set a₁ := T₁ 0 0; set a₂ := T₁ 0 1; set a₄ := T₁ 1 1
  set b₁ := T₂ 0 0; set b₂ := T₂ 0 1; set b₄ := T₂ 1 1
  have hT₁_eq : T₁ = upper2 a₁ a₂ a₄ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper2, a₁, a₂, a₄, hT₁ h01]
  have hT₂_eq : T₂ = upper2 b₁ b₂ b₄ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upper2, b₁, b₂, b₄, hT₂ h01]
  have hss (U X : Matrix (Fin 2) (Fin 2) ℂ) : star U * X * (star U)ᴴ = star U * X * U := by
    rw [← star_eq_conjTranspose, star_star]
  obtain ⟨h1A, h2A, h3A⟩ := hss U₁ A ▸ hconj3 (X := A) (Unitary.star_mem hU₁)
  obtain ⟨h1B, h2B, h3B⟩ := hss U₂ B ▸ hconj3 (X := B) (Unitary.star_mem hU₂)
  have hT_tr1 : T₁.trace = T₂.trace := h1A.trans (htr1.trans h1B.symm)
  have hT_tr2 : (T₁ ^ 2).trace = (T₂ ^ 2).trace := h2A.trans (htr2.trans h2B.symm)
  have hT_tr3 : (T₁ᴴ * T₁).trace = (T₂ᴴ * T₂).trace := h3A.trans (htr3.trans h3B.symm)
  rw [hT₁_eq, hT₂_eq] at hT_tr1 hT_tr2 hT_tr3
  have hup_tr : ∀ x₁ x₂ x₄ : ℂ,
      (upper2 x₁ x₂ x₄).trace = x₁ + x₄ ∧ ((upper2 x₁ x₂ x₄) ^ 2).trace = x₁ ^ 2 + x₄ ^ 2 ∧
      ((upper2 x₁ x₂ x₄)ᴴ * upper2 x₁ x₂ x₄).trace =
        ((‖x₁‖ ^ 2 + ‖x₂‖ ^ 2 + ‖x₄‖ ^ 2 : ℝ) : ℂ) := fun x₁ x₂ x₄ ↦ by
    refine ⟨by simp [upper2, Matrix.trace, Fin.sum_univ_two],
      by simp [upper2, Matrix.trace, Fin.sum_univ_two, sq, Matrix.mul_apply], ?_⟩
    simp only [upper2, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, ↓reduceIte, Complex.star_def, Complex.conj_mul',
      norm_zero, Complex.ofReal_zero, Complex.ofReal_add, Complex.ofReal_pow]; ring
  have hsum : a₁ + a₄ = b₁ + b₄ := (hup_tr a₁ a₂ a₄).1.symm.trans (hT_tr1.trans (hup_tr b₁ b₂ b₄).1)
  have hsq : a₁ ^ 2 + a₄ ^ 2 = b₁ ^ 2 + b₄ ^ 2 :=
    (hup_tr a₁ a₂ a₄).2.1.symm.trans (hT_tr2.trans (hup_tr b₁ b₂ b₄).2.1)
  have hfactor : (a₁ - b₁) * (a₁ - b₄) = 0 := by
    have hprod : a₁ * a₄ = b₁ * b₄ := mul_left_cancel₀ two_ne_zero
      (by linear_combination (a₁ + a₄ + b₁ + b₄) * hsum - hsq)
    linear_combination a₁ * hsum - hprod
  have hnorm_sum : ‖a₁‖ ^ 2 + ‖a₂‖ ^ 2 + ‖a₄‖ ^ 2 = ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₄‖ ^ 2 :=
    Complex.ofReal_injective ((hup_tr a₁ a₂ a₄).2.2.symm.trans (hT_tr3.trans (hup_tr b₁ b₂ b₄).2.2))
  obtain ⟨V, hV, hVT⟩ : ∃ V ∈ unitaryGroup (Fin 2) ℂ, V * T₁ * Vᴴ = T₂ := by
    rw [hT₁_eq, hT₂_eq]; by_cases hd0 : a₁ = b₁
    · have hd1 : a₄ = b₄ := by linear_combination hsum - hd0
      rw [hd0, hd1] at hnorm_sum ⊢; exact fin_two_upper_conj_same_diag
        ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
    · have h0 : a₁ = b₄ :=
        sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hd0))
      have h1 : a₄ = b₁ := by linear_combination hsum - h0
      obtain ⟨W, a₂', hW, hWT⟩ := fin_two_upper_swap_diag (a₂ := a₂) (fun heq ↦ hd0 (heq.trans h1))
      have hnorm' : ‖a₂'‖ = ‖b₂‖ := by
        have hs' := Complex.ofReal_injective ((hup_tr a₄ a₂' a₁).2.2.symm.trans
          ((hWT ▸ (hconj3 hW).2.2).trans (hT_tr3.trans (hup_tr b₁ b₂ b₄).2.2)))
        rw [h0, h1] at hs'; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
      obtain ⟨V, hV, hVT⟩ := fin_two_upper_conj_same_diag (a₁ := a₄) (a₄ := a₁) hnorm'
      exact ⟨V * W, Submonoid.mul_mem _ hV hW, by
        rw [show (V * W) * upper2 a₁ a₂ a₄ * (V * W)ᴴ = V * (W * upper2 a₁ a₂ a₄ * Wᴴ) * Vᴴ by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc], hWT, hVT, h1, h0]⟩
  refine ⟨U₂ * V * star U₁,
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hU₂ hV) (Unitary.star_mem hU₁), ?_⟩
  rw [show (U₂ * V * star U₁)ᴴ = U₁ * Vᴴ * star U₂ by
      rw [← star_eq_conjTranspose, star_mul, star_mul, star_star, star_eq_conjTranspose,
        Matrix.mul_assoc],
    show U₂ * V * star U₁ * A * (U₁ * Vᴴ * star U₂) = U₂ * (V * T₁ * Vᴴ) * star U₂ by
      simp only [T₁, Matrix.mul_assoc], hVT,
    show U₂ * T₂ * star U₂ = (U₂ * star U₂) * B * (U₂ * star U₂) by simp [T₂, Matrix.mul_assoc],
    Unitary.mul_star_self_of_mem hU₂, Matrix.one_mul, Matrix.mul_one]

/-- Positive nontrivial $2 \times 2$ witness: the nilpotent Jordan block $E_{0,1}$ is unitarily
similar to its transpose $E_{1,0}$ via Murnaghan's three-trace criterion. -/
theorem exists_mem_unitaryGroup_conj_eq_single_zero_one_fin_two :
    ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      U * Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) * Uᴴ =
        Matrix.of (fun i j : Fin 2 ↦ if i = 1 ∧ j = 0 then (1 : ℂ) else 0) := by
  rw [exists_mem_unitaryGroup_conj_eq_fin_two_iff]
  refine ⟨by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        zero_ne_one, one_ne_zero, and_false, false_and, ↓reduceIte],
    by simp [Matrix.trace, Fin.sum_univ_two, sq, Matrix.mul_apply],
    by simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply]⟩

/-- Negative nontrivial $2 \times 2$ witness: the nilpotent Jordan block $E_{0,1}$ and the zero
matrix share $\mathrm{tr}(A) = 0$ and $\mathrm{tr}(A^2) = 0$, yet are not unitarily similar
because $\mathrm{tr}(E_{0,1}^{\mathrm{H}} E_{0,1}) = 1 \neq 0$. -/
theorem not_exists_mem_unitaryGroup_conj_eq_single_zero_one_zero_fin_two :
    ¬ ∃ U ∈ unitaryGroup (Fin 2) ℂ,
      U * Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) * Uᴴ =
        (0 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [exists_mem_unitaryGroup_conj_eq_fin_two_iff]; rintro ⟨_, _, h3⟩
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, Matrix.conjTranspose_apply] at h3

end Murnaghan

end Matrix

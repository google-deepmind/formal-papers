module

public import PaperLib.Analysis.Matrix.UnitarySimilarity

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Simultaneous Unitary Similarity of Matrix Families: Specht–Procesi and Pearcy Criteria

Indexed family star-word evaluation on `FreeMonoid (ι × Bool)` in arbitrary star-monoids,
simultaneous unitary similarity of indexed matrix families `A, B: ι → Matrix n n R`, the
Specht–Procesi–Cowen–Douglas and Pearcy $2n^2$ trace-word criteria over `ℂ` for arbitrary (possibly
infinite or empty) index types `ι`, the self-adjoint family reduction to plain index-word traces,
and $2 \times 2$ non-commuting and pairwise-versus-simultaneous witnesses.

## Main declarations

- `Matrix.evalFamilyStarWord`, `Matrix.evalFamilyStarWord_def`, and equivariance/bridge lemmas
.
- `Matrix.AreUnitarilySimilarFamily`, `Matrix.areUnitarilySimilarFamily_def`, intertwining
  characterizations, and `Matrix.equivalence_areUnitarilySimilarFamily`
.
- `Matrix.areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord` and
  `Matrix.areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord_le`
.
- `Matrix.areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isSelfAdjoint` and
  `Matrix.areUnitarilySimilarFamily_iff_forall_trace_list_prod_le_of_isSelfAdjoint`
.
- `Matrix.exists_noncommuting_projections_areUnitarilySimilarFamily_fin_two` and
  `Matrix.exists_pairwise_unitarilySimilar_not_areUnitarilySimilarFamily_fin_two`
.

## References

* Kate Howell, Rongwei Yang, *The Characteristic Polynomial of Projections*, arXiv:2306.12613
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ComplexConjugate

namespace Matrix

section FamilyStarWords

/-- Evaluation of an indexed family star-word `w : FreeMonoid (ι × Bool)` in `(A i, star (A i))`
inside any star-monoid `R`, mapping `(i, false) ↦ A i` and `(i, true) ↦ star (A i)`. -/
def evalFamilyStarWord {R ι : Type*} [Monoid R] [Star R] (A : ι → R) :
    FreeMonoid (ι × Bool) →* R :=
  FreeMonoid.lift fun p ↦ cond p.2 (star (A p.1)) (A p.1)

/-- Definitional expansion of `Matrix.evalFamilyStarWord`. -/
lemma evalFamilyStarWord_def {R ι : Type*} [Monoid R] [Star R] (A : ι → R) :
    evalFamilyStarWord A = FreeMonoid.lift fun p ↦ cond p.2 (star (A p.1)) (A p.1) := by rfl

@[simp, grind =] theorem evalFamilyStarWord_one {R ι : Type*} [Monoid R] [Star R] (A : ι → R) :
    evalFamilyStarWord A 1 = 1 := map_one _

@[simp, grind =] theorem evalFamilyStarWord_mul {R ι : Type*} [Monoid R] [Star R] (A : ι → R)
    (w₁ w₂ : FreeMonoid (ι × Bool)) :
    evalFamilyStarWord A (w₁ * w₂) = evalFamilyStarWord A w₁ * evalFamilyStarWord A w₂ :=
  map_mul _ _ _

@[simp, grind =] theorem evalFamilyStarWord_of_false {R ι : Type*} [Monoid R] [Star R] (A : ι → R)
    (i : ι) : evalFamilyStarWord A (FreeMonoid.of (i, false)) = A i := by rfl

@[simp, grind =] theorem evalFamilyStarWord_of_true {R ι : Type*} [Monoid R] [Star R] (A : ι → R)
    (i : ι) : evalFamilyStarWord A (FreeMonoid.of (i, true)) = star (A i) := by rfl

/-- Evaluating a single-element binary star-word in `A i` agrees with `evalFamilyStarWord` along
the canonical letter embedding `b ↦ (i, b)`. -/
theorem evalStarWord_eq_evalFamilyStarWord_map {R ι : Type*} [Monoid R] [Star R] (A : ι → R)
    (i : ι) (w : FreeMonoid Bool) :
    evalStarWord (A i) w = evalFamilyStarWord A (FreeMonoid.map (fun b ↦ (i, b)) w) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of b => cases b <;> simp
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Reindexing an indexed family along `f : κ → ι` corresponds to mapping the index component of
every letter in `FreeMonoid (κ × Bool)`. -/
theorem evalFamilyStarWord_comp {R ι κ : Type*} [Monoid R] [Star R] (A : ι → R) (f : κ → ι)
    (w : FreeMonoid (κ × Bool)) : evalFamilyStarWord (A ∘ f) w =
      evalFamilyStarWord A (FreeMonoid.map (fun p ↦ (f p.1, p.2)) w) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of p => rcases p with ⟨_, _ | _⟩ <;> simp
  | mul _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Evaluating the unstarred family word lifted from `l : List ι` yields `(l.map A).prod`. -/
theorem evalFamilyStarWord_ofList_false {R ι : Type*} [Monoid R] [Star R] (A : ι → R)
    (l : List ι) :
    evalFamilyStarWord A (FreeMonoid.ofList (l.map fun i ↦ (i, false))) = (l.map A).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, FreeMonoid.ofList_cons, evalFamilyStarWord_mul,
      evalFamilyStarWord_of_false, List.map_cons, List.prod_cons, ih]

/-- For a family of self-adjoint elements, every family star-word evaluates to the product along
its underlying sequence of indices. -/
theorem evalFamilyStarWord_eq_prod_map_of_isSelfAdjoint {R ι : Type*} [Monoid R] [Star R]
    {A : ι → R} (hA : ∀ i, IsSelfAdjoint (A i)) (w : FreeMonoid (ι × Bool)) :
    evalFamilyStarWord A w = ((w.toList.map Prod.fst).map A).prod := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of p => rcases p with ⟨i, _ | _⟩ <;> simp [(hA i).star_eq]
  | mul _ _ ih₁ ih₂ =>
    rw [evalFamilyStarWord_mul, ih₁, ih₂, FreeMonoid.toList_mul, List.map_append, List.map_append,
      List.prod_append]

/-- The `star` of a family star-word evaluation equals evaluation on the reversed bit-flipped
word. -/
theorem star_evalFamilyStarWord {R ι : Type*} [Monoid R] [StarMul R] (A : ι → R)
    (w : FreeMonoid (ι × Bool)) : star (evalFamilyStarWord A w) =
      evalFamilyStarWord A (FreeMonoid.ofList (w.toList.reverse.map fun p ↦ (p.1, !p.2))) := by
  induction w using FreeMonoid.inductionOn with
  | one => simp
  | of p => rcases p with ⟨_, _ | _⟩ <;> simp
  | mul _ _ ih₁ ih₂ =>
    rw [evalFamilyStarWord_mul, star_mul, ih₁, ih₂, FreeMonoid.toList_mul, List.reverse_append,
      List.map_append, FreeMonoid.ofList_append, evalFamilyStarWord_mul]

/-- Simultaneous unitary conjugation commutes with family star-word evaluation in any `StarMul`
monoid. -/
theorem evalFamilyStarWord_conj_unitary {R ι : Type*} [Monoid R] [StarMul R] {U : R}
    (hU : U ∈ unitary R) (A : ι → R) (w : FreeMonoid (ι × Bool)) :
    evalFamilyStarWord (fun i ↦ U * A i * star U) w = U * evalFamilyStarWord A w * star U := by
  induction w using FreeMonoid.inductionOn with
  | one => simp [Unitary.mul_star_self_of_mem hU]
  | of p => rcases p with ⟨_, _ | _⟩ <;> simp [mul_assoc]
  | mul _ _ ih₁ ih₂ =>
    rw [evalFamilyStarWord_mul, evalFamilyStarWord_mul, ih₁, ih₂]; simp only [mul_assoc]
    rw [← mul_assoc (star U) U, Unitary.star_mul_self_of_mem hU, one_mul]

/-- Over a commutative star-ring, the trace of every family star-word is invariant under
simultaneous unitary conjugation. -/
theorem trace_evalFamilyStarWord_conj_unitary {R ι n : Type*} [Fintype n] [DecidableEq n]
    [CommRing R] [StarRing R] {U : Matrix n n R} (hU : U ∈ unitaryGroup n R)
    (A : ι → Matrix n n R) (w : FreeMonoid (ι × Bool)) :
    (evalFamilyStarWord (fun i ↦ U * A i * Uᴴ) w).trace = (evalFamilyStarWord A w).trace := by
  rw [show (fun i ↦ U * A i * Uᴴ) = fun i ↦ U * A i * star U by rfl,
    evalFamilyStarWord_conj_unitary hU, trace_mul_cycle, Unitary.star_mul_self_of_mem hU,
    Matrix.one_mul]

end FamilyStarWords

section SimultaneousUnitarySimilarity

variable {R ι κ n : Type*} [Fintype n] [DecidableEq n] [CommRing R] [StarRing R]

/-- Two indexed matrix families `A, B : ι → Matrix n n R` over a commutative star-ring are
simultaneously unitarily similar if a single unitary matrix `U ∈ unitaryGroup n R` satisfies
`U * A i * Uᴴ = B i` for every index `i : ι`. -/
def AreUnitarilySimilarFamily (A B : ι → Matrix n n R) : Prop :=
  ∃ U ∈ unitaryGroup n R, ∀ i, U * A i * Uᴴ = B i

/-- Definitional expansion of `Matrix.AreUnitarilySimilarFamily`. -/
lemma areUnitarilySimilarFamily_def (A B : ι → Matrix n n R) :
    AreUnitarilySimilarFamily A B ↔ ∃ U ∈ unitaryGroup n R, ∀ i, U * A i * Uᴴ = B i :=
  Iff.rfl

/-- Intertwining characterization of simultaneous unitary similarity: `U * A i * Uᴴ = B i` for all
`i` is equivalent to `U * A i = B i * U` for all `i`. -/
theorem areUnitarilySimilarFamily_iff_exists_unitary_mul_eq (A B : ι → Matrix n n R) :
    AreUnitarilySimilarFamily A B ↔ ∃ U ∈ unitaryGroup n R, ∀ i, U * A i = B i * U := by
  refine ⟨fun ⟨U, hU, h⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩, fun ⟨U, hU, h⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩⟩
  · rw [← h i, Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.star_mul_self_of_mem hU,
      Matrix.mul_one]
  · rw [h i, Matrix.mul_assoc, ← star_eq_conjTranspose, Unitary.mul_star_self_of_mem hU,
      Matrix.mul_one]

/-- Inverse-conjugation characterization of `AreUnitarilySimilarFamily`: simultaneous unitary
similarity holds if and only if `Uᴴ * B i * U = A i` for all `i` for some `U ∈ unitaryGroup n R`. -/
theorem areUnitarilySimilarFamily_iff_exists_conjTranspose_mul_eq (A B : ι → Matrix n n R) :
    AreUnitarilySimilarFamily A B ↔ ∃ U ∈ unitaryGroup n R, ∀ i, Uᴴ * B i * U = A i := by
  rw [areUnitarilySimilarFamily_iff_exists_unitary_mul_eq]
  refine ⟨fun ⟨U, hU, h⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩, fun ⟨U, hU, h⟩ ↦ ⟨U, hU, fun i ↦ ?_⟩⟩
  · rw [Matrix.mul_assoc, ← h i, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.star_mul_self_of_mem hU, Matrix.one_mul]
  · rw [← h i, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      Unitary.mul_star_self_of_mem hU, Matrix.one_mul]

/-- Simultaneous unitary similarity is reflexive, witnessed by `1 ∈ unitaryGroup n R`. -/
@[refl] theorem AreUnitarilySimilarFamily.refl (A : ι → Matrix n n R) :
    AreUnitarilySimilarFamily A A := ⟨1, Submonoid.one_mem _, fun _ ↦ by simp⟩

/-- Simultaneous unitary similarity is symmetric, witnessed by `Uᴴ ∈ unitaryGroup n R`. -/
@[symm] theorem AreUnitarilySimilarFamily.symm {A B : ι → Matrix n n R}
    (h : AreUnitarilySimilarFamily A B) : AreUnitarilySimilarFamily B A := by
  obtain ⟨U, hU, hUB⟩ := (areUnitarilySimilarFamily_iff_exists_conjTranspose_mul_eq A B).mp h
  exact ⟨Uᴴ, star_eq_conjTranspose U ▸ Unitary.star_mem hU, fun i ↦ by simpa using hUB i⟩

/-- Simultaneous unitary similarity is transitive, witnessed by multiplying unitary intertwiners. -/
@[trans] theorem AreUnitarilySimilarFamily.trans {A B C : ι → Matrix n n R}
    (hAB : AreUnitarilySimilarFamily A B) (hBC : AreUnitarilySimilarFamily B C) :
    AreUnitarilySimilarFamily A C := by
  rw [areUnitarilySimilarFamily_iff_exists_unitary_mul_eq] at hAB hBC ⊢
  obtain ⟨U, hU, hUA⟩ := hAB; obtain ⟨V, hV, hVB⟩ := hBC
  exact ⟨V * U, Submonoid.mul_mem _ hV hU, fun i ↦ by
    rw [Matrix.mul_assoc, hUA i, ← Matrix.mul_assoc, hVB i, Matrix.mul_assoc]⟩

/-- `Matrix.AreUnitarilySimilarFamily` is an equivalence relation on `ι → Matrix n n R`. -/
theorem equivalence_areUnitarilySimilarFamily :
    Equivalence (AreUnitarilySimilarFamily (R := R) (ι := ι) (n := n)) :=
  ⟨AreUnitarilySimilarFamily.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Reindexing simultaneously unitarily similar matrix families along `f : κ → ι` preserves
simultaneous unitary similarity. -/
theorem AreUnitarilySimilarFamily.comp {A B : ι → Matrix n n R}
    (h : AreUnitarilySimilarFamily A B) (f : κ → ι) : AreUnitarilySimilarFamily (A ∘ f) (B ∘ f) :=
  let ⟨U, hU, hUB⟩ := h; ⟨U, hU, fun k ↦ hUB (f k)⟩

/-- Simultaneous unitary similarity of families implies unitary similarity at each index `i : ι`. -/
theorem AreUnitarilySimilarFamily.apply {A B : ι → Matrix n n R}
    (h : AreUnitarilySimilarFamily A B) (i : ι) : ∃ U ∈ unitaryGroup n R, U * A i * Uᴴ = B i :=
  let ⟨U, hU, hUB⟩ := h; ⟨U, hU, hUB i⟩

/-- Simultaneous unitary similarity is preserved under entrywise conjugate transposition of every
matrix in the family. -/
theorem AreUnitarilySimilarFamily.conjTranspose {A B : ι → Matrix n n R}
    (h : AreUnitarilySimilarFamily A B) :
    AreUnitarilySimilarFamily (fun i ↦ (A i)ᴴ) (fun i ↦ (B i)ᴴ) := by
  obtain ⟨U, hU, hUB⟩ := h; refine ⟨U, hU, fun i ↦ ?_⟩
  simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc] using congrArg Matrix.conjTranspose (hUB i)

/-- Simultaneously unitarily similar matrix families over a commutative star-ring have equal traces
on every family star-word. -/
theorem AreUnitarilySimilarFamily.trace_evalFamilyStarWord_eq {A B : ι → Matrix n n R}
    (h : AreUnitarilySimilarFamily A B) (w : FreeMonoid (ι × Bool)) :
    (evalFamilyStarWord A w).trace = (evalFamilyStarWord B w).trace := by
  obtain ⟨U, hU, hUB⟩ := h; rw [show B = fun i ↦ U * A i * Uᴴ from (funext hUB).symm]
  exact (trace_evalFamilyStarWord_conj_unitary hU A w).symm

end SimultaneousUnitarySimilarity

section ProcesiPearcy

variable {ι n : Type*} [Fintype n] [DecidableEq n]

private abbrev PairMat (n : Type*) := Matrix n n ℂ × Matrix n n ℂ

private lemma toEuclideanLin_mul_apply (A B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_one_apply (x : EuclideanSpace ℂ n) :
    (1 : Matrix n n ℂ).toEuclideanLin x = x := by simp [Matrix.toEuclideanLin]

private lemma mem_familyStarWordSpan_closed (A B : ι → Matrix n n ℂ) :
    let 𝒜 : Submodule ℂ (PairMat n) := Submodule.span ℂ
      (Set.range fun w : FreeMonoid (ι × Bool) ↦ (evalFamilyStarWord A w, evalFamilyStarWord B w))
    ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜 ∧ (∀ i, (A i, B i) ∈ 𝒜) ∧
      (∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜) ∧
      (∀ p ∈ 𝒜, (star p.1, star p.2) ∈ 𝒜) := by
  intro 𝒜; have h0 : ((0 : Matrix n n ℂ), (0 : Matrix n n ℂ)) ∈ 𝒜 := 𝒜.zero_mem
  refine ⟨Submodule.subset_span ⟨1, by simp⟩,
    fun i ↦ Submodule.subset_span ⟨FreeMonoid.of (i, false), by simp⟩, ?_, ?_⟩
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
      ⟨FreeMonoid.ofList (w.toList.reverse.map fun q ↦ (q.1, !q.2)),
        by simp [star_evalFamilyStarWord]⟩

private lemma aeval_mem_pairSubalgebra {𝒜 : Submodule ℂ (PairMat n)}
    (hone : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜)
    (hmul : ∀ p ∈ 𝒜, ∀ q ∈ 𝒜, (p.1 * q.1, p.2 * q.2) ∈ 𝒜) {p : PairMat n} (hp : p ∈ 𝒜)
    (f : Polynomial ℂ) : (Polynomial.aeval p.1 f, Polynomial.aeval p.2 f) ∈ 𝒜 := by
  induction f using Polynomial.induction_on' with
  | add _ _ hf hg => simpa [map_add] using 𝒜.add_mem hf hg
  | monomial k c =>
    have hpow (m : ℕ) : (p.1 ^ m, p.2 ^ m) ∈ 𝒜 := by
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

private lemma trace_projMat_mul_eq_sum_inner {α : Type*} [Fintype α]
    (W : Submodule ℂ (EuclideanSpace ℂ n)) (b : OrthonormalBasis α ℂ W) (M : Matrix n n ℂ) :
    (projMat W * M).trace = ∑ i : α, ⟪(b i : EuclideanSpace ℂ n), M.toEuclideanLin (b i)⟫_ℂ := by
  have hproj (y : EuclideanSpace ℂ n) : W.starProjection y =
      ∑ i : α, ⟪(b i : EuclideanSpace ℂ n), y⟫_ℂ • (b i : EuclideanSpace ℂ n) := by
    have hval := congrArg Subtype.val (b.sum_repr' (W.orthogonalProjectionOnto y))
    rw [Submodule.coe_sum] at hval; rw [Submodule.starProjection_apply, ← hval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Submodule.coe_smul]; congr 1
    have h1 : ⟪(b i : EuclideanSpace ℂ n), y - W.starProjection y⟫_ℂ = 0 := by
      rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero y _ (b i).property, map_zero]
    rw [inner_sub_right, sub_eq_zero] at h1
    rw [Submodule.coe_inner, ← Submodule.starProjection_apply]; exact h1.symm
  have hdiag (k : n) : (projMat W * M) k k = ⟪EuclideanSpace.single k (1 : ℂ),
      W.starProjection (M.toEuclideanLin (EuclideanSpace.single k (1 : ℂ)))⟫_ℂ := by
    rw [← toEuclideanLin_projMat, ← toEuclideanLin_mul_apply]
    simp [PiLp.inner_apply, EuclideanSpace.single, Matrix.toLpLin_apply, mulVec, dotProduct,
      Matrix.mul_apply]
  rw [Matrix.trace]; change ∑ k : n, (projMat W * M) k k = _
  simp_rw [hdiag, hproj, inner_sum, inner_smul_right]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrecon (v : EuclideanSpace ℂ n) :
      ∑ k : n, ⟪EuclideanSpace.single k (1 : ℂ), v⟫_ℂ • EuclideanSpace.single k (1 : ℂ) = v := by
    ext j; simp [PiLp.inner_apply, EuclideanSpace.single, Pi.single_apply]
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
  have h1 (i : Fin (Module.finrank ℂ W)) :
      ⟪(b i : EuclideanSpace ℂ n), (1 : Matrix n n ℂ).toEuclideanLin (b i)⟫_ℂ = 1 := by
    rw [toEuclideanLin_one_apply, ← Submodule.coe_inner, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 i]; simp
  simp_rw [h1]; simp

private lemma trace_projMat_conjTranspose_mul_eq_zero_iff (W : Submodule ℂ (EuclideanSpace ℂ n))
    (M : Matrix n n ℂ) :
    (projMat W * (Mᴴ * M)).trace = 0 ↔ ∀ w ∈ W, M.toEuclideanLin w = 0 := by
  let b := stdOrthonormalBasis ℂ W; rw [trace_projMat_mul_eq_sum_inner W b (Mᴴ * M)]
  have hterm (i : Fin (Module.finrank ℂ W)) :
      ⟪(b i : EuclideanSpace ℂ n), (Mᴴ * M).toEuclideanLin (b i)⟫_ℂ =
        ((‖M.toEuclideanLin (b i)‖ ^ 2 : ℝ) : ℂ) := by
    have h := Matrix.inner_toEuclideanLin_toEuclideanLin M (1 : Matrix n n ℂ) (b i)
    rw [Matrix.mul_one, toEuclideanLin_one_apply] at h; rw [← h, inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h w hw ↦ ?_, fun h i _ ↦ ?_⟩
  · have hval : ∑ i, ⟪b i, ⟨w, hw⟩⟫_ℂ • (b i : EuclideanSpace ℂ n) = w := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr' ⟨w, hw⟩)
    rw [← hval, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      rw [map_smul, norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))), smul_zero]
  · rw [h (b i) (b i).property, norm_zero, zero_pow two_ne_zero]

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
    have hpow (m : ℕ) : (H ^ m).toEuclideanLin (hH.eigenvectorBasis j) =
        (((hH.eigenvalues j) ^ m : ℝ) : ℂ) • hH.eigenvectorBasis j := by
      induction m with
      | zero => simp
      | succ _ ih =>
        rw [pow_succ', toEuclideanLin_mul_apply, ih, map_smul, heig, smul_smul, pow_succ',
          Complex.ofReal_mul, mul_comm]
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofRealHom_eq_coe, Matrix.smul_mul,
      Matrix.one_mul, map_smul, LinearMap.smul_apply, hpow, smul_smul]

private structure IsPairStarSubalg (𝒜 : Submodule ℂ (PairMat n)) : Prop where
  one_mem : ((1 : Matrix n n ℂ), (1 : Matrix n n ℂ)) ∈ 𝒜
  mul_mem : ∀ {p q}, p ∈ 𝒜 → q ∈ 𝒜 → (p.1 * q.1, p.2 * q.2) ∈ 𝒜
  star_mem : ∀ {p}, p ∈ 𝒜 → (star p.1, star p.2) ∈ 𝒜
  eq_zero_of_fst : ∀ {p}, p ∈ 𝒜 → p.1 = 0 → p.2 = 0

private def IsSelfAdjointIdem (p : PairMat n) : Prop :=
  p.1 * p.1 = p.1 ∧ p.2 * p.2 = p.2 ∧ star p.1 = p.1 ∧ star p.2 = p.2

private noncomputable abbrev rangeSub (M : Matrix n n ℂ)
    (W : Submodule ℂ (EuclideanSpace ℂ n)) : Submodule ℂ (EuclideanSpace ℂ n) :=
  LinearMap.range (M.toEuclideanLin.comp W.subtype)

private lemma exists_scalar_of_minimal_proj_hermitian {𝒜 : Submodule ℂ (PairMat n)}
    (h𝒜 : IsPairStarSubalg 𝒜) {W₁ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    {p : PairMat n} (hp_mem : p ∈ 𝒜) (hp : IsSelfAdjointIdem p)
    (hp_min : ∀ q ∈ 𝒜, IsSelfAdjointIdem q → 0 < Module.finrank ℂ (rangeSub q.1 W₁) →
      Module.finrank ℂ (rangeSub p.1 W₁) ≤ Module.finrank ℂ (rangeSub q.1 W₁))
    {x : PairMat n} (hx_mem : x ∈ 𝒜) (hx_star : star x.1 = x.1 ∧ star x.2 = x.2) :
    ∃ μ : ℝ, ∀ w ∈ W₁, (p.1 * x.1 * p.1).toEuclideanLin w = (μ : ℂ) • p.1.toEuclideanLin w := by
  rcases hp with ⟨hp_id1, _, hp_st1, hp_st2⟩
  let h : PairMat n := (p.1 * x.1 * p.1, p.2 * x.2 * p.2)
  have hh_mem : h ∈ 𝒜 := h𝒜.mul_mem (h𝒜.mul_mem hp_mem hx_mem) hp_mem
  have hh_star1 : star h.1 = h.1 := by simp [h, star_mul, hp_st1, hx_star.1, Matrix.mul_assoc]
  have hh_star2 : star h.2 = h.2 := by simp [h, star_mul, hp_st2, hx_star.2, Matrix.mul_assoc]
  have hh_herm : h.1.IsHermitian := by simpa [IsHermitian, star_eq_conjTranspose] using hh_star1
  have hp_mul_h1 : p.1 * h.1 = h.1 := by simp only [h, ← Matrix.mul_assoc, hp_id1]
  have hh_mul_p1 : h.1 * p.1 = h.1 := by simp only [h, Matrix.mul_assoc, hp_id1]
  by_cases hzero : ∀ v ∈ rangeSub p.1 W₁, h.1.toEuclideanLin v = 0
  · refine ⟨0, fun w hw ↦ ?_⟩
    have h1 : h.1.toEuclideanLin (p.1.toEuclideanLin w) = 0 := hzero _ ⟨⟨w, hw⟩, rfl⟩
    rw [← toEuclideanLin_mul_apply, hh_mul_p1] at h1; simpa [h] using h1
  · push Not at hzero; obtain ⟨_, ⟨⟨w₀, hw₀⟩, rfl⟩, hv_ne⟩ := hzero
    have hv_W₁ : p.1.toEuclideanLin w₀ ∈ W₁ := hW₁_inv p hp_mem w₀ hw₀
    let u := hh_herm.eigenvectorBasis; let ev := hh_herm.eigenvalues
    have heig (i : n) : h.1.toEuclideanLin (u i) = (ev i : ℂ) • u i := by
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
    have hf_ev (i : n) : f.eval (ev i) = if ev i = μ then 1 else 0 := by
      split_ifs with hi
      · rw [hi]; simpa [f] using Lagrange.eval_basis_self (v := id) (Set.injOn_id (s : Set ℝ))
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ev (Finset.mem_univ i₀)))
      · simpa [f] using Lagrange.eval_basis_of_ne (v := id) (Ne.symm hi)
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem ev (Finset.mem_univ i)))
    obtain ⟨g, hfg⟩ : Polynomial.X ∣ f := by
      simpa using Polynomial.dvd_iff_isRoot.mpr (Lagrange.eval_basis_of_ne (s := s) (v := id) hμ_ne
        (Finset.mem_insert_self 0 (Finset.univ.image ev)))
    let q : PairMat n := (Polynomial.aeval h.1 (f.map Complex.ofRealHom),
      Polynomial.aeval h.2 (f.map Complex.ofRealHom))
    have hq_mem : q ∈ 𝒜 := aeval_mem_pairSubalgebra h𝒜.one_mem
      (fun _ hp' _ hq' ↦ h𝒜.mul_mem hp' hq') hh_mem (f.map Complex.ofRealHom)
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
      h𝒜.eq_zero_of_fst (𝒜.sub_mem (h𝒜.mul_mem hq_mem hq_mem) hq_mem) (sub_eq_zero.mpr hq_idem1)
    have hp_mul_q1 : p.1 * q.1 = q.1 := by
      rw [show q.1 = h.1 * Polynomial.aeval h.1 (g.map Complex.ofRealHom) by
        simp [q, hfg, Polynomial.map_mul], ← Matrix.mul_assoc, hp_mul_h1]
    have hq_ne : q.1.toEuclideanLin (p.1.toEuclideanLin w₀) ≠ 0 := fun hqv ↦ hinner_ne <| by
      rw [← show ⟪u i₀, q.1.toEuclideanLin (p.1.toEuclideanLin w₀)⟫_ℂ =
          ⟪u i₀, p.1.toEuclideanLin w₀⟫_ℂ by
        rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
          ← star_eq_conjTranspose, hq_star1, hq_ev i₀]; simp [μ], hqv, inner_zero_right]
    have hVq_le_Vp : rangeSub q.1 W₁ ≤ rangeSub p.1 W₁ := by
      rintro y ⟨⟨w, hw⟩, rfl⟩; refine ⟨⟨q.1.toEuclideanLin w, hW₁_inv q hq_mem w hw⟩, ?_⟩
      change p.1.toEuclideanLin (q.1.toEuclideanLin w) = q.1.toEuclideanLin w
      rw [← toEuclideanLin_mul_apply, hp_mul_q1]
    have hVq_pos : 0 < Module.finrank ℂ (rangeSub q.1 W₁) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_, ⟨⟨p.1.toEuclideanLin w₀, hv_W₁⟩, rfl⟩⟩, fun h0 ↦ hq_ne (congrArg Subtype.val h0)⟩
    have hVq_eq_Vp : rangeSub q.1 W₁ = rangeSub p.1 W₁ := Submodule.eq_of_le_of_finrank_le
      hVq_le_Vp (hp_min q hq_mem ⟨hq_idem1, hq_idem2, hq_star1, hq_star2⟩ hVq_pos)
    have hh_mul_q1 : h.1 * q.1 = (μ : ℂ) • q.1 :=
      Matrix.toEuclideanLin.injective <| u.toBasis.ext fun i ↦ by
        simp only [OrthonormalBasis.coe_toBasis, toEuclideanLin_mul_apply, map_smul,
          LinearMap.smul_apply, hq_ev, heig, smul_smul]; split_ifs with hi <;> simp [hi]
    refine ⟨μ, fun w hw ↦ ?_⟩
    obtain ⟨⟨w', _⟩, hw'⟩ : p.1.toEuclideanLin w ∈ rangeSub q.1 W₁ := hVq_eq_Vp ▸ ⟨⟨w, hw⟩, rfl⟩
    have hq_fix : q.1.toEuclideanLin (p.1.toEuclideanLin w) = p.1.toEuclideanLin w := by
      change q.1.toEuclideanLin w' = p.1.toEuclideanLin w at hw'
      rw [← hw', ← toEuclideanLin_mul_apply, hq_idem1]
    calc (p.1 * x.1 * p.1).toEuclideanLin w = h.1.toEuclideanLin (p.1.toEuclideanLin w) := by
          change h.1.toEuclideanLin w = _; rw [← toEuclideanLin_mul_apply, hh_mul_p1]
      _ = (h.1 * q.1).toEuclideanLin (p.1.toEuclideanLin w) := by
          conv_rhs => rw [toEuclideanLin_mul_apply, hq_fix]
      _ = (μ : ℂ) • p.1.toEuclideanLin w := by
          rw [hh_mul_q1, map_smul, LinearMap.smul_apply, hq_fix]

private lemma exists_scalar_of_minimal_proj {𝒜 : Submodule ℂ (PairMat n)} (h𝒜 : IsPairStarSubalg 𝒜)
    {W₁ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    {p : PairMat n} (hp_mem : p ∈ 𝒜) (hp : IsSelfAdjointIdem p)
    (hp_min : ∀ q ∈ 𝒜, IsSelfAdjointIdem q → 0 < Module.finrank ℂ (rangeSub q.1 W₁) →
      Module.finrank ℂ (rangeSub p.1 W₁) ≤ Module.finrank ℂ (rangeSub q.1 W₁))
    {a : PairMat n} (ha_mem : a ∈ 𝒜) :
    ∃ c : ℂ, ∀ w ∈ W₁, (p.1 * a.1 * p.1).toEuclideanLin w = c • p.1.toEuclideanLin w := by
  let x₁ : PairMat n := ((2 : ℂ)⁻¹ • (a.1 + star a.1), (2 : ℂ)⁻¹ • (a.2 + star a.2))
  let x₂ : PairMat n :=
    ((-(Complex.I * (2 : ℂ)⁻¹)) • (a.1 - star a.1), (-(Complex.I * (2 : ℂ)⁻¹)) • (a.2 - star a.2))
  have hx₁_mem : x₁ ∈ 𝒜 := 𝒜.smul_mem _ (𝒜.add_mem ha_mem (h𝒜.star_mem ha_mem))
  have hx₂_mem : x₂ ∈ 𝒜 := 𝒜.smul_mem _ (𝒜.sub_mem ha_mem (h𝒜.star_mem ha_mem))
  have hx₁_star : star x₁.1 = x₁.1 ∧ star x₁.2 = x₁.2 :=
    ⟨by simp [x₁, star_smul, star_add, add_comm], by simp [x₁, star_smul, star_add, add_comm]⟩
  have hx₂_star : star x₂.1 = x₂.1 ∧ star x₂.2 = x₂.2 := by
    constructor <;> ext i j <;>
      simp only [x₂, star_smul, star_sub, star_neg, star_mul, star_star, Complex.star_def,
        Complex.conj_I, map_inv₀, map_ofNat, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] <;>
      ring
  obtain ⟨μ₁, hμ₁⟩ := exists_scalar_of_minimal_proj_hermitian h𝒜 hW₁_inv hp_mem hp hp_min
    hx₁_mem hx₁_star
  obtain ⟨μ₂, hμ₂⟩ := exists_scalar_of_minimal_proj_hermitian h𝒜 hW₁_inv hp_mem hp hp_min
    hx₂_mem hx₂_star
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
    (hinner : ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, ⟪a.1.toEuclideanLin v₁, b.1.toEuclideanLin v₁⟫_ℂ =
      ⟪a.2.toEuclideanLin v₂, b.2.toEuclideanLin v₂⟫_ℂ) :
    ∃ L : LinearMap.range (evalLeftLin 𝒜 v₁) ≃ₗᵢ[ℂ] LinearMap.range (evalRightLin 𝒜 v₂),
      ∀ a : 𝒜, (L ⟨evalLeftLin 𝒜 v₁ a, ⟨a, rfl⟩⟩ : EuclideanSpace ℂ n) =
        evalRightLin 𝒜 v₂ a := by
  let φ₁ := evalLeftLin 𝒜 v₁; let φ₂ := evalRightLin 𝒜 v₂
  have hnorm (a : 𝒜) : ‖φ₁ a‖ = ‖φ₂ a‖ := by
    have h := congrArg RCLike.re (hinner a.val a.property a.val a.property)
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  have hker (a b : 𝒜) (hab : φ₁ a = φ₁ b) : φ₂ a = φ₂ b := sub_eq_zero.mp <| by
    rw [← map_sub]
    exact norm_eq_zero.mp (by rw [← hnorm (a - b), map_sub, hab, sub_self, norm_zero])
  let toFun : LinearMap.range φ₁ → LinearMap.range φ₂ :=
    fun u ↦ ⟨φ₂ (Classical.choose u.property), ⟨Classical.choose u.property, rfl⟩⟩
  have hto (a : 𝒜) : (toFun ⟨φ₁ a, ⟨a, rfl⟩⟩ : EuclideanSpace ℂ n) = φ₂ a :=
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
    {q : PairMat n} (hq : q ∈ 𝒜) : (projMat U₁ * q.1).trace = (projMat U₂ * q.2).trace := by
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
  have hdecomp {U W : Submodule ℂ (EuclideanSpace ℂ n)} (hUW : U ≤ W) (w : W) :
      (w : EuclideanSpace ℂ n) =
        U.orthogonalProjectionOnto w + (W ⊓ Uᗮ).orthogonalProjectionOnto w := by
    have h := congrArg (fun M : Matrix n n ℂ ↦ M.toEuclideanLin (w : EuclideanSpace ℂ n))
      (projMat_sub_inf_orthogonal hUW)
    simp only [toEuclideanLin_projMat, map_add, LinearMap.add_apply] at h
    rw [Submodule.starProjection_eq_self_iff.mpr w.property] at h
    simpa only [Submodule.starProjection_apply] using h
  have hproj_add {U W : Submodule ℂ (EuclideanSpace ℂ n)} (u : U) (v : ↥(W ⊓ Uᗮ)) :
      U.orthogonalProjectionOnto ((u : EuclideanSpace ℂ n) + v) = u ∧
      (W ⊓ Uᗮ).orthogonalProjectionOnto ((u : EuclideanSpace ℂ n) + v) = v :=
    ⟨Subtype.ext (by
        rw [← Submodule.starProjection_apply]
        exact Submodule.eq_starProjection_of_mem_orthogonal' u.property v.property.2 rfl),
      Subtype.ext (by
        rw [← Submodule.starProjection_apply]
        exact Submodule.eq_starProjection_of_mem_orthogonal' v.property
          ((Submodule.mem_orthogonal _ _).mpr fun _ hy ↦
            inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hy.2 _ u.property))
          (add_comm _ _))⟩
  let f : W₁ →ₗᵢ[ℂ] W₂ :=
    { toFun w := ⟨(L_U (U₁.orthogonalProjectionOnto w) : EuclideanSpace ℂ n) +
        L' ((W₁ ⊓ U₁ᗮ).orthogonalProjectionOnto w),
        W₂.add_mem (hU₂W₂ (L_U _).property) (L' _).property.1⟩
      map_add' _ _ := Subtype.ext (by simp only [Submodule.coe_add, map_add]; abel)
      map_smul' _ _ := Subtype.ext (by simp [smul_add])
      norm_map' x := by
        have hsq (a b : EuclideanSpace ℂ n) (hab : ⟪a, b⟫_ℂ = 0) :
            ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
          rw [norm_add_sq (𝕜 := ℂ), hab, map_zero, mul_zero, add_zero]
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
    let v₀ := L'.symm ((W₂ ⊓ U₂ᗮ).orthogonalProjectionOnto y); have hp := hproj_add u₀ v₀
    refine ⟨⟨(u₀ : EuclideanSpace ℂ n) + v₀,
      W₁.add_mem (hU₁W₁ u₀.property) v₀.property.1⟩, Subtype.ext ?_⟩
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
    (h𝒜 : IsPairStarSubalg 𝒜) {W₁ W₂ : Submodule ℂ (EuclideanSpace ℂ n)}
    (hpos : 0 < Module.finrank ℂ W₁)
    (hW₁_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₁, p.1.toEuclideanLin w ∈ W₁)
    (hW₂_inv : ∀ p ∈ 𝒜, ∀ w ∈ W₂, p.2.toEuclideanLin w ∈ W₂)
    (htr : ∀ p ∈ 𝒜, (projMat W₁ * p.1).trace = (projMat W₂ * p.2).trace) :
    ∃ (U₁ U₂ : Submodule ℂ (EuclideanSpace ℂ n)) (_ : U₁ ≤ W₁) (_ : U₂ ≤ W₂)
      (_ : ∃ v ∈ U₁, v ≠ 0) (hU₁_inv : ∀ p ∈ 𝒜, ∀ u ∈ U₁, p.1.toEuclideanLin u ∈ U₁)
      (_ : ∀ p ∈ 𝒜, ∀ u ∈ U₂, p.2.toEuclideanLin u ∈ U₂) (L_U : U₁ ≃ₗᵢ[ℂ] U₂),
      ∀ p, ∀ hp : p ∈ 𝒜, ∀ u : U₁,
        p.2.toEuclideanLin (L_U u) = L_U ⟨p.1.toEuclideanLin u, hU₁_inv p hp u u.property⟩ := by
  have hzero_iff (z : PairMat n) (hz : z ∈ 𝒜) :
      (∀ w ∈ W₁, z.1.toEuclideanLin w = 0) ↔ (∀ w ∈ W₂, z.2.toEuclideanLin w = 0) := by
    have hzz : (z.1ᴴ * z.1, z.2ᴴ * z.2) ∈ 𝒜 := by
      simpa [star_eq_conjTranspose] using h𝒜.mul_mem (h𝒜.star_mem hz) hz
    rw [← trace_projMat_conjTranspose_mul_eq_zero_iff W₁,
      ← trace_projMat_conjTranspose_mul_eq_zero_iff W₂, htr (z.1ᴴ * z.1, z.2ᴴ * z.2) hzz]
  let P (k : ℕ) : Prop := 0 < k ∧ ∃ q ∈ 𝒜, IsSelfAdjointIdem q ∧
    Module.finrank ℂ (rangeSub q.1 W₁) = k
  have hP_ex : ∃ k, P k := ⟨Module.finrank ℂ W₁, hpos, (1, 1), h𝒜.one_mem,
    ⟨Matrix.one_mul 1, Matrix.one_mul 1, star_one _, star_one _⟩, by
      rw [show rangeSub (1 : Matrix n n ℂ) W₁ = W₁ by ext x; simp]⟩
  classical
  obtain ⟨hk₀_pos, p, hp_mem, hp_idem, hp_rk⟩ := Nat.find_spec hP_ex
  have hp_min (q : PairMat n) (hqm : q ∈ 𝒜) (hqi : IsSelfAdjointIdem q)
      (hqpos : 0 < Module.finrank ℂ (rangeSub q.1 W₁)) :
      Module.finrank ℂ (rangeSub p.1 W₁) ≤ Module.finrank ℂ (rangeSub q.1 W₁) :=
    hp_rk ▸ Nat.find_min' hP_ex ⟨hqpos, q, hqm, hqi, rfl⟩
  rcases hp_idem with ⟨hp_id1, hp_id2, hp_st1, hp_st2⟩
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
  have hinner_eq (a : PairMat n) (ha : a ∈ 𝒜) (b : PairMat n) (hb : b ∈ 𝒜) :
      ⟪a.1.toEuclideanLin v₁, b.1.toEuclideanLin v₁⟫_ℂ =
        ⟪a.2.toEuclideanLin v₂, b.2.toEuclideanLin v₂⟫_ℂ := by
    let s : PairMat n := (star a.1 * b.1, star a.2 * b.2)
    have hs_mem : s ∈ 𝒜 := h𝒜.mul_mem (h𝒜.star_mem ha) hb
    obtain ⟨c, hc₁⟩ := exists_scalar_of_minimal_proj h𝒜 hW₁_inv
      hp_mem ⟨hp_id1, hp_id2, hp_st1, hp_st2⟩ hp_min hs_mem
    have hz_mem : (p.1 * s.1 * p.1 - c • p.1, p.2 * s.2 * p.2 - c • p.2) ∈ 𝒜 :=
      𝒜.sub_mem (h𝒜.mul_mem (h𝒜.mul_mem hp_mem hs_mem) hp_mem) (𝒜.smul_mem c hp_mem)
    have hc₂ (w : EuclideanSpace ℂ n) (hw : w ∈ W₂) :
        (p.2 * s.2 * p.2).toEuclideanLin w = c • p.2.toEuclideanLin w := by
      have h1 (u : EuclideanSpace ℂ n) (hu : u ∈ W₁) :
          (p.1 * s.1 * p.1 - c • p.1).toEuclideanLin u = 0 := by
        rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hc₁ u hu, sub_self]
      have h2 := (hzero_iff _ hz_mem).mp h1 w hw
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at h2; exact h2
    have hcalc (M₁ M₂ P : Matrix n n ℂ) (v : EuclideanSpace ℂ n) (hPs : star P = P)
        (hPv : P.toEuclideanLin v = v) (hvn : ‖v‖ = 1)
        (hPc : (P * (star M₁ * M₂) * P).toEuclideanLin v = c • P.toEuclideanLin v) :
        ⟪M₁.toEuclideanLin v, M₂.toEuclideanLin v⟫_ℂ = c := by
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
    ⟨v₁, ⟨⟨(1, 1), h𝒜.one_mem⟩, by simp [evalLeftLin]⟩, fun h0 ↦ by simp [h0] at hv₁_norm⟩,
    fun q hq _ ⟨a, ha⟩ ↦ ⟨⟨(q.1 * a.val.1, q.2 * a.val.2), h𝒜.mul_mem hq a.property⟩,
      ha ▸ toEuclideanLin_mul_apply q.1 a.val.1 v₁⟩,
    fun q hq _ ⟨a, ha⟩ ↦ ⟨⟨(q.1 * a.val.1, q.2 * a.val.2), h𝒜.mul_mem hq a.property⟩,
      ha ▸ toEuclideanLin_mul_apply q.2 a.val.2 v₂⟩, L_U, ?_⟩
  rintro q hq ⟨_, a, rfl⟩
  let qa : 𝒜 := ⟨(q.1 * a.val.1, q.2 * a.val.2), h𝒜.mul_mem hq a.property⟩
  have h1 : (⟨q.1.toEuclideanLin (evalLeftLin 𝒜 v₁ a),
      ⟨qa, toEuclideanLin_mul_apply q.1 a.val.1 v₁⟩⟩ : LinearMap.range (evalLeftLin 𝒜 v₁)) =
      ⟨evalLeftLin 𝒜 v₁ qa, ⟨qa, rfl⟩⟩ :=
    Subtype.ext (toEuclideanLin_mul_apply q.1 a.val.1 v₁).symm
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
    (h𝒜 : IsPairStarSubalg 𝒜) :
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
      rw [← trace_projMat_one, ← trace_projMat_one]; exact htr (1, 1) h𝒜.one_mem
    by_cases hd0 : d = 0
    · have hW₁_bot : W₁ = ⊥ := Submodule.finrank_eq_zero.mp (hd.trans hd0)
      have hW₂_bot : W₂ = ⊥ := Submodule.finrank_eq_zero.mp (hdim_eq.symm.trans (hd.trans hd0))
      exact ⟨LinearIsometryEquiv.ofEq W₁ W₂ (hW₁_bot.trans hW₂_bot.symm), fun _ _ w ↦ by
        simp [(Submodule.mem_bot ℂ).mp (hW₁_bot ▸ w.property : (w : EuclideanSpace ℂ n) ∈ ⊥)]⟩
    · obtain ⟨U₁, U₂, hU₁W₁, hU₂W₂, ⟨v₁, hv₁_U₁, hv₁_ne⟩, hU₁_inv, hU₂_inv, L_U, hL_U⟩ :=
        exists_cyclic_subspace_intertwiner h𝒜 (hd.symm ▸ Nat.pos_of_ne_zero hd0) hW₁_inv hW₂_inv htr
      have hW₁'_inv : ∀ q ∈ 𝒜, ∀ w ∈ W₁ ⊓ U₁ᗮ, q.1.toEuclideanLin w ∈ W₁ ⊓ U₁ᗮ := fun q hq _ hw ↦
        mem_inf_orthogonal_of_invariant (hW₁_inv q hq)
          (hU₁_inv (star q.1, star q.2) (h𝒜.star_mem hq)) hw
      have hW₂'_inv : ∀ q ∈ 𝒜, ∀ w ∈ W₂ ⊓ U₂ᗮ, q.2.toEuclideanLin w ∈ W₂ ⊓ U₂ᗮ := fun q hq _ hw ↦
        mem_inf_orthogonal_of_invariant (hW₂_inv q hq)
          (hU₂_inv (star q.1, star q.2) (h𝒜.star_mem hq)) hw
      have htr_W' (q : PairMat n) (hq : q ∈ 𝒜) : (projMat (W₁ ⊓ U₁ᗮ) * q.1).trace =
          (projMat (W₂ ⊓ U₂ᗮ) * q.2).trace := by
        have h1 := htr q hq
        rw [projMat_sub_inf_orthogonal hU₁W₁, projMat_sub_inf_orthogonal hU₂W₂, Matrix.add_mul,
          Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
          trace_projMat_eq_of_intertwiner hU₁_inv L_U hL_U hq] at h1; exact add_left_cancel h1
      have hW₁'_lt : Module.finrank ℂ ↥(W₁ ⊓ U₁ᗮ) < d := hd ▸
        Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦ hv₁_ne <|
          inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp
            (show v₁ ∈ W₁ ⊓ U₁ᗮ by rw [heq]; exact hU₁W₁ hv₁_U₁).2 v₁ hv₁_U₁))
      obtain ⟨L', hL'⟩ := ih _ hW₁'_lt (W₁ ⊓ U₁ᗮ) (W₂ ⊓ U₂ᗮ) rfl hW₁'_inv hW₂'_inv htr_W'
      exact glue_intertwiners hU₁W₁ hU₂W₂ hW₁_inv hU₁_inv hW₁'_inv L_U L' hL_U hL'

/-- **Specht–Procesi criterion** (Procesi, 1976; Cowen–Douglas, 1978) for simultaneous unitary
similarity of indexed complex matrix families `A, B : ι → Matrix n n ℂ` over an arbitrary index
type `ι`: `A` and `B` are simultaneously unitarily similar if and only if they have equal traces on
every family star-word `w : FreeMonoid (ι × Bool)`. -/
theorem areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord (A B : ι → Matrix n n ℂ) :
    AreUnitarilySimilarFamily A B ↔ ∀ w : FreeMonoid (ι × Bool),
      (evalFamilyStarWord A w).trace = (evalFamilyStarWord B w).trace := by
  refine ⟨fun h w ↦ h.trace_evalFamilyStarWord_eq w, fun htr ↦ ?_⟩
  let 𝒜 : Submodule ℂ (PairMat n) := Submodule.span ℂ
    (Set.range fun w : FreeMonoid (ι × Bool) ↦ (evalFamilyStarWord A w, evalFamilyStarWord B w))
  obtain ⟨hone, hAB, hmul, hstar⟩ := mem_familyStarWordSpan_closed A B
  have htr_𝒜 : ∀ p ∈ 𝒜, p.1.trace = p.2.trace := fun p hp ↦
    Submodule.span_induction (fun _ ⟨w, hw⟩ ↦ hw ▸ htr w) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hp
  have h𝒜 : IsPairStarSubalg 𝒜 :=
    { one_mem := hone, mul_mem := fun hp hq ↦ hmul _ hp _ hq, star_mem := fun hp ↦ hstar _ hp
      eq_zero_of_fst := fun {p} hp hp1 ↦ by
        have hpp : (p.1ᴴ * p.1, p.2ᴴ * p.2) ∈ 𝒜 := by
          simpa [star_eq_conjTranspose] using hmul (star p.1, star p.2) (hstar p hp) p hp
        have h0 : (p.2ᴴ * p.2).trace = 0 := by
          rw [← htr_𝒜 _ hpp, hp1, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero]
        have htop := (trace_projMat_conjTranspose_mul_eq_zero_iff ⊤ p.2).mp
          (by rwa [projMat_top, Matrix.one_mul])
        exact Matrix.toEuclideanLin.injective (LinearMap.ext fun w ↦ by
          rw [htop w Submodule.mem_top, map_zero, LinearMap.zero_apply]) }
  obtain ⟨L, hL⟩ := exists_intertwiner_on_subspaces h𝒜
    (Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ n))) ⊤ ⊤ rfl
    (fun _ _ _ _ ↦ Submodule.mem_top) (fun _ _ _ _ ↦ Submodule.mem_top)
    (fun p hp ↦ by rw [projMat_top, Matrix.one_mul, Matrix.one_mul]; exact htr_𝒜 p hp)
  let eTop := LinearIsometryEquiv.ofTop (E := EuclideanSpace ℂ n) (R := ℂ) ⊤ rfl
  obtain ⟨U, hUg⟩ :=
    UnitaryGroup.toLinearIsometryEquiv.surjective (eTop.symm.trans (L.trans eTop))
  rw [areUnitarilySimilarFamily_iff_exists_unitary_mul_eq]
  refine ⟨U.val, U.property, fun i ↦ Matrix.toEuclideanLin.injective <| ?_⟩; ext x j
  have hU_ap (y : EuclideanSpace ℂ n) :
      U.val.toEuclideanLin y = (L ⟨y, Submodule.mem_top⟩).val := by
    have hy : eTop.symm y = ⟨y, Submodule.mem_top⟩ := Subtype.ext rfl
    simpa [hy, eTop, UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply] using
      LinearIsometryEquiv.congr_fun hUg y
  have h2 : (B i).toEuclideanLin (U.val.toEuclideanLin x) =
      U.val.toEuclideanLin ((A i).toEuclideanLin x) := by
    rw [hU_ap, hU_ap]; exact hL (A i, B i) (hAB i) ⟨x, Submodule.mem_top⟩
  simpa [toEuclideanLin_mul_apply] using congrFun (congrArg WithLp.ofLp h2.symm) j

/-- **Pearcy's finite-degree bound for matrix families**: over an arbitrary index type `ι`, two
families `A, B : ι → Matrix n n ℂ` are simultaneously unitarily similar if and only if they have
equal traces on every family star-word `w : FreeMonoid (ι × Bool)` of length at most
`2 * (Fintype.card n) ^ 2`. -/
theorem areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord_le
    (A B : ι → Matrix n n ℂ) : AreUnitarilySimilarFamily A B ↔
      ∀ w : FreeMonoid (ι × Bool), w.toList.length ≤ 2 * (Fintype.card n) ^ 2 →
        (evalFamilyStarWord A w).trace = (evalFamilyStarWord B w).trace := by
  rw [areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord]
  refine ⟨fun h w _ ↦ h w, fun hle ↦ ?_⟩
  let pair (w : FreeMonoid (ι × Bool)) : PairMat n :=
    (evalFamilyStarWord A w, evalFamilyStarWord B w)
  let V (k : ℕ) : Submodule ℂ (PairMat n) := Submodule.span ℂ
    { p : PairMat n | ∃ w : FreeMonoid (ι × Bool), w.toList.length ≤ k ∧ p = pair w }
  have hV_mono {k m : ℕ} (hkm : k ≤ m) : V k ≤ V m :=
    Submodule.span_mono fun _ ⟨w, hw, hp⟩ ↦ ⟨w, hw.trans hkm, hp⟩
  let D : ℕ := 2 * (Fintype.card n) ^ 2
  have hfinrank_D : Module.finrank ℂ (PairMat n) = D := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_self, mul_one]
    simp [D, sq, two_mul]
  obtain ⟨k, hkD, hk_stab⟩ : ∃ k ≤ D, V (k + 1) ≤ V k := by
    by_contra hno; push Not at hno
    have hlt (j : ℕ) (hj : j ≤ D + 1) : j ≤ Module.finrank ℂ (V j) := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have hprev := ih (by omega)
        have hstrict := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne
          (hV_mono (Nat.le_add_right j 1)) fun heq ↦ hno j (by omega) (le_of_eq heq.symm))
        omega
    have h1 := hlt (D + 1) le_rfl
    have h2 := (Submodule.finrank_le (V (D + 1))).trans hfinrank_D.le; omega
  have hall_le (m : ℕ) : V m ≤ V k := by
    induction m with
    | zero => exact hV_mono (Nat.zero_le k)
    | succ m ih =>
      refine Submodule.span_le.mpr ?_; rintro _ ⟨w, hw, rfl⟩
      rcases hw_list : w.toList with _ | ⟨ltr, l⟩
      · exact (show w = 1 by rw [← FreeMonoid.ofList_toList w, hw_list]; rfl) ▸
          Submodule.subset_span ⟨1, Nat.zero_le k, rfl⟩
      · let w' : FreeMonoid (ι × Bool) := FreeMonoid.ofList l
        have hw_eq : w = FreeMonoid.of ltr * w' := by
          rw [← FreeMonoid.ofList_toList w, hw_list, FreeMonoid.ofList_cons]
        have hw'_mem : pair w' ∈ V k := ih (Submodule.subset_span ⟨w', by
          rw [hw_list, List.length_cons] at hw; simpa [w'] using Nat.le_of_succ_le_succ hw, rfl⟩)
        have h0 : ((0 : Matrix n n ℂ), (0 : Matrix n n ℂ)) ∈ V (k + 1) := (V (k + 1)).zero_mem
        have hmul_mem (q : PairMat n) (hq : q ∈ V k) :
            ((evalFamilyStarWord A (FreeMonoid.of ltr)) * q.1,
              (evalFamilyStarWord B (FreeMonoid.of ltr)) * q.2) ∈ V (k + 1) := by
          refine Submodule.span_induction ?_
            (by simpa only [Prod.fst_zero, Prod.snd_zero, Matrix.mul_zero] using h0)
            (fun _ _ _ _ hx hy ↦ by simpa [Matrix.mul_add] using (V (k + 1)).add_mem hx hy)
            (fun c _ _ hx ↦ by simpa [Matrix.mul_smul] using (V (k + 1)).smul_mem c hx) hq
          rintro _ ⟨u, hu, rfl⟩
          refine Submodule.subset_span ⟨FreeMonoid.of ltr * u, ?_, by simp [pair]⟩
          simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]; omega
        rw [hw_eq]; exact hk_stab (by simpa [pair] using hmul_mem (pair w') hw'_mem)
  have htr_VD (p : PairMat n) (hp : p ∈ V D) : p.1.trace = p.2.trace :=
    Submodule.span_induction (fun _ ⟨w, hw, hp'⟩ ↦ hp' ▸ hle w hw) (by simp)
      (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hp
  exact fun w ↦ htr_VD (pair w)
    (hV_mono hkD (hall_le w.toList.length (Submodule.subset_span ⟨w, le_rfl, rfl⟩)))

/-- **Self-adjoint Specht–Procesi criterion**: two families `A, B : ι → Matrix n n ℂ` of
self-adjoint complex matrices are simultaneously unitarily similar if and only if they share the
trace `(l.map A).prod.trace = (l.map B).prod.trace` of every finite index product `l : List ι`. -/
theorem areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isSelfAdjoint
    {A B : ι → Matrix n n ℂ} (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i)) :
    AreUnitarilySimilarFamily A B ↔
      ∀ l : List ι, (l.map A).prod.trace = (l.map B).prod.trace := by
  rw [areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord]
  refine ⟨fun h l ↦ ?_, fun h w ↦ ?_⟩
  · rw [← evalFamilyStarWord_ofList_false A l, ← evalFamilyStarWord_ofList_false B l]; exact h _
  · rw [evalFamilyStarWord_eq_prod_map_of_isSelfAdjoint hA w,
      evalFamilyStarWord_eq_prod_map_of_isSelfAdjoint hB w]
    exact h (w.toList.map Prod.fst)

/-- **Self-adjoint Pearcy criterion**: two families `A, B : ι → Matrix n n ℂ` of self-adjoint
complex matrices are simultaneously unitarily similar if and only if
`(l.map A).prod.trace = (l.map B).prod.trace` for every `l : List ι` of length at most
`2 * (Fintype.card n) ^ 2`. -/
theorem areUnitarilySimilarFamily_iff_forall_trace_list_prod_le_of_isSelfAdjoint
    {A B : ι → Matrix n n ℂ} (hA : ∀ i, IsSelfAdjoint (A i)) (hB : ∀ i, IsSelfAdjoint (B i)) :
    AreUnitarilySimilarFamily A B ↔
      ∀ l : List ι, l.length ≤ 2 * (Fintype.card n) ^ 2 →
        (l.map A).prod.trace = (l.map B).prod.trace := by
  rw [areUnitarilySimilarFamily_iff_forall_trace_evalFamilyStarWord_le]
  refine ⟨fun h l hl ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [← evalFamilyStarWord_ofList_false A l, ← evalFamilyStarWord_ofList_false B l]
    exact h _ (by simpa using hl)
  · rw [evalFamilyStarWord_eq_prod_map_of_isSelfAdjoint hA w,
      evalFamilyStarWord_eq_prod_map_of_isSelfAdjoint hB w]
    exact h (w.toList.map Prod.fst) (by simpa using hw)

end ProcesiPearcy

section Witnesses

private def projZeroZero : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0

private def projOneOne : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 1 ∧ c = 1 then 1 else 0

private def quarterturnUnitary : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then -1 else if r = 1 ∧ c = 0 then 1 else 0

private lemma quarterturnUnitary_mem : quarterturnUnitary ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff]; ext r c; fin_cases r <;> fin_cases c <;>
    simp [quarterturnUnitary, Matrix.mul_apply, Matrix.star_apply]

private lemma isSelfAdjoint_and_idem_projZeroZero :
    IsSelfAdjoint projZeroZero ∧ projZeroZero * projZeroZero = projZeroZero :=
  ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [projZeroZero, Matrix.star_apply],
    by ext r c; fin_cases r <;> fin_cases c <;> simp [projZeroZero, Matrix.mul_apply]⟩

private lemma isSelfAdjoint_and_idem_projOneOne :
    IsSelfAdjoint projOneOne ∧ projOneOne * projOneOne = projOneOne :=
  ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [projOneOne, Matrix.star_apply],
    by ext r c; fin_cases r <;> fin_cases c <;> simp [projOneOne, Matrix.mul_apply]⟩

/-- Positive non-commuting $2 \times 2$ projection witness: there exist families
`A, B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ` of self-adjoint idempotent matrices satisfying
`A 0 * A 1 ≠ A 1 * A 0` and `AreUnitarilySimilarFamily A B`. -/
theorem exists_noncommuting_projections_areUnitarilySimilarFamily_fin_two :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, IsSelfAdjoint (A i) ∧ A i * A i = A i) ∧
      (∀ i, IsSelfAdjoint (B i) ∧ B i * B i = B i) ∧
      A 0 * A 1 ≠ A 1 * A 0 ∧ AreUnitarilySimilarFamily A B := by
  let pPlus : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹
  let pMinus : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun r c ↦ if r = c then (2 : ℂ)⁻¹ else -(2 : ℂ)⁻¹
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then projZeroZero else pPlus
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then projOneOne else pMinus
  refine ⟨A, B, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · simpa [A] using isSelfAdjoint_and_idem_projZeroZero
    · exact ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [A, pPlus, Matrix.star_apply],
        by ext r c; fin_cases r <;> fin_cases c <;> simp [A, pPlus, Matrix.mul_apply]⟩
  · intro i; fin_cases i
    · simpa [B] using isSelfAdjoint_and_idem_projOneOne
    · exact ⟨by ext r c; fin_cases r <;> fin_cases c <;> simp [B, pMinus, Matrix.star_apply],
        by ext r c; fin_cases r <;> fin_cases c <;>
          simp [B, pMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num⟩
  · intro hcomm; have h01 := congrFun (congrFun hcomm 0) 1
    simp [A, projZeroZero, pPlus, Matrix.mul_apply] at h01
  · rw [areUnitarilySimilarFamily_iff_exists_unitary_mul_eq]
    refine ⟨quarterturnUnitary, quarterturnUnitary_mem, fun i ↦ ?_⟩
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [A, B, projZeroZero, projOneOne, pPlus, pMinus, quarterturnUnitary, Matrix.mul_apply]

/-- Hypothesis-sharpness witness on `Fin 2`: there exist families
`A, B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ` of self-adjoint projections such that `A i` is unitarily
similar to `B i` at each index `i` individually, yet `(A 0 * A 1).trace = 1`,
`(B 0 * B 1).trace = 0`, and `¬ AreUnitarilySimilarFamily A B`. -/
theorem exists_pairwise_unitarilySimilar_not_areUnitarilySimilarFamily_fin_two :
    ∃ A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i, IsSelfAdjoint (A i) ∧ A i * A i = A i) ∧
      (∀ i, IsSelfAdjoint (B i) ∧ B i * B i = B i) ∧
      (∀ i, ∃ U ∈ unitaryGroup (Fin 2) ℂ, U * A i * Uᴴ = B i) ∧
      (A 0 * A 1).trace = 1 ∧ (B 0 * B 1).trace = 0 ∧ ¬ AreUnitarilySimilarFamily A B := by
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ projZeroZero
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun k ↦ if k = 0 then projZeroZero else projOneOne
  have hA_proj : ∀ i, IsSelfAdjoint (A i) ∧ A i * A i = A i :=
    fun _ ↦ isSelfAdjoint_and_idem_projZeroZero
  have hB_proj (i : Fin 2) : IsSelfAdjoint (B i) ∧ B i * B i = B i := by
    fin_cases i <;> [simpa [B] using isSelfAdjoint_and_idem_projZeroZero;
      simpa [B] using isSelfAdjoint_and_idem_projOneOne]
  have htrA : (A 0 * A 1).trace = 1 := by
    simp [A, projZeroZero, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  have htrB : (B 0 * B 1).trace = 0 := by
    simp [B, projZeroZero, projOneOne, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
  refine ⟨A, B, hA_proj, hB_proj, ?_, htrA, htrB, ?_⟩
  · intro i; fin_cases i
    · exact ⟨1, Submonoid.one_mem _, by simp [A, B]⟩
    · refine ⟨quarterturnUnitary, quarterturnUnitary_mem, ?_⟩
      ext r c; fin_cases r <;> fin_cases c <;>
        simp [A, B, projZeroZero, projOneOne, quarterturnUnitary, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · intro hsim
    have htr := (areUnitarilySimilarFamily_iff_forall_trace_list_prod_of_isSelfAdjoint
      (fun i ↦ (hA_proj i).1) (fun i ↦ (hB_proj i).1)).mp hsim [0, 1]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Matrix.mul_one] at htr
    exact one_ne_zero (htrA.symm.trans (htr.trans htrB))

end Witnesses

end Matrix

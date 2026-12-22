module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Multilinear Algebra Varieties, Matrix Congruence Orbits, and Filippov Cofactor Duality

Theory of finite-dimensional `m`-ary multilinear algebra varieties, matrix congruence degenerations,
and Filippov cofactor duality between `n`-ary alternating algebras on `K^{n+1}` and `(n+1) × (n+1)`
matrices:

1. **Matrix congruence orbits and Zariski degenerations (`namespace Matrix`)**: Square matrix
   congruence `Matrix.IsCongruent`, `Matrix.congruenceOrbit`, coordinate flattening
   `Matrix.uncurryLinearEquiv`, and Zariski orbit-closure degeneration
   `Matrix.CongruenceDegeneratesTo` with preorder properties, scalar-cone invariance over
   algebraically closed fields, degeneration to `0` over infinite fields, and the complex analytic
   limit criterion `Matrix.congruenceDegeneratesTo_of_tendsto`.
2. **`m`-ary multilinear algebra structures and varieties (`namespace AlgebraVariety`)**: Bundled
   `m`-ary algebra equivalences `MultilinearAlgEquiv`, structure constant tensors
   `MultilinearAlgStruct R m n`, canonical linear equivalence `multilinearAlgStructEquiv`,
   `GL_n(R)` conjugation action `multilinearConjAction`, orbit-isomorphism correspondence
   `multilinearIsomorphic_iff_nonempty_equiv`, Zariski degenerations `MultilinearDegeneratesTo`,
   and the `GL_n`-invariant Zariski-closed alternating subvariety `alternatingMultilinearVariety`.
3. **Filippov cofactor duality**: Canonical `R`-linear isomorphism `filippovMatrixEquiv`
   (`filippovMatrix` and `filippovFromMatrix`) identifying `n`-ary alternating algebra laws on
   `R^{n+1}` with `Matrix (Fin (n + 1)) (Fin (n + 1)) R`, twisted congruence equivariance
   `filippovMatrix_multilinearConjAction`, and equivalences between `n`-ary algebra
   isomorphism/degeneration and matrix congruence/congruence-degeneration over algebraically closed
   fields for `n ≠ 1`, together with `n = 3` witnesses and `n = 1` sharpness counterexamples.

## Main declarations

- `Matrix.IsCongruent`, `Matrix.congruenceOrbit`, `Matrix.uncurryLinearEquiv`,
  `Matrix.CongruenceDegeneratesTo`, `Matrix.CongruenceDegeneratesTo.smul`,
  `Matrix.congruenceDegeneratesTo_zero`, `Matrix.congruenceDegeneratesTo_of_tendsto`
- `AlgebraVariety.MultilinearAlgEquiv`, `AlgebraVariety.MultilinearAlgStruct`,
  `AlgebraVariety.MultilinearAlgStruct.toMultilinearMap`, `AlgebraVariety.multilinearAlgStructEquiv`
- `AlgebraVariety.multilinearConjAction`, `AlgebraVariety.multilinearConjActionLinearEquiv`,
  `AlgebraVariety.multilinearOrbit`, `AlgebraVariety.MultilinearIsomorphic`,
  `AlgebraVariety.multilinearIsomorphic_iff_nonempty_equiv`,
  `AlgebraVariety.MultilinearDegeneratesTo`, `AlgebraVariety.multilinearDegeneratesTo_zero`
- `AlgebraVariety.alternatingMultilinearSubmodule`,
  `AlgebraVariety.alternatingMultilinearSubmoduleEquiv`,
  `AlgebraVariety.alternatingMultilinearVariety`,
  `AlgebraVariety.isZariskiClosed_alternatingMultilinearVariety`
- `AlgebraVariety.filippovMatrix`, `AlgebraVariety.filippovFromMatrix`,
  `AlgebraVariety.filippovMatrixEquiv`, `AlgebraVariety.filippovMatrix_multilinearConjAction`,
  `AlgebraVariety.multilinearIsomorphic_iff_isCongruent_filippovMatrix`,
  `AlgebraVariety.multilinearDegeneratesTo_iff_congruenceDegeneratesTo_filippovMatrix`

## References

* Ivan Kaygorodov, Yury Volkov, *Degenerations of noncommutative Heisenberg algebras*,
  arXiv:2406.07557 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

private lemma zero_mem_zariskiClosure_of_pow_smul_mem {K σ : Type*} [Field K] [Infinite K]
    {S : Set (σ → K)} {v : σ → K} {k : ℕ} (hk : 0 < k) (h : ∀ t : K, t ≠ 0 → (t ^ k) • v ∈ S) :
    (0 : σ → K) ∈ MvPolynomial.zariskiClosure K S := by
  rw [MvPolynomial.mem_zariskiClosure_iff]; intro f hf
  let Ppoly : σ → Polynomial K := fun p ↦ Polynomial.C (v p) * Polynomial.X ^ k
  let Q : Polynomial K := MvPolynomial.aeval Ppoly f
  have hQ (t : K) : Q.eval t = MvPolynomial.aeval ((t ^ k) • v) f := by
    have hcomp := congrArg (· f) (MvPolynomial.comp_aeval (R := K) Ppoly (Polynomial.aeval t))
    simp only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] at hcomp
    refine (show Q.eval t = _ from hcomp).trans (by
      congr 2; ext p; simp only [Ppoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, Pi.smul_apply, smul_eq_mul, mul_comm])
  have hQ0 : Q = 0 := Polynomial.eq_zero_of_infinite_isRoot Q
    ((Set.finite_singleton (0 : K)).infinite_compl.mono fun t ht ↦ by
      rw [Set.mem_ofPred_eq, Polynomial.IsRoot, hQ]; exact hf _ (h t ht))
  have h0 := hQ 0; rw [hQ0, Polynomial.eval_zero, zero_pow hk.ne', zero_smul] at h0; exact h0.symm

private def mkScalarGL {K : Type*} [Field K] {n : ℕ} (s : K) (hs : s ≠ 0) : GL (Fin n) K :=
  ⟨s • (1 : Matrix (Fin n) (Fin n) K), s⁻¹ • (1 : Matrix (Fin n) (Fin n) K),
    by simp [hs], by simp [hs]⟩

private lemma mkScalarGL_congruence {K : Type*} [Field K] {n : ℕ} (s : K) (hs : s ≠ 0)
    (M : Matrix (Fin n) (Fin n) K) :
    (mkScalarGL s hs).val * M * (mkScalarGL s hs).valᵀ = (s ^ 2) • M := by
  change (s • (1 : Matrix (Fin n) (Fin n) K)) * M * (s • (1 : Matrix (Fin n) (Fin n) K))ᵀ = _
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_smul, sq]

/-! ### 1. Matrix Congruence Orbits and Zariski Degenerations -/

namespace Matrix

section CongruenceOrbit
variable {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]

private lemma gl_congruence_mul (P Q : GL m R) (A : Matrix m m R) :
    (P * Q).val * A * (P * Q).valᵀ = P.val * (Q.val * A * Q.valᵀ) * P.valᵀ := by
  change (P.val * Q.val) * A * (P.val * Q.val)ᵀ = _
  rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

/-- Square matrices `A, B` are congruent over `R` if `P.val * A * P.valᵀ = B` for `P ∈ GL_m(R)`. -/
def IsCongruent (A B : Matrix m m R) : Prop := ∃ P : GL m R, P.val * A * P.valᵀ = B

theorem isCongruent_def {A B : Matrix m m R} :
    A.IsCongruent B ↔ ∃ P : GL m R, P.val * A * P.valᵀ = B := Iff.rfl

@[simp, grind =] theorem isCongruent_iff {A B : Matrix m m R} :
    A.IsCongruent B ↔ ∃ P : GL m R, P.val * A * P.valᵀ = B := Iff.rfl

/-- Matrix congruence is reflexive. -/
theorem IsCongruent.refl (A : Matrix m m R) : A.IsCongruent A := ⟨1, by simp⟩

/-- Matrix congruence is symmetric. -/
theorem IsCongruent.symm {A B : Matrix m m R} (h : A.IsCongruent B) : B.IsCongruent A := by
  rcases h with ⟨P, rfl⟩; exact ⟨P⁻¹, by rw [← gl_congruence_mul P⁻¹ P A, inv_mul_cancel]; simp⟩

/-- Matrix congruence is transitive. -/
theorem IsCongruent.trans {A B C : Matrix m m R} (h₁ : A.IsCongruent B) (h₂ : B.IsCongruent C) :
    A.IsCongruent C := by
  rcases h₁ with ⟨P₁, rfl⟩; rcases h₂ with ⟨P₂, rfl⟩; exact ⟨P₂ * P₁, gl_congruence_mul P₂ P₁ A⟩

/-- The congruence orbit `{B | A.IsCongruent B}` of `A : Matrix m m R` under `GL_m(R)`. -/
def congruenceOrbit (A : Matrix m m R) : Set (Matrix m m R) := {B | A.IsCongruent B}

theorem congruenceOrbit_def (A : Matrix m m R) : congruenceOrbit A = {B | A.IsCongruent B} := rfl

@[simp, grind =] theorem mem_congruenceOrbit_iff {A B : Matrix m m R} :
    B ∈ congruenceOrbit A ↔ A.IsCongruent B := Iff.rfl

/-- Every square matrix belongs to its own congruence orbit. -/
theorem self_mem_congruenceOrbit (A : Matrix m m R) : A ∈ congruenceOrbit A := IsCongruent.refl A

/-- Congruent matrices have identical congruence orbits. -/
theorem congruenceOrbit_eq_of_isCongruent {A B : Matrix m m R} (h : A.IsCongruent B) :
    congruenceOrbit A = congruenceOrbit B := by
  ext C; exact ⟨fun hAC ↦ h.symm.trans hAC, fun hBC ↦ h.trans hBC⟩

@[simp] theorem congruenceOrbit_zero :
    congruenceOrbit (0 : Matrix m m R) = {(0 : Matrix m m R)} := by ext B; simp [eq_comm]
end CongruenceOrbit

/-- Canonical `R`-linear equivalence flattening `n × n` matrices into `(Fin n × Fin n) → R`. -/
def uncurryLinearEquiv (R : Type*) [Semiring R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R ≃ₗ[R] ((Fin n × Fin n) → R) where
  toFun M p := M p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := funext fun ⟨_, _⟩ ↦ rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem uncurryLinearEquiv_apply (R : Type*) [Semiring R] (n : ℕ)
    (M : Matrix (Fin n) (Fin n) R) (p : Fin n × Fin n) : uncurryLinearEquiv R n M p = M p.1 p.2 :=
  rfl

@[simp, grind =] theorem uncurryLinearEquiv_symm_apply (R : Type*) [Semiring R] (n : ℕ)
    (f : (Fin n × Fin n) → R) (i j : Fin n) : (uncurryLinearEquiv R n).symm f i j = f (i, j) := rfl

section CongruenceDegeneration
variable {K : Type*} [Field K] {n : ℕ}

private def congruenceMatEquiv (P : GL (Fin n) K) :
    Matrix (Fin n) (Fin n) K ≃ₗ[K] Matrix (Fin n) (Fin n) K where
  toFun M := P.val * M * P.valᵀ
  invFun M := (P⁻¹).val * M * (P⁻¹).valᵀ
  left_inv M := by dsimp only; rw [← gl_congruence_mul P⁻¹ P M, inv_mul_cancel]; simp
  right_inv M := by dsimp only; rw [← gl_congruence_mul P P⁻¹ M, mul_inv_cancel]; simp
  map_add' _ _ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp

/-- Matrix `A` degenerates by congruence to `B` over `K` if `B` (flattened into `K^{n × n}`) lies
in the Zariski closure of the congruence orbit of `A`. -/
def CongruenceDegeneratesTo (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  uncurryLinearEquiv K n B ∈
    MvPolynomial.zariskiClosure K (uncurryLinearEquiv K n '' congruenceOrbit A)

theorem congruenceDegeneratesTo_def {A B : Matrix (Fin n) (Fin n) K} :
    A.CongruenceDegeneratesTo B ↔ uncurryLinearEquiv K n B ∈
      MvPolynomial.zariskiClosure K (uncurryLinearEquiv K n '' congruenceOrbit A) := Iff.rfl

/-- Polynomial characterization of matrix congruence degeneration. -/
theorem congruenceDegeneratesTo_iff {A B : Matrix (Fin n) (Fin n) K} :
    A.CongruenceDegeneratesTo B ↔ ∀ p : MvPolynomial (Fin n × Fin n) K,
      (∀ P : GL (Fin n) K, MvPolynomial.aeval (uncurryLinearEquiv K n (P.val * A * P.valᵀ)) p = 0) →
        MvPolynomial.aeval (uncurryLinearEquiv K n B) p = 0 := by
  rw [congruenceDegeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]
  refine ⟨fun h p hp ↦ h p ?_, fun h p hp ↦ h p fun P ↦ hp _ ⟨_, ⟨P, rfl⟩, rfl⟩⟩
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩; exact hp P

@[simp] theorem CongruenceDegeneratesTo.refl (A : Matrix (Fin n) (Fin n) K) :
    A.CongruenceDegeneratesTo A :=
  (MvPolynomial.zariskiClosure K).le_closure _ ⟨A, self_mem_congruenceOrbit A, rfl⟩

/-- Congruent matrices degenerate to one another. -/
theorem CongruenceDegeneratesTo.of_isCongruent {A B : Matrix (Fin n) (Fin n) K}
    (h : A.IsCongruent B) : A.CongruenceDegeneratesTo B :=
  (MvPolynomial.zariskiClosure K).le_closure _ ⟨B, h, rfl⟩

private lemma congruenceCoordEquiv_mem_zariskiClosure (P : GL (Fin n) K)
    {A B : Matrix (Fin n) (Fin n) K} (h : A.CongruenceDegeneratesTo B) :
    A.CongruenceDegeneratesTo (P.val * B * P.valᵀ) := by
  let e := (uncurryLinearEquiv K n).symm.trans
    ((congruenceMatEquiv P).trans (uncurryLinearEquiv K n))
  have himg : e '' (uncurryLinearEquiv K n '' congruenceOrbit A) =
      uncurryLinearEquiv K n '' congruenceOrbit A := by
    ext x; simp only [Set.mem_image, mem_congruenceOrbit_iff]; constructor
    · rintro ⟨_, ⟨C, hAC, rfl⟩, rfl⟩
      exact ⟨P.val * C * P.valᵀ, hAC.trans ⟨P, rfl⟩, by simp [e, congruenceMatEquiv]⟩
    · rintro ⟨C, hAC, rfl⟩
      refine ⟨uncurryLinearEquiv K n ((P⁻¹).val * C * (P⁻¹).valᵀ),
        ⟨_, hAC.trans ⟨P⁻¹, rfl⟩, rfl⟩, ?_⟩
      change uncurryLinearEquiv K n (congruenceMatEquiv P ((congruenceMatEquiv P).symm C)) = _
      rw [LinearEquiv.apply_symm_apply]
  rw [congruenceDegeneratesTo_def, show uncurryLinearEquiv K n (P.val * B * P.valᵀ) =
    e (uncurryLinearEquiv K n B) by simp [e, congruenceMatEquiv], ← himg,
    MvPolynomial.zariskiClosure_image_linearEquiv]
  exact ⟨uncurryLinearEquiv K n B, h, rfl⟩

/-- `A` degenerates by congruence to `B` iff the Zariski closure of `congruenceOrbit B` lies in
that of `congruenceOrbit A`. -/
theorem congruenceDegeneratesTo_iff_zariskiClosure_subset {A B : Matrix (Fin n) (Fin n) K} :
    A.CongruenceDegeneratesTo B ↔
      MvPolynomial.zariskiClosure K (uncurryLinearEquiv K n '' congruenceOrbit B) ⊆
        MvPolynomial.zariskiClosure K (uncurryLinearEquiv K n '' congruenceOrbit A) := by
  refine ⟨fun h ↦ ((MvPolynomial.zariskiClosure K).isClosed_closure _).closure_le_iff.mpr ?_,
    fun h ↦ h (CongruenceDegeneratesTo.refl B)⟩
  rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩; exact congruenceCoordEquiv_mem_zariskiClosure P h

/-- Congruence degeneration is transitive. -/
theorem CongruenceDegeneratesTo.trans {A B C : Matrix (Fin n) (Fin n) K}
    (h₁ : A.CongruenceDegeneratesTo B) (h₂ : B.CongruenceDegeneratesTo C) :
    A.CongruenceDegeneratesTo C := (congruenceDegeneratesTo_iff_zariskiClosure_subset.mp h₁) h₂

/-- Congruence degeneration depends only on the congruence classes of its arguments. -/
theorem congruenceDegeneratesTo_congr {A A' B B' : Matrix (Fin n) (Fin n) K}
    (hA : A.IsCongruent A') (hB : B.IsCongruent B') :
    A.CongruenceDegeneratesTo B ↔ A'.CongruenceDegeneratesTo B' :=
  ⟨fun h ↦ (CongruenceDegeneratesTo.of_isCongruent hA.symm).trans
      (h.trans (CongruenceDegeneratesTo.of_isCongruent hB)),
   fun h ↦ (CongruenceDegeneratesTo.of_isCongruent hA).trans
      (h.trans (CongruenceDegeneratesTo.of_isCongruent hB.symm))⟩

@[simp] theorem zero_congruenceDegeneratesTo_iff {B : Matrix (Fin n) (Fin n) K} :
    (0 : Matrix (Fin n) (Fin n) K).CongruenceDegeneratesTo B ↔ B = 0 := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, by rintro rfl; exact CongruenceDegeneratesTo.refl 0⟩
  simpa using (congruenceDegeneratesTo_iff.mp h) (MvPolynomial.X (i, j)) fun P ↦ by simp

/-- Over an infinite field `K`, every square matrix degenerates by congruence to `0`. -/
theorem congruenceDegeneratesTo_zero [Infinite K] (A : Matrix (Fin n) (Fin n) K) :
    A.CongruenceDegeneratesTo 0 := by
  rw [congruenceDegeneratesTo_def, map_zero]
  refine zero_mem_zariskiClosure_of_pow_smul_mem (v := uncurryLinearEquiv K n A) zero_lt_two
    fun t ht ↦ ?_
  rw [← map_smul]; exact ⟨t ^ 2 • A, ⟨mkScalarGL t ht, mkScalarGL_congruence t ht A⟩, rfl⟩
end CongruenceDegeneration

/-- Over an algebraically closed field `K`, the Zariski closure of a congruence orbit is invariant
under arbitrary scalar multiplication (`c • B` for any `c : K`, including `c = 0`). -/
theorem CongruenceDegeneratesTo.smul {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) K} (h : A.CongruenceDegeneratesTo B) (c : K) :
    A.CongruenceDegeneratesTo (c • B) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul]; exact congruenceDegeneratesTo_zero A
  · rcases IsAlgClosed.exists_pow_nat_eq c zero_lt_two with ⟨s, hs⟩
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs; exact hc hs.symm
    exact h.trans (CongruenceDegeneratesTo.of_isCongruent
      ⟨mkScalarGL s hs0, (mkScalarGL_congruence s hs0 B).trans (hs ▸ rfl)⟩)

/-- Complex analytic limit criterion for matrix congruence degeneration: if `(P t).det ≠ 0` for
all `t ≠ 0` and `P t * A * (P t)ᵀ → B` as `t → 0` (`t ≠ 0`), then `A.CongruenceDegeneratesTo B`. -/
theorem congruenceDegeneratesTo_of_tendsto {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℂ}
    {P : ℂ → Matrix (Fin n) (Fin n) ℂ} (hdet : ∀ t : ℂ, t ≠ 0 → (P t).det ≠ 0)
    (htend : Filter.Tendsto (fun t ↦ P t * A * (P t)ᵀ) (nhdsWithin 0 {0}ᶜ) (nhds B)) :
    A.CongruenceDegeneratesTo B := by
  rw [congruenceDegeneratesTo_iff]; intro p hp
  have hcont_u : Continuous (uncurryLinearEquiv ℂ n) :=
    continuous_pi fun q ↦ (continuous_apply q.2).comp (continuous_apply q.1)
  have hcont_p : Continuous (fun f : (Fin n × Fin n) → ℂ ↦ MvPolynomial.aeval f p) := by
    simpa only [MvPolynomial.aeval_eq_eval] using MvPolynomial.continuous_eval (p := p)
  refine tendsto_nhds_unique (((hcont_p.comp hcont_u).tendsto B).comp htend)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hunit : IsUnit (P t).det := isUnit_iff_ne_zero.mpr (hdet t ht)
  exact (hp ⟨P t, (P t)⁻¹, Matrix.mul_nonsing_inv _ hunit, Matrix.nonsing_inv_mul _ hunit⟩).symm
end Matrix

/-! ### 2. Multilinear Algebra Structures, Conjugation Action, and Alternating Varieties -/

namespace AlgebraVariety

section MultilinearAlgEquiv
variable {R V₁ V₂ V₃ : Type*} [CommSemiring R]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
  [AddCommMonoid V₃] [Module R V₃] {m : ℕ}

/-- An `R`-linear isomorphism between `V₁` and `V₂` intertwining `m`-ary multiplications. -/
structure MultilinearAlgEquiv (μ₁ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₁) V₁)
    (μ₂ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₂) V₂) extends V₁ ≃ₗ[R] V₂ where
  /-- Preservation of the `m`-ary multilinear multiplication. -/
  map_multilinear' : ∀ v : Fin m → V₁, toLinearEquiv (μ₁ v) = μ₂ (fun i ↦ toLinearEquiv (v i))

namespace MultilinearAlgEquiv
variable {μ₁ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₁) V₁}
  {μ₂ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₂) V₂}
  {μ₃ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₃) V₃}

/-- `EquivLike` instance on `MultilinearAlgEquiv μ₁ μ₂`. -/
instance instEquivLikeMultilinearAlgEquiv : EquivLike (MultilinearAlgEquiv μ₁ μ₂) V₁ V₂ where
  coe e := e.toLinearEquiv
  inv e := e.toLinearEquiv.symm
  left_inv e := e.toLinearEquiv.left_inv
  right_inv e := e.toLinearEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact LinearEquiv.coe_injective h

/-- `LinearEquivClass` instance on `MultilinearAlgEquiv μ₁ μ₂`. -/
instance instLinearEquivClassMultilinearAlgEquiv :
    LinearEquivClass (MultilinearAlgEquiv μ₁ μ₂) R V₁ V₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp] theorem toLinearEquiv_apply (e : MultilinearAlgEquiv μ₁ μ₂) (x : V₁) :
    e.toLinearEquiv x = e x := rfl

@[ext] theorem ext {e₁ e₂ : MultilinearAlgEquiv μ₁ μ₂} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =] theorem map_multilinear (e : MultilinearAlgEquiv μ₁ μ₂) (v : Fin m → V₁) :
    e (μ₁ v) = μ₂ (fun i ↦ e (v i)) := e.map_multilinear' v

/-- Identity `m`-ary multilinear algebra equivalence. -/
def refl (μ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₁) V₁) : MultilinearAlgEquiv μ μ :=
  ⟨LinearEquiv.refl R V₁, fun _ ↦ rfl⟩

@[simp] theorem refl_apply (μ : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ V₁) V₁) (x : V₁) :
    refl μ x = x := rfl

/-- Inverse of an `m`-ary multilinear algebra equivalence. -/
def symm (e : MultilinearAlgEquiv μ₁ μ₂) : MultilinearAlgEquiv μ₂ μ₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_multilinear' v := e.toLinearEquiv.injective <| by
    rw [e.toLinearEquiv.apply_symm_apply, toLinearEquiv_apply, map_multilinear]
    congr; ext i; exact (e.toLinearEquiv.apply_symm_apply (v i)).symm

@[simp] theorem symm_apply_apply (e : MultilinearAlgEquiv μ₁ μ₂) (x : V₁) : e.symm (e x) = x :=
  e.toLinearEquiv.symm_apply_apply x

@[simp] theorem apply_symm_apply (e : MultilinearAlgEquiv μ₁ μ₂) (y : V₂) : e (e.symm y) = y :=
  e.toLinearEquiv.apply_symm_apply y

@[simp] theorem symm_symm (e : MultilinearAlgEquiv μ₁ μ₂) : e.symm.symm = e := rfl

/-- Composition of `m`-ary multilinear algebra equivalences. -/
def trans (e₁₂ : MultilinearAlgEquiv μ₁ μ₂) (e₂₃ : MultilinearAlgEquiv μ₂ μ₃) :
    MultilinearAlgEquiv μ₁ μ₃ := ⟨e₁₂.toLinearEquiv.trans e₂₃.toLinearEquiv, fun _ ↦ by simp⟩

@[simp] theorem trans_apply (e₁₂ : MultilinearAlgEquiv μ₁ μ₂) (e₂₃ : MultilinearAlgEquiv μ₂ μ₃)
    (x : V₁) : e₁₂.trans e₂₃ x = e₂₃ (e₁₂ x) := rfl
end MultilinearAlgEquiv
end MultilinearAlgEquiv

/-- Structure constant tensor of an `m`-ary multilinear algebra of dimension `n` over `R`, storing
`c (idx, k)` for `μ(e_{idx 0}, ..., e_{idx (m-1)}) = ∑ k, c (idx, k) • e_k`. -/
abbrev MultilinearAlgStruct (R : Type*) (m n : ℕ) : Type _ := ((Fin m → Fin n) × Fin n) → R

section SemiringMultilinearStruct
variable {R : Type*} [CommSemiring R] {m n : ℕ}

private lemma prod_update_coord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : ι → (Fin n → R)) (p : ι) (z : Fin n → R) (idx : ι → Fin n) :
    (∏ r : ι, Function.update v p z r (idx r)) =
      z (idx p) * ∏ r ∈ Finset.univ.erase p, v r (idx r) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p), Function.update_self]
  exact congrArg (z (idx p) * ·) (Finset.prod_congr rfl fun r hr ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)])

/-- The `m`-ary `R`-multilinear multiplication on `Fin n → R` induced by `c`. -/
def MultilinearAlgStruct.toMultilinearMap (c : MultilinearAlgStruct R m n) :
    MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (Fin n → R)) (Fin n → R) where
  toFun v k := ∑ idx : Fin m → Fin n, (∏ r : Fin m, v r (idx r)) * c (idx, k)
  map_update_add' v p x y := funext fun k ↦ by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [prod_update_coord, prod_update_coord, prod_update_coord, Pi.add_apply, add_mul, add_mul]
  map_update_smul' v p a x := funext fun k ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [prod_update_coord, prod_update_coord, Pi.smul_apply, smul_eq_mul]; ring

@[simp, grind =] theorem MultilinearAlgStruct.toMultilinearMap_apply
    (c : MultilinearAlgStruct R m n) (v : Fin m → (Fin n → R)) (k : Fin n) :
    c.toMultilinearMap v k = ∑ idx : Fin m → Fin n, (∏ r : Fin m, v r (idx r)) * c (idx, k) := rfl

/-- Evaluating `c.toMultilinearMap` on standard basis vectors recovers `c (idx, k)`. -/
theorem MultilinearAlgStruct.toMultilinearMap_single (c : MultilinearAlgStruct R m n)
    (idx : Fin m → Fin n) (k : Fin n) :
    c.toMultilinearMap (fun r ↦ Pi.single (idx r) 1) k = c (idx, k) := by
  rw [MultilinearAlgStruct.toMultilinearMap_apply, Finset.sum_eq_single idx]
  · simp only [Pi.single_eq_same, Finset.prod_const_one, one_mul]
  · intro idx' _ hne; have hnot : ¬ ∀ r, idx' r = idx r := fun h ↦ hne (funext h)
    push Not at hnot; rcases hnot with ⟨r, hr⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ r) (Pi.single_eq_of_ne hr 1), zero_mul]
  · intro h; exact (h (Finset.mem_univ idx)).elim

/-- Two `m`-ary structure constant tensors induce the same multilinear map iff they are equal. -/
theorem MultilinearAlgStruct.toMultilinearMap_ext_iff {c₁ c₂ : MultilinearAlgStruct R m n} :
    c₁.toMultilinearMap = c₂.toMultilinearMap ↔ c₁ = c₂ :=
  ⟨fun h ↦ funext fun ⟨idx, k⟩ ↦ by
    simpa only [MultilinearAlgStruct.toMultilinearMap_single] using
      congrArg (fun M ↦ M (fun r ↦ Pi.single (idx r) 1) k) h, fun h ↦ h ▸ rfl⟩

variable (R m n) in
/-- Canonical `R`-linear equivalence between `MultilinearAlgStruct R m n` and `m`-ary
`R`-multilinear maps on `Fin n → R`. -/
def multilinearAlgStructEquiv :
    MultilinearAlgStruct R m n ≃ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (Fin n → R)) (Fin n → R) where
  toFun c := c.toMultilinearMap
  invFun M p := M (fun r ↦ Pi.single (p.1 r) 1) p.2
  left_inv c := funext fun ⟨idx, k⟩ ↦ c.toMultilinearMap_single idx k
  right_inv M := MultilinearMap.ext fun v ↦ funext fun k ↦ by
    have hv : v = fun r ↦ ∑ j : Fin n, v r j • Pi.single (M := fun _ ↦ R) j 1 := by
      ext r j; simp [Pi.single_apply]
    conv_rhs => rw [hv, M.map_sum]
    simp only [MultilinearAlgStruct.toMultilinearMap_apply, Finset.sum_apply,
      MultilinearMap.map_smul_univ, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
  map_add' c₁ c₂ := MultilinearMap.ext fun v ↦ funext fun k ↦ by
    change (c₁ + c₂).toMultilinearMap v k = c₁.toMultilinearMap v k + c₂.toMultilinearMap v k
    simp only [MultilinearAlgStruct.toMultilinearMap_apply, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' r c := MultilinearMap.ext fun v ↦ funext fun k ↦ by
    change (r • c).toMultilinearMap v k = r * c.toMultilinearMap v k
    simp only [MultilinearAlgStruct.toMultilinearMap_apply, Pi.smul_apply, smul_eq_mul,
      mul_left_comm, Finset.mul_sum]

@[simp, grind =] theorem multilinearAlgStructEquiv_apply (c : MultilinearAlgStruct R m n) :
    multilinearAlgStructEquiv R m n c = c.toMultilinearMap := rfl

@[simp, grind =] theorem multilinearAlgStructEquiv_symm_apply
    (M : MultilinearMap (RingHom.id R) (fun _ : Fin m ↦ (Fin n → R)) (Fin n → R))
    (p : (Fin m → Fin n) × Fin n) :
    (multilinearAlgStructEquiv R m n).symm M p = M (fun r ↦ Pi.single (p.1 r) 1) p.2 := rfl

variable (R m n) in
/-- Over `[StrongRankCondition R]`, `MultilinearAlgStruct R m n` has rank `n ^ (m + 1)`. -/
theorem finrank_multilinearAlgStruct [StrongRankCondition R] :
    Module.finrank R (MultilinearAlgStruct R m n) = n ^ (m + 1) := by
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, pow_succ]
end SemiringMultilinearStruct

section GLMultilinearAction
variable {R : Type*} [CommRing R] {m n : ℕ}

/-- Left conjugation action of `GL (Fin n) R` on `m`-ary structure constant tensors. -/
def multilinearConjAction (g : GL (Fin n) R) (c : MultilinearAlgStruct R m n) :
    MultilinearAlgStruct R m n :=
  (multilinearAlgStructEquiv R m n).symm (g.val.mulVecLin.compMultilinearMap
    (c.toMultilinearMap.compLinearMap fun _ ↦ (g⁻¹).val.mulVecLin))

@[simp, grind =] theorem multilinearConjAction_toMultilinearMap (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) (v : Fin m → (Fin n → R)) :
    (multilinearConjAction g c).toMultilinearMap v =
      g.val.mulVec (c.toMultilinearMap fun r ↦ (g⁻¹).val.mulVec (v r)) :=
  congrArg (fun M ↦ M v) ((multilinearAlgStructEquiv R m n).apply_symm_apply _)

/-- Explicit coordinate formula for `multilinearConjAction g c`. -/
theorem multilinearConjAction_apply (g : GL (Fin n) R) (c : MultilinearAlgStruct R m n)
    (idx : Fin m → Fin n) (k : Fin n) :
    multilinearConjAction g c (idx, k) = ∑ a : Fin m → Fin n, ∑ r : Fin n,
      g.val k r * (∏ i : Fin m, (g⁻¹).val (a i) (idx i)) * c (a, r) := by
  have hmul (M : Matrix (Fin n) (Fin n) R) (p q : Fin n) :
      M.mulVec (Pi.single p 1) q = M q p := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← (multilinearConjAction g c).toMultilinearMap_single idx k,
    multilinearConjAction_toMultilinearMap, Matrix.mulVec, dotProduct]
  simp only [MultilinearAlgStruct.toMultilinearMap_apply, hmul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem multilinearConjAction_one (c : MultilinearAlgStruct R m n) :
    multilinearConjAction (1 : GL (Fin n) R) c = c := by
  rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]; exact MultilinearMap.ext fun _ ↦ by simp

@[simp, grind =] theorem multilinearConjAction_mul (g₁ g₂ : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) :
    multilinearConjAction (g₁ * g₂) c = multilinearConjAction g₁ (multilinearConjAction g₂ c) := by
  rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]
  exact MultilinearMap.ext fun _ ↦ by simp [Matrix.mulVec_mulVec]

@[simp] theorem multilinearConjAction_inv_multilinearConjAction (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) : multilinearConjAction g⁻¹ (multilinearConjAction g c) = c :=
  by rw [← multilinearConjAction_mul, inv_mul_cancel, multilinearConjAction_one]

@[simp] theorem multilinearConjAction_multilinearConjAction_inv (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) : multilinearConjAction g (multilinearConjAction g⁻¹ c) = c :=
  by rw [← multilinearConjAction_mul, mul_inv_cancel, multilinearConjAction_one]

/-- The conjugation action of `g ∈ GL_n(R)` as an `R`-linear automorphism. -/
def multilinearConjActionLinearEquiv (g : GL (Fin n) R) :
    MultilinearAlgStruct R m n ≃ₗ[R] MultilinearAlgStruct R m n where
  toFun := multilinearConjAction g
  invFun := multilinearConjAction g⁻¹
  left_inv := multilinearConjAction_inv_multilinearConjAction g
  right_inv := multilinearConjAction_multilinearConjAction_inv g
  map_add' _ _ := by
    rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]; refine MultilinearMap.ext fun _ ↦ ?_
    have h := (multilinearAlgStructEquiv R m n).map_add
    simp only [multilinearAlgStructEquiv_apply] at h; simp [h, Matrix.mulVec_add]
  map_smul' _ _ := by
    rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]; refine MultilinearMap.ext fun _ ↦ ?_
    have h := (multilinearAlgStructEquiv R m n).map_smul
    simp only [multilinearAlgStructEquiv_apply] at h; simp [h, Matrix.mulVec_smul]

@[simp, grind =] theorem multilinearConjActionLinearEquiv_apply (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) :
    multilinearConjActionLinearEquiv g c = multilinearConjAction g c := rfl

@[simp, grind =] theorem multilinearConjActionLinearEquiv_symm_apply (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) :
    (multilinearConjActionLinearEquiv g).symm c = multilinearConjAction g⁻¹ c := rfl

@[simp, grind =] theorem multilinearConjAction_zero (g : GL (Fin n) R) :
    multilinearConjAction g (0 : MultilinearAlgStruct R m n) = 0 :=
  (multilinearConjActionLinearEquiv g).map_zero

/-- The `m`-ary algebra equivalence between `c` and `multilinearConjAction g c` for `g ∈ GL_n(R)`.
-/
def multilinearConjActionEquiv (g : GL (Fin n) R) (c : MultilinearAlgStruct R m n) :
    MultilinearAlgEquiv c.toMultilinearMap (multilinearConjAction g c).toMultilinearMap where
  toFun := g.val.mulVec
  invFun := (g⁻¹).val.mulVec
  left_inv _ := by simp [Matrix.mulVec_mulVec]
  right_inv _ := by simp [Matrix.mulVec_mulVec]
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' _ _ := Matrix.mulVec_smul _ _ _
  map_multilinear' v := by
    change g.val.mulVec (c.toMultilinearMap v) =
      (multilinearConjAction g c).toMultilinearMap (fun i ↦ g.val.mulVec (v i))
    rw [multilinearConjAction_toMultilinearMap]; simp [Matrix.mulVec_mulVec]

/-- The `GL_n(R)`-orbit of an `m`-ary structure constant tensor `c`. -/
def multilinearOrbit (c : MultilinearAlgStruct R m n) : Set (MultilinearAlgStruct R m n) :=
  Set.range (fun g : GL (Fin n) R ↦ multilinearConjAction g c)

@[simp, grind =] theorem mem_multilinearOrbit_iff {c₁ c₂ : MultilinearAlgStruct R m n} :
    c₂ ∈ multilinearOrbit c₁ ↔ ∃ g : GL (Fin n) R, multilinearConjAction g c₁ = c₂ := Iff.rfl

/-- Every `m`-ary structure constant tensor belongs to its own `GL_n(R)`-orbit. -/
theorem self_mem_multilinearOrbit (c : MultilinearAlgStruct R m n) : c ∈ multilinearOrbit c :=
  ⟨1, multilinearConjAction_one c⟩

@[simp] theorem multilinearOrbit_zero :
    multilinearOrbit (0 : MultilinearAlgStruct R m n) = {(0 : MultilinearAlgStruct R m n)} := by
  ext c; simp [eq_comm]

/-- Left action by `g ∈ GL_n(R)` maps `multilinearOrbit c` onto itself. -/
theorem multilinearConjAction_image_multilinearOrbit (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) :
    multilinearConjAction g '' multilinearOrbit c = multilinearOrbit c := by
  ext d; simp only [Set.mem_image, mem_multilinearOrbit_iff]
  exact ⟨fun ⟨_, ⟨h, rfl⟩, hd⟩ ↦ ⟨g * h, by rw [multilinearConjAction_mul, hd]⟩,
    fun ⟨h, hd⟩ ↦ ⟨multilinearConjAction (g⁻¹ * h) c, ⟨g⁻¹ * h, rfl⟩, by
      rw [← multilinearConjAction_mul, mul_inv_cancel_left, hd]⟩⟩

/-- Two `m`-ary structure constant tensors `c₁, c₂` are isomorphic if `c₂ ∈ multilinearOrbit c₁`. -/
def MultilinearIsomorphic (c₁ c₂ : MultilinearAlgStruct R m n) : Prop := c₂ ∈ multilinearOrbit c₁

@[simp, grind =] theorem multilinearIsomorphic_iff {c₁ c₂ : MultilinearAlgStruct R m n} :
    MultilinearIsomorphic c₁ c₂ ↔ ∃ g : GL (Fin n) R, multilinearConjAction g c₁ = c₂ := Iff.rfl

/-- Reflexivity of `MultilinearIsomorphic`. -/
theorem MultilinearIsomorphic.refl (c : MultilinearAlgStruct R m n) : MultilinearIsomorphic c c :=
  self_mem_multilinearOrbit c

/-- Symmetry of `MultilinearIsomorphic`. -/
theorem MultilinearIsomorphic.symm {c₁ c₂ : MultilinearAlgStruct R m n}
    (h : MultilinearIsomorphic c₁ c₂) : MultilinearIsomorphic c₂ c₁ := by
  rcases h with ⟨g, rfl⟩; exact ⟨g⁻¹, multilinearConjAction_inv_multilinearConjAction g c₁⟩

/-- Transitivity of `MultilinearIsomorphic`. -/
theorem MultilinearIsomorphic.trans {c₁ c₂ c₃ : MultilinearAlgStruct R m n}
    (h₁₂ : MultilinearIsomorphic c₁ c₂) (h₂₃ : MultilinearIsomorphic c₂ c₃) :
    MultilinearIsomorphic c₁ c₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩; rcases h₂₃ with ⟨g₂, rfl⟩
  exact ⟨g₂ * g₁, multilinearConjAction_mul g₂ g₁ c₁⟩

/-- Isomorphic `m`-ary structure constant tensors have identical `GL_n(R)`-orbits. -/
theorem multilinearOrbit_eq_of_isomorphic {c₁ c₂ : MultilinearAlgStruct R m n}
    (h : MultilinearIsomorphic c₁ c₂) : multilinearOrbit c₁ = multilinearOrbit c₂ := by
  ext c; exact ⟨fun hc ↦ h.symm.trans hc, fun hc ↦ h.trans hc⟩

/-- Two `m`-ary structure constant tensors lie in the same `GL_n(R)`-orbit iff their associated
`m`-ary multilinear multiplications are isomorphic via `MultilinearAlgEquiv`. -/
theorem multilinearIsomorphic_iff_nonempty_equiv {c₁ c₂ : MultilinearAlgStruct R m n} :
    MultilinearIsomorphic c₁ c₂ ↔
      Nonempty (MultilinearAlgEquiv c₁.toMultilinearMap c₂.toMultilinearMap) := by
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ ⟨multilinearConjActionEquiv g c₁⟩, fun ⟨e⟩ ↦ ?_⟩
  let g : GL (Fin n) R :=
    ⟨LinearMap.toMatrix' e.toLinearEquiv.toLinearMap,
      LinearMap.toMatrix' e.toLinearEquiv.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, LinearMap.toMatrix'_id]⟩
  refine ⟨g, ?_⟩
  rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]; refine MultilinearMap.ext fun v ↦ ?_
  have hg (x : Fin n → R) : g.val.mulVec x = e x := by simp [g]
  have hgi (x : Fin n → R) : (g⁻¹).val.mulVec x = e.symm x := by simp [g]; rfl
  rw [multilinearConjAction_toMultilinearMap, hg]
  simp only [hgi, e.map_multilinear, MultilinearAlgEquiv.apply_symm_apply]
end GLMultilinearAction

section MultilinearDegeneration
variable {K : Type*} [Field K] {m n : ℕ}

/-- Tensor `c₁` degenerates to `c₂` over `K` if `c₂ ∈ zariskiClosure K (multilinearOrbit c₁)`. -/
def MultilinearDegeneratesTo (c₁ c₂ : MultilinearAlgStruct K m n) : Prop :=
  c₂ ∈ MvPolynomial.zariskiClosure K (multilinearOrbit c₁)

theorem multilinearDegeneratesTo_def {c₁ c₂ : MultilinearAlgStruct K m n} :
    MultilinearDegeneratesTo c₁ c₂ ↔ c₂ ∈ MvPolynomial.zariskiClosure K (multilinearOrbit c₁) :=
  Iff.rfl

/-- Polynomial characterization of `m`-ary multilinear degeneration. -/
theorem multilinearDegeneratesTo_iff {c₁ c₂ : MultilinearAlgStruct K m n} :
    MultilinearDegeneratesTo c₁ c₂ ↔ ∀ p : MvPolynomial ((Fin m → Fin n) × Fin n) K,
      (∀ g : GL (Fin n) K, MvPolynomial.aeval (multilinearConjAction g c₁) p = 0) →
        MvPolynomial.aeval c₂ p = 0 := by
  rw [multilinearDegeneratesTo_def, MvPolynomial.mem_zariskiClosure_iff]
  exact ⟨fun h p hp ↦ h p fun _ ⟨g, hg⟩ ↦ hg ▸ hp g, fun h p hp ↦ h p fun g ↦ hp _ ⟨g, rfl⟩⟩

private lemma multilinearConjAction_mem_zariskiClosure_orbit (g : GL (Fin n) K)
    {c₁ c₂ : MultilinearAlgStruct K m n} (h : MultilinearDegeneratesTo c₁ c₂) :
    MultilinearDegeneratesTo c₁ (multilinearConjAction g c₂) := by
  change multilinearConjActionLinearEquiv g c₂ ∈ _
  rw [← multilinearConjAction_image_multilinearOrbit g c₁, show multilinearConjAction g ''
    multilinearOrbit c₁ = multilinearConjActionLinearEquiv g '' multilinearOrbit c₁ from rfl,
    MvPolynomial.zariskiClosure_image_linearEquiv]
  exact ⟨c₂, h, rfl⟩

/-- `c₁` degenerates to `c₂` iff `zariskiClosure (multilinearOrbit c₂) ⊆ zariskiClosure
(multilinearOrbit c₁)`. -/
theorem multilinearDegeneratesTo_iff_zariskiClosure_subset {c₁ c₂ : MultilinearAlgStruct K m n} :
    MultilinearDegeneratesTo c₁ c₂ ↔ MvPolynomial.zariskiClosure K (multilinearOrbit c₂) ⊆
      MvPolynomial.zariskiClosure K (multilinearOrbit c₁) := by
  refine ⟨fun h ↦ ((MvPolynomial.zariskiClosure K).isClosed_closure _).closure_le_iff.mpr ?_,
    fun h ↦ h ((MvPolynomial.zariskiClosure K).le_closure _ (self_mem_multilinearOrbit c₂))⟩
  rintro _ ⟨g, rfl⟩; exact multilinearConjAction_mem_zariskiClosure_orbit g h

@[simp] theorem MultilinearDegeneratesTo.refl (c : MultilinearAlgStruct K m n) :
    MultilinearDegeneratesTo c c :=
  (MvPolynomial.zariskiClosure K).le_closure _ (self_mem_multilinearOrbit c)

/-- Isomorphic `m`-ary structure constant tensors degenerate to one another. -/
theorem MultilinearDegeneratesTo.of_isomorphic {c₁ c₂ : MultilinearAlgStruct K m n}
    (h : MultilinearIsomorphic c₁ c₂) : MultilinearDegeneratesTo c₁ c₂ :=
  (MvPolynomial.zariskiClosure K).le_closure _ h

/-- `m`-ary multilinear degeneration is transitive. -/
theorem MultilinearDegeneratesTo.trans {c₁ c₂ c₃ : MultilinearAlgStruct K m n}
    (h₁₂ : MultilinearDegeneratesTo c₁ c₂) (h₂₃ : MultilinearDegeneratesTo c₂ c₃) :
    MultilinearDegeneratesTo c₁ c₃ :=
  (multilinearDegeneratesTo_iff_zariskiClosure_subset.mp h₁₂) h₂₃

/-- `m`-ary multilinear degeneration depends only on the `GL_n(K)`-isomorphism classes. -/
theorem multilinearDegeneratesTo_congr {c₁ c₁' c₂ c₂' : MultilinearAlgStruct K m n}
    (h₁ : MultilinearIsomorphic c₁ c₁') (h₂ : MultilinearIsomorphic c₂ c₂') :
    MultilinearDegeneratesTo c₁ c₂ ↔ MultilinearDegeneratesTo c₁' c₂' :=
  ⟨fun h ↦ (MultilinearDegeneratesTo.of_isomorphic h₁.symm).trans
      (h.trans (MultilinearDegeneratesTo.of_isomorphic h₂)),
   fun h ↦ (MultilinearDegeneratesTo.of_isomorphic h₁).trans
      (h.trans (MultilinearDegeneratesTo.of_isomorphic h₂.symm))⟩

/-- Every `GL_n(K)`-invariant Zariski-closed subset is closed under degenerations. -/
theorem MultilinearDegeneratesTo.mem_of_isZariskiClosed {V : Set (MultilinearAlgStruct K m n)}
    (hV : (MvPolynomial.zariskiClosure K).IsClosed V)
    (hinv : ∀ g : GL (Fin n) K, ∀ c ∈ V, multilinearConjAction g c ∈ V)
    {c₁ c₂ : MultilinearAlgStruct K m n} (h₁ : c₁ ∈ V) (hdeg : MultilinearDegeneratesTo c₁ c₂) :
    c₂ ∈ V := (hV.closure_le_iff.mpr fun _ hx ↦ by rcases hx with ⟨g, rfl⟩; exact hinv g c₁ h₁) hdeg

@[simp] theorem zero_multilinearDegeneratesTo_iff {c : MultilinearAlgStruct K m n} :
    MultilinearDegeneratesTo (0 : MultilinearAlgStruct K m n) c ↔ c = 0 := by
  refine ⟨fun h ↦ funext fun p ↦ ?_, by rintro rfl; exact MultilinearDegeneratesTo.refl 0⟩
  simpa using (multilinearDegeneratesTo_iff.mp h) (MvPolynomial.X p) fun g ↦ by simp

private lemma multilinearConjAction_mkScalarGL (s : K) (hs : s ≠ 0)
    (c : MultilinearAlgStruct K m n) :
    multilinearConjAction (mkScalarGL s hs) c = (s * (s⁻¹) ^ m) • c := by
  rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]
  refine MultilinearMap.ext fun v ↦ funext fun k ↦ ?_
  have hgv : (mkScalarGL (n := n) s hs).val = s • (1 : Matrix (Fin n) (Fin n) K) := rfl
  have hgiv : ((mkScalarGL (n := n) s hs)⁻¹).val = s⁻¹ • (1 : Matrix (Fin n) (Fin n) K) := rfl
  rw [multilinearConjAction_toMultilinearMap, hgv, hgiv]
  change (s • (1 : Matrix (Fin n) (Fin n) K)).mulVec
    (c.toMultilinearMap fun r ↦ (s⁻¹ • (1 : Matrix (Fin n) (Fin n) K)).mulVec (v r)) k =
    ((s * s⁻¹ ^ m) • c).toMultilinearMap v k
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, MultilinearMap.map_smul_univ,
    RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Pi.smul_apply,
    smul_eq_mul, MultilinearAlgStruct.toMultilinearMap_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Over `[Infinite K]`, whenever `m ≠ 1`, every `m`-ary structure constant tensor degenerates to
`0`. -/
theorem multilinearDegeneratesTo_zero [Infinite K] (hm : m ≠ 1)
    (c : MultilinearAlgStruct K m n) : MultilinearDegeneratesTo c 0 := by
  rcases eq_or_ne m 0 with rfl | hm0
  · refine zero_mem_zariskiClosure_of_pow_smul_mem (v := c) (k := 1) Nat.one_pos fun t ht ↦ ?_
    exact ⟨mkScalarGL t ht, by simpa using multilinearConjAction_mkScalarGL t ht c⟩
  · refine zero_mem_zariskiClosure_of_pow_smul_mem (v := c) (by omega : 0 < m - 1) fun t ht ↦ ?_
    refine ⟨mkScalarGL t⁻¹ (inv_ne_zero ht), ?_⟩
    dsimp only; rw [multilinearConjAction_mkScalarGL, inv_inv]
    have hm1 : 1 + (m - 1) = m := by omega
    have hsc : t⁻¹ * t ^ m = t ^ (m - 1) := by
      conv_lhs => rw [← hm1]; rw [pow_add, pow_one, inv_mul_cancel_left₀ ht]
    rw [hsc]
end MultilinearDegeneration

section AlternatingSubmodule
variable {R : Type*} [CommRing R] {m n : ℕ}

variable (R m n) in
/-- The `R`-submodule of alternating `m`-ary structure constant tensors on `Fin n → R`. -/
def alternatingMultilinearSubmodule : Submodule R (MultilinearAlgStruct R m n) where
  carrier := {c | ∀ (v : Fin m → (Fin n → R)) (p q : Fin m),
    p ≠ q → v p = v q → MultilinearAlgStruct.toMultilinearMap c v = 0}
  zero_mem' v _ _ _ _ := by ext k; simp [MultilinearAlgStruct.toMultilinearMap_apply]
  add_mem' {c₁ c₂} hc₁ hc₂ v p q hpq hv := by
    have h := (multilinearAlgStructEquiv R m n).map_add c₁ c₂
    simp only [multilinearAlgStructEquiv_apply] at h; rw [h]
    change c₁.toMultilinearMap v + c₂.toMultilinearMap v = 0
    rw [hc₁ v p q hpq hv, hc₂ v p q hpq hv, add_zero]
  smul_mem' r {c} hc v p q hpq hv := by
    have h := (multilinearAlgStructEquiv R m n).map_smul r c
    simp only [multilinearAlgStructEquiv_apply] at h; rw [h]
    change r • c.toMultilinearMap v = 0; rw [hc v p q hpq hv, smul_zero]

@[simp, grind =] theorem mem_alternatingMultilinearSubmodule_iff {c : MultilinearAlgStruct R m n} :
    c ∈ alternatingMultilinearSubmodule R m n ↔
      ∀ (v : Fin m → (Fin n → R)) (p q : Fin m), p ≠ q → v p = v q → c.toMultilinearMap v = 0 :=
  Iff.rfl

variable (R m n) in
/-- Canonical `R`-linear equivalence between `alternatingMultilinearSubmodule R m n` and
`AlternatingMap R (Fin n → R) (Fin n → R) (Fin m)`. -/
def alternatingMultilinearSubmoduleEquiv :
    alternatingMultilinearSubmodule R m n ≃ₗ[R]
      AlternatingMap R (Fin n → R) (Fin n → R) (Fin m) where
  toFun c := ⟨MultilinearAlgStruct.toMultilinearMap c.val,
    fun v p q hv hpq ↦ c.property v p q hpq hv⟩
  invFun F := ⟨(multilinearAlgStructEquiv R m n).symm F.toMultilinearMap, fun v p q hpq hv ↦ by
    rw [← multilinearAlgStructEquiv_apply, (multilinearAlgStructEquiv R m n).apply_symm_apply]
    exact F.map_eq_zero_of_eq v hv hpq⟩
  left_inv c := Subtype.ext ((multilinearAlgStructEquiv R m n).symm_apply_apply c.val)
  right_inv F := AlternatingMap.ext fun v ↦
    congrArg (fun M ↦ M v) ((multilinearAlgStructEquiv R m n).apply_symm_apply F.toMultilinearMap)
  map_add' c₁ c₂ := AlternatingMap.ext fun v ↦
    congrArg (fun M ↦ M v) ((multilinearAlgStructEquiv R m n).map_add c₁.val c₂.val)
  map_smul' r c := AlternatingMap.ext fun v ↦
    congrArg (fun M ↦ M v) ((multilinearAlgStructEquiv R m n).map_smul r c.val)

@[simp] theorem alternatingMultilinearSubmoduleEquiv_apply
    (c : alternatingMultilinearSubmodule R m n) (v : Fin m → (Fin n → R)) :
    alternatingMultilinearSubmoduleEquiv R m n c v =
      MultilinearAlgStruct.toMultilinearMap c.val v := rfl

@[simp] theorem alternatingMultilinearSubmoduleEquiv_symm_coe_toMultilinearMap
    (F : AlternatingMap R (Fin n → R) (Fin n → R) (Fin m)) :
    MultilinearAlgStruct.toMultilinearMap
      ((alternatingMultilinearSubmoduleEquiv R m n).symm F).val = F.toMultilinearMap := by
  rw [← multilinearAlgStructEquiv_apply]
  exact (multilinearAlgStructEquiv R m n).apply_symm_apply F.toMultilinearMap

/-- An alternating `m`-ary tensor transforms by `Equiv.Perm.sign σ` under input permutations. -/
theorem map_perm_of_mem_alternatingMultilinearSubmodule {c : MultilinearAlgStruct R m n}
    (hc : c ∈ alternatingMultilinearSubmodule R m n) (idx : Fin m → Fin n) (σ : Equiv.Perm (Fin m))
    (k : Fin n) : c (idx ∘ σ, k) = Equiv.Perm.sign σ • c (idx, k) := by
  let F := alternatingMultilinearSubmoduleEquiv R m n ⟨c, hc⟩
  rw [← c.toMultilinearMap_single (idx ∘ σ) k, ← c.toMultilinearMap_single idx k]
  change F ((fun r ↦ Pi.single (idx r) 1) ∘ σ) k =
    (Equiv.Perm.sign σ • F (fun r ↦ Pi.single (idx r) 1)) k
  rw [F.map_perm]

/-- An alternating `m`-ary structure constant tensor vanishes at every non-injective index tuple. -/
theorem apply_eq_zero_of_not_injective_of_mem_alternatingMultilinearSubmodule
    {c : MultilinearAlgStruct R m n} (hc : c ∈ alternatingMultilinearSubmodule R m n)
    {idx : Fin m → Fin n} (hni : ¬ Function.Injective idx) (k : Fin n) : c (idx, k) = 0 := by
  rw [Function.Injective] at hni; push Not at hni; rcases hni with ⟨p, q, hpq_eq, hpq_ne⟩
  rw [← c.toMultilinearMap_single idx k,
    hc (fun r ↦ Pi.single (idx r) 1) p q hpq_ne (by simp [hpq_eq]), Pi.zero_apply]

/-- `alternatingMultilinearSubmodule` is preserved and reflected by `multilinearConjAction`. -/
theorem multilinearConjAction_mem_alternatingMultilinearSubmodule_iff (g : GL (Fin n) R)
    (c : MultilinearAlgStruct R m n) :
    multilinearConjAction g c ∈ alternatingMultilinearSubmodule R m n ↔
      c ∈ alternatingMultilinearSubmodule R m n := by
  have hfwd : ∀ (h : GL (Fin n) R) (d : MultilinearAlgStruct R m n),
      d ∈ alternatingMultilinearSubmodule R m n →
        multilinearConjAction h d ∈ alternatingMultilinearSubmodule R m n := by
    intro h d hd v p q hpq hv; rw [mem_alternatingMultilinearSubmodule_iff] at hd
    rw [multilinearConjAction_toMultilinearMap,
      hd (fun r ↦ (h⁻¹).val.mulVec (v r)) p q hpq (by simp [hv]), Matrix.mulVec_zero]
  exact ⟨fun h ↦ by simpa using hfwd g⁻¹ _ h, hfwd g c⟩
end AlternatingSubmodule

section AlternatingVariety
variable {K : Type*} [Field K] {m n : ℕ}

variable (K m n) in
/-- The variety of `m`-ary alternating algebras on `K^n`. -/
def alternatingMultilinearVariety : Set (MultilinearAlgStruct K m n) :=
  (alternatingMultilinearSubmodule K m n : Set (MultilinearAlgStruct K m n))

variable (K m n) in
theorem alternatingMultilinearVariety_def : alternatingMultilinearVariety K m n =
    (alternatingMultilinearSubmodule K m n : Set (MultilinearAlgStruct K m n)) := rfl

@[simp, grind =] theorem mem_alternatingMultilinearVariety_iff {c : MultilinearAlgStruct K m n} :
    c ∈ alternatingMultilinearVariety K m n ↔ c ∈ alternatingMultilinearSubmodule K m n := Iff.rfl

/-- `alternatingMultilinearVariety K m n` is `GL_n(K)`-invariant. -/
theorem isInvariant_alternatingMultilinearVariety (g : GL (Fin n) K)
    (c : MultilinearAlgStruct K m n) :
    multilinearConjAction g c ∈ alternatingMultilinearVariety K m n ↔
      c ∈ alternatingMultilinearVariety K m n :=
  multilinearConjAction_mem_alternatingMultilinearSubmodule_iff g c

variable (K m n) in
/-- Over any field `K`, `alternatingMultilinearVariety K m n` is Zariski-closed. -/
theorem isZariskiClosed_alternatingMultilinearVariety :
    (MvPolynomial.zariskiClosure K).IsClosed (alternatingMultilinearVariety K m n) := by
  classical
  let evalAt (v : Fin m → (Fin n → K)) (k : Fin n) : MultilinearAlgStruct K m n →ₗ[K] K :=
    { toFun := fun d ↦ d.toMultilinearMap v k
      map_add' := fun d₁ d₂ ↦ by
        have h := (multilinearAlgStructEquiv K m n).map_add d₁ d₂
        simp only [multilinearAlgStructEquiv_apply] at h; rw [h]; rfl
      map_smul' := fun a d ↦ by
        have h := (multilinearAlgStructEquiv K m n).map_smul a d
        simp only [multilinearAlgStructEquiv_apply] at h; rw [h]; rfl }
  let u : MultilinearAlgStruct K m n →ₗ[K]
      (((Fin m → (Fin n → K)) × Fin m × Fin m × Fin n) → K) :=
    LinearMap.pi fun q ↦
      if q.2.1 ≠ q.2.2.1 ∧ q.1 q.2.1 = q.1 q.2.2.1 then evalAt q.1 q.2.2.2 else 0
  have hker : (LinearMap.ker u : Set (MultilinearAlgStruct K m n)) =
      alternatingMultilinearVariety K m n := by
    ext c; simp only [SetLike.mem_coe, LinearMap.mem_ker, mem_alternatingMultilinearVariety_iff,
      mem_alternatingMultilinearSubmodule_iff]
    refine ⟨fun hu v p q hpq hv ↦ funext fun k ↦ ?_, fun hc ↦ funext fun ⟨v, p, q, k⟩ ↦ ?_⟩
    · simpa [u, evalAt, hpq, hv] using congrFun hu (v, p, q, k)
    · dsimp only [u, LinearMap.pi_apply]; split_ifs with h
      · change c.toMultilinearMap v k = 0; rw [hc v p q h.1 h.2, Pi.zero_apply]
      · rfl
  exact hker ▸ MvPolynomial.zariskiClosure_isClosed_ker u

/-- `alternatingMultilinearVariety K m n` is closed under `MultilinearDegeneratesTo`. -/
theorem MultilinearDegeneratesTo.mem_alternatingMultilinearVariety
    {c₁ c₂ : MultilinearAlgStruct K m n} (hc₁ : c₁ ∈ alternatingMultilinearVariety K m n)
    (hdeg : MultilinearDegeneratesTo c₁ c₂) : c₂ ∈ alternatingMultilinearVariety K m n :=
  hdeg.mem_of_isZariskiClosed (isZariskiClosed_alternatingMultilinearVariety K m n)
    (fun g c hc ↦ (isInvariant_alternatingMultilinearVariety g c).mpr hc) hc₁
end AlternatingVariety

/-! ### 3. Filippov Cofactor Duality -/

section FilippovCommRing
variable {R : Type*} [CommRing R] {n : ℕ}

/-- The Filippov cofactor matrix linear map sending an `n`-ary tensor `c` on `R^{n+1}` to the
`(n + 1) × (n + 1)` matrix with `(i, j)`-entry `(-1)^i * c (i.succAbove, j)`. -/
def filippovMatrix :
    MultilinearAlgStruct R n (n + 1) →ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun c := Matrix.of fun i j ↦ (-1 : R) ^ (i : ℕ) * c (i.succAbove, j)
  map_add' _ _ := by ext i j; simp [mul_add]
  map_smul' _ _ := by ext i j; simp [mul_left_comm]

@[simp, grind =] theorem filippovMatrix_apply
    (c : MultilinearAlgStruct R n (n + 1)) (i j : Fin (n + 1)) :
    filippovMatrix c i j = (-1 : R) ^ (i : ℕ) * c (i.succAbove, j) := rfl

/-- Canonical `R`-linear section sending `M : Matrix (Fin (n + 1)) (Fin (n + 1)) R` to the
alternating `n`-ary tensor on `R^{n+1}` with `v ↦ fun j ↦ ∑ i, (-1)^i * det (...) * M i j`. -/
def filippovFromMatrix :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R →ₗ[R] MultilinearAlgStruct R n (n + 1) :=
  (alternatingMultilinearSubmodule R n (n + 1)).subtype.comp <|
    (alternatingMultilinearSubmoduleEquiv R n (n + 1)).symm.toLinearMap.comp <|
      ∑ i : Fin (n + 1), ((-1 : R) ^ (i : ℕ)) •
        (let d := (Matrix.detRowAlternating :
              AlternatingMap R (Fin n → R) R (Fin n)).compLinearMap
              (LinearMap.funLeft R R i.succAbove)
         ({ toFun := d.smulRight
            map_add' := fun x y ↦ AlternatingMap.ext fun v ↦ smul_add (d v) x y
            map_smul' := fun a x ↦ AlternatingMap.ext fun v ↦ smul_comm (d v) a x } :
            (Fin (n + 1) → R) →ₗ[R]
              AlternatingMap R (Fin (n + 1) → R) (Fin (n + 1) → R) (Fin n))).comp (LinearMap.proj i)

theorem filippovFromMatrix_toMultilinearMap_apply
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (v : Fin n → (Fin (n + 1) → R)) (j : Fin (n + 1)) :
    (filippovFromMatrix M).toMultilinearMap v j = ∑ i : Fin (n + 1),
      (-1 : R) ^ (i : ℕ) * (Matrix.of fun r s : Fin n ↦ v r (i.succAbove s)).det * M i j := by
  let ev : AlternatingMap R (Fin (n + 1) → R) (Fin (n + 1) → R) (Fin n) →ₗ[R] R :=
    ⟨⟨fun F ↦ F v j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  dsimp only [filippovFromMatrix, LinearMap.comp_apply, Submodule.coe_subtype,
    LinearEquiv.coe_toLinearMap]
  rw [alternatingMultilinearSubmoduleEquiv_symm_coe_toMultilinearMap, LinearMap.sum_apply,
    AlternatingMap.coe_multilinearMap]
  change ev (∑ i : Fin (n + 1), _) = _; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change (-1 : R) ^ (i : ℕ) * (Matrix.detRowAlternating (fun r ↦ v r ∘ i.succAbove) * M i j) = _
    rw [mul_assoc]; rfl

/-- For every `(n + 1) × (n + 1)` matrix `M`, `filippovFromMatrix M` is alternating. -/
theorem filippovFromMatrix_mem_alternating (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    filippovFromMatrix M ∈ alternatingMultilinearSubmodule R n (n + 1) := by
  dsimp only [filippovFromMatrix, LinearMap.comp_apply, Submodule.coe_subtype]; exact Subtype.prop _

/-- `filippovMatrix` is a left inverse to `filippovFromMatrix`. -/
@[simp, grind =] theorem filippovMatrix_filippovFromMatrix
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) : filippovMatrix (filippovFromMatrix M) = M := by
  ext i₀ j
  rw [filippovMatrix_apply,
    ← MultilinearAlgStruct.toMultilinearMap_single (filippovFromMatrix M) i₀.succAbove j,
    filippovFromMatrix_toMultilinearMap_apply, Finset.sum_eq_single i₀]
  · have hmat : (Matrix.of fun r s : Fin n ↦
        (Pi.single (i₀.succAbove r) (1 : R) : Fin (n + 1) → R) (i₀.succAbove s)) = 1 := by
      ext r s; simp [Pi.single_apply, Fin.succAbove_right_injective.eq_iff, Matrix.one_apply,
        eq_comm]
    rw [hmat, Matrix.det_one, mul_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, one_mul]
  · intro i _ hne; rcases Fin.exists_succAbove_eq hne with ⟨r₀, hr₀⟩
    have hdet : (Matrix.of fun r s : Fin n ↦
        (Pi.single (i₀.succAbove r) (1 : R) : Fin (n + 1) → R) (i.succAbove s)).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero r₀ fun s ↦ by
        simp only [Matrix.of_apply, hr₀]; exact Pi.single_eq_of_ne (Fin.succAbove_ne i s) 1
    rw [hdet, mul_zero, zero_mul]
  · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim

private lemma exists_succAbove_comp_perm {idx : Fin n → Fin (n + 1)}
    (hinj : Function.Injective idx) :
    ∃ (i : Fin (n + 1)) (σ : Equiv.Perm (Fin n)), idx = i.succAbove ∘ σ := by
  have hcard : ((Finset.univ : Finset (Fin (n + 1))) \ Finset.univ.image idx).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_image_of_injective _ hinj]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel_left]
  rcases Finset.card_eq_one.mp hcard with ⟨i, hi_eq⟩
  have hi_mem : i ∈ (Finset.univ : Finset (Fin (n + 1))) \ Finset.univ.image idx :=
    hi_eq ▸ Finset.mem_singleton_self i
  have hne : ∀ r : Fin n, idx r ≠ i := fun r hr ↦
    (Finset.mem_sdiff.mp hi_mem).2 (hr ▸ Finset.mem_image_of_mem idx (Finset.mem_univ r))
  choose g hg using fun r ↦ Fin.exists_succAbove_eq (hne r)
  have hginj : Function.Injective g := fun r₁ r₂ h ↦ hinj (by rw [← hg r₁, ← hg r₂, h])
  exact ⟨i, Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj),
    funext fun r ↦ (hg r).symm⟩

private lemma eq_of_filippovMatrix_eq {c₁ c₂ : MultilinearAlgStruct R n (n + 1)}
    (hc₁ : c₁ ∈ alternatingMultilinearSubmodule R n (n + 1))
    (hc₂ : c₂ ∈ alternatingMultilinearSubmodule R n (n + 1))
    (heq : filippovMatrix c₁ = filippovMatrix c₂) : c₁ = c₂ := by
  have hsucc (i j : Fin (n + 1)) : c₁ (i.succAbove, j) = c₂ (i.succAbove, j) :=
    (isUnit_one.neg.pow (i : ℕ)).mul_left_cancel (congrFun (congrFun heq i) j)
  ext ⟨idx, j⟩; by_cases hinj : Function.Injective idx
  · rcases exists_succAbove_comp_perm hinj with ⟨i, σ, rfl⟩
    rw [map_perm_of_mem_alternatingMultilinearSubmodule hc₁ i.succAbove σ j,
      map_perm_of_mem_alternatingMultilinearSubmodule hc₂ i.succAbove σ j, hsucc i j]
  · rw [apply_eq_zero_of_not_injective_of_mem_alternatingMultilinearSubmodule hc₁ hinj j,
      apply_eq_zero_of_not_injective_of_mem_alternatingMultilinearSubmodule hc₂ hinj j]

/-- On `alternatingMultilinearSubmodule R n (n + 1)`, `filippovFromMatrix` inverts `filippovMatrix`.
-/
theorem filippovFromMatrix_filippovMatrix {c : MultilinearAlgStruct R n (n + 1)}
    (hc : c ∈ alternatingMultilinearSubmodule R n (n + 1)) :
    filippovFromMatrix (filippovMatrix c) = c :=
  eq_of_filippovMatrix_eq (filippovFromMatrix_mem_alternating _) hc
    (filippovMatrix_filippovFromMatrix _)

variable (R n) in
/-- Bundled Filippov `R`-linear equivalence between `n`-ary alternating algebra laws on `R^{n+1}`
and `(n + 1) × (n + 1)` matrices over `R`. -/
def filippovMatrixEquiv :
    alternatingMultilinearSubmodule R n (n + 1) ≃ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  LinearEquiv.ofLinearMap
    (filippovMatrix.comp (alternatingMultilinearSubmodule R n (n + 1)).subtype)
    (filippovFromMatrix.codRestrict _ filippovFromMatrix_mem_alternating)
    (LinearMap.ext filippovMatrix_filippovFromMatrix)
    (LinearMap.ext fun c ↦ Subtype.ext (filippovFromMatrix_filippovMatrix c.property))

@[simp, grind =] theorem filippovMatrixEquiv_apply
    (c : alternatingMultilinearSubmodule R n (n + 1)) :
    filippovMatrixEquiv R n c = filippovMatrix c.val := rfl

@[simp, grind =] theorem filippovMatrixEquiv_symm_coe (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    ((filippovMatrixEquiv R n).symm M).val = filippovFromMatrix M := rfl

/-- Over any commutative ring `R`, for `c ∈ alternatingMultilinearSubmodule R n (n + 1)` and
`g ∈ GL_{n+1}(R)`, `filippovMatrix (multilinearConjAction g c)` equals
`(g⁻¹).val.det • (g.val * filippovMatrix c * g.valᵀ)`. -/
theorem filippovMatrix_multilinearConjAction_commRing {c : MultilinearAlgStruct R n (n + 1)}
    (hc : c ∈ alternatingMultilinearSubmodule R n (n + 1)) (g : GL (Fin (n + 1)) R) :
    filippovMatrix (multilinearConjAction g c) =
      (g⁻¹).val.det • (g.val * filippovMatrix c * g.valᵀ) := by
  have hadj : (g⁻¹).val.adjugate = (g⁻¹).val.det • g.val := by
    calc (g⁻¹).val.adjugate
        = (g.val * (g⁻¹).val) * (g⁻¹).val.adjugate := by rw [Units.mul_inv g, Matrix.one_mul]
      _ = g.val * ((g⁻¹).val * (g⁻¹).val.adjugate) := by rw [Matrix.mul_assoc]
      _ = (g⁻¹).val.det • g.val := by rw [Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.smul_mul, ← Matrix.smul_mul, ← hadj]; ext i j
  rw [filippovMatrix_apply,
    ← MultilinearAlgStruct.toMultilinearMap_single (multilinearConjAction g c) i.succAbove j,
    multilinearConjAction_toMultilinearMap, ← filippovFromMatrix_filippovMatrix hc]
  have hmul (p q : Fin (n + 1)) : (g⁻¹).val.mulVec (Pi.single p 1) q = (g⁻¹).val q p := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdet (a : Fin (n + 1)) :
      (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (a : ℕ) *
        (Matrix.of fun r s : Fin n ↦
          ((g⁻¹).val.mulVec (Pi.single (i.succAbove r) 1)) (a.succAbove s)).det =
        (g⁻¹).val.adjugate i a := by
    have hsub : (Matrix.of fun r s : Fin n ↦
        ((g⁻¹).val.mulVec (Pi.single (i.succAbove r) 1)) (a.succAbove s)) =
        ((g⁻¹).val.submatrix a.succAbove i.succAbove)ᵀ := by
      ext r s; rw [Matrix.of_apply, Matrix.transpose_apply, Matrix.submatrix_apply, hmul]
    rw [hsub, Matrix.det_transpose, Matrix.adjugate_fin_succ_eq_det_submatrix, ← pow_add,
      Nat.add_comm]
  rw [Matrix.mulVec, dotProduct]
  simp only [filippovFromMatrix_toMultilinearMap_apply, filippovMatrix_filippovFromMatrix,
    Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦ by rw [← hdet a]; ring
end FilippovCommRing

/-- Over a field `K`, for `c ∈ alternatingMultilinearSubmodule K n (n + 1)` and `g ∈ GL_{n+1}(K)`,
`filippovMatrix (multilinearConjAction g c) = (g.val.det)⁻¹ • (g.val * filippovMatrix c * g.valᵀ)`.
-/
theorem filippovMatrix_multilinearConjAction {K : Type*} [Field K] {n : ℕ}
    {c : MultilinearAlgStruct K n (n + 1)} (hc : c ∈ alternatingMultilinearSubmodule K n (n + 1))
    (g : GL (Fin (n + 1)) K) :
    filippovMatrix (multilinearConjAction g c) =
      (g.val.det)⁻¹ • (g.val * filippovMatrix c * g.valᵀ) := by
  rw [filippovMatrix_multilinearConjAction_commRing hc g]
  have hdet_mul : g.val.det * (g⁻¹).val.det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv g, Matrix.det_one]
  rw [eq_inv_of_mul_eq_one_right hdet_mul]

section FilippovAlgClosed
variable {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ}

/-- **Filippov Cofactor Isomorphism Duality**: Over an algebraically closed field `K`, whenever
`n ≠ 1`, two `n`-ary alternating algebra structures `c₁, c₂` on `K^{n+1}` are isomorphic iff their
Filippov cofactor matrices `filippovMatrix c₁` and `filippovMatrix c₂` are congruent. -/
theorem multilinearIsomorphic_iff_isCongruent_filippovMatrix (hn : n ≠ 1)
    {c₁ c₂ : MultilinearAlgStruct K n (n + 1)}
    (hc₁ : c₁ ∈ alternatingMultilinearVariety K n (n + 1))
    (hc₂ : c₂ ∈ alternatingMultilinearVariety K n (n + 1)) :
    MultilinearIsomorphic c₁ c₂ ↔ Matrix.IsCongruent (filippovMatrix c₁) (filippovMatrix c₂) := by
  constructor
  · rintro ⟨g, rfl⟩; rw [filippovMatrix_multilinearConjAction hc₁ g]
    have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero
    rcases IsAlgClosed.exists_pow_nat_eq (g.val.det)⁻¹ zero_lt_two with ⟨s, hs⟩
    have hs0 : s ≠ 0 := by
      rintro rfl; rw [zero_pow two_ne_zero] at hs; exact (inv_ne_zero hdet) hs.symm
    refine ⟨mkScalarGL s hs0 * g, ?_⟩
    have hug : (mkScalarGL s hs0 * g).val = s • g.val := by simp [mkScalarGL]
    rw [hug, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      ← sq, hs]
  · rintro ⟨P, hP⟩
    have hdetP : P.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit).ne_zero
    have hex : ∃ s : K, s ≠ 0 ∧ (s ^ (n + 1) * P.val.det)⁻¹ * s ^ 2 = 1 := by
      match n with
      | 0 =>
        refine ⟨P.val.det, hdetP, ?_⟩
        have hp1 : P.val.det ^ (0 + 1) = P.val.det := pow_one P.val.det
        rw [hp1, sq, inv_mul_cancel₀ (mul_ne_zero hdetP hdetP)]
      | 1 => exact (hn rfl).elim
      | k + 2 =>
        rcases IsAlgClosed.exists_pow_nat_eq (P.val.det)⁻¹ (Nat.succ_pos k) with ⟨s, hs⟩
        have hs0 : s ≠ 0 := by
          rintro rfl; rw [zero_pow (Nat.succ_ne_zero k)] at hs; exact (inv_ne_zero hdetP) hs.symm
        refine ⟨s, hs0, ?_⟩
        have hpow : s ^ (k + 2 + 1) * P.val.det = s ^ 2 := by
          calc s ^ (k + 2 + 1) * P.val.det = s ^ 2 * (s ^ (k + 1) * P.val.det) := by ring
            _ = s ^ 2 := by rw [hs, inv_mul_cancel₀ hdetP, mul_one]
        rw [hpow, inv_mul_cancel₀ (pow_ne_zero 2 hs0)]
    rcases hex with ⟨s, hs0, hscale⟩
    let u := mkScalarGL (n := n + 1) s hs0
    refine ⟨u * P, eq_of_filippovMatrix_eq
      ((multilinearConjAction_mem_alternatingMultilinearSubmodule_iff (u * P) c₁).mpr hc₁) hc₂ ?_⟩
    rw [filippovMatrix_multilinearConjAction hc₁ (u * P)]
    have huP : (u * P).val = s • P.val := by simp [u, mkScalarGL]
    rw [huP, Matrix.det_smul, Fintype.card_fin, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, hP, smul_smul, mul_assoc _ s s, ← sq, hscale,
      one_smul]

/-- Over an algebraically closed field `K` with `n ≠ 1`, `filippovMatrix` maps `multilinearOrbit c`
onto `Matrix.congruenceOrbit (filippovMatrix c)` for `c ∈ alternatingMultilinearVariety K n (n+1)`.
-/
theorem filippovMatrix_image_multilinearOrbit (hn : n ≠ 1)
    {c : MultilinearAlgStruct K n (n + 1)} (hc : c ∈ alternatingMultilinearVariety K n (n + 1)) :
    filippovMatrix '' multilinearOrbit c = Matrix.congruenceOrbit (filippovMatrix c) := by
  ext B; constructor
  · rintro ⟨c', hc', rfl⟩
    have hc'_alt : c' ∈ alternatingMultilinearVariety K n (n + 1) := by
      rcases hc' with ⟨g, rfl⟩; exact (isInvariant_alternatingMultilinearVariety g c).mpr hc
    exact (multilinearIsomorphic_iff_isCongruent_filippovMatrix hn hc hc'_alt).mp hc'
  · intro hB
    refine ⟨filippovFromMatrix B, (multilinearIsomorphic_iff_isCongruent_filippovMatrix hn hc
      (filippovFromMatrix_mem_alternating B)).mpr ?_, filippovMatrix_filippovFromMatrix B⟩
    rwa [filippovMatrix_filippovFromMatrix]

/-- **Filippov Cofactor Degeneration Duality**: Over an algebraically closed field `K`, whenever
`n ≠ 1`, an `n`-ary alternating algebra structure `c₁` on `K^{n+1}` degenerates to an `n`-ary
alternating algebra structure `c₂` iff `filippovMatrix c₁` degenerates by congruence to
`filippovMatrix c₂`. -/
theorem multilinearDegeneratesTo_iff_congruenceDegeneratesTo_filippovMatrix (hn : n ≠ 1)
    {c₁ c₂ : MultilinearAlgStruct K n (n + 1)}
    (hc₁ : c₁ ∈ alternatingMultilinearVariety K n (n + 1))
    (hc₂ : c₂ ∈ alternatingMultilinearVariety K n (n + 1)) :
    MultilinearDegeneratesTo c₁ c₂ ↔
      Matrix.CongruenceDegeneratesTo (filippovMatrix c₁) (filippovMatrix c₂) := by
  let f : MultilinearAlgStruct K n (n + 1) →ₗ[K] ((Fin (n + 1) × Fin (n + 1)) → K) :=
    (Matrix.uncurryLinearEquiv K (n + 1)).toLinearMap ∘ₗ filippovMatrix
  let g : ((Fin (n + 1) × Fin (n + 1)) → K) →ₗ[K] MultilinearAlgStruct K n (n + 1) :=
    filippovFromMatrix ∘ₗ (Matrix.uncurryLinearEquiv K (n + 1)).symm.toLinearMap
  have hleft_alt : ∀ d ∈ alternatingMultilinearVariety K n (n + 1), g (f d) = d := fun d hd ↦ by
    simp [f, g, filippovFromMatrix_filippovMatrix hd]
  have hleft_orb : Set.LeftInvOn g f (multilinearOrbit c₁) := by
    rintro _ ⟨h, rfl⟩; exact hleft_alt _ ((isInvariant_alternatingMultilinearVariety h c₁).mpr hc₁)
  have himg : f '' multilinearOrbit c₁ =
      Matrix.uncurryLinearEquiv K (n + 1) '' Matrix.congruenceOrbit (filippovMatrix c₁) := by
    change (Matrix.uncurryLinearEquiv K (n + 1) ∘ filippovMatrix) '' multilinearOrbit c₁ = _
    rw [Set.image_comp, filippovMatrix_image_multilinearOrbit hn hc₁]
  rw [Matrix.congruenceDegeneratesTo_def, ← himg,
    MvPolynomial.zariskiClosure_image_linearMap_of_leftInvOn f g hleft_orb,
    multilinearDegeneratesTo_def]
  change _ ↔ f c₂ ∈ f '' MvPolynomial.zariskiClosure K (multilinearOrbit c₁)
  refine ⟨fun h ↦ ⟨c₂, h, rfl⟩, fun ⟨c', hc', hfc⟩ ↦ ?_⟩
  rw [← hleft_alt c₂ hc₂, ← hfc, MvPolynomial.leftInvOn_zariskiClosure f g hleft_orb hc']
  exact hc'
end FilippovAlgClosed

/-! ### 4. Non-Vacuity and Hypothesis-Sharpness Witnesses (`n = 3` vs `n = 1`) -/

section Witnesses

/-- Concrete `4`-dimensional ternary (`n = 3`) alternating algebra over `ℂ` attached via Filippov
duality to the rank-`1` symmetric matrix `E_{0,0}`. -/
def filippovRankOneWitness : MultilinearAlgStruct ℂ 3 4 :=
  filippovFromMatrix (Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 0 then 1 else 0)

/-- Concrete `4`-dimensional ternary (`n = 3`) alternating algebra over `ℂ` attached via Filippov
duality to the rank-`2` skew-symmetric matrix `E_{0,1} - E_{1,0}`. -/
def filippovSkewWitness : MultilinearAlgStruct ℂ 3 4 :=
  filippovFromMatrix (Matrix.of fun i j : Fin 4 ↦
    if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0)

/-- Non-vacuity witness in dimension `4` (`n = 3 ≠ 1`): `filippovRankOneWitness` and
`filippovSkewWitness` are non-isomorphic `3`-ary alternating algebras over `ℂ` with proper
degeneration to `0`. -/
theorem filippovRankOneWitness_noniso_and_degeneratesTo_zero :
    filippovRankOneWitness ∈ alternatingMultilinearVariety ℂ 3 4 ∧
      filippovSkewWitness ∈ alternatingMultilinearVariety ℂ 3 4 ∧
      ¬ MultilinearIsomorphic filippovRankOneWitness filippovSkewWitness ∧
      MultilinearDegeneratesTo filippovRankOneWitness 0 ∧
      ¬ MultilinearIsomorphic filippovRankOneWitness 0 := by
  have hc₁ : filippovRankOneWitness ∈ alternatingMultilinearVariety ℂ 3 4 :=
    filippovFromMatrix_mem_alternating _
  have hc₂ : filippovSkewWitness ∈ alternatingMultilinearVariety ℂ 3 4 :=
    filippovFromMatrix_mem_alternating _
  refine ⟨hc₁, hc₂, ?_, ?_, ?_⟩
  · rw [multilinearIsomorphic_iff_isCongruent_filippovMatrix (by decide) hc₁ hc₂]; intro hcong
    have hskew : (filippovMatrix filippovSkewWitness)ᵀ = -filippovMatrix filippovSkewWitness := by
      rw [filippovSkewWitness, filippovMatrix_filippovFromMatrix]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rcases hcong.symm with ⟨Q, hQ⟩
    have htr : (Q.val * filippovMatrix filippovSkewWitness * Q.valᵀ)ᵀ =
        -(Q.val * filippovMatrix filippovSkewWitness * Q.valᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc, hskew, Matrix.neg_mul, Matrix.mul_neg]
    rw [hQ, filippovRankOneWitness, filippovMatrix_filippovFromMatrix] at htr
    have h00 := congrFun (congrFun htr 0) 0; norm_num at h00
  · rw [multilinearDegeneratesTo_iff_congruenceDegeneratesTo_filippovMatrix (by decide) hc₁
      (alternatingMultilinearSubmodule ℂ 3 4).zero_mem, map_zero]
    exact Matrix.congruenceDegeneratesTo_zero _
  · intro hiso; rcases hiso.symm with ⟨g, hg⟩; dsimp only at hg
    rw [multilinearConjAction_zero] at hg
    have hmat := congrArg filippovMatrix hg.symm
    rw [filippovRankOneWitness, filippovMatrix_filippovFromMatrix, map_zero] at hmat
    have h00 := congrFun (congrFun hmat 0) 0; norm_num at h00

/-- The identity `1`-ary algebra law on `ℂ^2` (`μ(v) = v 0`). -/
def filippovSharpnessId : MultilinearAlgStruct ℂ 1 2 :=
  (multilinearAlgStructEquiv ℂ 1 2).symm
    { toFun := fun v ↦ v 0
      map_update_add' := fun _ p _ _ ↦ by rw [Subsingleton.elim p 0]; simp
      map_update_smul' := fun _ p _ _ ↦ by rw [Subsingleton.elim p 0]; simp }

/-- Sharpness of `n ≠ 1` in `multilinearDegeneratesTo_zero`,
`multilinearIsomorphic_iff_isCongruent_filippovMatrix`, and
`multilinearDegeneratesTo_iff_congruenceDegeneratesTo_filippovMatrix`: for `n = 1` on `ℂ^2`,
`filippovSharpnessId` and `-filippovSharpnessId` are alternating `1`-ary structures whose Filippov
matrices are congruent over `ℂ`, yet `filippovSharpnessId` is fixed by all of `GL_2(ℂ)`. -/
theorem filippov_sharpness_counterexample_arity_one :
    filippovSharpnessId ∈ alternatingMultilinearVariety ℂ 1 2 ∧
      (-filippovSharpnessId) ∈ alternatingMultilinearVariety ℂ 1 2 ∧
      ¬ MultilinearDegeneratesTo filippovSharpnessId 0 ∧
      Matrix.IsCongruent (filippovMatrix filippovSharpnessId)
        (filippovMatrix (-filippovSharpnessId)) ∧
      ¬ MultilinearIsomorphic filippovSharpnessId (-filippovSharpnessId) ∧
      Matrix.CongruenceDegeneratesTo (filippovMatrix filippovSharpnessId)
        (filippovMatrix (-filippovSharpnessId)) ∧
      ¬ MultilinearDegeneratesTo filippovSharpnessId (-filippovSharpnessId) := by
  have halt : filippovSharpnessId ∈ alternatingMultilinearVariety ℂ 1 2 := by
    rw [mem_alternatingMultilinearVariety_iff, mem_alternatingMultilinearSubmodule_iff]
    exact fun _ p q hpq _ ↦ (hpq (Subsingleton.elim p q)).elim
  have halt_neg : (-filippovSharpnessId) ∈ alternatingMultilinearVariety ℂ 1 2 :=
    (alternatingMultilinearSubmodule ℂ 1 2).neg_mem halt
  have hid_eval (x : Fin 1 → (Fin 2 → ℂ)) : filippovSharpnessId.toMultilinearMap x = x 0 :=
    congrArg (fun M ↦ M x) ((multilinearAlgStructEquiv ℂ 1 2).apply_symm_apply _)
  have hid_00 : filippovSharpnessId (fun _ ↦ 0, 0) = 1 := by simp [filippovSharpnessId]
  have hfix (g : GL (Fin 2) ℂ) :
      multilinearConjAction g filippovSharpnessId = filippovSharpnessId := by
    rw [← MultilinearAlgStruct.toMultilinearMap_ext_iff]; refine MultilinearMap.ext fun v ↦ ?_
    rw [multilinearConjAction_toMultilinearMap, hid_eval, hid_eval, Matrix.mulVec_mulVec,
      Units.mul_inv g, Matrix.one_mulVec]
  have hnot_deg (d : MultilinearAlgStruct ℂ 1 2)
      (hne : d (fun _ ↦ 0, 0) ≠ 1) : ¬ MultilinearDegeneratesTo filippovSharpnessId d := by
    intro hdeg
    let q : MvPolynomial ((Fin 1 → Fin 2) × Fin 2) ℂ := MvPolynomial.X (fun _ ↦ 0, 0) - 1
    have hq := (multilinearDegeneratesTo_iff.mp hdeg) q fun g ↦ by rw [hfix g]; simp [q, hid_00]
    simp only [q, map_sub, map_one, MvPolynomial.aeval_X, sub_eq_zero] at hq; exact hne hq
  have hcong : Matrix.IsCongruent (filippovMatrix filippovSharpnessId)
      (filippovMatrix (-filippovSharpnessId)) :=
    ⟨mkScalarGL Complex.I Complex.I_ne_zero, by
      rw [map_neg, mkScalarGL_congruence, Complex.I_sq, neg_one_smul]⟩
  have hnot_deg_neg : ¬ MultilinearDegeneratesTo filippovSharpnessId (-filippovSharpnessId) :=
    hnot_deg _ (by rw [Pi.neg_apply, hid_00]; norm_num)
  exact ⟨halt, halt_neg, hnot_deg 0 (by norm_num), hcong,
    fun hiso ↦ hnot_deg_neg (MultilinearDegeneratesTo.of_isomorphic hiso),
    Matrix.CongruenceDegeneratesTo.of_isCongruent hcong, hnot_deg_neg⟩
end Witnesses

end AlgebraVariety

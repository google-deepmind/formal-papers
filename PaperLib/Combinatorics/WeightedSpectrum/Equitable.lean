module

public import PaperLib.Algebra.Lie.Generation
public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy

import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Invariant-Subspace Characteristic Polynomials, Block-Equitable Matrices, and Kronecker Spectra

This module develops invariant-subspace characteristic polynomial factorizations, the spectral
quotient factorization of block-equitable real matrices, and exact characteristic polynomials and
energies for scaled all-ones-minus-identity matrices `c • onesSubOne (Fin n) ℝ` and their
Kronecker products `c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)`, reusing
`Matrix.onesSubOne` from `PaperLib.Algebra.Lie.Generation`, Mathlib's Kronecker product `⊗ₖ`,
and `Matrix.charpolyEnergy` / `Matrix.IsHermitian.energy` from
`PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy`.

## Main declarations

- **Invariant-subspace characteristic polynomial lemmas (`LinearMap`)**:
  - `LinearMap.charpoly_eq_of_conj`: conjugation invariance `(e.conj f).charpoly = f.charpoly`.
  - `LinearMap.charpoly_restrict_dvd`: the characteristic polynomial of an invariant restriction
    divides `f.charpoly`.
  - `LinearMap.charpoly_smul_one`: characteristic polynomial of `μ • 1` is
    `(X - C μ) ^ finrank R M`.
  - `LinearMap.X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem`: an eigenspace submodule `S` of
    eigenvalue `μ` contributes `(X - C μ) ^ finrank K S ∣ f.charpoly`.
  - `LinearMap.charpoly_eq_mul_of_isCompl_invariant`: complementary `f`-invariant submodules factor
    `f.charpoly = (f.restrict hS).charpoly * (f.restrict hT).charpoly`.
- **Block-equitable matrices, quotient matrices, and equitable subspaces (`Matrix`)**:
  - `Matrix.blockEquitableMatrix`, `Matrix.blockEquitableMatrix_def`,
    `Matrix.blockEquitableMatrix_apply`, `Matrix.blockEquitableMatrix_apply_self`,
    `Matrix.blockEquitableMatrix_apply_same_block`, `Matrix.blockEquitableMatrix_apply_of_ne_fst`,
    `Matrix.isSymm_blockEquitableMatrix`, `Matrix.isHermitian_blockEquitableMatrix`.
  - `Matrix.blockEquitableQuotient`, `Matrix.blockEquitableQuotient_def`,
    `Matrix.blockEquitableQuotient_apply`, `Matrix.blockEquitableQuotient_apply_self`,
    `Matrix.blockEquitableQuotient_apply_of_ne`.
  - `Matrix.blockConstSubspace`, `Matrix.mem_blockConstSubspace_iff`,
    `Matrix.blockZeroSumSubspace`, `Matrix.mem_blockZeroSumSubspace_iff`,
    `Matrix.isCompl_blockConstSubspace_blockZeroSumSubspace`.
  - `Matrix.blockConstEquiv`, `Matrix.blockConstEquiv_apply`, `Matrix.blockConstEquiv_symm_apply`,
    `Matrix.blockConstEquiv_symm_apply_eq`, `Matrix.blockZeroSumEquiv`,
    `Matrix.blockZeroSumEquiv_apply_zero`, `Matrix.blockZeroSumEquiv_apply_of_ne_zero`,
    `Matrix.blockZeroSumEquiv_symm_apply`.
  - `Matrix.mulVec_blockEquitableMatrix_of_mem_blockConstSubspace`,
    `Matrix.mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace`,
    `Matrix.charpoly_blockEquitableMatrix`, `Matrix.charpolyEnergy_blockEquitableMatrix`,
    `Matrix.energy_blockEquitableMatrix`.
- **Spectrum and energy of `c • onesSubOne` and its Kronecker product (`Matrix`)**:
  - `Matrix.isSymm_onesSubOne`, `Matrix.isHermitian_onesSubOne`,
    `Matrix.isHermitian_smul_onesSubOne`, `Matrix.charpoly_smul_onesSubOne`,
    `Matrix.charpolyEnergy_smul_onesSubOne`, `Matrix.energy_smul_onesSubOne`.
  - `Matrix.isSymm_onesSubOne_kronecker`, `Matrix.isHermitian_onesSubOne_kronecker`,
    `Matrix.isHermitian_smul_onesSubOne_kronecker`, `Matrix.charpoly_smul_onesSubOne_kronecker`,
    `Matrix.charpolyEnergy_smul_onesSubOne_kronecker`, `Matrix.energy_smul_onesSubOne_kronecker`.

## References

* Nijara Konch, A. Bharali, S. Pirzada, *On the eigenvalues and energy of the $A_\alpha$-matrix
  of graphs*, arXiv:2304.00554 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial Kronecker

/-! ### 1. Invariant-Subspace Characteristic Polynomial Lemmas -/

namespace LinearMap

section ConjugationAndDirectSum

variable {R M M₁ M₂ : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]
  [AddCommGroup M₁] [Module R M₁] [Module.Free R M₁] [Module.Finite R M₁]
  [AddCommGroup M₂] [Module R M₂] [Module.Free R M₂] [Module.Finite R M₂]

/-- Conjugating an endomorphism of a finite free module by a linear equivalence preserves its
characteristic polynomial. -/
theorem charpoly_eq_of_conj (e : M₁ ≃ₗ[R] M₂) (f : Module.End R M₁) :
    (e.conj f).charpoly = f.charpoly :=
  e.charpoly_conj f

/-- The characteristic polynomial of the scalar endomorphism `μ • 1` on a finite free module over
a commutative ring with the strong rank condition is `(X - C μ) ^ finrank R M`. -/
theorem charpoly_smul_one [StrongRankCondition R] (μ : R) :
    (μ • (1 : Module.End R M)).charpoly =
      (Polynomial.X - Polynomial.C μ) ^ Module.finrank R M := by
  have h : μ • (1 : Module.End R M) = 0 - (-μ) • 1 := by simp
  rw [h, charpoly_sub_smul, charpoly_zero, Polynomial.pow_comp, Polynomial.X_comp, map_neg,
    ← sub_eq_add_neg]

/-- If `S` and `T` are complementary `f`-invariant submodules (both finite free over `R`), then the
characteristic polynomial of `f` factors as `(f.restrict hS).charpoly * (f.restrict hT).charpoly`.
-/
theorem charpoly_eq_mul_of_isCompl_invariant (f : Module.End R M) {S T : Submodule R M}
    [Module.Free R S] [Module.Finite R S] [Module.Free R T] [Module.Finite R T]
    (hST : IsCompl S T) (hS : ∀ x ∈ S, f x ∈ S) (hT : ∀ x ∈ T, f x ∈ T) :
    f.charpoly = (f.restrict hS).charpoly * (f.restrict hT).charpoly := by
  let e : (S × T) ≃ₗ[R] M := Submodule.prodEquivOfIsCompl S T hST
  have hconj : e.conj ((f.restrict hS).prodMap (f.restrict hT)) = f := by
    apply LinearMap.ext
    intro x
    have hcomp : e (((f.restrict hS).prodMap (f.restrict hT)) (e.symm x)) = f x := by
      rw [Submodule.coe_prodEquivOfIsCompl']
      have h1 : (((f.restrict hS).prodMap (f.restrict hT)) (e.symm x)).1 =
          f.restrict hS (e.symm x).1 := rfl
      have h2 : (((f.restrict hS).prodMap (f.restrict hT)) (e.symm x)).2 =
          f.restrict hT (e.symm x).2 := rfl
      rw [h1, h2]
      simp only [restrict_apply, ← map_add]
      have hx : ((e.symm x).1 : M) + ((e.symm x).2 : M) = x := e.apply_symm_apply x
      rw [hx]
    simpa [LinearEquiv.conj_apply] using hcomp
  conv_lhs => rw [← hconj]
  rw [charpoly_eq_of_conj, charpoly_prodMap]

end ConjugationAndDirectSum

section FieldInvariant

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]

/-- If `S` is an `f`-invariant subspace of a finite-dimensional vector space `M` over a field `K`,
then the characteristic polynomial of `f.restrict hS` divides `f.charpoly`. -/
theorem charpoly_restrict_dvd (f : Module.End K M) (S : Submodule K M)
    (hS : ∀ x ∈ S, f x ∈ S) :
    (f.restrict hS).charpoly ∣ f.charpoly :=
  ⟨(S.mapQ S f hS).charpoly, charpoly_eq_charpoly_restrict_mul_charpoly_mapQ S f hS⟩

/-- If an endomorphism `f` of a finite-dimensional `K`-vector space acts on a subspace `S` by
multiplication by `μ`, then `(X - C μ) ^ finrank K S` divides `f.charpoly`. -/
theorem X_sub_C_pow_finrank_dvd_charpoly_of_forall_mem (f : Module.End K M)
    (S : Submodule K M) (μ : K) (hS : ∀ x ∈ S, f x = μ • x) :
    (Polynomial.X - Polynomial.C μ) ^ Module.finrank K S ∣ f.charpoly := by
  have hinv : ∀ x ∈ S, f x ∈ S := fun x hx ↦ by
    rw [hS x hx]
    exact S.smul_mem μ hx
  have hres : f.restrict hinv = μ • (1 : Module.End K S) := by
    ext ⟨x, hx⟩
    exact hS x hx
  have hdvd := charpoly_restrict_dvd f S hinv
  rwa [hres, charpoly_smul_one] at hdvd

end FieldInvariant

end LinearMap

/-! ### 2. Block-Equitable Matrices, Quotient Factorization, and Energy -/

namespace Matrix

section BlockEquitableDefs

variable {ι : Type*} [DecidableEq ι]

/-- The **block-equitable real matrix** on `Σ i : ι, Fin (p i)` with diagonal entries `0`,
off-diagonal intra-block entries `c i` inside block `i`, and inter-block entries `b i j` between
distinct blocks `i ≠ j`. -/
def blockEquitableMatrix (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ) :
    Matrix (Σ i : ι, Fin (p i)) (Σ i : ι, Fin (p i)) ℝ :=
  Matrix.of fun u v ↦ if u = v then 0 else if u.1 = v.1 then c u.1 else b u.1 v.1

/-- Definitional expansion of `Matrix.blockEquitableMatrix`. -/
theorem blockEquitableMatrix_def (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ) :
    blockEquitableMatrix p c b =
      Matrix.of fun u v ↦ if u = v then 0 else if u.1 = v.1 then c u.1 else b u.1 v.1 :=
  rfl

/-- Entrywise evaluation of `Matrix.blockEquitableMatrix`. -/
@[simp, grind =]
theorem blockEquitableMatrix_apply (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    (u v : Σ i : ι, Fin (p i)) :
    blockEquitableMatrix p c b u v =
      if u = v then 0 else if u.1 = v.1 then c u.1 else b u.1 v.1 :=
  rfl

/-- Diagonal entries of `Matrix.blockEquitableMatrix` vanish. -/
theorem blockEquitableMatrix_apply_self (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    (u : Σ i : ι, Fin (p i)) :
    blockEquitableMatrix p c b u u = 0 := by
  simp

/-- Distinct indices in the same block `i` have entry `c i` in `Matrix.blockEquitableMatrix`. -/
theorem blockEquitableMatrix_apply_same_block (p : ι → ℕ) (c : ι → ℝ)
    (b : Matrix ι ι ℝ) (i : ι) {a a' : Fin (p i)} (h : a ≠ a') :
    blockEquitableMatrix p c b ⟨i, a⟩ ⟨i, a'⟩ = c i := by
  have hne : (⟨i, a⟩ : Σ j : ι, Fin (p j)) ≠ ⟨i, a'⟩ := fun heq ↦
    h (eq_of_heq (Sigma.mk.inj heq).2)
  simp [hne]

/-- Indices in distinct blocks `u.1 ≠ v.1` have entry `b u.1 v.1` in
`Matrix.blockEquitableMatrix`. -/
theorem blockEquitableMatrix_apply_of_ne_fst (p : ι → ℕ) (c : ι → ℝ)
    (b : Matrix ι ι ℝ) {u v : Σ i : ι, Fin (p i)} (h : u.1 ≠ v.1) :
    blockEquitableMatrix p c b u v = b u.1 v.1 := by
  have hne : u ≠ v := fun heq ↦ h (congrArg Sigma.fst heq)
  simp [hne, h]

/-- If the inter-block weight matrix `b` is symmetric, then `blockEquitableMatrix p c b` is
symmetric. -/
theorem isSymm_blockEquitableMatrix (p : ι → ℕ) (c : ι → ℝ) {b : Matrix ι ι ℝ}
    (hb : b.IsSymm) :
    (blockEquitableMatrix p c b).IsSymm := by
  ext u v
  simp only [transpose_apply, blockEquitableMatrix_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · have hvu : v ≠ u := Ne.symm huv
    by_cases h1 : u.1 = v.1
    · simp [huv, hvu, h1]
    · have h1' : v.1 ≠ u.1 := Ne.symm h1
      simp only [huv, hvu, h1, h1', ↓reduceIte]
      exact hb.apply u.1 v.1

/-- If the inter-block weight matrix `b` is symmetric, then `blockEquitableMatrix p c b` is
Hermitian. -/
theorem isHermitian_blockEquitableMatrix (p : ι → ℕ) (c : ι → ℝ) {b : Matrix ι ι ℝ}
    (hb : b.IsSymm) :
    (blockEquitableMatrix p c b).IsHermitian :=
  isHermitian_iff_isSymm.mpr (isSymm_blockEquitableMatrix p c hb)

/-- The **block-equitable quotient matrix** on `ι`, with diagonal entries `(p i - 1) * c i` and
off-diagonal entries `p j * b i j`. -/
def blockEquitableQuotient (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then ((p i - 1 : ℕ) : ℝ) * c i else (p j : ℝ) * b i j

/-- Definitional expansion of `Matrix.blockEquitableQuotient`. -/
theorem blockEquitableQuotient_def (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ) :
    blockEquitableQuotient p c b =
      Matrix.of fun i j ↦ if i = j then ((p i - 1 : ℕ) : ℝ) * c i else (p j : ℝ) * b i j :=
  rfl

/-- Entrywise evaluation of `Matrix.blockEquitableQuotient`. -/
@[simp, grind =]
theorem blockEquitableQuotient_apply (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    (i j : ι) :
    blockEquitableQuotient p c b i j =
      if i = j then ((p i - 1 : ℕ) : ℝ) * c i else (p j : ℝ) * b i j :=
  rfl

/-- Diagonal entries of `Matrix.blockEquitableQuotient` equal `((p i - 1 : ℕ) : ℝ) * c i`. -/
theorem blockEquitableQuotient_apply_self (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    (i : ι) :
    blockEquitableQuotient p c b i i = ((p i - 1 : ℕ) : ℝ) * c i := by
  simp

/-- Off-diagonal entries of `Matrix.blockEquitableQuotient` equal `(p j : ℝ) * b i j`. -/
theorem blockEquitableQuotient_apply_of_ne (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    {i j : ι} (h : i ≠ j) :
    blockEquitableQuotient p c b i j = (p j : ℝ) * b i j := by
  simp [h]

end BlockEquitableDefs

section BlockSubspaces

variable {ι : Type*}

/-- The subspace of vectors on `Σ i : ι, Fin (p i)` that are constant on every block `i`. -/
def blockConstSubspace (p : ι → ℕ) : Submodule ℝ ((Σ i : ι, Fin (p i)) → ℝ) where
  carrier := {x | ∀ i (a a' : Fin (p i)), x ⟨i, a⟩ = x ⟨i, a'⟩}
  add_mem' hx hy i a a' := by simp [hx i a a', hy i a a']
  zero_mem' _ _ _ := rfl
  smul_mem' r x hx i a a' := by simp [hx i a a']

/-- Membership characterization for `Matrix.blockConstSubspace`. -/
@[simp, grind =]
theorem mem_blockConstSubspace_iff (p : ι → ℕ) (x : (Σ i : ι, Fin (p i)) → ℝ) :
    x ∈ blockConstSubspace p ↔ ∀ i (a a' : Fin (p i)), x ⟨i, a⟩ = x ⟨i, a'⟩ :=
  Iff.rfl

/-- The subspace of vectors on `Σ i : ι, Fin (p i)` whose entries sum to `0` on every block `i`.
-/
def blockZeroSumSubspace (p : ι → ℕ) : Submodule ℝ ((Σ i : ι, Fin (p i)) → ℝ) where
  carrier := {x | ∀ i, ∑ a : Fin (p i), x ⟨i, a⟩ = 0}
  add_mem' hx hy i := by simp [Finset.sum_add_distrib, hx i, hy i]
  zero_mem' _ := by simp
  smul_mem' r x hx i := by simp [← Finset.mul_sum, hx i]

/-- Membership characterization for `Matrix.blockZeroSumSubspace`. -/
@[simp, grind =]
theorem mem_blockZeroSumSubspace_iff (p : ι → ℕ) (x : (Σ i : ι, Fin (p i)) → ℝ) :
    x ∈ blockZeroSumSubspace p ↔ ∀ i, ∑ a : Fin (p i), x ⟨i, a⟩ = 0 :=
  Iff.rfl

/-- When every block is nonempty (`∀ i, 1 ≤ p i`), `blockConstSubspace p` and
`blockZeroSumSubspace p` are complementary subspaces of `(Σ i : ι, Fin (p i)) → ℝ`. -/
theorem isCompl_blockConstSubspace_blockZeroSumSubspace (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    IsCompl (blockConstSubspace p) (blockZeroSumSubspace p) := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hxConst hxZero
    ext ⟨i, a⟩
    have hsum : ∑ a' : Fin (p i), x ⟨i, a'⟩ = (p i : ℝ) * x ⟨i, a⟩ := by
      have hcongr : ∑ a' : Fin (p i), x ⟨i, a'⟩ = ∑ _a' : Fin (p i), x ⟨i, a⟩ :=
        Finset.sum_congr rfl fun a' _ ↦ hxConst i a' a
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h0 : (p i : ℝ) * x ⟨i, a⟩ = 0 := by rw [← hsum, hxZero i]
    have hp_ne : (p i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hp i)
    exact (mul_eq_zero.mp h0).resolve_left hp_ne
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    let y : (Σ i : ι, Fin (p i)) → ℝ :=
      fun u ↦ (∑ a' : Fin (p u.1), x ⟨u.1, a'⟩) / (p u.1 : ℝ)
    let z : (Σ i : ι, Fin (p i)) → ℝ := x - y
    have hy : y ∈ blockConstSubspace p := fun _ _ _ ↦ rfl
    have hz : z ∈ blockZeroSumSubspace p := by
      intro i
      have hp_ne : (p i : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (hp i)
      simp only [z, Pi.sub_apply, Finset.sum_sub_distrib, y]
      have hconst :
          ∑ _a : Fin (p i), (∑ a' : Fin (p i), x ⟨i, a'⟩) / (p i : ℝ) =
            ∑ a' : Fin (p i), x ⟨i, a'⟩ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_div_cancel₀ _ hp_ne]
      rw [hconst, sub_self]
    have hxy : x = y + z := by simp [z]
    rw [hxy]
    exact Submodule.add_mem_sup hy hz

/-- The canonical linear equivalence between block-indexed vectors `ι → ℝ` and the
block-constant subspace `blockConstSubspace p` when all blocks are nonempty (`∀ i, 1 ≤ p i`). -/
def blockConstEquiv (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (ι → ℝ) ≃ₗ[ℝ] blockConstSubspace p where
  toFun y := ⟨fun u ↦ y u.1, fun _ _ _ ↦ rfl⟩
  invFun x i := x.val ⟨i, ⟨0, hp i⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv x := Subtype.ext <| funext fun ⟨i, a⟩ ↦ x.property i ⟨0, hp i⟩ a

/-- Forward evaluation of `Matrix.blockConstEquiv`. -/
@[simp]
theorem blockConstEquiv_apply (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (y : ι → ℝ)
    (u : Σ i : ι, Fin (p i)) :
    (blockConstEquiv p hp y : (Σ i : ι, Fin (p i)) → ℝ) u = y u.1 :=
  rfl

/-- Inverse evaluation of `Matrix.blockConstEquiv`. -/
@[simp]
theorem blockConstEquiv_symm_apply (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (x : blockConstSubspace p) (i : ι) :
    (blockConstEquiv p hp).symm x i = (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ :=
  rfl

/-- The inverse of `Matrix.blockConstEquiv` agrees with evaluation at any coordinate `a` in block
`i`. -/
theorem blockConstEquiv_symm_apply_eq (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (x : blockConstSubspace p) (i : ι) (a : Fin (p i)) :
    (blockConstEquiv p hp).symm x i = (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, a⟩ :=
  x.property i ⟨0, hp i⟩ a

private lemma sum_fin_eq_zero_add_succ {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ a : Fin n, f a =
      f ⟨0, hn⟩ + ∑ k : Fin (n - 1), f ⟨k.val + 1, by omega⟩ := by
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [← (finCongr heq).sum_comp, Fin.sum_univ_succ]
  congr 1

/-- The canonical linear equivalence between `((Σ i : ι, Fin (p i - 1)) → ℝ)` and
`blockZeroSumSubspace p`, placing the negated block sum in coordinate `0` of each block. -/
def blockZeroSumEquiv (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) :
    ((Σ i : ι, Fin (p i - 1)) → ℝ) ≃ₗ[ℝ] blockZeroSumSubspace p where
  toFun y :=
    ⟨fun u ↦ if h : u.2.val = 0 then -(∑ k : Fin (p u.1 - 1), y ⟨u.1, k⟩)
      else y ⟨u.1, ⟨u.2.val - 1, by have := u.2.isLt; omega⟩⟩, by
      intro i
      rw [sum_fin_eq_zero_add_succ (hp i)]
      simp⟩
  invFun x u := x.val ⟨u.1, ⟨u.2.val + 1, by have := u.2.isLt; have := hp u.1; omega⟩⟩
  map_add' y₁ y₂ := by
    apply Subtype.ext
    funext ⟨i, a⟩
    by_cases h : a.val = 0
    · simp only [h, ↓reduceDIte, Pi.add_apply, Submodule.coe_add, Finset.sum_add_distrib]
      ring
    · simp [h]
  map_smul' r y := by
    apply Subtype.ext
    funext ⟨i, a⟩
    by_cases h : a.val = 0
    · simp [h, Finset.mul_sum]
    · simp [h]
  left_inv y := by
    funext ⟨i, k⟩
    simp
  right_inv x := by
    apply Subtype.ext
    funext ⟨i, a⟩
    by_cases h : a.val = 0
    · have ha : a = ⟨0, hp i⟩ := Fin.ext h
      have hsum := x.property i
      rw [sum_fin_eq_zero_add_succ (hp i)] at hsum
      simp only [h, ↓reduceDIte]
      rw [ha]
      linarith
    · simp only [h, ↓reduceDIte]
      have ha : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin (p i)) = a :=
        Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero h))
      rw [ha]

/-- Forward evaluation of `Matrix.blockZeroSumEquiv` at the zero coordinate of block `i`. -/
@[simp]
theorem blockZeroSumEquiv_apply_zero (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (y : (Σ i : ι, Fin (p i - 1)) → ℝ) (i : ι) :
    (blockZeroSumEquiv p hp y : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ =
      -(∑ k : Fin (p i - 1), y ⟨i, k⟩) := by
  rfl

/-- Forward evaluation of `Matrix.blockZeroSumEquiv` at a nonzero coordinate `a` of block `i`. -/
@[simp]
theorem blockZeroSumEquiv_apply_of_ne_zero (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (y : (Σ i : ι, Fin (p i - 1)) → ℝ) (i : ι) {a : Fin (p i)} (ha : a.val ≠ 0) :
    (blockZeroSumEquiv p hp y : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, a⟩ =
      y ⟨i, ⟨a.val - 1, by have := a.isLt; omega⟩⟩ := by
  simp [blockZeroSumEquiv, ha]

/-- Inverse evaluation of `Matrix.blockZeroSumEquiv`. -/
@[simp]
theorem blockZeroSumEquiv_symm_apply (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (x : blockZeroSumSubspace p) (i : ι) (k : Fin (p i - 1)) :
    (blockZeroSumEquiv p hp).symm x ⟨i, k⟩ =
      (x : (Σ j : ι, Fin (p j)) → ℝ)
        ⟨i, ⟨k.val + 1, by have := k.isLt; have := hp i; omega⟩⟩ :=
  rfl

end BlockSubspaces

section BlockEquitableSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On `blockConstSubspace p`, multiplication by `blockEquitableMatrix p c b` acts on block
values via `blockEquitableQuotient p c b`. -/
theorem mulVec_blockEquitableMatrix_of_mem_blockConstSubspace
    (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    {x : (Σ i : ι, Fin (p i)) → ℝ} (hx : x ∈ blockConstSubspace p)
    (i : ι) (a : Fin (p i)) :
    (blockEquitableMatrix p c b *ᵥ x) ⟨i, a⟩ =
      (blockEquitableQuotient p c b *ᵥ fun j ↦ x ⟨j, ⟨0, hp j⟩⟩) i := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hterm :
        ∑ a' : Fin (p i), blockEquitableMatrix p c b ⟨i, a⟩ ⟨i, a'⟩ * x ⟨i, a'⟩ =
          ∑ a' : Fin (p i), (if a = a' then (0 : ℝ) else c i * x ⟨i, ⟨0, hp i⟩⟩) := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      by_cases ha : a = a'
      · subst ha
        simp
      · rw [blockEquitableMatrix_apply_same_block p c b i ha, hx i a' ⟨0, hp i⟩]
        simp [ha]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hcard : (Finset.univ.filter fun a' : Fin (p i) ↦ a ≠ a').card = p i - 1 := by
      have hfilt : (Finset.univ.filter fun a' : Fin (p i) ↦ a ≠ a') = Finset.univ.erase a := by
        ext a'
        simp [ne_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    rw [hcard, nsmul_eq_mul, blockEquitableQuotient_apply_self]
    ring
  · have hterm :
        ∑ a' : Fin (p j), blockEquitableMatrix p c b ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ =
          ∑ _a' : Fin (p j), b i j * x ⟨j, ⟨0, hp j⟩⟩ := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [blockEquitableMatrix_apply_of_ne_fst p c b hij, hx j a' ⟨0, hp j⟩]
    rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      blockEquitableQuotient_apply_of_ne p c b hij]
    ring

/-- On `blockZeroSumSubspace p`, multiplication by `blockEquitableMatrix p c b` scales block `i` by
`-c i`. -/
theorem mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace
    (p : ι → ℕ) (c : ι → ℝ) (b : Matrix ι ι ℝ)
    {x : (Σ i : ι, Fin (p i)) → ℝ} (hx : x ∈ blockZeroSumSubspace p)
    (i : ι) (a : Fin (p i)) :
    (blockEquitableMatrix p c b *ᵥ x) ⟨i, a⟩ = -(c i) * x ⟨i, a⟩ := by
  rw [mulVec, dotProduct, Fintype.sum_sigma]
  have hzero : ∀ j : ι, j ≠ i →
      ∑ a' : Fin (p j),
        blockEquitableMatrix p c b ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ = 0 := by
    intro j hj
    have hcongr :
        ∑ a' : Fin (p j), blockEquitableMatrix p c b ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ =
          ∑ a' : Fin (p j), b i j * x ⟨j, a'⟩ :=
      Finset.sum_congr rfl fun a' _ ↦ by
        rw [blockEquitableMatrix_apply_of_ne_fst p c b (Ne.symm hj)]
    rw [hcongr, ← Finset.mul_sum, hx j, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ hzero j hj) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hdiag :
      ∑ a' : Fin (p i), blockEquitableMatrix p c b ⟨i, a⟩ ⟨i, a'⟩ * x ⟨i, a'⟩ +
          c i * x ⟨i, a⟩ =
        ∑ a' : Fin (p i), c i * x ⟨i, a'⟩ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
      ← Finset.sum_erase_add (Finset.univ : Finset (Fin (p i))) (fun a' ↦ c i * x ⟨i, a'⟩)
        (Finset.mem_univ a)]
    simp only [blockEquitableMatrix_apply_self, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun a' ha' ↦ ?_
    rw [blockEquitableMatrix_apply_same_block p c b i (Ne.symm (Finset.mem_erase.mp ha').1)]
  rw [← Finset.mul_sum, hx i, mul_zero] at hdiag
  linarith

/-- **Block-equitable quotient characteristic polynomial factorization**: when all blocks are
nonempty (`∀ i, 1 ≤ p i`), the characteristic polynomial of `blockEquitableMatrix p c b` factors
as `(blockEquitableQuotient p c b).charpoly * ∏ i, (X + C (c i)) ^ (p i - 1)`. -/
theorem charpoly_blockEquitableMatrix (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (c : ι → ℝ) (b : Matrix ι ι ℝ) :
    (blockEquitableMatrix p c b).charpoly =
      (blockEquitableQuotient p c b).charpoly *
        ∏ i : ι, (Polynomial.X + Polynomial.C (c i)) ^ (p i - 1) := by
  let M := blockEquitableMatrix p c b
  let Q := blockEquitableQuotient p c b
  have hConstInv : ∀ x ∈ blockConstSubspace p, M.mulVecLin x ∈ blockConstSubspace p := by
    intro x hx i a a'
    simp only [M, mulVecLin_apply,
      mulVec_blockEquitableMatrix_of_mem_blockConstSubspace p hp c b hx]
  have hZeroInv : ∀ x ∈ blockZeroSumSubspace p, M.mulVecLin x ∈ blockZeroSumSubspace p := by
    intro x hx i
    have hcongr :
        ∑ a : Fin (p i), (M *ᵥ x) ⟨i, a⟩ = ∑ a : Fin (p i), -(c i) * x ⟨i, a⟩ :=
      Finset.sum_congr rfl fun a _ ↦
        mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace p c b hx i a
    simp only [mulVecLin_apply, hcongr, ← Finset.mul_sum, hx i, mul_zero]
  have hfactor :
      M.charpoly =
        (M.mulVecLin.restrict hConstInv).charpoly * (M.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← charpoly_mulVecLin M]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant M.mulVecLin
      (isCompl_blockConstSubspace_blockZeroSumSubspace p hp) hConstInv hZeroInv
  have hConstCharpoly : (M.mulVecLin.restrict hConstInv).charpoly = Q.charpoly := by
    have hconj : (blockConstEquiv p hp).conj Q.mulVecLin = M.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        blockConstEquiv_apply, mulVecLin_apply, LinearMap.restrict_apply]
      exact (mulVec_blockEquitableMatrix_of_mem_blockConstSubspace p hp c b x.property i a).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_mulVecLin]
  let D : Matrix (Σ i : ι, Fin (p i - 1)) (Σ i : ι, Fin (p i - 1)) ℝ :=
    diagonal fun u ↦ -(c u.1)
  have hZeroCharpoly :
      (M.mulVecLin.restrict hZeroInv).charpoly =
        ∏ i : ι, (Polynomial.X + Polynomial.C (c i)) ^ (p i - 1) := by
    have hconj : (blockZeroSumEquiv p hp).conj D.mulVecLin = M.mulVecLin.restrict hZeroInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.restrict_apply, mulVecLin_apply]
      rw [mulVec_blockEquitableMatrix_of_mem_blockZeroSumSubspace p c b x.property i a]
      by_cases ha : a.val = 0
      · have ha0 : a = ⟨0, hp i⟩ := Fin.ext ha
        rw [ha0, blockZeroSumEquiv_apply_zero]
        have hsum := x.property i
        rw [sum_fin_eq_zero_add_succ (hp i)] at hsum
        have hdiag :
            ∑ k : Fin (p i - 1), (D *ᵥ (blockZeroSumEquiv p hp).symm x) ⟨i, k⟩ =
              -(c i) * ∑ k : Fin (p i - 1),
                (x : (Σ j : ι, Fin (p j)) → ℝ)
                  ⟨i, ⟨k.val + 1, by have := k.isLt; have := hp i; omega⟩⟩ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [D, mulVec_diagonal]
        have hneg : -(∑ k : Fin (p i - 1),
            (x : (Σ j : ι, Fin (p j)) → ℝ)
              ⟨i, ⟨k.val + 1, by have := k.isLt; have := hp i; omega⟩⟩) =
            (x : (Σ j : ι, Fin (p j)) → ℝ) ⟨i, ⟨0, hp i⟩⟩ := by linarith
        rw [hdiag, ← mul_neg, hneg]
      · rw [blockZeroSumEquiv_apply_of_ne_zero p hp _ i ha]
        simp only [D, mulVec_diagonal, blockZeroSumEquiv_symm_apply]
        have ha1 : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin (p i)) = a :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))
        rw [ha1]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_mulVecLin, charpoly_diagonal,
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [map_neg, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hfactor, hConstCharpoly, hZeroCharpoly]

/-- The characteristic-polynomial energy of a block-equitable matrix equals the
characteristic-polynomial energy of its quotient matrix plus `∑ i, (p i - 1) * |c i|`. -/
theorem charpolyEnergy_blockEquitableMatrix (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (c : ι → ℝ) (b : Matrix ι ι ℝ) :
    (blockEquitableMatrix p c b).charpolyEnergy =
      (blockEquitableQuotient p c b).charpolyEnergy +
        ∑ i : ι, ((p i - 1 : ℕ) : ℝ) * |c i| := by
  have hq : (∏ i : ι, (Polynomial.X + Polynomial.C (c i)) ^ (p i - 1)) ≠ 0 :=
    (Polynomial.monic_prod_of_monic Finset.univ _
      fun i _ ↦ (Polynomial.monic_X_add_C (c i)).pow (p i - 1)).ne_zero
  rw [charpolyEnergy_eq_add_of_charpoly_eq_charpoly_mul hq
      (charpoly_blockEquitableMatrix p hp c b),
    sum_abs_roots_prod_X_add_C_pow]

/-- For a Hermitian block-equitable matrix, its Hermitian energy equals the
characteristic-polynomial energy of its quotient matrix plus `∑ i, (p i - 1) * |c i|`. -/
theorem energy_blockEquitableMatrix (p : ι → ℕ) (hp : ∀ i, 1 ≤ p i)
    (c : ι → ℝ) (b : Matrix ι ι ℝ) (hB : (blockEquitableMatrix p c b).IsHermitian) :
    hB.energy =
      (blockEquitableQuotient p c b).charpolyEnergy +
        ∑ i : ι, ((p i - 1 : ℕ) : ℝ) * |c i| := by
  rw [hB.energy_eq_charpolyEnergy, charpolyEnergy_blockEquitableMatrix p hp c b]

end BlockEquitableSpectrum

/-! ### 3. Spectrum and Energy of `c • onesSubOne` and its Kronecker Product -/

section OnesSubOne

/-- The all-ones-minus-identity matrix `Matrix.onesSubOne n R` is symmetric over any ring `R`. -/
theorem isSymm_onesSubOne (n R : Type*) [DecidableEq n] [Ring R] :
    (onesSubOne n R).IsSymm := by
  ext i j
  simp [transpose_apply, onesSubOne_apply, eq_comm]

/-- The all-ones-minus-identity matrix `Matrix.onesSubOne n R` is Hermitian over any star ring `R`.
-/
theorem isHermitian_onesSubOne (n R : Type*) [DecidableEq n] [Ring R] [StarRing R] :
    (onesSubOne n R).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, onesSubOne_apply, eq_comm, apply_ite star]

/-- Any real scalar multiple `c • onesSubOne n ℝ` is Hermitian. -/
theorem isHermitian_smul_onesSubOne (n : Type*) [DecidableEq n] (c : ℝ) :
    (c • onesSubOne n ℝ).IsHermitian :=
  (isHermitian_onesSubOne n ℝ).smul (IsSelfAdjoint.all c)

/-- For `1 ≤ n` and `c : ℝ`, the characteristic polynomial of `c • onesSubOne (Fin n) ℝ` is
`(X - C ((n - 1) * c)) * (X + C c) ^ (n - 1)`. -/
theorem charpoly_smul_onesSubOne {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (c • onesSubOne (Fin n) ℝ).charpoly =
      (Polynomial.X - Polynomial.C (((n - 1 : ℕ) : ℝ) * c)) *
        (Polynomial.X + Polynomial.C c) ^ (n - 1) := by
  let e : (Σ _ : Fin 1, Fin n) ≃ Fin n :=
    { toFun := fun u ↦ u.2
      invFun := fun a ↦ ⟨0, a⟩
      left_inv := fun ⟨i, a⟩ ↦ by
        fin_cases i
        rfl
      right_inv := fun _ ↦ rfl }
  have hre :
      Matrix.reindex e e (blockEquitableMatrix (fun _ : Fin 1 ↦ n) (fun _ ↦ c) 0) =
        c • onesSubOne (Fin n) ℝ := by
    ext a a'
    by_cases h : a = a'
    · subst h
      simp [e]
    · have hne : (⟨0, a⟩ : Σ _ : Fin 1, Fin n) ≠ ⟨0, a'⟩ := fun heq ↦
        h (eq_of_heq (Sigma.mk.inj heq).2)
      simp [e, h, hne]
  have hq :
      blockEquitableQuotient (fun _ : Fin 1 ↦ n) (fun _ ↦ c) 0 =
        diagonal (fun _ : Fin 1 ↦ ((n - 1 : ℕ) : ℝ) * c) := by
    ext i j
    fin_cases i
    fin_cases j
    simp
  rw [← hre, charpoly_reindex, charpoly_blockEquitableMatrix _ (fun _ ↦ hn), hq,
    charpoly_diagonal, Fin.prod_univ_one, Fin.prod_univ_one]

/-- For `1 ≤ n` and `c : ℝ`, the characteristic-polynomial energy of
`c • onesSubOne (Fin n) ℝ` equals `2 * (n - 1) * |c|`. -/
theorem charpolyEnergy_smul_onesSubOne {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (c • onesSubOne (Fin n) ℝ).charpolyEnergy = 2 * ((n - 1 : ℕ) : ℝ) * |c| := by
  have h1 : Polynomial.X - Polynomial.C (((n - 1 : ℕ) : ℝ) * c) ≠ 0 :=
    Polynomial.X_sub_C_ne_zero _
  have h2 : (Polynomial.X + Polynomial.C c) ^ (n - 1) ≠ 0 :=
    ((Polynomial.monic_X_add_C c).pow (n - 1)).ne_zero
  rw [charpolyEnergy_eq_add_of_charpoly_eq_mul h1 h2 (charpoly_smul_onesSubOne hn c),
    Polynomial.roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton,
    sum_map_abs_roots_X_add_C_pow, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n - 1))]
  ring

/-- For `1 ≤ n` and `c : ℝ`, the Hermitian energy of `c • onesSubOne (Fin n) ℝ` is
`2 * (n - 1) * |c|`. -/
theorem energy_smul_onesSubOne {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (isHermitian_smul_onesSubOne (Fin n) c).energy = 2 * ((n - 1 : ℕ) : ℝ) * |c| := by
  rw [IsHermitian.energy_eq_charpolyEnergy, charpolyEnergy_smul_onesSubOne hn c]

end OnesSubOne

section OnesSubOneKronecker

/-- The Kronecker product `onesSubOne m R ⊗ₖ onesSubOne n R` is symmetric over any ring `R`. -/
theorem isSymm_onesSubOne_kronecker (m n R : Type*) [DecidableEq m] [DecidableEq n] [Ring R] :
    (onesSubOne m R ⊗ₖ onesSubOne n R).IsSymm := by
  rw [IsSymm, transpose_kronecker, (isSymm_onesSubOne m R).eq, (isSymm_onesSubOne n R).eq]

/-- The Kronecker product `onesSubOne m R ⊗ₖ onesSubOne n R` is Hermitian over any commutative
star ring `R`. -/
theorem isHermitian_onesSubOne_kronecker (m n R : Type*) [DecidableEq m] [DecidableEq n]
    [CommRing R] [StarRing R] :
    (onesSubOne m R ⊗ₖ onesSubOne n R).IsHermitian :=
  (isHermitian_onesSubOne m R).kronecker (isHermitian_onesSubOne n R)

/-- Any real scalar multiple `c • (onesSubOne m ℝ ⊗ₖ onesSubOne n ℝ)` is Hermitian. -/
theorem isHermitian_smul_onesSubOne_kronecker (m n : Type*) [DecidableEq m] [DecidableEq n]
    (c : ℝ) :
    (c • (onesSubOne m ℝ ⊗ₖ onesSubOne n ℝ)).IsHermitian :=
  (isHermitian_onesSubOne_kronecker m n ℝ).smul (IsSelfAdjoint.all c)

private lemma charpoly_blockDiagonal {o n R : Type*} [Fintype o] [DecidableEq o]
    [Fintype n] [DecidableEq n] [CommRing R] (M : o → Matrix n n R) :
    (blockDiagonal M).charpoly = ∏ i : o, (M i).charpoly := by
  have h : (blockDiagonal M).charmatrix = blockDiagonal fun i ↦ (M i).charmatrix := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hi : i = j <;> by_cases ha : a = b <;>
      simp [charmatrix, blockDiagonal_apply, hi, ha]
  rw [charpoly, h, det_blockDiagonal]
  rfl

private def reindexKroneckerOnesSubOne (t p : ℕ) (c : ℝ) :
    Matrix (Σ _ : Fin t, Fin p) (Σ _ : Fin t, Fin p) ℝ :=
  Matrix.reindex (Equiv.sigmaEquivProd (Fin t) (Fin p)).symm
    (Equiv.sigmaEquivProd (Fin t) (Fin p)).symm
    (c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ))

private lemma reindexKroneckerOnesSubOne_apply {t p : ℕ} (c : ℝ)
    (u v : Σ _ : Fin t, Fin p) :
    reindexKroneckerOnesSubOne t p c u v =
      c * (onesSubOne (Fin t) ℝ u.1 v.1 * onesSubOne (Fin p) ℝ u.2 v.2) := by
  simp [reindexKroneckerOnesSubOne, Matrix.reindex_apply, Equiv.sigmaEquivProd_apply]

private lemma mulVec_reindexKroneckerOnesSubOne_of_mem_blockConstSubspace
    {t p : ℕ} (hp : 1 ≤ p) (c : ℝ)
    {x : (Σ _ : Fin t, Fin p) → ℝ} (hx : x ∈ blockConstSubspace (fun _ : Fin t ↦ p))
    (i : Fin t) (a : Fin p) :
    (reindexKroneckerOnesSubOne t p c *ᵥ x) ⟨i, a⟩ =
      (((((p - 1 : ℕ) : ℝ) * c) • onesSubOne (Fin t) ℝ) *ᵥ
        fun j ↦ x ⟨j, ⟨0, hp⟩⟩) i := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [reindexKroneckerOnesSubOne_apply]
  · have hterm :
        ∑ a' : Fin p, reindexKroneckerOnesSubOne t p c ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ =
          ∑ a' : Fin p, (if a = a' then (0 : ℝ) else c * x ⟨j, ⟨0, hp⟩⟩) := by
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [reindexKroneckerOnesSubOne_apply]
      by_cases ha : a = a'
      · subst ha
        simp
      · rw [hx j a' ⟨0, hp⟩]
        simp [hij, ha]
    rw [hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hcard : (Finset.univ.filter fun a' : Fin p ↦ a ≠ a').card = p - 1 := by
      have hfilt : (Finset.univ.filter fun a' : Fin p ↦ a ≠ a') = Finset.univ.erase a := by
        ext a'
        simp [ne_comm]
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    have hrhs :
        ((((p - 1 : ℕ) : ℝ) * c) • onesSubOne (Fin t) ℝ) i j =
          ((p - 1 : ℕ) : ℝ) * c := by
      simp [hij]
    rw [hcard, nsmul_eq_mul, hrhs]
    ring

private lemma mulVec_reindexKroneckerOnesSubOne_of_mem_blockZeroSumSubspace
    {t p : ℕ} (c : ℝ)
    {x : (Σ _ : Fin t, Fin p) → ℝ} (hx : x ∈ blockZeroSumSubspace (fun _ : Fin t ↦ p))
    (i : Fin t) (a : Fin p) :
    (reindexKroneckerOnesSubOne t p c *ᵥ x) ⟨i, a⟩ =
      (((-c) • onesSubOne (Fin t) ℝ) *ᵥ fun j ↦ x ⟨j, a⟩) i := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp [reindexKroneckerOnesSubOne_apply]
  · have hsum :
        ∑ a' : Fin p, reindexKroneckerOnesSubOne t p c ⟨i, a⟩ ⟨j, a'⟩ * x ⟨j, a'⟩ +
            c * x ⟨j, a⟩ =
          ∑ a' : Fin p, c * x ⟨j, a'⟩ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a),
        ← Finset.sum_erase_add (Finset.univ : Finset (Fin p)) (fun a' ↦ c * x ⟨j, a'⟩)
          (Finset.mem_univ a),
        reindexKroneckerOnesSubOne_apply]
      simp only [onesSubOne_apply_self, mul_zero, zero_mul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun a' ha' ↦ ?_
      have hne : a ≠ a' := Ne.symm (Finset.mem_erase.mp ha').1
      rw [reindexKroneckerOnesSubOne_apply, onesSubOne_apply_of_ne hij,
        onesSubOne_apply_of_ne hne, mul_one, mul_one]
    rw [← Finset.mul_sum, hx j, mul_zero] at hsum
    have hrhs : ((-c) • onesSubOne (Fin t) ℝ) i j = -c := by simp [hij]
    rw [hrhs]
    linarith

/-- For `1 ≤ t`, `1 ≤ p`, and `c : ℝ`, the characteristic polynomial of the Kronecker product
`c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)` factors into four linear-power
factors with eigenvalues `(t - 1) * (p - 1) * c`, `-(p - 1) * c`, `-(t - 1) * c`, and `c`. -/
theorem charpoly_smul_onesSubOne_kronecker {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p) (c : ℝ) :
    (c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)).charpoly =
      (Polynomial.X - Polynomial.C ((((t - 1) * (p - 1) : ℕ) : ℝ) * c)) *
        (Polynomial.X + Polynomial.C (((p - 1 : ℕ) : ℝ) * c)) ^ (t - 1) *
        (Polynomial.X + Polynomial.C (((t - 1 : ℕ) : ℝ) * c)) ^ (p - 1) *
        (Polynomial.X - Polynomial.C c) ^ ((t - 1) * (p - 1)) := by
  let N := reindexKroneckerOnesSubOne t p c
  have hN_cp :
      (c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)).charpoly = N.charpoly :=
    (charpoly_reindex (Equiv.sigmaEquivProd (Fin t) (Fin p)).symm _).symm
  have hConstInv :
      ∀ x ∈ blockConstSubspace (fun _ : Fin t ↦ p),
        N.mulVecLin x ∈ blockConstSubspace (fun _ : Fin t ↦ p) := by
    intro x hx i a a'
    simp only [N, mulVecLin_apply,
      mulVec_reindexKroneckerOnesSubOne_of_mem_blockConstSubspace hp c hx]
  have hZeroInv :
      ∀ x ∈ blockZeroSumSubspace (fun _ : Fin t ↦ p),
        N.mulVecLin x ∈ blockZeroSumSubspace (fun _ : Fin t ↦ p) := by
    intro x hx i
    have hcongr : ∑ a : Fin p, (N *ᵥ x) ⟨i, a⟩ =
        ∑ a : Fin p, (((-c) • onesSubOne (Fin t) ℝ) *ᵥ fun j ↦ x ⟨j, a⟩) i :=
      Finset.sum_congr rfl fun a _ ↦
        mulVec_reindexKroneckerOnesSubOne_of_mem_blockZeroSumSubspace c hx i a
    rw [mulVecLin_apply, hcongr]
    simp only [mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.mul_sum, hx j, mul_zero]
  have hfactor :
      N.charpoly =
        (N.mulVecLin.restrict hConstInv).charpoly * (N.mulVecLin.restrict hZeroInv).charpoly := by
    rw [← charpoly_mulVecLin N]
    exact LinearMap.charpoly_eq_mul_of_isCompl_invariant N.mulVecLin
      (isCompl_blockConstSubspace_blockZeroSumSubspace (fun _ : Fin t ↦ p) (fun _ ↦ hp))
      hConstInv hZeroInv
  let AConst : Matrix (Fin t) (Fin t) ℝ := (((p - 1 : ℕ) : ℝ) * c) • onesSubOne (Fin t) ℝ
  have hConstCharpoly : (N.mulVecLin.restrict hConstInv).charpoly = AConst.charpoly := by
    have hconj :
        (blockConstEquiv (fun _ : Fin t ↦ p) (fun _ ↦ hp)).conj AConst.mulVecLin =
          N.mulVecLin.restrict hConstInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        blockConstEquiv_apply, mulVecLin_apply, LinearMap.restrict_apply]
      exact (mulVec_reindexKroneckerOnesSubOne_of_mem_blockConstSubspace hp c x.property i a).symm
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_mulVecLin]
  let eZero :
      (Fin t × Fin (p - 1) → ℝ) ≃ₗ[ℝ] blockZeroSumSubspace (fun _ : Fin t ↦ p) :=
    (LinearEquiv.funCongrLeft ℝ ℝ (Equiv.sigmaEquivProd (Fin t) (Fin (p - 1)))).trans
      (blockZeroSumEquiv (fun _ : Fin t ↦ p) (fun _ ↦ hp))
  let BZero : Matrix (Fin t × Fin (p - 1)) (Fin t × Fin (p - 1)) ℝ :=
    blockDiagonal (fun _ : Fin (p - 1) ↦ (-c) • onesSubOne (Fin t) ℝ)
  have hZeroCharpoly : (N.mulVecLin.restrict hZeroInv).charpoly = BZero.charpoly := by
    have hconj : eZero.conj BZero.mulVecLin = N.mulVecLin.restrict hZeroInv := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      funext ⟨i, a⟩
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearMap.restrict_apply, mulVecLin_apply]
      rw [mulVec_reindexKroneckerOnesSubOne_of_mem_blockZeroSumSubspace c x.property i a]
      have hB : ∀ (k : Fin (p - 1)),
          (BZero *ᵥ (eZero.symm x)) (i, k) =
            (((-c) • onesSubOne (Fin t) ℝ) *ᵥ
              fun j ↦ (x : (Σ _ : Fin t, Fin p) → ℝ)
                ⟨j, ⟨k.val + 1, by have := k.isLt; omega⟩⟩) i := by
        intro k
        rw [mulVec, dotProduct, Fintype.sum_prod_type_right, mulVec, dotProduct]
        rw [Finset.sum_eq_single k]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hij : i = j <;> simp [BZero, blockDiagonal_apply, eZero, hij]
        · intro k' _ hk'
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [BZero, blockDiagonal_apply, Ne.symm hk']
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      by_cases ha : a.val = 0
      · have ha0 : a = ⟨0, hp⟩ := Fin.ext ha
        rw [ha0]
        have he0 :
            (eZero (BZero *ᵥ eZero.symm x) : (Σ _ : Fin t, Fin p) → ℝ) ⟨i, ⟨0, hp⟩⟩ =
              -(∑ k : Fin (p - 1), (BZero *ᵥ eZero.symm x) (i, k)) := rfl
        rw [he0]
        have hsum_step :
            ∑ k : Fin (p - 1), (BZero *ᵥ (eZero.symm x)) (i, k) =
              ∑ j : Fin t, ((-c) • onesSubOne (Fin t) ℝ) i j *
                ∑ k : Fin (p - 1), (x : (Σ _ : Fin t, Fin p) → ℝ)
                  ⟨j, ⟨k.val + 1, by have := k.isLt; omega⟩⟩ := by
          have hcongr :
              ∑ k : Fin (p - 1), (BZero *ᵥ (eZero.symm x)) (i, k) =
                ∑ k : Fin (p - 1), ∑ j : Fin t,
                  ((-c) • onesSubOne (Fin t) ℝ) i j *
                    (x : (Σ _ : Fin t, Fin p) → ℝ)
                      ⟨j, ⟨k.val + 1, by have := k.isLt; omega⟩⟩ :=
            Finset.sum_congr rfl fun k _ ↦ hB k
          rw [hcongr, Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
        rw [hsum_step, mulVec, dotProduct, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hxj := x.property j
        rw [sum_fin_eq_zero_add_succ hp] at hxj
        have hneg : -(∑ k : Fin (p - 1), (x : (Σ _ : Fin t, Fin p) → ℝ)
            ⟨j, ⟨k.val + 1, by have := k.isLt; omega⟩⟩) =
            (x : (Σ _ : Fin t, Fin p) → ℝ) ⟨j, ⟨0, hp⟩⟩ := by linarith
        rw [← mul_neg, hneg]
      · have he1 :
            (eZero (BZero *ᵥ eZero.symm x) : (Σ _ : Fin t, Fin p) → ℝ) ⟨i, a⟩ =
              (BZero *ᵥ eZero.symm x) (i, ⟨a.val - 1, by have := a.isLt; omega⟩) := by
          simp only [eZero, LinearEquiv.trans_apply,
            blockZeroSumEquiv_apply_of_ne_zero (fun _ : Fin t ↦ p) (fun _ ↦ hp) _ i ha,
            LinearEquiv.funCongrLeft_apply]
          rfl
        rw [he1, hB ⟨a.val - 1, by have := a.isLt; omega⟩]
        have ha1 : (⟨a.val - 1 + 1, by have := a.isLt; omega⟩ : Fin p) = a :=
          Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha))
        simp only [ha1]
    rw [← hconj, LinearMap.charpoly_eq_of_conj, charpoly_mulVecLin]
  rw [hN_cp, hfactor, hConstCharpoly, hZeroCharpoly, charpoly_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [charpoly_smul_onesSubOne ht (((p - 1 : ℕ) : ℝ) * c), charpoly_smul_onesSubOne ht (-c)]
  have hmul_cast : (((t - 1 : ℕ) : ℝ) * (((p - 1 : ℕ) : ℝ) * c)) =
      ((((t - 1) * (p - 1) : ℕ) : ℝ) * c) := by
    push_cast
    ring
  have hneg1 : Polynomial.X - Polynomial.C (((t - 1 : ℕ) : ℝ) * (-c)) =
      Polynomial.X + Polynomial.C (((t - 1 : ℕ) : ℝ) * c) := by
    rw [mul_neg, map_neg, sub_neg_eq_add]
  have hneg2 : Polynomial.X + Polynomial.C (-c) = Polynomial.X - Polynomial.C c := by
    rw [map_neg, ← sub_eq_add_neg]
  rw [hmul_cast, hneg1, hneg2, mul_pow, ← pow_mul]
  ring

/-- For `1 ≤ t`, `1 ≤ p`, and `c : ℝ`, the characteristic-polynomial energy of
`c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)` is `4 * (t - 1) * (p - 1) * |c|`. -/
theorem charpolyEnergy_smul_onesSubOne_kronecker {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p)
    (c : ℝ) :
    (c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)).charpolyEnergy =
      4 * ((t - 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) * |c| := by
  let p₁ : ℝ[X] := Polynomial.X - Polynomial.C ((((t - 1) * (p - 1) : ℕ) : ℝ) * c)
  let p₂ : ℝ[X] := (Polynomial.X + Polynomial.C (((p - 1 : ℕ) : ℝ) * c)) ^ (t - 1)
  let p₃ : ℝ[X] := (Polynomial.X + Polynomial.C (((t - 1 : ℕ) : ℝ) * c)) ^ (p - 1)
  let p₄ : ℝ[X] := (Polynomial.X - Polynomial.C c) ^ ((t - 1) * (p - 1))
  have hp₁ : p₁ ≠ 0 := Polynomial.X_sub_C_ne_zero _
  have hp₂ : p₂ ≠ 0 := ((Polynomial.monic_X_add_C _).pow (t - 1)).ne_zero
  have hp₃ : p₃ ≠ 0 := ((Polynomial.monic_X_add_C _).pow (p - 1)).ne_zero
  have hp₄ : p₄ ≠ 0 := ((Polynomial.monic_X_sub_C _).pow ((t - 1) * (p - 1))).ne_zero
  rw [charpolyEnergy_eq_add_of_charpoly_eq_mul (mul_ne_zero (mul_ne_zero hp₁ hp₂) hp₃) hp₄
      (charpoly_smul_onesSubOne_kronecker ht hp c),
    sum_abs_roots_mul (mul_ne_zero hp₁ hp₂) hp₃,
    sum_abs_roots_mul hp₁ hp₂]
  simp only [p₁, p₂, p₃, p₄, Polynomial.roots_X_sub_C, Multiset.map_singleton,
    Multiset.sum_singleton, sum_map_abs_roots_X_add_C_pow, sum_map_abs_roots_X_sub_C_pow,
    abs_mul, Nat.abs_cast, Nat.cast_mul]
  ring

/-- For `1 ≤ t`, `1 ≤ p`, and `c : ℝ`, the Hermitian energy of
`c • (onesSubOne (Fin t) ℝ ⊗ₖ onesSubOne (Fin p) ℝ)` is `4 * (t - 1) * (p - 1) * |c|`. -/
theorem energy_smul_onesSubOne_kronecker {t p : ℕ} (ht : 1 ≤ t) (hp : 1 ≤ p) (c : ℝ) :
    (isHermitian_smul_onesSubOne_kronecker (Fin t) (Fin p) c).energy =
      4 * ((t - 1 : ℕ) : ℝ) * ((p - 1 : ℕ) : ℝ) * |c| := by
  rw [IsHermitian.energy_eq_charpolyEnergy, charpolyEnergy_smul_onesSubOne_kronecker ht hp c]

end OnesSubOneKronecker

end Matrix

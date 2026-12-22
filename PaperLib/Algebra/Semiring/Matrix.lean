module

public import PaperLib.Algebra.Semiring.AdditivelyIdempotent
public import PaperLib.Algebra.Semiring.TwoElementIdempotent

/-!
# Square Matrix AI-Semirings, Dimension-Step Embeddings, and Variety Hierarchy

This module develops square matrix semirings `Matrix ι ι S` over any constant-free additively
idempotent semiring (`AddIdempSemiring S`) in the signature `FirstOrder.Language.addIdempSemiring`:

- scoped `Mul` and `AddIdempSemiring` instances (`AddIdempSemiring.instMulMatrix`,
  `AddIdempSemiring.instAddIdempSemiringMatrix` under `open scoped AddIdempMatrix`) defined on
  Mathlib's `Matrix ι ι S` for finite nonempty index types `ι` via `AddIdempSemiring.finsetSum`,
  together with entrywise characterization of the natural order `AddIdempSemiring.natLE`;
- constant matrices `Matrix.constMat`, the `addIdempSemiring`-homomorphism
  `AddIdempSemiring.constMatHom`, the embedding `AddIdempSemiring.constMatEmbedding`, and the
  resulting equational-theory and variety inclusions `S ↪ Matrix (Fin n) (Fin n) S`;
- the boundary-clamping retraction `Fin.clampLast : Fin (n + 1) → Fin n` (`1 ≤ n`), the
  dimension-step semiring embedding `Matrix.embedSucc : M_n(S) ↪ M_{n+1}(S)` duplicating the last
  row and column, and the ascending variety chain `V(S) ⊆ V(M_1(S)) ⊆ V(M_2(S)) ⊆ ⋯`;
- strictness of the matrix variety step `V(D_2) ⊂ V(M_2(D_2))` over the two-element distributive
  lattice semiring `AddIdempSemiring.D2`, witnessed by a strictly upper-triangular `2 × 2` matrix
  refuting `x ≈ x * x`.

## Main declarations

- `AddIdempSemiring.matrixMul`, `AddIdempSemiring.instMulMatrix`,
  `AddIdempSemiring.instAddIdempSemiringMatrix`, `AddIdempSemiring.matrix_mul_apply`,
  `AddIdempSemiring.matrix_add_apply`, `AddIdempSemiring.matrix_natLE_iff`.
- `Matrix.constMat`, `Matrix.constMat_add`, `Matrix.constMat_mul`, `Matrix.constMat_injective`,
  `AddIdempSemiring.mkEmbeddingOfFun`, `AddIdempSemiring.constMatHom`,
  `AddIdempSemiring.constMatEmbedding`, `AddIdempSemiring.finEqTheory_matrix_subset`,
  `AddIdempSemiring.variety_subset_matrix_fin`.
- `Fin.clampLast`, `Fin.clampLast_castSucc`, `Fin.clampLast_last`, `Fin.clampLast_surjective`,
  `Matrix.embedSucc`, `Matrix.embedSucc_constMat`, `Matrix.embedLe`,
  `AddIdempSemiring.finEqTheory_matrix_succ_subset`, `AddIdempSemiring.variety_matrix_succ_subset`,
  `AddIdempSemiring.variety_matrix_le_subset`.
- `AddIdempSemiring.variety_D2_ssubset_matrix_two`.

## References

* Jun Jiao, Miaomiao Ren, *The finite basis problem for matrix semirings $\mathbf{M}_n(S_7)$*,
  arXiv:2607.09677 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

open FirstOrder FirstOrder.Language

namespace AddIdempMatrix
end AddIdempMatrix

/-! ### Scoped `AddIdempSemiring` Structure on Square Matrices -/

namespace AddIdempSemiring

section FinsetSumHelpers

variable {S : Type*} [AddIdempSemiring S]

private lemma finsetSum_const {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (c : S) :
    finsetSum s hs (fun _ ↦ c) = c :=
  natLE_antisymm ((finsetSum_natLE_iff hs _).mpr fun _ _ ↦ natLE_refl c)
    (let ⟨_, ha⟩ := hs; natLE_finsetSum hs (fun _ ↦ c) ha)

private lemma finsetSum_add_distrib {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g : ι → S) :
    finsetSum s hs (fun a ↦ f a + g a) = finsetSum s hs f + finsetSum s hs g := by
  refine natLE_antisymm ((finsetSum_natLE_iff hs _).mpr fun a ha ↦
    add_natLE_add (natLE_finsetSum hs f ha) (natLE_finsetSum hs g ha)) ?_
  exact add_natLE_iff.mpr
    ⟨(finsetSum_natLE_iff hs f).mpr fun a ha ↦
       natLE_trans (natLE_add_left (f a) (g a)) (natLE_finsetSum hs (fun x ↦ f x + g x) ha),
     (finsetSum_natLE_iff hs g).mpr fun a ha ↦
       natLE_trans (natLE_add_right (f a) (g a)) (natLE_finsetSum hs (fun x ↦ f x + g x) ha)⟩

private lemma finsetSum_comm {ι κ : Type*} {s : Finset ι} {t : Finset κ} (hs : s.Nonempty)
    (ht : t.Nonempty) (f : ι → κ → S) :
    finsetSum s hs (fun a ↦ finsetSum t ht (f a)) =
      finsetSum t ht (fun b ↦ finsetSum s hs (fun a ↦ f a b)) := by
  refine natLE_antisymm ?_ ?_
  · exact (finsetSum_natLE_iff hs _).mpr fun a ha ↦
      (finsetSum_natLE_iff ht _).mpr fun b hb ↦
        natLE_trans (natLE_finsetSum hs (fun a' ↦ f a' b) ha)
          (natLE_finsetSum ht (fun b' ↦ finsetSum s hs (fun a' ↦ f a' b')) hb)
  · exact (finsetSum_natLE_iff ht _).mpr fun b hb ↦
      (finsetSum_natLE_iff hs _).mpr fun a ha ↦
        natLE_trans (natLE_finsetSum ht (f a) hb)
          (natLE_finsetSum hs (fun a' ↦ finsetSum t ht (f a')) ha)

private lemma finsetSum_univ_comp_of_surjective {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {g : κ → ι} (hg : Function.Surjective g) (f : ι → S) :
    finsetSum Finset.univ Finset.univ_nonempty (fun k ↦ f (g k)) =
      finsetSum Finset.univ Finset.univ_nonempty f := by
  refine natLE_antisymm ?_ ?_
  · exact (finsetSum_natLE_iff Finset.univ_nonempty _).mpr fun k _ ↦
      natLE_finsetSum Finset.univ_nonempty f (Finset.mem_univ (g k))
  · refine (finsetSum_natLE_iff Finset.univ_nonempty f).mpr fun i _ ↦ ?_
    rcases hg i with ⟨k, rfl⟩
    exact natLE_finsetSum Finset.univ_nonempty (fun k' ↦ f (g k')) (Finset.mem_univ k)

end FinsetSumHelpers

section MatrixAdd

variable {ι : Type*} {S : Type*} [AddIdempSemiring S]

/-- Entrywise addition formula for square matrices over an `AddIdempSemiring`. -/
theorem matrix_add_apply (A B : Matrix ι ι S) (i j : ι) : (A + B) i j = A i j + B i j := rfl

end MatrixAdd

section MatrixSemiring

variable {ι : Type*} [Fintype ι] [Nonempty ι] {S : Type*} [AddIdempSemiring S]

/-- Matrix multiplication on `Matrix ι ι S` over a constant-free additively idempotent semiring
`S`, defined for finite nonempty `ι` via `AddIdempSemiring.finsetSum`. -/
def matrixMul (A B : Matrix ι ι S) : Matrix ι ι S :=
  Matrix.of fun i j ↦ finsetSum Finset.univ Finset.univ_nonempty fun k ↦ A i k * B k j

/-- Definitional equality for `AddIdempSemiring.matrixMul`. -/
theorem matrixMul_def (A B : Matrix ι ι S) :
    matrixMul A B =
      Matrix.of fun i j ↦ finsetSum Finset.univ Finset.univ_nonempty fun k ↦ A i k * B k j := rfl

/-- Entry `(i, j)` of `matrixMul A B`. -/
@[simp, grind =] theorem matrixMul_apply (A B : Matrix ι ι S) (i j : ι) :
    matrixMul A B i j = finsetSum Finset.univ Finset.univ_nonempty fun k ↦ A i k * B k j := rfl

/-- Scoped `Mul` instance on `Matrix ι ι S` over an `AddIdempSemiring S` (`open scoped
AddIdempMatrix`). -/
@[instance_reducible]
def instMulMatrix : Mul (Matrix ι ι S) :=
  ⟨matrixMul⟩

scoped[AddIdempMatrix] attribute [instance 2000] AddIdempSemiring.instMulMatrix

open scoped AddIdempMatrix in
/-- Entry `(i, j)` of the product `A * B` of two square matrices over an `AddIdempSemiring`. -/
@[simp, grind =] theorem matrix_mul_apply (A B : Matrix ι ι S) (i j : ι) :
    (A * B) i j = finsetSum Finset.univ Finset.univ_nonempty fun k ↦ A i k * B k j := rfl

open scoped AddIdempMatrix in
/-- Scoped `AddIdempSemiring` instance on `Matrix ι ι S` for finite nonempty `ι` (`open scoped
AddIdempMatrix`), extending Mathlib's entrywise matrix addition with `matrixMul`. -/
@[instance_reducible]
def instAddIdempSemiringMatrix : AddIdempSemiring (Matrix ι ι S) where
  add_self A := Matrix.ext fun i j ↦ add_self (A i j)
  mul_assoc A B C := Matrix.ext fun i l ↦ by
    simp only [matrix_mul_apply, finsetSum_mul, mul_finsetSum, mul_assoc]
    exact finsetSum_comm Finset.univ_nonempty Finset.univ_nonempty
      fun k j ↦ A i j * (B j k * C k l)
  left_distrib A B C := Matrix.ext fun i j ↦ by
    simp only [matrix_mul_apply, Matrix.add_apply, left_distrib]
    exact finsetSum_add_distrib Finset.univ_nonempty
      (fun k ↦ A i k * B k j) (fun k ↦ A i k * C k j)
  right_distrib A B C := Matrix.ext fun i j ↦ by
    simp only [matrix_mul_apply, Matrix.add_apply, right_distrib]
    exact finsetSum_add_distrib Finset.univ_nonempty
      (fun k ↦ A i k * C k j) (fun k ↦ B i k * C k j)

scoped[AddIdempMatrix] attribute [instance 2000] AddIdempSemiring.instAddIdempSemiringMatrix

open scoped AddIdempMatrix

/-- Entrywise characterization of the natural semilattice order `natLE` on `Matrix ι ι S`. -/
@[grind =] theorem matrix_natLE_iff {A B : Matrix ι ι S} :
    natLE A B ↔ ∀ i j, natLE (A i j) (B i j) := by
  rw [natLE_iff, ← Matrix.ext_iff]
  simp only [Matrix.add_apply, natLE_iff]

end MatrixSemiring

end AddIdempSemiring

/-! ### Constant Matrices and the Scalar Embedding `S ↪ M_n(S)` -/

namespace Matrix

section ConstMat

/-- Constant square matrix over `ι` with every entry equal to `c`. -/
def constMat (ι : Type*) {S : Type*} (c : S) : Matrix ι ι S :=
  Matrix.of fun _ _ ↦ c

/-- Definitional equality for `Matrix.constMat`. -/
theorem constMat_def (ι : Type*) {S : Type*} (c : S) :
    constMat ι c = Matrix.of fun _ _ ↦ c := rfl

/-- Every `(i, j)` entry of `Matrix.constMat ι c` equals `c`. -/
@[simp, grind =] theorem constMat_apply (ι : Type*) {S : Type*} (c : S) (i j : ι) :
    constMat ι c i j = c := rfl

/-- `Matrix.constMat` preserves entrywise addition. -/
@[simp] theorem constMat_add (ι : Type*) {S : Type*} [Add S] (a b : S) :
    constMat ι (a + b) = constMat ι a + constMat ι b :=
  Matrix.ext fun _ _ ↦ rfl

open scoped AddIdempMatrix in
/-- Over an `AddIdempSemiring S` and finite nonempty `ι`, `Matrix.constMat ι` preserves matrix
multiplication (since summing `a * b` over `Finset.univ` collapses by additive idempotence). -/
@[simp] theorem constMat_mul (ι : Type*) [Fintype ι] [Nonempty ι] {S : Type*}
    [AddIdempSemiring S] (a b : S) :
    constMat ι (a * b) = constMat ι a * constMat ι b :=
  Matrix.ext fun _ _ ↦
    (AddIdempSemiring.finsetSum_const Finset.univ_nonempty (a * b)).symm

/-- `Matrix.constMat ι` is injective whenever `ι` is nonempty. -/
theorem constMat_injective (ι : Type*) [Nonempty ι] {S : Type*} :
    Function.Injective (constMat ι : S → Matrix ι ι S) := fun a b h ↦ by
  let ⟨i₀⟩ := ‹Nonempty ι›
  simpa only [constMat_apply] using congrFun (congrFun h i₀) i₀

end ConstMat

end Matrix

namespace AddIdempSemiring

open scoped AddIdempMatrix

section ConstMatEmbedding

/-- Build an `addIdempSemiring`-embedding from an injective map preserving `+` and `*`. -/
def mkEmbeddingOfFun {S : Type u} {T : Type v} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S → T) (hinj : Function.Injective f) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) : S ↪[addIdempSemiring] T where
  toFun := f
  inj' := hinj
  map_fun' := fun {_} g xs ↦ by
    cases g with
    | add => exact hadd (xs 0) (xs 1)
    | mul => exact hmul (xs 0) (xs 1)
  map_rel' := fun {_} r _ ↦ Empty.elim r

/-- Underlying function of `AddIdempSemiring.mkEmbeddingOfFun`. -/
theorem mkEmbeddingOfFun_def {S : Type u} {T : Type v} [AddIdempSemiring S] [AddIdempSemiring T]
    (f : S → T) (hinj : Function.Injective f) (hadd : ∀ a b, f (a + b) = f a + f b)
    (hmul : ∀ a b, f (a * b) = f a * f b) :
    (mkEmbeddingOfFun f hinj hadd hmul).toFun = f := rfl

/-- Evaluation of `AddIdempSemiring.mkEmbeddingOfFun` on an element `a : S`. -/
@[simp, grind =] theorem mkEmbeddingOfFun_apply {S : Type u} {T : Type v} [AddIdempSemiring S]
    [AddIdempSemiring T] (f : S → T) (hinj : Function.Injective f)
    (hadd : ∀ a b, f (a + b) = f a + f b) (hmul : ∀ a b, f (a * b) = f a * f b) (a : S) :
    mkEmbeddingOfFun f hinj hadd hmul a = f a := rfl

/-- Constant-matrix `addIdempSemiring`-homomorphism `S →[addIdempSemiring] Matrix ι ι S` sending
`c` to the constant matrix `Matrix.constMat ι c`. -/
def constMatHom (ι : Type*) [Fintype ι] [Nonempty ι] (S : Type u) [AddIdempSemiring S] :
    S →[addIdempSemiring] Matrix ι ι S :=
  mkHom (Matrix.constMat ι) (Matrix.constMat_add ι) (Matrix.constMat_mul ι)

/-- Underlying function of `AddIdempSemiring.constMatHom`. -/
theorem constMatHom_def (ι : Type*) [Fintype ι] [Nonempty ι] (S : Type u) [AddIdempSemiring S] :
    (constMatHom ι S).toFun = Matrix.constMat ι := rfl

/-- Evaluation of `AddIdempSemiring.constMatHom`. -/
@[simp, grind =] theorem constMatHom_apply (ι : Type*) [Fintype ι] [Nonempty ι]
    {S : Type u} [AddIdempSemiring S] (c : S) :
    constMatHom ι S c = Matrix.constMat ι c := rfl

/-- Constant-matrix `addIdempSemiring`-embedding `S ↪[addIdempSemiring] Matrix ι ι S` sending `c`
to `Matrix.constMat ι c`. -/
def constMatEmbedding (ι : Type*) [Fintype ι] [Nonempty ι] (S : Type u) [AddIdempSemiring S] :
    S ↪[addIdempSemiring] Matrix ι ι S :=
  mkEmbeddingOfFun (Matrix.constMat ι) (Matrix.constMat_injective ι)
    (Matrix.constMat_add ι) (Matrix.constMat_mul ι)

/-- Underlying function of `AddIdempSemiring.constMatEmbedding`. -/
theorem constMatEmbedding_def (ι : Type*) [Fintype ι] [Nonempty ι] (S : Type u)
    [AddIdempSemiring S] :
    (constMatEmbedding ι S).toFun = Matrix.constMat ι := rfl

/-- Evaluation of `AddIdempSemiring.constMatEmbedding`. -/
@[simp, grind =] theorem constMatEmbedding_apply (ι : Type*) [Fintype ι] [Nonempty ι]
    {S : Type u} [AddIdempSemiring S] (c : S) :
    constMatEmbedding ι S c = Matrix.constMat ι c := rfl

/-- Every finitary identity satisfied by `Matrix ι ι S` (`ι` finite and nonempty) is satisfied by
`S`. -/
theorem finEqTheory_matrix_subset (ι : Type*) [Fintype ι] [Nonempty ι] (S : Type*)
    [AddIdempSemiring S] :
    finEqTheory addIdempSemiring (Matrix ι ι S) ⊆ finEqTheory addIdempSemiring S :=
  finEqTheory_subset_of_embedding (constMatEmbedding ι S)

/-- For every nonzero `n : ℕ` and `AddIdempSemiring S`, the variety generated by `S` is contained
in the variety generated by `Matrix (Fin n) (Fin n) S`. -/
theorem variety_subset_matrix_fin (n : ℕ) [NeZero n] (S : Type u) [AddIdempSemiring S] :
    variety S ⊆ variety (Matrix (Fin n) (Fin n) S) := fun _ hA ↦
  mem_variety_iff.mpr fun eq heq ↦
    mem_variety_iff.mp hA eq ((constMatEmbedding (Fin n) S).satisfiesEquation heq)

end ConstMatEmbedding

end AddIdempSemiring

/-! ### Boundary Clamping on `Fin` and the Dimension-Step Matrix Embedding -/

namespace Fin

/-- Clamping retraction `Fin (n + 1) → Fin n` for `1 ≤ n`, fixing `0, …, n - 1` and mapping
`Fin.last n` to `n - 1`. -/
def clampLast (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 1)) : Fin n :=
  if h : i.val < n then ⟨i.val, h⟩ else ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩

/-- Definitional equality for `Fin.clampLast`. -/
theorem clampLast_def (n : ℕ) (hn : 1 ≤ n) (i : Fin (n + 1)) :
    clampLast n hn i =
        if h : i.val < n then ⟨i.val, h⟩ else ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := rfl

/-- `Fin.clampLast` acts as a left inverse to `Fin.castSucc`. -/
@[simp] theorem clampLast_castSucc (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    clampLast n hn i.castSucc = i := by
  simp only [clampLast_def, Fin.val_castSucc, i.isLt, ↓reduceDIte]

/-- `Fin.clampLast` sends `Fin.last n` to `⟨n - 1, _⟩`. -/
@[simp] theorem clampLast_last (n : ℕ) (hn : 1 ≤ n) :
    clampLast n hn (Fin.last n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  simp only [clampLast_def, Fin.val_last, lt_self_iff_false, ↓reduceDIte]

/-- `Fin.clampLast n hn : Fin (n + 1) → Fin n` is surjective for `1 ≤ n`. -/
theorem clampLast_surjective (n : ℕ) (hn : 1 ≤ n) : Function.Surjective (clampLast n hn) :=
  fun i ↦ ⟨i.castSucc, clampLast_castSucc n hn i⟩

end Fin

namespace Matrix

open scoped AddIdempMatrix

section EmbedSucc

/-- Dimension-step `addIdempSemiring`-embedding `M_n(S) ↪ M_{n+1}(S)` (`n ≠ 0`) duplicating the
last row and column of `A` via `Fin.clampLast`. -/
def embedSucc {n : ℕ} [NeZero n] {S : Type*} [AddIdempSemiring S] :
    Matrix (Fin n) (Fin n) S ↪[addIdempSemiring] Matrix (Fin (n + 1)) (Fin (n + 1)) S :=
  let hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  AddIdempSemiring.mkEmbeddingOfFun
    (fun A ↦ Matrix.of fun i j ↦ A (Fin.clampLast n hn i) (Fin.clampLast n hn j))
    (fun A B h ↦ Matrix.ext fun i j ↦ by
      simpa only [Matrix.of_apply, Fin.clampLast_castSucc] using
        congrFun (congrFun h i.castSucc) j.castSucc)
    (fun A B ↦ Matrix.ext fun _ _ ↦ rfl)
    (fun A B ↦ Matrix.ext fun i j ↦ by
      simp only [Matrix.of_apply, AddIdempSemiring.matrix_mul_apply]
      exact (AddIdempSemiring.finsetSum_univ_comp_of_surjective (Fin.clampLast_surjective n hn)
        fun k ↦ A (Fin.clampLast n hn i) k * B k (Fin.clampLast n hn j)).symm)

/-- Underlying function of `Matrix.embedSucc`. -/
theorem embedSucc_def {n : ℕ} [NeZero n] {S : Type*} [AddIdempSemiring S] :
    (embedSucc : Matrix (Fin n) (Fin n) S ↪[addIdempSemiring]
      Matrix (Fin (n + 1)) (Fin (n + 1)) S).toFun =
        fun A ↦ Matrix.of fun i j ↦
          A (Fin.clampLast n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) i)
            (Fin.clampLast n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) j) := rfl

/-- Entry `(i, j)` of `Matrix.embedSucc A`. -/
@[simp, grind =] theorem embedSucc_apply {n : ℕ} [NeZero n] {S : Type*}
    [AddIdempSemiring S] (A : Matrix (Fin n) (Fin n) S) (i j : Fin (n + 1)) :
    embedSucc A i j =
      A (Fin.clampLast n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) i)
        (Fin.clampLast n (Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)) j) := rfl

/-- `Matrix.embedSucc` maps constant `n × n` matrices to constant `(n + 1) × (n + 1)` matrices. -/
@[simp] theorem embedSucc_constMat {n : ℕ} [NeZero n] {S : Type*}
    [AddIdempSemiring S] (c : S) :
    embedSucc (constMat (Fin n) c) = constMat (Fin (n + 1)) c :=
  Matrix.ext fun _ _ ↦ rfl

/-- Iterated dimension-step `addIdempSemiring`-embedding `M_m(S) ↪ M_n(S)` for `m ≤ n` with
nonzero `m, n`. -/
def embedLe {m : ℕ} [NeZero m] :
    {n : ℕ} → [NeZero n] → m ≤ n → {S : Type*} → [AddIdempSemiring S] →
      Matrix (Fin m) (Fin m) S ↪[addIdempSemiring] Matrix (Fin n) (Fin n) S
  | 0, hn0, _, _, _ => absurd rfl hn0.out
  | k + 1, _, hmk1, S, _ =>
    if h : m = k + 1 then
      h ▸ FirstOrder.Language.Embedding.refl addIdempSemiring (Matrix (Fin m) (Fin m) S)
    else
      have hmk : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk1 h)
      let _ : NeZero k := ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne m)) hmk)⟩
      embedSucc.comp (embedLe hmk)

/-- `Matrix.embedLe` at `m ≤ m` is the identity `addIdempSemiring`-embedding. -/
@[simp] theorem embedLe_self (m : ℕ) [NeZero m] {S : Type*} [AddIdempSemiring S] :
    embedLe (le_refl m) =
      FirstOrder.Language.Embedding.refl addIdempSemiring (Matrix (Fin m) (Fin m) S) := by
  rcases m with _ | k
  · exact absurd rfl (NeZero.ne 0)
  · simp only [embedLe, ↓reduceDIte]

/-- Step equation for `Matrix.embedLe` along `m ≤ k → m ≤ k + 1`. -/
theorem embedLe_succ_of_le {m k : ℕ} [NeZero m] [NeZero k] (hmk : m ≤ k) {S : Type*}
    [AddIdempSemiring S] :
    embedLe (Nat.le_succ_of_le hmk) =
      (embedSucc : Matrix (Fin k) (Fin k) S ↪[addIdempSemiring]
        Matrix (Fin (k + 1)) (Fin (k + 1)) S).comp (embedLe hmk) := by
  have hne : m ≠ k + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hmk)
  simp only [embedLe, hne, ↓reduceDIte]

/-- `Matrix.embedLe` maps constant `m × m` matrices to constant `n × n` matrices. -/
@[simp] theorem embedLe_constMat {m : ℕ} [NeZero m] :
    ∀ {n : ℕ} [NeZero n] (hmn : m ≤ n) {S : Type*} [AddIdempSemiring S] (c : S),
      embedLe hmn (constMat (Fin m) c) = constMat (Fin n) c
  | 0, hn0, _, _, _, _ => absurd rfl hn0.out
  | k + 1, _, hmk1, _, _, c => by
    by_cases h : m = k + 1
    · subst h; simp only [embedLe_self, Embedding.refl_apply]
    · have hmk : m ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hmk1 h)
      let _ : NeZero k :=
        ⟨Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne m)) hmk)⟩
      rw [embedLe_succ_of_le hmk, Embedding.comp_apply, embedLe_constMat hmk c,
        embedSucc_constMat]

end EmbedSucc

end Matrix

/-! ### Matrix Variety Hierarchy and Strict Separation over `D2` -/

namespace AddIdempSemiring

open scoped AddIdempMatrix

section MatrixVarieties

/-- Every finitary identity of `M_{n+1}(S)` (`n ≠ 0`) also holds in `M_n(S)`. -/
theorem finEqTheory_matrix_succ_subset (n : ℕ) [NeZero n] (S : Type*)
    [AddIdempSemiring S] :
    finEqTheory addIdempSemiring (Matrix (Fin (n + 1)) (Fin (n + 1)) S) ⊆
      finEqTheory addIdempSemiring (Matrix (Fin n) (Fin n) S) :=
  finEqTheory_subset_of_embedding (Matrix.embedSucc (n := n) (S := S))

/-- **Matrix dimension-step variety inclusion**: for nonzero `n : ℕ` and any `AddIdempSemiring S`,
`V(M_n(S)) ⊆ V(M_{n+1}(S))`. -/
theorem variety_matrix_succ_subset (n : ℕ) [NeZero n] (S : Type u)
    [AddIdempSemiring S] :
    variety (Matrix (Fin n) (Fin n) S) ⊆ variety (Matrix (Fin (n + 1)) (Fin (n + 1)) S) :=
  fun _ hA ↦ mem_variety_iff.mpr fun eq heq ↦
    mem_variety_iff.mp hA eq ((Matrix.embedSucc (n := n) (S := S)).satisfiesEquation heq)

/-- Monotonicity of matrix varieties in the dimension: for nonzero `m ≤ n` and any
`AddIdempSemiring S`, `V(M_m(S)) ⊆ V(M_n(S))`. -/
theorem variety_matrix_le_subset {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≤ n)
    (S : Type u) [AddIdempSemiring S] :
    variety (Matrix (Fin m) (Fin m) S) ⊆ variety (Matrix (Fin n) (Fin n) S) :=
  fun _ hA ↦ mem_variety_iff.mpr fun eq heq ↦
    mem_variety_iff.mp hA eq ((Matrix.embedLe hmn (S := S)).satisfiesEquation heq)

private lemma finsetSum_univ_fin_two {S : Type*} [AddIdempSemiring S] (f : Fin 2 → S) :
    finsetSum (Finset.univ : Finset (Fin 2)) Finset.univ_nonempty f = f 0 + f 1 := by
  have huniv : (Finset.univ : Finset (Fin 2)) = insert 0 {1} := by decide
  rw [finsetSum_congr Finset.univ_nonempty (Finset.insert_nonempty 0 {1}) huniv (fun _ _ ↦ rfl),
    finsetSum_insert (Finset.singleton_nonempty 1), finsetSum_singleton]

/-- Strict separation `V(D2) ⊂ V(M_2(D2))` over the two-element distributive-lattice ai-semiring
`D2`: `D2` is multiplicatively idempotent (`x ≈ x * x`), whereas the upper-triangular matrix
`Matrix.of ![![D2.zero, D2.one], ![D2.zero, D2.zero]]` in `Matrix (Fin 2) (Fin 2) D2` squares to
the constant-zero matrix. -/
theorem variety_D2_ssubset_matrix_two :
    variety D2 ⊂ variety (Matrix (Fin 2) (Fin 2) D2) := by
  refine ⟨variety_subset_matrix_fin 2 D2, fun hsub ↦ ?_⟩
  have hmemM : bundled (Matrix (Fin 2) (Fin 2) D2) ∈ variety (Matrix (Fin 2) (Fin 2) D2) :=
    mem_variety_iff.mpr fun _ h ↦ h
  have hmemD : bundled (Matrix (Fin 2) (Fin 2) D2) ∈ variety D2 := hsub hmemM
  have hidemD : SatisfiesEquation D2
      (Term.var (0 : Fin 1)) (mulTerm (Term.var 0) (Term.var 0)) := fun v ↦ by
    simp only [Term.realize_var, realize_mulTerm]
    cases v 0 <;> rfl
  have hidemM : SatisfiesEquation (Matrix (Fin 2) (Fin 2) D2)
      (Term.var (0 : Fin 1)) (mulTerm (Term.var 0) (Term.var 0)) :=
    mem_variety_iff.mp hmemD ⟨1, Term.var 0, mulTerm (Term.var 0) (Term.var 0)⟩ hidemD
  let N : Matrix (Fin 2) (Fin 2) D2 := Matrix.of ![![D2.zero, D2.one], ![D2.zero, D2.zero] ]
  have hN : N = N * N := by
    simpa only [Term.realize_var, realize_mulTerm] using hidemM (fun _ ↦ N)
  have h01 : N 0 1 = (N * N) 0 1 := congrFun (congrFun hN 0) 1
  rw [matrix_mul_apply, finsetSum_univ_fin_two] at h01
  change D2.one = N 0 0 * N 0 1 + N 0 1 * N 1 1 at h01
  have hval : N 0 0 * N 0 1 + N 0 1 * N 1 1 = D2.zero := rfl
  rw [hval] at h01
  exact D2.noConfusion h01

end MatrixVarieties

end AddIdempSemiring

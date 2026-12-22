module

public import PaperLib.RingTheory.SimpleRing.LocallyMatrix
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Glimm's Classification of Countable-Rank Locally Matrix Algebras

We prove Glimm's classification theorem (1960) for associative unital locally matrix algebras
of countable dimension over an arbitrary field `F`:

1. **Conjugation uniqueness and extension of matrix algebra embeddings**: Any two unital
   `F`-algebra homomorphisms `M_n(F) →ₐ[F] M_m(F)` (`0 < n`, `0 < m`) are conjugate by a unit
   of `M_m(F)` (`Matrix.exists_conj_of_algHom_eq`), and any unital `F`-algebra homomorphism
   between matrix subalgebras extends across divisibility of matrix degrees
   (`Algebra.IsLocallyMatrix.exists_algHom_extend_of_dvd`).
2. **Ascending matrix chains**: Every locally matrix `F`-algebra of rank `ℵ₀` is the directed
   union of an ascending chain `B 0 ≤ B 1 ≤ ⋯` of matrix subalgebras `B k ≃ₐ[F] M_{d k}(F)`
   with `(d k : ℕ) ∣ (d (k + 1) : ℕ)`
   (`Algebra.IsLocallyMatrix.exists_ascendingChain_of_countable_rank`).
3. **Existence of anti-automorphisms**: Every locally matrix `F`-algebra `A` of rank `ℵ₀` is
   isomorphic to its opposite algebra `Aᵐᵒᵖ`
   (`Algebra.IsLocallyMatrix.exists_antiAlgEquiv_of_countable_rank`).
4. **Glimm's classification theorem**: Two locally matrix `F`-algebras `A` and `B` of rank `ℵ₀`
   are isomorphic as `F`-algebras if and only if they have the same Steinitz number
   (`Algebra.isLocallyMatrix_algEquiv_of_countable_rank`).

All results are proved under standard Lean axioms.

## Main declarations

* `Matrix.exists_conj_of_algHom_eq`
* `Algebra.IsLocallyMatrix.exists_algHom_extend_of_dvd`
* `Algebra.IsLocallyMatrix.exists_ascendingChain_of_countable_rank`
* `Algebra.IsLocallyMatrix.exists_antiAlgEquiv_of_countable_rank`
* `Algebra.isLocallyMatrix_algEquiv_of_countable_rank`

## References

* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

/-! ### 1. Conjugation Equivalence and Extension of Matrix Embeddings -/

namespace Matrix

section ConjEquiv
variable {F : Type*} [Field F]

/-- Any two unital `F`-algebra homomorphisms
`ι₁ ι₂ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F` (`0 < n`, `0 < m`) are
simultaneously conjugate by an invertible matrix `U : (Matrix (Fin m) (Fin m) F)ˣ`. -/
theorem exists_conj_of_algHom_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (ι₁ ι₂ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F) :
    ∃ U : (Matrix (Fin m) (Fin m) F)ˣ,
      ∀ M : Matrix (Fin n) (Fin n) F,
        (U : Matrix (Fin m) (Fin m) F) * ι₁ M * (↑U⁻¹ : Matrix (Fin m) (Fin m) F) = ι₂ M := by
  obtain ⟨k₁, _, hm₁, P₁, hP₁⟩ := exists_conj_kronecker_one_of_algHom hn hm ι₁
  obtain ⟨k₂, _, hm₂, P₂, hP₂⟩ := exists_conj_kronecker_one_of_algHom hn hm ι₂
  have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left hn (hm₁.symm.trans hm₂)
  subst hk_eq
  refine ⟨P₂⁻¹ * P₁, fun M ↦ ?_⟩
  have h1 : (P₁ : Matrix (Fin m) (Fin m) F) * ι₁ M * (↑P₁⁻¹ : Matrix (Fin m) (Fin m) F) =
      (P₂ : Matrix (Fin m) (Fin m) F) * ι₂ M * (↑P₂⁻¹ : Matrix (Fin m) (Fin m) F) :=
    (hP₁ M).trans (hP₂ M).symm
  have hL : (↑P₂⁻¹ : Matrix (Fin m) (Fin m) F) * (P₂ : Matrix (Fin m) (Fin m) F) = 1 :=
    Units.inv_mul P₂
  calc
    ((P₂⁻¹ * P₁ : (Matrix (Fin m) (Fin m) F)ˣ) : Matrix (Fin m) (Fin m) F) * ι₁ M *
        (↑(P₂⁻¹ * P₁)⁻¹ : Matrix (Fin m) (Fin m) F)
      = (↑P₂⁻¹ : Matrix (Fin m) (Fin m) F) *
          ((P₁ : Matrix (Fin m) (Fin m) F) * ι₁ M * (↑P₁⁻¹ : Matrix (Fin m) (Fin m) F)) *
          (P₂ : Matrix (Fin m) (Fin m) F) := by
        have hinv : (P₂⁻¹ * P₁ : (Matrix (Fin m) (Fin m) F)ˣ)⁻¹ = P₁⁻¹ * P₂ := by
          rw [_root_.mul_inv_rev, inv_inv]
        rw [hinv]
        simp only [Units.val_mul, mul_assoc]
    _ = (↑P₂⁻¹ : Matrix (Fin m) (Fin m) F) *
          ((P₂ : Matrix (Fin m) (Fin m) F) * ι₂ M * (↑P₂⁻¹ : Matrix (Fin m) (Fin m) F)) *
          (P₂ : Matrix (Fin m) (Fin m) F) := by
        rw [h1]
    _ = ((↑P₂⁻¹ : Matrix (Fin m) (Fin m) F) * (P₂ : Matrix (Fin m) (Fin m) F)) * ι₂ M *
          ((↑P₂⁻¹ : Matrix (Fin m) (Fin m) F) * (P₂ : Matrix (Fin m) (Fin m) F)) := by
        simp only [mul_assoc]
    _ = ι₂ M := by rw [hL, one_mul, mul_one]

end ConjEquiv

end Matrix

namespace Algebra

namespace IsLocallyMatrix

section ExtendHom
variable {F A R : Type*} [Field F] [Ring A] [Algebra F A] [Ring R] [Algebra F R]

private def kroneckerOneAlgHom {n q m : ℕ} (hm : m = n * q) :
    Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
  (Matrix.reindexAlgEquiv F F (finProdFinEquiv.trans (finCongr hm.symm))).toAlgHom.comp
    { toFun := fun M ↦ Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin q) (Fin q) F)
      map_one' := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj]
      map_mul' := fun M N ↦ by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Matrix.kroneckerMap_apply, Matrix.mul_apply, Matrix.one_apply,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        rw [Finset.sum_eq_single_of_mem j₁ (Finset.mem_univ j₁)
          (fun l _ hlj ↦ by simp [Ne.symm hlj])]
        simp
      map_zero' := by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp [Matrix.kroneckerMap_apply]
      map_add' := fun M N ↦ by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp [Matrix.kroneckerMap_apply, add_mul]
      commutes' := fun c ↦ by
        ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero, Matrix.kroneckerMap_apply, Prod.mk.injEq]
        by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;> simp [hi, hj] }

private theorem kroneckerOneAlgHom_injective {n q m : ℕ} (hq : 0 < q) (hm : m = n * q) :
    Function.Injective (kroneckerOneAlgHom (F := F) hm) := by
  intro M N hMN
  dsimp only [kroneckerOneAlgHom, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom]
    at hMN
  have h1 := (Matrix.reindexAlgEquiv F F (finProdFinEquiv.trans (finCongr hm.symm))).injective hMN
  ext i j
  have h2 := congrFun (congrFun h1 (i, ⟨0, hq⟩)) (j, ⟨0, hq⟩)
  simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h2

private def conjAlgHom {S : Type*} [Ring S] [Algebra F S] (u : Sˣ) (φ : A →ₐ[F] S) :
    A →ₐ[F] S where
  toFun a := (u : S) * φ a * (↑u⁻¹ : S)
  map_one' := by simp
  map_mul' a b := by
    calc
      (u : S) * φ (a * b) * (↑u⁻¹ : S)
        = (u : S) * φ a * ((↑u⁻¹ : S) * (u : S)) * φ b * (↑u⁻¹ : S) := by
          simp [map_mul, mul_assoc]
      _ = ((u : S) * φ a * (↑u⁻¹ : S)) * ((u : S) * φ b * (↑u⁻¹ : S)) := by
          rw [Units.inv_mul, mul_one]; simp [mul_assoc]
  map_zero' := by simp
  map_add' a b := by simp [map_add, mul_add, add_mul]
  commutes' c := by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc,
      mul_one, Units.mul_inv]

/-- Any unital `F`-algebra homomorphism `f : B₁ →ₐ[F] C₁` between matrix subalgebras `B₁ ≤ B₂` of
`A` and `C₁ ≤ C₂` of `R` extends to a unital `F`-algebra homomorphism `g : B₂ →ₐ[F] C₂` whenever
the matrix degree `n₂` of `B₂` divides the matrix degree `m₂` of `C₂`. -/
theorem exists_algHom_extend_of_dvd {n₁ n₂ m₁ m₂ : ℕ}
    (hn₁ : 0 < n₁) (_hn₂ : 0 < n₂) (_hm₁ : 0 < m₁) (hm₂_pos : 0 < m₂)
    {B₁ B₂ : Subalgebra F A} (hB : B₁ ≤ B₂)
    (eB₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F) (eB₂ : B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F)
    {C₁ C₂ : Subalgebra F R} (hC : C₁ ≤ C₂)
    (eC₁ : C₁ ≃ₐ[F] Matrix (Fin m₁) (Fin m₁) F) (eC₂ : C₂ ≃ₐ[F] Matrix (Fin m₂) (Fin m₂) F)
    (hdvd : n₂ ∣ m₂) (f : B₁ →ₐ[F] C₁) :
    ∃ g : B₂ →ₐ[F] C₂, ∀ (x : A) (hx : x ∈ B₁), (g ⟨x, hB hx⟩ : R) = (f ⟨x, hx⟩ : R) := by
  let _ := eC₁
  rcases hdvd with ⟨q, hm₂⟩
  let κ : Matrix (Fin n₂) (Fin n₂) F →ₐ[F] Matrix (Fin m₂) (Fin m₂) F := kroneckerOneAlgHom hm₂
  let g₀ : B₂ →ₐ[F] C₂ := eC₂.symm.toAlgHom.comp (κ.comp eB₂.toAlgHom)
  let ι₁ : Matrix (Fin n₁) (Fin n₁) F →ₐ[F] Matrix (Fin m₂) (Fin m₂) F :=
    eC₂.toAlgHom.comp (g₀.comp ((Subalgebra.inclusion hB).comp eB₁.symm.toAlgHom))
  let ι₂ : Matrix (Fin n₁) (Fin n₁) F →ₐ[F] Matrix (Fin m₂) (Fin m₂) F :=
    eC₂.toAlgHom.comp ((Subalgebra.inclusion hC).comp (f.comp eB₁.symm.toAlgHom))
  obtain ⟨U, hU⟩ := Matrix.exists_conj_of_algHom_eq hn₁ hm₂_pos ι₁ ι₂
  let u : C₂ˣ := Units.map eC₂.symm.toMonoidHom U
  refine ⟨conjAlgHom u g₀, fun x hx ↦ ?_⟩
  let M : Matrix (Fin n₁) (Fin n₁) F := eB₁ ⟨x, hx⟩
  have hxB : eB₁.symm M = ⟨x, hx⟩ := eB₁.symm_apply_apply ⟨x, hx⟩
  have h1 : ι₁ M = eC₂ (g₀ ⟨x, hB hx⟩) := by
    simp only [ι₁, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, hxB]
    rfl
  have h2 : ι₂ M = eC₂ ⟨(f ⟨x, hx⟩ : R), hC (f ⟨x, hx⟩).property⟩ := by
    simp only [ι₂, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom, hxB]
    rfl
  have hconj : eC₂ (conjAlgHom u g₀ ⟨x, hB hx⟩) =
      eC₂ ⟨(f ⟨x, hx⟩ : R), hC (f ⟨x, hx⟩).property⟩ := by
    have hu_val : eC₂ (u : C₂) = (U : Matrix (Fin m₂) (Fin m₂) F) := eC₂.apply_symm_apply _
    have hu_inv : eC₂ (↑u⁻¹ : C₂) = (↑U⁻¹ : Matrix (Fin m₂) (Fin m₂) F) :=
      eC₂.apply_symm_apply _
    change eC₂ ((u : C₂) * g₀ ⟨x, hB hx⟩ * (↑u⁻¹ : C₂)) = _
    rw [map_mul, map_mul, hu_val, hu_inv, ← h1, hU M, h2]
  exact congrArg Subtype.val (eC₂.injective hconj)

end ExtendHom

/-! ### 2. Countable-Rank Ascending Matrix Chains and Intertwining -/

section AscendingChain
variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private theorem matrix_eq_sum_smul_single {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : F) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext a b; simp [Matrix.single_apply]

private theorem subalgebra_le_of_matrix_units {n : ℕ} (B₁ B₂ : Subalgebra F A)
    (e₁ : B₁ ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (hgen : ∀ i j : Fin n, (e₁.symm (Matrix.single i j 1) : A) ∈ B₂) :
    B₁ ≤ B₂ := by
  intro x hx
  have h2 : B₁.val ⟨x, hx⟩ = B₁.val (e₁.symm (e₁ ⟨x, hx⟩)) :=
    congrArg B₁.val (e₁.symm_apply_apply ⟨x, hx⟩).symm
  rw [matrix_eq_sum_smul_single (e₁ ⟨x, hx⟩), map_sum, map_sum] at h2
  have hx_eq : x = ∑ i : Fin n, ∑ j : Fin n,
      (e₁ ⟨x, hx⟩) i j • (e₁.symm (Matrix.single i j 1) : A) := by
    simpa only [map_sum, map_smul, Subalgebra.coe_val] using h2
  rw [hx_eq]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (hgen i j) _

private theorem exists_matrixSubalgebra_enclosing (hA : IsLocallyMatrix F A)
    {n₀ : ℕ} (hn₀ : 0 < n₀) (B₀ : Subalgebra F A) (e₀ : B₀ ≃ₐ[F] Matrix (Fin n₀) (Fin n₀) F)
    (x : A) :
    ∃ (n₁ : ℕ) (_ : 0 < n₁) (B₁ : Subalgebra F A) (_ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F),
      B₀ ≤ B₁ ∧ n₀ ∣ n₁ ∧ x ∈ B₁ := by
  classical
  let S : Finset A := insert x (Finset.univ.image fun p : Fin n₀ × Fin n₀ ↦
    (e₀.symm (Matrix.single p.1 p.2 1) : A))
  obtain ⟨n₁, hn₁, B₁, hS, ⟨e₁⟩⟩ := hA S
  have hB₀₁ : B₀ ≤ B₁ := subalgebra_le_of_matrix_units B₀ B₁ e₀ fun i j ↦
    hS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
  let ι : Matrix (Fin n₀) (Fin n₀) F →ₐ[F] Matrix (Fin n₁) (Fin n₁) F :=
    e₁.toAlgHom.comp ((Subalgebra.inclusion hB₀₁).comp e₀.symm.toAlgHom)
  obtain ⟨q, _, hmul, _, _⟩ := Matrix.exists_conj_kronecker_one_of_algHom hn₀ hn₁ ι
  exact ⟨n₁, hn₁, B₁, e₁, hB₀₁, ⟨q, hmul⟩, hS (Finset.mem_coe.mpr (Finset.mem_insert_self x _))⟩

private noncomputable def natBasisOfRankAleph0 (hrank : Module.rank F A = Cardinal.aleph0) :
    Module.Basis ℕ F A := by
  let b₀ := Module.Basis.ofVectorSpace F A
  have hcard : Nonempty (Module.Basis.ofVectorSpaceIndex F A ≃ ℕ) := by
    have hlift : Cardinal.lift.{0} (Cardinal.mk (Module.Basis.ofVectorSpaceIndex F A)) =
        Cardinal.lift (Cardinal.mk ℕ) := by
      rw [Cardinal.lift_id', b₀.mk_eq_rank'', hrank, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact Cardinal.lift_mk_eq.mp hlift
  exact b₀.reindex (Classical.choice hcard)

/-- Every locally matrix `F`-algebra `A` of countable dimension (`Module.rank F A = ℵ₀`) admits
an ascending chain of unital matrix subalgebras `B k ≃ₐ[F] Matrix (Fin (d k)) (Fin (d k)) F`
whose degrees satisfy `(d k : ℕ) ∣ (d (k + 1) : ℕ)` and whose union is all of `A`. -/
theorem exists_ascendingChain_of_countable_rank (hA : IsLocallyMatrix F A)
    (hrank : Module.rank F A = Cardinal.aleph0) :
    ∃ (d : ℕ → ℕ+) (B : ℕ → Subalgebra F A)
      (_ : ∀ k, B k ≃ₐ[F] Matrix (Fin (d k)) (Fin (d k)) F),
      Monotone B ∧ (∀ k, (d k : ℕ) ∣ (d (k + 1) : ℕ)) ∧ ∀ x : A, ∃ k : ℕ, x ∈ B k := by
  let b : Module.Basis ℕ F A := natBasisOfRankAleph0 hrank
  let Step : ℕ → Type _ := fun k ↦
    Σ' (dk : ℕ+) (Bk : Subalgebra F A), (Bk ≃ₐ[F] Matrix (Fin (dk : ℕ)) (Fin (dk : ℕ)) F) ×'
      (b k ∈ Bk)
  have h0_ex := hA {b 0}
  let n₀ := h0_ex.choose
  let hn₀ : 0 < n₀ := h0_ex.choose_spec.choose
  let B₀ := h0_ex.choose_spec.choose_spec.choose
  let hS₀ := h0_ex.choose_spec.choose_spec.choose_spec.1
  let e₀ : B₀ ≃ₐ[F] Matrix (Fin n₀) (Fin n₀) F :=
    h0_ex.choose_spec.choose_spec.choose_spec.2.some
  have hbase : Step 0 :=
    ⟨⟨n₀, hn₀⟩, B₀, e₀, hS₀ (Finset.mem_coe.mpr (Finset.mem_singleton_self (b 0)))⟩
  have hnext : ∀ k (s : Step k),
      Σ' (s' : Step (k + 1)), s.2.1 ≤ s'.2.1 ∧ (s.1 : ℕ) ∣ (s'.1 : ℕ) := by
    intro k ⟨dk, Bk, ek, _⟩
    have hex := exists_matrixSubalgebra_enclosing hA dk.pos Bk ek (b (k + 1))
    let n' := hex.choose
    let hn' : 0 < n' := hex.choose_spec.choose
    let B' := hex.choose_spec.choose_spec.choose
    let e' : B' ≃ₐ[F] Matrix (Fin n') (Fin n') F :=
      hex.choose_spec.choose_spec.choose_spec.choose
    have hprops := hex.choose_spec.choose_spec.choose_spec.choose_spec
    exact ⟨⟨⟨n', hn'⟩, B', e', hprops.2.2⟩, hprops.1, hprops.2.1⟩
  let seq : ∀ k, Step k := Nat.rec hbase (fun k s ↦ (hnext k s).1)
  refine ⟨fun k ↦ (seq k).1, fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1,
    monotone_nat_of_le_succ fun k ↦ (hnext k (seq k)).2.1,
    fun k ↦ (hnext k (seq k)).2.2, fun x ↦ ?_⟩
  let s : Finset ℕ := (b.repr x).support
  let K : ℕ := s.sup (fun n : ℕ ↦ n)
  refine ⟨K, ?_⟩
  have hx : x = ∑ i ∈ s, b.repr x i • b i := by
    have hlin := (b.linearCombination_repr x).symm
    rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
  rw [hx]
  refine Subalgebra.sum_mem _ fun i hi ↦ Subalgebra.smul_mem _ ?_ _
  have hik : i ≤ K := Finset.le_sup (f := fun n : ℕ ↦ n) hi
  exact monotone_nat_of_le_succ (fun k ↦ (hnext k (seq k)).2.1) hik (seq i).2.2.2

private noncomputable def algEquivOfSameDegreeMatrixAlgHom {R : Type*} [Ring R] [Algebra F R]
    {n : ℕ} (hn : 0 < n) {B : Subalgebra F A} {C : Subalgebra F R}
    (eB : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) (eC : C ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (f : B →ₐ[F] C) : B ≃ₐ[F] C := by
  let ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin n) (Fin n) F :=
    eC.toAlgHom.comp (f.comp eB.symm.toAlgHom)
  have hex := Matrix.exists_conj_kronecker_one_of_algHom hn hn ι
  let q := hex.choose
  let hq_pos : 0 < q := hex.choose_spec.choose
  let hmul : n = n * q := hex.choose_spec.choose_spec.choose
  let P := hex.choose_spec.choose_spec.choose_spec.choose
  have hP := hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hι_inj : Function.Injective ι := by
    intro M N hMN
    have h1 := congrArg (fun X ↦ (P : Matrix (Fin n) (Fin n) F) * X *
      (↑P⁻¹ : Matrix (Fin n) (Fin n) F)) hMN
    rw [hP M, hP N] at h1
    have h2 :=
      (Matrix.reindexAlgEquiv F F (finProdFinEquiv.trans (finCongr hmul.symm))).injective h1
    ext i j
    have h3 := congrFun (congrFun h2 (i, ⟨0, hq_pos⟩)) (j, ⟨0, hq_pos⟩)
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ↓reduceIte, mul_one] at h3
    exact h3
  have hsurj : Function.Surjective ι.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hι_inj
  have hι_bij : Function.Bijective ι := ⟨hι_inj, hsurj⟩
  have hf_bij : Function.Bijective f := by
    have hcomp : Function.Bijective (eC.toAlgHom.comp (f.comp eB.symm.toAlgHom)) := hι_bij
    have h1 : Function.Bijective (f.comp eB.symm.toAlgHom) :=
      (Function.Bijective.of_comp_iff' eC.bijective _).mp hcomp
    exact (Function.Bijective.of_comp_iff _ eB.symm.bijective).mp h1
  exact AlgEquiv.ofBijective f hf_bij

private theorem exists_algEquiv_of_chains {R : Type*} [Ring R] [Algebra F R]
    (d : ℕ → ℕ+)
    (B : ℕ → Subalgebra F A) (eB : ∀ k, B k ≃ₐ[F] Matrix (Fin (d k)) (Fin (d k)) F)
    (hB_mono : Monotone B) (hB_cov : ∀ x : A, ∃ k, x ∈ B k)
    (C : ℕ → Subalgebra F R) (eC : ∀ k, C k ≃ₐ[F] Matrix (Fin (d k)) (Fin (d k)) F)
    (hC_mono : Monotone C) (hC_cov : ∀ y : R, ∃ k, y ∈ C k) :
    Nonempty (A ≃ₐ[F] R) := by
  let f₀ : B 0 →ₐ[F] C 0 := (eC 0).symm.toAlgHom.comp (eB 0).toAlgHom
  have hstep : ∀ k (fk : B k →ₐ[F] C k),
      { fk1 : B (k + 1) →ₐ[F] C (k + 1) //
        ∀ (x : A) (hx : x ∈ B k),
          (fk1 ⟨x, hB_mono (Nat.le_succ k) hx⟩ : R) = (fk ⟨x, hx⟩ : R) } := fun k fk ↦ by
    have hex := exists_algHom_extend_of_dvd (d k).pos (d (k + 1)).pos (d k).pos (d (k + 1)).pos
      (hB_mono (Nat.le_succ k)) (eB k) (eB (k + 1))
      (hC_mono (Nat.le_succ k)) (eC k) (eC (k + 1)) (dvd_refl (d (k + 1) : ℕ)) fk
    exact ⟨Classical.choose hex, Classical.choose_spec hex⟩
  let f : ∀ k, B k →ₐ[F] C k := Nat.rec f₀ (fun k fk ↦ (hstep k fk).val)
  have hf_compat : ∀ {k j : ℕ} (hkj : k ≤ j) (x : A) (hx : x ∈ B k),
      (f j ⟨x, hB_mono hkj hx⟩ : R) = (f k ⟨x, hx⟩ : R) := by
    intro k j hkj
    induction hkj with
    | refl => intro x hx; rfl
    | @step m hkm ih =>
        intro x hx
        exact ((hstep m (f m)).property x (hB_mono hkm hx)).trans (ih x hx)
  let idx : A → ℕ := fun x ↦ Classical.choose (hB_cov x)
  have hidx : ∀ x : A, x ∈ B (idx x) := fun x ↦ Classical.choose_spec (hB_cov x)
  let Φ_fun : A → R := fun x ↦ (f (idx x) ⟨x, hidx x⟩ : R)
  have hΦ_eval : ∀ (m : ℕ) (x : A) (hx : x ∈ B m), Φ_fun x = (f m ⟨x, hx⟩ : R) := by
    intro m x hx
    have h1 := hf_compat (le_max_left (idx x) m) x (hidx x)
    have h2 := hf_compat (le_max_right (idx x) m) x hx
    exact h1.symm.trans h2
  let Φ : A →ₐ[F] R :=
    { toFun := Φ_fun
      map_one' := by
        rw [hΦ_eval 0 1 (one_mem (B 0))]
        exact congrArg Subtype.val (map_one (f 0))
      map_mul' := fun x y ↦ by
        let m := max (idx x) (idx y)
        have hx : x ∈ B m := hB_mono (le_max_left _ _) (hidx x)
        have hy : y ∈ B m := hB_mono (le_max_right _ _) (hidx y)
        rw [hΦ_eval m (x * y) (mul_mem hx hy), hΦ_eval m x hx, hΦ_eval m y hy]
        have hmul : (⟨x * y, mul_mem hx hy⟩ : B m) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
        rw [hmul, map_mul]; rfl
      map_zero' := by
        rw [hΦ_eval 0 0 (zero_mem (B 0))]
        exact congrArg Subtype.val (map_zero (f 0))
      map_add' := fun x y ↦ by
        let m := max (idx x) (idx y)
        have hx : x ∈ B m := hB_mono (le_max_left _ _) (hidx x)
        have hy : y ∈ B m := hB_mono (le_max_right _ _) (hidx y)
        rw [hΦ_eval m (x + y) (add_mem hx hy), hΦ_eval m x hx, hΦ_eval m y hy]
        have hadd : (⟨x + y, add_mem hx hy⟩ : B m) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
        rw [hadd, map_add]; rfl
      commutes' := fun c ↦ by
        rw [hΦ_eval 0 (algebraMap F A c) (algebraMap_mem (B 0) c)]
        exact congrArg Subtype.val (AlgHom.commutes (f 0) c) }
  have hΦ_inj : Function.Injective Φ := by
    intro x y hxy
    let m := max (idx x) (idx y)
    have hx : x ∈ B m := hB_mono (le_max_left _ _) (hidx x)
    have hy : y ∈ B m := hB_mono (le_max_right _ _) (hidx y)
    have heq : f m ⟨x, hx⟩ = f m ⟨y, hy⟩ :=
      Subtype.ext ((hΦ_eval m x hx).symm.trans (hxy.trans (hΦ_eval m y hy)))
    let eq_m := algEquivOfSameDegreeMatrixAlgHom (d m).pos (eB m) (eC m) (f m)
    exact congrArg Subtype.val (eq_m.injective (heq : eq_m ⟨x, hx⟩ = eq_m ⟨y, hy⟩))
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    obtain ⟨m, hy⟩ := hC_cov y
    let eq_m := algEquivOfSameDegreeMatrixAlgHom (d m).pos (eB m) (eC m) (f m)
    let z : B m := eq_m.symm ⟨y, hy⟩
    refine ⟨z.val, ?_⟩
    rw [show Φ z.val = Φ_fun z.val from rfl, hΦ_eval m z.val z.property]
    have hz : f m ⟨z.val, z.property⟩ = ⟨y, hy⟩ := eq_m.apply_symm_apply ⟨y, hy⟩
    exact congrArg Subtype.val hz
  exact ⟨AlgEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩⟩

end AscendingChain

/-! ### 3. Self-Opposite Isomorphism for Countable-Rank Locally Matrix Algebras -/

section AntiAutomorphism
variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

private def opSubalgebra (S : Subalgebra F A) : Subalgebra F Aᵐᵒᵖ where
  carrier := MulOpposite.unop ⁻¹' (S : Set A)
  mul_mem' hx hy := S.mul_mem hy hx
  one_mem' := S.one_mem
  add_mem' hx hy := S.add_mem hx hy
  zero_mem' := S.zero_mem
  algebraMap_mem' c := S.algebraMap_mem c

private def opMatrixAlgEquiv {n : ℕ} {S : Subalgebra F A}
    (e : S ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    opSubalgebra S ≃ₐ[F] Matrix (Fin n) (Fin n) F where
  toFun y := (e ⟨y.val.unop, y.property⟩)ᵀ
  invFun M := ⟨MulOpposite.op (e.symm Mᵀ : A), by
    change (e.symm Mᵀ : A) ∈ S
    exact (e.symm Mᵀ).property⟩
  left_inv y := by
    ext
    have h1 : (⟨y.val.unop, y.property⟩ : S) = e.symm (e ⟨y.val.unop, y.property⟩) :=
      (e.symm_apply_apply _).symm
    have h2 := congrArg Subtype.val h1
    simp [Matrix.transpose_transpose] at h2 ⊢
  right_inv M := by
    have h1 : e ⟨(e.symm Mᵀ : A), (e.symm Mᵀ).property⟩ = Mᵀ := e.apply_symm_apply Mᵀ
    simp [h1, Matrix.transpose_transpose]
  map_mul' x y := by
    have hmul : (⟨(x * y).val.unop, (x * y).property⟩ : S) =
        ⟨y.val.unop, y.property⟩ * ⟨x.val.unop, x.property⟩ := rfl
    rw [hmul, map_mul, Matrix.transpose_mul]
  map_add' x y := by
    have hadd : (⟨(x + y).val.unop, (x + y).property⟩ : S) =
        ⟨x.val.unop, x.property⟩ + ⟨y.val.unop, y.property⟩ := rfl
    rw [hadd, map_add, Matrix.transpose_add]
  map_smul' c x := by
    have hsmul : (⟨(c • x).val.unop, (c • x).property⟩ : S) = c • ⟨x.val.unop, x.property⟩ := rfl
    rw [hsmul, map_smul, Matrix.transpose_smul]

/-- Every locally matrix `F`-algebra `A` of countable dimension (`Module.rank F A = ℵ₀`) admits
an `F`-algebra anti-automorphism `A ≃ₐ[F] Aᵐᵒᵖ`. -/
theorem exists_antiAlgEquiv_of_countable_rank (hA : IsLocallyMatrix F A)
    (hrank : Module.rank F A = Cardinal.aleph0) :
    Nonempty (A ≃ₐ[F] Aᵐᵒᵖ) := by
  obtain ⟨d, B, e, hmono, _hdvd, hcov⟩ := exists_ascendingChain_of_countable_rank hA hrank
  refine exists_algEquiv_of_chains d B e hmono hcov
    (fun k ↦ opSubalgebra (B k)) (fun k ↦ opMatrixAlgEquiv (e k))
    (fun k l hkl x hx ↦ hmono hkl hx) (fun y ↦ ?_)
  obtain ⟨k, hk⟩ := hcov y.unop
  exact ⟨k, hk⟩

end AntiAutomorphism

end IsLocallyMatrix

/-! ### 4. Glimm's Classification Theorem -/

section Classification
variable {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

private theorem exists_nat_le_of_le_steinitzNumber (hA : IsLocallyMatrix F A)
    (p : Nat.Primes) (v : ℕ) (hv : (v : ℕ∞) ≤ steinitzNumber F A p) :
    ∃ d ∈ matrixDegreeSet F A, v ≤ padicValNat p d := by
  by_cases hv0 : v = 0
  · subst hv0
    obtain ⟨n₀, hn₀, M₀, _, ⟨e₀⟩⟩ := hA ∅
    exact ⟨⟨n₀, hn₀⟩, ⟨M₀, ⟨e₀⟩⟩, Nat.zero_le _⟩
  · have hnot_le : ¬ (steinitzNumber F A p ≤ ((v - 1 : ℕ) : ℕ∞)) := by
      intro hle
      have h1 : (v : ℕ∞) ≤ ((v - 1 : ℕ) : ℕ∞) := hv.trans hle
      exact Nat.not_le_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hv0) Nat.one_pos)
        (Nat.cast_le.mp h1)
    rw [steinitzNumber_def, TauCeti.Supernatural.iSup_apply] at hnot_le
    simp only [iSup_le_iff, not_forall] at hnot_le
    rcases hnot_le with ⟨d, hgt⟩
    rw [TauCeti.Supernatural.iSup_apply] at hgt
    simp only [iSup_le_iff, not_forall] at hgt
    rcases hgt with ⟨hd, hgt⟩
    have hlt : ((v - 1 : ℕ) : ℕ∞) < TauCeti.Supernatural.ofNat d p := not_le.mp hgt
    rw [TauCeti.Supernatural.ofNat_apply] at hlt
    have hv_le : v ≤ padicValNat p d := by
      have hlt' : v - 1 < padicValNat p d := Nat.cast_lt.mp hlt
      omega
    exact ⟨d, hd, hv_le⟩

private theorem exists_matrixDegree_dvd_of_ofNat_le (hA : IsLocallyMatrix F A) (n : ℕ+)
    (hle : TauCeti.Supernatural.ofNat n ≤ steinitzNumber F A) :
    ∃ D ∈ matrixDegreeSet F A, n ∣ D := by
  have hex_prime : ∀ p : Nat.Primes, ∃ d ∈ matrixDegreeSet F A, padicValNat p n ≤ padicValNat p d :=
    fun p ↦ exists_nat_le_of_le_steinitzNumber hA p (padicValNat p n)
      ((TauCeti.Supernatural.ofNat_apply n p).symm.trans_le
        (TauCeti.Supernatural.le_iff.mp hle p))
  choose d_p hd_p_mem hd_p_val using hex_prime
  obtain ⟨n₀, hn₀, M₀, _, ⟨e₀⟩⟩ := hA ∅
  have hfin : ∀ s : Finset ℕ, ∃ D ∈ matrixDegreeSet F A,
      ∀ p ∈ s, ∀ hp : p.Prime, padicValNat p (n : ℕ) ≤ padicValNat p (D : ℕ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨n₀, hn₀⟩, ⟨M₀, ⟨e₀⟩⟩, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | @insert p s' _ ih =>
        rcases ih with ⟨D₁, hD₁, hD₁_val⟩
        by_cases hp : p.Prime
        · obtain ⟨D₂, hD₂, h1, h2⟩ :=
            IsLocallyMatrix.matrixDegreeSet_directed hA hD₁ (hd_p_mem ⟨p, hp⟩)
          refine ⟨D₂, hD₂, fun q hq hq_prime ↦ ?_⟩
          rcases Finset.mem_insert.mp hq with rfl | hq'
          · have hstep :=
              (TauCeti.Supernatural.ofNat_apply (d_p ⟨q, hp⟩) ⟨q, hq_prime⟩).symm.trans_le
                ((TauCeti.Supernatural.le_iff.mp
                  (TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr h2) ⟨q, hq_prime⟩).trans_eq
                  (TauCeti.Supernatural.ofNat_apply D₂ ⟨q, hq_prime⟩))
            exact (hd_p_val ⟨q, hq_prime⟩).trans (Nat.cast_le.mp hstep)
          · have hstep := (TauCeti.Supernatural.ofNat_apply D₁ ⟨q, hq_prime⟩).symm.trans_le
              ((TauCeti.Supernatural.le_iff.mp
                (TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr h1) ⟨q, hq_prime⟩).trans_eq
                (TauCeti.Supernatural.ofNat_apply D₂ ⟨q, hq_prime⟩))
            exact (hD₁_val q hq' hq_prime).trans (Nat.cast_le.mp hstep)
        · exact ⟨D₁, hD₁, fun q hq hq_prime ↦ by
            rcases Finset.mem_insert.mp hq with rfl | hq'
            · exact (hp hq_prime).elim
            · exact hD₁_val q hq' hq_prime⟩
  obtain ⟨D, hD, hD_val⟩ := hfin (n : ℕ).primeFactors
  refine ⟨D, hD, ?_⟩
  rw [PNat.dvd_iff, ← Nat.factorization_le_iff_dvd n.ne_zero D.ne_zero]
  intro p
  by_cases hp : p.Prime
  · by_cases hdiv : p ∣ (n : ℕ)
    · have hmem : p ∈ (n : ℕ).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hdiv, n.ne_zero⟩
      have hfn : ((n : ℕ).factorization p : ℕ∞) = (padicValNat p (n : ℕ) : ℕ∞) :=
        (TauCeti.Supernatural.ofNat_apply_eq_factorization n ⟨p, hp⟩).symm.trans
          (TauCeti.Supernatural.ofNat_apply n ⟨p, hp⟩)
      have hfD : ((D : ℕ).factorization p : ℕ∞) = (padicValNat p (D : ℕ) : ℕ∞) :=
        (TauCeti.Supernatural.ofNat_apply_eq_factorization D ⟨p, hp⟩).symm.trans
          (TauCeti.Supernatural.ofNat_apply D ⟨p, hp⟩)
      rw [Nat.cast_injective hfn, Nat.cast_injective hfD]
      exact hD_val p hmem hp
    · rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

private theorem mem_matrixDegreeSet_of_ofNat_le_steinitzNumber (hA : IsLocallyMatrix F A) (n : ℕ+)
    (hle : TauCeti.Supernatural.ofNat n ≤ steinitzNumber F A) :
    n ∈ matrixDegreeSet F A := by
  obtain ⟨D, ⟨U, ⟨eU⟩⟩, ⟨q, hDq⟩⟩ := exists_matrixDegree_dvd_of_ofNat_le hA n hle
  have hmul : (D : ℕ) = (n : ℕ) * (q : ℕ) := congrArg PNat.val hDq
  let κ : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F →ₐ[F] Matrix (Fin (D : ℕ)) (Fin (D : ℕ)) F :=
    IsLocallyMatrix.kroneckerOneAlgHom hmul
  let φ : Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F →ₐ[F] A :=
    U.val.comp (eU.symm.toAlgHom.comp κ)
  have hφ_inj : Function.Injective φ :=
    Subtype.val_injective.comp (eU.symm.injective.comp
      (IsLocallyMatrix.kroneckerOneAlgHom_injective q.pos hmul))
  let T : Subalgebra F (Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F) := ⊤
  let W : Subalgebra F A := Subalgebra.map φ T
  let eW : W ≃ₐ[F] Matrix (Fin (n : ℕ)) (Fin (n : ℕ)) F :=
    ((T.equivMapOfInjective φ hφ_inj).symm.trans Subalgebra.topEquiv)
  exact ⟨W, ⟨eW⟩⟩

private noncomputable def conjSubalgebraEquiv {u : Aˣ} (U : Subalgebra F A) :
    U.map (IsLocallyMatrix.conjAlgHom u (AlgHom.id F A)) ≃ₐ[F] U := by
  let σ : A ≃ₐ[F] A :=
    { IsLocallyMatrix.conjAlgHom u (AlgHom.id F A) with
      invFun := fun a ↦ (↑u⁻¹ : A) * a * (u : A)
      left_inv := fun a ↦ by
        change (↑u⁻¹ : A) * ((u : A) * a * (↑u⁻¹ : A)) * (u : A) = a
        simp [mul_assoc]
      right_inv := fun a ↦ by
        change (u : A) * ((↑u⁻¹ : A) * a * (u : A)) * (↑u⁻¹ : A) = a
        simp [mul_assoc] }
  exact (U.equivMapOfInjective σ.toAlgHom σ.injective).symm

private theorem exists_super_matrixSubalgebra_of_dvd (hA : IsLocallyMatrix F A)
    {n : ℕ} (hn : 0 < n) (W : Subalgebra F A) (eW : W ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (m : ℕ+) (hm_mem : m ∈ matrixDegreeSet F A) (hdvd : n ∣ (m : ℕ)) :
    ∃ (V : Subalgebra F A) (_ : V ≃ₐ[F] Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F), W ≤ V := by
  rcases hm_mem with ⟨U, ⟨eU⟩⟩
  obtain ⟨M_A, hM_A, Z, eZ, hWZ, hUZ, _, _, _, _, _, _, _, _, _, _⟩ :=
    IsLocallyMatrix.exists_common_matrixSubalgebra F hA hn m.pos W eW U eU
  rcases hdvd with ⟨q, hm_eq⟩
  let κ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F :=
    IsLocallyMatrix.kroneckerOneAlgHom hm_eq
  let ι₁ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin M_A) (Fin M_A) F :=
    eZ.toAlgHom.comp ((Subalgebra.inclusion hUZ).comp (eU.symm.toAlgHom.comp κ))
  let ι₂ : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin M_A) (Fin M_A) F :=
    eZ.toAlgHom.comp ((Subalgebra.inclusion hWZ).comp eW.symm.toAlgHom)
  obtain ⟨P, hP⟩ := Matrix.exists_conj_of_algHom_eq hn hM_A ι₁ ι₂
  let uZ : Zˣ := Units.map eZ.symm.toMonoidHom P
  let u : Aˣ := Units.map Z.val.toMonoidHom uZ
  let V : Subalgebra F A := U.map (IsLocallyMatrix.conjAlgHom u (AlgHom.id F A))
  refine ⟨V, (conjSubalgebraEquiv U).trans eU, fun w hw ↦ ?_⟩
  let X : Matrix (Fin n) (Fin n) F := eW ⟨w, hw⟩
  have hw_eq : (eW.symm X : A) = w := congrArg Subtype.val (eW.symm_apply_apply ⟨w, hw⟩)
  have hι₂_val : (eZ.symm (ι₂ X) : A) = w := by
    have h1 : ι₂ X = eZ ⟨w, hWZ hw⟩ := congrArg eZ (Subtype.ext hw_eq)
    rw [h1, eZ.symm_apply_apply]
  have hι₁_val : (eZ.symm (ι₁ X) : A) = (eU.symm (κ X) : A) := by
    have h1 : ι₁ X = eZ ⟨(eU.symm (κ X) : A), hUZ (eU.symm (κ X)).property⟩ := rfl
    rw [h1, eZ.symm_apply_apply]
  have hconj_eq : IsLocallyMatrix.conjAlgHom u (AlgHom.id F A) (eU.symm (κ X) : A) = w := by
    have hP_eq : eZ.symm (P.val * ι₁ X * (↑P⁻¹ : Matrix (Fin M_A) (Fin M_A) F)) = eZ.symm (ι₂ X) :=
      congrArg eZ.symm (hP X)
    have hval := congrArg Subtype.val hP_eq
    rw [map_mul, map_mul, hι₂_val] at hval
    change ((uZ : Z) : A) * (eZ.symm (ι₁ X) : A) * ((↑uZ⁻¹ : Z) : A) = w at hval
    rw [hι₁_val] at hval
    exact hval
  exact ⟨(eU.symm (κ X) : A), (eU.symm (κ X)).property, hconj_eq⟩

/-- **Glimm's classification theorem (1960)**: Two associative unital locally matrix `F`-algebras
`A` and `B` of countable dimension (`Module.rank F A = ℵ₀` and `Module.rank F B = ℵ₀`) with
equal Steinitz numbers (`Algebra.steinitzNumber F A = Algebra.steinitzNumber F B`) are
isomorphic as `F`-algebras. -/
theorem isLocallyMatrix_algEquiv_of_countable_rank
    (hA : IsLocallyMatrix F A) (hB : IsLocallyMatrix F B)
    (hrA : Module.rank F A = Cardinal.aleph0) (hrB : Module.rank F B = Cardinal.aleph0)
    (hst : steinitzNumber F A = steinitzNumber F B) :
    Nonempty (A ≃ₐ[F] B) := by
  let bA : Module.Basis ℕ F A := IsLocallyMatrix.natBasisOfRankAleph0 hrA
  let bB : Module.Basis ℕ F B := IsLocallyMatrix.natBasisOfRankAleph0 hrB
  let Sync : ℕ → Type _ := fun k ↦
    Σ' (dk : ℕ+) (BAk : Subalgebra F A) (BBk : Subalgebra F B),
      (BAk ≃ₐ[F] Matrix (Fin (dk : ℕ)) (Fin (dk : ℕ)) F) ×'
      (BBk ≃ₐ[F] Matrix (Fin (dk : ℕ)) (Fin (dk : ℕ)) F) ×'
      (bA k ∈ BAk) ×' (bB k ∈ BBk)
  have hA0 := hA {bA 0}
  let n₀ := hA0.choose
  let hn₀ : 0 < n₀ := hA0.choose_spec.choose
  let M₀ := hA0.choose_spec.choose_spec.choose
  let hM₀ := hA0.choose_spec.choose_spec.choose_spec.1
  let eM₀ : M₀ ≃ₐ[F] Matrix (Fin n₀) (Fin n₀) F := hA0.choose_spec.choose_spec.choose_spec.2.some
  have hB0 := hB {bB 0}
  let m₀ := hB0.choose
  let hm₀ : 0 < m₀ := hB0.choose_spec.choose
  let N₀ := hB0.choose_spec.choose_spec.choose
  let hN₀ := hB0.choose_spec.choose_spec.choose_spec.1
  let eN₀ : N₀ ≃ₐ[F] Matrix (Fin m₀) (Fin m₀) F := hB0.choose_spec.choose_spec.choose_spec.2.some
  let dA₀ : ℕ+ := ⟨n₀, hn₀⟩
  let dB₀ : ℕ+ := ⟨m₀, hm₀⟩
  let L₀ : ℕ+ := PNat.lcm dA₀ dB₀
  have hL₀_le : TauCeti.Supernatural.ofNat L₀ ≤ steinitzNumber F A := by
    change TauCeti.Supernatural.ofNat (PNat.lcm dA₀ dB₀) ≤ steinitzNumber F A
    rw [TauCeti.Supernatural.ofNat_lcm]
    refine sup_le ?_ ?_
    · exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) dA₀ ⟨M₀, ⟨eM₀⟩⟩
    · rw [hst]
      exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) dB₀ ⟨N₀, ⟨eN₀⟩⟩
  have hsupA₀ := exists_super_matrixSubalgebra_of_dvd hA hn₀ M₀ eM₀ L₀
    (mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hA L₀ hL₀_le)
    (PNat.dvd_iff.mp (PNat.dvd_lcm_left dA₀ dB₀))
  have hsupB₀ := exists_super_matrixSubalgebra_of_dvd hB hm₀ N₀ eN₀ L₀
    (mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hB L₀ (hst ▸ hL₀_le))
    (PNat.dvd_iff.mp (PNat.dvd_lcm_right dA₀ dB₀))
  have hbase : Sync 0 :=
    ⟨L₀, hsupA₀.choose, hsupB₀.choose, hsupA₀.choose_spec.choose, hsupB₀.choose_spec.choose,
      hsupA₀.choose_spec.choose_spec (hM₀ (Finset.mem_coe.mpr (Finset.mem_singleton_self (bA 0)))),
      hsupB₀.choose_spec.choose_spec (hN₀ (Finset.mem_coe.mpr (Finset.mem_singleton_self (bB 0))))⟩
  have hnext : ∀ k (s : Sync k),
      Σ' (s' : Sync (k + 1)), s.2.1 ≤ s'.2.1 ∧ s.2.2.1 ≤ s'.2.2.1 := by
    intro k ⟨dk, BAk, BBk, eBAk, eBBk, _, _⟩
    have hexA := IsLocallyMatrix.exists_matrixSubalgebra_enclosing hA dk.pos BAk eBAk (bA (k + 1))
    let nA := hexA.choose
    let hnA : 0 < nA := hexA.choose_spec.choose
    let WA := hexA.choose_spec.choose_spec.choose
    let eWA : WA ≃ₐ[F] Matrix (Fin nA) (Fin nA) F :=
      hexA.choose_spec.choose_spec.choose_spec.choose
    have hpropsA := hexA.choose_spec.choose_spec.choose_spec.choose_spec
    have hexB := IsLocallyMatrix.exists_matrixSubalgebra_enclosing hB dk.pos BBk eBBk (bB (k + 1))
    let nB := hexB.choose
    let hnB : 0 < nB := hexB.choose_spec.choose
    let WB := hexB.choose_spec.choose_spec.choose
    let eWB : WB ≃ₐ[F] Matrix (Fin nB) (Fin nB) F :=
      hexB.choose_spec.choose_spec.choose_spec.choose
    have hpropsB := hexB.choose_spec.choose_spec.choose_spec.choose_spec
    let dA : ℕ+ := ⟨nA, hnA⟩
    let dB : ℕ+ := ⟨nB, hnB⟩
    let L : ℕ+ := PNat.lcm dA dB
    have hL_le : TauCeti.Supernatural.ofNat L ≤ steinitzNumber F A := by
      change TauCeti.Supernatural.ofNat (PNat.lcm dA dB) ≤ steinitzNumber F A
      rw [TauCeti.Supernatural.ofNat_lcm]
      refine sup_le ?_ ?_
      · exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) dA ⟨WA, ⟨eWA⟩⟩
      · rw [hst]
        exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) dB ⟨WB, ⟨eWB⟩⟩
    have hsupA := exists_super_matrixSubalgebra_of_dvd hA hnA WA eWA L
      (mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hA L hL_le)
      (PNat.dvd_iff.mp (PNat.dvd_lcm_left dA dB))
    have hsupB := exists_super_matrixSubalgebra_of_dvd hB hnB WB eWB L
      (mem_matrixDegreeSet_of_ofNat_le_steinitzNumber hB L (hst ▸ hL_le))
      (PNat.dvd_iff.mp (PNat.dvd_lcm_right dA dB))
    exact ⟨⟨L, hsupA.choose, hsupB.choose, hsupA.choose_spec.choose, hsupB.choose_spec.choose,
        hsupA.choose_spec.choose_spec hpropsA.2.2, hsupB.choose_spec.choose_spec hpropsB.2.2⟩,
      hpropsA.1.trans hsupA.choose_spec.choose_spec, hpropsB.1.trans hsupB.choose_spec.choose_spec⟩
  let seq : ∀ k, Sync k := Nat.rec hbase (fun k s ↦ (hnext k s).1)
  have hBA_mono : Monotone (fun k ↦ (seq k).2.1) :=
    monotone_nat_of_le_succ fun k ↦ (hnext k (seq k)).2.1
  have hBB_mono : Monotone (fun k ↦ (seq k).2.2.1) :=
    monotone_nat_of_le_succ fun k ↦ (hnext k (seq k)).2.2
  have hBA_cov : ∀ x : A, ∃ k : ℕ, x ∈ (seq k).2.1 := by
    intro x
    let s : Finset ℕ := (bA.repr x).support
    refine ⟨s.sup (fun n : ℕ ↦ n), ?_⟩
    have hx : x = ∑ i ∈ s, bA.repr x i • bA i := by
      have hlin := (bA.linearCombination_repr x).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [hx]
    refine Subalgebra.sum_mem _ fun i hi ↦ Subalgebra.smul_mem _ ?_ _
    exact hBA_mono (Finset.le_sup (f := fun n : ℕ ↦ n) hi) (seq i).2.2.2.2.2.1
  have hBB_cov : ∀ y : B, ∃ k : ℕ, y ∈ (seq k).2.2.1 := by
    intro y
    let s : Finset ℕ := (bB.repr y).support
    refine ⟨s.sup (fun n : ℕ ↦ n), ?_⟩
    have hy : y = ∑ i ∈ s, bB.repr y i • bB i := by
      have hlin := (bB.linearCombination_repr y).symm
      rwa [Finsupp.linearCombination_apply, Finsupp.sum] at hlin
    rw [hy]
    refine Subalgebra.sum_mem _ fun i hi ↦ Subalgebra.smul_mem _ ?_ _
    exact hBB_mono (Finset.le_sup (f := fun n : ℕ ↦ n) hi) (seq i).2.2.2.2.2.2
  exact IsLocallyMatrix.exists_algEquiv_of_chains (fun k ↦ (seq k).1)
    (fun k ↦ (seq k).2.1) (fun k ↦ (seq k).2.2.2.1) hBA_mono hBA_cov
    (fun k ↦ (seq k).2.2.1) (fun k ↦ (seq k).2.2.2.2.1) hBB_mono hBB_cov

end Classification

end Algebra

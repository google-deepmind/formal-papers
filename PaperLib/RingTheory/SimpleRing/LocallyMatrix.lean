module

public import PaperLib.RingTheory.Idempotents.Peirce
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.SimpleRing.Defs
public import TauCeti.NumberTheory.Supernatural
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.Algebra.Algebra.Subalgebra.Tower
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.RingTheory.SimpleRing.Matrix

/-!
# Locally Matrix Algebras, Steinitz Numbers, and Centralizer Factorizations

Let `F` be a field and `A` be an associative unital `F`-algebra. We say `A` is **locally matrix**
over `F` (`Algebra.IsLocallyMatrix F A`) if every finite subset of `A` is contained in a unital
`F`-subalgebra isomorphic to a full matrix algebra `Matrix (Fin n) (Fin n) F` (`0 < n`).

## Main declarations

* `Algebra.IsLocallyMatrix`, `Algebra.isLocallyMatrix_def`, `Algebra.isLocallyMatrix_iff`,
  `Algebra.isLocallyMatrix_matrix`, `Algebra.isLocallyMatrix_of_algEquiv`,
  `Algebra.isLocallyMatrix_of_nonunital`
* `Matrix.exists_conj_kronecker_one_of_algHom`, `Matrix.rank_algHom_mul_eq`,
  `Matrix.det_algHom_eq_pow`
* `Algebra.matrixDegreeSet`, `Algebra.matrixDegreeSet_def`, `Algebra.mem_matrixDegreeSet`,
  `Algebra.steinitzNumber`, `Algebra.steinitzNumber_def`,
  `Algebra.IsLocallyMatrix.exists_common_matrixSubalgebra`,
  `Algebra.IsLocallyMatrix.matrixDegreeSet_directed`, `Algebra.steinitzNumber_matrix`,
  `Algebra.IsLocallyMatrix.steinitzNumber_subalgebra_le`,
  `Algebra.IsLocallyMatrix.steinitzNumber_subalgebra_dvd`,
  `Algebra.IsLocallyMatrix.isSimpleRing`,
  `Algebra.IsLocallyMatrix.algEquivMatrixCentralizer`,
  `Algebra.IsLocallyMatrix.isLocallyMatrix_centralizer`,
  `Algebra.IsLocallyMatrix.steinitzNumber_centralizer`,
  `Algebra.IsLocallyMatrix.isLocallyMatrix_corner`,
  `Algebra.IsLocallyMatrix.steinitzNumber_corner`

## References

* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix NonUnitalAlgEquiv

/-! ### 1. Locally Matrix Algebras -/

namespace Algebra

section Defs
variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-- An associative unital `F`-algebra `A` is **locally matrix** over `F` if every finite subset of
`A` is contained in a unital `F`-subalgebra `B` isomorphic as an `F`-algebra to
`Matrix (Fin n) (Fin n) F` for some `n > 0`. -/
@[expose] def IsLocallyMatrix : Prop :=
  ∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : Subalgebra F A),
    (S : Set A) ⊆ B ∧ Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F)

/-- Definitional unfolding of `Algebra.IsLocallyMatrix`. -/
theorem isLocallyMatrix_def :
    IsLocallyMatrix F A =
      (∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : Subalgebra F A),
        (S : Set A) ⊆ B ∧ Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F)) := rfl

/-- Unfolding equivalence for `Algebra.IsLocallyMatrix`. -/
@[simp] theorem isLocallyMatrix_iff :
    IsLocallyMatrix F A ↔
      ∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : Subalgebra F A),
        (S : Set A) ⊆ B ∧ Nonempty (B ≃ₐ[F] Matrix (Fin n) (Fin n) F) := Iff.rfl

end Defs

section Basic
variable (F : Type*) [Field F]

/-- Every full matrix algebra `Matrix (Fin n) (Fin n) F` with `0 < n` is locally matrix over `F`. -/
theorem isLocallyMatrix_matrix {n : ℕ} (hn : 0 < n) :
    IsLocallyMatrix F (Matrix (Fin n) (Fin n) F) := fun _ ↦
  ⟨n, hn, ⊤, fun _ _ ↦ trivial, ⟨Subalgebra.topEquiv⟩⟩

/-- Being locally matrix is preserved under `F`-algebra isomorphisms. -/
theorem isLocallyMatrix_of_algEquiv {A C : Type*} [Ring A] [Algebra F A] [Ring C] [Algebra F C]
    (hA : IsLocallyMatrix F A) (e : A ≃ₐ[F] C) : IsLocallyMatrix F C := by
  classical
  intro S
  obtain ⟨n, hn, B, hS, ⟨φ⟩⟩ := hA (S.image e.symm)
  refine ⟨n, hn, B.map e.toAlgHom, fun c hc ↦ ?_,
    ⟨(B.equivMapOfInjective e.toAlgHom e.injective).symm.trans φ⟩⟩
  exact ⟨e.symm c, hS (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc))),
    e.apply_symm_apply c⟩

/-- If every finite subset of an associative unital `F`-algebra `A` is contained in a non-unital
`F`-subalgebra isomorphic to `Matrix (Fin n) (Fin n) F` (`0 < n`), then `A` is locally matrix. -/
theorem isLocallyMatrix_of_nonunital {A : Type*} [Ring A] [Algebra F A]
    (h : ∀ S : Finset A, ∃ (n : ℕ) (_ : 0 < n) (B : NonUnitalSubalgebra F A),
      (S : Set A) ⊆ B ∧ Nonempty (B ≃ₙₐ[F] Matrix (Fin n) (Fin n) F)) :
    IsLocallyMatrix F A := by
  classical
  intro S
  obtain ⟨n, hn, B, hS1, ⟨φ⟩⟩ := h (insert 1 S)
  have h1B : (1 : A) ∈ B := hS1 (by simp)
  let B' : Subalgebra F A := B.toSubalgebra h1B
  let ψ : B' ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    { toFun := fun x ↦ φ ⟨x.val, x.property⟩
      invFun := fun M ↦ ⟨(φ.symm M).val, (φ.symm M).property⟩
      left_inv := fun x ↦ Subtype.ext (congrArg Subtype.val
          (φ.symm_apply_apply ⟨x.val, x.property⟩))
      right_inv := fun M ↦ φ.apply_symm_apply M
      map_mul' := fun x y ↦ φ.map_mul ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      map_add' := fun x y ↦ φ.map_add ⟨x.val, x.property⟩ ⟨y.val, y.property⟩
      map_smul' := fun r x ↦ map_smul φ r ⟨x.val, x.property⟩ }
  exact ⟨n, hn, B', fun x hx ↦ hS1 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx)), ⟨ψ⟩⟩

end Basic

end Algebra

/-! ### 2. Kronecker Conjugation of Unital Matrix Algebra Embeddings -/

namespace Matrix

section KroneckerEmbedding
variable {F : Type*} [Field F]

private theorem finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (g : α → (β →₀ M)) (b : β) : (∑ i ∈ s, g i) b = ∑ i ∈ s, g i b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

private theorem matrix_eq_sum_smul_single {n : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ i : Fin n, ∑ j : Fin n, M i j • Matrix.single i j (1 : F) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext a b; simp [Matrix.single_apply]

private theorem basis_toMatrix_conj_apply {m : ℕ} (b : Module.Basis (Fin m) F (Fin m → F))
    (A : Matrix (Fin m) (Fin m) F) (a c : Fin m) :
    (b.toMatrix (Pi.basisFun F (Fin m)) * A * (Pi.basisFun F (Fin m)).toMatrix b) a c =
      b.repr (A *ᵥ b c) a := by
  let b₀ : Module.Basis (Fin m) F (Fin m → F) := Pi.basisFun F (Fin m)
  have hQ : ∀ l j : Fin m, (b₀.toMatrix b) l j = b j l := fun l j ↦ by
    rw [Module.Basis.toMatrix_apply]; simp [b₀, Pi.basisFun_repr]
  have hAQ : ∀ l : Fin m, (A * b₀.toMatrix b) l c = (A *ᵥ b c) l := fun l ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, hQ]
  rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_congr rfl (fun l _ ↦ by rw [hAQ l])]
  have hexp : A *ᵥ b c = ∑ l : Fin m, (A *ᵥ b c) l • b₀ l := by
    ext t; simp [b₀, Pi.basisFun_apply, Pi.single_apply]
  have hrepr : b.repr (A *ᵥ b c) = ∑ l : Fin m, (A *ᵥ b c) l • b.repr (b₀ l) := by
    conv_lhs => rw [hexp, map_sum]; simp [map_smul]
  rw [hrepr, finsupp_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul, Module.Basis.toMatrix_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private theorem rank_kronecker_one {n k : ℕ} (M : Matrix (Fin n) (Fin n) F) :
    (Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F)).rank = k * M.rank := by
  let K := Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F)
  let φ : (Fin n × Fin k → F) ≃ₗ[F] (Fin k → (Fin n → F)) :=
    { toFun := fun v j i ↦ v (i, j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun w p ↦ w p.2 p.1, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hcomm : ∀ v : Fin n × Fin k → F, φ (K.mulVec v) = fun j ↦ M.mulVec (φ v j) := by
    intro v; ext j i
    simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, K, Matrix.mulVec,
      dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
      (fun l _ hlj ↦ by simp [Ne.symm hlj])]
    simp
  have hrange : Submodule.map φ.toLinearMap (LinearMap.range K.mulVecLin) =
      Submodule.pi Set.univ (fun _ : Fin k ↦ LinearMap.range M.mulVecLin) := by
    ext w; simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_pi, Set.mem_univ,
      forall_true_left, LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨_, ⟨v, rfl⟩, hvw⟩ j ↦ ⟨φ v j, by rw [← hvw]; exact (congrFun (hcomm v) j).symm⟩,
      fun hw ↦ ?_⟩
    choose u hu using hw
    refine ⟨K.mulVecLin (φ.symm u), ⟨φ.symm u, rfl⟩, ?_⟩
    ext j i; exact (congrFun (congrFun (hcomm (φ.symm u)) j) i).trans (congrFun (hu j) i)
  let piEquiv : (Submodule.pi Set.univ (fun _ : Fin k ↦ LinearMap.range M.mulVecLin)) ≃ₗ[F]
      (Fin k → LinearMap.range M.mulVecLin) :=
    { toFun := fun w j ↦ ⟨w.val j, w.property j trivial⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, invFun := fun u ↦ ⟨fun j ↦ (u j).val, fun j _ ↦ (u j).property⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Matrix.finrank_range_mulVecLin, ← LinearEquiv.finrank_map_eq φ, hrange, piEquiv.finrank_eq,
    Module.finrank_pi_fintype]
  simp [Matrix.finrank_range_mulVecLin]

/-- Every unital `F`-algebra homomorphism
`ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F` (`0 < n`, `0 < m`) is
simultaneously conjugate via an invertible matrix `P` to `M ↦ M ⊗ I_k`, where `m = n * k` and
`0 < k`. -/
theorem exists_conj_kronecker_one_of_algHom {n m : ℕ} (hn : 0 < n) (hm_pos : 0 < m)
    (ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F) :
    ∃ (k : ℕ) (_ : 0 < k) (hm : m = n * k) (P : (Matrix (Fin m) (Fin m) F)ˣ),
      ∀ M : Matrix (Fin n) (Fin n) F,
        (P : Matrix (Fin m) (Fin m) F) * ι M * (↑P⁻¹ : Matrix (Fin m) (Fin m) F) =
          Matrix.reindex (finProdFinEquiv.trans (finCongr hm.symm))
            (finProdFinEquiv.trans (finCongr hm.symm))
            (Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F)) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let u : Fin n → Fin n → Matrix (Fin m) (Fin m) F := fun i j ↦ ι (Matrix.single i j 1)
  have hu_mul : ∀ i j l, u i j * u j l = u i l := fun i j l ↦ by
    simp only [u, ← map_mul, Matrix.single_mul_single_same, mul_one]
  have hu_ne : ∀ i j r l, j ≠ r → u i j * u r l = 0 := fun i j r l hjr ↦ by
    dsimp only [u]; rw [← map_mul, Matrix.single_mul_single_of_ne 1 i j r hjr 1, map_zero]
  have hu_sum : ∑ i : Fin n, u i i = 1 := by
    simp only [u, ← map_sum, Matrix.sum_single_one, map_one]
  let V₀ := LinearMap.range (u i₀ i₀).mulVecLin
  let k := Module.finrank F V₀
  let b₀ : Module.Basis (Fin k) F V₀ := Module.finBasis F V₀
  have hp₀_idem : ∀ x : V₀, (u i₀ i₀) *ᵥ (x : Fin m → F) = (x : Fin m → F) := by
    rintro ⟨_, ⟨y, rfl⟩⟩; change (u i₀ i₀) *ᵥ ((u i₀ i₀) *ᵥ y) = (u i₀ i₀) *ᵥ y
    rw [Matrix.mulVec_mulVec, hu_mul]
  let w : Fin n × Fin k → (Fin m → F) := fun p ↦ (u p.1 i₀) *ᵥ (b₀ p.2 : Fin m → F)
  have hli : LinearIndependent F w := by
    rw [Fintype.linearIndependent_iff]; intro c hc i_idx
    have hproj : (u i₀ i_idx.1) *ᵥ (∑ p : Fin n × Fin k, c p • w p) = 0 := by
      rw [hc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hproj
    simp only [Matrix.mulVec_smul, w, Matrix.mulVec_mulVec] at hproj
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem i_idx.1 (Finset.mem_univ i_idx.1)
      (fun i' _ hi' ↦ by simp [hu_ne i₀ i_idx.1 i' i₀ hi'.symm])] at hproj
    simp only [hu_mul, hp₀_idem] at hproj
    have hsub : ∑ j : Fin k, c (i_idx.1, j) • b₀ j = 0 :=
      Subtype.ext (by simpa [Submodule.coe_sum, Submodule.coe_smul] using hproj)
    exact Fintype.linearIndependent_iff.mp b₀.linearIndependent _ hsub i_idx.2
  have hsp : ⊤ ≤ Submodule.span F (Set.range w) := by
    intro x _
    rw [(by rw [← Matrix.sum_mulVec, hu_sum, Matrix.one_mulVec] : x = ∑ i : Fin n, (u i i) *ᵥ x)]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    have hy_mem : (u i₀ i) *ᵥ x ∈ V₀ := ⟨(u i₀ i) *ᵥ x, by
      change (u i₀ i₀) *ᵥ ((u i₀ i) *ᵥ x) = (u i₀ i) *ᵥ x; rw [Matrix.mulVec_mulVec, hu_mul]⟩
    have hy_val : (u i₀ i) *ᵥ x =
        ∑ j : Fin k, b₀.repr ⟨(u i₀ i) *ᵥ x, hy_mem⟩ j • (b₀ j : Fin m → F) := by
      have h1 := congrArg V₀.subtype (b₀.sum_repr ⟨(u i₀ i) *ᵥ x, hy_mem⟩).symm
      rw [map_sum] at h1; simpa only [map_smul, Submodule.coe_subtype] using h1
    have hterm : (u i i) *ᵥ x = ∑ j : Fin k, b₀.repr ⟨(u i₀ i) *ᵥ x, hy_mem⟩ j • w (i, j) := by
      rw [← hu_mul i i₀ i, ← Matrix.mulVec_mulVec]; conv_lhs => rw [hy_val]
      rw [Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun j _ ↦ Matrix.mulVec_smul _ _ _
    rw [hterm]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
  let b : Module.Basis (Fin n × Fin k) F (Fin m → F) := Module.Basis.mk hli hsp
  have hm : m = n * k := by
    have hcard := Module.finrank_eq_card_basis b
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin] at hcard
  have hk : 0 < k := Nat.pos_of_mul_pos_left (hm ▸ hm_pos)
  let e : Fin n × Fin k ≃ Fin m := finProdFinEquiv.trans (finCongr hm.symm)
  let b' : Module.Basis (Fin m) F (Fin m → F) := b.reindex e
  let b₀' : Module.Basis (Fin m) F (Fin m → F) := Pi.basisFun F (Fin m)
  let P : (Matrix (Fin m) (Fin m) F)ˣ :=
    ⟨b'.toMatrix b₀', b₀'.toMatrix b',
      b'.toMatrix_mul_toMatrix_flip b₀', b₀'.toMatrix_mul_toMatrix_flip b'⟩
  refine ⟨k, hk, hm, P, fun M ↦ ?_⟩
  have hact : ∀ p : Fin n × Fin k, (ι M) *ᵥ (b p) = ∑ a : Fin n, M a p.1 • b (a, p.2) := by
    intro p
    have hιM : ι M = ∑ a : Fin n, ∑ c : Fin n, M a c • u a c := by
      conv_lhs => rw [matrix_eq_sum_smul_single M]; simp only [map_sum, map_smul, u]
    rw [hιM, Matrix.sum_mulVec]; simp_rw [Matrix.sum_mulVec]
    rw [Finset.sum_comm, Finset.sum_eq_single_of_mem p.1 (Finset.mem_univ p.1) (fun c _ hcp ↦
      Finset.sum_eq_zero fun a _ ↦ by
        rw [Matrix.smul_mulVec]
        have hz : (u a c) *ᵥ (b p) = 0 := by
          simp only [b, Module.Basis.mk_apply, w]
          rw [Matrix.mulVec_mulVec, hu_ne a c p.1 i₀ hcp, Matrix.zero_mulVec]
        rw [hz, smul_zero])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_mulVec]; congr 1
    simp only [b, Module.Basis.mk_apply, w]; rw [Matrix.mulVec_mulVec, hu_mul]
  ext r s
  change (b'.toMatrix b₀' * ι M * b₀'.toMatrix b') r s =
    Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F) (e.symm r) (e.symm s)
  rw [basis_toMatrix_conj_apply b' (ι M) r s, Module.Basis.reindex_apply b e s, hact (e.symm s),
    map_sum, finsupp_finset_sum_apply]
  simp only [map_smul, smul_apply, smul_eq_mul]
  have hrepr_b' : ∀ a : Fin n, b'.repr (b (a, (e.symm s).2)) r =
      if a = (e.symm r).1 ∧ (e.symm s).2 = (e.symm r).2 then 1 else 0 := by
    intro a
    have hb_eq : b (a, (e.symm s).2) = b' (e (a, (e.symm s).2)) := by simp [b']
    rw [hb_eq, Module.Basis.repr_self, Finsupp.single_apply]
    have heq : r = e (a, (e.symm s).2) ↔ a = (e.symm r).1 ∧ (e.symm s).2 = (e.symm r).2 := by
      rw [eq_comm, e.eq_symm_apply.symm, Prod.ext_iff]
    by_cases h1 : r = e (a, (e.symm s).2)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h1),
        ite_eq_left_of_eq_true _ _ (eq_true (heq.mp h1))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h ↦ h1 (heq.mpr h)))]
  rw [Finset.sum_eq_single_of_mem (e.symm r).1 (Finset.mem_univ _)
    (fun a _ har ↦ by rw [hrepr_b']; simp [har]), hrepr_b', Matrix.kroneckerMap_apply,
    Matrix.one_apply]
  simp only [true_and, mul_ite, mul_one, mul_zero]
  by_cases h1 : (e.symm s).2 = (e.symm r).2
  · simp only [h1, ↓reduceIte]
  · simp only [h1, Ne.symm h1, ↓reduceIte]

/-- Rank scaling for a unital `F`-algebra homomorphism
`ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F` (`0 < n`):
`(ι M).rank * n = M.rank * m`. -/
theorem rank_algHom_mul_eq {n m : ℕ} (hn : 0 < n)
    (ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F)
    (M : Matrix (Fin n) (Fin n) F) : (ι M).rank * n = M.rank * m := by
  by_cases hm0 : m = 0
  · subst hm0; simp [Nat.eq_zero_of_le_zero (Matrix.rank_le_width (ι M))]
  · obtain ⟨k, _, hm, P, hP⟩ :=
      exists_conj_kronecker_one_of_algHom hn (Nat.pos_of_ne_zero hm0) ι
    have hP_unit : IsUnit P.val.det := (Matrix.isUnit_iff_isUnit_det P.val).mp P.isUnit
    have hPinv_unit : IsUnit (↑P⁻¹ : Matrix (Fin m) (Fin m) F).det :=
      (Matrix.isUnit_iff_isUnit_det (↑P⁻¹ : Matrix (Fin m) (Fin m) F)).mp P⁻¹.isUnit
    have hrank : (ι M).rank = k * M.rank := by
      rw [← Matrix.rank_mul_eq_right_of_isUnit_det _ _ hP_unit,
        ← Matrix.rank_mul_eq_left_of_isUnit_det _ _ hPinv_unit, hP M, Matrix.rank_reindex,
        rank_kronecker_one]
    rw [hrank, hm]; ring

/-- Determinant power law for a unital `F`-algebra homomorphism
`ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F` (`0 < n`, `m = n * k`):
`(ι M).det = M.det ^ k`. -/
theorem det_algHom_eq_pow {n m k : ℕ} (hn : 0 < n)
    (ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F)
    (hm : m = n * k) (M : Matrix (Fin n) (Fin n) F) : (ι M).det = M.det ^ k := by
  by_cases hk0 : k = 0
  · subst hk0; simp [hm]
  · obtain ⟨k', _, hm', P, hP⟩ :=
      exists_conj_kronecker_one_of_algHom hn (hm ▸ Nat.mul_pos hn (Nat.pos_of_ne_zero hk0)) ι
    have hk_eq : k' = k := Nat.eq_of_mul_eq_mul_left hn (hm'.symm.trans hm)
    subst hk_eq
    have hdet_P : P.val.det * (↑P⁻¹ : Matrix (Fin m) (Fin m) F).det = 1 := by
      rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
    have hdet_conj :
        ((P : Matrix (Fin m) (Fin m) F) * ι M * (↑P⁻¹ : Matrix (Fin m) (Fin m) F)).det =
          (ι M).det := by
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_P, one_mul]
    rw [← hdet_conj, hP M, Matrix.det_reindex_self, Matrix.det_kronecker, Matrix.det_one,
      one_pow, mul_one, Fintype.card_fin]

end KroneckerEmbedding

end Matrix

/-! ### 3. Matrix Degree Set and Steinitz Number -/

namespace Algebra

section SteinitzDefs
variable (F A : Type*) [Field F] [Ring A] [Algebra F A]

/-- The set of positive integers `d : ℕ+` for which `A` admits a unital `F`-subalgebra
isomorphic to `Matrix (Fin d) (Fin d) F`. -/
@[expose] def matrixDegreeSet : Set ℕ+ :=
  { d : ℕ+ | ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F) }

/-- Definitional unfolding of `Algebra.matrixDegreeSet`. -/
theorem matrixDegreeSet_def :
    matrixDegreeSet F A =
      { d : ℕ+ | ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F) } :=
  rfl

/-- Membership characterization for `Algebra.matrixDegreeSet`. -/
@[simp] theorem mem_matrixDegreeSet {d : ℕ+} :
    d ∈ matrixDegreeSet F A ↔
      ∃ B : Subalgebra F A, Nonempty (B ≃ₐ[F] Matrix (Fin (d : ℕ)) (Fin (d : ℕ)) F) := Iff.rfl

/-- The **Steinitz number** (supernatural degree) of an `F`-algebra `A`, defined as the supremum
in `TauCeti.Supernatural` of `TauCeti.Supernatural.ofNat d` over all
`d ∈ Algebra.matrixDegreeSet F A`. -/
@[expose] noncomputable def steinitzNumber : TauCeti.Supernatural :=
  ⨆ d ∈ matrixDegreeSet F A, TauCeti.Supernatural.ofNat d

/-- Definitional unfolding of `Algebra.steinitzNumber`. -/
theorem steinitzNumber_def :
    steinitzNumber F A = ⨆ d ∈ matrixDegreeSet F A, TauCeti.Supernatural.ofNat d := rfl

end SteinitzDefs

section SteinitzBasic
variable (F : Type*) [Field F]

private theorem subalgebra_le_of_matrix_units {A : Type*} [Ring A] [Algebra F A]
    {n : ℕ} (B₁ B₂ : Subalgebra F A) (e₁ : B₁ ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    (hgen : ∀ i j : Fin n, (e₁.symm (Matrix.single i j 1) : A) ∈ B₂) :
    B₁ ≤ B₂ := by
  intro x hx
  have h2 : B₁.val ⟨x, hx⟩ = B₁.val (e₁.symm (e₁ ⟨x, hx⟩)) :=
    congrArg B₁.val (e₁.symm_apply_apply ⟨x, hx⟩).symm
  rw [Matrix.matrix_eq_sum_smul_single (e₁ ⟨x, hx⟩), map_sum, map_sum] at h2
  have hx_eq : x = ∑ i : Fin n, ∑ j : Fin n,
      (e₁ ⟨x, hx⟩) i j • (e₁.symm (Matrix.single i j 1) : A) := by
    simpa only [map_sum, map_smul, Subalgebra.coe_val] using h2
  rw [hx_eq]
  exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (hgen i j) _

/-- Any two unital matrix subalgebras `B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F` and
`B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F` of a locally matrix `F`-algebra `A` embed into a common
unital matrix subalgebra `B₃ ≃ₐ[F] Matrix (Fin m) (Fin m) F` (`0 < m`). -/
theorem IsLocallyMatrix.exists_common_matrixSubalgebra {A : Type*} [Ring A] [Algebra F A]
    (hA : IsLocallyMatrix F A) {n₁ n₂ : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (B₁ : Subalgebra F A) (e₁ : B₁ ≃ₐ[F] Matrix (Fin n₁) (Fin n₁) F)
    (B₂ : Subalgebra F A) (e₂ : B₂ ≃ₐ[F] Matrix (Fin n₂) (Fin n₂) F) :
    ∃ (m : ℕ) (_ : 0 < m) (B₃ : Subalgebra F A) (e₃ : B₃ ≃ₐ[F] Matrix (Fin m) (Fin m) F)
      (hB₁₃ : B₁ ≤ B₃) (hB₂₃ : B₂ ≤ B₃) (k₁ k₂ : ℕ) (_ : 0 < k₁) (_ : 0 < k₂)
      (ι₁ : Matrix (Fin n₁) (Fin n₁) F →ₐ[F] Matrix (Fin m) (Fin m) F)
      (ι₂ : Matrix (Fin n₂) (Fin n₂) F →ₐ[F] Matrix (Fin m) (Fin m) F),
      m = n₁ * k₁ ∧ m = n₂ * k₂ ∧
      (∀ x (hx : x ∈ B₁), ι₁ (e₁ ⟨x, hx⟩) = e₃ ⟨x, hB₁₃ hx⟩) ∧
      (∀ x (hx : x ∈ B₂), ι₂ (e₂ ⟨x, hx⟩) = e₃ ⟨x, hB₂₃ hx⟩) := by
  classical
  let S₁ : Finset A := Finset.univ.image fun p : Fin n₁ × Fin n₁ ↦
    (e₁.symm (Matrix.single p.1 p.2 1) : A)
  let S₂ : Finset A := Finset.univ.image fun p : Fin n₂ × Fin n₂ ↦
    (e₂.symm (Matrix.single p.1 p.2 1) : A)
  obtain ⟨m, hm, B₃, hS, ⟨e₃⟩⟩ := hA (S₁ ∪ S₂)
  have hB₁₃ : B₁ ≤ B₃ := subalgebra_le_of_matrix_units F B₁ B₃ e₁ fun i j ↦
    hS (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
  have hB₂₃ : B₂ ≤ B₃ := subalgebra_le_of_matrix_units F B₂ B₃ e₂ fun i j ↦
    hS (Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
  let ι₁ : Matrix (Fin n₁) (Fin n₁) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
    e₃.toAlgHom.comp ((Subalgebra.inclusion hB₁₃).comp e₁.symm.toAlgHom)
  let ι₂ : Matrix (Fin n₂) (Fin n₂) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
    e₃.toAlgHom.comp ((Subalgebra.inclusion hB₂₃).comp e₂.symm.toAlgHom)
  obtain ⟨k₁, hk₁, hm₁, _, _⟩ := Matrix.exists_conj_kronecker_one_of_algHom hn₁ hm ι₁
  obtain ⟨k₂, hk₂, hm₂, _, _⟩ := Matrix.exists_conj_kronecker_one_of_algHom hn₂ hm ι₂
  refine ⟨m, hm, B₃, e₃, hB₁₃, hB₂₃, k₁, k₂, hk₁, hk₂, ι₁, ι₂, hm₁, hm₂,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [ι₁, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      e₁.symm_apply_apply]; rfl
  · simp only [ι₂, AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
      e₂.symm_apply_apply]; rfl

/-- The Steinitz number of `Matrix (Fin n) (Fin n) F` (`0 < n`) equals
`TauCeti.Supernatural.ofNat ⟨n, hn⟩`. -/
theorem steinitzNumber_matrix {n : ℕ} (hn : 0 < n) :
    steinitzNumber F (Matrix (Fin n) (Fin n) F) = TauCeti.Supernatural.ofNat ⟨n, hn⟩ := by
  apply le_antisymm
  · refine iSup₂_le fun d ⟨B, ⟨e⟩⟩ ↦ ?_
    obtain ⟨k, hk, hm, _, _⟩ :=
      Matrix.exists_conj_kronecker_one_of_algHom d.pos hn (B.val.comp e.symm.toAlgHom)
    exact TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr ⟨⟨k, hk⟩, Subtype.ext hm⟩
  · exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) ⟨n, hn⟩
      ⟨⊤, ⟨Subalgebra.topEquiv⟩⟩

private theorem steinitzNumber_congr_of_algEquiv {A C : Type*} [Ring A] [Algebra F A]
    [Ring C] [Algebra F C] (e : A ≃ₐ[F] C) :
    steinitzNumber F A = steinitzNumber F C := by
  have hset : matrixDegreeSet F A = matrixDegreeSet F C := by
    ext d; simp only [mem_matrixDegreeSet]
    exact ⟨fun ⟨B, ⟨φ⟩⟩ ↦ ⟨B.map e.toAlgHom,
        ⟨(B.equivMapOfInjective e.toAlgHom e.injective).symm.trans φ⟩⟩,
      fun ⟨B, ⟨φ⟩⟩ ↦ ⟨B.map e.symm.toAlgHom,
        ⟨(B.equivMapOfInjective e.symm.toAlgHom e.symm.injective).symm.trans φ⟩⟩⟩
  rw [steinitzNumber_def, steinitzNumber_def, hset]

private theorem ofNat_mul_iSup_eq {S : Set ℕ+} (hS : S.Nonempty) (n : ℕ+) :
    TauCeti.Supernatural.ofNat n * (⨆ d ∈ S, TauCeti.Supernatural.ofNat d) =
      ⨆ d ∈ S, TauCeti.Supernatural.ofNat (n * d) := by
  ext p
  simp only [TauCeti.Supernatural.mul_apply, TauCeti.Supernatural.iSup_apply,
    TauCeti.Supernatural.ofNat_mul]
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp
    (by simp [TauCeti.Supernatural.ofNat_apply] : TauCeti.Supernatural.ofNat n p ≠ ⊤)
  rw [← hk]
  apply le_antisymm
  · cases hs : (⨆ d ∈ S, TauCeti.Supernatural.ofNat d p) with
    | top =>
        rw [add_top]
        cases hX : (⨆ d ∈ S, (k : ℕ∞) + TauCeti.Supernatural.ofNat d p) with
        | top => exact le_rfl
        | coe m =>
            have hnot_le : ¬ ((⨆ d ∈ S, TauCeti.Supernatural.ofNat d p) ≤ (m : ℕ∞)) := by
              rw [hs]; exact WithTop.not_top_le_coe m
            simp only [iSup_le_iff, not_forall] at hnot_le
            rcases hnot_le with ⟨d, hd, hgt⟩
            have hm1 : ((m + 1 : ℕ) : ℕ∞) ≤ TauCeti.Supernatural.ofNat d p := by
              have hlt : (m : ℕ∞) < TauCeti.Supernatural.ofNat d p := not_le.mp hgt
              cases hdp : TauCeti.Supernatural.ofNat d p with
              | top => exact le_top
              | coe r =>
                  rw [hdp] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
            have hle : ((m + 1 : ℕ) : ℕ∞) ≤
                ⨆ d ∈ S, (k : ℕ∞) + TauCeti.Supernatural.ofNat d p :=
              (le_add_self : ((m + 1 : ℕ) : ℕ∞) ≤ (k : ℕ∞) + ((m + 1 : ℕ) : ℕ∞)).trans
                ((add_le_add le_rfl hm1).trans
                  (le_iSup₂ (f := fun d _ ↦ (k : ℕ∞) + TauCeti.Supernatural.ofNat d p) d hd))
            rw [hX] at hle; exact absurd (Nat.cast_le.mp hle) (Nat.not_succ_le_self m)
    | coe m =>
        by_cases hm0 : m = 0
        · subst hm0; obtain ⟨d₀, hd₀⟩ := hS
          exact (by simp : (k : ℕ∞) + (0 : ℕ) ≤ (k : ℕ∞) + TauCeti.Supernatural.ofNat d₀ p).trans
            (le_iSup₂ (f := fun d _ ↦ (k : ℕ∞) + TauCeti.Supernatural.ofNat d p) d₀ hd₀)
        · have hnot_lt :
              ¬ ((⨆ d ∈ S, TauCeti.Supernatural.ofNat d p) ≤ ((m - 1 : ℕ) : ℕ∞)) := by
            rw [hs]
            exact_mod_cast Nat.not_le_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
          simp only [iSup_le_iff, not_forall] at hnot_lt
          rcases hnot_lt with ⟨d, hd, hgt⟩
          have hm_le : (m : ℕ∞) ≤ TauCeti.Supernatural.ofNat d p := by
            have hlt : ((m - 1 : ℕ) : ℕ∞) < TauCeti.Supernatural.ofNat d p := not_le.mp hgt
            cases hdp : TauCeti.Supernatural.ofNat d p with
            | top => exact le_top
            | coe r =>
                rw [hdp] at hlt; exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hlt; omega)
          exact (add_le_add le_rfl hm_le).trans
            (le_iSup₂ (f := fun d _ ↦ (k : ℕ∞) + TauCeti.Supernatural.ofNat d p) d hd)
  · exact iSup₂_le fun d hd ↦
      add_le_add le_rfl (le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d p) d hd)

end SteinitzBasic

namespace IsLocallyMatrix

section Structural
variable {F A : Type*} [Field F] [Ring A] [Algebra F A]

/-- In a locally matrix algebra over `F`, any two matrix degrees `d₁, d₂ ∈ matrixDegreeSet F A`
have a common multiple `d₃ ∈ Algebra.matrixDegreeSet F A`. -/
theorem matrixDegreeSet_directed (hA : IsLocallyMatrix F A) {d₁ d₂ : ℕ+}
    (hd₁ : d₁ ∈ matrixDegreeSet F A) (hd₂ : d₂ ∈ matrixDegreeSet F A) :
    ∃ d₃ ∈ matrixDegreeSet F A, d₁ ∣ d₃ ∧ d₂ ∣ d₃ := by
  rcases hd₁ with ⟨B₁, ⟨e₁⟩⟩; rcases hd₂ with ⟨B₂, ⟨e₂⟩⟩
  obtain ⟨m, hm, B₃, e₃, _, _, k₁, k₂, hk₁, hk₂, _, _, hm₁, hm₂, _, _⟩ :=
    exists_common_matrixSubalgebra F hA d₁.pos d₂.pos B₁ e₁ B₂ e₂
  exact ⟨⟨m, hm⟩, ⟨B₃, ⟨e₃⟩⟩, ⟨⟨k₁, hk₁⟩, Subtype.ext hm₁⟩, ⟨⟨k₂, hk₂⟩, Subtype.ext hm₂⟩⟩

/-- For any unital `F`-subalgebra `S` of `A`, `steinitzNumber F S ≤ steinitzNumber F A`. -/
theorem steinitzNumber_subalgebra_le (S : Subalgebra F A) :
    steinitzNumber F S ≤ steinitzNumber F A := by
  refine iSup₂_le fun d ⟨B, ⟨e⟩⟩ ↦ le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) d
    ⟨B.map S.val, ⟨(B.equivMapOfInjective S.val Subtype.val_injective).symm.trans e⟩⟩

/-- For any unital `F`-subalgebra `S` of `A`, `steinitzNumber F S ∣ steinitzNumber F A`. -/
theorem steinitzNumber_subalgebra_dvd (S : Subalgebra F A) :
    steinitzNumber F S ∣ steinitzNumber F A :=
  TauCeti.Supernatural.dvd_iff_le.mpr (steinitzNumber_subalgebra_le S)

/-- Every unital locally matrix algebra over a field is a simple ring. -/
theorem isSimpleRing (hA : IsLocallyMatrix F A) : IsSimpleRing A := by
  rw [isSimpleRing_iff_isTwoSided_imp]
  refine ⟨?_, fun I hI ↦ ?_⟩
  · obtain ⟨n, hn, B, _, ⟨e⟩⟩ := hA ∅
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    refine ⟨⟨(e.symm 1 : A), 0, fun h0 ↦ one_ne_zero (α := Matrix (Fin n) (Fin n) F) ?_⟩⟩
    simpa using congrArg e (Subtype.ext h0 : e.symm 1 = 0)
  · by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right; rcases (Submodule.ne_bot_iff I).mp hbot with ⟨x, hxI, hx0⟩
      obtain ⟨n, hn, B, hxB, ⟨e⟩⟩ := hA {x}
      have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
      let J : Ideal B := I.comap B.val.toRingHom
      have hJ_two : J.IsTwoSided := ⟨fun {b₁ b₂} hb₁ ↦ hI.mul_mem_of_left b₂.val hb₁⟩
      have hJ_ne : J ≠ ⊥ := (Submodule.ne_bot_iff J).mpr
        ⟨⟨x, hxB (by simp)⟩, hxI, fun h ↦ hx0 (congrArg Subtype.val h)⟩
      have hB_simple : IsSimpleRing B := IsSimpleRing.of_ringEquiv e.symm.toRingEquiv inferInstance
      have hJ_top : J = ⊤ :=
        ((isSimpleRing_iff_isTwoSided_imp.mp hB_simple).2 J hJ_two).resolve_left hJ_ne
      exact (Ideal.eq_top_iff_one I).mpr ((Submodule.ext_iff.mp hJ_top 1).mpr trivial)

private def cornerAlgEquivCentralizer {n : ℕ} (hn : 0 < n) (B : Subalgebra F A)
    (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    let E : Fin n → Fin n → A := fun i j ↦ (e.symm (Matrix.single i j 1) : A)
    have hE : Ring.IsMatrixUnits E :=
      Matrix.isMatrixUnits_single.map (B.val.toRingHom.comp e.symm.toRingHom)
    (hE.isIdempotentElem_diag ⟨0, hn⟩).Corner ≃ₐ[F] Subalgebra.centralizer F (B : Set A) := by
  intro E hE
  let i₀ : Fin n := ⟨0, hn⟩
  have hE_mem : ∀ i j, E i j ∈ B := fun i j ↦ (e.symm (Matrix.single i j 1)).property
  have hcent : ∀ c : (hE.isIdempotentElem_diag i₀).Corner,
      (∑ i : Fin n, E i i₀ * c.val * E i₀ i) ∈ Subalgebra.centralizer F (B : Set A) := by
    intro c; rw [Subalgebra.mem_centralizer_iff]; intro b hb
    let z : A := ∑ i : Fin n, E i i₀ * c.val * E i₀ i
    let M : Matrix (Fin n) (Fin n) F := e ⟨b, hb⟩
    have h1 : B.val ⟨b, hb⟩ = B.val (e.symm (e ⟨b, hb⟩)) :=
      congrArg B.val (e.symm_apply_apply ⟨b, hb⟩).symm
    rw [Matrix.matrix_eq_sum_smul_single (e ⟨b, hb⟩), map_sum, map_sum] at h1
    have hb_eq : b = ∑ r : Fin n, ∑ s : Fin n, M r s • E r s := by
      simpa only [E, map_sum, map_smul, Subalgebra.coe_val] using h1
    have hcomm_unit : ∀ r s : Fin n, E r s * z = z * E r s := by
      intro r s; dsimp only [z]
      rw [Finset.mul_sum, Finset.sum_mul,
        Finset.sum_eq_single_of_mem s (Finset.mem_univ s)
          (fun i _ his ↦ by simp only [← mul_assoc, hE.mul_of_ne r i₀ his.symm, zero_mul]),
        Finset.sum_eq_single_of_mem r (Finset.mem_univ r)
          (fun i _ hir ↦ by simp only [mul_assoc, hE.mul_of_ne i₀ s hir, mul_zero])]
      simp only [← mul_assoc, hE.mul_same r s i₀]; simp only [mul_assoc, hE.mul_same i₀ r s]
    rw [hb_eq]
    calc
      (∑ r : Fin n, ∑ s : Fin n, M r s • E r s) * z
        = ∑ r : Fin n, ∑ s : Fin n, M r s • (E r s * z) := by
            simp only [Finset.sum_mul, smul_mul_assoc]
      _ = ∑ r : Fin n, ∑ s : Fin n, M r s • (z * E r s) :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦
              congrArg (M r s • ·) (hcomm_unit r s)
      _ = z * ∑ r : Fin n, ∑ s : Fin n, M r s • E r s := by
            simp only [Finset.mul_sum, mul_smul_comm]
  exact
    { toFun := fun c ↦ ⟨∑ i : Fin n, E i i₀ * c.val * E i₀ i, hcent c⟩
      invFun := fun z ↦ hE.cornerEntry i₀ i₀ i₀ z.val
      left_inv := fun c ↦ Subtype.ext (by
        change E i₀ i₀ * (∑ i : Fin n, E i i₀ * c.val * E i₀ i) * E i₀ i₀ = c.val
        rw [Finset.mul_sum, Finset.sum_mul,
          Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀) (fun i _ hii₀ ↦ by
            rw [← mul_assoc, ← mul_assoc, hE.mul_of_ne i₀ i₀ hii₀.symm,
              zero_mul, zero_mul, zero_mul]),
          ← mul_assoc, ← mul_assoc, hE.mul_same,
          (hE.isIdempotentElem_diag i₀).mul_corner_val, mul_assoc, hE.mul_same]
        exact (hE.isIdempotentElem_diag i₀).corner_val_mul c)
      right_inv := fun z ↦ Subtype.ext (by
        change ∑ i : Fin n, E i i₀ * (E i₀ i₀ * z.val * E i₀ i₀) * E i₀ i = z.val
        have hz_comm : ∀ r s, E r s * z.val = z.val * E r s := fun r s ↦
          (Subalgebra.mem_centralizer_iff F).mp z.property (E r s) (hE_mem r s)
        calc
          (∑ i : Fin n, E i i₀ * (E i₀ i₀ * z.val * E i₀ i₀) * E i₀ i)
            = ∑ i : Fin n, (E i i₀ * E i₀ i) * z.val := Finset.sum_congr rfl fun i _ ↦ by
                rw [← mul_assoc, ← mul_assoc, hE.mul_same, mul_assoc, mul_assoc, hE.mul_same,
                  ← hz_comm i₀ i, ← mul_assoc]
          _ = z.val := by simp_rw [hE.mul_same, ← Finset.sum_mul, hE.sum_diag, one_mul])
      map_mul' := fun c d ↦ Subtype.ext (by
        change (∑ i : Fin n, E i i₀ * (c.val * d.val) * E i₀ i) =
          (∑ i : Fin n, E i i₀ * c.val * E i₀ i) * (∑ j : Fin n, E j i₀ * d.val * E i₀ j)
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun j _ hji ↦ by
          simp only [mul_assoc, ← mul_assoc (E i₀ i), hE.mul_of_ne i₀ i₀ hji.symm, zero_mul,
            mul_zero])]
        simp only [mul_assoc, ← mul_assoc (E i₀ i), hE.mul_same i₀ i i₀]
        congr 1; congr 1
        rw [← mul_assoc (E i₀ i₀), (hE.isIdempotentElem_diag i₀).mul_corner_val d])
      map_add' := fun c d ↦ Subtype.ext (by
        change (∑ i : Fin n, E i i₀ * (c.val + d.val) * E i₀ i) =
          (∑ i : Fin n, E i i₀ * c.val * E i₀ i) + (∑ i : Fin n, E i i₀ * d.val * E i₀ i)
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_add, add_mul])
      map_smul' := fun r c ↦ Subtype.ext (by
        change (∑ i : Fin n, E i i₀ * (r • c.val) * E i₀ i) =
          r • (∑ i : Fin n, E i i₀ * c.val * E i₀ i)
        simp_rw [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]) }

/-- Relative matrix factorization: if `B` is a unital `F`-subalgebra of `A` isomorphic to
`Matrix (Fin n) (Fin n) F` (`0 < n`), then `A` is canonically `F`-algebra isomorphic to
`Matrix (Fin n) (Fin n) (Subalgebra.centralizer F (B : Set A))`. -/
def algEquivMatrixCentralizer {n : ℕ} (hn : 0 < n) (B : Subalgebra F A)
    (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    A ≃ₐ[F] Matrix (Fin n) (Fin n) (Subalgebra.centralizer F (B : Set A)) :=
  let E : Fin n → Fin n → A := fun i j ↦ (e.symm (Matrix.single i j 1) : A)
  have hE : Ring.IsMatrixUnits E :=
    Matrix.isMatrixUnits_single.map (B.val.toRingHom.comp e.symm.toRingHom)
  (hE.algEquivMatrixCorner (k := F) ⟨0, hn⟩).trans (cornerAlgEquivCentralizer hn B e).mapMatrix

private def conjMatrixAlgEquiv {m : ℕ} (P : (Matrix (Fin m) (Fin m) F)ˣ) :
    Matrix (Fin m) (Fin m) F ≃ₐ[F] Matrix (Fin m) (Fin m) F where
  toFun X := P.val * X * (↑P⁻¹ : Matrix (Fin m) (Fin m) F)
  invFun Y := (↑P⁻¹ : Matrix (Fin m) (Fin m) F) * Y * P.val
  left_inv _ := by
    simp only [← mul_assoc]; simp only [Units.inv_mul, one_mul, mul_assoc, Units.inv_mul, mul_one]
  right_inv _ := by
    simp only [← mul_assoc]; simp only [Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  map_mul' X Y := by
    calc
      P.val * (X * Y) * (↑P⁻¹ : Matrix (Fin m) (Fin m) F)
        = P.val * X * ((↑P⁻¹ : Matrix (Fin m) (Fin m) F) * P.val) * Y *
            (↑P⁻¹ : Matrix (Fin m) (Fin m) F) := by simp only [Units.inv_mul, mul_one, mul_assoc]
      _ = (P.val * X * (↑P⁻¹ : Matrix (Fin m) (Fin m) F)) *
            (P.val * Y * (↑P⁻¹ : Matrix (Fin m) (Fin m) F)) := by simp only [mul_assoc]
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' r X := by rw [mul_smul_comm, smul_mul_assoc]

private def centralizerKroneckerOneAlgEquiv {n k : ℕ} (hn : 0 < n) :
    Subalgebra.centralizer F
      (Set.range fun M : Matrix (Fin n) (Fin n) F ↦
        Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F)) ≃ₐ[F]
      Matrix (Fin k) (Fin k) F := by
  let i₀ : Fin n := ⟨0, hn⟩
  let K : Matrix (Fin n) (Fin n) F → Matrix (Fin n × Fin k) (Fin n × Fin k) F :=
    fun M ↦ Matrix.kroneckerMap (· * ·) M (1 : Matrix (Fin k) (Fin k) F)
  have hcomm_Y : ∀ Y : Matrix (Fin k) (Fin k) F,
      Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) F) Y ∈
        Subalgebra.centralizer F (Set.range K) := by
    intro Y; rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨M, rfl⟩
    simp only [K, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hX_form : ∀ X ∈ Subalgebra.centralizer F (Set.range K),
      X = Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) F)
        (fun p q ↦ X (i₀, p) (i₀, q)) := by
    intro X hX
    have hcomm : ∀ a b : Fin n, K (Matrix.single a b 1) * X = X * K (Matrix.single a b 1) :=
      fun a b ↦ (Subalgebra.mem_centralizer_iff F).mp hX _ ⟨Matrix.single a b 1, rfl⟩
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    dsimp only [Matrix.kroneckerMap, Matrix.of_apply]; rw [Matrix.one_apply]
    by_cases hij : i₁ = j₁
    · subst hij; simp only [↓reduceIte, one_mul]
      have h0 := congrFun (congrFun (hcomm i₁ i₀) (i₁, i₂)) (i₀, j₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, K, Matrix.kroneckerMap_apply,
        Matrix.single, Matrix.one_apply] at h0
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _) (fun r _ hr ↦ by simp [Ne.symm hr]),
        Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ _) (fun r _ hr ↦ by simp [Ne.symm hr]),
        Finset.sum_eq_single_of_mem i₂ (Finset.mem_univ _) (fun p _ hp ↦ by simp [Ne.symm hp]),
        Finset.sum_eq_single_of_mem j₂ (Finset.mem_univ _) (fun q _ hq ↦ by simp [hq])] at h0
      simpa using h0.symm
    · simp only [hij, ↓reduceIte, zero_mul]
      have h0 := congrFun (congrFun (hcomm i₁ i₁) (i₁, i₂)) (j₁, j₂)
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, K, Matrix.kroneckerMap_apply,
        Matrix.single, Matrix.one_apply] at h0
      rw [Finset.sum_eq_single_of_mem i₁ (Finset.mem_univ _) (fun r _ hr ↦ by simp [Ne.symm hr]),
        Finset.sum_eq_single_of_mem i₂ (Finset.mem_univ _) (fun p _ hp ↦ by simp [Ne.symm hp])]
        at h0
      simpa [hij] using h0
  exact
    { toFun := fun X p q ↦ X.val (i₀, p) (i₀, q),
      invFun := fun Y ↦
        ⟨Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) F) Y, hcomm_Y Y⟩,
      left_inv := fun X ↦ Subtype.ext (hX_form X.val X.property).symm,
      right_inv := fun Y ↦ by ext p q; simp [Matrix.kroneckerMap_apply],
      map_mul' := fun X₁ X₂ ↦ by
        ext p q
        let Y₁ : Matrix (Fin k) (Fin k) F := fun a b ↦ X₁.val (i₀, a) (i₀, b)
        let Y₂ : Matrix (Fin k) (Fin k) F := fun a b ↦ X₂.val (i₀, a) (i₀, b)
        have h12 : (X₁.val * X₂.val) (i₀, p) (i₀, q) =
            (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) F) Y₁ *
              Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin n) (Fin n) F) Y₂) (i₀, p) (i₀, q) := by
          rw [← hX_form X₁.val X₁.property, ← hX_form X₂.val X₂.property]
        rw [Subalgebra.coe_mul, h12]
        simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply]
        rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ i₀)
          (fun r _ hr ↦ by simp [hr, Ne.symm hr])]
        simp only [↓reduceIte, one_mul, Y₁, Y₂]
        rfl
      map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }

/-- If `A` is locally matrix over `F` and `B` is a unital `F`-subalgebra isomorphic to
`Matrix (Fin n) (Fin n) F` (`0 < n`), then `Subalgebra.centralizer F (B : Set A)` is also locally
matrix over `F`. -/
theorem isLocallyMatrix_centralizer (hA : IsLocallyMatrix F A) {n : ℕ} (hn : 0 < n)
    (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    IsLocallyMatrix F (Subalgebra.centralizer F (B : Set A)) := by
  classical
  let C := Subalgebra.centralizer F (B : Set A)
  intro S
  let E : Fin n → Fin n → A := fun i j ↦ (e.symm (Matrix.single i j 1) : A)
  let S_E : Finset A := Finset.univ.image fun p : Fin n × Fin n ↦ E p.1 p.2
  obtain ⟨m, hm, M, hSM, ⟨φ⟩⟩ := hA (S_E ∪ S.image Subtype.val)
  have hBM : B ≤ M := subalgebra_le_of_matrix_units F B M e fun i j ↦
    hSM (Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)))))
  let B_M : Subalgebra F M := B.comap M.val
  have hBM_range : B ≤ M.val.range := fun x hx ↦ ⟨⟨x, hBM hx⟩, rfl⟩
  let e_M : B_M ≃ₐ[F] Matrix (Fin n) (Fin n) F :=
    (B_M.equivMapOfInjective M.val Subtype.val_injective).trans
      ((Subalgebra.equivOfEq _ _ (Subalgebra.map_comap_eq_self hBM_range)).trans e)
  let ι : Matrix (Fin n) (Fin n) F →ₐ[F] Matrix (Fin m) (Fin m) F :=
    φ.toAlgHom.comp (B_M.val.comp e_M.symm.toAlgHom)
  obtain ⟨k, hk, hm_eq, P, hP⟩ := Matrix.exists_conj_kronecker_one_of_algHom hn hm ι
  let reidx : Matrix (Fin n × Fin k) (Fin n × Fin k) F ≃ₐ[F] Matrix (Fin m) (Fin m) F :=
    Matrix.reindexAlgEquiv F F (finProdFinEquiv.trans (finCongr hm_eq.symm))
  let ψ : M ≃ₐ[F] Matrix (Fin n × Fin k) (Fin n × Fin k) F :=
    φ.trans ((conjMatrixAlgEquiv P).trans reidx.symm)
  let C_M : Subalgebra F M := Subalgebra.centralizer F (B_M : Set M)
  have hψ_conj : ∀ X : Matrix (Fin n) (Fin n) F,
      ψ (e_M.symm X : M) = Matrix.kroneckerMap (· * ·) X (1 : Matrix (Fin k) (Fin k) F) := by
    intro X; apply reidx.injective; simp only [ψ, AlgEquiv.trans_apply, reidx.apply_symm_apply]
    exact hP X
  have himg_B : ψ '' (B_M : Set M) =
      Set.range fun X : Matrix (Fin n) (Fin n) F ↦
        Matrix.kroneckerMap (· * ·) X (1 : Matrix (Fin k) (Fin k) F) := by
    ext Y; simp only [Set.mem_image, Set.mem_range]
    refine ⟨?_, fun ⟨X, hX⟩ ↦ ⟨(e_M.symm X : M), (e_M.symm X).property, (hψ_conj X).trans hX⟩⟩
    rintro ⟨x, hx, rfl⟩; refine ⟨e_M ⟨x, hx⟩, ?_⟩
    have hval : x = (e_M.symm (e_M ⟨x, hx⟩) : M) :=
      congrArg Subtype.val (e_M.symm_apply_apply ⟨x, hx⟩).symm
    exact ((congrArg ψ hval).trans (hψ_conj (e_M ⟨x, hx⟩))).symm
  let C_K : Subalgebra F (Matrix (Fin n × Fin k) (Fin n × Fin k) F) :=
    Subalgebra.centralizer F
      (Set.range fun X : Matrix (Fin n) (Fin n) F ↦
        Matrix.kroneckerMap (· * ·) X (1 : Matrix (Fin k) (Fin k) F))
  have hcent_eq : C_M.map ψ.toAlgHom = C_K := by
    ext Y; simp only [Subalgebra.mem_map, C_M, C_K, Subalgebra.mem_centralizer_iff]
    refine ⟨?_, fun hY ↦ ⟨ψ.symm Y, fun b hb ↦ ψ.injective ?_, ψ.apply_symm_apply Y⟩⟩
    · rintro ⟨x, hx, rfl⟩ Z hZ; rw [← himg_B] at hZ; rcases hZ with ⟨b, hb, rfl⟩
      exact (map_mul ψ b x).symm.trans ((congrArg ψ (hx b hb)).trans (map_mul ψ x b))
    · rw [map_mul, map_mul, ψ.apply_symm_apply, hY (ψ b) (himg_B ▸ ⟨b, hb, rfl⟩)]
  let equiv_CM : C_M ≃ₐ[F] Matrix (Fin k) (Fin k) F :=
    (C_M.equivMapOfInjective ψ.toAlgHom ψ.injective).trans
      ((Subalgebra.equivOfEq _ _ hcent_eq).trans (centralizerKroneckerOneAlgEquiv hn))
  let toC : C_M →ₐ[F] C :=
    { toFun := fun x ↦ ⟨(x.val : A), by
        rw [Subalgebra.mem_centralizer_iff]; intro b hb
        exact congrArg Subtype.val
            ((Subalgebra.mem_centralizer_iff F).mp x.property ⟨b, hBM hb⟩ hb)⟩,
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
      map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }
  have htoC_inj : Function.Injective toC := fun x y hxy ↦
    Subtype.ext (Subtype.ext (congrArg (fun z : C ↦ (z : A)) hxy))
  refine ⟨k, hk, (⊤ : Subalgebra F C_M).map toC, fun c hc ↦ ?_,
    ⟨((⊤ : Subalgebra F C_M).equivMapOfInjective toC htoC_inj).symm.trans
      (Subalgebra.topEquiv.trans equiv_CM)⟩⟩
  have hc_val : (c : A) ∈ M := hSM (Finset.mem_coe.mpr (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hc))))
  have hc_CM : (⟨(c : A), hc_val⟩ : M) ∈ C_M := by
    rw [Subalgebra.mem_centralizer_iff]; intro b hb
    exact Subtype.ext ((Subalgebra.mem_centralizer_iff F).mp c.property (b : A) hb)
  exact ⟨⟨⟨(c : A), hc_val⟩, hc_CM⟩, trivial, Subtype.ext rfl⟩

private def matrixMatrixAlgEquiv (n k : ℕ) :
    Matrix (Fin n) (Fin n) (Matrix (Fin k) (Fin k) F) ≃ₐ[F]
      Matrix (Fin (n * k)) (Fin (n * k)) F where
  toFun M := Matrix.reindex finProdFinEquiv finProdFinEquiv
    (Matrix.of fun p q : Fin n × Fin k ↦ M p.1 q.1 p.2 q.2)
  invFun N i j := Matrix.of fun p q : Fin k ↦ N (finProdFinEquiv (i, p)) (finProdFinEquiv (j, q))
  left_inv M := by ext i j p q; simp
  right_inv N := by
    ext r s; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      finProdFinEquiv.apply_symm_apply]
  map_mul' M₁ M₂ := by
    ext r s; simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.mul_apply, Matrix.sum_apply]
    let g : Fin (n * k) → F := fun x ↦
      M₁ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm x).1
        (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm x).2 *
      M₂ (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm s).1
        (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm s).2
    calc ∑ c : Fin n, ∑ j : Fin k,
          M₁ (finProdFinEquiv.symm r).1 c (finProdFinEquiv.symm r).2 j *
            M₂ c (finProdFinEquiv.symm s).1 j (finProdFinEquiv.symm s).2
        = ∑ c : Fin n, ∑ j : Fin k, g (finProdFinEquiv (c, j)) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [g, finProdFinEquiv.symm_apply_apply]
      _ = ∑ p : Fin n × Fin k, g (finProdFinEquiv p) :=
          (Fintype.sum_prod_type (fun p : Fin n × Fin k ↦ g (finProdFinEquiv p))).symm
      _ = ∑ x : Fin (n * k), g x := Equiv.sum_comp finProdFinEquiv g
  map_add' A B := by ext; simp
  map_smul' r A := by ext; simp

private theorem mapMatrix_val_injective {C : Type*} [Ring C] [Algebra F C]
    (D : Subalgebra F C) (r : ℕ) :
    Function.Injective (D.val.mapMatrix (m := Fin r)) := fun X Y hXY ↦ by
  ext i j; exact congrFun (congrFun hXY i) j

private theorem steinitzNumber_matrix_of_isLocallyMatrix {C : Type*} [Ring C] [Algebra F C]
    (hC : IsLocallyMatrix F C) {n : ℕ} (hn : 0 < n) :
    steinitzNumber F (Matrix (Fin n) (Fin n) C) =
      TauCeti.Supernatural.ofNat ⟨n, hn⟩ * steinitzNumber F C := by
  classical
  have hS_ne : (matrixDegreeSet F C).Nonempty := by
    obtain ⟨k, hk, B, _, ⟨e⟩⟩ := hC ∅; exact ⟨⟨k, hk⟩, B, ⟨e⟩⟩
  apply le_antisymm
  · rw [steinitzNumber_def F (Matrix (Fin n) (Fin n) C)]
    refine iSup₂_le fun m ⟨M, ⟨ψ⟩⟩ ↦ ?_
    let S : Finset C := Finset.univ.image fun p : (Fin (m : ℕ) × Fin (m : ℕ)) × (Fin n × Fin n) ↦
      (ψ.symm (Matrix.single p.1.1 p.1.2 1) : Matrix (Fin n) (Fin n) C) p.2.1 p.2.2
    obtain ⟨k, hk, D, hSD, ⟨φ⟩⟩ := hC S
    let inclD : Matrix (Fin n) (Fin n) D →ₐ[F] Matrix (Fin n) (Fin n) C := D.val.mapMatrix
    let M' : Subalgebra F (Matrix (Fin n) (Fin n) D) := M.comap inclD
    have hM_le : M ≤ inclD.range := by
      intro X hxX
      have h1 : M.val ⟨X, hxX⟩ = M.val (ψ.symm (ψ ⟨X, hxX⟩)) :=
        congrArg M.val (ψ.symm_apply_apply ⟨X, hxX⟩).symm
      rw [Matrix.matrix_eq_sum_smul_single (ψ ⟨X, hxX⟩), map_sum, map_sum] at h1
      have hX_exp : X = ∑ a : Fin (m : ℕ), ∑ b : Fin (m : ℕ),
          (ψ ⟨X, hxX⟩) a b • (ψ.symm (Matrix.single a b 1) : Matrix (Fin n) (Fin n) C) := by
        simpa only [map_sum, map_smul, Subalgebra.coe_val] using h1
      rw [hX_exp]
      refine Subalgebra.sum_mem _ fun a _ ↦ Subalgebra.sum_mem _ fun b _ ↦
        Subalgebra.smul_mem _ ?_ _
      refine ⟨Matrix.of fun i j ↦ ⟨(ψ.symm (Matrix.single a b 1) : Matrix (Fin n) (Fin n) C) i j,
        hSD (Finset.mem_coe.mpr (Finset.mem_image_of_mem _
          (Finset.mem_univ ((a, b), (i, j)))))⟩, ?_⟩
      ext i j; rfl
    let eM' : M' ≃ₐ[F] Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F :=
      (M'.equivMapOfInjective inclD (mapMatrix_val_injective D n)).trans
        ((Subalgebra.equivOfEq _ _ (Subalgebra.map_comap_eq_self hM_le)).trans ψ)
    let ι : Matrix (Fin (m : ℕ)) (Fin (m : ℕ)) F →ₐ[F] Matrix (Fin (n * k)) (Fin (n * k)) F :=
      (matrixMatrixAlgEquiv n k).toAlgHom.comp
        (φ.mapMatrix.toAlgHom.comp (M'.val.comp eM'.symm.toAlgHom))
    obtain ⟨r, hr, hnk, _, _⟩ :=
      Matrix.exists_conj_kronecker_one_of_algHom m.pos (Nat.mul_pos hn hk) ι
    have hd_le : TauCeti.Supernatural.ofNat ⟨k, hk⟩ ≤ steinitzNumber F C := by
      rw [steinitzNumber_def]
      exact le_iSup₂ (f := fun d _ ↦ TauCeti.Supernatural.ofNat d) ⟨k, hk⟩ ⟨D, ⟨φ⟩⟩
    have hmul_eq : TauCeti.Supernatural.ofNat ⟨n * k, Nat.mul_pos hn hk⟩ =
        TauCeti.Supernatural.ofNat ⟨n, hn⟩ * TauCeti.Supernatural.ofNat ⟨k, hk⟩ :=
      (congrArg TauCeti.Supernatural.ofNat (Subtype.ext rfl)).trans
        (TauCeti.Supernatural.ofNat_mul (⟨n, hn⟩ : ℕ+) (⟨k, hk⟩ : ℕ+))
    have hmul_le : TauCeti.Supernatural.ofNat ⟨n, hn⟩ * TauCeti.Supernatural.ofNat ⟨k, hk⟩ ≤
        TauCeti.Supernatural.ofNat ⟨n, hn⟩ * steinitzNumber F C := fun p ↦ by
      simp only [TauCeti.Supernatural.mul_apply]; exact add_le_add le_rfl (hd_le p)
    exact (TauCeti.Supernatural.ofNat_le_ofNat_iff.mpr ⟨⟨r, hr⟩, Subtype.ext hnk⟩).trans
      (hmul_eq.trans_le hmul_le)
  · rw [steinitzNumber_def F (Matrix (Fin n) (Fin n) C), steinitzNumber_def F C,
      ofNat_mul_iSup_eq hS_ne ⟨n, hn⟩]
    refine iSup₂_le fun d ⟨D, ⟨φ⟩⟩ ↦ ?_
    let inclD : Matrix (Fin n) (Fin n) D →ₐ[F] Matrix (Fin n) (Fin n) C := D.val.mapMatrix
    let e_prod : inclD.range ≃ₐ[F] Matrix (Fin (n * (d : ℕ))) (Fin (n * (d : ℕ))) F :=
      (AlgEquiv.ofInjective inclD (mapMatrix_val_injective D n)).symm.trans
        (φ.mapMatrix.trans (matrixMatrixAlgEquiv n d))
    let nd : ℕ+ := ⟨n * (d : ℕ), Nat.mul_pos hn d.pos⟩
    exact le_iSup₂ (f := fun m _ ↦ TauCeti.Supernatural.ofNat m) nd ⟨inclD.range, ⟨e_prod⟩⟩

/-- Steinitz degree factorization for centralizers: for a unital `F`-subalgebra `B` isomorphic to
`Matrix (Fin n) (Fin n) F` (`0 < n`),
`ofNat ⟨n, hn⟩ * steinitzNumber F (Subalgebra.centralizer F (B : Set A)) = steinitzNumber F A`. -/
theorem steinitzNumber_centralizer (hA : IsLocallyMatrix F A) {n : ℕ} (hn : 0 < n)
    (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    TauCeti.Supernatural.ofNat ⟨n, hn⟩ *
      steinitzNumber F (Subalgebra.centralizer F (B : Set A)) = steinitzNumber F A := by
  rw [← steinitzNumber_matrix_of_isLocallyMatrix (isLocallyMatrix_centralizer hA hn B e) hn,
    ← steinitzNumber_congr_of_algEquiv F (algEquivMatrixCentralizer hn B e)]

private def cornerIsoMatrixCentralizerOfDiagPrefix {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (hrn : r ≤ n) (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F) :
    let E : Fin n → Fin n → A := fun i j ↦ (e.symm (Matrix.single i j 1) : A)
    let p : A := ∑ i : Fin r, E (Fin.castLE hrn i) (Fin.castLE hrn i)
    have hp : IsIdempotentElem p := by
      have hE : Ring.IsMatrixUnits E :=
        Matrix.isMatrixUnits_single.map (B.val.toRingHom.comp e.symm.toRingHom)
      dsimp only [p]; rw [IsIdempotentElem, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
        (fun j _ hji ↦ hE.mul_of_ne _ _ (fun h ↦ hji (Fin.castLE_injective hrn h).symm))]
      exact hE.mul_same _ _ _
    hp.Corner ≃ₐ[F] Matrix (Fin r) (Fin r) (Subalgebra.centralizer F (B : Set A)) := by
  intro E p hp
  let hE : Ring.IsMatrixUnits E :=
    Matrix.isMatrixUnits_single.map (B.val.toRingHom.comp e.symm.toRingHom)
  let ι : Fin r → Fin n := Fin.castLE hrn
  have hι_inj : Function.Injective ι := Fin.castLE_injective hrn
  have hp_mul_E : ∀ i : Fin r, p * E (ι i) (ι i) = E (ι i) (ι i) := fun i ↦ by
    dsimp only [p]; rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hji ↦ hE.mul_of_ne _ _ (hι_inj.ne hji))]
    exact hE.mul_same _ _ _
  have hE_mul_p : ∀ i : Fin r, E (ι i) (ι i) * p = E (ι i) (ι i) := fun i ↦ by
    dsimp only [p]; rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      (fun j _ hji ↦ hE.mul_of_ne _ _ (hι_inj.ne hji.symm))]
    exact hE.mul_same _ _ _
  have hE_mem_p : ∀ i j : Fin r, E (ι i) (ι j) ∈ Subsemigroup.corner p := fun i j ↦ by
    rw [Subsemigroup.mem_corner_iff hp]
    exact ⟨by rw [← hE.mul_same (ι i) (ι i) (ι j), ← mul_assoc, hp_mul_E],
      by rw [← hE.mul_same (ι i) (ι j) (ι j), mul_assoc, hE_mul_p]⟩
  let E' : Fin r → Fin r → hp.Corner := fun i j ↦ ⟨E (ι i) (ι j), hE_mem_p i j⟩
  have hE' : Ring.IsMatrixUnits E' := by
    rw [Ring.isMatrixUnits_iff]
    refine ⟨fun i j l ↦ Subtype.ext (hE.mul_same _ _ _),
      fun i j m l hjm ↦ Subtype.ext (hE.mul_of_ne _ _ (hι_inj.ne hjm)),
      Subtype.ext ?_⟩
    classical
    change (∑ i ∈ (Finset.univ : Finset (Fin r)), E' i i).val = p
    have hsum : ∀ s : Finset (Fin r), (∑ i ∈ s, E' i i).val = ∑ i ∈ s, E (ι i) (ι i) := by
      intro s; induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]
    exact hsum Finset.univ
  let r₀ : Fin r := ⟨0, hr⟩
  have hι_r₀ : ι r₀ = ⟨0, hn⟩ := rfl
  have hp0 : p * E ⟨0, hn⟩ ⟨0, hn⟩ = E ⟨0, hn⟩ ⟨0, hn⟩ := by simpa [hι_r₀] using hp_mul_E r₀
  have h0p : E ⟨0, hn⟩ ⟨0, hn⟩ * p = E ⟨0, hn⟩ ⟨0, hn⟩ := by simpa [hι_r₀] using hE_mul_p r₀
  let corner0 : (hE'.isIdempotentElem_diag r₀).Corner ≃ₐ[F]
      (hE.isIdempotentElem_diag ⟨0, hn⟩).Corner :=
    { toFun := fun x ↦ ⟨x.val.val, by
        rw [Subsemigroup.mem_corner_iff (hE.isIdempotentElem_diag ⟨0, hn⟩)]
        have hx1 := (Subsemigroup.mem_corner_iff (hE'.isIdempotentElem_diag r₀)).mp x.property
        have h1 := congrArg Subtype.val hx1.1
        have h2 := congrArg Subtype.val hx1.2
        rw [IsIdempotentElem.Corner.val_mul] at h1 h2
        exact ⟨by simpa [E', hι_r₀] using h1, by simpa [E', hι_r₀] using h2⟩⟩
      invFun := fun y ↦
        let y' : hp.Corner := ⟨y.val, by
          rw [Subsemigroup.mem_corner_iff hp]
          have hy1 := (Subsemigroup.mem_corner_iff (hE.isIdempotentElem_diag ⟨0, hn⟩)).mp y.property
          exact ⟨by rw [← hy1.1, ← mul_assoc, hp0], by rw [← hy1.2, mul_assoc, h0p]⟩⟩
        ⟨y', by
          rw [Subsemigroup.mem_corner_iff (hE'.isIdempotentElem_diag r₀)]
          have hy1 := (Subsemigroup.mem_corner_iff (hE.isIdempotentElem_diag ⟨0, hn⟩)).mp y.property
          refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
          · rw [IsIdempotentElem.Corner.val_mul]; exact hy1.1
          · rw [IsIdempotentElem.Corner.val_mul]; exact hy1.2⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  exact (hE'.algEquivMatrixCorner (k := F) r₀).trans
    ((corner0.trans (cornerAlgEquivCentralizer hn B e)).mapMatrix)

private theorem exists_conj_diag_prefix_of_idem {n r : ℕ} {P : Matrix (Fin n) (Fin n) F}
    (hP : IsIdempotentElem P) (hr : P.rank = r) :
    ∃ U : (Matrix (Fin n) (Fin n) F)ˣ,
      U.val * P * (↑U⁻¹ : Matrix (Fin n) (Fin n) F) =
        Matrix.diagonal (fun i : Fin n ↦ if i.val < r then (1 : F) else 0) := by
  classical
  let V₁ := LinearMap.range P.mulVecLin
  let V₂ := LinearMap.ker P.mulVecLin
  have hcompl : IsCompl V₁ V₂ := by
    rw [isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [disjoint_iff, Submodule.eq_bot_iff]; rintro x ⟨⟨y, rfl⟩, hx2⟩
      change P *ᵥ (P *ᵥ y) = 0 at hx2; rwa [Matrix.mulVec_mulVec, hP.eq] at hx2
    · rw [codisjoint_iff, Submodule.eq_top_iff']; intro x
      rw [← add_sub_cancel (P *ᵥ x) x]; refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
      change P *ᵥ (x - P *ᵥ x) = 0; rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hP.eq, sub_self]
  have hr' : Module.finrank F V₁ = r := (Matrix.finrank_range_mulVecLin P).trans hr
  have hdim_sum : r + Module.finrank F V₂ = n := by
    have h := LinearMap.finrank_range_add_finrank_ker P.mulVecLin
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    change Module.finrank F V₁ + Module.finrank F V₂ = n at h
    omega
  have hrn : r ≤ n := by omega
  let b₁ : Module.Basis (Fin r) F V₁ := Module.finBasisOfFinrankEq F V₁ hr'
  let b₂ : Module.Basis (Fin (n - r)) F V₂ := Module.finBasisOfFinrankEq F V₂ (by omega)
  let e_idx : Fin r ⊕ Fin (n - r) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrn))
  let b : Module.Basis (Fin n) F (Fin n → F) :=
    ((b₁.prod b₂).map (Submodule.prodEquivOfIsCompl V₁ V₂ hcompl)).reindex e_idx
  let b₀ : Module.Basis (Fin n) F (Fin n → F) := Pi.basisFun F (Fin n)
  refine ⟨⟨b.toMatrix b₀, b₀.toMatrix b,
    b.toMatrix_mul_toMatrix_flip b₀, b₀.toMatrix_mul_toMatrix_flip b⟩, ?_⟩
  have hact : ∀ i : Fin n, P *ᵥ (b i) = (if i.val < r then (1 : F) else 0) • b i := by
    intro i; cases hs : e_idx.symm i with
    | inl j =>
        have hi_lt : i.val < r := by rw [← e_idx.eq_symm_apply.mp hs.symm]; simp [e_idx]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi_lt h), one_smul]
        have hb : b i = (b₁ j : Fin n → F) := by simp [b, Module.Basis.reindex_apply, hs]
        rw [hb]; rcases (b₁ j).property with ⟨y, hy⟩; rw [← hy]
        change P *ᵥ (P *ᵥ y) = P *ᵥ y; rw [Matrix.mulVec_mulVec, hP.eq]
    | inr j =>
        have hi_nlt : ¬ i.val < r := by rw [← e_idx.eq_symm_apply.mp hs.symm]; simp [e_idx]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_nlt), zero_smul]
        have hb : b i = (b₂ j : Fin n → F) := by simp [b, Module.Basis.reindex_apply, hs]
        rw [hb]; exact (b₂ j).property
  ext a c
  change (b.toMatrix b₀ * P * b₀.toMatrix b) a c =
    Matrix.diagonal (fun i : Fin n ↦ if i.val < r then (1 : F) else 0) a c
  rw [Matrix.basis_toMatrix_conj_apply b P a c, hact c, map_smul, smul_apply,
    Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
  by_cases hac : a = c
  · subst hac; simp
  · simp [hac]

private def cornerAlgEquivOfConj {p q : A} (hp : IsIdempotentElem p) (hq : IsIdempotentElem q)
    (u : Aˣ) (hu : u.val * p * (↑u⁻¹ : A) = q) : hp.Corner ≃ₐ[F] hq.Corner := by
  have hmem : ∀ {p' q' : A} (hp' : IsIdempotentElem p') (hq' : IsIdempotentElem q') (v : Aˣ),
      v.val * p' * (↑v⁻¹ : A) = q' → ∀ x : hp'.Corner,
      v.val * x.val * (↑v⁻¹ : A) ∈ Subsemigroup.corner q' := by
    intro p' q' hp' hq' v hv x; rw [Subsemigroup.mem_corner_iff hq']
    refine ⟨?_, ?_⟩
    · rw [← hv]
      calc v.val * p' * (↑v⁻¹ : A) * (v.val * x.val * (↑v⁻¹ : A))
          = v.val * (p' * ((↑v⁻¹ : A) * v.val) * x.val) * (↑v⁻¹ : A) := by simp only [mul_assoc]
        _ = v.val * (p' * x.val) * (↑v⁻¹ : A) := by simp only [Units.inv_mul, mul_one]
        _ = v.val * x.val * (↑v⁻¹ : A) := by rw [hp'.mul_corner_val]
    · rw [← hv]
      calc v.val * x.val * (↑v⁻¹ : A) * (v.val * p' * (↑v⁻¹ : A))
          = v.val * (x.val * ((↑v⁻¹ : A) * v.val) * p') * (↑v⁻¹ : A) := by simp only [mul_assoc]
        _ = v.val * (x.val * p') * (↑v⁻¹ : A) := by simp only [Units.inv_mul, mul_one]
        _ = v.val * x.val * (↑v⁻¹ : A) := by rw [hp'.corner_val_mul]
  have hu' : (↑u⁻¹ : A) * q * (↑(u⁻¹)⁻¹ : A) = p := by
    rw [inv_inv, ← hu]; simp only [← mul_assoc, Units.inv_mul, one_mul]
    simp only [mul_assoc, Units.inv_mul, mul_one]
  exact
    { toFun := fun x ↦ ⟨u.val * x.val * (↑u⁻¹ : A), hmem hp hq u hu x⟩
      invFun := fun y ↦ ⟨(↑u⁻¹ : A) * y.val * u.val, by simpa using hmem hq hp u⁻¹ hu' y⟩
      left_inv := fun _ ↦ Subtype.ext (by
        simp only [← mul_assoc, Units.inv_mul, one_mul]
        simp only [mul_assoc, Units.inv_mul, mul_one])
      right_inv := fun _ ↦ Subtype.ext (by
        simp only [← mul_assoc, Units.mul_inv, one_mul]
        simp only [mul_assoc, Units.mul_inv, mul_one])
      map_mul' := fun x₁ x₂ ↦ Subtype.ext (by
        change u.val * (x₁ * x₂ : hp.Corner).val * (↑u⁻¹ : A) =
          (u.val * x₁.val * (↑u⁻¹ : A)) * (u.val * x₂.val * (↑u⁻¹ : A))
        rw [IsIdempotentElem.Corner.val_mul]
        calc
          u.val * (x₁.val * x₂.val) * (↑u⁻¹ : A)
            = u.val * x₁.val * ((↑u⁻¹ : A) * u.val) * x₂.val * (↑u⁻¹ : A) := by
                simp only [Units.inv_mul, mul_one, mul_assoc]
          _ = (u.val * x₁.val * (↑u⁻¹ : A)) * (u.val * x₂.val * (↑u⁻¹ : A)) := by
              simp only [mul_assoc])
      map_add' := fun x₁ x₂ ↦ Subtype.ext (by
        change u.val * (x₁ + x₂).val * (↑u⁻¹ : A) =
          (u.val * x₁.val * (↑u⁻¹ : A)) + (u.val * x₂.val * (↑u⁻¹ : A))
        rw [IsIdempotentElem.Corner.val_add, mul_add, add_mul])
      map_smul' := fun r x ↦ Subtype.ext (by
        change u.val * (r • x.val) * (↑u⁻¹ : A) = r • (u.val * x.val * (↑u⁻¹ : A))
        rw [mul_smul_comm, smul_mul_assoc]) }

private noncomputable def cornerAlgEquivMatrixCentralizerOfRank {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {p : A} (hp : IsIdempotentElem p) (hpB : p ∈ B) (hrank : (e ⟨p, hpB⟩).rank = r) :
    hp.Corner ≃ₐ[F] Matrix (Fin r) (Fin r) (Subalgebra.centralizer F (B : Set A)) := by
  have hp_mat : IsIdempotentElem (e ⟨p, hpB⟩) := by
    rw [IsIdempotentElem, ← map_mul]; exact congrArg e (Subtype.ext hp.eq)
  let U := Classical.choose (exists_conj_diag_prefix_of_idem (F := F) hp_mat hrank)
  have hU : U.val * e ⟨p, hpB⟩ * (↑U⁻¹ : Matrix (Fin n) (Fin n) F) =
      Matrix.diagonal (fun i : Fin n ↦ if i.val < r then (1 : F) else 0) :=
    Classical.choose_spec (exists_conj_diag_prefix_of_idem (F := F) hp_mat hrank)
  have hrn : r ≤ n := by rw [← hrank]; exact Matrix.rank_le_width _
  let uB : Bˣ :=
    { val := e.symm U.val, inv := e.symm (↑U⁻¹ : Matrix (Fin n) (Fin n) F),
      val_inv := by rw [← map_mul, Units.mul_inv, map_one],
      inv_val := by rw [← map_mul, Units.inv_mul, map_one] }
  let uA : Aˣ := Units.map B.val.toMonoidHom uB
  let E : Fin n → Fin n → A := fun i j ↦ (e.symm (Matrix.single i j 1) : A)
  let p' : A := ∑ i : Fin r, E (Fin.castLE hrn i) (Fin.castLE hrn i)
  have hdiag_eq :
      Matrix.diagonal (fun i : Fin n ↦ if i.val < r then (1 : F) else 0) =
        ∑ i : Fin r, Matrix.single (Fin.castLE hrn i) (Fin.castLE hrn i) (1 : F) := by
    ext a b; simp only [Matrix.diagonal_apply, Matrix.sum_apply, Matrix.single_apply]
    by_cases hab : a = b
    · subst hab; simp only [↓reduceIte]
      by_cases ha : a.val < r
      · simp only [ha, ↓reduceIte]
        rw [Finset.sum_eq_single_of_mem (⟨a.val, ha⟩ : Fin r) (Finset.mem_univ _) (fun j _ hja ↦ by
          have hne : Fin.castLE hrn j ≠ a :=
            fun h ↦ hja (Fin.ext (congrArg Fin.val h : (Fin.castLE hrn j).val = a.val))
          simp [hne])]
        simp
      · simp only [ha, ↓reduceIte]; refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
        have hne : Fin.castLE hrn j ≠ a := fun h ↦ ha (h ▸ j.isLt)
        simp [hne]
    · simp only [hab, ↓reduceIte]; refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
      split_ifs with h1
      · exact absurd (h1.1.symm.trans h1.2) hab
      · rfl
  have hconj : uA.val * p * (↑uA⁻¹ : A) = p' := by
    have hB_eq : uB.val * ⟨p, hpB⟩ * (↑uB⁻¹ : B) =
        e.symm (Matrix.diagonal (fun i : Fin n ↦ if i.val < r then (1 : F) else 0)) := by
      apply e.injective; rw [map_mul, map_mul, e.apply_symm_apply]
      change U.val * e ⟨p, hpB⟩ * e (e.symm (↑U⁻¹ : Matrix (Fin n) (Fin n) F)) = _
      rw [e.apply_symm_apply, hU, e.apply_symm_apply]
    have hA_eq := congrArg Subtype.val hB_eq
    rw [hdiag_eq, map_sum] at hA_eq; simpa [uA, E, p'] using hA_eq
  let hp' : IsIdempotentElem p' := by
    rw [← hconj, IsIdempotentElem]; simp only [mul_assoc]
    simp only [← mul_assoc, Units.inv_mul, one_mul, hp.eq]
  exact (cornerAlgEquivOfConj hp hp' uA hconj).trans
    (cornerIsoMatrixCentralizerOfDiagPrefix hn hr hrn B e)

/-- Any nonzero idempotent corner `hp.Corner` of a locally matrix `F`-algebra `A` is itself
locally matrix over `F`. -/
theorem isLocallyMatrix_corner (hA : IsLocallyMatrix F A) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {p : A} (hp : IsIdempotentElem p) (hpB : p ∈ B) (hrank : (e ⟨p, hpB⟩).rank = r) :
    IsLocallyMatrix F hp.Corner := by
  let C := Subalgebra.centralizer F (B : Set A)
  have hC : IsLocallyMatrix F C := isLocallyMatrix_centralizer hA hn B e
  have hMatC : IsLocallyMatrix F (Matrix (Fin r) (Fin r) C) := by
    classical
    intro S
    let S_C : Finset C := Finset.univ.image fun q : S × (Fin r × Fin r) ↦
      (q.1.val : Matrix (Fin r) (Fin r) C) q.2.1 q.2.2
    obtain ⟨k, hk, D, hSD, ⟨φ⟩⟩ := hC S_C
    let inclD : Matrix (Fin r) (Fin r) D →ₐ[F] Matrix (Fin r) (Fin r) C := D.val.mapMatrix
    refine ⟨r * k, Nat.mul_pos hr hk, inclD.range, fun X hxX ↦ ?_,
      ⟨(AlgEquiv.ofInjective inclD (mapMatrix_val_injective D r)).symm.trans
        (φ.mapMatrix.trans (matrixMatrixAlgEquiv r k))⟩⟩
    have hxS : X ∈ S := Finset.mem_coe.mp hxX
    refine ⟨Matrix.of fun i j ↦ ⟨X i j, hSD (Finset.mem_coe.mpr
      (Finset.mem_image_of_mem _ (Finset.mem_univ ((⟨X, hxS⟩ : S), (i, j)))))⟩, ?_⟩
    ext i j; rfl
  exact isLocallyMatrix_of_algEquiv F hMatC
    (cornerAlgEquivMatrixCentralizerOfRank hn hr B e hp hpB hrank).symm

/-- Steinitz degree scaling for an idempotent corner: if `p` is an idempotent of rank `r > 0`
inside a matrix subalgebra `B ≃ₐ[F] Matrix (Fin n) (Fin n) F` (`0 < n`), then
`ofNat ⟨n, hn⟩ * steinitzNumber F hp.Corner = ofNat ⟨r, hr⟩ * steinitzNumber F A`. -/
theorem steinitzNumber_corner (hA : IsLocallyMatrix F A) {n r : ℕ} (hn : 0 < n) (hr : 0 < r)
    (B : Subalgebra F A) (e : B ≃ₐ[F] Matrix (Fin n) (Fin n) F)
    {p : A} (hp : IsIdempotentElem p) (hpB : p ∈ B) (hrank : (e ⟨p, hpB⟩).rank = r) :
    TauCeti.Supernatural.ofNat ⟨n, hn⟩ * steinitzNumber F hp.Corner =
      TauCeti.Supernatural.ofNat ⟨r, hr⟩ * steinitzNumber F A := by
  let C := Subalgebra.centralizer F (B : Set A)
  have hC : IsLocallyMatrix F C := isLocallyMatrix_centralizer hA hn B e
  have hcorner_eq : steinitzNumber F hp.Corner =
      TauCeti.Supernatural.ofNat ⟨r, hr⟩ * steinitzNumber F C := by
    rw [steinitzNumber_congr_of_algEquiv F
      (cornerAlgEquivMatrixCentralizerOfRank hn hr B e hp hpB hrank),
      steinitzNumber_matrix_of_isLocallyMatrix hC hr]
  rw [hcorner_eq, ← mul_assoc, mul_comm (TauCeti.Supernatural.ofNat ⟨n, hn⟩), mul_assoc,
    steinitzNumber_centralizer hA hn B e]

end Structural

end IsLocallyMatrix

end Algebra

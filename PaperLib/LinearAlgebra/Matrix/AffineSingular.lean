module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Dieudonné's Theorem on Affine Subspaces of Singular Matrices

This module proves **Dieudonné's theorem** (1948, *Théorème 1*) for nonempty affine subspaces of
singular square matrices over an arbitrary field $F$, without any infinite-field hypothesis.

## Main declarations

* `Matrix.finrank_direction_le_of_forall_det_eq_zero`: **Dieudonné's unconditional dimension
  bound** — for any `n : ℕ` and any field $F$ (including $\mathbb{F}_2$), every nonempty affine
  subspace $K \subseteq M_{n \times n}(F)$ whose elements all satisfy $\det A = 0$ has
  $\dim_F \overrightarrow{K} \le n^2 - n$.
* `Matrix.exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero`: **Dieudonné's classification
  at maximal dimension** — if moreover $(|F|, n) \ne (2, 2)$ and
  $\dim_F \overrightarrow{K} = n^2 - n$, then either all matrices in $K$ share a common nonzero
  right nullvector ($A v = 0$) or all transposes share a common nonzero right nullvector
  ($A^\top v = 0$).
* `Matrix.finrank_direction_le_of_forall_det_eq_zero_fintype` and
  `Matrix.exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero_fintype`: finite-index-type
  forms over `[Fintype ι] [DecidableEq ι]`.
* `Matrix.finrank_le_of_forall_det_eq_zero_of_field` and
  `Matrix.exists_mulVec_eq_zero_or_transpose_of_submodule_det_eq_zero`: linear-subspace
  specializations (valid for every field $F$ and every finite index type $\iota$, including
  $(\mathbb{F}_2, 2)$).
* `Matrix.zero_mem_of_forall_det_eq_zero_of_finrank_eq`: corollary showing that every maximal
  singular affine subspace with $(|F|, n) \ne (2, 2)$ is actually a linear subspace ($0 \in K$).
* `Matrix.exists_zmodTwo_finTwo_affineSubspace_forall_det_eq_zero_no_common_ker`: sharpness witness
  at $(\mathbb{F}_2, 2)$, exhibiting the $2$-dimensional strictly affine subspace
  $\{\bigl(\begin{smallmatrix} a & b \\ 1 + b & 1 + a \end{smallmatrix}\bigr)\}$ of singular
  matrices over $\mathbb{F}_2$ with neither a common left nor a common right nonzero nullvector.

## References

* Alexander Guterman, Andrey Yurkov, *Linear varieties and matroids with applications to the
  Cullis' determinant*, arXiv:2512.21098 (2025) (source licensed under CC BY 4.0).
-/

namespace Matrix

open Module

/-! ### Coordinate projections, block deletion, and linear functionals -/

private def colLinearMap (n : ℕ) (F : Type*) [Field F] (j : Fin n) :
    Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n → F) :=
  ⟨⟨fun M i ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def delRowColLinearMap {m : ℕ} (F : Type*) [Field F] (i j : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F →ₗ[F] Matrix (Fin m) (Fin m) F :=
  ⟨⟨fun M ↦ M.submatrix i.succAbove j.succAbove, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def rowExtractLinearMap {m : ℕ} (F : Type*) [Field F] (j r : Fin (m + 1)) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) F →ₗ[F] (Fin m → F) :=
  ⟨⟨fun M b ↦ M r (j.succAbove b), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private def transposeLinearEquiv' (n : ℕ) (F : Type*) [Field F] :
    Matrix (Fin n) (Fin n) F ≃ₗ[F] Matrix (Fin n) (Fin n) F :=
  ⟨⟨⟨Matrix.transpose, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
    Matrix.transpose, Matrix.transpose_transpose, Matrix.transpose_transpose⟩

private def mulVecRightLinearMap (n : ℕ) (F : Type*) [Field F] (v : Fin n → F) :
    Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n → F) :=
  ⟨⟨fun A ↦ A *ᵥ v, fun A B ↦ add_mulVec A B v⟩, fun c A ↦ smul_mulVec c A v⟩

private def dotProductRightLinearMap (n : ℕ) (F : Type*) [Field F] (w : Fin n → F) :
    (Fin n → F) →ₗ[F] F :=
  ⟨⟨fun x ↦ dotProduct x w, fun x y ↦ add_dotProduct x y w⟩, fun c x ↦ smul_dotProduct c x w⟩

private def vecOfDual {n : ℕ} {F : Type*} [Field F] (α : (Fin n → F) →ₗ[F] F) : Fin n → F :=
  fun i ↦ α (Pi.single i 1)

private lemma dual_apply_eq_dotProduct {n : ℕ} {F : Type*} [Field F]
    (α : (Fin n → F) →ₗ[F] F) (x : Fin n → F) : α x = dotProduct (vecOfDual α) x := by
  have hx : x = ∑ i : Fin n, x i • Pi.single (M := fun _ ↦ F) i 1 := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, vecOfDual, mul_comm]

private lemma vecOfDual_ne_zero {n : ℕ} {F : Type*} [Field F]
    {α : (Fin n → F) →ₗ[F] F} (hα : α ≠ 0) : vecOfDual α ≠ 0 := fun h0 ↦
  hα (LinearMap.ext fun x ↦ by
    rw [LinearMap.zero_apply, dual_apply_eq_dotProduct, h0, zero_dotProduct])

private lemma dotProductRightLinearMap_ne_zero {n : ℕ} {F : Type*} [Field F]
    {w : Fin n → F} (hw : w ≠ 0) : dotProductRightLinearMap n F w ≠ 0 := fun h0 ↦ hw <| by
  ext i
  simpa [dotProductRightLinearMap, dotProduct, Pi.single_apply] using
    congrArg (fun f : (Fin n → F) →ₗ[F] F ↦ f (Pi.single i 1)) h0

private lemma finrank_ker_linearFunctional {n : ℕ} {F : Type*} [Field F]
    {α : (Fin n → F) →ₗ[F] F} (hα : α ≠ 0) : finrank F (LinearMap.ker α) = n - 1 := by
  obtain ⟨u, hu⟩ : ∃ u : Fin n → F, α u ≠ 0 := by
    by_contra h; push Not at h; exact hα (LinearMap.ext h)
  have hrange : LinearMap.range α = ⊤ := eq_top_iff.mpr fun y _ ↦ ⟨(y / α u) • u, by simp [hu]⟩
  have hrk := α.finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrk; omega

private lemma exists_ne_zero_ne_one_of_natCard_ne_two {F : Type*} [Field F]
    (hF : Nat.card F ≠ 2) : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  by_contra h; push Not at h
  have : Finite F := Finite.of_injective (fun x : F ↦ decide (x = 0)) fun x y hxy ↦ by
    by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all
  have hcard : Nat.card F = 2 := by
    let f : F → Fin 2 := fun x ↦ if x = 0 then 0 else 1
    have hf : Function.Bijective f := ⟨fun x y hxy ↦ by
      by_cases hx : x = 0 <;> by_cases hy : y = 0 <;> simp_all [f], fun k ↦ by
      fin_cases k
      · exact ⟨0, by simp [f]⟩
      · exact ⟨1, by simp [f]⟩⟩
    rw [Nat.card_eq_of_bijective f hf, Nat.card_fin]
  exact hF hcard

private lemma det_eq_zero_of_col_eq_single {m : ℕ} {F : Type*} [Field F]
    {i j : Fin (m + 1)} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hcol : ∀ r : Fin (m + 1), A r j = (Pi.single (M := fun _ ↦ F) i 1) r)
    (hdet : A.det = 0) : (delRowColLinearMap F i j A).det = 0 := by
  rw [det_succ_column A j] at hdet
  have hsum : (∑ r : Fin (m + 1),
      (-1 : F) ^ (r + j : ℕ) * A r j * (A.submatrix r.succAbove j.succAbove).det) =
      (-1 : F) ^ (i + j : ℕ) * (delRowColLinearMap F i j A).det := by
    rw [Finset.sum_eq_single i]
    · rw [hcol i, Pi.single_eq_same, mul_one]; rfl
    · intro r _ hri; rw [hcol r, Pi.single_eq_of_ne hri, mul_zero, zero_mul]
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  rw [hsum, mul_eq_zero] at hdet
  exact hdet.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private lemma finrank_map_add_finrank_inf_ker {U V F : Type*} [Field F]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U] [AddCommGroup V] [Module F V]
    (S : Submodule F U) (f : U →ₗ[F] V) :
    finrank F ↥(S.map f) + finrank F ↥(S ⊓ LinearMap.ker f) = finrank F S := by
  let fres : S →ₗ[F] V := f.comp S.subtype
  have hrange : LinearMap.range fres = S.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hker : finrank F (LinearMap.ker fres) = finrank F ↥(S ⊓ LinearMap.ker f) := by
    let e : LinearMap.ker fres ≃ₗ[F] ↥(S ⊓ LinearMap.ker f) :=
      { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩, invFun :=
        fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  have hrk := fres.finrank_range_add_finrank_ker
  rwa [hrange, hker] at hrk

private lemma mem_inf_ker_del_eq_zero_of_ne {m : ℕ} {F : Type*} [Field F]
    {i j r : Fin (m + 1)} {B : Matrix (Fin (m + 1)) (Fin (m + 1)) F}
    (hcol : B ∈ LinearMap.ker (colLinearMap (m + 1) F j))
    (hdel : B ∈ LinearMap.ker (delRowColLinearMap F i j)) (hri : r ≠ i)
    (c : Fin (m + 1)) : B r c = 0 := by
  by_cases hcj : c = j
  · subst hcj; exact congrFun (LinearMap.mem_ker.mp hcol) r
  · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hri
    obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hcj
    rw [← ha, ← hb]
    have h0 : delRowColLinearMap F i j B a b = 0 := by rw [LinearMap.mem_ker.mp hdel]; rfl
    exact h0

private lemma rowExtract_inj_on_inf_ker_del {m : ℕ} {F : Type*} [Field F]
    (i j : Fin (m + 1)) (Vj : Submodule F (Matrix (Fin (m + 1)) (Fin (m + 1)) F))
    (hVj : Vj ≤ LinearMap.ker (colLinearMap (m + 1) F j)) :
    Function.Injective
      ((rowExtractLinearMap F j i).comp
        (Vj ⊓ LinearMap.ker (delRowColLinearMap F i j)).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  rintro ⟨B, hBVj, hBdel⟩ hker; rw [LinearMap.mem_ker] at hker
  apply Subtype.ext; ext r c
  by_cases hri : r = i
  · subst hri
    by_cases hcj : c = j
    · subst hcj; exact congrFun (LinearMap.mem_ker.mp (hVj hBVj)) r
    · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hcj; rw [← hb]; exact congrFun hker b
  · exact mem_inf_ker_del_eq_zero_of_ne (hVj hBVj) hBdel hri c

private lemma exists_col_single_slice_of_surj {m : ℕ} {F : Type*} [Field F]
    {K : AffineSubspace F (Matrix (Fin (m + 1)) (Fin (m + 1)) F)}
    {A₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hA₀ : A₀ ∈ K)
    {j : Fin (m + 1)} (hj_surj : K.direction.map (colLinearMap (m + 1) F j) = ⊤)
    (hdet : ∀ A ∈ K, A.det = 0) (i : Fin (m + 1)) :
    ∃ Aij ∈ K, (∀ r : Fin (m + 1), Aij r j = (Pi.single (M := fun _ ↦ F) i 1) r) ∧
      ∀ M' ∈ AffineSubspace.mk' (delRowColLinearMap F i j Aij)
          ((K.direction ⊓ LinearMap.ker (colLinearMap (m + 1) F j)).map
            (delRowColLinearMap F i j)),
        M'.det = 0 := by
  have hmem : Pi.single (M := fun _ ↦ F) i 1 - colLinearMap (m + 1) F j A₀ ∈
      K.direction.map (colLinearMap (m + 1) F j) := by rw [hj_surj]; trivial
  obtain ⟨B₀, hB₀, hB₀_col⟩ := Submodule.mem_map.mp hmem
  let Aij := B₀ + A₀
  have hAij_mem : Aij ∈ K := AffineSubspace.vadd_mem_of_mem_direction hB₀ hA₀
  have hAij_col : ∀ r : Fin (m + 1), Aij r j = (Pi.single (M := fun _ ↦ F) i 1) r := fun r ↦ by
    have hB := congrFun hB₀_col r
    change B₀ r j = (Pi.single (M := fun _ ↦ F) i 1) r - A₀ r j at hB
    dsimp only [Aij]; rw [Matrix.add_apply, hB, sub_add_cancel]
  refine ⟨Aij, hAij_mem, hAij_col, ?_⟩
  rintro M' ⟨B, hB_mem, hB_eq⟩
  have hB_eq' : M' = delRowColLinearMap F i j Aij + delRowColLinearMap F i j B := by
    rw [vsub_eq_sub, eq_sub_iff_add_eq] at hB_eq; rw [← hB_eq, add_comm]
  have hAB_mem : B + Aij ∈ K := AffineSubspace.vadd_mem_of_mem_direction hB_mem.1 hAij_mem
  have hAB_det : (Aij + B).det = 0 := by rw [add_comm Aij B]; exact hdet _ hAB_mem
  have hcol : ∀ r, (Aij + B) r j = (Pi.single (M := fun _ ↦ F) i 1) r := fun r ↦ by
    have hB_col : B r j = 0 := congrFun (LinearMap.mem_ker.mp hB_mem.2) r
    rw [Matrix.add_apply, hAij_col r, hB_col, add_zero]
  have hM' : delRowColLinearMap F i j (Aij + B) = M' := by rw [map_add, hB_eq']
  exact hM' ▸ det_eq_zero_of_col_eq_single hcol hAB_det

private lemma matrix_eq_sum_smul_single {n : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin n) (Fin n) F) :
    M = ∑ r : Fin n, ∑ s : Fin n, M r s • Matrix.single r s (1 : F) := by
  ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Finset.sum_eq_single a (fun r _ hra ↦ Finset.sum_eq_zero fun c _ ↦ by simp [hra])
      (fun ha ↦ absurd (Finset.mem_univ a) ha),
    Finset.sum_eq_single b (fun c _ hcb ↦ by simp [hcb])
      (fun hb ↦ absurd (Finset.mem_univ b) hb)]
  simp

/-! ### Case A: Hyperplane-constrained column configurations -/

private lemma finrank_span_image_eq_card {n : ℕ} {F : Type*} [Field F]
    {x : Fin n → (Fin n → F)} {S : Finset (Fin n)}
    (hx : LinearIndepOn F x (S : Set (Fin n))) :
    finrank F (Submodule.span F (x '' (S : Set (Fin n)))) = S.card := by
  have himg : x '' (S : Set (Fin n)) = Set.range (fun i : S ↦ x i.val) := by ext v; simp
  rw [himg]; exact (finrank_span_eq_card hx).trans (Fintype.card_coe S)

private lemma linearIndepOn_update_insert {n : ℕ} {F : Type*} [Field F]
    {S : Finset (Fin n)} {j : Fin n} (hj : j ∈ S)
    {x : Fin n → (Fin n → F)} (hx : LinearIndepOn F x ((S.erase j : Finset (Fin n)) : Set (Fin n)))
    {y : Fin n → F}
    (hy : y ∉ Submodule.span F (x '' ((S.erase j : Finset (Fin n)) : Set (Fin n)))) :
    LinearIndepOn F (Function.update x j y) (S : Set (Fin n)) := by
  let x' := Function.update x j y
  have h_eq_on : ∀ k ∈ S.erase j, x' k = x k := fun k hk ↦
    Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
  have himg_eq : x' '' ((S.erase j : Finset (Fin n)) : Set (Fin n)) =
      x '' ((S.erase j : Finset (Fin n)) : Set (Fin n)) := by
    ext v; simp only [Set.mem_image, Finset.mem_coe]
    exact ⟨fun ⟨k, hk, hkv⟩ ↦ ⟨k, hk, h_eq_on k hk ▸ hkv⟩,
      fun ⟨k, hk, hkv⟩ ↦ ⟨k, hk, (h_eq_on k hk).symm ▸ hkv⟩⟩
  have hx'_li : LinearIndepOn F x' ((S.erase j : Finset (Fin n)) : Set (Fin n)) := by
    have heq : (fun k : (S.erase j : Finset (Fin n)) ↦ x' k.val) =
        (fun k : (S.erase j : Finset (Fin n)) ↦ x k.val) := by
      ext k i; exact congrFun (h_eq_on k.val k.property) i
    change LinearIndependent F (fun k : (S.erase j : Finset (Fin n)) ↦ x' k.val); rw [heq]; exact hx
  rw [← Finset.insert_erase hj, Finset.coe_insert]
  refine (linearIndepOn_insert (by simp)).mpr ⟨hx'_li, ?_⟩
  rw [himg_eq]; change Function.update x j y j ∉ _; rw [Function.update_self]; exact hy

private lemma forall_eq_zero_and_ker_eq_of_affine_hyperplanes {n : ℕ} {F : Type*} [Field F]
    (hn : 2 ≤ n) (α : Fin n → ((Fin n → F) →ₗ[F] F)) (hα : ∀ j, α j ≠ 0) (c : Fin n → F)
    (hnot : ¬ ∃ x : Fin n → (Fin n → F), (∀ j, α j (x j) = c j) ∧ LinearIndependent F x) :
    (∀ j, c j = 0) ∧ (∀ j, LinearMap.ker (α j) = LinearMap.ker (α ⟨0, by omega⟩)) := by
  classical
  choose u hu_eq using fun j : Fin n ↦ show ∃ u : Fin n → F, α j u = 1 from by
    obtain ⟨v, hv⟩ : ∃ v, α j v ≠ 0 := by by_contra h; push Not at h; exact hα j (LinearMap.ext h)
    exact ⟨(α j v)⁻¹ • v, by simp [hv]⟩
  let P : Finset (Fin n) → Prop := fun S ↦
    ∃ x : Fin n → (Fin n → F), (∀ j ∈ S, α j (x j) = c j) ∧ LinearIndepOn F x (S : Set (Fin n))
  have hP_empty : P ∅ := ⟨fun _ ↦ 0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  have hnot_univ : ¬ P Finset.univ := fun ⟨x, hx_eq, hx_li⟩ ↦ by
    rw [Finset.coe_univ, linearIndepOn_univ_iff] at hx_li
    exact hnot ⟨x, fun j ↦ hx_eq j (Finset.mem_univ j), hx_li⟩
  let Fbad := Finset.univ.filter fun S : Finset (Fin n) ↦ ¬ P S
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image Fbad Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_univ⟩⟩
  have hS_not : ¬ P S := (Finset.mem_filter.mp hS_mem).2
  have hS_ne : S.Nonempty := by
    by_contra h0; rw [Finset.not_nonempty_iff_eq_empty] at h0; subst h0; exact hS_not hP_empty
  have hc_zero_of_mem : ∀ j ∈ S, S = Finset.univ ∧ c j = 0 := fun j hj ↦ by
    have hlt : (S.erase j).card < S.card := Finset.card_erase_lt_of_mem hj
    obtain ⟨x, hx_eq, hx_li⟩ : P (S.erase j) := by
      by_contra hnot_e
      have hle := hS_min (S.erase j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_e⟩); omega
    let W := Submodule.span F (x '' ((S.erase j : Finset (Fin n)) : Set (Fin n)))
    have hW_dim : finrank F W = S.card - 1 := by
      rw [finrank_span_image_eq_card hx_li, Finset.card_erase_of_mem hj]
    have hsub_W : ∀ y : Fin n → F, α j y = c j → y ∈ W := fun y hy ↦ by
      by_contra hyW; apply hS_not
      refine ⟨Function.update x j y, fun k hk ↦ ?_, linearIndepOn_update_insert hj hx_li hyW⟩
      by_cases hkj : k = j
      · subst hkj; simp [hy]
      · rw [Function.update_of_ne hkj]; exact hx_eq k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
    have hker_le : LinearMap.ker (α j) ≤ W := fun z hz ↦ by
      have hz1 : c j • u j + z ∈ W := hsub_W _ (by
        rw [map_add, map_smul, hu_eq j, smul_eq_mul, mul_one, LinearMap.mem_ker.mp hz, add_zero])
      have hcu : c j • u j ∈ W := hsub_W _ (by simp [hu_eq j])
      simpa only [add_sub_cancel_left] using W.sub_mem hz1 hcu
    have hker_dim := finrank_ker_linearFunctional (hα j)
    have hcard_le : S.card ≤ n := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have hle_dim : n - 1 ≤ S.card - 1 := hW_dim ▸ hker_dim ▸ Submodule.finrank_mono hker_le
    have hcard_eq : S.card = n := by omega
    have hker_eq : LinearMap.ker (α j) = W := Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    have hcu_ker : c j • u j ∈ LinearMap.ker (α j) := hker_eq ▸ hsub_W _ (by simp [hu_eq j])
    rw [LinearMap.mem_ker, map_smul, hu_eq j, smul_eq_mul, mul_one] at hcu_ker
    exact ⟨Finset.eq_univ_of_card S (by simpa using hcard_eq), hcu_ker⟩
  obtain ⟨j₀, hj₀⟩ := hS_ne
  have hc_zero : ∀ j : Fin n, c j = 0 := fun j ↦
    (hc_zero_of_mem j ((hc_zero_of_mem j₀ hj₀).1 ▸ Finset.mem_univ j)).2
  refine ⟨hc_zero, fun b ↦ ?_⟩; by_contra hne
  let i₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨x₀, hx₀_ker, hx₀_not⟩ := not_le_iff_exists_mem_notMem.mp (fun hle ↦ hne
    (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_ker_linearFunctional (hα i₀), finrank_ker_linearFunctional (hα b)])).symm)
  have hb_ne : b ≠ i₀ := fun h ↦ hx₀_not (h ▸ hx₀_ker)
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ hx₀_not (h ▸ Submodule.zero_mem _)
  have hind : ∀ k : ℕ, ∀ T : Finset (Fin n), i₀ ∈ T → b ∉ T → T.card = k + 1 →
      ∃ x : Fin n → (Fin n → F),
        x i₀ = x₀ ∧ (∀ r ∈ T, x r ∈ LinearMap.ker (α r)) ∧ LinearIndepOn F x (T : Set (Fin n)) := by
    intro k; induction k with
    | zero =>
      intro T hiT _ hcard; obtain ⟨r, rfl⟩ := Finset.card_eq_one.mp hcard
      have hr : r = i₀ := (Finset.mem_singleton.mp hiT).symm; subst hr
      exact ⟨fun _ ↦ x₀, rfl, fun s hs ↦ by rw [Finset.mem_singleton.mp hs]; exact hx₀_ker,
        by simp [hx₀_ne]⟩
    | succ k ih =>
      intro T hiT hbT hcard
      obtain ⟨r, hr_mem⟩ : (T.erase i₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hiT]; omega
      have hri₀ : r ≠ i₀ := (Finset.mem_erase.mp hr_mem).1
      have hrT : r ∈ T := (Finset.mem_erase.mp hr_mem).2
      have hcardTe : (T.erase r).card = k + 1 := by rw [Finset.card_erase_of_mem hrT, hcard]; omega
      obtain ⟨x', hx'0, hx'ker, hx'li⟩ := ih (T.erase r)
        (Finset.mem_erase.mpr ⟨hri₀.symm, hiT⟩) (fun h ↦ hbT (Finset.erase_subset _ _ h)) hcardTe
      let W' := Submodule.span F (x' '' ((T.erase r : Finset (Fin n)) : Set (Fin n)))
      have hT_card_le : T.card ≤ n - 1 := by
        simpa [Fintype.card_fin] using Finset.card_le_card (show T ⊆ Finset.univ.erase b from
          fun s hs ↦ Finset.mem_erase.mpr ⟨by rintro rfl; exact hbT hs, Finset.mem_univ s⟩)
      have hW'_lt : finrank F W' < finrank F (LinearMap.ker (α r)) := by
        rw [finrank_span_image_eq_card hx'li, hcardTe, finrank_ker_linearFunctional (hα r)]; omega
      obtain ⟨y, hy_ker, hy_not⟩ := not_le_iff_exists_mem_notMem.mp
        (fun hle ↦ not_lt_of_ge (Submodule.finrank_mono hle) hW'_lt)
      refine ⟨Function.update x' r y, ?_, fun s hs ↦ ?_,
        linearIndepOn_update_insert hrT hx'li hy_not⟩
      · rw [Function.update_of_ne hri₀.symm, hx'0]
      · by_cases hsr : s = r
        · subst hsr; simp [hy_ker]
        · rw [Function.update_of_ne hsr]; exact hx'ker s (Finset.mem_erase.mpr ⟨hsr, hs⟩)
  let Tfull : Finset (Fin n) := Finset.univ.erase b
  have hTfull_card : Tfull.card = (n - 2) + 1 := by
    have : Tfull.card = n - 1 := by simp [Tfull]
    omega
  obtain ⟨x', hx'0, hx'ker, hx'li⟩ := hind (n - 2) Tfull
    (Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_univ _⟩) (Finset.notMem_erase _ _) hTfull_card
  let W := Submodule.span F (x' '' (Tfull : Set (Fin n)))
  have hW_dim : finrank F W = n - 1 := by rw [finrank_span_image_eq_card hx'li, hTfull_card]; omega
  have hnot_le_W : ¬ LinearMap.ker (α b) ≤ W := fun hle ↦ hx₀_not <|
    (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [finrank_ker_linearFunctional (hα b), hW_dim])) ▸
      (hx'0 ▸ Submodule.subset_span ⟨i₀, Finset.mem_erase.mpr ⟨hb_ne.symm, Finset.mem_univ _⟩, rfl⟩)
  obtain ⟨yb, hyb_ker, hyb_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_le_W
  have hx_li : LinearIndependent F (Function.update x' b yb) := by
    rw [← linearIndepOn_univ_iff, ← Finset.coe_univ]
    exact linearIndepOn_update_insert (Finset.mem_univ b) hx'li hyb_not
  apply hnot; refine ⟨Function.update x' b yb, fun j ↦ ?_, hx_li⟩
  rw [hc_zero j]
  by_cases hjb : j = b
  · subst hjb; simp [LinearMap.mem_ker.mp hyb_ker]
  · rw [Function.update_of_ne hjb]
    exact LinearMap.mem_ker.mp (hx'ker j (Finset.mem_erase.mpr ⟨hjb, Finset.mem_univ j⟩))

private lemma caseA_of_forall_col_not_surj {n : ℕ} {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin n) (Fin n) F))
    (hKne : (K : Set (Matrix (Fin n) (Fin n) F)).Nonempty) (hdet : ∀ A ∈ K, A.det = 0)
    (hnosurj : ∀ j : Fin n, K.direction.map (colLinearMap n F j) ≠ ⊤) :
    finrank F K.direction ≤ n ^ 2 - n ∧
      (finrank F K.direction = n ^ 2 - n → ∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ K, Aᵀ *ᵥ v = 0) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0; obtain ⟨A, hA⟩ := hKne
    exact absurd ((det_isEmpty (A := A)).symm.trans (hdet A hA)) one_ne_zero
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  choose α hα_ne hα_le using fun j : Fin n ↦
    (K.direction.map (colLinearMap n F j)).exists_le_ker_of_lt_top
      (lt_top_iff_ne_top.mpr (hnosurj j))
  choose u hu_eq using fun j : Fin n ↦ show ∃ u : Fin n → F, α j u = 1 from by
    obtain ⟨v, hv⟩ : ∃ v, α j v ≠ 0 := by
      by_contra h; push Not at h; exact hα_ne j (LinearMap.ext h)
    exact ⟨(α j v)⁻¹ • v, by simp [hv]⟩
  let Λ : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n → F) :=
    LinearMap.pi fun j ↦ (α j).comp (colLinearMap n F j)
  have hK_le_ker : K.direction ≤ LinearMap.ker Λ := fun B hB ↦ by
    rw [LinearMap.mem_ker]; ext j; exact hα_le j (Submodule.mem_map_of_mem hB)
  have hΛ_surj : LinearMap.range Λ = ⊤ := eq_top_iff.mpr fun y _ ↦
    ⟨Matrix.of fun r s ↦ y s * u s r, by
      ext j; have hcol : colLinearMap n F j (Matrix.of fun r s ↦ y s * u s r) = y j • u j := rfl
      simp [Λ, hcol, hu_eq j]⟩
  have hrk := Λ.finrank_range_add_finrank_ker
  rw [hΛ_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one, ← sq] at hrk
  have hker_dim : finrank F (LinearMap.ker Λ) = n ^ 2 - n := by omega
  refine ⟨(Submodule.finrank_mono hK_le_ker).trans hker_dim.le, fun hdim ↦ ?_⟩
  have hK_eq_ker : K.direction = LinearMap.ker Λ :=
    Submodule.eq_of_le_of_finrank_eq hK_le_ker (hdim.trans hker_dim.symm)
  obtain ⟨A₀, hA₀⟩ := hKne
  let c : Fin n → F := fun j ↦ α j (colLinearMap n F j A₀)
  have hnot : ¬ ∃ x : Fin n → (Fin n → F), (∀ j, α j (x j) = c j) ∧ LinearIndependent F x := by
    rintro ⟨x, hx_eq, hx_li⟩
    let M : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ x j i
    have hM_sub : M - A₀ ∈ LinearMap.ker Λ := by
      rw [LinearMap.mem_ker]; ext j; have hcol : colLinearMap n F j M = x j := rfl
      have hc_eq : c j = α j (colLinearMap n F j A₀) := rfl; simp [Λ, hcol, hx_eq j, hc_eq]
    have hM_mem : M ∈ K := by
      rw [← hK_eq_ker] at hM_sub
      simpa only [vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction hM_sub hA₀
    have hM_col : M.col = x := rfl
    exact (Matrix.nonsingular_iff_det_ne_zero.mp
      (Matrix.Nonsingular.of_linearIndependent_col (hM_col ▸ hx_li))) (hdet M hM_mem)
  by_cases hn1 : n = 1
  · subst hn1
    have hc0 : c 0 = 0 := by
      by_contra hne; apply hnot; refine ⟨fun _ ↦ c 0 • u 0, fun j ↦ ?_, ?_⟩
      · fin_cases j; simp [hu_eq 0]
      · rw [linearIndependent_unique_iff]; intro h0; have h1 := congrArg (α 0) h0
        simp only [map_smul, hu_eq 0, smul_eq_mul, mul_one, map_zero] at h1; exact hne h1
    refine ⟨vecOfDual (α 0), vecOfDual_ne_zero (hα_ne 0), fun A hA ↦ ?_⟩
    have hsub : A - A₀ ∈ LinearMap.ker Λ := hK_eq_ker ▸ AffineSubspace.vsub_mem_direction hA hA₀
    have hΛ0 := congrFun (LinearMap.mem_ker.mp hsub) 0
    simp only [Λ, LinearMap.pi_apply, LinearMap.comp_apply, map_sub, Pi.zero_apply,
      sub_eq_zero] at hΛ0
    ext j; fin_cases j; change dotProduct (Aᵀ 0) (vecOfDual (α 0)) = 0
    rw [dotProduct_comm, ← dual_apply_eq_dotProduct]
    have hcol : Aᵀ 0 = colLinearMap 1 F 0 A := rfl; rw [hcol, hΛ0]; exact hc0
  · obtain ⟨hc0, hker_eq⟩ :=
      forall_eq_zero_and_ker_eq_of_affine_hyperplanes (by omega) α hα_ne c hnot
    let i₀ : Fin n := ⟨0, by omega⟩
    refine ⟨vecOfDual (α i₀), vecOfDual_ne_zero (hα_ne i₀), fun A hA ↦ ?_⟩
    have hsub : A - A₀ ∈ LinearMap.ker Λ := hK_eq_ker ▸ AffineSubspace.vsub_mem_direction hA hA₀
    ext j; have hΛj := congrFun (LinearMap.mem_ker.mp hsub) j
    simp only [Λ, LinearMap.pi_apply, LinearMap.comp_apply, map_sub, Pi.zero_apply,
      sub_eq_zero] at hΛj
    have hmemj : colLinearMap n F j A ∈ LinearMap.ker (α j) := by
      rw [LinearMap.mem_ker, hΛj]; exact hc0 j
    rw [hker_eq j, LinearMap.mem_ker, dual_apply_eq_dotProduct, dotProduct_comm] at hmemj
    exact hmemj

end Matrix

public section

namespace Matrix

open Module

/-! ### Unconditional dimension bound -/

/-- **Dieudonné's theorem (1948, unconditional dimension bound)**: over any field $F$ (including
finite fields such as $\mathbb{F}_2$) and for any $n \in \mathbb{N}$, every nonempty affine
subspace $K \subseteq M_{n \times n}(F)$ consisting exclusively of matrices with determinant $0$
satisfies $\dim_F \overrightarrow{K} \le n^2 - n$. -/
theorem finrank_direction_le_of_forall_det_eq_zero {n : ℕ} {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin n) (Fin n) F))
    (hKne : (K : Set (Matrix (Fin n) (Fin n) F)).Nonempty)
    (hdet : ∀ A ∈ K, A.det = 0) : finrank F K.direction ≤ n ^ 2 - n := by
  induction n with
  | zero =>
    obtain ⟨A, hA⟩ := hKne
    exact absurd ((det_isEmpty (A := A)).symm.trans (hdet A hA)) one_ne_zero
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0; obtain ⟨A₀, hA₀⟩ := hKne
      have hdir_bot : K.direction = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro B hB
        have h1 := hdet _ (AffineSubspace.vadd_mem_of_mem_direction hB hA₀)
        have h0 := hdet _ hA₀
        rw [det_fin_one] at h1 h0; ext i j; fin_cases i; fin_cases j
        have : B 0 0 + A₀ 0 0 = 0 := h1; rwa [h0, add_zero] at this
      rw [hdir_bot, finrank_bot]; omega
    · by_cases hnosurj : ∀ j : Fin (m + 1), K.direction.map (colLinearMap (m + 1) F j) ≠ ⊤
      · exact (caseA_of_forall_col_not_surj K hKne hdet hnosurj).1
      · push Not at hnosurj; obtain ⟨j, hj_surj⟩ := hnosurj
        by_contra hgt; push Not at hgt
        let V := K.direction
        let Vj := V ⊓ LinearMap.ker (colLinearMap (m + 1) F j)
        have hVj_rk : m + 1 + finrank F Vj = finrank F V := by
          have := finrank_map_add_finrank_inf_ker V (colLinearMap (m + 1) F j)
          rwa [hj_surj, finrank_top, Module.finrank_fin_fun] at this
        have hsq_m1 : (m + 1) ^ 2 - (m + 1) = m ^ 2 + m := by
          have h1 : (m + 1) ^ 2 = m ^ 2 + m + (m + 1) := by ring
          omega
        change (m + 1) ^ 2 - (m + 1) < finrank F V at hgt; rw [hsq_m1] at hgt
        have hVj_ge : m ^ 2 ≤ finrank F Vj := by omega
        obtain ⟨A₀, hA₀⟩ := hKne
        have hsingle_in_V : ∀ i : Fin (m + 1), ∀ c : Fin m,
            Matrix.single i (j.succAbove c) (1 : F) ∈ V := fun i c ↦ by
          obtain ⟨Aij, _, _, hK'_det⟩ := exists_col_single_slice_of_surj hA₀ hj_surj hdet i
          let φ := delRowColLinearMap F i j
          let K' := AffineSubspace.mk' (φ Aij) (Vj.map φ)
          have hK'_le : finrank F (Vj.map φ) ≤ m ^ 2 - m := by
            have hb := ih K' (AffineSubspace.mk'_nonempty _ _) hK'_det
            rwa [AffineSubspace.direction_mk'] at hb
          let Wij := Vj ⊓ LinearMap.ker φ
          have hrk_φ : finrank F (Vj.map φ) + finrank F Wij = finrank F Vj :=
            finrank_map_add_finrank_inf_ker Vj φ
          have hle_sq : m ≤ m ^ 2 := by
            have : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0; nlinarith
          have hsub_m : m ^ 2 - m + m = m ^ 2 := Nat.sub_add_cancel hle_sq
          have hWij_ge : m ≤ finrank F Wij := by omega
          let rex := (rowExtractLinearMap F j i).comp Wij.subtype
          have hrex_inj := rowExtract_inj_on_inf_ker_del i j Vj inf_le_right
          have hrex_le : finrank F Wij ≤ m := by
            simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hrex_inj
          have hrex_range : LinearMap.range rex = ⊤ := Submodule.eq_top_of_finrank_eq (by
            rw [LinearMap.finrank_range_of_inj hrex_inj, Module.finrank_fin_fun]
            exact le_antisymm hrex_le hWij_ge)
          obtain ⟨⟨B, hBVj, hBdel⟩, hBc⟩ := show Pi.single (M := fun _ ↦ F) c 1 ∈
            LinearMap.range rex by rw [hrex_range]; trivial
          have hB_eq : B = Matrix.single i (j.succAbove c) (1 : F) := by
            ext r s; by_cases hri : r = i
            · subst hri; by_cases hsj : s = j
              · subst hsj
                have h0 : B r s = 0 := congrFun (LinearMap.mem_ker.mp hBVj.2) r
                rw [h0, Matrix.single_apply]; simp
              · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hsj; subst hb
                have h1 : B r (j.succAbove b) = (Pi.single (M := fun _ ↦ F) c 1) b := congrFun hBc b
                rw [h1, Matrix.single_apply]
                simp [Fin.succAbove_right_injective.eq_iff, Pi.single_apply, eq_comm]
            · rw [mem_inf_ker_del_eq_zero_of_ne hBVj.2 hBdel hri s]; simp [Ne.symm hri]
          exact hB_eq ▸ hBVj.1
        have hsingle_col_j : ∀ i : Fin (m + 1), Matrix.single i j (1 : F) ∈ V := fun i ↦ by
          obtain ⟨Bi, hBi, hBi_col⟩ := Submodule.mem_map.mp (show Pi.single (M := fun _ ↦ F) i 1 ∈
            V.map (colLinearMap (m + 1) F j) by rw [hj_surj]; trivial)
          let rest : Matrix (Fin (m + 1)) (Fin (m + 1)) F :=
            ∑ r : Fin (m + 1), ∑ c : Fin m, (Bi r (j.succAbove c)) •
              Matrix.single r (j.succAbove c) (1 : F)
          have hrest_mem : rest ∈ V :=
            V.sum_mem fun r _ ↦ V.sum_mem fun c _ ↦ V.smul_mem _ (hsingle_in_V r c)
          have heq : Bi - rest = Matrix.single i j (1 : F) := by
            have hBi_exp := matrix_eq_sum_smul_single Bi
            have hsplit : (∑ r : Fin (m + 1), ∑ s : Fin (m + 1),
                  Bi r s • Matrix.single r s (1 : F)) =
                (∑ r : Fin (m + 1), Bi r j • Matrix.single r j (1 : F)) + rest := by
              simp only [rest, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦
                Fin.sum_univ_succAbove (fun s ↦ Bi r s • Matrix.single r s (1 : F)) j
            have hcol_sum : (∑ r : Fin (m + 1), Bi r j • Matrix.single r j (1 : F)) =
                Matrix.single i j (1 : F) := by
              rw [Finset.sum_eq_single i]
              · have h := congrFun hBi_col i
                change Bi i j = (Pi.single (M := fun _ ↦ F) i 1) i at h
                rw [h, Pi.single_eq_same, one_smul]
              · intro r _ hri; have h := congrFun hBi_col r
                change Bi r j = (Pi.single (M := fun _ ↦ F) i 1) r at h
                rw [h, Pi.single_eq_of_ne hri, zero_smul]
              · intro hi'; exact absurd (Finset.mem_univ i) hi'
            rw [← hBi_exp] at hsplit; rw [hsplit, hcol_sum, add_sub_cancel_right]
          exact heq ▸ V.sub_mem hBi hrest_mem
        have hsingle_all : ∀ r s : Fin (m + 1), Matrix.single r s (1 : F) ∈ V := fun r s ↦ by
          by_cases hsj : s = j
          · subst hsj; exact hsingle_col_j r
          · obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq hsj; subst hc; exact hsingle_in_V r c
        have h1_sub : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) - A₀ ∈ V := by
          rw [matrix_eq_sum_smul_single ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) - A₀)]
          exact V.sum_mem fun r _ ↦ V.sum_mem fun s _ ↦ V.smul_mem _ (hsingle_all r s)
        have h1_det := hdet _ (by simpa only [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction h1_sub hA₀)
        rw [det_one] at h1_det; exact one_ne_zero h1_det

/-! ### Classification at maximal dimension -/

private lemma exists_isUnit_mul_mul_eq_e00_fin_two {F : Type*} [Field F]
    {A : Matrix (Fin 2) (Fin 2) F} (hA0 : A ≠ 0) (hAdet : A.det = 0) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) F, IsUnit P ∧ IsUnit Q ∧
      P * A * Q = Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : F) else 0 := by
  obtain ⟨u, hu_ne, hAu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hAdet
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 2, u i₀ ≠ 0 := by by_contra h; push Not at h; exact hu_ne (funext h)
  let u' : Fin 2 → F := Pi.single (1 - i₀) 1
  let Q : Matrix (Fin 2) (Fin 2) F := Matrix.of fun r s ↦ if s = 0 then u' r else u r
  have hQ_det : Q.det ≠ 0 := by rw [det_fin_two]; fin_cases i₀ <;> simp_all [Q, u', Pi.single_apply]
  have hQ_unit : IsUnit Q := (isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ_det)
  let w : Fin 2 → F := A *ᵥ u'
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hAQ : A * Q = 0 := by
      ext r s; fin_cases s
      · simpa [w, mulVec, dotProduct, Matrix.mul_apply, Q] using congrFun hw0 r
      · simpa [mulVec, dotProduct, Matrix.mul_apply, Q] using congrFun hAu r
    obtain ⟨uQ, huQ⟩ := hQ_unit; apply hA0
    calc A = A * (uQ.val * uQ⁻¹.val) := by simp
      _ = (A * Q) * uQ⁻¹.val := by rw [huQ, Matrix.mul_assoc]
      _ = 0 := by rw [hAQ, Matrix.zero_mul]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin 2, w j₀ ≠ 0 := by by_contra h; push Not at h; exact hw_ne (funext h)
  let w' : Fin 2 → F := Pi.single (1 - j₀) 1
  let R : Matrix (Fin 2) (Fin 2) F := Matrix.of fun r s ↦ if s = 0 then w r else w' r
  have hR_det : R.det ≠ 0 := by rw [det_fin_two]; fin_cases j₀ <;> simp_all [R, w', Pi.single_apply]
  have hR_unit : IsUnit R.det := isUnit_iff_ne_zero.mpr hR_det
  let E00 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : F) else 0
  have hAQ : A * Q = R * E00 := by
    ext r s; fin_cases s
    · exact (by simp [Matrix.mul_apply, Q, w, mulVec, dotProduct] : (A * Q) r 0 = w r).trans
        (by simp [Matrix.mul_apply, R, E00] : (R * E00) r 0 = w r).symm
    · exact (by simpa [Matrix.mul_apply, Q, mulVec, dotProduct] using congrFun hAu r :
          (A * Q) r 1 = 0).trans (by simp [Matrix.mul_apply, E00] : (R * E00) r 1 = 0).symm
  refine ⟨R⁻¹, Q,
    ⟨⟨R⁻¹, R, Matrix.nonsing_inv_mul R hR_unit, Matrix.mul_nonsing_inv R hR_unit⟩, rfl⟩,
    hQ_unit, ?_⟩
  rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul R hR_unit, Matrix.one_mul]

private lemma transfer_mulVec_of_isUnit {n : ℕ} {F : Type*} [Field F]
    {P Q : Matrix (Fin n) (Fin n) F} (hP : IsUnit P) (hQ : IsUnit Q)
    {S : Set (Matrix (Fin n) (Fin n) F)}
    (h : (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ S, (P * A * Q) *ᵥ v = 0) ∨
        (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ S, (P * A * Q)ᵀ *ᵥ v = 0)) :
    (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ S, A *ᵥ v = 0) ∨
      (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ S, Aᵀ *ᵥ v = 0) := by
  rcases h with ⟨v, hv_ne, hv_eq⟩ | ⟨v, hv_ne, hv_eq⟩
  · refine Or.inl ⟨Q *ᵥ v, fun h0 ↦
        hv_ne (mulVec_injective_of_isUnit hQ (h0.trans (mulVec_zero Q).symm)), fun A hA ↦ ?_⟩
    have h0 := hv_eq A hA; rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec] at h0
    exact mulVec_injective_of_isUnit hP (h0.trans (mulVec_zero P).symm)
  · refine Or.inr ⟨Pᵀ *ᵥ v, fun h0 ↦
        hv_ne (mulVec_injective_of_isUnit ((Matrix.isUnit_transpose P).mpr hP)
          (h0.trans (mulVec_zero Pᵀ).symm)), fun A hA ↦ ?_⟩
    have h0 := hv_eq A hA; rw [transpose_mul, transpose_mul, ← mulVec_mulVec, ← mulVec_mulVec] at h0
    exact mulVec_injective_of_isUnit ((Matrix.isUnit_transpose Q).mpr hQ)
      (h0.trans (mulVec_zero Qᵀ).symm)

private lemma transfer_mulVec_reindex {ι : Type*} {n : ℕ} {F : Type*} [Field F]
    [Fintype ι] (e : ι ≃ Fin n) {S : Set (Matrix ι ι F)}
    (h : (∃ w : Fin n → F, w ≠ 0 ∧ ∀ A ∈ S, (reindexLinearEquiv F F e e A) *ᵥ w = 0) ∨
        (∃ w : Fin n → F, w ≠ 0 ∧ ∀ A ∈ S, (reindexLinearEquiv F F e e A)ᵀ *ᵥ w = 0)) :
    (∃ v : ι → F, v ≠ 0 ∧ ∀ A ∈ S, A *ᵥ v = 0) ∨
      (∃ v : ι → F, v ≠ 0 ∧ ∀ A ∈ S, Aᵀ *ᵥ v = 0) := by
  classical
  rcases h with ⟨w, hw_ne, hw_mul⟩ | ⟨w, hw_ne, hw_mul⟩
  · exact Or.inl ⟨w ∘ e, fun h0 ↦ hw_ne (funext fun i ↦ by simpa using congrFun h0 (e.symm i)),
      fun A hA ↦ funext fun i ↦ by
        simpa [mulVec, dotProduct, ← Equiv.sum_comp e.symm] using congrFun (hw_mul A hA) (e i)⟩
  · exact Or.inr ⟨w ∘ e, fun h0 ↦ hw_ne (funext fun i ↦ by simpa using congrFun h0 (e.symm i)),
      fun A hA ↦ funext fun i ↦ by
        simpa [mulVec, dotProduct, ← Equiv.sum_comp e.symm] using congrFun (hw_mul A hA) (e i)⟩

private lemma fin_two_e00_det_add_eq_zero {F : Type*} [Field F]
    {B' : Matrix (Fin 2) (Fin 2) F} (hB' : B'.det = 0)
    (hsum : ((Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : F) else 0) + B').det = 0) :
    B' 1 1 = 0 ∧ B' 0 1 * B' 1 0 = 0 := by
  rw [det_fin_two] at hB' hsum; simp only [Matrix.add_apply, Matrix.of_apply] at hsum
  have h1 : (1 + B' 0 0) * B' 1 1 - B' 0 1 * B' 1 0 = 0 := by simpa [Fin.zero_ne_one] using hsum
  have hB'11 : B' 1 1 = 0 := by
    calc B' 1 1 = ((1 + B' 0 0) * B' 1 1 - B' 0 1 * B' 1 0) -
          (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0) := by ring
      _ = 0 := by rw [h1, hB', sub_zero]
  have hB'0110 : B' 0 1 * B' 1 0 = 0 := by
    calc B' 0 1 * B' 1 0 = B' 0 0 * B' 1 1 - (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0) := by ring
      _ = 0 := by rw [hB', hB'11]; ring
  exact ⟨hB'11, hB'0110⟩

private lemma exists_mulVec_eq_zero_or_transpose_fin_two {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin 2) (Fin 2) F))
    (hdet : ∀ A ∈ K, A.det = 0) (hF : Nat.card F ≠ 2) :
    (∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ A ∈ K, A *ᵥ v = 0) ∨
      (∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ A ∈ K, Aᵀ *ᵥ v = 0) := by
  by_cases hall0 : ∀ A ∈ K, A = 0
  · exact Or.inl ⟨![(1 : F), 0], fun h0 ↦ one_ne_zero (congrFun h0 0),
      fun A hA ↦ by rw [hall0 A hA, zero_mulVec]⟩
  · push Not at hall0; obtain ⟨A₁, hA₁_mem, hA₁_ne⟩ := hall0
    obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_isUnit_mul_mul_eq_e00_fin_two hA₁_ne (hdet A₁ hA₁_mem)
    obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one_of_natCard_ne_two hF
    let E00 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : F) else 0
    have hE00 : P * A₁ * Q = E00 := hPAQ
    have hconj : ∀ B ∈ K.direction,
        (P * B * Q) 1 1 = 0 ∧ (P * B * Q) 0 1 * (P * B * Q) 1 0 = 0 := by
      intro B hB; set B' := P * B * Q
      have h1 : (E00 + B').det = 0 := by
        rw [← show P * (B + A₁) * Q = E00 + B' by
          rw [← hE00, Matrix.mul_add, Matrix.add_mul, add_comm B'], det_mul, det_mul,
          hdet (B + A₁) (AffineSubspace.vadd_mem_of_mem_direction hB hA₁_mem)]; simp
      have hc_mem : c • B + A₁ ∈ K :=
        AffineSubspace.vadd_mem_of_mem_direction (K.direction.smul_mem c hB) hA₁_mem
      have hc : (E00 + c • B').det = 0 := by
        rw [← show P * (c • B + A₁) * Q = E00 + c • B' by
          rw [← hE00, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_comm],
          det_mul, det_mul, hdet _ hc_mem]; simp
      rw [det_fin_two] at h1 hc
      have hE1 : (1 + B' 0 0) * B' 1 1 - B' 0 1 * B' 1 0 = 0 := by
        simpa [E00, Fin.zero_ne_one] using h1
      have hEc : (1 + c * B' 0 0) * (c * B' 1 1) - (c * B' 0 1) * (c * B' 1 0) = 0 := by
        simpa [E00, Fin.zero_ne_one] using hc
      have hdetB' : c * (c - 1) * (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0) = 0 := by
        calc c * (c - 1) * (B' 0 0 * B' 1 1 - B' 0 1 * B' 1 0)
            = ((1 + c * B' 0 0) * (c * B' 1 1) - (c * B' 0 1) * (c * B' 1 0)) -
                c * ((1 + B' 0 0) * B' 1 1 - B' 0 1 * B' 1 0) := by ring
          _ = 0 := by rw [hEc, hE1]; ring
      have hdet0 : B'.det = 0 := by
        rw [det_fin_two]
        exact (mul_eq_zero.mp hdetB').resolve_left (mul_ne_zero hc0 (sub_ne_zero.mpr hc1))
      exact fin_two_e00_det_add_eq_zero hdet0
        (by simpa [det_fin_two, E00, Fin.zero_ne_one] using h1)
    have hv_ne : (![(0 : F), 1] : Fin 2 → F) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
    refine transfer_mulVec_of_isUnit hP hQ ?_
    have hPAQ_diff : ∀ A : Matrix (Fin 2) (Fin 2) F,
        P * A * Q = E00 + P * (A - A₁) * Q := fun A ↦ by
      rw [← hE00, ← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel]
    by_cases h01 : ∀ B ∈ K.direction, (P * B * Q) 0 1 = 0
    · refine Or.inl ⟨![(0 : F), 1], hv_ne, fun A hA ↦ ?_⟩
      have hB : A - A₁ ∈ K.direction := AffineSubspace.vsub_mem_direction hA hA₁_mem
      ext i; rw [hPAQ_diff A]
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, E00, h01 _ hB, (hconj _ hB).1]
    · push Not at h01; obtain ⟨B₁, hB₁, hB₁_01⟩ := h01
      refine Or.inr ⟨![(0 : F), 1], hv_ne, fun A hA ↦ ?_⟩
      have hB : A - A₁ ∈ K.direction := AffineSubspace.vsub_mem_direction hA hA₁_mem
      have hsum := (hconj (B₁ + (A - A₁)) (K.direction.add_mem hB₁ hB)).2
      have hB₁_10 : (P * B₁ * Q) 1 0 = 0 := (mul_eq_zero.mp (hconj B₁ hB₁).2).resolve_left hB₁_01
      have hB_10 : (P * (A - A₁) * Q) 1 0 = 0 := by
        have hmul : P * (B₁ + (A - A₁)) * Q = P * B₁ * Q + P * (A - A₁) * Q := by
          rw [Matrix.mul_add, Matrix.add_mul]
        rw [hmul, Matrix.add_apply, Matrix.add_apply] at hsum
        have hprod : (P * B₁ * Q) 0 1 * (P * (A - A₁) * Q) 1 0 = 0 := by
          have h10 := hB₁_10; have h01' := (hconj _ hB).2
          calc (P * B₁ * Q) 0 1 * (P * (A - A₁) * Q) 1 0
              = ((P * B₁ * Q) 0 1 + (P * (A - A₁) * Q) 0 1) *
                  ((P * B₁ * Q) 1 0 + (P * (A - A₁) * Q) 1 0) -
                (P * B₁ * Q) 0 1 * (P * B₁ * Q) 1 0 -
                (P * (A - A₁) * Q) 0 1 * (P * (A - A₁) * Q) 1 0 -
                (P * (A - A₁) * Q) 0 1 * (P * B₁ * Q) 1 0 := by ring
            _ = 0 := by rw [hsum, h10, h01']; ring
        exact (mul_eq_zero.mp hprod).resolve_left hB₁_01
      ext i; rw [hPAQ_diff A]
      fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, E00, hB_10, (hconj _ hB).1]

private lemma exists_equiv_fin_two_sum {m : ℕ} (j k : Fin (m + 3)) (hkj : k ≠ j) :
    ∃ e : Fin 2 ⊕ Fin (m + 1) ≃ Fin (m + 3), e (Sum.inl 0) = j ∧ e (Sum.inl 1) = k := by
  classical
  let s : Finset (Fin (m + 3)) := (Finset.univ.erase j).erase k
  have hs_card : s.card = m + 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  let eRest : s ≃ Fin (m + 1) :=
    (Fintype.equivFin s).trans (finCongr (by rw [Fintype.card_coe, hs_card]))
  refine ⟨{ toFun := Sum.elim ![j, k] (fun t ↦ (eRest.symm t).val)
            invFun := fun c ↦ if hcj : c = j then Sum.inl 0 else if hck : c = k then Sum.inl 1
              else Sum.inr (eRest ⟨c, Finset.mem_erase.mpr
                ⟨hck, Finset.mem_erase.mpr ⟨hcj, Finset.mem_univ c⟩⟩⟩)
            left_inv := fun x ↦ by
              rcases x with a | t
              · fin_cases a <;> simp [hkj]
              · have h := (eRest.symm t).property
                simp only [s, Finset.mem_erase] at h
                simp [h.1, h.2.1]
            right_inv := fun c ↦ by
              by_cases hcj : c = j
              · simp [hcj]
              · by_cases hck : c = k <;> simp [hcj, hck, hkj] }, rfl, rfl⟩

private lemma exists_mulVec_eq_zero_of_col_affine_dep {m : ℕ} {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin (m + 3)) (Fin (m + 3)) F))
    (j : Fin (m + 3)) (hj_surj : K.direction.map (colLinearMap (m + 3) F j) = ⊤)
    (hdet : ∀ A ∈ K, A.det = 0)
    (v₀ : Fin (m + 3) → F) (hv₀_ne : v₀ ≠ 0) (hv₀_j : v₀ j = 0)
    (hVj_mem_iff : ∀ B : Matrix (Fin (m + 3)) (Fin (m + 3)) F,
      B ∈ K.direction ⊓ LinearMap.ker (colLinearMap (m + 3) F j) ↔
        (∀ r : Fin (m + 3), B r j = 0) ∧ B *ᵥ v₀ = 0)
    (hcol_single_mulVec : ∀ i : Fin (m + 3), ∀ A ∈ K,
      (∀ r, A r j = (Pi.single (M := fun _ ↦ F) i 1) r) → ∀ r ≠ i, (A *ᵥ v₀) r = 0)
    (A₀ : Matrix (Fin (m + 3)) (Fin (m + 3)) F) (hA₀ : A₀ ∈ K) :
    ∃ v : Fin (m + 3) → F, v ≠ 0 ∧ ∀ A ∈ K, A *ᵥ v = 0 := by
  classical
  let V := K.direction
  let Vj := V ⊓ LinearMap.ker (colLinearMap (m + 3) F j)
  obtain ⟨A_base, hA_base_mem, hA_base_col⟩ : ∃ Bbase ∈ K, ∀ r, Bbase r j = 0 := by
    obtain ⟨B, hB, hB_col⟩ := Submodule.mem_map.mp (show -colLinearMap (m + 3) F j A₀ ∈
      V.map (colLinearMap (m + 3) F j) by rw [hj_surj]; trivial)
    refine ⟨B + A₀, AffineSubspace.vadd_mem_of_mem_direction hB hA₀, fun r ↦ ?_⟩
    have h := congrFun hB_col r; change B r j = -(A₀ r j) at h
    rw [Matrix.add_apply, h, neg_add_cancel]
  choose Br hBr_mem hBr_col using fun r : Fin (m + 3) ↦
    Submodule.mem_map.mp (hj_surj.symm ▸ Submodule.mem_top :
      Pi.single (M := fun _ ↦ F) r 1 ∈ V.map (colLinearMap (m + 3) F j))
  let S : (Fin (m + 3) → F) →ₗ[F] Matrix (Fin (m + 3)) (Fin (m + 3)) F :=
    { toFun := fun u ↦ ∑ r : Fin (m + 3), u r • Br r
      map_add' := fun u v ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by simp [Finset.smul_sum, mul_smul] }
  have hS_mem : ∀ u, S u ∈ V := fun u ↦ by
    change (∑ r : Fin (m + 3), u r • Br r) ∈ V
    exact V.sum_mem fun r _ ↦ V.smul_mem (u r) (hBr_mem r)
  have hS_col : ∀ u r, S u r j = u r := fun u r ↦ by
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · have h := congrFun (hBr_col r) r
      change Br r r j = (Pi.single (M := fun _ ↦ F) r 1) r at h
      rw [h, Pi.single_eq_same, mul_one]
    · intro s _ hsr
      have h := congrFun (hBr_col s) r
      change Br s r j = (Pi.single (M := fun _ ↦ F) s 1) r at h
      rw [h, Pi.single_eq_of_ne hsr.symm, mul_zero]
    · intro hr'; exact absurd (Finset.mem_univ r) hr'
  let d : Fin (m + 3) → F := A_base *ᵥ v₀
  let C : (Fin (m + 3) → F) →ₗ[F] (Fin (m + 3) → F) :=
    { toFun := fun u ↦ (S u) *ᵥ v₀, map_add' := fun u v ↦ by rw [map_add, add_mulVec],
      map_smul' := fun c u ↦ by rw [map_smul]; exact smul_mulVec c (S u) v₀ }
  let T : (Fin (m + 3) → F) → (Fin (m + 3) → F) := fun u ↦ d + C u
  have hT_eq : ∀ A ∈ K, A *ᵥ v₀ = T (colLinearMap (m + 3) F j A) := fun A hA ↦ by
    let u := colLinearMap (m + 3) F j A
    have hdiff : A - (A_base + S u) ∈ Vj := ⟨by
      rw [show A - (A_base + S u) = (A - A_base) - S u by abel]
      exact V.sub_mem (AffineSubspace.vsub_mem_direction hA hA_base_mem) (hS_mem u),
      by
        change colLinearMap (m + 3) F j (A - (A_base + S u)) = 0
        ext r; change A r j - (A_base r j + S u r j) = 0
        rw [hA_base_col r, hS_col u r, zero_add]; exact sub_self (A r j)⟩
    have hmul0 := ((hVj_mem_iff _).mp hdiff).2
    rw [sub_mulVec, add_mulVec, sub_eq_zero] at hmul0; exact hmul0
  choose lam hlam using fun i : Fin (m + 3) ↦
    show ∃ lam : F, T (Pi.single (M := fun _ ↦ F) i 1) = lam • Pi.single i 1 from by
    let A := A_base + S (Pi.single (M := fun _ ↦ F) i 1)
    have hA_mem : A ∈ K := by
      dsimp only [A]; rw [add_comm A_base]
      exact AffineSubspace.vadd_mem_of_mem_direction (hS_mem _) hA_base_mem
    have hA_col : ∀ r, A r j = (Pi.single (M := fun _ ↦ F) i 1) r := fun r ↦ by
      simp [A, hA_base_col r, hS_col]
    have hT_i : T (Pi.single (M := fun _ ↦ F) i 1) = A *ᵥ v₀ := by
      have : colLinearMap (m + 3) F j A = Pi.single (M := fun _ ↦ F) i 1 := by ext r; exact hA_col r
      rw [hT_eq A hA_mem, this]
    refine ⟨T (Pi.single (M := fun _ ↦ F) i 1) i, ?_⟩
    ext r; by_cases hri : r = i
    · subst hri; simp
    · rw [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hri, mul_zero, hT_i]
      exact hcol_single_mulVec i A hA_mem hA_col r hri
  obtain ⟨k, hkv₀⟩ : ∃ k : Fin (m + 3), v₀ k ≠ 0 := by
    by_contra h; push Not at h; exact hv₀_ne (funext h)
  have hkj : k ≠ j := fun h ↦ hkv₀ (h ▸ hv₀_j)
  obtain ⟨eDom, hej, hek⟩ := exists_equiv_fin_two_sum j k hkj
  have hnot_li : ∀ u : Fin (m + 3) → F, ¬ LinearIndependent F ![u, T u] := fun u hli ↦ by
    let U := Submodule.span F (Set.range ![u, T u])
    have hU_dim : finrank F U = 2 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
    obtain ⟨W, hUW⟩ := Submodule.exists_isCompl U
    have hW_dim : finrank F W = m + 1 := by
      have hsum := Submodule.finrank_add_eq_of_isCompl hUW
      rw [hU_dim, Module.finrank_fin_fun] at hsum; omega
    let bW : Basis (Fin (m + 1)) F W := (finBasis F W).reindex (finCongr hW_dim)
    let B : Matrix (Fin (m + 3)) (Fin (m + 3)) F := Matrix.of fun r c ↦
      match eDom.symm c with
      | Sum.inl 0 => 0
      | Sum.inl 1 => -(v₀ k)⁻¹ * ∑ t : Fin (m + 1),
          ((bW t : Fin (m + 3) → F) r - (A_base + S u) r (eDom (Sum.inr t))) * v₀ (eDom (Sum.inr t))
      | Sum.inr t => (bW t : Fin (m + 3) → F) r - (A_base + S u) r c
    have hB_col : ∀ r : Fin (m + 3), B r j = 0 := fun r ↦ by
      have hj' : eDom.symm j = Sum.inl 0 := eDom.symm_apply_eq.mpr hej.symm
      simp [B, hj']
    have hB_mulVec : B *ᵥ v₀ = 0 := by
      ext r; change (∑ c : Fin (m + 3), B r c * v₀ c) = 0
      rw [← Equiv.sum_comp eDom, Fintype.sum_sum_type, Fin.sum_univ_two]
      have h0 : B r (eDom (Sum.inl 0)) * v₀ (eDom (Sum.inl 0)) = 0 := by simp [B]
      have hk_term : B r (eDom (Sum.inl 1)) * v₀ (eDom (Sum.inl 1)) =
          -∑ t : Fin (m + 1), B r (eDom (Sum.inr t)) * v₀ (eDom (Sum.inr t)) := by
        have hk' : eDom.symm k = Sum.inl 1 := eDom.symm_apply_eq.mpr hek.symm
        rw [hek]
        have hsum_inr : (∑ t : Fin (m + 1), B r (eDom (Sum.inr t)) * v₀ (eDom (Sum.inr t))) =
            ∑ t : Fin (m + 1),
              ((bW t : Fin (m + 3) → F) r - (A_base + S u) r (eDom (Sum.inr t))) *
                v₀ (eDom (Sum.inr t)) :=
          Finset.sum_congr rfl fun t _ ↦ by simp only [B, Matrix.of_apply, Equiv.symm_apply_apply]
        rw [hsum_inr]
        simp only [B, Matrix.of_apply, hk']
        field_simp [hkv₀]
      rw [h0, zero_add, hk_term, neg_add_cancel]
    have hBVj : B ∈ Vj := (hVj_mem_iff B).mpr ⟨hB_col, hB_mulVec⟩
    let A := A_base + S u + B
    have hA_eq : A = (S u + B) + A_base := by dsimp only [A]; abel
    have hA_mem : A ∈ K := hA_eq ▸
      AffineSubspace.vadd_mem_of_mem_direction (V.add_mem (hS_mem u) hBVj.1) hA_base_mem
    let M : Matrix (Fin (m + 3)) (Fin (m + 3)) F := A.updateCol k (A *ᵥ v₀)
    have hM_det : M.det = 0 := by
      have hM_eq : M = A.updateCol k (fun r ↦ ∑ c : Fin (m + 3), (v₀ c) • A r c) := by
        ext r c; by_cases hck : c = k
        · subst hck; dsimp only [M]
          rw [Matrix.updateCol_self, Matrix.updateCol_self]
          change (A *ᵥ v₀) r = ∑ i : Fin (m + 3), v₀ i • A r i
          simp only [mulVec, dotProduct, smul_eq_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        · dsimp only [M]; rw [Matrix.updateCol_ne hck, Matrix.updateCol_ne hck]
      rw [hM_eq, det_updateCol_sum, hdet A hA_mem, smul_zero]
    have hM_comp : M.col ∘ eDom = Sum.elim ![u, T u] (fun t ↦ (bW t : Fin (m + 3) → F)) := by
      ext x r; rcases x with a | t
      · fin_cases a
        · change (A.updateCol k (A *ᵥ v₀)) r (eDom (Sum.inl 0)) = u r
          rw [hej, updateCol_ne hkj.symm]
          dsimp only [A]; rw [Matrix.add_apply, Matrix.add_apply, hA_base_col r, hS_col u r,
            hB_col r, zero_add, add_zero]
        · change (A.updateCol k (A *ᵥ v₀)) r (eDom (Sum.inl 1)) = T u r
          rw [hek, updateCol_self]
          have hAv : A *ᵥ v₀ = T u := by
            dsimp only [A]; rw [add_mulVec, hB_mulVec, add_zero, add_mulVec]; rfl
          exact congrFun hAv r
      · have hne_k : eDom (Sum.inr t) ≠ k := fun h ↦ by cases eDom.injective (h.trans hek.symm)
        change (A.updateCol k (A *ᵥ v₀)) r (eDom (Sum.inr t)) = (bW t : Fin (m + 3) → F) r
        rw [updateCol_ne hne_k]; dsimp only [A, B]
        rw [Matrix.add_apply, Matrix.of_apply, Equiv.symm_apply_apply]; exact add_sub_cancel _ _
    have hsum_li : LinearIndependent F (Sum.elim ![u, T u] (fun t ↦ (bW t : Fin (m + 3) → F))) :=
      hli.sum_type (bW.linearIndependent.map' W.subtype W.ker_subtype)
        (hUW.disjoint.mono_right (Submodule.span_le.mpr
          (Set.range_subset_iff.mpr fun t ↦ (bW t).property)))
    exact (Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col
      ((linearIndependent_equiv eDom).mp (hM_comp ▸ hsum_li)))) hM_det
  have hT_scale : ∀ u : Fin (m + 3) → F, u ≠ 0 → ∃ μ : F, T u = μ • u := fun u hu ↦ by
    have hdep := hnot_li u; rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep
    obtain ⟨g, hg0, i₀, hi₀_ne⟩ := hdep; rw [Fin.sum_univ_two] at hg0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg0
    have hg1 : g 1 ≠ 0 := fun h1 ↦ by
      rw [h1, zero_smul, add_zero] at hg0
      fin_cases i₀
      · exact hi₀_ne ((smul_eq_zero.mp hg0).resolve_right hu)
      · exact hi₀_ne h1
    refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
    have h1 : g 1 • T u = -(g 0 • u) := eq_neg_of_add_eq_zero_right hg0
    calc T u = (g 1)⁻¹ • (g 1 • T u) := by rw [smul_smul, inv_mul_cancel₀ hg1, one_smul]
      _ = (-(g 1)⁻¹ * g 0) • u := by rw [h1, smul_neg, smul_smul, ← neg_smul, neg_mul]
  have hd0 : d = 0 := by
    ext s
    have hge2 : 1 < (Finset.univ.erase s : Finset (Fin (m + 3))).card := by simp
    obtain ⟨i, hi, r, hr, hir⟩ := Finset.one_lt_card.mp hge2
    have his : i ≠ s := (Finset.mem_erase.mp hi).1; have hrs : r ≠ s := (Finset.mem_erase.mp hr).1
    let u : Fin (m + 3) → F := Pi.single (M := fun _ ↦ F) i 1 + Pi.single (M := fun _ ↦ F) r 1
    obtain ⟨μ, hμ⟩ := hT_scale u fun h0 ↦ by
      have h0i : u i = 0 := congrFun h0 i; dsimp only [u] at h0i
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hir, add_zero] at h0i
      exact one_ne_zero h0i
    have hT_exp : T u = lam i • Pi.single i 1 + lam r • Pi.single r 1 - d := by
      have hi' := hlam i; have hr' := hlam r; dsimp only [T] at hi' hr' ⊢
      change d + C (Pi.single (M := fun _ ↦ F) i 1 + Pi.single (M := fun _ ↦ F) r 1) = _
      rw [map_add, eq_sub_of_add_eq' hi', eq_sub_of_add_eq' hr']; abel
    have hs_eq := congrFun (hμ.symm.trans hT_exp) s
    simp only [u, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply,
      Pi.single_eq_of_ne his.symm, Pi.single_eq_of_ne hrs.symm, add_zero, mul_zero,
      zero_sub] at hs_eq
    exact neg_eq_zero.mp hs_eq.symm
  have hlam_eq : ∀ i : Fin (m + 3), lam i = lam 0 := fun i ↦ by
    by_cases hi0 : i = 0; · subst hi0; rfl
    let u : Fin (m + 3) → F := Pi.single (M := fun _ ↦ F) i 1 + Pi.single (M := fun _ ↦ F) 0 1
    obtain ⟨μ, hμ⟩ := hT_scale u fun h0 ↦ by
      have h0i : u i = 0 := congrFun h0 i; dsimp only [u] at h0i
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hi0, add_zero] at h0i
      exact one_ne_zero h0i
    have hT_exp : T u = lam i • Pi.single i 1 + lam 0 • Pi.single 0 1 := by
      have hi' := hlam i; have h0' := hlam 0; dsimp only [T] at hi' h0' ⊢
      rw [hd0, zero_add] at hi' h0' ⊢
      change C (Pi.single (M := fun _ ↦ F) i 1 + Pi.single (M := fun _ ↦ F) 0 1) = _
      rw [map_add, hi', h0']
    have hi_eq := congrFun (hμ.symm.trans hT_exp) i
    have h0_eq := congrFun (hμ.symm.trans hT_exp) 0
    simp only [u, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne (Ne.symm hi0), add_zero, zero_add,
      mul_one, mul_zero] at hi_eq h0_eq
    exact hi_eq.symm.trans h0_eq
  let v' : Fin (m + 3) → F := v₀ - lam 0 • Pi.single j 1
  refine ⟨v', fun h0 ↦ hkv₀ (by simpa [v', Pi.single_apply, hkj] using congrFun h0 k),
    fun A hA ↦ ?_⟩
  have hmul : A *ᵥ v' = A *ᵥ v₀ - lam 0 • (A *ᵥ Pi.single j 1) := by
    rw [show v' = v₀ - lam 0 • Pi.single j 1 by rfl, mulVec_sub, mulVec_smul]
  have hAcol : A *ᵥ Pi.single j 1 = colLinearMap (m + 3) F j A := by
    ext r; change (∑ c : Fin (m + 3), A r c * (Pi.single (M := fun _ ↦ F) j 1) c) = A r j
    rw [Finset.sum_eq_single j]
    · simp
    · intro c _ hcj; simp [hcj]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  rw [hmul, hT_eq A hA, hAcol]
  let u := colLinearMap (m + 3) F j A
  have hu_exp : u = ∑ i : Fin (m + 3), u i • Pi.single (M := fun _ ↦ F) i 1 := by
    ext r; simp [Finset.sum_apply, Pi.single_apply]
  have hCu : C u = ∑ i : Fin (m + 3), u i • C (Pi.single i 1) := by
    conv_lhs => rw [hu_exp, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ map_smul C (u i) _
  have hCi : ∀ i, C (Pi.single i 1) = lam 0 • Pi.single i 1 := fun i ↦ by
    have hi' := hlam i; simp only [T, hd0, zero_add] at hi'; rw [hi', hlam_eq i]
  have hTu : T u = lam 0 • u := by
    simp only [T, hd0, zero_add, hCu]
    simp_rw [hCi, smul_comm (u _) (lam 0), ← Finset.smul_sum, ← hu_exp]
  rw [hTu, sub_self]

private lemma exists_mulVec_eq_zero_or_transpose_succ_succ_succ {m : ℕ} {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin (m + 3)) (Fin (m + 3)) F))
    (hKne : (K : Set (Matrix (Fin (m + 3)) (Fin (m + 3)) F)).Nonempty)
    (hdet : ∀ A ∈ K, A.det = 0)
    (hdim : finrank F K.direction = (m + 3) ^ 2 - (m + 3)) :
    (∃ v : Fin (m + 3) → F, v ≠ 0 ∧ ∀ A ∈ K, A *ᵥ v = 0) ∨
      (∃ v : Fin (m + 3) → F, v ≠ 0 ∧ ∀ A ∈ K, Aᵀ *ᵥ v = 0) := by
  classical
  by_cases hnosurj : ∀ j : Fin (m + 3), K.direction.map (colLinearMap (m + 3) F j) ≠ ⊤
  · exact Or.inr ((caseA_of_forall_col_not_surj K hKne hdet hnosurj).2 hdim)
  push Not at hnosurj; obtain ⟨j, hj_surj⟩ := hnosurj
  let V := K.direction; let Vj := V ⊓ LinearMap.ker (colLinearMap (m + 3) F j)
  have hVj_rk : m + 3 + finrank F Vj = finrank F V := by
    have := finrank_map_add_finrank_inf_ker V (colLinearMap (m + 3) F j)
    rwa [hj_surj, finrank_top, Module.finrank_fin_fun] at this
  have hsq_3 : (m + 3) ^ 2 - (m + 3) = (m + 3) * (m + 1) + (m + 3) := by
    have h1 : (m + 3) ^ 2 = (m + 3) * (m + 1) + (m + 3) + (m + 3) := by ring
    omega
  change finrank F V = (m + 3) ^ 2 - (m + 3) at hdim; rw [hsq_3] at hdim
  have hVj_dim : finrank F Vj = (m + 3) * (m + 1) := by omega
  obtain ⟨A₀, hA₀⟩ := hKne
  let Wij : Fin (m + 3) → Submodule F (Matrix (Fin (m + 3)) (Fin (m + 3)) F) :=
    fun i ↦ Vj ⊓ LinearMap.ker (delRowColLinearMap F i j)
  choose Aij hAij_mem hAij_col hK'_det using fun i ↦
    exists_col_single_slice_of_surj hA₀ hj_surj hdet i
  let K' : Fin (m + 3) → AffineSubspace F (Matrix (Fin (m + 2)) (Fin (m + 2)) F) :=
    fun i ↦ AffineSubspace.mk' (delRowColLinearMap F i j (Aij i))
      (Vj.map (delRowColLinearMap F i j))
  have hsq_2 : (m + 2) ^ 2 - (m + 2) = (m + 2) * (m + 1) := by
    have h1 : (m + 2) ^ 2 = (m + 2) * (m + 1) + (m + 2) := by ring
    omega
  have hK'_le : ∀ i, finrank F ↥(Vj.map (delRowColLinearMap F i j)) ≤ (m + 2) * (m + 1) :=
    fun i ↦ by
    have hb := finrank_direction_le_of_forall_det_eq_zero (K' i)
      (AffineSubspace.mk'_nonempty _ _) (hK'_det i)
    rw [AffineSubspace.direction_mk', hsq_2] at hb; exact hb
  have hprod_32 : (m + 3) * (m + 1) = (m + 2) * (m + 1) + (m + 1) := by ring
  have hWij_ge : ∀ i : Fin (m + 3), m + 1 ≤ finrank F (Wij i) := fun i ↦ by
    have hrk : finrank F ↥(Vj.map (delRowColLinearMap F i j)) + finrank F (Wij i) =
        finrank F Vj := finrank_map_add_finrank_inf_ker Vj (delRowColLinearMap F i j)
    have := hK'_le i; omega
  let sumWij : (Π i : Fin (m + 3), Wij i) →ₗ[F] Vj :=
    { toFun := fun f ↦ ⟨∑ i : Fin (m + 3), (f i).val, Vj.sum_mem fun i _ ↦ (f i).property.1⟩
      map_add' := fun f g ↦ Subtype.ext (by simp [Finset.sum_add_distrib]),
      map_smul' := fun c f ↦ Subtype.ext (by simp [Finset.smul_sum]) }
  have hsum_inj : Function.Injective sumWij := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro f hf; rw [LinearMap.mem_ker] at hf
    have hsum0 : (∑ i : Fin (m + 3), (f i).val) = 0 := congrArg Subtype.val hf
    ext i r c; by_cases hri : r = i
    · subst hri; have hentry := congrFun (congrFun hsum0 r) c
      rw [Matrix.sum_apply, Matrix.zero_apply, Finset.sum_eq_single r] at hentry
      · exact hentry
      · intro s _ hsr; exact mem_inf_ker_del_eq_zero_of_ne (f s).property.1.2
          (f s).property.2 hsr.symm c
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
    · exact mem_inf_ker_del_eq_zero_of_ne (f i).property.1.2 (f i).property.2 hri c
  have hsum_le : (∑ i : Fin (m + 3), finrank F (Wij i)) ≤ (m + 3) * (m + 1) := by
    simpa [Module.finrank_pi_fintype, hVj_dim] using
      LinearMap.finrank_le_finrank_of_injective hsum_inj
  have hWij_dim : ∀ i : Fin (m + 3), finrank F (Wij i) = m + 1 := fun i ↦ by
    have hle_sum : finrank F (Wij i) + (m + 2) * (m + 1) ≤
        ∑ r : Fin (m + 3), finrank F (Wij r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hge_rest : (m + 2) * (m + 1) ≤ ∑ r ∈ Finset.univ.erase i, finrank F (Wij r) := by
        calc (m + 2) * (m + 1) = ∑ _r ∈ Finset.univ.erase i, (m + 1) := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ i)]
          _ ≤ ∑ r ∈ Finset.univ.erase i, finrank F (Wij r) :=
              Finset.sum_le_sum fun r _ ↦ hWij_ge r
      omega
    have hle' := hle_sum.trans hsum_le; have hge' := hWij_ge i; omega
  have hK'_dim : ∀ i : Fin (m + 3), finrank F (K' i).direction = (m + 2) ^ 2 - (m + 2) :=
    fun i ↦ by
    rw [AffineSubspace.direction_mk', hsq_2]
    have hrk : finrank F ↥(Vj.map (delRowColLinearMap F i j)) + finrank F (Wij i) =
        finrank F Vj := finrank_map_add_finrank_inf_ker Vj (delRowColLinearMap F i j)
    have hWi := hWij_dim i; omega
  have hsum_surj : LinearMap.range sumWij = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [LinearMap.finrank_range_of_inj hsum_inj, Module.finrank_pi_fintype, hVj_dim]
    simp [hWij_dim])
  choose w hw_ne hw_mul using fun i : Fin (m + 3) ↦
    show ∃ w : Fin (m + 2) → F, w ≠ 0 ∧ ∀ M' ∈ K' i, M' *ᵥ w = 0 from by
    let tr := (transposeLinearEquiv' (m + 2) F).toAffineMap; let KT' := (K' i).map tr
    have hKT'_ne : (KT' : Set (Matrix (Fin (m + 2)) (Fin (m + 2)) F)).Nonempty :=
      (AffineSubspace.mk'_nonempty _ _).image tr
    have hKT'_det : ∀ M ∈ KT', M.det = 0 := by
      rintro M ⟨M', hM', rfl⟩; change M'ᵀ.det = 0; rw [det_transpose]; exact hK'_det i M' hM'
    have hKT'_dir : finrank F KT'.direction = (m + 2) ^ 2 - (m + 2) := by
      rw [AffineSubspace.map_direction]
      exact ((transposeLinearEquiv' (m + 2) F).finrank_map_eq _).trans (hK'_dim i)
    have hKT'_nosurj : ∀ r' : Fin (m + 2),
        KT'.direction.map (colLinearMap (m + 2) F r') ≠ ⊤ := fun r' heq ↦ by
      have hle : KT'.direction.map (colLinearMap (m + 2) F r') ≤
          (Wij (i.succAbove r')).map (rowExtractLinearMap F j (i.succAbove r')) := by
        rintro _ ⟨M, hM, rfl⟩; rw [AffineSubspace.map_direction, AffineSubspace.direction_mk'] at hM
        obtain ⟨M', hM', rfl⟩ := hM; obtain ⟨B, hBVj, rfl⟩ := Submodule.mem_map.mp hM'
        obtain ⟨f, hf⟩ :=
          (show (⟨B, hBVj⟩ : Vj) ∈ LinearMap.range sumWij by rw [hsum_surj]; trivial)
        have hf_eq : B = ∑ s : Fin (m + 3), (f s).val := (congrArg Subtype.val hf).symm
        refine Submodule.mem_map.mpr ⟨(f (i.succAbove r')).val, (f (i.succAbove r')).property, ?_⟩
        ext c; change (f (i.succAbove r')).val (i.succAbove r') (j.succAbove c) =
          (delRowColLinearMap F i j B)ᵀ c r'
        rw [hf_eq, transpose_apply]
        have hdel_sum : delRowColLinearMap F i j (∑ s : Fin (m + 3), (f s).val) r' c =
            ∑ s : Fin (m + 3), (f s).val (i.succAbove r') (j.succAbove c) := by
          change (∑ s : Fin (m + 3), (f s).val) (i.succAbove r') (j.succAbove c) = _
          rw [Matrix.sum_apply]
        rw [hdel_sum, Finset.sum_eq_single (i.succAbove r')]
        · intro s _ hs; exact mem_inf_ker_del_eq_zero_of_ne (f s).property.1.2
            (f s).property.2 hs.symm _
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hdim_lt : finrank F ↥(KT'.direction.map (colLinearMap (m + 2) F r')) < m + 2 :=
        (Submodule.finrank_mono hle).trans_lt ((Submodule.finrank_map_le _ _).trans_lt
          (by rw [hWij_dim]; exact Nat.lt_succ_self _))
      rw [heq, finrank_top, Module.finrank_fin_fun] at hdim_lt; omega
    obtain ⟨w, hw_ne, hw_eq⟩ :=
      (caseA_of_forall_col_not_surj KT' hKT'_ne hKT'_det hKT'_nosurj).2 hKT'_dir
    refine ⟨w, hw_ne, fun M' hM' ↦ ?_⟩
    have h0 := hw_eq (tr M') (AffineSubspace.mem_map_of_mem (f := tr) hM')
    change M'ᵀᵀ *ᵥ w = 0 at h0; rwa [Matrix.transpose_transpose] at h0
  let H : Fin (m + 3) → Submodule F (Fin (m + 2) → F) :=
    fun r ↦ (Wij r).map (rowExtractLinearMap F j r)
  have hH_dim : ∀ r : Fin (m + 3), finrank F (H r) = m + 1 := fun r ↦ by
    let rex := (rowExtractLinearMap F j r).comp (Wij r).subtype
    rw [show H r = LinearMap.range rex by rw [LinearMap.range_comp, Submodule.range_subtype],
      LinearMap.finrank_range_of_inj (rowExtract_inj_on_inf_ker_del r j Vj inf_le_right),
      hWij_dim r]
  have hH_eq_ker : ∀ r i : Fin (m + 3), r ≠ i →
      H r = LinearMap.ker (dotProductRightLinearMap (m + 2) F (w i)) := fun r i hri ↦ by
    refine Submodule.eq_of_le_of_finrank_eq (fun _ ⟨B, hBWij, hB_eq⟩ ↦ ?_) ?_
    · rw [← hB_eq, LinearMap.mem_ker]; obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hri
      have h1 := hw_mul i (delRowColLinearMap F i j (Aij i)) (AffineSubspace.self_mem_mk' _ _)
      have h2 := hw_mul i _ (AffineSubspace.vadd_mem_mk' (delRowColLinearMap F i j (Aij i))
        (Submodule.mem_map_of_mem hBWij.1) :
          delRowColLinearMap F i j B + delRowColLinearMap F i j (Aij i) ∈ K' i)
      change (delRowColLinearMap F i j B + delRowColLinearMap F i j (Aij i)) *ᵥ w i = 0 at h2
      have hB0 : (delRowColLinearMap F i j B) *ᵥ w i = 0 := by rwa [add_mulVec, h1, add_zero] at h2
      have ha0 := congrFun hB0 a
      change (∑ b : Fin (m + 2), B (i.succAbove a) (j.succAbove b) * w i b) = 0 at ha0
      rwa [ha] at ha0
    · rw [hH_dim r, finrank_ker_linearFunctional (dotProductRightLinearMap_ne_zero (hw_ne i))]
      omega
  have hw_smul : ∀ i : Fin (m + 3), ∃ μ : F, μ ≠ 0 ∧ w i = μ • w 0 := fun i ↦ by
    let r : Fin (m + 3) := if i = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hr0 : r ≠ 0 := by dsimp only [r]; split_ifs <;> simp [Fin.ext_iff]
    have hri : r ≠ i := by
      dsimp only [r]; split_ifs with hi1
      · simp [hi1, Fin.ext_iff]
      · exact fun h ↦ hi1 h.symm
    have hker_eq := (hH_eq_ker r 0 hr0).symm.trans (hH_eq_ker r i hri)
    obtain ⟨v, hv⟩ : ∃ v, dotProductRightLinearMap (m + 2) F (w 0) v ≠ 0 := by
      by_contra h; push Not at h; exact dotProductRightLinearMap_ne_zero (hw_ne 0) (LinearMap.ext h)
    change dotProduct v (w 0) ≠ 0 at hv
    let z := (dotProduct v (w 0))⁻¹ • v
    have hz : dotProduct z (w 0) = 1 := by
      change dotProduct ((dotProduct v (w 0))⁻¹ • v) (w 0) = 1
      rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hv]
    let μ := dotProduct z (w i)
    have hwi : w i = μ • w 0 := by
      ext b; have hmem : Pi.single b (1 : F) - dotProduct (Pi.single b (1 : F)) (w 0) • z ∈
          LinearMap.ker (dotProductRightLinearMap (m + 2) F (w 0)) := by
        rw [LinearMap.mem_ker]
        change dotProduct (Pi.single b 1 - dotProduct (Pi.single b 1) (w 0) • z) (w 0) = 0
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hz, mul_one, sub_self]
      rw [hker_eq, LinearMap.mem_ker] at hmem
      change dotProduct (Pi.single b 1 - dotProduct (Pi.single b 1) (w 0) • z) (w i) = 0 at hmem
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_eq_zero] at hmem
      simpa [dotProduct, Pi.single_apply, μ, mul_comm] using hmem
    exact ⟨μ, fun h0 ↦ hw_ne i (by rw [h0, zero_smul] at hwi; exact hwi), hwi⟩
  have hH_all : ∀ r : Fin (m + 3),
      H r = LinearMap.ker (dotProductRightLinearMap (m + 2) F (w 0)) := by
    intro r; by_cases hr0 : r = 0
    · subst hr0; obtain ⟨μ, hμ, hw1⟩ := hw_smul 1; rw [hH_eq_ker 0 1 (by simp)]
      ext x; simp [LinearMap.mem_ker, dotProductRightLinearMap, hw1, dotProduct_smul, hμ]
    · exact hH_eq_ker r 0 hr0
  let v₀ : Fin (m + 3) → F := fun c ↦
    if hc : c = j then 0 else w 0 (Fin.exists_succAbove_eq hc).choose
  have hv₀_succ : ∀ b : Fin (m + 2), v₀ (j.succAbove b) = w 0 b := fun b ↦ by
    have hne := Fin.succAbove_ne j b; simp only [v₀, hne, ↓reduceDIte]
    congr 1; exact Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
  have hv₀_j : v₀ j = 0 := by simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hw_ne 0 (by ext b; rw [← hv₀_succ b, h0]; rfl)
  have hVj_mem_iff : ∀ B : Matrix (Fin (m + 3)) (Fin (m + 3)) F,
      B ∈ Vj ↔ (∀ r : Fin (m + 3), B r j = 0) ∧ B *ᵥ v₀ = 0 := fun B ↦ by
    constructor
    · intro hB; refine ⟨fun r ↦ congrFun (LinearMap.mem_ker.mp hB.2) r, ?_⟩
      obtain ⟨f, hf⟩ := (show (⟨B, hB⟩ : Vj) ∈ LinearMap.range sumWij by rw [hsum_surj]; trivial)
      have hf_eq : B = ∑ s : Fin (m + 3), (f s).val := (congrArg Subtype.val hf).symm
      ext r; rw [hf_eq, sum_mulVec]; simp only [Finset.sum_apply, Pi.zero_apply]
      rw [Finset.sum_eq_single r]
      · have hfr_mem : rowExtractLinearMap F j r (f r).val ∈ H r :=
          Submodule.mem_map_of_mem (f := rowExtractLinearMap F j r) (f r).property
        rw [hH_all r, LinearMap.mem_ker] at hfr_mem
        change (∑ b : Fin (m + 2), (f r).val r (j.succAbove b) * w 0 b) = 0 at hfr_mem
        have hdot : (∑ b : Fin (m + 2), (f r).val r (j.succAbove b) * v₀ (j.succAbove b)) = 0 := by
          simpa [hv₀_succ] using hfr_mem
        change (∑ c : Fin (m + 3), (f r).val r c * v₀ c) = 0
        rw [Fin.sum_univ_succAbove (fun c ↦ (f r).val r c * v₀ c) j, hv₀_j, mul_zero, zero_add,
          hdot]
      · intro s _ hsr; simp [mulVec, dotProduct, fun c ↦
          mem_inf_ker_del_eq_zero_of_ne (f s).property.1.2 (f s).property.2 hsr.symm c]
      · intro hr'; exact absurd (Finset.mem_univ r) hr'
    · rintro ⟨hBj, hBv⟩
      choose B_r hB_r_mem hB_r_eq using fun r : Fin (m + 3) ↦ Submodule.mem_map.mp (by
        rw [hH_all r, LinearMap.mem_ker]
        have hr0 := congrFun hBv r; simp only [mulVec, dotProduct, Pi.zero_apply] at hr0
        rw [Fin.sum_univ_succAbove _ j, hv₀_j, mul_zero, zero_add] at hr0
        change (∑ b : Fin (m + 2), B r (j.succAbove b) * w 0 b) = 0; simpa [hv₀_succ] using hr0 :
        rowExtractLinearMap F j r B ∈ H r)
      have hB_sum : B = ∑ r : Fin (m + 3), B_r r := by
        ext r c; rw [Matrix.sum_apply, Finset.sum_eq_single r]
        · by_cases hcj : c = j
          · subst hcj; rw [hBj r]
            exact (congrFun (LinearMap.mem_ker.mp (hB_r_mem r).1.2) r).symm
          · obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hcj; subst hb
            exact (congrFun (hB_r_eq r) b).symm
        · intro s _ hsr
          exact mem_inf_ker_del_eq_zero_of_ne (hB_r_mem s).1.2 (hB_r_mem s).2 hsr.symm c
        · intro hr'; exact absurd (Finset.mem_univ r) hr'
      rw [hB_sum]; exact Vj.sum_mem fun r _ ↦ (hB_r_mem r).1
  have hcol_single_mulVec : ∀ i : Fin (m + 3), ∀ A ∈ K,
      (∀ r, A r j = (Pi.single (M := fun _ ↦ F) i 1) r) → ∀ r ≠ i, (A *ᵥ v₀) r = 0 := by
    intro i A hA hAcol r hri
    obtain ⟨μ, hμ, hwi⟩ := hw_smul i; obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hri
    have hdiff : A - Aij i ∈ Vj := ⟨AffineSubspace.vsub_mem_direction hA (hAij_mem i), by
      change colLinearMap (m + 3) F j (A - Aij i) = 0; ext s
      change A s j - Aij i s j = 0; rw [hAcol s, hAij_col i s, sub_self]⟩
    have hM' : delRowColLinearMap F i j A ∈ K' i := by
      rw [show A = (A - Aij i) + Aij i by abel, map_add]
      exact AffineSubspace.vadd_mem_mk' _ (Submodule.mem_map_of_mem hdiff)
    have h0 := congrFun (hw_mul i _ hM') a
    rw [hwi, mulVec_smul, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at h0
    have h0' := h0.resolve_left hμ
    change (∑ b : Fin (m + 2), A (i.succAbove a) (j.succAbove b) * w 0 b) = 0 at h0'
    rw [ha] at h0'
    rw [show (A *ᵥ v₀) r =
        A r j * v₀ j + ∑ b : Fin (m + 2), A r (j.succAbove b) * v₀ (j.succAbove b)
      from Fin.sum_univ_succAbove (fun c ↦ A r c * v₀ c) j, hv₀_j, mul_zero, zero_add]
    simpa [hv₀_succ] using h0'
  exact Or.inl (exists_mulVec_eq_zero_of_col_affine_dep K j hj_surj hdet v₀ hv₀_ne hv₀_j
    hVj_mem_iff hcol_single_mulVec A₀ hA₀)

/-- **Dieudonné's theorem (1948, classification at maximal dimension)**: over any field $F$ and
$n \in \mathbb{N}$ with $(|F|, n) \ne (2, 2)$, every nonempty affine subspace
$K \subseteq M_{n \times n}(F)$ of singular matrices attaining the maximal direction dimension
$\dim_F \overrightarrow{K} = n^2 - n$ admits either a common nonzero right nullvector
($\exists v \ne 0,\; \forall A \in K,\; A v = 0$) or a common nonzero left nullvector
($\exists v \ne 0,\; \forall A \in K,\; A^\top v = 0$). -/
theorem exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero {n : ℕ} {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin n) (Fin n) F))
    (hKne : (K : Set (Matrix (Fin n) (Fin n) F)).Nonempty)
    (hdet : ∀ A ∈ K, A.det = 0) (hFn : Nat.card F ≠ 2 ∨ n ≠ 2)
    (hdim : finrank F K.direction = n ^ 2 - n) :
    (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ K, A *ᵥ v = 0) ∨
      (∃ v : Fin n → F, v ≠ 0 ∧ ∀ A ∈ K, Aᵀ *ᵥ v = 0) := by
  match n with
  | 0 =>
    obtain ⟨A, hA⟩ := hKne
    exact absurd ((det_isEmpty (A := A)).symm.trans (hdet A hA)) one_ne_zero
  | 1 =>
    refine Or.inl ⟨fun _ ↦ 1, fun h0 ↦ one_ne_zero (congrFun h0 0), fun A hA ↦ ?_⟩
    have hA0 : A 0 0 = 0 := by simpa [det_fin_one] using hdet A hA
    ext i; fin_cases i; simp [mulVec, dotProduct, hA0]
  | 2 => exact exists_mulVec_eq_zero_or_transpose_fin_two K hdet (hFn.resolve_right (by decide))
  | m + 3 => exact exists_mulVec_eq_zero_or_transpose_succ_succ_succ K hKne hdet hdim

/-! ### Finite-index-type and linear-subspace specializations -/

private lemma det_eq_zero_reindex_affine {ι : Type*} {n : ℕ} {F : Type*} [Field F]
    [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin n)
    {K : AffineSubspace F (Matrix ι ι F)} (hdet : ∀ A ∈ K, A.det = 0) :
    ∀ A' ∈ K.map (Matrix.reindexLinearEquiv F F e e).toAffineEquiv.toAffineMap, A'.det = 0 := by
  rintro A' ⟨A, hA, rfl⟩
  change (Matrix.reindexLinearEquiv F F e e A).det = 0
  rw [Matrix.det_reindexLinearEquiv_self]; exact hdet A hA

/-- Finite-index-type version of `Matrix.finrank_direction_le_of_forall_det_eq_zero`:
over any field $F$ and finite index type $\iota$, every nonempty affine subspace
$K \subseteq M_{\iota \times \iota}(F)$ of singular matrices satisfies
$\dim_F \overrightarrow{K} \le |\iota|^2 - |\iota|$. -/
theorem finrank_direction_le_of_forall_det_eq_zero_fintype {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F]
    (K : AffineSubspace F (Matrix ι ι F)) (hKne : (K : Set (Matrix ι ι F)).Nonempty)
    (hdet : ∀ A ∈ K, A.det = 0) :
    finrank F K.direction ≤ Fintype.card ι ^ 2 - Fintype.card ι := by
  let e := Fintype.equivFin ι
  let φ := Matrix.reindexLinearEquiv F F e e
  have hbound := finrank_direction_le_of_forall_det_eq_zero
    (K.map φ.toAffineEquiv.toAffineMap) (hKne.image φ.toAffineEquiv.toAffineMap)
    (det_eq_zero_reindex_affine e hdet)
  rw [AffineSubspace.map_direction] at hbound
  change finrank F (K.direction.map φ.toLinearMap) ≤ _ at hbound
  rwa [φ.finrank_map_eq] at hbound

/-- Finite-index-type version of `Matrix.exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero`:
for any field $F$ and finite index type $\iota$ with $(|F|, |\iota|) \ne (2, 2)$, every nonempty
affine subspace $K \subseteq M_{\iota \times \iota}(F)$ of singular matrices attaining
$\dim_F \overrightarrow{K} = |\iota|^2 - |\iota|$ admits a common nonzero right or left
nullvector. -/
theorem exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero_fintype {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F]
    (K : AffineSubspace F (Matrix ι ι F)) (hKne : (K : Set (Matrix ι ι F)).Nonempty)
    (hdet : ∀ A ∈ K, A.det = 0) (hFn : Nat.card F ≠ 2 ∨ Fintype.card ι ≠ 2)
    (hdim : finrank F K.direction = Fintype.card ι ^ 2 - Fintype.card ι) :
    (∃ v : ι → F, v ≠ 0 ∧ ∀ A ∈ K, A *ᵥ v = 0) ∨
      (∃ v : ι → F, v ≠ 0 ∧ ∀ A ∈ K, Aᵀ *ᵥ v = 0) := by
  let e := Fintype.equivFin ι; let φ := Matrix.reindexLinearEquiv F F e e
  let K' := K.map φ.toAffineEquiv.toAffineMap
  have hK'dim : finrank F K'.direction = Fintype.card ι ^ 2 - Fintype.card ι := by
    rw [AffineSubspace.map_direction]
    change finrank F (K.direction.map φ.toLinearMap) = _; rw [φ.finrank_map_eq, hdim]
  refine transfer_mulVec_reindex e ?_
  rcases exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero K'
      (hKne.image φ.toAffineEquiv.toAffineMap) (det_eq_zero_reindex_affine e hdet) hFn hK'dim with
    ⟨w, hw_ne, hw_mul⟩ | ⟨w, hw_ne, hw_mul⟩
  · exact Or.inl ⟨w, hw_ne, fun A hA ↦
      hw_mul _ (AffineSubspace.mem_map_of_mem (f := φ.toAffineEquiv.toAffineMap) hA)⟩
  · exact Or.inr ⟨w, hw_ne, fun A hA ↦
      hw_mul _ (AffineSubspace.mem_map_of_mem (f := φ.toAffineEquiv.toAffineMap) hA)⟩

/-- **Dieudonné's theorem (linear-subspace bound over arbitrary fields)**: over any field $F$
(without any infinite-field hypothesis) and any finite index type $\iota$, every linear subspace
$S \le M_{\iota \times \iota}(F)$ consisting exclusively of matrices with determinant $0$
satisfies $\dim_F S \le |\iota|^2 - |\iota|$. -/
theorem finrank_le_of_forall_det_eq_zero_of_field {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F]
    (S : Submodule F (Matrix ι ι F)) (hdet : ∀ A ∈ S, A.det = 0) :
    finrank F S ≤ Fintype.card ι ^ 2 - Fintype.card ι := by
  have hbound := finrank_direction_le_of_forall_det_eq_zero_fintype S.toAffineSubspace
    ⟨0, S.zero_mem⟩ hdet
  rwa [Submodule.toAffineSubspace_direction] at hbound

private lemma exists_mulVec_eq_zero_or_transpose_submodule_fin_two {F : Type*} [Field F]
    (S : Submodule F (Matrix (Fin 2) (Fin 2) F))
    (hdet : ∀ A ∈ S, A.det = 0) (hdim : finrank F S = 2) :
    (∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ A ∈ S, A *ᵥ v = 0) ∨
      (∃ v : Fin 2 → F, v ≠ 0 ∧ ∀ A ∈ S, Aᵀ *ᵥ v = 0) := by
  have hS_ne : S ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨A₁, hA₁_mem, hA₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS_ne
  obtain ⟨P, Q, hP, hQ, hPAQ⟩ := exists_isUnit_mul_mul_eq_e00_fin_two hA₁_ne (hdet A₁ hA₁_mem)
  let E00 : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : F) else 0
  have hE00 : P * A₁ * Q = E00 := hPAQ
  obtain ⟨B₀, hB₀_mem, hB₀_not⟩ := not_le_iff_exists_mem_notMem.mp
    (show ¬ S ≤ Submodule.span F {A₁} from fun hle ↦ by
      have := Submodule.finrank_mono hle; rw [hdim] at this
      have hsp : finrank F (Submodule.span F ({A₁} : Set (Matrix (Fin 2) (Fin 2) F))) ≤ 1 :=
        (finrank_span_le_card _).trans (by simp)
      omega)
  have hli : LinearIndependent F ![A₁, B₀] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i; rw [Fin.sum_univ_two] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hg
    have hg1 : g 1 = 0 := by
      by_contra h1; apply hB₀_not
      have hsum : g 1 • B₀ = -(g 0 • A₁) := eq_neg_of_add_eq_zero_right hg
      have hB0_eq : B₀ = (-(g 1)⁻¹ * g 0) • A₁ := by
        calc B₀ = (g 1)⁻¹ • (g 1 • B₀) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (-(g 1)⁻¹ * g 0) • A₁ := by rw [hsum, smul_neg, smul_smul, ← neg_smul, neg_mul]
      rw [hB0_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hg; exact (smul_eq_zero.mp hg).resolve_right hA₁_ne
    fin_cases i <;> assumption
  have hspan_eq : Submodule.span F ({A₁, B₀} : Set (Matrix (Fin 2) (Fin 2) F)) = S := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr
      (Set.insert_subset_iff.mpr ⟨hA₁_mem, Set.singleton_subset_iff.mpr hB₀_mem⟩)) ?_
    have hrange : Set.range ![A₁, B₀] = ({A₁, B₀} : Set (Matrix (Fin 2) (Fin 2) F)) := by
      ext x; simp [or_comm]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hdim]
  let B' := P * B₀ * Q
  have hB'_det : B'.det = 0 := by rw [det_mul, det_mul, hdet B₀ hB₀_mem]; simp
  have hsum_det : (E00 + B').det = 0 := by
    rw [← show P * (A₁ + B₀) * Q = E00 + B' by rw [← hE00, Matrix.mul_add, Matrix.add_mul],
      det_mul, det_mul, hdet (A₁ + B₀) (S.add_mem hA₁_mem hB₀_mem)]; simp
  obtain ⟨hB'11, hB'0110⟩ := fin_two_e00_det_add_eq_zero hB'_det hsum_det
  have hv_ne : (![(0 : F), 1] : Fin 2 → F) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 1)
  refine transfer_mulVec_of_isUnit hP hQ ?_
  have hmem_span : ∀ A ∈ S, ∃ a b : F, A = a • A₁ + b • B₀ := fun A hA ↦ by
    rw [← hspan_eq, Set.pair_comm, Submodule.mem_span_pair] at hA
    obtain ⟨b, a, rfl⟩ := hA; exact ⟨a, b, add_comm _ _⟩
  have hcomb : ∀ a b : F, P * (a • A₁ + b • B₀) * Q = a • E00 + b • B' := fun a b ↦ by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hE00,
      Matrix.mul_smul, Matrix.smul_mul]
  rcases mul_eq_zero.mp hB'0110 with h01 | h10
  · exact Or.inl ⟨![(0 : F), 1], hv_ne, fun A hA ↦ by
      obtain ⟨a, b, rfl⟩ := hmem_span A hA; rw [hcomb]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, E00, h01, hB'11]⟩
  · exact Or.inr ⟨![(0 : F), 1], hv_ne, fun A hA ↦ by
      obtain ⟨a, b, rfl⟩ := hmem_span A hA; rw [hcomb]
      ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, E00, h10, hB'11]⟩

/-- **Dieudonné's theorem (linear-subspace classification over arbitrary fields)**: over any field
$F$ (including $\mathbb{F}_2$) and any finite index type $\iota$, every linear subspace
$S \le M_{\iota \times \iota}(F)$ of singular matrices attaining
$\dim_F S = |\iota|^2 - |\iota|$ admits a common nonzero right nullvector or a common nonzero
left nullvector. -/
theorem exists_mulVec_eq_zero_or_transpose_of_submodule_det_eq_zero {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F]
    (S : Submodule F (Matrix ι ι F)) (hdet : ∀ A ∈ S, A.det = 0)
    (hdim : finrank F S = Fintype.card ι ^ 2 - Fintype.card ι) :
    (∃ v : ι → F, v ≠ 0 ∧ ∀ A ∈ S, A *ᵥ v = 0) ∨
      (∃ v : ι → F, v ≠ 0 ∧ ∀ A ∈ S, Aᵀ *ᵥ v = 0) := by
  by_cases hFn : Nat.card F ≠ 2 ∨ Fintype.card ι ≠ 2
  · have hdim' : finrank F S.toAffineSubspace.direction = Fintype.card ι ^ 2 - Fintype.card ι := by
      rwa [Submodule.toAffineSubspace_direction]
    exact exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero_fintype
      S.toAffineSubspace ⟨0, S.zero_mem⟩ hdet hFn hdim'
  · push Not at hFn
    let e : ι ≃ Fin 2 := (Fintype.equivFin ι).trans (finCongr hFn.2)
    let φ := Matrix.reindexLinearEquiv F F e e
    let S' := S.map φ.toLinearMap
    have hS'det : ∀ A' ∈ S', A'.det = 0 := by
      rintro A' ⟨A, hA, rfl⟩
      change (Matrix.reindexLinearEquiv F F e e A).det = 0
      rw [Matrix.det_reindexLinearEquiv_self]; exact hdet A hA
    have hS'dim : finrank F S' = 2 := by rw [φ.finrank_map_eq, hdim, hFn.2]; decide
    refine transfer_mulVec_reindex e ?_
    rcases exists_mulVec_eq_zero_or_transpose_submodule_fin_two S' hS'det hS'dim with
      ⟨w, hw_ne, hw_mul⟩ | ⟨w, hw_ne, hw_mul⟩
    · exact Or.inl ⟨w, hw_ne, fun A hA ↦ hw_mul (φ A) (Submodule.mem_map_of_mem hA)⟩
    · exact Or.inr ⟨w, hw_ne, fun A hA ↦ hw_mul (φ A) (Submodule.mem_map_of_mem hA)⟩

/-- Every nonempty affine subspace $K \subseteq M_{n \times n}(F)$ of singular matrices attaining
the maximal dimension $n^2 - n$ with $(|F|, n) \ne (2, 2)$ contains $0$ (and hence is a linear
subspace). -/
theorem zero_mem_of_forall_det_eq_zero_of_finrank_eq {n : ℕ} {F : Type*} [Field F]
    (K : AffineSubspace F (Matrix (Fin n) (Fin n) F))
    (hKne : (K : Set (Matrix (Fin n) (Fin n) F)).Nonempty)
    (hdet : ∀ A ∈ K, A.det = 0) (hFn : Nat.card F ≠ 2 ∨ n ≠ 2)
    (hdim : finrank F K.direction = n ^ 2 - n) :
    (0 : Matrix (Fin n) (Fin n) F) ∈ K := by
  have hmem_of_sub : ∀ (L : Submodule F (Matrix (Fin n) (Fin n) F)),
      finrank F L = n ^ 2 - n → (∀ A ∈ K, A ∈ L) → 0 ∈ K := fun L hL hKL ↦ by
    obtain ⟨A₀, hA₀⟩ := hKne
    have hdir_le : K.direction ≤ L := fun B hB ↦ by
      simpa only [add_sub_cancel_right] using
        L.sub_mem (hKL (B + A₀) (AffineSubspace.vadd_mem_of_mem_direction hB hA₀)) (hKL A₀ hA₀)
    have hneg : -A₀ ∈ K.direction :=
      (Submodule.eq_of_le_of_finrank_eq hdir_le (hdim.trans hL.symm)) ▸ L.neg_mem (hKL A₀ hA₀)
    simpa only [vadd_eq_add, neg_add_cancel] using AffineSubspace.vadd_mem_of_mem_direction hneg hA₀
  have hfinrank_ann : ∀ (v : Fin n → F), v ≠ 0 →
      finrank F (LinearMap.ker (mulVecRightLinearMap n F v)) = n ^ 2 - n := fun v hv ↦ by
    obtain ⟨k, hk⟩ : ∃ k : Fin n, v k ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    have hsurj : LinearMap.range (mulVecRightLinearMap n F v) = ⊤ := eq_top_iff.mpr fun y _ ↦
      ⟨Matrix.of fun r s ↦ if s = k then y r / v k else 0, by
        ext r; simp [mulVecRightLinearMap, mulVec, dotProduct, hk]⟩
    have hrk := (mulVecRightLinearMap n F v).finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin,
      Module.finrank_self, mul_one, ← sq] at hrk; omega
  rcases exists_mulVec_eq_zero_or_transpose_of_forall_det_eq_zero K hKne hdet hFn hdim with
    ⟨v, hv, hmul⟩ | ⟨v, hv, hmul⟩
  · exact hmem_of_sub _ (hfinrank_ann v hv) hmul
  · exact hmem_of_sub _ (((transposeLinearEquiv' n F).finrank_map_eq _).trans (hfinrank_ann v hv))
      fun A hA ↦ Submodule.mem_map.mpr ⟨Aᵀ, hmul A hA, Matrix.transpose_transpose A⟩

/-! ### Sharpness witness at `(ZMod 2, 2)` -/

/-- Sharpness witness for Dieudonné's classification at $(|\mathbb{F}_2|, 2)$: the $2$-dimensional
strictly affine subspace
$$K := \left\{ \begin{pmatrix} a & b \\ 1 + b & 1 + a \end{pmatrix} : a, b \in \mathbb{F}_2 \right\}
  \subseteq M_{2 \times 2}(\mathbb{F}_2)$$
is nonempty, has direction dimension $2 = 2^2 - 2$, consists exclusively of matrices with
determinant $0$, and admits neither a common nonzero right nullvector nor a common nonzero left
nullvector. -/
theorem exists_zmodTwo_finTwo_affineSubspace_forall_det_eq_zero_no_common_ker :
    ∃ K : AffineSubspace (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (K : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))).Nonempty ∧
      finrank (ZMod 2) K.direction = 2 ^ 2 - 2 ∧ (∀ A ∈ K, A.det = 0) ∧
      ¬ ((∃ v : Fin 2 → ZMod 2, v ≠ 0 ∧ ∀ A ∈ K, A *ᵥ v = 0) ∨
          (∃ v : Fin 2 → ZMod 2, v ≠ 0 ∧ ∀ A ∈ K, Aᵀ *ᵥ v = 0)) := by
  let p₀ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let e₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i = j then 1 else 0
  let e₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let V := Submodule.span (ZMod 2) (Set.range ![e₁, e₂]); let K := AffineSubspace.mk' p₀ V
  have hV_li : LinearIndependent (ZMod 2) ![e₁, e₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have h00 := congrFun (congrFun hc 0) 0; have h01 := congrFun (congrFun hc 0) 1
    fin_cases i
    · simpa [Fin.sum_univ_two, e₁, e₂] using h00
    · simpa [Fin.sum_univ_two, e₁, e₂] using h01
  have hK_dir : finrank (ZMod 2) K.direction = 2 ^ 2 - 2 := by
    rw [AffineSubspace.direction_mk', finrank_span_eq_card hV_li, Fintype.card_fin]; decide
  have hK_mem : ∀ A ∈ K, ∃ a b : ZMod 2, A = p₀ + a • e₁ + b • e₂ := fun A hA ↦ by
    have hsub : A - p₀ ∈ Submodule.span (ZMod 2) (Set.range ![e₁, e₂]) := hA
    have hrange : Set.range ![e₁, e₂] = ({e₁, e₂} : Set (Matrix (Fin 2) (Fin 2) (ZMod 2))) := by
      ext x; simp [or_comm]
    rw [hrange, Submodule.mem_span_pair] at hsub
    obtain ⟨a, b, hab⟩ := hsub; exact ⟨a, b, by rw [add_assoc, hab, add_sub_cancel]⟩
  have hK_det : ∀ A ∈ K, A.det = 0 := fun A hA ↦ by
    obtain ⟨a, b, rfl⟩ := hK_mem A hA; rw [det_fin_two]; fin_cases a <;> fin_cases b <;> decide
  have hp₀_mem : p₀ ∈ K := AffineSubspace.self_mem_mk' p₀ V
  have hp₁_mem : p₀ + e₁ ∈ K :=
    add_comm p₀ e₁ ▸ AffineSubspace.vadd_mem_mk' p₀ (Submodule.subset_span ⟨0, rfl⟩)
  refine ⟨K, ⟨p₀, hp₀_mem⟩, hK_dir, hK_det, ?_⟩
  rintro (⟨v, hv_ne, hv_mul⟩ | ⟨v, hv_ne, hv_mul⟩)
  · have h0 := congrFun (hv_mul p₀ hp₀_mem) 1; have h1 := congrFun (hv_mul (p₀ + e₁) hp₁_mem) 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.add_apply, p₀, e₁, Matrix.of_apply,
      Pi.zero_apply] at h0 h1
    have hv0 : v 0 = 0 := by simpa using h1
    exact hv_ne (funext fun i ↦ match i with | ⟨0, _⟩ => hv0 | ⟨1, _⟩ => by simpa [hv0] using h0)
  · have h0 := congrFun (hv_mul p₀ hp₀_mem) 0; have h1 := congrFun (hv_mul (p₀ + e₁) hp₁_mem) 0
    simp only [mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.add_apply,
      p₀, e₁, Matrix.of_apply, Pi.zero_apply] at h0 h1
    have hv1 : v 1 = 0 := by simpa using h0
    exact hv_ne (funext fun i ↦ match i with | ⟨0, _⟩ => by simpa [hv1] using h1 | ⟨1, _⟩ => hv1)
end Matrix

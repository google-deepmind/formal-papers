module

public import PaperLib.Geometry.Convex.MixedVolume.MixedDiscriminant

import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Elementary Symmetric Functions and Newton Tensors of Endomorphisms

This module defines the coordinate-free elementary symmetric functions `LinearMap.elemSymm` and
Newton tensors (cofactor endomorphisms) `LinearMap.newtonTensor` of linear endomorphisms on real
vector spaces and inner product spaces, built directly on the coordinate-free mixed discriminant
`LinearMap.mixedDiscriminant`, and establishes their algebraic, spectral, Hilbert–Schmidt
mixed-discriminant pairing, trace, and strict positivity identities.

For a real vector space `W` of dimension `m = Module.finrank ℝ W` and `T : W →ₗ[ℝ] W`:
- `LinearMap.elemSymm k T` is `m.choose k * D(T, ..., T, id, ..., id)` with `k` copies of `T` and
  `m - k` copies of `LinearMap.id` when `k ≤ m`, and `0` when `m < k`.
- `LinearMap.newtonTensor k T` is defined recursively by `S₀(T) = 0` and
  `S_{k + 1}(T) = σ_k(T) • id - T ∘ₗ S_k(T)`.

## Main declarations

- `LinearMap.elemSymm`: coordinate-free `k`-th elementary symmetric function of an endomorphism,
  with `elemSymm_def`, `elemSymm_zero`, `elemSymm_of_le`, `elemSymm_of_gt`, `elemSymm_one`,
  `elemSymm_finrank`, `elemSymm_id`, `elemSymm_smul`, and `elemSymm_conj`.
- `LinearMap.newtonTensor`: coordinate-free `k`-th Newton tensor (cofactor endomorphism), with
  `newtonTensor_def`, `newtonTensor_zero`, `newtonTensor_succ`, `newtonTensor_one`, and
  `newtonTensor_two`.
- `LinearMap.commute_newtonTensor`: commutation `T ∘ₗ newtonTensor k T = newtonTensor k T ∘ₗ T`.
- `LinearMap.IsSymmetric.newtonTensor`, `LinearMap.IsSymmetric.newtonTensor_eq_zero_of_gt`,
  `LinearMap.IsSymmetric.comp_newtonTensor_finrank`: symmetry, Cayley–Hamilton vanishing for
  `finrank ℝ W < k`, and cofactor–determinant identity `T ∘ₗ S_m(T) = det T • id`.
- `LinearMap.elemSymm_eq_sum_powersetCard_of_orthonormalBasis`,
  `LinearMap.newtonTensor_apply_of_orthonormalBasis`,
  `LinearMap.IsSymmetric.elemSymm_eq_sum_eigenvalues`,
  `LinearMap.IsSymmetric.newtonTensor_eigenvectorBasis`: spectral expansions in any finite
  orthonormal eigenbasis and in `hT.eigenvectorBasis`.
- `LinearMap.IsSymmetric.trace_newtonTensor_comp`,
  `LinearMap.IsSymmetric.sum_inner_newtonTensor_eq_mixedDiscriminant`: basis-free trace and
  orthonormal Hilbert–Schmidt pairing of `newtonTensor k T` with any endomorphism `M` in terms of
  `LinearMap.mixedDiscriminant`.
- `LinearMap.IsSymmetric.trace_comp_newtonTensor`,
  `LinearMap.IsSymmetric.trace_newtonTensor_succ`,
  `LinearMap.IsSymmetric.trace_sq_comp_newtonTensor`: Euler, trace, and quadratic contraction
  identities.
- `LinearMap.IsSymmetric.elemSymm_pos_of_pos`,
  `LinearMap.IsSymmetric.newtonTensor_pos_of_pos`,
  `LinearMap.IsSymmetric.comp_newtonTensor_pos_of_pos`: strict positivity on symmetric strictly
  positive definite endomorphisms.
- `LinearMap.elemSymm_newtonTensor_fin_two_pos_witness`,
  `LinearMap.elemSymm_newtonTensor_fin_two_indefinite_witness`: concrete `[Nontrivial]` positive
  definite and indefinite sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Mohammad N. Ivaki, Emanuel Milman, *Uniqueness of solutions to a class of isotropic curvature
  problems*, arXiv:2304.12839 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix

/-! ### Combinatorial and diagonal-matrix mixed-discriminant helpers -/

section Helpers

private lemma sum_powersetCard_succ_insert_prod {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∉ s) (f : ι → ℝ) (k : ℕ) :
    ∑ J ∈ (insert i s).powersetCard (k + 1), ∏ j ∈ J, f j =
      (∑ J ∈ s.powersetCard (k + 1), ∏ j ∈ J, f j) +
        f i * ∑ J ∈ s.powersetCard k, ∏ j ∈ J, f j := by
  rw [Finset.powersetCard_succ_insert hi, Finset.sum_union, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun J hJ ↦
      Finset.prod_insert fun h ↦ hi ((Finset.mem_powersetCard.mp hJ).1 h)
  · intro J₁ hJ₁ J₂ hJ₂ h_eq
    have hi₁ : i ∉ J₁ := fun h ↦ hi ((Finset.mem_powersetCard.mp hJ₁).1 h)
    have hi₂ : i ∉ J₂ := fun h ↦ hi ((Finset.mem_powersetCard.mp hJ₂).1 h)
    simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using congrArg (·.erase i) h_eq
  · rw [Finset.disjoint_left]
    rintro J hJ₁ hJ₂
    rcases Finset.mem_image.mp hJ₂ with ⟨I, _, rfl⟩
    exact hi ((Finset.mem_powersetCard.mp hJ₁).1 (Finset.mem_insert_self i I))

private lemma sum_powersetCard_erase_add_mul {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (f : ι → ℝ) (k : ℕ) :
    ∑ J ∈ s.powersetCard (k + 1), ∏ j ∈ J, f j =
      (∑ J ∈ (s.erase i).powersetCard (k + 1), ∏ j ∈ J, f j) +
        f i * ∑ J ∈ (s.erase i).powersetCard k, ∏ j ∈ J, f j := by
  conv_lhs => rw [← Finset.insert_erase hi]
  exact sum_powersetCard_succ_insert_prod (Finset.notMem_erase i s) f k

private lemma sum_mul_sum_erase_powersetCard {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) (k : ℕ) :
    ∑ i ∈ s, f i * (∑ J ∈ (s.erase i).powersetCard k, ∏ j ∈ J, f j) =
      ((k + 1 : ℕ) : ℝ) * ∑ J ∈ s.powersetCard (k + 1), ∏ j ∈ J, f j := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_sigma s (fun i ↦ (s.erase i).powersetCard k)
    (fun p ↦ f p.1 * ∏ j ∈ p.2, f j)]
  have hbij :
      ∑ p ∈ s.sigma (fun i ↦ (s.erase i).powersetCard k), f p.1 * (∏ j ∈ p.2, f j) =
        ∑ q ∈ (s.powersetCard (k + 1)).sigma (fun K ↦ K), ∏ j ∈ q.1, f j := by
    refine Finset.sum_bij (fun p _ ↦ ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
    · rintro ⟨i, J⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨his, hJ⟩
      rcases Finset.mem_powersetCard.mp hJ with ⟨hJs, hJcard⟩
      have hiJ : i ∉ J := fun h ↦ Finset.notMem_erase i s (hJs h)
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset_iff.mpr ⟨his, hJs.trans (Finset.erase_subset i s)⟩,
          by rw [Finset.card_insert_of_notMem hiJ, hJcard]⟩, Finset.mem_insert_self i J⟩
    · rintro ⟨i₁, J₁⟩ hp₁ ⟨i₂, J₂⟩ hp₂ h_eq
      obtain rfl : i₁ = i₂ := congrArg Sigma.snd h_eq
      have hi₁ : i₁ ∉ J₁ := fun h ↦
        Finset.notMem_erase i₁ s ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₁).2).1 h)
      have hi₂ : i₁ ∉ J₂ := fun h ↦
        Finset.notMem_erase i₁ s ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp₂).2).1 h)
      have hJ : J₁ = J₂ := by
        simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using
          congrArg (·.erase i₁) (congrArg Sigma.fst h_eq)
      exact Sigma.ext rfl (heq_of_eq hJ)
    · rintro ⟨K, i⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨hK, hiK⟩
      rcases Finset.mem_powersetCard.mp hK with ⟨hKs, hKcard⟩
      refine ⟨⟨i, K.erase i⟩, Finset.mem_sigma.mpr ⟨hKs hiK, Finset.mem_powersetCard.mpr
        ⟨Finset.erase_subset_erase i hKs,
          by rw [Finset.card_erase_of_mem hiK, hKcard, Nat.add_sub_cancel]⟩⟩,
        Sigma.ext (Finset.insert_erase hiK) HEq.rfl⟩
    · rintro ⟨i, J⟩ hp
      have hiJ : i ∉ J := fun h ↦
        Finset.notMem_erase i s ((Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2).1 h)
      exact (Finset.prod_insert hiJ).symm
  rw [hbij, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  dsimp only
  rw [Finset.sum_const, (Finset.mem_powersetCard.mp hK).2, nsmul_eq_mul]

private lemma diagonal_eq_sum_single' {m : ℕ} (d : Fin m → ℝ) :
    Matrix.diagonal d = ∑ j : Fin m, d j • Matrix.single j j (1 : ℝ) := by
  ext r c
  simp only [Matrix.diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.single, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · simp only [hrc, ↓reduceIte]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    by_cases hj : j = r
    · subst hj; simp [hrc]
    · simp [hj]

private lemma matrix_mixedDiscriminant_update_single {m : ℕ}
    (A : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (j : Fin (m + 1)) :
    Matrix.mixedDiscriminant (Function.update A 0 (Matrix.single j j 1)) =
      (1 / ((m + 1 : ℕ) : ℝ)) *
        Matrix.mixedDiscriminant
          (fun i : Fin m ↦
            (A i.succ).submatrix (Equiv.swap 0 j ∘ Fin.succ) (Equiv.swap 0 j ∘ Fin.succ)) := by
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 j
  rw [← Matrix.mixedDiscriminant_submatrix_equiv _ e]
  have hfun :
      (fun i ↦ (Function.update A 0 (Matrix.single j j 1) i).submatrix e e) =
        Function.update (fun i ↦ (A i).submatrix e e) 0 (Matrix.single 0 0 1) := by
    funext i
    by_cases hi : i = 0
    · subst hi
      have hsw : ∀ x : Fin (m + 1), j = Equiv.swap 0 j x ↔ x = 0 := fun x ↦
        ⟨fun h ↦ by simpa using congrArg (Equiv.swap 0 j) h.symm, fun h ↦ by simp [h]⟩
      ext r c
      simp only [Function.update_self, e, Matrix.single, Matrix.submatrix_apply, Matrix.of_apply,
        hsw]
      grind
    · simp [Function.update_of_ne hi]
  rw [hfun, Matrix.mixedDiscriminant_update_single_zero]
  rfl

private lemma matrix_mixedDiscriminant_update_zero_diag {m : ℕ}
    {B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hB : ∀ i : Fin (m + 1), i ≠ 0 → ∀ r c : Fin (m + 1), r ≠ c → B i r c = 0)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    Matrix.mixedDiscriminant (Function.update B 0 M) =
      Matrix.mixedDiscriminant (Function.update B 0 (Matrix.diagonal M.diag)) := by
  rw [Matrix.mixedDiscriminant_eq_sum_perm, Matrix.mixedDiscriminant_eq_sum_perm]
  congr 1
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsingle : ∀ X : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ,
      ∑ σ : Equiv.Perm (Fin (m + 1)),
          (Equiv.Perm.sign σ : ℝ) * ∏ r : Fin (m + 1), (Function.update B 0 X (τ r)) (σ r) r =
        ∏ r : Fin (m + 1), (Function.update B 0 X (τ r)) r r := by
    intro X
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (m + 1)))]
    · simp
    · intro σ _ hσ
      have hex : ∃ r : Fin (m + 1), r ≠ τ.symm 0 ∧ σ r ≠ r := by
        by_contra h; push Not at h
        refine hσ (Equiv.ext fun r ↦ ?_)
        by_cases hr : r = τ.symm 0
        · subst hr; by_contra hne; exact hne (σ.injective (h (σ (τ.symm 0)) hne))
        · exact h r hr
      rcases hex with ⟨r, hr0, hσr⟩
      have hτr : τ r ≠ 0 := fun h ↦ hr0 (τ.injective (h.trans (τ.apply_symm_apply 0).symm))
      rw [Finset.prod_eq_zero (Finset.mem_univ r)
        (by rw [Function.update_of_ne hτr]; exact hB (τ r) hτr (σ r) r hσr), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsingle M, hsingle (Matrix.diagonal M.diag)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  by_cases hτr : τ r = 0 <;> simp [hτr, Function.update_of_ne]

private lemma univ_map_swap_succ {m : ℕ} (j : Fin (m + 1)) :
    (Finset.univ : Finset (Fin m)).map
        ⟨Equiv.swap 0 j ∘ Fin.succ,
          (Equiv.swap 0 j).injective.comp (Fin.succ_injective m)⟩ =
      (Finset.univ : Finset (Fin (m + 1))).erase j := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
    Function.Embedding.coeFn_mk, Function.comp_apply, ne_eq]
  constructor
  · rintro ⟨y, rfl⟩ h
    have h0 := congrArg (Equiv.swap 0 j) h
    rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at h0
    exact Fin.succ_ne_zero y h0
  · intro hxj
    have h0 : Equiv.swap 0 j x ≠ 0 := fun h ↦ hxj (by
      have h' := congrArg (Equiv.swap 0 j) h
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at h')
    obtain ⟨y, hy⟩ := Fin.eq_succ_of_ne_zero h0
    exact ⟨y, by have h'' := congrArg (Equiv.swap 0 j) hy.symm; rwa [Equiv.swap_apply_self] at h''⟩

private lemma sum_powersetCard_erase_eq_map {m : ℕ} (j : Fin (m + 1))
    (lam : Fin (m + 1) → ℝ) (r : ℕ) :
    ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
        ∏ y ∈ I, lam (Equiv.swap 0 j y.succ) =
      ∑ J ∈ ((Finset.univ : Finset (Fin (m + 1))).erase j).powersetCard r, ∏ x ∈ J, lam x := by
  let f : Fin m ↪ Fin (m + 1) :=
    ⟨Equiv.swap 0 j ∘ Fin.succ, (Equiv.swap 0 j).injective.comp (Fin.succ_injective m)⟩
  rw [← univ_map_swap_succ j, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  change (∏ y ∈ I, lam (f y)) = ∏ x ∈ I.map f, lam x
  rw [Finset.prod_map]

private lemma matrix_mixedDiscriminant_cofactor_step {m k' : ℕ}
    (ih : ∀ d : Fin m → ℝ,
      ((m.choose k' : ℕ) : ℝ) *
          Matrix.mixedDiscriminant (fun i : Fin m ↦ if i.val < k' then Matrix.diagonal d else 1) =
        ∑ I ∈ (Finset.univ : Finset (Fin m)).powersetCard k', ∏ y ∈ I, d y)
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (lam : Fin (m + 1) → ℝ) :
    ((k' + 1 : ℕ) : ℝ) * (((m + 1).choose (k' + 1) : ℕ) : ℝ) *
        Matrix.mixedDiscriminant
          (fun i : Fin (m + 1) ↦
            if i.val = 0 then M else if i.val < k' + 1 then Matrix.diagonal lam else 1) =
      ∑ j : Fin (m + 1),
        M j j *
          ∑ J ∈ ((Finset.univ : Finset (Fin (m + 1))).erase j).powersetCard k',
            ∏ x ∈ J, lam x := by
  let B : Fin (m + 1) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun i ↦ if i.val < k' + 1 then Matrix.diagonal lam else 1
  have htuple :
      (fun i : Fin (m + 1) ↦
          if i.val = 0 then M else if i.val < k' + 1 then Matrix.diagonal lam else 1) =
        Function.update B 0 M := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [B]
    · simp [B, hi, show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]
  have hB_diag : ∀ i : Fin (m + 1), i ≠ 0 → ∀ r c : Fin (m + 1), r ≠ c → B i r c = 0 := by
    intro i _ r c hrc; dsimp only [B]; split_ifs
    · exact Matrix.diagonal_apply_ne _ hrc
    · exact Matrix.one_apply_ne hrc
  rw [htuple, matrix_mixedDiscriminant_update_zero_diag hB_diag M,
    diagonal_eq_sum_single' M.diag, Matrix.mixedDiscriminant_update_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mixedDiscriminant_update_smul, matrix_mixedDiscriminant_update_single]
  have hsub : ∀ i : Fin m,
      (B i.succ).submatrix (Equiv.swap 0 j ∘ Fin.succ) (Equiv.swap 0 j ∘ Fin.succ) =
        if i.val < k' then Matrix.diagonal (lam ∘ (Equiv.swap 0 j ∘ Fin.succ)) else 1 := by
    intro i
    have hlt : (i.succ.val < k' + 1) ↔ (i.val < k') := by simp [Fin.val_succ]
    dsimp only [B]; rw [if_congr hlt rfl rfl]; split_ifs
    · ext r c; simp [Matrix.diagonal_apply]
    · ext r c; simp [Matrix.one_apply]
  simp_rw [hsub]
  have hchoose :
      ((k' + 1 : ℕ) : ℝ) * (((m + 1).choose (k' + 1) : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) =
        ((m.choose k' : ℕ) : ℝ) := by
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcast :
        (((m + 1).choose (k' + 1) : ℕ) : ℝ) * ((k' + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * ((m.choose k' : ℕ) : ℝ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m k').symm
    field_simp [hm1]; linarith
  calc
    ((k' + 1 : ℕ) : ℝ) * (((m + 1).choose (k' + 1) : ℕ) : ℝ) *
        (M.diag j * ((1 / ((m + 1 : ℕ) : ℝ)) * Matrix.mixedDiscriminant
          (fun i : Fin m ↦
            if i.val < k' then Matrix.diagonal (lam ∘ (Equiv.swap 0 j ∘ Fin.succ)) else 1)))
        = M j j * ((((k' + 1 : ℕ) : ℝ) * (((m + 1).choose (k' + 1) : ℕ) : ℝ) *
            (1 / ((m + 1 : ℕ) : ℝ))) * Matrix.mixedDiscriminant
              (fun i : Fin m ↦
                if i.val < k' then Matrix.diagonal (lam ∘
                    (Equiv.swap 0 j ∘ Fin.succ)) else 1)) := by
          simp only [Matrix.diag_apply]; ring
    _ = M j j * ∑ J ∈ ((Finset.univ : Finset (Fin (m + 1))).erase j).powersetCard k',
          ∏ x ∈ J, lam x := by
          rw [hchoose, ih (lam ∘ (Equiv.swap 0 j ∘ Fin.succ)), ← sum_powersetCard_erase_eq_map]
          rfl

private lemma matrix_mixedDiscriminant_diagonal_ite :
    ∀ {m k : ℕ}, k ≤ m → ∀ lam : Fin m → ℝ,
      ((m.choose k : ℕ) : ℝ) *
          Matrix.mixedDiscriminant
            (fun i : Fin m ↦ if i.val < k then Matrix.diagonal lam else 1) =
        ∑ J ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ j ∈ J, lam j
  | 0, k, hk, _ => by obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | m + 1, 0, _, _ => by simp
  | m + 1, k' + 1, hk, lam => by
    have hk' : k' ≤ m := Nat.le_of_succ_le_succ hk
    have hstep := matrix_mixedDiscriminant_cofactor_step
      (fun d ↦ matrix_mixedDiscriminant_diagonal_ite hk' d) (Matrix.diagonal lam) lam
    have hite :
        (fun i : Fin (m + 1) ↦
            if i.val = 0 then Matrix.diagonal lam else
              if i.val < k' + 1 then Matrix.diagonal lam else 1) =
          fun i : Fin (m + 1) ↦ if i.val < k' + 1 then Matrix.diagonal lam else 1 := by
      funext i; by_cases hi0 : i.val = 0 <;> simp [hi0]
    simp only [hite, Matrix.diagonal_apply_eq] at hstep
    rw [sum_mul_sum_erase_powersetCard] at hstep
    have hk1_ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hk1_ne (by linarith)

private lemma matrix_mixedDiscriminant_if_zero_diagonal {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m)
    (M : Matrix (Fin m) (Fin m) ℝ) (lam : Fin m → ℝ) :
    (k : ℝ) * ((m.choose k : ℕ) : ℝ) *
        Matrix.mixedDiscriminant
          (fun i : Fin m ↦ if i.val = 0 then M else if i.val < k then Matrix.diagonal lam else 1) =
      ∑ j : Fin m,
        M j j * ∑ J ∈ ((Finset.univ : Finset (Fin m)).erase j).powersetCard (k - 1),
          ∏ x ∈ J, lam x := by
  cases m with
  | zero => omega
  | succ m' =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hk' : k' ≤ m' := Nat.le_of_succ_le_succ hkm
    simpa using matrix_mixedDiscriminant_cofactor_step
      (fun d ↦ matrix_mixedDiscriminant_diagonal_ite hk' d) M lam

end Helpers

namespace LinearMap

/-! ### Elementary symmetric functions and Newton tensors on real vector spaces -/

section VectorSpace

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- The `k`-th elementary symmetric function `σ_k(T)` of an endomorphism `T` of a real vector space
`W`, defined via the coordinate-free mixed discriminant as
`(finrank ℝ W).choose k * D(T, ..., T, id, ..., id)` with `k` copies of `T` and
`finrank ℝ W - k` copies of `LinearMap.id` for `k ≤ finrank ℝ W`, and `0` for `finrank ℝ W < k`. -/
def elemSymm (k : ℕ) (T : W →ₗ[ℝ] W) : ℝ :=
  if k ≤ Module.finrank ℝ W then
    ((Module.finrank ℝ W).choose k : ℝ) *
      LinearMap.mixedDiscriminant
        (fun i : Fin (Module.finrank ℝ W) ↦ if i.val < k then T else LinearMap.id)
  else 0

/-- Definitional unfolding of `LinearMap.elemSymm`. -/
theorem elemSymm_def (k : ℕ) (T : W →ₗ[ℝ] W) :
    elemSymm k T =
      if k ≤ Module.finrank ℝ W then
        ((Module.finrank ℝ W).choose k : ℝ) *
          LinearMap.mixedDiscriminant
            (fun i : Fin (Module.finrank ℝ W) ↦ if i.val < k then T else LinearMap.id)
      else 0 := by
  rfl

/-- Mixed-discriminant formula for `LinearMap.elemSymm k T` when `k ≤ Module.finrank ℝ W`. -/
theorem elemSymm_of_le {k : ℕ} (hk : k ≤ Module.finrank ℝ W) (T : W →ₗ[ℝ] W) :
    elemSymm k T =
      ((Module.finrank ℝ W).choose k : ℝ) *
        LinearMap.mixedDiscriminant
          (fun i : Fin (Module.finrank ℝ W) ↦ if i.val < k then T else LinearMap.id) := by
  simp [elemSymm_def, hk]

/-- For `Module.finrank ℝ W < k`, `LinearMap.elemSymm k T` vanishes. -/
@[simp, grind =]
theorem elemSymm_of_gt {k : ℕ} (hk : Module.finrank ℝ W < k) (T : W →ₗ[ℝ] W) :
    elemSymm k T = 0 := by
  simp [elemSymm_def, Nat.not_le.mpr hk]

/-- The `k`-th Newton tensor (or cofactor endomorphism) `S_k(T)` of an endomorphism `T` of a real
vector space `W`, defined recursively by `newtonTensor 0 T = 0` and
`newtonTensor (k + 1) T = elemSymm k T • LinearMap.id - T ∘ₗ newtonTensor k T`. -/
def newtonTensor : ℕ → (W →ₗ[ℝ] W) → (W →ₗ[ℝ] W)
  | 0, _ => 0
  | k + 1, T => elemSymm k T • LinearMap.id - T ∘ₗ newtonTensor k T

/-- Definitional case split of `LinearMap.newtonTensor`. -/
theorem newtonTensor_def (k : ℕ) (T : W →ₗ[ℝ] W) :
    newtonTensor k T =
      match k with
      | 0 => 0
      | k + 1 => elemSymm k T • LinearMap.id - T ∘ₗ newtonTensor k T := by
  cases k <;> rfl

/-- Base case `newtonTensor 0 T = 0`. -/
@[simp, grind =]
theorem newtonTensor_zero (T : W →ₗ[ℝ] W) : newtonTensor 0 T = 0 := by
  rfl

/-- Recursive step `newtonTensor (k + 1) T = elemSymm k T • id - T ∘ₗ newtonTensor k T`. -/
theorem newtonTensor_succ (k : ℕ) (T : W →ₗ[ℝ] W) :
    newtonTensor (k + 1) T = elemSymm k T • LinearMap.id - T ∘ₗ newtonTensor k T := by
  rfl

/-- Every endomorphism `T` commutes with all of its Newton tensors `newtonTensor k T`. -/
theorem commute_newtonTensor (k : ℕ) (T : W →ₗ[ℝ] W) :
    T ∘ₗ newtonTensor k T = newtonTensor k T ∘ₗ T := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : T ∘ₗ (T ∘ₗ newtonTensor k T) = (T ∘ₗ newtonTensor k T) ∘ₗ T :=
      (congrArg (T ∘ₗ ·) ih).trans (comp_assoc T (newtonTensor k T) T).symm
    rw [newtonTensor_succ, comp_sub, sub_comp, comp_smul, smul_comp, comp_id, id_comp, hstep]

/-- Similarity invariance of `LinearMap.elemSymm` under conjugation by a linear equivalence
`e : W ≃ₗ[ℝ] W'`. -/
theorem elemSymm_conj {W' : Type*} [AddCommGroup W'] [Module ℝ W']
    (e : W ≃ₗ[ℝ] W') (k : ℕ) (T : W →ₗ[ℝ] W) :
    elemSymm k (e.conj T) = elemSymm k T := by
  have hm : Module.finrank ℝ W' = Module.finrank ℝ W := e.symm.finrank_eq
  rw [elemSymm_def, elemSymm_def]
  split_ifs with hk' hk
  · rw [LinearMap.mixedDiscriminant_def, LinearMap.mixedDiscriminant_def]
    have hchoose : ((Module.finrank ℝ W').choose k : ℝ) = ((Module.finrank ℝ W).choose k : ℝ) := by
      rw [hm]
    have hfac :
        (1 / ((Module.finrank ℝ W').factorial : ℝ)) =
          1 / ((Module.finrank ℝ W).factorial : ℝ) := by rw [hm]
    rw [hchoose, hfac]
    congr 2
    let φ : Fin (Module.finrank ℝ W') ≃ Fin (Module.finrank ℝ W) := finCongr hm
    rw [← Equiv.sum_comp (Equiv.finsetCongr φ.symm)]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    have hpow :
        (-1 : ℝ) ^ (Module.finrank ℝ W' - (Equiv.finsetCongr φ.symm I).card) =
          (-1 : ℝ) ^ (Module.finrank ℝ W - I.card) := by simp [Equiv.finsetCongr_apply, hm]
    rw [hpow]
    congr 1
    have hsum :
        (∑ i ∈ Equiv.finsetCongr φ.symm I,
            if i.val < k then e.conj T else (LinearMap.id : W' →ₗ[ℝ] W')) =
          e.conj (∑ j ∈ I, if j.val < k then T else (LinearMap.id : W →ₗ[ℝ] W)) := by
      rw [map_sum]
      refine Finset.sum_equiv φ (fun i ↦ by simp [Equiv.finsetCongr_apply]) fun i _ ↦ ?_
      have hval : (φ i).val = i.val := rfl
      rw [hval]
      split_ifs
      · rfl
      · exact (LinearEquiv.conj_id e).symm
    rw [hsum, LinearEquiv.conj_apply, comp_assoc, LinearMap.det_conj]
  · omega
  · omega
  · rfl

variable [FiniteDimensional ℝ W]

/-- On a finite-dimensional real vector space, `elemSymm 0 T = 1`. -/
@[simp, grind =]
theorem elemSymm_zero (T : W →ₗ[ℝ] W) : elemSymm 0 T = 1 := by
  rw [elemSymm_of_le (Nat.zero_le _)]; simp

/-- The first elementary symmetric function `elemSymm 1 T` equals `LinearMap.trace ℝ W T`. -/
theorem elemSymm_one (T : W →ₗ[ℝ] W) : elemSymm 1 T = LinearMap.trace ℝ W T := by
  by_cases hm : 1 ≤ Module.finrank ℝ W
  · rw [elemSymm_of_le hm, Nat.choose_one_right]
    let i₀ : Fin (Module.finrank ℝ W) := ⟨0, hm⟩
    have hfun :
        (fun i : Fin (Module.finrank ℝ W) ↦ if i.val < 1 then T else LinearMap.id) =
          Function.update
            (fun _ : Fin (Module.finrank ℝ W) ↦ (LinearMap.id : W →ₗ[ℝ] W)) i₀ T := by
      funext i
      by_cases hi : i = i₀
      · subst hi; simp [i₀]
      · simp [hi, show ¬ (i.val < 1) from fun h ↦ hi (Fin.ext (Nat.lt_one_iff.mp h))]
    have hm_ne : (Module.finrank ℝ W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hfun, LinearMap.mixedDiscriminant_update_id]
    field_simp [hm_ne]
  · have hm0 : Module.finrank ℝ W = 0 := by omega
    rw [elemSymm_of_gt (by omega : Module.finrank ℝ W < 1)]
    rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ W) T]
    exact (Finset.sum_eq_zero fun i _ ↦ (Fin.elim0 (hm0 ▸ i))).symm

/-- The top elementary symmetric function `elemSymm (Module.finrank ℝ W) T` equals
`LinearMap.det T`. -/
theorem elemSymm_finrank (T : W →ₗ[ℝ] W) :
    elemSymm (Module.finrank ℝ W) T = LinearMap.det T := by
  rw [elemSymm_of_le le_rfl, Nat.choose_self, Nat.cast_one, one_mul]
  have hfun :
      (fun i : Fin (Module.finrank ℝ W) ↦
          if i.val < Module.finrank ℝ W then T else LinearMap.id) = fun _ ↦ T := by
    funext i; simp [i.isLt]
  rw [hfun, LinearMap.mixedDiscriminant_const]

/-- On a finite-dimensional space, `elemSymm k LinearMap.id = (finrank ℝ W).choose k`. -/
@[simp]
theorem elemSymm_id (k : ℕ) :
    elemSymm k (LinearMap.id : W →ₗ[ℝ] W) = ((Module.finrank ℝ W).choose k : ℝ) := by
  by_cases hk : k ≤ Module.finrank ℝ W
  · rw [elemSymm_of_le hk]; simp
  · rw [elemSymm_of_gt (Nat.lt_of_not_ge hk),
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hk), Nat.cast_zero]

private lemma mixedDiscriminant_ite_smul_end (S : Finset (Fin (Module.finrank ℝ W)))
    (c : ℝ) (T : W →ₗ[ℝ] W) (A : Fin (Module.finrank ℝ W) → W →ₗ[ℝ] W) :
    LinearMap.mixedDiscriminant (fun i ↦ if i ∈ S then c • T else A i) =
      c ^ S.card * LinearMap.mixedDiscriminant (fun i ↦ if i ∈ S then T else A i) := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp
  | insert a s ha ih =>
    have hins (X : W →ₗ[ℝ] W) : (fun i ↦ if i ∈ insert a s then X else A i) =
        Function.update (fun i ↦ if i ∈ s then X else A i) a X := by
      funext i; by_cases hi : i = a <;> simp [hi]
    have hupd (X : W →ₗ[ℝ] W) : Function.update (fun i ↦ if i ∈ s then X else A i) a T =
        fun i ↦ if i ∈ s then X else Function.update A a T i := by
      funext i; by_cases hi : i = a
      · subst hi; simp [ha]
      · simp [Function.update_of_ne hi]
    rw [Finset.card_insert_of_notMem ha, pow_succ', hins (c • T), hins T,
      LinearMap.mixedDiscriminant_update_smul, mul_assoc, hupd (c • T), hupd T,
      ih (Function.update A a T)]

/-- Scaling homogeneity of degree `k` for `LinearMap.elemSymm`. -/
theorem elemSymm_smul (k : ℕ) (c : ℝ) (T : W →ₗ[ℝ] W) :
    elemSymm k (c • T) = c ^ k * elemSymm k T := by
  by_cases hk : k ≤ Module.finrank ℝ W
  · rw [elemSymm_of_le hk, elemSymm_of_le hk]
    let S : Finset (Fin (Module.finrank ℝ W)) :=
      Finset.univ.filter (fun i : Fin (Module.finrank ℝ W) ↦ i.val < k)
    have hcard : S.card = k := by
      have hbij : S.card = (Finset.range k).card := by
        refine Finset.card_bij (fun i _ ↦ i.val)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun r hr ↦ ?_
        have hrk : r < k := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_of_lt_of_le hrk hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrk⟩, rfl⟩
      rw [hbij, Finset.card_range]
    have hrew : ∀ X : W →ₗ[ℝ] W,
        (fun i : Fin (Module.finrank ℝ W) ↦ if i.val < k then X else LinearMap.id) =
          fun i ↦ if i ∈ S then X else LinearMap.id := fun X ↦ by funext i; simp [S]
    rw [hrew (c • T), hrew T, mixedDiscriminant_ite_smul_end, hcard]; ring
  · rw [elemSymm_of_gt (Nat.lt_of_not_ge hk), elemSymm_of_gt (Nat.lt_of_not_ge hk), mul_zero]

/-- On a finite-dimensional real vector space, `newtonTensor 1 T = LinearMap.id`. -/
@[simp, grind =]
theorem newtonTensor_one (T : W →ₗ[ℝ] W) : newtonTensor 1 T = LinearMap.id := by
  rw [newtonTensor_succ, newtonTensor_zero, elemSymm_zero, one_smul, comp_zero, sub_zero]

/-- The second Newton tensor `newtonTensor 2 T` equals `trace T • id - T`. -/
theorem newtonTensor_two (T : W →ₗ[ℝ] W) :
    newtonTensor 2 T = LinearMap.trace ℝ W T • LinearMap.id - T := by
  rw [newtonTensor_succ, newtonTensor_one, elemSymm_one, comp_id]

end VectorSpace

/-! ### Spectral, pairing, trace, and positivity identities on inner product spaces -/

section InnerProduct

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- For a symmetric endomorphism `T`, every Newton tensor `newtonTensor k T` is symmetric. -/
theorem IsSymmetric.newtonTensor {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric) (k : ℕ) :
    (LinearMap.newtonTensor k T).IsSymmetric := by
  induction k with
  | zero => rw [newtonTensor_zero]; exact IsSymmetric.zero
  | succ k ih =>
    rw [newtonTensor_succ]
    refine (IsSymmetric.id.smul (by simp)).sub fun x y ↦ ?_
    calc
      ⟪(T ∘ₗ LinearMap.newtonTensor k T) x, y⟫_ℝ
          = ⟪LinearMap.newtonTensor k T x, T y⟫_ℝ := hT _ y
      _ = ⟪x, LinearMap.newtonTensor k T (T y)⟫_ℝ := ih x (T y)
      _ = ⟪x, (T ∘ₗ LinearMap.newtonTensor k T) y⟫_ℝ := by
            rw [← LinearMap.comp_apply, ← commute_newtonTensor]

/-- In any finite orthonormal eigenbasis `b` of `W` with `T (b i) = lam i • b i`, `elemSymm k T`
equals the `k`-th elementary symmetric sum of the eigenvalues `lam`. -/
theorem elemSymm_eq_sum_powersetCard_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {T : W →ₗ[ℝ] W} {lam : ι → ℝ}
    (hb : ∀ i : ι, T (b i) = lam i • b i) (k : ℕ) :
    elemSymm k T = ∑ J ∈ (Finset.univ : Finset ι).powersetCard k, ∏ j ∈ J, lam j := by
  have hm : Fintype.card ι = Module.finrank ℝ W := (Module.finrank_eq_card_basis b.toBasis).symm
  by_cases hk : k ≤ Module.finrank ℝ W
  · rw [elemSymm_of_le hk]
    let e : ι ≃ Fin (Module.finrank ℝ W) := Fintype.equivOfCardEq (by simp [hm])
    let b' : Module.Basis (Fin (Module.finrank ℝ W)) ℝ W := b.toBasis.reindex e
    rw [LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant b']
    have hmat_T : LinearMap.toMatrix b' b' T = Matrix.diagonal (lam ∘ e.symm) := by
      classical
      ext r c
      rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
      have hbc : b' c = b (e.symm c) := by simp [b']
      rw [hbc, hb (e.symm c), ← hbc, map_smul, b'.repr_self, Finsupp.smul_single, smul_eq_mul,
        mul_one, Finsupp.single_apply]
      by_cases hrc : r = c
      · subst hrc; simp
      · simp [hrc]
    have htuple :
        (fun i : Fin (Module.finrank ℝ W) ↦
            LinearMap.toMatrix b' b' (if i.val < k then T else LinearMap.id)) =
          fun i ↦ if i.val < k then Matrix.diagonal (lam ∘ e.symm) else 1 := by
      funext i; split_ifs
      · exact hmat_T
      · exact LinearMap.toMatrix_id b'
    rw [htuple, matrix_mixedDiscriminant_diagonal_ite hk (lam ∘ e.symm)]
    have huniv :
        (Finset.univ : Finset (Fin (Module.finrank ℝ W))) =
          (Finset.univ : Finset ι).map e.toEmbedding := by ext x; simp
    rw [huniv, Finset.powersetCard_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change (∏ r ∈ J.map e.toEmbedding, lam (e.symm r)) = ∏ j ∈ J, lam j
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun j _ ↦ by simp
  · have hlt : (Finset.univ : Finset ι).card < k := by
      rw [Finset.card_univ, hm]; exact Nat.lt_of_not_ge hk
    rw [elemSymm_of_gt (Nat.lt_of_not_ge hk), Finset.powersetCard_eq_empty.mpr hlt,
      Finset.sum_empty]

private lemma newtonTensor_succ_apply_of_orthonormalBasis {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {T : W →ₗ[ℝ] W} {lam : ι → ℝ}
    (hb : ∀ i : ι, T (b i) = lam i • b i) (k : ℕ) (i : ι) :
    newtonTensor (k + 1) T (b i) =
      (∑ J ∈ ((Finset.univ : Finset ι).erase i).powersetCard k, ∏ j ∈ J, lam j) • b i := by
  have : FiniteDimensional ℝ W := Module.Finite.of_basis b.toBasis
  induction k with
  | zero => simp
  | succ k ih =>
    rw [newtonTensor_succ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.comp_apply, ih, map_smul, hb i, smul_smul,
      elemSymm_eq_sum_powersetCard_of_orthonormalBasis b hb (k + 1),
      sum_powersetCard_erase_add_mul (Finset.mem_univ i) lam k, ← sub_smul, mul_comm]
    simp

/-- In any finite orthonormal eigenbasis `b` of `W` with `T (b i) = lam i • b i`, for every `1 ≤ k`
the Newton tensor `newtonTensor k T` acts diagonally on `b i` with eigenvalue equal to the
`(k - 1)`-th elementary symmetric sum of `{lam j | j ≠ i}`. -/
theorem newtonTensor_apply_of_orthonormalBasis {ι : Type*} [DecidableEq ι] [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {T : W →ₗ[ℝ] W} {lam : ι → ℝ}
    (hb : ∀ i : ι, T (b i) = lam i • b i) {k : ℕ} (hk : 1 ≤ k) (i : ι) :
    newtonTensor k T (b i) =
      (∑ J ∈ ((Finset.univ : Finset ι).erase i).powersetCard (k - 1), ∏ j ∈ J, lam j) • b i := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa using newtonTensor_succ_apply_of_orthonormalBasis b hb k' i

private lemma inner_eq_sum_orthonormalBasis_diag {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {S : W →ₗ[ℝ] W} {μ : ι → ℝ}
    (hS : ∀ i : ι, S (b i) = μ i • b i) (x y : W) :
    ⟪x, S y⟫_ℝ = ∑ i : ι, μ i * b.repr x i * b.repr y i := by
  have hSy : S y = ∑ i : ι, (μ i * b.repr y i) • b i := by
    conv_lhs => rw [← b.sum_repr y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hS i, smul_smul, mul_comm]
  have hrepr_Sy : ∀ i : ι, b.repr (S y) i = μ i * b.repr y i := by
    intro i
    rw [b.repr_apply_apply, hSy, inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_mul_norm, b.orthonormal.1 i, mul_one,
        mul_one]
    · intro j _ hji; rw [real_inner_smul_right, b.orthonormal.2 (Ne.symm hji), mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [← b.repr.inner_map_map x (S y), EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hrepr_Sy i]; ring

private lemma inner_pos_of_orthonormalBasis_diag_pos {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ W) {S : W →ₗ[ℝ] W} {μ : ι → ℝ}
    (hS : ∀ i : ι, S (b i) = μ i • b i) (hμ : ∀ i : ι, 0 < μ i) {v : W} (hv : v ≠ 0) :
    0 < ⟪v, S v⟫_ℝ := by
  rw [inner_eq_sum_orthonormalBasis_diag b hS v v]
  have hex : ∃ i : ι, b.repr v i ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv (b.repr.injective (by ext i; simp [hall i]))
  rcases hex with ⟨i₀, hi₀⟩
  have hsq : ∀ i : ι, μ i * b.repr v i * b.repr v i = μ i * (b.repr v i) ^ 2 := fun _ ↦ by ring
  simp_rw [hsq]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hμ i).le (sq_nonneg _))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hμ i₀) (sq_pos_of_ne_zero hi₀)⟩

variable [FiniteDimensional ℝ W]

/-- For a symmetric endomorphism `T` and `hn : Module.finrank ℝ W = n`, `elemSymm k T` equals the
`k`-th elementary symmetric sum of `hT.eigenvalues hn`. -/
theorem IsSymmetric.elemSymm_eq_sum_eigenvalues {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ W = n) (k : ℕ) :
    elemSymm k T =
      ∑ J ∈ (Finset.univ : Finset (Fin n)).powersetCard k, ∏ j ∈ J, hT.eigenvalues hn j :=
  elemSymm_eq_sum_powersetCard_of_orthonormalBasis (hT.eigenvectorBasis hn)
    (fun i ↦ hT.apply_eigenvectorBasis hn i) k

/-- For a symmetric endomorphism `T`, `hn : Module.finrank ℝ W = n`, and `1 ≤ k`, `newtonTensor k T`
scales each canonical eigenvector `hT.eigenvectorBasis hn i` by the `(k - 1)`-th elementary
symmetric sum of the remaining eigenvalues. -/
theorem IsSymmetric.newtonTensor_eigenvectorBasis {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    {n : ℕ} (hn : Module.finrank ℝ W = n) {k : ℕ} (hk : 1 ≤ k) (i : Fin n) :
    LinearMap.newtonTensor k T (hT.eigenvectorBasis hn i) =
      (∑ J ∈ ((Finset.univ : Finset (Fin n)).erase i).powersetCard (k - 1),
          ∏ j ∈ J, hT.eigenvalues hn j) •
        hT.eigenvectorBasis hn i :=
  newtonTensor_apply_of_orthonormalBasis (hT.eigenvectorBasis hn)
    (fun j ↦ hT.apply_eigenvectorBasis hn j) hk i

/-- **Cayley–Hamilton vanishing for Newton tensors**: for any symmetric endomorphism `T` and
`Module.finrank ℝ W < k`, `newtonTensor k T = 0`. -/
theorem IsSymmetric.newtonTensor_eq_zero_of_gt {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    {k : ℕ} (hk : Module.finrank ℝ W < k) :
    LinearMap.newtonTensor k T = 0 := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  refine b.toBasis.ext fun i ↦ ?_
  rw [LinearMap.zero_apply, b.coe_toBasis, hT.newtonTensor_eigenvectorBasis rfl (by omega : 1 ≤ k)]
  have hlt : ((Finset.univ : Finset (Fin (Module.finrank ℝ W))).erase i).card < k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hi := i.isLt; omega
  rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.sum_empty, zero_smul]

/-- **Cofactor–determinant identity**: for any symmetric endomorphism `T`,
`T ∘ₗ newtonTensor (Module.finrank ℝ W) T = LinearMap.det T • LinearMap.id`. -/
theorem IsSymmetric.comp_newtonTensor_finrank {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric) :
    T ∘ₗ LinearMap.newtonTensor (Module.finrank ℝ W) T = LinearMap.det T • LinearMap.id := by
  have h0 := hT.newtonTensor_eq_zero_of_gt (Nat.lt_succ_self _)
  rw [newtonTensor_succ, elemSymm_finrank] at h0
  exact (sub_eq_zero.mp h0).symm

/-- **Basis-free trace pairing of Newton tensors with mixed discriminants**: for any symmetric
endomorphism `T`, integer `1 ≤ k ≤ Module.finrank ℝ W`, and endomorphism `M : W →ₗ[ℝ] W`,
`trace(S_k(T) ∘ₗ M) = k * (finrank ℝ W).choose k * D(M, T, ..., T, id, ..., id)` with `k - 1`
copies of `T` and `finrank ℝ W - k` copies of `LinearMap.id`. -/
theorem IsSymmetric.trace_newtonTensor_comp {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ Module.finrank ℝ W) (M : W →ₗ[ℝ] W) :
    LinearMap.trace ℝ W (LinearMap.newtonTensor k T ∘ₗ M) =
      (k : ℝ) * ((Module.finrank ℝ W).choose k : ℝ) *
        LinearMap.mixedDiscriminant
          (fun j : Fin (Module.finrank ℝ W) ↦
            if j.val = 0 then M else if j.val < k then T else LinearMap.id) := by
  let hn : Module.finrank ℝ W = Module.finrank ℝ W := rfl
  let eb := (hT.eigenvectorBasis hn).toBasis
  rw [LinearMap.trace_eq_sum_inner _ (hT.eigenvectorBasis hn),
    LinearMap.mixedDiscriminant_eq_matrix_mixedDiscriminant eb]
  have hmat_T : LinearMap.toMatrix eb eb T = Matrix.diagonal (hT.eigenvalues hn) := by
    simpa [eb] using hT.toMatrix_eigenvectorBasis hn
  have htuple :
      (fun j : Fin (Module.finrank ℝ W) ↦
          LinearMap.toMatrix eb eb (if j.val =
              0 then M else if j.val < k then T else LinearMap.id)) =
        fun j ↦ if j.val = 0 then LinearMap.toMatrix eb eb M
          else if j.val < k then Matrix.diagonal (hT.eigenvalues hn) else 1 := by
    funext j; split_ifs
    · rfl
    · exact hmat_T
    · exact LinearMap.toMatrix_id _
  rw [htuple, matrix_mixedDiscriminant_if_zero_diagonal hk1 hkm _ (hT.eigenvalues hn)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearMap.comp_apply,
    ← (hT.newtonTensor k) (hT.eigenvectorBasis hn i) (M (hT.eigenvectorBasis hn i)),
    hT.newtonTensor_eigenvectorBasis hn hk1 i, real_inner_smul_left]
  have hdiag : LinearMap.toMatrix eb eb M i i =
      ⟪hT.eigenvectorBasis hn i, M (hT.eigenvectorBasis hn i)⟫_ℝ := by
    rw [LinearMap.toMatrix_apply, (hT.eigenvectorBasis hn).coe_toBasis,
      (hT.eigenvectorBasis hn).coe_toBasis_repr_apply, (hT.eigenvectorBasis hn).repr_apply_apply]
  rw [hdiag, mul_comm]

/-- **Hilbert–Schmidt pairing of Newton tensors with mixed discriminants**: in any orthonormal
basis `b : OrthonormalBasis ι ℝ W` (`[Fintype ι]`), for `1 ≤ k ≤ Module.finrank ℝ W` and any
endomorphism `M : W →ₗ[ℝ] W`, the inner-product sum `∑ i, ⟪newtonTensor k T (b i), M (b i)⟫_ℝ`
equals `k * (finrank ℝ W).choose k * D(M, T, ..., T, id, ..., id)`. -/
theorem IsSymmetric.sum_inner_newtonTensor_eq_mixedDiscriminant {T : W →ₗ[ℝ] W}
    (hT : T.IsSymmetric) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ Module.finrank ℝ W)
    (M : W →ₗ[ℝ] W) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ W) :
    ∑ i : ι, ⟪LinearMap.newtonTensor k T (b i), M (b i)⟫_ℝ =
      (k : ℝ) * ((Module.finrank ℝ W).choose k : ℝ) *
        LinearMap.mixedDiscriminant
          (fun j : Fin (Module.finrank ℝ W) ↦
            if j.val = 0 then M else if j.val < k then T else LinearMap.id) := by
  have hsym := hT.newtonTensor k
  have htr :
      ∑ i : ι, ⟪LinearMap.newtonTensor k T (b i), M (b i)⟫_ℝ =
        LinearMap.trace ℝ W (LinearMap.newtonTensor k T ∘ₗ M) := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.comp_apply, hsym (b i) (M (b i))]
  rw [htr, hT.trace_newtonTensor_comp hk1 hkm M]

/-- **Euler contraction identity** for Newton tensors: for every symmetric endomorphism `T` and
every `k : ℕ`, `trace(T ∘ₗ newtonTensor k T) = k * elemSymm k T`. -/
theorem IsSymmetric.trace_comp_newtonTensor {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric) (k : ℕ) :
    LinearMap.trace ℝ W (T ∘ₗ LinearMap.newtonTensor k T) = (k : ℝ) * elemSymm k T := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp
  · by_cases hkm : k ≤ Module.finrank ℝ W
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rw [commute_newtonTensor, hT.trace_newtonTensor_comp hk1 hkm T, elemSymm_of_le hkm, mul_assoc]
      congr 3; funext j
      by_cases hj0 : j.val = 0
      · simp [hj0, hk0]
      · simp [hj0]
    · have hgt : Module.finrank ℝ W < k := Nat.lt_of_not_ge hkm
      rw [hT.newtonTensor_eq_zero_of_gt hgt, elemSymm_of_gt hgt, comp_zero, map_zero, mul_zero]

/-- **Trace identity** for Newton tensors: for every symmetric endomorphism `T` and
`k ≤ Module.finrank ℝ W`, `trace(newtonTensor (k + 1) T) = (finrank ℝ W - k) * elemSymm k T`. -/
theorem IsSymmetric.trace_newtonTensor_succ {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    {k : ℕ} (hk : k ≤ Module.finrank ℝ W) :
    LinearMap.trace ℝ W (LinearMap.newtonTensor (k + 1) T) =
      ((Module.finrank ℝ W - k : ℕ) : ℝ) * elemSymm k T := by
  rw [newtonTensor_succ, map_sub, map_smul, LinearMap.trace_id, smul_eq_mul,
    hT.trace_comp_newtonTensor, Nat.cast_sub hk]
  ring

/-- **Quadratic contraction identity** for Newton tensors: for every symmetric endomorphism `T` and
every `k : ℕ`,
`trace(T ∘ₗ T ∘ₗ newtonTensor k T) = elemSymm 1 T * elemSymm k T - (k + 1) * elemSymm (k + 1) T`. -/
theorem IsSymmetric.trace_sq_comp_newtonTensor {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric) (k : ℕ) :
    LinearMap.trace ℝ W (T ∘ₗ T ∘ₗ LinearMap.newtonTensor k T) =
      elemSymm 1 T * elemSymm k T - ((k + 1 : ℕ) : ℝ) * elemSymm (k + 1) T := by
  have hrec :
      T ∘ₗ LinearMap.newtonTensor k T =
        elemSymm k T • LinearMap.id - LinearMap.newtonTensor (k + 1) T := by
    rw [newtonTensor_succ, sub_sub_cancel]
  rw [hrec, comp_sub, comp_smul, comp_id, map_sub, map_smul, smul_eq_mul,
    ← elemSymm_one T, hT.trace_comp_newtonTensor (k + 1)]
  ring

private lemma eigenvalues_pos_of_inner_pos {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hpos : ∀ v : W, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) {n : ℕ} (hn : Module.finrank ℝ W = n)
    (i : Fin n) :
    0 < hT.eigenvalues hn i := by
  let b := hT.eigenvectorBasis hn
  have h := hpos (b i) (b.toBasis.ne_zero i)
  rw [hT.apply_eigenvectorBasis hn i, real_inner_smul_right,
    real_inner_self_eq_norm_mul_norm, b.orthonormal.1 i] at h
  simpa only [RCLike.ofReal_real_eq_id, id_eq, mul_one] using h

/-- If `T` is symmetric and strictly positive definite (`∀ v ≠ 0, 0 < ⟪v, T v⟫_ℝ`), then
`0 < elemSymm k T` for all `k ≤ Module.finrank ℝ W`. -/
theorem IsSymmetric.elemSymm_pos_of_pos {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hpos : ∀ v : W, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) {k : ℕ} (hk : k ≤ Module.finrank ℝ W) :
    0 < elemSymm k T := by
  rw [hT.elemSymm_eq_sum_eigenvalues rfl k]
  have hne : ((Finset.univ : Finset (Fin (Module.finrank ℝ W))).powersetCard k).Nonempty := by
    rw [Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]; exact hk
  exact Finset.sum_pos
    (fun J _ ↦ Finset.prod_pos fun j _ ↦ eigenvalues_pos_of_inner_pos hT hpos rfl j) hne

private lemma erase_powersetCard_eigenvalues_pos {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hpos : ∀ v : W, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ Module.finrank ℝ W)
    (i : Fin (Module.finrank ℝ W)) :
    0 < ∑ J ∈ ((Finset.univ : Finset (Fin (Module.finrank ℝ W))).erase i).powersetCard (k - 1),
      ∏ j ∈ J, hT.eigenvalues rfl j := by
  refine Finset.sum_pos
    (fun J _ ↦ Finset.prod_pos fun j _ ↦ eigenvalues_pos_of_inner_pos hT hpos rfl j) ?_
  rw [Finset.powersetCard_nonempty, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]
  omega

/-- If `T` is symmetric and strictly positive definite, then for every `1 ≤ k ≤ Module.finrank ℝ W`
the Newton tensor `newtonTensor k T` is strictly positive definite. -/
theorem IsSymmetric.newtonTensor_pos_of_pos {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hpos : ∀ v : W, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ Module.finrank ℝ W) {v : W} (hv : v ≠ 0) :
    0 < ⟪v, LinearMap.newtonTensor k T v⟫_ℝ :=
  inner_pos_of_orthonormalBasis_diag_pos (hT.eigenvectorBasis rfl)
    (fun i ↦ hT.newtonTensor_eigenvectorBasis rfl hk1 i)
    (erase_powersetCard_eigenvalues_pos hT hpos hk1 hkm) hv

/-- If `T` is symmetric and strictly positive definite, then for every `1 ≤ k ≤ Module.finrank ℝ W`
the composite `T ∘ₗ newtonTensor k T` is strictly positive definite. -/
theorem IsSymmetric.comp_newtonTensor_pos_of_pos {T : W →ₗ[ℝ] W} (hT : T.IsSymmetric)
    (hpos : ∀ v : W, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) {k : ℕ} (hk1 : 1 ≤ k)
    (hkm : k ≤ Module.finrank ℝ W) {v : W} (hv : v ≠ 0) :
    0 < ⟪v, (T ∘ₗ LinearMap.newtonTensor k T) v⟫_ℝ := by
  let lam := hT.eigenvalues (rfl : Module.finrank ℝ W = Module.finrank ℝ W)
  refine inner_pos_of_orthonormalBasis_diag_pos (hT.eigenvectorBasis rfl)
    (μ := fun i ↦ lam i * ∑ J ∈
      ((Finset.univ : Finset (Fin (Module.finrank ℝ W))).erase i).powersetCard (k - 1),
        ∏ j ∈ J, lam j)
    (fun i ↦ ?_) (fun i ↦ mul_pos (eigenvalues_pos_of_inner_pos hT hpos rfl i)
      (erase_powersetCard_eigenvalues_pos hT hpos hk1 hkm i)) hv
  rw [LinearMap.comp_apply, hT.newtonTensor_eigenvectorBasis rfl hk1 i, map_smul,
    hT.apply_eigenvectorBasis rfl i, smul_smul, mul_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq]; rfl

end InnerProduct

/-! ### Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma toLin_diagonal_basisFun (d : Fin 2 → ℝ) (i : Fin 2) :
    Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.diagonal d)
        (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      d i • EuclideanSpace.basisFun (Fin 2) ℝ i := by
  change Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.diagonal d)
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i) =
    d i • (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis i
  rw [Matrix.toLin_self, Finset.sum_eq_single i]
  · simp [Matrix.diagonal]
  · intro j _ hji; simp [Matrix.diagonal, hji]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma toLin_diagonal_isSymmetric (d : Fin 2 → ℝ) :
    (Matrix.toLin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (Matrix.diagonal d)).IsSymmetric := by
  intro x y
  rw [real_inner_comm,
    inner_eq_sum_orthonormalBasis_diag (EuclideanSpace.basisFun (Fin 2) ℝ)
      (toLin_diagonal_basisFun d) y x,
    inner_eq_sum_orthonormalBasis_diag (EuclideanSpace.basisFun (Fin 2) ℝ)
      (toLin_diagonal_basisFun d) x y]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Nontrivial positive definite witness on `EuclideanSpace ℝ (Fin 2)`: the diagonal operator with
eigenvalues `2` and `3` satisfies `elemSymm 1 T = 5`, `elemSymm 2 T = 6`, and has strictly positive
definite second Newton tensor `newtonTensor 2 T`. -/
theorem elemSymm_newtonTensor_fin_two_pos_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      T.IsSymmetric ∧ (∀ v, v ≠ 0 → 0 < ⟪v, T v⟫_ℝ) ∧ elemSymm 1 T = 5 ∧ elemSymm 2 T = 6 ∧
        (∀ v, v ≠ 0 → 0 < ⟪v, newtonTensor 2 T v⟫_ℝ) := by
  let d : Fin 2 → ℝ := ![2, 3]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d)
  have hsym : T.IsSymmetric := toLin_diagonal_isSymmetric d
  have hb : ∀ i : Fin 2, T (b i) = d i • b i := toLin_diagonal_basisFun d
  have hpos : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪v, T v⟫_ℝ :=
    fun v hv ↦ inner_pos_of_orthonormalBasis_diag_pos b hb
      (fun i ↦ by fin_cases i <;> norm_num [d]) hv
  refine ⟨T, hsym, hpos, ?_, ?_, fun v hv ↦ ?_⟩
  · rw [elemSymm_eq_sum_powersetCard_of_orthonormalBasis b hb 1,
      show ((Finset.univ : Finset (Fin 2)).powersetCard 1) = {{0}, {1}} by decide]; norm_num [d]
  · rw [elemSymm_eq_sum_powersetCard_of_orthonormalBasis b hb 2,
      show ((Finset.univ : Finset (Fin 2)).powersetCard 2) = {{0, 1}} by decide]; norm_num [d]
  · have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
    exact hsym.newtonTensor_pos_of_pos hpos (by decide) (by omega) hv

/-- Nontrivial indefinite sharpness witness on `EuclideanSpace ℝ (Fin 2)`: dropping positive
definiteness allows a symmetric operator (with eigenvalues `1` and `-1`) to have `elemSymm 1 T = 0`,
`elemSymm 2 T = -1 < 0`, and a nonzero vector `v` with `⟪v, newtonTensor 2 T v⟫_ℝ < 0`. -/
theorem elemSymm_newtonTensor_fin_two_indefinite_witness :
    ∃ T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      T.IsSymmetric ∧ elemSymm 1 T = 0 ∧ elemSymm 2 T = -1 ∧ elemSymm 2 T < 0 ∧
        ∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ ⟪v, newtonTensor 2 T v⟫_ℝ < 0 := by
  let d : Fin 2 → ℝ := ![1, -1]
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toLin b.toBasis b.toBasis (Matrix.diagonal d)
  have hb : ∀ i : Fin 2, T (b i) = d i • b i := toLin_diagonal_basisFun d
  have he1 : elemSymm 1 T = 0 := by
    rw [elemSymm_eq_sum_powersetCard_of_orthonormalBasis b hb 1,
      show ((Finset.univ : Finset (Fin 2)).powersetCard 1) = {{0}, {1}} by decide]; norm_num [d]
  have he2 : elemSymm 2 T = -1 := by
    rw [elemSymm_eq_sum_powersetCard_of_orthonormalBasis b hb 2,
      show ((Finset.univ : Finset (Fin 2)).powersetCard 2) = {{0, 1}} by decide]; norm_num [d]
  refine ⟨T, toLin_diagonal_isSymmetric d, he1, he2, by linarith, ⟨b 0, b.toBasis.ne_zero 0, ?_⟩⟩
  rw [newtonTensor_apply_of_orthonormalBasis b hb (by decide : 1 ≤ 2) 0, real_inner_smul_right,
    real_inner_self_eq_norm_mul_norm, b.orthonormal.1 0,
    show (((Finset.univ : Finset (Fin 2)).erase 0).powersetCard 1) = {{1}} by decide]
  norm_num [d]

end Witnesses

end LinearMap

end

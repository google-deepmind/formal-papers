module

public import PaperLib.LinearAlgebra.Matrix.Permutative.Basic

/-!
# Hadamard-Orthogonal Spans, Kapoor's Criterion, and Grover Diffusion Matrices

Permutativity of linear combinations of pairwise Hadamard-orthogonal permutation matrices,
Kapoor's marginal row- and column-sum criterion for orthogonal matrices in `Matrix.permSpan`,
equal-multiset two-entry elimination, and the Grover diffusion matrix `Matrix.groverMatrix` with
concrete sharpness witnesses, proved under standard Lean axioms.

## Main declarations

- Hadamard-orthogonal permutation spans: `Matrix.isPermutative_sum_smul_permMatrix`,
  `Matrix.isPermutative_sum_smul_permMatrix_of_pairwise`,
  `Matrix.isPermutative_of_mem_span_pairwiseHadamardOrthogonal`.
- Kapoor's row/column-sum theorem and two-entry elimination: `Matrix.sum_row_sum_smul_permMatrix`,
  `Matrix.sum_col_sum_smul_permMatrix`, `Matrix.exists_row_col_sum_eq_of_mem_permSpan`,
  `Matrix.sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq`,
  `Matrix.exists_sq_eq_one_row_col_sum_of_mem_permSpan_of_mem_orthogonalGroup`,
  `Matrix.exists_row_col_sum_eq_one_or_neg_one_of_mem_permSpan_of_mem_orthogonalGroup`,
  `Matrix.sq_sum_eq_one_of_sum_smul_permMatrix_mem_orthogonalGroup`,
  `Matrix.sum_eq_one_or_neg_one_of_sum_smul_permMatrix_mem_orthogonalGroup`,
  `Matrix.eq_or_eq_swap_of_add_eq_of_sq_add_sq_eq`,
  `Matrix.eq_or_eq_swap_of_sum_eq_of_sum_sq_eq`.
- Grover diffusion matrix and witnesses: `Matrix.groverMatrix`, `Matrix.groverMatrix_def`,
  `Matrix.groverMatrix_apply`, `Matrix.groverMatrix_transpose`, `Matrix.groverMatrix_mul_self`,
  `Matrix.groverMatrix_mem_orthogonalGroup`, `Matrix.isPermutative_groverMatrix`,
  `Matrix.isOrthogonalPermutative_groverMatrix`, `Matrix.groverMatrix_mem_permSpan`,
  `Matrix.isOrthogonalPermutative_groverMatrix_four`, `Matrix.groverMatrix_four_mem_permSpan`,
  `Matrix.isPermutative_allOnes_fin_two`, `Matrix.allOnes_fin_two_mem_permSpan`,
  `Matrix.allOnes_fin_two_not_mem_orthogonalGroup`,
  `Matrix.not_isOrthogonalPermutative_allOnes_fin_two`.

## References

* Amrita Mandal, Bibhas Adhikari, *A characterization of orthogonal permutative matrices of
  order 4*, arXiv:2303.06467 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Permutativity of pairwise Hadamard-orthogonal permutation spans -/

section PairwiseHadamardPermutative

variable {n R : Type*} [DecidableEq n] [Semiring R]

private lemma sum_smul_permMatrix_apply_of_mem {S : Finset (Equiv.Perm n)}
    (hS : (S : Set (Equiv.Perm n)).Pairwise fun σ τ ↦ ∀ i : n, σ i ≠ τ i)
    (c : Equiv.Perm n → R) {σ : Equiv.Perm n} (hσ : σ ∈ S) (i : n) :
    (∑ τ ∈ S, c τ • τ.permMatrix R) i (σ i) = c σ := by
  rw [Matrix.sum_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ hτ hne
    simp [hS hτ hσ hne i]
  · intro hmem
    exact (hmem hσ).elim

private lemma sum_smul_permMatrix_apply_eq_zero {S : Finset (Equiv.Perm n)}
    (c : Equiv.Perm n → R) (i j : n) (hj : j ∉ S.image fun σ : Equiv.Perm n ↦ σ i) :
    (∑ τ ∈ S, c τ • τ.permMatrix R) i j = 0 := by
  rw [Matrix.sum_apply]
  refine Finset.sum_eq_zero fun τ hτ ↦ ?_
  have hne : τ i ≠ j := fun heq ↦ hj (Finset.mem_image.mpr ⟨τ, hτ, heq⟩)
  simp [hne]

/-- Any `R`-linear combination of permutation matrices whose underlying permutations have pairwise
disjoint graphs is permutative. -/
theorem isPermutative_sum_smul_permMatrix (S : Finset (Equiv.Perm n))
    (hS : (S : Set (Equiv.Perm n)).Pairwise fun σ τ ↦ ∀ i : n, σ i ≠ τ i)
    (c : Equiv.Perm n → R) :
    (∑ σ ∈ S, c σ • σ.permMatrix R).IsPermutative := by
  classical
  rw [isPermutative_iff]
  intro i₁ i₂
  let T₁ : Finset n := S.image fun σ ↦ σ i₁
  let T₂ : Finset n := S.image fun σ ↦ σ i₂
  let U : Finset n := T₁ ∪ T₂
  have hT₁U : T₁ ⊆ U := Finset.subset_union_left
  have hT₂U : T₂ ⊆ U := Finset.subset_union_right
  have hinj₁ : Set.InjOn (fun σ : Equiv.Perm n ↦ σ i₁) (S : Set (Equiv.Perm n)) := by
    intro σ hσ τ hτ heq
    by_contra hne
    exact hS hσ hτ hne i₁ heq
  have hinj₂ : Set.InjOn (fun σ : Equiv.Perm n ↦ σ i₂) (S : Set (Equiv.Perm n)) := by
    intro σ hσ τ hτ heq
    by_contra hne
    exact hS hσ hτ hne i₂ heq
  let f₁ : S → T₁ := fun σ ↦ ⟨σ.val i₁, Finset.mem_image_of_mem _ σ.property⟩
  let f₂ : S → T₂ := fun σ ↦ ⟨σ.val i₂, Finset.mem_image_of_mem _ σ.property⟩
  have hf₁ : Function.Bijective f₁ := by
    refine ⟨fun σ τ h ↦ Subtype.ext (hinj₁ σ.property τ.property (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨σ, hσ⟩, rfl⟩
  have hf₂ : Function.Bijective f₂ := by
    refine ⟨fun σ τ h ↦ Subtype.ext (hinj₂ σ.property τ.property (congrArg Subtype.val h)), ?_⟩
    rintro ⟨y, hy⟩
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨⟨σ, hσ⟩, rfl⟩
  let eT : T₂ ≃ T₁ := (Equiv.ofBijective f₂ hf₂).symm.trans (Equiv.ofBijective f₁ hf₁)
  have heT_apply : ∀ (σ : Equiv.Perm n) (hσ : σ ∈ S),
      (eT ⟨σ i₂, Finset.mem_image_of_mem _ hσ⟩).val = σ i₁ := by
    intro σ hσ
    change ((Equiv.ofBijective f₁ hf₁) ((Equiv.ofBijective f₂ hf₂).symm (f₂ ⟨σ, hσ⟩))).val = σ i₁
    rw [Equiv.ofBijective_symm_apply_apply]
    rfl
  have hcardT : T₁.card = T₂.card :=
    (Finset.card_image_of_injOn hinj₁).trans (Finset.card_image_of_injOn hinj₂).symm
  have hcardC : Fintype.card (U \ T₂ : Finset n) = Fintype.card (U \ T₁ : Finset n) := by
    simp only [Fintype.card_coe, Finset.card_sdiff]
    rw [Finset.inter_eq_left.mpr hT₂U, Finset.inter_eq_left.mpr hT₁U, hcardT]
  let eC : (U \ T₂ : Finset n) ≃ (U \ T₁ : Finset n) := Fintype.equivOfCardEq hcardC
  let πFun : n → n := fun j ↦
    if hj : j ∈ T₂ then (eT ⟨j, hj⟩).val
    else if hjU : j ∈ U then (eC ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).val
    else j
  let πInv : n → n := fun j ↦
    if hj : j ∈ T₁ then (eT.symm ⟨j, hj⟩).val
    else if hjU : j ∈ U then (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).val
    else j
  have hπ_left : Function.LeftInverse πInv πFun := by
    intro j
    by_cases hj : j ∈ T₂
    · have hj₁ : (eT ⟨j, hj⟩).val ∈ T₁ := (eT ⟨j, hj⟩).property
      simp only [πFun, hj, ↓reduceDIte, πInv, hj₁, Subtype.coe_eta, Equiv.symm_apply_apply]
    · by_cases hjU : j ∈ U
      · have hj₁_mem := (eC ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).property
        have hj₁U : (eC ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).val ∈ U :=
          (Finset.mem_sdiff.mp hj₁_mem).1
        have hj₁ : (eC ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).val ∉ T₁ :=
          (Finset.mem_sdiff.mp hj₁_mem).2
        simp only [πFun, hj, hjU, ↓reduceDIte, πInv, hj₁, hj₁U,
          Subtype.coe_eta, Equiv.symm_apply_apply]
      · have hj₁ : j ∉ T₁ := fun h ↦ hjU (hT₁U h)
        simp only [πFun, hj, hjU, ↓reduceDIte, πInv, hj₁]
  have hπ_right : Function.RightInverse πInv πFun := by
    intro j
    by_cases hj : j ∈ T₁
    · have hj₂ : (eT.symm ⟨j, hj⟩).val ∈ T₂ := (eT.symm ⟨j, hj⟩).property
      simp only [πInv, hj, ↓reduceDIte, πFun, hj₂, Subtype.coe_eta, Equiv.apply_symm_apply]
    · by_cases hjU : j ∈ U
      · have hj₂_mem := (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).property
        have hj₂U : (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).val ∈ U :=
          (Finset.mem_sdiff.mp hj₂_mem).1
        have hj₂ : (eC.symm ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).val ∉ T₂ :=
          (Finset.mem_sdiff.mp hj₂_mem).2
        simp only [πInv, hj, hjU, ↓reduceDIte, πFun, hj₂, hj₂U,
          Subtype.coe_eta, Equiv.apply_symm_apply]
      · have hj₂ : j ∉ T₂ := fun h ↦ hjU (hT₂U h)
        simp only [πInv, hj, hjU, ↓reduceDIte, πFun, hj₂]
  let π : Equiv.Perm n := ⟨πFun, πInv, hπ_left, hπ_right⟩
  refine ⟨π, fun j ↦ ?_⟩
  by_cases hj : j ∈ T₂
  · obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hj
    have hπj : π (σ i₂) = σ i₁ := by
      change πFun (σ i₂) = σ i₁
      simp only [πFun, hj, ↓reduceDIte]
      exact heT_apply σ hσ
    rw [hπj, sum_smul_permMatrix_apply_of_mem hS c hσ i₂,
      sum_smul_permMatrix_apply_of_mem hS c hσ i₁]
  · have hπj : π j ∉ T₁ := by
      change πFun j ∉ T₁
      by_cases hjU : j ∈ U
      · simp only [πFun, hj, hjU, ↓reduceDIte]
        exact (Finset.mem_sdiff.mp (eC ⟨j, Finset.mem_sdiff.mpr ⟨hjU, hj⟩⟩).property).2
      · simp only [πFun, hj, hjU, ↓reduceDIte]
        exact fun h ↦ hjU (hT₁U h)
    rw [sum_smul_permMatrix_apply_eq_zero c i₂ j hj,
      sum_smul_permMatrix_apply_eq_zero c i₁ (π j) hπj]

/-- Any `R`-linear combination of permutation matrices whose image is pairwise
Hadamard-orthogonal is permutative. -/
theorem isPermutative_sum_smul_permMatrix_of_pairwise (S : Finset (Equiv.Perm n))
    (hS : IsPairwiseHadamardOrthogonal
      ((fun σ : Equiv.Perm n ↦ σ.permMatrix R) '' (S : Set (Equiv.Perm n))))
    (c : Equiv.Perm n → R) :
    (∑ σ ∈ S, c σ • σ.permMatrix R).IsPermutative := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (∑ σ ∈ S, c σ • σ.permMatrix R) 0]
    exact IsPermutative.zero
  · exact isPermutative_sum_smul_permMatrix S
      ((isPairwiseHadamardOrthogonal_image_permMatrix_iff (R := R) _).mp hS) c

/-- Every matrix in the `R`-linear span of a pairwise Hadamard-orthogonal set of permutation
matrices is permutative. -/
theorem isPermutative_of_mem_span_pairwiseHadamardOrthogonal
    {S : Set (Matrix n n R)} (hSub : S ⊆ Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R)
    (hH : IsPairwiseHadamardOrthogonal S) {A : Matrix n n R} (hA : A ∈ Submodule.span R S) :
    A.IsPermutative := by
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim A 0]
    exact IsPermutative.zero
  · classical
    rw [Submodule.mem_span_set] at hA
    obtain ⟨f, hfS, rfl⟩ := hA
    let φ : Matrix n n R → Equiv.Perm n := fun M ↦
      if h : M ∈ Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R then Classical.choose h else 1
    have hφ_spec : ∀ {M : Matrix n n R}, M ∈ S → (φ M).permMatrix R = M := by
      intro M hM
      have hMr : M ∈ Set.range fun σ : Equiv.Perm n ↦ σ.permMatrix R := hSub hM
      have hφ_eq : φ M = Classical.choose hMr := by simp only [φ, hMr, ↓reduceDIte]
      rw [hφ_eq]
      exact Classical.choose_spec hMr
    have hφ_inj : Set.InjOn φ (f.support : Set (Matrix n n R)) := by
      intro M₁ h₁ M₂ h₂ heq
      rw [← hφ_spec (hfS (Finset.mem_coe.mp h₁)), ← hφ_spec (hfS (Finset.mem_coe.mp h₂)), heq]
    let U : Finset (Equiv.Perm n) := f.support.image φ
    let c : Equiv.Perm n → R := fun σ ↦
      if h : ∃ M ∈ f.support, φ M = σ then f (Classical.choose h) else 0
    have hU_pairwise : (U : Set (Equiv.Perm n)).Pairwise fun σ τ ↦ ∀ i : n, σ i ≠ τ i := by
      intro σ hσ τ hτ hne
      obtain ⟨M₁, hM₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hσ)
      obtain ⟨M₂, hM₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hτ)
      have hMne : M₁ ≠ M₂ := fun heq ↦ hne (heq ▸ rfl)
      have hHO : IsHadamardOrthogonal ((φ M₁).permMatrix R) ((φ M₂).permMatrix R) := by
        rw [hφ_spec (hfS hM₁), hφ_spec (hfS hM₂)]
        exact (isPairwiseHadamardOrthogonal_iff S).mp hH (hfS hM₁) (hfS hM₂) hMne
      exact (isHadamardOrthogonal_permMatrix_iff (R := R) (φ M₁) (φ M₂)).mp hHO
    have hsum_eq : f.sum (fun M r ↦ r • M) = ∑ σ ∈ U, c σ • σ.permMatrix R := by
      rw [Finsupp.sum, Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun M hM ↦ ?_
      have hex : ∃ M' ∈ f.support, φ M' = φ M := ⟨M, hM, rfl⟩
      have hchoose : Classical.choose hex = M :=
        hφ_inj (Classical.choose_spec hex).1 hM (Classical.choose_spec hex).2
      have hc : c (φ M) = f (Classical.choose hex) := by simp only [c, hex, ↓reduceDIte]
      rw [hc, hchoose, hφ_spec (hfS hM)]
    rw [hsum_eq]
    exact isPermutative_sum_smul_permMatrix U hU_pairwise c

end PairwiseHadamardPermutative

/-! ### 2. Kapoor's row/column-sum theorem and two-entry elimination -/

section KapoorRowColSum

variable {n R : Type*}

private lemma permMatrix_apply_ite [DecidableEq n] [Zero R] [One R]
    (σ : Equiv.Perm n) (i j : n) :
    σ.permMatrix R i j = if σ i = j then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- Every row sum of `∑ σ ∈ S, c σ • σ.permMatrix R` equals `∑ σ ∈ S, c σ`. -/
theorem sum_row_sum_smul_permMatrix [Fintype n] [DecidableEq n] [Semiring R]
    (S : Finset (Equiv.Perm n)) (c : Equiv.Perm n → R) (i : n) :
    ∑ j : n, (∑ σ ∈ S, c σ • σ.permMatrix R) i j = ∑ σ ∈ S, c σ := by
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [← Finset.mul_sum, permMatrix_apply_ite]
  simp

/-- Every column sum of `∑ σ ∈ S, c σ • σ.permMatrix R` equals `∑ σ ∈ S, c σ`. -/
theorem sum_col_sum_smul_permMatrix [Fintype n] [DecidableEq n] [Semiring R]
    (S : Finset (Equiv.Perm n)) (c : Equiv.Perm n → R) (j : n) :
    ∑ i : n, (∑ σ ∈ S, c σ • σ.permMatrix R) i j = ∑ σ ∈ S, c σ := by
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [← Finset.mul_sum, permMatrix_apply_ite]
  have hsum : ∑ i : n, (if σ i = j then (1 : R) else 0) = 1 := by
    rw [Finset.sum_eq_single (σ.symm j)]
    · simp
    · intro i _ hne
      have hi : σ i ≠ j := fun h ↦ hne (σ.symm_apply_eq.mpr h.symm).symm
      simp [hi]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsum, mul_one]

/-- Every matrix in `Matrix.permSpan n R` has constant row sums and constant column sums, all
equal to a single scalar `s : R`. -/
theorem exists_row_col_sum_eq_of_mem_permSpan [Fintype n] [DecidableEq n] [Semiring R]
    {A : Matrix n n R} (hA : A ∈ permSpan n R) :
    ∃ s : R, (∀ i : n, ∑ j : n, A i j = s) ∧ (∀ j : n, ∑ i : n, A i j = s) := by
  rw [permSpan_def] at hA
  induction hA using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, rfl⟩ := hx
    refine ⟨1, fun i ↦ ?_, fun j ↦ ?_⟩
    · simp
    · simpa only [Finset.sum_singleton, one_smul] using
        sum_col_sum_smul_permMatrix {σ} (fun _ ↦ (1 : R)) j
  | zero => exact ⟨0, fun _ ↦ by simp, fun _ ↦ by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨sx, hxr, hxc⟩ := hx
    obtain ⟨sy, hyr, hyc⟩ := hy
    exact ⟨sx + sy,
      fun i ↦ (Finset.sum_add_distrib).trans (congrArg₂ (· + ·) (hxr i) (hyr i)),
      fun j ↦ (Finset.sum_add_distrib).trans (congrArg₂ (· + ·) (hxc j) (hyc j))⟩
  | smul c x _ hx =>
    obtain ⟨sx, hxr, hxc⟩ := hx
    exact ⟨c * sx,
      fun i ↦ (Finset.mul_sum _ _ _).symm.trans (congrArg (c * ·) (hxr i)),
      fun j ↦ (Finset.mul_sum _ _ _).symm.trans (congrArg (c * ·) (hxc j))⟩

/-- If an orthogonal matrix on a nonempty finite index type has constant row sums and constant
column sums equal to `s`, then `s ^ 2 = 1`. -/
theorem sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq [Fintype n] [DecidableEq n] [Nonempty n]
    [CommRing R] {A : Matrix n n R} (hOrth : A ∈ Matrix.orthogonalGroup n R) {s : R}
    (hrow : ∀ i : n, ∑ j : n, A i j = s) (hcol : ∀ j : n, ∑ i : n, A i j = s) :
    s ^ 2 = 1 := by
  have hAmul : A *ᵥ (1 : n → R) = s • (1 : n → R) := by
    ext i
    simp [mulVec, dotProduct, hrow i]
  have hATmul : Aᵀ *ᵥ (1 : n → R) = s • (1 : n → R) := by
    ext j
    simp [mulVec, dotProduct, hcol j]
  have hsq_vec : (s ^ 2) • (1 : n → R) = (1 : n → R) := by
    calc (s ^ 2) • (1 : n → R) = s • (s • (1 : n → R)) := by rw [smul_smul, sq]
      _ = s • (Aᵀ *ᵥ (1 : n → R)) := by rw [hATmul]
      _ = Aᵀ *ᵥ (s • (1 : n → R)) := by rw [mulVec_smul]
      _ = Aᵀ *ᵥ (A *ᵥ (1 : n → R)) := by rw [hAmul]
      _ = (Aᵀ * A) *ᵥ (1 : n → R) := by rw [mulVec_mulVec]
      _ = (1 : Matrix n n R) *ᵥ (1 : n → R) := by rw [(mem_orthogonalGroup_iff' n R).mp hOrth]
      _ = (1 : n → R) := one_mulVec _
  have hentry := congrFun hsq_vec (Classical.arbitrary n)
  simpa using hentry

/-- **Kapoor's row/column-sum theorem**: an orthogonal matrix in `Matrix.permSpan n R` over a
nonempty finite index type has common row/column sum `s` satisfying `s ^ 2 = 1`. -/
theorem exists_sq_eq_one_row_col_sum_of_mem_permSpan_of_mem_orthogonalGroup
    [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R]
    {A : Matrix n n R} (hSpan : A ∈ permSpan n R) (hOrth : A ∈ Matrix.orthogonalGroup n R) :
    ∃ s : R, s ^ 2 = 1 ∧ (∀ i : n, ∑ j : n, A i j = s) ∧ (∀ j : n, ∑ i : n, A i j = s) := by
  obtain ⟨s, hrow, hcol⟩ := exists_row_col_sum_eq_of_mem_permSpan hSpan
  exact ⟨s, sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq hOrth hrow hcol, hrow, hcol⟩

/-- **Kapoor's row/column-sum theorem (domain version)**: an orthogonal matrix in
`Matrix.permSpan n R` over an integral domain and a nonempty finite index type has every row sum
and every column sum equal to `1` or `-1`. -/
theorem exists_row_col_sum_eq_one_or_neg_one_of_mem_permSpan_of_mem_orthogonalGroup
    [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R] [IsDomain R]
    {A : Matrix n n R} (hSpan : A ∈ permSpan n R) (hOrth : A ∈ Matrix.orthogonalGroup n R) :
    ∃ s : R, (s = 1 ∨ s = -1) ∧
      (∀ i : n, ∑ j : n, A i j = s) ∧ (∀ j : n, ∑ i : n, A i j = s) := by
  obtain ⟨s, hsq, hrow, hcol⟩ :=
    exists_sq_eq_one_row_col_sum_of_mem_permSpan_of_mem_orthogonalGroup hSpan hOrth
  exact ⟨s, sq_eq_one_iff.mp hsq, hrow, hcol⟩

/-- If an `R`-linear combination `∑ σ ∈ S, c σ • σ.permMatrix R` on a nonempty finite index type
is orthogonal, then `(∑ σ ∈ S, c σ) ^ 2 = 1`. -/
theorem sq_sum_eq_one_of_sum_smul_permMatrix_mem_orthogonalGroup [Fintype n] [DecidableEq n]
    [Nonempty n] [CommRing R] (S : Finset (Equiv.Perm n)) (c : Equiv.Perm n → R)
    (hOrth : (∑ σ ∈ S, c σ • σ.permMatrix R) ∈ Matrix.orthogonalGroup n R) :
    (∑ σ ∈ S, c σ) ^ 2 = 1 :=
  sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq hOrth
    (sum_row_sum_smul_permMatrix S c) (sum_col_sum_smul_permMatrix S c)

/-- Over an integral domain, if `∑ σ ∈ S, c σ • σ.permMatrix R` on a nonempty finite index type
is orthogonal, then `∑ σ ∈ S, c σ = 1 ∨ ∑ σ ∈ S, c σ = -1`. -/
theorem sum_eq_one_or_neg_one_of_sum_smul_permMatrix_mem_orthogonalGroup
    [Fintype n] [DecidableEq n] [Nonempty n] [CommRing R] [IsDomain R]
    (S : Finset (Equiv.Perm n)) (c : Equiv.Perm n → R)
    (hOrth : (∑ σ ∈ S, c σ • σ.permMatrix R) ∈ Matrix.orthogonalGroup n R) :
    ∑ σ ∈ S, c σ = 1 ∨ ∑ σ ∈ S, c σ = -1 :=
  sq_eq_one_iff.mp (sq_sum_eq_one_of_sum_smul_permMatrix_mem_orthogonalGroup S c hOrth)

/-- **Equal-multiset elimination lemma** for pairs: over an integral domain with `2 ≠ 0`,
`u₁ + u₂ = v₁ + v₂` and `u₁ ^ 2 + u₂ ^ 2 = v₁ ^ 2 + v₂ ^ 2` imply `(u₁, u₂) = (v₁, v₂)` or
`(u₁, u₂) = (v₂, v₁)`. -/
theorem eq_or_eq_swap_of_add_eq_of_sq_add_sq_eq [CommRing R] [IsDomain R] [NeZero (2 : R)]
    {u₁ u₂ v₁ v₂ : R} (hsum : u₁ + u₂ = v₁ + v₂) (hsq : u₁ ^ 2 + u₂ ^ 2 = v₁ ^ 2 + v₂ ^ 2) :
    (u₁ = v₁ ∧ u₂ = v₂) ∨ (u₁ = v₂ ∧ u₂ = v₁) := by
  have hprod : (2 : R) * ((u₁ - v₁) * (u₁ - v₂)) = 0 := by
    calc (2 : R) * ((u₁ - v₁) * (u₁ - v₂))
        = 2 * u₁ ^ 2 - 2 * u₁ * (v₁ + v₂) + ((v₁ + v₂) ^ 2 - (v₁ ^ 2 + v₂ ^ 2)) := by ring
      _ = 2 * u₁ ^ 2 - 2 * u₁ * (u₁ + u₂) + ((u₁ + u₂) ^ 2 - (u₁ ^ 2 + u₂ ^ 2)) := by
            rw [hsum, hsq]
      _ = 0 := by ring
  have hzero : (u₁ - v₁) * (u₁ - v₂) = 0 := (mul_eq_zero.mp hprod).resolve_left (NeZero.ne 2)
  rcases mul_eq_zero.mp hzero with h1 | h2
  · have hu₁ : u₁ = v₁ := sub_eq_zero.mp h1
    refine Or.inl ⟨hu₁, ?_⟩
    rw [hu₁] at hsum
    exact add_left_cancel hsum
  · have hu₁ : u₁ = v₂ := sub_eq_zero.mp h2
    refine Or.inr ⟨hu₁, ?_⟩
    rw [hu₁, add_comm v₂ u₂] at hsum
    exact add_right_cancel hsum

/-- **Equal-multiset elimination lemma** for finite vectors differing on at most two indices:
over an integral domain with `2 ≠ 0`, two vectors `u, v : n → R` with equal total sum and equal
sum of squares that agree outside `{a, b}` (`a ≠ b`) agree up to swapping positions `a` and `b`. -/
theorem eq_or_eq_swap_of_sum_eq_of_sum_sq_eq [Fintype n] [CommRing R]
    [IsDomain R] [NeZero (2 : R)] {u v : n → R} {a b : n} (hab : a ≠ b)
    (hagree : ∀ i : n, i ≠ a → i ≠ b → u i = v i)
    (hsum : ∑ i : n, u i = ∑ i : n, v i) (hsq : ∑ i : n, u i ^ 2 = ∑ i : n, v i ^ 2) :
    (u a = v a ∧ u b = v b) ∨ (u a = v b ∧ u b = v a) := by
  classical
  let rest : Finset n := (Finset.univ.erase a).erase b
  have hb_erase : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hsum_rest : ∑ i ∈ rest, u i = ∑ i ∈ rest, v i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_erase.mp hi
    exact hagree i (Finset.mem_erase.mp hi'.2).1 hi'.1
  have hsq_rest : ∑ i ∈ rest, u i ^ 2 = ∑ i ∈ rest, v i ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_erase.mp hi
    rw [hagree i (Finset.mem_erase.mp hi'.2).1 hi'.1]
  have hsplit_sum (w : n → R) : ∑ i : n, w i = w a + (w b + ∑ i ∈ rest, w i) := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) w hb_erase]
  have hsplit_sq (w : n → R) : ∑ i : n, w i ^ 2 = w a ^ 2 + (w b ^ 2 + ∑ i ∈ rest, w i ^ 2) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ w i ^ 2) (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) (fun i ↦ w i ^ 2) hb_erase]
  rw [hsplit_sum u, hsplit_sum v, hsum_rest] at hsum
  rw [hsplit_sq u, hsplit_sq v, hsq_rest] at hsq
  have h2 : u a + u b = v a + v b := by
    rw [← add_assoc, ← add_assoc] at hsum
    exact add_right_cancel hsum
  have hsq2 : u a ^ 2 + u b ^ 2 = v a ^ 2 + v b ^ 2 := by
    rw [← add_assoc, ← add_assoc] at hsq
    exact add_right_cancel hsq
  exact eq_or_eq_swap_of_add_eq_of_sq_add_sq_eq h2 hsq2

end KapoorRowColSum

/-! ### 3. Grover diffusion matrix and concrete witnesses -/

section GroverMatrix

variable (n : ℕ) (K : Type*)

/-- The Grover diffusion matrix of order `n` over a division ring `K`, whose `(i, j)`-entry is
`2 / (n : K) - δ_{ij}`. Over a field of characteristic not dividing `n`, this is an involutive
orthogonal permutative matrix in `Matrix.permSpan (Fin n) K`. -/
def groverMatrix [DivisionRing K] : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j ↦ (2 : K) / (n : K) - if i = j then 1 else 0

/-- Definitional characterization of `Matrix.groverMatrix`. -/
theorem groverMatrix_def [DivisionRing K] :
    groverMatrix n K = Matrix.of fun i j ↦ (2 : K) / (n : K) - if i = j then 1 else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.groverMatrix`. -/
@[simp, grind =]
theorem groverMatrix_apply [DivisionRing K] (i j : Fin n) :
    groverMatrix n K i j = (2 : K) / (n : K) - if i = j then 1 else 0 := by
  rfl

variable {n K}

/-- The Grover diffusion matrix is symmetric. -/
theorem groverMatrix_transpose [DivisionRing K] :
    (groverMatrix n K)ᵀ = groverMatrix n K := by
  ext i j
  simp only [transpose_apply, groverMatrix_apply, eq_comm]

/-- The Grover diffusion matrix is an involution (`G * G = 1`) whenever `(n : K) ≠ 0`. -/
theorem groverMatrix_mul_self [Field K] (hn : (n : K) ≠ 0) :
    groverMatrix n K * groverMatrix n K = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  have h1 : ∀ k : Fin n,
      groverMatrix n K i k * groverMatrix n K k j =
        ((2 : K) / (n : K)) ^ 2 -
          (if i = k then (2 : K) / (n : K) else 0) -
          (if k = j then (2 : K) / (n : K) else 0) +
          (if i = k ∧ k = j then (1 : K) else 0) := by
    intro k
    by_cases hik : i = k
    · subst hik
      by_cases hkj : i = j
      · subst hkj; simp [groverMatrix_apply]; ring
      · simp [groverMatrix_apply, hkj]; ring
    · by_cases hkj : k = j
      · subst hkj; simp [groverMatrix_apply, hik]; ring
      · simp [groverMatrix_apply, hik, hkj]; ring
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hs1 : (∑ k : Fin n, if i = k then (2 : K) / (n : K) else 0) = (2 : K) / (n : K) := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  have hs2 : (∑ k : Fin n, if k = j then (2 : K) / (n : K) else 0) = (2 : K) / (n : K) := by
    rw [Finset.sum_eq_single j] <;> simp +contextual
  have hs3 : (∑ k : Fin n, if i = k ∧ k = j then (1 : K) else 0) =
      (1 : Matrix (Fin n) (Fin n) K) i j := by
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro k _
        split_ifs with h
        · exact absurd (h.1.trans h.2) hij
        · rfl
  rw [hs1, hs2, hs3]
  have hcancel : (n : K) * ((2 : K) / (n : K)) ^ 2 - (2 : K) / (n : K) - (2 : K) / (n : K) = 0 := by
    field_simp [hn]
    ring
  linear_combination hcancel

/-- The Grover diffusion matrix lies in `Matrix.orthogonalGroup (Fin n) K` whenever
`(n : K) ≠ 0`. -/
theorem groverMatrix_mem_orthogonalGroup [Field K] (hn : (n : K) ≠ 0) :
    groverMatrix n K ∈ Matrix.orthogonalGroup (Fin n) K := by
  rw [mem_orthogonalGroup_iff, groverMatrix_transpose, groverMatrix_mul_self hn]

/-- Every Grover diffusion matrix is permutative. -/
theorem isPermutative_groverMatrix [DivisionRing K] (n : ℕ) :
    (groverMatrix n K).IsPermutative := by
  rw [isPermutative_iff]
  intro i₁ i₂
  refine ⟨Equiv.swap i₁ i₂, fun j ↦ ?_⟩
  simp only [groverMatrix_apply]
  by_cases hj₁ : j = i₁
  · subst hj₁
    by_cases h12 : j = i₂
    · simp [h12]
    · simp [h12, Ne.symm h12]
  · by_cases hj₂ : j = i₂
    · subst hj₂
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hj₁ hj₂]
      simp [Ne.symm hj₁, Ne.symm hj₂]

/-- The Grover diffusion matrix is an orthogonal permutative matrix whenever `(n : K) ≠ 0`. -/
theorem isOrthogonalPermutative_groverMatrix [Field K] (hn : (n : K) ≠ 0) :
    (groverMatrix n K).IsOrthogonalPermutative :=
  (isOrthogonalPermutative_iff _).mpr ⟨groverMatrix_mem_orthogonalGroup hn,
    isPermutative_groverMatrix n⟩

/-- The Grover diffusion matrix belongs to `Matrix.permSpan (Fin n) K`. -/
theorem groverMatrix_mem_permSpan [DivisionRing K] (n : ℕ) :
    groverMatrix n K ∈ permSpan (Fin n) K := by
  have hdecomp : groverMatrix n K =
      ((2 : K) / (n : K)) • (Matrix.of fun (_ _ : Fin n) ↦ (1 : K)) -
        (1 : Matrix (Fin n) (Fin n) K) := by
    ext i j
    simp [groverMatrix_apply, Matrix.one_apply]
  rw [hdecomp]
  exact sub_mem (Submodule.smul_mem _ _ allOnes_mem_permSpan) one_mem_permSpan

end GroverMatrix

section Witnesses

/-- Concrete `Fin 4` orthogonal permutative witness: the `4 × 4` real Grover matrix. -/
theorem isOrthogonalPermutative_groverMatrix_four :
    (groverMatrix 4 ℝ).IsOrthogonalPermutative :=
  isOrthogonalPermutative_groverMatrix (n := 4) (K := ℝ) (by norm_num)

/-- The `4 × 4` real Grover matrix lies in `Matrix.permSpan (Fin 4) ℝ`. -/
theorem groverMatrix_four_mem_permSpan :
    groverMatrix 4 ℝ ∈ permSpan (Fin 4) ℝ :=
  groverMatrix_mem_permSpan 4

/-- The `2 × 2` all-ones real matrix is permutative. -/
theorem isPermutative_allOnes_fin_two :
    (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)).IsPermutative :=
  IsPermutative.const 1

/-- The `2 × 2` all-ones real matrix belongs to `Matrix.permSpan (Fin 2) ℝ`. -/
theorem allOnes_fin_two_mem_permSpan :
    (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) ∈ permSpan (Fin 2) ℝ :=
  allOnes_mem_permSpan

/-- The `2 × 2` all-ones real matrix is not orthogonal (by Kapoor's row-sum criterion, since its
row sum is `2 ≠ ± 1`). -/
theorem allOnes_fin_two_not_mem_orthogonalGroup :
    (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)) ∉ Matrix.orthogonalGroup (Fin 2) ℝ := by
  intro hOrth
  have hsq := sq_eq_one_of_mem_orthogonalGroup_of_row_col_sum_eq hOrth
    (s := (2 : ℝ)) (fun _ ↦ by simp) (fun _ ↦ by simp)
  norm_num at hsq

/-- The `2 × 2` all-ones real matrix is permutative but not orthogonal permutative. -/
theorem not_isOrthogonalPermutative_allOnes_fin_two :
    ¬ (Matrix.of fun (_ _ : Fin 2) ↦ (1 : ℝ)).IsOrthogonalPermutative :=
  fun h ↦ allOnes_fin_two_not_mem_orthogonalGroup h.mem_orthogonalGroup

end Witnesses

end Matrix

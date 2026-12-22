module

public import PaperLib.Analysis.OperatorAlgebraClassification.CrossedProduct

/-!
# Universal Property and Functoriality of $A \rtimes_\alpha \mathbb{Z}$

Establishes the full universal property of `CrossedProductZ π α` for covariant representations
into arbitrary Hilbert spaces and unital $C^*$-algebras via finite matrix compression
(`cstarMatrixRep`) and Følner vectors, together with functoriality (`CrossedProductZ.map`,
`CrossedProductZ.congrEquiv`) and pointwise continuity of families of lifts
(`CrossedProductZ.continuous_lift`).

## Main declarations

- `cstarMatrixRep`, `cstarMatrixRep_injective`, `norm_cstarMatrixRep_le_of_injective`:
  Hilbert-space matrix representations of `CStarMatrix (Fin N) (Fin N) A` and norm domination by
  any faithful representation.
- `covariantPoly`, `norm_covariantPoly_le_crossedPoly`: covariant Laurent polynomials and Følner
  norm domination against `crossedPoly`.
- `CrossedProductZ.liftRep`, `CrossedProductZ.liftOfIsometry`, `CrossedProductZ.liftOrdered`,
  `CrossedProductZ.lift`: Hilbert-space and general unital $C^*$-algebra universal property of
  `CrossedProductZ π α`.
- `CrossedProductZ.map`, `CrossedProductZ.congrEquiv`, `CrossedProductZ.continuous_lift`:
  functoriality, representation-independence up to $*$-isomorphism, and continuity of families of
  covariant lifts.
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 4: Finite Matrix Compression and Full Universal Property -/

section MatrixCompression

private lemma clm_comp_sum' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (T : F →L[ℂ] G) (f : ι → (E →L[ℂ] F)) :
    T.comp (∑ i ∈ s, f i) = ∑ i ∈ s, T.comp (f i) := by
  ext x; simp

private lemma clm_sum_comp' {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
    {ι : Type*} (s : Finset ι) (f : ι → (F →L[ℂ] G)) (T : E →L[ℂ] F) :
    (∑ i ∈ s, f i).comp T = ∑ i ∈ s, (f i).comp T := by
  ext x; simp

/-- Representation of `CStarMatrix (Fin N) (Fin N) A` on `HilbertSeq H` induced by a unital
representation $\pi : A \to \mathcal{B}(H)$. -/
noncomputable def cstarMatrixRep {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (N : ℕ) :
    CStarMatrix (Fin N) (Fin N) A →⋆ₙₐ[ℂ] (HilbertSeq H →L[ℂ] HilbertSeq H) where
  toFun M := ∑ i : Fin N, ∑ j : Fin N,
    (coordIncl H i.val).comp ((π (M i j)).comp (coordEval H j.val))
  map_zero' := by
    simp only [CStarMatrix.zero_apply, map_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, Finset.sum_const_zero]
  map_add' M₁ M₂ := by
    simp only [CStarMatrix.add_apply, map_add, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [CStarMatrix.smul_apply, map_smul, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.comp_smul, Finset.smul_sum]; rfl
  map_mul' M₁ M₂ := by
    calc ∑ i : Fin N, ∑ j : Fin N,
            (coordIncl H i.val).comp ((π ((M₁ * M₂) i j)).comp (coordEval H j.val))
        = ∑ i : Fin N, ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N,
            ((coordIncl H i.val).comp ((π (M₁ i k)).comp (coordEval H k.val))) *
            ((coordIncl H l.val).comp ((π (M₂ l j)).comp (coordEval H j.val))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ∑ j : Fin N, (coordIncl H i.val).comp ((π ((M₁ * M₂) i j)).comp (coordEval H j.val))
              = ∑ j : Fin N, ∑ k : Fin N,
                  (coordIncl H i.val).comp ((π (M₁ i k) * π (M₂ k j)).comp
                      (coordEval H j.val)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [CStarMatrix.mul_apply, map_sum, clm_sum_comp', clm_comp_sum']
                refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]
            _ = ∑ k : Fin N, ∑ j : Fin N,
                  (coordIncl H i.val).comp ((π (M₁ i k) * π (M₂ k j)).comp (coordEval H j.val)) :=
                Finset.sum_comm
            _ = ∑ k : Fin N, ∑ l : Fin N, ∑ j : Fin N,
                  ((coordIncl H i.val).comp ((π (M₁ i k)).comp (coordEval H k.val))) *
                  ((coordIncl H l.val).comp ((π (M₂ l j)).comp (coordEval H j.val))) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                symm
                rw [Finset.sum_eq_single k]
                · refine Finset.sum_congr rfl fun j _ ↦ ?_
                  simp only [coordIncl_comp_coordEval_mul, ↓reduceIte]
                · intro l _ hlk
                  refine Finset.sum_eq_zero fun j _ ↦ ?_
                  have hne : k.val ≠ l.val := fun h ↦ hlk (Fin.ext h.symm)
                  simp only [coordIncl_comp_coordEval_mul, hne, ↓reduceIte]
                · intro hk; exact absurd (Finset.mem_univ k) hk
      _ = (∑ i : Fin N, ∑ k : Fin N,
              (coordIncl H i.val).comp ((π (M₁ i k)).comp (coordEval H k.val))) *
            (∑ l : Fin N, ∑ j : Fin N,
              (coordIncl H l.val).comp ((π (M₂ l j)).comp (coordEval H j.val))) := by
          symm
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
  map_star' M := by
    simp only [star_sum, star_coordIncl_comp_coordEval]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [CStarMatrix.star_apply, map_star]

/-- Coordinate action of `cstarMatrixRep π N M` on `HilbertSeq H`. -/
lemma cstarMatrixRep_apply_coord {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) A)
    (ξ : HilbertSeq H) (n : ℕ) :
    cstarMatrixRep π N M ξ n =
      if h : n < N then ∑ j : Fin N, π (M ⟨n, h⟩ j) (ξ j.val) else 0 := by
  have h1 : cstarMatrixRep π N M ξ n =
      ∑ i : Fin N, ∑ j : Fin N,
        (coordEval H n) ((coordIncl H i.val) (π (M i j) (ξ j.val))) := by
    change (coordEval H n) ((∑ i : Fin N, ∑ j : Fin N,
      (coordIncl H i.val).comp ((π (M i j)).comp (coordEval H j.val))) ξ) = _
    simp only [sum_apply, map_sum, ContinuousLinearMap.comp_apply,
      coordEval_apply]
  rw [h1]
  have hterm : ∀ (i j : Fin N),
      (coordEval H n) ((coordIncl H i.val) (π (M i j) (ξ j.val))) =
        if n = i.val then π (M i j) (ξ j.val) else 0 := fun i j ↦ by
    change ((coordEval H n).comp (coordIncl H i.val)) (π (M i j) (ξ j.val)) = _
    rw [coordEval_comp_coordIncl]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases h : n < N
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro i _ hne
      have hne' : n ≠ i.val := fun heq ↦ hne (Fin.ext heq.symm)
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : n ≠ i.val := fun heq ↦ h (heq ▸ i.isLt)
    simp [hne]

/-- If $\pi$ is injective, then `cstarMatrixRep π N` is injective. -/
lemma cstarMatrixRep_injective {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (N : ℕ) :
    Function.Injective (cstarMatrixRep π N) := by
  intro M₁ M₂ hM
  refine CStarMatrix.ext fun i j ↦ hπ ?_
  ext v
  have h := congrArg (fun T : HilbertSeq H →L[ℂ] HilbertSeq H ↦ T (coordIncl H j.val v) i.val) hM
  rw [cstarMatrixRep_apply_coord, cstarMatrixRep_apply_coord] at h
  simp only [i.isLt, ↓reduceDIte] at h
  have hsimp : ∀ M : CStarMatrix (Fin N) (Fin N) A,
      ∑ l : Fin N, π (M i l) (coordIncl H j.val v l.val) = π (M i j) v := fun M ↦ by
    rw [Finset.sum_eq_single j]
    · simp [lp.single_apply]
    · intro l _ hlj
      have hne : l.val ≠ j.val := fun heq ↦ hlj (Fin.ext heq)
      simp [lp.single_apply, hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simpa only [hsimp] using h

private lemma norm_cstarMatrixRep_le_of_injective_ordered {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) A) :
    ‖cstarMatrixRep ρ N M‖ ≤ ‖cstarMatrixRep π N M‖ := by
  have h1 : ‖cstarMatrixRep ρ N M‖ ≤ ‖M‖ := NonUnitalStarAlgHom.norm_apply_le _ M
  have h2 : ‖M‖ = ‖cstarMatrixRep π N M‖ :=
    (NonUnitalStarAlgHom.norm_map (cstarMatrixRep π N) (cstarMatrixRep_injective hπ N) M).symm
  exact h1.trans_eq h2

/-- Any representation of `CStarMatrix (Fin N) (Fin N) A` is norm-dominated by any faithful
representation `cstarMatrixRep π N`. -/
theorem norm_cstarMatrixRep_le_of_injective {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (N : ℕ) (M : CStarMatrix (Fin N) (Fin N) A) :
    ‖cstarMatrixRep ρ N M‖ ≤ ‖cstarMatrixRep π N M‖ :=
  @norm_cstarMatrixRep_le_of_injective_ordered _ _ _ _ _ _ _ _ _ _
    (CStarAlgebra.spectralOrder A) (CStarAlgebra.spectralOrderedRing A) π hπ ρ N M

private lemma norm_unitary_clm_apply {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (u : unitary (K →L[ℂ] K)) (v : K) : ‖(u : K →L[ℂ] K) v‖ = ‖v‖ := by
  have hinner : ⟪(u : K →L[ℂ] K) v, (u : K →L[ℂ] K) v⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    change ⟪(star (u : K →L[ℂ] K) * (u : K →L[ℂ] K)) v, v⟫_ℂ = ⟪v, v⟫_ℂ
    rw [Unitary.star_mul_self_of_mem u.property]; rfl
  have hsq : ‖(u : K →L[ℂ] K) v‖ ^ 2 = ‖v‖ ^ 2 := by
    have hre := congrArg Complex.re hinner
    simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
      Complex.ofReal_re] using hre
  exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq

private lemma covariant_zpow_mul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) (m : ℤ) (a : A) :
    ((W ^ m : unitary B) : B) * ρ a = ρ (autZp α m a) * ((W ^ m : unitary B) : B) := by
  have hcov_inv : ∀ x, (star (W : B)) * ρ x = ρ (α.symm x) * (star (W : B)) := fun x ↦ by
    have h := congrArg (fun z ↦ (star (W : B)) * z * (star (W : B))) (hcov (α.symm x))
    rw [α.apply_symm_apply] at h
    simp only [mul_assoc, Unitary.mul_star_self_of_mem W.property, mul_one] at h
    rw [← mul_assoc (star (W : B)) (W : B), Unitary.star_mul_self_of_mem W.property, one_mul] at h
    exact h.symm
  induction m using Int.induction_on generalizing a with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Submonoid.coe_mul, mul_assoc, hcov, ← mul_assoc, ih (α a), mul_assoc,
      autPow_apply_succ]
    have hcomm : autZp α k (α a) = α (autZp α k a) := by
      rw [← autPow_apply_succ, ← autZp_one α a, ← autZp_add, add_comm, autZp_add, autZp_one]
    rw [hcomm]
  | pred k ih =>
    rw [zpow_sub_one, Submonoid.coe_mul, mul_assoc]
    change ((W ^ (-(k : ℤ)) : unitary B) : B) * (star (W : B) * ρ a) = _
    rw [hcov_inv, ← mul_assoc, ih (α.symm a), mul_assoc, autPow_apply_pred]
    have hcomm : autZp α (-(k : ℤ)) (α.symm a) = α.symm (autZp α (-(k : ℤ)) a) := by
      rw [← autZp_neg_one α a, ← autZp_add, ← autPow_apply_pred, sub_eq_add_neg]
    rw [hcomm]; rfl

/-- Finite-window isometric partial embedding $J_M : \ell^2(\mathbb{N}, H) \to
\ell^2(\mathbb{Z}, H)$ preserving coordinates $0, \dots, M-1$. -/
private noncomputable def windowEmbedZ (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : ℕ) :
    HilbertSeq H →L[ℂ] HilbertZ H :=
  ∑ j : Fin M, (coordInclZ H (j.val : ℤ)).comp (coordEval H j.val)

private lemma windowEmbedZ_apply (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : ℕ) (ξ : HilbertSeq H) (k : ℤ) :
    windowEmbedZ H M ξ k =
      ∑ j : Fin M, if k = (j.val : ℤ) then ξ j.val else 0 := by
  change (coordEvalZ H k) ((∑ j : Fin M,
    (coordInclZ H (j.val : ℤ)).comp (coordEval H j.val)) ξ) = _
  simp only [sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    coordEval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change ((coordEvalZ H k).comp (coordInclZ H (j.val : ℤ))) (ξ j.val) = _
  rw [coordEvalZ_comp_coordInclZ]
  split_ifs <;> simp

private lemma norm_windowEmbedZ_le (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (M : ℕ) :
    ‖windowEmbedZ H M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ ?_
  rw [one_mul]
  let S : Finset ℤ := Finset.univ.image (fun j : Fin M ↦ (j.val : ℤ))
  have hzero : ∀ k : ℤ, k ∉ S → ‖windowEmbedZ H M ξ k‖ ^ 2 = 0 := fun k hk ↦ by
    rw [windowEmbedZ_apply]
    have hsum0 : ∑ j : Fin M, (if k = (j.val : ℤ) then ξ j.val else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hne : k ≠ (j.val : ℤ) := fun heq ↦ hk (Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
          heq.symm⟩)
        simp [hne]
    rw [hsum0, norm_zero, zero_pow (by norm_num)]
  have hsum_eq : ∑ k ∈ S, ‖windowEmbedZ H M ξ k‖ ^ 2 = ∑ j : Fin M, ‖ξ j.val‖ ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by exact_mod_cast hab))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [windowEmbedZ_apply, Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      have hne : (j.val : ℤ) ≠ (l.val : ℤ) := fun h ↦ hlj (Fin.ext (by exact_mod_cast h.symm))
      simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hhas : HasSum (fun k : ℤ ↦ ‖windowEmbedZ H M ξ k‖ ^ 2) (∑ j : Fin M, ‖ξ j.val‖ ^ 2) := by
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero hzero
  have hsq1 : ‖windowEmbedZ H M ξ‖ ^ 2 = ∑ j : Fin M, ‖ξ j.val‖ ^ 2 :=
    (hasSum_norm_sq_hilbertZ (windowEmbedZ H M ξ)).unique hhas
  have hsq2 : ∑ j : Fin M, ‖ξ j.val‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    have hinj : ∑ n ∈ Finset.range M, ‖ξ n‖ ^ 2 = ∑ j : Fin M, ‖ξ j.val‖ ^ 2 :=
      (Fin.sum_univ_eq_sum_range (fun n ↦ ‖ξ n‖ ^ 2) M).symm
    rw [← hinj]
    exact sum_le_hasSum (Finset.range M) (fun _ _ ↦ sq_nonneg _) (hasSum_norm_sq_hilbertSeq ξ)
  exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (norm_nonneg _) (hsq1 ▸ hsq2)

private lemma adjoint_windowEmbedZ_apply (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : ℕ)
    (η : HilbertZ H) (n : ℕ) :
    (windowEmbedZ H M).adjoint η n = if n < M then η (n : ℤ) else 0 := by
  have hadj : (windowEmbedZ H M).adjoint =
      ∑ j : Fin M, (coordIncl H j.val).comp (coordEvalZ H (j.val : ℤ)) := by
    rw [windowEmbedZ, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_comp, adjoint_coordInclZ, adjoint_coordEval]
  rw [hadj]
  change (coordEval H n) ((∑ j : Fin M,
    (coordIncl H j.val).comp (coordEvalZ H (j.val : ℤ))) η) = _
  simp only [sum_apply, map_sum, ContinuousLinearMap.comp_apply,
    coordEvalZ_apply]
  have hterm : ∀ j : Fin M,
      (coordEval H n) ((coordIncl H j.val) (η (j.val : ℤ))) =
        if n = j.val then η (j.val : ℤ) else 0 := fun j ↦ by
    change ((coordEval H n).comp (coordIncl H j.val)) (η (j.val : ℤ)) = _
    rw [coordEval_comp_coordIncl]
    split_ifs <;> simp
  simp_rw [hterm]
  by_cases h : n < M
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨n, h⟩]
    · simp
    · intro j _ hj
      have hne : n ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : n ≠ j.val := fun heq ↦ h (heq ▸ j.isLt)
    simp [hne]

/-- Covariant Laurent polynomial $\sum_k W^k \rho(c_k)$ in a unital $C^*$-algebra $B$. -/
noncomputable def covariantPoly {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B) (c : ℤ →₀ A) : B :=
  c.sum fun k a ↦ ((W ^ k : unitary B) : B) * ρ a

/-- `covariantPoly` sends the zero coefficient function to $0$. -/
lemma covariantPoly_zero {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B) : covariantPoly ρ W 0 = 0 := by
  simp [covariantPoly]

/-- Evaluation of `covariantPoly` on a single monomial `Finsupp.single k a`. -/
lemma covariantPoly_single {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B) (k : ℤ) (a : A) :
    covariantPoly ρ W (Finsupp.single k a) = ((W ^ k : unitary B) : B) * ρ a := by
  rw [covariantPoly, Finsupp.sum_single_index (by simp)]

/-- Additivity of `covariantPoly` in the Laurent coefficient function. -/
lemma covariantPoly_add {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B) (c₁ c₂ : ℤ →₀ A) :
    covariantPoly ρ W (c₁ + c₂) = covariantPoly ρ W c₁ + covariantPoly ρ W c₂ := by
  rw [covariantPoly, covariantPoly, covariantPoly, Finsupp.sum_add_index']
  · intro k; simp
  · intro k a b; rw [map_add, mul_add]

/-- Subtractivity of `covariantPoly` in the Laurent coefficient function. -/
lemma covariantPoly_sub {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B) (c₁ c₂ : ℤ →₀ A) :
    covariantPoly ρ W (c₁ - c₂) = covariantPoly ρ W c₁ - covariantPoly ρ W c₂ := by
  apply eq_sub_of_add_eq
  rw [← covariantPoly_add, sub_add_cancel]

/-- Complex-linearity of `covariantPoly` with respect to scalar multiplication. -/
lemma covariantPoly_smul {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B) (z : ℂ) (c : ℤ →₀ A) :
    covariantPoly ρ W (z • c) = z • covariantPoly ρ W c := by
  induction c using Finsupp.induction_linear with
  | zero => simp [covariantPoly_zero]
  | add c₁ c₂ ih₁ ih₂ =>
    rw [smul_add, covariantPoly_add, covariantPoly_add, smul_add, ih₁, ih₂]
  | single k a =>
    rw [Finsupp.smul_single, covariantPoly_single, covariantPoly_single, map_smul, mul_smul_comm]

/-- **Core norm domination**: for any faithful representation $\pi$ of $A$ and any covariant
representation $(\rho, W)$ of $(A, \alpha)$ on a Hilbert space $K$, the covariant Laurent
polynomial is dominated in norm by the regular crossed-product polynomial. -/
theorem norm_covariantPoly_le_crossedPoly {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K))
    (c : ℤ →₀ A) :
    ‖covariantPoly ρ W c‖ ≤ ‖crossedPoly π α c‖ := by
  let C : ℝ := ‖crossedPoly π α c‖
  let R : ℕ := c.support.sup fun k ↦ k.natAbs
  have hR : ∀ k ∈ c.support, -(R : ℤ) ≤ k ∧ k ≤ (R : ℤ) := fun k hk ↦ by
    have hle : k.natAbs ≤ R := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hk
    omega
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hM_bound : ∀ M : ℕ, 2 * R < M →
      ((M - 2 * R : ℕ) : ℝ) * ‖covariantPoly ρ W c v‖ ^ 2 ≤ (M : ℝ) * (C * ‖v‖) ^ 2 := by
    intro M hM
    let B : CStarMatrix (Fin M) (Fin M) A :=
      CStarMatrix.ofMatrix (Matrix.of fun i j : Fin M ↦
        autZp α (-(j.val : ℤ)) (c ((i.val : ℤ) - (j.val : ℤ))))
    have hcomp_eq : (windowEmbedZ H M).adjoint.comp
        ((crossedPoly π α c).comp (windowEmbedZ H M)) = cstarMatrixRep π M B := by
      ext ξ n
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        adjoint_windowEmbedZ_apply, cstarMatrixRep_apply_coord]
      by_cases hn : n < M
      · simp only [hn, ↓reduceIte, ↓reduceDIte]
        change (coordEvalZ H (n : ℤ)) ((crossedPoly π α c) (windowEmbedZ H M ξ)) = _
        rw [crossedPoly_def, Finsupp.sum, sum_apply, map_sum]
        have hstep : ∀ k ∈ c.support,
            (coordEvalZ H (n : ℤ)) ((bilatShiftPow H k * regularRep π α (c k))
              (windowEmbedZ H M ξ)) =
            ∑ j : Fin M, if (n : ℤ) - k = (j.val : ℤ) then
              π (autZp α (-(j.val : ℤ)) (c k)) (ξ j.val) else 0 := fun k _ ↦ by
          change π (autZp α (-((n : ℤ) - k)) (c k)) (windowEmbedZ H M ξ ((n : ℤ) - k)) = _
          rw [windowEmbedZ_apply, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with heq
          · rw [heq]
          · simp
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hmem : (n : ℤ) - (j.val : ℤ) ∈ c.support
        · rw [Finset.sum_eq_single ((n : ℤ) - (j.val : ℤ))]
          · have hcond : (n : ℤ) - ((n : ℤ) - (j.val : ℤ)) = (j.val : ℤ) := by omega
            simp only [hcond, ↓reduceIte]
            rfl
          · intro k _ hkne
            have hne : (n : ℤ) - k ≠ (j.val : ℤ) := by omega
            simp [hne]
          · intro hnot; exact absurd hmem hnot
        · have hc0 : c ((n : ℤ) - (j.val : ℤ)) = 0 := Finsupp.notMem_support_iff.mp hmem
          have hlhs : ∑ k ∈ c.support,
              (if (n : ℤ) - k =
                  (j.val : ℤ) then π (autZp α (-(j.val : ℤ)) (c k)) (ξ j.val) else 0) =
              0 := Finset.sum_eq_zero fun k hk ↦ by
                have hne : (n : ℤ) - k ≠ (j.val : ℤ) := fun heq ↦
                  hmem (by rwa [show (n : ℤ) - (j.val : ℤ) = k by omega])
                simp [hne]
          rw [hlhs]
          change 0 = π (autZp α (-(j.val : ℤ)) (c ((n : ℤ) - (j.val : ℤ)))) (ξ j.val)
          rw [hc0, map_zero, map_zero, zero_apply]
      · simp only [hn, ↓reduceIte, ↓reduceDIte]
    have hnorm_rhoB : ‖cstarMatrixRep ρ M B‖ ≤ C := by
      have h12 : ‖cstarMatrixRep ρ M B‖ ≤ ‖cstarMatrixRep π M B‖ :=
        norm_cstarMatrixRep_le_of_injective hπ ρ M B
      have h3 : ‖cstarMatrixRep π M B‖ ≤ C := by
        rw [← hcomp_eq]
        calc ‖(windowEmbedZ H M).adjoint.comp ((crossedPoly π α c).comp (windowEmbedZ H M))‖
            ≤ ‖(windowEmbedZ H M).adjoint‖ * ‖(crossedPoly π α c).comp (windowEmbedZ H M)‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ‖(windowEmbedZ H M).adjoint‖ * (C * ‖windowEmbedZ H M‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ 1 * (C * 1) := by
              have hJ := norm_windowEmbedZ_le H M
              have hJa : ‖(windowEmbedZ H M).adjoint‖ = ‖windowEmbedZ H M‖ :=
                ContinuousLinearMap.adjoint.norm_map (windowEmbedZ H M)
              rw [hJa]
              exact mul_le_mul hJ (mul_le_mul_of_nonneg_left hJ (norm_nonneg _))
                (by positivity) zero_le_one
          _ = C := by ring
      exact h12.trans h3
    let η : HilbertSeq K :=
      ∑ j : Fin M, coordIncl K j.val (((W ^ (-(j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) v)
    have hη_coord : ∀ n : ℕ, η n =
        if h : n < M then
          ((W ^ (-(n : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) v
        else 0 := fun n ↦ by
      change (coordEval K n) (∑ j : Fin M,
        coordIncl K j.val (((W ^ (-(j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) v)) = _
      rw [map_sum]
      have hterm : ∀ j : Fin M,
          (coordEval K n) (coordIncl K j.val
            (((W ^ (-(j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) v)) =
          if n = j.val then ((W ^ (-(j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) v else 0 :=
        fun j ↦ by
          change ((coordEval K n).comp (coordIncl K j.val)) _ = _
          rw [coordEval_comp_coordIncl]
          split_ifs <;> simp
      simp_rw [hterm]
      by_cases h : n < M
      · simp only [h, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨n, h⟩]
        · simp
        · intro j _ hj
          have hne : n ≠ j.val := fun heq ↦ hj (Fin.ext heq.symm)
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [h, ↓reduceDIte]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : n ≠ j.val := fun heq ↦ h (heq ▸ j.isLt)
        simp [hne]
    have hη_norm_sq : ‖η‖ ^ 2 = (M : ℝ) * ‖v‖ ^ 2 := by
      have hhas : HasSum (fun n : ℕ ↦ ‖η n‖ ^ 2) ((M : ℝ) * ‖v‖ ^ 2) := by
        have hsum_range : ∑ n ∈ Finset.range M, ‖η n‖ ^ 2 = (M : ℝ) * ‖v‖ ^ 2 := by
          have hterm : ∀ n ∈ Finset.range M, ‖η n‖ ^ 2 = ‖v‖ ^ 2 := fun n hn ↦ by
            have hlt : n < M := Finset.mem_range.mp hn
            simp only [hη_coord n, hlt, ↓reduceDIte, norm_unitary_clm_apply]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← hsum_range]
        exact hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          have hnot : ¬ n < M := by simpa [Finset.mem_range] using hn
          simp [hη_coord n, hnot]
      exact (hasSum_norm_sq_hilbertSeq η).unique hhas
    let I_mid : Finset ℕ := Finset.Ico R (M - R)
    have hmid_val : ∀ n ∈ I_mid, ‖cstarMatrixRep ρ M B η n‖ ^ 2 = ‖covariantPoly ρ W c v‖ ^ 2 := by
      intro n hn
      have hn_ge : R ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_lt_sub : n < M - R := (Finset.mem_Ico.mp hn).2
      have hn_lt : n < M := by omega
      have hact : cstarMatrixRep ρ M B η n =
          ((W ^ (-(n : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) (covariantPoly ρ W c v) := by
        rw [cstarMatrixRep_apply_coord]
        simp only [hn_lt, ↓reduceDIte]
        have hstep : ∀ j : Fin M,
            ρ (B ⟨n, hn_lt⟩ j) (η j.val) =
            ((W ^ (-(n : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K)
              ((((W ^ ((n : ℤ) - (j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) *
                ρ (c ((n : ℤ) - (j.val : ℤ)))) v) := fun j ↦ by
          rw [hη_coord j.val]
          simp only [j.isLt, ↓reduceDIte]
          change (ρ (autZp α (-(j.val : ℤ)) (c ((n : ℤ) - (j.val : ℤ)))) *
            ((W ^ (-(j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K)) v = _
          rw [← covariant_zpow_mul α ρ W hcov]
          have hzpow : ((W ^ (-(j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) =
              ((W ^ (-(n : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) *
              ((W ^ ((n : ℤ) - (j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) := by
            rw [← Submonoid.coe_mul, ← zpow_add]
            congr 2; omega
          rw [hzpow, mul_assoc]; rfl
        simp_rw [hstep, ← map_sum]
        congr 1
        rw [covariantPoly, Finsupp.sum, sum_apply]
        let S_fin : Finset (Fin M) :=
          Finset.univ.filter fun j : Fin M ↦ (n : ℤ) - (j.val : ℤ) ∈ c.support
        have hsub :
            ∑ j : Fin M,
                (((W ^ ((n : ℤ) - (j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) *
                  ρ (c ((n : ℤ) - (j.val : ℤ)))) v =
              ∑ j ∈ S_fin,
                (((W ^ ((n : ℤ) - (j.val : ℤ)) : unitary (K →L[ℂ] K)) : K →L[ℂ] K) *
                  ρ (c ((n : ℤ) - (j.val : ℤ)))) v := by
          symm
          refine Finset.sum_subset (Finset.subset_univ S_fin) fun j _ hj ↦ ?_
          have hnot : (n : ℤ) - (j.val : ℤ) ∉ c.support := by
            simpa only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and] using hj
          rw [Finsupp.notMem_support_iff.mp hnot, map_zero, mul_zero, zero_apply]
        rw [hsub]
        refine Finset.sum_nbij' (fun j : Fin M ↦ (n : ℤ) - (j.val : ℤ))
          (fun k : ℤ ↦ if hk : 0 ≤ (n : ℤ) - k ∧ ((n : ℤ) - k).toNat < M then
            ⟨((n : ℤ) - k).toNat, hk.2⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          exact (Finset.mem_filter.mp hj).2
        · intro k hk
          have ⟨hlo, hhi⟩ := hR k hk
          have hcond : 0 ≤ (n : ℤ) - k ∧ ((n : ℤ) - k).toNat < M := by omega
          simp only [S_fin, Finset.mem_filter, Finset.mem_univ, true_and, hcond, ↓reduceDIte]
          convert hk using 1; omega
        · intro j _
          have hcond : 0 ≤ (n : ℤ) - ((n : ℤ) - (j.val : ℤ)) ∧
              ((n : ℤ) - ((n : ℤ) - (j.val : ℤ))).toNat < M := by
            constructor
            · omega
            · have heq : ((n : ℤ) - ((n : ℤ) - (j.val : ℤ))).toNat = j.val := by omega
              rw [heq]; exact j.isLt
          simp only [hcond, and_self, ↓reduceDIte]
          apply Fin.ext; dsimp; omega
        · intro k hk
          have ⟨hlo, hhi⟩ := hR k hk
          have hcond : 0 ≤ (n : ℤ) - k ∧ ((n : ℤ) - k).toNat < M := by omega
          simp only [hcond, and_self, ↓reduceDIte]
          omega
        · intro j _; rfl
      rw [hact, norm_unitary_clm_apply]
    have hsum_le : ((M - 2 * R : ℕ) : ℝ) * ‖covariantPoly ρ W c v‖ ^ 2 ≤
        ‖cstarMatrixRep ρ M B η‖ ^ 2 := by
      have hcard : I_mid.card = M - 2 * R := by
        simp only [I_mid, Nat.card_Ico]; omega
      calc ((M - 2 * R : ℕ) : ℝ) * ‖covariantPoly ρ W c v‖ ^ 2
          = ∑ n ∈ I_mid, ‖cstarMatrixRep ρ M B η n‖ ^ 2 := by
            rw [Finset.sum_congr rfl hmid_val, Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ‖cstarMatrixRep ρ M B η‖ ^ 2 :=
            sum_le_hasSum I_mid (fun _ _ ↦ sq_nonneg _)
              (hasSum_norm_sq_hilbertSeq (cstarMatrixRep ρ M B η))
    have hnorm_eta : ‖cstarMatrixRep ρ M B η‖ ^ 2 ≤ (M : ℝ) * (C * ‖v‖) ^ 2 := by
      have hle : ‖cstarMatrixRep ρ M B η‖ ≤ C * ‖η‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hnorm_rhoB (norm_nonneg _))
      calc ‖cstarMatrixRep ρ M B η‖ ^ 2
          ≤ (C * ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = C ^ 2 * ‖η‖ ^ 2 := mul_pow C ‖η‖ 2
        _ = C ^ 2 * ((M : ℝ) * ‖v‖ ^ 2) := by rw [hη_norm_sq]
        _ = (M : ℝ) * (C * ‖v‖) ^ 2 := by ring
    exact hsum_le.trans hnorm_eta
  by_contra hlt
  push Not at hlt
  have hsq_lt : (C * ‖v‖) ^ 2 < ‖covariantPoly ρ W c v‖ ^ 2 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have hdiff_pos : 0 < ‖covariantPoly ρ W c v‖ ^ 2 - (C * ‖v‖) ^ 2 := sub_pos.mpr hsq_lt
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((2 * R : ℝ) * ‖covariantPoly ρ W c v‖ ^ 2 /
    (‖covariantPoly ρ W c v‖ ^ 2 - (C * ‖v‖) ^ 2))
  let M : ℕ := max M₀ (2 * R + 1)
  have hM_gt : 2 * R < M := lt_of_lt_of_le (Nat.lt_succ_self (2 * R)) (le_max_right _ _)
  have hM_real : (2 * R : ℝ) * ‖covariantPoly ρ W c v‖ ^ 2 /
      (‖covariantPoly ρ W c v‖ ^ 2 - (C * ‖v‖) ^ 2) < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ (2 * R + 1))
  have hmul : (2 * R : ℝ) * ‖covariantPoly ρ W c v‖ ^ 2 <
      (M : ℝ) * (‖covariantPoly ρ W c v‖ ^ 2 - (C * ‖v‖) ^ 2) :=
    (div_lt_iff₀ hdiff_pos).mp hM_real
  have hbd := hM_bound M hM_gt
  have hcast : ((M - 2 * R : ℕ) : ℝ) = (M : ℝ) - (2 * R : ℝ) := by
    rw [Nat.cast_sub (le_of_lt hM_gt), Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast] at hbd
  nlinarith

/-- Every element of `CrossedProductZ π α` is the norm limit of a sequence of Laurent
polynomials. -/
lemma exists_poly_seq_tendsto {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (x : CrossedProductZ π α) :
    ∃ c : ℕ → (ℤ →₀ A),
      Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (c n)) Filter.atTop (nhds x) := by
  have hmem : ∀ n : ℕ, ∃ c : ℤ →₀ A,
      dist (CrossedProductZ.poly π α c) x < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, hy, ⟨c, rfl⟩⟩ := Metric.dense_iff.mp (CrossedProductZ.dense_range_poly π α)
      x (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨c, Metric.mem_ball.mp hy⟩
  refine ⟨fun n ↦ (hmem n).choose, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ lt_trans (hmem n).choose_spec ?_⟩
  have hle : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) hle) hN

/-- Any covariant polynomial image of a convergent Laurent-polynomial sequence converges in
$\mathcal{B}(K)$. -/
lemma tendsto_covariantPoly_of_tendsto {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K))
    {x : CrossedProductZ π α} {c : ℕ → (ℤ →₀ A)}
    (hc : Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (c n)) Filter.atTop (nhds x)) :
    ∃ T : K →L[ℂ] K,
      Filter.Tendsto (fun n ↦ covariantPoly ρ W (c n)) Filter.atTop (nhds T) := by
  have hcauchy : CauchySeq (fun n ↦ covariantPoly ρ W (c n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← covariantPoly_sub]
    calc ‖covariantPoly ρ W (c m - c n)‖
        ≤ ‖crossedPoly π α (c m - c n)‖ := norm_covariantPoly_le_crossedPoly hπ α ρ W hcov _
      _ = dist (CrossedProductZ.poly π α (c m)) (CrossedProductZ.poly π α (c n)) := by
          rw [dist_eq_norm]
          change ‖crossedPoly π α (c m - c n)‖ = ‖crossedPoly π α (c m) - crossedPoly π α (c n)‖
          congr 1
          apply eq_sub_of_add_eq
          rw [← crossedPoly_add, sub_add_cancel]
      _ < ε := hN m hm n hn
  exact cauchySeq_tendsto_of_complete hcauchy

/-- The limit of covariant Laurent polynomials depends only on the limit in
`CrossedProductZ π α`. -/
lemma tendsto_covariantPoly_unique {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K))
    {x : CrossedProductZ π α} {c₁ c₂ : ℕ → (ℤ →₀ A)} {T₁ T₂ : K →L[ℂ] K}
    (hc₁ : Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (c₁ n)) Filter.atTop (nhds x))
    (hc₂ : Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (c₂ n)) Filter.atTop (nhds x))
    (hT₁ : Filter.Tendsto (fun n ↦ covariantPoly ρ W (c₁ n)) Filter.atTop (nhds T₁))
    (hT₂ : Filter.Tendsto (fun n ↦ covariantPoly ρ W (c₂ n)) Filter.atTop (nhds T₂)) :
    T₁ = T₂ := by
  have hsub_zero : Filter.Tendsto (fun n ↦ covariantPoly ρ W (c₁ n) - covariantPoly ρ W (c₂ n))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdiff : Filter.Tendsto
        (fun n ↦ CrossedProductZ.poly π α (c₁ n) - CrossedProductZ.poly π α (c₂ n))
        Filter.atTop (nhds 0) := by
      simpa only [sub_self] using hc₁.sub hc₂
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right, ← covariantPoly_sub]
    calc ‖covariantPoly ρ W (c₁ n - c₂ n)‖
        ≤ ‖crossedPoly π α (c₁ n - c₂ n)‖ := norm_covariantPoly_le_crossedPoly hπ α ρ W hcov _
      _ = dist (CrossedProductZ.poly π α (c₁ n) - CrossedProductZ.poly π α (c₂ n)) 0 := by
          rw [dist_zero_right]
          change ‖crossedPoly π α (c₁ n - c₂ n)‖ =
            ‖crossedPoly π α (c₁ n) - crossedPoly π α (c₂ n)‖
          congr 1
          apply eq_sub_of_add_eq
          rw [← crossedPoly_add, sub_add_cancel]
      _ < ε := hN n hn
  exact sub_eq_zero.mp (tendsto_nhds_unique (hT₁.sub hT₂) hsub_zero)

/-- Common Laurent-polynomial witness for the product of two polynomials in `crossedPoly` and
`covariantPoly`. -/
lemma exists_mul_poly_pair {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) (c₁ c₂ : ℤ →₀ A) :
    ∃ c₃ : ℤ →₀ A,
      crossedPoly π α c₁ * crossedPoly π α c₂ = crossedPoly π α c₃ ∧
      covariantPoly ρ W c₁ * covariantPoly ρ W c₂ = covariantPoly ρ W c₃ := by
  induction c₁ using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [crossedPoly_zero], by simp [covariantPoly_zero]⟩
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁, hf₁⟩ := ih₁
    obtain ⟨e₂, he₂, hf₂⟩ := ih₂
    exact ⟨e₁ + e₂, by rw [crossedPoly_add, add_mul, he₁, he₂, crossedPoly_add],
      by rw [covariantPoly_add, add_mul, hf₁, hf₂, covariantPoly_add]⟩
  | single k a =>
    induction c₂ using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp [crossedPoly_zero], by simp [covariantPoly_zero]⟩
    | add y₁ y₂ ih₁ ih₂ =>
      obtain ⟨e₁, he₁, hf₁⟩ := ih₁
      obtain ⟨e₂, he₂, hf₂⟩ := ih₂
      exact ⟨e₁ + e₂, by rw [crossedPoly_add, mul_add, he₁, he₂, crossedPoly_add],
        by rw [covariantPoly_add, mul_add, hf₁, hf₂, covariantPoly_add]⟩
    | single l b =>
      refine ⟨Finsupp.single (k + l) (autZp α (-l) a * b), ?_, ?_⟩
      · rw [crossedPoly_single, crossedPoly_single, crossedPoly_single,
          mul_assoc, ← mul_assoc (regularRep π α a), regularRep_mul_bilatShiftPow,
          mul_assoc, ← mul_assoc (bilatShiftPow H k), ← bilatShiftPow_add, ← map_mul]
      · rw [covariantPoly_single, covariantPoly_single, covariantPoly_single,
          mul_assoc, ← mul_assoc (ρ a)]
        have hswap : ρ a * ((W ^ l : unitary B) : B) =
            ((W ^ l : unitary B) : B) * ρ (autZp α (-l) a) := by
          rw [covariant_zpow_mul α ρ W hcov, autZp_apply_neg]
        rw [hswap, mul_assoc, ← mul_assoc ((W ^ k : unitary B) : B), ← Submonoid.coe_mul,
          ← zpow_add, ← map_mul]

/-- Common Laurent-polynomial witness for the adjoint of a polynomial in `crossedPoly` and
`covariantPoly`. -/
lemma exists_star_poly_pair {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) (c : ℤ →₀ A) :
    ∃ c' : ℤ →₀ A,
      star (crossedPoly π α c) = crossedPoly π α c' ∧
      star (covariantPoly ρ W c) = covariantPoly ρ W c' := by
  induction c using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp [crossedPoly_zero], by simp [covariantPoly_zero]⟩
  | add x₁ x₂ ih₁ ih₂ =>
    obtain ⟨e₁, he₁, hf₁⟩ := ih₁
    obtain ⟨e₂, he₂, hf₂⟩ := ih₂
    exact ⟨e₁ + e₂, by rw [crossedPoly_add, star_add, he₁, he₂, crossedPoly_add],
      by rw [covariantPoly_add, star_add, hf₁, hf₂, covariantPoly_add]⟩
  | single k a =>
    refine ⟨Finsupp.single (-k) (autZp α k (star a)), ?_, ?_⟩
    · rw [crossedPoly_single, crossedPoly_single, star_mul, bilatShiftPow_star, ← map_star,
        regularRep_mul_bilatShiftPow, neg_neg]
    · rw [covariantPoly_single, covariantPoly_single, star_mul, ← map_star]
      have hstarW : star ((W ^ k : unitary B) : B) = ((W ^ (-k) : unitary B) : B) := by
        rw [zpow_neg]; rfl
      rw [hstarW]
      have hswap : ρ (star a) * ((W ^ (-k) : unitary B) : B) =
          ((W ^ (-k) : unitary B) : B) * ρ (autZp α k (star a)) := by
        rw [covariant_zpow_mul α ρ W hcov, autZp_neg_apply]
      rw [hswap]

/-- **Hilbert-space universal property of `CrossedProductZ π α`**: any covariant representation
$(\rho, W)$ on a Hilbert space $K$ integrates to a unital $*$-homomorphism
`CrossedProductZ π α →⋆ₐ[ℂ] (K →L[ℂ] K)`. -/
noncomputable def CrossedProductZ.liftRep {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K)) :
    CrossedProductZ π α →⋆ₐ[ℂ] (K →L[ℂ] K) :=
  let toFun (x : CrossedProductZ π α) : K →L[ℂ] K :=
    (tendsto_covariantPoly_of_tendsto hπ α ρ W hcov
      (exists_poly_seq_tendsto π α x).choose_spec).choose
  have hchar : ∀ (x : CrossedProductZ π α) (c : ℕ → (ℤ →₀ A)),
      Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (c n)) Filter.atTop (nhds x) →
      Filter.Tendsto (fun n ↦ covariantPoly ρ W (c n)) Filter.atTop (nhds (toFun x)) := by
    intro x c hc
    obtain ⟨T, hT⟩ := tendsto_covariantPoly_of_tendsto hπ α ρ W hcov hc
    have hT_eq : T = toFun x :=
      tendsto_covariantPoly_unique hπ α ρ W hcov hc
        (exists_poly_seq_tendsto π α x).choose_spec hT
        (tendsto_covariantPoly_of_tendsto hπ α ρ W hcov
          (exists_poly_seq_tendsto π α x).choose_spec).choose_spec
    exact hT_eq ▸ hT
  have hpoly : ∀ c : ℤ →₀ A, toFun (CrossedProductZ.poly π α c) = covariantPoly ρ W c := fun c ↦
    tendsto_nhds_unique
      (hchar (CrossedProductZ.poly π α c) (fun _ ↦ c) tendsto_const_nhds)
      tendsto_const_nhds
  { toFun := toFun
    map_one' := by
      have h1 : (1 : CrossedProductZ π α) = CrossedProductZ.poly π α (Finsupp.single 0 1) :=
        CrossedProductZ.val_injective π α (by
          change (1 : HilbertZ H →L[ℂ] HilbertZ H) = crossedPoly π α (Finsupp.single 0 1)
          rw [crossedPoly_single, bilatShiftPow_zero, map_one, one_mul])
      rw [h1, hpoly, covariantPoly_single, zpow_zero, OneMemClass.coe_one, map_one, one_mul]
    map_zero' := by
      have h0 : (0 : CrossedProductZ π α) = CrossedProductZ.poly π α 0 :=
        CrossedProductZ.val_injective π α (crossedPoly_zero π α).symm
      rw [h0, hpoly, covariantPoly_zero]
    map_add' := fun x y ↦ by
      obtain ⟨cx, hcx⟩ := exists_poly_seq_tendsto π α x
      obtain ⟨cy, hcy⟩ := exists_poly_seq_tendsto π α y
      have hadd : Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (cx n + cy n))
          Filter.atTop (nhds (x + y)) := by
        have heq : ∀ n, CrossedProductZ.poly π α (cx n + cy n) =
            CrossedProductZ.poly π α (cx n) + CrossedProductZ.poly π α (cy n) := fun n ↦
          CrossedProductZ.val_injective π α (crossedPoly_add π α (cx n) (cy n))
        simp_rw [heq]
        exact hcx.add hcy
      have h1 := hchar (x + y) (fun n ↦ cx n + cy n) hadd
      have h2 : Filter.Tendsto (fun n ↦ covariantPoly ρ W (cx n + cy n))
          Filter.atTop (nhds (toFun x + toFun y)) := by
        simp_rw [covariantPoly_add]
        exact (hchar x cx hcx).add (hchar y cy hcy)
      exact tendsto_nhds_unique h1 h2
    map_mul' := fun x y ↦ by
      obtain ⟨cx, hcx⟩ := exists_poly_seq_tendsto π α x
      obtain ⟨cy, hcy⟩ := exists_poly_seq_tendsto π α y
      let d (n : ℕ) : ℤ →₀ A := (exists_mul_poly_pair π α ρ W hcov (cx n) (cy n)).choose
      have hd_cr : ∀ n, CrossedProductZ.poly π α (d n) =
          CrossedProductZ.poly π α (cx n) * CrossedProductZ.poly π α (cy n) := fun n ↦
        CrossedProductZ.val_injective π α
          (exists_mul_poly_pair π α ρ W hcov (cx n) (cy n)).choose_spec.1.symm
      have hd_cov : ∀ n, covariantPoly ρ W (d n) =
          covariantPoly ρ W (cx n) * covariantPoly ρ W (cy n) := fun n ↦
        (exists_mul_poly_pair π α ρ W hcov (cx n) (cy n)).choose_spec.2.symm
      have hmul : Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (d n))
          Filter.atTop (nhds (x * y)) := by
        simp_rw [hd_cr]; exact hcx.mul hcy
      have h1 := hchar (x * y) d hmul
      have h2 : Filter.Tendsto (fun n ↦ covariantPoly ρ W (d n))
          Filter.atTop (nhds (toFun x * toFun y)) := by
        simp_rw [hd_cov]; exact (hchar x cx hcx).mul (hchar y cy hcy)
      exact tendsto_nhds_unique h1 h2
    commutes' := fun z ↦ by
      have hreg : regularRep π α (algebraMap ℂ A z) =
          algebraMap ℂ (HilbertZ H →L[ℂ] HilbertZ H) z := (regularRep π α).commutes z
      have hz : algebraMap ℂ (CrossedProductZ π α) z =
          CrossedProductZ.poly π α (Finsupp.single 0 (algebraMap ℂ A z)) :=
        CrossedProductZ.val_injective π α (by
          change algebraMap ℂ (HilbertZ H →L[ℂ] HilbertZ H) z =
            crossedPoly π α (Finsupp.single 0 (algebraMap ℂ A z))
          rw [crossedPoly_single, bilatShiftPow_zero, one_mul, hreg])
      rw [hz, hpoly, covariantPoly_single, zpow_zero, OneMemClass.coe_one, one_mul]
      exact ρ.commutes z
    map_star' := fun x ↦ by
      obtain ⟨cx, hcx⟩ := exists_poly_seq_tendsto π α x
      let d (n : ℕ) : ℤ →₀ A := (exists_star_poly_pair π α ρ W hcov (cx n)).choose
      have hd_cr : ∀ n, CrossedProductZ.poly π α (d n) =
          star (CrossedProductZ.poly π α (cx n)) := fun n ↦
        CrossedProductZ.val_injective π α
          (exists_star_poly_pair π α ρ W hcov (cx n)).choose_spec.1.symm
      have hd_cov : ∀ n, covariantPoly ρ W (d n) = star (covariantPoly ρ W (cx n)) := fun n ↦
        (exists_star_poly_pair π α ρ W hcov (cx n)).choose_spec.2.symm
      have hst : Filter.Tendsto (fun n ↦ CrossedProductZ.poly π α (d n))
          Filter.atTop (nhds (star x)) := by
        simp_rw [hd_cr]; exact hcx.star
      have h1 := hchar (star x) d hst
      have h2 : Filter.Tendsto (fun n ↦ covariantPoly ρ W (d n))
          Filter.atTop (nhds (star (toFun x))) := by
        simp_rw [hd_cov]; exact (hchar x cx hcx).star
      exact tendsto_nhds_unique h1 h2 }

/-- Evaluation of `CrossedProductZ.liftRep` on a Laurent polynomial `CrossedProductZ.poly π α c`. -/
lemma CrossedProductZ.liftRep_poly {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K)) (c : ℤ →₀ A) :
    CrossedProductZ.liftRep hπ α ρ W hcov (CrossedProductZ.poly π α c) =
      covariantPoly ρ W c := by
  have h1 := (tendsto_covariantPoly_of_tendsto hπ α ρ W hcov
    (exists_poly_seq_tendsto π α (CrossedProductZ.poly π α c)).choose_spec).choose_spec
  exact tendsto_covariantPoly_unique hπ α ρ W hcov
    (exists_poly_seq_tendsto π α (CrossedProductZ.poly π α c)).choose_spec
    tendsto_const_nhds h1 tendsto_const_nhds

/-- `CrossedProductZ.liftRep` agrees with $\rho$ on the canonical inclusion `incl`. -/
@[simp] lemma CrossedProductZ.liftRep_incl {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K)) (a : A) :
    CrossedProductZ.liftRep hπ α ρ W hcov (CrossedProductZ.incl π α a) = ρ a := by
  have h : CrossedProductZ.incl π α a = CrossedProductZ.poly π α (Finsupp.single 0 a) :=
    CrossedProductZ.val_injective π α (by
      change regularRep π α a = crossedPoly π α (Finsupp.single 0 a)
      rw [crossedPoly_single, bilatShiftPow_zero, one_mul])
  rw [h, CrossedProductZ.liftRep_poly, covariantPoly_single, zpow_zero, OneMemClass.coe_one,
    one_mul]

/-- `CrossedProductZ.liftRep` sends the canonical shift unitary `shift` to $W$. -/
@[simp] lemma CrossedProductZ.liftRep_shift {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (W : unitary (K →L[ℂ] K))
    (hcov : ∀ a, (W : K →L[ℂ] K) * ρ a = ρ (α a) * (W : K →L[ℂ] K)) :
    CrossedProductZ.liftRep hπ α ρ W hcov
        (CrossedProductZ.shift π α : CrossedProductZ π α) = (W : K →L[ℂ] K) := by
  have h : (CrossedProductZ.shift π α : CrossedProductZ π α) =
      CrossedProductZ.poly π α (Finsupp.single 1 1) :=
    CrossedProductZ.val_injective π α (by
      change bilatShift H = crossedPoly π α (Finsupp.single 1 1)
      rw [crossedPoly_single, map_one, mul_one]; rfl)
  rw [h, CrossedProductZ.liftRep_poly, covariantPoly_single, zpow_one, map_one, mul_one]

/-- The Hilbert-space lift of a representation factored through an isometry `ιB` lands in
`Set.range ιB`. -/
lemma CrossedProductZ.liftRep_mem_range_isometry {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov' : ∀ a, ((Unitary.mapStarAlgHom ιB W : unitary _) : _) * (ιB.comp ρ) a =
      (ιB.comp ρ) (α a) * ((Unitary.mapStarAlgHom ιB W : unitary _) : _))
    (x : CrossedProductZ π α) :
    CrossedProductZ.liftRep hπ α (ιB.comp ρ) (Unitary.mapStarAlgHom ιB W) hcov' x ∈
      Set.range ιB := by
  let Φrep := CrossedProductZ.liftRep hπ α (ιB.comp ρ) (Unitary.mapStarAlgHom ιB W) hcov'
  have hclosed : IsClosed (Set.range ιB) := hιB.isClosedEmbedding.isClosed_range
  have hpre : IsClosed (Φrep ⁻¹' Set.range ιB) := hclosed.preimage (map_continuous Φrep)
  have hsub : Set.range (CrossedProductZ.poly π α) ⊆ Φrep ⁻¹' Set.range ιB := by
    rintro _ ⟨c, rfl⟩
    refine ⟨covariantPoly ρ W c, ?_⟩
    rw [CrossedProductZ.liftRep_poly, covariantPoly, covariantPoly, Finsupp.sum, Finsupp.sum,
      map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul]
    have hzpow : ιB ((W ^ k : unitary B) : B) =
        (((Unitary.mapStarAlgHom ιB W ^ k : unitary _) : _)) := by
      rw [← map_zpow]; rfl
    rw [hzpow]; rfl
  exact closure_minimal hsub hpre ((CrossedProductZ.dense_range_poly π α) x)

/-- Lift a covariant representation into any unital $C^*$-algebra $B$ equipped with an isometric
Hilbert-space representation `ιB`. -/
noncomputable def CrossedProductZ.liftOfIsometry {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) :
    CrossedProductZ π α →⋆ₐ[ℂ] B :=
  let hcov' : ∀ a, ((Unitary.mapStarAlgHom ιB W : unitary _) : _) * (ιB.comp ρ) a =
      (ιB.comp ρ) (α a) * ((Unitary.mapStarAlgHom ιB W : unitary _) : _) := fun a ↦ by
    change ιB (W : B) * ιB (ρ a) = ιB (ρ (α a)) * ιB (W : B)
    rw [← map_mul, ← map_mul, hcov a]
  let Φrep := CrossedProductZ.liftRep hπ α (ιB.comp ρ) (Unitary.mapStarAlgHom ιB W) hcov'
  let toFun (x : CrossedProductZ π α) : B :=
    (CrossedProductZ.liftRep_mem_range_isometry hπ α ιB hιB ρ W hcov' x).choose
  have hspec : ∀ x, ιB (toFun x) = Φrep x := fun x ↦
    (CrossedProductZ.liftRep_mem_range_isometry hπ α ιB hιB ρ W hcov' x).choose_spec
  { toFun := toFun
    map_one' := hιB.injective (by rw [hspec, map_one, map_one])
    map_mul' := fun x y ↦ hιB.injective (by rw [hspec, map_mul, map_mul ιB, hspec, hspec])
    map_zero' := hιB.injective (by rw [hspec, map_zero, map_zero])
    map_add' := fun x y ↦ hιB.injective (by rw [hspec, map_add, map_add ιB, hspec, hspec])
    commutes' := fun z ↦ hιB.injective (by
      have h1 : Φrep (algebraMap ℂ _ z) = algebraMap ℂ _ z := Φrep.commutes z
      have h2 : ιB (algebraMap ℂ B z) = algebraMap ℂ _ z := ιB.commutes z
      rw [hspec, h1, h2])
    map_star' := fun x ↦ hιB.injective (by rw [hspec, map_star, map_star ιB, hspec]) }

/-- `CrossedProductZ.liftOfIsometry` agrees with $\rho$ on `CrossedProductZ.incl`. -/
lemma CrossedProductZ.liftOfIsometry_incl {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) (a : A) :
    CrossedProductZ.liftOfIsometry hπ α ιB hιB ρ W hcov (CrossedProductZ.incl π α a) = ρ a := by
  apply hιB.injective
  have hcov' : ∀ x, ((Unitary.mapStarAlgHom ιB W : unitary _) : _) * (ιB.comp ρ) x =
      (ιB.comp ρ) (α x) * ((Unitary.mapStarAlgHom ιB W : unitary _) : _) := fun x ↦ by
    change ιB (W : B) * ιB (ρ x) = ιB (ρ (α x)) * ιB (W : B)
    rw [← map_mul, ← map_mul, hcov x]
  have hspec : ιB (CrossedProductZ.liftOfIsometry hπ α ιB hιB ρ W hcov
      (CrossedProductZ.incl π α a)) =
      CrossedProductZ.liftRep hπ α (ιB.comp ρ) (Unitary.mapStarAlgHom ιB W) hcov'
        (CrossedProductZ.incl π α a) :=
    (CrossedProductZ.liftRep_mem_range_isometry hπ α ιB hιB ρ W hcov'
      (CrossedProductZ.incl π α a)).choose_spec
  rw [hspec, CrossedProductZ.liftRep_incl]; rfl

/-- `CrossedProductZ.liftOfIsometry` sends `CrossedProductZ.shift` to $W$. -/
lemma CrossedProductZ.liftOfIsometry_shift {H K A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ιB : B →⋆ₐ[ℂ] (K →L[ℂ] K)) (hιB : Isometry ιB)
    (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) :
    CrossedProductZ.liftOfIsometry hπ α ιB hιB ρ W hcov
        (CrossedProductZ.shift π α : CrossedProductZ π α) = (W : B) := by
  apply hιB.injective
  have hcov' : ∀ x, ((Unitary.mapStarAlgHom ιB W : unitary _) : _) * (ιB.comp ρ) x =
      (ιB.comp ρ) (α x) * ((Unitary.mapStarAlgHom ιB W : unitary _) : _) := fun x ↦ by
    change ιB (W : B) * ιB (ρ x) = ιB (ρ (α x)) * ιB (W : B)
    rw [← map_mul, ← map_mul, hcov x]
  have hspec : ιB (CrossedProductZ.liftOfIsometry hπ α ιB hιB ρ W hcov
      (CrossedProductZ.shift π α : CrossedProductZ π α)) =
      CrossedProductZ.liftRep hπ α (ιB.comp ρ) (Unitary.mapStarAlgHom ιB W) hcov'
        (CrossedProductZ.shift π α : CrossedProductZ π α) :=
    (CrossedProductZ.liftRep_mem_range_isometry hπ α ιB hιB ρ W hcov'
      (CrossedProductZ.shift π α : CrossedProductZ π α)).choose_spec
  rw [hspec, CrossedProductZ.liftRep_shift]; rfl

/-- Universal property of `CrossedProductZ π α` into an ordered unital $C^*$-algebra $B$. -/
noncomputable def CrossedProductZ.liftOrdered {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) :
    CrossedProductZ π α →⋆ₐ[ℂ] B :=
  CrossedProductZ.liftOfIsometry hπ α (unitalGelfandNaimarkRep B)
    (isometry_unitalGelfandNaimarkRep B) ρ W hcov

/-- `CrossedProductZ.liftOrdered` agrees with $\rho$ on `CrossedProductZ.incl`. -/
lemma CrossedProductZ.liftOrdered_incl {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) (a : A) :
    CrossedProductZ.liftOrdered hπ α ρ W hcov (CrossedProductZ.incl π α a) = ρ a :=
  CrossedProductZ.liftOfIsometry_incl hπ α (unitalGelfandNaimarkRep B)
    (isometry_unitalGelfandNaimarkRep B) ρ W hcov a

/-- `CrossedProductZ.liftOrdered` sends `CrossedProductZ.shift` to $W$. -/
lemma CrossedProductZ.liftOrdered_shift {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) :
    CrossedProductZ.liftOrdered hπ α ρ W hcov
        (CrossedProductZ.shift π α : CrossedProductZ π α) = (W : B) :=
  CrossedProductZ.liftOfIsometry_shift hπ α (unitalGelfandNaimarkRep B)
    (isometry_unitalGelfandNaimarkRep B) ρ W hcov

/-- **Full universal property of `CrossedProductZ π α`**: for ANY unital $C^*$-algebra $B$
(in any universe), any unital $*$-homomorphism $\rho : A \to B$, and any unitary $W \in B$
satisfying $W \rho(a) = \rho(\alpha(a)) W$, there is a canonical unital $*$-homomorphism
$\Phi : A \rtimes_\alpha \mathbb{Z} \to B$ sending `incl a ↦ ρ a` and `shift ↦ W`. -/
noncomputable def CrossedProductZ.lift {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) :
    CrossedProductZ π α →⋆ₐ[ℂ] B :=
  @CrossedProductZ.liftOrdered _ _ _ _ _ _ _ _
    (CStarAlgebra.spectralOrder B) (CStarAlgebra.spectralOrderedRing B) π hπ α ρ W hcov

/-- `CrossedProductZ.lift` agrees with $\rho$ on `CrossedProductZ.incl`. -/
@[simp] lemma CrossedProductZ.lift_incl {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) (a : A) :
    CrossedProductZ.lift hπ α ρ W hcov (CrossedProductZ.incl π α a) = ρ a :=
  @CrossedProductZ.liftOrdered_incl _ _ _ _ _ _ _ _
    (CStarAlgebra.spectralOrder B) (CStarAlgebra.spectralOrderedRing B) π hπ α ρ W hcov a

/-- `CrossedProductZ.lift` sends `CrossedProductZ.shift` to $W$. -/
@[simp] lemma CrossedProductZ.lift_shift {H A B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π)
    (α : A ≃⋆ₐ[ℂ] A) (ρ : A →⋆ₐ[ℂ] B) (W : unitary B)
    (hcov : ∀ a, (W : B) * ρ a = ρ (α a) * (W : B)) :
    CrossedProductZ.lift hπ α ρ W hcov
        (CrossedProductZ.shift π α : CrossedProductZ π α) = (W : B) :=
  @CrossedProductZ.liftOrdered_shift _ _ _ _ _ _ _ _
    (CStarAlgebra.spectralOrder B) (CStarAlgebra.spectralOrderedRing B) π hπ α ρ W hcov

/-- Functorial map $A \rtimes_\alpha \mathbb{Z} \to A' \rtimes_\beta \mathbb{Z}$ induced by an
equivariant unital $*$-homomorphism $f : A \to A'$. -/
noncomputable def CrossedProductZ.map {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁)
    (α₁ : A₁ ≃⋆ₐ[ℂ] A₁) (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    CrossedProductZ π₁ α₁ →⋆ₐ[ℂ] CrossedProductZ π₂ α₂ :=
  CrossedProductZ.lift hπ₁ α₁ ((CrossedProductZ.incl π₂ α₂).comp f)
    (CrossedProductZ.shift π₂ α₂) fun a ↦ by
      change (CrossedProductZ.shift π₂ α₂ : CrossedProductZ π₂ α₂) *
          CrossedProductZ.incl π₂ α₂ (f a) =
        CrossedProductZ.incl π₂ α₂ (f (α₁ a)) *
          (CrossedProductZ.shift π₂ α₂ : CrossedProductZ π₂ α₂)
      rw [hf a, CrossedProductZ.shift_mul_incl]

/-- `CrossedProductZ.map` intertwines the canonical inclusions `incl` via $f$. -/
@[simp] lemma CrossedProductZ.map_incl {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁)
    (α₁ : A₁ ≃⋆ₐ[ℂ] A₁) (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) (a : A₁) :
    CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf (CrossedProductZ.incl π₁ α₁ a) =
      CrossedProductZ.incl π₂ α₂ (f a) :=
  CrossedProductZ.lift_incl hπ₁ α₁ _ _ _ a

/-- `CrossedProductZ.map` sends the canonical shift unitary `shift` to the target shift
unitary. -/
@[simp] lemma CrossedProductZ.map_shift {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁)
    (α₁ : A₁ ≃⋆ₐ[ℂ] A₁) (π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (f : A₁ →⋆ₐ[ℂ] A₂) (hf : ∀ a, f (α₁ a) = α₂ (f a)) :
    CrossedProductZ.map hπ₁ α₁ π₂ α₂ f hf
        (CrossedProductZ.shift π₁ α₁ : CrossedProductZ π₁ α₁) =
      (CrossedProductZ.shift π₂ α₂ : CrossedProductZ π₂ α₂) :=
  CrossedProductZ.lift_shift hπ₁ α₁ _ _ _

/-- Equivariant $*$-isomorphisms induce $*$-isomorphisms of crossed products (in particular,
independence of the choice of faithful representation $\pi$). -/
noncomputable def CrossedProductZ.congrEquiv {H₁ H₂ A₁ A₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [CStarAlgebra A₁] [CStarAlgebra A₂]
    {π₁ : A₁ →⋆ₐ[ℂ] (H₁ →L[ℂ] H₁)} (hπ₁ : Function.Injective π₁) (α₁ : A₁ ≃⋆ₐ[ℂ] A₁)
    {π₂ : A₂ →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂)} (hπ₂ : Function.Injective π₂) (α₂ : A₂ ≃⋆ₐ[ℂ] A₂)
    (e : A₁ ≃⋆ₐ[ℂ] A₂) (he : ∀ a, e (α₁ a) = α₂ (e a)) :
    CrossedProductZ π₁ α₁ ≃⋆ₐ[ℂ] CrossedProductZ π₂ α₂ :=
  have he_hom : ∀ a, e.toStarAlgHom (α₁ a) = α₂ (e.toStarAlgHom a) := he
  have he_inv : ∀ b, e.symm.toStarAlgHom (α₂ b) = α₁ (e.symm.toStarAlgHom b) := fun b ↦
    e.injective (by
      change e (e.symm (α₂ b)) = e (α₁ (e.symm b))
      rw [e.apply_symm_apply, he, e.apply_symm_apply])
  let fwd := CrossedProductZ.map hπ₁ α₁ π₂ α₂ e.toStarAlgHom he_hom
  let bwd := CrossedProductZ.map hπ₂ α₂ π₁ α₁ e.symm.toStarAlgHom he_inv
  have hleft : bwd.comp fwd = StarAlgHom.id ℂ _ :=
    CrossedProductZ.ext_of_generators π₁ α₁
      (fun a ↦ by
        change bwd (fwd (CrossedProductZ.incl π₁ α₁ a)) = CrossedProductZ.incl π₁ α₁ a
        dsimp only [fwd, bwd]
        rw [CrossedProductZ.map_incl, CrossedProductZ.map_incl]
        exact congrArg (CrossedProductZ.incl π₁ α₁) (e.symm_apply_apply a))
      (by
        change bwd (fwd (CrossedProductZ.shift π₁ α₁ : CrossedProductZ π₁ α₁)) =
          (CrossedProductZ.shift π₁ α₁ : CrossedProductZ π₁ α₁)
        dsimp only [fwd, bwd]
        rw [CrossedProductZ.map_shift, CrossedProductZ.map_shift])
  have hright : fwd.comp bwd = StarAlgHom.id ℂ _ :=
    CrossedProductZ.ext_of_generators π₂ α₂
      (fun b ↦ by
        change fwd (bwd (CrossedProductZ.incl π₂ α₂ b)) = CrossedProductZ.incl π₂ α₂ b
        dsimp only [fwd, bwd]
        rw [CrossedProductZ.map_incl, CrossedProductZ.map_incl]
        exact congrArg (CrossedProductZ.incl π₂ α₂) (e.apply_symm_apply b))
      (by
        change fwd (bwd (CrossedProductZ.shift π₂ α₂ : CrossedProductZ π₂ α₂)) =
          (CrossedProductZ.shift π₂ α₂ : CrossedProductZ π₂ α₂)
        dsimp only [fwd, bwd]
        rw [CrossedProductZ.map_shift, CrossedProductZ.map_shift])
  { toFun := fwd
    invFun := bwd
    left_inv := DFunLike.congr_fun hleft
    right_inv := DFunLike.congr_fun hright
    map_mul' := map_mul fwd
    map_add' := map_add fwd
    map_smul' := map_smul fwd
    map_star' := map_star fwd }

/-- Pointwise continuity of a family of `CrossedProductZ.lift` homomorphisms whose values on
`incl a` and `shift` vary continuously. -/
theorem CrossedProductZ.continuous_lift {H A B X : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [CStarAlgebra B] [TopologicalSpace X]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (ρ : X → (A →⋆ₐ[ℂ] B)) (W : X → unitary B)
    (hcov : ∀ t a, (W t : B) * ρ t a = ρ t (α a) * (W t : B))
    (hρ_cont : ∀ a, Continuous fun t ↦ ρ t a)
    (hW_cont : Continuous fun t ↦ (W t : B)) (x : CrossedProductZ π α) :
    Continuous fun t ↦ CrossedProductZ.lift hπ α (ρ t) (W t) (hcov t) x := by
  have hW_pow_cont : ∀ k : ℤ, Continuous fun t ↦ ((W t ^ k : unitary B) : B) := by
    intro k
    induction k using Int.induction_on with
    | zero => simpa using continuous_const
    | succ m ih =>
      simp_rw [zpow_add_one, Submonoid.coe_mul]
      exact ih.mul hW_cont
    | pred m ih =>
      simp_rw [zpow_sub_one, Submonoid.coe_mul]
      exact ih.mul (continuous_star.comp hW_cont)
  have hlift_zpow : ∀ (t : X) (k : ℤ),
      CrossedProductZ.lift hπ α (ρ t) (W t) (hcov t)
        ((CrossedProductZ.shift π α ^ k : unitary (CrossedProductZ π α)) :
          CrossedProductZ π α) = ((W t ^ k : unitary B) : B) := fun t k ↦ by
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [zpow_add_one, zpow_add_one, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, ih,
        CrossedProductZ.lift_shift]
    | pred m ih =>
      rw [zpow_sub_one, zpow_sub_one, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, ih]
      congr 1
      change CrossedProductZ.lift hπ α (ρ t) (W t) (hcov t)
          (star (CrossedProductZ.shift π α : CrossedProductZ π α)) = star (W t : B)
      rw [map_star, CrossedProductZ.lift_shift]
  have hpoly_cont : ∀ c : ℤ →₀ A,
      Continuous fun t ↦ CrossedProductZ.lift hπ α (ρ t) (W t) (hcov t)
        (CrossedProductZ.poly π α c) := fun c ↦ by
    have heq : (fun t ↦ CrossedProductZ.lift hπ α (ρ t) (W t) (hcov t)
        (CrossedProductZ.poly π α c)) =
        fun t ↦ ∑ k ∈ c.support, ((W t ^ k : unitary B) : B) * ρ t (c k) := by
      funext t
      rw [CrossedProductZ.poly_eq_sum, Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, CrossedProductZ.lift_incl, hlift_zpow]
    rw [heq]
    have hsum_cont : ∀ s : Finset ℤ,
        Continuous fun t ↦ ∑ k ∈ s, ((W t ^ k : unitary B) : B) * ρ t (c k) := fun s ↦ by
      induction s using Finset.cons_induction with
      | empty => simpa using continuous_const
      | cons a s ha ih =>
        have hterm : Continuous fun t ↦ ((W t ^ a : unitary B) : B) * ρ t (c a) :=
          (hW_pow_cont a).mul (hρ_cont (c a))
        have hadd : Continuous fun t ↦
            ((W t ^ a : unitary B) : B) * ρ t (c a) +
              ∑ k ∈ s, ((W t ^ k : unitary B) : B) * ρ t (c k) := hterm.add ih
        simpa only [Finset.sum_cons] using hadd
    exact hsum_cont c.support
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨y, hy_ball, ⟨c, rfl⟩⟩ := Metric.dense_iff.mp (CrossedProductZ.dense_range_poly π α)
    x (ε / 3) (by positivity)
  have hy_norm : ‖CrossedProductZ.poly π α c - x‖ < ε / 3 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy_ball
  have hcont_c := Metric.continuousAt_iff'.mp ((hpoly_cont c).continuousAt (x := t₀)) (ε / 3)
    (by positivity)
  refine hcont_c.mono fun t ht ↦ ?_
  rw [dist_eq_norm] at ht ⊢
  let Φ (s : X) := CrossedProductZ.lift hπ α (ρ s) (W s) (hcov s)
  have hsplit : Φ t x - Φ t₀ x =
      (Φ t (x - CrossedProductZ.poly π α c)) +
      (Φ t (CrossedProductZ.poly π α c) - Φ t₀ (CrossedProductZ.poly π α c)) +
      (Φ t₀ (CrossedProductZ.poly π α c - x)) := by
    simp only [map_sub]; abel
  have h1 : ‖Φ t (x - CrossedProductZ.poly π α c)‖ < ε / 3 := by
    calc ‖Φ t (x - CrossedProductZ.poly π α c)‖
        ≤ ‖x - CrossedProductZ.poly π α c‖ := NonUnitalStarAlgHom.norm_apply_le _ _
      _ = ‖CrossedProductZ.poly π α c - x‖ := norm_sub_rev _ _
      _ < ε / 3 := hy_norm
  have h3 : ‖Φ t₀ (CrossedProductZ.poly π α c - x)‖ < ε / 3 :=
    lt_of_le_of_lt (NonUnitalStarAlgHom.norm_apply_le _ _) hy_norm
  have htri1 : ‖Φ t x - Φ t₀ x‖ ≤
      ‖Φ t (x - CrossedProductZ.poly π α c) +
        (Φ t (CrossedProductZ.poly π α c) - Φ t₀ (CrossedProductZ.poly π α c))‖ +
      ‖Φ t₀ (CrossedProductZ.poly π α c - x)‖ := by
    rw [hsplit]; exact norm_add_le _ _
  have htri2 := norm_add_le (Φ t (x - CrossedProductZ.poly π α c))
    (Φ t (CrossedProductZ.poly π α c) - Φ t₀ (CrossedProductZ.poly π α c))
  linarith

end MatrixCompression

end CStarAlgebra

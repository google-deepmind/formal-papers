module

public import PaperLib.Analysis.InnerProductSpace.EssentialNumericalRange.Spectral
public import PaperLib.Analysis.InnerProductSpace.OperatorCompression.UnitaryDilation

/-!
# Bourin's Compression Theorem

This module proves Bourin's operator-compression theorem for bounded Hilbert-space operators whose
essential numerical range contains an open disk, both in ambient Hilbert spaces and inside
arbitrary closed subspaces of finite codimension:

1. **Sequence realization in the interior of $W_e(A)$**: given any sequence `(d_n)_{n ∈ ℕ}` in
   `interior A.essentialNumericalRange` and any closed finite-codimension subspace `L ≤ H`,
   there exists an orthonormal sequence `(e_n)_{n ∈ ℕ}` in `L` on which `A` has diagonal matrix
   coefficients `⟪e i, A (e j)⟫_ℂ = if i = j then d i else 0`.
2. **Isometric realization of diagonal operators**: any operator `D` diagonalized by a countable
   Hilbert basis `(b_n)_{n ∈ ℕ}` with eigenvalues `(d_n)` realized as above satisfies
   `A.compression V = D` for an isometry `V : X →L[ℂ] H` with range in `L`.
3. **Bourin's theorem (finite-codimension, ambient, and shifted-disk forms)**: if
   `Metric.ball c r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable complex Hilbert
   space, `D : X →L[ℂ] X` satisfies `‖D - c • 1‖ < r`, and `L ≤ H` is a closed subspace of
   finite codimension, then there exists an isometry `V : X →L[ℂ] H` with `∀ x, V x ∈ L` and
   `A.compression V = D` — equivalently, a closed subspace `M ≤ L` such that
   `A.compression M.subtypeL` is unitarily equivalent to `D`. Specializing to `c = 0`, `r = 1`,
   and `L = ⊤` yields Bourin's theorem in its standard unit-disk form.
4. **Non-vacuity witnesses**: positive realization on `quadCycleL2` (`ℓ²(ℕ, ℂ)`) and negative
   finite-dimensional obstruction on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `ContinuousLinearMap.exists_orthonormal_mem_inner_eq_seq_of_mem_interior_essentialNumericalRange`
- `ContinuousLinearMap.exists_isometry_compression_of_hilbertBasis_inner_eq`
- `ContinuousLinearMap.exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange`
- `ContinuousLinearMap.exists_subspace_compression_of_ball_zero_subset_essentialNumericalRange`
- `ContinuousLinearMap.exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange_top`
- `ContinuousLinearMap.exists_subspace_compression_of_ball_zero_subset_essentialNumericalRange_top`
- `ContinuousLinearMap.exists_isometry_compression_of_unitBall_subset_essentialNumericalRange`
- `ContinuousLinearMap.exists_subspace_compression_of_unitBall_subset_essentialNumericalRange`
- `ContinuousLinearMap.exists_isometry_compression_of_ball_subset_essentialNumericalRange`
- `ContinuousLinearMap.exists_subspace_compression_of_ball_subset_essentialNumericalRange`
- `ContinuousLinearMap.exists_bourin_compression_quadCycleL2`
- `ContinuousLinearMap.not_ball_subset_essentialNumericalRange_euclideanFinTwo`

## References

* Vladimir Müller, Yuri Tomilov, *On regularity of compressions and diagonals of operator
  functions*, arXiv:2512.15467 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal InnerProductSpace Topology

namespace ContinuousLinearMap

section SequenceRealization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma finiteDimensional_quotient_inf {M N : Submodule ℂ H}
    [FiniteDimensional ℂ (H ⧸ M)] [FiniteDimensional ℂ (H ⧸ N)] :
    FiniteDimensional ℂ (H ⧸ (M ⊓ N)) := by
  let f : H →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := M.mkQ.prod N.mkQ
  have hker : LinearMap.ker f = M ⊓ N := by ext x; simp [f]
  let g : (H ⧸ (M ⊓ N)) →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) :=
    Submodule.liftQ (M ⊓ N) f (by rw [← hker])
  exact FiniteDimensional.of_injective g <| by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]

private lemma finiteDimensional_quotient_orthogonal_of_finiteDimensional
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (H ⧸ Fᗮ) := by
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  exact (Submodule.quotientEquivOfIsCompl Fᗮ F F.isCompl_orthogonal.symm).symm.finiteDimensional

private noncomputable def interiorSeqStep [CompleteSpace H] (T : H →L[ℂ] H)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (d : ℕ → ℂ) (hd : ∀ n, d n ∈ interior T.essentialNumericalRange) :
    (n : ℕ) → {f : Fin n → H // (∀ i : Fin n, f i ∈ L) ∧ Orthonormal ℂ f ∧
      (∀ i j : Fin n, ⟪f i, T (f j)⟫_ℂ = if i = j then d i else 0)}
  | 0 => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp, fun i ↦ Fin.elim0 i⟩
  | n + 1 =>
    let prev := interiorSeqStep T L hL d hd n
    let S : Set H := Set.range prev.val ∪ Set.range (T ∘ prev.val) ∪
      Set.range (ContinuousLinearMap.adjoint T ∘ prev.val)
    let F : Submodule ℂ H := Submodule.span ℂ S
    have hSfin : S.Finite :=
      ((Set.finite_range prev.val).union (Set.finite_range _)).union (Set.finite_range _)
    have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ hSfin
    have : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
      finiteDimensional_quotient_orthogonal_of_finiteDimensional F
    have hNFcodim : FiniteDimensional ℂ (H ⧸ (L ⊓ Fᗮ)) := finiteDimensional_quotient_inf
    let hch := T.exists_unit_mem_inner_eq_of_mem_interior_essentialNumericalRange
      (hd n) (M := L ⊓ Fᗮ) (hL.inter F.isClosed_orthogonal)
    let x := Classical.choose hch
    have hx := Classical.choose_spec hch
    have hxL : x ∈ L := hx.1.1
    have hx1 : ‖x‖ = 1 := hx.2.1
    have hxd : ⟪x, T x⟫_ℂ = d n := hx.2.2
    have hx_orth : ∀ i : Fin n, ⟪prev.val i, x⟫_ℂ = 0 := fun i ↦
      hx.1.2 (prev.val i) (Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
    have hx_Torth : ∀ i : Fin n, ⟪T (prev.val i), x⟫_ℂ = 0 := fun i ↦
      hx.1.2 (T (prev.val i)) (Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩)))
    have hx_adjorth : ∀ i : Fin n, ⟪ContinuousLinearMap.adjoint T (prev.val i), x⟫_ℂ = 0 :=
      fun i ↦ hx.1.2 (ContinuousLinearMap.adjoint T (prev.val i))
        (Submodule.subset_span (Or.inr ⟨i, rfl⟩))
    ⟨Fin.snoc prev.val x, by
      refine ⟨fun i ↦ Fin.lastCases (by simpa [Fin.snoc_last] using hxL)
          (fun i' ↦ by simpa [Fin.snoc_castSucc] using prev.property.1 i') i,
        orthonormal_iff_ite.mpr fun i j ↦ ?_, fun i j ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, ↓reduceIte, inner_self_eq_norm_sq_to_K]
          rw [hx1]; norm_num
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
          rw [← inner_conj_symm, hx_orth j', map_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
          exact hx_orth i'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact orthonormal_iff_ite.mp prev.property.2.1 i' j'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp [Fin.snoc_last, hxd]
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
          rw [← inner_conj_symm, hx_Torth j', map_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
          rw [← ContinuousLinearMap.adjoint_inner_left]
          exact hx_adjorth i'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj, Fin.val_castSucc]
          exact prev.property.2.2 i' j'⟩

/-- **Sequence realization in the interior of `W_e(T)`**: given any sequence `d : ℕ → ℂ` in
`interior T.essentialNumericalRange` and any closed finite-codimension subspace `L ≤ H`, there
exists an orthonormal sequence `e : ℕ → H` in `L` such that
`⟪e i, T (e j)⟫_ℂ = if i = j then d i else 0` for all `i, j : ℕ`. -/
theorem exists_orthonormal_mem_inner_eq_seq_of_mem_interior_essentialNumericalRange
    [CompleteSpace H] (T : H →L[ℂ] H)
    {L : Submodule ℂ H} (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)]
    (d : ℕ → ℂ) (hd : ∀ n, d n ∈ interior T.essentialNumericalRange) :
    ∃ e : ℕ → H, (∀ n, e n ∈ L) ∧ Orthonormal ℂ e ∧
      ∀ i j, ⟪e i, T (e j)⟫_ℂ = if i = j then d i else 0 := by
  have hcompat : ∀ (n : ℕ) (i : Fin n),
      (interiorSeqStep T L hL d hd (n + 1)).val i.castSucc =
        (interiorSeqStep T L hL d hd n).val i :=
    fun _ _ ↦ by simp [interiorSeqStep, Fin.snoc_castSucc]
  have hle : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin m),
      (interiorSeqStep T L hL d hd n).val (Fin.castLE h i) =
        (interiorSeqStep T L hL d hd m).val i := fun {m n} h ↦ by
    induction h with
    | refl => intro i; rfl
    | @step k hk ih =>
      intro i; simpa [Fin.castLE_succ] using (hcompat k (Fin.castLE hk i)).trans (ih i)
  refine ⟨fun n ↦ (interiorSeqStep T L hL d hd (n + 1)).val (Fin.last n),
    fun n ↦ (interiorSeqStep T L hL d hd (n + 1)).property.1 (Fin.last n),
    orthonormal_iff_ite.mpr fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi : (interiorSeqStep T L hL d hd (j + 1)).val ⟨i, Nat.lt_succ_of_lt hlt⟩ =
          (interiorSeqStep T L hL d hd (i + 1)).val (Fin.last i) :=
        hle (Nat.succ_le_succ hlt.le) (Fin.last i)
      rw [← hi, orthonormal_iff_ite.mp (interiorSeqStep T L hL d hd (j + 1)).property.2.1
        ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j)]
      simp [Fin.ext_iff, hlt.ne]
    · rw [orthonormal_iff_ite.mp (interiorSeqStep T L hL d hd (i + 1)).property.2.1
        (Fin.last i) (Fin.last i)]
      simp
    · have hj : (interiorSeqStep T L hL d hd (i + 1)).val ⟨j, Nat.lt_succ_of_lt hgt⟩ =
          (interiorSeqStep T L hL d hd (j + 1)).val (Fin.last j) :=
        hle (Nat.succ_le_succ hgt.le) (Fin.last j)
      rw [← hj, orthonormal_iff_ite.mp (interiorSeqStep T L hL d hd (i + 1)).property.2.1
        (Fin.last i) ⟨j, Nat.lt_succ_of_lt hgt⟩]
      simp [Fin.ext_iff, hgt.ne']
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hi : (interiorSeqStep T L hL d hd (j + 1)).val ⟨i, Nat.lt_succ_of_lt hlt⟩ =
          (interiorSeqStep T L hL d hd (i + 1)).val (Fin.last i) :=
        hle (Nat.succ_le_succ hlt.le) (Fin.last i)
      dsimp only
      rw [← hi, (interiorSeqStep T L hL d hd (j + 1)).property.2.2
        ⟨i, Nat.lt_succ_of_lt hlt⟩ (Fin.last j)]
      simp [Fin.ext_iff, hlt.ne]
    · dsimp only
      rw [(interiorSeqStep T L hL d hd (i + 1)).property.2.2 (Fin.last i) (Fin.last i)]
      simp
    · have hj : (interiorSeqStep T L hL d hd (i + 1)).val ⟨j, Nat.lt_succ_of_lt hgt⟩ =
          (interiorSeqStep T L hL d hd (j + 1)).val (Fin.last j) :=
        hle (Nat.succ_le_succ hgt.le) (Fin.last j)
      dsimp only
      rw [← hj, (interiorSeqStep T L hL d hd (i + 1)).property.2.2
        (Fin.last i) ⟨j, Nat.lt_succ_of_lt hgt⟩]
      simp [Fin.ext_iff, hgt.ne']

/-- **Isometric realization of a diagonal operator from a basis-indexed matrix realization**:
if `D : X →L[ℂ] X` is diagonalized by a Hilbert basis `b : HilbertBasis ℕ ℂ X` with eigenvalues
`d : ℕ → ℂ`, and `e : ℕ → H` is an orthonormal sequence inside a closed subspace `L ≤ H` such that
`⟪e i, A (e j)⟫_ℂ = if i = j then d i else 0`, then there exists an isometry `V : X →L[ℂ] H` with
range in `L` such that `A.compression V = D`. -/
theorem exists_isometry_compression_of_hilbertBasis_inner_eq [CompleteSpace H]
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (A : H →L[ℂ] H) (D : X →L[ℂ] X) {L : Submodule ℂ H} (hL : IsClosed (L : Set H))
    (b : HilbertBasis ℕ ℂ X) (d : ℕ → ℂ) (hDb : ∀ n, D (b n) = d n • b n)
    {e : ℕ → H} (heL : ∀ n, e n ∈ L) (he_orth : Orthonormal ℂ e)
    (he_mat : ∀ i j, ⟪e i, A (e j)⟫_ℂ = if i = j then d i else 0) :
    ∃ V : X →L[ℂ] H, Isometry V ∧ (∀ x, V x ∈ L) ∧ A.compression V = D := by
  let V_li : X →ₗᵢ[ℂ] H := he_orth.orthogonalFamily.linearIsometry.comp b.repr.toLinearIsometry
  let V : X →L[ℂ] H := V_li.toContinuousLinearMap
  have hVb : ∀ n : ℕ, V (b n) = e n := fun n ↦ by
    change he_orth.orthogonalFamily.linearIsometry (b.repr (b n)) = e n
    rw [b.repr_self, he_orth.orthogonalFamily.linearIsometry_apply_single]
    simp [LinearIsometry.toSpanSingleton_apply]
  refine ⟨V, V_li.isometry, ?_, ?_⟩
  · intro x
    let K : Submodule ℂ X := L.comap V.toLinearMap
    have hKcl : IsClosed (K : Set X) := hL.preimage V.continuous
    have hrange : Set.range b ⊆ (K : Set X) := by
      rintro _ ⟨n, rfl⟩
      change V (b n) ∈ L
      rw [hVb n]
      exact heL n
    have hmem_cl : x ∈ closure (Submodule.span ℂ (Set.range b) : Set X) := by
      rw [← Submodule.topologicalClosure_coe, b.dense_span]
      trivial
    exact closure_minimal (Submodule.span_le.mpr hrange) hKcl hmem_cl
  · refine HilbertBasis.ext_inner_apply b b fun i j ↦ ?_
    rw [inner_compression_apply, hVb i, hVb j, he_mat i j, hDb j, inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal i j]
    by_cases hij : i = j <;> simp [hij]

end SequenceRealization

/-! ### Bourin's Compression Theorem -/

section BourinTheorem

variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [TopologicalSpace.SeparableSpace X]

/-- **Bourin's compression theorem inside a closed finite-codimension subspace (isometry form)**:
if `Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable complex
Hilbert space, `D : X →L[ℂ] X` satisfies `‖D‖ < r`, and `L ≤ H` is a closed subspace of finite
codimension, then there exists an isometry `V : X →L[ℂ] H` with `∀ x, V x ∈ L` and
`A.compression V = D`. -/
theorem exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < r)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : X →L[ℂ] H, Isometry V ∧ (∀ x, V x ∈ L) ∧ A.compression V = D := by
  obtain ⟨D_diag, V₁, hdiag, hD_diag_norm, hV₁_iso, hV₁_comp⟩ :=
    exists_isometry_compression_isDiagonalOperator_of_norm_lt hr D hD
  have := separableSpace_piLp_fin_three_lp_int_nat
  obtain ⟨b, d, hDb⟩ :=
    (isDiagonalOperator_iff_exists_hilbertBasis_nat
      not_finiteDimensional_piLp_fin_three_lp_int_nat D_diag).mp hdiag
  have hd_int : ∀ n : ℕ, d n ∈ interior A.essentialNumericalRange := fun n ↦ by
    apply interior_maximal hball Metric.isOpen_ball
    rw [Metric.mem_ball, dist_zero_right]
    have hbn : ‖b n‖ = 1 := b.orthonormal.1 n
    have hdn : ‖d n‖ = ‖D_diag (b n)‖ := by rw [hDb n, norm_smul, hbn, mul_one]
    exact hdn ▸ (D_diag.le_opNorm (b n)).trans_lt (by simpa [hbn] using hD_diag_norm)
  obtain ⟨e, heL, he_orth, he_mat⟩ :=
    exists_orthonormal_mem_inner_eq_seq_of_mem_interior_essentialNumericalRange A hL d hd_int
  obtain ⟨V₂, hV₂_iso, hV₂_mem, hV₂_comp⟩ :=
    exists_isometry_compression_of_hilbertBasis_inner_eq A D_diag hL b d hDb heL he_orth he_mat
  exact ⟨V₂ ∘L V₁, hV₂_iso.comp hV₁_iso, fun x ↦ hV₂_mem (V₁ x),
    by rw [compression_comp, hV₂_comp, hV₁_comp]⟩

/-- **Bourin's compression theorem inside a closed finite-codimension subspace (subspace form)**:
if `Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable complex
Hilbert space, `D : X →L[ℂ] X` satisfies `‖D‖ < r`, and `L ≤ H` is a closed subspace of finite
codimension, then there exists a closed subspace `M ≤ L` such that `A.compression M.subtypeL` is
unitarily equivalent to `D`. -/
theorem exists_subspace_compression_of_ball_zero_subset_essentialNumericalRange
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < r)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      M ≤ L ∧
        (have : CompleteSpace M := hM.completeSpace_coe
         (A.compression M.subtypeL).IsUnitarilyEquiv D) :=
  (exists_subspace_compression_isUnitarilyEquiv_iff_exists_isometry A D L).mpr
    (exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange A hr hball D hD L hL)

/-- **Bourin's compression theorem (disk of radius `r`, isometry form)**: if
`Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable complex Hilbert
space, and `D : X →L[ℂ] X` satisfies `‖D‖ < r`, then there exists an isometry `V : X →L[ℂ] H` such
that `A.compression V = D`. -/
theorem exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange_top
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < r) :
    ∃ V : X →L[ℂ] H, Isometry V ∧ A.compression V = D := by
  have : FiniteDimensional ℂ (H ⧸ (⊤ : Submodule ℂ H)) := Submodule.CoFG.top
  obtain ⟨V, hV_iso, -, hV_comp⟩ :=
    exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange A hr hball D hD
      ⊤ isClosed_univ
  exact ⟨V, hV_iso, hV_comp⟩

/-- **Bourin's compression theorem (disk of radius `r`, subspace form)**: if
`Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable complex Hilbert
space, and `D : X →L[ℂ] X` satisfies `‖D‖ < r`, then there exists a closed subspace `M ≤ H` such
that `A.compression M.subtypeL` is unitarily equivalent to `D`. -/
theorem exists_subspace_compression_of_ball_zero_subset_essentialNumericalRange_top
    (A : H →L[ℂ] H) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (0 : ℂ) r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < r) :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      have : CompleteSpace M := hM.completeSpace_coe
      (A.compression M.subtypeL).IsUnitarilyEquiv D :=
  (exists_subspace_compression_isUnitarilyEquiv_iff A D).mpr
    (exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange_top A hr hball D hD)

/-- **Bourin's compression theorem (open unit disk, isometry form)**: if
`Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange`, `X` is a separable complex Hilbert space, and
`D : X →L[ℂ] X` satisfies `‖D‖ < 1`, then there exists an isometry `V : X →L[ℂ] H` such that
`A.compression V = D`. -/
theorem exists_isometry_compression_of_unitBall_subset_essentialNumericalRange
    (A : H →L[ℂ] H) (hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < 1) :
    ∃ V : X →L[ℂ] H, Isometry V ∧ A.compression V = D :=
  exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange_top
    A zero_lt_one hball D hD

/-- **Bourin's compression theorem (open unit disk, subspace form)**: if
`Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange`, `X` is a separable complex Hilbert space, and
`D : X →L[ℂ] X` satisfies `‖D‖ < 1`, then there exists a closed subspace `M ≤ H` such that
`A.compression M.subtypeL` is unitarily equivalent to `D`. -/
theorem exists_subspace_compression_of_unitBall_subset_essentialNumericalRange
    (A : H →L[ℂ] H) (hball : Metric.ball (0 : ℂ) 1 ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D‖ < 1) :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      have : CompleteSpace M := hM.completeSpace_coe
      (A.compression M.subtypeL).IsUnitarilyEquiv D :=
  exists_subspace_compression_of_ball_zero_subset_essentialNumericalRange_top
    A zero_lt_one hball D hD

/-- **Bourin's compression theorem (shifted disk inside a closed finite-codimension subspace,
isometry form)**: if `Metric.ball c r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable
complex Hilbert space, `D : X →L[ℂ] X` satisfies `‖D - c • (1 : X →L[ℂ] X)‖ < r`, and `L ≤ H` is
a closed subspace of finite codimension, then there exists an isometry `V : X →L[ℂ] H` with
`∀ x, V x ∈ L` and `A.compression V = D`. -/
theorem exists_isometry_compression_of_ball_subset_essentialNumericalRange
    (A : H →L[ℂ] H) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D - c • (1 : X →L[ℂ] X)‖ < r)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ V : X →L[ℂ] H, Isometry V ∧ (∀ x, V x ∈ L) ∧ A.compression V = D := by
  have hball_shift : Metric.ball (0 : ℂ) r ⊆ (A - c • (1 : H →L[ℂ] H)).essentialNumericalRange := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hzc : z + c ∈ A.essentialNumericalRange := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact hz
    rw [essentialNumericalRange_sub_smul_one]
    exact ⟨z + c, hzc, add_sub_cancel_right z c⟩
  obtain ⟨V, hV_iso, hV_mem, hV_comp⟩ :=
    exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange
      (A - c • (1 : H →L[ℂ] H)) hr hball_shift (D - c • (1 : X →L[ℂ] X)) hD L hL
  refine ⟨V, hV_iso, hV_mem, ?_⟩
  have h1_comp : (1 : H →L[ℂ] H).compression V = (1 : X →L[ℂ] X) := by
    ext y
    refine ext_inner_left ℂ fun x ↦ ?_
    rw [inner_compression_apply, one_apply_eq_self, one_apply_eq_self,
      (LinearMap.norm_map_iff_inner_map_map V).mp
        ((AddMonoidHomClass.isometry_iff_norm V).mp hV_iso)]
  rw [compression_sub, compression_smul, h1_comp, sub_left_inj] at hV_comp
  exact hV_comp

/-- **Bourin's compression theorem (shifted disk inside a closed finite-codimension subspace,
subspace form)**: if `Metric.ball c r ⊆ A.essentialNumericalRange` (`0 < r`), `X` is a separable
complex Hilbert space, `D : X →L[ℂ] X` satisfies `‖D - c • (1 : X →L[ℂ] X)‖ < r`, and `L ≤ H` is
a closed subspace of finite codimension, then there exists a closed subspace `M ≤ L` such that
`A.compression M.subtypeL` is unitarily equivalent to `D`. -/
theorem exists_subspace_compression_of_ball_subset_essentialNumericalRange
    (A : H →L[ℂ] H) (c : ℂ) {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ A.essentialNumericalRange)
    (D : X →L[ℂ] X) (hD : ‖D - c • (1 : X →L[ℂ] X)‖ < r)
    (L : Submodule ℂ H) (hL : IsClosed (L : Set H)) [FiniteDimensional ℂ (H ⧸ L)] :
    ∃ (M : Submodule ℂ H) (hM : IsClosed (M : Set H)),
      M ≤ L ∧
        (have : CompleteSpace M := hM.completeSpace_coe
         (A.compression M.subtypeL).IsUnitarilyEquiv D) :=
  (exists_subspace_compression_isUnitarilyEquiv_iff_exists_isometry A D L).mpr
    (exists_isometry_compression_of_ball_subset_essentialNumericalRange A c hr hball D hD L hL)

end BourinTheorem

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive non-vacuity witness for Bourin's compression theorem: the four-cycle diagonal operator
`quadCycleL2` on `ℓ²(ℕ, ℂ)` realizes the zero operator on `EuclideanSpace ℂ (Fin 2)` as an
isometric compression. -/
theorem exists_bourin_compression_quadCycleL2 :
    ∃ V : EuclideanSpace ℂ (Fin 2) →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      Isometry V ∧
        quadCycleL2.compression V =
          (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (0 : ℂ)
    zero_mem_interior_essentialNumericalRange_quadCycleL2
  exact exists_isometry_compression_of_ball_zero_subset_essentialNumericalRange_top
    quadCycleL2 hr (hball.trans interior_subset) 0 (by simpa using hr)

/-- Negative finite-dimensional witness: no bounded operator on `EuclideanSpace ℂ (Fin 2)` has
an open disk of positive radius inside its essential numerical range. -/
theorem not_ball_subset_essentialNumericalRange_euclideanFinTwo
    (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ¬ (Metric.ball c r ⊆ A.essentialNumericalRange) := by
  intro hsub
  have hc : c ∈ A.essentialNumericalRange := hsub (Metric.mem_ball_self hr)
  rw [essentialNumericalRange_eq_empty_of_finiteDimensional A] at hc
  exact Set.notMem_empty c hc

end Witnesses

end ContinuousLinearMap

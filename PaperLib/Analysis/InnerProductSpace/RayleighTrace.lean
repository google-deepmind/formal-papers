module

public import TauCeti.Analysis.InnerProductSpace.KyFan
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic

/-!
# Ascending Eigenvalues, Lower Ky Fan Trace Inequality, and Subspace Projection Trace Bounds

This module develops the ascending eigenvalue enumeration `LinearMap.IsSymmetric.eigenvaluesAsc`
of a symmetric endomorphism on a finite-dimensional inner product space over `𝕜 ∈ {ℝ, ℂ}`, proves
the **lower Ky Fan trace inequality** for orthonormal families, and establishes the **subspace
projection trace bound** (Lott, Lemma 4.1): for any subspace `J ⊆ E` with orthogonal projection
`P_J`, the trace of `P_J ∘ₗ T ∘ₗ P_J` is bounded below by the sum of the `dim J` smallest
eigenvalues of `T`.

## Main declarations

* `LinearMap.IsSymmetric.eigenvaluesAsc`: ascending enumeration `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}` of the
  eigenvalues of a symmetric operator.
* `LinearMap.IsSymmetric.eigenvaluesAsc_monotone`, `LinearMap.IsSymmetric.eigenvaluesAsc_neg`,
  `LinearMap.IsSymmetric.sum_eigenvaluesAsc_eq_sum_eigenvalues`: monotonicity, negation, and
  total-sum API for `eigenvaluesAsc`.
* `LinearMap.IsSymmetric.sum_eigenvaluesAsc_le_sum_re_inner_apply_self`,
  `LinearMap.IsSymmetric.sum_eigenvaluesAsc_le_sum_inner_apply_self`: the lower Ky Fan trace
  inequality over `𝕜 = ℝ, ℂ` and its real specialization.
* `LinearMap.trace_starProjection_comp_eq_sum_inner`,
  `LinearMap.re_trace_starProjection_comp_eq_sum_re_inner`,
  `LinearMap.IsSymmetric.trace_starProjection_comp_eq_sum_inner`: trace of `P_J ∘ₗ T ∘ₗ P_J`
  computed over an orthonormal basis of `J`.
* `LinearMap.IsSymmetric.sum_eigenvaluesAsc_le_re_trace_orthogonalProjection`,
  `LinearMap.IsSymmetric.sum_eigenvaluesAsc_le_trace_orthogonalProjection`: subspace projection
  trace inequality (Lemma 4.1).
* `LinearMap.IsSymmetric.witness_rayleighTrace_eq_and_strict_finThree`,
  `LinearMap.IsSymmetric.witness_rayleighTrace_not_orthonormal_finTwo`,
  `LinearMap.IsSymmetric.witness_rayleighTrace_not_symmetric_finTwo`: concrete `[Nontrivial]`
  equality, strict-inequality, and hypothesis-sharpness witnesses.

## References

* John Lott, *On scalar curvature lower bounds and scalar curvature measure*, arXiv:2110.07551
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Module Finset
open scoped InnerProductSpace

namespace LinearMap

section SubspaceProjectionTrace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- Compressing `T` on both sides by the orthogonal projection `J.starProjection` has the same
trace as `J.starProjection.toLinearMap ∘ₗ T`. -/
theorem trace_starProjection_comp_starProjection (T : E →ₗ[𝕜] E) (J : Submodule 𝕜 E) :
    LinearMap.trace 𝕜 E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) =
      LinearMap.trace 𝕜 E (J.starProjection.toLinearMap ∘ₗ T) := by
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  have hid : J.starProjection.toLinearMap ∘ₗ J.starProjection.toLinearMap =
      J.starProjection.toLinearMap := by
    ext x
    exact Submodule.starProjection_eq_self_iff.mpr (J.starProjection_apply_mem x)
  rw [← LinearMap.comp_assoc, hid]

/-- The ambient trace of `P_J ∘ₗ T ∘ₗ P_J` equals the subspace trace of the compression
`J.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ J.subtype`. -/
theorem trace_orthogonalProjectionOnto_comp_subtype (T : E →ₗ[𝕜] E) (J : Submodule 𝕜 E) :
    LinearMap.trace 𝕜 J (J.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ J.subtype) =
      LinearMap.trace 𝕜 E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) := by
  have hstar : J.starProjection.toLinearMap =
      J.subtype ∘ₗ J.orthogonalProjectionOnto.toLinearMap := by
    ext x
    rfl
  have hsub : J.starProjection.toLinearMap ∘ₗ J.subtype = J.subtype := by
    ext ⟨x, hx⟩
    simp [Submodule.starProjection_eq_self_iff.mpr hx]
  calc
    LinearMap.trace 𝕜 J (J.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ J.subtype)
        = LinearMap.trace 𝕜 J
            ((J.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ
              J.starProjection.toLinearMap) ∘ₗ J.subtype) := by
          simp only [LinearMap.comp_assoc, hsub]
    _ = LinearMap.trace 𝕜 E
          (J.subtype ∘ₗ (J.orthogonalProjectionOnto.toLinearMap ∘ₗ T ∘ₗ
            J.starProjection.toLinearMap)) :=
        LinearMap.trace_comp_comm' _ _
    _ = LinearMap.trace 𝕜 E
          (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) := by
        simp only [← LinearMap.comp_assoc, ← hstar]

/-- For any orthonormal basis `b` of a subspace `J`, the ambient trace of `P_J ∘ₗ T ∘ₗ P_J`
equals `∑ i, ⟪b i, T (b i)⟫`. -/
theorem trace_starProjection_comp_eq_sum_inner {ι : Type*} [Fintype ι]
    (T : E →ₗ[𝕜] E) (J : Submodule 𝕜 E) (b : OrthonormalBasis ι 𝕜 J) :
    LinearMap.trace 𝕜 E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) =
      ∑ i, ⟪(b i : E), T (b i)⟫_𝕜 := by
  rw [← trace_orthogonalProjectionOnto_comp_subtype, LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact J.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (T (b i))

/-- For any orthonormal basis `b` of a subspace `J`, the real part of the trace of
`P_J ∘ₗ T ∘ₗ P_J` equals `∑ i, RCLike.re ⟪T (b i), b i⟫`. -/
theorem re_trace_starProjection_comp_eq_sum_re_inner {ι : Type*} [Fintype ι]
    (T : E →ₗ[𝕜] E) (J : Submodule 𝕜 E) (b : OrthonormalBasis ι 𝕜 J) :
    RCLike.re (LinearMap.trace 𝕜 E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap)) =
      ∑ i, RCLike.re ⟪T (b i), (b i : E)⟫_𝕜 := by
  rw [trace_starProjection_comp_eq_sum_inner T J b, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_conj_symm, RCLike.conj_re]

end SubspaceProjectionTrace

namespace IsSymmetric

section AscendingEigenvalues

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

/-- The eigenvalues of a symmetric operator `T` on an `n`-dimensional inner product space,
listed with multiplicity in nondecreasing (ascending) order `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}`. -/
noncomputable def eigenvaluesAsc (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    (i : Fin n) : ℝ :=
  hT.eigenvalues hn i.rev

/-- Definitional characterization of `eigenvaluesAsc` in terms of `eigenvalues` in reverse order. -/
theorem eigenvaluesAsc_def (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvaluesAsc hn i = hT.eigenvalues hn i.rev := by
  unfold eigenvaluesAsc
  rfl

@[simp]
theorem eigenvaluesAsc_rev (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.eigenvaluesAsc hn i.rev = hT.eigenvalues hn i := by
  simp [eigenvaluesAsc_def]

/-- The ascending eigenvalues `hT.eigenvaluesAsc hn` are nondecreasing. -/
theorem eigenvaluesAsc_monotone (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) :
    Monotone (hT.eigenvaluesAsc hn) :=
  fun _ _ hij ↦ hT.eigenvalues_antitone hn (Fin.rev_le_rev.mpr hij)

/-- Every entry of `hT.eigenvaluesAsc hn` is an eigenvalue of `T`. -/
theorem hasEigenvalue_eigenvaluesAsc (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n)
    (i : Fin n) : Module.End.HasEigenvalue T (hT.eigenvaluesAsc hn i) := by
  rw [eigenvaluesAsc_def]
  exact hT.hasEigenvalue_eigenvalues hn i.rev

/-- The ascendingly sorted eigenvalues of `-T` are the negatives of the decreasingly sorted
eigenvalues of `T`. -/
theorem eigenvaluesAsc_neg (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (i : Fin n) :
    hT.neg.eigenvaluesAsc hn i = -hT.eigenvalues hn i := by
  rw [eigenvaluesAsc_def, hT.eigenvalues_neg hn i.rev, Fin.rev_rev]

/-- Summing all ascending eigenvalues agrees with summing all descending eigenvalues. -/
theorem sum_eigenvaluesAsc_eq_sum_eigenvalues (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) :
    ∑ i : Fin n, hT.eigenvaluesAsc hn i = ∑ i : Fin n, hT.eigenvalues hn i :=
  Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ (hT.eigenvaluesAsc_def hn i).symm ▸ rfl

/-- The sum of all ascending eigenvalues equals the real part of the trace of `T`. -/
theorem sum_eigenvaluesAsc_eq_re_trace (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) :
    ∑ i : Fin n, hT.eigenvaluesAsc hn i = RCLike.re (T.trace 𝕜 E) := by
  rw [hT.sum_eigenvaluesAsc_eq_sum_eigenvalues hn, hT.re_trace_eq_sum_eigenvalues hn]

/-- Ascending eigenvalues depend only on the operator, not on the symmetry proof. -/
theorem eigenvaluesAsc_congr {S₁ S₂ : E →ₗ[𝕜] E} (h : S₁ = S₂)
    (hS₁ : S₁.IsSymmetric) (hS₂ : S₂.IsSymmetric) (hn : Module.finrank 𝕜 E = n) :
    hS₁.eigenvaluesAsc hn = hS₂.eigenvaluesAsc hn := by
  subst h
  rfl

/-- Changing the dimension equality witness transports `eigenvaluesAsc` by `Fin.cast`. -/
theorem eigenvaluesAsc_cast (hT : T.IsSymmetric) {m : ℕ}
    (hm : Module.finrank 𝕜 E = m) (hn : Module.finrank 𝕜 E = n) (hmn : m = n) (i : Fin m) :
    hT.eigenvaluesAsc hm i = hT.eigenvaluesAsc hn (Fin.cast hmn i) := by
  subst hmn
  rfl

end AscendingEigenvalues

section LowerKyFan

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {T : E →ₗ[𝕜] E} {n : ℕ}

/-- **Lower Ky Fan trace inequality.** For a symmetric operator `T` on an `n`-dimensional inner
product space and an orthonormal family `(wᵢ)` with `k` members, the sum `λ₀ + ⋯ + λ_{k-1}` of
the `k` smallest eigenvalues of `T` is at most `∑ᵢ re ⟪T wᵢ, wᵢ⟫`. -/
theorem sum_eigenvaluesAsc_le_sum_re_inner_apply_self (hT : T.IsSymmetric)
    (hn : Module.finrank 𝕜 E = n) {ι : Type*} [Fintype ι] {w : ι → E}
    (hw : Orthonormal 𝕜 w) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < Fintype.card ι),
        hT.eigenvaluesAsc hn j ≤
      ∑ i, RCLike.re ⟪T (w i), w i⟫_𝕜 :=
  hT.sum_eigenvalues_rev_le_sum_re_inner_apply_self hn hw

/-- For a symmetric operator `T` and any orthonormal basis `b` of a subspace `J`, the ambient
trace of `P_J ∘ₗ T ∘ₗ P_J` equals `∑ i, ⟪T (b i), b i⟫`. -/
theorem trace_starProjection_comp_eq_sum_inner {ι : Type*} [Fintype ι]
    (hT : T.IsSymmetric) (J : Submodule 𝕜 E) (b : OrthonormalBasis ι 𝕜 J) :
    LinearMap.trace 𝕜 E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) =
      ∑ i, ⟪T (b i), (b i : E)⟫_𝕜 := by
  rw [LinearMap.trace_starProjection_comp_eq_sum_inner T J b]
  exact Finset.sum_congr rfl fun i _ ↦ (hT (b i) (b i)).symm

/-- **Subspace projection trace bound (Lott, Lemma 4.1).** For a symmetric operator `T` on an
`n`-dimensional inner product space over `𝕜 ∈ {ℝ, ℂ}` and any subspace `J ⊆ E` with orthogonal
projection `P_J`, the sum of the `dim J` smallest eigenvalues of `T` is at most
`re (tr (P_J ∘ₗ T ∘ₗ P_J))`. -/
theorem sum_eigenvaluesAsc_le_re_trace_orthogonalProjection
    (hT : T.IsSymmetric) (hn : Module.finrank 𝕜 E = n) (J : Submodule 𝕜 E) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < Module.finrank 𝕜 J),
        hT.eigenvaluesAsc hn l ≤
      RCLike.re (LinearMap.trace 𝕜 E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap)) := by
  let b := stdOrthonormalBasis 𝕜 J
  have hw : Orthonormal 𝕜 (fun i ↦ (b i : E)) := by
    refine ⟨fun i ↦ b.orthonormal.1 i, fun {i j} hij ↦ ?_⟩
    simpa [Submodule.coe_inner] using b.orthonormal.2 hij
  have hle := hT.sum_eigenvaluesAsc_le_sum_re_inner_apply_self hn hw
  rw [Fintype.card_fin] at hle
  rwa [LinearMap.re_trace_starProjection_comp_eq_sum_re_inner T J b]

end LowerKyFan

section LowerKyFanReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : E →ₗ[ℝ] E} {n : ℕ}

/-- **Lower Ky Fan trace inequality (real specialization).** Over `ℝ`, for a symmetric operator
`T` and an orthonormal family `(wᵢ)` with `k` members, `λ₀ + ⋯ + λ_{k-1} ≤ ∑ᵢ ⟪T wᵢ, wᵢ⟫`. -/
theorem sum_eigenvaluesAsc_le_sum_inner_apply_self (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) {ι : Type*} [Fintype ι] {w : ι → E} (hw : Orthonormal ℝ w) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < Fintype.card ι),
        hT.eigenvaluesAsc hn j ≤
      ∑ i, ⟪T (w i), w i⟫_ℝ := by
  simpa using hT.sum_eigenvaluesAsc_le_sum_re_inner_apply_self hn hw

/-- **Subspace projection trace bound (real specialization, Lott, Lemma 4.1).** For a symmetric
operator `T` on an `n`-dimensional real inner product space and any subspace `J ⊆ E` with
orthogonal projection `P_J`, the sum of the `dim J` smallest eigenvalues of `T` is at most
`tr (P_J ∘ₗ T ∘ₗ P_J)`. -/
theorem sum_eigenvaluesAsc_le_trace_orthogonalProjection (hT : T.IsSymmetric)
    (hn : Module.finrank ℝ E = n) (J : Submodule ℝ E) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin n ↦ (l : ℕ) < Module.finrank ℝ J),
        hT.eigenvaluesAsc hn l ≤
      LinearMap.trace ℝ E
        (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) := by
  simpa using hT.sum_eigenvaluesAsc_le_re_trace_orthogonalProjection hn J

end LowerKyFanReal

section Witnesses

private noncomputable def spanOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) :
    OrthonormalBasis (Fin k) ℝ (Submodule.span ℝ (Set.range v)) :=
  let J := Submodule.span ℝ (Set.range v)
  let v' : Fin k → J := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hv' : Orthonormal ℝ v' :=
    orthonormal_iff_ite.mpr fun i j ↦ by
      simpa [v', Submodule.coe_inner] using orthonormal_iff_ite.mp hv i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v') := by
    intro x _
    have hmem : ∀ y ∈ J, ∀ hy : y ∈ J, (⟨y, hy⟩ : J) ∈ Submodule.span ℝ (Set.range v') := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        intro _
        obtain ⟨i, rfl⟩ := hz
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => intro _; exact Submodule.zero_mem _
      | add a b ha hb iha ihb =>
        intro _
        exact Submodule.add_mem _ (iha ha) (ihb hb)
      | smul c a ha iha =>
        intro _
        exact Submodule.smul_mem _ c (iha ha)
    exact hmem x.val x.property x.property
  OrthonormalBasis.mk hv' hspan

private lemma coe_spanOrthonormalBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) (i : Fin k) :
    (spanOrthonormalBasis hv i : E) = v i := by
  simp [spanOrthonormalBasis, OrthonormalBasis.coe_mk]

private noncomputable def diagOp {m : ℕ} (d : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.basisFun (Fin m) ℝ).toBasis.constr ℝ
    (fun i ↦ d i • EuclideanSpace.basisFun (Fin m) ℝ i)

private lemma diagOp_basisFun {m : ℕ} (d : Fin m → ℝ) (i : Fin m) :
    diagOp d (EuclideanSpace.basisFun (Fin m) ℝ i) =
      d i • EuclideanSpace.basisFun (Fin m) ℝ i := by
  simp [diagOp]

private lemma diagOp_isSymmetric {m : ℕ} (d : Fin m → ℝ) : (diagOp d).IsSymmetric := by
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  intro x y
  have hx : x = ∑ i, ⟪e i, x⟫_ℝ • e i := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' x).symm
  have hy : y = ∑ j, ⟪e j, y⟫_ℝ • e j := by
    simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' y).symm
  nth_rw 1 [hx, hy]
  nth_rw 2 [hx, hy]
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [e]
  rw [diagOp_basisFun, diagOp_basisFun, real_inner_smul_left, real_inner_smul_right,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin m) ℝ).orthonormal j i]
  split_ifs with hij
  · subst hij
    ring
  · ring

private lemma diagOp_eigenvaluesAsc {m : ℕ} {d : Fin m → ℝ} (hd : Monotone d) :
    (diagOp_isSymmetric d).eigenvaluesAsc finrank_euclideanSpace_fin = d := by
  have hanti : Antitone (fun j : Fin m ↦ d j.rev) :=
    fun _ _ hij ↦ hd (Fin.rev_le_rev.mpr hij)
  have heig : ∀ j : Fin m,
      diagOp d ((EuclideanSpace.basisFun (Fin m) ℝ).reindex Fin.revPerm j) =
        d j.rev • ((EuclideanSpace.basisFun (Fin m) ℝ).reindex Fin.revPerm j) := by
    intro j
    rw [OrthonormalBasis.reindex_apply]
    exact diagOp_basisFun d j.rev
  have hrev :=
    (diagOp_isSymmetric d).eigenvalues_eq_of_eigenbasis finrank_euclideanSpace_fin
      ((EuclideanSpace.basisFun (Fin m) ℝ).reindex Fin.revPerm).toBasis hanti heig
  ext i
  rw [eigenvaluesAsc_def, hrev]
  dsimp only
  rw [Fin.rev_rev]

private lemma norm_eq_one_of_inner_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a : E} (ha : ⟪a, a⟫_ℝ = 1) : ‖a‖ = 1 := by
  have hsq : ‖a‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, ha]
  nlinarith [norm_nonneg a]

private lemma orthonormal_finTwo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b : E} (ha : ⟪a, a⟫_ℝ = 1) (hb : ⟪b, b⟫_ℝ = 1) (hab : ⟪a, b⟫_ℝ = 0) :
    Orthonormal ℝ ![a, b] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j
  · simp [norm_eq_one_of_inner_eq_one ha]
  · simp [hab]
  · simp [real_inner_comm, hab]
  · simp [norm_eq_one_of_inner_eq_one hb]

private lemma inv_sqrt_two_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-- Concrete witness on `EuclideanSpace ℝ (Fin 3)` for a diagonal symmetric operator `S` with
eigenvalues `1 ≤ 2 ≤ 5`: a coordinate `2`-plane attains exact equality `λ₀ + λ₁ = 3`, while a
tilted `2`-plane achieves strict inequality `3 < tr(P_J ∘ₗ S ∘ₗ P_J)`. -/
theorem witness_rayleighTrace_eq_and_strict_finThree :
    ∃ (S : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) (hS : S.IsSymmetric)
      (J₀ J₁ : Submodule ℝ (EuclideanSpace ℝ (Fin 3))),
      Module.finrank ℝ J₀ = 2 ∧ Module.finrank ℝ J₁ = 2 ∧
      hS.eigenvaluesAsc finrank_euclideanSpace_fin = ![1, 2, 5] ∧
      ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < Module.finrank ℝ J₀),
          hS.eigenvaluesAsc finrank_euclideanSpace_fin l = 3 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (J₀.starProjection.toLinearMap ∘ₗ S ∘ₗ J₀.starProjection.toLinearMap) = 3 ∧
      ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < Module.finrank ℝ J₁),
          hS.eigenvaluesAsc finrank_euclideanSpace_fin l <
        LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (J₁.starProjection.toLinearMap ∘ₗ S ∘ₗ J₁.starProjection.toLinearMap) := by
  let d : Fin 3 → ℝ := ![1, 2, 5]
  have hd : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]; norm_num
  let S := diagOp d
  have hS := diagOp_isSymmetric d
  have heig : hS.eigenvaluesAsc finrank_euclideanSpace_fin = d := diagOp_eigenvaluesAsc hd
  have hee (i : Fin 3) :
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ i, EuclideanSpace.basisFun (Fin 3) ℝ i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 i, one_pow]
  have h12 : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 1, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide)
  have h21 : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 2, EuclideanSpace.basisFun (Fin 3) ℝ 1⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide)
  have h01 : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 1⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide)
  have h02 : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 2⟫_ℝ = 0 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.2 (by decide)
  -- Coordinate 2-plane `J₀ = span {e 0, e 1}`.
  let u : Fin 2 → EuclideanSpace ℝ (Fin 3) :=
    ![EuclideanSpace.basisFun (Fin 3) ℝ 0, EuclideanSpace.basisFun (Fin 3) ℝ 1]
  have hu : Orthonormal ℝ u := orthonormal_finTwo (hee 0) (hee 1) h01
  let J₀ := Submodule.span ℝ (Set.range u)
  let b₀ := spanOrthonormalBasis hu
  have hdim₀ : Module.finrank ℝ J₀ = 2 := by
    rw [Module.finrank_eq_card_basis b₀.toBasis, Fintype.card_fin]
  have htr₀ :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (J₀.starProjection.toLinearMap ∘ₗ S ∘ₗ J₀.starProjection.toLinearMap) = 3 := by
    rw [hS.trace_starProjection_comp_eq_sum_inner J₀ b₀, Fin.sum_univ_two,
      coe_spanOrthonormalBasis, coe_spanOrthonormalBasis]
    dsimp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, S]
    rw [diagOp_basisFun, diagOp_basisFun, real_inner_smul_left, real_inner_smul_left,
      hee 0, hee 1, mul_one, mul_one]
    norm_num [d]
  -- Tilted 2-plane `J₁ = span {e 0, (1 / √2) (e 1 + e 2)}`.
  let v₁ : EuclideanSpace ℝ (Fin 3) :=
    (1 / Real.sqrt 2) • (EuclideanSpace.basisFun (Fin 3) ℝ 1 + EuclideanSpace.basisFun (Fin 3) ℝ 2)
  have hv₁_inner : ⟪v₁, v₁⟫_ℝ = 1 := by
    dsimp only [v₁]
    rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
      inner_add_right, hee 1, hee 2, h12, h21]
    ring_nf
    rw [inv_sqrt_two_sq]
    norm_num
  have hv₀₁ : ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0, v₁⟫_ℝ = 0 := by
    dsimp only [v₁]
    rw [real_inner_smul_right, inner_add_right, h01, h02, add_zero, mul_zero]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![EuclideanSpace.basisFun (Fin 3) ℝ 0, v₁]
  have hv : Orthonormal ℝ v := orthonormal_finTwo (hee 0) hv₁_inner hv₀₁
  let J₁ := Submodule.span ℝ (Set.range v)
  let b₁ := spanOrthonormalBasis hv
  have hdim₁ : Module.finrank ℝ J₁ = 2 := by
    rw [Module.finrank_eq_card_basis b₁.toBasis, Fintype.card_fin]
  have htr₁ :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 3))
          (J₁.starProjection.toLinearMap ∘ₗ S ∘ₗ J₁.starProjection.toLinearMap) = 9 / 2 := by
    rw [hS.trace_starProjection_comp_eq_sum_inner J₁ b₁, Fin.sum_univ_two,
      coe_spanOrthonormalBasis, coe_spanOrthonormalBasis]
    dsimp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, S]
    have ht0 : ⟪diagOp d (EuclideanSpace.basisFun (Fin 3) ℝ 0),
        EuclideanSpace.basisFun (Fin 3) ℝ 0⟫_ℝ = 1 := by
      rw [diagOp_basisFun, real_inner_smul_left, hee 0, mul_one]
      norm_num [d]
    have ht1 : ⟪diagOp d v₁, v₁⟫_ℝ = 7 / 2 := by
      dsimp only [v₁]
      rw [map_smul, map_add, diagOp_basisFun, diagOp_basisFun, real_inner_smul_left,
        real_inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        hee 1, hee 2, h12, h21]
      ring_nf
      rw [inv_sqrt_two_sq]
      norm_num [d]
    rw [ht0, ht1]
    norm_num
  have hsum_eig :
      ∑ l ∈ Finset.univ.filter (fun l : Fin 3 ↦ (l : ℕ) < 2),
          hS.eigenvaluesAsc finrank_euclideanSpace_fin l = 3 := by
    rw [heig, Finset.sum_filter, Fin.sum_univ_three]
    norm_num [d]
  refine ⟨S, hS, J₀, J₁, hdim₀, hdim₁, heig, ?_, htr₀, ?_⟩
  · simpa [hdim₀] using hsum_eig
  · rw [hdim₁, hsum_eig, htr₁]
    norm_num

/-- Sharpness witness for orthonormality: on `EuclideanSpace ℝ (Fin 2)` with positive diagonal
operator `diag(1, 2)`, dropping either unit norm (`‖w 0‖ = 1/2`) or orthogonality (`w₀ = w₁ = e₀`)
causes the lower Ky Fan trace inequality to fail. -/
theorem witness_rayleighTrace_not_orthonormal_finTwo :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (hS : S.IsSymmetric)
      (w₁ : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w₂ : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      (∀ i j, i ≠ j → ⟪w₁ i, w₁ j⟫_ℝ = 0) ∧
      (∀ i, ‖w₂ i‖ = 1) ∧
      ∑ i, ⟪S (w₁ i), w₁ i⟫_ℝ <
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < Fintype.card (Fin 1)),
          hS.eigenvaluesAsc finrank_euclideanSpace_fin j ∧
      ∑ i, ⟪S (w₂ i), w₂ i⟫_ℝ <
        ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (j : ℕ) < Fintype.card (Fin 2)),
          hS.eigenvaluesAsc finrank_euclideanSpace_fin j := by
  let d : Fin 2 → ℝ := ![1, 2]
  have hd : Monotone d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let S := diagOp d
  have hS := diagOp_isSymmetric d
  have heig : hS.eigenvaluesAsc finrank_euclideanSpace_fin = d := diagOp_eigenvaluesAsc hd
  have hee (i : Fin 2) :
      ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, EuclideanSpace.basisFun (Fin 2) ℝ i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 i, one_pow]
  let w₁ : Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ (1 / 2 : ℝ) • EuclideanSpace.basisFun (Fin 2) ℝ 0
  let w₂ : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
  refine ⟨S, hS, w₁, w₂, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro i
    exact (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  · rw [heig, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_one]
    dsimp only [w₁, S]
    rw [map_smul, diagOp_basisFun, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, hee 0]
    norm_num [d]
  · rw [heig, Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp only [w₂, S]
    rw [diagOp_basisFun, real_inner_smul_left, hee 0]
    norm_num [d]

/-- Sharpness witness for symmetry: on `EuclideanSpace ℝ (Fin 2)`, the upper-triangular shear
`T(x₀, x₁) = (x₀ + 4 x₁, x₁)` has `1` as its sole eigenvalue, yet on the `1`-dimensional line
`J = span {e₀ - e₁}` the projected trace is `-1 < 1`. -/
theorem witness_rayleighTrace_not_symmetric_finTwo :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (J : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      ¬ T.IsSymmetric ∧
      T.trace ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (∀ μ : ℝ, Module.End.HasEigenvalue T μ ↔ μ = 1) ∧
      Module.finrank ℝ J = 1 ∧
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) < 1 := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    e.toBasis.constr ℝ ![e 0, (4 : ℝ) • e 0 + e 1]
  have hT0 : T (e 0) = e 0 := by simp [T]
  have hT1 : T (e 1) = (4 : ℝ) • e 0 + e 1 := by simp [T]
  have hee (i : Fin 2) : ⟪e i, e i⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have h01 : ⟪e 0, e 1⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have h10 : ⟪e 1, e 0⟫_ℝ = 0 := e.orthonormal.2 (by decide)
  have hnotSymm : ¬ T.IsSymmetric := by
    intro h
    have hsym := h (e 1) (e 0)
    rw [hT1, hT0, inner_add_left, real_inner_smul_left, hee 0, h10] at hsym
    norm_num at hsym
  have htrT : T.trace ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by
    rw [LinearMap.trace_eq_sum_inner T e, Fin.sum_univ_two, hT0, hT1, inner_add_right,
      real_inner_smul_right, hee 0, hee 1, h10]
    norm_num
  have heigT : ∀ μ : ℝ, Module.End.HasEigenvalue T μ ↔ μ = 1 := by
    intro μ
    constructor
    · intro hμ
      obtain ⟨v, hv_mem, hv0⟩ := hμ.exists_hasEigenvector
      rw [Module.End.mem_eigenspace_iff] at hv_mem
      have hv_exp : v = ⟪e 0, v⟫_ℝ • e 0 + ⟪e 1, v⟫_ℝ • e 1 := by
        simpa only [Fin.sum_univ_two, OrthonormalBasis.repr_apply_apply] using (e.sum_repr' v).symm
      have hTv : T v = (⟪e 0, v⟫_ℝ + 4 * ⟪e 1, v⟫_ℝ) • e 0 + ⟪e 1, v⟫_ℝ • e 1 := by
        nth_rw 1 [hv_exp]
        simp only [map_add, map_smul, hT0, hT1, smul_add, smul_smul]
        module
      have hc0 := congrArg (fun x ↦ ⟪e 0, x⟫_ℝ) (hTv.symm.trans hv_mem)
      have hc1 := congrArg (fun x ↦ ⟪e 1, x⟫_ℝ) (hTv.symm.trans hv_mem)
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hee 0, h01, mul_one,
        mul_zero, add_zero, real_inner_smul_right] at hc0
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h10, hee 1, mul_zero,
        zero_add, mul_one, real_inner_smul_right] at hc1
      by_cases h1 : ⟪e 1, v⟫_ℝ = 0
      · have h0 : ⟪e 0, v⟫_ℝ ≠ 0 := by
          intro h0
          apply hv0
          rw [hv_exp, h0, h1, zero_smul, zero_smul, add_zero]
        exact mul_right_cancel₀ h0 (by linarith)
      · exact mul_right_cancel₀ h1 (by linarith)
    · rintro rfl
      refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, e.toBasis.ne_zero 0⟩
      rw [Module.End.mem_eigenspace_iff, one_smul]
      exact hT0
  let u₁ : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 2) • (e 0 - e 1)
  have hu₁_inner : ⟪u₁, u₁⟫_ℝ = 1 := by
    dsimp only [u₁]
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      inner_sub_right, hee 0, hee 1, h01, h10]
    ring_nf
    rw [inv_sqrt_two_sq]
    norm_num
  let w : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ u₁
  have hw : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [w, norm_eq_one_of_inner_eq_one hu₁_inner]
  let J := Submodule.span ℝ (Set.range w)
  let b := spanOrthonormalBasis hw
  have hdimJ : Module.finrank ℝ J = 1 := by
    rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_fin]
  have htrJ :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
          (J.starProjection.toLinearMap ∘ₗ T ∘ₗ J.starProjection.toLinearMap) < 1 := by
    rw [LinearMap.trace_starProjection_comp_eq_sum_inner T J b, Fin.sum_univ_one,
      coe_spanOrthonormalBasis]
    have hval : ⟪u₁, T u₁⟫_ℝ = -1 := by
      dsimp only [u₁]
      rw [map_smul, map_sub, hT0, hT1, real_inner_smul_left, real_inner_smul_right,
        inner_sub_left, inner_sub_right, inner_sub_right, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, hee 0, hee 1, h01, h10]
      ring_nf
      rw [inv_sqrt_two_sq]
      norm_num
    change ⟪w 0, T (w 0)⟫_ℝ < 1
    rw [show w 0 = u₁ from rfl, hval]
    norm_num
  exact ⟨T, J, hnotSymm, htrT, heigT, hdimJ, htrJ⟩

end Witnesses

end IsSymmetric

end LinearMap

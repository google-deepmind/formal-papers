module

public import PaperLib.Analysis.InnerProductSpace.NumericalRange
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.InnerProductSpace.Compression

/-!
# Essential Numerical Range of Bounded Hilbert-Space Operators

This module develops the foundational theory of the essential numerical range $W_e(T)$ of a
bounded linear operator $T$ on a complex Hilbert space $H$:
$$W_e(T) = \Bigl\{z \in \mathbb{C} : \exists (u_n)_{n \in \mathbb{N}} \text{ orthonormal in } H,
  \ \lim_{n \to \infty} \langle u_n, T u_n \rangle = z\Bigr\}.$$
It establishes boundedness, affine/adjoint/unitary/compression covariance, compact-set
near-orthogonality inside finite-codimension closed subspaces, the finite-codimension
characterization of $W_e(T)$, closedness, compactness, nonemptiness, convexity, invariance under
compact perturbations, operator-norm Hausdorff stability, 1-Lipschitz stability of the distance
from interior points to the boundary of compact convex sets, and concrete witnesses on
$\ell^2(\mathbb{N}, \mathbb{C})$ and $\mathbb{C}^2$.

## Main declarations

- `ContinuousLinearMap.essentialNumericalRange`, `ContinuousLinearMap.essentialNumericalRange_def`,
  `ContinuousLinearMap.mem_essentialNumericalRange_iff`: sequential definition and membership API.
- `ContinuousLinearMap.essentialNumericalRange_subset_closure_numericalRange`,
  `ContinuousLinearMap.norm_le_opNorm_of_mem_essentialNumericalRange`,
  `ContinuousLinearMap.essentialNumericalRange_subset_closedBall`,
  `ContinuousLinearMap.isBounded_essentialNumericalRange`,
  `ContinuousLinearMap.essentialNumericalRange_eq_empty_of_finiteDimensional`: basic bounds and
  finite-dimensional emptiness.
- `ContinuousLinearMap.essentialNumericalRange_zero`,
  `ContinuousLinearMap.essentialNumericalRange_one`,
  `ContinuousLinearMap.essentialNumericalRange_smul`,
  `ContinuousLinearMap.essentialNumericalRange_neg`,
  `ContinuousLinearMap.essentialNumericalRange_add_smul_one`,
  `ContinuousLinearMap.essentialNumericalRange_sub_smul_one`,
  `ContinuousLinearMap.essentialNumericalRange_adjoint`,
  `ContinuousLinearMap.essentialNumericalRange_linearIsometryEquiv_conj`,
  `ContinuousLinearMap.essentialNumericalRange_compression_subset`,
  `ContinuousLinearMap.essentialNumericalRange_compression_of_surjective`: algebraic, adjoint,
  unitary, and isometric compression covariance.
- `Submodule.exists_finiteCodim_le_forall_norm_inner_le`: compact-set near-orthogonality.
- `ContinuousLinearMap.mem_essentialNumericalRange_iff_forall_finiteCodim`,
  `ContinuousLinearMap.essentialNumericalRange_compression_of_finiteCodim`: finite-codimension
  characterization and finite-codimension compression invariance.
- `ContinuousLinearMap.isClosed_essentialNumericalRange`,
  `ContinuousLinearMap.isCompact_essentialNumericalRange`,
  `ContinuousLinearMap.essentialNumericalRange_nonempty`,
  `ContinuousLinearMap.convex_essentialNumericalRange`,
  `ContinuousLinearMap.essentialNumericalRange_add_of_isCompactOperator`,
  `ContinuousLinearMap.hausdorffDist_essentialNumericalRange_le`: compactness, convexity, compact
  perturbation invariance, and Hausdorff stability.
- `Convex.infDist_compl_eq_infDist_frontier`, `Convex.ball_subset_of_le_infDist_frontier`,
  `Convex.abs_infDist_compl_sub_le_hausdorffDist`,
  `ContinuousLinearMap.continuous_infDist_frontier_essentialNumericalRange`: 1-Lipschitz boundary
  distance and continuity along continuous operator families.
- `ContinuousLinearMap.essentialNumericalRange_zero_l2`, `ContinuousLinearMap.quadWeight`,
  `ContinuousLinearMap.quadCycleL2`,
  `ContinuousLinearMap.zero_mem_interior_essentialNumericalRange_quadCycleL2`,
  `ContinuousLinearMap.essentialNumericalRange_one_finTwo`: infinite- and finite-dimensional
  non-vacuity witnesses.

## References

* Vladimir Müller, Yuri Tomilov, *On regularity of compressions and diagonals of operator
  functions*, arXiv:2512.15467 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Pointwise Topology

/-! ### Auxiliary Subspace and Orthonormal Helpers -/

section SubspaceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma finiteDimensional_quotient_inf {M N : Submodule ℂ H}
    [FiniteDimensional ℂ (H ⧸ M)] [FiniteDimensional ℂ (H ⧸ N)] :
    FiniteDimensional ℂ (H ⧸ (M ⊓ N)) := by
  let f : H →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := M.mkQ.prod N.mkQ
  have hker : LinearMap.ker f = M ⊓ N := by ext x; simp [f]
  let g : (H ⧸ (M ⊓ N)) →ₗ[ℂ] (H ⧸ M) × (H ⧸ N) := Submodule.liftQ (M ⊓ N) f (by rw [← hker])
  exact FiniteDimensional.of_injective g <| by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ, hker, Submodule.mkQ_map_self]

private lemma finiteDimensional_quotient_orthogonal_of_finiteDimensional
    (F : Submodule ℂ H) [FiniteDimensional ℂ F] :
    FiniteDimensional ℂ (H ⧸ Fᗮ) := by
  have : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  exact (Submodule.quotientEquivOfIsCompl Fᗮ F F.isCompl_orthogonal.symm).symm.finiteDimensional

private lemma finiteDimensional_orthogonal_of_finiteCodim [CompleteSpace H]
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    FiniteDimensional ℂ Mᗮ := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
  exact (Submodule.quotientEquivOfIsCompl M Mᗮ M.isCompl_orthogonal).finiteDimensional

private lemma exists_unit_mem_of_finiteCodim [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)] :
    ∃ x ∈ M, ‖x‖ = 1 := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
  have hMne : M ≠ ⊥ := fun hbot ↦ hinf <| by
    have hMorth : FiniteDimensional ℂ Mᗮ := finiteDimensional_orthogonal_of_finiteCodim hM
    rw [hbot, Submodule.bot_orthogonal_eq_top] at hMorth
    exact (Submodule.topEquiv (R := ℂ) (M := H)).finiteDimensional
  obtain ⟨v, hvM, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hMne
  exact ⟨((‖v‖ : ℂ)⁻¹) • v, M.smul_mem _ hvM, by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]⟩

private noncomputable def orthonormalStepSeq {P : ℕ → H → Prop}
    (step : ∀ (n : ℕ) (f : Fin n → H),
      ∃ x : H, ‖x‖ = 1 ∧ (∀ i : Fin n, ⟪f i, x⟫_ℂ = 0) ∧ P n x) :
    (n : ℕ) → {f : Fin n → H // Orthonormal ℂ f ∧ ∀ i : Fin n, P i (f i)}
  | 0 => ⟨Fin.elim0, by simp, fun i ↦ Fin.elim0 i⟩
  | n + 1 =>
    let prev := orthonormalStepSeq step n
    let hchoose := step n prev.val
    let x := Classical.choose hchoose
    have hx := Classical.choose_spec hchoose
    ⟨Fin.snoc prev.val x, by
      refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, fun i ↦ ?_⟩
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
        · simp only [Fin.snoc_last, ↓reduceIte, inner_self_eq_norm_sq_to_K]
          have hx1 : ‖x‖ = 1 := hx.1; rw [hx1]; norm_num
        · simp only [Fin.snoc_last, Fin.snoc_castSucc, (Fin.castSucc_ne_last j').symm, ↓reduceIte]
          rw [← inner_conj_symm, hx.2.1 j', map_zero]
        · simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_ne_last, ↓reduceIte]
          exact hx.2.1 i'
        · simp only [Fin.snoc_castSucc, Fin.castSucc_inj]
          exact orthonormal_iff_ite.mp prev.property.1 i' j'
      · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · simpa [Fin.snoc_last] using hx.2.2
        · simpa [Fin.snoc_castSucc, Fin.val_castSucc] using prev.property.2 i'⟩

private lemma exists_orthonormal_nat_of_step {P : ℕ → H → Prop}
    (step : ∀ (n : ℕ) (f : Fin n → H),
      ∃ x : H, ‖x‖ = 1 ∧ (∀ i : Fin n, ⟪f i, x⟫_ℂ = 0) ∧ P n x) :
    ∃ u : ℕ → H, Orthonormal ℂ u ∧ ∀ n, P n (u n) := by
  have hcompat : ∀ (n : ℕ) (i : Fin n),
      (orthonormalStepSeq step (n + 1)).val i.castSucc = (orthonormalStepSeq step n).val i :=
    fun _ _ ↦ by simp [orthonormalStepSeq, Fin.snoc_castSucc]
  have hle : ∀ {m n : ℕ} (h : m ≤ n) (i : Fin m),
      (orthonormalStepSeq step n).val (Fin.castLE h i) = (orthonormalStepSeq step m).val i := by
    intro m n h
    induction h with
    | refl => intro i; rfl
    | @step k hk ih =>
      intro i
      simpa [Fin.castLE_succ] using (hcompat k (Fin.castLE hk i)).trans (ih i)
  refine ⟨fun n ↦ (orthonormalStepSeq step (n + 1)).val (Fin.last n),
    orthonormal_iff_ite.mpr fun i j ↦ ?_,
    fun n ↦ (orthonormalStepSeq step (n + 1)).property.2 (Fin.last n)⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hi : (orthonormalStepSeq step (j + 1)).val ⟨i, Nat.lt_succ_of_lt hij⟩ =
        (orthonormalStepSeq step (i + 1)).val (Fin.last i) :=
      hle (Nat.succ_le_succ hij.le) (Fin.last i)
    rw [← hi, orthonormal_iff_ite.mp (orthonormalStepSeq step (j + 1)).property.1
      ⟨i, Nat.lt_succ_of_lt hij⟩ (Fin.last j)]
    simp [Fin.ext_iff, hij.ne]
  · rw [orthonormal_iff_ite.mp (orthonormalStepSeq step (i +
      1)).property.1 (Fin.last i) (Fin.last i)]
    simp
  · have hj : (orthonormalStepSeq step (i + 1)).val ⟨j, Nat.lt_succ_of_lt hji⟩ =
        (orthonormalStepSeq step (j + 1)).val (Fin.last j) :=
      hle (Nat.succ_le_succ hji.le) (Fin.last j)
    rw [← hj, orthonormal_iff_ite.mp (orthonormalStepSeq step (i + 1)).property.1
      (Fin.last i) ⟨j, Nat.lt_succ_of_lt hji⟩]
    simp [Fin.ext_iff, hji.ne']

private lemma exists_orthonormal_nat [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    ∃ u : ℕ → H, Orthonormal ℂ u := by
  obtain ⟨u, hu, -⟩ := exists_orthonormal_nat_of_step (P := fun _ _ ↦ True) fun _ f ↦ by
    let F : Submodule ℂ H := Submodule.span ℂ (Set.range f)
    have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
    have : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
      finiteDimensional_quotient_orthogonal_of_finiteDimensional F
    obtain ⟨x, hxM, hx1⟩ := exists_unit_mem_of_finiteCodim hinf F.isClosed_orthogonal
    exact ⟨x, hx1, fun i ↦ hxM (f i) (Submodule.subset_span ⟨i, rfl⟩), trivial⟩
  exact ⟨u, hu⟩

private lemma tendsto_inner_orthonormal_zero {u : ℕ → H} (hu : Orthonormal ℂ u) (x : H) :
    Filter.Tendsto (fun n ↦ ⟪x, u n⟫_ℂ) Filter.atTop (nhds 0) := by
  have hsq : Filter.Tendsto (fun n ↦ ‖⟪u n, x⟫_ℂ‖ ^ 2) Filter.atTop (nhds 0) :=
    (hu.inner_products_summable x).tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at h
  exact (h.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)).congr fun n ↦ norm_inner_symm (u n) x

private lemma tendsto_norm_starProjection_orthogonal_zero [CompleteSpace H]
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)]
    {u : ℕ → H} (hu : Orthonormal ℂ u) :
    Filter.Tendsto (fun n ↦ ‖Mᗮ.starProjection (u n)‖) Filter.atTop (nhds 0) := by
  have : CompleteSpace M := hM.completeSpace_coe
  have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
  have : FiniteDimensional ℂ Mᗮ := finiteDimensional_orthogonal_of_finiteCodim hM
  let b := stdOrthonormalBasis ℂ Mᗮ
  have hsq : ∀ n, ‖Mᗮ.starProjection (u n)‖ ^ 2 = ∑ i, ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2 := fun n ↦ by
    have h1 := b.sum_sq_norm_inner_right (Mᗮ.orthogonalProjectionOnto (u n))
    have hnorm : ‖Mᗮ.starProjection (u n)‖ = ‖Mᗮ.orthogonalProjectionOnto (u n)‖ := rfl
    rw [hnorm, ← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have hsum : Filter.Tendsto (fun n ↦ ∑ i, ‖⟪(b i : H), u n⟫_ℂ‖ ^ 2) Filter.atTop (nhds 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin (Module.finrank ℂ Mᗮ), (0 : ℝ) by simp]
    exact tendsto_finsetSum _ fun i _ ↦ by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp
        (tendsto_inner_orthonormal_zero hu (b i : H))).pow 2
  have h := (Real.continuous_sqrt.tendsto 0).comp (by simpa only [← hsq] using hsum)
  rw [Real.sqrt_zero] at h
  exact h.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)

private lemma tendsto_norm_compact_orthonormal_zero [CompleteSpace H]
    {K : H →L[ℂ] H} (hK : IsCompactOperator K) {u : ℕ → H} (hu : Orthonormal ℂ u) :
    Filter.Tendsto (fun n ↦ ‖K (u n)‖) Filter.atTop (nhds 0) := by
  rw [← tendsto_zero_iff_norm_tendsto_zero]
  have hcomp : IsCompact (closure (K '' Metric.closedBall (0 : H) 1)) :=
    hK.isCompact_closure_image_closedBall 1
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, -, φ, hφ, hy⟩ := hcomp.tendsto_subseq fun n ↦
    subset_closure ⟨u (ns n), by simp [hu.1 (ns n)], rfl⟩
  have hy0 : y = 0 := ext_inner_left ℂ fun w ↦ by
    rw [inner_zero_right]
    have h1 : Filter.Tendsto (fun n ↦ ⟪w, K (u (ns (φ n)))⟫_ℂ) Filter.atTop (nhds ⟪w, y⟫_ℂ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hy
    have h2 : Filter.Tendsto (fun n ↦ ⟪w, K (u (ns (φ n)))⟫_ℂ) Filter.atTop (nhds 0) :=
      ((tendsto_inner_orthonormal_zero hu (ContinuousLinearMap.adjoint K w)).comp
        (hns.comp hφ.tendsto_atTop)).congr fun n ↦
          ContinuousLinearMap.adjoint_inner_left K (u (ns (φ n))) w
    exact tendsto_nhds_unique h1 h2
  exact ⟨φ, hy0 ▸ hy⟩

end SubspaceHelpers

/-! ### Compact-Set Near-Orthogonality -/

namespace Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Given a compact subset `K ⊆ H`, a closed finite-codimension subspace `M ≤ H`, and `ε > 0`,
there exists a closed finite-codimension subspace `L ≤ M` such that every unit vector `f ∈ L`
satisfies `‖⟪x, f⟫_ℂ‖ ≤ ε` for all `x ∈ K`. -/
theorem exists_finiteCodim_le_forall_norm_inner_le {K : Set H} (hK : IsCompact K)
    {M : Submodule ℂ H} (hM : IsClosed (M : Set H)) [FiniteDimensional ℂ (H ⧸ M)]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L : Submodule ℂ H, L ≤ M ∧ IsClosed (L : Set H) ∧ FiniteDimensional ℂ (H ⧸ L) ∧
      ∀ f ∈ L, ‖f‖ = 1 → ∀ x ∈ K, ‖⟪x, f⟫_ℂ‖ ≤ ε := by
  by_cases hKne : K.Nonempty
  · obtain ⟨s, -, hsfin, hcover⟩ := hK.elim_finite_subcover_image
      (c := fun y : H ↦ Metric.ball y ε) (fun _ _ ↦ Metric.isOpen_ball)
      (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self hε))
    let F : Submodule ℂ H := Submodule.span ℂ s
    have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ hsfin
    have : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
      finiteDimensional_quotient_orthogonal_of_finiteDimensional F
    refine ⟨M ⊓ Fᗮ, inf_le_left, hM.inter F.isClosed_orthogonal,
      finiteDimensional_quotient_inf, fun f hf hf1 x hxK ↦ ?_⟩
    obtain ⟨y, hys, hxy⟩ := Set.mem_iUnion₂.mp (hcover hxK)
    rw [show ⟪x, f⟫_ℂ = ⟪x - y, f⟫_ℂ by rw [inner_sub_left, hf.2 y (Submodule.subset_span hys),
      sub_zero]]
    calc ‖⟪x - y, f⟫_ℂ‖ ≤ ‖x - y‖ * ‖f‖ := norm_inner_le_norm (x - y) f
      _ = dist x y := by rw [hf1, mul_one, dist_eq_norm]
      _ ≤ ε := (Metric.mem_ball.mp hxy).le
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨M, le_rfl, hM, inferInstance, fun _ _ _ x hx ↦ False.elim (by simp [hKne] at hx)⟩

end Submodule

/-! ### Definition and Basic Properties of the Essential Numerical Range -/

namespace ContinuousLinearMap

section Basic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The *essential numerical range* $W_e(T)$ of a bounded linear operator `T : H →L[ℂ] H`, defined
as the set of all limits of sequences `⟪u n, T (u n)⟫_ℂ` along orthonormal sequences `u : ℕ → H`. -/
def essentialNumericalRange (T : H →L[ℂ] H) : Set ℂ :=
  {z : ℂ | ∃ u : ℕ → H, Orthonormal ℂ u ∧
    Filter.Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) Filter.atTop (nhds z)}

lemma essentialNumericalRange_def (T : H →L[ℂ] H) :
    T.essentialNumericalRange = {z : ℂ | ∃ u : ℕ → H, Orthonormal ℂ u ∧
      Filter.Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) Filter.atTop (nhds z)} := rfl

@[simp, grind =] lemma mem_essentialNumericalRange_iff {T : H →L[ℂ] H} {z : ℂ} :
    z ∈ T.essentialNumericalRange ↔
      ∃ u : ℕ → H, Orthonormal ℂ u ∧
        Filter.Tendsto (fun n ↦ ⟪u n, T (u n)⟫_ℂ) Filter.atTop (nhds z) := Iff.rfl

/-- The essential numerical range is contained in the closure of the numerical range. -/
theorem essentialNumericalRange_subset_closure_numericalRange (T : H →L[ℂ] H) :
    T.essentialNumericalRange ⊆ closure T.numericalRange := fun _ ⟨_, hu, hlim⟩ ↦
  mem_closure_of_tendsto hlim
    (Filter.Eventually.of_forall fun n ↦ T.inner_apply_self_mem_numericalRange (hu.1 n))

/-- Every element of `T.essentialNumericalRange` has norm bounded above by `‖T‖`. -/
theorem norm_le_opNorm_of_mem_essentialNumericalRange {T : H →L[ℂ] H} {z : ℂ}
    (hz : z ∈ T.essentialNumericalRange) : ‖z‖ ≤ ‖T‖ := by
  have hmem : z ∈ Metric.closedBall (0 : ℂ) ‖T‖ :=
    closure_minimal T.numericalRange_subset_closedBall Metric.isClosed_closedBall
      (T.essentialNumericalRange_subset_closure_numericalRange hz)
  simpa [Metric.mem_closedBall, dist_zero_right] using hmem

/-- `T.essentialNumericalRange` is contained in the closed ball `Metric.closedBall 0 ‖T‖`. -/
theorem essentialNumericalRange_subset_closedBall (T : H →L[ℂ] H) :
    T.essentialNumericalRange ⊆ Metric.closedBall (0 : ℂ) ‖T‖ :=
  fun _ hz ↦ Metric.mem_closedBall.mpr <| by
    simpa using norm_le_opNorm_of_mem_essentialNumericalRange hz

/-- The essential numerical range of any bounded operator is metrically bounded. -/
theorem isBounded_essentialNumericalRange (T : H →L[ℂ] H) :
    Bornology.IsBounded T.essentialNumericalRange :=
  Metric.isBounded_closedBall.subset T.essentialNumericalRange_subset_closedBall

/-- On a finite-dimensional complex inner product space, `T.essentialNumericalRange = ∅`. -/
theorem essentialNumericalRange_eq_empty_of_finiteDimensional [FiniteDimensional ℂ H]
    (T : H →L[ℂ] H) : T.essentialNumericalRange = ∅ := by
  ext z
  simp only [mem_essentialNumericalRange_iff, Set.mem_empty_iff_false, iff_false, not_exists,
    not_and]
  exact fun u hu _ ↦ Module.Finite.not_linearIndependent_of_infinite u hu.linearIndependent

/-- Scaling an operator by `c : ℂ` scales its essential numerical range by `c`. -/
theorem essentialNumericalRange_smul (c : ℂ) (T : H →L[ℂ] H) :
    (c • T).essentialNumericalRange = (c * ·) '' T.essentialNumericalRange := by
  ext z
  simp only [mem_essentialNumericalRange_iff, smul_apply, inner_smul_right, Set.mem_image]
  constructor
  · rintro ⟨u, hu, hlim⟩
    by_cases hc : c = 0
    · subst hc
      have hz0 : z = 0 := tendsto_nhds_unique hlim (by simp)
      obtain ⟨w, -, φ, hφ, hw⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).tendsto_subseq fun n ↦
        T.numericalRange_subset_closedBall (T.inner_apply_self_mem_numericalRange (hu.1 n))
      exact ⟨w, ⟨u ∘ φ, hu.comp φ hφ.injective, hw⟩, by simp [hz0]⟩
    · exact ⟨c⁻¹ * z, ⟨u, hu, by
        simpa [Function.comp_def, inv_mul_cancel_left₀ hc] using
          (continuous_const_mul c⁻¹).continuousAt.tendsto.comp hlim⟩, mul_inv_cancel_left₀ hc z⟩
  · rintro ⟨w, ⟨u, hu, hlim⟩, rfl⟩
    exact ⟨u, hu, (continuous_const_mul c).continuousAt.tendsto.comp hlim⟩

/-- Negating an operator negates its essential numerical range. -/
@[simp] theorem essentialNumericalRange_neg (T : H →L[ℂ] H) :
    (-T).essentialNumericalRange = -T.essentialNumericalRange := by
  rw [← neg_one_smul ℂ T, essentialNumericalRange_smul]; ext z; simp

/-- Shifting `T` by `c • 1` translates its essential numerical range by `c`. -/
theorem essentialNumericalRange_add_smul_one (T : H →L[ℂ] H) (c : ℂ) :
    (T + c • (1 : H →L[ℂ] H)).essentialNumericalRange =
      (· + c) '' T.essentialNumericalRange := by
  ext z
  simp only [mem_essentialNumericalRange_iff, add_apply, smul_apply, one_def, id_apply,
    inner_add_right, inner_smul_right, Set.mem_image]
  have hinner : ∀ (u : ℕ → H), Orthonormal ℂ u → ∀ n,
      ⟪u n, T (u n)⟫_ℂ + c * ⟪u n, u n⟫_ℂ = ⟪u n, T (u n)⟫_ℂ + c := fun u hu n ↦ by
    rw [inner_self_eq_norm_sq_to_K, hu.1 n, RCLike.ofReal_one, one_pow, mul_one]
  constructor
  · rintro ⟨u, hu, hlim⟩
    simp_rw [hinner u hu] at hlim
    exact ⟨z - c, ⟨u, hu, by simpa using hlim.sub_const c⟩, sub_add_cancel z c⟩
  · rintro ⟨w, ⟨u, hu, hlim⟩, rfl⟩
    refine ⟨u, hu, ?_⟩
    simp_rw [hinner u hu]
    exact hlim.add_const c

/-- Subtracting `c • 1` from `T` translates its essential numerical range by `-c`. -/
theorem essentialNumericalRange_sub_smul_one (T : H →L[ℂ] H) (c : ℂ) :
    (T - c • (1 : H →L[ℂ] H)).essentialNumericalRange =
      (· - c) '' T.essentialNumericalRange := by
  simpa [sub_eq_add_neg, neg_smul] using T.essentialNumericalRange_add_smul_one (-c)

/-- Taking the Hilbert-space adjoint conjugates the essential numerical range. -/
@[simp] theorem essentialNumericalRange_adjoint [CompleteSpace H] (T : H →L[ℂ] H) :
    (adjoint T).essentialNumericalRange = star '' T.essentialNumericalRange := by
  ext z
  simp only [mem_essentialNumericalRange_iff, Set.mem_image]
  have hconj : ∀ (u : ℕ → H) (n : ℕ), ⟪u n, adjoint T (u n)⟫_ℂ = star ⟪u n, T (u n)⟫_ℂ :=
    fun u n ↦ by rw [adjoint_inner_right, ← inner_conj_symm, RCLike.star_def]
  simp_rw [hconj]
  constructor
  · rintro ⟨u, hu, hlim⟩
    exact ⟨star z, ⟨u, hu, by
      simpa only [Function.comp_def, star_star] using
        continuous_star.continuousAt.tendsto.comp hlim⟩, star_star z⟩
  · rintro ⟨w, ⟨u, hu, hlim⟩, rfl⟩
    exact ⟨u, hu, continuous_star.continuousAt.tendsto.comp hlim⟩

/-- On an infinite-dimensional Hilbert space, the essential numerical range of `0` is `{0}`. -/
theorem essentialNumericalRange_zero [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    (0 : H →L[ℂ] H).essentialNumericalRange = {0} := by
  ext z
  simp only [mem_essentialNumericalRange_iff, zero_apply, inner_zero_right, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, -, hlim⟩
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  · rintro rfl
    obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
    exact ⟨u, hu, tendsto_const_nhds⟩

/-- On an infinite-dimensional Hilbert space, the essential numerical range of `1` is `{1}`. -/
theorem essentialNumericalRange_one [CompleteSpace H] (hinf : ¬ FiniteDimensional ℂ H) :
    (1 : H →L[ℂ] H).essentialNumericalRange = {1} := by
  have h := essentialNumericalRange_add_smul_one (0 : H →L[ℂ] H) (1 : ℂ)
  rwa [zero_add, one_smul, essentialNumericalRange_zero hinf, Set.image_singleton, zero_add] at h

end Basic

section IsometricAndCompression

variable {H F : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- Conjugating `T` by a linear isometric equivalence `U : F ≃ₗᵢ[ℂ] H` preserves
`essentialNumericalRange`. -/
theorem essentialNumericalRange_linearIsometryEquiv_conj (U : F ≃ₗᵢ[ℂ] H) (T : H →L[ℂ] H) :
    ((U.symm : H →L[ℂ] F) ∘L T ∘L (U : F →L[ℂ] H)).essentialNumericalRange =
      T.essentialNumericalRange := by
  ext z
  simp only [mem_essentialNumericalRange_iff, comp_apply, LinearIsometryEquiv.coe_coe'']
  constructor
  · rintro ⟨v, hv, hlim⟩
    exact ⟨U ∘ v, orthonormal_iff_ite.mpr fun i j ↦ by
      simpa only [Function.comp_def, U.inner_map_map] using orthonormal_iff_ite.mp hv i j,
      hlim.congr fun n ↦ by rw [Function.comp_apply, ← U.inner_map_map, U.apply_symm_apply]⟩
  · rintro ⟨u, hu, hlim⟩
    exact ⟨U.symm ∘ u, orthonormal_iff_ite.mpr fun i j ↦ by
      simpa only [Function.comp_def, U.symm.inner_map_map] using orthonormal_iff_ite.mp hu i j,
      hlim.congr fun n ↦ by
        rw [Function.comp_apply, ← U.inner_map_map, U.apply_symm_apply, U.apply_symm_apply]⟩

/-- Compressing `T` along an isometry `V : F →L[ℂ] H` shrinks its essential numerical range. -/
theorem essentialNumericalRange_compression_subset [CompleteSpace H] [CompleteSpace F]
    (T : H →L[ℂ] H) {V : F →L[ℂ] H} (hV : Isometry V) :
    (T.compression V).essentialNumericalRange ⊆ T.essentialNumericalRange := by
  rintro z ⟨v, hv, hlim⟩
  have hVnorm : ∀ x : F, ‖V x‖ = ‖x‖ := fun x ↦ by simpa [dist_zero_right] using hV.dist_eq x 0
  have hVinner : ∀ x y : F, ⟪V x, V y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y ↦
    LinearIsometry.inner_map_map { toLinearMap := V.toLinearMap, norm_map' := hVnorm } x y
  exact ⟨V ∘ v, orthonormal_iff_ite.mpr fun i j ↦ by
    simpa only [Function.comp_def, hVinner] using orthonormal_iff_ite.mp hv i j,
    hlim.congr fun n ↦ T.inner_compression_apply V (v n) (v n)⟩

/-- Compressing `T` along a surjective isometry `V : F →L[ℂ] H` preserves its essential numerical
range. -/
theorem essentialNumericalRange_compression_of_surjective [CompleteSpace H] [CompleteSpace F]
    (T : H →L[ℂ] H) {V : F →L[ℂ] H} (hV : Isometry V) (hsurj : Function.Surjective V) :
    (T.compression V).essentialNumericalRange = T.essentialNumericalRange := by
  have hVnorm : ∀ x : F, ‖V x‖ = ‖x‖ := fun x ↦ by simpa [dist_zero_right] using hV.dist_eq x 0
  let U : F ≃ₗᵢ[ℂ] H :=
    LinearIsometryEquiv.ofSurjective { toLinearMap := V.toLinearMap, norm_map' := hVnorm } hsurj
  have hVeq : V = (U : F →L[ℂ] H) := by ext x; rfl
  have hadj : adjoint V = (U.symm : H →L[ℂ] F) := by
    ext x; refine ext_inner_left ℂ fun y ↦ ?_
    rw [adjoint_inner_right, hVeq]
    simpa [LinearIsometryEquiv.coe_coe''] using U.inner_map_map y (U.symm x)
  rw [compression_def, hadj, hVeq]
  exact essentialNumericalRange_linearIsometryEquiv_conj U T

end IsometricAndCompression

/-! ### Finite-Codimension Characterization of the Essential Numerical Range -/

section FiniteCodimCharacterization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Finite-codimension characterization of `T.essentialNumericalRange`: on a complex Hilbert space
`H`, `z ∈ W_e(T)` if and only if for every `ε > 0` and every closed finite-codimension subspace
`M ≤ H`, there exists a unit vector `x ∈ M` with `‖⟪x, T x⟫_ℂ - z‖ < ε`. -/
theorem mem_essentialNumericalRange_iff_forall_finiteCodim (T : H →L[ℂ] H) (z : ℂ) :
    z ∈ T.essentialNumericalRange ↔
      ∀ ε > 0, ∀ M : Submodule ℂ H, IsClosed (M : Set H) → FiniteDimensional ℂ (H ⧸ M) →
        ∃ x ∈ M, ‖x‖ = 1 ∧ ‖⟪x, T x⟫_ℂ - z‖ < ε := by
  constructor
  · rintro ⟨u, hu, hlim⟩ ε hε M hM hMcodim
    have : CompleteSpace M := hM.completeSpace_coe
    have : M.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace M
    have hPorth := tendsto_norm_starProjection_orthogonal_zero hM hu
    have hPnorm_sq : ∀ n, ‖M.starProjection (u n)‖ ^ 2 + ‖Mᗮ.starProjection (u n)‖ ^ 2 = 1 :=
      fun n ↦ by
        have hdecomp : M.starProjection (u n) + Mᗮ.starProjection (u n) = u n := by
          rw [Submodule.starProjection_orthogonal_val, add_sub_cancel]
        have horth : ⟪M.starProjection (u n), Mᗮ.starProjection (u n)⟫_ℂ = 0 :=
          (Submodule.mem_orthogonal M (Mᗮ.starProjection (u n))).mp
            (Mᗮ.starProjection_apply_mem (u n)) _ (M.starProjection_apply_mem (u n))
        have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
          (M.starProjection (u n)) (Mᗮ.starProjection (u n)) horth
        rw [hdecomp, hu.1 n] at hpyth; nlinarith
    have hPnorm : Filter.Tendsto (fun n ↦ ‖M.starProjection (u n)‖) Filter.atTop (nhds 1) := by
      have hsq : Filter.Tendsto (fun n ↦ ‖M.starProjection (u n)‖ ^ 2) Filter.atTop (nhds 1) := by
        have h := tendsto_const_nhds (x := (1 : ℝ)).sub (hPorth.pow 2)
        simp only [zero_pow (by decide : 2 ≠ 0), sub_zero] at h
        exact h.congr fun n ↦ by linarith [hPnorm_sq n]
      have h := (Real.continuous_sqrt.tendsto 1).comp hsq
      rw [Real.sqrt_one] at h
      exact h.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
    have hev_ne : ∀ᶠ n in Filter.atTop, ‖M.starProjection (u n)‖ ≠ 0 :=
      (hPnorm.eventually (Metric.ball_mem_nhds 1 (by norm_num : (0 : ℝ) < 1 / 2))).mono
        fun n hn ↦ by rw [Real.dist_eq] at hn; linarith [(abs_lt.mp hn).1]
    let v : ℕ → H := fun n ↦ ((‖M.starProjection (u n)‖ : ℂ)⁻¹) • M.starProjection (u n)
    have hv_diff : Filter.Tendsto (fun n ↦ ‖v n - u n‖) Filter.atTop (nhds 0) := by
      have hbound : ∀ n, ‖M.starProjection (u n)‖ ≠ 0 →
          ‖v n - u n‖ ≤ |1 - ‖M.starProjection (u n)‖| + ‖Mᗮ.starProjection (u n)‖ := fun n hne ↦ by
        have h1 : v n - M.starProjection (u n) =
            (((1 - ‖M.starProjection (u n)‖ : ℝ) / ‖M.starProjection (u n)‖ : ℝ) : ℂ) •
              M.starProjection (u n) := by
          rw [show v n - M.starProjection (u n) =
            (((‖M.starProjection (u n)‖ : ℂ)⁻¹ - 1) • M.starProjection (u n)) by
              simp only [v, sub_smul, one_smul]]
          congr 1; push_cast; field_simp [hne]
        have hn1 : ‖v n - M.starProjection (u n)‖ = |1 - ‖M.starProjection (u n)‖| := by
          rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_norm,
            div_mul_cancel₀ _ hne]
        have h2 : M.starProjection (u n) - u n = -Mᗮ.starProjection (u n) := by
          rw [Submodule.starProjection_orthogonal_val]; abel
        calc ‖v n - u n‖ = ‖(v n - M.starProjection (u n)) + (M.starProjection (u n) - u n)‖ := by
              congr 1; abel
          _ ≤ ‖v n - M.starProjection (u n)‖ + ‖M.starProjection (u n) - u n‖ := norm_add_le _ _
          _ = |1 - ‖M.starProjection (u n)‖| + ‖Mᗮ.starProjection (u n)‖ := by
              rw [hn1, h2, norm_neg]
      have h1 : Filter.Tendsto (fun n ↦ |1 - ‖M.starProjection (u n)‖|) Filter.atTop (nhds 0) := by
        simpa [sub_self, abs_zero] using (tendsto_const_nhds (x := (1 : ℝ)).sub hPnorm).abs
      exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hev_ne.mono hbound) (by simpa using h1.add hPorth)
    have hv_quad : Filter.Tendsto (fun n ↦ ⟪v n, T (v n)⟫_ℂ) Filter.atTop (nhds z) := by
      have hdiff_zero : Filter.Tendsto (fun n ↦ ⟪v n, T (v n)⟫_ℂ - ⟪u n, T (u n)⟫_ℂ)
          Filter.atTop (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hev_ne.mono fun n hne ↦ ?_) (by simpa using hv_diff.const_mul (2 * ‖T‖))
        have hv1 : ‖v n‖ = 1 := by
          simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
            inv_mul_cancel₀ hne]
        rw [show ⟪v n, T (v n)⟫_ℂ - ⟪u n, T (u n)⟫_ℂ =
            ⟪v n - u n, T (v n)⟫_ℂ + ⟪u n, T (v n - u n)⟫_ℂ by
              rw [inner_sub_left, map_sub, inner_sub_right]; ring]
        calc ‖⟪v n - u n, T (v n)⟫_ℂ + ⟪u n, T (v n - u n)⟫_ℂ‖
            ≤ ‖⟪v n - u n, T (v n)⟫_ℂ‖ + ‖⟪u n, T (v n - u n)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ ‖v n - u n‖ * ‖T (v n)‖ + ‖u n‖ * ‖T (v n - u n)‖ :=
              add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          _ ≤ ‖v n - u n‖ * (‖T‖ * ‖v n‖) + ‖u n‖ * (‖T‖ * ‖v n - u n‖) := by
              gcongr <;> exact T.le_opNorm _
          _ = 2 * ‖T‖ * ‖v n - u n‖ := by rw [hv1, hu.1 n]; ring
      simpa using hdiff_zero.add hlim
    obtain ⟨n, hne, hclose⟩ := (hev_ne.and <| (hv_quad.eventually (Metric.ball_mem_nhds z hε)).mono
      fun n hn ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hn).exists
    exact ⟨v n, M.smul_mem _ (M.starProjection_apply_mem (u n)), by
      simp only [v, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        inv_mul_cancel₀ hne], hclose⟩
  · intro hall
    obtain ⟨u, hu, hclose⟩ := exists_orthonormal_nat_of_step
        (P := fun n x ↦ ‖⟪x, T x⟫_ℂ - z‖ < 1 / (n + 1 : ℝ)) fun n f ↦ by
      let F : Submodule ℂ H := Submodule.span ℂ (Set.range f)
      have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (Set.finite_range f)
      have hFcodim : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
        finiteDimensional_quotient_orthogonal_of_finiteDimensional F
      obtain ⟨x, hxM, hx1, hxz⟩ := hall (1 / (n + 1 : ℝ)) (by positivity) Fᗮ
        F.isClosed_orthogonal hFcodim
      exact ⟨x, hx1, fun i ↦ hxM (f i) (Submodule.subset_span ⟨i, rfl⟩), hxz⟩
    exact ⟨u, hu, tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hclose n).le)
        tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Compressing `T` to a closed finite-codimension subspace preserves `essentialNumericalRange`. -/
theorem essentialNumericalRange_compression_of_finiteCodim (T : H →L[ℂ] H)
    {M : Submodule ℂ H} [CompleteSpace M] [FiniteDimensional ℂ (H ⧸ M)] :
    (T.compression M.subtypeL).essentialNumericalRange = T.essentialNumericalRange := by
  have hM : IsClosed (M : Set H) :=
    (completeSpace_coe_iff_isComplete.mp ‹CompleteSpace M›).isClosed
  refine Set.Subset.antisymm (T.essentialNumericalRange_compression_subset M.subtypeₗᵢ.isometry) ?_
  intro z hz
  rw [mem_essentialNumericalRange_iff_forall_finiteCodim]
  intro ε hε N hN hNcodim
  let N' : Submodule ℂ H := N.map M.subtype
  have hN'closed : IsClosed (N' : Set H) := hM.isClosedMap_subtypeVal _ hN
  have hN'codim : FiniteDimensional ℂ (H ⧸ N') := by
    have hN'le : N' ≤ M := Submodule.map_subtype_le M N
    let q : (H ⧸ N') →ₗ[ℂ] (H ⧸ M) := Submodule.mapQ N' M LinearMap.id hN'le
    have hker : LinearMap.ker q = M.map N'.mkQ := by
      ext ⟨x⟩
      change q (N'.mkQ x) = 0 ↔ N'.mkQ x ∈ M.map N'.mkQ
      rw [show q (N'.mkQ x) = M.mkQ x from rfl, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨fun hxM ↦ ⟨x, hxM, rfl⟩, fun ⟨y, hyM, hyx⟩ ↦ ?_⟩
      rw [show x = y - (y - x) by abel]
      exact M.sub_mem hyM (hN'le ((Submodule.Quotient.eq N').mp hyx))
    have : FiniteDimensional ℂ (LinearMap.ker q) := by
      let e : (M ⧸ N) →ₗ[ℂ] LinearMap.ker q := Submodule.liftQ N
        { toFun := fun m ↦ ⟨N'.mkQ (m : H), by rw [hker]; exact ⟨m, m.property, rfl⟩⟩
          map_add' := fun _ _ ↦ by ext; simp
          map_smul' := fun _ _ ↦ by ext; simp }
        (fun m hm ↦ by
          ext; simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_zero]
          exact (Submodule.Quotient.mk_eq_zero N').mpr ⟨m, hm, rfl⟩)
      exact Module.Finite.of_surjective e fun ⟨y, hy⟩ ↦ by
        rw [hker] at hy; obtain ⟨x, hxM, rfl⟩ := hy
        exact ⟨Submodule.Quotient.mk ⟨x, hxM⟩, by ext; rfl⟩
    have : FiniteDimensional ℂ ((H ⧸ N') ⧸ LinearMap.ker q) :=
      FiniteDimensional.of_injective (LinearMap.quotKerEquivRange q).toLinearMap
        (LinearMap.quotKerEquivRange q).injective
    exact Module.Finite.of_submodule_quotient (LinearMap.ker q)
  obtain ⟨_, ⟨y, hyN, rfl⟩, hx1, hxz⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T z).mp hz ε hε N' hN'closed hN'codim
  exact ⟨y, hyN, hx1, by rw [T.inner_compression_apply M.subtypeL y y]; exact hxz⟩

end FiniteCodimCharacterization

/-! ### Topological, Convexity, Compact-Perturbation, and Hausdorff Stability Properties -/

section StructureProperties

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Hausdorff stability of the essential numerical range under operator-norm perturbations:
`Metric.hausdorffDist W_e(A) W_e(B) ≤ ‖A - B‖`. -/
theorem hausdorffDist_essentialNumericalRange_le (A B : H →L[ℂ] H) :
    Metric.hausdorffDist A.essentialNumericalRange B.essentialNumericalRange ≤ ‖A - B‖ := by
  have hdir : ∀ (S T : H →L[ℂ] H), ∀ z ∈ S.essentialNumericalRange,
      ∃ w ∈ T.essentialNumericalRange, dist z w ≤ ‖S - T‖ := by
    rintro S T z ⟨u, hu, hlim⟩
    obtain ⟨w, -, φ, hφ, hlimT⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).tendsto_subseq fun n ↦
      T.numericalRange_subset_closedBall (T.inner_apply_self_mem_numericalRange (hu.1 n))
    refine ⟨w, ⟨u ∘ φ, hu.comp φ hφ.injective, hlimT⟩,
      le_of_tendsto ((hlim.comp hφ.tendsto_atTop).dist hlimT)
        (Filter.Eventually.of_forall fun n ↦ ?_)⟩
    simp only [Function.comp_apply, dist_eq_norm, ← inner_sub_right, ← sub_apply]
    calc ‖⟪u (φ n), (S - T) (u (φ n))⟫_ℂ‖
        ≤ ‖u (φ n)‖ * ‖(S - T) (u (φ n))‖ := norm_inner_le_norm _ _
      _ ≤ ‖u (φ n)‖ * (‖S - T‖ * ‖u (φ n)‖) := by gcongr; exact (S - T).le_opNorm _
      _ = ‖S - T‖ := by rw [hu.1 (φ n)]; ring
  refine Metric.hausdorffDist_le_of_mem_dist (norm_nonneg _) (hdir A B) fun w hw ↦ ?_
  obtain ⟨z, hz, hzw⟩ := hdir B A w hw
  exact ⟨z, hz, by simpa [norm_sub_rev] using hzw⟩

variable [CompleteSpace H]

/-- The essential numerical range `T.essentialNumericalRange` is closed in `ℂ`. -/
theorem isClosed_essentialNumericalRange (T : H →L[ℂ] H) :
    IsClosed T.essentialNumericalRange := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  rw [mem_essentialNumericalRange_iff_forall_finiteCodim]
  intro ε hε M hM hMcodim
  obtain ⟨w, hwW, hzw⟩ := Metric.mem_closure_iff.mp hz (ε / 2) (half_pos hε)
  obtain ⟨x, hxM, hx1, hxw⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T w).mp hwW (ε / 2) (half_pos hε)
      M hM hMcodim
  refine ⟨x, hxM, hx1, ?_⟩
  calc ‖⟪x, T x⟫_ℂ - z‖ = ‖(⟪x, T x⟫_ℂ - w) + (w - z)‖ := by congr 1; ring
    _ ≤ ‖⟪x, T x⟫_ℂ - w‖ + ‖w - z‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hxw (by rwa [← dist_eq_norm, dist_comm])
    _ = ε := add_halves ε

/-- The essential numerical range `T.essentialNumericalRange` is compact in `ℂ`. -/
theorem isCompact_essentialNumericalRange (T : H →L[ℂ] H) :
    IsCompact T.essentialNumericalRange :=
  Metric.isCompact_of_isClosed_isBounded T.isClosed_essentialNumericalRange
    T.isBounded_essentialNumericalRange

/-- On an infinite-dimensional complex Hilbert space, `T.essentialNumericalRange` is nonempty. -/
theorem essentialNumericalRange_nonempty (hinf : ¬ FiniteDimensional ℂ H) (T : H →L[ℂ] H) :
    T.essentialNumericalRange.Nonempty := by
  obtain ⟨u, hu⟩ := exists_orthonormal_nat hinf
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) ‖T‖).tendsto_subseq fun n ↦
    T.numericalRange_subset_closedBall (T.inner_apply_self_mem_numericalRange (hu.1 n))
  exact ⟨z, u ∘ φ, hu.comp φ hφ.injective, hlim⟩

/-- The essential numerical range `T.essentialNumericalRange` is convex over `ℝ`. -/
theorem convex_essentialNumericalRange (T : H →L[ℂ] H) :
    Convex ℝ T.essentialNumericalRange := by
  intro lam hlam mu hmu a b ha hb hab
  rw [mem_essentialNumericalRange_iff_forall_finiteCodim]
  intro ε hε M hM hMcodim
  obtain ⟨x, hxM, hx1, hxlam⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T lam).mp hlam ε hε M hM hMcodim
  let F : Submodule ℂ H := Submodule.span ℂ ({x, T x, adjoint T x} : Set H)
  have : FiniteDimensional ℂ F := FiniteDimensional.span_of_finite ℂ (by simp)
  have : FiniteDimensional ℂ (H ⧸ Fᗮ) :=
    finiteDimensional_quotient_orthogonal_of_finiteDimensional F
  have hMFcodim : FiniteDimensional ℂ (H ⧸ (M ⊓ Fᗮ)) := finiteDimensional_quotient_inf
  obtain ⟨y, hyMF, hy1, hymu⟩ :=
    (mem_essentialNumericalRange_iff_forall_finiteCodim T mu).mp hmu ε hε (M ⊓ Fᗮ)
      (hM.inter F.isClosed_orthogonal) hMFcodim
  have hxy : ⟪x, y⟫_ℂ = 0 := hyMF.2 x (Submodule.subset_span (by simp))
  have hxTy : ⟪x, T y⟫_ℂ = 0 := by
    have : ⟪adjoint T x, y⟫_ℂ = 0 := hyMF.2 (adjoint T x) (Submodule.subset_span (by simp))
    rwa [← adjoint_inner_left]
  have hyTx : ⟪y, T x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hyMF.2 (T x) (Submodule.subset_span (by simp)), map_zero]
  let w : H := ((Real.sqrt a : ℝ) : ℂ) • x + ((Real.sqrt b : ℝ) : ℂ) • y
  have hw1 : ‖w‖ = 1 := by
    have horth : ⟪((Real.sqrt a : ℝ) : ℂ) • x, ((Real.sqrt b : ℝ) : ℂ) • y⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hxy, mul_zero, mul_zero]
    have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    have hn1 : ‖((Real.sqrt a : ℝ) : ℂ) • x‖ ^ 2 = a := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        hx1, mul_one, Real.sq_sqrt ha]
    have hn2 : ‖((Real.sqrt b : ℝ) : ℂ) • y‖ ^ 2 = b := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        hy1, mul_one, Real.sq_sqrt hb]
    nlinarith [norm_nonneg w]
  have hexp : ⟪w, T w⟫_ℂ = (a : ℂ) * ⟪x, T x⟫_ℂ + (b : ℂ) * ⟪y, T y⟫_ℂ := by
    simp only [w, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal, hxTy, hyTx, mul_zero, add_zero, zero_add]
    rw [← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt ha,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hb]
  refine ⟨w, M.add_mem (M.smul_mem _ hxM) (M.smul_mem _ hyMF.1), hw1, ?_⟩
  rw [show ⟪w, T w⟫_ℂ - (a • lam + b • mu) =
      a • (⟪x, T x⟫_ℂ - lam) + b • (⟪y, T y⟫_ℂ - mu) by
    rw [hexp]; simp only [Complex.real_smul]; ring]
  calc ‖a • (⟪x, T x⟫_ℂ - lam) + b • (⟪y, T y⟫_ℂ - mu)‖
      ≤ ‖a • (⟪x, T x⟫_ℂ - lam)‖ + ‖b • (⟪y, T y⟫_ℂ - mu)‖ := norm_add_le _ _
    _ = a * ‖⟪x, T x⟫_ℂ - lam‖ + b * ‖⟪y, T y⟫_ℂ - mu‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ < a * ε + b * ε := by
        by_cases ha0 : a = 0
        · have hb1 : b = 1 := by linarith
          simp [ha0, hb1, hymu]
        · by_cases hb0 : b = 0
          · have ha1 : a = 1 := by linarith
            simp [hb0, ha1, hxlam]
          · exact add_lt_add
              (mul_lt_mul_of_pos_left hxlam (lt_of_le_of_ne ha (Ne.symm ha0)))
              (mul_lt_mul_of_pos_left hymu (lt_of_le_of_ne hb (Ne.symm hb0)))
    _ = ε := by rw [← add_mul, hab, one_mul]

/-- Adding a compact operator preserves the essential numerical range. -/
theorem essentialNumericalRange_add_of_isCompactOperator (T : H →L[ℂ] H) {K : H →L[ℂ] H}
    (hK : IsCompactOperator K) :
    (T + K).essentialNumericalRange = T.essentialNumericalRange := by
  have hsub : ∀ (S C : H →L[ℂ] H), IsCompactOperator C →
      (S + C).essentialNumericalRange ⊆ S.essentialNumericalRange := by
    intro S C hC z ⟨u, hu, hlim⟩
    have hC0 : Filter.Tendsto (fun n ↦ ⟪u n, C (u n)⟫_ℂ) Filter.atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ by simpa [hu.1 n] using norm_inner_le_norm (u n) (C (u n)))
        (tendsto_norm_compact_orthonormal_zero hC hu)
    refine ⟨u, hu, ?_⟩
    have hdiff := hlim.sub hC0
    rw [sub_zero] at hdiff
    exact hdiff.congr fun n ↦ by simp [add_apply, inner_add_right]
  exact Set.Subset.antisymm (hsub T K hK) (by simpa using hsub (T + K) (-K) hK.neg)

end StructureProperties

end ContinuousLinearMap

/-! ### 1-Lipschitz Boundary Distance for Compact Convex Subsets of `ℂ` -/

section ConvexBoundaryDistance

namespace Convex

private lemma compl_nonempty_of_isBounded {K : Set ℂ} (hKb : Bornology.IsBounded K) (z : ℂ) :
    Kᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hKb.subset_closedBall z
  refine ⟨z + ((max R 0 + 1 : ℝ) : ℂ), fun hmem ↦ ?_⟩
  have hle := Metric.mem_closedBall.mp (hR hmem)
  rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hle
  linarith [le_max_left R 0]

/-- For a compact set `K ⊆ ℂ` and an interior point `z ∈ interior K`, the distance from `z` to `Kᶜ`
equals the distance from `z` to `frontier K`. -/
theorem infDist_compl_eq_infDist_frontier {K : Set ℂ} (hKc : IsCompact K)
    {z : ℂ} (hz : z ∈ interior K) :
    Metric.infDist z Kᶜ = Metric.infDist z (frontier K) := by
  have hKclosed : IsClosed K := hKc.isClosed
  have hKcompl_ne : Kᶜ.Nonempty := compl_nonempty_of_isBounded hKc.isBounded z
  have hfr_ne : (frontier K).Nonempty := by
    obtain ⟨w, hw⟩ := hKcompl_ne
    let γ : ℝ → ℂ := fun t ↦ (1 - t) • z + t • w
    have hγcont : Continuous γ := by fun_prop
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hcov : Set.Icc (0 : ℝ) 1 ⊆ (γ ⁻¹' interior K) ∪ (γ ⁻¹' interior Kᶜ) := fun t _ ↦ by
      have hmem : γ t ∈ (frontier K)ᶜ := by rw [hempty]; simp
      rwa [compl_frontier_eq_union_interior] at hmem
    obtain ⟨t, _, ht1, ht2⟩ := (isConnected_Icc (zero_le_one' ℝ)).isPreconnected _ _
      (isOpen_interior.preimage hγcont) (isOpen_interior.preimage hγcont) hcov
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using hz⟩
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [γ, hKclosed.isOpen_compl.interior_eq] using hw⟩
    exact interior_subset ht2 (interior_subset ht1)
  have hle1 : Metric.infDist z Kᶜ ≤ Metric.infDist z (frontier K) := by
    rw [← Metric.infDist_closure]
    exact Metric.infDist_le_infDist_of_subset
      (by rw [frontier_eq_closure_inter_closure]; exact Set.inter_subset_right) hfr_ne
  have hle2 : Metric.infDist z (frontier K) ≤ Metric.infDist z Kᶜ := by
    obtain ⟨w, hwcl, hwdist⟩ := isClosed_closure.exists_infDist_eq_dist
      (hKcompl_ne.mono subset_closure) z
    rw [Metric.infDist_closure] at hwdist
    have hw_not_int : w ∉ interior K := by rwa [closure_compl] at hwcl
    by_cases hwK : w ∈ K
    · rw [hwdist]
      exact Metric.infDist_le_dist_of_mem (by rw [hKclosed.frontier_eq]; exact ⟨hwK, hw_not_int⟩)
    · let γ : ℝ → ℂ := fun t ↦ (1 - t) • z + t • w
      have hγcont : Continuous γ := by fun_prop
      have hset_cl : IsClosed (Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' K) :=
        isClosed_Icc.inter (hKclosed.preimage hγcont)
      have hset_ne : (Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' K).Nonempty :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [γ] using interior_subset hz⟩
      have hset_bdd : BddAbove (Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' K) := ⟨1, fun _ ht ↦ ht.1.2⟩
      let t₀ : ℝ := sSup (Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' K)
      have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' K := hset_cl.csSup_mem hset_ne hset_bdd
      have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_mem.1.2 fun h1 ↦
        hwK (by simpa [γ, h1] using ht₀_mem.2)
      have hγt₀_not_int : γ t₀ ∉ interior K := fun hint ↦ by
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage hγcont) t₀ hint
        let t₁ : ℝ := min 1 (t₀ + δ / 2)
        have ht₁_gt : t₀ < t₁ := lt_min ht₀_lt (by linarith)
        have ht₁_ball : t₁ ∈ Metric.ball t₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
          linarith [min_le_right (1 : ℝ) (t₀ + δ / 2)]
        have ht₁_K : γ t₁ ∈ K := interior_subset (hball ht₁_ball : γ t₁ ∈ interior K)
        have ht₁_mem : t₁ ∈ Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' K :=
          ⟨⟨by linarith [ht₀_mem.1.1], min_le_left _ _⟩, ht₁_K⟩
        linarith [le_csSup hset_bdd ht₁_mem]
      have hdist_le : dist z (γ t₀) ≤ dist z w := by
        rw [dist_comm, dist_eq_norm, show γ t₀ - z = t₀ • (w - z) by
          simp only [γ, Complex.real_smul]; push_cast; ring,
          norm_smul, Real.norm_of_nonneg ht₀_mem.1.1, dist_comm, dist_eq_norm]
        exact mul_le_of_le_one_left (norm_nonneg _) ht₀_mem.1.2
      exact (Metric.infDist_le_dist_of_mem (by
        rw [hKclosed.frontier_eq]; exact ⟨ht₀_mem.2, hγt₀_not_int⟩)).trans
        (hdist_le.trans hwdist.symm.le)
  exact le_antisymm hle1 hle2

/-- If `K ⊆ ℂ` is compact and `z ∈ interior K`, then every open ball `Metric.ball z r` with
`r ≤ Metric.infDist z (frontier K)` is contained in `K`. -/
theorem ball_subset_of_le_infDist_frontier {K : Set ℂ} (hKc : IsCompact K)
    {z : ℂ} (hz : z ∈ interior K) {r : ℝ} (hr : r ≤ Metric.infDist z (frontier K)) :
    Metric.ball z r ⊆ K := by
  rw [← infDist_compl_eq_infDist_frontier hKc hz] at hr
  exact (Metric.ball_subset_ball hr).trans Metric.ball_infDist_compl_subset

private lemma infDist_compl_sub_le_hausdorffDist {K₁ K₂ : Set ℂ}
    (hK₁c : IsCompact K₁) (hK₁ne : K₁.Nonempty)
    (hK₂c : IsCompact K₂) (hK₂v : Convex ℝ K₂) (hK₂ne : K₂.Nonempty)
    (z₁ z₂ : ℂ) :
    Metric.infDist z₁ K₁ᶜ - Metric.infDist z₂ K₂ᶜ ≤
      ‖z₁ - z₂‖ + Metric.hausdorffDist K₁ K₂ := by
  have h1 : Metric.infDist z₁ K₁ᶜ - Metric.infDist z₂ K₁ᶜ ≤ ‖z₁ - z₂‖ := by
    have hlip := Metric.infDist_le_infDist_add_dist (x := z₁) (y := z₂) (s := K₁ᶜ)
    rw [dist_eq_norm] at hlip; linarith
  suffices h2 : Metric.infDist z₂ K₁ᶜ - Metric.infDist z₂ K₂ᶜ ≤ Metric.hausdorffDist K₁ K₂ by
    linarith
  set d := Metric.hausdorffDist K₁ K₂
  have hd_nonneg : 0 ≤ d := Metric.hausdorffDist_nonneg
  have hEDist : Metric.hausdorffEDist K₁ K₂ ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hK₁ne hK₂ne hK₁c.isBounded hK₂c.isBounded
  by_contra hlt
  push Not at hlt
  let r : ℝ := Metric.infDist z₂ K₁ᶜ - d
  obtain ⟨w, hw_notK₂, hw_dist⟩ :=
    (Metric.infDist_lt_iff (compl_nonempty_of_isBounded hK₂c.isBounded z₂)).mp
      (show Metric.infDist z₂ K₂ᶜ < r by linarith)
  obtain ⟨f, u, hfw, hfK₂⟩ := geometric_hahn_banach_point_closed hK₂v hK₂c.isClosed hw_notK₂
  have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr fun hf0 ↦ by
    obtain ⟨y, hy⟩ := hK₂ne; have h1 := hfK₂ y hy; simp [hf0] at hfw h1; linarith
  obtain ⟨v, hv_mem, hv_max⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMaxOn
    ⟨1, by simp⟩ f.continuous.continuousOn
  have hv1 : ‖v‖ = 1 := by simpa using hv_mem
  have hfv_nonneg : 0 ≤ f v := by
    have h1 : f (-v) ≤ f v := hv_max (show -v ∈ Metric.sphere (0 : ℂ) 1 by simp [hv1])
    rw [map_neg] at h1; linarith
  have hfv : f v = ‖f‖ := le_antisymm
    (by simpa [hv1] using (le_abs_self (f v)).trans (f.le_opNorm v))
    (f.opNorm_le_bound hfv_nonneg fun x ↦ by
      by_cases hx : x = 0
      · simp [hx]
      · let ux : ℂ := (‖x‖⁻¹ : ℝ) • x
        have hux : ux ∈ Metric.sphere (0 : ℂ) 1 := by
          simp only [ux, Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
        have hle2 : -f ux ≤ f v := by
          have hneg : f (-ux) ≤ f v :=
            hv_max (show -ux ∈ Metric.sphere (0 : ℂ) 1 by simpa using hux)
          rwa [map_neg] at hneg
        have habs : ‖x‖⁻¹ * ‖f x‖ ≤ f v := by
          rw [← Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)), ← norm_mul,
            ← show f ux = ‖x‖⁻¹ * f x from by rw [f.map_smul, smul_eq_mul], Real.norm_eq_abs]
          exact abs_le.mpr ⟨by linarith, hv_max hux⟩
        have hmul := mul_le_mul_of_nonneg_left habs (norm_nonneg x)
        rwa [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_mul, mul_comm] at hmul)
  let ε : ℝ := (r - dist z₂ w) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hw_dist)
  let p : ℂ := w - (d + ε) • v
  have hp_dist : dist z₂ p < Metric.infDist z₂ K₁ᶜ := by
    have hwp : dist w p = d + ε := by
      rw [dist_eq_norm, show w - p = (d + ε) • v by simp [p], norm_smul, hv1, mul_one,
        Real.norm_of_nonneg (by linarith)]
    calc dist z₂ p ≤ dist z₂ w + dist w p := dist_triangle z₂ w p
      _ = dist z₂ w + (d + ε) := by rw [hwp]
      _ < Metric.infDist z₂ K₁ᶜ := by simp only [ε, r]; linarith
  obtain ⟨y, hyK₂, hpy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt
    (Metric.ball_infDist_compl_subset (Metric.mem_ball'.mpr hp_dist))
    (show d < d + ε by linarith) hEDist
  have hf_diff : f y - f p ≤ ‖f‖ * dist p y := by
    calc f y - f p = f (y - p) := (map_sub f y p).symm
      _ ≤ ‖f (y - p)‖ := le_abs_self _
      _ ≤ ‖f‖ * ‖y - p‖ := f.le_opNorm (y - p)
      _ = ‖f‖ * dist p y := by rw [dist_comm, dist_eq_norm]
  have hfp : f p = f w - (d + ε) * ‖f‖ := by simp only [p, map_sub, map_smul, smul_eq_mul, hfv]
  have hfy_gt : f w < f y := hfw.trans (hfK₂ y hyK₂)
  have hlt_mul : ‖f‖ * dist p y < ‖f‖ * (d + ε) := mul_lt_mul_of_pos_left hpy hfnorm_pos
  linarith

/-- 1-Lipschitz stability of `infDist z Kᶜ` in both the base point `z` and the compact convex set
`K ⊆ ℂ` (measured in Hausdorff distance). -/
theorem abs_infDist_compl_sub_le_hausdorffDist {K₁ K₂ : Set ℂ}
    (hK₁c : IsCompact K₁) (hK₁v : Convex ℝ K₁) (hK₁ne : K₁.Nonempty)
    (hK₂c : IsCompact K₂) (hK₂v : Convex ℝ K₂) (hK₂ne : K₂.Nonempty)
    (z₁ z₂ : ℂ) :
    |Metric.infDist z₁ K₁ᶜ - Metric.infDist z₂ K₂ᶜ| ≤
      ‖z₁ - z₂‖ + Metric.hausdorffDist K₁ K₂ := by
  refine abs_sub_le_iff.mpr ⟨infDist_compl_sub_le_hausdorffDist hK₁c hK₁ne hK₂c hK₂v hK₂ne z₁ z₂,
    ?_⟩
  have h := infDist_compl_sub_le_hausdorffDist hK₂c hK₂ne hK₁c hK₁v hK₁ne z₂ z₁
  rwa [norm_sub_rev, Metric.hausdorffDist_comm] at h

end Convex

namespace ContinuousLinearMap

/-- For a continuous family of bounded operators `A : X → H →L[ℂ] H` on an infinite-dimensional
complex Hilbert space and a continuous curve `d : X → ℂ` staying inside the interior of
`essentialNumericalRange (A t)`, the boundary distance
`t ↦ Metric.infDist (d t) (frontier (A t).essentialNumericalRange)` is continuous. -/
theorem continuous_infDist_frontier_essentialNumericalRange
    {X H : Type*} [TopologicalSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hinf : ¬ FiniteDimensional ℂ H)
    {A : X → H →L[ℂ] H} (hA : Continuous A)
    {d : X → ℂ} (hd : Continuous d)
    (hmem : ∀ t : X, d t ∈ interior (A t).essentialNumericalRange) :
    Continuous fun t : X ↦ Metric.infDist (d t) (frontier (A t).essentialNumericalRange) := by
  have heq : (fun t : X ↦ Metric.infDist (d t) (frontier (A t).essentialNumericalRange)) =
      fun t : X ↦ Metric.infDist (d t) (A t).essentialNumericalRangeᶜ :=
    funext fun t ↦ (Convex.infDist_compl_eq_infDist_frontier
      (A t).isCompact_essentialNumericalRange (hmem t)).symm
  rw [heq, continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  filter_upwards [(Metric.continuousAt_iff'.mp hd.continuousAt) (ε / 2) (half_pos hε),
    (Metric.continuousAt_iff'.mp hA.continuousAt) (ε / 2) (half_pos hε)] with t ht1 ht2
  rw [dist_eq_norm] at ht1 ht2
  rw [Real.dist_eq]
  have hlip := Convex.abs_infDist_compl_sub_le_hausdorffDist
    (A t).isCompact_essentialNumericalRange (A t).convex_essentialNumericalRange
    (essentialNumericalRange_nonempty hinf (A t))
    (A t₀).isCompact_essentialNumericalRange (A t₀).convex_essentialNumericalRange
    (essentialNumericalRange_nonempty hinf (A t₀)) (d t) (d t₀)
  have hhaus := hausdorffDist_essentialNumericalRange_le (A t) (A t₀)
  linarith

end ContinuousLinearMap

end ConvexBoundaryDistance

/-! ### Non-Vacuity Witnesses -/

section Witnesses

namespace ContinuousLinearMap

private lemma orthonormal_lp_single_nat :
    Orthonormal ℂ (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  simp only [lp.single_apply, Pi.single_apply]
  split_ifs with h
  · subst h; simp
  · simp

private lemma not_finiteDimensional_l2_nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := fun _ ↦
  Module.Finite.not_linearIndependent_of_infinite _ orthonormal_lp_single_nat.linearIndependent

/-- Positive witness: on `lp (fun _ : ℕ ↦ ℂ) 2`, the essential numerical range of `0` is `{0}`. -/
theorem essentialNumericalRange_zero_l2 :
    (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2).essentialNumericalRange = {0} :=
  essentialNumericalRange_zero not_finiteDimensional_l2_nat

/-- The four-periodic diagonal weights `1, -1, i, -i` on `ℕ`. -/
def quadWeight (n : ℕ) : ℂ :=
  match n % 4 with | 0 => 1 | 1 => -1 | 2 => Complex.I | _ => -Complex.I

lemma quadWeight_def (n : ℕ) :
    quadWeight n = match n % 4 with | 0 => 1 | 1 => -1 | 2 => Complex.I | _ => -Complex.I := rfl

@[simp, grind =] lemma norm_quadWeight (n : ℕ) : ‖quadWeight n‖ = 1 := by
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases h : n % 4 <;> simp [quadWeight, h]

/-- Linear map underlying `quadCycleL2`. -/
noncomputable def quadCycleL2LM : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun f :=
    ⟨fun n ↦ quadWeight n * f n, by
      have hf := (lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
      exact memℓp_gen (hf.congr fun n ↦ by simp)⟩
  map_add' f g := by ext n; exact mul_add (quadWeight n) (f n) (g n)
  map_smul' c f := by ext n; change quadWeight n * (c * f n) = c * (quadWeight n * f n); ring

lemma norm_quadCycleL2LM (f : lp (fun _ : ℕ ↦ ℂ) 2) : ‖quadCycleL2LM f‖ = ‖f‖ := by
  have h2 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
  congr 1; exact tsum_congr fun n ↦ by change ‖quadWeight n * f n‖ ^ _ = _; simp

/-- A bounded diagonal operator on `lp (fun _ : ℕ ↦ ℂ) 2` cycling through `1, -1, i, -i` modulo `4`,
whose essential numerical range contains `0` in its interior. -/
noncomputable def quadCycleL2 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  quadCycleL2LM.mkContinuous 1 fun f ↦ by rw [one_mul, norm_quadCycleL2LM]

lemma quadCycleL2_def :
    quadCycleL2 = quadCycleL2LM.mkContinuous 1 fun f ↦ by rw [one_mul, norm_quadCycleL2LM] := rfl

@[simp, grind =] lemma quadCycleL2_apply_coord (f : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    quadCycleL2 f n = quadWeight n * f n := rfl

private lemma quadCycleL2_mem_essentialNumericalRange (r : ℕ) :
    quadWeight r ∈ quadCycleL2.essentialNumericalRange := by
  let u : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun k ↦ lp.single 2 (4 * k + r) (1 : ℂ)
  refine ⟨u, orthonormal_lp_single_nat.comp (fun k ↦ 4 * k + r)
    fun a b (hab : 4 * a + r = 4 * b + r) ↦ by omega, ?_⟩
  have hval : ∀ k, ⟪u k, quadCycleL2 (u k)⟫_ℂ = quadWeight r := fun k ↦ by
    simp only [u, lp.inner_single_left, quadCycleL2_apply_coord, lp.single_apply_self, mul_one]
    rw [RCLike.inner_apply, map_one, mul_one, quadWeight, quadWeight,
      show (4 * k + r) % 4 = r % 4 by omega]
  simp_rw [hval]; exact tendsto_const_nhds

/-- Positive witness with nonempty interior: `0` lies in the interior of
`quadCycleL2.essentialNumericalRange`. -/
theorem zero_mem_interior_essentialNumericalRange_quadCycleL2 :
    (0 : ℂ) ∈ interior quadCycleL2.essentialNumericalRange := by
  have hconv := convex_essentialNumericalRange quadCycleL2
  have h1 : (1 : ℂ) ∈ quadCycleL2.essentialNumericalRange := by
    simpa [quadWeight] using quadCycleL2_mem_essentialNumericalRange 0
  have hm1 : (-1 : ℂ) ∈ quadCycleL2.essentialNumericalRange := by
    simpa [quadWeight] using quadCycleL2_mem_essentialNumericalRange 1
  have hI : Complex.I ∈ quadCycleL2.essentialNumericalRange := by
    simpa [quadWeight] using quadCycleL2_mem_essentialNumericalRange 2
  have hmI : -Complex.I ∈ quadCycleL2.essentialNumericalRange := by
    simpa [quadWeight] using quadCycleL2_mem_essentialNumericalRange 3
  have hball : Metric.ball (0 : ℂ) (1 / 2) ⊆ quadCycleL2.essentialNumericalRange := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hre : |z.re| < 1 / 2 := (Complex.abs_re_le_norm z).trans_lt hz
    have him : |z.im| < 1 / 2 := (Complex.abs_im_le_norm z).trans_lt hz
    have hpt1 : (2 * z.re : ℂ) ∈ quadCycleL2.essentialNumericalRange := by
      convert hconv h1 hm1 (show 0 ≤ (1 + 2 * z.re) / 2 by linarith [(abs_lt.mp hre).1])
        (show 0 ≤ (1 - 2 * z.re) / 2 by linarith [(abs_lt.mp hre).2]) (by ring) using 1
      simp only [Complex.real_smul]; push_cast; ring
    have hpt2 : ((2 * z.im : ℝ) : ℂ) * Complex.I ∈ quadCycleL2.essentialNumericalRange := by
      convert hconv hI hmI (show 0 ≤ (1 + 2 * z.im) / 2 by linarith [(abs_lt.mp him).1])
        (show 0 ≤ (1 - 2 * z.im) / 2 by linarith [(abs_lt.mp him).2]) (by ring) using 1
      simp only [Complex.real_smul]; push_cast; ring
    convert hconv hpt1 hpt2 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1
    apply Complex.ext <;> simp [Complex.real_smul]
  exact mem_interior.mpr ⟨Metric.ball 0 (1 / 2), hball, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩

/-- Negative finite-dimensional witness: on `EuclideanSpace ℂ (Fin 2)`, the essential numerical
range of the identity operator is empty. -/
theorem essentialNumericalRange_one_finTwo :
    (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).essentialNumericalRange = ∅ :=
  essentialNumericalRange_eq_empty_of_finiteDimensional 1

end ContinuousLinearMap

end Witnesses

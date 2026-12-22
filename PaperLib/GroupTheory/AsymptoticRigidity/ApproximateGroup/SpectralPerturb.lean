module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Spectral Gap Perturbation and Near-Homomorphism Squaring Bounds

standard Lean axioms Hilbert-space operator perturbation lemmas for compact positive
self-adjoint operators
on a real Hilbert space, tailored for Yamabe's small-subgroup generation theorem:

1. **Finite-dimensional top spectral subspace**: for a compact symmetric nonnegative operator
   `T : E →L[ℝ] E` and threshold `lam > 0`, the set of eigenvalues `≥ lam` is finite, so the
   top spectral subspace `topSpectralSubspace T lam` is finite-dimensional and admits an
   orthogonal projection `topSpectralProj T lam`.
2. **Spectral stability and Davis–Kahan `sin Θ` bound**: if `A, B` are compact symmetric
   nonnegative operators with a spectral gap `(lam - γ, lam + γ)` (`γ > 0`) and equal top
   spectral rank `d`, then `‖topSpectralProj A lam - topSpectralProj B lam‖ ≤ (√d / γ) * ‖A - B‖`.
3. **Subgroup squaring and product telescoping**: for an orthogonal projection `P` and unitary
   operators `U_h` (`h ∈ H`) commuting with `P` up to `δ`, the subgroup squaring identity upgrades
   `‖P U_h P - P‖ ≤ 1 / 4` to `‖P U_h P - P‖ ≤ (4 / 3) * δ ^ 2`, and telescoping along a list
   of length `m` yields `‖P (U_1 ⋯ U_m) P - P‖ ≤ (C * m + m ^ 2) * δ ^ 2`.
-/

@[expose] public section

open Filter Set Topology Module End
open scoped RealInnerProductSpace

namespace Group
namespace SpectralPerturb

section CompactSelfAdjoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Eigenvalues of a compact symmetric operator above a positive threshold `lam > 0` form a finite
set. -/
theorem finite_eigenvalues_ge {T : E →L[ℝ] E} (hTc : IsCompactOperator T)
    (hTs : T.toLinearMap.IsSymmetric) {lam : ℝ} (hlam : 0 < lam) :
    {μ : ℝ | lam ≤ μ ∧ HasEigenvalue T.toLinearMap μ}.Finite := by
  by_contra hinf
  have : Infinite {μ : ℝ | lam ≤ μ ∧ HasEigenvalue T.toLinearMap μ} :=
    Set.infinite_coe_iff.mpr hinf
  let f := Infinite.natEmbedding {μ : ℝ | lam ≤ μ ∧ HasEigenvalue T.toLinearMap μ}
  have hf_inj : Function.Injective f := f.injective
  have hv_ex : ∀ n : ℕ, ∃ v : E, v ∈ eigenspace T.toLinearMap (f n).val ∧ ‖v‖ = 1 := fun n ↦ by
    obtain ⟨w, hw_mem, hw_ne⟩ := (f n).property.2.exists_hasEigenvector
    refine ⟨‖w‖⁻¹ • w, Submodule.smul_mem _ _ hw_mem, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw_ne),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  choose v hv_mem hv_norm using hv_ex
  have hv_apply : ∀ n, T (v n) = (f n).val • v n := fun n ↦
    mem_eigenspace_iff.mp (hv_mem n)
  have horth : ∀ m n, m ≠ n → ⟪v m, v n⟫ = 0 := fun m n hmn ↦ by
    have hne : (f m).val ≠ (f n).val := fun h ↦ hmn (hf_inj (Subtype.ext h))
    exact hTs.orthogonalFamily_eigenspaces hne ⟨v m, hv_mem m⟩ ⟨v n, hv_mem n⟩
  have hdist : ∀ m n, m ≠ n → lam ≤ ‖T (v m) - T (v n)‖ := fun m n hmn ↦ by
    have hsq : ‖T (v m) - T (v n)‖ ^ 2 = (f m).val ^ 2 + (f n).val ^ 2 := by
      rw [hv_apply m, hv_apply n, norm_sub_sq_real, norm_smul, norm_smul, hv_norm m, hv_norm n,
        mul_one, mul_one, inner_smul_left, inner_smul_right, horth m n hmn]
      simp [Real.norm_eq_abs]
    have h1 : lam ^ 2 ≤ (f m).val ^ 2 := by nlinarith [(f m).property.1, hlam]
    have h2 : 0 ≤ (f n).val ^ 2 := sq_nonneg _
    have hle : lam ^ 2 ≤ ‖T (v m) - T (v n)‖ ^ 2 := by linarith
    nlinarith [norm_nonneg (T (v m) - T (v n)), hlam]
  have hK : IsCompact (closure (T '' Metric.closedBall (0 : E) 1)) :=
    hTc.isCompact_closure_image_closedBall 1
  have hmem : ∀ n, T (v n) ∈ closure (T '' Metric.closedBall (0 : E) 1) := fun n ↦
    subset_closure ⟨v n, by simp [Metric.mem_closedBall, hv_norm n], rfl⟩
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ := hK.tendsto_subseq hmem
  have hCauchy : CauchySeq (fun n ↦ T (v (φ n))) := hφ_lim.cauchySeq
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hCauchy lam hlam
  have hlt : dist (T (v (φ N))) (T (v (φ (N + 1)))) < lam :=
    hN N le_rfl (N + 1) (Nat.le_succ N)
  have hne : φ N ≠ φ (N + 1) := ne_of_lt (hφ_mono (Nat.lt_succ_self N))
  rw [dist_eq_norm] at hlt
  linarith [hdist (φ N) (φ (N + 1)) hne]

/-- The set of eigenvalues `≥ lam` of a compact symmetric operator (`lam > 0`). -/
def topEigenvalues (T : E →L[ℝ] E) (lam : ℝ) : Set ℝ :=
  {μ : ℝ | lam ≤ μ ∧ HasEigenvalue T.toLinearMap μ}

/-- The top spectral subspace `⨆ μ ∈ topEigenvalues T lam, eigenspace T μ`. -/
def topSpectralSubspace (T : E →L[ℝ] E) (lam : ℝ) : Submodule ℝ E :=
  ⨆ μ ∈ topEigenvalues T lam, eigenspace T.toLinearMap μ

omit [CompleteSpace E] in
/-- A finite supremum of finite-dimensional submodules is finite-dimensional. -/
theorem finiteDimensional_biSup_finset {ι : Type*} (F : Finset ι) (S : ι → Submodule ℝ E)
    (hS : ∀ i ∈ F, FiniteDimensional ℝ (S i)) :
    FiniteDimensional ℝ (⨆ i ∈ F, S i : Submodule ℝ E) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), S i : Submodule ℝ E) = ⊥ := by simp
    rw [hbot]
    infer_instance
  | @insert a F ha ih =>
    rw [Finset.iSup_insert]
    have h1 : FiniteDimensional ℝ (S a) := hS a (Finset.mem_insert_self a F)
    have h2 : FiniteDimensional ℝ (⨆ i ∈ F, S i : Submodule ℝ E) :=
      ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi)
    exact Submodule.finiteDimensional_sup (S a) (⨆ i ∈ F, S i)

/-- `topSpectralSubspace T lam` is finite-dimensional for `lam > 0`. -/
theorem finiteDimensional_topSpectralSubspace {T : E →L[ℝ] E} (hTc : IsCompactOperator T)
    (hTs : T.toLinearMap.IsSymmetric) {lam : ℝ} (hlam : 0 < lam) :
    FiniteDimensional ℝ (topSpectralSubspace T lam) := by
  classical
  have hfin := finite_eigenvalues_ge hTc hTs hlam
  let F : Finset ℝ := hfin.toFinset
  have hEq : topSpectralSubspace T lam = ⨆ μ ∈ F, eigenspace T.toLinearMap μ := by
    simp only [topSpectralSubspace, F, topEigenvalues, Set.Finite.mem_toFinset]
  rw [hEq]
  refine finiteDimensional_biSup_finset F (fun μ ↦ eigenspace T.toLinearMap μ) fun μ hμ ↦ ?_
  have hμ_ge : lam ≤ μ := (hfin.mem_toFinset.mp hμ).1
  exact ContinuousLinearMap.finite_dimensional_eigenspace hTc μ
    (ne_of_gt (lt_of_lt_of_le hlam hμ_ge))

/-- Orthogonal projection onto `topSpectralSubspace T lam`. -/
noncomputable def topSpectralProj (T : E →L[ℝ] E) (lam : ℝ)
    [(topSpectralSubspace T lam).HasOrthogonalProjection] : E →L[ℝ] E :=
  (topSpectralSubspace T lam).starProjection

omit [CompleteSpace E] in
/-- Every `eigenspace T μ` with `lam ≤ μ` is contained in `topSpectralSubspace T lam`. -/
theorem eigenspace_le_topSpectralSubspace {T : E →L[ℝ] E} {lam μ : ℝ} (hμ : lam ≤ μ) :
    eigenspace T.toLinearMap μ ≤ topSpectralSubspace T lam := by
  by_cases hev : HasEigenvalue T.toLinearMap μ
  · exact le_biSup (fun ν ↦ eigenspace T.toLinearMap ν) ⟨hμ, hev⟩
  · have hbot : eigenspace T.toLinearMap μ = ⊥ := by
      rwa [hasEigenvalue_iff, not_ne_iff] at hev
    rw [hbot]; exact bot_le

omit [CompleteSpace E] in
/-- `topSpectralSubspace T lam` is `T`-invariant. -/
theorem topSpectralSubspace_invariant {T : E →L[ℝ] E} (lam : ℝ) :
    ∀ x ∈ topSpectralSubspace T lam, T x ∈ topSpectralSubspace T lam := by
  have hle : Submodule.map T.toLinearMap (topSpectralSubspace T lam) ≤
      topSpectralSubspace T lam := by
    rw [topSpectralSubspace, Submodule.map_iSup]
    refine iSup_le fun μ ↦ ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hμ ↦ le_trans ?_ (le_biSup (fun ν ↦ eigenspace T.toLinearMap ν) hμ)
    rintro _ ⟨x, hx, rfl⟩
    have hTx : T x = μ • x := mem_eigenspace_iff.mp hx
    change T x ∈ eigenspace T.toLinearMap μ
    rw [hTx]
    exact Submodule.smul_mem _ _ hx
  intro x hx
  exact hle ⟨x, hx, rfl⟩

omit [CompleteSpace E] in
/-- The orthogonal complement of a `T`-invariant subspace is `T`-invariant when `T` is symmetric. -/
theorem orthogonal_invariant_of_symmetric {T : E →L[ℝ] E} (hTs : T.toLinearMap.IsSymmetric)
    {V : Submodule ℝ E} (hV : ∀ x ∈ V, T x ∈ V) : ∀ x ∈ Vᗮ, T x ∈ Vᗮ := by
  intro x hx y hy
  rw [Submodule.mem_orthogonal] at hx
  have hsym : ⟪T y, x⟫ = ⟪y, T x⟫ := hTs y x
  rw [← hsym]
  exact hx (T y) (hV y hy)

omit [CompleteSpace E] in
/-- A symmetric operator commutes with the orthogonal projection onto any invariant subspace. -/
theorem comp_starProjection_eq_of_invariant {T : E →L[ℝ] E} (hTs : T.toLinearMap.IsSymmetric)
    {V : Submodule ℝ E} [V.HasOrthogonalProjection] (hV : ∀ x ∈ V, T x ∈ V) :
    T.comp V.starProjection = V.starProjection.comp T := by
  ext x
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : V.starProjection (T (V.starProjection x)) = T (V.starProjection x) :=
    V.starProjection_eq_self_iff.mpr (hV _ (V.starProjection_apply_mem x))
  have h2 : V.starProjection (T (x - V.starProjection x)) = 0 := by
    refine V.starProjection_apply_eq_zero_iff.mpr ?_
    exact orthogonal_invariant_of_symmetric hTs hV _ (V.sub_starProjection_mem_orthogonal x)
  have hsplit : T x = T (V.starProjection x) + T (x - V.starProjection x) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, map_add, h1, h2, add_zero]

omit [CompleteSpace E] in
/-- On any finite sum `⨆ μ ∈ F, eigenspace T μ` with `a ≤ μ ≤ b`, the quadratic form `⟪x, T x⟫`
lies between `a * ‖x‖^2` and `b * ‖x‖^2`, and if `∀ μ ∈ F, γ ≤ |μ - c|`, then
`γ ^ 2 * ‖x‖ ^ 2 ≤ ‖T x - c • x‖ ^ 2`. -/
theorem finset_iSup_eigenspaces_bounds {T : E →L[ℝ] E} (hTs : T.toLinearMap.IsSymmetric)
    (F : Finset ℝ) {x : E} (hx : x ∈ (⨆ μ ∈ F, eigenspace T.toLinearMap μ : Submodule ℝ E)) :
    (∀ a : ℝ, (∀ μ ∈ F, a ≤ μ) → a * ‖x‖ ^ 2 ≤ ⟪x, T x⟫) ∧
    (∀ b : ℝ, (∀ μ ∈ F, μ ≤ b) → ⟪x, T x⟫ ≤ b * ‖x‖ ^ 2) ∧
    (∀ c γ : ℝ, 0 ≤ γ → (∀ μ ∈ F, γ ≤ |μ - c|) → γ ^ 2 * ‖x‖ ^ 2 ≤ ‖T x - c • x‖ ^ 2) := by
  classical
  induction F using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    subst hx
    refine ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  | @insert μ₀ F hμ₀ ih =>
    rw [Finset.iSup_insert] at hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    have horth_le : (⨆ μ ∈ F, eigenspace T.toLinearMap μ : Submodule ℝ E) ≤
        (eigenspace T.toLinearMap μ₀)ᗮ := by
      refine iSup₂_le fun μ hμ w hw z hz ↦ ?_
      have hne : μ₀ ≠ μ := fun h ↦ hμ₀ (h ▸ hμ)
      exact hTs.orthogonalFamily_eigenspaces hne ⟨z, hz⟩ ⟨w, hw⟩
    have horth_uv : ⟪u, v⟫ = 0 := horth_le hv u hu
    have hTu : T u = μ₀ • u := mem_eigenspace_iff.mp hu
    have hTv_mem : T v ∈ (⨆ μ ∈ F, eigenspace T.toLinearMap μ : Submodule ℝ E) := by
      have hle : Submodule.map T.toLinearMap (⨆ μ ∈ F, eigenspace T.toLinearMap μ) ≤
          ⨆ μ ∈ F, eigenspace T.toLinearMap μ := by
        rw [Submodule.map_iSup]
        refine iSup_le fun μ ↦ ?_
        rw [Submodule.map_iSup]
        refine iSup_le fun hμ ↦ le_trans ?_ (le_biSup (fun ν ↦ eigenspace T.toLinearMap ν) hμ)
        rintro _ ⟨z, hz, rfl⟩
        have hTz : T z = μ • z := mem_eigenspace_iff.mp hz
        change T z ∈ eigenspace T.toLinearMap μ
        rw [hTz]
        exact Submodule.smul_mem _ _ hz
      exact hle ⟨v, hv, rfl⟩
    have horth_uTv : ⟪u, T v⟫ = 0 := horth_le hTv_mem u hu
    have horth_vTu : ⟪v, T u⟫ = 0 := by
      rw [hTu, inner_smul_right, real_inner_comm, horth_uv, mul_zero]
    have hnorm_add : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, horth_uv]; ring
    have hquad_add : ⟪u + v, T (u + v)⟫ = μ₀ * ‖u‖ ^ 2 + ⟪v, T v⟫ := by
      rw [map_add, inner_add_left, inner_add_right, inner_add_right, horth_uTv, horth_vTu,
        hTu, inner_smul_right, real_inner_self_eq_norm_sq]
      ring
    rcases ih hv with ⟨ih_a, ih_b, ih_c⟩
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_, fun c γ hγ hc ↦ ?_⟩
    · rw [hnorm_add, hquad_add, mul_add]
      have h1 : a * ‖u‖ ^ 2 ≤ μ₀ * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (ha μ₀ (Finset.mem_insert_self _ _)) (sq_nonneg _)
      have h2 := ih_a a fun μ hμ ↦ ha μ (Finset.mem_insert_of_mem hμ)
      linarith
    · rw [hnorm_add, hquad_add, mul_add]
      have h1 : μ₀ * ‖u‖ ^ 2 ≤ b * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hb μ₀ (Finset.mem_insert_self _ _)) (sq_nonneg _)
      have h2 := ih_b b fun μ hμ ↦ hb μ (Finset.mem_insert_of_mem hμ)
      linarith
    · have hsub_eq : T (u + v) - c • (u + v) = (μ₀ - c) • u + (T v - c • v) := by
        rw [map_add, hTu, smul_add, sub_smul]; abel
      have horth_sub : ⟪(μ₀ - c) • u, T v - c • v⟫ = 0 := by
        rw [inner_smul_left, inner_sub_right, horth_uTv, inner_smul_right, horth_uv]
        simp
      have hnorm_sub : ‖T (u + v) - c • (u + v)‖ ^ 2 =
          (μ₀ - c) ^ 2 * ‖u‖ ^ 2 + ‖T v - c • v‖ ^ 2 := by
        rw [hsub_eq, norm_add_sq_real, horth_sub, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs]
        ring
      rw [hnorm_add, hnorm_sub, mul_add]
      have h1 : γ ^ 2 ≤ (μ₀ - c) ^ 2 := by
        have h := hc μ₀ (Finset.mem_insert_self _ _)
        nlinarith [sq_abs (μ₀ - c), abs_nonneg (μ₀ - c)]
      have h2 := ih_c c γ hγ fun μ hμ ↦ hc μ (Finset.mem_insert_of_mem hμ)
      nlinarith [sq_nonneg ‖u‖]

omit [CompleteSpace E] in
/-- Lower quadratic-form bound on `topSpectralSubspace T lam`. -/
theorem topSpectralSubspace_quad_ge {T : E →L[ℝ] E} (hTc : IsCompactOperator T)
    (hTs : T.toLinearMap.IsSymmetric) {lam a : ℝ} (hlam : 0 < lam)
    (ha : ∀ μ ∈ topEigenvalues T lam, a ≤ μ) {x : E} (hx : x ∈ topSpectralSubspace T lam) :
    a * ‖x‖ ^ 2 ≤ ⟪x, T x⟫ := by
  classical
  have hfin := finite_eigenvalues_ge hTc hTs hlam
  let F : Finset ℝ := hfin.toFinset
  have hx' : x ∈ (⨆ μ ∈ F, eigenspace T.toLinearMap μ : Submodule ℝ E) := by
    simpa only [topSpectralSubspace, F, topEigenvalues, Set.Finite.mem_toFinset] using hx
  exact (finset_iSup_eigenspaces_bounds hTs F hx').1 a fun μ hμ ↦ ha μ (hfin.mem_toFinset.mp hμ)

omit [CompleteSpace E] in
/-- Lower resolvent bound on `topSpectralSubspace T lam`. -/
theorem topSpectralSubspace_sub_smul_ge {T : E →L[ℝ] E} (hTc : IsCompactOperator T)
    (hTs : T.toLinearMap.IsSymmetric) {lam c γ : ℝ} (hlam : 0 < lam) (hγ : 0 ≤ γ)
    (hc : ∀ μ ∈ topEigenvalues T lam, γ ≤ |μ - c|) {x : E} (hx : x ∈ topSpectralSubspace T lam) :
    γ ^ 2 * ‖x‖ ^ 2 ≤ ‖T x - c • x‖ ^ 2 := by
  classical
  have hfin := finite_eigenvalues_ge hTc hTs hlam
  let F : Finset ℝ := hfin.toFinset
  have hx' : x ∈ (⨆ μ ∈ F, eigenspace T.toLinearMap μ : Submodule ℝ E) := by
    simpa only [topSpectralSubspace, F, topEigenvalues, Set.Finite.mem_toFinset] using hx
  exact (finset_iSup_eigenspaces_bounds hTs F hx').2.2 c γ hγ fun μ hμ ↦
    hc μ (hfin.mem_toFinset.mp hμ)

/-- Upper quadratic-form bound and lower resolvent bound on `(topSpectralSubspace T lam)ᗮ`. -/
theorem topSpectralSubspace_orth_bounds {T : E →L[ℝ] E} (hTc : IsCompactOperator T)
    (hTs : T.toLinearMap.IsSymmetric) (hTnn : ∀ x, 0 ≤ ⟪x, T x⟫) {lam : ℝ} (_hlam : 0 < lam)
    {x : E} (hx : x ∈ (topSpectralSubspace T lam)ᗮ) :
    (∀ b : ℝ, 0 ≤ b → (∀ μ : ℝ, HasEigenvalue T.toLinearMap μ → μ < lam → μ ≤ b) →
      ⟪x, T x⟫ ≤ b * ‖x‖ ^ 2) ∧
    (∀ c γ : ℝ, 0 ≤ γ →
      (∀ μ : ℝ, 0 ≤ μ → μ < lam → (μ = 0 ∨ HasEigenvalue T.toLinearMap μ) → γ ≤ |μ - c|) →
      γ ^ 2 * ‖x‖ ^ 2 ≤ ‖T x - c • x‖ ^ 2) := by
  classical
  have hinv := orthogonal_invariant_of_symmetric hTs (topSpectralSubspace_invariant lam)
  let Vp := (topSpectralSubspace T lam)ᗮ
  let S : Vp →L[ℝ] Vp := T.restrict hinv
  have hSc : IsCompactOperator S := hTc.restrict' hinv
  have hSs : S.toLinearMap.IsSymmetric := hTs.restrict_invariant hinv
  have hS_span_dense : (⨆ μ : ℝ, eigenspace S.toLinearMap μ).topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal (⨆ μ : ℝ, eigenspace S.toLinearMap μ).topologicalClosure,
      Submodule.orthogonal_closure,
      ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hSc hSs,
      Submodule.bot_orthogonal_eq_top]
  have hS_eig : ∀ μ : ℝ, HasEigenvalue S.toLinearMap μ → 0 ≤ μ ∧ μ < lam ∧
      HasEigenvalue T.toLinearMap μ := fun μ hμ ↦ by
    obtain ⟨w, hw_mem, hw_ne⟩ := hμ.exists_hasEigenvector
    have hTw : T (w : E) = μ • (w : E) := congrArg Subtype.val (mem_eigenspace_iff.mp hw_mem)
    have hTev : HasEigenvalue T.toLinearMap μ :=
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hTw, Subtype.coe_ne_coe.mpr hw_ne⟩
    have hnn : 0 ≤ μ := by
      have h1 : 0 ≤ ⟪(w : E), T (w : E)⟫ := hTnn w
      rw [hTw, inner_smul_right, real_inner_self_eq_norm_sq] at h1
      have hpos : 0 < ‖(w : E)‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hw_ne))
      exact (mul_nonneg_iff_of_pos_right hpos).mp h1
    have hlt : μ < lam := by
      by_contra hge
      push Not at hge
      have hmemV : (w : E) ∈ topSpectralSubspace T lam :=
        eigenspace_le_topSpectralSubspace hge (mem_eigenspace_iff.mpr hTw)
      have hzero : ⟪(w : E), (w : E)⟫ = 0 := w.property (w : E) hmemV
      exact hw_ne (Subtype.ext (inner_self_eq_zero.mp hzero))
    exact ⟨hnn, hlt, hTev⟩
  have hmem_cl : (⟨x, hx⟩ : Vp) ∈
      closure ((⨆ μ : ℝ, eigenspace S.toLinearMap μ : Submodule ℝ Vp) : Set Vp) := by
    change (⟨x, hx⟩ : Vp) ∈ (⨆ μ : ℝ, eigenspace S.toLinearMap μ).topologicalClosure
    rw [hS_span_dense]; trivial
  have happrox : ∀ ε > 0, ∃ (F : Finset ℝ) (y : Vp),
      (∀ μ ∈ F, HasEigenvalue S.toLinearMap μ) ∧
      y ∈ (⨆ μ ∈ F, eigenspace S.toLinearMap μ : Submodule ℝ Vp) ∧
      dist (⟨x, hx⟩ : Vp) y < ε := fun ε hε ↦ by
    obtain ⟨y, hy_mem, hy_dist⟩ := Metric.mem_closure_iff.mp hmem_cl ε hε
    have hfin_sup : ∃ F : Finset ℝ,
        (∀ μ ∈ F, HasEigenvalue S.toLinearMap μ) ∧
        y ∈ (⨆ μ ∈ F, eigenspace S.toLinearMap μ : Submodule ℝ Vp) := by
      have hy_sub : y ∈ (⨆ μ, eigenspace S.toLinearMap μ : Submodule ℝ Vp) := hy_mem
      rw [Submodule.mem_iSup_iff_exists_finset] at hy_sub
      obtain ⟨F₀, hyF₀⟩ := hy_sub
      let F := F₀.filter fun μ ↦ HasEigenvalue S.toLinearMap μ
      refine ⟨F, fun μ hμ ↦ (Finset.mem_filter.mp hμ).2, ?_⟩
      have hle : (⨆ μ ∈ F₀, eigenspace S.toLinearMap μ : Submodule ℝ Vp) ≤
          ⨆ μ ∈ F, eigenspace S.toLinearMap μ := by
        refine iSup₂_le fun μ hμ ↦ ?_
        by_cases hev : HasEigenvalue S.toLinearMap μ
        · exact le_biSup (fun ν ↦ eigenspace S.toLinearMap ν) (Finset.mem_filter.mpr ⟨hμ, hev⟩)
        · have hbot : eigenspace S.toLinearMap μ = ⊥ := by
            rwa [hasEigenvalue_iff, not_ne_iff] at hev
          rw [hbot]; exact bot_le
      exact hle hyF₀
    obtain ⟨F, hF, hyF⟩ := hfin_sup
    exact ⟨F, y, hF, hyF, hy_dist⟩
  constructor
  · intro b hb hbd
    by_contra hlt
    push Not at hlt
    let f : Vp → ℝ := fun z ↦ b * ‖z‖ ^ 2 - ⟪z, S z⟫
    have hf_cont : Continuous f := by
      have h1 : Continuous (fun z : Vp ↦ b * ‖z‖ ^ 2) :=
        continuous_const.mul (continuous_norm.pow 2)
      have h2 : Continuous (fun z : Vp ↦ ⟪z, S z⟫) := continuous_id.inner S.continuous
      exact h1.sub h2
    have hfx_eq : f ⟨x, hx⟩ = b * ‖x‖ ^ 2 - ⟪x, T x⟫ := rfl
    have hf_neg : f ⟨x, hx⟩ < 0 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (⟨x, hx⟩ : Vp))) (-f ⟨x, hx⟩)
        (by linarith)
    obtain ⟨F, y, hF, hyF, hy_close⟩ := happrox δ hδ_pos
    have hfy_ge : 0 ≤ f y := by
      have hle : ⟪y, S y⟫ ≤ b * ‖y‖ ^ 2 :=
        (finset_iSup_eigenspaces_bounds hSs F hyF).2.1 b fun μ hμ ↦ by
          obtain ⟨-, hlt_lam, hTev⟩ := hS_eig μ (hF μ hμ)
          exact hbd μ hTev hlt_lam
      exact sub_nonneg.mpr hle
    have hdist_fy : |f y - f ⟨x, hx⟩| < -f ⟨x, hx⟩ := by
      have := hδ (by rwa [dist_comm])
      rwa [Real.dist_eq] at this
    linarith [(abs_lt.mp hdist_fy).2]
  · intro c γ hγ hbd
    by_contra hlt
    push Not at hlt
    let g : Vp → Vp := fun z ↦ S z - c • z
    have hg_cont : Continuous g := S.continuous.sub (continuous_id.const_smul c)
    let f : Vp → ℝ := fun z ↦ ‖g z‖ ^ 2 - γ ^ 2 * ‖z‖ ^ 2
    have hf_cont : Continuous f :=
      (hg_cont.norm.pow 2).sub (continuous_const.mul (continuous_norm.pow 2))
    have hfx_eq : f ⟨x, hx⟩ = ‖T x - c • x‖ ^ 2 - γ ^ 2 * ‖x‖ ^ 2 := rfl
    have hf_neg : f ⟨x, hx⟩ < 0 := by linarith
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (⟨x, hx⟩ : Vp))) (-f ⟨x, hx⟩)
        (by linarith)
    obtain ⟨F, y, hF, hyF, hy_close⟩ := happrox δ hδ_pos
    have hfy_ge : 0 ≤ f y := by
      have hle : γ ^ 2 * ‖y‖ ^ 2 ≤ ‖S y - c • y‖ ^ 2 :=
        (finset_iSup_eigenspaces_bounds hSs F hyF).2.2 c γ hγ fun μ hμ ↦ by
          obtain ⟨hnn, hlt_lam, hTev⟩ := hS_eig μ (hF μ hμ)
          exact hbd μ hnn hlt_lam (Or.inr hTev)
      exact sub_nonneg.mpr hle
    have hdist_fy : |f y - f ⟨x, hx⟩| < -f ⟨x, hx⟩ := by
      have := hδ (by rwa [dist_comm])
      rwa [Real.dist_eq] at this
    linarith [(abs_lt.mp hdist_fy).2]

omit [CompleteSpace E] in
/-- Existence of a spectral gap `(lam - 2*γ, lam + 2*γ)` below any positive eigenvalue `μ₀ > 0`
of a compact symmetric operator `T`. -/
theorem exists_spectral_gap_below {T : E →L[ℝ] E} (hTc : IsCompactOperator T)
    (hTs : T.toLinearMap.IsSymmetric) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    ∃ (lam γ : ℝ), 0 < γ ∧ 0 < lam - 2 * γ ∧ lam + 2 * γ < μ₀ ∧
      ∀ μ : ℝ, HasEigenvalue T.toLinearMap μ → |μ - lam| ≥ 2 * γ := by
  classical
  have hfin := finite_eigenvalues_ge hTc hTs (by linarith : (0 : ℝ) < μ₀ / 2)
  let F : Finset ℝ := hfin.toFinset
  have hex : ∃ lam ∈ Set.Ioo (μ₀ / 2) μ₀, lam ∉ (F : Set ℝ) := by
    have hinf : (Set.Ioo (μ₀ / 2) μ₀).Infinite := Set.Ioo_infinite (by linarith)
    exact (hinf.sdiff F.finite_toSet).nonempty
  obtain ⟨lam, ⟨hlam_lo, hlam_hi⟩, hlam_notF⟩ := hex
  let S_pts : Finset ℝ := insert (μ₀ / 2) (insert μ₀ F)
  have hne : (S_pts.image fun μ ↦ |μ - lam|).Nonempty :=
    ⟨|μ₀ - lam|, Finset.mem_image.mpr
      ⟨μ₀, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl⟩⟩
  let d : ℝ := (S_pts.image fun μ ↦ |μ - lam|).min' hne
  have hd_pos : 0 < d := by
    obtain ⟨μ, hμ, hEq⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne)
    change 0 < (S_pts.image fun μ ↦ |μ - lam|).min' hne
    rw [← hEq]
    refine abs_pos.mpr (sub_ne_zero.mpr ?_)
    intro h
    subst h
    rcases Finset.mem_insert.mp hμ with h1 | h1
    · linarith
    · rcases Finset.mem_insert.mp h1 with h2 | h2
      · linarith
      · exact hlam_notF h2
  have hd_le : ∀ μ ∈ S_pts, d ≤ |μ - lam| := fun μ hμ ↦
    Finset.min'_le _ _ (Finset.mem_image.mpr ⟨μ, hμ, rfl⟩)
  refine ⟨lam, d / 4, by linarith, ?_, ?_, ?_⟩
  · have h1 := hd_le (μ₀ / 2) (Finset.mem_insert_self _ _)
    rw [abs_of_neg (by linarith)] at h1
    linarith
  · have h1 := hd_le μ₀ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [abs_of_pos (by linarith)] at h1
    linarith
  · intro μ hμ
    by_cases hge : μ₀ / 2 ≤ μ
    · have hmem : μ ∈ F := hfin.mem_toFinset.mpr ⟨hge, hμ⟩
      have h1 := hd_le μ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem))
      linarith
    · push Not at hge
      have h1 := hd_le (μ₀ / 2) (Finset.mem_insert_self _ _)
      rw [abs_of_neg (by linarith)] at h1
      rw [abs_of_neg (by linarith)]
      linarith

/-- Spectral gap persistence under operator-norm perturbation. -/
theorem spectral_gap_of_norm_sub_lt {T T_lim : E →L[ℝ] E} (hTc : IsCompactOperator T_lim)
    (hTs : T_lim.toLinearMap.IsSymmetric) (hTnn : ∀ x, 0 ≤ ⟪x, T_lim x⟫)
    {lam γ : ℝ} (hγ : 0 < γ) (hlam_lo : 0 < lam - 2 * γ)
    (hgap : ∀ μ : ℝ, HasEigenvalue T_lim.toLinearMap μ → 2 * γ ≤ |μ - lam|)
    (hclose : ‖T - T_lim‖ < γ) :
    ∀ μ : ℝ, HasEigenvalue T.toLinearMap μ → γ ≤ |μ - lam| := by
  intro μ hμ
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
  have hTv : T v = μ • v := mem_eigenspace_iff.mp hv_mem
  have hlam : 0 < lam := by linarith
  have : FiniteDimensional ℝ (topSpectralSubspace T_lim lam) :=
    finiteDimensional_topSpectralSubspace hTc hTs hlam
  let V := topSpectralSubspace T_lim lam
  let v₁ : E := V.starProjection v
  let v₂ : E := v - v₁
  have hv₁ : v₁ ∈ V := V.starProjection_apply_mem v
  have hv₂ : v₂ ∈ Vᗮ := V.sub_starProjection_mem_orthogonal v
  have hv_eq : v = v₁ + v₂ := (add_sub_cancel v₁ v).symm
  have horth_v : ⟪v₁, v₂⟫ = 0 := hv₂ v₁ hv₁
  have hv_sq : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    rw [hv_eq, norm_add_sq_real, horth_v]; ring
  have h1 : γ ^ 2 * ‖v₁‖ ^ 2 ≤ ‖T_lim v₁ - μ • v₁‖ ^ 2 := by
    refine topSpectralSubspace_sub_smul_ge hTc hTs hlam (le_of_lt hγ) (fun ν hν ↦ ?_) hv₁
    have h2γ := hgap ν hν.2
    have htri := abs_sub_abs_le_abs_sub (ν - lam) (μ - lam)
    have hsub : (ν - lam) - (μ - lam) = ν - μ := by ring
    rw [hsub] at htri
    linarith
  have h2 : γ ^ 2 * ‖v₂‖ ^ 2 ≤ ‖T_lim v₂ - μ • v₂‖ ^ 2 := by
    refine (topSpectralSubspace_orth_bounds hTc hTs hTnn hlam hv₂).2 μ γ (le_of_lt hγ) ?_
    intro ν hν_nn hν_lt hν_case
    rcases hν_case with rfl | hν_ev
    · rw [zero_sub, abs_neg, abs_of_pos (by linarith [(abs_lt.mp hlt).1])]
      linarith [(abs_lt.mp hlt).1]
    · have h2γ := hgap ν hν_ev
      have htri := abs_sub_abs_le_abs_sub (ν - lam) (μ - lam)
      have hsub : (ν - lam) - (μ - lam) = ν - μ := by ring
      rw [hsub] at htri
      linarith
  have hinvV := topSpectralSubspace_invariant (T := T_lim) lam
  have hinvVp := orthogonal_invariant_of_symmetric hTs hinvV
  have hmem1 : T_lim v₁ - μ • v₁ ∈ V := V.sub_mem (hinvV v₁ hv₁) (V.smul_mem μ hv₁)
  have hmem2 : T_lim v₂ - μ • v₂ ∈ Vᗮ := Vᗮ.sub_mem (hinvVp v₂ hv₂) (Vᗮ.smul_mem μ hv₂)
  have horth_res : ⟪T_lim v₁ - μ • v₁, T_lim v₂ - μ • v₂⟫ = 0 := hmem2 _ hmem1
  have hres_eq : T_lim v - μ • v = (T_lim v₁ - μ • v₁) + (T_lim v₂ - μ • v₂) := by
    rw [hv_eq, map_add, smul_add]; abel
  have hres_sq : ‖T_lim v - μ • v‖ ^ 2 =
      ‖T_lim v₁ - μ • v₁‖ ^ 2 + ‖T_lim v₂ - μ • v₂‖ ^ 2 := by
    rw [hres_eq, norm_add_sq_real, horth_res]; ring
  have hlow : γ ^ 2 * ‖v‖ ^ 2 ≤ ‖T_lim v - μ • v‖ ^ 2 := by
    rw [hv_sq, hres_sq, mul_add]; linarith
  have hdiff : T_lim v - μ • v = -((T - T_lim) v) := by
    change T_lim v - μ • v = -(T v - T_lim v)
    rw [hTv]; abel
  have hup : ‖T_lim v - μ • v‖ ≤ ‖T - T_lim‖ * ‖v‖ := by
    rw [hdiff, norm_neg]; exact (T - T_lim).le_opNorm v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hup_lt : ‖T_lim v - μ • v‖ < γ * ‖v‖ :=
    lt_of_le_of_lt hup (mul_lt_mul_of_pos_right hclose hv_pos)
  nlinarith [norm_nonneg (T_lim v - μ • v), mul_pos hγ hv_pos]

/-- Rank equality across a spectral gap. -/
theorem finrank_topSpectralSubspace_eq {A B : E →L[ℝ] E}
    (hAc : IsCompactOperator A) (hAs : A.toLinearMap.IsSymmetric) (hAnn : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hBc : IsCompactOperator B) (hBs : B.toLinearMap.IsSymmetric) (hBnn : ∀ x, 0 ≤ ⟪x, B x⟫)
    {lam γ : ℝ} (hγ : 0 < γ) (hlam_lo : 0 < lam - γ)
    (hgapA : ∀ μ : ℝ, HasEigenvalue A.toLinearMap μ → γ ≤ |μ - lam|)
    (hgapB : ∀ μ : ℝ, HasEigenvalue B.toLinearMap μ → γ ≤ |μ - lam|)
    (hclose : ‖A - B‖ < 2 * γ) :
    Module.finrank ℝ (topSpectralSubspace A lam) =
      Module.finrank ℝ (topSpectralSubspace B lam) := by
  have hlam : 0 < lam := by linarith
  have hle : ∀ (X Y : E →L[ℝ] E),
      IsCompactOperator X → X.toLinearMap.IsSymmetric → (∀ x, 0 ≤ ⟪x, X x⟫) →
      IsCompactOperator Y → Y.toLinearMap.IsSymmetric → (∀ x, 0 ≤ ⟪x, Y x⟫) →
      (∀ μ : ℝ, HasEigenvalue X.toLinearMap μ → γ ≤ |μ - lam|) →
      (∀ μ : ℝ, HasEigenvalue Y.toLinearMap μ → γ ≤ |μ - lam|) →
      ‖X - Y‖ < 2 * γ →
      Module.finrank ℝ (topSpectralSubspace X lam) ≤
        Module.finrank ℝ (topSpectralSubspace Y lam) := by
    intro X Y hXc hXs hXnn hYc hYs hYnn hgapX hgapY hXY
    have : FiniteDimensional ℝ (topSpectralSubspace X lam) :=
      finiteDimensional_topSpectralSubspace hXc hXs hlam
    have : FiniteDimensional ℝ (topSpectralSubspace Y lam) :=
      finiteDimensional_topSpectralSubspace hYc hYs hlam
    by_contra hgt
    push Not at hgt
    let f : topSpectralSubspace X lam →ₗ[ℝ] topSpectralSubspace Y lam :=
      (topSpectralSubspace Y lam).orthogonalProjectionOnto.toLinearMap.comp
        (topSpectralSubspace X lam).subtype
    have hnot_inj : ¬ Function.Injective f := fun hinj ↦ by
      have := LinearMap.finrank_le_finrank_of_injective hinj
      omega
    rw [injective_iff_map_eq_zero] at hnot_inj
    push Not at hnot_inj
    obtain ⟨v, hv_zero, hv_ne⟩ := hnot_inj
    have hv_orth : (v : E) ∈ (topSpectralSubspace Y lam)ᗮ :=
      (topSpectralSubspace Y lam).orthogonalProjectionOnto_eq_zero_iff.mp hv_zero
    have hvX : (lam + γ) * ‖(v : E)‖ ^ 2 ≤ ⟪(v : E), X (v : E)⟫ := by
      refine topSpectralSubspace_quad_ge hXc hXs hlam (fun μ hμ ↦ ?_) v.property
      have h1 := hgapX μ hμ.2
      rw [abs_of_nonneg (sub_nonneg.mpr hμ.1)] at h1
      linarith
    have hvY : ⟪(v : E), Y (v : E)⟫ ≤ (lam - γ) * ‖(v : E)‖ ^ 2 := by
      refine (topSpectralSubspace_orth_bounds hYc hYs hYnn hlam hv_orth).1 (lam - γ)
        (le_of_lt hlam_lo) (fun μ hμ hlt ↦ ?_)
      have h1 := hgapY μ hμ
      rw [abs_of_neg (sub_neg.mpr hlt)] at h1
      linarith
    have hdiff : 2 * γ * ‖(v : E)‖ ^ 2 ≤ ⟪(v : E), (X - Y) (v : E)⟫ := by
      change 2 * γ * ‖(v : E)‖ ^ 2 ≤ ⟪(v : E), X (v : E) - Y (v : E)⟫
      rw [inner_sub_right]; linarith
    have hcs : ⟪(v : E), (X - Y) (v : E)⟫ ≤ ‖X - Y‖ * ‖(v : E)‖ ^ 2 := by
      calc ⟪(v : E), (X - Y) (v : E)⟫ ≤ ‖(v : E)‖ * ‖(X - Y) (v : E)‖ :=
            real_inner_le_norm _ _
        _ ≤ ‖(v : E)‖ * (‖X - Y‖ * ‖(v : E)‖) :=
            mul_le_mul_of_nonneg_left ((X - Y).le_opNorm _) (norm_nonneg _)
        _ = ‖X - Y‖ * ‖(v : E)‖ ^ 2 := by ring
    have hv_pos : 0 < ‖(v : E)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (Subtype.coe_ne_coe.mpr hv_ne))
    nlinarith
  exact le_antisymm (hle A B hAc hAs hAnn hBc hBs hBnn hgapA hgapB hclose)
    (hle B A hBc hBs hBnn hAc hAs hAnn hgapB hgapA (by rwa [norm_sub_rev]))

/-- **Davis–Kahan `sin Θ` half-bound**: `‖(1 - P_A) ∘ P_B‖ ≤ (√d / (2 * γ)) * ‖A - B‖`. -/
theorem norm_one_sub_proj_comp_proj_le {A B : E →L[ℝ] E}
    (hAc : IsCompactOperator A) (hAs : A.toLinearMap.IsSymmetric) (hAnn : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hBc : IsCompactOperator B) (hBs : B.toLinearMap.IsSymmetric)
    {lam γ : ℝ} (hγ : 0 < γ) (hlam_lo : 0 < lam - γ)
    [(topSpectralSubspace A lam).HasOrthogonalProjection]
    [(topSpectralSubspace B lam).HasOrthogonalProjection]
    (hgapA : ∀ μ : ℝ, HasEigenvalue A.toLinearMap μ → γ ≤ |μ - lam|)
    (hgapB : ∀ μ : ℝ, HasEigenvalue B.toLinearMap μ → γ ≤ |μ - lam|) :
    ‖(1 - topSpectralProj A lam).comp (topSpectralProj B lam)‖ ≤
      (Real.sqrt (Module.finrank ℝ (topSpectralSubspace B lam)) / (2 * γ)) * ‖A - B‖ := by
  have hlam : 0 < lam := by linarith
  have : FiniteDimensional ℝ (topSpectralSubspace A lam) :=
    finiteDimensional_topSpectralSubspace hAc hAs hlam
  have : FiniteDimensional ℝ (topSpectralSubspace B lam) :=
    finiteDimensional_topSpectralSubspace hBc hBs hlam
  let VA := topSpectralSubspace A lam
  let VB := topSpectralSubspace B lam
  let PA := topSpectralProj A lam
  let PB := topSpectralProj B lam
  let d := Module.finrank ℝ VB
  let B_res : VB →ₗ[ℝ] VB := (B.restrict (topSpectralSubspace_invariant lam)).toLinearMap
  have hB_res_symm : B_res.IsSymmetric := hBs.restrict_invariant (topSpectralSubspace_invariant lam)
  let e := hB_res_symm.eigenvectorBasis (rfl : Module.finrank ℝ VB = d)
  let μ := hB_res_symm.eigenvalues (rfl : Module.finrank ℝ VB = d)
  have he_norm : ∀ i : Fin d, ‖(e i : E)‖ = 1 := fun i ↦ by
    change ‖e i‖ = 1
    exact e.orthonormal.1 i
  have he_apply : ∀ i : Fin d, B (e i : E) = (μ i) • (e i : E) := fun i ↦ by
    have h := hB_res_symm.apply_eigenvectorBasis (rfl : Module.finrank ℝ VB = d) i
    exact congrArg Subtype.val h
  have hμ_ge : ∀ i : Fin d, lam + γ ≤ μ i := fun i ↦ by
    have he_ne : (e i : E) ≠ 0 := by
      intro h; have := he_norm i; simp [h] at this
    have hev : HasEigenvalue B.toLinearMap (μ i) :=
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (he_apply i), he_ne⟩
    have hquad : lam * ‖(e i : E)‖ ^ 2 ≤ ⟪(e i : E), B (e i : E)⟫ :=
      topSpectralSubspace_quad_ge hBc hBs hlam (fun ν hν ↦ hν.1) (e i).property
    rw [he_apply i, inner_smul_right, real_inner_self_eq_norm_sq, he_norm i] at hquad
    have hge_lam : lam ≤ μ i := by nlinarith
    have hgap := hgapB (μ i) hev
    rw [abs_of_nonneg (sub_nonneg.mpr hge_lam)] at hgap
    linarith
  have he_bound : ∀ i : Fin d, ‖(1 - PA) (e i : E)‖ ≤ ‖A - B‖ / (2 * γ) := fun i ↦ by
    let vi : E := (1 - PA) (e i : E)
    have hvi_orth : vi ∈ VAᗮ := by
      change (e i : E) - VA.starProjection (e i : E) ∈ VAᗮ
      exact VA.sub_starProjection_mem_orthogonal _
    have hPA_comm : A.comp PA = PA.comp A :=
      comp_starProjection_eq_of_invariant hAs (topSpectralSubspace_invariant lam)
    have h1PA_comm : (1 - PA).comp A = A.comp (1 - PA) := by
      ext z
      change A z - PA (A z) = A (z - PA z)
      have hcz : A (PA z) = PA (A z) := congrArg (fun f : E →L[ℝ] E ↦ f z) hPA_comm
      rw [map_sub, hcz]
    have hAv_le : ⟪vi, A vi⟫ ≤ (lam - γ) * ‖vi‖ ^ 2 := by
      refine (topSpectralSubspace_orth_bounds hAc hAs hAnn hlam hvi_orth).1 (lam - γ)
        (le_of_lt hlam_lo) (fun ν hν hlt ↦ ?_)
      have hg := hgapA ν hν
      rw [abs_of_neg (sub_neg.mpr hlt)] at hg
      linarith
    have h1PA_idemp : (1 - PA) vi = vi := by
      change vi - VA.starProjection vi = vi
      rw [VA.starProjection_apply_eq_zero_iff.mpr hvi_orth, sub_zero]
    have h1PA_symm : (1 - PA).toLinearMap.IsSymmetric := by
      intro x y
      change ⟪x - VA.starProjection x, y⟫ = ⟪x, y - VA.starProjection y⟫
      rw [inner_sub_left, inner_sub_right]
      have hsym : ⟪VA.starProjection x, y⟫ = ⟪x, VA.starProjection y⟫ :=
        VA.starProjection_isSymmetric x y
      linarith
    have hinner_eq : ⟪vi, (B - A) (e i : E)⟫ = μ i * ‖vi‖ ^ 2 - ⟪vi, A vi⟫ := by
      change ⟪vi, B (e i : E) - A (e i : E)⟫ = _
      rw [inner_sub_right, he_apply i, inner_smul_right]
      have h1 : ⟪vi, (e i : E)⟫ = ‖vi‖ ^ 2 := by
        calc ⟪vi, (e i : E)⟫ = ⟪(1 - PA) vi, (e i : E)⟫ := by rw [h1PA_idemp]
          _ = ⟪vi, (1 - PA) (e i : E)⟫ := h1PA_symm vi (e i : E)
          _ = ‖vi‖ ^ 2 := real_inner_self_eq_norm_sq vi
      have h2 : ⟪vi, A (e i : E)⟫ = ⟪vi, A vi⟫ := by
        calc ⟪vi, A (e i : E)⟫ = ⟪(1 - PA) vi, A (e i : E)⟫ := by rw [h1PA_idemp]
          _ = ⟪vi, (1 - PA) (A (e i : E))⟫ := h1PA_symm vi _
          _ = ⟪vi, A ((1 - PA) (e i : E))⟫ := by
              congr 1
              exact congrArg (fun f : E →L[ℝ] E ↦ f (e i : E)) h1PA_comm
          _ = ⟪vi, A vi⟫ := rfl
      rw [h1, h2]
    have hlow : 2 * γ * ‖vi‖ ^ 2 ≤ ⟪vi, (B - A) (e i : E)⟫ := by
      rw [hinner_eq]
      have := hμ_ge i
      nlinarith [sq_nonneg ‖vi‖]
    have hup : ⟪vi, (B - A) (e i : E)⟫ ≤ ‖A - B‖ * ‖vi‖ := by
      calc ⟪vi, (B - A) (e i : E)⟫ ≤ ‖vi‖ * ‖(B - A) (e i : E)‖ := real_inner_le_norm _ _
        _ ≤ ‖vi‖ * (‖B - A‖ * ‖(e i : E)‖) :=
            mul_le_mul_of_nonneg_left ((B - A).le_opNorm _) (norm_nonneg _)
        _ = ‖A - B‖ * ‖vi‖ := by rw [he_norm i, norm_sub_rev]; ring
    rw [le_div_iff₀ (by linarith)]
    by_cases hvi0 : ‖vi‖ = 0
    · rw [hvi0, zero_mul]; exact norm_nonneg _
    · have hpos : 0 < ‖vi‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hvi0)
      nlinarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  let u : VB := ⟨PB x, VB.starProjection_apply_mem x⟩
  have hu_norm : ‖u‖ ≤ ‖x‖ := by
    change ‖VB.starProjection x‖ ≤ ‖x‖
    calc ‖VB.starProjection x‖ ≤ ‖VB.starProjection‖ * ‖x‖ := VB.starProjection.le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right VB.starProjection_norm_le (norm_nonneg x)
      _ = ‖x‖ := one_mul _
  have hu_sum : u = ∑ i : Fin d, (e.repr u i) • e i := (e.sum_repr u).symm
  have hu_val : PB x = ∑ i : Fin d, (e.repr u i) • (e i : E) := by
    have := congrArg Subtype.val hu_sum
    simpa [u] using this
  have hnorm_u_sq : ∑ i : Fin d, (e.repr u i) ^ 2 = ‖u‖ ^ 2 := by
    have h := e.repr.norm_map u
    rw [EuclideanSpace.norm_eq] at h
    have hsq := congrArg (· ^ 2) h
    have hnn : 0 ≤ ∑ i : Fin d, ‖e.repr u i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sq_sqrt hnn] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hcs_sum : ∑ i : Fin d, |e.repr u i| ≤ Real.sqrt d * ‖u‖ := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |e.repr u i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    rw [hnorm_u_sq, Real.sqrt_sq (norm_nonneg u)] at h
    exact h
  calc ‖((1 - PA).comp PB) x‖ = ‖∑ i : Fin d, (e.repr u i) • (1 - PA) (e i : E)‖ := by
        simp only [ContinuousLinearMap.comp_apply, hu_val, map_sum, map_smul]
    _ ≤ ∑ i : Fin d, ‖(e.repr u i) • (1 - PA) (e i : E)‖ := norm_sum_le _ _
    _ = ∑ i : Fin d, |e.repr u i| * ‖(1 - PA) (e i : E)‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, |e.repr u i| * (‖A - B‖ / (2 * γ)) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (he_bound i) (abs_nonneg _)
    _ = (∑ i : Fin d, |e.repr u i|) * (‖A - B‖ / (2 * γ)) := (Finset.sum_mul _ _ _).symm
    _ ≤ (Real.sqrt d * ‖u‖) * (‖A - B‖ / (2 * γ)) :=
        mul_le_mul_of_nonneg_right hcs_sum (by positivity)
    _ ≤ (Real.sqrt d * ‖x‖) * (‖A - B‖ / (2 * γ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_norm (Real.sqrt_nonneg _))
          (by positivity)
    _ = Real.sqrt d / (2 * γ) * ‖A - B‖ * ‖x‖ := by ring

/-- **Davis–Kahan `sin Θ` projection bound**: `‖P_A - P_B‖ ≤ (√d / γ) * ‖A - B‖`. -/
theorem norm_topSpectralProj_sub_le {A B : E →L[ℝ] E}
    (hAc : IsCompactOperator A) (hAs : A.toLinearMap.IsSymmetric) (hAnn : ∀ x, 0 ≤ ⟪x, A x⟫)
    (hBc : IsCompactOperator B) (hBs : B.toLinearMap.IsSymmetric) (hBnn : ∀ x, 0 ≤ ⟪x, B x⟫)
    {lam γ : ℝ} (hγ : 0 < γ) (hlam_lo : 0 < lam - γ)
    [(topSpectralSubspace A lam).HasOrthogonalProjection]
    [(topSpectralSubspace B lam).HasOrthogonalProjection]
    (hgapA : ∀ μ : ℝ, HasEigenvalue A.toLinearMap μ → γ ≤ |μ - lam|)
    (hgapB : ∀ μ : ℝ, HasEigenvalue B.toLinearMap μ → γ ≤ |μ - lam|)
    (hrank : Module.finrank ℝ (topSpectralSubspace A lam) =
      Module.finrank ℝ (topSpectralSubspace B lam)) :
    ‖topSpectralProj A lam - topSpectralProj B lam‖ ≤
      (Real.sqrt (Module.finrank ℝ (topSpectralSubspace A lam)) / γ) * ‖A - B‖ := by
  let PA := topSpectralProj A lam
  let PB := topSpectralProj B lam
  have hsplit : PA - PB = (1 - PB).comp PA - PB.comp (1 - PA) := by
    ext x
    change PA x - PB x = (PA x - PB (PA x)) - PB (x - PA x)
    rw [map_sub]
    abel
  have hadj : ContinuousLinearMap.adjoint ((1 - PA).comp PB) = PB.comp (1 - PA) := by
    rw [ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one]
    have hPA_sa : ContinuousLinearMap.adjoint PA = PA :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (topSpectralSubspace A lam).starProjection_isSymmetric
    have hPB_sa : ContinuousLinearMap.adjoint PB = PB :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (topSpectralSubspace B lam).starProjection_isSymmetric
    rw [hPA_sa, hPB_sa]
  have hnorm_adj : ‖PB.comp (1 - PA)‖ = ‖(1 - PA).comp PB‖ := by
    rw [← hadj, ContinuousLinearMap.adjoint.norm_map]
  have h1 := norm_one_sub_proj_comp_proj_le hBc hBs hBnn hAc hAs hγ hlam_lo hgapB hgapA
  have h2 := norm_one_sub_proj_comp_proj_le hAc hAs hAnn hBc hBs hγ hlam_lo hgapA hgapB
  rw [norm_sub_rev] at h1
  rw [← hrank] at h2
  calc ‖PA - PB‖ = ‖(1 - PB).comp PA - PB.comp (1 - PA)‖ := by rw [hsplit]
    _ ≤ ‖(1 - PB).comp PA‖ + ‖PB.comp (1 - PA)‖ := norm_sub_le _ _
    _ = ‖(1 - PB).comp PA‖ + ‖(1 - PA).comp PB‖ := by rw [hnorm_adj]
    _ ≤ (Real.sqrt (Module.finrank ℝ (topSpectralSubspace A lam)) / (2 * γ)) * ‖A - B‖ +
          (Real.sqrt (Module.finrank ℝ (topSpectralSubspace A lam)) / (2 * γ)) * ‖A - B‖ :=
        add_le_add h1 h2
    _ = (Real.sqrt (Module.finrank ℝ (topSpectralSubspace A lam)) / γ) * ‖A - B‖ := by ring

/-- Coercion of a `LinearIsometryEquiv` to a continuous linear map without finite-dimensionality. -/
def isomCLM (U : E ≃ₗᵢ[ℝ] E) : E →L[ℝ] E := U.toLinearIsometry.toContinuousLinearMap

omit [CompleteSpace E] in
/-- Applying `isomCLM U` evaluates `U`. -/
@[simp] theorem isomCLM_apply (U : E ≃ₗᵢ[ℝ] E) (x : E) : isomCLM U x = U x := rfl

omit [CompleteSpace E] in
/-- Operator norm of `isomCLM U` is at most `1`. -/
theorem norm_isomCLM_le (U : E ≃ₗᵢ[ℝ] E) : ‖isomCLM U‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

/-- Unitary conjugation of an operator `T` by `U : E ≃ₗᵢ[ℝ] E`. -/
def conjByIsom (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) : E →L[ℝ] E :=
  (isomCLM U).comp (T.comp (isomCLM U.symm))

omit [CompleteSpace E] in
/-- Applying `conjByIsom U T` evaluates `U (T (U.symm x))`. -/
@[simp] theorem conjByIsom_apply (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) (x : E) :
    conjByIsom U T x = U (T (U.symm x)) := rfl

omit [CompleteSpace E] in
/-- Unitary conjugation preserves compactness, symmetry, and nonnegativity. -/
theorem conjByIsom_properties (U : E ≃ₗᵢ[ℝ] E) {T : E →L[ℝ] E}
    (hTc : IsCompactOperator T) (hTs : T.toLinearMap.IsSymmetric) (hTnn : ∀ x, 0 ≤ ⟪x, T x⟫) :
    IsCompactOperator (conjByIsom U T) ∧
    (conjByIsom U T).toLinearMap.IsSymmetric ∧
    (∀ x, 0 ≤ ⟪x, conjByIsom U T x⟫) := by
  refine ⟨(hTc.comp_clm (isomCLM U.symm)).clm_comp (isomCLM U), ?_, ?_⟩
  · intro x y
    change ⟪U (T (U.symm x)), y⟫ = ⟪x, U (T (U.symm y))⟫
    have h1 : ⟪U (T (U.symm x)), y⟫ = ⟪T (U.symm x), U.symm y⟫ := by
      rw [← U.inner_map_map (T (U.symm x)) (U.symm y), U.apply_symm_apply]
    have h2 : ⟪x, U (T (U.symm y))⟫ = ⟪U.symm x, T (U.symm y)⟫ := by
      rw [← U.inner_map_map (U.symm x) (T (U.symm y)), U.apply_symm_apply]
    rw [h1, h2]
    exact hTs (U.symm x) (U.symm y)
  · intro x
    change 0 ≤ ⟪x, U (T (U.symm x))⟫
    have h := U.inner_map_map (U.symm x) (T (U.symm x))
    rw [U.apply_symm_apply] at h
    rw [h]
    exact hTnn (U.symm x)

omit [CompleteSpace E] in
/-- Unitary conjugation preserves `HasEigenvalue` and commutes with `topSpectralProj`. -/
theorem topSpectralProj_conjByIsom (U : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E) (lam : ℝ)
    [(topSpectralSubspace T lam).HasOrthogonalProjection]
    [(topSpectralSubspace (conjByIsom U T) lam).HasOrthogonalProjection] :
    (∀ μ : ℝ, HasEigenvalue (conjByIsom U T).toLinearMap μ ↔ HasEigenvalue T.toLinearMap μ) ∧
    Module.finrank ℝ (topSpectralSubspace (conjByIsom U T) lam) =
      Module.finrank ℝ (topSpectralSubspace T lam) ∧
    topSpectralProj (conjByIsom U T) lam = conjByIsom U (topSpectralProj T lam) := by
  have heig_map : ∀ μ : ℝ, eigenspace (conjByIsom U T).toLinearMap μ =
      (eigenspace T.toLinearMap μ).map U.toLinearEquiv.toLinearMap := fun μ ↦ by
    ext y
    simp only [mem_eigenspace_iff, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv]
    constructor
    · intro hy
      refine ⟨U.symm y, ?_, U.apply_symm_apply y⟩
      have h1 : U (T (U.symm y)) = μ • y := hy
      have h2 := congrArg U.symm h1
      change T (U.symm y) = μ • U.symm y
      simpa only [U.symm_apply_apply, map_smul] using h2
    · rintro ⟨x, hx, rfl⟩
      have hTx : T x = μ • x := hx
      change U (T (U.symm (U x))) = μ • U x
      rw [U.symm_apply_apply, hTx, map_smul]
  have hmap_bot : ∀ S : Submodule ℝ E,
      S.map U.toLinearEquiv.toLinearMap = ⊥ ↔ S = ⊥ := fun S ↦ by
    constructor
    · intro h
      rw [Submodule.eq_bot_iff] at h ⊢
      intro x hx
      have h0 : U x = 0 := h (U x) ⟨x, hx, rfl⟩
      exact U.injective (by simpa using h0)
    · rintro rfl; exact Submodule.map_bot _
  have hev_iff : ∀ μ : ℝ,
      HasEigenvalue (conjByIsom U T).toLinearMap μ ↔ HasEigenvalue T.toLinearMap μ := fun μ ↦ by
    simp only [hasEigenvalue_iff, heig_map μ, ne_eq, hmap_bot]
  have hsub_eq : topSpectralSubspace (conjByIsom U T) lam =
      (topSpectralSubspace T lam).map U.toLinearEquiv.toLinearMap := by
    simp only [topSpectralSubspace, topEigenvalues, hev_iff, heig_map, Submodule.map_iSup]
  refine ⟨hev_iff, ?_, ?_⟩
  · rw [hsub_eq]
    exact LinearEquiv.finrank_map_eq U.toLinearEquiv (topSpectralSubspace T lam)
  · let V := topSpectralSubspace T lam
    let V' := topSpectralSubspace (conjByIsom U T) lam
    ext x
    simp only [topSpectralProj, conjByIsom_apply]
    have hmem : U (V.starProjection (U.symm x)) ∈ V' := by
      change U (V.starProjection (U.symm x)) ∈ topSpectralSubspace (conjByIsom U T) lam
      rw [hsub_eq]
      exact ⟨V.starProjection (U.symm x), V.starProjection_apply_mem _, rfl⟩
    have horth : x - U (V.starProjection (U.symm x)) ∈ V'ᗮ := by
      change x - U (V.starProjection (U.symm x)) ∈ (topSpectralSubspace (conjByIsom U T) lam)ᗮ
      rw [hsub_eq]
      rintro _ ⟨w, hw, rfl⟩
      have h1 : x - U (V.starProjection (U.symm x)) =
          U (U.symm x - V.starProjection (U.symm x)) := by
        rw [map_sub, U.apply_symm_apply]
      rw [h1, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv, U.inner_map_map]
      exact V.sub_starProjection_mem_orthogonal (U.symm x) w hw
    have hzero : V'.starProjection (x - U (V.starProjection (U.symm x))) = 0 :=
      V'.starProjection_apply_eq_zero_iff.mpr horth
    have hself : V'.starProjection (U (V.starProjection (U.symm x))) =
        U (V.starProjection (U.symm x)) := V'.starProjection_eq_self_iff.mpr hmem
    rw [map_sub, hself, sub_eq_zero] at hzero
    exact hzero

end CompactSelfAdjoint

section SubgroupSquaringAndTelescoping

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator norm of `1 - V.starProjection` is at most `1`. -/
theorem norm_one_sub_starProjection_le (V : Submodule ℝ E) [V.HasOrthogonalProjection] :
    ‖1 - V.starProjection‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖x‖ ^ 2 = ‖V.starProjection x‖ ^ 2 + ‖x - V.starProjection x‖ ^ 2 := by
    have h1 : x = V.starProjection x + (x - V.starProjection x) := (add_sub_cancel _ _).symm
    have horth : ⟪V.starProjection x, x - V.starProjection x⟫ = 0 :=
      V.sub_starProjection_mem_orthogonal x (V.starProjection x) (V.starProjection_apply_mem x)
    conv_lhs => rw [h1, norm_add_sq_real, horth]
    ring
  change ‖x - V.starProjection x‖ ≤ ‖x‖
  nlinarith [norm_nonneg (x - V.starProjection x), norm_nonneg x, sq_nonneg ‖V.starProjection x‖]

/-- Off-diagonal projection bounds `‖P U (1 - P)‖ ≤ δ` and `‖(1 - P) U P‖ ≤ δ` from the
commutator bound `‖U P - P U‖ ≤ δ`. -/
theorem norm_offdiag_le_of_comm (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    (U : E ≃ₗᵢ[ℝ] E) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcomm : ‖(isomCLM U).comp V.starProjection - V.starProjection.comp (isomCLM U)‖ ≤ δ) :
    ‖V.starProjection.comp ((isomCLM U).comp (1 - V.starProjection))‖ ≤ δ ∧
    ‖((1 - V.starProjection).comp (isomCLM U)).comp V.starProjection‖ ≤ δ := by
  let P : E →L[ℝ] E := V.starProjection
  have hPP : ∀ y : E, P (P y) = P y := fun y ↦
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem y)
  have h1P_norm : ‖1 - P‖ ≤ 1 := norm_one_sub_starProjection_le V
  have hleft : P.comp ((isomCLM U).comp (1 - P)) =
      (P.comp (isomCLM U) - (isomCLM U).comp P).comp (1 - P) := by
    ext x
    change P (U (x - P x)) = P (U (x - P x)) - U (P (x - P x))
    have hP0 : P (x - P x) = 0 := by rw [map_sub, hPP, sub_self]
    rw [hP0, map_zero, sub_zero]
  have hright : ((1 - P).comp (isomCLM U)).comp P =
      (1 - P).comp ((isomCLM U).comp P - P.comp (isomCLM U)) := by
    ext x
    change U (P x) - P (U (P x)) = (U (P x) - P (U x)) - P (U (P x) - P (U x))
    rw [map_sub, hPP]
    abel
  constructor
  · rw [hleft]
    calc ‖(P.comp (isomCLM U) - (isomCLM U).comp P).comp (1 - P)‖
        ≤ ‖P.comp (isomCLM U) - (isomCLM U).comp P‖ * ‖1 - P‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(isomCLM U).comp P - P.comp (isomCLM U)‖ * ‖1 - P‖ := by rw [norm_sub_rev]
      _ ≤ δ * 1 := mul_le_mul hcomm h1P_norm (norm_nonneg _) hδ
      _ = δ := mul_one δ
  · rw [hright]
    calc ‖(1 - P).comp ((isomCLM U).comp P - P.comp (isomCLM U))‖
        ≤ ‖1 - P‖ * ‖(isomCLM U).comp P - P.comp (isomCLM U)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * δ := mul_le_mul h1P_norm hcomm (norm_nonneg _) zero_le_one
      _ = δ := one_mul δ

/-- **Subgroup squaring upgrade**: for an orthogonal projection `P = V.starProjection` and a group
action `U : G →* (E ≃ₗᵢ[ℝ] E)` restricted to a subgroup `H ≤ G`, if every `h ∈ H` satisfies
`‖U h ∘ P - P ∘ U h‖ ≤ δ` and `‖P ∘ U h ∘ P - P‖ ≤ 1 / 4`, then
`‖P ∘ U h ∘ P - P‖ ≤ (4 / 3) * δ ^ 2` for all `h ∈ H`. -/
theorem norm_proj_comp_isometry_comp_proj_sub_le_sq {G : Type*} [Group G] (H : Subgroup G)
    (U : G →* (E ≃ₗᵢ[ℝ] E)) (V : Submodule ℝ E) [V.HasOrthogonalProjection] {δ : ℝ} (hδ : 0 ≤ δ)
    (hcomm : ∀ h ∈ H, ‖(isomCLM (U h)).comp V.starProjection -
        V.starProjection.comp (isomCLM (U h))‖ ≤ δ)
    (hsmall : ∀ h ∈ H, ‖(V.starProjection.comp (isomCLM (U h))).comp V.starProjection -
        V.starProjection‖ ≤ 1 / 4) :
    ∀ h ∈ H, ‖(V.starProjection.comp (isomCLM (U h))).comp V.starProjection -
        V.starProjection‖ ≤ (4 / 3) * δ ^ 2 := by
  let P : E →L[ℝ] E := V.starProjection
  have hPP : ∀ y : E, P (P y) = P y := fun y ↦
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem y)
  let A : G → (E →L[ℝ] E) := fun h ↦ (P.comp (isomCLM (U h))).comp P
  let D : G → (E →L[ℝ] E) := fun h ↦ A h - P
  have hsq_err : ∀ h ∈ H, ‖A (h * h) - (A h).comp (A h)‖ ≤ δ ^ 2 := fun h hh ↦ by
    have hUh_mul : isomCLM (U (h * h)) = (isomCLM (U h)).comp (isomCLM (U h)) := by
      ext x; simp [map_mul]
    have hid : A (h * h) - (A h).comp (A h) =
        (P.comp ((isomCLM (U h)).comp (1 - P))).comp
          (((1 - P).comp (isomCLM (U h))).comp P) := by
      ext x
      have hU2 : U (h * h) (P x) = U h (U h (P x)) := by simp [map_mul]
      change P (U (h * h) (P x)) - P (U h (P (P (U h (P x))))) =
        P (U h ((U h (P x) - P (U h (P x))) - P (U h (P x) - P (U h (P x)))))
      have hP0 : P (U h (P x) - P (U h (P x))) = 0 := by rw [map_sub, hPP, sub_self]
      rw [hU2, hP0, sub_zero, hPP, map_sub, map_sub]
    obtain ⟨hL_norm, hR_norm⟩ := norm_offdiag_le_of_comm V (U h) hδ (hcomm h hh)
    rw [hid]
    calc ‖(P.comp ((isomCLM (U h)).comp (1 - P))).comp
            (((1 - P).comp (isomCLM (U h))).comp P)‖
        ≤ ‖P.comp ((isomCLM (U h)).comp (1 - P))‖ *
            ‖((1 - P).comp (isomCLM (U h))).comp P‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ δ * δ := mul_le_mul hL_norm hR_norm (norm_nonneg _) hδ
      _ = δ ^ 2 := (sq δ).symm
  have hD_sq : ∀ h ∈ H,
      (2 : ℝ) • D h = D (h * h) - (D h).comp (D h) - (A (h * h) - (A h).comp (A h)) := fun h _ ↦ by
    ext x
    have hAP : (A h) (P x) = A h x := by simp [A, hPP]
    have hPA : P (A h x) = A h x := by simp [A, hPP]
    change (2 : ℝ) • (A h x - P x) =
      ((A (h * h) x - P x) - (A h (A h x - P x) - P (A h x - P x))) -
      (A (h * h) x - A h (A h x))
    rw [map_sub, map_sub, hAP, hPA, hPP, two_smul]
    abel
  let M : ℝ := sSup ((fun h : H ↦ ‖D h.val‖) '' Set.univ)
  have hM_bdd : BddAbove ((fun h : H ↦ ‖D h.val‖) '' Set.univ) :=
    ⟨1 / 4, by rintro _ ⟨h, -, rfl⟩; exact hsmall h.val h.property⟩
  have hM_ge : ∀ h ∈ H, ‖D h‖ ≤ M := fun h hh ↦ le_csSup hM_bdd ⟨⟨h, hh⟩, trivial, rfl⟩
  have hM_le : M ≤ (4 / 3) * δ ^ 2 := by
    have hstep : ∀ h ∈ H, (7 / 4 : ℝ) * ‖D h‖ ≤ M + δ ^ 2 := fun h hh ↦ by
      have h2 : 2 * ‖D h‖ = ‖(2 : ℝ) • D h‖ := by rw [norm_smul, Real.norm_ofNat]
      have htri1 : ‖(2 : ℝ) • D h‖ ≤
          ‖D (h * h) - (D h).comp (D h)‖ + ‖A (h * h) - (A h).comp (A h)‖ := by
        rw [hD_sq h hh]; exact norm_sub_le _ _
      have htri2 : ‖D (h * h) - (D h).comp (D h)‖ ≤ ‖D (h * h)‖ + ‖(D h).comp (D h)‖ :=
        norm_sub_le _ _
      have hDD : ‖(D h).comp (D h)‖ ≤ (1 / 4 : ℝ) * ‖D h‖ := by
        calc ‖(D h).comp (D h)‖ ≤ ‖D h‖ * ‖D h‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (1 / 4) * ‖D h‖ := mul_le_mul_of_nonneg_right (hsmall h hh) (norm_nonneg _)
      have hD2 : ‖D (h * h)‖ ≤ M := hM_ge (h * h) (H.mul_mem hh hh)
      have herr := hsq_err h hh
      linarith
    have hne : ((fun h : H ↦ ‖D h.val‖) '' Set.univ).Nonempty := ⟨‖D 1‖, ⟨1, trivial, rfl⟩⟩
    have hcs : M ≤ (M + δ ^ 2) / (7 / 4) := by
      refine csSup_le hne ?_
      rintro _ ⟨h, -, rfl⟩
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 7 / 4)]
      linarith [hstep h.val h.property]
    linarith
  intro h hh
  exact (hM_ge h hh).trans hM_le

/-- **Product telescoping bound**: if `L : List (E ≃ₗᵢ[ℝ] E)` is a list of linear isometries such
that each `U ∈ L` satisfies `‖U ∘ P - P ∘ U‖ ≤ δ` and `‖P ∘ U ∘ P - P‖ ≤ C * δ ^ 2`, then the
composition `W := L.foldr (fun a b ↦ b.trans a) (LinearIsometryEquiv.refl ℝ E)` satisfies
`‖P ∘ W ∘ P - P‖ ≤ (C * L.length + L.length ^ 2) * δ ^ 2`. -/
theorem norm_proj_comp_list_prod_comp_proj_sub_le (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {δ C : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (L : List (E ≃ₗᵢ[ℝ] E))
    (hcomm : ∀ U ∈ L, ‖(isomCLM U).comp V.starProjection -
        V.starProjection.comp (isomCLM U)‖ ≤ δ)
    (hdiag : ∀ U ∈ L, ‖(V.starProjection.comp (isomCLM U)).comp V.starProjection -
        V.starProjection‖ ≤ C * δ ^ 2) :
    let P : E →L[ℝ] E := V.starProjection
    let W : E ≃ₗᵢ[ℝ] E := L.foldr (fun a b ↦ b.trans a) (LinearIsometryEquiv.refl ℝ E)
    ‖(P.comp (isomCLM W)).comp P - P‖ ≤
      (C * (L.length : ℝ) + (L.length : ℝ) ^ 2) * δ ^ 2 := by
  let P : E →L[ℝ] E := V.starProjection
  have hPP : ∀ y : E, P (P y) = P y := fun y ↦
    V.starProjection_eq_self_iff.mpr (V.starProjection_apply_mem y)
  have hP_norm : ‖P‖ ≤ 1 := V.starProjection_norm_le
  have h1P_norm : ‖1 - P‖ ≤ 1 := norm_one_sub_starProjection_le V
  suffices hboth :
      ‖((1 - P).comp (isomCLM (L.foldr (fun a b ↦ b.trans a)
          (LinearIsometryEquiv.refl ℝ E)))).comp P‖ ≤ (L.length : ℝ) * δ ∧
      ‖(P.comp (isomCLM (L.foldr (fun a b ↦ b.trans a)
          (LinearIsometryEquiv.refl ℝ E)))).comp P - P‖ ≤
        (C * (L.length : ℝ) + (L.length : ℝ) ^ 2) * δ ^ 2 from hboth.2
  induction L with
  | nil =>
    constructor
    · have hz : ((1 - P).comp (isomCLM (LinearIsometryEquiv.refl ℝ E))).comp P = 0 := by
        ext x; simp [hPP]
      rw [List.foldr_nil, hz, norm_zero, List.length_nil, Nat.cast_zero, zero_mul]
    · have hz : (P.comp (isomCLM (LinearIsometryEquiv.refl ℝ E))).comp P - P = 0 := by
        ext x; simp [hPP]
      rw [List.foldr_nil, hz, norm_zero, List.length_nil, Nat.cast_zero]; positivity
  | cons U tl ih =>
    have hU_mem : U ∈ U :: tl := List.mem_cons_self ..
    obtain ⟨ih_off, ih_diag⟩ := ih (fun a ha ↦ hcomm a (List.mem_cons_of_mem U ha))
      (fun a ha ↦ hdiag a (List.mem_cons_of_mem U ha))
    let W' := tl.foldr (fun a b ↦ b.trans a) (LinearIsometryEquiv.refl ℝ E)
    have hW_eq : isomCLM ((U :: tl).foldr (fun a b ↦ b.trans a)
        (LinearIsometryEquiv.refl ℝ E)) = (isomCLM U).comp (isomCLM W') := by
      ext x; rfl
    obtain ⟨hU_L, hU_R⟩ := norm_offdiag_le_of_comm V U hδ (hcomm U hU_mem)
    constructor
    · have hdecomp : ((1 - P).comp ((isomCLM U).comp (isomCLM W'))).comp P =
          (((1 - P).comp (isomCLM U)).comp P).comp ((isomCLM W').comp P) +
          ((1 - P).comp (isomCLM U)).comp (((1 - P).comp (isomCLM W')).comp P) := by
        ext x
        change U (W' (P x)) - P (U (W' (P x))) =
          (U (P (W' (P x))) - P (U (P (W' (P x))))) +
          (U (W' (P x) - P (W' (P x))) - P (U (W' (P x) - P (W' (P x)))))
        rw [map_sub, map_sub]
        abel
      rw [hW_eq, hdecomp, List.length_cons, Nat.cast_add, Nat.cast_one]
      have h1 : ‖(((1 - P).comp (isomCLM U)).comp P).comp ((isomCLM W').comp P)‖ ≤ δ := by
        calc _ ≤ ‖((1 - P).comp (isomCLM U)).comp P‖ * ‖(isomCLM W').comp P‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ δ * (‖isomCLM W'‖ * ‖P‖) :=
              mul_le_mul hU_R (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) hδ
          _ ≤ δ * (1 * 1) := mul_le_mul_of_nonneg_left
              (mul_le_mul (norm_isomCLM_le W') hP_norm (norm_nonneg _) zero_le_one) hδ
          _ = δ := by ring
      have h2 : ‖((1 - P).comp (isomCLM U)).comp (((1 - P).comp (isomCLM W')).comp P)‖ ≤
          (tl.length : ℝ) * δ := by
        calc _ ≤ ‖(1 - P).comp (isomCLM U)‖ * ‖((1 - P).comp (isomCLM W')).comp P‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖1 - P‖ * ‖isomCLM U‖) * ((tl.length : ℝ) * δ) :=
              mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) ih_off (norm_nonneg _)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ (1 * 1) * ((tl.length : ℝ) * δ) := mul_le_mul_of_nonneg_right
              (mul_le_mul h1P_norm (norm_isomCLM_le U) (norm_nonneg _) zero_le_one) (by positivity)
          _ = (tl.length : ℝ) * δ := by ring
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ δ + (tl.length : ℝ) * δ := add_le_add h1 h2
        _ = ((tl.length : ℝ) + 1) * δ := by ring
    · have hdecomp : (P.comp ((isomCLM U).comp (isomCLM W'))).comp P - P =
          ((P.comp (isomCLM W')).comp P - P) +
          ((P.comp (isomCLM U)).comp P - P).comp ((P.comp (isomCLM W')).comp P) +
          (P.comp ((isomCLM U).comp (1 - P))).comp (((1 - P).comp (isomCLM W')).comp P) := by
        ext x
        change P (U (W' (P x))) - P x =
          ((P (W' (P x)) - P x) +
            (P (U (P (P (W' (P x))))) - P (P (W' (P x))))) +
          P (U ((W' (P x) - P (W' (P x))) - P (W' (P x) - P (W' (P x)))))
        have hP0 : P (W' (P x) - P (W' (P x))) = 0 := by rw [map_sub, hPP, sub_self]
        rw [hP0, sub_zero, hPP, map_sub, map_sub]
        abel
      rw [hW_eq, hdecomp, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hPWP_norm : ‖(P.comp (isomCLM W')).comp P‖ ≤ 1 := by
        calc ‖(P.comp (isomCLM W')).comp P‖
            ≤ ‖P.comp (isomCLM W')‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖P‖ * ‖isomCLM W'‖) * ‖P‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
          _ ≤ (1 * 1) * 1 := mul_le_mul
              (mul_le_mul hP_norm (norm_isomCLM_le W') (norm_nonneg _) zero_le_one)
              hP_norm (norm_nonneg _) (by norm_num)
          _ = 1 := by ring
      have hterm2 : ‖((P.comp (isomCLM U)).comp P - P).comp
          ((P.comp (isomCLM W')).comp P)‖ ≤ C * δ ^ 2 := by
        calc _ ≤ ‖(P.comp (isomCLM U)).comp P - P‖ * ‖(P.comp (isomCLM W')).comp P‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C * δ ^ 2) * 1 :=
              mul_le_mul (hdiag U hU_mem) hPWP_norm (norm_nonneg _) (by positivity)
          _ = C * δ ^ 2 := mul_one _
      have hterm3 : ‖(P.comp ((isomCLM U).comp (1 - P))).comp
          (((1 - P).comp (isomCLM W')).comp P)‖ ≤ (tl.length : ℝ) * δ ^ 2 := by
        calc _ ≤ ‖P.comp ((isomCLM U).comp (1 - P))‖ *
                ‖((1 - P).comp (isomCLM W')).comp P‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ δ * ((tl.length : ℝ) * δ) := mul_le_mul hU_L ih_off (norm_nonneg _) hδ
          _ = (tl.length : ℝ) * δ ^ 2 := by ring
      have hsum1 := norm_add_le
        (((P.comp (isomCLM W')).comp P - P) +
          ((P.comp (isomCLM U)).comp P - P).comp ((P.comp (isomCLM W')).comp P))
        ((P.comp ((isomCLM U).comp (1 - P))).comp (((1 - P).comp (isomCLM W')).comp P))
      have hsum2 := norm_add_le ((P.comp (isomCLM W')).comp P - P)
        (((P.comp (isomCLM U)).comp P - P).comp ((P.comp (isomCLM W')).comp P))
      have hcomb : (C * (tl.length : ℝ) + (tl.length : ℝ) ^ 2) * δ ^ 2 + C * δ ^ 2 +
          (tl.length : ℝ) * δ ^ 2 ≤
          (C * ((tl.length : ℝ) + 1) + ((tl.length : ℝ) + 1) ^ 2) * δ ^ 2 := by
        nlinarith [sq_nonneg δ, Nat.cast_nonneg (α := ℝ) tl.length]
      linarith

end SubgroupSquaringAndTelescoping

end SpectralPerturb
end Group

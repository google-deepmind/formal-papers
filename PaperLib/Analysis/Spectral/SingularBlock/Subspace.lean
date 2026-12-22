module

public import PaperLib.Analysis.Spectral.SingularBlock.BlockResolvent

import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Invariant Subspaces and Eigenspace Direct Sums for Singular Block Families

This module proves the invariant-subspace dimension, spectral-gap cutoff independence, and internal
eigenspace direct-sum decomposition theorems for singular cut-cell block-matrix families
`Matrix.SingularBlockFamily`:

* `Matrix.SingularBlockFamily.finrank_unboundedSubspace_eventually_eq`: for any cutoff radius
  `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`, the unbounded invariant subspace `S.unboundedSubspace α r` has
  complex dimension `m` eventually as `α → 0⁺`.
* `Matrix.SingularBlockFamily.unboundedSubspace_invariant_and_eq_iSup_maxGenEigenspace`:
  eventually as `α → 0⁺`, `S.unboundedSubspace α r` is invariant under `A_α` and equals the span of
  all generalized eigenspaces of `A_α` with eigenvalues of modulus at least `r * α ^ (-p)`.
* `Matrix.SingularBlockFamily.unboundedSubspace_eventually_eq_of_lt`: spectral-gap independence of
  `S.unboundedSubspace α r` for `0 < r₁ ≤ r₂ < min_{γ ∈ spec(Γ)} ‖γ‖`.
* `Matrix.SingularBlockFamily.directSum_isInternal_unboundedSubspace_eventually`: when `Γ` has `m`
  distinct eigenvalues, `S.unboundedSubspace α r` decomposes as the internal direct sum of the `m`
  one-dimensional eigenspaces corresponding to the unbounded branches `μ_k(α)` eventually as
  `α → 0⁺`.

## References

* Justo E. Karell, *Spectral Analysis and Redistribution Thresholds for Cut-Cell Finite-Volume
  Methods*, arXiv:2607.28808 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped Topology Matrix.Norms.L2Operator InnerProductSpace Real
open Polynomial

namespace Matrix

namespace SingularBlockFamily

section SubspaceTheorems

variable {m n : ℕ} {p : ℝ} (S : SingularBlockFamily m n p)

private lemma mem_spectrum_toEuclideanCLM_iff_mem_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (z : ℂ) :
    z ∈ _root_.spectrum ℂ (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A) ↔
      z ∈ A.charpoly.roots := by
  rw [_root_.spectrum.mem_iff, Polynomial.mem_roots A.charpoly_monic.ne_zero,
    Polynomial.IsRoot, Matrix.eval_charpoly, ← not_ne_iff]
  refine not_congr ?_
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  have hmap := MulEquiv.isUnit_map
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toMulEquiv
    (x := Matrix.scalar ι z - A)
  have hcomm : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.scalar ι z) =
      algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) z :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.commutes z
  have hsub : (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toMulEquiv
      (Matrix.scalar ι z - A) =
      algebraMap ℂ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) z -
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A := by
    change Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (Matrix.scalar ι z - A) = _
    rw [map_sub, hcomm]
  exact hsub ▸ hmap

private lemma eventually_scaled_norm_gt {d : ℕ} {q : ℝ} (μ : ℝ → Fin d → ℂ) (γ : Fin d → ℂ)
    (htend : ∀ k : Fin d, Filter.Tendsto (fun α : ℝ ↦ ((α ^ q : ℝ) : ℂ) * μ α k)
      (𝓝[>] 0) (𝓝 (-γ k)))
    {r : ℝ} (hr : ∀ k : Fin d, r < ‖γ k‖) :
    ∀ᶠ α in 𝓝[>] 0, ∀ k : Fin d, r * α ^ (-q) < ‖μ α k‖ := by
  have hμ_far : ∀ k : Fin d, ∀ᶠ α in 𝓝[>] 0,
      (r + ‖γ k‖) / 2 < ‖((α ^ q : ℝ) : ℂ) * μ α k‖ := fun k ↦ by
    have h1 : (r + ‖γ k‖) / 2 < ‖-γ k‖ := by
      rw [norm_neg]
      linarith [hr k]
    exact (htend k).norm.eventually (lt_mem_nhds h1)
  filter_upwards [self_mem_nhdsWithin, Filter.eventually_all.mpr hμ_far] with
    α (hα : 0 < α) hμ_gt k
  have hαnp_pos : 0 < α ^ (-q) := Real.rpow_pos_of_pos hα (-q)
  have h1 := hμ_gt k
  rw [norm_mul, norm_complex_rpow hα] at h1
  have h2 : r < α ^ q * ‖μ α k‖ := by linarith [hr k]
  have h3 : r * α ^ (-q) < (α ^ q * ‖μ α k‖) * α ^ (-q) :=
    mul_lt_mul_of_pos_right h2 hαnp_pos
  have h4 : (α ^ q * ‖μ α k‖) * α ^ (-q) = ‖μ α k‖ := by
    calc (α ^ q * ‖μ α k‖) * α ^ (-q) = ‖μ α k‖ * (α ^ q * α ^ (-q)) := by ring
      _ = ‖μ α k‖ := by rw [← Real.rpow_add hα, add_neg_cancel, Real.rpow_zero, mul_one]
  exact h3.trans_eq h4

/-- **Dimension of the unbounded invariant subspace (Theorem 2a).**
Under `S.IsAsymptoticCutCell`, for any `r > 0` strictly below the minimum modulus of eigenvalues of
`S.Gamma`, `Module.finrank ℂ (S.unboundedSubspace α r) = m` eventually as `α → 0⁺`. -/
theorem finrank_unboundedSubspace_eventually_eq (hS : S.IsAsymptoticCutCell) {r : ℝ}
    (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    ∀ᶠ α in 𝓝[>] 0, Module.finrank ℂ (S.unboundedSubspace α r) = m := by
  obtain ⟨γ, hγ⟩ := exists_roots_ofFn S.Gamma
  obtain ⟨M₀, μ, _, hsplit_ev, htend⟩ := S.exists_unboundedEigenvalues_tendsto hS hγ
  have hr_dmin : ∀ k : Fin m, r < ‖γ k‖ := fun k ↦
    hr_lt (γ k) (hγ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hμ_ev := eventually_scaled_norm_gt μ γ htend hr_dmin
  have hM₀_lt : ∀ᶠ α in 𝓝[>] 0, M₀ < r * α ^ (-p) :=
    ((tendsto_rpow_neg_nhdsGT_zero hS.p_pos).const_mul_atTop hr_pos).eventually
      (Filter.eventually_gt_atTop M₀)
  filter_upwards [self_mem_nhdsWithin, hsplit_ev, hμ_ev, hM₀_lt] with
    α (hα : 0 < α) ⟨ρ_rem, hroots, hρ_bdd⟩ hμ_R hM₀_gt
  let R : ℝ := r * α ^ (-p)
  have hR_pos : 0 < R := mul_pos hr_pos (Real.rpow_pos_of_pos hα (-p))
  have hres : Metric.sphere (0 : ℂ) R ⊆
      _root_.resolventSet ℂ
        (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hnot : z ∉ _root_.spectrum ℂ
        (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)) := by
      rw [mem_spectrum_toEuclideanCLM_iff_mem_roots, hroots, Multiset.mem_add]
      rintro (hzμ | hzρ)
      · rw [Multiset.mem_coe, List.mem_ofFn] at hzμ
        obtain ⟨k, rfl⟩ := hzμ
        linarith [hμ_R k]
      · exact absurd (hρ_bdd z hzρ) (not_le_of_gt (hz ▸ hM₀_gt))
    rw [_root_.spectrum.mem_iff, not_not] at hnot
    exact hnot
  have hspec := spectral_complement_of_circleRieszProjection (S.matrix α) hR_pos hres
  have hcard : ((S.matrix α).charpoly.roots.filter (fun z : ℂ ↦ ‖z‖ < R)).card = n := by
    have hfilt_μ : (Multiset.ofList (List.ofFn (μ α))).filter (fun z : ℂ ↦ ‖z‖ < R) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro z hz hball
      rw [Multiset.mem_coe, List.mem_ofFn] at hz
      obtain ⟨k, rfl⟩ := hz
      linarith [hμ_R k]
    have hfilt_ρ : ρ_rem.filter (fun z : ℂ ↦ ‖z‖ < R) = ρ_rem := by
      rw [Multiset.filter_eq_self]
      intro z hz
      exact (hρ_bdd z hz).trans_lt hM₀_gt
    have hcard_tot : (S.matrix α).charpoly.roots.card = m + n := by
      rw [(IsAlgClosed.splits ((S.matrix α).charpoly : ℂ[X])).natDegree_eq_card_roots.symm,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have hcard_add : (S.matrix α).charpoly.roots.card = m + ρ_rem.card := by
      rw [hroots, Multiset.card_add]
      simp [List.length_ofFn]
    have hρ_card : ρ_rem.card = n := by omega
    rw [hroots, Multiset.filter_add, hfilt_μ, hfilt_ρ, zero_add, hρ_card]
  have hfin := hspec.2.2.1
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hcard, add_tsub_cancel_right] at hfin
  exact hfin

/-- **Invariance and spectral characterization of `S.unboundedSubspace` (Theorem 2b).**
Under `S.IsAsymptoticCutCell`, for `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`, eventually as `α → 0⁺`,
`S.unboundedSubspace α r` is invariant under `Matrix.toEuclideanCLM (S.matrix α)` and equals the
supremum of all generalized eigenspaces of `Matrix.toEuclideanCLM (S.matrix α)` with eigenvalues
`‖z‖ ≥ r * α ^ (-p)`. -/
theorem unboundedSubspace_invariant_and_eq_iSup_maxGenEigenspace (hS : S.IsAsymptoticCutCell)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖) :
    ∀ᶠ α in 𝓝[>] 0,
      (∀ x ∈ S.unboundedSubspace α r,
        Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α) x ∈
          S.unboundedSubspace α r) ∧
      S.unboundedSubspace α r =
        ⨆ z : ℂ, ⨆ (_ : r * α ^ (-p) ≤ ‖z‖),
          Module.End.maxGenEigenspace
            (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)).toLinearMap z := by
  obtain ⟨γ, hγ⟩ := exists_roots_ofFn S.Gamma
  obtain ⟨M₀, μ, _, hsplit_ev, htend⟩ := S.exists_unboundedEigenvalues_tendsto hS hγ
  have hr_dmin : ∀ k : Fin m, r < ‖γ k‖ := fun k ↦
    hr_lt (γ k) (hγ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hμ_ev := eventually_scaled_norm_gt μ γ htend hr_dmin
  have hM₀_lt : ∀ᶠ α in 𝓝[>] 0, M₀ < r * α ^ (-p) :=
    ((tendsto_rpow_neg_nhdsGT_zero hS.p_pos).const_mul_atTop hr_pos).eventually
      (Filter.eventually_gt_atTop M₀)
  filter_upwards [self_mem_nhdsWithin, hsplit_ev, hμ_ev, hM₀_lt] with
    α (hα : 0 < α) ⟨ρ_rem, hroots, hρ_bdd⟩ hμ_R hM₀_gt
  let R : ℝ := r * α ^ (-p)
  have hR_pos : 0 < R := mul_pos hr_pos (Real.rpow_pos_of_pos hα (-p))
  have hres : Metric.sphere (0 : ℂ) R ⊆
      _root_.resolventSet ℂ
        (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    have hnot : z ∉ _root_.spectrum ℂ
        (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)) := by
      rw [mem_spectrum_toEuclideanCLM_iff_mem_roots, hroots, Multiset.mem_add]
      rintro (hzμ | hzρ)
      · rw [Multiset.mem_coe, List.mem_ofFn] at hzμ
        obtain ⟨k, rfl⟩ := hzμ
        linarith [hμ_R k]
      · exact absurd (hρ_bdd z hzρ) (not_le_of_gt (hz ▸ hM₀_gt))
    rw [_root_.spectrum.mem_iff, not_not] at hnot
    exact hnot
  have hspec := spectral_complement_of_circleRieszProjection (S.matrix α) hR_pos hres
  have hU_eq_range : S.unboundedSubspace α r =
      LinearMap.range
        (1 - ContinuousLinearMap.circleRieszProjection
          (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α))
          0 R).toLinearMap := rfl
  rw [hU_eq_range]
  exact ⟨hspec.2.1, hspec.2.2.2⟩

/-- **Spectral-gap independence of `S.unboundedSubspace` (Theorem 2c).**
For any `0 < r₁ ≤ r₂ < min_{γ ∈ spec(Γ)} ‖γ‖`, eventually as `α → 0⁺`,
`S.unboundedSubspace α r₁ = S.unboundedSubspace α r₂`. -/
theorem unboundedSubspace_eventually_eq_of_lt (hS : S.IsAsymptoticCutCell)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hr₂ : ∀ γ ∈ S.Gamma.charpoly.roots, r₂ < ‖γ‖) :
    ∀ᶠ α in 𝓝[>] 0, S.unboundedSubspace α r₁ = S.unboundedSubspace α r₂ := by
  have hr₁_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r₁ < ‖γ‖ := fun γ hγ ↦ hr₁₂.trans_lt (hr₂ γ hγ)
  have hr₂_pos : 0 < r₂ := hr₁.trans_le hr₁₂
  obtain ⟨γ, hγ⟩ := exists_roots_ofFn S.Gamma
  obtain ⟨M₀, μ, _, hsplit_ev, htend⟩ := S.exists_unboundedEigenvalues_tendsto hS hγ
  have hr₂_dmin : ∀ k : Fin m, r₂ < ‖γ k‖ := fun k ↦
    hr₂ (γ k) (hγ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hμ_ev := eventually_scaled_norm_gt μ γ htend hr₂_dmin
  have hM₀_lt : ∀ᶠ α in 𝓝[>] 0, M₀ < r₁ * α ^ (-p) :=
    ((tendsto_rpow_neg_nhdsGT_zero hS.p_pos).const_mul_atTop hr₁).eventually
      (Filter.eventually_gt_atTop M₀)
  filter_upwards [self_mem_nhdsWithin,
    S.unboundedSubspace_invariant_and_eq_iSup_maxGenEigenspace hS hr₁ hr₁_lt,
    S.unboundedSubspace_invariant_and_eq_iSup_maxGenEigenspace hS hr₂_pos hr₂,
    hsplit_ev, hμ_ev, hM₀_lt] with
    α (hα : 0 < α) ⟨_, hU₁⟩ ⟨_, hU₂⟩ ⟨ρ_rem, hroots, hρ_bdd⟩ hμ_R₂ hM₀_gt
  have hαnp_pos : 0 < α ^ (-p) := Real.rpow_pos_of_pos hα (-p)
  rw [hU₁, hU₂]
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ ?_
    by_cases hz₂ : r₂ * α ^ (-p) ≤ ‖z‖
    · exact le_iSup₂_of_le z hz₂ le_rfl
    · push Not at hz₂
      have hz_not_mem : z ∉ (S.matrix α).charpoly.roots := by
        rw [hroots, Multiset.mem_add]
        rintro (hzμ | hzρ)
        · rw [Multiset.mem_coe, List.mem_ofFn] at hzμ
          obtain ⟨k, rfl⟩ := hzμ
          linarith [hμ_R₂ k]
        · exact absurd (hρ_bdd z hzρ) (not_le_of_gt (hM₀_gt.trans_le hz))
      let T := Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)
      have hu : IsUnit (algebraMap ℂ _ z - T) := by
        have hnot : z ∉ _root_.spectrum ℂ T :=
          (mem_spectrum_toEuclideanCLM_iff_mem_roots (S.matrix α) z).not.mpr hz_not_mem
        rw [_root_.spectrum.mem_iff, not_not] at hnot
        exact hnot
      let ui : EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m ⊕ Fin n) :=
        -((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _)
      have hui_comp : ui.toLinearMap ∘ₗ (T.toLinearMap - z • 1) = LinearMap.id := by
        refine LinearMap.ext fun x ↦ ?_
        have hmul : ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _) * (algebraMap ℂ _ z - T) = 1 := by
          simpa only [IsUnit.unit_spec] using hu.unit.inv_mul
        have h1 := congrArg (fun f : EuclideanSpace ℂ (Fin m ⊕ Fin n) →L[ℂ]
            EuclideanSpace ℂ (Fin m ⊕ Fin n) ↦ f x) hmul
        change ((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _) (z • x - T x) = x at h1
        change -(((hu.unit⁻¹ : (_ →L[ℂ] _)ˣ) : _ →L[ℂ] _) (T x - z • x)) = x
        rw [← neg_sub (z • x) (T x), map_neg, neg_neg, h1]
      have hgen_bot : Module.End.maxGenEigenspace T.toLinearMap z = ⊥ := by
        rw [eq_bot_iff]
        intro v hv
        rw [Module.End.mem_maxGenEigenspace] at hv
        obtain ⟨k, hk⟩ := hv
        rw [Submodule.mem_bot]
        change ((T.toLinearMap - z • 1) ^ k) v = 0 at hk
        induction k generalizing v with
        | zero => simpa using hk
        | succ k ih =>
          have hv_eq : v = ui ((T.toLinearMap - z • 1) v) := by
            simpa using (LinearMap.congr_fun hui_comp v).symm
          have h0 : (T.toLinearMap - z • 1) v = 0 := by
            apply ih
            rw [← mul_apply_eq_comp, ← pow_succ]
            exact hk
          rw [hv_eq, h0, map_zero]
      rw [hgen_bot]
      exact bot_le
  · refine iSup₂_le fun z hz ↦ ?_
    exact le_iSup₂_of_le z ((mul_le_mul_of_nonneg_right hr₁₂ hαnp_pos.le).trans hz) le_rfl

/-- **Internal eigenspace direct-sum decomposition of `S.unboundedSubspace` (Corollary 1).**
If `S.IsAsymptoticCutCell`, `0 < r < min_{γ ∈ spec(Γ)} ‖γ‖`, and `γ : Fin m → ℂ` is an injective
enumeration of `S.Gamma.charpoly.roots`, then there exist eigenvalue branches `μ : ℝ → Fin m → ℂ`
converging to `-γ` after scaling by `α ^ p` such that eventually as `α → 0⁺`,
`S.unboundedSubspace α r` is the internal direct sum of the corresponding `m` eigenspaces. -/
theorem directSum_isInternal_unboundedSubspace_eventually (hS : S.IsAsymptoticCutCell)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : ∀ γ ∈ S.Gamma.charpoly.roots, r < ‖γ‖)
    {γ : Fin m → ℂ} (hγ_inj : Function.Injective γ)
    (hγ : Multiset.ofList (List.ofFn γ) = S.Gamma.charpoly.roots) :
    ∃ μ : ℝ → Fin m → ℂ,
      (∀ k : Fin m, Filter.Tendsto (fun α : ℝ ↦ ((α ^ p : ℝ) : ℂ) * μ α k)
        (𝓝[>] 0) (𝓝 (-γ k))) ∧
      ∀ᶠ α in 𝓝[>] 0,
        DirectSum.IsInternal (fun k : Fin m ↦
          Submodule.comap (S.unboundedSubspace α r).subtype
            (Module.End.eigenspace
              (Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ)
                (S.matrix α)).toLinearMap (μ α k))) := by
  obtain ⟨M₀, μ, _, hsplit_ev, htend⟩ := S.exists_unboundedEigenvalues_tendsto hS hγ
  refine ⟨μ, htend, ?_⟩
  let S_diff : Finset (Fin m × Fin m) := Finset.univ.filter (fun q ↦ q.1 ≠ q.2)
  obtain ⟨δ_sep, hδ_sep_pos, hsep⟩ :
      ∃ δ_sep > 0, ∀ i j : Fin m, i ≠ j → 2 * δ_sep ≤ ‖γ i - γ j‖ := by
    by_cases hne : S_diff.Nonempty
    · let dmin := S_diff.inf' hne (fun q ↦ ‖γ q.1 - γ q.2‖)
      have hdmin_pos : 0 < dmin := by
        rw [Finset.lt_inf'_iff]
        rintro ⟨i, j⟩ hij
        rw [Finset.mem_filter] at hij
        exact norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hij.2 (hγ_inj h)))
      refine ⟨dmin / 2, half_pos hdmin_pos, fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hle : dmin ≤ ‖γ i - γ j‖ := Finset.inf'_le (fun q ↦ ‖γ q.1 - γ q.2‖) hmem
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun i j hij ↦ ?_⟩
      have hmem : (i, j) ∈ S_diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      rw [hne] at hmem
      exact absurd hmem (Finset.notMem_empty _)
  have hr_dmin : ∀ k : Fin m, r < ‖γ k‖ := fun k ↦
    hr_lt (γ k) (hγ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))
  have hμ_ev := eventually_scaled_norm_gt μ γ htend hr_dmin
  have hμ_close : ∀ k : Fin m, ∀ᶠ α in 𝓝[>] 0,
      ‖((α ^ p : ℝ) : ℂ) * μ α k - (-γ k)‖ < δ_sep := fun k ↦ by
    simpa only [Complex.dist_eq] using
      (htend k).eventually (Metric.ball_mem_nhds (-γ k) hδ_sep_pos)
  filter_upwards [self_mem_nhdsWithin, hsplit_ev,
    S.finrank_unboundedSubspace_eventually_eq hS hr_pos hr_lt,
    S.unboundedSubspace_invariant_and_eq_iSup_maxGenEigenspace hS hr_pos hr_lt,
    hμ_ev, Filter.eventually_all.mpr hμ_close] with
    α (_ : 0 < α) ⟨ρ_rem, hroots, _⟩ hfin ⟨_, hU_eq⟩ hμ_R hμ_ball
  let T := Matrix.toEuclideanCLM (n := Fin m ⊕ Fin n) (𝕜 := ℂ) (S.matrix α)
  let U := S.unboundedSubspace α r
  have hμ_inj : Function.Injective (μ α) := by
    intro i j hij
    by_contra hij_ne
    have h1 := hμ_ball i
    have h2 := hμ_ball j
    rw [hij] at h1
    have hdiff : ‖(-γ j) - (-γ i)‖ < 2 * δ_sep := by
      calc ‖(-γ j) - (-γ i)‖
          = ‖(((α ^ p : ℝ) : ℂ) * μ α j - (-γ i)) - (((α ^ p : ℝ) : ℂ) * μ α j - (-γ j))‖ := by
            ring_nf
        _ ≤ ‖((α ^ p : ℝ) : ℂ) * μ α j - (-γ i)‖ + ‖((α ^ p : ℝ) : ℂ) * μ α j - (-γ j)‖ :=
            norm_sub_le _ _
        _ < δ_sep + δ_sep := add_lt_add h1 h2
        _ = 2 * δ_sep := by ring
    rw [neg_sub_neg] at hdiff
    linarith [hsep i j hij_ne]
  have heig_le_U : ∀ k : Fin m, Module.End.eigenspace T.toLinearMap (μ α k) ≤ U := fun k ↦ by
    refine (Module.End.eigenspace_le_maxGenEigenspace).trans ?_
    rw [show U = S.unboundedSubspace α r from rfl, hU_eq]
    exact le_iSup₂_of_le (μ α k) (hμ_R k).le le_rfl
  have heig_indep : iSupIndep (fun k : Fin m ↦ Module.End.eigenspace T.toLinearMap (μ α k)) :=
    (Module.End.eigenspaces_iSupIndep T.toLinearMap).comp hμ_inj
  have heig_vec : ∀ k : Fin m, ∃ v ∈ Module.End.eigenspace T.toLinearMap (μ α k), v ≠ 0 := by
    intro k
    have hroot : (S.matrix α).charpoly.IsRoot (μ α k) :=
      (Polynomial.mem_roots (S.matrix α).charpoly_monic.ne_zero).mp
        (hroots ▸ Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨k, rfl⟩))))
    have hroot_clm : Polynomial.IsRoot T.toLinearMap.charpoly (μ α k) := by
      rw [Matrix.charpoly_toEuclideanCLM_eq (S.matrix α)]
      exact hroot
    obtain ⟨v, hv_eig⟩ :=
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly T.toLinearMap (μ α k)).mpr
        hroot_clm).exists_hasEigenvector
    exact ⟨v, Module.End.mem_eigenspace_iff.mpr (Module.End.mem_genEigenspace_one.mp hv_eig.1),
      hv_eig.2⟩
  let V : Fin m → Submodule ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin n)) :=
    fun k ↦ Module.End.eigenspace T.toLinearMap (μ α k)
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin m ⊕ Fin n)) := ⨆ k : Fin m, V k
  have hW_le_U : W ≤ U := iSup_le heig_le_U
  have hsup_eq_U : W = U := by
    apply Submodule.eq_of_le_of_finrank_eq hW_le_U
    choose v hv_mem hv_ne using heig_vec
    have hv_indep : LinearIndependent ℂ v := heig_indep.linearIndependent _ hv_mem hv_ne
    have hv_indep_W : LinearIndependent ℂ
        (fun k : Fin m ↦ (⟨v k, (le_iSup V k) (hv_mem k)⟩ : W)) := by
      rw [linearIndependent_iff'] at hv_indep ⊢
      intro s g hsum k hk
      exact hv_indep s g (by simpa using congrArg Subtype.val hsum) k hk
    have hfin_ge : m ≤ Module.finrank ℂ W := by
      simpa using hv_indep_W.fintype_card_le_finrank
    have hU_m : Module.finrank ℂ U = m := hfin
    have hfin_le : Module.finrank ℂ W ≤ Module.finrank ℂ U := Submodule.finrank_mono hW_le_U
    omega
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · intro i
    rw [disjoint_iff_inf_le]
    rintro ⟨x, hxU⟩ ⟨hxi, hx_sup⟩
    have hx_sup' : x ∈ ⨆ (j : Fin m) (_ : j ≠ i), V j := by
      have hle : (⨆ (j : Fin m) (_ : j ≠ i), Submodule.comap U.subtype (V j)) ≤
          Submodule.comap U.subtype (⨆ (j : Fin m) (_ : j ≠ i), V j) :=
        iSup₂_le fun j hj ↦ Submodule.comap_mono
          (le_iSup₂ (f := fun (j : Fin m) (_ : j ≠ i) ↦ V j) j hj)
      exact hle hx_sup
    have hx0 : x = 0 := (Submodule.mem_bot (R := ℂ)).mp
      ((disjoint_iff_inf_le.mp (heig_indep i)) ⟨hxi, hx_sup'⟩)
    exact (Submodule.mem_bot (R := ℂ)).mpr (Subtype.ext hx0)
  · rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hx_sup : x ∈ W := hsup_eq_U ▸ hx
    rw [Submodule.mem_iSup_iff_exists_finsupp] at hx_sup ⊢
    obtain ⟨f, hf_mem, rfl⟩ := hx_sup
    let g : Fin m → U := fun k ↦ ⟨f k, heig_le_U k (hf_mem k)⟩
    refine ⟨Finsupp.equivFunOnFinite.symm g, fun k ↦ hf_mem k, Subtype.ext ?_⟩
    have hR : (⟨f.sum fun _i xi ↦ xi, hx⟩ : U).val = ∑ i : Fin m, f i :=
      Finsupp.sum_fintype f (fun _ xi ↦ xi) (fun _ ↦ rfl)
    rw [hR, Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm g) (fun _ xi ↦ xi) (fun _ ↦ rfl),
      Submodule.coe_sum]
    rfl

end SubspaceTheorems

end SingularBlockFamily

end Matrix

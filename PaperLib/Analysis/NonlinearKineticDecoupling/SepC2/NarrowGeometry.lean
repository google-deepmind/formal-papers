module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.InterpSlicing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Narrow Hyperplane Geometry and Base Cases

Geometric splitting lemmas and foundational tools used in the proof of the narrow-hyperplane
decoupling estimate `MeasureTheory.narrowHyperplane_decoupling` (in `NarrowHyperplane.lean`) for
the `(k + 1)`-dimensional model phase `modelPhase η σ`.

## Main declarations

- Sign involution and orthogonal splittings: `MeasureTheory.diagSignLM`,
  `MeasureTheory.diagSignLM_apply`, `MeasureTheory.diagSignLM_self`,
  `MeasureTheory.inner_diagSignLM`, `MeasureTheory.inner_diagSignLM_self`,
  `MeasureTheory.norm_diagSignLM`, `MeasureTheory.exists_involution_eigenbasis`,
  `MeasureTheory.exists_eigenvector_splitting`, `MeasureTheory.exists_null_plane_splitting`.
- Tail projections, narrow inner-product and packing bounds: `MeasureTheory.critExp_anti`,
  `MeasureTheory.critExp_one`, `MeasureTheory.modelTail`, `MeasureTheory.modelTail_apply`,
  `MeasureTheory.capTail`, `MeasureTheory.capTail_apply`,
  `MeasureTheory.modelTail_eq_capTail_horiz`, `MeasureTheory.norm_sq_decomp_head_tail_last`,
  `MeasureTheory.inner_modelRawNormal_eq`, `MeasureTheory.abs_le_two_of_mem_partialCubeTiling`,
  `MeasureTheory.norm_capTail_le_of_mem_partialCubeTiling`, `MeasureTheory.narrow_inner_bound`,
  `MeasureTheory.card_subset_box_le`, `MeasureTheory.narrow_small_K`.
- Repartitioning, refinement, and base cases: `MeasureTheory.flat_slab_repartition`,
  `MeasureTheory.backward_cube_refinement_decoupling`, `MeasureTheory.narrow_k0_decoupling`,
  `MeasureTheory.narrow_k1_decoupling`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Diagonal Sign Involution and Orthogonal Splittings -/

section SignInvolution

/-- Diagonal linear map `x ↦ (σ_j x_j)_j` on `ℝ^k` (an involution when `σ` is a sign tuple). -/
noncomputable def diagSignLM {k : ℕ} (σ : Fin k → ℝ) :
    EuclideanSpace ℝ (Fin k) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun x := WithLp.toLp 2 (fun j : Fin k ↦ σ j * x j)
  map_add' x y := by ext j; simp [mul_add]
  map_smul' r x := by ext j; simp; ring

/-- Coordinatewise evaluation of `diagSignLM σ` at index `j`. -/
@[simp]
lemma diagSignLM_apply {k : ℕ} (σ : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    diagSignLM σ x j = σ j * x j := rfl

/-- For a sign tuple `σ`, `diagSignLM σ` is an involution on `ℝ^k`. -/
lemma diagSignLM_self {k : ℕ} {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (x : EuclideanSpace ℝ (Fin k)) :
    diagSignLM σ (diagSignLM σ x) = x := by
  ext j
  simp [diagSignLM_apply, ← mul_assoc, hσ.mul_self j]

/-- `diagSignLM σ` is self-adjoint with respect to the Euclidean inner product on `ℝ^k`. -/
lemma inner_diagSignLM {k : ℕ} (σ : Fin k → ℝ) (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪diagSignLM σ x, y⟫ = ⟪x, diagSignLM σ y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagSignLM_apply]
  ring

/-- The quadratic form `⟪diagSignLM σ x, x⟫` equals `∑ j, σ j * (x j) ^ 2`. -/
lemma inner_diagSignLM_self {k : ℕ} (σ : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    ⟪diagSignLM σ x, x⟫ = ∑ j : Fin k, σ j * (x j) ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, diagSignLM_apply]
  ring

/-- For a sign tuple `σ`, `diagSignLM σ` preserves the Euclidean norm on `ℝ^k`. -/
lemma norm_diagSignLM {k : ℕ} {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖diagSignLM σ x‖ = ‖x‖ := by
  have hsq : ‖diagSignLM σ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_diagSignLM,
      diagSignLM_self hσ]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Any `diagSignLM σ`-invariant subspace `W ⊆ ℝ^k` of dimension `m` admits an orthonormal
eigenbasis for `diagSignLM σ` with eigenvalues `τ_j ∈ {±1}`. -/
lemma exists_involution_eigenbasis {k : ℕ} {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
    (hW_inv : ∀ x ∈ W, diagSignLM σ x ∈ W) {m : ℕ} (hdim : Module.finrank ℝ W = m) :
    ∃ (e : Fin m → EuclideanSpace ℝ (Fin k)) (τ : Fin m → ℝ),
      (∀ j, e j ∈ W) ∧ Orthonormal ℝ e ∧ IsSignTuple τ ∧
      (∀ j, diagSignLM σ (e j) = τ j • e j) ∧
      (∀ x ∈ W, x = ∑ j : Fin m, ⟪e j, x⟫ • e j) := by
  let D := diagSignLM σ
  let Wp : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := W ⊓ LinearMap.ker (D - LinearMap.id)
  let Wm : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := W ⊓ LinearMap.ker (D + LinearMap.id)
  have hmem_p : ∀ x, x ∈ Wp ↔ x ∈ W ∧ D x = x := fun x ↦ by
    simp [Wp, LinearMap.mem_ker, sub_eq_zero]
  have hmem_m : ∀ x, x ∈ Wm ↔ x ∈ W ∧ D x = -x := fun x ↦ by
    simp [Wm, LinearMap.mem_ker, add_eq_zero_iff_eq_neg]
  have hdecomp : ∀ x ∈ W,
      (1 / 2 : ℝ) • (x + D x) ∈ Wp ∧ (1 / 2 : ℝ) • (x - D x) ∈ Wm ∧
      (1 / 2 : ℝ) • (x + D x) + (1 / 2 : ℝ) • (x - D x) = x := fun x hx ↦ by
    have hDx : D x ∈ W := hW_inv x hx
    have hD2 : D (D x) = x := diagSignLM_self hσ x
    refine ⟨(hmem_p _).mpr ⟨W.smul_mem _ (W.add_mem hx hDx), ?_⟩,
      (hmem_m _).mpr ⟨W.smul_mem _ (W.sub_mem hx hDx), ?_⟩, ?_⟩
    · rw [map_smul, map_add, hD2, add_comm]
    · rw [map_smul, map_sub, hD2, ← smul_neg, neg_sub]
    · rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]; norm_num
  have hsup : Wp ⊔ Wm = W := by
    refine le_antisymm (sup_le inf_le_left inf_le_left) fun x hx ↦ ?_
    obtain ⟨hp, hm, heq⟩ := hdecomp x hx
    rw [← heq]
    exact Submodule.add_mem_sup hp hm
  have hinf : Wp ⊓ Wm = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hp := (hmem_p x).mp hx.1
    have hm := (hmem_m x).mp hx.2
    have h2 : (2 : ℝ) • x = 0 := by
      have : x + x = 0 := by
        calc x + x = D x + x := by rw [hp.2]
          _ = -x + x := by rw [hm.2]
          _ = 0 := neg_add_cancel x
      rwa [two_smul]
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have horth : ∀ x ∈ Wp, ∀ y ∈ Wm, ⟪x, y⟫ = 0 := fun x hx y hy ↦ by
    have h1 : ⟪x, y⟫ = -⟪x, y⟫ := by
      calc ⟪x, y⟫ = ⟪D x, y⟫ := by rw [((hmem_p x).mp hx).2]
        _ = ⟪x, D y⟫ := inner_diagSignLM σ x y
        _ = ⟪x, -y⟫ := by rw [((hmem_m y).mp hy).2]
        _ = -⟪x, y⟫ := inner_neg_right x y
    linarith
  have hfr : Module.finrank ℝ Wp + Module.finrank ℝ Wm = m := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wp Wm
    rw [hsup, hinf, finrank_bot, add_zero, hdim] at h1
    exact h1.symm
  let bp := stdOrthonormalBasis ℝ Wp
  let bm := stdOrthonormalBasis ℝ Wm
  let mp : ℕ := Module.finrank ℝ Wp
  let mm : ℕ := Module.finrank ℝ Wm
  let eqv : Fin m ≃ Fin (mp + mm) := finCongr hfr.symm
  let e_raw : Fin (mp + mm) → EuclideanSpace ℝ (Fin k) :=
    Fin.addCases (fun i ↦ (bp i : EuclideanSpace ℝ (Fin k)))
      (fun j ↦ (bm j : EuclideanSpace ℝ (Fin k)))
  let τ_raw : Fin (mp + mm) → ℝ := Fin.addCases (fun _ ↦ (1 : ℝ)) (fun _ ↦ (-1 : ℝ))
  refine ⟨e_raw ∘ eqv, τ_raw ∘ eqv, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change e_raw (eqv j) ∈ W
    generalize eqv j = u
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
    · simpa [e_raw] using ((hmem_p _).mp (bp i).property).1
    · simpa [e_raw] using ((hmem_m _).mp (bm i).property).1
  · rw [orthonormal_iff_ite]
    intro a b
    have hraw : ∀ u v : Fin (mp + mm), ⟪e_raw u, e_raw v⟫ = if u = v then 1 else 0 := by
      intro u v
      refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) u <;>
        refine Fin.addCases (fun i₂ ↦ ?_) (fun j₂ ↦ ?_) v
      · simp only [e_raw, Fin.addCases_left, Fin.castAdd_inj]
        exact (orthonormal_iff_ite.mp bp.orthonormal) i₁ i₂
      · have hne : Fin.castAdd mm i₁ ≠ Fin.natAdd mp j₂ := fun h ↦ by
          have := congr_arg Fin.val h; simp at this; omega
        simp only [e_raw, Fin.addCases_left, Fin.addCases_right, hne, ↓reduceIte]
        exact horth _ (bp i₁).property _ (bm j₂).property
      · have hne : Fin.natAdd mp j₁ ≠ Fin.castAdd mm i₂ := fun h ↦ by
          have := congr_arg Fin.val h; simp at this; omega
        simp only [e_raw, Fin.addCases_left, Fin.addCases_right, hne, ↓reduceIte]
        rw [real_inner_comm]
        exact horth _ (bp i₂).property _ (bm j₁).property
      · simp only [e_raw, Fin.addCases_right, Fin.natAdd_inj]
        exact (orthonormal_iff_ite.mp bm.orthonormal) j₁ j₂
    simpa [Function.comp, eqv.injective.eq_iff] using hraw (eqv a) (eqv b)
  · intro j
    change τ_raw (eqv j) = 1 ∨ τ_raw (eqv j) = -1
    generalize eqv j = u
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
    · left; simp [τ_raw]
    · right; simp [τ_raw]
  · intro j
    change diagSignLM σ (e_raw (eqv j)) = (τ_raw (eqv j)) • e_raw (eqv j)
    generalize eqv j = u
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) u
    · simp only [e_raw, τ_raw, Fin.addCases_left, one_smul]
      exact ((hmem_p _).mp (bp i).property).2
    · simp only [e_raw, τ_raw, Fin.addCases_right, neg_smul, one_smul]
      exact ((hmem_m _).mp (bm i).property).2
  · intro x hx
    obtain ⟨hxp, hxm, hsum_x⟩ := hdecomp x hx
    set xp : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • (x + D x)
    set xm : EuclideanSpace ℝ (Fin k) := (1 / 2 : ℝ) • (x - D x)
    have hreidx : ∑ j : Fin m, ⟪e_raw (eqv j), x⟫ • e_raw (eqv j) =
        ∑ u : Fin (mp + mm), ⟪e_raw u, x⟫ • e_raw u :=
      Equiv.sum_comp eqv (fun u ↦ ⟪e_raw u, x⟫ • e_raw u)
    rw [Function.comp_def, hreidx, Fin.sum_univ_add]
    have hp_sum : ∑ i : Fin mp, ⟪e_raw (Fin.castAdd mm i), x⟫ • e_raw (Fin.castAdd mm i) = xp := by
      have h1 : ∀ i : Fin mp, ⟪(bp i : EuclideanSpace ℝ (Fin k)), x⟫ =
          ⟪bp i, (⟨xp, hxp⟩ : Wp)⟫ := fun i ↦ by
        rw [← hsum_x, inner_add_right, horth _ (bp i).property _ hxm, add_zero]
        rfl
      have h2 := congr_arg Subtype.val (bp.sum_repr' ⟨xp, hxp⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h2
      simpa [e_raw, h1] using h2
    have hm_sum : ∑ j : Fin mm, ⟪e_raw (Fin.natAdd mp j), x⟫ • e_raw (Fin.natAdd mp j) = xm := by
      have h1 : ∀ j : Fin mm, ⟪(bm j : EuclideanSpace ℝ (Fin k)), x⟫ =
          ⟪bm j, (⟨xm, hxm⟩ : Wm)⟫ := fun j ↦ by
        rw [← hsum_x, inner_add_right, real_inner_comm xp (bm j : _),
          horth _ hxp _ (bm j).property, zero_add]
        rfl
      have h2 := congr_arg Subtype.val (bm.sum_repr' ⟨xm, hxm⟩)
      simp only [Submodule.coe_sum, SetLike.val_smul] at h2
      simpa [e_raw, h1] using h2
    rw [hp_sum, hm_sum, hsum_x]

/-- Eigenvector splitting for `diagSignLM σ`: if `v ≠ 0` satisfies `diagSignLM σ v = s_eig • v`,
then `b₁ = ‖v‖⁻¹ • v` extends to an eigenbasis `{b₁, e_0, ..., e_{d-1}}` diagonalizing the
quadratic form `(1/2) ∑ σ_i x_i^2`. -/
lemma exists_eigenvector_splitting {d : ℕ} {σ : Fin (d + 1) → ℝ} (hσ : IsSignTuple σ)
    {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ≠ 0) {s_eig : ℝ}
    (heig : diagSignLM σ v = s_eig • v) :
    ∃ (b₁ : EuclideanSpace ℝ (Fin (d + 1))) (e : Fin d → EuclideanSpace ℝ (Fin (d + 1)))
      (τ : Fin d → ℝ),
      ‖b₁‖ = 1 ∧ Orthonormal ℝ e ∧ (∀ j, ⟪b₁, e j⟫ = 0) ∧ IsSignTuple τ ∧
      (∀ x, x = ⟪b₁, x⟫ • b₁ + ∑ j : Fin d, ⟪e j, x⟫ • e j) ∧
      (∀ x, ⟪diagSignLM σ v, x⟫ = (s_eig * ‖v‖) * ⟪b₁, x⟫) ∧
      (∀ x, (1 / 2 : ℝ) * ∑ i : Fin (d + 1), σ i * (x i) ^ 2 =
        (1 / 2 : ℝ) * s_eig * ⟪b₁, x⟫ ^ 2 +
          (1 / 2 : ℝ) * ∑ j : Fin d, τ j * ⟪e j, x⟫ ^ 2) := by
  let b₁ : EuclideanSpace ℝ (Fin (d + 1)) := ‖v‖⁻¹ • v
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hb₁_norm : ‖b₁‖ = 1 := by
    simp [b₁, norm_smul, inv_mul_cancel₀ hnv.ne']
  have hb₁_ne : b₁ ≠ 0 := by intro h; rw [h, norm_zero] at hb₁_norm; norm_num at hb₁_norm
  have hb₁_eig : diagSignLM σ b₁ = s_eig • b₁ := by
    dsimp [b₁]; rw [map_smul, heig, smul_comm]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Submodule.span ℝ {b₁}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := Lᗮ
  have hmem_W : ∀ x, x ∈ W ↔ ⟪b₁, x⟫ = 0 := fun x ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  have hW_inv : ∀ x ∈ W, diagSignLM σ x ∈ W := fun x hx ↦ by
    rw [hmem_W] at hx ⊢
    rw [← inner_diagSignLM, hb₁_eig, inner_smul_left, hx, mul_zero]
  have hdim_W : Module.finrank ℝ W = d := by
    have h1 := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_span_singleton hb₁_ne, finrank_euclideanSpace_fin] at h1
    change 1 + Module.finrank ℝ W = d + 1 at h1
    omega
  obtain ⟨e, τ, heW, he_on, hτ, he_eig, hW_exp⟩ :=
    exists_involution_eigenbasis hσ W hW_inv hdim_W
  have horth_b₁ : ∀ j, ⟪b₁, e j⟫ = 0 := fun j ↦ (hmem_W _).mp (heW j)
  have hexp : ∀ x, x = ⟪b₁, x⟫ • b₁ + ∑ j : Fin d, ⟪e j, x⟫ • e j := fun x ↦ by
    let w := x - ⟪b₁, x⟫ • b₁
    have hwW : w ∈ W := by
      rw [hmem_W]
      simp [w, inner_sub_right, inner_smul_right, hb₁_norm]
    have hw_exp := hW_exp w hwW
    have hcoeff : ∀ j, ⟪e j, w⟫ = ⟪e j, x⟫ := fun j ↦ by
      simp [w, inner_sub_right, inner_smul_right, real_inner_comm b₁ (e j), horth_b₁ j]
    have hsum : ∑ j : Fin d, ⟪e j, x⟫ • e j = w := by
      rw [hw_exp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
    dsimp [w] at hsum; rw [hsum]; abel
  refine ⟨b₁, e, τ, hb₁_norm, he_on, horth_b₁, hτ, hexp, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hv_eq : v = ‖v‖ • b₁ := by simp [b₁, smul_smul, mul_inv_cancel₀ hnv.ne']
    rw [heig]
    conv_lhs => rw [hv_eq]
    rw [smul_smul, inner_smul_left]
    simp
  · rw [← inner_diagSignLM_self]
    have hDx : diagSignLM σ x =
        (s_eig * ⟪b₁, x⟫) • b₁ + ∑ j : Fin d, (τ j * ⟪e j, x⟫) • e j := by
      conv_lhs => rw [hexp x]
      rw [map_add, map_smul, hb₁_eig, smul_smul, mul_comm (⟪b₁, x⟫) s_eig, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, he_eig j, smul_smul, mul_comm (⟪e j, x⟫) (τ j)]
    have hinner : ⟪diagSignLM σ x, x⟫ =
        s_eig * ⟪b₁, x⟫ ^ 2 + ∑ j : Fin d, τ j * ⟪e j, x⟫ ^ 2 := by
      rw [hDx, inner_add_left, inner_smul_left, sum_inner]
      simp only [conj_trivial, inner_smul_left]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hinner]; ring

/-- Null-plane splitting for `diagSignLM σ`: if `v ≠ 0` is not an eigenvector of `diagSignLM σ`
(`diagSignLM σ v ≠ v` and `diagSignLM σ v ≠ -v`), then `ℝ^{m + 2}` admits an orthonormal basis
`{n₁, n₂, e_0, ..., e_{m-1}}`, a sign tuple `τ : Fin m → ℝ`, and `α, β ∈ ℝ` with `1 / 2 ≤ |α|`
and `|α|, |β| ≤ 1` such that `⟪diagSignLM σ v, x⟫ = ‖v‖ * (α * ⟪n₁, x⟫ + β * ⟪n₂, x⟫)` and
`(1 / 2) * ∑ σ_i x_i ^ 2 = ⟪n₁, x⟫ * ⟪n₂, x⟫ + (1 / 2) * ∑ τ_j * ⟪e_j, x⟫ ^ 2`. -/
lemma exists_null_plane_splitting {m : ℕ} {σ : Fin (m + 2) → ℝ} (hσ : IsSignTuple σ)
    {v : EuclideanSpace ℝ (Fin (m + 2))} (hv : v ≠ 0)
    (hne_pos : diagSignLM σ v ≠ v) (hne_neg : diagSignLM σ v ≠ -v) :
    ∃ (n₁ n₂ : EuclideanSpace ℝ (Fin (m + 2)))
      (e : Fin m → EuclideanSpace ℝ (Fin (m + 2))) (τ : Fin m → ℝ) (α β : ℝ),
      ‖n₁‖ = 1 ∧ ‖n₂‖ = 1 ∧ ⟪n₁, n₂⟫ = 0 ∧
      Orthonormal ℝ e ∧ (∀ j, ⟪n₁, e j⟫ = 0) ∧ (∀ j, ⟪n₂, e j⟫ = 0) ∧
      IsSignTuple τ ∧ (1 / 2 : ℝ) ≤ |α| ∧ |α| ≤ 1 ∧ |β| ≤ 1 ∧
      (∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j) ∧
      (∀ x, ⟪diagSignLM σ v, x⟫ = ‖v‖ * (α * ⟪n₁, x⟫ + β * ⟪n₂, x⟫)) ∧
      (∀ x, (1 / 2 : ℝ) * ∑ i : Fin (m + 2), σ i * (x i) ^ 2 =
        ⟪n₁, x⟫ * ⟪n₂, x⟫ + (1 / 2 : ℝ) * ∑ j : Fin m, τ j * ⟪e j, x⟫ ^ 2) := by
  let D := diagSignLM σ
  have hvp_ne : v + D v ≠ 0 := fun h ↦ hne_neg (eq_neg_of_add_eq_zero_right h)
  have hvm_ne : v - D v ≠ 0 := fun h ↦ hne_pos (sub_eq_zero.mp h).symm
  have hnvp : 0 < ‖v + D v‖ := norm_pos_iff.mpr hvp_ne
  have hnvm : 0 < ‖v - D v‖ := norm_pos_iff.mpr hvm_ne
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let qp : EuclideanSpace ℝ (Fin (m + 2)) := ‖v + D v‖⁻¹ • (v + D v)
  let qm : EuclideanSpace ℝ (Fin (m + 2)) := ‖v - D v‖⁻¹ • (v - D v)
  have hqp_norm : ‖qp‖ = 1 := by
    dsimp [qp]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnvp.ne']
  have hqm_norm : ‖qm‖ = 1 := by
    dsimp [qm]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnvm.ne']
  have hD_qp : D qp = qp := by
    dsimp [D, qp]; rw [map_smul, map_add, diagSignLM_self hσ, add_comm ((diagSignLM σ) v) v]
  have hD_qm : D qm = -qm := by
    dsimp [D, qm]; rw [map_smul, map_sub, diagSignLM_self hσ, ← smul_neg, neg_sub]
  have hqp_qm : ⟪qp, qm⟫ = 0 := by
    have h1 : ⟪qp, qm⟫ = -⟪qp, qm⟫ := by
      calc ⟪qp, qm⟫ = ⟪D qp, qm⟫ := by rw [hD_qp]
        _ = ⟪qp, D qm⟫ := inner_diagSignLM σ qp qm
        _ = ⟪qp, -qm⟫ := by rw [hD_qm]
        _ = -⟪qp, qm⟫ := inner_neg_right qp qm
    linarith
  let n₁₀ : EuclideanSpace ℝ (Fin (m + 2)) := (Real.sqrt 2)⁻¹ • (qp + qm)
  let n₂₀ : EuclideanSpace ℝ (Fin (m + 2)) := (Real.sqrt 2)⁻¹ • (qp - qm)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hn₁₀_norm : ‖n₁₀‖ = 1 := by
    have hsq : ‖n₁₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [n₁₀, inner_smul_left, inner_smul_right, conj_trivial, inner_add_left,
        inner_add_right, real_inner_self_eq_norm_sq, hqp_norm, hqm_norm, hqp_qm,
        real_inner_comm qp qm]
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      field_simp [h2ne]; rw [hsq2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hn₂₀_norm : ‖n₂₀‖ = 1 := by
    have hsq : ‖n₂₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [n₂₀, inner_smul_left, inner_smul_right, conj_trivial, inner_sub_left,
        inner_sub_right, real_inner_self_eq_norm_sq, hqp_norm, hqm_norm, hqp_qm,
        real_inner_comm qp qm]
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      field_simp [h2ne]; rw [hsq2]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hn₁₀_n₂₀ : ⟪n₁₀, n₂₀⟫ = 0 := by
    simp only [n₁₀, n₂₀, inner_smul_left, inner_smul_right, conj_trivial, inner_add_left,
      inner_sub_right, real_inner_self_eq_norm_sq, hqp_norm, hqm_norm, hqp_qm,
      real_inner_comm qp qm]
    ring
  have hD_n₁₀ : D n₁₀ = n₂₀ := by
    simp only [n₁₀, n₂₀, map_smul, map_add, hD_qp, hD_qm, sub_eq_add_neg]
  have hD_n₂₀ : D n₂₀ = n₁₀ := by
    simp only [n₁₀, n₂₀, map_smul, map_sub, hD_qp, hD_qm, sub_neg_eq_add]
  have hDv_span : D v = ⟪n₁₀, D v⟫ • n₁₀ + ⟪n₂₀, D v⟫ • n₂₀ := by
    have hDv_q : D v = (1 / 2 * ‖v + D v‖) • qp + (-(1 / 2 * ‖v - D v‖)) • qm := by
      simp only [qp, qm, smul_smul]
      rw [mul_assoc, mul_inv_cancel₀ hnvp.ne', mul_one, neg_mul, mul_assoc,
        mul_inv_cancel₀ hnvm.ne', mul_one]
      rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
      have hsub : v + D v - (v - D v) = (2 : ℝ) • D v := by rw [two_smul]; abel
      rw [hsub, smul_smul]; norm_num
    have hqp_n : qp = (Real.sqrt 2 / 2) • (n₁₀ + n₂₀) := by
      simp only [n₁₀, n₂₀, ← smul_add, add_add_sub_cancel, smul_smul, ← two_smul ℝ qp]
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      have hc : Real.sqrt 2 / 2 * (Real.sqrt 2)⁻¹ * 2 = 1 := by field_simp [h2ne]
      rw [← mul_assoc, hc, one_smul]
    have hqm_n : qm = (Real.sqrt 2 / 2) • (n₁₀ - n₂₀) := by
      simp only [n₁₀, n₂₀, ← smul_sub, smul_smul]
      have hsub : qp + qm - (qp - qm) = (2 : ℝ) • qm := by rw [two_smul]; abel
      rw [hsub, smul_smul]
      have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      have hc : Real.sqrt 2 / 2 * (Real.sqrt 2)⁻¹ * 2 = 1 := by field_simp [h2ne]
      rw [hc, one_smul]
    have hex : ∃ a b : ℝ, D v = a • n₁₀ + b • n₂₀ := by
      rw [hDv_q, hqp_n, hqm_n, smul_smul, smul_smul, smul_add, smul_sub]
      refine ⟨1 / 2 * ‖v + D v‖ * (Real.sqrt 2 / 2) + -(1 / 2 * ‖v - D v‖) * (Real.sqrt 2 / 2),
        1 / 2 * ‖v + D v‖ * (Real.sqrt 2 / 2) - -(1 / 2 * ‖v - D v‖) * (Real.sqrt 2 / 2), ?_⟩
      module
    obtain ⟨a, b, hDv_ab⟩ := hex
    have hnn₁ : ⟪n₁₀, n₁₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₁₀_norm, one_pow]
    have hnn₂ : ⟪n₂₀, n₂₀⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hn₂₀_norm, one_pow]
    have ha : ⟪n₁₀, D v⟫ = a := by
      rw [hDv_ab, inner_add_right, inner_smul_right n₁₀ n₁₀ a, inner_smul_right n₁₀ n₂₀ b,
        hnn₁, hn₁₀_n₂₀]
      ring
    have hb : ⟪n₂₀, D v⟫ = b := by
      rw [hDv_ab, inner_add_right, inner_smul_right n₂₀ n₁₀ a, inner_smul_right n₂₀ n₂₀ b,
        hnn₂, real_inner_comm n₁₀ n₂₀, hn₁₀_n₂₀]
      ring
    rw [ha, hb, hDv_ab]
  -- Swap `n₁₀ ↔ n₂₀` if necessary so that `|⟪n₁, D v⟫| ≥ |⟪n₂, D v⟫|`.
  let swap : Bool := decide (|⟪n₁₀, D v⟫| < |⟪n₂₀, D v⟫|)
  let n₁ : EuclideanSpace ℝ (Fin (m + 2)) := if swap then n₂₀ else n₁₀
  let n₂ : EuclideanSpace ℝ (Fin (m + 2)) := if swap then n₁₀ else n₂₀
  have hn₁_norm : ‖n₁‖ = 1 := by cases h : swap <;> simp [n₁, h, hn₁₀_norm, hn₂₀_norm]
  have hn₂_norm : ‖n₂‖ = 1 := by cases h : swap <;> simp [n₂, h, hn₁₀_norm, hn₂₀_norm]
  have hn₁_n₂ : ⟪n₁, n₂⟫ = 0 := by
    cases h : swap <;> simp [n₁, n₂, h, hn₁₀_n₂₀, real_inner_comm n₁₀ n₂₀]
  have hD_n₁ : D n₁ = n₂ := by cases h : swap <;> simp [n₁, n₂, h, hD_n₁₀, hD_n₂₀]
  have hD_n₂ : D n₂ = n₁ := by cases h : swap <;> simp [n₁, n₂, h, hD_n₁₀, hD_n₂₀]
  have hDv_n : D v = ⟪n₁, D v⟫ • n₁ + ⟪n₂, D v⟫ • n₂ := by
    cases h : swap
    · simp only [n₁, n₂, h, Bool.false_eq_true, ↓reduceIte]; exact hDv_span
    · simp only [n₁, n₂, h, ↓reduceIte]; exact hDv_span.trans (add_comm _ _)
  have hge_abs : |⟪n₂, D v⟫| ≤ |⟪n₁, D v⟫| := by
    by_cases hlt : |⟪n₁₀, D v⟫| < |⟪n₂₀, D v⟫|
    · simp [n₁, n₂, swap, hlt, hlt.le]
    · simp [n₁, n₂, swap, hlt, le_of_not_gt hlt]
  let α : ℝ := ⟪n₁, D v⟫ / ‖v‖
  let β : ℝ := ⟪n₂, D v⟫ / ‖v‖
  have hαβ_sq : α ^ 2 + β ^ 2 = 1 := by
    have hDv_sq : ⟪n₁, D v⟫ ^ 2 + ⟪n₂, D v⟫ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ‖D v‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_diagSignLM hσ]
      rw [← h1, ← real_inner_self_eq_norm_sq]
      conv_rhs => rw [hDv_n]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, real_inner_self_eq_norm_sq, hn₁_norm, hn₂_norm, hn₁_n₂,
        real_inner_comm n₁ n₂]
      ring
    dsimp [α, β]
    field_simp [hnv.ne']
    exact hDv_sq
  have hα_ge : (1 / 2 : ℝ) ≤ |α| := by
    have hle : |β| ≤ |α| := by
      dsimp [α, β]
      rw [abs_div, abs_div, abs_of_pos hnv]
      exact div_le_div_of_nonneg_right hge_abs hnv.le
    have hsq_le : β ^ 2 ≤ α ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hle 2
    have hα_sq : (1 / 2 : ℝ) ^ 2 ≤ α ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp (by simpa [sq_abs] using hα_sq)
  have hα_le : |α| ≤ 1 := by
    have hsq : |α| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg β]
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  have hβ_le : |β| ≤ 1 := by
    have hsq : |β| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg α]
    exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
  let P : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2))) := Submodule.span ℝ {n₁, n₂}
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 2))) := Pᗮ
  have hmem_W : ∀ x, x ∈ W ↔ ⟪n₁, x⟫ = 0 ∧ ⟪n₂, x⟫ = 0 := fun x ↦ by
    simp only [W, P, Submodule.mem_orthogonal, Submodule.mem_span_pair]
    constructor
    · intro h
      exact ⟨h n₁ ⟨1, 0, by simp⟩, h n₂ ⟨0, 1, by simp⟩⟩
    · rintro ⟨h1, h2⟩ _ ⟨a, b, rfl⟩
      rw [inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp
  have hW_inv : ∀ x ∈ W, D x ∈ W := fun x hx ↦ by
    obtain ⟨h1, h2⟩ := (hmem_W x).mp hx
    rw [hmem_W]
    exact ⟨by rw [← inner_diagSignLM, hD_n₁, h2], by rw [← inner_diagSignLM, hD_n₂, h1]⟩
  have hdim_P : Module.finrank ℝ P = 2 := by
    let pair : Fin 2 → EuclideanSpace ℝ (Fin (m + 2)) := ![n₁, n₂]
    have hon : Orthonormal ℝ pair := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [pair, hn₁_norm, hn₂_norm, hn₁_n₂, real_inner_comm n₁ n₂]
    have hspan : Submodule.span ℝ (Set.range pair) = P := by
      congr 1; ext x
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
        pair, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨fun h ↦ h.imp Eq.symm Eq.symm, fun h ↦ h.imp Eq.symm Eq.symm⟩
    rw [← hspan, finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
  have hdim_W : Module.finrank ℝ W = m := by
    have h1 := Submodule.finrank_add_finrank_orthogonal P
    rw [hdim_P, finrank_euclideanSpace_fin] at h1
    change 2 + Module.finrank ℝ W = m + 2 at h1
    omega
  obtain ⟨e, τ, heW, he_on, hτ, he_eig, hW_exp⟩ :=
    exists_involution_eigenbasis hσ W hW_inv hdim_W
  have horth₁ : ∀ j, ⟪n₁, e j⟫ = 0 := fun j ↦ ((hmem_W _).mp (heW j)).1
  have horth₂ : ∀ j, ⟪n₂, e j⟫ = 0 := fun j ↦ ((hmem_W _).mp (heW j)).2
  have hexp : ∀ x, x = ⟪n₁, x⟫ • n₁ + ⟪n₂, x⟫ • n₂ + ∑ j : Fin m, ⟪e j, x⟫ • e j := fun x ↦ by
    let w := x - ⟪n₁, x⟫ • n₁ - ⟪n₂, x⟫ • n₂
    have hwW : w ∈ W := by
      rw [hmem_W]
      constructor
      · simp [w, inner_sub_right, inner_smul_right, hn₁_norm, hn₁_n₂]
      · simp [w, inner_sub_right, inner_smul_right, hn₂_norm, real_inner_comm n₁ n₂, hn₁_n₂]
    have hw_exp := hW_exp w hwW
    have hcoeff : ∀ j, ⟪e j, w⟫ = ⟪e j, x⟫ := fun j ↦ by
      simp [w, inner_sub_right, inner_smul_right, real_inner_comm n₁ (e j),
        real_inner_comm n₂ (e j), horth₁ j, horth₂ j]
    have hsum : ∑ j : Fin m, ⟪e j, x⟫ • e j = w := by
      rw [hw_exp]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
    dsimp [w] at hsum; rw [hsum]; abel
  refine ⟨n₁, n₂, e, τ, α, β, hn₁_norm, hn₂_norm, hn₁_n₂, he_on, horth₁, horth₂, hτ,
    hα_ge, hα_le, hβ_le, hexp, fun x ↦ ?_, fun x ↦ ?_⟩
  · conv_lhs => rw [hDv_n]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    dsimp [α, β]
    field_simp [hnv.ne']
  · rw [← inner_diagSignLM_self]
    have hDx : D x = ⟪n₁, x⟫ • n₂ + ⟪n₂, x⟫ • n₁ + ∑ j : Fin m, (τ j * ⟪e j, x⟫) • e j := by
      conv_lhs => rw [hexp x]
      rw [map_add, map_add, map_smul, map_smul, hD_n₁, hD_n₂, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, he_eig j, smul_smul, mul_comm (⟪e j, x⟫) (τ j)]
    have hinner : ⟪D x, x⟫ = 2 * (⟪n₁, x⟫ * ⟪n₂, x⟫) + ∑ j : Fin m, τ j * ⟪e j, x⟫ ^ 2 := by
      rw [hDx, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, sum_inner]
      simp only [conj_trivial, inner_smul_left]
      have hsum : ∑ j : Fin m, τ j * ⟪e j, x⟫ * ⟪e j, x⟫ = ∑ j : Fin m, τ j * ⟪e j, x⟫ ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]; ring
    rw [hinner]; ring

end SignInvolution

/-! ### Section 2: Narrow Geometry, Packing, Flat-Slab Partitioning, and Base Cases -/

section NarrowBasics

/-- The critical decoupling exponent `critExp` is antitone in the fiber dimension. -/
lemma critExp_anti {m k : ℕ} (hmk : m ≤ k) : critExp k ≤ critExp m := by
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hmk_r : (m : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hmk
  change 2 * ((k + 1 : ℝ) + 2) / (k + 1 : ℝ) ≤ 2 * ((m + 1 : ℝ) + 2) / (m + 1 : ℝ)
  rw [div_le_div_iff₀ hk_pos hm_pos]
  nlinarith

/-- In fiber dimension `k = 1`, the critical decoupling exponent equals `4`. -/
lemma critExp_one : critExp 1 = 4 := by
  have : critExp 1 = 2 * (((1 : ℕ) + 1 : ℝ) + 2) / ((1 : ℕ) + 1 : ℝ) := rfl
  rw [this]; norm_num

/-- Extracts the `k` quadratic coordinates `(ξ_1, ..., ξ_k)` from `ξ ∈ ℝ^{k + 2}`. -/
noncomputable def modelTail {k : ℕ} (ξ : EuclideanSpace ℝ (Fin (k + 2))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ ξ j.succ.castSucc)

/-- Coordinatewise evaluation of `modelTail` at index `j`. -/
@[simp]
lemma modelTail_apply {k : ℕ} (ξ : EuclideanSpace ℝ (Fin (k + 2))) (j : Fin k) :
    modelTail ξ j = ξ j.succ.castSucc := rfl

/-- Extracts the `k` quadratic coordinates `(c_1, ..., c_k)` from a cap center `c ∈ ℝ^{k + 1}`. -/
noncomputable def capTail {k : ℕ} (c : EuclideanSpace ℝ (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun j : Fin k ↦ c j.succ)

/-- Coordinatewise evaluation of `capTail` at index `j`. -/
@[simp]
lemma capTail_apply {k : ℕ} (c : EuclideanSpace ℝ (Fin (k + 1))) (j : Fin k) :
    capTail c j = c j.succ := rfl

/-- `modelTail ξ` equals `capTail` of the horizontal projection `hypersurfaceHorizProj ξ`. -/
lemma modelTail_eq_capTail_horiz {k : ℕ} (ξ : EuclideanSpace ℝ (Fin (k + 2))) :
    modelTail ξ = capTail (hypersurfaceHorizProj ξ) := by
  ext j; simp

/-- Orthogonal decomposition of `‖H‖ ^ 2` into its first, tail, and last components. -/
lemma norm_sq_decomp_head_tail_last {k : ℕ} (H : EuclideanSpace ℝ (Fin (k + 2))) :
    (H 0) ^ 2 + ‖modelTail H‖ ^ 2 + (H (Fin.last (k + 1))) ^ 2 = ‖H‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, modelTail_apply, Fin.castSucc_zero]

/-- Expands `⟪modelRawNormal η σ c, H⟫` into head, quadratic-tail, and vertical terms. -/
lemma inner_modelRawNormal_eq {k : ℕ} (η : ℝ → ℝ) (σ : Fin k → ℝ)
    (c : EuclideanSpace ℝ (Fin (k + 1))) (H : EuclideanSpace ℝ (Fin (k + 2))) :
    ⟪modelRawNormal η σ c, H⟫ =
      H 0 * deriv η (c 0) + ⟪diagSignLM σ (modelTail H), capTail c⟫ - H (Fin.last (k + 1)) := by
  rw [PiLp.inner_apply, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial, modelRawNormal_castSucc, modelRawNormal_last,
    modelGrad_zero, modelGrad_succ]
  rw [Fin.castSucc_zero, PiLp.inner_apply]
  have htail : ∑ j : Fin k, H j.succ.castSucc * (σ j * c j.succ) =
      ∑ j : Fin k, (capTail c j) * (diagSignLM σ (modelTail H) j) :=
    Finset.sum_congr rfl fun j _ ↦ by
      simp only [capTail_apply, diagSignLM_apply, modelTail_apply]; ring
  simp only [RCLike.inner_apply, conj_trivial]
  rw [htail]; ring

/-- Every tile center `c ∈ 𝓣` in a partial `r`-cube tiling satisfies `|c i| ≤ 2` coordinatewise. -/
lemma abs_le_two_of_mem_partialCubeTiling {m : ℕ} {r : ℝ}
    {𝓣 : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsPartialCubeTiling m r 𝓣)
    {c : EuclideanSpace ℝ (Fin m)} (hc : c ∈ 𝓣) (i : Fin m) :
    |c i| ≤ 2 := by
  have hc_mem : c ∈ hypersurfaceCube c r := by
    rw [mem_hypersurfaceCube_iff]; intro j; simp [div_nonneg h𝓣.1.le zero_le_two]
  exact h𝓣.2.1 c hc hc_mem i

/-- Every tile center `c ∈ 𝓣` in a partial cube tiling satisfies `‖capTail c‖ ≤ 2 * √k`. -/
lemma norm_capTail_le_of_mem_partialCubeTiling {k : ℕ} {r : ℝ}
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))} (h𝓣 : IsPartialCubeTiling (k + 1) r 𝓣)
    {c : EuclideanSpace ℝ (Fin (k + 1))} (hc : c ∈ 𝓣) :
    ‖capTail c‖ ≤ 2 * Real.sqrt (k : ℝ) := by
  have hsq : ‖capTail c‖ ^ 2 ≤ (2 * Real.sqrt (k : ℝ)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    calc ∑ j : Fin k, ‖capTail c j‖ ^ 2
        ≤ ∑ _ : Fin k, (2 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [Real.norm_eq_abs, capTail_apply]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_le_two_of_mem_partialCubeTiling h𝓣 hc j.succ) 2
      _ = 2 ^ 2 * (k : ℝ) := by simp [mul_comm]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using hsq)

/-- Narrow hyperplane inner-product bound in unnormalized coordinates. -/
lemma narrow_inner_bound {k : ℕ} {η : ℝ → ℝ} {M c_eta K C_ang : ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))} (h𝓣 : IsPartialCubeTiling (k + 1) K⁻¹ 𝓣)
    {H : EuclideanSpace ℝ (Fin (k + 2))} {c : EuclideanSpace ℝ (Fin (k + 1))} (hc : c ∈ 𝓣)
    (hnar : |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) :
    |H 0 * deriv η (c 0) + ⟪diagSignLM σ (modelTail H), capTail c⟫ - H (Fin.last (k + 1))| ≤
      (1 + 2 * (M + 1) * (k + 1 : ℝ)) * C_ang * K⁻¹ := by
  have hnorm_pos : 0 < ‖modelRawNormal η σ c‖ := norm_modelRawNormal_pos η σ c
  have hnorm_le : ‖modelRawNormal η σ c‖ ≤ 1 + 2 * (M + 1) * (k + 1 : ℝ) := by
    have h1 := norm_modelRawNormal_le hη hσ zero_le_two
      (fun i ↦ abs_le_two_of_mem_partialCubeTiling h𝓣 hc i)
    linarith
  have heq : ⟪modelRawNormal η σ c, H⟫ =
      ‖modelRawNormal η σ c‖ * ⟪modelUnitNormal η σ c, H⟫ := by
    have hraw : modelRawNormal η σ c = ‖modelRawNormal η σ c‖ • modelUnitNormal η σ c := by
      have hu : modelUnitNormal η σ c = ‖modelRawNormal η σ c‖⁻¹ • modelRawNormal η σ c := rfl
      rw [hu, smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
    conv_lhs => rw [hraw]
    rw [inner_smul_left]; simp
  rw [← inner_modelRawNormal_eq, heq, abs_mul, abs_of_pos hnorm_pos]
  calc ‖modelRawNormal η σ c‖ * |⟪modelUnitNormal η σ c, H⟫|
      ≤ (1 + 2 * (M + 1) * (k + 1 : ℝ)) * (C_ang * K⁻¹) :=
        mul_le_mul hnorm_le hnar (abs_nonneg _) (by have := hη.1; positivity)
    _ = (1 + 2 * (M + 1) * (k + 1 : ℝ)) * C_ang * K⁻¹ := by ring

/-- Packing bound for caps in a partial `r`-cube tiling contained in a box `|c i - c₀ i| ≤ R`. -/
lemma card_subset_box_le {m : ℕ} {r R : ℝ}
    {𝓣 T : Finset (EuclideanSpace ℝ (Fin m))} (h𝓣 : IsPartialCubeTiling m r 𝓣)
    (hTsub : T ⊆ 𝓣) (hR : 0 ≤ R) (c₀ : EuclideanSpace ℝ (Fin m))
    (hT : ∀ c ∈ T, ∀ i : Fin m, |c i - c₀ i| ≤ R) :
    (T.card : ℝ) ≤ (2 * R / r + 1) ^ m := by
  have h1 := h𝓣.card_filter_inter_cube_le (A := 0) (R := 2 * R) le_rfl (by linarith) c₀ T hTsub
    fun c hc ↦ ⟨c, by
      rw [mem_hypersurfaceCube_iff]; intro i; simp,
      by rw [mem_hypersurfaceCube_iff]; intro i; simpa using hT c hc i⟩
  have hdiv : (2 * R + (0 + 1) * r) / r = 2 * R / r + 1 := by
    field_simp [h𝓣.1.ne']; ring
  rwa [hdiv] at h1

/-- Trivial decoupling bound when `K ≤ K_max`. -/
lemma narrow_small_K {k : ℕ} {p ε K K_max : ℝ} (hp2 : 2 ≤ p) (hε : 0 < ε)
    (hK2 : 2 ≤ K) (hKmax : K ≤ K_max)
    {𝓣 : Finset (EuclideanSpace ℝ (Fin (k + 1)))} (h𝓣 : IsPartialCubeTiling (k + 1) K⁻¹ 𝓣)
    (f : EuclideanSpace ℝ (Fin (k + 1)) → 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)) :
    HypersurfaceDecouplingBound 𝓣 f p p
      (((4 * max 2 K_max) ^ (k + 1)) *
        K ^ ((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) + ε / 2)) := by
  have hp1 : 1 ≤ p := by linarith
  have hp_pos : 0 < p := by linarith
  have hK_pos : 0 < K := by linarith
  have htriv := hypersurfaceDecouplingBound_trivial 𝓣 f hp1
  refine hypersurfaceDecouplingBound_mono ?_ htriv
  have hcard : (𝓣.card : ℝ) ≤ (4 * max 2 K_max) ^ (k + 1) := by
    have h1 := h𝓣.card_le_four_div_pow
    rw [div_inv_eq_mul] at h1
    exact h1.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (le_max_right 2 K_max |> le_trans hKmax) (by norm_num)) _)
  have hexp_le1 : 1 - 1 / p ≤ 1 := by
    have : 0 ≤ 1 / p := by positivity
    linarith
  have hexp_nn : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp_pos).mpr hp1
    linarith
  have hcard_rpow : (𝓣.card : ℝ) ^ (1 - 1 / p) ≤ (4 * max 2 K_max) ^ (k + 1) := by
    have hbase_ge1 : (1 : ℝ) ≤ (4 * max 2 K_max) ^ (k + 1) :=
      one_le_pow₀ (by have := le_max_left (2 : ℝ) K_max; linarith)
    calc (𝓣.card : ℝ) ^ (1 - 1 / p)
        ≤ ((4 * max 2 K_max) ^ (k + 1)) ^ (1 - 1 / p) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp_nn
      _ ≤ ((4 * max 2 K_max) ^ (k + 1)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
      _ = (4 * max 2 K_max) ^ (k + 1) := Real.rpow_one _
  have hK_ge1 : (1 : ℝ) ≤ K ^ ((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) + ε / 2) := by
    have hsub : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two hp2
    exact Real.one_le_rpow (by linarith) (by positivity)
  calc (𝓣.card : ℝ) ^ (1 - 1 / p)
      ≤ (4 * max 2 K_max) ^ (k + 1) * 1 := by linarith
    _ ≤ (4 * max 2 K_max) ^ (k + 1) * K ^ ((k + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) + ε / 2) :=
        mul_le_mul_of_nonneg_left hK_ge1 (by positivity)

/-- **1D flat-slab repartitioning**: partitions `S` along a real coordinate `proj : ι → ℝ` into
width-`r` slabs spanning `[a_lo, a_hi]`, applies `flat_overlapping_slab_lp_decoupling` across
slabs, and composes with a uniform fiber bound `C_fib`. -/
lemma flat_slab_repartition {ι : Type*} {d : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1))) (hu : ‖u‖ = 1)
    {a_lo a_hi r M_w p C_fib : ℝ} (hr : 0 < r) (hMw : 1 ≤ M_w) (hp2 : 2 ≤ p)
    (S : Finset ι) (proj : ι → ℝ) (hproj : ∀ c ∈ S, a_lo ≤ proj c ∧ proj c ≤ a_hi)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hsupp : ∀ c ∈ S, ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)),
      |⟪ξ, u⟫ - proj c| ≤ (M_w - 1) * r / 2)
    (hfib : ∀ (T : Finset ι), T ⊆ S → (∀ c₁ ∈ T, ∀ c₂ ∈ T, |proj c₁ - proj c₂| ≤ r) →
      HypersurfaceDecouplingBound T f p p C_fib) :
    let N : ℕ := ⌊(a_hi - a_lo) / r⌋₊ + 1
    HypersurfaceDecouplingBound S f p p
      (((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
        (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p))) * C_fib) := by
  intro N
  classical
  have hp_pos : 0 < p := by linarith
  let π : ι → Fin N := fun c ↦
    if h : ⌊(proj c - a_lo) / r⌋₊ < N then ⟨⌊(proj c - a_lo) / r⌋₊, h⟩ else ⟨0, Nat.succ_pos _⟩
  have hπ_val : ∀ c ∈ S, (π c).val = ⌊(proj c - a_lo) / r⌋₊ := fun c hc ↦ by
    have hle : ⌊(proj c - a_lo) / r⌋₊ ≤ ⌊(a_hi - a_lo) / r⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(hproj c hc).2]) hr.le)
    have hlt : ⌊(proj c - a_lo) / r⌋₊ < N := Nat.lt_succ_of_le hle
    simp [π, hlt]
  have hproj_in_slab : ∀ c ∈ S,
      a_lo + ((π c).val : ℝ) * r ≤ proj c ∧ proj c ≤ a_lo + (((π c).val : ℝ) + 1) * r := by
    intro c hc
    rw [hπ_val c hc]
    have hnn : 0 ≤ (proj c - a_lo) / r := div_nonneg (by linarith [(hproj c hc).1]) hr.le
    have h1 : (⌊(proj c - a_lo) / r⌋₊ : ℝ) * r ≤ proj c - a_lo :=
      (le_div_iff₀ hr).mp (Nat.floor_le hnn)
    have h2 : proj c - a_lo ≤ ((⌊(proj c - a_lo) / r⌋₊ : ℝ) + 1) * r :=
      (div_le_iff₀ hr).mp (Nat.lt_floor_add_one _).le
    constructor <;> linarith
  have houter : HypersurfaceDecouplingBound (Finset.univ : Finset (Fin N))
      (fun i ↦ ∑ c ∈ S.filter fun c ↦ π c = i, f c) p p
      ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
        (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p))) := by
    refine flat_overlapping_slab_lp_decoupling u hu (a_lo + r / 2) hr hMw hp2 _ fun i ξ hξ ↦ ?_
    obtain ⟨c, hc, hζ⟩ :=
      Set.mem_iUnion₂.mp (tsupp_four_sepSum_sub (S.filter fun c ↦ π c = i) f hξ)
    obtain ⟨hcS, hπc⟩ := Finset.mem_filter.mp hc
    have h1 := hsupp c hcS ξ hζ
    have ⟨hb1, hb2⟩ := hproj_in_slab c hcS
    rw [hπc] at hb1 hb2
    have h2 : |proj c - (a_lo + r / 2 + (i : ℝ) * r)| ≤ r / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |⟪ξ, u⟫ - (a_lo + r / 2 + (i : ℝ) * r)|
        = |(⟪ξ, u⟫ - proj c) + (proj c - (a_lo + r / 2 + (i : ℝ) * r))| := by ring_nf
      _ ≤ |⟪ξ, u⟫ - proj c| + |proj c - (a_lo + r / 2 + (i : ℝ) * r)| := abs_add_le _ _
      _ ≤ (M_w - 1) * r / 2 + r / 2 := add_le_add h1 h2
      _ = M_w * r / 2 := by ring
  have hinner : ∀ i : Fin N, i ∈ (Finset.univ : Finset (Fin N)) →
      HypersurfaceDecouplingBound (S.filter fun c ↦ π c = i) f p p C_fib := fun i _ ↦ by
    refine hfib _ (Finset.filter_subset _ _) fun c₁ hc₁ c₂ hc₂ ↦ ?_
    obtain ⟨hc₁S, hπ₁⟩ := Finset.mem_filter.mp hc₁
    obtain ⟨hc₂S, hπ₂⟩ := Finset.mem_filter.mp hc₂
    obtain ⟨ha₁, hb₁⟩ := hproj_in_slab c₁ hc₁S
    obtain ⟨ha₂, hb₂⟩ := hproj_in_slab c₂ hc₂S
    rw [hπ₁] at ha₁ hb₁
    rw [hπ₂] at ha₂ hb₂
    rw [abs_le]; constructor <;> linarith
  have hC1_nn : 0 ≤ (⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
      (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) := by
    have hL1 : 0 ≤ cubeCutoffL1Norm 1 := (cubeCutoffL1Norm_pos 1).le
    positivity
  exact hypersurfaceDecouplingBound_repartition Finset.univ S π
    (fun _ _ ↦ Finset.mem_univ _) f hp_pos hC1_nn houter hinner

/-- **Backward cube refinement decoupling**: if a family of subsets `S ⊆ 𝓣` is iteratively refined
along positive scales `r 0, r 1, ..., r J` by snapping `proj c` relative to a witness `c* ∈ S` at
step `j`, and each step `j` obeys a decoupling bound `C_step j` (plus base bound `C_end` at scale
`r J`), then any `S ⊆ 𝓣` contained in an `r 0`-cube satisfies the product bound
`(∏ j ∈ Finset.range J, C_step j) * C_end`. -/
lemma backward_cube_refinement_decoupling {ι : Type*} {d m : ℕ}
    (J : ℕ) (r : ℕ → ℝ) (hr_pos : ∀ j ≤ J, 0 < r j)
    (proj : ι → EuclideanSpace ℝ (Fin m))
    {p : ℝ} (hp : 0 < p) (𝓣 : Finset ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (C_step : ℕ → ℝ) (hC_step : ∀ j < J, 0 ≤ C_step j)
    {C_end : ℝ}
    (hend : ∀ S ⊆ 𝓣, (∃ c₀ ∈ S, ∀ c ∈ S, ∀ i : Fin m, |proj c i - proj c₀ i| ≤ r J) →
      HypersurfaceDecouplingBound S f p p C_end)
    (hstep : ∀ j < J, ∀ S ⊆ 𝓣, ∀ c₀ ∈ S,
      (∀ c ∈ S, ∀ i : Fin m, |proj c i - proj c₀ i| ≤ r j) →
      let ρ : ℝ := r (j + 1) / r j
      let π : ι → EuclideanSpace ℝ (Fin m) :=
        fun c ↦ snapGrid ρ ((r j)⁻¹ • (proj c - proj c₀))
      HypersurfaceDecouplingBound (S.image π)
        (fun q ↦ ∑ c ∈ S.filter fun c ↦ π c = q, f c) p p (C_step j)) :
    ∀ S ⊆ 𝓣, (∃ c₀ ∈ S, ∀ c ∈ S, ∀ i : Fin m, |proj c i - proj c₀ i| ≤ r 0) →
      HypersurfaceDecouplingBound S f p p ((∏ j ∈ Finset.range J, C_step j) * C_end) := by
  classical
  have hind : ∀ t ≤ J, ∀ S ⊆ 𝓣,
      (∃ c₀ ∈ S, ∀ c ∈ S, ∀ i : Fin m, |proj c i - proj c₀ i| ≤ r (J - t)) →
      HypersurfaceDecouplingBound S f p p
        ((∏ j ∈ Finset.Ico (J - t) J, C_step j) * C_end) := by
    intro t
    induction t with
    | zero =>
      intro _ S hS hbox
      simpa using hend S hS hbox
    | succ t ih =>
      intro ht S hS ⟨c₀, hc₀, hbox⟩
      set j : ℕ := J - (t + 1)
      have hj_lt : j < J := by omega
      have hj_succ : j + 1 = J - t := by omega
      have hrj : 0 < r j := hr_pos j (le_of_lt hj_lt)
      have hrj1 : 0 < r (j + 1) := hr_pos (j + 1) (by omega)
      let ρ : ℝ := r (j + 1) / r j
      have hρ_pos : 0 < ρ := div_pos hrj1 hrj
      let π : ι → EuclideanSpace ℝ (Fin m) :=
        fun c ↦ snapGrid ρ ((r j)⁻¹ • (proj c - proj c₀))
      have houter := hstep j hj_lt S hS c₀ hc₀ hbox
      have hinner : ∀ q ∈ S.image π,
          HypersurfaceDecouplingBound (S.filter fun c ↦ π c = q) f p p
            ((∏ i ∈ Finset.Ico (J - t) J, C_step i) * C_end) := fun q hq ↦ by
        obtain ⟨c₁, hc₁S, hπ₁⟩ := Finset.mem_image.mp hq
        have hc₁_fib : c₁ ∈ S.filter fun c ↦ π c = q := Finset.mem_filter.mpr ⟨hc₁S, hπ₁⟩
        refine ih (by omega) _ ((Finset.filter_subset _ _).trans hS) ⟨c₁, hc₁_fib, fun c hc i ↦ ?_⟩
        have hπc : π c = q := (Finset.mem_filter.mp hc).2
        have h1 := mem_hypersurfaceCube_iff.mp
          (mem_hypersurfaceCube_snapGrid hρ_pos ((r j)⁻¹ • (proj c - proj c₀))) i
        have h2 := mem_hypersurfaceCube_iff.mp
          (mem_hypersurfaceCube_snapGrid hρ_pos ((r j)⁻¹ • (proj c₁ - proj c₀))) i
        change |(r j)⁻¹ * (proj c i - proj c₀ i) - π c i| ≤ ρ / 2 at h1
        change |(r j)⁻¹ * (proj c₁ i - proj c₀ i) - π c₁ i| ≤ ρ / 2 at h2
        rw [hπc] at h1
        rw [hπ₁] at h2
        have hdiff : |(r j)⁻¹ * (proj c i - proj c₁ i)| ≤ ρ := by
          calc |(r j)⁻¹ * (proj c i - proj c₁ i)|
              = |((r j)⁻¹ * (proj c i - proj c₀ i) - q i) -
                  ((r j)⁻¹ * (proj c₁ i - proj c₀ i) - q i)| := by congr 1; ring
            _ ≤ |(r j)⁻¹ * (proj c i - proj c₀ i) - q i| +
                  |(r j)⁻¹ * (proj c₁ i - proj c₀ i) - q i| := abs_sub _ _
            _ ≤ ρ / 2 + ρ / 2 := add_le_add h1 h2
            _ = ρ := by ring
        rw [abs_mul, abs_of_pos (inv_pos.mpr hrj)] at hdiff
        have hmul := mul_le_mul_of_nonneg_left hdiff hrj.le
        rw [← mul_assoc, mul_inv_cancel₀ hrj.ne', one_mul] at hmul
        have hρmul : r j * ρ = r (j + 1) := by dsimp [ρ]; field_simp [hrj.ne']
        rw [hρmul, hj_succ] at hmul
        exact hmul
      have hrep := hypersurfaceDecouplingBound_repartition (S.image π) S π
        (fun c hc ↦ Finset.mem_image_of_mem π hc) f hp (hC_step j hj_lt) houter hinner
      have hprod_eq : C_step j * ((∏ i ∈ Finset.Ico (J - t) J, C_step i) * C_end) =
          (∏ i ∈ Finset.Ico j J, C_step i) * C_end := by
        rw [← mul_assoc]
        congr 1
        have hIco : Finset.Ico j J = insert j (Finset.Ico (j + 1) J) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [← hj_succ, hIco, Finset.prod_insert (by simp)]
      rwa [hprod_eq] at hrep
  intro S hS hbox
  have h0 := hind J le_rfl S hS (by rwa [Nat.sub_self])
  rwa [Nat.sub_self, ← Finset.range_eq_Ico] at h0

/-- Base case `k = 0`: every narrow cap tiling along a unit hyperplane `H` in `ℝ²` has `O(1)` caps
once `K` is large enough, yielding the critical-exponent decoupling bound unconditionally on `f`. -/
lemma narrow_k0_decoupling {ε M c_eta C_ang : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hc_eta : 0 < c_eta) (hCang : 0 ≤ C_ang) :
    ∃ C_nar : ℝ, 0 < C_nar ∧
      ∀ {K : ℝ}, 2 ≤ K →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin 0 → ℝ), IsSignTuple σ →
            ∀ (H : EuclideanSpace ℝ (Fin 2)), ‖H‖ = 1 →
              ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin 1))),
                IsPartialCubeTiling 1 K⁻¹ 𝓣 →
                (∀ c ∈ 𝓣, |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) →
                ∀ (f : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)),
                  HypersurfaceDecouplingBound 𝓣 f (critExp 0) (critExp 0)
                    (C_nar * K ^ ((0 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp 0) + ε / 2)) := by
  let C₁ : ℝ := (1 + 2 * (M + 1) * (0 + 1 : ℝ)) * C_ang
  let α₀ : ℝ := 1 / (4 * (2 * M + 1))
  let K_min : ℝ := max 2 (4 * C₁ + 1)
  let C_box : ℝ := (4 * C₁ / (α₀ * c_eta) + 1) ^ 1
  let C_nar : ℝ := max ((4 * max 2 K_min) ^ 1) C_box
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hα₀_pos : 0 < α₀ := by positivity
  have hC_nar_pos : 0 < C_nar := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_nar, hC_nar_pos, fun {K} hK2 η hη σ hσ H hH 𝓣 h𝓣 hnar f ↦ ?_⟩
  have hp2 : (2 : ℝ) ≤ critExp 0 := (critExp_gt_two 0).le
  have hK_pos : 0 < K := by linarith
  by_cases hKsmall : K ≤ K_min
  · exact hypersurfaceDecouplingBound_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (by simpa using narrow_small_K hp2 hε hK2 hKsmall h𝓣 f)
  push Not at hKsmall
  have hK_gt : 4 * C₁ < K := lt_of_le_of_lt (by linarith [le_max_right 2 (4 * C₁ + 1)]) hKsmall
  have hnar1 : ∀ c ∈ 𝓣, |H 0 * deriv η (c 0) - H (Fin.last 1)| ≤ C₁ * K⁻¹ := fun c hc ↦ by
    have hb := narrow_inner_bound hη hσ h𝓣 hc (hnar c hc)
    have hv0 : ⟪diagSignLM σ (modelTail H), capTail c⟫ = 0 := by simp [PiLp.inner_apply]
    simpa [C₁, hv0] using hb
  by_cases hemp : 𝓣 = ∅
  · rw [hemp]
    have h0 := hypersurfaceDecouplingBound_trivial (∅ : Finset _) f (p := critExp 0)
      (by linarith)
    refine hypersurfaceDecouplingBound_mono ?_ h0
    simp only [Finset.card_empty, Nat.cast_zero]
    have hexp_pos : 0 < 1 - 1 / critExp 0 := by
      have : 1 / critExp 0 < 1 := (div_lt_one (critExp_pos 0)).mpr (by linarith)
      linarith
    rw [Real.zero_rpow hexp_pos.ne']
    positivity
  obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp hemp
  by_cases hu : |H 0| < α₀
  · exfalso
    have hnorm := norm_sq_decomp_head_tail_last H
    have htail0 : ‖modelTail H‖ = 0 := by simp [EuclideanSpace.norm_eq]
    rw [hH, one_pow, htail0, zero_pow two_ne_zero, add_zero] at hnorm
    have hα₀_le : α₀ ≤ 1 / 4 := by
      dsimp [α₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hw_sq : (1 / 2 : ℝ) ^ 2 < (H (Fin.last 1)) ^ 2 := by
      have hH0_sq : (H 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hu.le.trans hα₀_le) 2
      nlinarith
    have hw_gt : (1 / 2 : ℝ) < |H (Fin.last 1)| := by
      have : (1 / 2 : ℝ) ^ 2 < |H (Fin.last 1)| ^ 2 := by simpa [sq_abs] using hw_sq
      nlinarith [abs_nonneg (H (Fin.last 1))]
    have hderiv_le : |deriv η (c₀ 0)| ≤ 2 * M := by
      have h1 := abs_deriv_modelCurve_le hη (c₀ 0)
      have h2 := abs_le_two_of_mem_partialCubeTiling h𝓣 hc₀ 0
      nlinarith
    have hterm_lt : |H 0 * deriv η (c₀ 0)| < 1 / 4 := by
      rw [abs_mul]
      calc |H 0| * |deriv η (c₀ 0)|
          ≤ |H 0| * (2 * M) := mul_le_mul_of_nonneg_left hderiv_le (abs_nonneg _)
        _ < α₀ * (2 * M + 1) := by nlinarith [abs_nonneg (H 0)]
        _ = 1 / 4 := by dsimp [α₀]; field_simp
    have hC₁K : C₁ * K⁻¹ < 1 / 4 := by
      rw [mul_inv_lt_iff₀ hK_pos]; linarith
    have htri := hnar1 c₀ hc₀
    have hrev : |H (Fin.last 1)| - |H 0 * deriv η (c₀ 0)| ≤
        |H 0 * deriv η (c₀ 0) - H (Fin.last 1)| := by
      rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
    linarith
  push Not at hu
  have hbox : ∀ c ∈ 𝓣, ∀ i : Fin 1, |c i - c₀ i| ≤ 2 * C₁ / (α₀ * c_eta) * K⁻¹ := fun c hc i ↦ by
    fin_cases i
    change |c 0 - c₀ 0| ≤ 2 * C₁ / (α₀ * c_eta) * K⁻¹
    have hdiff : |H 0| * |deriv η (c 0) - deriv η (c₀ 0)| ≤ 2 * C₁ * K⁻¹ := by
      rw [← abs_mul]
      calc |H 0 * (deriv η (c 0) - deriv η (c₀ 0))|
          = |(H 0 * deriv η (c 0) - H (Fin.last 1)) -
              (H 0 * deriv η (c₀ 0) - H (Fin.last 1))| := by congr 1; ring
        _ ≤ |H 0 * deriv η (c 0) - H (Fin.last 1)| +
              |H 0 * deriv η (c₀ 0) - H (Fin.last 1)| := abs_sub _ _
        _ ≤ C₁ * K⁻¹ + C₁ * K⁻¹ := add_le_add (hnar1 c hc) (hnar1 c₀ hc₀)
        _ = 2 * C₁ * K⁻¹ := by ring
    have hcurv := (modelCurve_deriv_bounds hη (c₀ 0) (c 0)).1
    have h1 : α₀ * c_eta * |c 0 - c₀ 0| ≤ 2 * C₁ * K⁻¹ := by
      calc α₀ * c_eta * |c 0 - c₀ 0|
          ≤ |H 0| * (c_eta * |c 0 - c₀ 0|) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hu (by positivity)
        _ ≤ |H 0| * |deriv η (c 0) - deriv η (c₀ 0)| :=
            mul_le_mul_of_nonneg_left hcurv (abs_nonneg _)
        _ ≤ 2 * C₁ * K⁻¹ := hdiff
    rw [mul_comm (2 * C₁ / (α₀ * c_eta)), ← mul_div_assoc, le_div_iff₀ (mul_pos hα₀_pos hc_eta)]
    linarith
  have hcard : (𝓣.card : ℝ) ≤ C_box := by
    have h1 := card_subset_box_le h𝓣 (Finset.Subset.refl _) (by positivity) c₀ hbox
    have heq : 2 * (2 * C₁ / (α₀ * c_eta) * K⁻¹) / K⁻¹ + 1 = 4 * C₁ / (α₀ * c_eta) + 1 := by
      field_simp [hK_pos.ne']; ring
    rw [heq] at h1
    simpa [C_box] using h1
  have htriv := hypersurfaceDecouplingBound_trivial 𝓣 f (p := critExp 0) (by linarith)
  refine hypersurfaceDecouplingBound_mono ?_ htriv
  have hCbox_ge1 : 1 ≤ C_box := by
    dsimp [C_box]
    rw [pow_one]
    have hnn : 0 ≤ 4 * C₁ / (α₀ * c_eta) := by positivity
    linarith
  have hexp_nn : 0 ≤ 1 - 1 / critExp 0 := by
    have : 1 / critExp 0 ≤ 1 := (div_le_one (critExp_pos 0)).mpr (by linarith)
    linarith
  have hcard_rpow : (𝓣.card : ℝ) ^ (1 - 1 / critExp 0) ≤ C_box := by
    calc (𝓣.card : ℝ) ^ (1 - 1 / critExp 0)
        ≤ C_box ^ (1 - 1 / critExp 0) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp_nn
      _ ≤ C_box ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCbox_ge1
            (by have hnn : 0 ≤ 1 / critExp 0 := by positivity
                linarith)
      _ = C_box := Real.rpow_one _
  have hK_ge1 : (1 : ℝ) ≤ K ^ ((0 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp 0) + ε / 2) := by
    have hsub : 0 ≤ (1 : ℝ) / 2 - 1 / critExp 0 := by
      rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two hp2
    exact Real.one_le_rpow (by linarith) (by positivity)
  calc (𝓣.card : ℝ) ^ (1 - 1 / critExp 0)
      ≤ C_box * 1 := by linarith
    _ ≤ C_nar * K ^ ((0 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp 0) + ε / 2) :=
        mul_le_mul (le_max_right _ _) hK_ge1 zero_le_one hC_nar_pos.le

/-- Base case `k = 1`: `critExp 1 = 4`, so `1 - 2 / critExp 1 = 1/2 = (1 + 1)(1/2 - 1/critExp 1)`.
Slicing one horizontal coordinate via `flat_slab_repartition` leaves `O(1)` caps per slab. -/
lemma narrow_k1_decoupling {ε M c_eta A C_ang : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (hc_eta : 0 < c_eta) (hA : 1 ≤ A) (hCang : 0 ≤ C_ang) :
    ∃ C_nar : ℝ, 0 < C_nar ∧
      ∀ {K : ℝ}, 2 ≤ K →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin 1 → ℝ), IsSignTuple σ →
            ∀ (H : EuclideanSpace ℝ (Fin 3)), ‖H‖ = 1 →
              ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin 2))),
                IsPartialCubeTiling 2 K⁻¹ 𝓣 →
                (∀ c ∈ 𝓣, |⟪modelUnitNormal η σ c, H⟫| ≤ C_ang * K⁻¹) →
                ∀ (f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
                  (∀ c ∈ 𝓣,
                    tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆
                      hypersurfaceVerticalNbhd (modelPhase η σ) (K⁻¹ ^ 2)
                        (hypersurfaceCube c (A * K⁻¹))) →
                  HypersurfaceDecouplingBound 𝓣 f (critExp 1) (critExp 1)
                    (C_nar * K ^ ((1 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp 1) + ε / 2)) := by
  let p : ℝ := critExp 1
  have hp4 : p = 4 := critExp_one
  let C₁ : ℝ := (1 + 2 * (M + 1) * (1 + 1 : ℝ)) * C_ang
  let α₀ : ℝ := 1 / (4 * (2 * M + 3))
  let K_min : ℝ := max 2 (4 * C₁ + 1)
  let M_w : ℝ := A + 1
  let R_fib : ℝ := max 1 (max ((2 * C₁ + 1) / (α₀ * c_eta)) ((2 * C₁ + M) / α₀))
  let C_fib : ℝ := (2 * R_fib + 1) ^ 2
  let C_slab : ℝ := (⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
    (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (5 : ℝ) ^ (1 - 2 / p)) * C_fib
  let C_nar : ℝ := max ((4 * max 2 K_min) ^ 2) C_slab
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hα₀_pos : 0 < α₀ := by positivity
  have hMw_ge1 : 1 ≤ M_w := by linarith
  have hR_ge1 : 1 ≤ R_fib := le_max_left _ _
  have hCfib_ge1 : 1 ≤ C_fib := one_le_pow₀ (by linarith)
  have hC_nar_pos : 0 < C_nar := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_nar, hC_nar_pos, fun {K} hK2 η hη σ hσ H hH 𝓣 h𝓣 hnar f hsupp ↦ ?_⟩
  have hp2 : (2 : ℝ) ≤ p := by rw [hp4]; norm_num
  have hK_pos : 0 < K := by linarith
  by_cases hKsmall : K ≤ K_min
  · exact hypersurfaceDecouplingBound_mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (by simpa [p] using narrow_small_K hp2 hε hK2 hKsmall h𝓣 f)
  push Not at hKsmall
  have hK_gt : 4 * C₁ < K := lt_of_le_of_lt (by linarith [le_max_right 2 (4 * C₁ + 1)]) hKsmall
  have hnar1 : ∀ c ∈ 𝓣,
      |H 0 * deriv η (c 0) + σ 0 * H 1 * c 1 - H (Fin.last 2)| ≤ C₁ * K⁻¹ := fun c hc ↦ by
    have hb := narrow_inner_bound hη hσ h𝓣 hc (hnar c hc)
    have htail : ⟪diagSignLM σ (modelTail H), capTail c⟫ = σ 0 * H 1 * c 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp only [RCLike.inner_apply, conj_trivial, diagSignLM_apply, modelTail_apply, capTail_apply]
      change c 1 * (σ 0 * H 1) = σ 0 * H 1 * c 1; ring
    simpa [C₁, htail] using hb
  -- Check if both `|H 0| < α₀` and `|H 1| < α₀` (implies `𝓣 = ∅`).
  by_cases hboth : |H 0| < α₀ ∧ |H 1| < α₀
  · have hemp : 𝓣 = ∅ := by
      by_contra hne
      obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hnorm := norm_sq_decomp_head_tail_last H
      have htail_sq : ‖modelTail H‖ ^ 2 = (H 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp [Real.norm_eq_abs, sq_abs]
      rw [hH, one_pow, htail_sq] at hnorm
      have hα₀_le : α₀ ≤ 1 / 4 := by
        dsimp [α₀]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hw_sq : (1 / 2 : ℝ) ^ 2 < (H (Fin.last 2)) ^ 2 := by
        have h0 : (H 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hboth.1.le.trans hα₀_le) 2
        have h1 : (H 1) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hboth.2.le.trans hα₀_le) 2
        nlinarith
      have hw_gt : (1 / 2 : ℝ) < |H (Fin.last 2)| := by
        have : (1 / 2 : ℝ) ^ 2 < |H (Fin.last 2)| ^ 2 := by simpa [sq_abs] using hw_sq
        nlinarith [abs_nonneg (H (Fin.last 2))]
      have hd0 : |deriv η (c₀ 0)| ≤ 2 * M := by
        have h1 := abs_deriv_modelCurve_le hη (c₀ 0)
        have h2 := abs_le_two_of_mem_partialCubeTiling h𝓣 hc₀ 0
        nlinarith
      have hc1 : |c₀ 1| ≤ 2 := abs_le_two_of_mem_partialCubeTiling h𝓣 hc₀ 1
      have hterm : |H 0 * deriv η (c₀ 0) + σ 0 * H 1 * c₀ 1| < 1 / 4 := by
        calc |H 0 * deriv η (c₀ 0) + σ 0 * H 1 * c₀ 1|
            ≤ |H 0 * deriv η (c₀ 0)| + |σ 0 * H 1 * c₀ 1| := abs_add_le _ _
          _ = |H 0| * |deriv η (c₀ 0)| + |H 1| * |c₀ 1| := by
              rw [abs_mul, abs_mul, abs_mul, hσ.abs 0, one_mul]
          _ ≤ |H 0| * (2 * M) + |H 1| * 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hd0 (abs_nonneg _))
                (mul_le_mul_of_nonneg_left hc1 (abs_nonneg _))
          _ < α₀ * (2 * M + 3) := by nlinarith [abs_nonneg (H 0), abs_nonneg (H 1)]
          _ = 1 / 4 := by dsimp [α₀]; field_simp
      have hC₁K : C₁ * K⁻¹ < 1 / 4 := by rw [mul_inv_lt_iff₀ hK_pos]; linarith
      have hrev : |H (Fin.last 2)| - |H 0 * deriv η (c₀ 0) + σ 0 * H 1 * c₀ 1| ≤
          |H 0 * deriv η (c₀ 0) + σ 0 * H 1 * c₀ 1 - H (Fin.last 2)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      linarith [hnar1 c₀ hc₀]
    rw [hemp]
    have h0 := hypersurfaceDecouplingBound_trivial (∅ : Finset _) f (p := p) (by linarith)
    refine hypersurfaceDecouplingBound_mono ?_ h0
    simp only [Finset.card_empty, Nat.cast_zero]
    rw [Real.zero_rpow (by rw [hp4]; norm_num)]
    positivity
  -- Helper to convert the slab bound to `C_nar * K ^ ((1 + 1)(1/2 - 1/p) + ε/2)`.
  have hfinish : ∀ (N : ℕ), (N : ℝ) ≤ 5 * K →
      ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
        (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p))) * C_fib ≤
      C_nar * K ^ ((1 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) + ε / 2) := fun N hN5K ↦ by
    have hexp_eq : (1 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) = 1 - 2 / p := by ring
    have hN_pow : (N : ℝ) ^ (1 - 2 / p) ≤ (5 : ℝ) ^ (1 - 2 / p) * K ^ (1 - 2 / p) := by
      rw [← Real.mul_rpow (by norm_num) hK_pos.le]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) hN5K (by rw [hp4]; norm_num)
    have hK_eps : K ^ (1 - 2 / p) ≤ K ^ ((1 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) + ε / 2) := by
      rw [hexp_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hL1 : 0 ≤ cubeCutoffL1Norm 1 := (cubeCutoffL1Norm_pos 1).le
    calc ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
            (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p))) * C_fib
        ≤ ((⌈M_w⌉₊ : ℝ) ^ (1 - 1 / p) *
            (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) *
              ((5 : ℝ) ^ (1 - 2 / p) * K ^ (1 - 2 / p)))) * C_fib := by gcongr
      _ = C_slab * K ^ (1 - 2 / p) := by dsimp [C_slab]; ring
      _ ≤ C_nar * K ^ ((1 + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p) + ε / 2) :=
          mul_le_mul (le_max_right _ _) hK_eps (by positivity) hC_nar_pos.le
  have hN_le : ((⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ + 1 : ℕ) : ℝ) ≤ 5 * K := by
    have hfl : (⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ : ℝ) ≤ 4 * K := by
      calc (⌊((2 : ℝ) - (-2)) / K⁻¹⌋₊ : ℝ)
          ≤ ((2 : ℝ) - (-2)) / K⁻¹ := Nat.floor_le (by positivity)
        _ = 4 * K := by field_simp [hK_pos.ne']; ring
    push_cast; linarith
  -- Helper for fiber bound from box radius `R_fib * K⁻¹`.
  have hfib_of_box : ∀ (T : Finset (EuclideanSpace ℝ (Fin 2))), T ⊆ 𝓣 →
      (∀ c₁ ∈ T, ∀ c₂ ∈ T, ∀ i : Fin 2, |c₁ i - c₂ i| ≤ R_fib * K⁻¹) →
      HypersurfaceDecouplingBound T f p p C_fib := fun T hTsub hbox ↦ by
    by_cases hTe : T = ∅
    · rw [hTe]
      have h0 := hypersurfaceDecouplingBound_trivial (∅ : Finset _) f (p := p) (by linarith)
      refine hypersurfaceDecouplingBound_mono ?_ h0
      simp only [Finset.card_empty, Nat.cast_zero]
      rw [Real.zero_rpow (by rw [hp4]; norm_num)]
      linarith
    obtain ⟨c₀, hc₀⟩ := Finset.ne_empty_iff_nonempty.mp hTe
    have hcard : (T.card : ℝ) ≤ C_fib := by
      have h1 := card_subset_box_le h𝓣 hTsub (by positivity) c₀ fun c hc i ↦ hbox c hc c₀ hc₀ i
      have heq : 2 * (R_fib * K⁻¹) / K⁻¹ + 1 = 2 * R_fib + 1 := by field_simp [hK_pos.ne']
      rw [heq] at h1
      exact h1
    refine hypersurfaceDecouplingBound_mono ?_
      (hypersurfaceDecouplingBound_trivial T f (p := p) (by linarith))
    calc (T.card : ℝ) ^ (1 - 1 / p)
        ≤ C_fib ^ (1 - 1 / p) := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by rw [hp4]; norm_num)
      _ ≤ C_fib ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hCfib_ge1 (by rw [hp4]; norm_num)
      _ = C_fib := Real.rpow_one _
  -- Split into `|H 0| ≥ α₀` (slice `ξ 1`) vs `|H 1| ≥ α₀` (slice `ξ 0`).
  by_cases hu0 : α₀ ≤ |H 0|
  · let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) 1
    have hu_norm : ‖u‖ = 1 := by simp [u]
    have hinner_u : ∀ ξ : EuclideanSpace ℝ (Fin 3), ⟪ξ, u⟫ = ξ 1 := fun ξ ↦ by
      simp [u, EuclideanSpace.inner_single_right]
    have hslab := flat_slab_repartition u hu_norm (a_lo := -2) (a_hi := 2) (r := K⁻¹)
      (M_w := M_w) (p := p) (C_fib := C_fib) (inv_pos.mpr hK_pos) hMw_ge1 hp2
      𝓣 (fun c ↦ c 1)
      (fun c hc ↦ abs_le.mp (abs_le_two_of_mem_partialCubeTiling h𝓣 hc 1)) f
      (fun c hc ξ hξ ↦ by
        rw [hinner_u]
        have h1 := mem_hypersurfaceCube_iff.mp ((mem_hypersurfaceVerticalNbhd_iff.mp
          (hsupp c hc hξ)).1) 1
        simpa [M_w] using h1)
      (fun T hTsub hT1 ↦ hfib_of_box T hTsub fun c₁ hc₁ c₂ hc₂ i ↦ by
        fin_cases i
        · have hdiff : |H 0| * |deriv η (c₁ 0) - deriv η (c₂ 0)| ≤ (2 * C₁ + 1) * K⁻¹ := by
            rw [← abs_mul]
            have hH1_le : |H 1| ≤ 1 := by
              have h1 : |H 1| ≤ ‖H‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le H (1 : Fin 3)
              linarith
            have hc1_diff : |σ 0 * H 1 * (c₁ 1 - c₂ 1)| ≤ K⁻¹ := by
              rw [abs_mul, abs_mul, hσ.abs 0, one_mul]
              calc |H 1| * |c₁ 1 - c₂ 1| ≤ 1 * K⁻¹ :=
                    mul_le_mul hH1_le (hT1 c₁ hc₁ c₂ hc₂) (abs_nonneg _) zero_le_one
                _ = K⁻¹ := one_mul _
            calc |H 0 * (deriv η (c₁ 0) - deriv η (c₂ 0))|
                = |(H 0 * deriv η (c₁ 0) + σ 0 * H 1 * c₁ 1 - H (Fin.last 2)) -
                    (H 0 * deriv η (c₂ 0) + σ 0 * H 1 * c₂ 1 - H (Fin.last 2)) -
                    σ 0 * H 1 * (c₁ 1 - c₂ 1)| := by congr 1; ring
              _ ≤ |(H 0 * deriv η (c₁ 0) + σ 0 * H 1 * c₁ 1 - H (Fin.last 2)) -
                    (H 0 * deriv η (c₂ 0) + σ 0 * H 1 * c₂ 1 - H (Fin.last 2))| +
                    |σ 0 * H 1 * (c₁ 1 - c₂ 1)| := abs_sub _ _
              _ ≤ |H 0 * deriv η (c₁ 0) + σ 0 * H 1 * c₁ 1 - H (Fin.last 2)| +
                    |H 0 * deriv η (c₂ 0) + σ 0 * H 1 * c₂ 1 - H (Fin.last 2)| + K⁻¹ :=
                    add_le_add (abs_sub _ _) hc1_diff
              _ ≤ C₁ * K⁻¹ + C₁ * K⁻¹ + K⁻¹ :=
                    add_le_add_left (add_le_add (hnar1 c₁ (hTsub hc₁)) (hnar1 c₂ (hTsub hc₂))) _
              _ = (2 * C₁ + 1) * K⁻¹ := by ring
          have hcurv := (modelCurve_deriv_bounds hη (c₂ 0) (c₁ 0)).1
          have h0 : |c₁ 0 - c₂ 0| ≤ (2 * C₁ + 1) / (α₀ * c_eta) * K⁻¹ := by
            rw [mul_comm ((2 * C₁ + 1) / (α₀ * c_eta)), ← mul_div_assoc,
              le_div_iff₀ (mul_pos hα₀_pos hc_eta)]
            calc |c₁ 0 - c₂ 0| * (α₀ * c_eta) = α₀ * (c_eta * |c₁ 0 - c₂ 0|) := by ring
              _ ≤ |H 0| * |deriv η (c₁ 0) - deriv η (c₂ 0)| :=
                  mul_le_mul hu0 hcurv (by positivity) (abs_nonneg _)
              _ ≤ (2 * C₁ + 1) * K⁻¹ := hdiff
              _ = K⁻¹ * (2 * C₁ + 1) := by ring
          exact h0.trans (mul_le_mul_of_nonneg_right
            ((le_max_left _ _).trans (le_max_right _ _)) (inv_nonneg.mpr hK_pos.le))
        · exact (hT1 c₁ hc₁ c₂ hc₂).trans
            (by simpa using mul_le_mul_of_nonneg_right hR_ge1 (inv_nonneg.mpr hK_pos.le)))
    exact hypersurfaceDecouplingBound_mono (hfinish _ hN_le) hslab
  · have hu1 : α₀ ≤ |H 1| := by
      by_contra hlt; exact hboth ⟨lt_of_not_ge hu0, lt_of_not_ge hlt⟩
    let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    have hu_norm : ‖u‖ = 1 := by simp [u]
    have hinner_u : ∀ ξ : EuclideanSpace ℝ (Fin 3), ⟪ξ, u⟫ = ξ 0 := fun ξ ↦ by
      simp [u, EuclideanSpace.inner_single_right]
    have hslab := flat_slab_repartition u hu_norm (a_lo := -2) (a_hi := 2) (r := K⁻¹)
      (M_w := M_w) (p := p) (C_fib := C_fib) (inv_pos.mpr hK_pos) hMw_ge1 hp2
      𝓣 (fun c ↦ c 0)
      (fun c hc ↦ abs_le.mp (abs_le_two_of_mem_partialCubeTiling h𝓣 hc 0)) f
      (fun c hc ξ hξ ↦ by
        rw [hinner_u]
        have h1 := mem_hypersurfaceCube_iff.mp ((mem_hypersurfaceVerticalNbhd_iff.mp
          (hsupp c hc hξ)).1) 0
        simpa [M_w] using h1)
      (fun T hTsub hT0 ↦ hfib_of_box T hTsub fun c₁ hc₁ c₂ hc₂ i ↦ by
        fin_cases i
        · exact (hT0 c₁ hc₁ c₂ hc₂).trans
            (by simpa using mul_le_mul_of_nonneg_right hR_ge1 (inv_nonneg.mpr hK_pos.le))
        · have hdiff : |H 1| * |c₁ 1 - c₂ 1| ≤ (2 * C₁ + M) * K⁻¹ := by
            have hH0_le : |H 0| ≤ 1 := by
              have h1 : |H 0| ≤ ‖H‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le H (0 : Fin 3)
              linarith
            have hd_diff : |H 0 * (deriv η (c₁ 0) - deriv η (c₂ 0))| ≤ M * K⁻¹ := by
              rw [abs_mul]
              calc |H 0| * |deriv η (c₁ 0) - deriv η (c₂ 0)|
                  ≤ 1 * (M * |c₁ 0 - c₂ 0|) :=
                    mul_le_mul hH0_le (modelCurve_deriv_bounds hη (c₂ 0) (c₁ 0)).2
                      (abs_nonneg _) zero_le_one
                _ ≤ M * K⁻¹ := by
                    rw [one_mul]; exact mul_le_mul_of_nonneg_left (hT0 c₁ hc₁ c₂ hc₂) hM
            have hlhs : |H 1| * |c₁ 1 - c₂ 1| = |σ 0 * H 1 * (c₁ 1 - c₂ 1)| := by
              rw [abs_mul, abs_mul, hσ.abs 0, one_mul]
            rw [hlhs]
            calc |σ 0 * H 1 * (c₁ 1 - c₂ 1)|
                = |(H 0 * deriv η (c₁ 0) + σ 0 * H 1 * c₁ 1 - H (Fin.last 2)) -
                    (H 0 * deriv η (c₂ 0) + σ 0 * H 1 * c₂ 1 - H (Fin.last 2)) -
                    H 0 * (deriv η (c₁ 0) - deriv η (c₂ 0))| := by congr 1; ring
              _ ≤ |(H 0 * deriv η (c₁ 0) + σ 0 * H 1 * c₁ 1 - H (Fin.last 2)) -
                    (H 0 * deriv η (c₂ 0) + σ 0 * H 1 * c₂ 1 - H (Fin.last 2))| +
                    |H 0 * (deriv η (c₁ 0) - deriv η (c₂ 0))| := abs_sub _ _
              _ ≤ |H 0 * deriv η (c₁ 0) + σ 0 * H 1 * c₁ 1 - H (Fin.last 2)| +
                    |H 0 * deriv η (c₂ 0) + σ 0 * H 1 * c₂ 1 - H (Fin.last 2)| + M * K⁻¹ :=
                    add_le_add (abs_sub _ _) hd_diff
              _ ≤ C₁ * K⁻¹ + C₁ * K⁻¹ + M * K⁻¹ :=
                    add_le_add_left (add_le_add (hnar1 c₁ (hTsub hc₁)) (hnar1 c₂ (hTsub hc₂))) _
              _ = (2 * C₁ + M) * K⁻¹ := by ring
          have h1 : |c₁ 1 - c₂ 1| ≤ (2 * C₁ + M) / α₀ * K⁻¹ := by
            rw [mul_comm ((2 * C₁ + M) / α₀), ← mul_div_assoc, le_div_iff₀ hα₀_pos]
            calc |c₁ 1 - c₂ 1| * α₀ = α₀ * |c₁ 1 - c₂ 1| := by ring
              _ ≤ |H 1| * |c₁ 1 - c₂ 1| := mul_le_mul_of_nonneg_right hu1 (abs_nonneg _)
              _ ≤ (2 * C₁ + M) * K⁻¹ := hdiff
              _ = K⁻¹ * (2 * C₁ + M) := by ring
          exact h1.trans (mul_le_mul_of_nonneg_right
            ((le_max_right _ _).trans (le_max_right _ _)) (inv_nonneg.mpr hK_pos.le)))
    exact hypersurfaceDecouplingBound_mono (hfinish _ hN_le) hslab

end NarrowBasics

end MeasureTheory

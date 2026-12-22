module

public import PaperLib.NumericalAnalysis.LinearAlgebra.KaczmarzSequence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Uniform Subspace Contraction for Kaczmarz Update Sequences

For any real matrix `M : Matrix m n ℝ` with nonzero rows (`∀ ℓ, M ℓ ≠ 0`) and right-hand side
`b : m → ℝ`, this module proves the uniform subspace-contraction and affine-offset boundedness
theorem (`Matrix.exists_kaczmarzSeq_contraction_bounds`) and global affine trajectory bound
(`Matrix.norm_kaczmarzSeqApply_le_of_contraction`), together with concrete `Fin 2 × Fin 2`
contraction and zero-row sharpness witnesses.

## Main declarations

- `Matrix.exists_kaczmarzSeq_contraction_bounds`
- `Matrix.norm_kaczmarzSeqApply_le_of_contraction`
- `Matrix.exists_kaczmarzSeq_fin_two_witness`
- `Matrix.not_kaczmarzSeq_contraction_zero_row_fin_two`

## References

* Erin George, Yotam Yaniv, Deanna Needell, *Multi-Randomized Kaczmarz for Latent Class
  Regression*, arXiv:2212.03962 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix

open scoped InnerProductSpace

/-! ### 1. Uniform Subspace Contraction for Kaczmarz Update Sequences -/

section UniformSubspaceContraction

private lemma inner_toLp_left_contr {n : Type*} [Fintype n] (a : n → ℝ)
    (v : EuclideanSpace ℝ n) :
    ⟪WithLp.toLp 2 a, v⟫_ℝ = a ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma inner_self_toLp_contr {n : Type*} [Fintype n] (a : n → ℝ) :
    ‖WithLp.toLp 2 a‖ ^ 2 = a ⬝ᵥ a := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_left_contr]

private lemma exists_concat_of_ne_nil {α : Type*} {L : List α} (hL : L ≠ []) :
    ∃ (L₀ : List α) (x : α), L = L₀ ++ [x] :=
  ⟨L.dropLast, L.getLast hL, (List.dropLast_append_getLast hL).symm⟩

private lemma rowSpanSubmodule_finrank_le {m n : Type*} [Fintype n] (M : Matrix m n ℝ)
    (R : List m) :
    Module.finrank ℝ (rowSpanSubmodule M R) ≤ Fintype.card n := by
  simpa [finrank_euclideanSpace] using Submodule.finrank_le (rowSpanSubmodule M R)

private lemma rowSpanSubmodule_finrank_pos {m n : Type*} [Finite n] {M : Matrix m n ℝ}
    (hM : ∀ ℓ : m, M ℓ ≠ 0) {R : List m} (hR : R ≠ []) :
    0 < Module.finrank ℝ (rowSpanSubmodule M R) := by
  have : Fintype n := Fintype.ofFinite n
  obtain ⟨ℓ, t, rfl⟩ := List.exists_cons_of_ne_nil hR
  have hw : WithLp.toLp 2 (M ℓ) ≠ 0 := fun h0 ↦
    hM ℓ (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have hmem : WithLp.toLp 2 (M ℓ) ∈ rowSpanSubmodule M (ℓ :: t) :=
    rowVec_mem_rowSpanSubmodule (by simp)
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨WithLp.toLp 2 (M ℓ), hmem⟩, by simp [hw]⟩

private lemma norm_kaczmarzProjLin_orthocomp {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) {S : Submodule ℝ (EuclideanSpace ℝ n)} {ℓ : m}
    (hnot : WithLp.toLp 2 (M ℓ) ∉ S) (v : EuclideanSpace ℝ n)
    (hv : v ∈ S ⊔ (ℝ ∙ WithLp.toLp 2 (M ℓ))) :
    let w := WithLp.toLp 2 (M ℓ)
    let w₂ := w - S.starProjection w
    let η := ‖w₂‖ / ‖w‖
    η ∈ Set.Ioc (0 : ℝ) 1 ∧
      ‖kaczmarzProjLin (M ℓ) (v - S.starProjection v)‖ =
        Real.sqrt (1 - η ^ 2) * ‖v - S.starProjection v‖ := by
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 (M ℓ)
  have hw_ne : w ≠ 0 := fun h0 ↦
    hM ℓ (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let w₂ : EuclideanSpace ℝ n := w - S.starProjection w
  have hw₂_ne : w₂ ≠ 0 := by
    intro h0
    have heq : WithLp.toLp 2 (M ℓ) = S.starProjection w := sub_eq_zero.mp h0
    exact hnot (heq ▸ S.starProjection_apply_mem w)
  have hw₂_pos : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂_ne
  have hw₂_orth : w₂ ∈ Sᗮ := S.sub_starProjection_mem_orthogonal w
  have hw₂_norm_le : ‖w₂‖ ≤ ‖w‖ := by
    have hsplit : w = S.starProjection w + w₂ := by simp [w₂]
    have horth : ⟪S.starProjection w, w₂⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hw₂_orth _ (S.starProjection_apply_mem w)
    have hpyth : ‖w‖ ^ 2 = ‖S.starProjection w‖ ^ 2 + ‖w₂‖ ^ 2 := by
      conv_lhs => rw [hsplit]
      rw [norm_add_sq_real, horth, mul_zero, add_zero]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖S.starProjection w‖])
  let η : ℝ := ‖w₂‖ / ‖w‖
  have hη_pos : 0 < η := div_pos hw₂_pos hw_pos
  have hη_le : η ≤ 1 := (div_le_one hw_pos).mpr hw₂_norm_le
  have h1_sub_η_nn : 0 ≤ 1 - η ^ 2 := sub_nonneg.mpr (sq_le_one_iff₀ hη_pos.le |>.mpr hη_le)
  refine ⟨⟨hη_pos, hη_le⟩, ?_⟩
  let Rsub : Submodule ℝ (EuclideanSpace ℝ n) := S ⊔ (ℝ ∙ w)
  let v₁ : EuclideanSpace ℝ n := S.starProjection v
  let v₂ : EuclideanSpace ℝ n := v - v₁
  have hv₁_mem : v₁ ∈ S := S.starProjection_apply_mem v
  have hv₂_orth : v₂ ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hv₂_mem : v₂ ∈ Rsub := Rsub.sub_mem hv ((le_sup_left : S ≤ Rsub) hv₁_mem)
  have hw₂_mem : w₂ ∈ Sᗮ ⊓ Rsub :=
    ⟨hw₂_orth, Rsub.sub_mem ((le_sup_right : ℝ ∙ w ≤ Rsub) (Submodule.mem_span_singleton_self w))
      ((le_sup_left : S ≤ Rsub) (S.starProjection_apply_mem w))⟩
  have hfin_orth : Module.finrank ℝ (Sᗮ ⊓ Rsub : Submodule ℝ (EuclideanSpace ℝ n)) = 1 := by
    have hsum := Submodule.finrank_add_inf_finrank_orthogonal (le_sup_left : S ≤ Rsub)
    have hdisj : S ⊓ (ℝ ∙ w) = ⊥ := by
      rw [eq_bot_iff]
      intro z ⟨hzS, hzw⟩
      change z ∈ ℝ ∙ w at hzw
      rw [Submodule.mem_span_singleton] at hzw
      obtain ⟨t, rfl⟩ := hzw
      by_cases ht : t = 0
      · simp [ht]
      · exact absurd (by simpa [ht] using S.smul_mem t⁻¹ hzS) hnot
    have htop : Module.finrank ℝ Rsub = Module.finrank ℝ S + 1 := by
      have hspan_le := Submodule.finrank_sup_add_finrank_inf_eq S (ℝ ∙ w)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hw_ne] at hspan_le
      exact hspan_le
    exact add_left_cancel (hsum.trans htop)
  have hv₂_span : v₂ ∈ ℝ ∙ w₂ := by
    have heq_sub : (ℝ ∙ w₂) = (Sᗮ ⊓ Rsub : Submodule ℝ (EuclideanSpace ℝ n)) :=
      Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hw₂_mem)
        (by rw [finrank_span_singleton hw₂_ne, hfin_orth])
    rw [heq_sub]
    exact ⟨hv₂_orth, hv₂_mem⟩
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hv₂_span
  have hsq := norm_kaczmarzProjLin_sq_eq (hM ℓ) v₂
  have hdot : (M ℓ ⬝ᵥ v₂.ofLp) ^ 2 / (M ℓ ⬝ᵥ M ℓ) = η ^ 2 * ‖v₂‖ ^ 2 := by
    have hinner_v₂ : M ℓ ⬝ᵥ v₂.ofLp = t * ‖w₂‖ ^ 2 := by
      rw [← inner_toLp_left_contr]
      change ⟪w, v₂⟫_ℝ = t * ‖w₂‖ ^ 2
      rw [← ht, real_inner_smul_right]
      have hww₂ : ⟪w, w₂⟫_ℝ = ‖w₂‖ ^ 2 := by
        have hsplit : w = S.starProjection w + w₂ := by simp [w₂]
        have horth : ⟪S.starProjection w, w₂⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal' _ _).mp hw₂_orth _ (S.starProjection_apply_mem w)
        conv_lhs => rw [hsplit, inner_add_left, horth, zero_add, real_inner_self_eq_norm_sq]
      rw [hww₂]
    have hnorm_v₂ : ‖v₂‖ ^ 2 = t ^ 2 * ‖w₂‖ ^ 2 := by
      rw [← ht, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hdiv : M ℓ ⬝ᵥ M ℓ = ‖w‖ ^ 2 := (inner_self_toLp_contr (M ℓ)).symm
    rw [hinner_v₂, hdiv]
    have hw_sq_ne : ‖w‖ ^ 2 ≠ 0 := (pow_pos hw_pos 2).ne'
    simp only [η, div_pow, hnorm_v₂]
    field_simp [hw_sq_ne]
  rw [hdot, show ‖v₂‖ ^ 2 - η ^ 2 * ‖v₂‖ ^ 2 = (1 - η ^ 2) * ‖v₂‖ ^ 2 by ring] at hsq
  have hsqrt_eq := congr_arg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul h1_sub_η_nn,
    Real.sqrt_sq (norm_nonneg _)] at hsqrt_eq

private lemma exists_norm_sub_proj_pair_bound {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) {s : Finset m} {ℓ : m} (c_prev : ℝ)
    (hc0 : 0 ≤ c_prev) (hc1 : c_prev < 1)
    (hnot : WithLp.toLp 2 (M ℓ) ∉
      Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (s : Set m))) :
    ∃ c' ∈ Set.Ioo 0 1,
      ∀ (P₀ : List m) (v : EuclideanSpace ℝ n),
        rowSpanSubmodule M P₀ =
          Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (s : Set m)) →
        (∀ u ∈ rowSpanSubmodule M P₀, ‖kaczmarzSeqLinear M P₀ u‖ ≤ c_prev * ‖u‖) →
        v ∈ rowSpanSubmodule M (P₀ ++ [ℓ]) →
        ‖kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v)‖ ≤ c' * ‖v‖ := by
  let S : Submodule ℝ (EuclideanSpace ℝ n) :=
    Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (s : Set m))
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 (M ℓ)
  let η : ℝ := ‖w - S.starProjection w‖ / ‖w‖
  obtain ⟨⟨hη_pos, hη_le⟩, _⟩ := norm_kaczmarzProjLin_orthocomp M hM hnot w
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
  have hsqrt_lt : Real.sqrt (1 - η ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [sq_pos_of_pos hη_pos]
  let δ : ℝ := ((1 - Real.sqrt (1 - η ^ 2)) / 2) ^ 2
  have hδ_pos : 0 < δ := pow_pos (div_pos (sub_pos.mpr hsqrt_lt) zero_lt_two) 2
  have hδ_le : δ ≤ 1 / 4 := by
    have h0 : 0 ≤ (1 - Real.sqrt (1 - η ^ 2)) / 2 :=
      div_nonneg (sub_nonneg.mpr hsqrt_lt.le) zero_le_two
    have hle : (1 - Real.sqrt (1 - η ^ 2)) / 2 ≤ 1 / 2 := by
      linarith [Real.sqrt_nonneg (1 - η ^ 2)]
    exact (pow_le_pow_left₀ h0 hle 2).trans_eq (by norm_num)
  let b1 : ℝ := Real.sqrt (1 - (1 - c_prev ^ 2) * δ)
  let b2 : ℝ := (1 + Real.sqrt (1 - η ^ 2)) / 2
  let c' : ℝ := max b1 b2
  have hc_sq_pos : 0 < 1 - c_prev ^ 2 := by nlinarith
  have hc_sq_le : 1 - c_prev ^ 2 ≤ 1 := by linarith [sq_nonneg c_prev]
  have hb1_lt : b1 < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [mul_pos hc_sq_pos hδ_pos]
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - η ^ 2) := Real.sqrt_nonneg _
  have hb2_pos : 0 < b2 := by dsimp only [b2]; linarith
  have hb2_lt : b2 < 1 := by dsimp only [b2]; linarith
  refine ⟨c', ⟨lt_of_lt_of_le hb2_pos (le_max_right _ _), max_lt hb1_lt hb2_lt⟩, ?_⟩
  intro P₀ v hP₀ hcontr hv
  by_cases hv0 : v = 0
  · subst hv0; simp
  let Rsub : Submodule ℝ (EuclideanSpace ℝ n) := S ⊔ (ℝ ∙ w)
  have hsub_eq : rowSpanSubmodule M (P₀ ++ [ℓ]) = Rsub := by
    rw [rowSpanSubmodule_append, hP₀]
    congr 1
    rw [rowSpanSubmodule_def]
    simp [w]
  rw [hsub_eq] at hv
  let v₁ : EuclideanSpace ℝ n := S.starProjection v
  let v₂ : EuclideanSpace ℝ n := v - v₁
  have hv₁_mem : v₁ ∈ S := S.starProjection_apply_mem v
  have hv₂_orth : v₂ ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
  have hTv₁ : ‖kaczmarzSeqLinear M P₀ v₁‖ ≤ c_prev * ‖v₁‖ :=
    hcontr v₁ (hP₀.symm ▸ hv₁_mem)
  have hTv₁_mem : kaczmarzSeqLinear M P₀ v₁ ∈ S := by
    dsimp only [S]
    rw [← hP₀]
    exact kaczmarzSeqLinear_mem_rowSpanSubmodule M P₀ (hP₀.symm ▸ hv₁_mem)
  have hTv₂ : kaczmarzSeqLinear M P₀ v₂ = v₂ :=
    kaczmarzSeqLinear_eq_self_of_mem_orthogonal M P₀ (hP₀.symm ▸ hv₂_orth)
  have hsplit : v = v₁ + v₂ := by simp [v₂]
  have hpyth_v : ‖v‖ ^ 2 = ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    have horth : ⟪v₁, v₂⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hv₂_orth _ hv₁_mem
    conv_lhs => rw [hsplit]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hpyth_Tv : ‖kaczmarzSeqLinear M P₀ v‖ ^ 2 ≤ c_prev ^ 2 * ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 := by
    have horth : ⟪kaczmarzSeqLinear M P₀ v₁, v₂⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hv₂_orth _ hTv₁_mem
    have hTsplit : kaczmarzSeqLinear M P₀ v = kaczmarzSeqLinear M P₀ v₁ + v₂ := by
      conv_lhs => rw [hsplit, map_add, hTv₂]
    rw [hTsplit, norm_add_sq_real, horth, mul_zero, add_zero]
    have hsq : ‖kaczmarzSeqLinear M P₀ v₁‖ ^ 2 ≤ c_prev ^ 2 * ‖v₁‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hTv₁ 2
    linarith
  have hbound1 : ‖kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v)‖ ^ 2 ≤
      ‖v‖ ^ 2 - (1 - c_prev ^ 2) * ‖v₁‖ ^ 2 := by
    have hproj := pow_le_pow_left₀ (norm_nonneg _)
      (norm_kaczmarzProjLin_le (M ℓ) (kaczmarzSeqLinear M P₀ v)) 2
    linarith
  obtain ⟨_, hAv₂_norm⟩ := norm_kaczmarzProjLin_orthocomp M hM hnot v hv
  have hbound2 : ‖kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v)‖ ≤
      ‖v₁‖ + Real.sqrt (1 - η ^ 2) * ‖v‖ := by
    have hlin : kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v) =
        kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v₁) + kaczmarzProjLin (M ℓ) v₂ := by
      conv_lhs => rw [hsplit, map_add, hTv₂, map_add]
    rw [hlin]
    refine (norm_add_le _ _).trans (add_le_add
      ((norm_kaczmarzProjLin_le _ _).trans (norm_kaczmarzSeqLinear_le M P₀ v₁)) ?_)
    have hv₂_le : ‖v₂‖ ≤ ‖v‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖v₁‖])
    exact hAv₂_norm.le.trans (mul_le_mul_of_nonneg_left hv₂_le hsqrt_nn)
  by_cases hcase : δ * ‖v‖ ^ 2 ≤ ‖v₁‖ ^ 2
  · refine le_trans
      ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_)
      (mul_le_mul_of_nonneg_right (le_max_left b1 b2) (norm_nonneg v))
    rw [mul_pow, Real.sq_sqrt (by nlinarith [hc_sq_le, hδ_le])]
    have hmul : (1 - c_prev ^ 2) * (δ * ‖v‖ ^ 2) ≤ (1 - c_prev ^ 2) * ‖v₁‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hcase hc_sq_pos.le
    linarith
  · push Not at hcase
    have hv₁_lt : ‖v₁‖ < ((1 - Real.sqrt (1 - η ^ 2)) / 2) * ‖v‖ := by
      have hsq_lt : ‖v₁‖ ^ 2 < (((1 - Real.sqrt (1 - η ^ 2)) / 2) * ‖v‖) ^ 2 := by
        rwa [mul_pow]
      exact (sq_lt_sq₀ (norm_nonneg _) (mul_nonneg
        (div_nonneg (sub_nonneg.mpr hsqrt_lt.le) zero_le_two) (norm_nonneg _))).mp hsq_lt
    have hle2 : ‖kaczmarzProjLin (M ℓ) (kaczmarzSeqLinear M P₀ v)‖ ≤ b2 * ‖v‖ := by
      have hsum_eq : ((1 - Real.sqrt (1 - η ^ 2)) / 2) * ‖v‖ + Real.sqrt (1 - η ^ 2) * ‖v‖ =
          b2 * ‖v‖ := by
        simp only [b2]; ring
      linarith
    exact hle2.trans (mul_le_mul_of_nonneg_right (le_max_right b1 b2) (norm_nonneg v))

private lemma exists_contraction_rank_one {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) (b : m → ℝ)
    {B_rowMax : ℝ} (hB_rowMax_ge : ∀ ℓ : m, |b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖ ≤ B_rowMax)
    (R : List m) (hRne : R ≠ []) (hrank : Module.finrank ℝ (rowSpanSubmodule M R) = 1) :
    ‖kaczmarzSeqOffset M b R‖ ≤ B_rowMax ∧
      ∀ v ∈ rowSpanSubmodule M R, ‖kaczmarzSeqLinear M R v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
  obtain ⟨R₀, ℓ, rfl⟩ := exists_concat_of_ne_nil hRne
  have hw_ne : WithLp.toLp 2 (M ℓ) ≠ 0 := fun h0 ↦
    hM ℓ (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have hw_mem : WithLp.toLp 2 (M ℓ) ∈ rowSpanSubmodule M (R₀ ++ [ℓ]) :=
    rowVec_mem_rowSpanSubmodule (by simp)
  have hspan_eq : rowSpanSubmodule M (R₀ ++ [ℓ]) = ℝ ∙ WithLp.toLp 2 (M ℓ) :=
    (Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem)
      (by rw [finrank_span_singleton hw_ne, hrank])).symm
  have hproj_zero : ∀ u ∈ rowSpanSubmodule M (R₀ ++ [ℓ]), kaczmarzProjLin (M ℓ) u = 0 := by
    intro u hu
    rw [hspan_eq, Submodule.mem_span_singleton] at hu
    obtain ⟨t, rfl⟩ := hu
    rw [map_smul, kaczmarzProjLin_self (hM ℓ), smul_zero]
  constructor
  · rw [kaczmarzSeqOffset_concat]
    have hoff_mem : kaczmarzSeqOffset M b R₀ ∈ rowSpanSubmodule M (R₀ ++ [ℓ]) :=
      rowSpanSubmodule_mono (fun x hx ↦ by simp [hx])
        (kaczmarzSeqOffset_mem_rowSpanSubmodule M b R₀)
    rw [hproj_zero _ hoff_mem, zero_add, norm_kaczmarzAffineOffset (hM ℓ)]
    exact hB_rowMax_ge ℓ
  · intro v hv
    rw [kaczmarzSeqLinear_concat, LinearMap.comp_apply]
    have hT_mem : kaczmarzSeqLinear M R₀ v ∈ rowSpanSubmodule M (R₀ ++ [ℓ]) :=
      kaczmarzSeqLinear_mem_submodule (rowSpanSubmodule_mono fun x hx ↦ by simp [hx]) hv
    rw [hproj_zero _ hT_mem, norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)

private lemma exists_chunk_prefix_contraction {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) (b : m → ℝ)
    {r' : ℕ} (hr2 : 2 ≤ r') {c_prev B_prev B_rowMax c' : ℝ}
    (hB_rowMax_ge : ∀ ℓ : m, |b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖ ≤ B_rowMax)
    (hIH_prev : ∀ R : List m, R ≠ [] → Module.finrank ℝ (rowSpanSubmodule M R) = r' - 1 →
      ‖kaczmarzSeqOffset M b R‖ ≤ B_prev ∧
        ∀ v ∈ rowSpanSubmodule M R, ‖kaczmarzSeqLinear M R v‖ ≤ c_prev * ‖v‖)
    (hc'_pair : ∀ (p : Finset m × m) (P₀ : List m) (v : EuclideanSpace ℝ n),
      WithLp.toLp 2 (M p.2) ∉
        Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m)) →
      rowSpanSubmodule M P₀ =
        Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m)) →
      (∀ u ∈ rowSpanSubmodule M P₀, ‖kaczmarzSeqLinear M P₀ u‖ ≤ c_prev * ‖u‖) →
      v ∈ rowSpanSubmodule M (P₀ ++ [p.2]) →
      ‖kaczmarzProjLin (M p.2) (kaczmarzSeqLinear M P₀ v)‖ ≤ c' * ‖v‖)
    (L : List m) (_hLne : L ≠ []) (hLrank : Module.finrank ℝ (rowSpanSubmodule M L) = r') :
    ∃ P S_tail : List m, L = P ++ S_tail ∧ P ≠ [] ∧
      Module.finrank ℝ (rowSpanSubmodule M P) = r' ∧
      ‖kaczmarzSeqOffset M b P‖ ≤ B_prev + B_rowMax ∧
      (∀ v ∈ rowSpanSubmodule M P, ‖kaczmarzSeqLinear M P v‖ ≤ c' * ‖v‖) := by
  classical
  have hex_k : ∃ k : ℕ, k ≤ L.length ∧ Module.finrank ℝ (rowSpanSubmodule M (L.take k)) = r' :=
    ⟨L.length, le_rfl, by rw [List.take_length]; exact hLrank⟩
  let k := Nat.find hex_k
  have hk_spec := Nat.find_spec hex_k
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
    have h0 : Module.finrank ℝ (rowSpanSubmodule M (L.take k)) = r' := hk_spec.2
    rw [hk_eq, List.take_zero, rowSpanSubmodule_nil, finrank_bot] at h0
    omega
  let P := L.take k
  let S_tail := L.drop k
  have hLP : L = P ++ S_tail := (List.take_append_drop k L).symm
  have hP_len : P.length = k := List.length_take_of_le hk_spec.1
  have hP_ne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨P₀, ℓ, hPeq⟩ := exists_concat_of_ne_nil hP_ne
  have hP₀_len : P₀.length = k - 1 := by
    have := congr_arg List.length hPeq
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hP₀_eq : P₀ = L.take (k - 1) := by
    have htake : P.take (k - 1) = P₀ := by rw [hPeq, List.take_left' hP₀_len]
    rw [← htake, List.take_take, Nat.min_eq_left (Nat.sub_le k 1)]
  have hPrank : Module.finrank ℝ (rowSpanSubmodule M P) = r' := hk_spec.2
  have hP₀_lt : Module.finrank ℝ (rowSpanSubmodule M P₀) < r' := by
    by_contra hge
    have hle : Module.finrank ℝ (rowSpanSubmodule M P₀) ≤ r' := by
      have hmono := Submodule.finrank_mono
        (rowSpanSubmodule_mono (M := M) (R₁ := P₀) (R₂ := P) fun x hx ↦ by rw [hPeq]; simp [hx])
      omega
    have heq : Module.finrank ℝ (rowSpanSubmodule M P₀) = r' := le_antisymm hle (not_lt.mp hge)
    exact Nat.find_min hex_k (by omega : k - 1 < k) ⟨(Nat.sub_le k 1).trans hk_spec.1, hP₀_eq ▸ heq⟩
  have hP_span : rowSpanSubmodule M P = rowSpanSubmodule M P₀ ⊔ (ℝ ∙ WithLp.toLp 2 (M ℓ)) := by
    rw [hPeq, rowSpanSubmodule_append]; congr 1; rw [rowSpanSubmodule_def]; simp
  have hw_ne' : WithLp.toLp 2 (M ℓ) ≠ 0 := fun h0 ↦
    hM ℓ (funext fun i ↦ congr_fun (congr_arg WithLp.ofLp h0) i)
  have hP₀_rank_ge : r' ≤ Module.finrank ℝ (rowSpanSubmodule M P₀) + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (rowSpanSubmodule M P₀)
      (ℝ ∙ WithLp.toLp 2 (M ℓ))
    rw [← hP_span, hPrank, finrank_span_singleton hw_ne'] at hsup
    omega
  have hP₀_rank : Module.finrank ℝ (rowSpanSubmodule M P₀) = r' - 1 := by omega
  have hP₀_ne : P₀ ≠ [] := fun h0 ↦ by
    rw [h0, rowSpanSubmodule_nil, finrank_bot] at hP₀_rank; omega
  have hnot : WithLp.toLp 2 (M ℓ) ∉ rowSpanSubmodule M P₀ := fun hmem ↦ by
    have heq : rowSpanSubmodule M P = rowSpanSubmodule M P₀ := by
      rw [hP_span, sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem)]
    have hrk := hPrank
    rw [heq, hP₀_rank] at hrk
    omega
  have hP₀_finset : rowSpanSubmodule M P₀ =
      Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (P₀.toFinset : Set m)) := by
    rw [rowSpanSubmodule_def]; congr 1; ext x; simp
  rw [hP₀_finset] at hnot
  obtain ⟨hP₀_off, hP₀_lin⟩ := hIH_prev P₀ hP₀_ne hP₀_rank
  refine ⟨P, S_tail, hLP, hP_ne, hk_spec.2, ?_, ?_⟩
  · rw [hPeq, kaczmarzSeqOffset_concat]
    refine (norm_add_le _ _).trans ?_
    rw [norm_kaczmarzAffineOffset (hM ℓ)]
    exact add_le_add ((norm_kaczmarzProjLin_le _ _).trans hP₀_off) (hB_rowMax_ge ℓ)
  · intro v hv
    rw [hPeq] at hv ⊢
    rw [kaczmarzSeqLinear_concat, LinearMap.comp_apply]
    exact hc'_pair (P₀.toFinset, ℓ) P₀ v hnot hP₀_finset hP₀_lin hv

private lemma exists_chunk_decomp_bounds {m n : Type*} [Fintype n]
    (M : Matrix m n ℝ) (b : m → ℝ) {r' : ℕ} (hr1 : 1 ≤ r') {B'' B' c' : ℝ}
    (hc'_nn : 0 ≤ c') (hB''_nn : 0 ≤ B'')
    (hB''_bound : ∀ R : List m, R ≠ [] → Module.finrank ℝ (rowSpanSubmodule M R) < r' →
      ‖kaczmarzSeqOffset M b R‖ ≤ B'')
    (hchunk_exists : ∀ L : List m, L ≠ [] → Module.finrank ℝ (rowSpanSubmodule M L) = r' →
      ∃ P S_tail : List m, L = P ++ S_tail ∧ P ≠ [] ∧
        Module.finrank ℝ (rowSpanSubmodule M P) = r' ∧
        ‖kaczmarzSeqOffset M b P‖ ≤ B' ∧
        (∀ v ∈ rowSpanSubmodule M P, ‖kaczmarzSeqLinear M P v‖ ≤ c' * ‖v‖)) :
    ∀ (len : ℕ) (L : List m), L.length ≤ len → Module.finrank ℝ (rowSpanSubmodule M L) ≤ r' →
      ∃ N : ℕ,
        (Module.finrank ℝ (rowSpanSubmodule M L) < r' → N = 0) ∧
        (Module.finrank ℝ (rowSpanSubmodule M L) = r' → 1 ≤ N) ∧
        ‖kaczmarzSeqOffset M b L‖ ≤ B'' + B' * (∑ i ∈ Finset.range N, c' ^ i) ∧
        (Module.finrank ℝ (rowSpanSubmodule M L) = r' →
          ∀ v ∈ rowSpanSubmodule M L, ‖kaczmarzSeqLinear M L v‖ ≤ c' ^ N * ‖v‖) := by
  intro len
  induction len with
  | zero =>
    intro L hlen _
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    refine ⟨0, fun _ ↦ rfl, fun h ↦ by rw [rowSpanSubmodule_nil, finrank_bot] at h; omega,
      by simp [hB''_nn], fun h ↦ by rw [rowSpanSubmodule_nil, finrank_bot] at h; omega⟩
  | succ len ih_len =>
    intro L hlen hLrank
    rcases lt_or_eq_of_le hLrank with hlt | heq
    · refine ⟨0, fun _ ↦ rfl, fun h ↦ absurd h hlt.ne, ?_, fun h ↦ absurd h hlt.ne⟩
      by_cases hL0 : L = []
      · subst hL0; simp [hB''_nn]
      · simpa using hB''_bound L hL0 hlt
    · have hLne : L ≠ [] := fun h0 ↦ by
        rw [h0, rowSpanSubmodule_nil, finrank_bot] at heq; omega
      obtain ⟨P, S_tail, hLP, hPne, hPrank, hPoff, hPlin⟩ := hchunk_exists L hLne heq
      have hS_len : S_tail.length ≤ len := by
        have hlen_eq : L.length = P.length + S_tail.length := by rw [hLP, List.length_append]
        have hP_pos : 0 < P.length := List.length_pos_of_ne_nil hPne
        omega
      have hS_le_L : rowSpanSubmodule M S_tail ≤ rowSpanSubmodule M L := by
        rw [hLP, rowSpanSubmodule_append]; exact le_sup_right
      have hS_rank_le : Module.finrank ℝ (rowSpanSubmodule M S_tail) ≤ r' :=
        heq ▸ Submodule.finrank_mono hS_le_L
      obtain ⟨N_tail, hN_lt, _, hS_off, hS_lin⟩ := ih_len S_tail hS_len hS_rank_le
      have hP_eq_L : rowSpanSubmodule M P = rowSpanSubmodule M L :=
        Submodule.eq_of_le_of_finrank_eq
          (by rw [hLP, rowSpanSubmodule_append]; exact le_sup_left) (by rw [hPrank, heq])
      refine ⟨N_tail + 1, fun h ↦ absurd heq h.ne, fun _ ↦ by omega, ?_, ?_⟩
      · rw [hLP, kaczmarzSeqOffset_append]
        refine (norm_add_le _ _).trans ?_
        have hvP_in_L : kaczmarzSeqOffset M b P ∈ rowSpanSubmodule M L :=
          hP_eq_L ▸ kaczmarzSeqOffset_mem_rowSpanSubmodule M b P
        have hT_vP : ‖kaczmarzSeqLinear M S_tail (kaczmarzSeqOffset M b P)‖ ≤ c' ^ N_tail * B' := by
          rcases lt_or_eq_of_le hS_rank_le with hS_lt | hS_eq
          · rw [hN_lt hS_lt, pow_zero, one_mul]
            exact (norm_kaczmarzSeqLinear_le M S_tail _).trans hPoff
          · have hS_eq_L : rowSpanSubmodule M S_tail = rowSpanSubmodule M L :=
              Submodule.eq_of_le_of_finrank_eq hS_le_L (by rw [hS_eq, heq])
            exact (hS_lin hS_eq _ (hS_eq_L.symm ▸ hvP_in_L)).trans
              (mul_le_mul_of_nonneg_left hPoff (pow_nonneg hc'_nn _))
        rw [Finset.sum_range_succ, mul_add]
        linarith
      · intro _ v hv
        rw [hLP, kaczmarzSeqLinear_append, LinearMap.comp_apply]
        have hvP_le : ‖kaczmarzSeqLinear M P v‖ ≤ c' * ‖v‖ := hPlin v (hP_eq_L.symm ▸ hv)
        have hvP_mem : kaczmarzSeqLinear M P v ∈ rowSpanSubmodule M L :=
          hP_eq_L ▸ kaczmarzSeqLinear_mem_rowSpanSubmodule M P (hP_eq_L.symm ▸ hv)
        rcases lt_or_eq_of_le hS_rank_le with hS_lt | hS_eq
        · rw [hN_lt hS_lt, zero_add, pow_one]
          exact (norm_kaczmarzSeqLinear_le M S_tail _).trans hvP_le
        · have hS_eq_L : rowSpanSubmodule M S_tail = rowSpanSubmodule M L :=
            Submodule.eq_of_le_of_finrank_eq hS_le_L (by rw [hS_eq, heq])
          refine (hS_lin hS_eq _ (hS_eq_L.symm ▸ hvP_mem)).trans ?_
          rw [pow_succ]
          exact (mul_le_mul_of_nonneg_left hvP_le (pow_nonneg hc'_nn _)).trans_eq (by ring)

private lemma exists_contraction_at_rank {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) (b : m → ℝ) :
    ∀ r' : ℕ, 1 ≤ r' → r' ≤ Fintype.card n →
      ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∃ B : ℝ, 0 ≤ B ∧
        ∀ R : List m, R ≠ [] → Module.finrank ℝ (rowSpanSubmodule M R) = r' →
          ‖kaczmarzSeqOffset M b R‖ ≤ B ∧
            ∀ v ∈ rowSpanSubmodule M R, ‖kaczmarzSeqLinear M R v‖ ≤ c * ‖v‖ := by
  classical
  have : Fintype m := Fintype.ofFinite m
  intro r'
  induction r' using Nat.strong_induction_on with
  | _ r' ih =>
    intro hr1 hrd
    let B_rowMax : ℝ := if hm : Nonempty m then
      Finset.univ.sup' Finset.univ_nonempty (fun ℓ : m ↦ |b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖) else 0
    have hB_rowMax_nn : 0 ≤ B_rowMax := by
      dsimp only [B_rowMax]; split_ifs with hm
      · obtain ⟨ℓ₀⟩ := hm
        exact le_trans (div_nonneg (abs_nonneg _) (norm_nonneg _))
          (Finset.le_sup' (f := fun ℓ : m ↦ |b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖) (Finset.mem_univ ℓ₀))
      · exact le_rfl
    have hB_rowMax_ge (ℓ : m) : |b ℓ| / ‖WithLp.toLp 2 (M ℓ)‖ ≤ B_rowMax := by
      dsimp only [B_rowMax]; rw [dite_eq_left (⟨ℓ⟩ : Nonempty m)]
      exact Finset.le_sup' (f := fun ℓ' : m ↦ |b ℓ'| / ‖WithLp.toLp 2 (M ℓ')‖) (Finset.mem_univ ℓ)
    rcases eq_or_lt_of_le hr1 with rfl | hr2
    · exact ⟨1 / 2, by norm_num, B_rowMax, hB_rowMax_nn,
        fun R hRne hrank ↦ exists_contraction_rank_one M hM b hB_rowMax_ge R hRne hrank⟩
    · obtain ⟨c_prev, hc_prev_mem, B_prev, hB_prev_nn, hIH_prev⟩ :=
        ih (r' - 1) (by omega) (by omega) (by omega)
      have hsub_bounds : ∀ r ∈ Finset.Ico 1 r',
          ∃ B_r ≥ 0, ∀ R : List m, R ≠ [] → Module.finrank ℝ (rowSpanSubmodule M R) = r →
            ‖kaczmarzSeqOffset M b R‖ ≤ B_r := fun r hr ↦ by
        have hmem := Finset.mem_Ico.mp hr
        obtain ⟨_, _, Br, hBr, hprop⟩ := ih r hmem.2 hmem.1 (by omega)
        exact ⟨Br, hBr, fun R hR hrk ↦ (hprop R hR hrk).1⟩
      let B_of : ℕ → ℝ := fun r ↦
        if hr : r ∈ Finset.Ico 1 r' then Classical.choose (hsub_bounds r hr) else 0
      let B'' : ℝ := (Finset.Ico 1 r').sup' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hr2⟩⟩ B_of
      have hB''_nn : 0 ≤ B'' := by
        have h1 : (1 : ℕ) ∈ Finset.Ico 1 r' := Finset.mem_Ico.mpr ⟨le_rfl, hr2⟩
        have hB1 : 0 ≤ B_of 1 := by
          dsimp only [B_of]; rw [dite_eq_left h1]
          exact (Classical.choose_spec (hsub_bounds 1 h1)).1
        exact hB1.trans (Finset.le_sup' B_of h1)
      have hB''_bound : ∀ R : List m, R ≠ [] → Module.finrank ℝ (rowSpanSubmodule M R) < r' →
          ‖kaczmarzSeqOffset M b R‖ ≤ B'' := fun R hR hlt ↦ by
        have hmem : Module.finrank ℝ (rowSpanSubmodule M R) ∈ Finset.Ico 1 r' :=
          Finset.mem_Ico.mpr ⟨rowSpanSubmodule_finrank_pos hM hR, hlt⟩
        have hle_Br :
            ‖kaczmarzSeqOffset M b R‖ ≤ B_of (Module.finrank ℝ (rowSpanSubmodule M R)) := by
          dsimp only [B_of]; rw [dite_eq_left hmem]
          exact (Classical.choose_spec (hsub_bounds _ hmem)).2 R hR rfl
        exact hle_Br.trans (Finset.le_sup' B_of hmem)
      let pairs : Finset (Finset m × m) := Finset.univ.filter fun p : Finset m × m ↦
        WithLp.toLp 2 (M p.2) ∉ Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m))
      have hpair_bound : ∀ p : Finset m × m, ∃ c_p ∈ Set.Ioo (0 : ℝ) 1,
          WithLp.toLp 2 (M p.2) ∉
              Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m)) →
            ∀ (P₀ : List m) (v : EuclideanSpace ℝ n),
              rowSpanSubmodule M P₀ =
                Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m)) →
              (∀ u ∈ rowSpanSubmodule M P₀, ‖kaczmarzSeqLinear M P₀ u‖ ≤ c_prev * ‖u‖) →
              v ∈ rowSpanSubmodule M (P₀ ++ [p.2]) →
              ‖kaczmarzProjLin (M p.2) (kaczmarzSeqLinear M P₀ v)‖ ≤ c_p * ‖v‖ := fun p ↦ by
        by_cases hnot : WithLp.toLp 2 (M p.2) ∉
            Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m))
        · obtain ⟨cp, hcp, hprop⟩ :=
            exists_norm_sub_proj_pair_bound M hM c_prev hc_prev_mem.1.le hc_prev_mem.2 hnot
          exact ⟨cp, hcp, fun _ ↦ hprop⟩
        · exact ⟨1 / 2, by norm_num, fun h ↦ absurd h hnot⟩
      let c_of : Finset m × m → ℝ := fun p ↦ Classical.choose (hpair_bound p)
      let c' : ℝ := if hp : pairs.Nonempty then max (1 / 2) (pairs.sup' hp c_of) else 1 / 2
      have hc'_mem : c' ∈ Set.Ioo (0 : ℝ) 1 := by
        dsimp only [c']; split_ifs with hp
        · exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
            max_lt (by norm_num) ((Finset.sup'_lt_iff hp).mpr fun p _ ↦
              (Classical.choose_spec (hpair_bound p)).1.2)⟩
        · norm_num
      have hc'_pair : ∀ (p : Finset m × m) (P₀ : List m) (v : EuclideanSpace ℝ n),
          WithLp.toLp 2 (M p.2) ∉
            Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m)) →
          rowSpanSubmodule M P₀ =
            Submodule.span ℝ ((fun i ↦ WithLp.toLp 2 (M i)) '' (p.1 : Set m)) →
          (∀ u ∈ rowSpanSubmodule M P₀, ‖kaczmarzSeqLinear M P₀ u‖ ≤ c_prev * ‖u‖) →
          v ∈ rowSpanSubmodule M (P₀ ++ [p.2]) →
          ‖kaczmarzProjLin (M p.2) (kaczmarzSeqLinear M P₀ v)‖ ≤ c' * ‖v‖ := by
        intro p P₀ v hnot hP₀ hcontr hv
        have hp_mem : p ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hnot⟩
        have hcp_le_c' : c_of p ≤ c' := by
          dsimp only [c']; rw [dite_eq_left ⟨p, hp_mem⟩]
          exact le_trans (Finset.le_sup' c_of hp_mem) (le_max_right _ _)
        exact ((Classical.choose_spec (hpair_bound p)).2 hnot P₀ v hP₀ hcontr hv).trans
          (mul_le_mul_of_nonneg_right hcp_le_c' (norm_nonneg v))
      let B' : ℝ := B_prev + B_rowMax
      have hB'_nn : 0 ≤ B' := add_nonneg hB_prev_nn hB_rowMax_nn
      let B : ℝ := B'' + B' / (1 - c')
      refine ⟨c', hc'_mem, B, add_nonneg hB''_nn (div_nonneg hB'_nn (sub_pos.mpr hc'_mem.2).le),
        fun R hRne hrank ↦ ?_⟩
      have hdecomp := exists_chunk_decomp_bounds M b hr1 hc'_mem.1.le hB''_nn hB''_bound
        (fun L hLne hLrk ↦ exists_chunk_prefix_contraction M hM b hr2 hB_rowMax_ge hIH_prev
          hc'_pair L hLne hLrk)
      obtain ⟨N, _, hN1, hR_off, hR_lin⟩ := hdecomp R.length R le_rfl hrank.le
      have hsum_le : ∑ i ∈ Finset.range N, c' ^ i ≤ (1 - c')⁻¹ := by
        rw [geom_sum_eq hc'_mem.2.ne, ← neg_div_neg_eq, neg_sub, neg_sub, ← one_div]
        exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hc'_mem.1.le _))
          (sub_pos.mpr hc'_mem.2).le
      have hpow_le : c' ^ N ≤ c' :=
        (pow_le_pow_of_le_one hc'_mem.1.le hc'_mem.2.le (hN1 hrank)).trans_eq (pow_one c')
      refine ⟨hR_off.trans (show B'' + B' * ∑ i ∈ Finset.range N, c' ^ i ≤ B by
          dsimp only [B]; rw [div_eq_mul_inv]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_le hB'_nn)),
        fun v hv ↦ (hR_lin hrank v hv).trans (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg v))⟩

/-- **Uniform subspace contraction and offset boundedness** for finite sequences of Kaczmarz
updates: given `M : Matrix m n ℝ` with nonzero rows and `b : m → ℝ`, there exist constants
`c r ∈ (0, 1)` and `B r ≥ 0` (`1 ≤ r ≤ |n|`) such that every nonempty row sequence `R` of span
dimension `r` satisfies `‖kaczmarzSeqOffset M b R‖ ≤ B r` and
`‖kaczmarzSeqLinear M R v‖ ≤ c r * ‖v‖` on `rowSpanSubmodule M R`. -/
theorem exists_kaczmarzSeq_contraction_bounds {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) (b : m → ℝ) :
    ∃ (c : ℕ → ℝ) (B : ℕ → ℝ),
      (∀ r, 1 ≤ r → r ≤ Fintype.card n → c r ∈ Set.Ioo 0 1 ∧ 0 ≤ B r) ∧
        ∀ (R : List m), R ≠ [] →
          let r := Module.finrank ℝ (rowSpanSubmodule M R)
          1 ≤ r ∧ r ≤ Fintype.card n ∧
            ‖kaczmarzSeqOffset M b R‖ ≤ B r ∧
            ∀ v ∈ rowSpanSubmodule M R, ‖kaczmarzSeqLinear M R v‖ ≤ c r * ‖v‖ := by
  classical
  have hex : ∀ r : ℕ, ∃ p : ℝ × ℝ,
      (1 ≤ r → r ≤ Fintype.card n → p.1 ∈ Set.Ioo 0 1 ∧ 0 ≤ p.2 ∧
        ∀ R : List m, R ≠ [] → Module.finrank ℝ (rowSpanSubmodule M R) = r →
          ‖kaczmarzSeqOffset M b R‖ ≤ p.2 ∧
            ∀ v ∈ rowSpanSubmodule M R, ‖kaczmarzSeqLinear M R v‖ ≤ p.1 * ‖v‖) := by
    intro r
    by_cases hr : 1 ≤ r ∧ r ≤ Fintype.card n
    · obtain ⟨c, hc, B, hB, hprop⟩ := exists_contraction_at_rank M hM b r hr.1 hr.2
      exact ⟨(c, B), fun _ _ ↦ ⟨hc, hB, hprop⟩⟩
    · exact ⟨(1 / 2, 0), fun h1 h2 ↦ absurd ⟨h1, h2⟩ hr⟩
  let c : ℕ → ℝ := fun r ↦ (Classical.choose (hex r)).1
  let B : ℕ → ℝ := fun r ↦ (Classical.choose (hex r)).2
  refine ⟨c, B, fun r hr1 hrd ↦ ?_, fun R hRne ↦ ?_⟩
  · have h := (Classical.choose_spec (hex r)) hr1 hrd
    exact ⟨h.1, h.2.1⟩
  · dsimp only
    have hr1 : 1 ≤ Module.finrank ℝ (rowSpanSubmodule M R) := rowSpanSubmodule_finrank_pos hM hRne
    have hrd : Module.finrank ℝ (rowSpanSubmodule M R) ≤ Fintype.card n :=
      rowSpanSubmodule_finrank_le M R
    have h := (Classical.choose_spec (hex (Module.finrank ℝ (rowSpanSubmodule M R)))) hr1 hrd
    exact ⟨hr1, hrd, h.2.2 R hRne rfl⟩

/-- **Global affine norm bound for Kaczmarz sequences**: for any `M` with nonzero rows and `b`,
there exists a uniform constant `B_max ≥ 0` such that `‖kaczmarzSeqApply M b R v‖ ≤ ‖v‖ + B_max`
for every `R : List m` and every `v : EuclideanSpace ℝ n`. -/
theorem norm_kaczmarzSeqApply_le_of_contraction {m n : Type*} [Finite m] [Fintype n]
    (M : Matrix m n ℝ) (hM : ∀ ℓ : m, M ℓ ≠ 0) (b : m → ℝ) :
    ∃ B_max : ℝ, 0 ≤ B_max ∧
      ∀ (R : List m) (v : EuclideanSpace ℝ n),
        ‖kaczmarzSeqApply M b R v‖ ≤ ‖v‖ + B_max := by
  obtain ⟨_, B, hB, hR⟩ := exists_kaczmarzSeq_contraction_bounds M hM b
  let B_max : ℝ := ∑ r ∈ Finset.Icc 1 (Fintype.card n), B r
  have hB_max_nn : 0 ≤ B_max := Finset.sum_nonneg fun r hr ↦ by
    have hmem := Finset.mem_Icc.mp hr
    exact (hB r hmem.1 hmem.2).2
  refine ⟨B_max, hB_max_nn, fun R v ↦ ?_⟩
  by_cases hR0 : R = []
  · subst hR0; simp [hB_max_nn]
  · obtain ⟨hr1, hrd, hOff, _⟩ := hR R hR0
    have hB_le : B (Module.finrank ℝ (rowSpanSubmodule M R)) ≤ B_max :=
      Finset.single_le_sum (fun r hr ↦ (hB r (Finset.mem_Icc.mp hr).1
        (Finset.mem_Icc.mp hr).2).2) (Finset.mem_Icc.mpr ⟨hr1, hrd⟩)
    rw [kaczmarzSeqApply_eq_add]
    refine (norm_add_le _ _).trans ?_
    exact add_le_add (norm_kaczmarzSeqLinear_le M R v) (hOff.trans hB_le)

end UniformSubspaceContraction

/-! ### 2. Concrete `Fin 2` Contraction and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2 × Fin 2` non-vacuity witness: the identity matrix `1 : Matrix (Fin 2) (Fin 2) ℝ`
with uniform sampling has `normalizedRowGram` positive definite and satisfies the global affine
norm bound for Kaczmarz sequences. -/
theorem exists_kaczmarzSeq_fin_two_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 1
    let D : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹)
      (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)
    (normalizedRowGram M D Finset.univ).PosDef ∧
      ∃ B_max ≥ 0, ∀ (R : List (Fin 2)) (v : EuclideanSpace ℝ (Fin 2)),
        ‖kaczmarzSeqApply M ![1, 2] R v‖ ≤ ‖v‖ + B_max := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := 1
  let D : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹)
    (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)
  have hM : ∀ ℓ : Fin 2, M ℓ ≠ 0 := fun ℓ h ↦ by
    have := congr_fun h ℓ; simp [M] at this
  have hD : ∀ ℓ ∈ (Finset.univ : Finset (Fin 2)), 0 < D ℓ := fun ℓ _ ↦ by
    simp [D]
  have hspan : Submodule.span ℝ ((fun ℓ ↦ WithLp.toLp 2 (M ℓ)) ''
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v.ofLp 0 • WithLp.toLp 2 (M 0) + v.ofLp 1 • WithLp.toLp 2 (M 1) := by
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [M]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Finset.mem_coe.mpr (Finset.mem_univ 0),
        rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, Finset.mem_coe.mpr (Finset.mem_univ 1),
        rfl⟩))
  exact ⟨posDef_normalizedRowGram_of_span_eq_top (fun ℓ _ ↦ hM ℓ) hD hspan,
    norm_kaczmarzSeqApply_le_of_contraction M hM ![1, 2]⟩

/-- Sharpness witness for the nonzero-row hypothesis: when row `1` is zero
(`M = ![![1, 0], ![0, 0]]`), the sequence `[1]` leaves `kaczmarzSeqLinear M [1] = LinearMap.id`
on `EuclideanSpace ℝ (Fin 2)` and its `normalizedRowGram` fails to be positive definite. -/
theorem not_kaczmarzSeq_contraction_zero_row_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
    let D : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹)
      (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)
    kaczmarzSeqLinear M [1] = LinearMap.id ∧ ¬ (normalizedRowGram M D Finset.univ).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 0]]
  let D : PMF (Fin 2) := PMF.ofFintype (fun _ ↦ (2 : ENNReal)⁻¹)
    (by rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)
  have hlin : kaczmarzSeqLinear M [1] = LinearMap.id := by
    have hM1 : M 1 = 0 := by ext i; fin_cases i <;> simp [M]
    change kaczmarzProjLin (M 1) ∘ₗ LinearMap.id = LinearMap.id
    simp [hM1]
  have hnot : ¬ (normalizedRowGram M D Finset.univ).PosDef := by
    intro hpd
    have hpos := hpd.dotProduct_mulVec_pos (x := ![0, 1]) (fun h ↦ by
      have := congr_fun h 1; simp at this)
    rw [star_trivial] at hpos
    have hzero : (![0, 1] : Fin 2 → ℝ) ⬝ᵥ (normalizedRowGram M D Finset.univ *ᵥ ![0, 1]) = 0 := by
      rw [normalizedRowGram_def]
      simp [Fin.sum_univ_two, M, dotProduct, Matrix.mulVec]
    linarith
  exact ⟨hlin, hnot⟩

end Witnesses

end Matrix

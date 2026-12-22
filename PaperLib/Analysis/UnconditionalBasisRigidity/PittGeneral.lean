module

public import PaperLib.Analysis.UnconditionalBasisRigidity.Equivalence
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import TauCeti.Analysis.Normed.Lp.Basis
import TauCeti.Analysis.Normed.Lp.Dual
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Bases.Basic
import TauCeti.Analysis.Normed.Module.Bases.Map
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.Submodule
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# General Pitt Compactness, Bessaga–Pełczyński Extraction, and `C₀`/`ℓ¹` Subspace Copies

This module develops General Pitt's compactness theorem (`1 ≤ p < q < ∞` and `C₀(ℕ, 𝕜) →L[𝕜] ℓ^p`),
Bessaga–Pełczyński unconditional basic sequence extraction, and Pełczyński's `C₀`/`ℓ¹` subspace
copy and reflexive total-incomparability theorems over `ℝ` or `ℂ`.

## Main declarations

- `lp.isCompactOperator_of_lt`, `ZeroAtInftyContinuousMap.isCompactOperator_to_lp`,
  `lp.not_isCompactOperator_id_two`, `lp.exists_nonzero_isCompactOperator_of_lt`
- `UnconditionalSchauderBasis.exists_block`,
  `UnconditionalSchauderBasis.exists_closed_infinite_unconditionalBasis`
- `ZeroAtInftyContinuousMap.exists_closed_equiv_self`,
  `ZeroAtInftyContinuousMap.moduleFinite_of_closed_of_embed_reflexive`,
  `lp.exists_closed_equiv_one`, `lp.moduleFinite_of_closed_one_of_embed_reflexive`

## References

* Sanne ter Horst, Niels Jakob Laustsen, *Equivalence after extension and Schur coupling for
  Fredholm operators on Banach spaces*, arXiv:2210.16926 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Finset Function Metric NormedSpace Set Topology
open scoped BigOperators ENNReal NNReal lp ZeroAtInfty

/-! ### Section 1: General Pitt's Compactness Theorem (`thm:ubr-pitt-general`) -/

section PittHelpers

private def lpCutoffProj (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (N : ℕ) :
    ℓ^p(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) :=
  (lp.unconditionalBasis hp).proj (Finset.range N)

private lemma lpCutoffProj_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) (x : ℓ^p(ℕ, 𝕜)) (i : ℕ) :
    lpCutoffProj 𝕜 p hp N x i = if i < N then x i else 0 := by
  simpa [lpCutoffProj, Finset.mem_range] using
    lp.unconditionalBasis_proj_apply (ι := ℕ) (𝕜 := 𝕜) hp (Finset.range N) x i

private lemma norm_lpCutoffProj_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (N : ℕ) : ‖lpCutoffProj 𝕜 p hp N‖ ≤ 1 :=
  lp.norm_unconditionalBasis_proj_le hp (Finset.range N)

private lemma tendsto_lpCutoffProj {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (x : ℓ^p(ℕ, 𝕜)) : Tendsto (fun N ↦ lpCutoffProj 𝕜 p hp N x) atTop (𝓝 x) := by
  simpa [lpCutoffProj, GeneralSchauderBasis.proj_apply] using
    ((lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) hp).expansion x).tendsto_sum_nat

private lemma isCompactOperator_comp_basisProj {𝕜 X E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (T : X →L[𝕜] E) (N : ℕ) :
    IsCompactOperator (T.comp (b.proj (Finset.range N)) : X →L[𝕜] E) := by
  have heq : (T.comp (b.proj (Finset.range N)) : X →L[𝕜] E) =
      ∑ n ∈ Finset.range N,
        ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (T (b n))).comp (b.coord n) := by
    ext x
    simp [GeneralSchauderBasis.proj_apply, map_sum, map_smul, ContinuousLinearMap.smulRight_apply]
  rw [heq]; clear heq
  induction N with
  | zero => simpa using isCompactOperator_zero (M₁ := X) (M₂ := E)
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hterm : IsCompactOperator
        ((((ContinuousLinearMap.id 𝕜 𝕜).smulRight (T (b N))).comp (b.coord N)) : X →L[𝕜] E) := by
      rw [ContinuousLinearMap.coe_comp]
      exact (isCompactOperator_of_locallyCompactSpace_dom (b.coord N)).clm_comp _
    exact ih.add hterm

private def c0CutoffProj (𝕜 : Type*) [RCLike 𝕜] (N : ℕ) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).proj (Finset.range N)

private lemma c0CutoffProj_apply {𝕜 : Type*} [RCLike 𝕜] (N : ℕ) (f : C₀(ℕ, 𝕜)) (k : ℕ) :
    c0CutoffProj 𝕜 N f k = if k < N then f k else 0 := by
  simpa [c0CutoffProj, Finset.mem_range] using
    ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply (ι := ℕ) (𝕜 := 𝕜) (Finset.range N) f k

private lemma tendsto_c0CutoffProj {𝕜 : Type*} [RCLike 𝕜] (f : C₀(ℕ, 𝕜)) :
    Tendsto (fun N ↦ c0CutoffProj 𝕜 N f) atTop (𝓝 f) := by
  simpa [c0CutoffProj, GeneralSchauderBasis.proj_apply] using
    ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)).expansion f).tendsto_sum_nat

private lemma norm_sum_disjoint_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {ι : Type*} (s : Finset ι) {u : ι → ℓ^p(ℕ, 𝕜)}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ k, u i k = 0 ∨ u j k = 0) :
    ‖∑ i ∈ s, u i‖ ^ p.toReal = ∑ i ∈ s, ‖u i‖ ^ p.toReal := by
  classical
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  rw [lp.norm_rpow_eq_tsum hp0]
  have hpoint (k : ℕ) : ‖(∑ i ∈ s, u i) k‖ ^ p.toReal = ∑ i ∈ s, ‖u i k‖ ^ p.toReal := by
    rw [FunLike.coe_sum, Finset.sum_apply]
    by_cases hex : ∃ i ∈ s, u i k ≠ 0
    · obtain ⟨i₀, hi₀, hne⟩ := hex
      rw [Finset.sum_eq_single i₀ (fun j hj hji ↦ (hdisj j hj i₀ hi₀ hji k).resolve_right hne)
            (fun h ↦ (h hi₀).elim),
          Finset.sum_eq_single i₀ (fun j hj hji ↦ by
            rw [(hdisj j hj i₀ hi₀ hji k).resolve_right hne, norm_zero, Real.zero_rpow hp0.ne'])
            (fun h ↦ (h hi₀).elim)]
    · push Not at hex
      rw [Finset.sum_eq_zero fun i hi ↦ hex i hi, norm_zero, Real.zero_rpow hp0.ne',
        Finset.sum_eq_zero fun i hi ↦ by rw [hex i hi, norm_zero, Real.zero_rpow hp0.ne']]
  simp_rw [hpoint]
  rw [Summable.tsum_finsetSum fun i _ ↦ (lp.memℓp (u i)).summable hp0]
  exact Finset.sum_congr rfl fun i _ ↦ (lp.norm_rpow_eq_tsum hp0 (u i)).symm

private lemma norm_lpCutoffProj_sub_le {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (N : ℕ) (x : ℓ^p(ℕ, 𝕜)) :
    ‖x - lpCutoffProj 𝕜 p hp N x‖ ≤ ‖x‖ := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  refine lp.norm_le_of_forall_sum_le hp0 (norm_nonneg x) fun s ↦ ?_
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (lp.sum_rpow_le_norm_rpow hp0 x s)
  change ‖x i - lpCutoffProj 𝕜 p hp N x i‖ ^ p.toReal ≤ _
  rw [lpCutoffProj_apply]
  split_ifs <;> simp [Real.zero_rpow hp0.ne', Real.rpow_nonneg (norm_nonneg _)]

private lemma tendsto_dual_comp_sub_cutoff {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (P : ℕ → X →L[𝕜] X) (singleX : ℕ → X)
    (hP_single : ∀ M n, P M (singleX n) = if n < M then singleX n else 0)
    (e : StrongDual 𝕜 X ≃ₗᵢ[𝕜] ℓ^r(ℕ, 𝕜)) (he : ∀ g n, e g n = g (singleX n))
    (f : StrongDual 𝕜 X) :
    Tendsto (fun M ↦ ‖f.comp (ContinuousLinearMap.id 𝕜 X - P M)‖) atTop (𝓝 0) := by
  let a : ℓ^r(ℕ, 𝕜) := e f
  have hnorm_eq (M : ℕ) :
      ‖f.comp (ContinuousLinearMap.id 𝕜 X - P M)‖ = ‖a - lpCutoffProj 𝕜 r hr M a‖ := by
    rw [← e.norm_map]; congr 1; ext n
    simp only [he, ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply,
      lpCutoffProj_apply, hP_single M n, a]
    split_ifs <;> simp
  simp_rw [hnorm_eq]
  have ht := tendsto_lpCutoffProj hr a
  simpa only [sub_self, norm_zero, norm_sub_rev] using (ht.sub_const a).norm

private lemma tendsto_dual_comp_sub_lpCutoffProj {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq1 : 1 < q) (hq : q ≠ ∞) (f : StrongDual 𝕜 ℓ^q(ℕ, 𝕜)) :
    Tendsto (fun M ↦ ‖f.comp (ContinuousLinearMap.id 𝕜 ℓ^q(ℕ, 𝕜) - lpCutoffProj 𝕜 q hq M)‖)
      atTop (𝓝 0) := by
  have : Fact (1 ≤ q.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ q⟩
  have hq'_top : q.conjExponent ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt _ q).2 hq1).ne
  refine tendsto_dual_comp_sub_cutoff hq'_top (lpCutoffProj 𝕜 q hq) (fun n ↦ lp.single q n 1)
    (fun M n ↦ ?_) (lp.dualEquiv 𝕜 ℕ q.conjExponent q hq).symm (fun g n ↦ by simp) f
  ext k; rw [lpCutoffProj_apply]
  by_cases hkn : k = n
  · subst hkn; by_cases hk : k < M <;> simp [hk, lp.single_apply]
  · by_cases hk : k < M <;> split_ifs <;> simp [lp.single_apply, hkn]

private lemma tendsto_dual_comp_sub_c0CutoffProj {𝕜 : Type*} [RCLike 𝕜]
    (f : StrongDual 𝕜 C₀(ℕ, 𝕜)) :
    Tendsto (fun M ↦ ‖f.comp (ContinuousLinearMap.id 𝕜 C₀(ℕ, 𝕜) - c0CutoffProj 𝕜 M)‖)
      atTop (𝓝 0) := by
  refine tendsto_dual_comp_sub_cutoff ENNReal.one_ne_top (c0CutoffProj 𝕜)
    (fun n ↦ ZeroAtInftyContinuousMap.single n 1) (fun M n ↦ ?_)
    (ZeroAtInftyContinuousMap.dualEquiv 𝕜 ℕ).symm (fun g n ↦ by simp) f
  ext k; rw [c0CutoffProj_apply]
  by_cases hkn : k = n
  · subst hkn; by_cases hk : k < M <;> simp [hk]
  · by_cases hk : k < M <;> split_ifs <;> simp [hkn]

private lemma lp_norm_disjoint_block_lower {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) {m : ℕ} {v w : Fin m → ℓ^p(ℕ, 𝕜)} {δ η : ℝ} (hδ : 0 < δ)
    (hv_ge : ∀ j, δ ≤ ‖v j‖)
    (hv_disj : ∀ i j : Fin m, i ≠ j → ∀ k, v i k = 0 ∨ v j k = 0)
    (hwv : ∀ j, ‖w j - v j‖ ≤ η) :
    (m : ℝ) ^ (1 / p.toReal) * δ - (m : ℝ) * η ≤ ‖∑ j : Fin m, w j‖ := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hv_sum : (m : ℝ) ^ (1 / p.toReal) * δ ≤ ‖∑ j : Fin m, v j‖ := by
    have hpow : (m : ℝ) * δ ^ p.toReal ≤ ‖∑ j : Fin m, v j‖ ^ p.toReal := by
      rw [norm_sum_disjoint_lp hp Finset.univ (fun i _ j _ hij k ↦ hv_disj i j hij k)]
      calc (m : ℝ) * δ ^ p.toReal = ∑ _j : Fin m, δ ^ p.toReal := by simp
        _ ≤ ∑ j : Fin m, ‖v j‖ ^ p.toReal :=
            Finset.sum_le_sum fun j _ ↦ Real.rpow_le_rpow hδ.le (hv_ge j) hp0.le
    have h1 := Real.rpow_le_rpow (by positivity) hpow (inv_nonneg.mpr hp0.le)
    rw [Real.mul_rpow (Nat.cast_nonneg m) (Real.rpow_nonneg hδ.le _),
      ← Real.rpow_mul hδ.le, mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp0.ne', Real.rpow_one,
      ← one_div] at h1
    exact h1
  have herr : ‖∑ j : Fin m, (w j - v j)‖ ≤ (m : ℝ) * η :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ hwv j).trans_eq (by simp))
  have htri : ‖∑ j : Fin m, v j‖ ≤ ‖∑ j : Fin m, w j‖ + ‖∑ j : Fin m, (w j - v j)‖ := by
    rw [show (∑ j : Fin m, v j) = (∑ j : Fin m, w j) - ∑ j : Fin m, (w j - v j) by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by abel]
    exact norm_sub_le _ _
  linarith

private lemma lp_norm_disjoint_block_sum_le_pow {𝕜 : Type*} [RCLike 𝕜] {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {m : ℕ} {u : Fin m → ℓ^q(ℕ, 𝕜)}
    (hu_le : ∀ j, ‖u j‖ ≤ 1)
    (hu_disj : ∀ i j : Fin m, i ≠ j → ∀ k, u i k = 0 ∨ u j k = 0) :
    ‖∑ j : Fin m, u j‖ ≤ (m : ℝ) ^ (1 / q.toReal) := by
  have hq0 : 0 < q.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ q)).ne' hq
  have hpow : ‖∑ j : Fin m, u j‖ ^ q.toReal ≤ (m : ℝ) := by
    rw [norm_sum_disjoint_lp hq Finset.univ (fun i _ j _ hij k ↦ hu_disj i j hij k)]
    calc ∑ j : Fin m, ‖u j‖ ^ q.toReal
        ≤ ∑ _j : Fin m, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦
          (Real.rpow_le_rpow (norm_nonneg _) (hu_le j) hq0.le).trans_eq (Real.one_rpow _)
      _ = (m : ℝ) := by simp
  have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow (inv_nonneg.mpr hq0.le)
  rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hq0.ne', Real.rpow_one, ← one_div] at h1

private lemma exists_nat_mul_rpow_lt_mul_rpow {a b : ℝ} (hba : b < a) {c d : ℝ} (hc : 0 < c) :
    ∃ m : ℕ, 0 < m ∧ d * (m : ℝ) ^ b < c * (m : ℝ) ^ a := by
  have hab : 0 < a - b := sub_pos.mpr hba
  have htend : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (a - b)) atTop atTop :=
    (tendsto_rpow_atTop hab).comp tendsto_natCast_atTop_atTop
  obtain ⟨m₀, hm₀⟩ := (tendsto_atTop.mp htend (max (d / c + 1) 1)).exists_forall_of_atTop
  let m : ℕ := max m₀ 1
  have hm0 : 0 < m := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  have hm_ge : max (d / c + 1) 1 ≤ (m : ℝ) ^ (a - b) := hm₀ m (le_max_left _ _)
  have hlt : d / c < (m : ℝ) ^ (a - b) := by linarith [le_max_left (d / c + 1) 1]
  refine ⟨m, hm0, ?_⟩
  have hmul : d < c * (m : ℝ) ^ (a - b) := by rwa [div_lt_iff₀ hc, mul_comm] at hlt
  have hpow_pos : (0 : ℝ) < (m : ℝ) ^ b := Real.rpow_pos_of_pos hm_pos b
  have h1 : d * (m : ℝ) ^ b < c * (m : ℝ) ^ (a - b) * (m : ℝ) ^ b :=
    mul_lt_mul_of_pos_right hmul hpow_pos
  rwa [mul_assoc, ← Real.rpow_add hm_pos, sub_add_cancel] at h1

private lemma norm_lpCutoffProj_apply_le_sum {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ ∞) (L : ℕ) (y : ℓ^p(ℕ, 𝕜)) :
    ‖lpCutoffProj 𝕜 p hp L y‖ ≤ ∑ r ∈ Finset.range L, ‖y r‖ := by
  have heq : lpCutoffProj 𝕜 p hp L y = ∑ r ∈ Finset.range L, lp.single p r (y r) := by
    ext k; rw [lpCutoffProj_apply, FunLike.coe_sum, Finset.sum_apply]
    simp [lp.single_apply, Pi.single_apply]
  rw [heq]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun r _ ↦ by
    rw [lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p))])

private lemma isCompactOperator_pitt_core {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (P : ℕ → E →L[𝕜] E) (hP_norm : ∀ N, ‖P N‖ ≤ 1)
    (hP_sub_norm : ∀ N (x : E), ‖x - P N x‖ ≤ ‖x‖)
    (hP_tend : ∀ x : E, Tendsto (fun N ↦ P N x) atTop (𝓝 x))
    (hdual_tend : ∀ f : StrongDual 𝕜 E,
      Tendsto (fun M ↦ ‖f.comp (ContinuousLinearMap.id 𝕜 E - P M)‖) atTop (𝓝 0))
    (eval : E → ℕ → 𝕜) (heval_vanish : ∀ (x : E) (N M : ℕ), N ≤ M →
      ∀ k, k < N ∨ M ≤ k → eval (P M (x - P N x)) k = 0)
    {b_exp : ℝ} (hb_lt : b_exp < 1 / p.toReal)
    (hdisj_upp : ∀ (m : ℕ) (u : Fin m → E), (∀ j, ‖u j‖ ≤ 1) →
      (∀ i j : Fin m, i ≠ j → ∀ k, eval (u i) k = 0 ∨ eval (u j) k = 0) →
      ‖∑ j : Fin m, u j‖ ≤ (m : ℝ) ^ b_exp)
    (T : E →L[𝕜] ℓ^p(ℕ, 𝕜))
    (hP_comp : ∀ N, IsCompactOperator (T.comp (P N) : E →L[𝕜] ℓ^p(ℕ, 𝕜))) :
    IsCompactOperator T := by
  classical
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun N ↦ T.comp (P N)) ?_
    (Eventually.of_forall hP_comp)
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  set δ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨m, hm0, hm_ineq⟩ :=
    exists_nat_mul_rpow_lt_mul_rpow hb_lt (c := δ / 2) (d := ‖T‖) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm0
  set η := ((m : ℝ) ^ (1 / p.toReal) * δ / 2) / (m : ℝ)
  have hη : 0 < η := by positivity
  set η' := min η (ε / 4)
  have hη' : 0 < η' := lt_min hη hδ
  have hstep : ∀ N L : ℕ, ∃ (N' L' : ℕ) (u : E) (v : ℓ^p(ℕ, 𝕜)),
      N ≤ N' ∧ L ≤ L' ∧ ‖u‖ ≤ 1 ∧ (∀ k, k < N ∨ N' ≤ k → eval u k = 0) ∧
      (∀ k, k < L ∨ L' ≤ k → v k = 0) ∧ δ ≤ ‖v‖ ∧ ‖T u - v‖ ≤ η' := by
    intro N L
    have htail_L : ∃ M₀ ≥ N, ∀ M ≥ M₀,
        ∀ x : E, ‖x‖ ≤ 1 → ‖lpCutoffProj 𝕜 p hp L (T (x - P M x))‖ ≤ η' / 2 := by
      have heach (r : ℕ) : ∃ M_r : ℕ, ∀ M ≥ M_r,
          ‖((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p r).comp T).comp
              (ContinuousLinearMap.id 𝕜 E - P M)‖ ≤ (η' / 2) / (L + 1 : ℝ) := by
        have ht := hdual_tend ((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p r).comp T)
        obtain ⟨M_r, hM_r⟩ := Metric.tendsto_atTop.mp ht ((η' / 2) / (L + 1 : ℝ)) (by positivity)
        exact ⟨M_r, fun M hM ↦ by
          have h1 := hM_r M hM; rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
          exact h1.le⟩
      choose Mr hMr using heach
      refine ⟨max N ((Finset.range L).sup Mr), le_max_left _ _, fun M hM x hx ↦ ?_⟩
      refine (norm_lpCutoffProj_apply_le_sum hp L _).trans ?_
      have hterm (r : ℕ) (hr : r ∈ Finset.range L) :
          ‖T (x - P M x) r‖ ≤ (η' / 2) / (L + 1 : ℝ) := by
        have hMrM : Mr r ≤ M := (Finset.le_sup hr).trans ((le_max_right _ _).trans hM)
        have h1 := (((lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) p r).comp T).comp
          (ContinuousLinearMap.id 𝕜 E - P M)).le_opNorm x
        exact h1.trans ((mul_le_mul_of_nonneg_right (hMr r M hMrM) (norm_nonneg x)).trans
          (mul_le_of_le_one_right (by positivity) hx))
      calc ∑ r ∈ Finset.range L, ‖T (x - P M x) r‖
          ≤ ∑ _r ∈ Finset.range L, (η' / 2) / (L + 1 : ℝ) := Finset.sum_le_sum hterm
        _ = (L : ℝ) * ((η' / 2) / (L + 1 : ℝ)) := by simp
        _ ≤ (L + 1 : ℝ) * ((η' / 2) / (L + 1 : ℝ)) := by gcongr; linarith
        _ = η' / 2 := mul_div_cancel₀ _ (by positivity)
    obtain ⟨M₀, hNM₀, hM₀⟩ := htail_L
    obtain ⟨M, hM₀M, hdist⟩ := hfreq M₀
    rw [dist_eq_norm, norm_sub_rev] at hdist
    have hnot_le : ¬ ‖T - T.comp (P M)‖ ≤ (3 / 4 : ℝ) * ε := not_le.mpr (by linarith)
    rw [ContinuousLinearMap.opNorm_le_iff (by positivity)] at hnot_le; push Not at hnot_le
    obtain ⟨f, hf⟩ := hnot_le
    have hf_pos : 0 < ‖f‖ := by
      by_contra hle
      simp [norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg f))] at hf
    let g : E := ((‖f‖ : ℝ) : 𝕜)⁻¹ • f
    have hg_norm : ‖g‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
    let h : E := g - P M g
    have hTh : (3 / 4 : ℝ) * ε < ‖T h‖ := by
      rw [show T h = (T - T.comp (P M)) g by simp [h, map_sub], map_smul, norm_smul, norm_inv,
        RCLike.norm_ofReal, abs_of_pos hf_pos, inv_mul_eq_div, lt_div_iff₀ hf_pos]
      exact hf
    have hPL_Th : ‖lpCutoffProj 𝕜 p hp L (T h)‖ ≤ η' / 2 := hM₀ M hM₀M g hg_norm.le
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp
      ((T.continuous.tendsto h).comp (hP_tend h)) (η' / 6) (by positivity)
    let N' : ℕ := max (max K₀ N) M
    have hN'_dist : dist (T (P N' h)) (T h) < η' / 6 :=
      hK₀ N' ((le_max_left _ _).trans (le_max_left _ _))
    have hNN' : N ≤ N' := (le_max_right _ _).trans (le_max_left _ _)
    let u : E := P N' h
    have hu_norm : ‖u‖ ≤ 1 := by
      calc ‖u‖ ≤ ‖P N'‖ * ‖h‖ := (P N').le_opNorm h
        _ ≤ 1 * ‖g‖ := mul_le_mul (hP_norm N') (hP_sub_norm M g) (norm_nonneg h) zero_le_one
        _ = 1 := by rw [one_mul, hg_norm]
    have hu_supp (k : ℕ) (hk : k < N ∨ N' ≤ k) : eval u k = 0 :=
      heval_vanish g M N' (le_max_right _ _) k
        (hk.imp (fun hkN ↦ lt_of_lt_of_le hkN (hNM₀.trans hM₀M)) id)
    have hTu_sub_Th : ‖T u - T h‖ < η' / 6 := by simpa only [dist_eq_norm] using hN'_dist
    have hPL_Tu : ‖lpCutoffProj 𝕜 p hp L (T u)‖ ≤ (2 / 3 : ℝ) * η' := by
      rw [show lpCutoffProj 𝕜 p hp L (T u) =
        lpCutoffProj 𝕜 p hp L (T u - T h) + lpCutoffProj 𝕜 p hp L (T h) by
          rw [← map_add, sub_add_cancel]]
      have h1 : ‖lpCutoffProj 𝕜 p hp L (T u - T h)‖ ≤ ‖T u - T h‖ :=
        ((lpCutoffProj 𝕜 p hp L).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_lpCutoffProj_le hp L))
      linarith [norm_add_le (lpCutoffProj 𝕜 p hp L (T u - T h)) (lpCutoffProj 𝕜 p hp L (T h))]
    obtain ⟨L₀, hL₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_lpCutoffProj hp (T u)) (η' / 3) (by positivity)
    let L' : ℕ := max L₀ L
    have hL'_dist : dist (lpCutoffProj 𝕜 p hp L' (T u)) (T u) < η' / 3 := hL₀ L' (le_max_left _ _)
    have hLL' : L ≤ L' := le_max_right _ _
    let v : ℓ^p(ℕ, 𝕜) := lpCutoffProj 𝕜 p hp L' (T u) - lpCutoffProj 𝕜 p hp L (T u)
    have hv_supp (k : ℕ) (hk : k < L ∨ L' ≤ k) : v k = 0 := by
      change lpCutoffProj 𝕜 p hp L' (T u) k - lpCutoffProj 𝕜 p hp L (T u) k = 0
      rw [lpCutoffProj_apply, lpCutoffProj_apply]
      rcases hk with hkL | hL'k
      · simp [hkL, lt_of_lt_of_le hkL hLL']
      · simp [not_lt.mpr (hLL'.trans hL'k), not_lt.mpr hL'k]
    have hTuv : ‖T u - v‖ ≤ η' := by
      rw [show T u - v = (T u - lpCutoffProj 𝕜 p hp L' (T u)) + lpCutoffProj 𝕜 p hp L (T u) by
        dsimp only [v]; abel]
      have h1 : ‖T u - lpCutoffProj 𝕜 p hp L' (T u)‖ < η' / 3 := by
        rw [norm_sub_rev, ← dist_eq_norm]; exact hL'_dist
      linarith [norm_add_le (T u - lpCutoffProj 𝕜 p hp L' (T u)) (lpCutoffProj 𝕜 p hp L (T u))]
    have hv_ge : δ ≤ ‖v‖ := by
      have htri1 : ‖T h‖ ≤ ‖T u‖ + ‖T u - T h‖ := by
        nth_rw 1 [show T h = T u - (T u - T h) by abel]; exact norm_sub_le _ _
      have htri2 : ‖T u‖ ≤ ‖v‖ + ‖T u - v‖ := by
        nth_rw 1 [show T u = v + (T u - v) by abel]; exact norm_add_le _ _
      have := min_le_right η (ε / 4); dsimp only [δ]; linarith
    exact ⟨N', L', u, v, hNN', hLL', hu_norm, hu_supp, hv_supp, hv_ge, hTuv⟩
  let cut : ℕ → ℕ × ℕ := Nat.rec (0, 0) fun _ p ↦
    ((hstep p.1 p.2).choose, (hstep p.1 p.2).choose_spec.choose)
  let u : ℕ → E := fun j ↦ (hstep (cut j).1 (cut j).2).choose_spec.choose_spec.choose
  let v : ℕ → ℓ^p(ℕ, 𝕜) :=
    fun j ↦ (hstep (cut j).1 (cut j).2).choose_spec.choose_spec.choose_spec.choose
  have hspec (j : ℕ) := (hstep (cut j).1 (cut j).2).choose_spec.choose_spec.choose_spec.choose_spec
  have hcut1_mono : Monotone (fun j ↦ (cut j).1) := monotone_nat_of_le_succ fun j ↦ (hspec j).1
  have hcut2_mono : Monotone (fun j ↦ (cut j).2) := monotone_nat_of_le_succ fun j ↦ (hspec j).2.1
  have hdisj_of {f : ℕ → ℕ → 𝕜} {c : ℕ → ℕ} (hc : Monotone c)
      (hsupp : ∀ j k, k < c j ∨ c (j + 1) ≤ k → f j k = 0)
      (i j : Fin m) (hij : i ≠ j) (k : ℕ) : f i.val k = 0 ∨ f j.val k = 0 := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (lt_or_ge k (c j.val)).imp_left (fun hk ↦ hsupp j.val k (Or.inl hk)) |>.symm.imp_left
        fun hk ↦ hsupp i.val k (Or.inr ((hc (Nat.succ_le_of_lt hlt)).trans hk))
    · exact (lt_or_ge k (c i.val)).imp_left (fun hk ↦ hsupp i.val k (Or.inl hk)) |>.imp_right
        fun hk ↦ hsupp j.val k (Or.inr ((hc (Nat.succ_le_of_lt hgt)).trans hk))
  have hu_disj := hdisj_of hcut1_mono (fun j k hk ↦ (hspec j).2.2.2.1 k hk)
  have hv_disj := hdisj_of hcut2_mono (fun j k hk ↦ (hspec j).2.2.2.2.1 k hk)
  have hlow := lp_norm_disjoint_block_lower hp hδ (v := fun j : Fin m ↦ v j.val)
    (w := fun j : Fin m ↦ T (u j.val)) (fun j ↦ (hspec j.val).2.2.2.2.2.1) hv_disj
    (fun j ↦ ((hspec j.val).2.2.2.2.2.2).trans (min_le_left _ _))
  have hupp : ‖∑ j : Fin m, T (u j.val)‖ ≤ ‖T‖ * (m : ℝ) ^ b_exp := by
    rw [← map_sum]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (hdisj_upp m (fun j ↦ u j.val) (fun j ↦ (hspec j.val).2.2.1) hu_disj) (norm_nonneg T))
  have hmη : (m : ℝ) * η = (m : ℝ) ^ (1 / p.toReal) * δ / 2 := mul_div_cancel₀ _ hm_pos.ne'
  linarith

end PittHelpers

namespace lp

/-- **General Pitt's Compactness Theorem (`1 ≤ p < q < ∞`)**: over `ℝ` or `ℂ`, every continuous
linear operator `T : ℓ^q(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)` is compact. -/
theorem isCompactOperator_of_lt {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) (hq : q ≠ ∞)
    (T : ℓ^q(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)) : IsCompactOperator T := by
  have hp : p ≠ ∞ := ne_top_of_lt hpq
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  have hq1 : 1 < q := lt_of_le_of_lt (Fact.out : 1 ≤ p) hpq
  have hinv_lt : 1 / q.toReal < 1 / p.toReal :=
    one_div_lt_one_div_of_lt hp0 ((ENNReal.toReal_lt_toReal hp hq).mpr hpq)
  refine isCompactOperator_pitt_core hp (lpCutoffProj 𝕜 q hq) (norm_lpCutoffProj_le hq)
    (norm_lpCutoffProj_sub_le hq) (tendsto_lpCutoffProj hq)
    (tendsto_dual_comp_sub_lpCutoffProj hq1 hq) (fun x k ↦ x k) ?_ hinv_lt
    (fun _ _ hu hdisj ↦ lp_norm_disjoint_block_sum_le_pow hq hu hdisj) T
    (isCompactOperator_comp_basisProj (lp.unconditionalBasis hq) T)
  intro x N M _ k hk
  rw [lpCutoffProj_apply]
  split_ifs with hkM
  · rcases hk with hkN | _
    · change x k - lpCutoffProj 𝕜 q hq N x k = 0; rw [lpCutoffProj_apply]; simp [hkN]
    · omega
  · rfl

/-- **Sharpness witness for Pitt's theorem**: the identity on `ℓ^2(ℕ, 𝕜)` is not compact. -/
theorem not_isCompactOperator_id_two (𝕜 : Type*) [RCLike 𝕜] :
    ¬ IsCompactOperator (ContinuousLinearMap.id 𝕜 ℓ^2(ℕ, 𝕜)) := fun h ↦ by
  have : FiniteDimensional 𝕜 ℓ^2(ℕ, 𝕜) := FiniteDimensional.of_isCompactOperator_id h
  have hli : LinearIndependent 𝕜 (fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ 𝕜) 2 n (1 : 𝕜)) := by
    rw [linearIndependent_iff']; intro s c hc i hi
    simpa only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, lp.single_apply,
      Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte,
      FunLike.coe_zero, Pi.zero_apply] using congrArg (fun x : ℓ^2(ℕ, 𝕜) ↦ x i) hc
  exact Module.Finite.not_linearIndependent_of_infinite _ hli

/-- **Non-vacuity witness for Pitt's theorem**: for any `1 ≤ p < q < ∞`, there exists a nonzero
compact continuous linear operator `ℓ^q(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)` (the first-coordinate rank-one
projection). -/
theorem exists_nonzero_isCompactOperator_of_lt (𝕜 : Type*) [RCLike 𝕜] {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p < q) (hq : q ≠ ∞) :
    ∃ T : ℓ^q(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜), T ≠ 0 ∧ IsCompactOperator T := by
  let T : ℓ^q(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) :=
    (lp.evalCLM 𝕜 (fun _ : ℕ ↦ 𝕜) q 0).smulRight (lp.single p 0 (1 : 𝕜))
  refine ⟨T, fun h0 ↦ ?_, isCompactOperator_of_lt hpq hq T⟩
  have hval := congrArg (fun S : ℓ^q(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜) ↦ S (lp.single q 0 1) 0) h0
  simp [T] at hval

end lp

namespace ZeroAtInftyContinuousMap

/-- **General Pitt's Compactness Theorem for `C₀(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)`**: over `ℝ` or `ℂ`, for
every `1 ≤ p < ∞`, every continuous linear operator `T : C₀(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)` is compact. -/
theorem isCompactOperator_to_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) (T : C₀(ℕ, 𝕜) →L[𝕜] ℓ^p(ℕ, 𝕜)) :
    IsCompactOperator T := by
  have hp0 : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  refine isCompactOperator_pitt_core hp (c0CutoffProj 𝕜)
    (fun N ↦ by simpa [c0CutoffProj] using
      ZeroAtInftyContinuousMap.norm_unconditionalBasis_proj_le (ι := ℕ) (𝕜 := 𝕜) (Finset.range N))
    (fun N x ↦ (norm_le (norm_nonneg x)).2 fun k ↦ by
      change ‖x k - c0CutoffProj 𝕜 N x k‖ ≤ ‖x‖
      rw [c0CutoffProj_apply]; split_ifs <;> simp [norm_coe_le_norm])
    (tendsto_c0CutoffProj (𝕜 := 𝕜)) (tendsto_dual_comp_sub_c0CutoffProj (𝕜 := 𝕜))
    (fun x k ↦ x k) ?_ (one_div_pos.mpr hp0) ?_ T
    (isCompactOperator_comp_basisProj
      (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)) T)
  · intro x N M _ k hk
    rw [c0CutoffProj_apply]
    split_ifs with hkM
    · rcases hk with hkN | _
      · change x k - c0CutoffProj 𝕜 N x k = 0; rw [c0CutoffProj_apply]; simp [hkN]
      · omega
    · rfl
  · intro m u hu hdisj
    rw [Real.rpow_zero]
    refine (norm_le zero_le_one).2 fun k ↦ ?_
    rw [← evalCLM_apply (𝕜 := 𝕜) k, map_sum]
    by_cases hex : ∃ j : Fin m, u j k ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by
            simp [evalCLM_apply, (hdisj j j₀ hjj₀ k).resolve_right hj₀])
          (fun hnot ↦ (hnot (Finset.mem_univ j₀)).elim)]
      simpa only [evalCLM_apply] using (norm_coe_le_norm (u j₀) k).trans (hu j₀)
    · push Not at hex
      rw [Finset.sum_eq_zero fun j _ ↦ by simp [evalCLM_apply, hex j]]; simp

end ZeroAtInftyContinuousMap

/-! ### Section 2: Bessaga–Pełczyński Unconditional Basic Sequence Extraction
(`thm:ubr-bessaga-pelczynski-extraction`) -/

section BessagaPelczynski

private lemma not_finite_inf_ker_of_not_finite {𝕜 X Y : Type*} [DivisionRing 𝕜]
    [AddCommGroup X] [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [Module.Finite 𝕜 Y] {M : Submodule 𝕜 X} (hM : ¬ Module.Finite 𝕜 M) (f : X →ₗ[𝕜] Y) :
    ¬ Module.Finite 𝕜 (M ⊓ LinearMap.ker f : Submodule 𝕜 X) := fun _ ↦ by
  let g : M →ₗ[𝕜] Y := f.comp M.subtype
  have hker_eq : LinearMap.ker g ≃ₗ[𝕜] (M ⊓ LinearMap.ker f : Submodule 𝕜 X) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, x.property⟩, invFun :=
        fun x ↦ ⟨⟨x.val, x.property.1⟩, x.property.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite 𝕜 (LinearMap.ker g) := Module.Finite.equiv hker_eq.symm
  have : Module.Finite 𝕜 (M ⧸ LinearMap.ker g) := Module.Finite.equiv g.quotKerEquivRange.symm
  exact hM (Module.Finite.of_submodule_quotient (LinearMap.ker g))

private lemma exists_unit_mem_ker_of_not_finite {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜 Y]
    [Module.Finite 𝕜 Y] {M : Submodule 𝕜 X} (hM : ¬ Module.Finite 𝕜 M) (f : X →ₗ[𝕜] Y) :
    ∃ u ∈ M, ‖u‖ = 1 ∧ f u = 0 := by
  have hinf := not_finite_inf_ker_of_not_finite hM f
  have hne : (M ⊓ LinearMap.ker f : Submodule 𝕜 X) ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hinf; exact hinf inferInstance
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  refine ⟨((‖x‖ : ℝ) : 𝕜)⁻¹ • x, M.smul_mem _ hx.1, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg x), inv_mul_cancel₀ hnx]
  · rw [map_smul, LinearMap.mem_ker.1 hx.2, smul_zero]

private lemma exists_gliding_block_basis {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) {M : Submodule 𝕜 Y} (hM_inf : ¬ Module.Finite 𝕜 M)
    (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (x z : Y), n < m ∧ x ∈ M ∧ ‖x‖ = 1 ∧
      z = b.proj (Finset.Ico n m) x ∧ ‖x - z‖ < ε ∧ 1 / 2 ≤ ‖z‖ ∧
      ‖z‖ ≤ b.nnNormProjBound := by
  let f : Y →ₗ[𝕜] (Fin n → 𝕜) :=
    { toFun := fun y i ↦ b.coord i.val y
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
  obtain ⟨x, hxM, hxnorm, hfx⟩ := exists_unit_mem_ker_of_not_finite hM_inf f
  have hx_lt : ∀ i < n, b.coord i x = 0 := fun i hi ↦ congrFun hfx ⟨i, hi⟩
  have htend : Tendsto (fun m : ℕ ↦ b.proj (Finset.range m) x) atTop (𝓝 x) := by
    simpa [GeneralSchauderBasis.proj_apply] using (b.expansion x).tendsto_sum_nat
  obtain ⟨m₀, hm₀⟩ := Metric.tendsto_atTop.1 htend (min ε (1 / 2)) (lt_min hε (by norm_num))
  let m : ℕ := max (n + 1) m₀
  let z : Y := b.proj (Finset.Ico n m) x
  have hdisj : Disjoint (Finset.range n) (Finset.Ico n m) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    rw [Finset.mem_range] at hi1; rw [Finset.mem_Ico] at hi2; omega
  have hz_eq : z = b.proj (Finset.range m) x := by
    simp only [z, GeneralSchauderBasis.proj_apply]
    have hsplit : Finset.range m = Finset.range n ∪ Finset.Ico n m := by
      ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hzero : ∑ i ∈ Finset.range n, b.coord i x • b i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [hx_lt i (Finset.mem_range.1 hi), zero_smul]
    rw [hsplit, Finset.sum_union hdisj, hzero, zero_add]
  have hdist : ‖x - z‖ < min ε (1 / 2) := by
    rw [hz_eq, norm_sub_rev, ← dist_eq_norm]; exact hm₀ m (le_max_right _ _)
  have hz_ge : 1 / 2 ≤ ‖z‖ := by
    linarith [norm_le_norm_sub_add x z, hdist.le.trans (min_le_right _ _)]
  refine ⟨m, x, z, lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_left _ _), hxM, hxnorm, rfl,
    hdist.trans_le (min_le_left _ _), hz_ge, ?_⟩
  calc ‖z‖ ≤ b.nnNormProjBound * ‖x‖ :=
        (b.proj (Finset.Ico n m)).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound _) x
    _ = b.nnNormProjBound := by rw [hxnorm, mul_one]

private lemma pairwiseDisjoint_Ico_of_strictMono {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1))
    {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (Finset.Ico (m j) (m (j + 1))) (Finset.Ico (m k) (m (k + 1))) := by
  have hmono : StrictMono m := strictMono_nat_of_lt_succ hm
  rw [Finset.disjoint_left]; intro i hij hik
  rw [Finset.mem_Ico] at hij hik
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · have : m (j + 1) ≤ m k := hmono.monotone (by omega); omega
  · have : m (k + 1) ≤ m j := hmono.monotone (by omega); omega

private lemma hasSum_geometric_eighth : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 3)) (1 / 4 : ℝ) := by
  convert (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
    ((1 / 2 : ℝ) ^ 3) using 1
  · ext k; ring
  · norm_num

/-- **Block Unconditional Schauder Basis Construction**: given a Banach space `Y` with an
`ℕ`-indexed unconditional Schauder basis `b`, a strictly increasing block partition `m : ℕ → ℕ`,
and vectors `z : ℕ → Y` supported on `Ico (m k) (m (k + 1))` with norms bounded below by `δ > 0`,
the closed linear span of `range z` admits an `ℕ`-indexed unconditional Schauder basis `bz` with
`(bz k : Y) = z k` and coordinate functionals bounded by `δ⁻¹ * b.nnnormProjBound`. -/
theorem UnconditionalSchauderBasis.exists_block {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) {m : ℕ → ℕ} (hm : ∀ k, m k < m (k + 1))
    {z : ℕ → Y} (hz_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k)
    {δ : ℝ} (hδ : 0 < δ) (hz_ge : ∀ k, δ ≤ ‖z k‖) :
    ∃ bz : UnconditionalSchauderBasis ℕ 𝕜
      (Submodule.span 𝕜 (Set.range z)).topologicalClosure,
      (∀ k, (bz k : Y) = z k) ∧ (∀ k, ‖bz.coord k‖ ≤ δ⁻¹ * b.nnNormProjBound) := by
  classical
  let Z : Submodule 𝕜 Y := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  let Pblk : ℕ → Y →L[𝕜] Y := fun k ↦ b.proj (Finset.Ico (m k) (m (k + 1)))
  have hPblk_z : ∀ k j, Pblk k (z j) = if k = j then z k else 0 := fun k j ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [Pblk, hz_proj k]
    · simp only [hkj, ↓reduceIte]; rw [← hz_proj j]
      have hdisj := pairwiseDisjoint_Ico_of_strictMono hm hkj
      simp only [Pblk, GeneralSchauderBasis.proj_apply, map_sum, map_smul]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi_not : i ∉ Finset.Ico (m k) (m (k + 1)) := Finset.disjoint_right.1 hdisj hi
      have hbi : ∑ r ∈ Finset.Ico (m k) (m (k + 1)), b.coord r (b i) • b r = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by simp [b.ortho, show r ≠ i from fun h ↦ hi_not (h ▸ hr)]
      simp [hbi]
  have hdual : ∀ k, ∃ g : StrongDual 𝕜 Y, ‖g‖ = 1 ∧ g (z k) = ‖z k‖ :=
    fun k ↦ exists_dual_vector 𝕜 (z k) (by linarith [hz_ge k])
  let φ : ℕ → StrongDual 𝕜 Y :=
    fun k ↦ (((‖z k‖ : ℝ) : 𝕜)⁻¹ • (hdual k).choose).comp (Pblk k)
  have hφ_z : ∀ k j, φ k (z j) = if k = j then 1 else 0 := fun k j ↦ by
    simp only [φ, ContinuousLinearMap.comp_apply, smul_apply, hPblk_z k j]
    split_ifs with h
    · subst h; rw [(hdual k).choose_spec.2, smul_eq_mul, inv_mul_cancel₀]
      exact mod_cast (show (‖z k‖ : ℝ) ≠ 0 by linarith [hz_ge k])
    · simp
  have hφ_norm : ∀ k, ‖φ k‖ ≤ δ⁻¹ * b.nnNormProjBound := fun k ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
    simp only [φ, ContinuousLinearMap.comp_apply, smul_apply, norm_smul, norm_inv,
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    have hg : ‖(hdual k).choose (Pblk k y)‖ ≤ b.nnNormProjBound * ‖y‖ :=
      ((by simpa [(hdual k).choose_spec.1] using (hdual k).choose.le_opNorm (Pblk k y) :
        _ ≤ ‖Pblk k y‖)).trans ((Pblk k).le_of_opNorm_le (b.norm_proj_le_nnNormProjBound _) y)
    calc (‖z k‖ : ℝ)⁻¹ * ‖(hdual k).choose (Pblk k y)‖
        ≤ δ⁻¹ * (b.nnNormProjBound * ‖y‖) :=
          mul_le_mul (inv_anti₀ hδ (hz_ge k)) hg (norm_nonneg _) (by positivity)
      _ = δ⁻¹ * b.nnNormProjBound * ‖y‖ := by ring
  have hzZ : ∀ k, z k ∈ Z := fun k ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  have hPblk_eq_φ : ∀ k (y : Z), Pblk k (y : Y) = φ k (y : Y) • z k := fun k ⟨y, hy⟩ ↦ by
    refine (closure_minimal (s := (Submodule.span 𝕜 (Set.range z) : Set Y))
      (t := {w | Pblk k w = φ k w • z k}) ?_
      (isClosed_eq (Pblk k).continuous ((φ k).continuous.smul continuous_const))) hy
    have hsm : Submodule.span 𝕜 (Set.range z) ≤
        LinearMap.ker ((Pblk k - (φ k).smulRight (z k)).toLinearMap) := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        sub_apply, ContinuousLinearMap.smulRight_apply, hPblk_z k j, hφ_z k j]
      split_ifs with h <;> simp [h]
    exact fun w hw ↦ sub_eq_zero.1 (hsm hw)
  have hsum_proj : ∀ (A : Finset ℕ) (y : Z),
      ∑ k ∈ A, φ k (y : Y) • z k =
        b.proj (A.biUnion fun k ↦ Finset.Ico (m k) (m (k + 1))) (y : Y) := fun A y ↦ by
    simp_rw [← hPblk_eq_φ _ y]; simp only [Pblk, GeneralSchauderBasis.proj_apply]
    rw [Finset.sum_biUnion fun j _ k _ hjk ↦ pairwiseDisjoint_Ico_of_strictMono hm hjk]
  have hexp : ∀ y : Z, HasSum (fun k ↦ (φ k).comp Z.subtypeL y • (⟨z k, hzZ k⟩ : Z)) y := by
    intro y
    have hexpY : HasSum (fun k ↦ φ k (y : Y) • z k) (y : Y) := by
      have hvanish : ∀ ε > 0, ∃ A₀ : Finset ℕ, ∀ B : Finset ℕ, Disjoint B A₀ →
          ‖∑ k ∈ B, φ k (y : Y) • z k‖ < ε := fun ε hε ↦ by
        obtain ⟨S₀, hS₀⟩ := summable_iff_vanishing_norm.1 (b.expansion (y : Y)).summable ε hε
        let K₀ : ℕ := S₀.sup id + 1
        refine ⟨Finset.range K₀, fun B hB ↦ ?_⟩
        rw [hsum_proj B y, GeneralSchauderBasis.proj_apply]
        refine hS₀ _ (Finset.disjoint_left.2 fun i hiB hiS ↦ ?_)
        obtain ⟨k, hkB, hik⟩ := Finset.mem_biUnion.1 hiB
        have hk_ge : K₀ ≤ k := not_lt.1 fun hlt ↦
          Finset.disjoint_left.1 hB hkB (Finset.mem_range.2 hlt)
        have hi_lt : i < K₀ := lt_of_le_of_lt (Finset.le_sup (f := id) hiS) (Nat.lt_succ_self _)
        have hm_ge : k ≤ m k := (strictMono_nat_of_lt_succ hm).id_le k
        rw [Finset.mem_Ico] at hik; omega
      obtain ⟨w, hw⟩ := summable_iff_vanishing_norm.2 hvanish
      have hcoord_eq : ∀ i, b.coord i w = b.coord i (y : Y) := fun i ↦ by
        have h1 : HasSum (fun k ↦ b.coord i (φ k (y : Y) • z k)) (b.coord i w) :=
          hw.map (b.coord i) (b.coord i).continuous
        by_cases hex : ∃ k, i ∈ Finset.Ico (m k) (m (k + 1))
        · obtain ⟨k₀, hk₀⟩ := hex
          have hsingle : ∀ k, b.coord i (φ k (y : Y) • z k) =
              if k = k₀ then b.coord i (y : Y) else 0 := fun k ↦ by
            rw [← hPblk_eq_φ k y]
            simp only [Pblk, GeneralSchauderBasis.proj_apply, map_sum, map_smul, b.ortho,
              Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
            split_ifs with hkk₀
            · subst hkk₀; simp [hk₀]
            · simp [Finset.disjoint_right.1 (pairwiseDisjoint_Ico_of_strictMono hm hkk₀) hk₀]
          exact h1.unique (by simp_rw [hsingle]; exact hasSum_ite_eq k₀ (b.coord i (y : Y)))
        · push Not at hex
          have hzero_k : ∀ k, b.coord i (φ k (y : Y) • z k) = 0 := fun k ↦ by
            rw [← hPblk_eq_φ k y]
            simp [Pblk, GeneralSchauderBasis.proj_apply, b.ortho, Pi.single_apply, hex k]
          have hw0 : b.coord i w = 0 := h1.unique (by simp_rw [hzero_k]; exact hasSum_zero)
          have hy_coord0 : b.coord i (y : Y) = 0 := by
            have hker : Z ≤ LinearMap.ker (b.coord i).toLinearMap := by
              refine Submodule.topologicalClosure_minimal _ ?_ (b.coord i).isClosed_ker
              rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
              change b.coord i (z k) = 0; rw [← hz_proj k]
              simp [GeneralSchauderBasis.proj_apply, b.ortho, Pi.single_apply, hex k]
            exact hker y.property
          rw [hw0, hy_coord0]
      exact ((b.expansion w).unique (by simpa only [hcoord_eq] using b.expansion (y : Y))) ▸ hw
    rw [HasSum, SummationFilter.unconditional_filter] at hexpY ⊢
    refine tendsto_subtype_rng.2 ?_
    simpa only [Function.comp_def, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hexpY
  refine ⟨{ basis := fun k ↦ ⟨z k, hzZ k⟩, coord := fun k ↦ (φ k).comp Z.subtypeL
            ortho := fun i j ↦ by
              simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, hφ_z i j,
                Pi.single_apply]
              by_cases hij : i = j <;> simp [hij]
            expansion := hexp }, fun _ ↦ rfl, fun k ↦ ?_⟩
  exact ((ContinuousLinearMap.opNorm_comp_le (φ k) Z.subtypeL).trans
    (mul_le_mul_of_nonneg_left Z.norm_subtypeL_le (norm_nonneg _))).trans
    (by rw [mul_one]; exact hφ_norm k)

private lemma exists_perturbed_block_subspace {𝕜 Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) {M : Submodule 𝕜 Y}
    (hM_closed : IsClosed (M : Set Y)) (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ (m : ℕ → ℕ) (z : ℕ → Y)
      (bz : UnconditionalSchauderBasis ℕ 𝕜 (Submodule.span 𝕜 (Set.range z)).topologicalClosure)
      (N : Submodule 𝕜 Y),
      (∀ k, m k < m (k + 1)) ∧ (∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k) ∧
      (∀ k, 1 / 2 ≤ ‖z k‖) ∧ (∀ k, ‖z k‖ ≤ b.nnNormProjBound) ∧ (∀ k, (bz k : Y) = z k) ∧
      N ≤ M ∧ IsClosed (N : Set Y) ∧ ¬ Module.Finite 𝕜 N ∧
      (∃ bN : UnconditionalSchauderBasis ℕ 𝕜 N, bN.IsNormalized) ∧
      Nonempty ((Submodule.span 𝕜 (Set.range z)).topologicalClosure ≃L[𝕜] N) := by
  classical
  have hKpos : 0 < 2 * (b.nnNormProjBound : ℝ) + 1 := by positivity
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 3) / (2 * (b.nnNormProjBound : ℝ) + 1)
  let step : ∀ k n : ℕ, { t : ℕ × Y × Y //
      n < t.1 ∧ t.2.1 ∈ M ∧ ‖t.2.1‖ = 1 ∧ t.2.2 = b.proj (Finset.Ico n t.1) t.2.1 ∧
      ‖t.2.1 - t.2.2‖ < ε k ∧ 1 / 2 ≤ ‖t.2.2‖ ∧ ‖t.2.2‖ ≤ b.nnNormProjBound } := fun k n ↦ by
    have hex := exists_gliding_block_basis b hM_inf n (div_pos (by positivity) hKpos : 0 < ε k)
    exact ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose),
      hex.choose_spec.choose_spec.choose_spec⟩
  let m : ℕ → ℕ := Nat.rec 0 fun k mk ↦ (step k mk).val.1
  let x : ℕ → Y := fun k ↦ (step k (m k)).val.2.1
  let z : ℕ → Y := fun k ↦ (step k (m k)).val.2.2
  have hm : ∀ k, m k < m (k + 1) := fun k ↦ (step k (m k)).property.1
  have hz_ge : ∀ k, 1 / 2 ≤ ‖z k‖ := fun k ↦ (step k (m k)).property.2.2.2.2.2.1
  have hz_proj : ∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k := fun k ↦ by
    have hz_eq : z k = b.proj (Finset.Ico (m k) (m (k + 1))) (x k) :=
        (step k (m k)).property.2.2.2.1
    rw [hz_eq]; simp only [GeneralSchauderBasis.proj_apply, map_sum, map_smul]
    exact Finset.sum_congr rfl fun i hi ↦ by congr 1; simp [b.ortho, Pi.single_apply, hi]
  obtain ⟨bz, hbz_coe, hbz_coord⟩ :=
    b.exists_block hm hz_proj (by norm_num : (0 : ℝ) < 1 / 2) hz_ge
  let Z : Submodule 𝕜 Y := (Submodule.span 𝕜 (Set.range z)).topologicalClosure
  have : CompleteSpace Z := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let jZ : Z →ₗᵢ[𝕜] Y := Z.subtypeₗᵢ
  have hterm_le : ∀ k, ‖bz.coord k‖ * ‖x k - jZ (bz k)‖ ≤ (1 / 2 : ℝ) ^ (k + 3) := fun k ↦ by
    rw [show jZ (bz k) = z k from hbz_coe k]
    have hcoord2 : ‖bz.coord k‖ ≤ 2 * b.nnNormProjBound := by
      simpa [show ((1 / 2 : ℝ)⁻¹ : ℝ) = 2 by norm_num] using hbz_coord k
    have hxz : ‖x k - z k‖ < ε k := (step k (m k)).property.2.2.2.2.1
    calc ‖bz.coord k‖ * ‖x k - z k‖
        ≤ (2 * (b.nnNormProjBound : ℝ) + 1) * ε k :=
          (mul_le_mul hcoord2 hxz.le (norm_nonneg _) (by positivity)).trans
            (mul_le_mul_of_nonneg_right (by linarith) (div_pos (by positivity) hKpos).le)
      _ = (1 / 2 : ℝ) ^ (k + 3) := mul_div_cancel₀ _ hKpos.ne'
  have hs : Summable (fun k ↦ ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm_le hasSum_geometric_eighth.summable
  have hθ : (∑' k, ‖bz.coord k‖ * ‖x k - jZ (bz k)‖) < 1 :=
    lt_of_le_of_lt (hs.tsum_le_tsum hterm_le hasSum_geometric_eighth.summable)
      (by rw [hasSum_geometric_eighth.tsum_eq]; norm_num)
  let N : Submodule 𝕜 Y := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have : CompleteSpace N := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let D : Z →L[𝕜] Y := ∑' k, (bz.coord k).smulRight (x k - jZ (bz k))
  have hD_sum : Summable (fun k ↦ (bz.coord k).smulRight (x k - jZ (bz k))) :=
    bz.summable_coord_smulRight _ hs
  have hD_norm : ‖D‖ < 1 := (bz.norm_tsum_coord_smulRight_le _ hs).trans_lt hθ
  let T : Z →L[𝕜] Y := jZ.toContinuousLinearMap + D
  have hT_basis : ∀ k, T (bz k) = x k := fun k ↦ by
    simp [T, D, bz.tsum_coord_smulRight_apply_basis _ hD_sum k]
  have hT_anti : AntilipschitzWith ⟨(1 - ‖D‖)⁻¹, inv_nonneg.2 (sub_nonneg.2 hD_norm.le)⟩ T :=
    ContinuousLinearMap.antilipschitz_of_bound T fun w ↦
      (le_inv_mul_iff₀ (sub_pos.2 hD_norm)).2 <| by
        have htri : ‖w‖ ≤ ‖T w‖ + ‖D w‖ := by
          rw [← jZ.norm_map w, show jZ w = T w - D w by simp [T]]
          exact norm_sub_le _ _
        have hDw : ‖D w‖ ≤ ‖D‖ * ‖w‖ := D.le_opNorm w
        linarith
  have hT_mem : ∀ w : Z, T w ∈ N := by
    have hcl : IsClosed (T ⁻¹' (N : Set Y)) :=
      (Submodule.isClosed_topologicalClosure _).preimage T.continuous
    have hspan : (Submodule.span 𝕜 (Set.range bz) : Set Z) ⊆ T ⁻¹' (N : Set Y) := by
      have hle : Submodule.span 𝕜 (Set.range bz) ≤ N.comap T.toLinearMap := by
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        change T (bz k) ∈ N
        rw [hT_basis k]
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
      exact hle
    have hdens : closure (Submodule.span 𝕜 (Set.range bz) : Set Z) = Set.univ :=
      bz.dense_span.closure_eq
    intro w
    have hw : w ∈ closure (Submodule.span 𝕜 (Set.range bz) : Set Z) := by rw [hdens]; trivial
    exact (closure_minimal hspan hcl) hw
  let T' : Z →L[𝕜] N := T.codRestrict N hT_mem
  have hT'_ker : LinearMap.ker T'.toLinearMap = ⊥ := by
    rw [LinearMap.ker_eq_bot]; intro u v huv
    exact hT_anti.injective (congrArg Subtype.val huv)
  have hT'_range : LinearMap.range T'.toLinearMap = ⊤ := by
    rw [eq_top_iff]; rintro ⟨y, hy⟩ _
    have hR_cl : IsClosed (Set.range T) := hT_anti.isClosed_range T.uniformContinuous
    have hN_le : N ≤ LinearMap.range T.toLinearMap :=
      Submodule.topologicalClosure_minimal _
        (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ⟨bz k, hT_basis k⟩)) hR_cl
    obtain ⟨w, hw⟩ := hN_le hy
    exact ⟨w, Subtype.ext hw⟩
  let eZN : Z ≃L[𝕜] N := ContinuousLinearEquiv.ofBijective T' hT'_ker hT'_range
  let bN : UnconditionalSchauderBasis ℕ 𝕜 N := bz.map eZN
  have hbN_norm : bN.IsNormalized := by
    rw [GeneralSchauderBasis.isNormalized_iff]; intro k
    rw [← Submodule.norm_coe]
    have hcoe : (bN k : Y) = x k := by
      simp only [bN, GeneralSchauderBasis.map_apply]
      exact hT_basis k
    rw [hcoe]
    exact (step k (m k)).property.2.2.1
  have hN_inf : ¬ Module.Finite 𝕜 N := fun _ ↦ by
    have hli : LinearIndependent 𝕜 (fun k : ℕ ↦ bN k) := by
      rw [linearIndependent_iff']; intro s c hc i hi
      simpa only [map_sum, map_smul, bN.ortho, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte, map_zero] using congrArg (bN.coord i) hc
    exact Module.Finite.not_linearIndependent_of_infinite _ hli
  exact ⟨m, z, bz, N, hm, hz_proj, hz_ge, fun k ↦ (step k (m k)).property.2.2.2.2.2.2, hbz_coe,
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (by rintro _ ⟨k, rfl⟩; exact (step k (m k)).property.2.1)) hM_closed,
    Submodule.isClosed_topologicalClosure _, hN_inf, ⟨bN, hbN_norm⟩, ⟨eZN⟩⟩

/-- **Bessaga–Pełczyński Unconditional Basic Sequence Extraction**: in any Banach space `Y` over
`ℝ` or `ℂ` admitting an `ℕ`-indexed unconditional Schauder basis, every closed infinite-dimensional
subspace `M ≤ Y` contains a closed infinite-dimensional subspace `N ≤ M` admitting a normalized
`ℕ`-indexed unconditional Schauder basis. -/
theorem UnconditionalSchauderBasis.exists_closed_infinite_unconditionalBasis
    {𝕜 Y : Type*} [RCLike 𝕜] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    (b : UnconditionalSchauderBasis ℕ 𝕜 Y) {M : Submodule 𝕜 Y}
    (hM_closed : IsClosed (M : Set Y)) (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ N : Submodule 𝕜 Y, N ≤ M ∧ IsClosed (N : Set Y) ∧ ¬ Module.Finite 𝕜 N ∧
      ∃ bN : UnconditionalSchauderBasis ℕ 𝕜 N, bN.IsNormalized := by
  obtain ⟨_, _, _, N, _, _, _, _, _, hNM, hN_cl, hN_inf, hbN, _⟩ :=
    exists_perturbed_block_subspace b hM_closed hM_inf
  exact ⟨N, hNM, hN_cl, hN_inf, hbN⟩

end BessagaPelczynski

/-! ### Section 3: Pełczyński's `C₀` and `ℓ¹` Subspace Copies and Reflexive Incomparability
(`thm:ubr-c0-l1-subspace-copies`) -/

section SubspaceCopies

private lemma moduleFinite_of_closed_of_exists_copy_of_not_reflexive {𝕜 X Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    (hX_nrefl : ¬ Surjective (inclusionInDoubleDual 𝕜 X))
    (hcopy : ∀ {M : Submodule 𝕜 X}, IsClosed (M : Set X) → ¬ Module.Finite 𝕜 M →
      ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ Nonempty (N ≃L[𝕜] X))
    (hZ : Surjective (inclusionInDoubleDual 𝕜 Z))
    {M : Submodule 𝕜 X} (hM_closed : IsClosed (M : Set X))
    (T : M →L[𝕜] Z) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M := by
  by_contra hM_inf
  have : CompleteSpace Z := TauCeti.completeSpace_of_surjective_inclusionInDoubleDual hZ
  obtain ⟨N, hNM, hN_closed, ⟨eN⟩⟩ := hcopy hM_closed hM_inf
  have : CompleteSpace N := hN_closed.completeSpace_coe
  let incl : N →L[𝕜] M := ⟨Submodule.inclusion hNM, continuous_id.subtype_map fun _ hx ↦ hNM hx⟩
  let TN : N →L[𝕜] Z := T.comp incl
  have hTN_anti : AntilipschitzWith ⟨c⁻¹, inv_nonneg.2 hc.le⟩ TN :=
    ContinuousLinearMap.antilipschitz_of_bound TN fun y ↦
      (le_inv_mul_iff₀ hc).2 (hT ⟨y.val, hNM y.property⟩)
  have hR_closed : IsClosed (TN.range : Set Z) := hTN_anti.isClosed_range TN.uniformContinuous
  let eNZ : N ≃L[𝕜] TN.range := TN.equivRange hTN_anti.injective hR_closed
  exact hX_nrefl ((eN.symm.trans eNZ).surjective_inclusionInDoubleDual_iff.2
    (TN.range.surjective_inclusionInDoubleDual hR_closed hZ))

private lemma exists_closed_equiv_of_block_equivalent {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    (b : UnconditionalSchauderBasis ℕ 𝕜 X) (hb_norm : b.nnNormProjBound ≤ 1)
    (heq_blk : ∀ (m : ℕ → ℕ) (z : ℕ → X),
      (∀ k, m k < m (k + 1)) →
      (∀ k, b.proj (Finset.Ico (m k) (m (k + 1))) (z k) = z k) →
      (∀ k, 1 / 2 ≤ ‖z k‖) → (∀ k, ‖z k‖ ≤ 1) →
      ∀ (bz : UnconditionalSchauderBasis ℕ 𝕜 (Submodule.span 𝕜 (Set.range z)).topologicalClosure),
      (∀ k, (bz k : X) = z k) → b.IsEquivalent bz)
    {M : Submodule 𝕜 X} (hM_closed : IsClosed (M : Set X)) (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ N : Submodule 𝕜 X, N ≤ M ∧ IsClosed (N : Set X) ∧ Nonempty (N ≃L[𝕜] X) := by
  obtain ⟨m, z, bz, N, hm, hz_proj, hz_ge, hz_le, hbz_coe, hNM, hN_cl, _, _, ⟨eZN⟩⟩ :=
    exists_perturbed_block_subspace b hM_closed hM_inf
  have : CompleteSpace (Submodule.span 𝕜 (Set.range z)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hz_le1 : ∀ k, ‖z k‖ ≤ 1 := fun k ↦ (hz_le k).trans (mod_cast hb_norm)
  exact ⟨N, hNM, hN_cl,
    ⟨eZN.symm.trans (heq_blk m z hm hz_proj hz_ge hz_le1 bz hbz_coe).equiv.symm⟩⟩

end SubspaceCopies

namespace lp

/-- **Pełczyński's `ℓ¹` Subspace Copy Theorem**: over `ℝ` or `ℂ`, every closed
infinite-dimensional subspace `M` of `ℓ^1(ℕ, 𝕜)` contains a closed subspace `N ≤ M` linearly
homeomorphic to `ℓ^1(ℕ, 𝕜)`. -/
theorem exists_closed_equiv_one {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 ℓ^1(ℕ, 𝕜)} (hM_closed : IsClosed (M : Set ℓ^1(ℕ, 𝕜)))
    (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ N : Submodule 𝕜 ℓ^1(ℕ, 𝕜), N ≤ M ∧ IsClosed (N : Set ℓ^1(ℕ, 𝕜)) ∧
      Nonempty (N ≃L[𝕜] ℓ^1(ℕ, 𝕜)) := by
  classical
  let b1 := lp.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜) ENNReal.one_ne_top
  refine exists_closed_equiv_of_block_equivalent b1
    (by rw [UnconditionalSchauderBasis.nnNormProjBound]; refine ciSup_le fun A ↦ ?_;
        exact_mod_cast lp.norm_unconditionalBasis_proj_le ENNReal.one_ne_top A)
    (fun m z hm hz_proj hz_ge hz_le bz hbz_coe ↦ ?_) hM_closed hM_inf
  have : CompleteSpace (Submodule.span 𝕜 (Set.range z)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hz_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → z k i = 0 := fun k i hi ↦ by
    have h := congrArg (fun u : ℓ^1(ℕ, 𝕜) ↦ u i) (hz_proj k).symm
    dsimp only [b1] at h; rw [h, lp.unconditionalBasis_proj_apply]; simp [hi]
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
  refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun A a ↦ ?_⟩
  have hnorm_b1 : ‖∑ k ∈ A, a k • b1 k‖ = ∑ k ∈ A, ‖a k‖ := by
    have h := norm_sum_disjoint_lp ENNReal.one_ne_top A (u := fun k ↦ a k • b1 k)
      fun i _ j _ hij r ↦
        if hri : r = i then
          Or.inr (by subst hri; simp [b1, lp.unconditionalBasis_apply, lp.single_apply, hij.symm])
        else Or.inl (by simp [b1, lp.unconditionalBasis_apply, lp.single_apply, hri])
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    rw [h]; exact Finset.sum_congr rfl fun k _ ↦ by
      simp [b1, lp.unconditionalBasis_apply, norm_smul, lp.norm_single zero_lt_one]
  have hnorm_bz : ‖∑ k ∈ A, a k • bz k‖ = ∑ k ∈ A, ‖a k‖ * ‖z k‖ := by
    rw [← Submodule.norm_coe]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbz_coe]
    have h := norm_sum_disjoint_lp ENNReal.one_ne_top A (u := fun k ↦ a k • z k)
      fun i _ j _ hij r ↦
        if hri : r ∈ Finset.Ico (m i) (m (i + 1)) then
          Or.inr (by simp [hz_supp j r (Finset.disjoint_left.1
            (pairwiseDisjoint_Ico_of_strictMono hm hij) hri)])
        else Or.inl (by simp [hz_supp i r hri])
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    rw [h]; exact Finset.sum_congr rfl fun k _ ↦ norm_smul (a k) (z k)
  rw [hnorm_b1, hnorm_bz]
  exact ⟨by rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_;
            rw [mul_comm (1 / 2 : ℝ)]; exact mul_le_mul_of_nonneg_left (hz_ge k) (norm_nonneg _),
    by rw [one_mul]; exact Finset.sum_le_sum fun k _ ↦
      mul_le_of_le_one_right (norm_nonneg _) (hz_le k)⟩

/-- **Total Incomparability of `ℓ^1(ℕ, 𝕜)` with Reflexive Spaces**: if `Z` is a reflexive normed
space over `ℝ` or `ℂ`, `M` is a closed subspace of `ℓ^1(ℕ, 𝕜)`, and `T : M →L[𝕜] Z` is bounded
below (`∃ c > 0, ∀ x : M, c * ‖x‖ ≤ ‖T x‖`), then `M` is finite-dimensional. -/
theorem moduleFinite_of_closed_one_of_embed_reflexive {𝕜 Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (hZ : Surjective (inclusionInDoubleDual 𝕜 Z))
    {M : Submodule 𝕜 ℓ^1(ℕ, 𝕜)} (hM_closed : IsClosed (M : Set ℓ^1(ℕ, 𝕜)))
    (T : M →L[𝕜] Z) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M :=
  moduleFinite_of_closed_of_exists_copy_of_not_reflexive
    lp.not_surjective_inclusionInDoubleDual_one exists_closed_equiv_one hZ hM_closed T hc hT

end lp

namespace ZeroAtInftyContinuousMap

/-- **Pełczyński's `C₀` Subspace Copy Theorem**: over `ℝ` or `ℂ`, every closed
infinite-dimensional subspace `M` of `C₀(ℕ, 𝕜)` contains a closed subspace `N ≤ M` linearly
homeomorphic to `C₀(ℕ, 𝕜)`. -/
theorem exists_closed_equiv_self {𝕜 : Type*} [RCLike 𝕜]
    {M : Submodule 𝕜 C₀(ℕ, 𝕜)} (hM_closed : IsClosed (M : Set C₀(ℕ, 𝕜)))
    (hM_inf : ¬ Module.Finite 𝕜 M) :
    ∃ N : Submodule 𝕜 C₀(ℕ, 𝕜), N ≤ M ∧ IsClosed (N : Set C₀(ℕ, 𝕜)) ∧
      Nonempty (N ≃L[𝕜] C₀(ℕ, 𝕜)) := by
  classical
  let bc0 := ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := 𝕜)
  refine exists_closed_equiv_of_block_equivalent bc0
    (by rw [UnconditionalSchauderBasis.nnNormProjBound]; refine ciSup_le fun A ↦ ?_;
        exact_mod_cast ZeroAtInftyContinuousMap.norm_unconditionalBasis_proj_le (ι := ℕ) (𝕜 := 𝕜) A)
    (fun m z hm hz_proj hz_ge hz_le bz hbz_coe ↦ ?_) hM_closed hM_inf
  have : CompleteSpace (Submodule.span 𝕜 (Set.range z)).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hz_supp : ∀ k i, i ∉ Finset.Ico (m k) (m (k + 1)) → z k i = 0 := fun k i hi ↦ by
    have h := congrArg (fun u : C₀(ℕ, 𝕜) ↦ u i) (hz_proj k).symm
    dsimp only [bc0] at h; rw [h, ZeroAtInftyContinuousMap.unconditionalBasis_proj_apply]; simp [hi]
  have heval_bc0 (A : Finset ℕ) (a : ℕ → 𝕜) (k : ℕ) :
      (∑ j ∈ A, a j • bc0 j) k = if k ∈ A then a k else 0 := by
    rw [← evalCLM_apply (𝕜 := 𝕜) k, map_sum]
    simp [evalCLM_apply, bc0, ZeroAtInftyContinuousMap.unconditionalBasis_apply,
      ZeroAtInftyContinuousMap.single_apply, Finset.sum_ite_eq A k a]
  rw [UnconditionalSchauderBasis.isEquivalent_iff_exists_norm_sum_bounds]
  refine ⟨1 / 2, by norm_num, 1, zero_lt_one, fun A a ↦ ⟨?_, ?_⟩⟩
  · rw [mul_comm (1 / 2 : ℝ), ← le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).2 fun k ↦ ?_
    rw [heval_bc0]
    by_cases hkA : k ∈ A
    · simp only [hkA, ↓reduceIte]
      obtain ⟨idx, hidx⟩ := ZeroAtInftyContinuousMap.exists_norm_coe_eq_norm (z k)
      have hidx_mem : idx ∈ Finset.Ico (m k) (m (k + 1)) := by
        by_contra hnot; rw [hz_supp k idx hnot, norm_zero] at hidx; linarith [hz_ge k]
      have heval_idx : ((∑ j ∈ A, a j • bz j : _) : C₀(ℕ, 𝕜)) idx = a k * z k idx := by
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbz_coe]
        rw [← evalCLM_apply (𝕜 := 𝕜) idx, map_sum, Finset.sum_eq_single k (fun j _ hjk ↦ by
          simp [evalCLM_apply, hz_supp j idx
            (Finset.disjoint_left.1 (pairwiseDisjoint_Ico_of_strictMono hm hjk.symm) hidx_mem)])
          (fun hnot ↦ (hnot hkA).elim)]
        simp [evalCLM_apply]
      have hle_sup : ‖a k * z k idx‖ ≤ ‖∑ j ∈ A, a j • bz j‖ := by
        rw [← Submodule.norm_coe, ← heval_idx]; exact norm_coe_le_norm _ idx
      rw [norm_mul, hidx] at hle_sup
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 2)]
      exact (mul_le_mul_of_nonneg_left (hz_ge k) (norm_nonneg _)).trans hle_sup
    · simp only [hkA, ↓reduceIte, norm_zero]; positivity
  · rw [one_mul, ← Submodule.norm_coe]
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun r ↦ ?_
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, hbz_coe]
    rw [← evalCLM_apply (𝕜 := 𝕜) r, map_sum]
    by_cases hex : ∃ k ∈ A, r ∈ Finset.Ico (m k) (m (k + 1))
    · obtain ⟨k₀, hk₀A, hrk₀⟩ := hex
      rw [Finset.sum_eq_single k₀ (fun j _ hjk₀ ↦ by
            simp [evalCLM_apply, hz_supp j r
              (Finset.disjoint_left.1 (pairwiseDisjoint_Ico_of_strictMono hm hjk₀.symm) hrk₀)])
          (fun hnot ↦ (hnot hk₀A).elim)]
      simp only [evalCLM_apply, map_smul, smul_eq_mul, norm_mul]
      have hak₀ : ‖a k₀‖ ≤ ‖∑ k ∈ A, a k • bc0 k‖ := by
        simpa [heval_bc0 A a k₀, hk₀A] using norm_coe_le_norm (∑ k ∈ A, a k • bc0 k) k₀
      exact (mul_le_of_le_one_right (norm_nonneg _)
        ((norm_coe_le_norm (z k₀) r).trans (hz_le k₀))).trans hak₀
    · push Not at hex
      rw [Finset.sum_eq_zero fun k hk ↦ by simp [evalCLM_apply, hz_supp k r (hex k hk)]]; simp

/-- **Total Incomparability of `C₀(ℕ, 𝕜)` with Reflexive Spaces**: if `Z` is a reflexive normed
space over `ℝ` or `ℂ`, `M` is a closed subspace of `C₀(ℕ, 𝕜)`, and `T : M →L[𝕜] Z` is bounded
below (`∃ c > 0, ∀ x : M, c * ‖x‖ ≤ ‖T x‖`), then `M` is finite-dimensional. -/
theorem moduleFinite_of_closed_of_embed_reflexive {𝕜 Z : Type*} [RCLike 𝕜]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z] (hZ : Surjective (inclusionInDoubleDual 𝕜 Z))
    {M : Submodule 𝕜 C₀(ℕ, 𝕜)} (hM_closed : IsClosed (M : Set C₀(ℕ, 𝕜)))
    (T : M →L[𝕜] Z) {c : ℝ} (hc : 0 < c) (hT : ∀ x : M, c * ‖x‖ ≤ ‖T x‖) :
    Module.Finite 𝕜 M :=
  moduleFinite_of_closed_of_exists_copy_of_not_reflexive
    ZeroAtInftyContinuousMap.not_surjective_inclusionInDoubleDual
    exists_closed_equiv_self hZ hM_closed T hc hT

end ZeroAtInftyContinuousMap

end

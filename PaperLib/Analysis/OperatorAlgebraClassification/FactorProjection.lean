module

public import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
public import PaperLib.Analysis.VonNeumannAlgebra.TracialSubadditivity

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.InnerProductSpace.Polar.Bounded
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Projection Calculus and Spectral Decomposition in Type $\mathrm{II}_1$ Factors

This module establishes the projection lattice, countable additivity of the dimension function,
projection cutting, matrix-unit partitions of unity, spectral sandwich inequalities, and
polar-decomposition spectral equivalence inside any concrete Type $\mathrm{II}_1$ factor $(M, D)$.

## Main results

* `VonNeumannAlgebra.projLe_projSupFamily`, `VonNeumannAlgebra.projSupFamily_projLe`,
  `VonNeumannAlgebra.hasSum_projSupFamily_apply`,
  `VonNeumannAlgebra.murrayVonNeumannEquiv_projSupFamily`: SOT summation of pairwise orthogonal
  projections and partial isometries inside $M$.
* `VonNeumannAlgebra.exists_projLe_with_dimension`: cutting any projection $p \in \mathcal{P}(M)$
  to a subprojection of prescribed dimension $r \le D(p)$.
* `VonNeumannAlgebra.dimension_projSupFamily_eq_tsum`: countable additivity of $D$ on pairwise
  orthogonal projections.
* `VonNeumannAlgebra.exists_matrixUnits_of_dimension_inv`: partition of unity into $N$ matrix
  units starting from a projection of dimension $1/N$.
* `VonNeumannAlgebra.spectral_sandwich`: upper and lower uniform spectral step-function bounds for
  positive elements $0 \le x \le C \cdot 1$.
* `VonNeumannAlgebra.murrayVonNeumannEquiv_spectralProjGt_star_mul`: polar-decomposition
  equivalence $e_{(t,\infty)}(y^* y) \sim_M e_{(t,\infty)}(y y^*)$ for all $t \ge 0$.
-/

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter TauCeti

namespace VonNeumannAlgebra

@[expose] public section

section ProjectionLattice

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma coe_isStarProjection_iff {p : M} :
    IsStarProjection (p : H →L[ℂ] H) ↔ IsStarProjection p :=
  ⟨fun ⟨hid, hsa⟩ ↦ ⟨Subtype.ext hid.eq, Subtype.ext hsa.star_eq⟩,
    fun ⟨hid, hsa⟩ ↦ ⟨congrArg Subtype.val hid.eq, congrArg Subtype.val hsa.star_eq⟩⟩

private lemma isStarProjection_one_mem : IsStarProjection (1 : M) :=
  ⟨by change (1 : M) * 1 = 1; exact one_mul 1, by change star (1 : M) = 1; exact star_one M⟩

private lemma inner_apply_proj_eq_norm_sq {p : M} (hp : IsStarProjection p) (x : H) :
    ⟪x, (p : H →L[ℂ] H) x⟫_ℂ = ((‖(p : H →L[ℂ] H) x‖ ^ 2 : ℝ) : ℂ) := by
  have hp' := coe_isStarProjection_iff.mpr hp
  calc ⟪x, (p : H →L[ℂ] H) x⟫_ℂ
      = ⟪x, ((p : H →L[ℂ] H) * (p : H →L[ℂ] H)) x⟫_ℂ := by rw [hp'.isIdempotentElem.eq]
    _ = ⟪(p : H →L[ℂ] H) x, (p : H →L[ℂ] H) x⟫_ℂ := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
          ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
    _ = ((‖(p : H →L[ℂ] H) x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; simp

private lemma norm_apply_le_of_isStarProjection {p : M} (hp : IsStarProjection p) (x : H) :
    ‖(p : H →L[ℂ] H) x‖ ≤ ‖x‖ := by
  have hsq : ‖(p : H →L[ℂ] H) x‖ ^ 2 ≤ ‖x‖ * ‖(p : H →L[ℂ] H) x‖ := by
    calc ‖(p : H →L[ℂ] H) x‖ ^ 2
        = ‖((‖(p : H →L[ℂ] H) x‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ = ‖⟪x, (p : H →L[ℂ] H) x⟫_ℂ‖ := by rw [inner_apply_proj_eq_norm_sq hp x]
      _ ≤ ‖x‖ * ‖(p : H →L[ℂ] H) x‖ := norm_inner_le_norm _ _
  nlinarith [norm_nonneg ((p : H →L[ℂ] H) x), norm_nonneg x]

/-- For projections `q : ι → M`, every member satisfies `q j ≤_proj projSupFamily q`. -/
theorem projLe_projSupFamily {ι : Type*} (q : ι → M) (hq : ∀ i, IsStarProjection (q i)) (j : ι) :
    StarProjection.ProjLe (q j) (projSupFamily q) := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  have hqj := coe_isStarProjection_iff.mpr (hq j)
  obtain ⟨_, hqj_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqj
  have hle : (q j : H →L[ℂ] H).range ≤
      (⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure := by
    rw [← (ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hqj.isIdempotentElem).submodule_topologicalClosure_eq]
    exact (le_iSup (fun i ↦ (q i : H →L[ℂ] H).range.topologicalClosure) j).trans
      (Submodule.le_topologicalClosure _)
  have hproj := Submodule.projLe_starProjection_iff.mpr hle
  rw [StarProjection.projLe_iff, ← hqj_eq] at hproj
  exact hproj

/-- If every `q i ≤_proj r` for projections `q i, r ∈ M`, then `projSupFamily q ≤_proj r`. -/
theorem projSupFamily_projLe {ι : Type*} {q : ι → M} {r : M}
    (hq : ∀ i, IsStarProjection (q i)) (hr : IsStarProjection r)
    (hle : ∀ i, StarProjection.ProjLe (q i) r) :
    StarProjection.ProjLe (projSupFamily q) r := by
  rw [StarProjection.projLe_iff]; apply Subtype.ext
  have hr' := coe_isStarProjection_iff.mpr hr
  obtain ⟨_, hr_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hr'
  have hsub : (⨆ i, (q i : H →L[ℂ] H).range.topologicalClosure).topologicalClosure ≤
      (r : H →L[ℂ] H).range := by
    refine Submodule.topologicalClosure_minimal _ (iSup_le fun i ↦ ?_)
      (ContinuousLinearMap.IsIdempotentElem.isClosed_range hr'.isIdempotentElem)
    have hqi := coe_isStarProjection_iff.mpr (hq i)
    obtain ⟨_, hqi_eq⟩ := isStarProjection_iff_eq_starProjection_range.mp hqi
    rw [(ContinuousLinearMap.IsIdempotentElem.isClosed_range
      hqi.isIdempotentElem).submodule_topologicalClosure_eq]
    have hpi : StarProjection.ProjLe (q i : H →L[ℂ] H).range.starProjection
        (r : H →L[ℂ] H).range.starProjection := by
      rw [← hqi_eq, ← hr_eq, StarProjection.projLe_iff]
      exact congrArg Subtype.val (hle i).mul_eq
    exact Submodule.projLe_starProjection_iff.mp hpi
  have hproj := Submodule.projLe_starProjection_iff.mpr hsub
  rw [StarProjection.projLe_iff, ← hr_eq] at hproj
  exact hproj

/-- If every projection `q i` is orthogonal to `r`, then `projSupFamily q * r = 0`. -/
theorem projSupFamily_mul_eq_zero {ι : Type*} {q : ι → M} {r : M}
    (hq : ∀ i, IsStarProjection (q i)) (hr : IsStarProjection r)
    (horth : ∀ i, q i * r = 0) : projSupFamily q * r = 0 := by
  have hle : StarProjection.ProjLe (projSupFamily q) (1 - r) :=
    projSupFamily_projLe hq hr.one_sub fun i ↦ by
      rw [StarProjection.projLe_iff, mul_sub, mul_one, horth i, sub_zero]
  have h1 := hle.mul_eq
  rw [mul_sub, mul_one, sub_eq_self] at h1
  exact h1

/-- A finite sum of pairwise orthogonal $*$-projections is a $*$-projection. -/
theorem isStarProjection_finset_sum {ι : Type*} (s : Finset ι) (p : ι → M)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) :
    IsStarProjection (∑ i ∈ s, p i) := by
  refine ⟨?_, ?_⟩
  · change (∑ i ∈ s, p i) * (∑ j ∈ s, p j) = ∑ i ∈ s, p i
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm) (fun h ↦ (h hi).elim),
      (hp i hi).isIdempotentElem.eq]
  · change star (∑ i ∈ s, p i) = ∑ i ∈ s, p i
    rw [star_sum]
    exact Finset.sum_congr rfl fun i hi ↦ (hp i hi).isSelfAdjoint.star_eq

/-- Each summand of a finite orthogonal projection sum satisfies `p i ≤_proj ∑ j ∈ s, p j`. -/
theorem projLe_finset_sum {ι : Type*} {s : Finset ι} {p : ι → M}
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) {i : ι} (hi : i ∈ s) :
    StarProjection.ProjLe (p i) (∑ j ∈ s, p j) := by
  rw [StarProjection.projLe_iff, Finset.mul_sum,
    Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm) (fun h ↦ (h hi).elim),
    (hp i hi).isIdempotentElem.eq]

/-- Finite additivity of a dimension function on pairwise orthogonal projections. -/
theorem dimension_finset_sum {D : M → ℝ≥0∞} (hD : StarProjection.IsDimensionFunction D)
    {ι : Type*} (s : Finset ι) (p : ι → M)
    (hp : ∀ i ∈ s, IsStarProjection (p i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0) :
    D (∑ i ∈ s, p i) = ∑ i ∈ s, D (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hD.apply_zero]
  | @insert a s ha ih =>
    have hps : ∀ i ∈ s, IsStarProjection (p i) := fun i hi ↦ hp i (Finset.mem_insert_of_mem hi)
    have horths : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → p i * p j = 0 :=
      fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    have hmul0 : p a * ∑ j ∈ s, p j = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun j hj ↦
        horth a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj))
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hD.map_add_of_mul_eq_zero (hp a (Finset.mem_insert_self a s))
        (isStarProjection_finset_sum s p hps horths) hmul0, ih hps horths]

private lemma inner_orthog_apply {p q : M} (hp : IsStarProjection p)
    (hpq : p * q = 0) (x y : H) :
    ⟪(p : H →L[ℂ] H) x, (q : H →L[ℂ] H) y⟫_ℂ = 0 := by
  have hp' := coe_isStarProjection_iff.mpr hp
  calc ⟪(p : H →L[ℂ] H) x, (q : H →L[ℂ] H) y⟫_ℂ
      = ⟪x, ((p : H →L[ℂ] H) * (q : H →L[ℂ] H)) y⟫_ℂ := by
        rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, hp'.isSelfAdjoint.star_eq]
    _ = 0 := by
        have h0 : (p : H →L[ℂ] H) * (q : H →L[ℂ] H) = 0 := congrArg Subtype.val hpq
        rw [h0, zero_apply, inner_zero_right]

omit [CompleteSpace H] in
private lemma norm_sq_finset_sum_orthog {ι : Type*} (s : Finset ι) (f : ι → H)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  have hC : ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) = ((∑ i ∈ s, ‖f i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K, sum_inner]
    push_cast
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [inner_sum, Finset.sum_eq_single i (fun j hj hji ↦ horth i hi j hj hji.symm)
      (fun h ↦ (h hi).elim), inner_self_eq_norm_sq_to_K]
  exact Complex.ofReal_injective hC

private lemma hasSum_of_pairwise_orthog_summable_norm_sq (f : ℕ → H)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0)
    (hsum : Summable fun n ↦ ‖f n‖ ^ 2) :
    ∃ y : H, HasSum f y ∧ ‖y‖ ^ 2 = ∑' n, ‖f n‖ ^ 2 := by
  have hcauchy : CauchySeq (fun N ↦ ∑ n ∈ Finset.range N, f n) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htsum := hsum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at htsum
    obtain ⟨N, hN⟩ := htsum (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hdiff : ∑ k ∈ Finset.range n, f k - ∑ k ∈ Finset.range m, f k =
        ∑ k ∈ Finset.Ico m n, f k := by
      rw [← Finset.sum_range_add_sum_Ico f hmn, add_sub_cancel_left]
    rw [dist_eq_norm, ← norm_neg, neg_sub, hdiff]
    have hsq : ‖∑ k ∈ Finset.Ico m n, f k‖ ^ 2 = ∑ k ∈ Finset.Ico m n, ‖f k‖ ^ 2 :=
      norm_sq_finset_sum_orthog _ f (fun i _ j _ hij ↦ horth i j hij)
    have hdiff2 : ∑ k ∈ Finset.Ico m n, ‖f k‖ ^ 2 =
        ‖∑ k ∈ Finset.range n, ‖f k‖ ^ 2 - ∑ k ∈ Finset.range m, ‖f k‖ ^ 2‖ := by
      rw [← Finset.sum_range_add_sum_Ico (fun k ↦ ‖f k‖ ^ 2) hmn, add_sub_cancel_left,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hlt : ‖∑ k ∈ Finset.Ico m n, f k‖ ^ 2 < ε ^ 2 := by
      rw [hsq, hdiff2, ← dist_eq_norm]; exact hN n hn m hm
    nlinarith [norm_nonneg (∑ k ∈ Finset.Ico m n, f k)]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hHas : HasSum f y := by
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have htsum := hsum.hasSum.tendsto_sum_nat.cauchySeq
    rw [Metric.cauchySeq_iff] at htsum
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := htsum ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
    refine ⟨Finset.range (max N₁ N₂), fun s hs ↦ ?_⟩
    set M₀ := max N₁ N₂
    have hsplit : ∑ k ∈ s, f k - ∑ k ∈ Finset.range M₀, f k =
        ∑ k ∈ s \ Finset.range M₀, f k := by
      rw [← Finset.sum_sdiff hs, add_sub_cancel_right]
    obtain ⟨K, hK⟩ : ∃ K, M₀ ≤ K ∧ s ⊆ Finset.range K := by
      refine ⟨max M₀ (s.sup id + 1), le_max_left _ _, fun k hk ↦ ?_⟩
      rw [Finset.mem_range]
      exact lt_of_le_of_lt (Finset.le_sup (f := id) hk)
        (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    have hrem_sq : ‖∑ k ∈ s \ Finset.range M₀, f k‖ ^ 2 ≤
        ∑ k ∈ Finset.Ico M₀ K, ‖f k‖ ^ 2 := by
      rw [norm_sq_finset_sum_orthog _ f (fun i _ j _ hij ↦ horth i j hij)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) (fun _ _ _ ↦ sq_nonneg _)
      rw [Finset.mem_sdiff, Finset.mem_range] at hk
      rw [Finset.mem_Ico]
      exact ⟨not_lt.mp hk.2, Finset.mem_range.mp (hK.2 hk.1)⟩
    have hico_lt : ∑ k ∈ Finset.Ico M₀ K, ‖f k‖ ^ 2 < (ε / 2) ^ 2 := by
      have hd : ∑ k ∈ Finset.Ico M₀ K, ‖f k‖ ^ 2 =
          dist (∑ k ∈ Finset.range K, ‖f k‖ ^ 2) (∑ k ∈ Finset.range M₀, ‖f k‖ ^ 2) := by
        rw [dist_eq_norm, ← Finset.sum_range_add_sum_Ico (fun k ↦ ‖f k‖ ^ 2) hK.1,
          add_sub_cancel_left, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hd]
      exact hN₂ K (le_trans (le_max_right N₁ N₂) hK.1) M₀ (le_max_right N₁ N₂)
    have hrem : ‖∑ k ∈ s, f k - ∑ k ∈ Finset.range M₀, f k‖ < ε / 2 := by
      rw [hsplit]; nlinarith [norm_nonneg (∑ k ∈ s \ Finset.range M₀, f k)]
    have hdist1 : dist (∑ k ∈ Finset.range M₀, f k) y < ε / 2 := hN₁ M₀ (le_max_left N₁ N₂)
    calc dist (∑ k ∈ s, f k) y
        ≤ dist (∑ k ∈ s, f k) (∑ k ∈ Finset.range M₀, f k) +
            dist (∑ k ∈ Finset.range M₀, f k) y := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) hdist1
      _ = ε := add_halves ε
  refine ⟨y, hHas, ?_⟩
  have hnorm_sq : Tendsto (fun N ↦ ‖∑ n ∈ Finset.range N, f n‖ ^ 2) atTop (𝓝 (‖y‖ ^ 2)) :=
    (hy.norm).pow 2
  have hnorm_sq' : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, ‖f n‖ ^ 2) atTop
      (𝓝 (∑' n, ‖f n‖ ^ 2)) := hsum.hasSum.tendsto_sum_nat
  have heq : (fun N ↦ ‖∑ n ∈ Finset.range N, f n‖ ^ 2) =
      (fun N ↦ ∑ n ∈ Finset.range N, ‖f n‖ ^ 2) := by
    ext N; exact norm_sq_finset_sum_orthog _ f (fun i _ j _ hij ↦ horth i j hij)
  rw [heq] at hnorm_sq
  exact tendsto_nhds_unique hnorm_sq hnorm_sq'

/-- For pairwise orthogonal projections `p : ℕ → M`, `∑' n, p n x = projSupFamily p x` and
`∑' n, ‖p n x‖^2 = ‖projSupFamily p x‖^2` for every `x : H`. -/
theorem hasSum_projSupFamily_apply {p : ℕ → M} (hp : ∀ n, IsStarProjection (p n))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) (x : H) :
    HasSum (fun n ↦ (p n : H →L[ℂ] H) x) ((projSupFamily p : H →L[ℂ] H) x) ∧
      HasSum (fun n ↦ ‖(p n : H →L[ℂ] H) x‖ ^ 2)
        (‖(projSupFamily p : H →L[ℂ] H) x‖ ^ 2) := by
  have hsum : Summable fun n ↦ ‖(p n : H →L[ℂ] H) x‖ ^ 2 := by
    refine summable_of_sum_range_le (fun n ↦ sq_nonneg _) (c := ‖x‖ ^ 2) fun N ↦ ?_
    have hP := isStarProjection_finset_sum (Finset.range N) p (fun i _ ↦ hp i)
      (fun i _ j _ hij ↦ horth i j hij)
    rw [← norm_sq_finset_sum_orthog _ (fun n ↦ (p n : H →L[ℂ] H) x)
      (fun i _ j _ hij ↦ inner_orthog_apply (hp i) (horth i j hij) x x)]
    have hsum_eq : ∑ i ∈ Finset.range N, (p i : H →L[ℂ] H) x =
        ((∑ i ∈ Finset.range N, p i : M) : H →L[ℂ] H) x := by
      have h1 : ((∑ i ∈ Finset.range N, p i : M) : H →L[ℂ] H) =
          ∑ i ∈ Finset.range N, (p i : H →L[ℂ] H) :=
        map_sum M.toStarSubalgebra.subtype _ _
      rw [h1, sum_apply]
    rw [hsum_eq]
    have hnorm_le := norm_apply_le_of_isStarProjection hP x
    nlinarith [norm_nonneg (((∑ i ∈ Finset.range N, p i : M) : H →L[ℂ] H) x), norm_nonneg x]
  obtain ⟨y, hy_has, hy_sq⟩ := hasSum_of_pairwise_orthog_summable_norm_sq
    (fun n ↦ (p n : H →L[ℂ] H) x)
    (fun i j hij ↦ inner_orthog_apply (hp i) (horth i j hij) x x) hsum
  set U := (⨆ n, (p n : H →L[ℂ] H).range.topologicalClosure).topologicalClosure
  have hy_mem : y ∈ U := by
    have hcl : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
    refine hcl.mem_of_tendsto hy_has.tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
    refine Submodule.sum_mem U fun n _ ↦ ?_
    exact Submodule.le_topologicalClosure _ (le_iSup
      (fun k ↦ (p k : H →L[ℂ] H).range.topologicalClosure) n
      (Submodule.le_topologicalClosure _ ⟨x, rfl⟩))
  have hxy_orth : x - y ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hzero_on : ∀ n, ∀ z ∈ (p n : H →L[ℂ] H).range, ⟪z, x - y⟫_ℂ = 0 := by
      rintro n _ ⟨w, rfl⟩
      change ⟪(p n : H →L[ℂ] H) w, x - y⟫_ℂ = 0
      have hpn' := coe_isStarProjection_iff.mpr (hp n)
      have hinner_y : HasSum (fun k ↦ ⟪(p n : H →L[ℂ] H) w, (p k : H →L[ℂ] H) x⟫_ℂ)
          ⟪(p n : H →L[ℂ] H) w, y⟫_ℂ :=
        hy_has.map (innerSL ℂ ((p n : H →L[ℂ] H) w)) (innerSL ℂ _).continuous
      have hval : ⟪(p n : H →L[ℂ] H) w, y⟫_ℂ = ⟪(p n : H →L[ℂ] H) w, (p n : H →L[ℂ] H) x⟫_ℂ := by
        rw [← hinner_y.tsum_eq, tsum_eq_single n fun k hkn ↦
          inner_orthog_apply (hp n) (horth n k hkn.symm) w x]
      rw [inner_sub_right, hval]
      have hpx : ⟪(p n : H →L[ℂ] H) w, (p n : H →L[ℂ] H) x⟫_ℂ = ⟪(p n : H →L[ℂ] H) w, x⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          hpn'.isSelfAdjoint.star_eq, ← mul_apply_eq_comp, hpn'.isIdempotentElem.eq]
      rw [hpx, sub_self]
    have hker : U ≤ LinearMap.ker (innerSL ℂ (x - y)).toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (iSup_le fun n ↦
        Submodule.topologicalClosure_minimal _ (fun z hz ↦ ?_)
          (isClosed_singleton.preimage (innerSL ℂ (x - y)).continuous))
        (isClosed_singleton.preimage (innerSL ℂ (x - y)).continuous)
      change ⟪x - y, z⟫_ℂ = 0
      rw [← inner_conj_symm, hzero_on n z hz, map_zero]
    have hmem : ⟪x - y, u⟫_ℂ = 0 := hker hu
    rw [← inner_conj_symm, hmem, map_zero]
  have hy_eq : ((projSupFamily p : M) : H →L[ℂ] H) x = y := by
    rw [projSupFamily_def]
    have hdec : x = y + (x - y) := by abel
    conv_lhs => rw [hdec]
    rw [map_add, U.starProjection_eq_self_iff.mpr hy_mem,
      U.starProjection_apply_eq_zero_iff.mpr hxy_orth, add_zero]
  rw [hy_eq]
  exact ⟨hy_has, hy_sq ▸ hsum.hasSum⟩

/-- Countable SOT sum of partial isometries with pairwise orthogonal initial and final projections
belongs to `M` and witnesses `projSupFamily p ∼_M projSupFamily q`. -/
theorem murrayVonNeumannEquiv_projSupFamily {p q : ℕ → M}
    (hp : ∀ n, IsStarProjection (p n)) (hq : ∀ n, IsStarProjection (q n))
    (hp_orth : ∀ i j, i ≠ j → p i * p j = 0) (hq_orth : ∀ i j, i ≠ j → q i * q j = 0)
    (heq : ∀ n, StarProjection.MurrayVonNeumannEquiv (p n) (q n)) :
    StarProjection.MurrayVonNeumannEquiv (projSupFamily p) (projSupFamily q) := by
  choose v hv_star hv_mul using fun n ↦ StarProjection.murrayVonNeumannEquiv_iff.mp (heq n)
  let w : ℕ → M := fun n ↦ q n * v n * p n
  have hw_star : ∀ n, star (w n) * w n = p n := fun n ↦
    (StarProjection.normalized_partialIsometry_of_star_mul (hp n) (hq n) (hv_star n) (hv_mul n)).1
  have hw_mul : ∀ n, w n * star (w n) = q n := fun n ↦
    (StarProjection.normalized_partialIsometry_of_star_mul (hp n) (hq n) (hv_star n) (hv_mul n)).2.1
  have hw_left : ∀ n, q n * w n = w n := fun n ↦ by
    dsimp [w]; rw [← mul_assoc, ← mul_assoc, (hq n).isIdempotentElem.eq]
  have hw_norm : ∀ n (x : H), ‖(w n : H →L[ℂ] H) x‖ ^ 2 = ‖(p n : H →L[ℂ] H) x‖ ^ 2 := fun n x ↦ by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K,
      ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp]
    have h1 : star (w n : H →L[ℂ] H) * (w n : H →L[ℂ] H) = (p n : H →L[ℂ] H) :=
      congrArg Subtype.val (hw_star n)
    rw [h1, inner_apply_proj_eq_norm_sq (hp n) x, Complex.coe_algebraMap]
  have hw_orth : ∀ i j, i ≠ j → ∀ x y : H,
      ⟪(w i : H →L[ℂ] H) x, (w j : H →L[ℂ] H) y⟫_ℂ = 0 := fun i j hij x y ↦ by
    have hi : (w i : H →L[ℂ] H) x = (q i : H →L[ℂ] H) ((w i : H →L[ℂ] H) x) := by
      rw [← mul_apply_eq_comp]
      exact congrArg (fun a : M ↦ (a : H →L[ℂ] H) x) (hw_left i).symm
    have hj : (w j : H →L[ℂ] H) y = (q j : H →L[ℂ] H) ((w j : H →L[ℂ] H) y) := by
      rw [← mul_apply_eq_comp]
      exact congrArg (fun a : M ↦ (a : H →L[ℂ] H) y) (hw_left j).symm
    rw [hi, hj]
    exact inner_orthog_apply (hq i) (hq_orth i j hij) _ _
  have hhas : ∀ x : H, ∃ y : H, HasSum (fun n ↦ (w n : H →L[ℂ] H) x) y ∧
      ‖y‖ ^ 2 = ‖(projSupFamily p : H →L[ℂ] H) x‖ ^ 2 := fun x ↦ by
    have hp_sum := (hasSum_projSupFamily_apply hp hp_orth x).2
    have hsum' : Summable fun n ↦ ‖(w n : H →L[ℂ] H) x‖ ^ 2 := by
      simpa only [hw_norm] using hp_sum.summable
    obtain ⟨y, hy, hsq⟩ := hasSum_of_pairwise_orthog_summable_norm_sq _
      (fun i j hij ↦ hw_orth i j hij x x) hsum'
    refine ⟨y, hy, ?_⟩
    rw [hsq]; simpa only [hw_norm] using hp_sum.tsum_eq
  choose Wfun hW_has hW_sq using hhas
  have hW_add : ∀ x y : H, Wfun (x + y) = Wfun x + Wfun y := fun x y ↦
    (hW_has (x + y)).unique (by simpa only [map_add] using (hW_has x).add (hW_has y))
  have hW_smul : ∀ (c : ℂ) (x : H), Wfun (c • x) = c • Wfun x := fun c x ↦
    (hW_has (c • x)).unique (by simpa only [map_smul] using (hW_has x).const_smul c)
  have hW_bound : ∀ x : H, ‖Wfun x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    have hle := norm_apply_le_of_isStarProjection (isStarProjection_projSupFamily p) x
    nlinarith [hW_sq x, norm_nonneg (Wfun x), norm_nonneg ((projSupFamily p : H →L[ℂ] H) x)]
  let Wclm : H →L[ℂ] H := LinearMap.mkContinuous
    { toFun := Wfun, map_add' := hW_add, map_smul' := hW_smul } 1 hW_bound
  have hW_mem : Wclm ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]
    intro y hy
    ext x
    change y (Wfun x) = Wfun (y x)
    have h1 : HasSum (fun n ↦ y ((w n : H →L[ℂ] H) x)) (y (Wfun x)) :=
      (hW_has x).map y y.continuous
    have h2 : HasSum (fun n ↦ (w n : H →L[ℂ] H) (y x)) (Wfun (y x)) := hW_has (y x)
    have heq_fn : (fun n ↦ y ((w n : H →L[ℂ] H) x)) = (fun n ↦ (w n : H →L[ℂ] H) (y x)) := by
      ext n
      have hcomm := mem_commutant_iff.mp hy (w n : H →L[ℂ] H) (w n).property
      exact (congrArg (fun T : H →L[ℂ] H ↦ T x) hcomm).symm
    rw [heq_fn] at h1
    exact h1.unique h2
  let W : M := ⟨Wclm, hW_mem⟩
  have hW_adj_sq : ∀ x : H,
      ‖((star W : M) : H →L[ℂ] H) x‖ ^ 2 = ‖(projSupFamily q : H →L[ℂ] H) x‖ ^ 2 := fun x ↦ by
    have hq_sum := (hasSum_projSupFamily_apply hq hq_orth x).2
    have hws_norm : ∀ n (z : H), ‖(star (w n) : H →L[ℂ] H) z‖ ^ 2 =
        ‖(q n : H →L[ℂ] H) z‖ ^ 2 := fun n z ↦ by
      apply Complex.ofReal_injective
      rw [Complex.ofReal_pow, ← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp]
      have h1 : star (star (w n : H →L[ℂ] H)) * star (w n : H →L[ℂ] H) = (q n : H →L[ℂ] H) := by
        rw [star_star]; exact congrArg Subtype.val (hw_mul n)
      change ⟪z, (star (star (w n : H →L[ℂ] H)) * star (w n : H →L[ℂ] H)) z⟫_ℂ = _
      rw [h1, inner_apply_proj_eq_norm_sq (hq n) z, Complex.coe_algebraMap]
    have hws_left : ∀ n, p n * star (w n) = star (w n) := fun n ↦ by
      have h1 : w n * p n = w n := by dsimp [w]; rw [mul_assoc, (hp n).isIdempotentElem.eq]
      simpa [star_mul, (hp n).isSelfAdjoint.star_eq] using congrArg star h1
    have hws_orth : ∀ i j, i ≠ j → ∀ a b : H,
        ⟪(star (w i) : H →L[ℂ] H) a, (star (w j) : H →L[ℂ] H) b⟫_ℂ = 0 := fun i j hij a b ↦ by
      have hi : (star (w i) : H →L[ℂ] H) a = (p i : H →L[ℂ] H) ((star (w i) : H →L[ℂ] H) a) := by
        rw [← mul_apply_eq_comp]
        exact congrArg (fun t : M ↦ (t : H →L[ℂ] H) a) (hws_left i).symm
      have hj : (star (w j) : H →L[ℂ] H) b = (p j : H →L[ℂ] H) ((star (w j) : H →L[ℂ] H) b) := by
        rw [← mul_apply_eq_comp]
        exact congrArg (fun t : M ↦ (t : H →L[ℂ] H) b) (hws_left j).symm
      rw [hi, hj]
      exact inner_orthog_apply (hp i) (hp_orth i j hij) _ _
    obtain ⟨z, hz, hz_sq⟩ := hasSum_of_pairwise_orthog_summable_norm_sq _
      (fun i j hij ↦ hws_orth i j hij x x) (by simpa only [hws_norm] using hq_sum.summable)
    have hz_eq : z = ((star W : M) : H →L[ℂ] H) x := by
      apply ext_inner_left ℂ
      intro u
      have h1 : HasSum (fun n ↦ ⟪u, (star (w n) : H →L[ℂ] H) x⟫_ℂ) ⟪u, z⟫_ℂ :=
        hz.map (innerSL ℂ u) (innerSL ℂ u).continuous
      let Lx : H →+ ℂ :=
        { toFun := fun v ↦ ⟪v, x⟫_ℂ
          map_zero' := inner_zero_left x
          map_add' := fun a b ↦ inner_add_left a b x }
      have h2 : HasSum (fun n ↦ ⟪(w n : H →L[ℂ] H) u, x⟫_ℂ) ⟪Wclm u, x⟫_ℂ :=
        (hW_has u).map Lx (continuous_id.inner continuous_const)
      have h2' : HasSum (fun n ↦ ⟪u, (star (w n) : H →L[ℂ] H) x⟫_ℂ)
          ⟪u, ((star W : M) : H →L[ℂ] H) x⟫_ℂ := by
        have hfn : (fun n ↦ ⟪(w n : H →L[ℂ] H) u, x⟫_ℂ) =
            (fun n ↦ ⟪u, (star (w n) : H →L[ℂ] H) x⟫_ℂ) := by
          ext n
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
        have hlim : ⟪Wclm u, x⟫_ℂ = ⟪u, ((star W : M) : H →L[ℂ] H) x⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
          rfl
        rwa [hfn, hlim] at h2
      exact h1.unique h2'
    rw [← hz_eq, hz_sq]; simpa only [hws_norm] using hq_sum.tsum_eq
  have hclm_eq : ∀ {A B : H →L[ℂ] H}, (∀ x : H, ⟪x, A x⟫_ℂ = ⟪x, B x⟫_ℂ) → A = B := by
    intro A B hAB
    have h0 : ∀ x : H, ⟪(A - B) x, x⟫_ℂ = 0 := fun x ↦ by
      rw [← inner_conj_symm, sub_apply, inner_sub_right, hAB x, sub_self, map_zero]
    have hpol : ∀ x y : H, ⟪(A - B) y, x⟫_ℂ = 0 := fun x y ↦ by
      have hp := inner_map_polarization (T := (A - B).toLinearMap) x y
      simp only [ContinuousLinearMap.coe_coe, h0, sub_self, mul_zero, add_zero, zero_div] at hp
      exact hp
    ext x; apply ext_inner_right ℂ; intro u
    have hu := hpol u x
    rw [sub_apply, inner_sub_left, sub_eq_zero] at hu
    exact hu
  refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨W, ?_, ?_⟩
  · apply Subtype.ext; apply hclm_eq; intro x
    calc ⟪x, ((star W * W : M) : H →L[ℂ] H) x⟫_ℂ
        = ⟪Wclm x, Wclm x⟫_ℂ := by
            change ⟪x, (star Wclm * Wclm) x⟫_ℂ = _
            rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
              ContinuousLinearMap.adjoint_inner_right]
      _ = ((‖Wfun x‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp; rfl
      _ = ((‖(projSupFamily p : H →L[ℂ] H) x‖ ^ 2 : ℝ) : ℂ) := by rw [hW_sq x]
      _ = ⟪x, (projSupFamily p : H →L[ℂ] H) x⟫_ℂ :=
            (inner_apply_proj_eq_norm_sq (isStarProjection_projSupFamily p) x).symm
  · apply Subtype.ext; apply hclm_eq; intro x
    calc ⟪x, ((W * star W : M) : H →L[ℂ] H) x⟫_ℂ
        = ⟪((star W : M) : H →L[ℂ] H) x, ((star W : M) : H →L[ℂ] H) x⟫_ℂ := by
            change ⟪x, (Wclm * star Wclm) x⟫_ℂ = _
            rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
              ← ContinuousLinearMap.star_eq_adjoint]
            rfl
      _ = ((‖((star W : M) : H →L[ℂ] H) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ((‖(projSupFamily q : H →L[ℂ] H) x‖ ^ 2 : ℝ) : ℂ) := by rw [hW_adj_sq x]
      _ = ⟪x, (projSupFamily q : H →L[ℂ] H) x⟫_ℂ :=
            (inner_apply_proj_eq_norm_sq (isStarProjection_projSupFamily q) x).symm

/-- In a Type $\mathrm{II}_1$ factor $(M, D)$, every projection $p \in \mathcal{P}(M)$ contains a
subprojection $q \le_{\mathrm{proj}} p$ of any prescribed dimension $r \le D(p)$. -/
theorem exists_projLe_with_dimension {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeII1Factor M D)
    {p : M} (hp : IsStarProjection p) {r : ℝ≥0∞} (hr : r ≤ D p) :
    ∃ q : M, IsStarProjection q ∧ StarProjection.ProjLe q p ∧ D q = r := by
  have hD := hT.2.2.1
  have hDp1 : D p ≤ 1 := by
    have hm : D p ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨p, hp, rfl⟩
    rwa [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
  obtain ⟨s, hs, hDs⟩ := StarProjection.mem_dimensionRange_iff.mp
    (show r ∈ StarProjection.dimensionRange M D by
      rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff]; exact hr.trans hDp1)
  rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 hs hp with hsub | hsub
  · obtain ⟨q, hq, hqp, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
    exact ⟨q, hq, hqp, (hD.congr_of_murrayVonNeumannEquiv hs hq heq).symm.trans hDs⟩
  · have hle : D p ≤ D s := hD.mono_of_murrayVonNeumannSubequiv hs hp hsub
    exact ⟨p, hp, StarProjection.projLe_refl hp, le_antisymm (hDs ▸ hle) hr⟩

/-- **Countable additivity of the dimension function** on a Type $\mathrm{II}_1$ factor:
for any pairwise orthogonal sequence of projections `p : ℕ → M`,
`D (projSupFamily p) = ∑' n, D (p n)`. -/
theorem dimension_projSupFamily_eq_tsum {D : M → ℝ≥0∞} (hT : StarProjection.IsTypeII1Factor M D)
    {p : ℕ → M} (hp : ∀ n, IsStarProjection (p n))
    (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    D (projSupFamily p) = ∑' n, D (p n) := by
  have hD := hT.2.2.1
  have hP := isStarProjection_projSupFamily p
  have hle : ∑' n, D (p n) ≤ D (projSupFamily p) := by
    refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
    rw [← dimension_finset_sum hD (Finset.range N) p (fun i _ ↦ hp i)
      (fun i _ j _ hij ↦ horth i j hij)]
    refine hD.mono_of_projLe hP (isStarProjection_finset_sum (Finset.range N) p (fun i _ ↦ hp i)
      (fun i _ j _ hij ↦ horth i j hij)) ?_
    rw [StarProjection.projLe_iff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (projLe_projSupFamily p hp i).mul_eq
  refine le_antisymm ?_ hle
  by_contra hlt
  push Not at hlt
  set S := ∑' n, D (p n)
  obtain ⟨q, hq, hqP, hDq⟩ := exists_projLe_with_dimension hT hP hlt.le
  have hDq_lt : D q < ⊤ := by
    have hm : D q ∈ StarProjection.dimensionRange M D :=
      StarProjection.mem_dimensionRange_iff.mpr ⟨q, hq, rfl⟩
    rw [hT.2.2.2, StarProjection.mem_typeII1Range_iff] at hm
    exact lt_of_le_of_lt hm ENNReal.one_lt_top
  have hstep : ∀ (n : ℕ) (r : M), IsStarProjection r → StarProjection.ProjLe r q →
      D r = ∑ k ∈ Finset.range n, D (p k) →
      ∃ qn : M, IsStarProjection qn ∧ StarProjection.ProjLe qn (q - r) ∧
        StarProjection.MurrayVonNeumannEquiv (p n) qn := by
    intro n r hr hrq hDr
    have hqr := hrq.isStarProjection_sub hr hq
    have hDqr : D r + D (q - r) = D q := (hD.apply_eq_add_sub hq hr hrq).symm
    have hsum_le : ∑ k ∈ Finset.range (n + 1), D (p k) ≤ D q := by
      rw [hDq]; exact sum_le_tsum (Finset.range (n + 1))
    rw [Finset.sum_range_succ, ← hDr] at hsum_le
    have hDpn_le : D (p n) ≤ D (q - r) := by
      have hDr_top : D r ≠ ⊤ := (lt_of_le_of_lt (hD.mono_of_projLe hq hr hrq) hDq_lt).ne
      exact (ENNReal.add_le_add_iff_left hDr_top).mp (hsum_le.trans hDqr.symm.le)
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 (hp n) hqr with hsub | hsub
    · obtain ⟨qn, hqn, hqn_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      exact ⟨qn, hqn, hqn_le, heq⟩
    · obtain ⟨s, hs, hsp, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hD_eq : D (q - r) = D (p n) :=
        le_antisymm (hD.mono_of_murrayVonNeumannSubequiv (hp n) hqr hsub) hDpn_le
      have hDpn_lt : D (p n) < ⊤ :=
        lt_of_le_of_lt (hDpn_le.trans (hD.mono_of_projLe hq hqr
          (by rw [StarProjection.projLe_iff, sub_mul, hq.isIdempotentElem.eq, hrq.mul_eq]))) hDq_lt
      have hs_eq : s = p n :=
        hD.eq_of_projLe_of_eq (hp n) hs hsp hDpn_lt
          ((hD.congr_of_murrayVonNeumannEquiv hqr hs heq).symm.trans hD_eq)
      exact ⟨q - r, hqr, StarProjection.projLe_refl hqr, (hs_eq ▸ heq).symm⟩
  let P (n : ℕ) :=
    { f : Fin n → M // (∀ i, IsStarProjection (f i)) ∧
      (∀ i, StarProjection.ProjLe (f i) q) ∧
      (∀ i j, i ≠ j → f i * f j = 0) ∧
      (∀ i, StarProjection.MurrayVonNeumannEquiv (p i.val) (f i)) }
  let build : ∀ n, P n := Nat.rec
    ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    fun n prev ↦
      let f := prev.val
      let hfp := prev.property.1
      let hfq := prev.property.2.1
      let hfo := prev.property.2.2.1
      let hfe := prev.property.2.2.2
      let r := ∑ i : Fin n, f i
      have hr : IsStarProjection r := isStarProjection_finset_sum Finset.univ f
        (fun i _ ↦ hfp i) (fun i _ j _ hij ↦ hfo i j hij)
      have hrq : StarProjection.ProjLe r q := by
        rw [StarProjection.projLe_iff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (hfq i).mul_eq
      have hDr : D r = ∑ k ∈ Finset.range n, D (p k) := by
        rw [dimension_finset_sum hD Finset.univ f (fun i _ ↦ hfp i)
          (fun i _ j _ hij ↦ hfo i j hij), ← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦
          (hD.congr_of_murrayVonNeumannEquiv (hp i.val) (hfp i) (hfe i)).symm
      let hnex := hstep n r hr hrq hDr
      let qn := Classical.choose hnex
      have hqn := Classical.choose_spec hnex
      have horth_last : ∀ k : Fin n, f k * qn = 0 := fun k ↦ by
        have h1 : f k * (q - r) = 0 := by
          rw [mul_sub, (hfq k).mul_eq,
            (projLe_finset_sum (fun m _ ↦ hfp m) (fun a _ b _ hab ↦ hfo a b hab)
              (Finset.mem_univ k)).mul_eq, sub_self]
        calc f k * qn = f k * ((q - r) * qn) := by
                rw [hqn.2.1.mul_eq_right hqn.1 (hrq.isStarProjection_sub hr hq)]
          _ = (f k * (q - r)) * qn := by rw [mul_assoc]
          _ = 0 := by rw [h1, zero_mul]
      ⟨Fin.snoc (α := fun _ ↦ M) f qn,
        fun i ↦ Fin.lastCases (by simpa using hqn.1) (fun j ↦ by simpa using hfp j) i,
        fun i ↦ Fin.lastCases
          (by simpa using hqn.2.1.trans (by
            rw [StarProjection.projLe_iff, sub_mul, hq.isIdempotentElem.eq, hrq.mul_eq]))
          (fun j ↦ by simpa using hfq j) i,
        fun i j ↦ by
          revert j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_)
            simpa using StarProjection.mul_eq_zero_symm_of_isStarProjection (hfp j') hqn.1
              (horth_last j')
          · refine Fin.lastCases (fun _ ↦ by simpa using horth_last i') (fun j' h ↦ ?_)
            simpa using hfo i' j' (fun h' ↦ h (by simp [h']))
        ,
        fun i ↦ Fin.lastCases (by simpa using hqn.2.2) (fun j ↦ by simpa using hfe j) i⟩
  have hcons : ∀ (m n : ℕ) (hmn : m < n),
      (build n).val ⟨m, hmn⟩ = (build (m + 1)).val (Fin.last m) := by
    intro m n
    induction n with
    | zero => intro h; exact absurd h (Nat.not_lt_zero m)
    | succ k ih =>
      intro hmk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmk with hlt' | rfl
      · change Fin.snoc (α := fun _ ↦ M) (build k).val _ (⟨m, hlt'⟩ : Fin k).castSucc = _
        rw [Fin.snoc_castSucc]
        exact ih hlt'
      · rfl
  let qseq : ℕ → M := fun n ↦ (build (n + 1)).val (Fin.last n)
  have hqseq_p : ∀ n, IsStarProjection (qseq n) := fun n ↦ (build (n + 1)).property.1 (Fin.last n)
  have hqseq_le : ∀ n, StarProjection.ProjLe (qseq n) q := fun n ↦
    (build (n + 1)).property.2.1 (Fin.last n)
  have hqseq_eq : ∀ n, StarProjection.MurrayVonNeumannEquiv (p n) (qseq n) := fun n ↦
    (build (n + 1)).property.2.2.2 (Fin.last n)
  have hqseq_orth : ∀ i j, i ≠ j → qseq i * qseq j = 0 := fun i j hij ↦ by
    let N := max i j + 1
    have hi : i < N := Nat.lt_succ_of_le (le_max_left i j)
    have hj : j < N := Nat.lt_succ_of_le (le_max_right i j)
    dsimp only [qseq]
    rw [← hcons i N hi, ← hcons j N hj]
    exact (build N).property.2.2.1 ⟨i, hi⟩ ⟨j, hj⟩ (fun h ↦ hij (congrArg Fin.val h))
  have hP_eq_Q : StarProjection.MurrayVonNeumannEquiv (projSupFamily p) (projSupFamily qseq) :=
    murrayVonNeumannEquiv_projSupFamily hp hqseq_p horth hqseq_orth hqseq_eq
  have hQ_le_q : StarProjection.ProjLe (projSupFamily qseq) q :=
    projSupFamily_projLe hqseq_p hq hqseq_le
  have hDP_le : D (projSupFamily p) ≤ D q := by
    rw [hD.congr_of_murrayVonNeumannEquiv hP (isStarProjection_projSupFamily qseq) hP_eq_Q]
    exact hD.mono_of_projLe hq (isStarProjection_projSupFamily qseq) hQ_le_q
  exact not_lt_of_ge (hDq ▸ hDP_le) hlt

end ProjectionLattice

section MatrixUnitsAndSpectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Given $N \ge 1$ and a projection $e \in \mathcal{P}(M)$ of dimension $1/N$ in a Type
$\mathrm{II}_1$ factor $(M, D)$, there exists an $N \times N$ system of matrix units
`v : Fin N → Fin N → M` with `v 0 0 = e`, `star (v i j) = v j i`,
`v i j * v k l = if j = k then v i l else 0`, and `∑ i, v i i = 1`. -/
theorem exists_matrixUnits_of_dimension_inv {D : M → ℝ≥0∞}
    (hT : StarProjection.IsTypeII1Factor M D) {N : ℕ} (hN : 0 < N) {e : M}
    (he : IsStarProjection e) (hDe : D e = (N : ℝ≥0∞)⁻¹) :
    ∃ v : Fin N → Fin N → M,
      v ⟨0, hN⟩ ⟨0, hN⟩ = e ∧
      (∀ i j, star (v i j) = v j i) ∧
      (∀ i j k l, v i j * v k l = if j = k then v i l else 0) ∧
      (∑ i : Fin N, v i i = 1) ∧
      (∀ i, IsStarProjection (v i i)) ∧
      (∀ i, D (v i i) = (N : ℝ≥0∞)⁻¹) := by
  have hD := hT.2.2.1
  have hD1 : D (1 : M) = 1 := hT.apply_one_eq_one
  have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hN_mul : (N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hN0 hNtop
  have hbuild : ∀ (k : ℕ) (hk1 : 0 < k), k ≤ N →
      ∃ f : Fin k → M,
        f ⟨0, hk1⟩ = e ∧
        (∀ i, IsStarProjection (f i)) ∧
        (∀ i j, i ≠ j → f i * f j = 0) ∧
        (∀ i, D (f i) = (N : ℝ≥0∞)⁻¹) := by
    intro k
    induction k with
    | zero => intro hk; exact absurd hk (lt_irrefl 0)
    | succ m ih =>
      intro _ hkN
      by_cases hm0 : m = 0
      · subst hm0
        refine ⟨fun _ ↦ e, rfl, fun _ ↦ he, fun i j hij ↦ (hij (Fin.ext (by omega))).elim,
          fun _ ↦ hDe⟩
      · have hm1 : 0 < m := Nat.pos_of_ne_zero hm0
        obtain ⟨f, hf0, hfp, hfo, hfD⟩ := ih hm1 (Nat.le_of_succ_le hkN)
        let s : M := ∑ i : Fin m, f i
        have hs : IsStarProjection s := isStarProjection_finset_sum Finset.univ f
          (fun i _ ↦ hfp i) (fun i _ j _ hij ↦ hfo i j hij)
        have hDs : D s = (m : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
          rw [dimension_finset_sum hD Finset.univ f (fun i _ ↦ hfp i)
            (fun i _ j _ hij ↦ hfo i j hij)]
          simp [hfD]
        have hDrem : D s + D (1 - s) = 1 :=
          (hD.apply_eq_add_sub isStarProjection_one_mem hs
            (StarProjection.projLe_one_right s)).symm.trans hD1
        have hinv_le : (N : ℝ≥0∞)⁻¹ ≤ D (1 - s) := by
          have hm1_le : ((m + 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ ≤ 1 := by
            calc ((m + 1 : ℕ) : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹
                ≤ (N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkN) zero_le
              _ = 1 := hN_mul
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← hDs, ← hDrem] at hm1_le
          have hDs_top : D s ≠ ⊤ := by
            rw [hDs]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top m)
              (ENNReal.inv_ne_top.mpr hN0)
          exact (ENNReal.add_le_add_iff_left hDs_top).mp hm1_le
        obtain ⟨fn, hfn, hfn_le, hDfn⟩ := exists_projLe_with_dimension hT hs.one_sub hinv_le
        have horth_last : ∀ r : Fin m, f r * fn = 0 := fun r ↦ by
          have h1 : f r * (1 - s) = 0 := by
            rw [mul_sub, mul_one,
              (projLe_finset_sum (fun a _ ↦ hfp a) (fun a _ b _ hab ↦ hfo a b hab)
                (Finset.mem_univ r)).mul_eq, sub_self]
          calc f r * fn = f r * ((1 - s) * fn) := by
                  rw [hfn_le.mul_eq_right hfn hs.one_sub]
            _ = (f r * (1 - s)) * fn := by rw [mul_assoc]
            _ = 0 := by rw [h1, zero_mul]
        refine ⟨Fin.snoc (α := fun _ ↦ M) f fn, ?_,
          fun i ↦ Fin.lastCases (by simpa using hfn) (fun j ↦ by simpa using hfp j) i,
          fun i j ↦ ?_,
          fun i ↦ Fin.lastCases (by simpa using hDfn) (fun j ↦ by simpa using hfD j) i⟩
        · change Fin.snoc (α := fun _ ↦ M) f fn (⟨0, hm1⟩ : Fin m).castSucc = e
          rw [Fin.snoc_castSucc]; exact hf0
        · revert j
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i
          · refine Fin.lastCases (fun h ↦ (h rfl).elim) (fun j' _ ↦ ?_)
            simpa using StarProjection.mul_eq_zero_symm_of_isStarProjection (hfp j') hfn
              (horth_last j')
          · refine Fin.lastCases (fun _ ↦ by simpa using horth_last i') (fun j' h ↦ ?_)
            simpa using hfo i' j' (fun h' ↦ h (by simp [h']))
  obtain ⟨f, hf0, hfp, hfo, hfD⟩ := hbuild N hN le_rfl
  have hsum_one : ∑ i : Fin N, f i = 1 := by
    have hP := isStarProjection_finset_sum Finset.univ f (fun i _ ↦ hfp i)
      (fun i _ j _ hij ↦ hfo i j hij)
    have hDP : D (∑ i : Fin N, f i) = D (1 : M) := by
      rw [dimension_finset_sum hD Finset.univ f (fun i _ ↦ hfp i)
        (fun i _ j _ hij ↦ hfo i j hij), hD1]
      simp [hfD, hN_mul]
    exact hD.eq_of_projLe_of_eq isStarProjection_one_mem hP
      (StarProjection.projLe_one_right _) (hD1.symm ▸ ENNReal.one_lt_top) hDP
  have hinv_lt : (N : ℝ≥0∞)⁻¹ < ⊤ := (ENNReal.inv_ne_top.mpr hN0).lt_top
  have heq_f : ∀ i : Fin N, StarProjection.MurrayVonNeumannEquiv e (f i) := fun i ↦ by
    rcases murrayVonNeumannSubequiv_or_of_isProjectionCentral hT.1 he (hfp i) with hsub | hsub
    · obtain ⟨q, hq, hq_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hq_eq : q = f i := hD.eq_of_projLe_of_eq (hfp i) hq hq_le
        (by rw [hfD i]; exact hinv_lt)
        ((hD.congr_of_murrayVonNeumannEquiv he hq heq).symm.trans (hDe.trans (hfD i).symm))
      exact hq_eq ▸ heq
    · obtain ⟨q, hq, hq_le, heq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hsub
      have hq_eq : q = e := hD.eq_of_projLe_of_eq he hq hq_le
        (by rw [hDe]; exact hinv_lt)
        ((hD.congr_of_murrayVonNeumannEquiv (hfp i) hq heq).symm.trans ((hfD i).trans hDe.symm))
      exact (hq_eq ▸ heq).symm
  choose u hu_star hu_mul using fun i ↦ StarProjection.murrayVonNeumannEquiv_iff.mp (heq_f i)
  let w : Fin N → M := fun i ↦ f i * u i * e
  have hw_star : ∀ i, star (w i) * w i = e := fun i ↦
    (StarProjection.normalized_partialIsometry_of_star_mul he (hfp i) (hu_star i) (hu_mul i)).1
  have hw_mul : ∀ i, w i * star (w i) = f i := fun i ↦
    (StarProjection.normalized_partialIsometry_of_star_mul he (hfp i) (hu_star i) (hu_mul i)).2.1
  have hw_left : ∀ i, f i * w i = w i := fun i ↦ by
    dsimp [w]; rw [← mul_assoc, ← mul_assoc, (hfp i).isIdempotentElem.eq]
  have hw_right : ∀ i, w i * e = w i := fun i ↦ by
    dsimp [w]; rw [mul_assoc, he.isIdempotentElem.eq]
  let v : Fin N → Fin N → M := fun i j ↦ w i * star (w j)
  refine ⟨v, ?_, fun i j ↦ ?_, fun i j k l ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · change w ⟨0, hN⟩ * star (w ⟨0, hN⟩) = e; rw [hw_mul, hf0]
  · change star (w i * star (w j)) = w j * star (w i); rw [star_mul, star_star]
  · change (w i * star (w j)) * (w k * star (w l)) = if j = k then w i * star (w l) else 0
    by_cases hjk : j = k
    · subst hjk
      simp only [ite_true, mul_assoc (w i), ← mul_assoc (star (w j)), hw_star j, ← mul_assoc,
        hw_right i]
    · simp only [hjk, ite_false]
      have h0 : star (w j) * w k = 0 := by
        have h1 : star (w j) = star (w j) * f j := by
          simpa [star_mul, (hfp j).isSelfAdjoint.star_eq] using congrArg star (hw_left j).symm
        calc star (w j) * w k = (star (w j) * f j) * (f k * w k) := by rw [← h1, hw_left k]
          _ = star (w j) * (f j * f k) * w k := by simp only [mul_assoc]
          _ = 0 := by rw [hfo j k hjk, mul_zero, zero_mul]
      calc w i * star (w j) * (w k * star (w l))
          = w i * ((star (w j) * w k) * star (w l)) := by simp only [mul_assoc]
        _ = 0 := by rw [h0, zero_mul, mul_zero]
  · simp_rw [v, hw_mul]; exact hsum_one
  · simp_rw [v, hw_mul]; exact hfp i
  · simp_rw [v, hw_mul]; exact hfD i

private lemma borelCalculus_nonneg_of_real_nonneg (a : H →L[ℂ] H) [IsStarNormal a]
    {f : BoundedBorelFunction (spectrum ℂ a)}
    (hf : ∀ z : spectrum ℂ a, ∃ r : ℝ, 0 ≤ r ∧ f z = (r : ℂ)) :
    0 ≤ a.borelCalculus f := by
  have hg_meas : Measurable (fun z : spectrum ℂ a ↦ (Real.sqrt ((f z).re) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (Complex.continuous_re.measurable.comp f.measurable))
  have hg_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : spectrum ℂ a, ‖(Real.sqrt ((f z).re) : ℂ)‖ ≤ C := by
    obtain ⟨C, hC0, hC⟩ := f.exists_bound
    refine ⟨Real.sqrt C, Real.sqrt_nonneg C, fun z ↦ ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((Complex.re_le_norm (f z)).trans (hC z))
  let g : BoundedBorelFunction (spectrum ℂ a) := BoundedBorelFunction.ofFunction _ hg_meas hg_bdd
  have hfg : f = star g * g := by
    apply BoundedBorelFunction.ext; intro z
    obtain ⟨r, hr, hfz⟩ := hf z
    rw [mul_apply, BoundedBorelFunction.star_apply,
      BoundedBorelFunction.ofFunction_apply, hfz, Complex.ofReal_re, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  rw [hfg, map_mul, map_star]
  exact star_mul_self_nonneg _

private lemma boundedBorel_sum_apply {X : Type*} [MeasurableSpace X] {ι : Type*} (s : Finset ι)
    (f : ι → BoundedBorelFunction X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Spectral sandwich**: for $x \in M_+$ with $x \le C \cdot 1$ ($C > 0$) and $N \ge 1$, letting
$p_k = e_{(k C / N, \infty)}(x)$,
$$\frac{C}{N} \sum_{k=1}^{N-1} p_k \le x \le \frac{C}{N} \sum_{k=0}^{N-1} p_k.$$ -/
theorem spectral_sandwich {x : M} (hx : 0 ≤ x) {C : ℝ} (hC : 0 < C)
    (hle : x ≤ (C : ℂ) • (1 : M)) {N : ℕ} (hN : 0 < N) :
    (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, spectralProjGt x hx ((k : ℝ) * C / N)) ≤ x ∧
      x ≤ (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.range N, spectralProjGt x hx ((k : ℝ) * C / N)) := by
  let a : H →L[ℂ] H := x
  have ha : 0 ≤ a := Subtype.coe_le_coe.mpr hx
  let _ : IsStarNormal a := ha.isSelfAdjoint.isStarNormal
  have hsr : SpectrumRestricts a Complex.reCLM := ha.isSelfAdjoint.spectrumRestricts
  have hreal : ∀ z : spectrum ℂ a, ((z : ℂ).re : ℂ) = (z : ℂ) := fun z ↦ hsr.rightInvOn z.property
  have hspec_le : ∀ r ∈ spectrum ℝ a, r ≤ C :=
    (le_algebraMap_iff_spectrum_le (a := a) (r := C)).mp
      (by simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul] using
        (Subtype.coe_le_coe.mpr hle))
  have hz_bounds : ∀ z : spectrum ℂ a, 0 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ C := fun z ↦ by
    rcases (hsr.algebraMap_image.symm ▸ z.property : (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ a) with
      ⟨r, hr, hrz⟩
    have hre : (z : ℂ).re = r := by rw [← hrz]; simp
    exact hre ▸ ⟨spectrum_nonneg_of_nonneg ha hr, hspec_le r hr⟩
  let indGt : ℕ → BoundedBorelFunction (spectrum ℂ a) := fun k ↦
    BoundedBorelFunction.indicator (spectralSetLe a ((k : ℝ) * C / N))ᶜ
      (measurableSet_spectralSetLe a ((k : ℝ) * C / N)).compl 1
  have hbc_gt : ∀ k : ℕ, a.borelCalculus (indGt k) =
      (spectralProjGt x hx ((k : ℝ) * C / N) : H →L[ℂ] H) := fun k ↦ by
    rw [a.borelCalculus_indicator (measurableSet_spectralSetLe a _).compl,
      a.spectralPVM.proj_compl _ (measurableSet_spectralSetLe a _)]
    rfl
  let idSym := a.spectrumId
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hstep_pos : 0 < C / N := div_pos hC hNpos
  have hcount : ∀ z : spectrum ℂ a,
      ((C / N : ℝ) * ∑ k ∈ Finset.Ico 1 N,
          if (z : ℂ).re > (k : ℝ) * C / N then (1 : ℝ) else 0) ≤ (z : ℂ).re ∧
      (z : ℂ).re ≤ ((C / N : ℝ) * ∑ k ∈ Finset.range N,
          if (z : ℂ).re > (k : ℝ) * C / N then (1 : ℝ) else 0) := by
    intro z
    obtain ⟨hz0, hzC⟩ := hz_bounds z
    set r := (z : ℂ).re
    by_cases hr0 : r = 0
    · constructor
      · rw [hr0]
        have hsum0 : ∑ k ∈ Finset.Ico 1 N,
            (if (0 : ℝ) > (k : ℝ) * C / N then (1 : ℝ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hle0 : ¬((0 : ℝ) > (k : ℝ) * C / N) := not_lt.mpr (by positivity)
            simp [hle0]
        rw [hsum0, mul_zero]
      · rw [hr0]; positivity
    · have hrpos : 0 < r := lt_of_le_of_ne hz0 (Ne.symm hr0)
      let m : ℕ := Nat.ceil (r / (C / N)) - 1
      have hceil_pos : 1 ≤ Nat.ceil (r / (C / N)) :=
        Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hrpos hstep_pos)).ne'
      have hceil_le : Nat.ceil (r / (C / N)) ≤ N := by
        refine Nat.ceil_le.mpr ?_
        rw [div_le_iff₀ hstep_pos]
        calc r ≤ C := hzC
          _ = N * (C / N) := by field_simp
      have hm_lt : m < N := by omega
      have hlt_iff : ∀ k : ℕ, (k : ℝ) * C / N < r ↔ k ≤ m := fun k ↦ by
        have h1 : (k : ℝ) * C / N = (k : ℝ) * (C / N) := by ring
        rw [h1, ← lt_div_iff₀ hstep_pos]
        constructor
        · intro hk
          have hlt_ceil : k < Nat.ceil (r / (C / N)) := Nat.lt_ceil.mpr hk
          omega
        · intro hk
          have hlt_ceil : k < Nat.ceil (r / (C / N)) := by omega
          exact Nat.lt_ceil.mp hlt_ceil
      have hsum_range : ∑ k ∈ Finset.range N,
          (if r > (k : ℝ) * C / N then (1 : ℝ) else 0) = ((m + 1 : ℕ) : ℝ) := by
        have hfilt : (Finset.range N).filter (fun k : ℕ ↦ r > (k : ℝ) * C / N) =
            Finset.range (m + 1) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_range, gt_iff_lt, hlt_iff]; omega
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hsum_ico : ∑ k ∈ Finset.Ico 1 N,
          (if r > (k : ℝ) * C / N then (1 : ℝ) else 0) = (m : ℝ) := by
        have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        have h0_not : (0 : ℕ) ∉ Finset.Ico 1 N := by simp
        have h0_if : (if r > (0 : ℕ) * C / N then (1 : ℝ) else 0) = 1 := by
          simp [hrpos]
        rw [hsplit, Finset.sum_insert h0_not, h0_if] at hsum_range
        push_cast at hsum_range; linarith
      rw [hsum_ico, hsum_range]
      constructor
      · by_cases hm0 : m = 0
        · rw [hm0]; simp [hz0]
        · have hm_lt' : (m : ℝ) * C / N < r := (hlt_iff m).mpr le_rfl
          have heq : (C / N) * (m : ℝ) = (m : ℝ) * C / N := by ring
          linarith
      · have hle_ceil : r / (C / N) ≤ (Nat.ceil (r / (C / N)) : ℝ) := Nat.le_ceil _
        have hm_eq : m + 1 = Nat.ceil (r / (C / N)) := by omega
        rw [hm_eq, mul_comm, ← div_le_iff₀ hstep_pos]
        exact hle_ceil
  have hind_val : ∀ (k : ℕ) (z : spectrum ℂ a),
      (indGt k) z = ((if (z : ℂ).re > (k : ℝ) * C / N then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    intro k z
    have hmem : z ∈ (spectralSetLe a ((k : ℝ) * C / N))ᶜ ↔ (z : ℂ).re > (k : ℝ) * C / N :=
      ⟨fun h ↦ lt_of_not_ge fun hle ↦ h ⟨(hz_bounds z).1, hle⟩,
       fun h hmem ↦ not_lt_of_ge hmem.2 h⟩
    by_cases h : (z : ℂ).re > (k : ℝ) * C / N
    · simp [indGt, Set.indicator_of_mem (hmem.mpr h), h]
    · simp [indGt, Set.indicator_of_notMem (mt hmem.mp h), h]
  have hcoe_sum : ∀ (s : Finset ℕ),
      ((((C / N : ℝ) : ℂ) • ∑ k ∈ s, spectralProjGt x hx ((k : ℝ) * C / N) : M) : H →L[ℂ] H) =
      ((C / N : ℝ) : ℂ) • ∑ k ∈ s, (spectralProjGt x hx ((k : ℝ) * C / N) : H →L[ℂ] H) := fun s ↦ by
    change ((C / N : ℝ) : ℂ) • M.toStarSubalgebra.subtype (∑ k ∈ s, _) = _
    rw [map_sum]
    rfl
  constructor
  · apply Subtype.coe_le_coe.mp; apply sub_nonneg.mp
    have hpos := borelCalculus_nonneg_of_real_nonneg a
      (f := idSym - (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N, indGt k)) fun z ↦ by
        refine ⟨(z : ℂ).re - (C / N) * ∑ k ∈ Finset.Ico 1 N,
            (if (z : ℂ).re > (k : ℝ) * C / N then (1 : ℝ) else 0),
          sub_nonneg.mpr (hcount z).1, ?_⟩
        rw [sub_apply, smul_apply, boundedBorel_sum_apply]
        simp only [idSym, ContinuousLinearMap.spectrumId_eq_ofContinuousMap,
          BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply, hind_val]
        rw [← hreal z]; push_cast; rfl
    rw [map_sub, map_smul, map_sum, a.borelCalculus_spectrumId] at hpos
    change 0 ≤ a - (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.Ico 1 N,
      spectralProjGt x hx ((k : ℝ) * C / N) : M)
    rw [hcoe_sum]; simpa only [hbc_gt] using hpos
  · apply Subtype.coe_le_coe.mp; apply sub_nonneg.mp
    have hpos := borelCalculus_nonneg_of_real_nonneg a
      (f := (((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.range N, indGt k) - idSym) fun z ↦ by
        refine ⟨(C / N) * ∑ k ∈ Finset.range N,
            (if (z : ℂ).re > (k : ℝ) * C / N then (1 : ℝ) else 0) - (z : ℂ).re,
          sub_nonneg.mpr (hcount z).2, ?_⟩
        rw [sub_apply, smul_apply, boundedBorel_sum_apply]
        simp only [idSym, ContinuousLinearMap.spectrumId_eq_ofContinuousMap,
          BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.restrict_apply,
          ContinuousMap.id_apply, hind_val]
        rw [← hreal z]; push_cast; rfl
    rw [map_sub, map_smul, map_sum, a.borelCalculus_spectrumId] at hpos
    change 0 ≤ ((((C / N : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      spectralProjGt x hx ((k : ℝ) * C / N) : M) : H →L[ℂ] H) - a
    rw [hcoe_sum]; simpa only [hbc_gt] using hpos

/-- **Polar spectral equivalence**: for every $y \in M$ and every $t \ge 0$,
$e_{(t,\infty)}(y^* y) \sim_M e_{(t,\infty)}(y y^*)$. -/
theorem murrayVonNeumannEquiv_spectralProjGt_star_mul (y : M) {t : ℝ} (ht : 0 ≤ t) :
    StarProjection.MurrayVonNeumannEquiv
      (spectralProjGt (star y * y) (star_mul_self_nonneg y) t)
      (spectralProjGt (y * star y) (mul_star_self_nonneg y) t) := by
  let T : H →L[ℂ] H := y
  let w : M := ⟨T.polarFactor, M.polarFactor_mem y.property⟩
  let A : H →L[ℂ] H := (star y * y : M)
  let B : H →L[ℂ] H := (y * star y : M)
  have hA : 0 ≤ A := Subtype.coe_le_coe.mpr (star_mul_self_nonneg y)
  have hB : 0 ≤ B := Subtype.coe_le_coe.mpr (mul_star_self_nonneg y)
  let _ : IsStarNormal A := hA.isSelfAdjoint.isStarNormal
  let _ : IsStarNormal B := hB.isSelfAdjoint.isStarNormal
  have hA_eq : A = T.adjoint ∘L T := by
    change star T * T = T.adjoint ∘L T
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  have hB_eq : B = T ∘L T.adjoint := by
    change T * star T = T ∘L T.adjoint
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
  have hinter : T.polarFactor ∘L A = B ∘L T.polarFactor := by
    have hT_mod : T.polarFactor ∘L T.modulus = T := T.polarFactor_comp_modulus
    have hmod_sq : T.modulus ∘L T.modulus = A := T.modulus_comp_modulus.trans hA_eq.symm
    have hT_adj : T.modulus ∘L T.polarFactor.adjoint = T.adjoint :=
      T.modulus_comp_adjoint_polarFactor
    have hproj_mod : T.modulus ∘L (T.polarFactor.adjoint ∘L T.polarFactor) = T.modulus := by
      ext x
      rw [ContinuousLinearMap.comp_apply, T.adjoint_polarFactor_comp_polarFactor]
      have hker : T.ker = T.modulus.ker := by
        ext v
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        rw [← norm_eq_zero, ← norm_eq_zero (a := T.modulus v),
          ContinuousLinearMap.norm_modulus_apply]
      have hmem : x - T.kerᗮ.starProjection x ∈ T.modulus.ker := by
        rw [← hker]
        have h1 : x - T.kerᗮ.starProjection x ∈ T.kerᗮᗮ := by
          rw [Submodule.mem_orthogonal]; intro u hu
          rw [← inner_conj_symm, Submodule.starProjection_inner_eq_zero x u hu, map_zero]
        rwa [T.ker.orthogonal_orthogonal] at h1
      have hdec : x = T.kerᗮ.starProjection x + (x - T.kerᗮ.starProjection x) := by abel
      have hmem' : T.modulus (x - T.kerᗮ.starProjection x) = 0 := hmem
      calc T.modulus (T.kerᗮ.starProjection x)
          = T.modulus (T.kerᗮ.starProjection x) +
              T.modulus (x - T.kerᗮ.starProjection x) := by
                rw [hmem', add_zero]
        _ = T.modulus x := by rw [← map_add, ← hdec]
    calc T.polarFactor ∘L A
        = T.polarFactor ∘L (T.modulus ∘L T.modulus) := by rw [hmod_sq]
      _ = (T.polarFactor ∘L T.modulus) ∘L T.modulus := by rw [ContinuousLinearMap.comp_assoc]
      _ = T ∘L T.modulus := by rw [hT_mod]
      _ = T ∘L (T.modulus ∘L (T.polarFactor.adjoint ∘L T.polarFactor)) := by rw [hproj_mod]
      _ = (T ∘L (T.modulus ∘L T.polarFactor.adjoint)) ∘L T.polarFactor := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = (T ∘L T.adjoint) ∘L T.polarFactor := by rw [hT_adj]
      _ = B ∘L T.polarFactor := by rw [← hB_eq]
  let ramp : ℕ → ℂ → ℂ := fun n z ↦ ((min 1 (max 0 ((n : ℝ) * (z.re - t))) : ℝ) : ℂ)
  have hramp_cont : ∀ n, Continuous (ramp n) := fun n ↦ by dsimp [ramp]; fun_prop
  have hconv : ∀ (X : H →L[ℂ] H) (hX : 0 ≤ X),
      let _ : IsStarNormal X := hX.isSelfAdjoint.isStarNormal
      ∀ ξ : H, Tendsto (fun n ↦ cfc (ramp n) X ξ) atTop
        (𝓝 ((1 - X.spectralPVM.proj (spectralSetLe X t) (measurableSet_spectralSetLe X t)) ξ)) :=
    by
      intro X hX _ ξ
      have hsrX : SpectrumRestricts X Complex.reCLM := hX.isSelfAdjoint.spectrumRestricts
      have hXnn : ∀ z : spectrum ℂ X, 0 ≤ (z : ℂ).re := fun z ↦ by
        rcases (hsrX.algebraMap_image.symm ▸ z.property :
          (z : ℂ) ∈ algebraMap ℝ ℂ '' spectrum ℝ X) with ⟨r, hr, hrz⟩
        exact (by rw [← hrz]; simp : (z : ℂ).re = r) ▸ spectrum_nonneg_of_nonneg hX hr
      let F : ℕ → BoundedBorelFunction (spectrum ℂ X) := fun n ↦
        BoundedBorelFunction.ofContinuousMap ⟨fun z ↦ ramp n z,
          (hramp_cont n).comp continuous_subtypeVal⟩
      let indGtX : BoundedBorelFunction (spectrum ℂ X) :=
        BoundedBorelFunction.indicator (spectralSetLe X t)ᶜ
          (measurableSet_spectralSetLe X t).compl 1
      have hF_eq : ∀ n, X.spectralPVM.integral (F n) = cfc (ramp n) X := fun n ↦ by
        rw [X.integral_spectralPVM]
        exact X.borelCalculus_ofContinuousMap_domRestrict (ramp n) (hramp_cont n).continuousOn
      have hind_eq : X.spectralPVM.integral indGtX =
          1 - X.spectralPVM.proj (spectralSetLe X t) (measurableSet_spectralSetLe X t) := by
        rw [X.integral_spectralPVM,
          X.borelCalculus_indicator (measurableSet_spectralSetLe X t).compl,
          X.spectralPVM.proj_compl _ (measurableSet_spectralSetLe X t),
          ContinuousLinearMap.one_def]
      simp_rw [← hF_eq, ← hind_eq]
      refine X.spectralPVM.tendsto_integral_apply_filter_of_dominated_convergence
        (M := 1) (F := F) (f := indGtX) (l := atTop) ξ ?_ ?_
      · refine Eventually.of_forall fun n ↦ Eventually.of_forall fun z ↦ ?_
        simp only [F, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk]
        dsimp only [ramp]
        rw [Complex.norm_real, Real.norm_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _
      · refine Eventually.of_forall fun z ↦ ?_
        simp only [F, BoundedBorelFunction.ofContinuousMap_apply, ContinuousMap.coe_mk]
        by_cases hgt : (z : ℂ).re > t
        · have hmem : z ∈ (spectralSetLe X t)ᶜ := fun h ↦ not_lt_of_ge h.2 hgt
          rw [show indGtX z = 1 by simp [indGtX, Set.indicator_of_mem hmem]]
          refine tendsto_const_nhds.congr' ?_
          have hdiff : 0 < (z : ℂ).re - t := sub_pos.mpr hgt
          obtain ⟨N, hN⟩ := exists_nat_gt (1 / ((z : ℂ).re - t))
          filter_upwards [eventually_ge_atTop N] with n hn
          have h1 : 1 ≤ (n : ℝ) * ((z : ℂ).re - t) :=
            ((div_lt_iff₀ hdiff).mp (hN.trans_le (Nat.cast_le.mpr hn))).le
          simp only [ramp, max_eq_right (zero_le_one.trans h1), min_eq_left h1, Complex.ofReal_one]
        · have hmem : z ∈ spectralSetLe X t := ⟨hXnn z, not_lt.mp hgt⟩
          have hnotmem : z ∉ (spectralSetLe X t)ᶜ := Set.notMem_compl_iff.mpr hmem
          rw [show indGtX z = 0 by simp [indGtX, Set.indicator_of_notMem hnotmem]]
          refine tendsto_const_nhds.congr fun n ↦ ?_
          have hle0 : (n : ℝ) * ((z : ℂ).re - t) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (sub_nonpos.mpr (not_lt.mp hgt))
          simp only [ramp, max_eq_left hle0, min_eq_right zero_le_one, Complex.ofReal_zero]
  have hinter_cfc : ∀ n, T.polarFactor ∘L cfc (ramp n) A = cfc (ramp n) B ∘L T.polarFactor := by
    intro n
    exact ContinuousLinearMap.comp_cfc_eq_cfc_comp T.polarFactor hinter
      (by rw [hA.isSelfAdjoint.star_eq, hB.isSelfAdjoint.star_eq]; exact hinter)
      (ramp n) (hramp_cont n).continuousOn (hramp_cont n).continuousOn
  have hinter_proj : T.polarFactor ∘L (spectralProjGt (star y * y) (star_mul_self_nonneg y) t :
      H →L[ℂ] H) =
      (spectralProjGt (y * star y) (mul_star_self_nonneg y) t : H →L[ℂ] H) ∘L T.polarFactor := by
    ext ξ
    have h1 : Tendsto (fun n ↦ T.polarFactor (cfc (ramp n) A ξ)) atTop
        (𝓝 (T.polarFactor ((spectralProjGt (star y * y) (star_mul_self_nonneg y) t :
          H →L[ℂ] H) ξ))) :=
      (T.polarFactor.continuous.tendsto _).comp (hconv A hA ξ)
    have h2 : Tendsto (fun n ↦ cfc (ramp n) B (T.polarFactor ξ)) atTop
        (𝓝 ((spectralProjGt (y * star y) (mul_star_self_nonneg y) t : H →L[ℂ] H)
          (T.polarFactor ξ))) :=
      hconv B hB (T.polarFactor ξ)
    have heq_seq : (fun n ↦ T.polarFactor (cfc (ramp n) A ξ)) =
        (fun n ↦ cfc (ramp n) B (T.polarFactor ξ)) := by
      ext n; exact congrArg (fun S : H →L[ℂ] H ↦ S ξ) (hinter_cfc n)
    rw [heq_seq] at h1
    exact tendsto_nhds_unique h1 h2
  have hdom : ∀ (X : H →L[ℂ] H) (hX : 0 ≤ X) (S : H →L[ℂ] H),
      X = S.adjoint ∘L S →
      let _ : IsStarNormal X := hX.isSelfAdjoint.isStarNormal
      (S.polarFactor.adjoint ∘L S.polarFactor) ∘L
        (1 - X.spectralPVM.proj (spectralSetLe X t) (measurableSet_spectralSetLe X t)) =
      1 - X.spectralPVM.proj (spectralSetLe X t) (measurableSet_spectralSetLe X t) := by
    intro X hX S hXS _
    set Q := 1 - X.spectralPVM.proj (spectralSetLe X t) (measurableSet_spectralSetLe X t)
    have hQ : IsStarProjection Q := (X.spectralPVM.isStarProjection_proj _ _).one_sub
    rw [S.adjoint_polarFactor_comp_polarFactor]
    ext ξ
    rw [ContinuousLinearMap.comp_apply]
    refine S.kerᗮ.starProjection_eq_self_iff.mpr ?_
    rw [Submodule.mem_orthogonal]
    intro v hv
    have hvS : S v = 0 := hv
    have hv_kerX : X v = 0 := by rw [hXS, ContinuousLinearMap.comp_apply, hvS, map_zero]
    have hQv : Q v = 0 := by
      have hramp0 : ∀ n : ℕ, cfc (ramp n) X v = 0 := fun n ↦ by
        have h0 : ramp n 0 = 0 := by
          have hle0 : -((n : ℝ) * t) ≤ 0 := neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg n) ht)
          simp [ramp, max_eq_left hle0]
        let V : ℂ →L[ℂ] H := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) v
        have hVX : V ∘L (0 : ℂ →L[ℂ] ℂ) = X ∘L V := by
          ext; simp [V, hv_kerX]
        have hVX_star : V ∘L star (0 : ℂ →L[ℂ] ℂ) = star X ∘L V := by
          rw [star_zero, hX.isSelfAdjoint.star_eq]; exact hVX
        have hcfc_V := ContinuousLinearMap.comp_cfc_eq_cfc_comp V hVX hVX_star (ramp n)
          (hramp_cont n).continuousOn (hramp_cont n).continuousOn
        have hcfc0 : cfc (ramp n) (0 : ℂ →L[ℂ] ℂ) = 0 := by
          rw [cfc_apply_zero, h0, map_zero]
        have h1 := congrArg (fun L : ℂ →L[ℂ] H ↦ L 1) hcfc_V
        simp only [ContinuousLinearMap.comp_apply, hcfc0, zero_apply, map_zero, V,
          ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul] at h1
        exact h1.symm
      have htend := hconv X hX v
      have htend0 : Tendsto (fun n ↦ cfc (ramp n) X v) atTop (𝓝 0) := by
        simpa only [hramp0] using tendsto_const_nhds
      exact tendsto_nhds_unique htend htend0
    calc ⟪v, Q ξ⟫_ℂ = ⟪Q v, ξ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
            hQ.isSelfAdjoint.star_eq]
      _ = 0 := by rw [hQv, inner_zero_left]
  set pA := spectralProjGt (star y * y) (star_mul_self_nonneg y) t
  set pB := spectralProjGt (y * star y) (mul_star_self_nonneg y) t
  have hdomA : star w * w * pA = pA := Subtype.ext (by
    change (T.polarFactor.adjoint ∘L T.polarFactor) ∘L (pA : H →L[ℂ] H) = (pA : H →L[ℂ] H)
    exact hdom A hA T hA_eq)
  have hdomB : w * star w * pB = pB := Subtype.ext (by
    have hB_eq' : B = T.adjoint.adjoint ∘L T.adjoint := by
      rw [ContinuousLinearMap.adjoint_adjoint]; exact hB_eq
    have hdom' := hdom B hB T.adjoint hB_eq'
    rw [T.polarFactor_adjoint, ContinuousLinearMap.adjoint_adjoint] at hdom'
    exact hdom')
  have hinterM : w * pA = pB * w := Subtype.ext hinter_proj
  refine StarProjection.murrayVonNeumannEquiv_iff.mpr ⟨w * pA, ?_, ?_⟩
  · rw [star_mul, (isStarProjection_spectralProjGt _ _ _).isSelfAdjoint.star_eq,
      mul_assoc, ← mul_assoc (star w), hdomA,
      (isStarProjection_spectralProjGt _ _ _).isIdempotentElem.eq]
  · have hcommB : pB * (w * star w) = w * star w * pB := by
      have h1 := congrArg star hdomB
      rw [star_mul, star_mul, star_star,
        (isStarProjection_spectralProjGt _ _ _).isSelfAdjoint.star_eq] at h1
      exact h1.trans hdomB.symm
    calc (w * pA) * star (w * pA)
        = (w * pA) * (pA * star w) := by
            rw [star_mul, (isStarProjection_spectralProjGt _ _ _).isSelfAdjoint.star_eq]
      _ = (w * (pA * pA)) * star w := by simp only [mul_assoc]
      _ = (w * pA) * star w := by
            rw [(isStarProjection_spectralProjGt _ _ _).isIdempotentElem.eq]
      _ = (pB * w) * star w := by rw [hinterM]
      _ = pB * (w * star w) := by rw [mul_assoc]
      _ = pB := by rw [hcommB, hdomB]

end MatrixUnitsAndSpectral

end

end VonNeumannAlgebra

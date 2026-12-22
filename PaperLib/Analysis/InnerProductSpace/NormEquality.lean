module

public import PaperLib.Analysis.NormaloidOperator.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Operator Norm Additivity, Normaloid Characterizations, and $\ell^2$ Diagonal Operators

Compact norm-additivity in real normed spaces, numerical-range closure calculus, the
Barraa–Boumazgour characterization of operator norm additivity `‖A + B‖ = ‖A‖ + ‖B‖`,
Baghdad–Kaadoud's scalar-shift and numerical-range supremum characterizations of normaloid
operators on complex Hilbert spaces, adjoint/normality/numerical-radius/shift-norm API for
`lp.diagonalCLM` on `ℓ²`, and concrete finite- and infinite-dimensional witnesses.

## Main declarations

- `NormedSpace.exists_mem_sSup_norm_add_eq_of_isCompact`,
  `NormedSpace.exists_mem_ne_zero_sSup_norm_add_eq_of_isCompact`: compact subsets of real normed
  spaces realize self-additive norm suprema.
- `ContinuousLinearMap.isCompact_closure_numericalRange`,
  `ContinuousLinearMap.norm_le_numericalRadius_of_mem_closure`,
  `ContinuousLinearMap.sSup_norm_closure_numericalRange`,
  `ContinuousLinearMap.closure_numericalRange_add_smul_one`,
  `ContinuousLinearMap.closure_numericalRange_smul`,
  `ContinuousLinearMap.exists_mem_closure_numericalRange_norm_eq_numericalRadius`: closure API for
  the numerical range.
- `ContinuousLinearMap.norm_add_eq_add_iff_exists_tendsto_inner`,
  `ContinuousLinearMap.norm_add_eq_add_iff_mem_closure_numericalRange`,
  `ContinuousLinearMap.norm_add_smul_one_eq_iff`: Barraa–Boumazgour norm-additivity theorems.
- `ContinuousLinearMap.exists_mem_closure_numericalRange_norm_add_smul_one_eq`,
  `ContinuousLinearMap.isNormaloid_iff_exists_norm_add_smul_one_eq`,
  `ContinuousLinearMap.sSup_norm_add_smul_one_le_add_numericalRadius`,
  `ContinuousLinearMap.sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid`,
  `ContinuousLinearMap.isNormaloid_iff_sSup_norm_add_smul_one_eq`,
  `ContinuousLinearMap.isNormaloid_iff_sSup_closedBall_norm_add_smul_one_eq`,
  `ContinuousLinearMap.sSup_closedBall_norm_add_smul_one_eq_closure_numericalRange_of_isNormaloid`:
  normaloid characterizations via scalar shifts and numerical-range or closed-disk suprema.
- `lp.adjoint_diagonalCLM`, `lp.isStarNormal_diagonalCLM`, `lp.numericalRadius_diagonalCLM`,
  `lp.isNormaloid_diagonalCLM`, `lp.diagonalCLM_add_smul_one`, `lp.norm_diagonalCLM_add_smul_one`:
  `ℓ²` diagonal-operator adjoint, normality, numerical radius, and scalar-shift norm formulas.
- `ContinuousLinearMap.jordanShiftFinTwo_sSup_norm_add_smul_one_lt`, `lp.skewUnattainedSeq`,
  `lp.norm_skewUnattainedSeq_lt_one`, `lp.norm_skewUnattainedSeq`, `lp.skewUnattained_witness`:
  concrete finite- and infinite-dimensional witnesses.

## References

* Abderrahim Baghdad, Mohamed Chraibi Kaadoud, *An application of normaloid operators*,
  arXiv:1805.09939 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace ENNReal lp
open Filter Topology

namespace NormedSpace

section CompactAddSelf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every nonempty compact subset `K` of a real normed space contains an element `s` realizing
`sSup (norm '' K)` and satisfying `sSup (norm '' ((· + s) '' K)) = sSup (norm '' K) + ‖s‖`. -/
theorem exists_mem_sSup_norm_add_eq_of_isCompact {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) :
    ∃ s ∈ K, ‖s‖ = sSup (norm '' K) ∧
      sSup (norm '' ((· + s) '' K)) = sSup (norm '' K) + ‖s‖ := by
  obtain ⟨s, hsK, hmax⟩ := hK.exists_isMaxOn hne continuous_norm.continuousOn
  have hnorm_eq : ‖s‖ = sSup (norm '' K) :=
    le_antisymm (le_csSup (hK.image continuous_norm).bddAbove ⟨s, hsK, rfl⟩)
      (csSup_le (hne.image norm) (by rintro _ ⟨x, hx, rfl⟩; exact hmax hx))
  have hupper : ∀ y ∈ norm '' ((· + s) '' K), y ≤ sSup (norm '' K) + ‖s‖ := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact (norm_add_le x s).trans (add_le_add ((hmax hx).trans_eq hnorm_eq) le_rfl)
  have hbdd : BddAbove (norm '' ((· + s) '' K)) := ⟨sSup (norm '' K) + ‖s‖, hupper⟩
  have hsup_le : sSup (norm '' ((· + s) '' K)) ≤ sSup (norm '' K) + ‖s‖ :=
    csSup_le ((hne.image _).image norm) hupper
  have hle_sup : sSup (norm '' K) + ‖s‖ ≤ sSup (norm '' ((· + s) '' K)) := by
    have h2s : sSup (norm '' K) + ‖s‖ = ‖s + s‖ := by
      rw [← hnorm_eq, ← two_smul ℝ s, norm_smul, Real.norm_ofNat, two_mul]
    rw [h2s]
    exact le_csSup hbdd ⟨s + s, ⟨s, hsK, rfl⟩, rfl⟩
  exact ⟨s, hsK, hnorm_eq, le_antisymm hsup_le hle_sup⟩

/-- Every nonempty compact subset `K ≠ {0}` of a real normed space contains a nonzero element `s`
realizing `sSup (norm '' K)` and satisfying
`sSup (norm '' ((· + s) '' K)) = sSup (norm '' K) + ‖s‖`. -/
theorem exists_mem_ne_zero_sSup_norm_add_eq_of_isCompact {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) (hK0 : K ≠ {0}) :
    ∃ s ∈ K, s ≠ 0 ∧ ‖s‖ = sSup (norm '' K) ∧
      sSup (norm '' ((· + s) '' K)) = sSup (norm '' K) + ‖s‖ := by
  obtain ⟨s, hsK, hnorm, hadd⟩ := exists_mem_sSup_norm_add_eq_of_isCompact hK hne
  refine ⟨s, hsK, ?_, hnorm, hadd⟩
  intro hs0
  apply hK0
  refine Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨hne, fun x hx ↦ ?_⟩
  have hx_le : ‖x‖ ≤ sSup (norm '' K) :=
    le_csSup (hK.image continuous_norm).bddAbove ⟨x, hx, rfl⟩
  rw [← hnorm, hs0, norm_zero] at hx_le
  exact norm_eq_zero.mp (le_antisymm hx_le (norm_nonneg x))

end CompactAddSelf

end NormedSpace

namespace ContinuousLinearMap

/-! ### Closure of the Numerical Range -/

section NumericalRangeClosure

variable {𝕜 E : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The closure of the numerical range of a bounded linear operator is compact. -/
theorem isCompact_closure_numericalRange (T : E →L[𝕜] E) :
    IsCompact (closure T.numericalRange) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0 : 𝕜) ‖T‖) isClosed_closure
    (closure_minimal T.numericalRange_subset_closedBall Metric.isClosed_closedBall)

/-- Every point in `closure T.numericalRange` has norm at most `T.numericalRadius`. -/
theorem norm_le_numericalRadius_of_mem_closure {T : E →L[𝕜] E} {z : 𝕜}
    (hz : z ∈ closure T.numericalRange) : ‖z‖ ≤ T.numericalRadius := by
  have hsub : closure T.numericalRange ⊆ Metric.closedBall (0 : 𝕜) T.numericalRadius :=
    closure_minimal
      (fun w hw ↦ Metric.mem_closedBall.mpr <| by
        rw [dist_zero_right, numericalRadius_def]
        exact le_csSup T.bddAbove_norm_image_numericalRange ⟨w, hw, rfl⟩)
      Metric.isClosed_closedBall
  simpa [Metric.mem_closedBall, dist_zero_right] using hsub hz

/-- The supremum of norms on `closure T.numericalRange` equals `T.numericalRadius`. -/
theorem sSup_norm_closure_numericalRange (T : E →L[𝕜] E) :
    sSup (norm '' closure T.numericalRange) = T.numericalRadius := by
  by_cases hne : T.numericalRange.Nonempty
  · have hbdd : BddAbove (norm '' closure T.numericalRange) :=
      ⟨T.numericalRadius, by rintro _ ⟨z, hz, rfl⟩; exact norm_le_numericalRadius_of_mem_closure hz⟩
    refine le_antisymm
      (csSup_le (hne.closure.image norm)
        (by rintro _ ⟨z, hz, rfl⟩; exact norm_le_numericalRadius_of_mem_closure hz))
      ?_
    rw [numericalRadius_def]
    exact csSup_le_csSup hbdd (hne.image norm) (Set.image_mono subset_closure)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [numericalRadius_def, hne]

/-- Translating `T` by `c • 1` translates the closure of its numerical range by `c`. -/
theorem closure_numericalRange_add_smul_one (T : E →L[𝕜] E) (c : 𝕜) :
    closure (T + c • (1 : E →L[𝕜] E)).numericalRange =
      (· + c) '' closure T.numericalRange := by
  rw [T.numericalRange_add_smul_one c]
  exact ((Homeomorph.addRight c).image_closure T.numericalRange).symm

/-- Scaling `T` by `c : 𝕜` scales the closure of its numerical range by `c`. -/
theorem closure_numericalRange_smul (c : 𝕜) (T : E →L[𝕜] E) :
    closure (c • T).numericalRange = (c * ·) '' closure T.numericalRange := by
  rw [T.numericalRange_smul c]
  by_cases hc : c = 0
  · subst hc
    by_cases hne : T.numericalRange.Nonempty
    · have h1 : ((0 : 𝕜) * ·) '' T.numericalRange = {0} :=
        Set.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨hne.image _, by rintro _ ⟨z, -, rfl⟩; simp⟩
      have h2 : ((0 : 𝕜) * ·) '' closure T.numericalRange = {0} :=
        Set.eq_singleton_iff_nonempty_unique_mem.mpr
          ⟨hne.closure.image _, by rintro _ ⟨z, -, rfl⟩; simp⟩
      rw [h1, h2, closure_singleton]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  · exact ((Homeomorph.mulLeft₀ c hc).image_closure T.numericalRange).symm

end NumericalRangeClosure

section NumericalRadiusAttained

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Nontrivial E]

/-- On a nontrivial normed inner product space, `T.numericalRadius` is attained by some point in
`closure T.numericalRange`. -/
theorem exists_mem_closure_numericalRange_norm_eq_numericalRadius (T : E →L[𝕜] E) :
    ∃ z ∈ closure T.numericalRange, ‖z‖ = T.numericalRadius := by
  obtain ⟨z, hz, hznorm, _⟩ := NormedSpace.exists_mem_sSup_norm_add_eq_of_isCompact
    T.isCompact_closure_numericalRange T.numericalRange_nonempty.closure
  rw [T.sSup_norm_closure_numericalRange] at hznorm
  exact ⟨z, hz, hznorm⟩

end NumericalRadiusAttained

/-! ### Barraa–Boumazgour Characterization of Operator Norm Additivity -/

section BarraaBoumazgour

private lemma mem_closure_numericalRange_adjoint_comp_iff {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] (A B : H →L[𝕜] H) (z : 𝕜) :
    z ∈ closure (B.adjoint ∘L A).numericalRange ↔
      ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ ⟪B (u n), A (u n)⟫_𝕜) atTop (𝓝 z) := by
  constructor
  · intro hz
    have hex : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧
        dist ⟪B x, A x⟫_𝕜 z < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨w, hw, hdist⟩ := Metric.mem_closure_iff.mp hz (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨x, hx, rfl⟩ := mem_numericalRange_iff.mp hw
      refine ⟨x, hx, ?_⟩
      rwa [comp_apply, adjoint_inner_right, dist_comm] at hdist
    choose u hu_norm hu_dist using hex
    refine ⟨u, hu_norm, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ (hu_dist n).trans_le ?_⟩
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)).trans
      hN.le
  · rintro ⟨u, hu_norm, hlim⟩
    exact mem_closure_of_tendsto hlim <| Eventually.of_forall fun n ↦
      mem_numericalRange_iff.mpr ⟨u n, hu_norm n, by rw [comp_apply, adjoint_inner_right]⟩

private lemma exists_unit_vector (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Nontrivial H] : ∃ e : H, ‖e‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  refine ⟨((‖v‖ : 𝕜)⁻¹) • v, ?_⟩
  rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [Nontrivial H]

/-- **Barraa–Boumazgour norm-additivity theorem (sequence form)**: on a nontrivial inner product
space over `ℝ` or `ℂ`, `‖A + B‖ = ‖A‖ + ‖B‖` iff there exists a sequence of unit vectors `u`
with `⟪B (u n), A (u n)⟫_𝕜 → ‖A‖ * ‖B‖`. -/
theorem norm_add_eq_add_iff_exists_tendsto_inner (A B : H →L[𝕜] H) :
    ‖A + B‖ = ‖A‖ + ‖B‖ ↔
      ∃ u : ℕ → H, (∀ n, ‖u n‖ = 1) ∧
        Tendsto (fun n ↦ ⟪B (u n), A (u n)⟫_𝕜) atTop (𝓝 (((‖A‖ * ‖B‖ : ℝ) : 𝕜))) := by
  constructor
  · intro hnorm
    by_cases h0 : A = 0 ∨ B = 0
    · obtain ⟨e, he⟩ := exists_unit_vector 𝕜 (H := H)
      refine ⟨fun _ ↦ e, fun _ ↦ he, ?_⟩
      rcases h0 with rfl | rfl <;> simp
    · push Not at h0
      have hpos : 0 < ‖A + B‖ := by
        rw [hnorm]
        exact add_pos (norm_pos_iff.mpr h0.1) (norm_pos_iff.mpr h0.2)
      have hne : ((fun x : H ↦ ‖(A + B) x‖) '' Metric.sphere (0 : H) 1).Nonempty := by
        obtain ⟨e, he⟩ := exists_unit_vector 𝕜 (H := H)
        exact ⟨_, ⟨e, mem_sphere_zero_iff_norm.mpr he, rfl⟩⟩
      have hex : ∀ n : ℕ, ∃ x : H, ‖x‖ = 1 ∧
          ‖A + B‖ - 1 / ((n : ℝ) + 1) < ‖(A + B) x‖ := fun n ↦ by
        obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
          (b := ‖A + B‖ - 1 / ((n : ℝ) + 1))
          (by rw [(A + B).sSup_sphere_eq_norm]; exact sub_lt_self ‖A + B‖ (by positivity))
        exact ⟨x, mem_sphere_zero_iff_norm.mp hx, hlt⟩
      choose u hu_norm hu_lb using hex
      have hAB_lim : Tendsto (fun n ↦ ‖(A + B) (u n)‖) atTop (𝓝 (‖A‖ + ‖B‖)) := by
        rw [← hnorm]
        have hsub : Tendsto (fun n : ℕ ↦ ‖A + B‖ - 1 / ((n : ℝ) + 1)) atTop
            (𝓝 (‖A + B‖ - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at hsub
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub tendsto_const_nhds
          (fun n ↦ (hu_lb n).le) (fun n ↦ by simpa [hu_norm n] using (A + B).le_opNorm (u n))
      let z : ℕ → 𝕜 := fun n ↦ ⟪B (u n), A (u n)⟫_𝕜
      have hz_bound : ∀ n, ‖z n‖ ≤ ‖A‖ * ‖B‖ := fun n ↦ by
        have hAu : ‖A (u n)‖ ≤ ‖A‖ := by simpa [hu_norm n] using A.le_opNorm (u n)
        have hBu : ‖B (u n)‖ ≤ ‖B‖ := by simpa [hu_norm n] using B.le_opNorm (u n)
        calc ‖z n‖ ≤ ‖B (u n)‖ * ‖A (u n)‖ := norm_inner_le_norm _ _
          _ ≤ ‖B‖ * ‖A‖ := mul_le_mul hBu hAu (norm_nonneg _) (norm_nonneg _)
          _ = ‖A‖ * ‖B‖ := mul_comm _ _
      have hre_lb : ∀ n, (‖(A + B) (u n)‖ ^ 2 - (‖A‖ ^ 2 + ‖B‖ ^ 2)) / 2 ≤
          RCLike.re (z n) := fun n ↦ by
        have hAu : ‖A (u n)‖ ^ 2 ≤ ‖A‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [hu_norm n] using A.le_opNorm (u n)) 2
        have hBu : ‖B (u n)‖ ^ 2 ≤ ‖B‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by simpa [hu_norm n] using B.le_opNorm (u n)) 2
        have hexp : ‖(A + B) (u n)‖ ^ 2 =
            ‖A (u n)‖ ^ 2 + 2 * RCLike.re (z n) + ‖B (u n)‖ ^ 2 := by
          rw [add_apply, norm_add_sq (𝕜 := 𝕜), inner_re_symm]
        linarith
      have hre_lim : Tendsto (fun n ↦ RCLike.re (z n)) atTop (𝓝 (‖A‖ * ‖B‖)) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by convert ((hAB_lim.pow 2).sub tendsto_const_nhds).div_const 2; ring)
          tendsto_const_nhds hre_lb (fun n ↦ (RCLike.re_le_norm _).trans (hz_bound n))
      have him_sq_lim : Tendsto (fun n ↦ (RCLike.im (z n)) ^ 2) atTop (𝓝 0) := by
        have him_top : Tendsto (fun n ↦ (‖A‖ * ‖B‖) ^ 2 - (RCLike.re (z n)) ^ 2) atTop
            (𝓝 ((‖A‖ * ‖B‖) ^ 2 - (‖A‖ * ‖B‖) ^ 2)) :=
          tendsto_const_nhds.sub (hre_lim.pow 2)
        rw [sub_self] at him_top
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds him_top
          (fun _ ↦ sq_nonneg _) fun n ↦ ?_
        have hdef : ‖z n‖ ^ 2 = (RCLike.re (z n)) ^ 2 + (RCLike.im (z n)) ^ 2 := by
          rw [RCLike.norm_sq_eq_def, sq, sq]
        have hsq : ‖z n‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hz_bound n) 2
        linarith
      have him_lim : Tendsto (fun n ↦ RCLike.im (z n)) atTop (𝓝 0) := by
        have him_norm : Tendsto (fun n ↦ ‖RCLike.im (z n)‖) atTop (𝓝 0) := by
          have hsqrt : Tendsto (fun n ↦ √((RCLike.im (z n)) ^ 2)) atTop (𝓝 √0) :=
            (Real.continuous_sqrt.tendsto 0).comp him_sq_lim
          simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_zero, Real.norm_eq_abs] using hsqrt
        exact tendsto_zero_iff_norm_tendsto_zero.mpr him_norm
      refine ⟨u, hu_norm, ?_⟩
      have hfull : Tendsto
          (fun n ↦ (RCLike.re (z n) : 𝕜) + (RCLike.im (z n) : 𝕜) * RCLike.I) atTop
          (𝓝 (((‖A‖ * ‖B‖ : ℝ) : 𝕜) + ((0 : ℝ) : 𝕜) * RCLike.I)) :=
        ((RCLike.continuous_ofReal.tendsto _).comp hre_lim).add
          (((RCLike.continuous_ofReal.tendsto _).comp him_lim).mul_const RCLike.I)
      simpa [z, RCLike.re_add_im] using hfull
  · rintro ⟨u, hu_norm, hlim⟩
    refine le_antisymm (norm_add_le A B) ?_
    by_cases h0 : A = 0 ∨ B = 0
    · rcases h0 with rfl | rfl <;> simp
    · push Not at h0
      have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr h0.1
      have hB_pos : 0 < ‖B‖ := norm_pos_iff.mpr h0.2
      have hnorm_lim : Tendsto (fun n ↦ ‖⟪B (u n), A (u n)⟫_𝕜‖) atTop (𝓝 (‖A‖ * ‖B‖)) := by
        have h := hlim.norm
        rwa [RCLike.norm_ofReal, abs_of_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B))] at h
      have hA_lim : Tendsto (fun n ↦ ‖A (u n)‖) atTop (𝓝 ‖A‖) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa [mul_div_cancel_right₀ _ hB_pos.ne'] using hnorm_lim.div_const ‖B‖)
          tendsto_const_nhds
          (fun n ↦ (div_le_iff₀ hB_pos).mpr <|
            (norm_inner_le_norm (B (u n)) (A (u n))).trans <|
              (mul_le_mul_of_nonneg_right (by simpa [hu_norm n] using B.le_opNorm (u n))
                (norm_nonneg _)).trans_eq (mul_comm _ _))
          (fun n ↦ by simpa [hu_norm n] using A.le_opNorm (u n))
      have hB_lim : Tendsto (fun n ↦ ‖B (u n)‖) atTop (𝓝 ‖B‖) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le
          (by simpa [mul_div_cancel_left₀ _ hA_pos.ne'] using hnorm_lim.div_const ‖A‖)
          tendsto_const_nhds
          (fun n ↦ (div_le_iff₀ hA_pos).mpr <|
            (norm_inner_le_norm (B (u n)) (A (u n))).trans <|
              mul_le_mul_of_nonneg_left (by simpa [hu_norm n] using A.le_opNorm (u n))
                (norm_nonneg _))
          (fun n ↦ by simpa [hu_norm n] using B.le_opNorm (u n))
      have hre_lim : Tendsto (fun n ↦ RCLike.re ⟪A (u n), B (u n)⟫_𝕜) atTop (𝓝 (‖A‖ * ‖B‖)) := by
        have h : Tendsto (fun n ↦ RCLike.re ⟪B (u n), A (u n)⟫_𝕜) atTop (𝓝 (‖A‖ * ‖B‖)) := by
          simpa only [Function.comp_def, RCLike.ofReal_re] using
            (RCLike.continuous_re.tendsto _).comp hlim
        exact h.congr fun n ↦ inner_re_symm (B (u n)) (A (u n))
      have hsq_lim : Tendsto (fun n ↦ ‖(A + B) (u n)‖ ^ 2) atTop (𝓝 ((‖A‖ + ‖B‖) ^ 2)) := by
        have hsum := ((hA_lim.pow 2).add (hre_lim.const_mul 2)).add (hB_lim.pow 2)
        have hlim_eq : Tendsto (fun n ↦ ‖(A + B) (u n)‖ ^ 2) atTop
            (𝓝 (‖A‖ ^ 2 + 2 * (‖A‖ * ‖B‖) + ‖B‖ ^ 2)) :=
          hsum.congr fun n ↦ by rw [add_apply, norm_add_sq (𝕜 := 𝕜)]
        convert hlim_eq using 2; ring
      have hsq_le : (‖A‖ + ‖B‖) ^ 2 ≤ ‖A + B‖ ^ 2 :=
        le_of_tendsto hsq_lim (Eventually.of_forall fun n ↦
          pow_le_pow_left₀ (norm_nonneg _)
            (by simpa [hu_norm n] using (A + B).le_opNorm (u n)) 2)
      exact (sq_le_sq₀ (add_nonneg (norm_nonneg A) (norm_nonneg B)) (norm_nonneg _)).mp hsq_le

section Complete

variable [CompleteSpace H]

/-- **Barraa–Boumazgour norm-additivity theorem (numerical-range form)**: on a nontrivial Hilbert
space over `ℝ` or `ℂ`, `‖A + B‖ = ‖A‖ + ‖B‖` iff
`‖A‖ * ‖B‖ ∈ closure (B.adjoint ∘L A).numericalRange`. -/
theorem norm_add_eq_add_iff_mem_closure_numericalRange (A B : H →L[𝕜] H) :
    ‖A + B‖ = ‖A‖ + ‖B‖ ↔
      (((‖A‖ * ‖B‖ : ℝ) : 𝕜) ∈ closure (B.adjoint ∘L A).numericalRange) :=
  (norm_add_eq_add_iff_exists_tendsto_inner A B).trans
    (mem_closure_numericalRange_adjoint_comp_iff A B _).symm

/-- For `A : H →L[𝕜] H` on a nontrivial Hilbert space and scalar `c : 𝕜`,
`‖A + c • 1‖ = ‖A‖ + ‖c‖` iff `‖c‖ * ‖A‖ ∈ closure (star c • A).numericalRange`. -/
theorem norm_add_smul_one_eq_iff (A : H →L[𝕜] H) (c : 𝕜) :
    ‖A + c • (1 : H →L[𝕜] H)‖ = ‖A‖ + ‖c‖ ↔
      (((‖c‖ * ‖A‖ : ℝ) : 𝕜) ∈ closure (star c • A).numericalRange) := by
  have hc_norm : ‖c • (1 : H →L[𝕜] H)‖ = ‖c‖ := by rw [norm_smul, norm_one, mul_one]
  have hadj : (c • (1 : H →L[𝕜] H)).adjoint ∘L A = star c • A := by
    ext x
    simp [← star_eq_adjoint, star_smul]
  simpa only [hc_norm, hadj, mul_comm ‖A‖ ‖c‖] using
    norm_add_eq_add_iff_mem_closure_numericalRange A (c • (1 : H →L[𝕜] H))

end Complete

end BarraaBoumazgour

/-! ### Normaloid Scalar-Shift and Numerical-Range Supremum Characterizations -/

section NormaloidUpper

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_add_smul_one_le_add_numericalRadius {A : H →L[ℂ] H} {c : ℂ}
    (hc : c ∈ closure A.numericalRange) :
    ‖A + c • (1 : H →L[ℂ] H)‖ ≤ ‖A‖ + A.numericalRadius := by
  calc ‖A + c • (1 : H →L[ℂ] H)‖
      ≤ ‖A‖ + ‖c • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖c‖ * 1 := by
        gcongr
        rw [norm_smul, one_def]
        exact mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg c)
    _ ≤ ‖A‖ + A.numericalRadius := by
        rw [mul_one]
        exact add_le_add le_rfl (norm_le_numericalRadius_of_mem_closure hc)

private lemma bddAbove_norm_add_smul_one (A : H →L[ℂ] H) :
    BddAbove ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) :=
  ⟨‖A‖ + A.numericalRadius,
    by rintro _ ⟨c, hc, rfl⟩; exact norm_add_smul_one_le_add_numericalRadius hc⟩

private lemma norm_add_smul_one_le_two_mul {A : H →L[ℂ] H} {c : ℂ}
    (hc : c ∈ Metric.closedBall (0 : ℂ) ‖A‖) :
    ‖A + c • (1 : H →L[ℂ] H)‖ ≤ 2 * ‖A‖ := by
  have hcnorm : ‖c‖ ≤ ‖A‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hc
  calc ‖A + c • (1 : H →L[ℂ] H)‖
      ≤ ‖A‖ + ‖c • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
    _ ≤ ‖A‖ + ‖c‖ * 1 := by
        gcongr
        rw [norm_smul, one_def]
        exact mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg c)
    _ ≤ ‖A‖ + ‖A‖ := by rw [mul_one]; exact add_le_add le_rfl hcnorm
    _ = 2 * ‖A‖ := (two_mul ‖A‖).symm

private lemma bddAbove_closedBall_norm_add_smul_one (A : H →L[ℂ] H) :
    BddAbove ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' Metric.closedBall (0 : ℂ) ‖A‖) :=
  ⟨2 * ‖A‖, by rintro _ ⟨c, hc, rfl⟩; exact norm_add_smul_one_le_two_mul hc⟩

/-- For every `A : H →L[ℂ] H`, the supremum of `‖A + c • 1‖` over `c ∈ closure A.numericalRange`
is at most `‖A‖ + A.numericalRadius`. -/
theorem sSup_norm_add_smul_one_le_add_numericalRadius (A : H →L[ℂ] H) :
    sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) ≤
      ‖A‖ + A.numericalRadius :=
  Real.sSup_le
    (by rintro _ ⟨c, hc, rfl⟩; exact norm_add_smul_one_le_add_numericalRadius hc)
    (add_nonneg (norm_nonneg A) A.numericalRadius_nonneg)

end NormaloidUpper

section NormaloidChar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section NontrivialNormaloid

variable [Nontrivial H]

/-- If `A : H →L[ℂ] H` is normaloid on a nontrivial complex Hilbert space, some point
`c ∈ closure A.numericalRange` satisfies `‖c‖ = ‖A‖` and `‖A + c • 1‖ = 2 * ‖A‖`. -/
theorem exists_mem_closure_numericalRange_norm_add_smul_one_eq {A : H →L[ℂ] H}
    (hN : A.IsNormaloid) :
    ∃ c ∈ closure A.numericalRange, ‖c‖ = ‖A‖ ∧ ‖A + c • (1 : H →L[ℂ] H)‖ = 2 * ‖A‖ := by
  have hw : A.numericalRadius = ‖A‖ := (isNormaloid_iff_numericalRadius_eq_norm A).mp hN
  obtain ⟨c, hc, hcnorm, hadd⟩ := NormedSpace.exists_mem_sSup_norm_add_eq_of_isCompact
    A.isCompact_closure_numericalRange A.numericalRange_nonempty.closure
  rw [A.sSup_norm_closure_numericalRange, hw] at hcnorm hadd
  have hlow : 2 * ‖A‖ ≤ ‖A + c • (1 : H →L[ℂ] H)‖ := by
    calc 2 * ‖A‖ = ‖A‖ + ‖c‖ := by rw [hcnorm, two_mul]
      _ = sSup (norm '' ((· + c) '' closure A.numericalRange)) := hadd.symm
      _ = (A + c • (1 : H →L[ℂ] H)).numericalRadius := by
          rw [← A.closure_numericalRange_add_smul_one c, sSup_norm_closure_numericalRange]
      _ ≤ ‖A + c • (1 : H →L[ℂ] H)‖ := numericalRadius_le_opNorm _
  have hup : ‖A + c • (1 : H →L[ℂ] H)‖ ≤ 2 * ‖A‖ := by
    calc ‖A + c • (1 : H →L[ℂ] H)‖
        ≤ ‖A‖ + ‖c • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
      _ = ‖A‖ + ‖c‖ := by rw [norm_smul, norm_one, mul_one]
      _ = 2 * ‖A‖ := by rw [hcnorm, two_mul]
  exact ⟨c, hc, hcnorm, le_antisymm hup hlow⟩

/-- **Baghdad–Kaadoud scalar-shift characterization**: on a nontrivial complex Hilbert space,
`A` is normaloid iff there exists `c ≠ 0` with `‖A + c • 1‖ = ‖A‖ + ‖c‖`. -/
theorem isNormaloid_iff_exists_norm_add_smul_one_eq (A : H →L[ℂ] H) :
    A.IsNormaloid ↔ ∃ c : ℂ, c ≠ 0 ∧ ‖A + c • (1 : H →L[ℂ] H)‖ = ‖A‖ + ‖c‖ := by
  constructor
  · intro hN
    by_cases hA : A = 0
    · subst hA
      refine ⟨1, one_ne_zero, ?_⟩
      simp
    · obtain ⟨c, -, hcnorm, heq⟩ := exists_mem_closure_numericalRange_norm_add_smul_one_eq hN
      have hc0 : c ≠ 0 := norm_ne_zero_iff.mp (hcnorm.symm ▸ norm_ne_zero_iff.mpr hA)
      exact ⟨c, hc0, by rw [heq, hcnorm, two_mul]⟩
  · rintro ⟨c, hc0, heq⟩
    have hmem : ((‖c‖ * ‖A‖ : ℝ) : ℂ) ∈ closure (star c • A).numericalRange :=
      (norm_add_smul_one_eq_iff A c).mp heq
    rw [closure_numericalRange_smul] at hmem
    obtain ⟨z, hz, hzc⟩ := hmem
    have hnorm : ‖c‖ * ‖z‖ = ‖c‖ * ‖A‖ := by
      have hn := congrArg norm hzc
      rw [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg c) (norm_nonneg A))] at hn
      exact hn
    have hz_eq : ‖z‖ = ‖A‖ := mul_left_cancel₀ (norm_ne_zero_iff.mpr hc0) hnorm
    have hw_eq : A.numericalRadius = ‖A‖ := le_antisymm A.numericalRadius_le_opNorm
      (hz_eq.symm.trans_le (norm_le_numericalRadius_of_mem_closure hz))
    exact (isNormaloid_iff_numericalRadius_eq_norm A).mpr hw_eq

end NontrivialNormaloid

/-- On a nontrivial complex Hilbert space, if `A` is not normaloid, then the supremum of
`‖A + c • 1‖` over `c ∈ closure A.numericalRange` is strictly less than `‖A‖ + A.numericalRadius`.
-/
theorem sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid [Nontrivial H]
    {A : H →L[ℂ] H} (hnot : ¬ A.IsNormaloid) :
    sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) <
      ‖A‖ + A.numericalRadius := by
  refine lt_of_le_of_ne (sSup_norm_add_smul_one_le_add_numericalRadius A) fun heq ↦ hnot ?_
  have hcont : Continuous (fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  obtain ⟨μ, hμ, hmax⟩ := A.isCompact_closure_numericalRange.exists_isMaxOn
    A.numericalRange_nonempty.closure hcont.continuousOn
  have hsup_eq : ‖A + μ • (1 : H →L[ℂ] H)‖ = ‖A‖ + A.numericalRadius := by
    rw [← heq]
    exact le_antisymm (le_csSup (bddAbove_norm_add_smul_one A) ⟨μ, hμ, rfl⟩)
      (csSup_le (A.numericalRange_nonempty.closure.image _)
        (by rintro _ ⟨c, hc, rfl⟩; exact hmax hc))
  have hμ_le : ‖μ‖ ≤ A.numericalRadius := norm_le_numericalRadius_of_mem_closure hμ
  have hadd_le : ‖A + μ • (1 : H →L[ℂ] H)‖ ≤ ‖A‖ + ‖μ‖ := by
    calc ‖A + μ • (1 : H →L[ℂ] H)‖ ≤ ‖A‖ + ‖μ • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
      _ = ‖A‖ + ‖μ‖ := by rw [norm_smul, norm_one, mul_one]
  have hμ_norm : ‖μ‖ = A.numericalRadius := le_antisymm hμ_le (by linarith)
  have hA_ne : A ≠ 0 := by
    intro h0
    subst h0
    exact hnot (fun k hk ↦ by rw [zero_pow (by omega), norm_zero, zero_pow (by omega)])
  have hw_ne : A.numericalRadius ≠ 0 := mt A.numericalRadius_eq_zero_iff.mp hA_ne
  have hμ_ne : μ ≠ 0 := norm_ne_zero_iff.mp (hμ_norm.symm ▸ hw_ne)
  exact (isNormaloid_iff_exists_norm_add_smul_one_eq A).mpr
    ⟨μ, hμ_ne, by rw [hsup_eq, hμ_norm]⟩

/-- **Baghdad–Kaadoud numerical-range supremum characterization**: on any complex Hilbert space,
`A` is normaloid iff `sSup {‖A + c • 1‖ | c ∈ closure A.numericalRange} = 2 * ‖A‖`. -/
theorem isNormaloid_iff_sSup_norm_add_smul_one_eq (A : H →L[ℂ] H) :
    A.IsNormaloid ↔
      sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) =
        2 * ‖A‖ := by
  by_cases hsub : Subsingleton H
  · rw [show A = 0 from Subsingleton.elim _ _]
    have hnorm : (0 : H →L[ℂ] H).IsNormaloid := fun k hk ↦ by
      rw [zero_pow (by omega), norm_zero, zero_pow (by omega)]
    simpa [numericalRange_eq_empty_of_subsingleton] using iff_true_intro hnorm
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    constructor
    · intro hN
      obtain ⟨c, hc, -, heq⟩ := exists_mem_closure_numericalRange_norm_add_smul_one_eq hN
      refine le_antisymm ?_ (heq ▸ le_csSup (bddAbove_norm_add_smul_one A) ⟨c, hc, rfl⟩)
      exact (sSup_norm_add_smul_one_le_add_numericalRadius A).trans
        (by linarith [A.numericalRadius_le_opNorm])
    · intro heq
      by_contra hnot
      have hlt := sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid hnot
      linarith [A.numericalRadius_le_opNorm]

/-- **Baghdad–Kaadoud closed-disk supremum characterization**: on any complex Hilbert space, `A`
is normaloid iff `sSup {‖A + c • 1‖ | c ∈ Metric.closedBall 0 ‖A‖} = 2 * ‖A‖`. -/
theorem isNormaloid_iff_sSup_closedBall_norm_add_smul_one_eq (A : H →L[ℂ] H) :
    A.IsNormaloid ↔
      sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' Metric.closedBall (0 : ℂ) ‖A‖) =
        2 * ‖A‖ := by
  by_cases hsub : Subsingleton H
  · rw [show A = 0 from Subsingleton.elim _ _]
    have hnorm : (0 : H →L[ℂ] H).IsNormaloid := fun k hk ↦ by
      rw [zero_pow (by omega), norm_zero, zero_pow (by omega)]
    have hsup :
        sSup ((fun c : ℂ ↦ ‖(0 : H →L[ℂ] H) + c • (1 : H →L[ℂ] H)‖) ''
            Metric.closedBall (0 : ℂ) ‖(0 : H →L[ℂ] H)‖) =
          2 * ‖(0 : H →L[ℂ] H)‖ := by
      simp [show (1 : H →L[ℂ] H) = 0 from Subsingleton.elim _ _]
    exact iff_of_true hnorm hsup
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    constructor
    · intro hN
      obtain ⟨c, -, hcnorm, heq⟩ := exists_mem_closure_numericalRange_norm_add_smul_one_eq hN
      have hmem : c ∈ Metric.closedBall (0 : ℂ) ‖A‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hcnorm.le
      refine le_antisymm
        (Real.sSup_le (by rintro _ ⟨w, hw, rfl⟩; exact norm_add_smul_one_le_two_mul hw)
          (mul_nonneg zero_le_two (norm_nonneg A)))
        (heq ▸ le_csSup (bddAbove_closedBall_norm_add_smul_one A) ⟨c, hmem, rfl⟩)
    · intro heq
      by_cases hA : A = 0
      · subst hA
        exact fun k hk ↦ by rw [zero_pow (by omega), norm_zero, zero_pow (by omega)]
      · have hne : (Metric.closedBall (0 : ℂ) ‖A‖).Nonempty :=
          ⟨0, Metric.mem_closedBall_self (norm_nonneg A)⟩
        have hcont : Continuous (fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) :=
          (continuous_const.add (continuous_id.smul continuous_const)).norm
        obtain ⟨c₀, hc₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) ‖A‖).exists_isMaxOn hne
          hcont.continuousOn
        have hsup_eq : ‖A + c₀ • (1 : H →L[ℂ] H)‖ = 2 * ‖A‖ := by
          rw [← heq]
          exact le_antisymm
            (le_csSup (bddAbove_closedBall_norm_add_smul_one A) ⟨c₀, hc₀, rfl⟩)
            (csSup_le (hne.image _) (by rintro _ ⟨c, hc, rfl⟩; exact hmax hc))
        have hc₀_le : ‖c₀‖ ≤ ‖A‖ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hc₀
        have hadd_le : ‖A + c₀ • (1 : H →L[ℂ] H)‖ ≤ ‖A‖ + ‖c₀‖ := by
          calc ‖A + c₀ • (1 : H →L[ℂ] H)‖
              ≤ ‖A‖ + ‖c₀ • (1 : H →L[ℂ] H)‖ := norm_add_le _ _
            _ = ‖A‖ + ‖c₀‖ := by rw [norm_smul, norm_one, mul_one]
        have hc₀_norm : ‖c₀‖ = ‖A‖ := le_antisymm hc₀_le (by linarith)
        have hc₀_ne : c₀ ≠ 0 :=
          norm_ne_zero_iff.mp (hc₀_norm.symm ▸ norm_ne_zero_iff.mpr hA)
        exact (isNormaloid_iff_exists_norm_add_smul_one_eq A).mpr
          ⟨c₀, hc₀_ne, by rw [hsup_eq, hc₀_norm, two_mul]⟩

/-- For every normaloid operator `A : H →L[ℂ] H` on a complex Hilbert space, the closed-disk
supremum of `‖A + c • 1‖` coincides with the supremum over `closure A.numericalRange` and equals
`2 * ‖A‖`. -/
theorem sSup_closedBall_norm_add_smul_one_eq_closure_numericalRange_of_isNormaloid
    {A : H →L[ℂ] H} (hN : A.IsNormaloid) :
    sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' Metric.closedBall (0 : ℂ) ‖A‖) =
        sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) ∧
      sSup ((fun c : ℂ ↦ ‖A + c • (1 : H →L[ℂ] H)‖) '' closure A.numericalRange) = 2 * ‖A‖ := by
  have h1 := (isNormaloid_iff_sSup_closedBall_norm_add_smul_one_eq A).mp hN
  have h2 := (isNormaloid_iff_sSup_norm_add_smul_one_eq A).mp hN
  exact ⟨h1.trans h2.symm, h2⟩

end NormaloidChar

end ContinuousLinearMap

/-! ### Diagonal Operators on `ℓ²` -/

namespace lp

section HilbertDiagonal

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- The Hilbert-space adjoint of `lp.diagonalCLM (p := 2) d` is `lp.diagonalCLM (p := 2) (star d)`.
-/
@[simp]
theorem adjoint_diagonalCLM (d : ℓ^∞(ι, 𝕜)) :
    (diagonalCLM (p := 2) d).adjoint = diagonalCLM (p := 2) (star d) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff
    (diagonalCLM (p := 2) (star d)) (diagonalCLM (p := 2) d)).mpr fun x y ↦ ?_).symm
  simp only [lp.inner_eq_tsum, diagonalCLM_apply, lp.star_apply]
  refine tsum_congr fun i ↦ ?_
  rw [← smul_eq_mul, ← smul_eq_mul, inner_smul_left, inner_smul_right,
    ← RCLike.star_def, star_star]

/-- Every bounded diagonal operator on `ℓ²(ι, 𝕜)` is normal (`IsStarNormal`). -/
theorem isStarNormal_diagonalCLM (d : ℓ^∞(ι, 𝕜)) : IsStarNormal (diagonalCLM (p := 2) d) :=
  ⟨by
    rw [Commute, SemiconjBy, ContinuousLinearMap.star_eq_adjoint, adjoint_diagonalCLM]
    ext x i
    simp [mul_left_comm]⟩

/-- The numerical radius of `lp.diagonalCLM (p := 2) d` on `ℓ²(ι, 𝕜)` equals `‖d‖`. -/
@[simp]
theorem numericalRadius_diagonalCLM (d : ℓ^∞(ι, 𝕜)) :
    (diagonalCLM (p := 2) d).numericalRadius = ‖d‖ := by
  classical
  refine le_antisymm
    ((diagonalCLM (p := 2) d).numericalRadius_le_opNorm.trans_eq (norm_diagonalCLM d)) ?_
  refine lp.norm_le_of_forall_le (diagonalCLM (p := 2) d).numericalRadius_nonneg fun i ↦ ?_
  let e : ℓ^2(ι, 𝕜) := lp.single 2 i (1 : 𝕜)
  have he : ‖e‖ = 1 := by simp [e, lp.norm_single]
  have hinner : ⟪e, diagonalCLM (p := 2) d e⟫_𝕜 = d i := by
    simp [e, lp.inner_single_left]
  have hle := (diagonalCLM (p := 2) d).norm_inner_apply_self_le_numericalRadius e
  rwa [he, one_pow, mul_one, hinner] at hle

end HilbertDiagonal

/-- Every bounded complex diagonal operator `lp.diagonalCLM (p := 2) d` is normaloid. -/
theorem isNormaloid_diagonalCLM {ι : Type*} (d : ℓ^∞(ι, ℂ)) :
    (diagonalCLM (p := 2) d).IsNormaloid :=
  (ContinuousLinearMap.isNormaloid_iff_numericalRadius_eq_norm _).mpr
    ((numericalRadius_diagonalCLM d).trans (norm_diagonalCLM d).symm)

section ShiftDiagonal

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Shifting `lp.diagonalCLM d` by `c • 1` equals `lp.diagonalCLM (d + c • 1)`. -/
theorem diagonalCLM_add_smul_one (d : ℓ^∞(ι, 𝕜)) (c : 𝕜) :
    diagonalCLM (p := p) d + c • (1 : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜)) =
      diagonalCLM (p := p) (d + c • (1 : ℓ^∞(ι, 𝕜))) := by
  rw [diagonalCLM_add, diagonalCLM_smul, diagonalCLM_one, ContinuousLinearMap.one_def]

/-- The operator norm of `lp.diagonalCLM d + c • 1` equals `‖d + c • 1‖` in `ℓ^∞`. -/
theorem norm_diagonalCLM_add_smul_one (d : ℓ^∞(ι, 𝕜)) (c : 𝕜) :
    ‖diagonalCLM (p := p) d + c • (1 : ℓ^p(ι, 𝕜) →L[𝕜] ℓ^p(ι, 𝕜))‖ =
      ‖d + c • (1 : ℓ^∞(ι, 𝕜))‖ := by
  rw [diagonalCLM_add_smul_one, norm_diagonalCLM]

end ShiftDiagonal

end lp

/-! ### Concrete Finite- and Infinite-Dimensional Witnesses -/

namespace ContinuousLinearMap

/-- The `2 × 2` nilpotent Jordan shift is non-normaloid and has `sSup {‖J + c • 1‖ | c ∈
closure W(J)} < ‖J‖ + w(J)`. -/
theorem jordanShiftFinTwo_sSup_norm_add_smul_one_lt :
    ¬ jordanShiftFinTwo.IsNormaloid ∧
      sSup ((fun c : ℂ ↦
          ‖jordanShiftFinTwo +
              c • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))‖) ''
          closure jordanShiftFinTwo.numericalRange) <
        ‖jordanShiftFinTwo‖ + jordanShiftFinTwo.numericalRadius := by
  have hnot : ¬ jordanShiftFinTwo.IsNormaloid := fun hN ↦
    numericalRadius_jordanShiftFinTwo_lt_norm.ne
      ((isNormaloid_iff_numericalRadius_eq_norm jordanShiftFinTwo).mp hN)
  exact ⟨hnot, sSup_norm_add_smul_one_lt_add_numericalRadius_of_not_isNormaloid hnot⟩

end ContinuousLinearMap

namespace lp

private lemma norm_skewUnattainedEntry (n : ℕ) :
    ‖Complex.I * ((n : ℂ) / ((n : ℂ) + 1))‖ = (n : ℝ) / ((n : ℝ) + 1) := by
  rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_natCast,
    ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]

private lemma tendsto_nat_div_add_one :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [sub_zero] at h
  refine h.congr fun n ↦ ?_
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Non-constant bounded complex sequence `n ↦ I * (n / (n + 1))` in `ℓ^∞(ℕ, ℂ)`, whose entry
norms strictly approach `1` without attaining it. -/
noncomputable def skewUnattainedSeq : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n : ℕ ↦ Complex.I * ((n : ℂ) / ((n : ℂ) + 1)),
    memℓp_infty ⟨1, by
      rintro _ ⟨n, rfl⟩
      dsimp
      rw [norm_skewUnattainedEntry]
      exact (div_le_one (by positivity)).mpr (by linarith)⟩⟩

/-- Definitional coercion lemma for `lp.skewUnattainedSeq`. -/
theorem skewUnattainedSeq_def :
    (skewUnattainedSeq : ℕ → ℂ) =
      fun n : ℕ ↦ Complex.I * ((n : ℂ) / ((n : ℂ) + 1)) := rfl

/-- Coordinatewise evaluation of `lp.skewUnattainedSeq`. -/
@[simp, grind =]
theorem skewUnattainedSeq_apply (n : ℕ) :
    skewUnattainedSeq n = Complex.I * ((n : ℂ) / ((n : ℂ) + 1)) := rfl

/-- Every coordinate of `lp.skewUnattainedSeq` has norm strictly less than `1`. -/
theorem norm_skewUnattainedSeq_lt_one (n : ℕ) : ‖skewUnattainedSeq n‖ < 1 := by
  rw [skewUnattainedSeq_apply, norm_skewUnattainedEntry, div_lt_one (by positivity)]
  linarith

/-- The `ℓ^∞` norm of `lp.skewUnattainedSeq` equals `1`. -/
theorem norm_skewUnattainedSeq : ‖skewUnattainedSeq‖ = 1 := by
  refine le_antisymm
    (lp.norm_le_of_forall_le zero_le_one fun n ↦ (norm_skewUnattainedSeq_lt_one n).le) ?_
  exact le_of_tendsto tendsto_nat_div_add_one (Eventually.of_forall fun n ↦ by
    have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero skewUnattainedSeq n
    rwa [skewUnattainedSeq_apply, norm_skewUnattainedEntry] at hle)

/-- The diagonal operator `D := lp.diagonalCLM (p := 2) lp.skewUnattainedSeq` on `ℓ^2(ℕ, ℂ)` is
skew-adjoint (hence normaloid and not self-adjoint) with `‖D‖ = 1` and `D.numericalRadius = 1`,
exhibits strict inclusion `Complex.I ∈ closure D.numericalRange \ D.numericalRange`, and attains
boundary norm additivity `‖D + Complex.I • 1‖ = ‖D‖ + ‖Complex.I‖` at
`Complex.I ∉ D.numericalRange`. -/
theorem skewUnattained_witness :
    (diagonalCLM (p := 2) skewUnattainedSeq).adjoint =
        -diagonalCLM (p := 2) skewUnattainedSeq ∧
      (diagonalCLM (p := 2) skewUnattainedSeq).adjoint ≠
        diagonalCLM (p := 2) skewUnattainedSeq ∧
      (diagonalCLM (p := 2) skewUnattainedSeq).IsNormaloid ∧
      ‖diagonalCLM (p := 2) skewUnattainedSeq‖ = 1 ∧
      (diagonalCLM (p := 2) skewUnattainedSeq).numericalRadius = 1 ∧
      Complex.I ∉ (diagonalCLM (p := 2) skewUnattainedSeq).numericalRange ∧
      Complex.I ∈ closure (diagonalCLM (p := 2) skewUnattainedSeq).numericalRange ∧
      ‖diagonalCLM (p := 2) skewUnattainedSeq +
          Complex.I • (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))‖ =
        ‖diagonalCLM (p := 2) skewUnattainedSeq‖ + ‖Complex.I‖ := by
  let D : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) := diagonalCLM (p := 2) skewUnattainedSeq
  have hadj : D.adjoint = -D := by
    rw [show D = diagonalCLM (p := 2) skewUnattainedSeq from rfl, adjoint_diagonalCLM]
    ext x n
    simp only [diagonalCLM_apply, lp.star_apply, skewUnattainedSeq_apply, neg_apply]
    simp
  have hadj_ne : D.adjoint ≠ D := by
    intro h
    have h1 := congrArg (fun T : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) ↦
      (T (lp.single 2 1 (1 : ℂ))) 1) h
    rw [hadj] at h1
    simp only [D, neg_apply,
      diagonalCLM_apply, skewUnattainedSeq_apply, lp.single_apply, Nat.cast_one] at h1
    have him := congrArg Complex.im h1
    norm_num at him
  have hnorm : ‖D‖ = 1 :=
    (norm_diagonalCLM skewUnattainedSeq).trans norm_skewUnattainedSeq
  have hw : D.numericalRadius = 1 :=
    (numericalRadius_diagonalCLM skewUnattainedSeq).trans norm_skewUnattainedSeq
  have hnot_mem : Complex.I ∉ D.numericalRange := by
    intro hmem
    obtain ⟨x, hx, hinner⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hmem
    have hsum_sq : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      have hmem2 := (lp.memℓp x).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      simpa using hmem2
    have htsum_sq : (∑' n : ℕ, ‖x n‖ ^ 2) = 1 := by
      have h2 : ‖x‖ ^ (2 : ℝ≥0∞).toReal = ∑' n : ℕ, ‖x n‖ ^ (2 : ℝ≥0∞).toReal :=
        lp.norm_rpow_eq_tsum (by simp) x
      rw [hx] at h2
      simpa using h2.symm
    have him_entry : ∀ n : ℕ,
        (⟪x n, D x n⟫_ℂ).im = ((n : ℝ) / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := fun n ↦ by
      have hDx : ⟪x n, D x n⟫_ℂ =
          Complex.I * (((((n : ℝ) / ((n : ℝ) + 1) * ‖x n‖ ^ 2 : ℝ)) : ℂ)) := by
        simp only [D, diagonalCLM_apply, skewUnattainedSeq_apply]
        rw [← smul_eq_mul, inner_smul_right, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        push_cast
        ring
      rw [hDx, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hsum_Dx : Summable (fun n : ℕ ↦ ⟪x n, D x n⟫_ℂ) := lp.summable_inner x (D x)
    have hsum_im : Summable (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) :=
      hsum_sq.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by
        have hle : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        exact mul_le_of_le_one_left (sq_nonneg _) hle
    have htsum_im : (∑' n : ℕ, ((n : ℝ) / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) = 1 := by
      have him : (⟪x, D x⟫_ℂ).im = 1 := by rw [hinner, Complex.I_im]
      rw [lp.inner_eq_tsum, ← Complex.imCLM_apply, Complex.imCLM.map_tsum hsum_Dx] at him
      simpa only [Complex.imCLM_apply, him_entry] using him
    have hdiff_eq : ∀ n : ℕ,
        (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 =
          ‖x n‖ ^ 2 - ((n : ℝ) / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 := fun n ↦ by
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have hsum_diff : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) :=
      (hsum_sq.sub hsum_im).congr fun n ↦ (hdiff_eq n).symm
    have htsum_diff : (∑' n : ℕ, (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2) = 0 := by
      rw [tsum_congr hdiff_eq, hsum_sq.tsum_sub hsum_im, htsum_sq, htsum_im, sub_self]
    have hzero : ∀ n : ℕ, (1 / ((n : ℝ) + 1)) * ‖x n‖ ^ 2 = 0 := fun n ↦
      le_antisymm
        ((hsum_diff.le_tsum n fun j _ ↦ by positivity).trans_eq htsum_diff)
        (by positivity)
    have hx0 : x = 0 := by
      ext n
      rcases mul_eq_zero.mp (hzero n) with h1 | h2
      · exact absurd h1 (by positivity)
      · exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero h2)
    rw [hx0, norm_zero] at hx
    exact zero_ne_one hx
  have hmem_closure : Complex.I ∈ closure D.numericalRange := by
    have hlim : Tendsto (fun n : ℕ ↦ skewUnattainedSeq n) atTop (𝓝 Complex.I) := by
      have h1 : Tendsto (fun n : ℕ ↦ Complex.I * (((n : ℝ) / ((n : ℝ) + 1) : ℝ) : ℂ))
          atTop (𝓝 (Complex.I * ((1 : ℝ) : ℂ))) :=
        tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto 1).comp tendsto_nat_div_add_one)
      simpa [skewUnattainedSeq_apply] using h1
    refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have he : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)‖ = 1 := by simp [lp.norm_single]
    have hval : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ),
        D (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))⟫_ℂ = skewUnattainedSeq n := by
      simp [D, lp.inner_single_left]
    rw [← hval]
    exact D.inner_apply_self_mem_numericalRange he
  have hadd_eq :
      ‖D + Complex.I • (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))‖ = ‖D‖ + ‖Complex.I‖ := by
    rw [show D = diagonalCLM (p := 2) skewUnattainedSeq from rfl,
      norm_diagonalCLM_add_smul_one, hnorm, Complex.norm_I]
    norm_num
    refine le_antisymm ?_ ?_
    · calc ‖skewUnattainedSeq + Complex.I • (1 : ℓ^∞(ℕ, ℂ))‖
          ≤ ‖skewUnattainedSeq‖ + ‖Complex.I • (1 : ℓ^∞(ℕ, ℂ))‖ := norm_add_le _ _
        _ = 2 := by rw [norm_skewUnattainedSeq, norm_smul, norm_one, Complex.norm_I]; norm_num
    · have hval : ∀ n : ℕ, ‖(skewUnattainedSeq + Complex.I • (1 : ℓ^∞(ℕ, ℂ))) n‖ =
          (n : ℝ) / ((n : ℝ) + 1) + 1 := fun n ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          FunLike.coe_one, Pi.one_apply, mul_one, skewUnattainedSeq_apply]
        rw [show Complex.I * ((n : ℂ) / ((n : ℂ) + 1)) + Complex.I =
            Complex.I * (((((n : ℝ) / ((n : ℝ) + 1) + 1 : ℝ)) : ℂ)) by push_cast; ring,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      have hlim : Tendsto (fun n : ℕ ↦
          ‖(skewUnattainedSeq + Complex.I • (1 : ℓ^∞(ℕ, ℂ))) n‖) atTop (𝓝 2) := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num]
        exact (tendsto_nat_div_add_one.add_const (1 : ℝ)).congr fun n ↦ (hval n).symm
      exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
        lp.norm_apply_le_norm ENNReal.top_ne_zero _ n)
  exact ⟨hadj, hadj_ne, isNormaloid_diagonalCLM skewUnattainedSeq, hnorm, hw,
    hnot_mem, hmem_closure, hadd_eq⟩

end lp

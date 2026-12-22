module

public import PaperLib.Analysis.Approximation.KolmogorovWidth

/-!
# Extended-Real Approximation Widths (`ℝ≥0∞`)

This module develops extended-real (`ℝ≥0∞`) worst-case subspace approximation errors
`Metric.worstApproxErrorE`, extended Kolmogorov $n$-widths `Metric.kolmogorovWidthE`,
extended linear approximation widths `Metric.linearApproxWidthE`, and extended nonlinear
approximation widths `Metric.nonlinApproxWidthE` on subsets of seminormed spaces, without
requiring boundedness or nonemptiness hypotheses.

## Main declarations

* `Metric.worstApproxErrorE`, `Metric.worstApproxErrorE_def`,
  `Metric.worstApproxErrorE_empty`, `Metric.worstApproxErrorE_bot`,
  `Metric.worstApproxErrorE_top`, `Metric.worstApproxErrorE_eq_zero_of_subset`,
  `Metric.worstApproxErrorE_mono_set`, `Metric.worstApproxErrorE_anti_subspace`,
  `Metric.infEdist_le_worstApproxErrorE`, `Metric.worstApproxErrorE_le`,
  `Metric.worstApproxErrorE_le_iff`, `Metric.worstApproxErrorE_closure`,
  `Metric.worstApproxErrorE_smul`, `Metric.worstApproxErrorE_image_clm_le`,
  `Metric.worstApproxErrorE_eq_ofReal_worstApproxError`: extended worst-case subspace
  approximation error calculus.
* `Metric.infEdist_eq_edist_starProjection`,
  `Metric.worstApproxErrorE_eq_iSup_enorm_sub_starProjection`: Hilbert-space orthogonal-projection
  extended distance identities.
* `Metric.kolmogorovWidthE`, `Metric.kolmogorovWidthE_def`,
  `Metric.kolmogorovWidthE_le_worstApproxErrorE`,
  `Metric.kolmogorovWidthE_le_of_forall_infEdist_le`,
  `Metric.kolmogorovWidthE_eq_zero_of_subset_subspace`, `Metric.le_kolmogorovWidthE_iff`,
  `Metric.kolmogorovWidthE_empty`, `Metric.kolmogorovWidthE_antitone`,
  `Metric.kolmogorovWidthE_mono_set`, `Metric.kolmogorovWidthE_closure`,
  `Metric.kolmogorovWidthE_zero`, `Metric.kolmogorovWidthE_eq_zero_of_finrank_le`,
  `Metric.kolmogorovWidthE_smul`, `Metric.kolmogorovWidthE_image_clm_le`,
  `Metric.kolmogorovWidthE_eq_ofReal_kolmogorovWidth`,
  `Metric.kolmogorovWidthE_image_closedBall_eq_kolmogorovNumber`: extended Kolmogorov $n$-width
  calculus and bridges to `Metric.kolmogorovWidth` and `ContinuousLinearMap.kolmogorovNumber`.
* `Metric.linearApproxWidthE`, `Metric.linearApproxWidthE_def`, `Metric.linearApproxWidthE_empty`,
  `Metric.nonlinApproxWidthE`, `Metric.nonlinApproxWidthE_def`, `Metric.nonlinApproxWidthE_empty`,
  `Metric.kolmogorovWidthE_le_nonlinApproxWidthE`,
  `Metric.kolmogorovWidthE_le_linearApproxWidthE`,
  `Metric.nonlinApproxWidthE_le_linearApproxWidthE`,
  `Metric.nonlinApproxWidthE_eq_kolmogorovWidthE`,
  `Metric.linearApproxWidthE_eq_kolmogorovWidthE`: extended linear and nonlinear approximation
  widths and their coincidences with `Metric.kolmogorovWidthE`.
* `Metric.kolmogorovWidthE_euclideanTwo_closedBall_zero`,
  `Metric.kolmogorovWidthE_euclideanTwo_closedBall_one`,
  `Metric.kolmogorovWidthE_euclideanTwo_closedBall_two`,
  `Metric.linearApproxWidthE_euclideanTwo_closedBall_one`,
  `Metric.nonlinApproxWidthE_euclideanTwo_closedBall_one`,
  `Metric.worstApproxErrorE_univ_real_bot`,
  `Metric.kolmogorovWidthE_univ_real_zero`, `Metric.kolmogorovWidthE_univ_real_one`:
  bounded positive witnesses on `EuclideanSpace ℝ (Fin 2)` and unbounded `⊤` witnesses on `ℝ`.

## Formalization Notes

None.

## References

* Matthieu Dolbeault, David Krieg, Mario Ullrich, *A sharp upper bound for sampling numbers in
  $L_{2}$*, arXiv:2204.12621 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal ENNReal InnerProductSpace NNReal Pointwise

namespace Metric

/-! ### Extended Worst-Case Subspace Approximation Error -/

section WorstApproxErrorESemiring

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Extended worst-case approximation error of a subset `S : Set E` by a submodule
`V : Submodule 𝕜 E`, defined in `ℝ≥0∞` as `⨆ x ∈ S, Metric.infEDist x (V : Set E)`. -/
noncomputable def worstApproxErrorE (S : Set E) (V : Submodule 𝕜 E) : ℝ≥0∞ :=
  ⨆ x ∈ S, Metric.infEDist x (V : Set E)

/-- Definitional formula for `Metric.worstApproxErrorE`. -/
theorem worstApproxErrorE_def (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxErrorE S V = ⨆ x ∈ S, Metric.infEDist x (V : Set E) :=
  rfl

@[simp, grind =]
theorem worstApproxErrorE_empty (V : Submodule 𝕜 E) :
    worstApproxErrorE (∅ : Set E) V = 0 := by
  simp [worstApproxErrorE_def]

@[simp, grind =]
theorem worstApproxErrorE_bot (S : Set E) :
    worstApproxErrorE S (⊥ : Submodule 𝕜 E) = ⨆ x ∈ S, ‖x‖ₑ := by
  simp [worstApproxErrorE_def, Metric.infEDist_singleton, eDist_eq_eNorm_sub]

/-- If `S ⊆ V`, then the extended worst-case approximation error of `S` by `V` vanishes. -/
theorem worstApproxErrorE_eq_zero_of_subset {S : Set E} {V : Submodule 𝕜 E}
    (h : S ⊆ (V : Set E)) :
    worstApproxErrorE S V = 0 := by
  rw [worstApproxErrorE_def]
  exact iSup₂_eq_bot.mpr fun x hx ↦ Metric.infEDist_zero_of_mem (h hx)

@[simp, grind =]
theorem worstApproxErrorE_top (S : Set E) :
    worstApproxErrorE S (⊤ : Submodule 𝕜 E) = 0 :=
  worstApproxErrorE_eq_zero_of_subset fun _ _ ↦ trivial

/-- Extended worst-case approximation error is monotone in the approximated set `S`. -/
theorem worstApproxErrorE_mono_set {S₁ S₂ : Set E} {V : Submodule 𝕜 E} (hsub : S₁ ⊆ S₂) :
    worstApproxErrorE S₁ V ≤ worstApproxErrorE S₂ V :=
  iSup₂_mono' fun x hx ↦ ⟨x, hsub hx, le_rfl⟩

/-- Extended worst-case approximation error is antitone in the approximating subspace `V`. -/
theorem worstApproxErrorE_anti_subspace {S : Set E} {V₁ V₂ : Submodule 𝕜 E} (hV : V₁ ≤ V₂) :
    worstApproxErrorE S V₂ ≤ worstApproxErrorE S V₁ :=
  iSup₂_mono fun _ _ ↦ Metric.infEDist_anti hV

/-- Every element of `S` has extended distance to `V` at most `Metric.worstApproxErrorE S V`. -/
theorem infEdist_le_worstApproxErrorE {S : Set E} (V : Submodule 𝕜 E) {x : E} (hx : x ∈ S) :
    Metric.infEDist x (V : Set E) ≤ worstApproxErrorE S V :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- A uniform extended bound on point-to-subspace distances over `S` bounds
`Metric.worstApproxErrorE S V`. -/
theorem worstApproxErrorE_le {S : Set E} {V : Submodule 𝕜 E} {r : ℝ≥0∞}
    (h : ∀ x ∈ S, Metric.infEDist x (V : Set E) ≤ r) :
    worstApproxErrorE S V ≤ r :=
  iSup₂_le h

/-- Characterization of upper bounds on `Metric.worstApproxErrorE S V`. -/
theorem worstApproxErrorE_le_iff {S : Set E} {V : Submodule 𝕜 E} {r : ℝ≥0∞} :
    worstApproxErrorE S V ≤ r ↔ ∀ x ∈ S, Metric.infEDist x (V : Set E) ≤ r :=
  iSup₂_le_iff

/-- Replacing `S` by its closure does not change `Metric.worstApproxErrorE S V`. -/
@[simp]
theorem worstApproxErrorE_closure (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxErrorE (closure S) V = worstApproxErrorE S V := by
  refine le_antisymm ?_ (worstApproxErrorE_mono_set subset_closure)
  refine worstApproxErrorE_le fun x hx ↦ ?_
  have hclosed : IsClosed {y : E | Metric.infEDist y (V : Set E) ≤ worstApproxErrorE S V} :=
    isClosed_Iic.preimage Metric.continuous_infEDist
  have hsub : S ⊆ {y : E | Metric.infEDist y (V : Set E) ≤ worstApproxErrorE S V} :=
    fun y hy ↦ infEdist_le_worstApproxErrorE V hy
  exact hclosed.closure_subset_iff.mpr hsub hx

/-- On any bounded subset `S : Set E`, `Metric.worstApproxErrorE S V` equals
`ENNReal.ofReal (Metric.worstApproxError S V)`. -/
theorem worstApproxErrorE_eq_ofReal_worstApproxError {S : Set E} (hS : Bornology.IsBounded S)
    (V : Submodule 𝕜 E) :
    worstApproxErrorE S V = ENNReal.ofReal (worstApproxError S V) := by
  rcases S.eq_empty_or_nonempty with rfl | hSne
  · simp
  · have hbdd := bddAbove_image_infDist_of_isBounded hS V
    have hVne : (V : Set E).Nonempty := ⟨0, V.zero_mem⟩
    have hpt (x : E) : Metric.infEDist x (V : Set E) =
        ENNReal.ofReal (Metric.infDist x (V : Set E)) := by
      rw [Metric.infDist, ENNReal.ofReal_toReal (Metric.infEDist_ne_top hVne)]
    refine le_antisymm ?_ ?_
    · refine worstApproxErrorE_le fun x hx ↦ ?_
      rw [hpt x]
      exact ENNReal.ofReal_le_ofReal (infDist_le_worstApproxError hbdd hx)
    · obtain ⟨C, hC⟩ := hbdd
      have hfin : worstApproxErrorE S V ≤ ENNReal.ofReal C := by
        refine worstApproxErrorE_le fun x hx ↦ ?_
        rw [hpt x]
        exact ENNReal.ofReal_le_ofReal (hC ⟨x, hx, rfl⟩)
      have hne_top : worstApproxErrorE S V ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin
      have hle : worstApproxError S V ≤ (worstApproxErrorE S V).toReal := by
        refine worstApproxError_le ENNReal.toReal_nonneg fun x hx ↦ ?_
        have h1 : ENNReal.ofReal (Metric.infDist x (V : Set E)) ≤ worstApproxErrorE S V := by
          rw [← hpt x]
          exact infEdist_le_worstApproxErrorE V hx
        exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp h1
      calc
        ENNReal.ofReal (worstApproxError S V)
            ≤ ENNReal.ofReal (worstApproxErrorE S V).toReal := ENNReal.ofReal_le_ofReal hle
        _ = worstApproxErrorE S V := ENNReal.ofReal_toReal hne_top

end WorstApproxErrorESemiring

section WorstApproxErrorENormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma infEDist_smul_submodule_le (c : 𝕜) (x : E) (V : Submodule 𝕜 E) :
    Metric.infEDist (c • x) (V : Set E) ≤ ‖c‖ₑ * Metric.infEDist x (V : Set E) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infEDist_zero_of_mem V.zero_mem]
  · have hcnorm_pos : 0 < ‖c‖ₑ := eNorm_pos.mpr hc
    have hcnorm_top : ‖c‖ₑ ≠ ⊤ := eNorm_ne_top
    rw [mul_comm ‖c‖ₑ, ← ENNReal.div_le_iff hcnorm_pos.ne' hcnorm_top]
    refine Metric.le_infEDist.mpr fun v hv ↦ ?_
    rw [ENNReal.div_le_iff hcnorm_pos.ne' hcnorm_top, mul_comm _ ‖c‖ₑ]
    calc
      Metric.infEDist (c • x) (V : Set E)
          ≤ edist (c • x) (c • v) := Metric.infEDist_le_edist_of_mem (V.smul_mem c hv)
      _ = ‖c‖ₑ * edist x v := by
            rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub, ← smul_sub, eNorm_smul]

private lemma infEDist_smul_submodule (c : 𝕜) (x : E) (V : Submodule 𝕜 E) :
    Metric.infEDist (c • x) (V : Set E) = ‖c‖ₑ * Metric.infEDist x (V : Set E) := by
  by_cases hc : c = 0
  · simp [hc, Metric.infEDist_zero_of_mem V.zero_mem]
  · refine le_antisymm (infEDist_smul_submodule_le c x V) ?_
    have hinv := infEDist_smul_submodule_le c⁻¹ (c • x) V
    rw [inv_smul_smul₀ hc, eNorm_inv hc] at hinv
    calc
      ‖c‖ₑ * Metric.infEDist x (V : Set E)
          ≤ ‖c‖ₑ * (‖c‖ₑ⁻¹ * Metric.infEDist (c • x) (V : Set E)) :=
            mul_le_mul_right hinv ‖c‖ₑ
      _ = Metric.infEDist (c • x) (V : Set E) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (eNorm_pos.mpr hc).ne' eNorm_ne_top, one_mul]

/-- Scaling a set by `c : 𝕜` scales its extended worst-case approximation error by `‖c‖ₑ`. -/
theorem worstApproxErrorE_smul (c : 𝕜) (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxErrorE (c • S) V = ‖c‖ₑ * worstApproxErrorE S V := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • S) ⊆ (V : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    simp [worstApproxErrorE_eq_zero_of_subset hsub]
  · refine le_antisymm ?_ ?_
    · refine worstApproxErrorE_le ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [infEDist_smul_submodule]
      exact mul_le_mul_right (infEdist_le_worstApproxErrorE V hx) ‖c‖ₑ
    · have hle : worstApproxErrorE S V ≤ ‖c‖ₑ⁻¹ * worstApproxErrorE (c • S) V := by
        refine worstApproxErrorE_le fun x hx ↦ ?_
        have h1 : Metric.infEDist x (V : Set E) =
            ‖c‖ₑ⁻¹ * Metric.infEDist (c • x) (V : Set E) := by
          rw [infEDist_smul_submodule, ← mul_assoc,
            ENNReal.inv_mul_cancel (eNorm_pos.mpr hc).ne' eNorm_ne_top, one_mul]
        rw [h1]
        exact mul_le_mul_right (infEdist_le_worstApproxErrorE (S := c • S) V ⟨x, hx, rfl⟩)
          ‖c‖ₑ⁻¹
      calc
        ‖c‖ₑ * worstApproxErrorE S V
            ≤ ‖c‖ₑ * (‖c‖ₑ⁻¹ * worstApproxErrorE (c • S) V) := mul_le_mul_right hle ‖c‖ₑ
        _ = worstApproxErrorE (c • S) V := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel (eNorm_pos.mpr hc).ne' eNorm_ne_top,
                one_mul]

end WorstApproxErrorENormedField

section WorstApproxErrorECLM

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

private lemma enorm_clm_apply_le (T : E →L[𝕜] F) (y : E) : ‖T y‖ₑ ≤ ‖T‖ₑ * ‖y‖ₑ := by
  rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, eNorm_eq_nnNorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  exact T.le_opNNNorm y

private lemma infEDist_map_clm_le (T : E →L[𝕜] F) (x : E) (V : Submodule 𝕜 E) :
    Metric.infEDist (T x) (V.map T.toLinearMap : Set F) ≤
      ‖T‖ₑ * Metric.infEDist x (V : Set E) := by
  by_cases hT : ‖T‖ₑ = 0
  · calc
      Metric.infEDist (T x) (V.map T.toLinearMap : Set F)
          ≤ edist (T x) (T 0) :=
            Metric.infEDist_le_edist_of_mem ⟨0, V.zero_mem, rfl⟩
      _ = ‖T x‖ₑ := by rw [map_zero, eDist_eq_eNorm_sub, sub_zero]
      _ ≤ ‖T‖ₑ * ‖x‖ₑ := enorm_clm_apply_le T x
      _ = ‖T‖ₑ * Metric.infEDist x (V : Set E) := by simp [hT]
  · have hTpos : 0 < ‖T‖ₑ := pos_iff_ne_zero.mpr hT
    have hTtop : ‖T‖ₑ ≠ ⊤ := eNorm_ne_top
    rw [mul_comm ‖T‖ₑ, ← ENNReal.div_le_iff hTpos.ne' hTtop]
    refine Metric.le_infEDist.mpr fun v hv ↦ ?_
    rw [ENNReal.div_le_iff hTpos.ne' hTtop, mul_comm _ ‖T‖ₑ]
    calc
      Metric.infEDist (T x) (V.map T.toLinearMap : Set F)
          ≤ edist (T x) (T v) := Metric.infEDist_le_edist_of_mem ⟨v, hv, rfl⟩
      _ = ‖T (x - v)‖ₑ := by rw [eDist_eq_eNorm_sub, ← map_sub]
      _ ≤ ‖T‖ₑ * ‖x - v‖ₑ := enorm_clm_apply_le T (x - v)
      _ = ‖T‖ₑ * edist x v := by rw [eDist_eq_eNorm_sub]

/-- Pushing a set `S` and approximating subspace `V` forward along a continuous linear operator
`T : E →L[𝕜] F` scales the extended worst-case approximation error by at most `‖T‖ₑ`. -/
theorem worstApproxErrorE_image_clm_le (T : E →L[𝕜] F) (S : Set E) (V : Submodule 𝕜 E) :
    worstApproxErrorE (T '' S) (V.map T.toLinearMap) ≤ ‖T‖ₑ * worstApproxErrorE S V := by
  refine worstApproxErrorE_le ?_
  rintro _ ⟨x, hx, rfl⟩
  exact (infEDist_map_clm_le T x V).trans
    (mul_le_mul_right (infEdist_le_worstApproxErrorE V hx) ‖T‖ₑ)

end WorstApproxErrorECLM

section WorstApproxErrorEInnerProduct

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- In an inner product space, the extended distance from `x` to a subspace `V` with orthogonal
projection equals `edist x (V.starProjection x)`. -/
theorem infEdist_eq_edist_starProjection (V : Submodule 𝕜 E) [V.HasOrthogonalProjection]
    (x : E) :
    Metric.infEDist x (V : Set E) = edist x (V.starProjection x) :=
  (V.edist_starProjection_eq_infEDist x).symm

/-- Orthogonal-projection residual formula for `Metric.worstApproxErrorE` in an inner product
space. -/
theorem worstApproxErrorE_eq_iSup_enorm_sub_starProjection (S : Set E) (V : Submodule 𝕜 E)
    [V.HasOrthogonalProjection] :
    worstApproxErrorE S V = ⨆ x ∈ S, ‖x - V.starProjection x‖ₑ := by
  simp_rw [worstApproxErrorE_def, infEdist_eq_edist_starProjection, eDist_eq_eNorm_sub]

end WorstApproxErrorEInnerProduct

/-! ### Extended Kolmogorov, Linear, and Nonlinear $n$-Widths -/

section KolmogorovWidthESemiring

/-- The extended Kolmogorov $n$-width of a subset `S : Set E` over a scalar semiring `𝕜`: the
infimum in `ℝ≥0∞` of `Metric.worstApproxErrorE S V` over all `𝕜`-submodules `V ≤ E` of rank at
most `n`. -/
noncomputable def kolmogorovWidthE (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Submodule 𝕜 E) (_ : Module.rank 𝕜 V ≤ n), worstApproxErrorE S V

/-- Definitional formula for `Metric.kolmogorovWidthE`. -/
theorem kolmogorovWidthE_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 S n =
      ⨅ (V : Submodule 𝕜 E) (_ : Module.rank 𝕜 V ≤ n), worstApproxErrorE S V :=
  rfl

section ImplicitScalarE

variable {𝕜 E : Type*} [Semiring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]

/-- Every admissible subspace `V` of rank at most `n` gives an upper bound on
`Metric.kolmogorovWidthE 𝕜 S n`. -/
theorem kolmogorovWidthE_le_worstApproxErrorE {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) :
    kolmogorovWidthE 𝕜 S n ≤ worstApproxErrorE S V :=
  iInf₂_le V hV

/-- If a subspace `V` of rank at most `n` approximates every `x ∈ S` within an extended tolerance
`r`, then `Metric.kolmogorovWidthE 𝕜 S n ≤ r`. -/
theorem kolmogorovWidthE_le_of_forall_infEdist_le {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) {r : ℝ≥0∞}
    (h : ∀ x ∈ S, Metric.infEDist x (V : Set E) ≤ r) :
    kolmogorovWidthE 𝕜 S n ≤ r :=
  (kolmogorovWidthE_le_worstApproxErrorE hV).trans (worstApproxErrorE_le h)

/-- If `S` is contained in a subspace `V` of rank at most `n`, then `Metric.kolmogorovWidthE 𝕜 S n`
vanishes. -/
theorem kolmogorovWidthE_eq_zero_of_subset_subspace {S : Set E} {n : ℕ} {V : Submodule 𝕜 E}
    (hV : Module.rank 𝕜 V ≤ n) (hsub : S ⊆ (V : Set E)) :
    kolmogorovWidthE 𝕜 S n = 0 :=
  eq_bot_iff.mpr
    ((kolmogorovWidthE_le_worstApproxErrorE hV).trans_eq (worstApproxErrorE_eq_zero_of_subset hsub))

end ImplicitScalarE

/-- Lower-bound characterization of `Metric.kolmogorovWidthE 𝕜 S n`. -/
theorem le_kolmogorovWidthE_iff (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E} {n : ℕ} {r : ℝ≥0∞} :
    r ≤ kolmogorovWidthE 𝕜 S n ↔
      ∀ V : Submodule 𝕜 E, Module.rank 𝕜 V ≤ n → r ≤ worstApproxErrorE S V := by
  simp only [kolmogorovWidthE_def, le_iInf_iff]

@[simp, grind =]
theorem kolmogorovWidthE_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜] [Nontrivial 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    kolmogorovWidthE 𝕜 (∅ : Set E) n = 0 :=
  kolmogorovWidthE_eq_zero_of_subset_subspace (V := (⊥ : Submodule 𝕜 E)) (by simp) (by simp)

/-- Extended Kolmogorov $n$-width is antitone (nonincreasing) in `n`. -/
theorem kolmogorovWidthE_antitone (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) :
    Antitone (kolmogorovWidthE 𝕜 S) := by
  intro m n hmn
  refine (le_kolmogorovWidthE_iff 𝕜).mpr fun V hV ↦ ?_
  exact kolmogorovWidthE_le_worstApproxErrorE (hV.trans (by exact_mod_cast hmn))

/-- Extended Kolmogorov $n$-width is monotone under subset inclusion. -/
theorem kolmogorovWidthE_mono_set (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂) (n : ℕ) :
    kolmogorovWidthE 𝕜 S₁ n ≤ kolmogorovWidthE 𝕜 S₂ n :=
  (le_kolmogorovWidthE_iff 𝕜).mpr fun V hV ↦
    (kolmogorovWidthE_le_worstApproxErrorE (V := V) hV).trans (worstApproxErrorE_mono_set hsub)

/-- Replacing `S` by its closure does not change `Metric.kolmogorovWidthE 𝕜 S n`. -/
@[simp]
theorem kolmogorovWidthE_closure (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 (closure S) n = kolmogorovWidthE 𝕜 S n := by
  simp only [kolmogorovWidthE_def, worstApproxErrorE_closure]

/-- On any bounded subset `S`, `Metric.kolmogorovWidthE 𝕜 S n` equals
`ENNReal.ofReal (Metric.kolmogorovWidth 𝕜 S n)`. -/
theorem kolmogorovWidthE_eq_ofReal_kolmogorovWidth (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [Nontrivial 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] {S : Set E}
    (hS : Bornology.IsBounded S) (n : ℕ) :
    kolmogorovWidthE 𝕜 S n = ENNReal.ofReal (kolmogorovWidth 𝕜 S n) := by
  refine le_antisymm ?_ ?_
  · have hfin : kolmogorovWidthE 𝕜 S n ≤
        ENNReal.ofReal (worstApproxError S (⊥ : Submodule 𝕜 E)) := by
      rw [← worstApproxErrorE_eq_ofReal_worstApproxError hS (⊥ : Submodule 𝕜 E)]
      exact kolmogorovWidthE_le_worstApproxErrorE (V := (⊥ : Submodule 𝕜 E)) (by simp)
    have hne_top : kolmogorovWidthE 𝕜 S n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hfin
    have hle : (kolmogorovWidthE 𝕜 S n).toReal ≤ kolmogorovWidth 𝕜 S n := by
      refine (le_kolmogorovWidth_iff hS).mpr fun V hV ↦ ?_
      have h1 : kolmogorovWidthE 𝕜 S n ≤ ENNReal.ofReal (worstApproxError S V) := by
        rw [← worstApproxErrorE_eq_ofReal_worstApproxError hS V]
        exact kolmogorovWidthE_le_worstApproxErrorE hV
      exact (ENNReal.le_ofReal_iff_toReal_le hne_top (worstApproxError_nonneg S V)).mp h1
    calc
      kolmogorovWidthE 𝕜 S n
          = ENNReal.ofReal (kolmogorovWidthE 𝕜 S n).toReal := (ENNReal.ofReal_toReal hne_top).symm
      _ ≤ ENNReal.ofReal (kolmogorovWidth 𝕜 S n) := ENNReal.ofReal_le_ofReal hle
  · refine (le_kolmogorovWidthE_iff 𝕜).mpr fun V hV ↦ ?_
    rw [worstApproxErrorE_eq_ofReal_worstApproxError hS V]
    exact ENNReal.ofReal_le_ofReal
      (kolmogorovWidth_le_worstApproxError hV (bddAbove_image_infDist_of_isBounded hS V))

end KolmogorovWidthESemiring

section KolmogorovWidthEDivisionRing

/-- Over a division ring, the $0$-th extended Kolmogorov width equals `⨆ x ∈ S, ‖x‖ₑ`. -/
theorem kolmogorovWidthE_zero (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) :
    kolmogorovWidthE 𝕜 S 0 = ⨆ x ∈ S, ‖x‖ₑ := by
  refine le_antisymm ?_ ((le_kolmogorovWidthE_iff 𝕜).mpr fun V hV ↦ ?_)
  · simpa [worstApproxErrorE_bot] using
      kolmogorovWidthE_le_worstApproxErrorE (𝕜 := 𝕜) (S := S) (V := (⊥ : Submodule 𝕜 E)) (by simp)
  · have hbot : V = ⊥ := Submodule.rank_eq_zero.mp (by simpa using hV)
    subst hbot
    simp [worstApproxErrorE_bot]

/-- In a finite-dimensional space of dimension at most `n`, every subset has vanishing extended
Kolmogorov $n$-width. -/
theorem kolmogorovWidthE_eq_zero_of_finrank_le (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [Module.Finite 𝕜 E] (S : Set E) {n : ℕ}
    (hdim : Module.finrank 𝕜 E ≤ n) :
    kolmogorovWidthE 𝕜 S n = 0 := by
  have htop : Module.rank 𝕜 (⊤ : Submodule 𝕜 E) ≤ n := by
    rw [rank_top, ← Module.finrank_eq_rank]
    exact_mod_cast hdim
  exact kolmogorovWidthE_eq_zero_of_subset_subspace htop fun _ _ ↦ trivial

end KolmogorovWidthEDivisionRing

section KolmogorovWidthENormedField

variable {𝕜 E : Type*} [NormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

private lemma kolmogorovWidthE_smul_le (c : 𝕜) (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 (c • S) n ≤ ‖c‖ₑ * kolmogorovWidthE 𝕜 S n := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • S) ⊆ ((⊥ : Submodule 𝕜 E) : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    simp [kolmogorovWidthE_eq_zero_of_subset_subspace (V := (⊥ : Submodule 𝕜 E)) (by simp) hsub]
  · rw [mul_comm ‖c‖ₑ, ← ENNReal.div_le_iff (eNorm_pos.mpr hc).ne' eNorm_ne_top]
    refine (le_kolmogorovWidthE_iff 𝕜).mpr fun V hV ↦ ?_
    rw [ENNReal.div_le_iff (eNorm_pos.mpr hc).ne' eNorm_ne_top, mul_comm _ ‖c‖ₑ,
      ← worstApproxErrorE_smul c S V]
    exact kolmogorovWidthE_le_worstApproxErrorE hV

/-- Scaling a set `S` by `c : 𝕜` scales its extended Kolmogorov $n$-width by `‖c‖ₑ`. -/
theorem kolmogorovWidthE_smul (c : 𝕜) (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 (c • S) n = ‖c‖ₑ * kolmogorovWidthE 𝕜 S n := by
  by_cases hc : c = 0
  · subst hc
    have hsub : ((0 : 𝕜) • S) ⊆ ((⊥ : Submodule 𝕜 E) : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      simp
    simp [kolmogorovWidthE_eq_zero_of_subset_subspace (V := (⊥ : Submodule 𝕜 E)) (by simp) hsub]
  · refine le_antisymm (kolmogorovWidthE_smul_le c S n) ?_
    have hinv := kolmogorovWidthE_smul_le c⁻¹ (c • S) n
    rw [inv_smul_smul₀ hc, eNorm_inv hc] at hinv
    calc
      ‖c‖ₑ * kolmogorovWidthE 𝕜 S n
          ≤ ‖c‖ₑ * (‖c‖ₑ⁻¹ * kolmogorovWidthE 𝕜 (c • S) n) :=
            mul_le_mul_right hinv ‖c‖ₑ
      _ = kolmogorovWidthE 𝕜 (c • S) n := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (eNorm_pos.mpr hc).ne' eNorm_ne_top, one_mul]

end KolmogorovWidthENormedField

section KolmogorovWidthECLM

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Applying a continuous linear operator `T : E →L[𝕜] F` to `S` scales its extended Kolmogorov
$n$-width by at most `‖T‖ₑ`. -/
theorem kolmogorovWidthE_image_clm_le (T : E →L[𝕜] F) (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 (T '' S) n ≤ ‖T‖ₑ * kolmogorovWidthE 𝕜 S n := by
  by_cases hT : ‖T‖ₑ = 0
  · have hzero : ∀ y ∈ T '' S, Metric.infEDist y ((⊥ : Submodule 𝕜 F) : Set F) ≤ 0 := by
      rintro _ ⟨x, -, rfl⟩
      calc
        Metric.infEDist (T x) ((⊥ : Submodule 𝕜 F) : Set F)
            ≤ edist (T x) 0 := Metric.infEDist_le_edist_of_mem (Submodule.zero_mem _)
        _ = ‖T x‖ₑ := by rw [eDist_eq_eNorm_sub, sub_zero]
        _ ≤ ‖T‖ₑ * ‖x‖ₑ := enorm_clm_apply_le T x
        _ = 0 := by simp [hT]
    simpa [hT] using
      kolmogorovWidthE_le_of_forall_infEdist_le (V := (⊥ : Submodule 𝕜 F)) (by simp) hzero
  · rw [mul_comm ‖T‖ₑ, ← ENNReal.div_le_iff (pos_iff_ne_zero.mpr hT).ne' eNorm_ne_top]
    refine (le_kolmogorovWidthE_iff 𝕜).mpr fun V hV ↦ ?_
    rw [ENNReal.div_le_iff (pos_iff_ne_zero.mpr hT).ne' eNorm_ne_top, mul_comm _ ‖T‖ₑ]
    let W : Submodule 𝕜 F := V.map T.toLinearMap
    have hW : Module.rank 𝕜 W ≤ n := by
      have h := (lift_rank_map_le T.toLinearMap V).trans (Cardinal.lift_le.mpr hV)
      simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using h
    exact (kolmogorovWidthE_le_worstApproxErrorE hW).trans
      (worstApproxErrorE_image_clm_le T S V)

end KolmogorovWidthECLM

section OperatorBridgeE

/-- Over any densely normed field `𝕜`, the extended Kolmogorov $n$-width of
`T '' Metric.closedBall 0 1` coincides with `(T.kolmogorovNumber n : ℝ≥0∞)`. -/
theorem kolmogorovWidthE_image_closedBall_eq_kolmogorovNumber {𝕜 E F : Type*}
    [DenselyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] (T : E →L[𝕜] F) (n : ℕ) :
    kolmogorovWidthE 𝕜 (T '' Metric.closedBall 0 1) n = (T.kolmogorovNumber n : ℝ≥0∞) := by
  have hTS : Bornology.IsBounded (T '' Metric.closedBall 0 1) :=
    T.lipschitzWith.isBounded_image Metric.isBounded_closedBall
  rw [kolmogorovWidthE_eq_ofReal_kolmogorovWidth 𝕜 hTS n,
    kolmogorovWidth_image_closedBall_eq_kolmogorovNumber, ENNReal.ofReal_coe_nnreal]

end OperatorBridgeE

/-! ### Extended Linear and Nonlinear Approximation Widths -/

section LinearNonlinApproxWidthE

/-- The extended linear approximation $n$-width of a subset `S : Set E` over a seminormed ring
`𝕜`: the infimum in `ℝ≥0∞` over bases `φ : Fin n → E` and continuous linear functionals
`ℓ : Fin n → (E →L[𝕜] 𝕜)` of `⨆ x ∈ S, edist x (∑ i, ℓ i x • φ i)`. -/
noncomputable def linearApproxWidthE (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (φ : Fin n → E) (ℓ : Fin n → (E →L[𝕜] 𝕜)), ⨆ x ∈ S, edist x (∑ i, ℓ i x • φ i)

/-- Definitional formula for `Metric.linearApproxWidthE`. -/
theorem linearApproxWidthE_def (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    linearApproxWidthE 𝕜 S n =
      ⨅ (φ : Fin n → E) (ℓ : Fin n → (E →L[𝕜] 𝕜)), ⨆ x ∈ S, edist x (∑ i, ℓ i x • φ i) :=
  rfl

/-- The extended nonlinear approximation $n$-width of a subset `S : Set E` over a semiring `𝕜`:
the infimum in `ℝ≥0∞` over `φ : Fin n → E` and arbitrary maps `ℓ : Fin n → (E → 𝕜)` of
`⨆ x ∈ S, edist x (∑ i, ℓ i x • φ i)`. -/
noncomputable def nonlinApproxWidthE (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) : ℝ≥0∞ :=
  ⨅ (φ : Fin n → E) (ℓ : Fin n → (E → 𝕜)), ⨆ x ∈ S, edist x (∑ i, ℓ i x • φ i)

/-- Definitional formula for `Metric.nonlinApproxWidthE`. -/
theorem nonlinApproxWidthE_def (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    nonlinApproxWidthE 𝕜 S n =
      ⨅ (φ : Fin n → E) (ℓ : Fin n → (E → 𝕜)), ⨆ x ∈ S, edist x (∑ i, ℓ i x • φ i) :=
  rfl

@[simp, grind =]
theorem linearApproxWidthE_empty (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    linearApproxWidthE 𝕜 (∅ : Set E) n = 0 := by
  rw [linearApproxWidthE_def]
  refine eq_bot_iff.mpr (iInf_le_of_le (fun _ ↦ 0) (iInf_le_of_le (fun _ ↦ 0) ?_))
  simp

@[simp, grind =]
theorem nonlinApproxWidthE_empty (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (n : ℕ) :
    nonlinApproxWidthE 𝕜 (∅ : Set E) n = 0 := by
  rw [nonlinApproxWidthE_def]
  refine eq_bot_iff.mpr (iInf_le_of_le (fun _ ↦ 0) (iInf_le_of_le (fun _ ↦ 0) ?_))
  simp

/-- The extended nonlinear approximation $n$-width is bounded above by the extended linear
approximation $n$-width. -/
theorem nonlinApproxWidthE_le_linearApproxWidthE (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    nonlinApproxWidthE 𝕜 S n ≤ linearApproxWidthE 𝕜 S n := by
  rw [nonlinApproxWidthE_def, linearApproxWidthE_def]
  refine le_iInf fun φ ↦ le_iInf fun ℓ ↦ ?_
  exact iInf_le_of_le φ (iInf_le_of_le (fun i x ↦ ℓ i x) le_rfl)

private lemma rank_span_fin_range_le {𝕜 E : Type*} [Semiring 𝕜] [StrongRankCondition 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {n : ℕ} (φ : Fin n → E) :
    Module.rank 𝕜 (Submodule.span 𝕜 (Set.range φ)) ≤ n := by
  have h := (Cardinal.lift_le.mpr (rank_span_le (R := 𝕜) (Set.range φ))).trans
    (Cardinal.mk_range_le_lift (f := φ))
  simpa using h

/-- The extended Kolmogorov $n$-width is bounded above by the extended nonlinear approximation
$n$-width whenever `𝕜` satisfies the strong rank condition. -/
theorem kolmogorovWidthE_le_nonlinApproxWidthE (𝕜 : Type*) {E : Type*} [Semiring 𝕜]
    [StrongRankCondition 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 S n ≤ nonlinApproxWidthE 𝕜 S n := by
  rw [nonlinApproxWidthE_def]
  refine le_iInf fun φ ↦ le_iInf fun ℓ ↦ ?_
  let V : Submodule 𝕜 E := Submodule.span 𝕜 (Set.range φ)
  refine kolmogorovWidthE_le_of_forall_infEdist_le (V := V) (rank_span_fin_range_le φ)
    fun x hx ↦ ?_
  have hmem : (∑ i, ℓ i x • φ i) ∈ (V : Set E) :=
    Submodule.sum_mem V fun i _ ↦ Submodule.smul_mem V _ (Submodule.subset_span ⟨i, rfl⟩)
  exact (Metric.infEDist_le_edist_of_mem hmem).trans
    (le_iSup_of_le x (le_iSup_of_le hx le_rfl))

/-- The extended Kolmogorov $n$-width is bounded above by the extended linear approximation
$n$-width whenever `𝕜` satisfies the strong rank condition. -/
theorem kolmogorovWidthE_le_linearApproxWidthE (𝕜 : Type*) {E : Type*} [SeminormedRing 𝕜]
    [StrongRankCondition 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    kolmogorovWidthE 𝕜 S n ≤ linearApproxWidthE 𝕜 S n :=
  (kolmogorovWidthE_le_nonlinApproxWidthE 𝕜 S n).trans
    (nonlinApproxWidthE_le_linearApproxWidthE 𝕜 S n)

private lemma sum_fin_dite_eq_coe_sum {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {V : Submodule 𝕜 E} {m n : ℕ} (hmn : m ≤ n) (c : Fin m → 𝕜) (v : Fin m → V)
    (ℓ : Fin n → 𝕜) (φ : Fin n → E)
    (hℓ : ∀ i : Fin n, ∀ hi : i.val < m, ℓ i = c ⟨i.val, hi⟩)
    (hℓ0 : ∀ i : Fin n, ¬ i.val < m → ℓ i = 0)
    (hφ : ∀ i : Fin n, ∀ hi : i.val < m, φ i = (v ⟨i.val, hi⟩ : E)) :
    ∑ i : Fin n, ℓ i • φ i = ((∑ j : Fin m, c j • v j : V) : E) := by
  have hsub :
      ∑ i : Fin n, ℓ i • φ i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < m), ℓ i • φ i := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro i _ hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hℓ0 i hi]
  rw [hsub, Submodule.coe_sum]
  refine (Finset.sum_bij (i := fun j _ ↦ Fin.castLE hmn j) ?_ ?_ ?_ ?_).symm
  · intro j _
    simp [j.isLt]
  · intro j₁ _ j₂ _ hj
    exact Fin.castLE_injective hmn hj
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _
    simp [hℓ (Fin.castLE hmn j) j.isLt, hφ (Fin.castLE hmn j) j.isLt]

/-- Over any division ring `𝕜`, the extended nonlinear approximation $n$-width coincides with the
extended Kolmogorov $n$-width. -/
theorem nonlinApproxWidthE_eq_kolmogorovWidthE (𝕜 : Type*) {E : Type*} [DivisionRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] (S : Set E) (n : ℕ) :
    nonlinApproxWidthE 𝕜 S n = kolmogorovWidthE 𝕜 S n := by
  classical
  refine le_antisymm ?_ (kolmogorovWidthE_le_nonlinApproxWidthE 𝕜 S n)
  rw [kolmogorovWidthE_def]
  refine le_iInf₂ fun V hV ↦ ?_
  by_cases htop : worstApproxErrorE S V = ⊤
  · simp [htop]
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have hdim : Module.finrank 𝕜 V ≤ n := by
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at hV
  let b := Module.finBasis 𝕜 V
  let φ : Fin n → E := fun i ↦ if hi : i.val < Module.finrank 𝕜 V then (b ⟨i.val, hi⟩ : E) else 0
  have hVne : (V : Set E).Nonempty := ⟨0, V.zero_mem⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hε0 : (0 : ℝ≥0∞) < ε := ENNReal.coe_pos.mpr hε
  have hex : ∀ x : E, ∃ v ∈ (V : Set E), edist x v < Metric.infEDist x (V : Set E) + ε := by
    intro x
    refine Metric.infEDist_lt_iff.mp ?_
    exact ENNReal.lt_add_right (Metric.infEDist_ne_top hVne) hε0.ne'
  choose v hv_mem hv_dist using hex
  let ℓ : Fin n → (E → 𝕜) := fun i x ↦
    if hi : i.val < Module.finrank 𝕜 V then b.repr ⟨v x, hv_mem x⟩ ⟨i.val, hi⟩ else 0
  have hsum (x : E) : ∑ i : Fin n, ℓ i x • φ i = v x := by
    have hcoe := sum_fin_dite_eq_coe_sum hdim (fun j ↦ b.repr ⟨v x, hv_mem x⟩ j) b
      (fun i ↦ ℓ i x) φ (fun i hi ↦ by simp [ℓ, hi]) (fun i hi ↦ by simp [ℓ, hi])
      (fun i hi ↦ by simp [φ, hi])
    rw [hcoe, b.sum_repr]
  rw [nonlinApproxWidthE_def]
  refine iInf_le_of_le φ (iInf_le_of_le ℓ (iSup₂_le fun x hx ↦ ?_))
  rw [hsum x]
  exact (hv_dist x).le.trans (add_le_add_left (infEdist_le_worstApproxErrorE V hx) _)

/-- In an inner product space over `ℝ` or `ℂ`, the extended linear approximation $n$-width
coincides with the extended Kolmogorov $n$-width. -/
theorem linearApproxWidthE_eq_kolmogorovWidthE (𝕜 : Type*) {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] (S : Set E) (n : ℕ) :
    linearApproxWidthE 𝕜 S n = kolmogorovWidthE 𝕜 S n := by
  classical
  refine le_antisymm ?_ (kolmogorovWidthE_le_linearApproxWidthE 𝕜 S n)
  rw [kolmogorovWidthE_def]
  refine le_iInf₂ fun V hV ↦ ?_
  have : FiniteDimensional 𝕜 V :=
    Module.rank_lt_aleph0_iff.mp (hV.trans_lt Cardinal.natCast_lt_aleph0)
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have : V.HasOrthogonalProjection := inferInstance
  have hdim : Module.finrank 𝕜 V ≤ n := by
    rwa [← Module.finrank_eq_rank, Nat.cast_le] at hV
  let b := stdOrthonormalBasis 𝕜 V
  let φ : Fin n → E := fun i ↦ if hi : i.val < Module.finrank 𝕜 V then (b ⟨i.val, hi⟩ : E) else 0
  let ℓ : Fin n → (E →L[𝕜] 𝕜) := fun i ↦ innerSL 𝕜 (φ i)
  have hsum (x : E) : ∑ i : Fin n, ℓ i x • φ i = V.starProjection x := by
    have hproj_eq : V.starProjection x =
        ((∑ j : Fin (Module.finrank 𝕜 V), ⟪(b j : E), x⟫_𝕜 • b j : V) : E) := by
      rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum x]
    rw [hproj_eq]
    exact sum_fin_dite_eq_coe_sum hdim (fun j ↦ ⟪(b j : E), x⟫_𝕜) b (fun i ↦ ℓ i x) φ
      (fun i hi ↦ by simp [ℓ, φ, hi, innerSL_apply_apply]) (fun i hi ↦ by simp [ℓ, φ, hi])
      (fun i hi ↦ by simp [φ, hi])
  rw [linearApproxWidthE_def]
  refine iInf_le_of_le φ (iInf_le_of_le ℓ (iSup₂_le fun x hx ↦ ?_))
  rw [hsum x, ← infEdist_eq_edist_starProjection V x]
  exact infEdist_le_worstApproxErrorE V hx

end LinearNonlinApproxWidthE

/-! ### Bounded Positive and Unbounded `⊤` Witnesses -/

section Witnesses

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has extended Kolmogorov $0$-width `1`. -/
theorem kolmogorovWidthE_euclideanTwo_closedBall_zero :
    kolmogorovWidthE ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 0 = 1 := by
  rw [kolmogorovWidthE_eq_ofReal_kolmogorovWidth ℝ Metric.isBounded_closedBall 0,
    kolmogorovWidth_euclideanTwo_closedBall_zero, ENNReal.ofReal_one]

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has extended Kolmogorov $1$-width `1`. -/
theorem kolmogorovWidthE_euclideanTwo_closedBall_one :
    kolmogorovWidthE ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  rw [kolmogorovWidthE_eq_ofReal_kolmogorovWidth ℝ Metric.isBounded_closedBall 1,
    kolmogorovWidth_euclideanTwo_closedBall_one, ENNReal.ofReal_one]

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has extended Kolmogorov $2$-width `0`. -/
theorem kolmogorovWidthE_euclideanTwo_closedBall_two :
    kolmogorovWidthE ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 2 = 0 := by
  rw [kolmogorovWidthE_eq_ofReal_kolmogorovWidth ℝ Metric.isBounded_closedBall 2,
    kolmogorovWidth_euclideanTwo_closedBall_two, ENNReal.ofReal_zero]

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has extended linear approximation
$1$-width `1`. -/
theorem linearApproxWidthE_euclideanTwo_closedBall_one :
    linearApproxWidthE ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  rw [linearApproxWidthE_eq_kolmogorovWidthE, kolmogorovWidthE_euclideanTwo_closedBall_one]

/-- The closed unit ball in `EuclideanSpace ℝ (Fin 2)` has extended nonlinear approximation
$1$-width `1`. -/
theorem nonlinApproxWidthE_euclideanTwo_closedBall_one :
    nonlinApproxWidthE ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) 1 = 1 := by
  rw [nonlinApproxWidthE_eq_kolmogorovWidthE, kolmogorovWidthE_euclideanTwo_closedBall_one]

/-- The extended worst-case approximation error of `Set.univ : Set ℝ` by `{0}` is `⊤`. -/
theorem worstApproxErrorE_univ_real_bot :
    worstApproxErrorE (Set.univ : Set ℝ) (⊥ : Submodule ℝ ℝ) = ⊤ := by
  rw [worstApproxErrorE_bot]
  simp only [Set.mem_univ, iSup_pos, iSup_eq_top]
  intro b hb
  refine ⟨b.toReal + 1, ?_⟩
  rw [← ENNReal.ofReal_toReal hb.ne]
  have hpos : 0 ≤ b.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := b)]
  simpa [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpos] using
    ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (lt_add_one b.toReal)

/-- The $0$-th extended Kolmogorov width of `Set.univ : Set ℝ` is `⊤`. -/
theorem kolmogorovWidthE_univ_real_zero :
    kolmogorovWidthE ℝ (Set.univ : Set ℝ) 0 = ⊤ := by
  rw [kolmogorovWidthE_zero, ← worstApproxErrorE_bot (𝕜 := ℝ) (Set.univ : Set ℝ),
    worstApproxErrorE_univ_real_bot]

/-- The $1$-st extended Kolmogorov width of `Set.univ : Set ℝ` is `0`. -/
theorem kolmogorovWidthE_univ_real_one :
    kolmogorovWidthE ℝ (Set.univ : Set ℝ) 1 = 0 :=
  kolmogorovWidthE_eq_zero_of_finrank_le ℝ Set.univ (by simp)

end Witnesses

end Metric

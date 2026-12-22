module

public import PaperLib.Topology.MetricSpace.LowerBoxDimension

/-!
# Intermediate Scaling and $\theta$-Intermediate Dimensions

This module formalizes lower and upper $\theta$-intermediate scaling
(`Metric.HasLowerIntermediateScaling`, `Metric.HasUpperIntermediateScaling`) on pseudometric spaces
and the lower and upper $\theta$-intermediate dimensions (`Metric.lowerIntermediateDim`,
`Metric.upperIntermediateDim`) in $[0, \infty]$ on metric spaces, following Falconer, Fraser, and
Kempton. Weighting finite covers of extended diameter at most $\delta$ by
$\max(\mathrm{diam}(u), \delta^{\theta^{-1}})^s$ alongside `Bornology.IsBounded` avoids discrete
empty-window degeneracies while matching the diameter-window covers
$c_1 \delta^{1/\theta} \le \mathrm{diam}(U_i) \le c_2 \delta$ on every nontrivial real normed space.

## Main declarations

- `Metric.HasLowerIntermediateScaling`, `Metric.HasUpperIntermediateScaling`,
  `Metric.lowerIntermediateDim`, `Metric.upperIntermediateDim`: intermediate scaling predicates and
  $\theta$-intermediate dimensions in $[0, \infty]$, with `_def`, `_iff`, `_of_nonpos`, `_of_pos`,
  upper-bound, and `< t` extraction lemmas.
- `Set.Finite.lowerIntermediateDim_eq_zero`, `Set.Finite.upperIntermediateDim_eq_zero`,
  `Metric.lowerIntermediateDim_eq_top_of_not_isBounded`,
  `Metric.upperIntermediateDim_eq_top_of_not_isBounded`: finite-set vanishing and unbounded sets.
- `Metric.lowerIntermediateDim_le_upperIntermediateDim`, `Metric.lowerIntermediateDim_mono`,
  `Metric.upperIntermediateDim_mono`, `Metric.dimH_le_lowerIntermediateDim`,
  `Metric.lowerIntermediateDim_mono_theta`, `Metric.upperIntermediateDim_mono_theta`,
  `Metric.lowerIntermediateDim_closure_of_pos`, `Metric.upperIntermediateDim_closure_of_pos`,
  `Metric.upperIntermediateDim_union`, `LipschitzOnWith.lowerIntermediateDim_image_le`,
  `LipschitzOnWith.upperIntermediateDim_image_le`, `BiLipschitzOnWith.lowerIntermediateDim_image`,
  `BiLipschitzOnWith.upperIntermediateDim_image`: monotonicity, closure, union, and bi-Lipschitz
  invariance.
- `Metric.lowerIntermediateDim_zero`, `Metric.upperIntermediateDim_zero`,
  `Metric.lowerIntermediateDim_one`, `Metric.upperIntermediateDim_one`,
  `Metric.lowerIntermediateDim_le_lowerBoxDim`, `Metric.upperIntermediateDim_le_upperBoxDim`:
  exact endpoint evaluations at $\theta = 0, 1$ and the Hausdorff--intermediate--box hierarchy.
- `Metric.lowerIntermediateDim_eq_iInf_finset_diam_bounds`,
  `Metric.upperIntermediateDim_eq_iInf_finset_diam_bounds`,
  `Metric.lowerIntermediateDim_eq_iInf_indexed_diam_bounds`,
  `Metric.upperIntermediateDim_eq_iInf_indexed_diam_bounds`,
  `Metric.lowerIntermediateDim_eq_iInf_finset_diam`,
  `Metric.upperIntermediateDim_eq_iInf_finset_diam`,
  `Metric.lowerIntermediateDim_eq_iInf_indexed_diam`,
  `Metric.upperIntermediateDim_eq_iInf_indexed_diam` (and `_euclidean_` forms),
  `Metric.lowerIntermediateDim_Icc_zero_one`, `Metric.upperIntermediateDim_Icc_zero_one`:
  Falconer--Fraser--Kempton diameter-window equivalences and $[0, 1]$ evaluation.

## References

* Nicolas Angelini, Ursula Molter, *Intermediate dimensions of complementary sets*,
  arXiv:2412.12999 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace Metric

/-! ### Scaling Predicates on Pseudometric Spaces -/

section ScalingPredicates

variable {X : Type*} [PseudoMetricSpace X]

/-- Lower $(\theta, s)$-intermediate scaling of $F \subseteq X$: $F$ is bounded and for all
$\varepsilon, \delta_0 > 0$ there exist $\delta \in (0, \delta_0]$ and a finite cover $U$ of $F$
with $\mathrm{ediam}(u) \le \delta$ and
$\sum_{u \in U} \max(\mathrm{diam}(u), \delta^{\theta^{-1}})^s \le \varepsilon$. -/
def HasLowerIntermediateScaling (θ : ℝ) (s : ℝ≥0) (F : Set X) : Prop :=
  Bornology.IsBounded F ∧ ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set X),
      F ⊆ ⋃ u ∈ U, u ∧ (∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) ∧
      ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε

/-- Upper $(\theta, s)$-intermediate scaling of $F \subseteq X$: $F$ is bounded and for every
$\varepsilon > 0$ there exists $\delta_0 > 0$ such that for all $\delta \in (0, \delta_0]$ there
exists a finite cover $U$ of $F$ with $\mathrm{ediam}(u) \le \delta$ and
$\sum_{u \in U} \max(\mathrm{diam}(u), \delta^{\theta^{-1}})^s \le \varepsilon$. -/
def HasUpperIntermediateScaling (θ : ℝ) (s : ℝ≥0) (F : Set X) : Prop :=
  Bornology.IsBounded F ∧ ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set X),
      F ⊆ ⋃ u ∈ U, u ∧ (∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) ∧
      ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε

section ScalingBasicAPI

variable {θ φ : ℝ} {s t : ℝ≥0} {F A B : Set X}

/-- Definitional unfolding of `Metric.HasLowerIntermediateScaling`. -/
theorem hasLowerIntermediateScaling_def :
    HasLowerIntermediateScaling θ s F = (Bornology.IsBounded F ∧ ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set X), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) ∧ ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε) :=
  rfl

/-- Logical characterization of `Metric.HasLowerIntermediateScaling`. -/
@[simp, grind =]
theorem hasLowerIntermediateScaling_iff :
    HasLowerIntermediateScaling θ s F ↔ Bornology.IsBounded F ∧ ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set X), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) ∧ ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε :=
  Iff.rfl

/-- Definitional unfolding of `Metric.HasUpperIntermediateScaling`. -/
theorem hasUpperIntermediateScaling_def :
    HasUpperIntermediateScaling θ s F = (Bornology.IsBounded F ∧ ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set X), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) ∧ ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε) :=
  rfl

/-- Logical characterization of `Metric.HasUpperIntermediateScaling`. -/
@[simp, grind =]
theorem hasUpperIntermediateScaling_iff :
    HasUpperIntermediateScaling θ s F ↔ Bornology.IsBounded F ∧ ∀ ⦃ε : ℝ⦄, 0 < ε →
      ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set X), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) ∧ ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε :=
  Iff.rfl

private lemma diam_le_of_ediam_le_ofReal {u : Set X} {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ediam u ≤ ENNReal.ofReal δ) : diam u ≤ δ :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top hu).trans_eq (ENNReal.toReal_ofReal hδ)

private lemma ediam_le_ofReal_of_pos_le_diam {u : Set X} {a b : ℝ} (ha : 0 < a)
    (hlo : a ≤ diam u) (hhi : diam u ≤ b) : ediam u ≤ ENNReal.ofReal b := by
  have hbdd : Bornology.IsBounded u := by
    by_contra hunbdd; linarith [diam_eq_zero_of_unbounded hunbdd]
  exact (ENNReal.ofReal_toReal (isBounded_iff_ediam_ne_top.mp hbdd)).symm.trans_le
    (ENNReal.ofReal_le_ofReal hhi)

private lemma ffk_to_intermed_step {δ' ε c₁ c₂ : ℝ} {U : Finset (Set X)}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ'0 : 0 < δ')
    (hdiam : ∀ u ∈ U, c₁ * δ' ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ')
    (hsum : ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε / max 1 (c₂ ^ θ⁻¹ / c₁) ^ (s : ℝ)) :
    (∀ u ∈ U, ediam u ≤ ENNReal.ofReal (c₂ * δ')) ∧
    ∑ u ∈ U, max (diam u) ((c₂ * δ') ^ θ⁻¹) ^ (s : ℝ) ≤ ε := by
  set K : ℝ := max 1 (c₂ ^ θ⁻¹ / c₁)
  have hK_pos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hKs_pos : 0 < K ^ (s : ℝ) := Real.rpow_pos_of_pos hK_pos _
  refine ⟨fun u hu ↦ ediam_le_ofReal_of_pos_le_diam
    (mul_pos hc₁ (Real.rpow_pos_of_pos hδ'0 _)) (hdiam u hu).1 (hdiam u hu).2, ?_⟩
  have hterm : ∀ u ∈ U,
      max (diam u) ((c₂ * δ') ^ θ⁻¹) ^ (s : ℝ) ≤ K ^ (s : ℝ) * diam u ^ (s : ℝ) := fun u hu ↦ by
    have hmax_le : max (diam u) ((c₂ * δ') ^ θ⁻¹) ≤ K * diam u := by
      refine max_le (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (le_max_left 1 (c₂ ^ θ⁻¹ / c₁)) diam_nonneg) ?_
      have hpow_eq : (c₂ * δ') ^ θ⁻¹ = (c₂ ^ θ⁻¹ / c₁) * (c₁ * δ' ^ (1 / θ)) := by
        rw [one_div, Real.mul_rpow hc₂.le hδ'0.le]; field_simp [hc₁.ne']
      rw [hpow_eq]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (mul_pos hc₁ (Real.rpow_pos_of_pos hδ'0 _)).le).trans
        (mul_le_mul_of_nonneg_left (hdiam u hu).1 hK_pos.le)
    exact (Real.rpow_le_rpow
      ((Real.rpow_pos_of_pos (mul_pos hc₂ hδ'0) _).le.trans (le_max_right _ _))
      hmax_le s.coe_nonneg).trans_eq (Real.mul_rpow hK_pos.le diam_nonneg)
  calc
    ∑ u ∈ U, max (diam u) ((c₂ * δ') ^ θ⁻¹) ^ (s : ℝ)
      ≤ K ^ (s : ℝ) * ∑ u ∈ U, diam u ^ (s : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ K ^ (s : ℝ) * (ε / K ^ (s : ℝ)) := mul_le_mul_of_nonneg_left hsum hKs_pos.le
    _ = ε := mul_div_cancel₀ ε hKs_pos.ne'

private lemma max_diam_rpow_nonneg (u : Set X) {δ : ℝ} (hδ : 0 < δ) (θ : ℝ) (s : ℝ) :
    0 ≤ max (diam u) (δ ^ θ⁻¹) ^ s :=
  Real.rpow_nonneg ((Real.rpow_pos_of_pos hδ θ⁻¹).le.trans (le_max_right _ _)) s

private lemma sum_max_diam_mono_exp {U : Finset (Set X)} {δ : ℝ} (hθ : 0 < θ) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) (hst : s ≤ t) :
    ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (t : ℝ) ≤ ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
  Finset.sum_le_sum fun u hu ↦ Real.rpow_le_rpow_of_exponent_ge
    ((Real.rpow_pos_of_pos hδ0 θ⁻¹).trans_le (le_max_right _ _))
    (max_le ((diam_le_of_ediam_le_ofReal hδ0.le (hediam u hu)).trans hδ1)
      (Real.rpow_le_one hδ0.le hδ1 (inv_nonneg.mpr hθ.le)))
    (NNReal.coe_le_coe.mpr hst)

private lemma sum_max_diam_mono_theta {U : Finset (Set X)} {δ : ℝ} (hθ : 0 < θ) (hθφ : θ ≤ φ)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ∑ u ∈ U, max (diam u) (δ ^ φ⁻¹) ^ (s : ℝ) :=
  Finset.sum_le_sum fun u _ ↦ Real.rpow_le_rpow
    ((Real.rpow_pos_of_pos hδ0 θ⁻¹).le.trans (le_max_right _ _))
    (max_le_max_left (diam u) (Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (inv_anti₀ hθ hθφ)))
    s.coe_nonneg

private lemma closure_finset_cover_step {U : Finset (Set X)} {δ ε : ℝ} (hδ0 : 0 < δ)
    (hFU : F ⊆ ⋃ u ∈ U, u) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ)
    (hsum : ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε) :
    ∃ V : Finset (Set X),
      _root_.closure F ⊆ ⋃ v ∈ V, v ∧ (∀ v ∈ V, ediam v ≤ ENNReal.ofReal δ) ∧
      ∑ v ∈ V, max (diam v) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε := by
  classical
  let cl : Set X → Set X := fun u ↦ _root_.closure u
  refine ⟨U.image cl, ?_, ?_, ?_⟩
  · have hcl : IsClosed (⋃ v ∈ U.image cl, v) :=
      (U.image cl).finite_toSet.isClosed_biUnion fun v hv ↦ by
        rcases Finset.mem_coe.mp hv |> Finset.mem_image.mp with ⟨_, _, rfl⟩
        exact isClosed_closure
    refine hcl.closure_subset_iff.mpr fun x hx ↦ ?_
    rcases mem_iUnion₂.mp (hFU hx) with ⟨u, huU, hxu⟩
    exact mem_iUnion₂.mpr ⟨cl u, Finset.mem_image_of_mem cl huU, subset_closure hxu⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    simpa only [cl, ediam_closure] using hediam u hu
  · refine (Finset.sum_image_le_of_nonneg (g := cl)
      (f := fun v ↦ max (diam v) (δ ^ θ⁻¹) ^ (s : ℝ))
      fun u _ ↦ max_diam_rpow_nonneg u hδ0 θ (s : ℝ)).trans ?_
    simpa only [cl, diam_closure] using hsum

/-- Upper $(\theta, s)$-intermediate scaling implies lower $(\theta, s)$-intermediate scaling. -/
theorem HasUpperIntermediateScaling.hasLowerIntermediateScaling
    (h : HasUpperIntermediateScaling θ s F) : HasLowerIntermediateScaling θ s F :=
  ⟨h.1, fun _ δ₀ hε hδ₀ ↦ let ⟨δ₁, hδ₁, hcov⟩ := h.2 hε
    ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, min_le_left _ _, hcov (lt_min hδ₀ hδ₁) (min_le_right _ _)⟩⟩

/-- For $\theta > 0$, increasing the exponent $s \le t$ preserves
`Metric.HasLowerIntermediateScaling`. -/
theorem HasLowerIntermediateScaling.mono_exp (hθ : 0 < θ)
    (h : HasLowerIntermediateScaling θ s F) (hst : s ≤ t) :
    HasLowerIntermediateScaling θ t F := by
  refine ⟨h.1, fun _ δ₀ hε hδ₀ ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ_le, U, hFU, hediam, hsum⟩ := h.2 hε (lt_min hδ₀ zero_lt_one)
  exact ⟨δ, hδ0, hδ_le.trans (min_le_left _ _), U, hFU, hediam,
    (sum_max_diam_mono_exp hθ hδ0 (hδ_le.trans (min_le_right _ _)) hediam hst).trans hsum⟩

/-- For $\theta > 0$, increasing the exponent $s \le t$ preserves
`Metric.HasUpperIntermediateScaling`. -/
theorem HasUpperIntermediateScaling.mono_exp (hθ : 0 < θ)
    (h : HasUpperIntermediateScaling θ s F) (hst : s ≤ t) :
    HasUpperIntermediateScaling θ t F := by
  refine ⟨h.1, fun _ hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hcov⟩ := h.2 hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun _ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨U, hFU, hediam, hsum⟩ := hcov hδ0 (hδ_le.trans (min_le_left _ _))
  exact ⟨U, hFU, hediam,
    (sum_max_diam_mono_exp hθ hδ0 (hδ_le.trans (min_le_right _ _)) hediam hst).trans hsum⟩

private lemma finset_diam_cover_iff_indexed {δ ε c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hδ : 0 < δ) :
    (∃ U : Finset (Set X), F ⊆ ⋃ u ∈ U, u ∧
      (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε) ↔
    (∃ (I : Type) (U : I → Set X), F ⊆ ⋃ i, U i ∧
      (∀ i, c₁ * δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ c₂ * δ) ∧
      Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε) := by
  constructor
  · rintro ⟨U, hFU, hdiam, hsum⟩
    let e : Fin U.card ≃ {u : Set X // u ∈ U} := U.equivFin.symm
    refine ⟨Fin U.card, fun i ↦ (e i).val, fun x hx ↦ ?_, fun i ↦ hdiam (e i).val (e i).property,
      (hasSum_fintype _).summable, ?_⟩
    · rcases mem_iUnion₂.mp (hFU hx) with ⟨u, huU, hxu⟩
      exact mem_iUnion.mpr ⟨e.symm ⟨u, huU⟩, by simpa using hxu⟩
    · rw [tsum_fintype, Equiv.sum_comp e (fun u : {u : Set X // u ∈ U} ↦ diam u.val ^ (s : ℝ)),
        Finset.sum_coe_sort U (fun u ↦ diam u ^ (s : ℝ))]
      exact hsum
  · rintro ⟨I, U, hFU, hdiam, hsumm, htsum⟩
    classical
    have hlo_pos : 0 < c₁ * δ ^ (1 / θ) := mul_pos hc₁ (Real.rpow_pos_of_pos hδ _)
    let η : ℝ := (c₁ * δ ^ (1 / θ)) ^ (s : ℝ)
    have hfin_set : (univ : Set I).Finite := by
      have hpre : {i : I | diam (U i) ^ (s : ℝ) < η}ᶜ.Finite :=
        Filter.mem_cofinite.mp (Filter.mem_map.mp
          (hsumm.tendsto_cofinite_zero (Iio_mem_nhds (Real.rpow_pos_of_pos hlo_pos (s : ℝ)))))
      have hcompl : {i : I | diam (U i) ^ (s : ℝ) < η}ᶜ = univ :=
        eq_univ_iff_forall.mpr fun i ↦ not_lt.mpr
          (Real.rpow_le_rpow hlo_pos.le (hdiam i).1 s.coe_nonneg)
      rwa [hcompl] at hpre
    have : Finite I := finite_univ_iff.mp hfin_set
    let _ : Fintype I := Fintype.ofFinite I
    rw [tsum_fintype] at htsum
    refine ⟨Finset.univ.image U, fun x hx ↦ ?_, fun u hu ↦ ?_,
      (Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.rpow_nonneg diam_nonneg _).trans htsum⟩
    · rcases mem_iUnion.mp (hFU hx) with ⟨i, hxi⟩
      exact mem_iUnion₂.mpr ⟨U i, Finset.mem_image_of_mem U (Finset.mem_univ i), hxi⟩
    · rcases Finset.mem_image.mp hu with ⟨i, _, rfl⟩; exact hdiam i

private lemma HasLowerIntermediateScaling.mono_set (h : HasLowerIntermediateScaling θ s B)
    (hAB : A ⊆ B) : HasLowerIntermediateScaling θ s A :=
  ⟨h.1.subset hAB, fun _ _ hε hδ₀ ↦ let ⟨δ, hδ0, hδ_le, U, hBU, hed, hsum⟩ := h.2 hε hδ₀
    ⟨δ, hδ0, hδ_le, U, hAB.trans hBU, hed, hsum⟩⟩

private lemma HasUpperIntermediateScaling.mono_set (h : HasUpperIntermediateScaling θ s B)
    (hAB : A ⊆ B) : HasUpperIntermediateScaling θ s A :=
  ⟨h.1.subset hAB, fun _ hε ↦ let ⟨δ₀, hδ₀, hcov⟩ := h.2 hε
    ⟨δ₀, hδ₀, fun _ hδ0 hδ_le ↦ let ⟨U, hBU, hed, hsum⟩ := hcov hδ0 hδ_le
      ⟨U, hAB.trans hBU, hed, hsum⟩⟩⟩

private lemma HasLowerIntermediateScaling.mono_theta (hθ : 0 < θ) (hθφ : θ ≤ φ)
    (h : HasLowerIntermediateScaling φ s F) : HasLowerIntermediateScaling θ s F := by
  refine ⟨h.1, fun _ δ₀ hε hδ₀ ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ_le, U, hFU, hed, hsum⟩ := h.2 hε (lt_min hδ₀ zero_lt_one)
  exact ⟨δ, hδ0, hδ_le.trans (min_le_left _ _), U, hFU, hed,
    (sum_max_diam_mono_theta hθ hθφ hδ0 (hδ_le.trans (min_le_right _ _))).trans hsum⟩

private lemma HasUpperIntermediateScaling.mono_theta (hθ : 0 < θ) (hθφ : θ ≤ φ)
    (h : HasUpperIntermediateScaling φ s F) : HasUpperIntermediateScaling θ s F := by
  refine ⟨h.1, fun _ hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hcov⟩ := h.2 hε
  refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun _ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨U, hFU, hed, hsum⟩ := hcov hδ0 (hδ_le.trans (min_le_left _ _))
  exact ⟨U, hFU, hed,
    (sum_max_diam_mono_theta hθ hθφ hδ0 (hδ_le.trans (min_le_right _ _))).trans hsum⟩

private lemma HasLowerIntermediateScaling.closure (h : HasLowerIntermediateScaling θ s F) :
    HasLowerIntermediateScaling θ s (_root_.closure F) := by
  refine ⟨h.1.closure, fun _ _ hε hδ₀ ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ_le, _, hFU, hed, hsum⟩ := h.2 hε hδ₀
  exact ⟨δ, hδ0, hδ_le, closure_finset_cover_step hδ0 hFU hed hsum⟩

private lemma HasUpperIntermediateScaling.closure (h : HasUpperIntermediateScaling θ s F) :
    HasUpperIntermediateScaling θ s (_root_.closure F) := by
  refine ⟨h.1.closure, fun _ hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hcov⟩ := h.2 hε
  refine ⟨δ₀, hδ₀, fun _ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨_, hFU, hed, hsum⟩ := hcov hδ0 hδ_le
  exact closure_finset_cover_step hδ0 hFU hed hsum

private lemma HasUpperIntermediateScaling.union (hA : HasUpperIntermediateScaling θ s A)
    (hB : HasUpperIntermediateScaling θ s B) : HasUpperIntermediateScaling θ s (A ∪ B) := by
  classical
  refine ⟨hA.1.union hB.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hcovA⟩ := hA.2 (half_pos hε)
  obtain ⟨δ₂, hδ₂, hcovB⟩ := hB.2 (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ0 hδ_le ↦ ?_⟩
  obtain ⟨UA, hUA, hedA, hsumA⟩ := hcovA hδ0 (hδ_le.trans (min_le_left _ _))
  obtain ⟨UB, hUB, hedB, hsumB⟩ := hcovB hδ0 (hδ_le.trans (min_le_right _ _))
  refine ⟨UA ∪ UB, ?_, fun u hu ↦ (Finset.mem_union.mp hu).elim (hedA u) (hedB u), ?_⟩
  · rw [Finset.set_biUnion_union]; exact union_subset_union hUA hUB
  · have hunion := Finset.sum_union_inter (s₁ := UA) (s₂ := UB)
      (f := fun u ↦ max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ))
    have hnonneg : 0 ≤ ∑ u ∈ UA ∩ UB, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
      Finset.sum_nonneg fun u _ ↦ max_diam_rpow_nonneg u hδ0 θ (s : ℝ)
    linarith

private lemma eq_empty_of_hasLowerIntermediateScaling_of_nonpos (hθ : θ ≤ 0)
    (h : HasLowerIntermediateScaling θ s F) : F = ∅ := by
  by_contra hne
  rcases ne_empty_iff_nonempty.mp hne with ⟨x, hxF⟩
  obtain ⟨δ, hδ0, hδ1, U, hFU, _, hsum⟩ := h.2 (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  rcases mem_iUnion₂.mp (hFU hxF) with ⟨u₀, hu₀U, _⟩
  have h1_le_term : (1 : ℝ) ≤ max (diam u₀) (δ ^ θ⁻¹) ^ (s : ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1
      (inv_nonpos.mpr hθ)).trans (le_max_right _ _)) s.coe_nonneg
  have hle_sum := Finset.single_le_sum (f := fun u ↦ max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ))
    (fun u _ ↦ max_diam_rpow_nonneg u hδ0 θ (s : ℝ)) hu₀U
  linarith

end ScalingBasicAPI

end ScalingPredicates

/-! ### Intermediate Dimensions on Metric Spaces -/

section Dimensions

variable {X : Type*} [MetricSpace X]

/-- The lower $\theta$-intermediate dimension $\underline{\dim}_\theta(F) \in [0, \infty]$ equals
`dimH F` for $\theta \le 0$, and for $\theta > 0$ is the infimum of $s \in \mathbb{R}_{\ge 0}$
satisfying `Metric.HasLowerIntermediateScaling θ s F`. -/
noncomputable def lowerIntermediateDim (θ : ℝ) (F : Set X) : ℝ≥0∞ :=
  if θ ≤ 0 then dimH F else ⨅ (s : ℝ≥0) (_ : HasLowerIntermediateScaling θ s F), (s : ℝ≥0∞)

/-- The upper $\theta$-intermediate dimension $\overline{\dim}_\theta(F) \in [0, \infty]$ equals
`dimH F` for $\theta \le 0$, and for $\theta > 0$ is the infimum of $s \in \mathbb{R}_{\ge 0}$
satisfying `Metric.HasUpperIntermediateScaling θ s F`. -/
noncomputable def upperIntermediateDim (θ : ℝ) (F : Set X) : ℝ≥0∞ :=
  if θ ≤ 0 then dimH F else ⨅ (s : ℝ≥0) (_ : HasUpperIntermediateScaling θ s F), (s : ℝ≥0∞)

section DimensionBasicAPI

variable {θ φ : ℝ} {s : ℝ≥0} {F A B : Set X}

/-- Definitional unfolding of `Metric.lowerIntermediateDim`. -/
theorem lowerIntermediateDim_def (θ : ℝ) (F : Set X) :
    lowerIntermediateDim θ F =
      if θ ≤ 0 then dimH F else ⨅ (s : ℝ≥0) (_ : HasLowerIntermediateScaling θ s F), (s : ℝ≥0∞) :=
  rfl

/-- Definitional unfolding of `Metric.upperIntermediateDim`. -/
theorem upperIntermediateDim_def (θ : ℝ) (F : Set X) :
    upperIntermediateDim θ F =
      if θ ≤ 0 then dimH F else ⨅ (s : ℝ≥0) (_ : HasUpperIntermediateScaling θ s F), (s : ℝ≥0∞) :=
  rfl

/-- For $\theta \le 0$, `Metric.lowerIntermediateDim θ F` equals `dimH F`. -/
theorem lowerIntermediateDim_of_nonpos (hθ : θ ≤ 0) (F : Set X) :
    lowerIntermediateDim θ F = dimH F := by simp only [lowerIntermediateDim, hθ, ↓reduceIte]

/-- For $\theta \le 0$, `Metric.upperIntermediateDim θ F` equals `dimH F`. -/
theorem upperIntermediateDim_of_nonpos (hθ : θ ≤ 0) (F : Set X) :
    upperIntermediateDim θ F = dimH F := by simp only [upperIntermediateDim, hθ, ↓reduceIte]

/-- For $\theta > 0$, `Metric.lowerIntermediateDim θ F` is the infimum over lower scaling. -/
theorem lowerIntermediateDim_of_pos (hθ : 0 < θ) (F : Set X) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : HasLowerIntermediateScaling θ s F), (s : ℝ≥0∞) := by
  simp only [lowerIntermediateDim, hθ.not_ge, ↓reduceIte]

/-- For $\theta > 0$, `Metric.upperIntermediateDim θ F` is the infimum over upper scaling. -/
theorem upperIntermediateDim_of_pos (hθ : 0 < θ) (F : Set X) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : HasUpperIntermediateScaling θ s F), (s : ℝ≥0∞) := by
  simp only [upperIntermediateDim, hθ.not_ge, ↓reduceIte]

/-- Lower $(\theta, s)$-intermediate scaling bounds `lowerIntermediateDim θ F` by $s$. -/
theorem lowerIntermediateDim_le_of_hasLowerIntermediateScaling
    (h : HasLowerIntermediateScaling θ s F) : lowerIntermediateDim θ F ≤ s := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [lowerIntermediateDim_of_nonpos hθ,
      eq_empty_of_hasLowerIntermediateScaling_of_nonpos hθ h, dimH_empty]
    exact zero_le
  · rw [lowerIntermediateDim_of_pos hθ]; exact iInf₂_le s h

/-- Upper $(\theta, s)$-intermediate scaling bounds `upperIntermediateDim θ F` by $s$. -/
theorem upperIntermediateDim_le_of_hasUpperIntermediateScaling
    (h : HasUpperIntermediateScaling θ s F) : upperIntermediateDim θ F ≤ s := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [upperIntermediateDim_of_nonpos hθ,
      eq_empty_of_hasLowerIntermediateScaling_of_nonpos hθ h.hasLowerIntermediateScaling,
      dimH_empty]
    exact zero_le
  · rw [upperIntermediateDim_of_pos hθ]; exact iInf₂_le s h

/-- Extraction of a lower $(\theta, s)$-scaling exponent below a strict bound ($\theta > 0$). -/
theorem exists_hasLowerIntermediateScaling_of_lt {t : ℝ≥0∞} (hθ : 0 < θ)
    (ht : lowerIntermediateDim θ F < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ HasLowerIntermediateScaling θ s F := by
  rw [lowerIntermediateDim_of_pos hθ] at ht; simp only [iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hs, hst⟩; exact ⟨s, hst, hs⟩

/-- Extraction of an upper $(\theta, s)$-scaling exponent below a strict bound ($\theta > 0$). -/
theorem exists_hasUpperIntermediateScaling_of_lt {t : ℝ≥0∞} (hθ : 0 < θ)
    (ht : upperIntermediateDim θ F < t) :
    ∃ s : ℝ≥0, (s : ℝ≥0∞) < t ∧ HasUpperIntermediateScaling θ s F := by
  rw [upperIntermediateDim_of_pos hθ] at ht; simp only [iInf_lt_iff, exists_prop] at ht
  rcases ht with ⟨s, hs, hst⟩; exact ⟨s, hst, hs⟩

/-- Comparison $\underline{\dim}_\theta(F) \le \overline{\dim}_\theta(F)$. -/
theorem lowerIntermediateDim_le_upperIntermediateDim (θ : ℝ) (F : Set X) :
    lowerIntermediateDim θ F ≤ upperIntermediateDim θ F := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [lowerIntermediateDim_of_nonpos hθ, upperIntermediateDim_of_nonpos hθ]
  · rw [upperIntermediateDim_of_pos hθ]
    exact le_iInf₂ fun _ hs ↦
      lowerIntermediateDim_le_of_hasLowerIntermediateScaling hs.hasLowerIntermediateScaling

/-! ### Finite Sets, Unbounded Sets, Monotonicity, Closure, and Finite Stability -/

/-- Subset monotonicity of lower $\theta$-intermediate dimension. -/
@[gcongr]
theorem lowerIntermediateDim_mono (hAB : A ⊆ B) :
    lowerIntermediateDim θ A ≤ lowerIntermediateDim θ B := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [lowerIntermediateDim_of_nonpos hθ, lowerIntermediateDim_of_nonpos hθ]; exact dimH_mono hAB
  · rw [lowerIntermediateDim_of_pos hθ B]
    exact le_iInf₂ fun _ hs ↦
      lowerIntermediateDim_le_of_hasLowerIntermediateScaling (hs.mono_set hAB)

/-- Subset monotonicity of upper $\theta$-intermediate dimension. -/
@[gcongr]
theorem upperIntermediateDim_mono (hAB : A ⊆ B) :
    upperIntermediateDim θ A ≤ upperIntermediateDim θ B := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [upperIntermediateDim_of_nonpos hθ, upperIntermediateDim_of_nonpos hθ]; exact dimH_mono hAB
  · rw [upperIntermediateDim_of_pos hθ B]
    exact le_iInf₂ fun _ hs ↦
      upperIntermediateDim_le_of_hasUpperIntermediateScaling (hs.mono_set hAB)

/-- Every finite subset $F \subseteq X$ has upper $\theta$-intermediate dimension $0$. -/
theorem _root_.Set.Finite.upperIntermediateDim_eq_zero (hF : F.Finite) :
    upperIntermediateDim θ F = 0 := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [upperIntermediateDim_of_nonpos hθ]; exact dimH_finite hF
  · refine le_antisymm (le_of_forall_gt fun b hb ↦ ?_) zero_le
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp (zero_le.trans_lt hb) with ⟨s, hs0, hsb⟩
    have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs0
    refine (upperIntermediateDim_le_of_hasUpperIntermediateScaling ⟨hF.isBounded, ?_⟩).trans_lt hsb
    intro ε hε
    classical
    rcases Nat.eq_zero_or_pos hF.toFinset.card with hcard0 | hcard_pos
    · refine ⟨1, zero_lt_one, fun _ _ _ ↦
        ⟨∅, ?_, fun _ h ↦ False.elim (by simp at h), by simpa using hε.le⟩⟩
      have hF_empty : F = ∅ := by
        simpa using congrArg (fun S : Finset X ↦ (S : Set X)) (Finset.card_eq_zero.mp hcard0)
      simp [hF_empty]
    · have hm_pos : (0 : ℝ) < hF.toFinset.card := Nat.cast_pos.mpr hcard_pos
      let δ₀ : ℝ := (ε / hF.toFinset.card) ^ (θ / (s : ℝ))
      refine ⟨δ₀, Real.rpow_pos_of_pos (div_pos hε hm_pos) _,
        fun δ hδ0 hδ_le ↦ ⟨hF.toFinset.image singleton, ?_, ?_, ?_⟩⟩
      · exact fun x hx ↦
          mem_iUnion₂.mpr ⟨{x}, Finset.mem_image.mpr ⟨x, hF.mem_toFinset.mpr hx, rfl⟩, rfl⟩
      · intro u hu; rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩; simp
      · have hterm_le : ∀ u ∈ hF.toFinset.image singleton,
            max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤ ε / hF.toFinset.card := fun u hu ↦ by
          rcases Finset.mem_image.mp hu with ⟨_, _, rfl⟩
          rw [diam_singleton, max_eq_right (Real.rpow_pos_of_pos hδ0 θ⁻¹).le,
            ← Real.rpow_mul hδ0.le]
          refine (Real.rpow_le_rpow hδ0.le hδ_le
            (mul_nonneg (inv_nonneg.mpr hθ.le) s.coe_nonneg)).trans_eq ?_
          dsimp [δ₀]; rw [← Real.rpow_mul (div_pos hε hm_pos).le]
          have hexp : θ / (s : ℝ) * (θ⁻¹ * (s : ℝ)) = 1 := by field_simp [hθ.ne', hs_pos.ne']
          rw [hexp, Real.rpow_one]
        calc
          ∑ u ∈ hF.toFinset.image singleton, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ)
            ≤ ((hF.toFinset.image singleton).card : ℝ) * (ε / hF.toFinset.card) := by
              simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm_le
          _ ≤ (hF.toFinset.card : ℝ) * (ε / hF.toFinset.card) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_image_le)
                (div_pos hε hm_pos).le
          _ = ε := mul_div_cancel₀ ε hm_pos.ne'

/-- Every finite subset $F \subseteq X$ has lower $\theta$-intermediate dimension $0$. -/
theorem _root_.Set.Finite.lowerIntermediateDim_eq_zero (hF : F.Finite) :
    lowerIntermediateDim θ F = 0 :=
  le_antisymm
    ((lowerIntermediateDim_le_upperIntermediateDim θ F).trans_eq hF.upperIntermediateDim_eq_zero)
    zero_le

/-- The empty set has lower $\theta$-intermediate dimension $0$. -/
@[simp]
theorem lowerIntermediateDim_empty (θ : ℝ) : lowerIntermediateDim θ (∅ : Set X) = 0 :=
  finite_empty.lowerIntermediateDim_eq_zero

/-- The empty set has upper $\theta$-intermediate dimension $0$. -/
@[simp]
theorem upperIntermediateDim_empty (θ : ℝ) : upperIntermediateDim θ (∅ : Set X) = 0 :=
  finite_empty.upperIntermediateDim_eq_zero

/-- Every singleton has lower $\theta$-intermediate dimension $0$. -/
@[simp]
theorem lowerIntermediateDim_singleton (θ : ℝ) (x : X) :
    lowerIntermediateDim θ ({x} : Set X) = 0 := (finite_singleton x).lowerIntermediateDim_eq_zero

/-- Every singleton has upper $\theta$-intermediate dimension $0$. -/
@[simp]
theorem upperIntermediateDim_singleton (θ : ℝ) (x : X) :
    upperIntermediateDim θ ({x} : Set X) = 0 := (finite_singleton x).upperIntermediateDim_eq_zero

/-- For $\theta > 0$, unbounded $F \subseteq X$ has $\underline{\dim}_\theta(F) = \infty$. -/
theorem lowerIntermediateDim_eq_top_of_not_isBounded (hθ : 0 < θ)
    (hF : ¬ Bornology.IsBounded F) : lowerIntermediateDim θ F = ⊤ := by
  simp only [lowerIntermediateDim_of_pos hθ, iInf_eq_top]; exact fun _ hs ↦ (hF hs.1).elim

/-- For $\theta > 0$, unbounded $F \subseteq X$ has $\overline{\dim}_\theta(F) = \infty$. -/
theorem upperIntermediateDim_eq_top_of_not_isBounded (hθ : 0 < θ)
    (hF : ¬ Bornology.IsBounded F) : upperIntermediateDim θ F = ⊤ := by
  simp only [upperIntermediateDim_of_pos hθ, iInf_eq_top]; exact fun _ hs ↦ (hF hs.1).elim

/-- Hausdorff dimension bounds lower $\theta$-intermediate dimension from below. -/
theorem dimH_le_lowerIntermediateDim (θ : ℝ) (F : Set X) :
    dimH F ≤ lowerIntermediateDim θ F := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [lowerIntermediateDim_of_nonpos hθ]
  · borelize X; rw [lowerIntermediateDim_of_pos hθ]
    refine le_iInf₂ fun s hs ↦ dimH_le_of_hausdorffMeasure_ne_top ?_
    have hinv_pos : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ := fun _ ↦ inv_pos.mpr (by positivity)
    choose δ hδ0 hδ_le U hFU hediam hsum using fun n : ℕ ↦ hs.2 (hinv_pos n) (hinv_pos n)
    let ι : ℕ → Type _ := fun n ↦ {u : Set X // u ∈ U n}
    let t : ∀ n : ℕ, ι n → Set X := fun _ i ↦ i.val
    let r : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (δ n)
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := squeeze_zero (fun n ↦ (hδ0 n).le) hδ_le
      (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hr_tendsto : Tendsto r atTop (𝓝 0) := by
      simpa only [r, Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hδ_tendsto
    have hmeas_le : μH[(s : ℝ)] F ≤ liminf (fun n ↦ ∑ i : ι n, ediam (t n i) ^ (s : ℝ)) atTop :=
      Measure.hausdorffMeasure_le_liminf_sum (s : ℝ) F r hr_tendsto t
        (Eventually.of_forall fun n i ↦ hediam n i.val i.property)
        (Eventually.of_forall fun n x hx ↦ by
          rcases mem_iUnion₂.mp (hFU n hx) with ⟨u, hu, hxu⟩; exact mem_iUnion.mpr ⟨⟨u, hu⟩, hxu⟩)
    have hsum_le : ∀ n : ℕ,
        (∑ i : ι n, ediam (t n i) ^ (s : ℝ)) ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := fun n ↦ by
      have hterm : ∀ u ∈ U n,
          ediam u ^ (s : ℝ) ≤ ENNReal.ofReal (max (diam u) (δ n ^ θ⁻¹) ^ (s : ℝ)) := fun u hu ↦ by
        have hed_eq : ediam u = ENNReal.ofReal (diam u) :=
          (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam n u hu))).symm
        rw [hed_eq, ENNReal.ofReal_rpow_of_nonneg diam_nonneg s.coe_nonneg]
        exact ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow diam_nonneg (le_max_left _ _) s.coe_nonneg)
      calc
        ∑ i : ι n, ediam (t n i) ^ (s : ℝ)
          = ∑ u ∈ U n, ediam u ^ (s : ℝ) := Finset.sum_coe_sort (U n) (fun u ↦ ediam u ^ (s : ℝ))
        _ ≤ ENNReal.ofReal (∑ u ∈ U n, max (diam u) (δ n ^ θ⁻¹) ^ (s : ℝ)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun u _ ↦ max_diam_rpow_nonneg u (hδ0 n) θ (s : ℝ)]
          exact Finset.sum_le_sum hterm
        _ ≤ ENNReal.ofReal (((n : ℝ) + 1)⁻¹) := ENNReal.ofReal_le_ofReal (hsum n)
    have hinv_tendsto : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (((n : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, one_div, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hzero : μH[(s : ℝ)] F = 0 := le_antisymm (hmeas_le.trans
      ((liminf_le_liminf (Eventually.of_forall hsum_le)).trans_eq hinv_tendsto.liminf_eq)) zero_le
    simp [hzero]

/-- Parameter monotonicity of lower $\theta$-intermediate dimension. -/
theorem lowerIntermediateDim_mono_theta (hθφ : θ ≤ φ) (F : Set X) :
    lowerIntermediateDim θ F ≤ lowerIntermediateDim φ F := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [lowerIntermediateDim_of_nonpos hθ]; exact dimH_le_lowerIntermediateDim φ F
  · rw [lowerIntermediateDim_of_pos (hθ.trans_le hθφ)]
    exact le_iInf₂ fun _ hs ↦
      lowerIntermediateDim_le_of_hasLowerIntermediateScaling (hs.mono_theta hθ hθφ)

/-- Parameter monotonicity of upper $\theta$-intermediate dimension. -/
theorem upperIntermediateDim_mono_theta (hθφ : θ ≤ φ) (F : Set X) :
    upperIntermediateDim θ F ≤ upperIntermediateDim φ F := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [upperIntermediateDim_of_nonpos hθ]
    exact (dimH_le_lowerIntermediateDim φ F).trans
      (lowerIntermediateDim_le_upperIntermediateDim φ F)
  · rw [upperIntermediateDim_of_pos (hθ.trans_le hθφ)]
    exact le_iInf₂ fun _ hs ↦
      upperIntermediateDim_le_of_hasUpperIntermediateScaling (hs.mono_theta hθ hθφ)

/-- Closure invariance of lower $\theta$-intermediate dimension for $\theta > 0$. -/
@[simp]
theorem lowerIntermediateDim_closure_of_pos (hθ : 0 < θ) (F : Set X) :
    lowerIntermediateDim θ (_root_.closure F) = lowerIntermediateDim θ F :=
  le_antisymm (by rw [lowerIntermediateDim_of_pos hθ F]; exact le_iInf₂ fun _ hs ↦
    lowerIntermediateDim_le_of_hasLowerIntermediateScaling hs.closure)
    (lowerIntermediateDim_mono subset_closure)

/-- Closure invariance of upper $\theta$-intermediate dimension for $\theta > 0$. -/
@[simp]
theorem upperIntermediateDim_closure_of_pos (hθ : 0 < θ) (F : Set X) :
    upperIntermediateDim θ (_root_.closure F) = upperIntermediateDim θ F :=
  le_antisymm (by rw [upperIntermediateDim_of_pos hθ F]; exact le_iInf₂ fun _ hs ↦
    upperIntermediateDim_le_of_hasUpperIntermediateScaling hs.closure)
    (upperIntermediateDim_mono subset_closure)

/-- Finite union stability of upper $\theta$-intermediate dimension. -/
@[simp]
theorem upperIntermediateDim_union (θ : ℝ) (A B : Set X) :
    upperIntermediateDim θ (A ∪ B) = max (upperIntermediateDim θ A) (upperIntermediateDim θ B) := by
  rcases le_or_gt θ 0 with hθ | hθ
  · simp only [upperIntermediateDim_of_nonpos hθ, dimH_union]
  · refine le_antisymm (le_of_forall_gt fun b hb ↦ ?_)
      (max_le (upperIntermediateDim_mono subset_union_left)
        (upperIntermediateDim_mono subset_union_right))
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hmt, htb⟩
    obtain ⟨s₁, hs₁t, hs₁⟩ :=
      exists_hasUpperIntermediateScaling_of_lt hθ ((le_max_left _ _).trans_lt hmt)
    obtain ⟨s₂, hs₂t, hs₂⟩ :=
      exists_hasUpperIntermediateScaling_of_lt hθ ((le_max_right _ _).trans_lt hmt)
    exact (upperIntermediateDim_le_of_hasUpperIntermediateScaling
      ((hs₁.mono_exp hθ (ENNReal.coe_le_coe.mp hs₁t.le)).union
        (hs₂.mono_exp hθ (ENNReal.coe_le_coe.mp hs₂t.le)))).trans_lt htb

end DimensionBasicAPI

end Dimensions

/-! ### Lipschitz Upper Bounds and Bi-Lipschitz Invariance -/

section LipschitzInvariance

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

private lemma ediam_image_inter_le_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {F u : Set X}
    (hf : LipschitzOnWith K f F) : ediam (f '' (u ∩ F)) ≤ K * ediam u := by
  refine ediam_le ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (hf hx.2 hy.2).trans (mul_le_mul_of_nonneg_left (edist_le_ediam_of_mem hx.1 hy.1) zero_le)

private lemma lipschitz_cover_step {K s : ℝ≥0} {θ δ ε : ℝ} {f : X → Y} {F : Set X}
    {U : Finset (Set X)} (hf : LipschitzOnWith K f F) (hδ0 : 0 < δ)
    (hFU : F ⊆ ⋃ u ∈ U, u) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ)
    (hsum : ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) ≤
      ε / max (max (K : ℝ) 1) (max (K : ℝ) 1 ^ θ⁻¹) ^ (s : ℝ)) :
    ∃ V : Finset (Set Y),
      f '' F ⊆ ⋃ v ∈ V, v ∧ (∀ v ∈ V, ediam v ≤ ENNReal.ofReal (max (K : ℝ) 1 * δ)) ∧
      ∑ v ∈ V, max (diam v) ((max (K : ℝ) 1 * δ) ^ θ⁻¹) ^ (s : ℝ) ≤ ε := by
  classical
  set L : ℝ := max (K : ℝ) 1
  have hL_pos : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  set M : ℝ := max L (L ^ θ⁻¹)
  have hM_pos : 0 < M := hL_pos.trans_le (le_max_left _ _)
  have hMs_pos : 0 < M ^ (s : ℝ) := Real.rpow_pos_of_pos hM_pos _
  refine ⟨U.image (fun u ↦ f '' (u ∩ F)), ?_, ?_, ?_⟩
  · rintro _ ⟨x, hxF, rfl⟩
    rcases mem_iUnion₂.mp (hFU hxF) with ⟨u, huU, hxu⟩
    exact mem_iUnion₂.mpr ⟨f '' (u ∩ F), Finset.mem_image_of_mem _ huU,
      mem_image_of_mem f ⟨hxu, hxF⟩⟩
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, huU, rfl⟩
    calc
      ediam (f '' (u ∩ F)) ≤ K * ediam u := ediam_image_inter_le_of_lipschitzOnWith hf
      _ ≤ K * ENNReal.ofReal δ := mul_le_mul_of_nonneg_left (hediam u huU) zero_le
      _ = ENNReal.ofReal ((K : ℝ) * δ) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul K.coe_nonneg]
      _ ≤ ENNReal.ofReal (L * δ) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ0.le)
  · refine (Finset.sum_image_le_of_nonneg fun u _ ↦
      max_diam_rpow_nonneg _ (mul_pos hL_pos hδ0) θ (s : ℝ)).trans ?_
    have hterm : ∀ u ∈ U,
        max (diam (f '' (u ∩ F))) ((L * δ) ^ θ⁻¹) ^ (s : ℝ) ≤
          M ^ (s : ℝ) * max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := fun u hu ↦ by
      have hu_top : ediam u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u hu)
      have hdiam_le : diam (f '' (u ∩ F)) ≤ L * diam u := by
        calc
          diam (f '' (u ∩ F)) ≤ ((K : ℝ≥0∞) * ediam u).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hu_top)
              (ediam_image_inter_le_of_lipschitzOnWith hf)
          _ = (K : ℝ) * diam u := by rw [ENNReal.toReal_mul, ENNReal.coe_toReal]; rfl
          _ ≤ L * diam u := mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg
      have hmax_le : max (diam (f '' (u ∩ F))) ((L * δ) ^ θ⁻¹) ≤ M * max (diam u) (δ ^ θ⁻¹) := by
        refine max_le
          (hdiam_le.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) diam_nonneg).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hM_pos.le))) ?_
        rw [Real.mul_rpow hL_pos.le hδ0.le]
        exact (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_pos_of_pos hδ0 _).le).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hM_pos.le)
      exact (Real.rpow_le_rpow
        ((Real.rpow_pos_of_pos (mul_pos hL_pos hδ0) θ⁻¹).le.trans (le_max_right _ _))
        hmax_le s.coe_nonneg).trans_eq
        (Real.mul_rpow hM_pos.le ((Real.rpow_pos_of_pos hδ0 θ⁻¹).le.trans (le_max_right _ _)))
    calc
      ∑ u ∈ U, max (diam (f '' (u ∩ F))) ((L * δ) ^ θ⁻¹) ^ (s : ℝ)
        ≤ M ^ (s : ℝ) * ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      _ ≤ M ^ (s : ℝ) * (ε / M ^ (s : ℝ)) := mul_le_mul_of_nonneg_left hsum hMs_pos.le
      _ = ε := mul_div_cancel₀ ε hMs_pos.ne'

private lemma isBounded_image_of_lipschitzOnWith {K : ℝ≥0} {f : X → Y} {F : Set X}
    (hf : LipschitzOnWith K f F) (hF : Bornology.IsBounded F) : Bornology.IsBounded (f '' F) := by
  rw [isBounded_iff_ediam_ne_top]
  have hed : ediam (f '' F) ≤ K * ediam F := by
    simpa only [inter_self] using ediam_image_inter_le_of_lipschitzOnWith hf (u := F)
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (isBounded_iff_ediam_ne_top.mp hF)) hed

private lemma hasLowerIntermediateScaling_image {K s : ℝ≥0} {θ : ℝ} {f : X → Y} {F : Set X}
    (hf : LipschitzOnWith K f F) (h : HasLowerIntermediateScaling θ s F) :
    HasLowerIntermediateScaling θ s (f '' F) := by
  have hL_pos : 0 < max (K : ℝ) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hMs_pos : 0 < max (max (K : ℝ) 1) (max (K : ℝ) 1 ^ θ⁻¹) ^ (s : ℝ) :=
    Real.rpow_pos_of_pos (hL_pos.trans_le (le_max_left _ _)) _
  refine ⟨isBounded_image_of_lipschitzOnWith hf h.1, fun ε δ₀ hε hδ₀ ↦ ?_⟩
  obtain ⟨δ, hδ0, hδ_le, _, hFU, hediam, hsum⟩ := h.2 (div_pos hε hMs_pos) (div_pos hδ₀ hL_pos)
  exact ⟨max (K : ℝ) 1 * δ, mul_pos hL_pos hδ0, (le_div_iff₀' hL_pos).mp hδ_le,
    lipschitz_cover_step hf hδ0 hFU hediam hsum⟩

private lemma hasUpperIntermediateScaling_image {K s : ℝ≥0} {θ : ℝ} {f : X → Y} {F : Set X}
    (hf : LipschitzOnWith K f F) (h : HasUpperIntermediateScaling θ s F) :
    HasUpperIntermediateScaling θ s (f '' F) := by
  have hL_pos : 0 < max (K : ℝ) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hMs_pos : 0 < max (max (K : ℝ) 1) (max (K : ℝ) 1 ^ θ⁻¹) ^ (s : ℝ) :=
    Real.rpow_pos_of_pos (hL_pos.trans_le (le_max_left _ _)) _
  refine ⟨isBounded_image_of_lipschitzOnWith hf h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hcov⟩ := h.2 (div_pos hε hMs_pos)
  refine ⟨max (K : ℝ) 1 * δ₀, mul_pos hL_pos hδ₀, fun δ' hδ'0 hδ'_le ↦ ?_⟩
  obtain ⟨_, hFU, hediam, hsum⟩ := hcov (div_pos hδ'0 hL_pos) ((div_le_iff₀' hL_pos).mpr hδ'_le)
  simpa only [mul_div_cancel₀ δ' hL_pos.ne'] using
    lipschitz_cover_step hf (div_pos hδ'0 hL_pos) hFU hediam hsum

end LipschitzInvariance

section MetricLipschitzInvariance

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- A $K$-Lipschitz map on $F$ does not increase lower $\theta$-intermediate dimension. -/
theorem _root_.LipschitzOnWith.lowerIntermediateDim_image_le {K : ℝ≥0} {θ : ℝ}
    {f : X → Y} {F : Set X} (hf : LipschitzOnWith K f F) :
    lowerIntermediateDim θ (f '' F) ≤ lowerIntermediateDim θ F := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [lowerIntermediateDim_of_nonpos hθ, lowerIntermediateDim_of_nonpos hθ]
    exact hf.dimH_image_le
  · rw [lowerIntermediateDim_of_pos hθ F]
    exact le_iInf₂ fun _ hs ↦ lowerIntermediateDim_le_of_hasLowerIntermediateScaling
      (hasLowerIntermediateScaling_image hf hs)

/-- A $K$-Lipschitz map on $F$ does not increase upper $\theta$-intermediate dimension. -/
theorem _root_.LipschitzOnWith.upperIntermediateDim_image_le {K : ℝ≥0} {θ : ℝ}
    {f : X → Y} {F : Set X} (hf : LipschitzOnWith K f F) :
    upperIntermediateDim θ (f '' F) ≤ upperIntermediateDim θ F := by
  rcases le_or_gt θ 0 with hθ | hθ
  · rw [upperIntermediateDim_of_nonpos hθ, upperIntermediateDim_of_nonpos hθ]
    exact hf.dimH_image_le
  · rw [upperIntermediateDim_of_pos hθ F]
    exact le_iInf₂ fun _ hs ↦ upperIntermediateDim_le_of_hasUpperIntermediateScaling
      (hasUpperIntermediateScaling_image hf hs)

private lemma exists_lipschitzOnWith_inv_of_antilipschitzOnWith {K₁ : ℝ≥0} {f : X → Y}
    {F : Set X} (hF : F.Nonempty) (hf : AntilipschitzOnWith K₁ f F) :
    ∃ g : Y → X, g '' (f '' F) = F ∧ LipschitzOnWith K₁ g (f '' F) := by
  classical
  rcases hF with ⟨x₀, _⟩
  let g : Y → X := fun y ↦ if h : ∃ x ∈ F, f x = y then Classical.choose h else x₀
  have hg_apply : ∀ x ∈ F, g (f x) = x := fun x hx ↦ by
    have hex : ∃ x' ∈ F, f x' = f x := ⟨x, hx, rfl⟩; simp only [g, hex, ↓reduceDIte]
    exact hf.injOn (Classical.choose_spec hex).1 hx (Classical.choose_spec hex).2
  refine ⟨g, ?_, ?_⟩
  · ext x; constructor
    · rintro ⟨_, ⟨z, hzF, rfl⟩, rfl⟩; rwa [hg_apply z hzF]
    · exact fun hx ↦ ⟨f x, mem_image_of_mem f hx, hg_apply x hx⟩
  · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    rw [hg_apply x₁ hx₁, hg_apply x₂ hx₂]; exact hf hx₁ hx₂

/-- Bi-Lipschitz invariance of lower $\theta$-intermediate dimension on subsets. -/
theorem _root_.BiLipschitzOnWith.lowerIntermediateDim_image {K₁ K₂ : ℝ≥0} {θ : ℝ}
    {f : X → Y} {F : Set X} (hf : BiLipschitzOnWith K₁ K₂ f F) :
    lowerIntermediateDim θ (f '' F) = lowerIntermediateDim θ F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · obtain ⟨g, hgF, hg⟩ :=
      exists_lipschitzOnWith_inv_of_antilipschitzOnWith hF hf.antilipschitzOnWith
    exact le_antisymm hf.lipschitzOnWith.lowerIntermediateDim_image_le
      (by simpa only [hgF] using hg.lowerIntermediateDim_image_le)

/-- Bi-Lipschitz invariance of upper $\theta$-intermediate dimension on subsets. -/
theorem _root_.BiLipschitzOnWith.upperIntermediateDim_image {K₁ K₂ : ℝ≥0} {θ : ℝ}
    {f : X → Y} {F : Set X} (hf : BiLipschitzOnWith K₁ K₂ f F) :
    upperIntermediateDim θ (f '' F) = upperIntermediateDim θ F := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · obtain ⟨g, hgF, hg⟩ :=
      exists_lipschitzOnWith_inv_of_antilipschitzOnWith hF hf.antilipschitzOnWith
    exact le_antisymm hf.lipschitzOnWith.upperIntermediateDim_image_le
      (by simpa only [hgF] using hg.upperIntermediateDim_image_le)

end MetricLipschitzInvariance

/-! ### Exact Endpoint Evaluations ($\theta = 0, 1$) and Dimension Hierarchy -/

section EndpointsAndHierarchy

variable {X : Type*} [MetricSpace X]

/-- At $\theta = 0$, lower intermediate dimension equals Hausdorff dimension. -/
@[simp]
theorem lowerIntermediateDim_zero (F : Set X) : lowerIntermediateDim 0 F = dimH F :=
  lowerIntermediateDim_of_nonpos le_rfl F

/-- At $\theta = 0$, upper intermediate dimension equals Hausdorff dimension. -/
@[simp]
theorem upperIntermediateDim_zero (F : Set X) : upperIntermediateDim 0 F = dimH F :=
  upperIntermediateDim_of_nonpos le_rfl F

private lemma sum_max_diam_one_eq {U : Finset (Set X)} {δ : ℝ} {s : ℝ≥0} (hδ : 0 < δ)
    (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) :
    ∑ u ∈ U, max (diam u) (δ ^ (1 : ℝ)⁻¹) ^ (s : ℝ) = (U.card : ℝ) * δ ^ (s : ℝ) := by
  have hterm : ∀ u ∈ U, max (diam u) (δ ^ (1 : ℝ)⁻¹) ^ (s : ℝ) = δ ^ (s : ℝ) := fun u hu ↦ by
    rw [inv_one, Real.rpow_one, max_eq_right (diam_le_of_ediam_le_ofReal hδ.le (hediam u hu))]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

private lemma coveringNumber_bound_of_intermed_one {r s : ℝ≥0} {F : Set X} {U : Finset (Set X)}
    (hr : 0 < r) (hFU : F ⊆ ⋃ u ∈ U, u)
    (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal (r : ℝ))
    (hsum : ∑ u ∈ U, max (diam u) ((r : ℝ) ^ (1 : ℝ)⁻¹) ^ (s : ℝ) ≤ 1) :
    (coveringNumber r F : ℝ≥0∞) ≤ ↑(r⁻¹ ^ (s : ℝ)) := by
  classical
  rw [sum_max_diam_one_eq (NNReal.coe_pos.mpr hr) hediam] at hsum
  let U' : Finset (Set X) := U.filter fun u ↦ (F ∩ u).Nonempty
  choose g hgF hgu using fun u : U' ↦ (Finset.mem_filter.mp u.property).2
  let D : Finset X := Finset.univ.image g
  have hDF : (D : Set X) ⊆ F := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨u, _, rfl⟩; exact hgF u
  have hcov : IsCover r F (D : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    intro y hyF
    rcases mem_iUnion₂.mp (hFU hyF) with ⟨u, huU, hyu⟩
    let u₀ : U' := ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨y, hyF, hyu⟩⟩⟩
    refine mem_iUnion₂.mpr ⟨g u₀,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ u₀)), ?_⟩
    rw [mem_closedBall, ← ENNReal.ofReal_le_ofReal_iff r.coe_nonneg, ← edist_dist]
    exact (edist_le_ediam_of_mem hyu (hgu u₀)).trans (hediam u huU)
  have hcard_nat : D.card ≤ U.card := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_coe]
    exact Finset.card_filter_le _ _
  have hcard : coveringNumber r F ≤ U.card :=
    (hcov.coveringNumber_le_encard hDF).trans
      ((Set.encard_coe_eq_coe_finsetCard D).trans_le (Nat.cast_le.mpr hcard_nat))
  have hbound : ((U.card : ℕ) : ℝ≥0∞) ≤ ↑(r⁻¹ ^ (s : ℝ)) := by
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    rw [Real.inv_rpow r.coe_nonneg, ← one_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hr _)).mpr hsum
  have hcard_enn : (coveringNumber r F : ℝ≥0∞) ≤ ((U.card : ℕ) : ℝ≥0∞) := by
    simpa using ENat.toENNReal_mono hcard
  exact hcard_enn.trans hbound

private lemma intermed_one_cover_of_coveringNumber_le {r C s t : ℝ≥0} {ε : ℝ} {F : Set X}
    (hr : 0 < r) (hst : s < t) (hε : 0 < ε)
    (hr_pow : (r : ℝ) ≤ (ε / ((C : ℝ) * (2 : ℝ) ^ (t : ℝ) + 1)) ^ (((t : ℝ) - (s : ℝ))⁻¹))
    (hcov : (coveringNumber r F : ℝ≥0∞) ≤ ↑(C * r⁻¹ ^ (s : ℝ))) :
    ∃ U : Finset (Set X),
      F ⊆ ⋃ u ∈ U, u ∧ (∀ u ∈ U, ediam u ≤ ENNReal.ofReal (2 * (r : ℝ))) ∧
      ∑ u ∈ U, max (diam u) ((2 * (r : ℝ)) ^ (1 : ℝ)⁻¹) ^ (t : ℝ) ≤ ε := by
  classical
  have hne_top : coveringNumber r F ≠ ⊤ := fun htop ↦
    (lt_of_le_of_lt (htop ▸ hcov) ENNReal.coe_lt_top).false
  let S : Finset X := (finite_minimalCover (ε := r) (A := F)).toFinset
  let U : Finset (Set X) := S.image fun x ↦ closedBall x (r : ℝ)
  have hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal (2 * (r : ℝ)) := fun u hu ↦ by
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
    refine ediam_le fun a ha b hb ↦ ?_
    rw [mem_closedBall] at ha hb
    calc
      edist a b ≤ edist a x + edist x b := edist_triangle a x b
      _ = ENNReal.ofReal (dist a x) + ENNReal.ofReal (dist b x) := by
          rw [edist_dist, edist_dist, dist_comm x b]
      _ ≤ 2 * (r : ℝ≥0∞) := by
          simpa [ENNReal.ofReal_coe_nnreal, two_mul] using
            add_le_add (ENNReal.ofReal_le_ofReal ha) (ENNReal.ofReal_le_ofReal hb)
  refine ⟨U, fun y hyF ↦ ?_, hediam, ?_⟩
  · rcases mem_iUnion₂.mp
      (isCover_iff_subset_iUnion_closedBall.mp (isCover_minimalCover hne_top) hyF)
      with ⟨x, hx, hyx⟩
    exact mem_iUnion₂.mpr ⟨closedBall x (r : ℝ),
      Finset.mem_image.mpr ⟨x, (Set.Finite.mem_toFinset _).mpr hx, rfl⟩, hyx⟩
  · have hS_eq : ((S.card : ℕ) : ℝ≥0∞) = (coveringNumber r F : ℝ≥0∞) := by
      have henc : ((S.card : ℕ) : ℕ∞) = (minimalCover r F).encard := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [← encard_minimalCover hne_top, ← henc]; simp
    have hU_enn : ((U.card : ℕ) : ℝ≥0∞) ≤ ↑(C * r⁻¹ ^ (s : ℝ)) :=
      (Nat.cast_le.mpr Finset.card_image_le).trans (hS_eq.trans_le hcov)
    rw [← ENNReal.coe_natCast, ENNReal.coe_le_coe, ← NNReal.coe_le_coe] at hU_enn
    have hcard : (U.card : ℝ) ≤ (C : ℝ) * ((r : ℝ)⁻¹) ^ (s : ℝ) := by simpa using hU_enn
    have hr_real : (0 : ℝ) < r := hr
    have hdiff_pos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (by exact_mod_cast hst)
    set K : ℝ := (C : ℝ) * (2 : ℝ) ^ (t : ℝ) + 1
    have hK_pos : 0 < K := by positivity
    rw [sum_max_diam_one_eq (by positivity) hediam]
    have hpow : (r : ℝ) ^ ((t : ℝ) - (s : ℝ)) ≤ ε / K :=
      (Real.rpow_le_rpow hr_real.le hr_pow hdiff_pos.le).trans_eq
        (by rw [← Real.rpow_mul (div_pos hε hK_pos).le,
          inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one])
    calc
      (U.card : ℝ) * (2 * (r : ℝ)) ^ (t : ℝ)
        ≤ ((C : ℝ) * ((r : ℝ)⁻¹) ^ (s : ℝ)) * ((2 : ℝ) ^ (t : ℝ) * (r : ℝ) ^ (t : ℝ)) := by
          rw [Real.mul_rpow zero_le_two hr_real.le]
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (C : ℝ) * (2 : ℝ) ^ (t : ℝ) * (r : ℝ) ^ ((t : ℝ) - (s : ℝ)) := by
          rw [Real.inv_rpow hr_real.le, Real.rpow_sub hr_real]; ring
      _ ≤ K * (ε / K) := mul_le_mul (by dsimp [K]; linarith) hpow (by positivity) hK_pos.le
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'

/-- At $\theta = 1$, lower intermediate dimension equals lower box-counting dimension. -/
@[simp]
theorem lowerIntermediateDim_one (F : Set X) : lowerIntermediateDim 1 F = lowerBoxDim F := by
  by_cases hF : Bornology.IsBounded F
  · refine le_antisymm (le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun b hb ↦ ?_) ?_
    · rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hst, htb⟩
      refine (lowerIntermediateDim_le_of_hasLowerIntermediateScaling
        ⟨hF, fun ε δ₀ hε hδ₀ ↦ ?_⟩).trans_lt htb
      set r_pow : ℝ := (ε / ((C : ℝ) * (2 : ℝ) ^ (t : ℝ) + 1)) ^ (((t : ℝ) - (s : ℝ))⁻¹)
      have hr_max_pos : 0 < min (δ₀ / 2) r_pow :=
        lt_min (half_pos hδ₀) (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _)
      obtain ⟨r, hr0, hr_le, hr_cov⟩ := hC.2 (Real.toNNReal_pos.mpr hr_max_pos)
      have hr_min : (r : ℝ) ≤ min (δ₀ / 2) r_pow := by
        simpa [Real.coe_toNNReal _ hr_max_pos.le] using NNReal.coe_le_coe.mpr hr_le
      exact ⟨2 * (r : ℝ), by positivity, by linarith [hr_min.trans (min_le_left _ _)],
        intermed_one_cover_of_coveringNumber_le hr0 (ENNReal.coe_lt_coe.mp hst) hε
          (hr_min.trans (min_le_right _ _)) hr_cov⟩
    · rw [lowerIntermediateDim_of_pos zero_lt_one]
      refine le_iInf₂ fun s hs ↦ lowerBoxDim_le_of_hasLowerBoxScaling (C := 1) ⟨hF, fun δ₀ hδ₀ ↦ ?_⟩
      obtain ⟨δ, hδ0, hδ_le, U, hFU, hed, hsum⟩ := hs.2 zero_lt_one (NNReal.coe_pos.mpr hδ₀)
      let r : ℝ≥0 := Real.toNNReal δ
      have hr_pos : 0 < r := Real.toNNReal_pos.mpr hδ0
      have hr_coe : (r : ℝ) = δ := Real.coe_toNNReal _ hδ0.le
      rw [← hr_coe] at hed hsum
      refine ⟨r, hr_pos, by rwa [← NNReal.coe_le_coe, hr_coe], ?_⟩
      simpa only [one_mul] using coveringNumber_bound_of_intermed_one hr_pos hFU hed hsum
  · rw [lowerIntermediateDim_eq_top_of_not_isBounded zero_lt_one hF,
      lowerBoxDim_eq_top_of_not_isBounded hF]

/-- At $\theta = 1$, upper intermediate dimension equals upper box-counting dimension. -/
@[simp]
theorem upperIntermediateDim_one (F : Set X) : upperIntermediateDim 1 F = upperBoxDim F := by
  by_cases hF : Bornology.IsBounded F
  · refine le_antisymm (le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun b hb ↦ ?_) ?_
    · rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hb with ⟨t, hst, htb⟩
      refine (upperIntermediateDim_le_of_hasUpperIntermediateScaling
        ⟨hF, fun ε hε ↦ ?_⟩).trans_lt htb
      set r_pow : ℝ := (ε / ((C : ℝ) * (2 : ℝ) ^ (t : ℝ) + 1)) ^ (((t : ℝ) - (s : ℝ))⁻¹)
      have hδ₀_pos : 0 < 2 * min 1 r_pow :=
        mul_pos two_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos (div_pos hε (by positivity)) _))
      refine ⟨2 * min 1 r_pow, hδ₀_pos, fun δ hδ0 hδ_le ↦ ?_⟩
      let r : ℝ≥0 := Real.toNNReal (δ / 2)
      have hr0 : 0 < r := Real.toNNReal_pos.mpr (half_pos hδ0)
      have hr_coe : (r : ℝ) = δ / 2 := Real.coe_toNNReal _ (half_pos hδ0).le
      have hr_min : (r : ℝ) ≤ min 1 r_pow := by rw [hr_coe]; linarith
      have hr1 : r ≤ 1 := by
        rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact hr_min.trans (min_le_left _ _)
      have h2r : 2 * (r : ℝ) = δ := by rw [hr_coe]; ring
      simpa only [h2r] using intermed_one_cover_of_coveringNumber_le hr0
        (ENNReal.coe_lt_coe.mp hst) hε (hr_min.trans (min_le_right _ _)) (hC.2 hr0 hr1)
    · rw [upperIntermediateDim_of_pos zero_lt_one]; refine le_iInf₂ fun s hs ↦ ?_
      obtain ⟨δ₀, hδ₀, hcov⟩ := hs.2 zero_lt_one
      let r₁ : ℝ≥0 := min (Real.toNNReal (δ₀ / 2)) 1
      have hr₁_pos : 0 < r₁ := lt_min (Real.toNNReal_pos.mpr (half_pos hδ₀)) zero_lt_one
      have hr₁_le_δ₀ : (r₁ : ℝ) ≤ δ₀ := by
        have hle := (NNReal.coe_le_coe.mpr (min_le_left (Real.toNNReal (δ₀ / 2)) 1)).trans_eq
          (Real.coe_toNNReal _ (half_pos hδ₀).le)
        linarith
      have hsmall : ∀ ⦃r : ℝ≥0⦄, 0 < r → (r : ℝ) ≤ δ₀ →
          (coveringNumber r F : ℝ≥0∞) ≤ ↑(r⁻¹ ^ (s : ℝ)) := fun r hr0 hr_le ↦
        let ⟨U, hFU, hed, hsum⟩ := hcov (NNReal.coe_pos.mpr hr0) hr_le
        coveringNumber_bound_of_intermed_one hr0 hFU hed hsum
      let C : ℝ≥0 := max 1 (r₁⁻¹ ^ (s : ℝ))
      refine upperBoxDim_le_of_hasBoxScaling (C := C) ⟨hF, fun r hr0 hr1 ↦ ?_⟩
      rcases le_or_gt (r : ℝ) δ₀ with hr_le | hr_gt
      · have h1 : r⁻¹ ^ (s : ℝ) ≤ C * r⁻¹ ^ (s : ℝ) := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_max_left 1 (r₁⁻¹ ^ (s : ℝ))) zero_le
        exact (hsmall hr0 hr_le).trans (ENNReal.coe_le_coe.mpr h1)
      · have hr₁_le_r : r₁ ≤ r := NNReal.coe_le_coe.mp (hr₁_le_δ₀.trans hr_gt.le)
        have hone_le : (1 : ℝ≥0) ≤ r⁻¹ ^ (s : ℝ) := by
          simpa only [NNReal.one_rpow] using
            NNReal.rpow_le_rpow ((one_le_inv₀ hr0).mpr hr1) s.coe_nonneg
        have hC_le : r₁⁻¹ ^ (s : ℝ) ≤ C * r⁻¹ ^ (s : ℝ) :=
          (le_max_right _ _).trans ((mul_one C).symm.trans_le
            (mul_le_mul_of_nonneg_left hone_le zero_le))
        exact (ENat.toENNReal_mono (coveringNumber_anti hr₁_le_r)).trans
          ((hsmall hr₁_pos hr₁_le_δ₀).trans (ENNReal.coe_le_coe.mpr hC_le))
  · rw [upperIntermediateDim_eq_top_of_not_isBounded zero_lt_one hF,
      upperBoxDim_eq_top_of_not_isBounded hF]

/-- For $\theta \le 1$, $\underline{\dim}_\theta(F) \le \underline{\dim}_{\mathrm{B}}(F)$. -/
theorem lowerIntermediateDim_le_lowerBoxDim {θ : ℝ} (hθ : θ ≤ 1) (F : Set X) :
    lowerIntermediateDim θ F ≤ lowerBoxDim F :=
  (lowerIntermediateDim_mono_theta hθ F).trans_eq (lowerIntermediateDim_one F)

/-- For $\theta \le 1$, $\overline{\dim}_\theta(F) \le \overline{\dim}_{\mathrm{B}}(F)$. -/
theorem upperIntermediateDim_le_upperBoxDim {θ : ℝ} (hθ : θ ≤ 1) (F : Set X) :
    upperIntermediateDim θ F ≤ upperBoxDim F :=
  (upperIntermediateDim_mono_theta hθ F).trans_eq (upperIntermediateDim_one F)

end EndpointsAndHierarchy

/-! ### Falconer--Fraser--Kempton Diameter-Window Cover Equivalences -/

section NormedCoverEquivalences

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

private lemma diam_closedBall_eq_two_mul (x : E) {r : ℝ} (hr : 0 ≤ r) :
    diam (closedBall x r) = 2 * r := by
  refine le_antisymm (diam_closedBall hr) ?_
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  let v : E := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_pos_iff.mpr hw).ne']
  have hy₁ : x + r • v ∈ closedBall x r := by
    rw [mem_closedBall, dist_self_add_left, norm_smul, hv, mul_one, Real.norm_of_nonneg hr]
  have hy₂ : x - r • v ∈ closedBall x r := by
    rw [mem_closedBall, sub_eq_add_neg, dist_self_add_left, norm_neg, norm_smul, hv, mul_one,
      Real.norm_of_nonneg hr]
  have heq : (x + r • v) - (x - r • v) = (2 * r) • v := by rw [two_mul, add_smul]; abel
  have hdist : dist (x + r • v) (x - r • v) = 2 * r := by
    rw [dist_eq_norm, heq, norm_smul, hv, mul_one, Real.norm_of_nonneg (mul_nonneg zero_le_two hr)]
  exact hdist ▸ dist_le_diam_of_mem isBounded_closedBall hy₁ hy₂

private lemma enlarge_cover_to_diam_bounds {F : Set E} {θ δ : ℝ} (r_lo r_hi r_ball M : ℝ)
    {s : ℝ≥0} {U : Finset (Set E)} (hδ : 0 < δ) (hr_ball : 0 ≤ r_ball) (hM : 1 ≤ M)
    (hδ_hi : δ ≤ r_hi) (hball_lo : r_lo ≤ 2 * r_ball) (hball_hi : 2 * r_ball ≤ r_hi)
    (hsmall_rad : ∀ u ∈ U, diam u < r_lo → diam u ≤ r_ball) (hball_M : 2 * r_ball ≤ M * δ ^ θ⁻¹)
    (hFU : F ⊆ ⋃ u ∈ U, u) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal δ) :
    ∃ V : Finset (Set E), F ⊆ ⋃ v ∈ V, v ∧ (∀ v ∈ V, r_lo ≤ diam v ∧ diam v ≤ r_hi) ∧
      ∑ v ∈ V, diam v ^ (s : ℝ) ≤ M ^ (s : ℝ) * ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
  classical
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  let U_ne : Finset (Set E) := U.filter Set.Nonempty
  choose x_u hx_u using fun u : U_ne ↦ (Finset.mem_filter.mp u.property).2
  let mkSet : U_ne → Set E := fun u ↦ if r_lo ≤ diam u.val then u.val else closedBall (x_u u) r_ball
  refine ⟨Finset.univ.image mkSet, fun y hyF ↦ ?_, fun v hv ↦ ?_, ?_⟩
  · rcases mem_iUnion₂.mp (hFU hyF) with ⟨u, huU, hyu⟩
    let u₀ : U_ne := ⟨u, Finset.mem_filter.mpr ⟨huU, ⟨y, hyu⟩⟩⟩
    refine mem_iUnion₂.mpr ⟨mkSet u₀, Finset.mem_image_of_mem _ (Finset.mem_univ u₀), ?_⟩
    dsimp [mkSet]; split_ifs with hge
    · exact hyu
    · rw [mem_closedBall]
      exact (dist_le_diam_of_mem (isBounded_iff_ediam_ne_top.mpr
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hediam u huU))) hyu (hx_u u₀)).trans
        (hsmall_rad u huU (lt_of_not_ge hge))
  · rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; dsimp [mkSet]; split_ifs with hge
    · exact ⟨hge, (diam_le_of_ediam_le_ofReal hδ.le (hediam u.val
        (Finset.mem_filter.mp u.property).1)).trans
        hδ_hi⟩
    · rw [diam_closedBall_eq_two_mul (x_u u) hr_ball]; exact ⟨hball_lo, hball_hi⟩
  · refine (Finset.sum_image_le_of_nonneg fun _ _ ↦ Real.rpow_nonneg diam_nonneg _).trans ?_
    have hterm : ∀ u : U_ne,
        diam (mkSet u) ^ (s : ℝ) ≤ M ^ (s : ℝ) * max (diam u.val) (δ ^ θ⁻¹) ^ (s : ℝ) := fun u ↦ by
      have hdiam_le : diam (mkSet u) ≤ M * max (diam u.val) (δ ^ θ⁻¹) := by
        dsimp [mkSet]; split_ifs with hge
        · exact ((one_mul (diam u.val)).symm.trans_le
            (mul_le_mul_of_nonneg_right hM diam_nonneg)).trans
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hM_pos.le)
        · rw [diam_closedBall_eq_two_mul (x_u u) hr_ball]
          exact hball_M.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hM_pos.le)
      exact (Real.rpow_le_rpow diam_nonneg hdiam_le s.coe_nonneg).trans_eq
        (Real.mul_rpow hM_pos.le ((Real.rpow_pos_of_pos hδ _).le.trans (le_max_right _ _)))
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset Set.Nonempty U)
      fun u _ _ ↦ max_diam_rpow_nonneg u hδ θ (s : ℝ)
    calc
      ∑ u : U_ne, diam (mkSet u) ^ (s : ℝ)
        ≤ M ^ (s : ℝ) * ∑ u ∈ U_ne, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_coe_sort U_ne]; exact Finset.sum_le_sum fun u _ ↦ hterm u
      _ ≤ M ^ (s : ℝ) * ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ (s : ℝ) :=
          mul_le_mul_of_nonneg_left hsub (Real.rpow_nonneg hM_pos.le _)

private lemma exists_thresh_two_mul_rpow_le {θ c₁ c₂ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ δ_th : ℝ, 0 < δ_th ∧ ∀ ⦃δ' : ℝ⦄, 0 < δ' → δ' ≤ δ_th → 2 * c₁ * δ' ^ (1 / θ) ≤ c₂ * δ' := by
  have hexp_pos : 0 < 1 / θ - 1 := sub_pos.mpr ((one_lt_div hθ0).mpr hθ1)
  let δ_th : ℝ := (c₂ / (2 * c₁)) ^ ((1 / θ - 1)⁻¹)
  refine ⟨δ_th, Real.rpow_pos_of_pos (by positivity) _, fun δ' hδ'0 hδ'_le ↦ ?_⟩
  have hpow : δ' ^ (1 / θ - 1) ≤ c₂ / (2 * c₁) :=
    (Real.rpow_le_rpow hδ'0.le hδ'_le hexp_pos.le).trans_eq
      (by rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ c₂ / (2 * c₁)),
        inv_mul_cancel₀ hexp_pos.ne', Real.rpow_one])
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 2 * c₁)) hδ'0.le
  have h1 : 2 * c₁ * δ' ^ (1 / θ - 1) * δ' = 2 * c₁ * δ' ^ (1 / θ) := by
    rw [mul_assoc, ← Real.rpow_add_one hδ'0.ne', sub_add_cancel]
  have h2 : 2 * c₁ * (c₂ / (2 * c₁)) * δ' = c₂ * δ' := by
    rw [mul_div_cancel₀ _ (by positivity : (2 * c₁) ≠ 0)]
  linarith

private lemma ffk_lt_one_step {F : Set E} {θ δ' ε c₁ c₂ : ℝ} {s : ℝ≥0} {U : Finset (Set E)}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hδ'0 : 0 < δ') (h2lo : 2 * c₁ * δ' ^ (1 / θ) ≤ c₂ * δ')
    (hFU : F ⊆ ⋃ u ∈ U, u) (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal (c₂ * δ'))
    (hsum : ∑ u ∈ U, max (diam u) ((c₂ * δ') ^ θ⁻¹) ^ (s : ℝ) ≤
      ε / max 1 (2 * c₁ / c₂ ^ θ⁻¹) ^ (s : ℝ)) :
    ∃ V : Finset (Set E), F ⊆ ⋃ v ∈ V, v ∧
      (∀ v ∈ V, c₁ * δ' ^ (1 / θ) ≤ diam v ∧ diam v ≤ c₂ * δ') ∧ ∑ v ∈ V, diam v ^ (s : ℝ) ≤ ε := by
  set M : ℝ := max 1 (2 * c₁ / c₂ ^ θ⁻¹)
  have hMs : 0 < M ^ (s : ℝ) := Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
  have hr_lo_pos : 0 < c₁ * δ' ^ (1 / θ) := mul_pos hc₁ (Real.rpow_pos_of_pos hδ'0 _)
  have hball_M : 2 * (c₁ * δ' ^ (1 / θ)) ≤ M * (c₂ * δ') ^ θ⁻¹ := by
    have hc₂_pow : 0 < c₂ ^ θ⁻¹ := Real.rpow_pos_of_pos hc₂ _
    have heq : 2 * (c₁ * δ' ^ (1 / θ)) = (2 * c₁ / c₂ ^ θ⁻¹) * (c₂ * δ') ^ θ⁻¹ := by
      rw [one_div, Real.mul_rpow hc₂.le hδ'0.le]; field_simp [hc₂_pow.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_pos_of_pos (mul_pos hc₂ hδ'0) _).le
  obtain ⟨V, hFV, hV_diam, hV_sum⟩ := enlarge_cover_to_diam_bounds (c₁ * δ' ^ (1 / θ)) (c₂ * δ')
    (c₁ * δ' ^ (1 / θ)) M (mul_pos hc₂ hδ'0) hr_lo_pos.le (le_max_left _ _) le_rfl (by linarith)
    (by linarith) (fun _ _ hlt ↦ hlt.le) hball_M hFU hediam
  exact ⟨V, hFV, hV_diam,
    hV_sum.trans ((mul_le_mul_of_nonneg_left hsum hMs.le).trans_eq (mul_div_cancel₀ ε hMs.ne'))⟩

private lemma ffk_one_step {F : Set E} {δ' ε c₁ c₂ : ℝ} {s : ℝ≥0} {U : Finset (Set E)}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hδ'0 : 0 < δ') (hFU : F ⊆ ⋃ u ∈ U, u)
    (hediam : ∀ u ∈ U, ediam u ≤ ENNReal.ofReal ((c₁ / 2) * δ'))
    (hsum : ∑ u ∈ U, max (diam u) (((c₁ / 2) * δ') ^ (1 : ℝ)⁻¹) ^ (s : ℝ) ≤ ε / (2 : ℝ) ^ (s : ℝ)) :
    ∃ V : Finset (Set E), F ⊆ ⋃ v ∈ V, v ∧
      (∀ v ∈ V, c₁ * δ' ^ (1 / (1 : ℝ)) ≤ diam v ∧ diam v ≤ c₂ * δ') ∧
      ∑ v ∈ V, diam v ^ (s : ℝ) ≤ ε := by
  have h2s : 0 < (2 : ℝ) ^ (s : ℝ) := by positivity
  have hδ0 : 0 < (c₁ / 2) * δ' := by positivity
  have hlo : c₁ * δ' ^ (1 / (1 : ℝ)) = 2 * ((c₁ / 2) * δ') := by rw [div_one, Real.rpow_one]; ring
  have hhi : 2 * ((c₁ / 2) * δ') ≤ c₂ * δ' := by
    have : 2 * ((c₁ / 2) * δ') = c₁ * δ' := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hc₁₂ hδ'0.le
  obtain ⟨V, hFV, hV_diam, hV_sum⟩ := enlarge_cover_to_diam_bounds (c₁ * δ' ^ (1 / (1 : ℝ)))
    (c₂ * δ') ((c₁ / 2) * δ') 2 hδ0 hδ0.le (by norm_num) (by linarith) hlo.le hhi
    (fun u hu _ ↦ diam_le_of_ediam_le_ofReal hδ0.le (hediam u hu))
    (by rw [inv_one, Real.rpow_one]) hFU hediam
  exact ⟨V, hFV, hV_diam,
    hV_sum.trans ((mul_le_mul_of_nonneg_left hsum h2s.le).trans_eq (mul_div_cancel₀ ε h2s.ne'))⟩

private lemma hasLowerIntermediateScaling_iff_finset_diam_bounds {F : Set E} {θ c₁ c₂ : ℝ}
    {s : ℝ≥0} (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : θ < 1 ∨ c₁ ≤ c₂) :
    HasLowerIntermediateScaling θ s F ↔ ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set E), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε := by
  constructor
  · intro h ε δ₀ hε hδ₀
    rcases lt_or_eq_of_le hθ.2 with hθ1 | rfl
    · obtain ⟨δ_th, hδ_th_pos, hδ_th⟩ := exists_thresh_two_mul_rpow_le hθ.1 hθ1 hc₁ hc₂
      have hMs_pos : 0 < max 1 (2 * c₁ / c₂ ^ θ⁻¹) ^ (s : ℝ) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
      obtain ⟨δ, hδ0, hδ_le, U, hFU, hediam, hsum⟩ :=
        h.2 (div_pos hε hMs_pos) (mul_pos hc₂ (lt_min hδ₀ hδ_th_pos))
      have hδ'_min : δ / c₂ ≤ min δ₀ δ_th := (div_le_iff₀' hc₂).mpr hδ_le
      have hc₂δ' : c₂ * (δ / c₂) = δ := mul_div_cancel₀ δ hc₂.ne'
      rw [← hc₂δ'] at hediam hsum
      exact ⟨δ / c₂, div_pos hδ0 hc₂, hδ'_min.trans (min_le_left _ _),
        ffk_lt_one_step hc₁ hc₂ (div_pos hδ0 hc₂)
          (hδ_th (div_pos hδ0 hc₂) (hδ'_min.trans (min_le_right _ _))) hFU hediam hsum⟩
    · obtain ⟨δ, hδ0, hδ_le, U, hFU, hediam, hsum⟩ :=
        h.2 (div_pos hε (by positivity : 0 < (2 : ℝ) ^ (s : ℝ))) (mul_pos (half_pos hc₁) hδ₀)
      have hc₁δ' : (c₁ / 2) * ((2 / c₁) * δ) = δ := by field_simp [hc₁.ne']
      rw [← hc₁δ'] at hediam hsum
      have hle : (2 / c₁) * δ ≤ δ₀ := by rw [div_mul_eq_mul_div, div_le_iff₀' hc₁]; linarith
      exact ⟨(2 / c₁) * δ, by positivity, hle,
        ffk_one_step hc₁ (hc.resolve_left (lt_irrefl 1)) (by positivity) hFU hediam hsum⟩
  · intro hcov
    have hKs_pos : 0 < max 1 (c₂ ^ θ⁻¹ / c₁) ^ (s : ℝ) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
    refine ⟨hF, fun ε δ₀ hε hδ₀ ↦ ?_⟩
    obtain ⟨δ', hδ'0, hδ'_le, U, hFU, hdiam, hsum⟩ :=
      hcov (div_pos hε hKs_pos) (div_pos hδ₀ hc₂)
    exact ⟨c₂ * δ', mul_pos hc₂ hδ'0, (le_div_iff₀' hc₂).mp hδ'_le, U, hFU,
      ffk_to_intermed_step hc₁ hc₂ hδ'0 hdiam hsum⟩

private lemma hasUpperIntermediateScaling_iff_finset_diam_bounds {F : Set E} {θ c₁ c₂ : ℝ}
    {s : ℝ≥0} (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : θ < 1 ∨ c₁ ≤ c₂) :
    HasUpperIntermediateScaling θ s F ↔ ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set E), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε := by
  constructor
  · intro h ε hε
    rcases lt_or_eq_of_le hθ.2 with hθ1 | rfl
    · obtain ⟨δ_th, hδ_th_pos, hδ_th⟩ := exists_thresh_two_mul_rpow_le hθ.1 hθ1 hc₁ hc₂
      have hMs_pos : 0 < max 1 (2 * c₁ / c₂ ^ θ⁻¹) ^ (s : ℝ) :=
        Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
      obtain ⟨δ₀, hδ₀, hcov⟩ := h.2 (div_pos hε hMs_pos)
      refine ⟨min (δ₀ / c₂) δ_th, lt_min (div_pos hδ₀ hc₂) hδ_th_pos, fun δ' hδ'0 hδ'_le ↦ ?_⟩
      obtain ⟨U, hFU, hediam, hsum⟩ :=
        hcov (mul_pos hc₂ hδ'0) ((le_div_iff₀' hc₂).mp (hδ'_le.trans (min_le_left _ _)))
      exact ffk_lt_one_step hc₁ hc₂ hδ'0 (hδ_th hδ'0 (hδ'_le.trans (min_le_right _ _)))
        hFU hediam hsum
    · obtain ⟨δ₀, hδ₀, hcov⟩ := h.2 (div_pos hε (by positivity : 0 < (2 : ℝ) ^ (s : ℝ)))
      refine ⟨(2 / c₁) * δ₀, by positivity, fun δ' hδ'0 hδ'_le ↦ ?_⟩
      have hle : (c₁ / 2) * δ' ≤ δ₀ :=
        (mul_le_mul_of_nonneg_left hδ'_le (half_pos hc₁).le).trans_eq (by field_simp [hc₁.ne'])
      obtain ⟨U, hFU, hediam, hsum⟩ := hcov (by positivity) hle
      exact ffk_one_step hc₁ (hc.resolve_left (lt_irrefl 1)) hδ'0 hFU hediam hsum
  · intro hcov
    have hKs_pos : 0 < max 1 (c₂ ^ θ⁻¹ / c₁) ^ (s : ℝ) :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
    refine ⟨hF, fun ε hε ↦ ?_⟩
    obtain ⟨δ₀', hδ₀', hcov'⟩ := hcov (div_pos hε hKs_pos)
    refine ⟨c₂ * δ₀', mul_pos hc₂ hδ₀', fun δ hδ0 hδ_le ↦ ?_⟩
    obtain ⟨U, hFU, hdiam, hsum⟩ := hcov' (div_pos hδ0 hc₂) ((div_le_iff₀' hc₂).mpr hδ_le)
    refine ⟨U, hFU, ?_⟩
    simpa only [mul_div_cancel₀ δ hc₂.ne'] using
      ffk_to_intermed_step hc₁ hc₂ (div_pos hδ0 hc₂) hdiam hsum

private lemma ciInf_congr_prop {P Q : Prop} (h : P ↔ Q) (x : ℝ≥0∞) :
    (⨅ (_ : P), x) = ⨅ (_ : Q), x := by simp only [h]

/-- Finite-cover infimum characterization of `lowerIntermediateDim` with $(c_1, c_2)$ bounds. -/
theorem lowerIntermediateDim_eq_iInf_finset_diam_bounds {F : Set E} {θ c₁ c₂ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : θ < 1 ∨ c₁ ≤ c₂) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set E), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  rw [lowerIntermediateDim_of_pos hθ.1]
  simp_rw [hasLowerIntermediateScaling_iff_finset_diam_bounds hF hθ hc₁ hc₂ hc]

/-- Finite-cover infimum characterization of `upperIntermediateDim` with $(c_1, c_2)$ bounds. -/
theorem upperIntermediateDim_eq_iInf_finset_diam_bounds {F : Set E} {θ c₁ c₂ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : θ < 1 ∨ c₁ ≤ c₂) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set E), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  rw [upperIntermediateDim_of_pos hθ.1]
  simp_rw [hasUpperIntermediateScaling_iff_finset_diam_bounds hF hθ hc₁ hc₂ hc]

/-- Indexed-cover infimum characterization of `lowerIntermediateDim` with $(c_1, c_2)$ bounds. -/
theorem lowerIntermediateDim_eq_iInf_indexed_diam_bounds {F : Set E} {θ c₁ c₂ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : θ < 1 ∨ c₁ ≤ c₂) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ (I : Type) (U : I → Set E), F ⊆ ⋃ i, U i ∧
        (∀ i, c₁ * δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ c₂ * δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  rw [lowerIntermediateDim_eq_iInf_finset_diam_bounds hF hθ hc₁ hc₂ hc]
  exact iInf_congr fun _ ↦ ciInf_congr_prop
    ⟨fun h _ _ hε hδ₀ ↦ let ⟨δ, hδ0, hle, hU⟩ := h hε hδ₀
      ⟨δ, hδ0, hle, (finset_diam_cover_iff_indexed hc₁ hδ0).mp hU⟩,
     fun h _ _ hε hδ₀ ↦ let ⟨δ, hδ0, hle, hU⟩ := h hε hδ₀
      ⟨δ, hδ0, hle, (finset_diam_cover_iff_indexed hc₁ hδ0).mpr hU⟩⟩ _

/-- Indexed-cover infimum characterization of `upperIntermediateDim` with $(c_1, c_2)$ bounds. -/
theorem upperIntermediateDim_eq_iInf_indexed_diam_bounds {F : Set E} {θ c₁ c₂ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc : θ < 1 ∨ c₁ ≤ c₂) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ (I : Type) (U : I → Set E), F ⊆ ⋃ i, U i ∧
        (∀ i, c₁ * δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ c₂ * δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  rw [upperIntermediateDim_eq_iInf_finset_diam_bounds hF hθ hc₁ hc₂ hc]
  exact iInf_congr fun _ ↦ ciInf_congr_prop
    ⟨fun h _ hε ↦ let ⟨δ₀, hδ₀, hcov⟩ := h hε
      ⟨δ₀, hδ₀, fun _ hδ0 hle ↦ (finset_diam_cover_iff_indexed hc₁ hδ0).mp (hcov hδ0 hle)⟩,
     fun h _ hε ↦ let ⟨δ₀, hδ₀, hcov⟩ := h hε
      ⟨δ₀, hδ₀, fun _ hδ0 hle ↦ (finset_diam_cover_iff_indexed hc₁ hδ0).mpr (hcov hδ0 hle)⟩⟩ _

/-- Exact finite-cover infimum characterization of `lowerIntermediateDim` on normed spaces. -/
theorem lowerIntermediateDim_eq_iInf_finset_diam {F : Set E} {θ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set E), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  simpa only [one_mul] using
    lowerIntermediateDim_eq_iInf_finset_diam_bounds hF hθ zero_lt_one zero_lt_one (Or.inr le_rfl)

/-- Exact finite-cover infimum characterization of `upperIntermediateDim` on normed spaces. -/
theorem upperIntermediateDim_eq_iInf_finset_diam {F : Set E} {θ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set E), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  simpa only [one_mul] using
    upperIntermediateDim_eq_iInf_finset_diam_bounds hF hθ zero_lt_one zero_lt_one (Or.inr le_rfl)

/-- Exact indexed-cover infimum characterization of `lowerIntermediateDim` on normed spaces. -/
theorem lowerIntermediateDim_eq_iInf_indexed_diam {F : Set E} {θ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ (I : Type) (U : I → Set E), F ⊆ ⋃ i, U i ∧
        (∀ i, δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  simpa only [one_mul] using
    lowerIntermediateDim_eq_iInf_indexed_diam_bounds hF hθ zero_lt_one zero_lt_one (Or.inr le_rfl)

/-- Exact indexed-cover infimum characterization of `upperIntermediateDim` on normed spaces. -/
theorem upperIntermediateDim_eq_iInf_indexed_diam {F : Set E} {θ : ℝ}
    (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ (I : Type) (U : I → Set E), F ⊆ ⋃ i, U i ∧
        (∀ i, δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  simpa only [one_mul] using
    upperIntermediateDim_eq_iInf_indexed_diam_bounds hF hθ zero_lt_one zero_lt_one (Or.inr le_rfl)

end NormedCoverEquivalences

/-! ### Euclidean Space Specializations ($1 \le d$) and Exact Evaluation on $[0, 1]$ -/

section EuclideanAndEvaluations

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩
  have := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h; simp at this

/-- Finite-cover $(c_1, c_2)$ formula for `lowerIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem lowerIntermediateDim_euclidean_eq_iInf_finset_diam_bounds {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ c₁ c₂ : ℝ} (hF : Bornology.IsBounded F)
    (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : θ < 1 ∨ c₁ ≤ c₂) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set (EuclideanSpace ℝ (Fin d))), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact lowerIntermediateDim_eq_iInf_finset_diam_bounds hF hθ hc₁ hc₂ hc

/-- Finite-cover $(c_1, c_2)$ formula for `upperIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem upperIntermediateDim_euclidean_eq_iInf_finset_diam_bounds {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ c₁ c₂ : ℝ} (hF : Bornology.IsBounded F)
    (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : θ < 1 ∨ c₁ ≤ c₂) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set (EuclideanSpace ℝ (Fin d))), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, c₁ * δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ c₂ * δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact upperIntermediateDim_eq_iInf_finset_diam_bounds hF hθ hc₁ hc₂ hc

/-- Indexed-cover $(c_1, c_2)$ formula for `lowerIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem lowerIntermediateDim_euclidean_eq_iInf_indexed_diam_bounds {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ c₁ c₂ : ℝ} (hF : Bornology.IsBounded F)
    (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : θ < 1 ∨ c₁ ≤ c₂) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
        F ⊆ ⋃ i, U i ∧ (∀ i, c₁ * δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ c₂ * δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact lowerIntermediateDim_eq_iInf_indexed_diam_bounds hF hθ hc₁ hc₂ hc

/-- Indexed-cover $(c_1, c_2)$ formula for `upperIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem upperIntermediateDim_euclidean_eq_iInf_indexed_diam_bounds {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ c₁ c₂ : ℝ} (hF : Bornology.IsBounded F)
    (hθ : θ ∈ Ioc 0 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : θ < 1 ∨ c₁ ≤ c₂) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
        F ⊆ ⋃ i, U i ∧ (∀ i, c₁ * δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ c₂ * δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact upperIntermediateDim_eq_iInf_indexed_diam_bounds hF hθ hc₁ hc₂ hc

/-- Exact finite-cover characterization of `lowerIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem lowerIntermediateDim_euclidean_eq_iInf_finset_diam {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ} (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ U : Finset (Set (EuclideanSpace ℝ (Fin d))), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact lowerIntermediateDim_eq_iInf_finset_diam hF hθ

/-- Exact finite-cover characterization of `upperIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem upperIntermediateDim_euclidean_eq_iInf_finset_diam {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ} (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ U : Finset (Set (EuclideanSpace ℝ (Fin d))), F ⊆ ⋃ u ∈ U, u ∧
        (∀ u ∈ U, δ ^ (1 / θ) ≤ diam u ∧ diam u ≤ δ) ∧ ∑ u ∈ U, diam u ^ (s : ℝ) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact upperIntermediateDim_eq_iInf_finset_diam hF hθ

/-- Exact indexed-cover characterization of `lowerIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem lowerIntermediateDim_euclidean_eq_iInf_indexed_diam {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ} (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    lowerIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε δ₀ : ℝ⦄, 0 < ε → 0 < δ₀ →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧ ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
        F ⊆ ⋃ i, U i ∧ (∀ i, δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact lowerIntermediateDim_eq_iInf_indexed_diam hF hθ

/-- Exact indexed-cover characterization of `upperIntermediateDim` on $\mathbb{R}^d$ ($d \ge 1$). -/
theorem upperIntermediateDim_euclidean_eq_iInf_indexed_diam {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} {θ : ℝ} (hF : Bornology.IsBounded F) (hθ : θ ∈ Ioc 0 1) :
    upperIntermediateDim θ F = ⨅ (s : ℝ≥0) (_ : ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ ⦃δ : ℝ⦄, 0 < δ → δ ≤ δ₀ → ∃ (I : Type) (U : I → Set (EuclideanSpace ℝ (Fin d))),
        F ⊆ ⋃ i, U i ∧ (∀ i, δ ^ (1 / θ) ≤ diam (U i) ∧ diam (U i) ≤ δ) ∧
        Summable (fun i ↦ diam (U i) ^ (s : ℝ)) ∧ (∑' i, diam (U i) ^ (s : ℝ)) ≤ ε),
      (s : ℝ≥0∞) := by
  have := nontrivial_euclideanSpace_of_one_le hd
  exact upperIntermediateDim_eq_iInf_indexed_diam hF hθ

private lemma one_le_dimH_Icc_zero_one : (1 : ℝ≥0∞) ≤ dimH (Icc (0 : ℝ) 1) := by
  have hne : (interior (Icc (0 : ℝ) 1)).Nonempty := by
    rw [interior_Icc]; exact ⟨1 / 2, by norm_num, by norm_num⟩
  rw [Real.dimH_of_nonempty_interior hne, Module.finrank_self, Nat.cast_one]

/-- Exact evaluation $\underline{\dim}_\theta([0, 1]) = 1$ for every $\theta \in [0, 1]$. -/
@[simp]
theorem lowerIntermediateDim_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    lowerIntermediateDim θ (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm ?_
    (one_le_dimH_Icc_zero_one.trans (dimH_le_lowerIntermediateDim θ (Icc (0 : ℝ) 1)))
  exact (lowerIntermediateDim_le_upperIntermediateDim θ _).trans
    ((upperIntermediateDim_le_upperBoxDim hθ.2 _).trans_eq upperBoxDim_Icc_zero_one)

/-- Exact evaluation $\overline{\dim}_\theta([0, 1]) = 1$ for every $\theta \in [0, 1]$. -/
@[simp]
theorem upperIntermediateDim_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    upperIntermediateDim θ (Icc (0 : ℝ) 1) = 1 := by
  refine le_antisymm
    ((upperIntermediateDim_le_upperBoxDim hθ.2 _).trans_eq upperBoxDim_Icc_zero_one) ?_
  rw [← lowerIntermediateDim_Icc_zero_one hθ]
  exact lowerIntermediateDim_le_upperIntermediateDim θ _

/-- Positive scaling witness: $[0, 1] \subseteq \mathbb{R}$ satisfies upper
$(\theta, 2)$-intermediate scaling for every $\theta \in (0, 1]$. -/
theorem hasUpperIntermediateScaling_two_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Ioc 0 1) :
    HasUpperIntermediateScaling θ 2 (Icc (0 : ℝ) 1) := by
  have hlt : upperIntermediateDim θ (Icc (0 : ℝ) 1) < (2 : ℝ≥0) := by
    rw [upperIntermediateDim_Icc_zero_one ⟨hθ.1.le, hθ.2⟩]; norm_num
  obtain ⟨s, hs2, hs⟩ := exists_hasUpperIntermediateScaling_of_lt hθ.1 hlt
  exact hs.mono_exp hθ.1 (ENNReal.coe_le_coe.mp hs2.le)

/-- Negative scaling witness: $[0, 1] \subseteq \mathbb{R}$ does not satisfy lower
$(\theta, 1/2)$-intermediate scaling for any $\theta \in [0, 1]$. -/
theorem not_hasLowerIntermediateScaling_half_Icc_zero_one {θ : ℝ} (hθ : θ ∈ Icc 0 1) :
    ¬ HasLowerIntermediateScaling θ (1 / 2) (Icc (0 : ℝ) 1) := fun h ↦ by
  have hle := lowerIntermediateDim_le_of_hasLowerIntermediateScaling h
  rw [lowerIntermediateDim_Icc_zero_one hθ] at hle; norm_num at hle

/-- Negative scaling witness at exponent $0$: no singleton $\{x\}$ satisfies lower
$(\theta, 0)$-intermediate scaling. -/
theorem not_hasLowerIntermediateScaling_zero_singleton {X : Type*} [PseudoMetricSpace X]
    (θ : ℝ) (x : X) : ¬ HasLowerIntermediateScaling θ 0 ({x} : Set X) := by
  intro h
  obtain ⟨δ, _, _, U, hU, _, hsum⟩ := h.2 (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  rcases mem_iUnion₂.mp (hU (mem_singleton x)) with ⟨u₀, hu₀U, _⟩
  have hterm : max (diam u₀) (δ ^ θ⁻¹) ^ ((0 : ℝ≥0) : ℝ) = 1 := by simp
  have h1 : (1 : ℝ) ≤ ∑ u ∈ U, max (diam u) (δ ^ θ⁻¹) ^ ((0 : ℝ≥0) : ℝ) :=
    hterm ▸ Finset.single_le_sum (f := fun u ↦ max (diam u) (δ ^ θ⁻¹) ^ ((0 : ℝ≥0) : ℝ))
      (fun _ _ ↦ by positivity) hu₀U
  linarith

end EuclideanAndEvaluations

end Metric

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.TimeFunction

/-!
# Null Length, Sormani--Vega Null Distance, and `nullDistRel`

Extended and real-valued null length and null distance on time-oriented Lorentzian manifolds,
together with finiteness on preconnected manifolds, conformal invariance, and the guarded
causality-encoding relation `nullDistRel`:

* **Null length**: `TauCeti.Manifold.nullELength`, `TauCeti.Manifold.nullLength`, additivity under
  interval splitting and partitions, reversal invariance, and exact evaluation along locally
  Lipschitz future- and past-pointing causal curves.
* **Null distance**: `TauCeti.Manifold.nullEDist`, `TauCeti.Manifold.nullDist`, symmetry, triangle
  inequality, time-separation lower bound, conformal invariance, and finiteness
  (`TauCeti.Manifold.nullEDist_ne_top`) on preconnected finite-dimensional boundaryless manifolds.
* **Guarded null-distance relation**: `TauCeti.Manifold.nullDistRel` (`d̂_τ(x, y) < ∞` and
  `d̂_τ(x, y) = τ(y) - τ(x)`), reflexivity, transitivity, and causal inclusion
  `LipCausalLe.nullDistRel`.

## Main declarations

* `TauCeti.Manifold.nullELength`, `TauCeti.Manifold.nullLength`,
  `TauCeti.Manifold.nullELength_ne_top_of_isLipPiecewiseCausalCurveOn`,
  `TauCeti.Manifold.abs_sub_le_nullLength`
* `TauCeti.Manifold.nullEDist`, `TauCeti.Manifold.nullDist`,
  `TauCeti.Manifold.nullEDist_ne_top`, `TauCeti.Manifold.nullDist_triangle`,
  `TauCeti.Manifold.abs_sub_le_nullDist`, `TauCeti.Manifold.nullEDist_conformal_eq`,
  `TauCeti.Manifold.nullDist_conformal_eq`
* `TauCeti.Manifold.nullDistRel`, `TauCeti.Manifold.nullDistRel_iff_of_preconnected`,
  `TauCeti.Manifold.LipCausalLe.nullDistRel`, `TauCeti.Manifold.nullDistRel.refl`,
  `TauCeti.Manifold.nullDistRel.trans`

## References

* Annegret Burtscher, Leonardo García-Heveling, *Global Hyperbolicity through the Eyes of the
  Null Distance*, arXiv:2209.15610 (2022) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold MeasureTheory Metric Set Topology
open PaperLib.Geometry.Lorentzian
open scoped ContDiff ENNReal Manifold NNReal Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Null Length -/

section NullLengthBase

variable {X : Type*}

/-- The **extended null length** of `β : ℝ → X` on `[a, b]` with respect to `τ`. -/
@[expose] def nullELength (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) : ℝ≥0∞ :=
  eVariationOn (τ ∘ β) (Icc a b)

/-- Unfolding lemma for `TauCeti.Manifold.nullELength`. -/
theorem nullELength_def (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) :
    nullELength τ β a b = eVariationOn (τ ∘ β) (Icc a b) := rfl

/-- The real-valued **null length** of `β : ℝ → X` on `[a, b]` with respect to `τ`. -/
@[expose] def nullLength (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) : ℝ :=
  (nullELength τ β a b).toReal

/-- Unfolding lemma for `TauCeti.Manifold.nullLength`. -/
theorem nullLength_def (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) :
    nullLength τ β a b = (nullELength τ β a b).toReal := rfl

@[simp]
theorem nullELength_self (τ : X → ℝ) (β : ℝ → X) (a : ℝ) : nullELength τ β a a = 0 := by
  rw [nullELength_def, Icc_self]; exact eVariationOn.subsingleton _ subsingleton_singleton

@[simp]
theorem nullLength_self (τ : X → ℝ) (β : ℝ → X) (a : ℝ) : nullLength τ β a a = 0 := by
  rw [nullLength_def, nullELength_self, ENNReal.toReal_zero]

theorem nullELength_congr {τ : X → ℝ} {β δ : ℝ → X} {a b : ℝ} (h : EqOn β δ (Icc a b)) :
    nullELength τ β a b = nullELength τ δ a b :=
  eVariationOn.congr fun _ ht ↦ congrArg τ (h ht)

theorem nullLength_congr {τ : X → ℝ} {β δ : ℝ → X} {a b : ℝ} (h : EqOn β δ (Icc a b)) :
    nullLength τ β a b = nullLength τ δ a b := by
  rw [nullLength_def, nullLength_def, nullELength_congr h]

theorem nullELength_reverse (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) :
    nullELength τ (fun t ↦ β (a + b - t)) a b = nullELength τ β a b := by
  rcases le_or_gt a b with hab | hba
  · let φ : ℝ → ℝ := fun t ↦ a + b - t
    have hφ : φ '' Icc a b = Icc a b := by
      ext y; simp only [mem_image, mem_Icc, φ]
      exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        fun hy ↦ ⟨a + b - y, ⟨by linarith [hy.2], by linarith [hy.1]⟩, by ring⟩⟩
    change eVariationOn ((τ ∘ β) ∘ φ) (Icc a b) = eVariationOn (τ ∘ β) (Icc a b)
    rw [eVariationOn.comp_eq_of_antitoneOn (τ ∘ β) φ
      (fun _ _ _ _ hst ↦ sub_le_sub_left hst (a + b)), hφ]
  · simp [nullELength_def, Icc_eq_empty_of_lt hba]

theorem nullLength_reverse (τ : X → ℝ) (β : ℝ → X) (a b : ℝ) :
    nullLength τ (fun t ↦ β (a + b - t)) a b = nullLength τ β a b := by
  rw [nullLength_def, nullLength_def, nullELength_reverse]

theorem nullELength_comp_add_const (τ : X → ℝ) (β : ℝ → X) (a b c : ℝ) :
    nullELength τ (fun t ↦ β (t + c)) (a - c) (b - c) = nullELength τ β a b := by
  let φ : ℝ → ℝ := fun t ↦ t + c
  have hφ : φ '' Icc (a - c) (b - c) = Icc a b := by
    ext y; simp only [mem_image, mem_Icc, φ]
    exact ⟨by rintro ⟨t, ht, rfl⟩; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      fun hy ↦ ⟨y - c, ⟨by linarith [hy.1], by linarith [hy.2]⟩, by ring⟩⟩
  change eVariationOn ((τ ∘ β) ∘ φ) (Icc (a - c) (b - c)) = _
  rw [eVariationOn.comp_eq_of_monotoneOn (τ ∘ β) φ
    (fun _ _ _ _ hst ↦ by dsimp [φ]; linarith), hφ]; rfl

theorem nullELength_add_of_mem_Icc (τ : X → ℝ) (β : ℝ → X) {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) :
    nullELength τ β a c + nullELength τ β c b = nullELength τ β a b := by
  simpa only [nullELength_def, univ_inter] using
    eVariationOn.Icc_add_Icc (τ ∘ β) (s := univ) hac hcb (mem_univ c)

theorem nullLength_add_of_mem_Icc (τ : X → ℝ) (β : ℝ → X) {a b c : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hne : nullELength τ β a b ≠ ⊤) :
    nullLength τ β a c + nullLength τ β c b = nullLength τ β a b := by
  have heq := nullELength_add_of_mem_Icc τ β hac hcb
  rw [nullLength_def, nullLength_def, nullLength_def,
    ← ENNReal.toReal_add (fun h ↦ hne (by rw [← heq, h, top_add]))
      (fun h ↦ hne (by rw [← heq, h, add_top])), heq]

theorem nullELength_eq_sum_of_partition (τ : X → ℝ) (β : ℝ → X) {a b : ℝ}
    (k : ℕ) (p : Fin (k + 2) → ℝ) (hpa : p 0 = a) (hpb : p (Fin.last (k + 1)) = b)
    (hp : ∀ i : Fin (k + 1), p i.castSucc ≤ p i.succ) :
    nullELength τ β a b = ∑ i : Fin (k + 1), nullELength τ β (p i.castSucc) (p i.succ) := by
  induction k generalizing a b with
  | zero => simp [← hpa, ← hpb]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← Fin.succ_last]
    have h0k : a ≤ p (Fin.last (k + 1)).castSucc :=
      hpa ▸ (Fin.monotone_iff_le_succ.mpr hp) (Fin.zero_le _)
    rw [← nullELength_add_of_mem_Icc τ β h0k (hpb ▸ hp (Fin.last (k + 1)))]
    congr 1
    · exact ih (fun i ↦ p i.castSucc) hpa rfl fun i ↦ by
        have h := hp i.castSucc; rwa [Fin.succ_castSucc] at h
    · rw [← hpb, ← Fin.succ_last]; rfl

theorem ofReal_abs_sub_le_nullELength (τ : X → ℝ) (β : ℝ → X) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal |τ (β b) - τ (β a)| ≤ nullELength τ β a b := by
  rw [← Real.dist_eq, dist_comm, ← edist_dist]
  exact eVariationOn.edist_le (τ ∘ β) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

theorem abs_sub_le_nullLength_of_ne_top (τ : X → ℝ) (β : ℝ → X) {a b : ℝ}
    (hab : a ≤ b) (hne : nullELength τ β a b ≠ ⊤) :
    |τ (β b) - τ (β a)| ≤ nullLength τ β a b := by
  have h := ENNReal.toReal_mono hne (ofReal_abs_sub_le_nullELength τ β hab)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

end NullLengthBase

section NullLengthCausal

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- Extended null length of a locally Lipschitz future-pointing causal curve equals the time
increment `ENNReal.ofReal |τ (γ b) - τ (γ a)|`. -/
theorem nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b) :
    nullELength τ γ a b = ENNReal.ofReal |τ (γ b) - τ (γ a)| := by
  have hmono := (hτ.strictMono_of_isLipFutureCausalCurveOn hγ).monotoneOn
  have heq := hmono.eVariationOn_eq (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le)
  rw [inter_self] at heq
  have hle : τ (γ a) ≤ τ (γ b) :=
    hmono (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt.le
  dsimp only [nullELength_def, Function.comp_def] at heq ⊢
  change eVariationOn (fun x ↦ τ (γ x)) (Icc a b) = ENNReal.ofReal |τ (γ b) - τ (γ a)|
  rw [heq, abs_of_nonneg (sub_nonneg.mpr hle)]

/-- Real-valued null length of a locally Lipschitz future-pointing causal curve equals
`τ (γ b) - τ (γ a)`. -/
theorem nullLength_eq_sub_of_isLipFutureCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipFutureCausalCurveOn τ_or γ a b) :
    nullLength τ γ a b = τ (γ b) - τ (γ a) := by
  have hle : τ (γ a) ≤ τ (γ b) := (hτ.strictMono_of_isLipFutureCausalCurveOn hγ).monotoneOn
    (left_mem_Icc.mpr hγ.lt.le) (right_mem_Icc.mpr hγ.lt.le) hγ.lt.le
  rw [nullLength_def, nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ hγ,
    abs_of_nonneg (sub_nonneg.mpr hle), ENNReal.toReal_ofReal (sub_nonneg.mpr hle)]

/-- Extended null length of a locally Lipschitz past-pointing causal curve equals
`ENNReal.ofReal |τ (γ b) - τ (γ a)|`. -/
theorem nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {γ : ℝ → X} {a b : ℝ} (hγ : IsLipPastCausalCurveOn τ_or γ a b) :
    nullELength τ γ a b = ENNReal.ofReal |τ (γ b) - τ (γ a)| := by
  rw [← nullELength_reverse,
    nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ hγ.reverse]
  simp only [add_sub_cancel_right, add_sub_cancel_left, abs_sub_comm]

/-- Every locally Lipschitz piecewise causal curve has finite extended null length with respect to
any time function. -/
theorem nullELength_ne_top_of_isLipPiecewiseCausalCurveOn
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    nullELength τ β a b ≠ ⊤ := by
  refine hβ.induction_on (P := fun u v ↦ nullELength τ β u v ≠ ⊤) ?_ ?_
  · rintro u v (hf | hp)
    · rw [nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ hf]
      exact ENNReal.ofReal_ne_top
    · rw [nullELength_eq_ofReal_abs_sub_of_isLipPastCausalCurveOn hτ hp]
      exact ENNReal.ofReal_ne_top
  · intro u v w huv hvw hu hv
    rw [← nullELength_add_of_mem_Icc τ β huv.le hvw.le]; exact ENNReal.add_ne_top.mpr ⟨hu, hv⟩

/-- Along any locally Lipschitz piecewise causal curve,
`|τ (β b) - τ (β a)| ≤ nullLength τ β a b`. -/
theorem abs_sub_le_nullLength
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {β : ℝ → X} {a b : ℝ} (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) :
    |τ (β b) - τ (β a)| ≤ nullLength τ β a b :=
  abs_sub_le_nullLength_of_ne_top τ β hβ.lt.le
    (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ hβ)

end NullLengthCausal

/-! ### 2. Null Distance, Preconnected Finiteness, and `nullDistRel` -/

section NullDistance

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]

/-- The **extended null distance** `d̂_τ(x, y)` in `ℝ≥0∞`, `0` when `x = y` and the infimum
of `nullELength τ β a b` over locally Lipschitz piecewise causal curves joining `x` to `y`. -/
@[expose] def nullEDist {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : ℝ≥0∞ :=
  @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 0
    (⨅ (β : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsLipPiecewiseCausalCurveOn τ_or β a b)
      (_ : β a = x) (_ : β b = y), nullELength τ β a b)

/-- Unfolding lemma for `TauCeti.Manifold.nullEDist`. -/
theorem nullEDist_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    nullEDist τ_or τ x y = @ite ℝ≥0∞ (x = y) (Classical.propDecidable _) 0
      (⨅ (β : ℝ → X) (a : ℝ) (b : ℝ) (_ : IsLipPiecewiseCausalCurveOn τ_or β a b)
        (_ : β a = x) (_ : β b = y), nullELength τ β a b) := rfl

theorem nullEDist_eq_iInf_of_ne {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) {x y : X} (hxy : x ≠ y) :
    nullEDist τ_or τ x y = ⨅ (β : ℝ → X) (a : ℝ) (b : ℝ)
      (_ : IsLipPiecewiseCausalCurveOn τ_or β a b) (_ : β a = x) (_ : β b = y),
      nullELength τ β a b := by
  classical
  rw [nullEDist_def]; exact ite_eq_right_iff.mpr fun h ↦ (hxy h).elim

/-- The real-valued **null distance** `nullDist τ_or τ x y = (nullEDist τ_or τ x y).toReal`. -/
@[expose] def nullDist {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : ℝ := (nullEDist τ_or τ x y).toReal

/-- Unfolding lemma for `TauCeti.Manifold.nullDist`. -/
theorem nullDist_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    nullDist τ_or τ x y = (nullEDist τ_or τ x y).toReal := rfl

@[simp]
theorem nullEDist_self {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x : X) : nullEDist τ_or τ x x = 0 := by
  classical
  rw [nullEDist_def]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

@[simp]
theorem nullDist_self {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x : X) : nullDist τ_or τ x x = 0 := by
  rw [nullDist_def, nullEDist_self, ENNReal.toReal_zero]

theorem nullEDist_le_nullELength {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} {β : ℝ → X} {a b : ℝ} {x y : X}
    (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) (ha : β a = x) (hb : β b = y) :
    nullEDist τ_or τ x y ≤ nullELength τ β a b := by
  classical
  by_cases hxy : x = y; · subst hxy; simp
  rw [nullEDist_eq_iInf_of_ne τ_or τ hxy]
  exact iInf_le_of_le β (iInf_le_of_le a (iInf_le_of_le b
    (iInf_le_of_le hβ (iInf_le_of_le ha (iInf_le_of_le hb le_rfl)))))

theorem nullDist_le_nullLength {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} {β : ℝ → X} {a b : ℝ} {x y : X}
    (hβ : IsLipPiecewiseCausalCurveOn τ_or β a b) (ha : β a = x) (hb : β b = y)
    (hne : nullELength τ β a b ≠ ⊤) : nullDist τ_or τ x y ≤ nullLength τ β a b :=
  ENNReal.toReal_mono hne (nullEDist_le_nullELength hβ ha hb)

theorem nullEDist_comm {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    nullEDist τ_or τ x y = nullEDist τ_or τ y x := by
  classical
  have hle (u v : X) : nullEDist τ_or τ u v ≤ nullEDist τ_or τ v u := by
    by_cases huv : u = v; · subst huv; simp
    rw [nullEDist_eq_iInf_of_ne τ_or τ huv, nullEDist_eq_iInf_of_ne τ_or τ (Ne.symm huv)]
    refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
      le_iInf fun ha ↦ le_iInf fun hb ↦ iInf_le_of_le (fun t ↦ β (a + b - t))
        (iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hβ.reverse (iInf_le_of_le
          (by simpa using hb) (iInf_le_of_le (by simpa using ha) (by rw [nullELength_reverse]))))))
  exact le_antisymm (hle x y) (hle y x)

theorem nullDist_comm {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    nullDist τ_or τ x y = nullDist τ_or τ y x := by
  rw [nullDist_def, nullDist_def, nullEDist_comm]

private theorem exists_concat_nullELength {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} (τ : X → ℝ) {β₁ β₂ : ℝ → X} {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : IsLipPiecewiseCausalCurveOn τ_or β₁ a₁ b₁)
    (h₂ : IsLipPiecewiseCausalCurveOn τ_or β₂ a₂ b₂) (hjoin : β₁ b₁ = β₂ a₂) :
    ∃ (β : ℝ → X) (a b : ℝ), IsLipPiecewiseCausalCurveOn τ_or β a b ∧ β a = β₁ a₁ ∧
      β b = β₂ b₂ ∧
      nullELength τ β a b = nullELength τ β₁ a₁ b₁ + nullELength τ β₂ a₂ b₂ := by
  classical
  set c : ℝ := a₂ - b₁; set β₂' : ℝ → X := fun t ↦ β₂ (t + c)
  have h₂' : IsLipPiecewiseCausalCurveOn τ_or β₂' b₁ (b₂ - c) := by
    simpa only [c, sub_sub_cancel] using h₂.comp_add_const (c := c)
  set β : ℝ → X := fun t ↦ if t ≤ b₁ then β₁ t else β₂' t
  have hβ₁ : EqOn β β₁ (Icc a₁ b₁) := fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ (h ht.2).elim
  have hβ₂ : EqOn β β₂' (Icc b₁ (b₂ - c)) := fun _ ht ↦ ht.1.eq_or_lt.elim
    (fun h ↦ by subst h; simp only [β, le_rfl, ↓reduceIte, β₂', c, add_sub_cancel]; exact hjoin)
    (fun h ↦ ite_eq_right_iff.mpr fun hn ↦ (not_le.mpr h hn).elim)
  have hlt1 : a₁ ≤ b₁ := h₁.lt.le; have hlt2 : b₁ ≤ b₂ - c := by dsimp [c]; linarith [h₂.lt]
  refine ⟨β, a₁, b₂ - c, (h₁.congr hβ₁).trans (h₂'.congr hβ₂), hβ₁ (left_mem_Icc.mpr hlt1),
    by simpa only [β₂', c, sub_add_cancel] using hβ₂ (right_mem_Icc.mpr hlt2), ?_⟩
  rw [← nullELength_add_of_mem_Icc τ β hlt1 hlt2, nullELength_congr hβ₁, nullELength_congr hβ₂]
  congr 1; simpa only [c, sub_sub_cancel] using nullELength_comp_add_const τ β₂ a₂ b₂ c

theorem nullEDist_triangle {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y z : X) :
    nullEDist τ_or τ x z ≤ nullEDist τ_or τ x y + nullEDist τ_or τ y z := by
  classical
  by_cases hxy : x = y; · subst hxy; simp
  by_cases hyz : y = z; · subst hyz; simp
  by_cases hxz : x = z; · subst hxz; simp
  rw [nullEDist_eq_iInf_of_ne τ_or τ hxz, nullEDist_eq_iInf_of_ne τ_or τ hxy,
    nullEDist_eq_iInf_of_ne τ_or τ hyz]
  simp only [ENNReal.iInf_add, ENNReal.add_iInf]
  refine le_iInf fun β₁ ↦ le_iInf fun a₁ ↦ le_iInf fun b₁ ↦ le_iInf fun h₁ ↦
    le_iInf fun ha₁ ↦ le_iInf fun hb₁ ↦ le_iInf fun β₂ ↦ le_iInf fun a₂ ↦
    le_iInf fun b₂ ↦ le_iInf fun h₂ ↦ le_iInf fun ha₂ ↦ le_iInf fun hb₂ ↦ ?_
  obtain ⟨β, a, b, hβ, ha, hb, hlen⟩ := exists_concat_nullELength τ h₂ h₁ (hb₂.trans ha₁.symm)
  rw [← hlen]; exact iInf_le_of_le β (iInf_le_of_le a (iInf_le_of_le b (iInf_le_of_le hβ
    (iInf_le_of_le (ha.trans ha₂) (iInf_le_of_le (hb.trans hb₁) le_rfl)))))

theorem nullDist_triangle_of_ne_top {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) {x y z : X}
    (hxy : nullEDist τ_or τ x y ≠ ⊤) (hyz : nullEDist τ_or τ y z ≠ ⊤) :
    nullDist τ_or τ x z ≤ nullDist τ_or τ x y + nullDist τ_or τ y z := by
  rw [nullDist_def, nullDist_def, nullDist_def, ← ENNReal.toReal_add hxy hyz]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hxy, hyz⟩) (nullEDist_triangle τ_or τ x y z)

theorem ofReal_abs_sub_le_nullEDist {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) :
    ENNReal.ofReal |τ y - τ x| ≤ nullEDist τ_or τ x y := by
  classical
  by_cases hxy : x = y; · subst hxy; simp
  rw [nullEDist_eq_iInf_of_ne τ_or τ hxy]
  refine le_iInf fun β ↦ le_iInf fun a ↦ le_iInf fun b ↦ le_iInf fun hβ ↦
    le_iInf fun ha ↦ le_iInf fun hb ↦ ?_
  simpa only [ha, hb] using ofReal_abs_sub_le_nullELength τ β hβ.lt.le

theorem abs_sub_le_nullDist_of_ne_top {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) {x y : X} (hne : nullEDist τ_or τ x y ≠ ⊤) :
    |τ y - τ x| ≤ nullDist τ_or τ x y := by
  have h := ENNReal.toReal_mono hne (ofReal_abs_sub_le_nullEDist τ_or τ x y)
  rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at h

theorem nullEDist_eq_ofReal_sub_of_lipCausalLe
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {x y : X} (hxy : LipCausalLe τ_or x y) :
    nullEDist τ_or τ x y = ENNReal.ofReal (τ y - τ x) := by
  have hle : 0 ≤ τ y - τ x := sub_nonneg.mpr (hτ.mono_of_lipCausalLe hxy)
  refine le_antisymm ?_
    (by rw [← abs_of_nonneg hle]; exact ofReal_abs_sub_le_nullEDist τ_or τ x y)
  rcases (lipCausalLe_iff τ_or x y).mp hxy with rfl | ⟨γ, a, b, hγ, ha, hb⟩; · simp
  refine (nullEDist_le_nullELength (.of_future hγ) ha hb).trans_eq ?_
  rw [nullELength_eq_ofReal_abs_sub_of_isLipFutureCausalCurveOn hτ hγ, ha, hb, abs_of_nonneg hle]

theorem nullDist_eq_sub_of_lipCausalLe
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {x y : X} (hxy : LipCausalLe τ_or x y) : nullDist τ_or τ x y = τ y - τ x := by
  have hle : 0 ≤ τ y - τ x := sub_nonneg.mpr (hτ.mono_of_lipCausalLe hxy)
  rw [nullDist_def, nullEDist_eq_ofReal_sub_of_lipCausalLe hτ hxy, ENNReal.toReal_ofReal hle]

/-- Conformal invariance of the extended null distance. -/
theorem nullEDist_conformal_eq
    {g g' : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ_or' : TimeOrientation g'} {φ : X → ℝ}
    (hφ : ∀ x, 0 < φ x) (hg' : ∀ x v w, g' x v w = φ x * g x v w)
    (hτ' : ∀ x, τ_or'.timeField x = τ_or.timeField x) (τ : X → ℝ) (x y : X) :
    nullEDist τ_or' τ x y = nullEDist τ_or τ x y := by
  classical
  by_cases hxy : x = y; · subst hxy; simp
  rw [nullEDist_eq_iInf_of_ne τ_or' τ hxy, nullEDist_eq_iInf_of_ne τ_or τ hxy]
  simp_rw [isLipPiecewiseCausalCurveOn_conformal_iff hφ hg' hτ']

/-- Conformal invariance of the real-valued null distance. -/
theorem nullDist_conformal_eq
    {g g' : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ_or' : TimeOrientation g'} {φ : X → ℝ}
    (hφ : ∀ x, 0 < φ x) (hg' : ∀ x v w, g' x v w = φ x * g x v w)
    (hτ' : ∀ x, τ_or'.timeField x = τ_or.timeField x) (τ : X → ℝ) (x y : X) :
    nullDist τ_or' τ x y = nullDist τ_or τ x y := by
  rw [nullDist_def, nullDist_def, nullEDist_conformal_eq hφ hg' hτ']

section PreconnectedFiniteness

private def CanJoin {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (x y : X) : Prop :=
  x = y ∨ ∃ (β : ℝ → X) (a b : ℝ),
    IsLipPiecewiseCausalCurveOn τ_or β a b ∧ β a = x ∧ β b = y

private theorem canJoin_symm {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {x y : X} (h : CanJoin τ_or x y) : CanJoin τ_or y x := by
  rcases h with rfl | ⟨β, a, b, hβ, ha, hb⟩; · exact Or.inl rfl
  exact Or.inr ⟨fun t ↦ β (a + b - t), a, b, hβ.reverse, by simpa using hb, by simpa using ha⟩

private theorem canJoin_trans {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {x y z : X}
    (hxy : CanJoin τ_or x y) (hyz : CanJoin τ_or y z) : CanJoin τ_or x z := by
  rcases hxy with rfl | ⟨β₁, a₁, b₁, h₁, ha₁, hb₁⟩; · exact hyz
  rcases hyz with rfl | ⟨β₂, a₂, b₂, h₂, ha₂, hb₂⟩; · exact Or.inr ⟨β₁, a₁, b₁, h₁, ha₁, hb₁⟩
  obtain ⟨β, a, b, hβ, ha, hb⟩ := h₁.exists_concat h₂ (hb₁.trans ha₂.symm)
  exact Or.inr ⟨β, a, b, hβ, ha.trans ha₁, hb.trans hb₂⟩

private theorem canJoin_segment_of_futureCausal
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {ψ : E → X} {p₀ y w : E} {r c : ℝ} (hc : 0 < c)
    (hψ : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ (ball p₀ r))
    (hseg : ∀ t ∈ Icc (0 : ℝ) c, y + t • w ∈ ball p₀ r)
    (hfc : ∀ t ∈ Icc (0 : ℝ) c,
      IsFutureCausalVector τ_or (ψ (y + t • w)) (mfderiv 𝓘(ℝ, E) I ψ (y + t • w) w)) :
    CanJoin τ_or (ψ y) (ψ (y + c • w)) ∧ CanJoin τ_or (ψ (y + c • w)) (ψ y) := by
  let γ : ℝ → X := fun t ↦ ψ (y + t • w)
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Icc 0 c) :=
    hψ.comp ((contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn) hseg
  have hγ_vel : ∀ t ∈ Icc (0 : ℝ) c,
      IsFutureCausalVector τ_or (γ t) (curveVelocityWithin I γ (Icc 0 c) t) := fun t ht ↦ by
    have hψ_at : MDifferentiableAt 𝓘(ℝ, E) I ψ (y + t • w) :=
      (hψ.contMDiffAt (isOpen_ball.mem_nhds (hseg t ht))).mdifferentiableAt (by simp)
    have hd : HasDerivAt (fun s : ℝ ↦ y + s • w) w t := by
      simpa using ((hasDerivAt_id' t).smul_const w).const_add y
    have hcv : curveVelocityWithin I γ (Icc 0 c) t = mfderiv 𝓘(ℝ, E) I ψ (y + t • w) w := by
      change curveVelocityWithin I (ψ ∘ fun s ↦ y + s • w) (Icc 0 c) t = _
      rw [curveVelocityWithin_subset (subset_univ _) (uniqueDiffOn_Icc hc t ht)
        (hψ_at.comp t hd.differentiableAt.mdifferentiableAt).mdifferentiableWithinAt,
        curveVelocityWithin_univ]
      exact hψ_at.curveVelocity_comp_mfderiv hd
    rw [hcv]; exact hfc t ht
  have hjoin : CanJoin τ_or (ψ y) (ψ (y + c • w)) := Or.inr ⟨γ, 0, c, .of_future
    (IsFutureCausalCurveOn.of_contMDiffOn hc hγ_sm hγ_vel).isLipFutureCausalCurveOn,
    by simp [γ], rfl⟩
  exact ⟨hjoin, canJoin_symm hjoin⟩

private theorem fin_sum_ite_lt_succ {M : Type*} [AddCommMonoid M] (n k : ℕ) (hk : k < n)
    (f : Fin n → M) : (∑ i : Fin n, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin n, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hu : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k) ∪ {⟨k, hk⟩} =
      Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < k + 1) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff]; omega
  rw [← hu, Finset.sum_union (by simp), Finset.sum_singleton]

private theorem mfderiv_extChartAt_symm_eq_symm [I.Boundaryless]
    (z : X) {y : E} (hy : y ∈ (extChartAt I z).target) (u : E) :
    mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y u =
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm
        ((extChartAt I z).symm y) u := by
  have hy_c : (extChartAt I z).symm y ∈ (chartAt H z).source := by
    simpa only [extChartAt_source] using (extChartAt I z).map_target hy
  have hy_b : (extChartAt I z).symm y ∈
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy_c
  have hsymm := TangentBundle.symmL_trivializationAt (I := I) hy_c
  rw [I.range_eq_univ, mfderivWithin_univ, (extChartAt I z).right_inv hy] at hsymm
  exact (DFunLike.congr_fun hsymm.symm u).trans (Trivialization.symmL_apply _ hy_b u)

private theorem exists_futureCausal_chart_ball [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g) (z : X) :
    ∃ (r δ : ℝ) (T₀ : E), 0 < r ∧ 0 < δ ∧
      (∀ y ∈ ball (extChartAt I z z) r, y ∈ (extChartAt I z).target) ∧
      (∀ y ∈ ball (extChartAt I z z) r, ∀ w ∈ ball T₀ δ,
        IsFutureCausalVector τ_or ((extChartAt I z).symm y)
          (mfderiv 𝓘(ℝ, E) I (extChartAt I z).symm y w)) := by
  let T : E → E := fun y ↦ (trivializationAt E (fun x : X ↦ TangentSpace I x) z
    (TotalSpace.mk' E ((extChartAt I z).symm y) (τ_or ((extChartAt I z).symm y)))).2
  have hp₀ : (extChartAt I z).symm (extChartAt I z z) = z :=
    (extChartAt I z).left_inv (mem_extChartAt_source z)
  have hT_eq (y : E) (hy : y ∈ (extChartAt I z).target) :
      (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm ((extChartAt I z).symm y) (T y) =
        τ_or ((extChartAt I z).symm y) :=
    (trivializationAt E (fun x : X ↦ TangentSpace I x) z).symm_apply_apply_mk
      (by simpa only [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
        (extChartAt I z).map_target hy) (τ_or ((extChartAt I z).symm y))
  have hT_cont : ContinuousAt T (extChartAt I z z) := by
    have hψ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I z).symm (extChartAt I z z) :=
      (contMDiffWithinAt_extChartAt_symm_target_self (I := I) z).contMDiffAt
        (extChartAt_target_mem_nhds (I := I) z)
    have h2 := ((FiberBundle.continuousAt_totalSpace E _).mp
      (τ_or.contMDiff.continuous.continuousAt.comp hψ.continuousAt)).2
    dsimp only [Function.comp_apply] at h2; rwa [hp₀] at h2
  have hB_cont : ContinuousAt (g.chartMetric z) (extChartAt I z z) :=
    (g.contDiffAt_chartMetric (mem_extChartAt_source z)
      (by rw [I.range_eq_univ, interior_univ]; trivial)).continuousAt
  have hneg : g.chartMetric z (extChartAt I z z) (T (extChartAt I z z))
      (T (extChartAt I z z)) < 0 := by
    have hm := mem_of_mem_nhds (extChartAt_target_mem_nhds (I := I) z)
    rw [g.chartMetric_apply hm, hT_eq _ hm, hp₀]; exact τ_or.timelike z
  have hp₁ : ContinuousAt Prod.fst (extChartAt I z z, T (extChartAt I z z)) := continuousAt_fst
  have hp₂ : ContinuousAt Prod.snd (extChartAt I z z, T (extChartAt I z z)) := continuousAt_snd
  have hev : ∀ᶠ p : E × E in 𝓝 (extChartAt I z z, T (extChartAt I z z)),
      p.1 ∈ (extChartAt I z).target ∧ g.chartMetric z p.1 p.2 p.2 < 0 ∧
        g.chartMetric z p.1 (T p.1) p.2 < 0 :=
    Filter.Eventually.and (hp₁.preimage_mem_nhds (extChartAt_target_mem_nhds (I := I) z))
      (Filter.Eventually.and
        ((((hB_cont.comp (f := Prod.fst) hp₁).clm_apply hp₂).clm_apply hp₂).eventually
          (gt_mem_nhds hneg))
        ((((hB_cont.comp (f := Prod.fst) hp₁).clm_apply
          (hT_cont.comp (f := Prod.fst) hp₁)).clm_apply hp₂).eventually (gt_mem_nhds hneg)))
  rw [nhds_prod_eq] at hev
  obtain ⟨U₁, hU₁, U₂, hU₂, hU⟩ := Filter.eventually_prod_iff.mp hev
  obtain ⟨r, hr, hr_b⟩ := Metric.mem_nhds_iff.mp hU₁
  obtain ⟨δ, hδ, hδ_b⟩ := Metric.mem_nhds_iff.mp hU₂
  refine ⟨r, δ, T (extChartAt I z z), hr, hδ,
    fun y hy ↦ (hU (hr_b hy) (hδ_b (mem_ball_self hδ))).1, fun y hy w hw ↦ ?_⟩
  have hprop := (hU (hr_b hy) (hδ_b hw)).2; have hy_t := (hU (hr_b hy) (hδ_b hw)).1
  rw [isFutureCausalVector_iff, mfderiv_extChartAt_symm_eq_symm z hy_t w,
    ← g.chartMetric_apply hy_t w w, ← hT_eq y hy_t, ← g.chartMetric_apply hy_t (T y) w]
  exact ⟨hprop.1.le, hprop.2⟩

private theorem canJoin_of_futureCausal_ball [FiniteDimensional ℝ E]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} {τ_or : TimeOrientation g}
    {ψ : E → X} {p₀ T₀ : E} {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hψ_contOn : ContMDiffOn 𝓘(ℝ, E) I ∞ ψ (ball p₀ r))
    (hfc_ball : ∀ y ∈ ball p₀ r, ∀ w ∈ ball T₀ δ,
      IsFutureCausalVector τ_or (ψ y) (mfderiv 𝓘(ℝ, E) I ψ y w)) :
    ∀ᶠ y in 𝓝 p₀, CanJoin τ_or (ψ p₀) (ψ y) := by
  have hstep (w : E) (hw : w ∈ ball T₀ δ) (y : E) (c : ℝ)
      (hy : y ∈ ball p₀ r) (hyc : y + c • w ∈ ball p₀ r) :
      CanJoin τ_or (ψ y) (ψ (y + c • w)) := by
    have hseg_pos {u : E} {d : ℝ} (hd : 0 < d) (hu : u ∈ ball p₀ r)
        (hud : u + d • w ∈ ball p₀ r) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) d) :
        u + t • w ∈ ball p₀ r :=
      (convex_ball p₀ r).segment_subset hu hud ⟨1 - t / d, t / d,
        sub_nonneg.mpr ((div_le_one hd).mpr ht.2), div_nonneg ht.1 hd.le, by ring,
        by rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul,
          div_mul_cancel₀ _ hd.ne']⟩
    rcases lt_trichotomy c 0 with hc_lt | rfl | hc_gt
    · have heq : (y + c • w) + (-c) • w = y := by rw [add_assoc, ← add_smul]; simp
      have hseg := fun t ht ↦ hseg_pos (neg_pos.mpr hc_lt) hyc (by rwa [heq]) t ht
      simpa [heq] using (canJoin_segment_of_futureCausal (neg_pos.mpr hc_lt) hψ_contOn hseg
        fun t ht ↦ hfc_ball _ (hseg t ht) w hw).2
    · simp only [zero_smul, add_zero]; exact Or.inl rfl
    · have hseg := hseg_pos hc_gt hy hyc
      exact (canJoin_segment_of_futureCausal hc_gt hψ_contOn hseg
        fun t ht ↦ hfc_ball _ (hseg t ht) w hw).1
  let b := Module.finBasis ℝ E; let n : ℕ := Module.finrank ℝ E
  let ε : ℝ := δ / (2 * (∑ i : Fin n, ‖b i‖ + 1))
  have hsum_nn : 0 ≤ ∑ i : Fin n, ‖b i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hε_pos : 0 < ε := by positivity
  have hbi_ball (i : Fin n) : T₀ + ε • b i ∈ ball T₀ δ := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε_pos.le]
    have hle := Finset.single_le_sum (f := fun j ↦ ‖b j‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
    calc ε * ‖b i‖ ≤ ε * (∑ j : Fin n, ‖b j‖ + 1) := by gcongr; linarith
      _ = δ / 2 := by dsimp [ε]; field_simp
      _ < δ := half_lt_self hδ
  let M : ℝ := ‖T₀‖ + δ
  have hnorm (w : E) (hw : w ∈ ball T₀ δ) : ‖w‖ ≤ M := by
    rw [mem_ball, dist_eq_norm] at hw; linarith [norm_sub_norm_le w T₀, norm_sub_rev T₀ w]
  let reprL : E →L[ℝ] (Fin n → ℝ) := b.equivFun.toLinearMap.toContinuousLinearMap
  let coordSum : E → ℝ := fun v ↦ ∑ i : Fin n, |ε⁻¹ * reprL v i| * (2 * M)
  filter_upwards [((by fun_prop : Continuous fun y : E ↦ coordSum (y - p₀)).tendsto' p₀ 0
    (by simp [coordSum])).eventually (gt_mem_nhds hr)] with y hy
  let c : Fin n → ℝ := fun i ↦ ε⁻¹ * reprL (y - p₀) i
  have hv_sum : y - p₀ = ∑ i : Fin n, c i • (ε • b i) :=
    (b.sum_repr (y - p₀)).symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      dsimp [c, reprL]; rw [smul_smul]; congr 1; field_simp [hε_pos.ne'])
  let S : ℕ → E := fun k ↦ p₀ + ∑ i : Fin n, if (i : ℕ) < k then c i • (ε • b i) else 0
  have hS_norm (k : ℕ) :
      ‖S k - p₀‖ ≤ ∑ i : Fin n, if (i : ℕ) < k then |c i| * (2 * M) else 0 := by
    rw [show S k - p₀ = ∑ i : Fin n, if (i : ℕ) < k then c i • (ε • b i) else 0 by
      dsimp [S]; abel]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, show ε • b i = (T₀ + ε • b i) - T₀ by abel]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (by linarith [hnorm _ (hbi_ball i), hnorm _ (mem_ball_self hδ)])) (abs_nonneg _)
    · simp
  have hS_ball (k : ℕ) : S k ∈ ball p₀ r := by
    rw [mem_ball, dist_eq_norm]
    exact (hS_norm k).trans_lt
      ((Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [le_rfl, by positivity]).trans_lt hy)
  have hS_join : ∀ k ≤ n, CanJoin τ_or (ψ p₀) (ψ (S k)) := by
    intro k hk; induction k with
    | zero => exact Or.inl (by simp [S])
    | succ k ih =>
      have hk_lt : k < n := hk; let j : Fin n := ⟨k, hk_lt⟩
      let mid : E := S k + c j • (T₀ + ε • b j)
      have hmid_ball : mid ∈ ball p₀ r := by
        rw [mem_ball, dist_eq_norm,
          show mid - p₀ = (S k - p₀) + c j • (T₀ + ε • b j) by dsimp [mid]; abel]
        have h2 : ‖c j • (T₀ + ε • b j)‖ ≤ |c j| * (2 * M) := by
          rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left
            (by linarith [hnorm _ (hbi_ball j), norm_nonneg T₀, hδ]) (abs_nonneg _)
        have hsum_le : (∑ i : Fin n, if (i : ℕ) < k then |c i| * (2 * M) else 0) +
            |c j| * (2 * M) ≤ coordSum (y - p₀) := by
          rw [← fin_sum_ite_lt_succ n k hk_lt (fun i ↦ |c i| * (2 * M))]
          exact Finset.sum_le_sum fun i _ ↦ by split_ifs; exacts [le_rfl, by positivity]
        exact (norm_add_le _ _).trans_lt
          ((add_le_add (hS_norm k) h2).trans_lt (hsum_le.trans_lt hy))
      have hSk1 : S (k + 1) = mid + (-c j) • T₀ := by
        dsimp [mid, S]; rw [fin_sum_ite_lt_succ n k hk_lt, add_assoc, add_assoc]
        congr 2; rw [neg_smul, smul_add]; abel
      have hSk1_mem : mid + (-c j) • T₀ ∈ ball p₀ r := hSk1 ▸ hS_ball (k + 1)
      exact canJoin_trans (ih (Nat.le_of_lt hk_lt)) (canJoin_trans
        (hstep _ (hbi_ball j) (S k) (c j) (hS_ball k) hmid_ball)
        (hSk1 ▸ hstep T₀ (mem_ball_self hδ) mid (-c j) hmid_ball hSk1_mem))
  have hSn : S n = y := by
    have hfilt : ∀ i : Fin n, (i : ℕ) < n := fun i ↦ i.isLt
    simp only [S, hfilt, ↓reduceIte, ← hv_sum, add_sub_cancel]
  simpa only [hSn] using hS_join n le_rfl

private theorem eventually_canJoin [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g) (z : X) :
    ∀ᶠ y in 𝓝 z, CanJoin τ_or z y := by
  obtain ⟨r, δ, T₀, hr, hδ, htgt, hfc⟩ := exists_futureCausal_chart_ball τ_or z
  have hball := canJoin_of_futureCausal_ball hr hδ ((contMDiffOn_extChartAt_symm z).mono htgt) hfc
  filter_upwards [(continuousAt_extChartAt (I := I) z).tendsto.eventually hball,
    extChartAt_source_mem_nhds (I := I) z] with y hy_join hy_src
  simpa only [(extChartAt I z).left_inv (mem_extChartAt_source z),
    (extChartAt I z).left_inv hy_src] using hy_join

private theorem isClopen_canJoin [FiniteDimensional ℝ E] [I.Boundaryless]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g) (x : X) :
    IsClopen {y : X | CanJoin τ_or x y} := by
  refine ⟨?_, isOpen_iff_eventually.mpr fun y hy ↦
    (eventually_canJoin τ_or y).mono fun _ hw ↦ canJoin_trans hy hw⟩
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  exact fun y hy ↦ (eventually_canJoin τ_or y).mono fun _ hw hxw ↦
    hy (canJoin_trans hxw (canJoin_symm hw))

/-- On a preconnected finite-dimensional boundaryless time-oriented manifold, every pair of
points can be joined by a locally Lipschitz piecewise causal curve (hence `nullEDist` is finite
everywhere). -/
theorem nullEDist_ne_top [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (τ : X → ℝ) (hτ : IsTimeFunction τ_or τ) (x y : X) : nullEDist τ_or τ x y ≠ ⊤ := by
  have huniv : {z : X | CanJoin τ_or x z} = univ :=
    (isClopen_canJoin τ_or x).eq_univ ⟨x, Or.inl rfl⟩
  have hjoin : CanJoin τ_or x y := by change y ∈ {z : X | CanJoin τ_or x z}; rw [huniv]; trivial
  rcases hjoin with rfl | ⟨β, a, b, hβ, ha, hb⟩; · simp
  exact ne_top_of_le_ne_top (nullELength_ne_top_of_isLipPiecewiseCausalCurveOn hτ hβ)
    (nullEDist_le_nullELength hβ ha hb)

/-- Triangle inequality for `nullDist` on a preconnected finite-dimensional boundaryless
manifold. -/
theorem nullDist_triangle [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (τ : X → ℝ) (hτ : IsTimeFunction τ_or τ) (x y z : X) :
    nullDist τ_or τ x z ≤ nullDist τ_or τ x y + nullDist τ_or τ y z :=
  nullDist_triangle_of_ne_top τ_or τ (nullEDist_ne_top τ_or τ hτ x y)
    (nullEDist_ne_top τ_or τ hτ y z)

/-- The time-difference lower bound `|τ y - τ x| ≤ nullDist τ_or τ x y` on a preconnected
finite-dimensional boundaryless manifold. -/
theorem abs_sub_le_nullDist [FiniteDimensional ℝ E] [I.Boundaryless] [PreconnectedSpace X]
    {g : ContMDiffNondegenerateMetric (I := I) (M := X)} (τ_or : TimeOrientation g)
    (τ : X → ℝ) (hτ : IsTimeFunction τ_or τ) (x y : X) :
    |τ y - τ x| ≤ nullDist τ_or τ x y :=
  abs_sub_le_nullDist_of_ne_top τ_or τ (nullEDist_ne_top τ_or τ hτ x y)

end PreconnectedFiniteness

section NullDistRelation

/-- The totalized-value-guarded **null distance relation**: `nullEDist τ_or τ x y ≠ ⊤` and
`nullDist τ_or τ x y = τ y - τ x`. -/
def nullDistRel {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : Prop :=
  nullEDist τ_or τ x y ≠ ⊤ ∧ nullDist τ_or τ x y = τ y - τ x

/-- Unfolding lemma for `TauCeti.Manifold.nullDistRel`. -/
theorem nullDistRel_def {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : nullDistRel τ_or τ x y ↔
      nullEDist τ_or τ x y ≠ ⊤ ∧ nullDist τ_or τ x y = τ y - τ x := Iff.rfl

@[simp, grind =]
theorem nullDistRel_iff {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x y : X) : nullDistRel τ_or τ x y ↔
      nullEDist τ_or τ x y ≠ ⊤ ∧ nullDist τ_or τ x y = τ y - τ x := Iff.rfl

theorem nullDistRel_iff_of_preconnected [FiniteDimensional ℝ E] [I.Boundaryless]
    [PreconnectedSpace X] {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ) (x y : X) :
    nullDistRel τ_or τ x y ↔ nullDist τ_or τ x y = τ y - τ x :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨nullEDist_ne_top τ_or τ hτ x y, h⟩⟩

/-- Causal pairs satisfy `nullDistRel`. -/
theorem LipCausalLe.nullDistRel {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} (hτ : IsTimeFunction τ_or τ)
    {x y : X} (hxy : LipCausalLe τ_or x y) : nullDistRel τ_or τ x y :=
  ⟨by rw [nullEDist_eq_ofReal_sub_of_lipCausalLe hτ hxy]; exact ENNReal.ofReal_ne_top,
    nullDist_eq_sub_of_lipCausalLe hτ hxy⟩

theorem nullDistRel.refl {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    (τ_or : TimeOrientation g) (τ : X → ℝ) (x : X) : nullDistRel τ_or τ x x :=
  ⟨by simp, by simp⟩

theorem nullDistRel.le_time {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} {x y : X} (h : nullDistRel τ_or τ x y) :
    τ x ≤ τ y := by
  have h1 : 0 ≤ nullDist τ_or τ x y := ENNReal.toReal_nonneg; linarith [h.2]

theorem nullDistRel.trans {g : ContMDiffNondegenerateMetric (I := I) (M := X)}
    {τ_or : TimeOrientation g} {τ : X → ℝ} {x y z : X}
    (hxy : nullDistRel τ_or τ x y) (hyz : nullDistRel τ_or τ y z) :
    nullDistRel τ_or τ x z := by
  have hne : nullEDist τ_or τ x z ≠ ⊤ := ne_top_of_le_ne_top
    (ENNReal.add_ne_top.mpr ⟨hxy.1, hyz.1⟩) (nullEDist_triangle τ_or τ x y z)
  refine ⟨hne, le_antisymm ?_
    ((le_abs_self _).trans (abs_sub_le_nullDist_of_ne_top τ_or τ hne))⟩
  have htri := nullDist_triangle_of_ne_top τ_or τ hxy.1 hyz.1; linarith [hxy.2, hyz.2]

end NullDistRelation

end NullDistance

end TauCeti.Manifold

end

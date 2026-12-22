module

public import PaperLib.Analysis.Noncompactness.Kuratowski
public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.Dynamics.Semigroup.GlobalAttractor
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# α-Contractions, Riesz Noncompactness, Nested Intersections, and α-Contractive Semigroups

Building on the canonical Kuratowski measure of noncompactness (`Metric.eKuratowskiMeasure` and
`Metric.kuratowskiMeasure` from `PaperLib.Analysis.Noncompactness.Kuratowski`), this module develops
setwise α-contractions (`Metric.IsAlphaContractionOn`), Riesz's infinite-dimensional closed-ball
lower bound and exact evaluation on `ℓ^∞(ℕ, ℝ)`, Kuratowski's nested intersection theorem with
asymmetric Hausdorff semidistance convergence, and Hale's asymptotic smoothness and unique compact
global attractor theorems for α-contractive semigroups.

## Main declarations

* `Metric.IsAlphaContractionOn`: setwise α-contractions and their Lipschitz criteria and
  non-vacuity/non-tautology witnesses.
* `Metric.le_kuratowskiMeasure_closedBall`,
  `Metric.kuratowskiMeasure_closedBall_pos`, `Metric.eKuratowskiMeasure_closedBall_lp_top`,
  `Metric.kuratowskiMeasure_closedBall_lp_top`, `Metric.not_isAlphaContractionOn_id_lp_top`:
  Riesz infinite-dimensional ball bounds and exact `ℓ^∞(ℕ, ℝ)` evaluation.
* `Metric.nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero`,
  `Metric.isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero`,
  `Metric.tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero`,
  `Metric.kuratowski_nested_iInter`: Kuratowski's nested intersection theorem.
* `Dynamics.Semigroup.IsAlphaContractive`,
  `Dynamics.Semigroup.isAlphaContractive_of_compact_add_lipschitz`,
  `Dynamics.Semigroup.IsAlphaContractive.isAsymptoticallySmooth`,
  `Dynamics.Semigroup.IsAlphaContractive.existsUnique_isCompactGlobalAttractor`,
  `Dynamics.Semigroup.isAlphaContractive_expContractionFlow`,
  `Dynamics.Semigroup.not_isAlphaContractive_expContractionFlow_zero`: α-contractive semigroups
  and Hale's compact global attractor theorem.

## References

* Amra Rekić-Vuković, Nermin Okičić, *Another look at the continuity of moduli of noncompact
  convexity*, arXiv:2111.12407 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Metric

open Set Filter Topology Bornology
open scoped NNReal ENNReal Pointwise

section AlphaContractionOn
variable {E : Type*} [PseudoMetricSpace E]

/-- A map `T : E → E` is an α-contraction with factor `q : ℝ≥0` on `X ⊆ E` if `(q : ℝ) < 1`,
`T(X) ⊆ X`, `T` maps bounded subsets of `X` to bounded sets, and
`eKuratowskiMeasure (T '' B) ≤ q * eKuratowskiMeasure B` for every bounded `B ⊆ X`. -/
@[expose]
def IsAlphaContractionOn (q : ℝ≥0) (T : E → E) (X : Set E) : Prop :=
  (q : ℝ) < 1 ∧ MapsTo T X X ∧ (∀ B ⊆ X, IsBounded B → IsBounded (T '' B)) ∧
    ∀ B ⊆ X, IsBounded B → eKuratowskiMeasure (T '' B) ≤ (q : ℝ≥0∞) * eKuratowskiMeasure B

lemma isAlphaContractionOn_def (q : ℝ≥0) (T : E → E) (X : Set E) :
    IsAlphaContractionOn q T X =
      ((q : ℝ) < 1 ∧ MapsTo T X X ∧ (∀ B ⊆ X, IsBounded B → IsBounded (T '' B)) ∧
        ∀ B ⊆ X, IsBounded B →
          eKuratowskiMeasure (T '' B) ≤ (q : ℝ≥0∞) * eKuratowskiMeasure B) := rfl

@[grind =]
lemma isAlphaContractionOn_iff {q : ℝ≥0} {T : E → E} {X : Set E} :
    IsAlphaContractionOn q T X ↔
      (q : ℝ) < 1 ∧ MapsTo T X X ∧ (∀ B ⊆ X, IsBounded B → IsBounded (T '' B)) ∧
        ∀ B ⊆ X, IsBounded B →
          eKuratowskiMeasure (T '' B) ≤ (q : ℝ≥0∞) * eKuratowskiMeasure B := Iff.rfl

/-- Every `q`-Lipschitz self-map of `X` with `(q : ℝ) < 1` is an α-contraction on `X`. -/
theorem _root_.LipschitzWith.isAlphaContractionOn {q : ℝ≥0} {T : E → E} {X : Set E}
    (hT : LipschitzWith q T) (hq : (q : ℝ) < 1) (hX : MapsTo T X X) :
    IsAlphaContractionOn q T X :=
  ⟨hq, hX, fun B _ hB ↦ eKuratowskiMeasure_lt_top_iff_isBounded.mp
      ((hT.eKuratowskiMeasure_image_le B).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top (eKuratowskiMeasure_lt_top_iff_isBounded.mpr hB))),
    fun B _ _ ↦ hT.eKuratowskiMeasure_image_le B⟩

/-- Non-vacuity witness: on any nontrivial pseudometric space `E`, there exist `q : ℝ≥0` and
`T : E → E` satisfying `IsAlphaContractionOn q T univ`. -/
theorem exists_isAlphaContractionOn [Nontrivial E] :
    ∃ (q : ℝ≥0) (T : E → E), IsAlphaContractionOn q T univ := by
  rcases exists_pair_ne E with ⟨x₀, _, _⟩
  exact ⟨0, fun _ ↦ x₀, (LipschitzWith.const x₀).isAlphaContractionOn zero_lt_one (mapsTo_univ _ _)⟩

/-- Non-tautology witness: on any pseudometric space `E`, there exist `q : ℝ≥0` and
`T : E → E` with `MapsTo T univ univ` that fail `IsAlphaContractionOn q T univ`. -/
theorem exists_not_isAlphaContractionOn :
    ∃ (q : ℝ≥0) (T : E → E), MapsTo T univ univ ∧ ¬ IsAlphaContractionOn q T univ :=
  ⟨1, id, mapsTo_univ _ _, fun h ↦ lt_irrefl (1 : ℝ) h.1⟩
end AlphaContractionOn

section RieszAndLpTop
private lemma le_eKuratowskiMeasure_of_forall_exists_pairwise_dist {E : Type*}
    [PseudoMetricSpace E] {B : Set E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hsep : ∀ m : ℕ, ∃ s : Fin m → E, (∀ j, s j ∈ B) ∧
      Pairwise fun j₁ j₂ ↦ δ ≤ dist (s j₁) (s j₂)) :
    ENNReal.ofReal δ ≤ eKuratowskiMeasure B := by
  refine le_iInf₂ fun r ⟨n, hn⟩ ↦ ?_
  rcases hasDiamCover_iff.mp hn with ⟨U, hU, hdU⟩
  rcases hsep (n + 1) with ⟨s, hsB, hs_sep⟩
  choose g hg using fun j ↦ mem_iUnion.mp (hU (hsB j))
  obtain ⟨j₁, j₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by simp)
  have hle : δ ≤ (r : ℝ) := (hs_sep hne).trans
    ((dist_le_diam_of_mem (hdU (g j₁)).1 (hg j₁) (hgeq ▸ hg j₂)).trans (hdU (g j₁)).2)
  simpa [ENNReal.ofReal_eq_coe_nnreal hδ] using ENNReal.ofReal_le_ofReal hle

section InfiniteDimensionalNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_pairwise_riesz_unit_sphere (hE : ¬ FiniteDimensional ℝ E)
    {θ : ℝ} (hθ : θ < 1) :
    ∀ n : ℕ, ∃ s : Fin n → E, (∀ i, ‖s i‖ = 1) ∧ Pairwise fun i j ↦ θ ≤ ‖s i - s j‖
  | 0 => ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1 => by
      rcases exists_pairwise_riesz_unit_sphere hE hθ n with ⟨s, hs_norm, hs_sep⟩
      let F : Subspace ℝ E := Submodule.span ℝ (range s)
      have hF_fd : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (finite_range s)
      have hF_prop : ∃ x : E, x ∉ F := by
        by_contra! hall
        rw [Submodule.eq_top_iff'.mpr hall] at hF_fd
        exact hE (LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℝ) (M := E)))
      rcases riesz_lemma_of_lt_one (𝕜 := ℝ) F.isClosed_of_finiteDimensional hF_prop hθ with
        ⟨v, _, hv_norm, hv_dist⟩
      refine ⟨Fin.cons v s, Fin.cons hv_norm hs_norm, fun i j hij ↦ ?_⟩
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => simpa using hv_dist (s j') (Submodule.subset_span (mem_range_self j'))
      | succ i' =>
        induction j using Fin.cases with
        | zero =>
          simpa [norm_sub_rev] using hv_dist (s i') (Submodule.subset_span (mem_range_self i'))
        | succ _ => simpa using hs_sep (fun heq ↦ hij (congr_arg Fin.succ heq))

/-- **Riesz's infinite-dimensional closed-ball lower bound**: on any real normed space `E` that is
not finite-dimensional over `ℝ`, every radius `r ≥ 0` satisfies
`r ≤ kuratowskiMeasure (closedBall 0 r)`. -/
theorem le_kuratowskiMeasure_closedBall (hE : ¬ FiniteDimensional ℝ E) {r : ℝ} (hr : 0 ≤ r) :
    r ≤ kuratowskiMeasure (Metric.closedBall (0 : E) r) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos; · exact kuratowskiMeasure_nonneg _
  have h_smul : r • Metric.closedBall (0 : E) 1 = Metric.closedBall (0 : E) r := by
    ext x; simp only [Set.mem_smul_set, mem_closedBall_zero_iff]
    refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ by
        rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; exact mul_le_of_le_one_right hr_pos.le hy,
      fun hx ↦ ⟨r⁻¹ • x, ?_, smul_inv_smul₀ hr_pos.ne' x⟩⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    exact (inv_mul_le_iff₀ hr_pos).mpr (by simpa using hx)
  have h_unit : 1 ≤ kuratowskiMeasure (Metric.closedBall (0 : E) 1) := by
    by_contra! hlt
    set θ : ℝ := (kuratowskiMeasure (Metric.closedBall (0 : E) 1) + 1) / 2 with hθ_def
    have hα_nn := kuratowskiMeasure_nonneg (Metric.closedBall (0 : E) 1)
    have hθ0 : 0 < θ := by linarith [hθ_def]
    have hθ1 : θ < 1 := by linarith [hθ_def]
    have hle_ext : ENNReal.ofReal θ ≤ eKuratowskiMeasure (Metric.closedBall (0 : E) 1) := by
      refine le_eKuratowskiMeasure_of_forall_exists_pairwise_dist hθ0.le fun m ↦ ?_
      rcases exists_pairwise_riesz_unit_sphere hE hθ1 m with ⟨s, hs1, hsep⟩
      exact ⟨s, fun j ↦ by simp [hs1 j], fun _ _ hij ↦ by simpa [dist_eq_norm] using hsep hij⟩
    have hle_real : θ ≤ kuratowskiMeasure (Metric.closedBall (0 : E) 1) :=
      (ENNReal.toReal_ofReal hθ0.le).symm.trans_le
        (ENNReal.toReal_mono (eKuratowskiMeasure_lt_top_iff_isBounded.mpr isBounded_closedBall).ne
          hle_ext)
    linarith [hθ_def]
  rw [← h_smul, kuratowskiMeasure_smul, abs_of_pos hr_pos]; nlinarith

/-- On any infinite-dimensional real normed space `E`, every closed ball `closedBall 0 r` (`r > 0`)
has strictly positive Kuratowski measure of noncompactness. -/
theorem kuratowskiMeasure_closedBall_pos (hE : ¬ FiniteDimensional ℝ E) {r : ℝ} (hr : 0 < r) :
    0 < kuratowskiMeasure (Metric.closedBall (0 : E) r) :=
  hr.trans_le (le_kuratowskiMeasure_closedBall hE hr.le)
end InfiniteDimensionalNormedSpace

/-- Exact extended Kuratowski measure `eKuratowskiMeasure (closedBall 0 r) = ENNReal.ofReal (2 * r)`
in `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`) for all `r ≥ 0`. -/
theorem eKuratowskiMeasure_closedBall_lp_top {r : ℝ} (hr : 0 ≤ r) :
    eKuratowskiMeasure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r) =
      ENNReal.ofReal (2 * r) := by
  refine le_antisymm ((eKuratowskiMeasure_le_ediam _).trans (by
    rw [← ENNReal.ofReal_toReal (isBounded_iff_ediam_ne_top.mp isBounded_closedBall)]
    exact ENNReal.ofReal_le_ofReal (diam_closedBall hr)))
    (le_eKuratowskiMeasure_of_forall_exists_pairwise_dist (by positivity) fun m ↦ ?_)
  let f : ℕ → ℕ → ℝ := fun k n ↦ if n < k then r else -r
  have hf_mem : ∀ k, Memℓp (f k) ⊤ := fun k ↦ memℓp_infty ⟨r, by
    rintro _ ⟨n, rfl⟩; dsimp [f]; split_ifs <;> simp [abs_of_nonneg hr]⟩
  let v : ℕ → lp (fun _ : ℕ ↦ ℝ) ⊤ := fun k ↦ ⟨f k, hf_mem k⟩
  have hv_ball : ∀ k, v k ∈ Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r := fun k ↦
    mem_closedBall_zero_iff.mpr (lp.norm_le_of_forall_le hr fun n ↦ by
      change ‖f k n‖ ≤ r; dsimp [f]; split_ifs <;> simp [abs_of_nonneg hr])
  have hv_lt : ∀ ⦃j k : ℕ⦄, j < k → 2 * r ≤ dist (v j) (v k) := fun j k hjk ↦ by
    rw [dist_eq_norm]
    have hcoord : ‖(v j - v k : lp (fun _ : ℕ ↦ ℝ) ⊤) j‖ = 2 * r := by
      change |f j j - f k j| = 2 * r
      have hsub : f j j - f k j = -(2 * r) := by dsimp [f]; simp [hjk]; ring
      rw [hsub, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two hr)]
    exact hcoord ▸ lp.norm_apply_le_norm ENNReal.top_ne_zero (v j - v k) j
  refine ⟨fun j : Fin m ↦ v j.val, fun j ↦ hv_ball j.val, fun j₁ j₂ hne ↦ ?_⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hv_lt hlt
  · exact dist_comm (v j₁.val) (v j₂.val) ▸ hv_lt hgt

/-- Exact real Kuratowski measure `kuratowskiMeasure (closedBall 0 r) = 2 * r` in `ℓ^∞(ℕ, ℝ)`
(`lp (fun _ : ℕ ↦ ℝ) ⊤`) for all `r ≥ 0`. -/
theorem kuratowskiMeasure_closedBall_lp_top {r : ℝ} (hr : 0 ≤ r) :
    kuratowskiMeasure (Metric.closedBall (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) r) = 2 * r := by
  rw [kuratowskiMeasure_def, eKuratowskiMeasure_closedBall_lp_top hr,
    ENNReal.toReal_ofReal (by positivity)]

/-- Infinite-dimensional separation witness on `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`): for every
factor `q : ℝ≥0` (including `q < 1`), the identity map is not an α-contraction on `univ`. -/
theorem not_isAlphaContractionOn_id_lp_top (q : ℝ≥0) :
    ¬ IsAlphaContractionOn q (id : lp (fun _ : ℕ ↦ ℝ) ⊤ → lp (fun _ : ℕ ↦ ℝ) ⊤) univ := by
  rintro ⟨hq, _, _, hcontr⟩
  have hle_ext := hcontr (Metric.closedBall 0 1) (subset_univ _) isBounded_closedBall
  rw [image_id, eKuratowskiMeasure_closedBall_lp_top zero_le_one] at hle_ext
  have h2 : ENNReal.ofReal (2 * (1 : ℝ)) = 2 := by norm_num
  rw [h2] at hle_ext
  have hne : (q : ℝ≥0∞) * 2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num)
  have hle_real : (2 : ℝ) ≤ (q : ℝ) * 2 := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hne hle_ext
  linarith
end RieszAndLpTop

section NestedIntersection
variable {E : Type*} [PseudoMetricSpace E] [CompleteSpace E]

private lemma exists_subseq_tendsto_iInter_of_tendsto_eKuratowskiMeasure_zero
    {F : ℕ → Set E} (hanti : Antitone F) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) {z : ℕ → E} (hz : ∀ m, z m ∈ F (ψ m)) :
    ∃ y ∈ ⋂ k, F k, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (z ∘ φ) atTop (𝓝 y) := by
  have hT_le : ∀ N : ℕ, eKuratowskiMeasure (range z) ≤ eKuratowskiMeasure (F (ψ N)) := fun N ↦ by
    have hdecomp : range z = z '' {m | m < N} ∪ z '' {m | N ≤ m} := by
      ext w; simp only [mem_range, mem_union, mem_image, mem_ofPred_eq]
      exact ⟨fun ⟨m, hm⟩ ↦ (lt_or_ge m N).imp (fun h ↦ ⟨m, h, hm⟩) (fun h ↦ ⟨m, h, hm⟩),
        by rintro (⟨m, _, rfl⟩ | ⟨m, _, rfl⟩) <;> exact ⟨m, rfl⟩⟩
    have hfin : (z '' {m | m < N}).Finite := (Set.finite_lt_nat N).image z
    have htail : z '' {m | N ≤ m} ⊆ F (ψ N) := by
      rintro _ ⟨m, hm, rfl⟩; exact hanti (hψ.monotone hm) (hz m)
    rw [hdecomp, eKuratowskiMeasure_union, hfin.eKuratowskiMeasure_eq_zero, zero_max]
    exact eKuratowskiMeasure_mono htail
  have hT_zero : eKuratowskiMeasure (range z) = 0 :=
    le_antisymm (ge_of_tendsto' (hlim.comp hψ.tendsto_atTop) hT_le) zero_le
  rcases (eKuratowskiMeasure_eq_zero_iff_isCompact_closure.mp hT_zero).tendsto_subseq
    (fun m ↦ subset_closure (mem_range_self m)) with ⟨y, _, φ, hφ_mono, hφ_lim⟩
  refine ⟨y, mem_iInter.mpr fun k ↦ ?_, φ, hφ_mono, hφ_lim⟩
  exact (hcl k).mem_of_tendsto hφ_lim (eventually_atTop.mpr ⟨k, fun j hj ↦
    hanti (hj.trans ((hφ_mono.id_le j).trans (hψ.id_le (φ j)))) (hz (φ j))⟩)

/-- In a complete pseudometric space, the intersection `⋂ n, F n` of closed sets with
`eKuratowskiMeasure (F n) → 0` is compact. -/
theorem isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero {F : ℕ → Set E}
    (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    IsCompact (⋂ n, F n) := by
  have hzero : eKuratowskiMeasure (⋂ n, F n) = 0 :=
    le_antisymm (ge_of_tendsto' hlim fun n ↦ eKuratowskiMeasure_mono (iInter_subset F n)) zero_le
  simpa [(isClosed_iInter hcl).closure_eq] using
    eKuratowskiMeasure_eq_zero_iff_isCompact_closure.mp hzero

/-- In a complete pseudometric space, any antitone sequence of nonempty closed sets with
`eKuratowskiMeasure (F n) → 0` has nonempty intersection `(⋂ n, F n).Nonempty`. -/
theorem nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero {F : ℕ → Set E}
    (hanti : Antitone F) (hne : ∀ n, (F n).Nonempty) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    (⋂ n, F n).Nonempty := by
  choose z hz using hne
  rcases exists_subseq_tendsto_iInter_of_tendsto_eKuratowskiMeasure_zero
    hanti hcl hlim strictMono_id hz with ⟨y, hy, _⟩
  exact ⟨y, hy⟩

/-- In a complete pseudometric space, any antitone sequence of closed sets with
`eKuratowskiMeasure (F n) → 0` converges to `⋂ k, F k` in `Metric.hausdorffESemidist`. -/
theorem tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero {F : ℕ → Set E}
    (hanti : Antitone F) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ hausdorffESemidist (F n) (⋂ k, F k)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε; by_contra hnot
  have hfreq : ∃ᶠ n in atTop, ε < hausdorffESemidist (F n) (⋂ k, F k) := by
    simpa only [Filter.not_eventually, not_le] using hnot
  rcases extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ_gt⟩
  choose z hz_mem hz_gt using fun m ↦ lt_hausdorffESemidist_iff.mp (hψ_gt m)
  rcases exists_subseq_tendsto_iInter_of_tendsto_eKuratowskiMeasure_zero
    hanti hcl hlim hψ_mono hz_mem with ⟨y, hyK, φ, _, hφ_lim⟩
  have hedist_lim : Tendsto (fun j ↦ edist (z (φ j)) y) atTop (𝓝 0) := by
    have h0 : ENNReal.ofReal 0 = 0 := ENNReal.ofReal_zero
    exact (h0 ▸ (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_iff_dist_tendsto_zero.mp hφ_lim)).congr fun j ↦ (edist_dist (z (φ j)) y).symm
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hedist_lim) (ε / 2)
    (ENNReal.half_pos hε.ne')) with ⟨j, hj⟩
  have hle : infEDist (z (φ j)) (⋂ k, F k) ≤ ε / 2 :=
    (infEDist_le_edist_of_mem hyK).trans (hj j le_rfl)
  have hlt_eps : ε / 2 < ε := ENNReal.half_lt_self hε.ne'
    (fun htop ↦ not_lt_of_ge le_top (htop ▸ hz_gt (φ j)))
  exact not_lt_of_ge (hle.trans hlt_eps.le) (hz_gt (φ j))

/-- **Kuratowski's nested intersection theorem**: in a complete pseudometric space `E`, if
`F : ℕ → Set E` is an antitone sequence of nonempty closed sets satisfying
`eKuratowskiMeasure (F n) → 0`, then `⋂ n, F n` is nonempty and compact and
`hausdorffESemidist (F n) (⋂ k, F k) → 0` as `n → ∞`. -/
theorem kuratowski_nested_iInter {F : ℕ → Set E} (hanti : Antitone F)
    (hne : ∀ n, (F n).Nonempty) (hcl : ∀ n, IsClosed (F n))
    (hlim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0)) :
    (⋂ n, F n).Nonempty ∧ IsCompact (⋂ n, F n) ∧
      Tendsto (fun n ↦ hausdorffESemidist (F n) (⋂ k, F k)) atTop (𝓝 0) :=
  ⟨nonempty_iInter_of_tendsto_eKuratowskiMeasure_zero hanti hne hcl hlim,
    isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero hcl hlim,
    tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero hanti hcl hlim⟩
end NestedIntersection
end Metric

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

open Set Filter Topology Bornology Metric
open scoped NNReal ENNReal Pointwise

section Defs
variable {E : Type*} [PseudoMetricSpace E]

/-- A one-parameter dynamical family `S : ℝ → E → E` on a pseudometric space `E` is
α-contractive if there exist a step `t₀ > 0` and a contraction factor `q : ℝ≥0` with `(q : ℝ) < 1`
such that `eKuratowskiMeasure (S t₀ '' D) ≤ q * eKuratowskiMeasure D` for every bounded
forward-invariant set `D ⊆ E`. -/
@[expose]
def IsAlphaContractive (S : ℝ → E → E) : Prop :=
  ∃ t₀ > 0, ∃ q : ℝ≥0, (q : ℝ) < 1 ∧
    ∀ D : Set E, IsBounded D → IsForwardInvariant S D →
      Metric.eKuratowskiMeasure (S t₀ '' D) ≤ (q : ℝ≥0∞) * Metric.eKuratowskiMeasure D

lemma isAlphaContractive_def (S : ℝ → E → E) :
    IsAlphaContractive S =
      (∃ t₀ > 0, ∃ q : ℝ≥0, (q : ℝ) < 1 ∧
        ∀ D : Set E, IsBounded D → IsForwardInvariant S D →
          Metric.eKuratowskiMeasure (S t₀ '' D) ≤ (q : ℝ≥0∞) * Metric.eKuratowskiMeasure D) := rfl

@[simp, grind =]
lemma isAlphaContractive_iff {S : ℝ → E → E} :
    IsAlphaContractive S ↔
      ∃ t₀ > 0, ∃ q : ℝ≥0, (q : ℝ) < 1 ∧
        ∀ D : Set E, IsBounded D → IsForwardInvariant S D →
          Metric.eKuratowskiMeasure (S t₀ '' D) ≤ (q : ℝ≥0∞) * Metric.eKuratowskiMeasure D :=
  Iff.rfl
end Defs

section CompactPlusContraction
variable {E : Type*} [SeminormedAddCommGroup E]

/-- **Compact-plus-contraction criterion**: if at some positive time `t₀ > 0`, `S t₀ x = K x + U x`
where `K` maps bounded sets to totally bounded sets and `U` is `q`-Lipschitz with `(q : ℝ) < 1`,
then `S` is α-contractive. -/
theorem isAlphaContractive_of_compact_add_lipschitz {S : ℝ → E → E} {K U : E → E} {t₀ : ℝ}
    {q : ℝ≥0} (ht₀ : 0 < t₀) (hq : (q : ℝ) < 1) (hdecomp : ∀ x, S t₀ x = K x + U x)
    (hK : ∀ B : Set E, IsBounded B → TotallyBounded (K '' B)) (hU : LipschitzWith q U) :
    IsAlphaContractive S := by
  refine ⟨t₀, ht₀, q, hq, fun D hD _ ↦ ?_⟩
  have hsub : S t₀ '' D ⊆ K '' D + U '' D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hdecomp x ▸ Set.add_mem_add (mem_image_of_mem K hx) (mem_image_of_mem U hx)
  calc eKuratowskiMeasure (S t₀ '' D)
    _ ≤ eKuratowskiMeasure (K '' D) + eKuratowskiMeasure (U '' D) :=
        (eKuratowskiMeasure_mono hsub).trans (eKuratowskiMeasure_add_le _ _)
    _ ≤ (q : ℝ≥0∞) * eKuratowskiMeasure D := by
        rw [eKuratowskiMeasure_eq_zero_iff.mpr (hK D hD), zero_add]
        exact hU.eKuratowskiMeasure_image_le D
end CompactPlusContraction

section HaleAsymptoticSmoothness
/-- **Hale's asymptotic smoothness theorem**: on a complete pseudometric space `E`, every
α-contractive family `S : ℝ → E → E` satisfying the monoid laws `S 0 x = x` and
`S (t + s) x = S t (S s x)` (`t, s ≥ 0`) is asymptotically smooth. -/
theorem IsAlphaContractive.isAsymptoticallySmooth {E : Type*} [PseudoMetricSpace E]
    [CompleteSpace E] {S : ℝ → E → E} (hα : IsAlphaContractive S) (h0 : ∀ x, S 0 x = x)
    (hadd : ∀ ⦃t s⦄, 0 ≤ t → 0 ≤ s → ∀ x, S (t + s) x = S t (S s x)) :
    IsAsymptoticallySmooth S := by
  rcases hα with ⟨t₀, ht₀, q, hq, hcontr⟩
  rw [isAsymptoticallySmooth_iff]; intro D hD_bdd hD_inv
  let DSeq : ℕ → Set E := fun n ↦ S ((n : ℝ) * t₀) '' D
  let F : ℕ → Set E := fun n ↦ closure (DSeq n)
  have hDSeq_zero : DSeq 0 = D := by ext y; simp [DSeq, h0]
  have hDSeq_succ : ∀ n, DSeq (n + 1) = S t₀ '' DSeq n := fun n ↦ by
    dsimp only [DSeq]
    rw [Nat.cast_add, Nat.cast_one, add_one_mul, add_comm,
      Metric.semigroup_image_add_eq hadd D ht₀.le (mul_nonneg (Nat.cast_nonneg n) ht₀.le)]
  have hDSeq_props : ∀ n, DSeq n ⊆ D ∧ IsForwardInvariant S (DSeq n) ∧
      eKuratowskiMeasure (DSeq n) ≤ ((q : ℝ≥0∞) ^ n) * eKuratowskiMeasure D := fun n ↦ by
    induction n with
    | zero => exact ⟨hDSeq_zero.subset, hDSeq_zero.symm ▸ hD_inv, by simp [hDSeq_zero]⟩
    | succ n ih =>
      rcases ih with ⟨hsub, hinv, hmeas⟩; rw [hDSeq_succ n]
      refine ⟨(isForwardInvariant_iff_image_subset.mp hinv ht₀.le).trans hsub, ?_, ?_⟩
      · rw [isForwardInvariant_iff_image_subset]; intro s hs
        rw [← Metric.semigroup_image_add_eq hadd (DSeq n) hs ht₀.le, add_comm,
          Metric.semigroup_image_add_eq hadd (DSeq n) ht₀.le hs]
        exact image_mono (isForwardInvariant_iff_image_subset.mp hinv hs)
      · calc eKuratowskiMeasure (S t₀ '' DSeq n)
          _ ≤ (q : ℝ≥0∞) * eKuratowskiMeasure (DSeq n) := hcontr (DSeq n) (hD_bdd.subset hsub) hinv
          _ ≤ (q : ℝ≥0∞) * ((q : ℝ≥0∞) ^ n * eKuratowskiMeasure D) :=
              mul_le_mul_of_nonneg_left hmeas zero_le
          _ = (q : ℝ≥0∞) ^ (n + 1) * eKuratowskiMeasure D := by rw [pow_succ', mul_assoc]
  have hanti : Antitone F := antitone_nat_of_succ_le fun n ↦ by
    dsimp only [F]; rw [hDSeq_succ n]
    exact closure_mono (isForwardInvariant_iff_image_subset.mp (hDSeq_props n).2.1 ht₀.le)
  have hF_lim : Tendsto (fun n ↦ eKuratowskiMeasure (F n)) atTop (𝓝 0) := by
    have hq_lt : (q : ℝ≥0∞) < 1 := by exact_mod_cast hq
    have hpow_lim : Tendsto (fun n : ℕ ↦ (q : ℝ≥0∞) ^ n * eKuratowskiMeasure D) atTop (𝓝 0) := by
      simpa [zero_mul] using ENNReal.Tendsto.mul_const
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq_lt)
        (Or.inr (eKuratowskiMeasure_lt_top_iff_isBounded.mpr hD_bdd).ne)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_lim
      (fun _ ↦ zero_le) fun n ↦ by simpa [F] using (hDSeq_props n).2.2
  let K : Set E := ⋂ n, F n
  have hH_lim : Tendsto (fun n ↦ hausdorffESemidist (F n) K) atTop (𝓝 0) :=
    tendsto_hausdorffESemidist_iInter_of_tendsto_eKuratowskiMeasure_zero hanti
      (fun _ ↦ isClosed_closure) hF_lim
  refine ⟨K, isCompact_iInter_of_tendsto_eKuratowskiMeasure_zero (fun _ ↦ isClosed_closure) hF_lim,
    (iInter_subset F 0).trans_eq (congr_arg closure hDSeq_zero), uniformlyAttracts_iff.mpr ?_⟩
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  rcases eventually_atTop.mp ((ENNReal.tendsto_nhds_zero.mp hH_lim) ε hε) with ⟨N, hN⟩
  refine eventually_atTop.mpr ⟨(N : ℝ) * t₀, fun t ht ↦ ?_⟩
  have hts : 0 ≤ t - (N : ℝ) * t₀ := sub_nonneg.mpr ht
  have himg : S t '' D ⊆ F N := by
    rw [show t = (N : ℝ) * t₀ + (t - (N : ℝ) * t₀) from (add_sub_cancel _ _).symm,
      Metric.semigroup_image_add_eq hadd D (by positivity) hts]
    exact (image_mono (isForwardInvariant_iff_image_subset.mp hD_inv hts)).trans subset_closure
  exact (hausdorffESemidist_mono_left himg).trans (hN N le_rfl)

/-- **Hale's compact global attractor theorem**: on a complete metric space `E`, every ultimately
dissipative, α-contractive continuous dynamical semigroup `S` possesses a unique compact global
attractor `A ⊆ E`. -/
theorem IsAlphaContractive.existsUnique_isCompactGlobalAttractor {E : Type*} [MetricSpace E]
    [CompleteSpace E] {S : ℝ → E → E} (hS : IsContinuousSemigroup S)
    (hdiss : IsUltimatelyDissipative S) (hα : IsAlphaContractive S) :
    ∃! A : Set E, IsCompactGlobalAttractor S A := by
  obtain ⟨A, hA⟩ := (exists_isCompactGlobalAttractor_iff_isAsymptoticallySmooth hS hdiss).mpr
    (hα.isAsymptoticallySmooth hS.map_zero fun _ _ ht hs x ↦ hS.map_add ht hs x)
  exact ⟨A, hA, fun B hB ↦
    Dynamics.Semigroup.IsCompactGlobalAttractor.eq_of_isCompactGlobalAttractor hB hA⟩
end HaleAsymptoticSmoothness

section SeparationWitnesses
/-- On any real normed space `E`, the linear exponential contraction semigroup
`expContractionFlow γ` with decay rate `γ > 0` is α-contractive. -/
theorem isAlphaContractive_expContractionFlow {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ} (hγ : 0 < γ) :
    IsAlphaContractive (expContractionFlow (E := E) γ) := by
  let q : ℝ≥0 := ⟨Real.exp (-γ), (Real.exp_pos _).le⟩
  refine ⟨1, zero_lt_one, q, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ), fun D _ _ ↦ ?_⟩
  have himg : expContractionFlow γ 1 '' D = Real.exp (-γ) • D := by
    ext y; simp [expContractionFlow_apply, Set.mem_smul_set]
  rw [himg, eKuratowskiMeasure_smul, abs_of_pos (Real.exp_pos _),
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  exact le_rfl

/-- Non-vacuity witness: on any nontrivial real normed space `E`, there exists a non-identity
continuous dynamical semigroup that is α-contractive. -/
theorem exists_isAlphaContractive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ∃ S : ℝ → E → E, IsContinuousSemigroup S ∧ IsAlphaContractive S ∧ ∃ x : E, S 1 x ≠ x := by
  rcases exists_ne (0 : E) with ⟨v₀, hv₀⟩
  refine ⟨expContractionFlow 1, isContinuousSemigroup_expContractionFlow 1,
    isAlphaContractive_expContractionFlow zero_lt_one, v₀, fun h ↦ hv₀ ?_⟩
  have heq : Real.exp (-1) • v₀ = v₀ := by simpa [expContractionFlow_apply] using h
  have hsub : (Real.exp (-1) - 1) • v₀ = 0 := by rw [sub_smul, one_smul, heq, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr (Real.exp_lt_one_iff.mpr (by norm_num)).ne)

/-- Separation witness on `ℓ^∞(ℕ, ℝ)` (`lp (fun _ : ℕ ↦ ℝ) ⊤`): the continuous identity semigroup
`expContractionFlow 0` is not α-contractive. -/
theorem not_isAlphaContractive_expContractionFlow_zero :
    ¬ IsAlphaContractive (expContractionFlow (E := lp (fun _ : ℕ ↦ ℝ) ⊤) 0) := by
  rintro ⟨t₀, _, q, hq, hcontr⟩
  let B₁ : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := Metric.closedBall 0 1
  have himg : expContractionFlow 0 t₀ '' B₁ = B₁ := by ext x; simp [expContractionFlow_apply]
  have hle_ext := hcontr B₁ isBounded_closedBall
    (isForwardInvariant_closedBall_expContractionFlow le_rfl 1)
  rw [himg, eKuratowskiMeasure_closedBall_lp_top zero_le_one] at hle_ext
  have h2 : ENNReal.ofReal (2 * (1 : ℝ)) = 2 := by norm_num
  rw [h2] at hle_ext
  have hne : (q : ℝ≥0∞) * 2 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (by norm_num)
  have hle_real : (2 : ℝ) ≤ (q : ℝ) * 2 := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hne hle_ext
  linarith
end SeparationWitnesses
end Dynamics.Semigroup

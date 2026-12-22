/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Geometry.Euclidean.MedialAxis
public import PaperLib.Optimization.VariationalAnalysis.RhoConvexProx

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Data.EReal.Operations

/-!
# Pointwise-Min Moreau Decompositions, Active-Piece Calculus, and Squared-Distance Envelopes

This module develops Moreau–Yosida envelope and proximal resolvent decompositions for finite
pointwise minima, active-piece smoothness and subdifferential rules, and Hilbert-space
squared-distance / metric-projection Moreau calculus:

1. **Pointwise-minimum Moreau envelope and resolvent decompositions**:
   `Optimization.moreauYosida_iInf`, `Optimization.moreauYosidaResolvent_iInf`,
   `Optimization.isClosed_activeMoreauSet`, and
   `Optimization.continuous_moreauEnvelope_of_isMinRhoConvex`.
2. **Active-piece loci and smooth/convex min-max calculus**: `Optimization.activeMinLocus`,
   `Optimization.activeMaxLocus`, closedness under continuity, quadratic shift convexity
   `Optimization.sub_half_norm_sq_convexOn_of_hasLipschitzGrad`, active quadratic majorization, and
   limiting subgradient membership for convex maxima.
3. **Hilbert squared-distance and metric-projection proximal calculus**:
   `Optimization.moreauYosidaResolvent_charIndicator_eq_metricProjSet`,
   `Optimization.proximalMap_charIndicator_eq_nearestPointProj`,
   `Optimization.hasLipschitzGrad_half_infDist_sq`,
   `Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq`, and
   `Optimization.moreauYosidaResolvent_half_infDist_sq_eq_image_metricProjSet`.
4. **Separation witnesses**: `x ↦ -|x|` on `ℝ` is `IsMinRhoConvex 0` yet not `IsRhoConvex ρ` for
   any `ρ : ℝ`.

## Main declarations

- `Optimization.moreauYosida_iInf`, `Optimization.moreauYosidaResolvent_iInf`,
  `Optimization.moreauYosida_ne_top_of_isMinRhoConvex`,
  `Optimization.isClosed_activeMoreauSet`, `Optimization.moreauYosida_ne_bot_of_isMinRhoConvex`,
  `Optimization.nonempty_moreauYosidaResolvent_of_isMinRhoConvex`,
  `Optimization.continuous_moreauEnvelope_of_isMinRhoConvex`.
- `Optimization.activeMinLocus`, `Optimization.activeMaxLocus`,
  `Optimization.isClosed_activeMinLocus`, `Optimization.isClosed_activeMaxLocus`,
  `Optimization.convexOn_iSup_of_convexOn`,
  `Optimization.sub_half_norm_sq_convexOn_of_hasLipschitzGrad`,
  `Optimization.iInf_sub_half_norm_sq_convexOn_of_hasLipschitzGrad`,
  `Optimization.iInf_apply_le_add_inner_add_div_norm_sq_of_active_hasLipschitzGrad`,
  `Optimization.iInf_apply_le_add_inner_add_div_norm_sq_of_hasLipschitzGrad`,
  `Optimization.mem_subdifferential_iSup_of_convexOn_active`,
  `Optimization.mem_subdifferential_iSup_of_mem_activeMaxLocus`,
  `Optimization.mem_limitingSubdiff_iSup_of_convexOn_active`,
  `Optimization.mem_limitingSubdiff_iSup_of_mem_activeMaxLocus`.
- `Optimization.moreauYosidaResolvent_charIndicator_eq_metricProjSet`,
  `Optimization.proximalMap_charIndicator_eq_nearestPointProj`,
  `Optimization.moreauEnvelope_charIndicator_eq_div_infDist_sq`,
  `Optimization.convexOn_half_infDist_sq`, `Optimization.hasLipschitzGrad_half_infDist_sq`,
  `Optimization.convexOn_half_norm_sq_sub_half_infDist_sq`,
  `Optimization.hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq`,
  `Optimization.nonempty_metricProjSet_iUnion_of_isClosed_convex`,
  `Optimization.moreauYosidaResolvent_half_infDist_sq_eq_image_metricProjSet`.
- `Optimization.isMinRhoConvex_neg_abs`, `Optimization.not_isRhoConvex_neg_abs`.

## References

* Jan Harold Alcantara, Ching-pei Lee, *Global convergence and acceleration of projection
  methods for feasibility problems involving union convex sets*, arXiv:2202.10052 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Optimization

section MinDecomp

private lemma iInf_add_real_coe {ι : Sort*} (f : ι → EReal) (r : ℝ) :
    (⨅ j, f j) + (r : EReal) = ⨅ j, (f j + (r : EReal)) := by
  have hsub (u : EReal) : u + (r : EReal) = u - ((-r : ℝ) : EReal) := by
    rw [sub_eq_add_neg, EReal.coe_neg, neg_neg]
  rw [hsub, ← EReal.iInf_sub_coe]; exact iInf_congr fun j ↦ (hsub (f j)).symm

private lemma iInf_add_finite {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → EReal) (c : EReal) :
    (⨅ j, f j) + c = ⨅ j, (f j + c) := by
  refine le_antisymm (le_iInf fun j ↦ add_le_add (iInf_le f j) le_rfl) ?_
  obtain ⟨j₀, hj₀⟩ := exists_eq_ciInf_of_finite (f := f); exact hj₀ ▸ iInf_le (fun j ↦ f j + c) j₀

private lemma moreauYosida_iInf_finite {H : Type*} [PseudoEMetricSpace H] {ι : Type*}
    [Finite ι] [Nonempty ι] (gᵢ : ι → H → EReal) (lam : ℝ≥0) (w : H) :
    TauCeti.moreauYosida (fun x ↦ ⨅ j, gᵢ j x) lam w = ⨅ j, TauCeti.moreauYosida (gᵢ j) lam w := by
  rw [TauCeti.moreauYosida_def]
  trans ⨅ (y) (_ : edist w y ≠ ⊤), ⨅ j, (gᵢ j y + (edist w y ^ 2 / (2 * lam) : ℝ≥0∞))
  · exact iInf_congr fun y ↦ iInf_congr fun _ ↦ iInf_add_finite (fun j ↦ gᵢ j y) _
  · rw [show (⨅ (y) (_ : edist w y ≠ ⊤), ⨅ j, (gᵢ j y + (edist w y ^ 2 / (2 * lam) : ℝ≥0∞))) =
        ⨅ y, ⨅ j, ⨅ (_ : edist w y ≠ ⊤), (gᵢ j y + (edist w y ^ 2 / (2 * lam) : ℝ≥0∞)) from
      iInf_congr fun y ↦ iInf_comm, iInf_comm]
    exact iInf_congr fun j ↦ (TauCeti.moreauYosida_def (gᵢ j) lam w).symm

/-- **Pointwise-minimum Moreau envelope identity**: for any family `gᵢ : ι → H → EReal` on a
pseudometric space and `0 < lam`, `moreauYosida (fun x ↦ ⨅ j, gᵢ j x) lam w =
⨅ j, moreauYosida (gᵢ j) lam w`. -/
theorem moreauYosida_iInf {H : Type*} [PseudoMetricSpace H] {ι : Sort*}
    (gᵢ : ι → H → EReal) {lam : ℝ≥0} (hlam : 0 < lam) (w : H) :
    TauCeti.moreauYosida (fun x ↦ ⨅ j, gᵢ j x) lam w = ⨅ j, TauCeti.moreauYosida (gᵢ j) lam w := by
  simp only [TauCeti.moreauYosida_eq_iInf, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam]
  rw [iInf_congr fun y ↦ iInf_add_real_coe (fun j ↦ gᵢ j y) _]; exact iInf_comm

/-- **Pointwise-minimum proximal resolvent decomposition**: for a finite nonempty family
`gᵢ : ι → H → EReal`, the resolvent of `x ↦ ⨅ j, gᵢ j x` at `w` is the union of the resolvents of
the active pieces achieving `moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w = moreauYosida (gᵢ j) lam w`.
-/
theorem moreauYosidaResolvent_iInf {H : Type*} [PseudoEMetricSpace H] {ι : Type*}
    [Finite ι] [Nonempty ι] (gᵢ : ι → H → EReal) (lam : ℝ≥0) (w : H) :
    TauCeti.moreauYosidaResolvent (fun x ↦ ⨅ j, gᵢ j x) lam w =
      ⋃ (j : ι) (_ : TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w =
        TauCeti.moreauYosida (gᵢ j) lam w), TauCeti.moreauYosidaResolvent (gᵢ j) lam w := by
  have hmy_iInf := moreauYosida_iInf_finite gᵢ lam w
  ext p; simp only [Set.mem_iUnion, exists_prop]
  rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida]
  constructor
  · rintro ⟨hp_dist, hp_eq⟩; rw [iInf_add_finite] at hp_eq
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite
      (f := fun k : ι ↦ gᵢ k p + (edist w p ^ 2 / (2 * lam) : ℝ≥0∞))
    have hpj_eq : gᵢ j p + (edist w p ^ 2 / (2 * lam) : ℝ≥0∞) =
        TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w := hj.trans hp_eq
    have hj_eq : TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w =
        TauCeti.moreauYosida (gᵢ j) lam w :=
      le_antisymm (hmy_iInf ▸ iInf_le (fun k ↦ TauCeti.moreauYosida (gᵢ k) lam w) j)
        ((TauCeti.moreauYosida_le (gᵢ j) lam hp_dist).trans_eq hpj_eq)
    exact ⟨j, hj_eq, TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.2
      ⟨hp_dist, hpj_eq.trans hj_eq⟩⟩
  · rintro ⟨j, hj_eq, hpj⟩
    rw [TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida] at hpj
    refine ⟨hpj.1, le_antisymm ?_ (TauCeti.moreauYosida_le _ lam hpj.1)⟩
    rw [iInf_add_finite]
    exact (iInf_le (fun k ↦ gᵢ k p + (edist w p ^ 2 / (2 * lam) : ℝ≥0∞)) j).trans_eq
      (hpj.2.trans hj_eq.symm)

private lemma continuous_finset_inf'_real {E ι : Type*} [TopologicalSpace E]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → E → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun w ↦ s.inf' hs (fun k ↦ f k w)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using hf k (Finset.mem_singleton_self k)
  | @cons k t hkt ht ih =>
    have heq : (fun w ↦ (Finset.cons k t hkt).inf' ⟨k, Finset.mem_cons_self k t⟩ (fun j ↦ f j w)) =
        fun w ↦ min (f k w) (t.inf' ht (fun j ↦ f j w)) := by
      ext w; exact Finset.inf'_cons ht (fun j ↦ f j w)
    rw [heq]; exact (hf k (Finset.mem_cons_self k t)).min
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

private lemma continuous_iInf_finite_real {E ι : Type*} [TopologicalSpace E] [Finite ι]
    [Nonempty ι] {f : ι → E → ℝ} (hf : ∀ k, Continuous (f k)) :
    Continuous (fun w ↦ ⨅ k, f k w) := by
  cases nonempty_fintype ι
  have heq : (fun w ↦ ⨅ k, f k w) =
      fun w ↦ Finset.univ.inf' Finset.univ_nonempty (fun k ↦ f k w) := by
    ext w; refine le_antisymm ?_
      (le_ciInf fun k ↦ Finset.inf'_le (fun j ↦ f j w) (Finset.mem_univ k))
    exact Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦
      ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k
  rw [heq]; exact continuous_finset_inf'_real Finset.univ_nonempty fun k _ ↦ hf k

/-- For a min-`ρ`-convex functional `g` and `0 < lam`, `TauCeti.moreauYosida g lam w` never takes
the value `⊤`. -/
theorem moreauYosida_ne_top_of_isMinRhoConvex {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {ρ : ℝ} {g : H → EReal} (hg : IsMinRhoConvex ρ g) {lam : ℝ≥0} (hlam : 0 < lam) (w : H) :
    TauCeti.moreauYosida g lam w ≠ ⊤ := TauCeti.moreauYosida_ne_top_of_isProper hg.isProper hlam w

section MinHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma coe_iInf_moreauEnvelope_eq {ι : Type*} [Finite ι] [Nonempty ι] {ρ : ℝ}
    {gᵢ : ι → H → EReal} (hgᵢ : ∀ k, LowerSemicontinuous (gᵢ k) ∧ IsRhoConvex ρ (gᵢ k))
    {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    ((⨅ k, TauCeti.moreauEnvelope (gᵢ k) lam w : ℝ) : EReal) =
      TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w := by
  have hcoe (k : ι) : ((TauCeti.moreauEnvelope (gᵢ k) lam w : ℝ) : EReal) =
      TauCeti.moreauYosida (gᵢ k) lam w :=
    coe_moreauEnvelope_eq_moreauYosida_of_isRhoConvex (hgᵢ k).2 (hgᵢ k).1 hlam hρlam w
  rw [moreauYosida_iInf gᵢ hlam w]
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ TauCeti.moreauEnvelope (gᵢ k) lam w)
  refine le_antisymm (le_iInf fun k ↦ ?_)
    (by rw [← hk₀, hcoe k₀]; exact iInf_le (fun k ↦ TauCeti.moreauYosida (gᵢ k) lam w) k₀)
  rw [← hcoe k, EReal.coe_le_coe_iff]; exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k

/-- For a finite family of lower semicontinuous `ρ`-convex functionals `gᵢ` with `0 < lam` and
`0 < 1 + ρ * lam`, the active Moreau envelope locus
`{w | TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w = TauCeti.moreauYosida (gᵢ j) lam w}`
is closed. -/
theorem isClosed_activeMoreauSet {ι : Type*} [Finite ι] {ρ : ℝ} {gᵢ : ι → H → EReal}
    (hgᵢ : ∀ k, LowerSemicontinuous (gᵢ k) ∧ IsRhoConvex ρ (gᵢ k)) {lam : ℝ≥0} (hlam : 0 < lam)
    (hρlam : 0 < 1 + ρ * (lam : ℝ)) (j : ι) :
    IsClosed {w : H | TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w =
      TauCeti.moreauYosida (gᵢ j) lam w} := by
  have : Nonempty ι := ⟨j⟩
  have hcont : ∀ k, Continuous (TauCeti.moreauEnvelope (gᵢ k) lam) := fun k ↦
    continuous_moreauEnvelope_of_isRhoConvex (hgᵢ k).2 (hgᵢ k).1 hlam hρlam
  have heq_set :
      {w : H | TauCeti.moreauYosida (fun x ↦ ⨅ k, gᵢ k x) lam w =
        TauCeti.moreauYosida (gᵢ j) lam w} =
      {w : H | (⨅ k, TauCeti.moreauEnvelope (gᵢ k) lam w) =
        TauCeti.moreauEnvelope (gᵢ j) lam w} := by
    ext w; simp only [Set.mem_ofPred_eq]
    rw [← coe_iInf_moreauEnvelope_eq hgᵢ hlam hρlam w,
      ← coe_moreauEnvelope_eq_moreauYosida_of_isRhoConvex (hgᵢ j).2 (hgᵢ j).1 hlam hρlam w,
      EReal.coe_eq_coe_iff]
  rw [heq_set]; exact isClosed_eq (continuous_iInf_finite_real hcont) (hcont j)

/-- For a min-`ρ`-convex functional `g` with `0 < lam` and `0 < 1 + ρ * lam`,
`TauCeti.moreauYosida g lam w` never takes the value `⊥`. -/
theorem moreauYosida_ne_bot_of_isMinRhoConvex {ρ : ℝ} {g : H → EReal} (hg : IsMinRhoConvex ρ g)
    {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : 0 < 1 + ρ * (lam : ℝ)) (w : H) :
    TauCeti.moreauYosida g lam w ≠ ⊥ := by
  rcases isMinRhoConvex_iff.mp hg with ⟨n, hn, gᵢ, hgᵢ, hmin⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [show g = fun x ↦ ⨅ j, gᵢ j x from funext hmin, moreauYosida_iInf gᵢ hlam w]
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ TauCeti.moreauYosida (gᵢ k) lam w)
  exact hj ▸ moreauYosida_ne_bot_of_isRhoConvex (hgᵢ j).1 (hgᵢ j).2 hlam hρlam w

/-- For a min-`ρ`-convex functional `g`, `0 < lam`, and `0 < 1 + ρ * lam`,
`TauCeti.moreauYosidaResolvent g lam w` is nonempty at every `w : H`. -/
theorem nonempty_moreauYosidaResolvent_of_isMinRhoConvex {ρ : ℝ} {g : H → EReal}
    (hg : IsMinRhoConvex ρ g) {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : 0 < 1 + ρ * (lam : ℝ))
    (w : H) : (TauCeti.moreauYosidaResolvent g lam w).Nonempty := by
  rcases isMinRhoConvex_iff.mp hg with ⟨n, hn, gᵢ, hgᵢ, hmin⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [show g = fun x ↦ ⨅ j, gᵢ j x from funext hmin, moreauYosidaResolvent_iInf]
  obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ TauCeti.moreauYosida (gᵢ k) lam w)
  obtain ⟨p, hp, -⟩ :=
    existsUnique_mem_moreauYosidaResolvent_of_isRhoConvex (hgᵢ j).1 (hgᵢ j).2 hlam hρlam w
  exact ⟨p, Set.mem_iUnion.2
    ⟨j, Set.mem_iUnion.2 ⟨(moreauYosida_iInf gᵢ hlam w).trans hj.symm, hp⟩⟩⟩

/-- Continuity of `TauCeti.moreauEnvelope g lam` for min-`ρ`-convex `g` when `0 < lam` and
`0 < 1 + ρ * lam`. -/
theorem continuous_moreauEnvelope_of_isMinRhoConvex {ρ : ℝ} {g : H → EReal}
    (hg : IsMinRhoConvex ρ g) {lam : ℝ≥0} (hlam : 0 < lam) (hρlam : 0 < 1 + ρ * (lam : ℝ)) :
    Continuous (TauCeti.moreauEnvelope g lam) := by
  rcases isMinRhoConvex_iff.mp hg with ⟨n, hn, gᵢ, hgᵢ, hmin⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hfun : TauCeti.moreauEnvelope g lam = fun w ↦ ⨅ j, TauCeti.moreauEnvelope (gᵢ j) lam w := by
    ext w
    have hmy := coe_iInf_moreauEnvelope_eq (fun k ↦ ⟨(hgᵢ k).2, (hgᵢ k).1⟩) hlam hρlam w
    rw [← show g = fun x ↦ ⨅ j, gᵢ j x from funext hmin] at hmy
    simpa [TauCeti.moreauEnvelope_def] using congrArg EReal.toReal hmy.symm
  rw [hfun]
  exact continuous_iInf_finite_real fun j ↦
    continuous_moreauEnvelope_of_isRhoConvex (hgᵢ j).1 (hgᵢ j).2 hlam hρlam

end MinHilbert
end MinDecomp

section ActiveSetsAndSmoothMinMax
section ActiveSets

/-- The active-minimum locus of piece `i` for the pointwise infimum `w ↦ ⨅ k, fᵢ k w`. -/
def activeMinLocus {E ι : Type*} (fᵢ : ι → E → ℝ) (i : ι) : Set E := {w | (⨅ k, fᵢ k w) = fᵢ i w}

/-- Definitional unfolding of `Optimization.activeMinLocus`. -/
theorem activeMinLocus_def {E ι : Type*} (fᵢ : ι → E → ℝ) (i : ι) :
    activeMinLocus fᵢ i = {w | (⨅ k, fᵢ k w) = fᵢ i w} := by rfl

/-- Membership characterization for `Optimization.activeMinLocus`. -/
@[simp, grind =] theorem mem_activeMinLocus_iff {E ι : Type*} {fᵢ : ι → E → ℝ} {i : ι} {w : E} :
    w ∈ activeMinLocus fᵢ i ↔ (⨅ k, fᵢ k w) = fᵢ i w := by rfl

/-- The active-maximum locus of piece `m` for the pointwise supremum `w ↦ ⨆ k, hₘ k w`. -/
def activeMaxLocus {E ι : Type*} (hₘ : ι → E → ℝ) (m : ι) : Set E := {w | (⨆ k, hₘ k w) = hₘ m w}

/-- Definitional unfolding of `Optimization.activeMaxLocus`. -/
theorem activeMaxLocus_def {E ι : Type*} (hₘ : ι → E → ℝ) (m : ι) :
    activeMaxLocus hₘ m = {w | (⨆ k, hₘ k w) = hₘ m w} := by rfl

/-- Membership characterization for `Optimization.activeMaxLocus`. -/
@[simp, grind =] theorem mem_activeMaxLocus_iff {E ι : Type*} {hₘ : ι → E → ℝ} {m : ι} {w : E} :
    w ∈ activeMaxLocus hₘ m ↔ (⨆ k, hₘ k w) = hₘ m w := by rfl

/-- For a finite nonempty family `fᵢ`, every point belongs to `activeMinLocus fᵢ i` for some `i`.
-/
theorem exists_mem_activeMinLocus {E ι : Type*} [Finite ι] [Nonempty ι] (fᵢ : ι → E → ℝ) (w : E) :
    ∃ i, w ∈ activeMinLocus fᵢ i := by
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ fᵢ k w)
  exact ⟨i, mem_activeMinLocus_iff.mpr hi.symm⟩

/-- For a finite nonempty family `hₘ`, every point belongs to `activeMaxLocus hₘ m` for some `m`.
-/
theorem exists_mem_activeMaxLocus {E ι : Type*} [Finite ι] [Nonempty ι] (hₘ : ι → E → ℝ) (w : E) :
    ∃ m, w ∈ activeMaxLocus hₘ m := by
  obtain ⟨m, hm⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ hₘ k w)
  exact ⟨m, mem_activeMaxLocus_iff.mpr hm.symm⟩

private lemma iSup_eq_neg_iInf_neg {ι : Type*} [Finite ι] [Nonempty ι] (f : ι → ℝ) :
    (⨆ k, f k) = -⨅ k, (-f k) := by
  obtain ⟨k₀, hk₀⟩ := exists_eq_ciSup_of_finite (f := f)
  obtain ⟨k₁, hk₁⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ -f k)
  refine le_antisymm ?_ ?_
  · rw [← hk₀]; linarith [ciInf_le (Set.Finite.bddBelow (Set.finite_range fun k ↦ -f k)) k₀]
  · rw [← hk₁]; linarith [le_ciSup (Set.Finite.bddAbove (Set.finite_range f)) k₁]

/-- For a finite family of continuous functions `fᵢ`, each active-minimum locus
`activeMinLocus fᵢ i` is closed. -/
theorem isClosed_activeMinLocus {E ι : Type*} [TopologicalSpace E] [Finite ι] {fᵢ : ι → E → ℝ}
    (hf : ∀ k, Continuous (fᵢ k)) (i : ι) : IsClosed (activeMinLocus fᵢ i) := by
  have : Nonempty ι := ⟨i⟩
  rw [activeMinLocus_def]; exact isClosed_eq (continuous_iInf_finite_real hf) (hf i)

/-- For a finite family of continuous functions `hₘ`, each active-maximum locus
`activeMaxLocus hₘ m` is closed. -/
theorem isClosed_activeMaxLocus {E ι : Type*} [TopologicalSpace E] [Finite ι] {hₘ : ι → E → ℝ}
    (hh : ∀ k, Continuous (hₘ k)) (m : ι) : IsClosed (activeMaxLocus hₘ m) := by
  have : Nonempty ι := ⟨m⟩
  have hcont : Continuous (fun w ↦ ⨆ k, hₘ k w) := by
    rw [show (fun w ↦ ⨆ k, hₘ k w) = fun w ↦ -⨅ k, (-hₘ k w) from
      funext fun w ↦ iSup_eq_neg_iInf_neg (fun k ↦ hₘ k w)]
    exact (continuous_iInf_finite_real fun k ↦ (hh k).neg).neg
  rw [activeMaxLocus_def]; exact isClosed_eq hcont (hh m)

end ActiveSets

section SmoothMinMax

/-- A pointwise supremum of a finite nonempty family of convex functions on `s` is convex on `s`.
-/
theorem convexOn_iSup_of_convexOn {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    [Finite ι] [Nonempty ι] {s : Set E} {hₘ : ι → E → ℝ} (hh : ∀ k, ConvexOn ℝ s (hₘ k)) :
    ConvexOn ℝ s (fun x ↦ ⨆ k, hₘ k x) := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  refine ⟨(hh k₀).1, fun x hx y hy a b ha hb hab ↦ ciSup_le fun k ↦ ?_⟩
  simp only [smul_eq_mul]
  have hkx := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j ↦ hₘ j x)) k
  have hky := le_ciSup (Set.Finite.bddAbove (Set.finite_range fun j ↦ hₘ j y)) k
  have hk := (hh k).2 hx hy ha hb hab
  simp only [smul_eq_mul] at hk
  exact hk.trans (add_le_add (mul_le_mul_of_nonneg_left hkx ha) (mul_le_mul_of_nonneg_left hky hb))

/-- Quadratic shift convexity for `L`-smooth functions: if `TauCeti.HasLipschitzGrad L fᵢ gᵢ`,
then `w ↦ (L / 2) * ‖w‖ ^ 2 - fᵢ w` is convex on `Set.univ`. -/
theorem sub_half_norm_sq_convexOn_of_hasLipschitzGrad
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : ℝ} {fᵢ : E → ℝ} {gᵢ : E → E} (hf : TauCeti.HasLipschitzGrad L fᵢ gᵢ) :
    ConvexOn ℝ Set.univ (fun w ↦ (L / 2) * ‖w‖ ^ 2 - fᵢ w) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  set z := a • x + b • y
  have hx := hf.apply_le_add_inner_add_div_norm_sq z x
  have hy := hf.apply_le_add_inner_add_div_norm_sq z y
  have hcomb : a • (x - z) + b • (y - z) = 0 := by
    simp only [z]; rw [show a • (x - (a • x + b • y)) + b • (y - (a • x + b • y)) =
      (a • x + b • y) - (a + b) • (a • x + b • y) by module, hab, one_smul, sub_self]
  have hinner : a * ⟪gᵢ z, x - z⟫ + b * ⟪gᵢ z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb,
      inner_zero_right]
  have hxz : x - z = b • (x - y) := by
    rw [show x - (a • x + b • y) = (a + b) • x - (a • x + b • y) by rw [hab, one_smul]]; module
  have hyz : y - z = (-a) • (x - y) := by
    rw [show y - (a • x + b • y) = (a + b) • y - (a • x + b • y) by rw [hab, one_smul]]; module
  have hnorm_sum : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg, Real.norm_of_nonneg ha,
      mul_pow, mul_pow]
    calc a * (b ^ 2 * ‖x - y‖ ^ 2) + b * (a ^ 2 * ‖x - y‖ ^ 2)
        = a * b * (a + b) * ‖x - y‖ ^ 2 := by ring
      _ = a * b * ‖x - y‖ ^ 2 := by rw [hab, mul_one]
  have hnorm_z : ‖z‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
    simp only [z]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
    conv_rhs => rw [← mul_one (a * ‖x‖ ^ 2), ← mul_one (b * ‖y‖ ^ 2), ← hab]
    ring
  have h1 := mul_le_mul_of_nonneg_left hx ha; have h2 := mul_le_mul_of_nonneg_left hy hb
  have hmul : (a + b) * fᵢ z = fᵢ z := by rw [hab, one_mul]
  have hdist : a * (L / 2 * ‖x - z‖ ^ 2) + b * (L / 2 * ‖y - z‖ ^ 2) =
      (L / 2) * (a * b * ‖x - y‖ ^ 2) := by rw [← hnorm_sum]; ring
  have hq : (L / 2) * ‖z‖ ^ 2 =
      a * ((L / 2) * ‖x‖ ^ 2) + b * ((L / 2) * ‖y‖ ^ 2) - (L / 2) * (a * b * ‖x - y‖ ^ 2) := by
    rw [hnorm_z]; ring
  linarith

/-- Quadratic shift convexity for finite pointwise minima of `L`-smooth functions: if
`∀ i, TauCeti.HasLipschitzGrad L (fᵢ i) (gradᵢ i)`, then `w ↦ (L / 2) * ‖w‖ ^ 2 - ⨅ i, fᵢ i w`
is convex on `Set.univ`. -/
theorem iInf_sub_half_norm_sq_convexOn_of_hasLipschitzGrad
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι] [Nonempty ι]
    {L : ℝ} {fᵢ : ι → E → ℝ} {gradᵢ : ι → E → E}
    (hf : ∀ i, TauCeti.HasLipschitzGrad L (fᵢ i) (gradᵢ i)) :
    ConvexOn ℝ Set.univ (fun w ↦ (L / 2) * ‖w‖ ^ 2 - ⨅ i, fᵢ i w) := by
  have heq : (fun w ↦ (L / 2) * ‖w‖ ^ 2 - ⨅ i, fᵢ i w) =
      fun w ↦ ⨆ i, ((L / 2) * ‖w‖ ^ 2 - fᵢ i w) := by
    ext w
    obtain ⟨i₀, hi₀⟩ := exists_eq_ciInf_of_finite (f := fun k ↦ fᵢ k w)
    obtain ⟨i₁, hi₁⟩ := exists_eq_ciSup_of_finite (f := fun k ↦ (L / 2) * ‖w‖ ^ 2 - fᵢ k w)
    refine le_antisymm ?_ ?_
    · rw [← hi₀]
      exact le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ (L / 2) * ‖w‖ ^ 2 - fᵢ k w)) i₀
    · rw [← hi₁]
      exact sub_le_sub_left (ciInf_le (Set.Finite.bddBelow (Set.finite_range fun k ↦ fᵢ k w)) i₁) _
  rw [heq]
  exact convexOn_iSup_of_convexOn fun i ↦ sub_half_norm_sq_convexOn_of_hasLipschitzGrad (hf i)

/-- Active-piece quadratic descent upper bound for a finite pointwise minimum of `Lᵢ`-smooth
functions: when `0 < lam`, `lam ≤ (⨆ k, Lᵢ k)⁻¹`, and `w ∈ Optimization.activeMinLocus fᵢ i`,
`(⨅ k, fᵢ k z) ≤ (⨅ k, fᵢ k w) + ⟪gradᵢ i w, z - w⟫ + (1 / (2 * lam)) * ‖z - w‖ ^ 2`. -/
theorem iInf_apply_le_add_inner_add_div_norm_sq_of_hasLipschitzGrad
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite ι]
    {fᵢ : ι → E → ℝ} {gradᵢ : ι → E → E} {Lᵢ : ι → ℝ}
    (hgrad : ∀ k, TauCeti.HasLipschitzGrad (Lᵢ k) (fᵢ k) (gradᵢ k))
    {lam : ℝ} (hlam : 0 < lam) (hlamL : lam ≤ (⨆ k, Lᵢ k)⁻¹)
    {i : ι} {w : E} (hw : w ∈ activeMinLocus fᵢ i) (z : E) :
    (⨅ k, fᵢ k z) ≤ (⨅ k, fᵢ k w) + ⟪gradᵢ i w, z - w⟫ + (1 / (2 * lam)) * ‖z - w‖ ^ 2 := by
  have : Nonempty ι := ⟨i⟩; set L : ℝ := ⨆ k, Lᵢ k
  have hLi_le : Lᵢ i ≤ L := le_ciSup (Set.Finite.bddAbove (Set.finite_range Lᵢ)) i
  have hL_pos : 0 < L := by
    rcases ((hgrad i).nonneg.trans hLi_le).eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, inv_zero] at hlamL; linarith
    · exact hpos
  have hL_le_inv : L ≤ lam⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀' hlam]
    exact (mul_le_mul_of_nonneg_right hlamL hL_pos.le).trans_eq (inv_mul_cancel₀ hL_pos.ne')
  have hf_le : (⨅ k, fᵢ k z) ≤ fᵢ i z :=
    ciInf_le (Set.Finite.bddBelow (Set.finite_range fun k ↦ fᵢ k z)) i
  have hdesc := (hgrad i).apply_le_add_inner_add_div_norm_sq w z
  rw [mem_activeMinLocus_iff] at hw
  have hcoeff : Lᵢ i / 2 ≤ 1 / (2 * lam) := by
    have h1 := div_le_div_of_nonneg_right hLi_le (by norm_num : (0 : ℝ) ≤ 2)
    have h2 := div_le_div_of_nonneg_right hL_le_inv (by norm_num : (0 : ℝ) ≤ 2)
    linarith [show lam⁻¹ / 2 = 1 / (2 * lam) by ring]
  linarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖z - w‖)]

/-- Active-piece subgradient membership for `TauCeti.subdifferential`: if each `hₘ k` is convex on
`Set.univ`, `hₘ m` has Fréchet derivative `innerSL ℝ g` at `w`, and `w ∈ activeMaxLocus hₘ m`, then
`innerSL ℝ g ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip
(fun x ↦ ((⨆ k, hₘ k x : ℝ) : EReal)) w`. -/
theorem mem_subdifferential_iSup_of_mem_activeMaxLocus
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Finite ι]
    {hₘ : ι → H → ℝ} (hh : ∀ k, ConvexOn ℝ Set.univ (hₘ k))
    {m : ι} {w g : H} (hd : HasFDerivAt (hₘ m) (innerSL ℝ g) w) (hw : w ∈ activeMaxLocus hₘ m) :
    innerSL ℝ g ∈ TauCeti.subdifferential (topDualPairing ℝ H).flip
      (fun x ↦ ((⨆ k, hₘ k x : ℝ) : EReal)) w := by
  have : Nonempty ι := ⟨m⟩
  rw [TauCeti.mem_subdifferential_coe_iff]; intro x
  rw [LinearMap.flip_apply, topDualPairing_apply, innerSL_apply_apply,
    mem_activeMaxLocus_iff.1 hw]
  exact ((hh m).add_inner_le_of_hasFDerivAt (g := fun _ ↦ g) hd x).trans
    (le_ciSup (Set.Finite.bddAbove (Set.finite_range fun k ↦ hₘ k x)) m)

/-- Active-piece limiting subgradient membership: under the hypotheses of
`mem_subdifferential_iSup_of_mem_activeMaxLocus`, `innerSL ℝ g` belongs to
`VariationalAnalysis.limitingSubdiff (fun x ↦ ((⨆ k, hₘ k x : ℝ) : EReal)) w`. -/
theorem mem_limitingSubdiff_iSup_of_mem_activeMaxLocus
    {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Finite ι]
    {hₘ : ι → H → ℝ} (hh : ∀ k, ConvexOn ℝ Set.univ (hₘ k))
    {m : ι} {w g : H} (hd : HasFDerivAt (hₘ m) (innerSL ℝ g) w) (hw : w ∈ activeMaxLocus hₘ m) :
    innerSL ℝ g ∈ VariationalAnalysis.limitingSubdiff
      (fun x ↦ ((⨆ k, hₘ k x : ℝ) : EReal)) w :=
  VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ w
    (VariationalAnalysis.subdifferential_subset_frechetSubdiff
      (mem_subdifferential_iSup_of_mem_activeMaxLocus hh hd hw))

end SmoothMinMax
end ActiveSetsAndSmoothMinMax

section SquaredDistCalculus

/-- For any nonempty set `S` in a normed group and `0 < lam`, the proximal resolvent of
`VariationalAnalysis.charIndicator S` equals `Metric.metricProjSet S`. -/
theorem moreauYosidaResolvent_charIndicator_eq_metricProjSet {E : Type*} [NormedAddCommGroup E]
    {S : Set E} (hne : S.Nonempty) {lam : ℝ≥0} (hlam : 0 < lam) (z : E) :
    TauCeti.moreauYosidaResolvent (VariationalAnalysis.charIndicator S) lam z =
      Metric.metricProjSet S z := by
  have h2lam : (0 : ℝ) < 2 * (lam : ℝ) := by positivity
  ext p; rw [TauCeti.mem_moreauYosidaResolvent_iff, Metric.mem_metricProjSet_iff]
  simp only [ne_eq, edist_ne_top, not_false_eq_true, forall_const, true_and,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam]
  refine ⟨fun hmin ↦ ?_, fun ⟨hpS, hmin⟩ q ↦ ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hne
    have hpS : p ∈ S := by
      by_contra hp_not; have hle := hmin q₀
      rw [VariationalAnalysis.charIndicator_of_notMem hp_not,
        VariationalAnalysis.charIndicator_of_mem hq₀, zero_add,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    refine ⟨hpS, fun q hq ↦ ?_⟩; have hle := hmin q
    rw [VariationalAnalysis.charIndicator_of_mem hpS,
      VariationalAnalysis.charIndicator_of_mem hq, zero_add, zero_add, EReal.coe_le_coe_iff,
      div_le_div_iff_of_pos_right h2lam] at hle
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by simpa [sq] using hle)
  · by_cases hqS : q ∈ S
    · rw [VariationalAnalysis.charIndicator_of_mem hpS,
        VariationalAnalysis.charIndicator_of_mem hqS, zero_add, zero_add, EReal.coe_le_coe_iff,
        div_le_div_iff_of_pos_right h2lam]
      exact pow_le_pow_left₀ dist_nonneg (hmin q hqS) 2
    · rw [VariationalAnalysis.charIndicator_of_notMem hqS,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

section HilbertDist
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a nonempty closed convex set `R` in a Hilbert space `H` and `0 < lam`,
`TauCeti.proximalMap (VariationalAnalysis.charIndicator R) lam` equals `Metric.nearestPointProj R`.
-/
theorem proximalMap_charIndicator_eq_nearestPointProj {R : Set H} (hne : R.Nonempty)
    (hclosed : IsClosed R) (hconv : Convex ℝ R) {lam : ℝ≥0} (hlam : 0 < lam) (w : H) :
    TauCeti.proximalMap (VariationalAnalysis.charIndicator R) lam w =
      Metric.nearestPointProj R w := by
  have hunp : w ∈ Metric.unpSet R := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]; exact Set.mem_univ w
  apply Metric.eq_nearestPointProj_of_mem_unpSet hunp
  rw [← moreauYosidaResolvent_charIndicator_eq_metricProjSet hne hlam w]
  exact TauCeti.proximalMap_mem_moreauYosidaResolvent
    (isRhoConvex_charIndicator hne hconv).isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed) hlam w

/-- For a nonempty closed convex set `R` in a Hilbert space `H` and `0 < lam`,
`TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator R) lam w = infDist w R ^ 2 / (2 * lam)`.
-/
theorem moreauEnvelope_charIndicator_eq_div_infDist_sq {R : Set H} (hne : R.Nonempty)
    (hclosed : IsClosed R) (hconv : Convex ℝ R) {lam : ℝ≥0} (hlam : 0 < lam) (w : H) :
    TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator R) lam w =
      Metric.infDist w R ^ 2 / (2 * (lam : ℝ)) := by
  have hunp : w ∈ Metric.unpSet R := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hne hclosed hconv]; exact Set.mem_univ w
  rw [TauCeti.moreauEnvelope_eq_toReal_add_div (isRhoConvex_charIndicator hne hconv).isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed) hlam w,
    proximalMap_charIndicator_eq_nearestPointProj hne hclosed hconv hlam w,
    VariationalAnalysis.charIndicator_of_mem (Metric.nearestPointProj_mem_of_mem_unpSet hunp),
    EReal.toReal_zero, zero_add, ← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hunp]

/-- Convexity of the half squared distance `w ↦ (1 / 2) * infDist w R ^ 2` to a nonempty closed
convex set `R` in a Hilbert space `H`. -/
theorem convexOn_half_infDist_sq {R : Set H} (hne : R.Nonempty) (hclosed : IsClosed R)
    (hconv : Convex ℝ R) : ConvexOn ℝ Set.univ (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w R ^ 2) := by
  have heq : (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w R ^ 2) =
      TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator R) 1 := by
    ext w; rw [moreauEnvelope_charIndicator_eq_div_infDist_sq hne hclosed hconv one_pos w]
    norm_num; ring
  rw [heq]
  exact TauCeti.convexOn_moreauEnvelope (isRhoConvex_charIndicator hne hconv).isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed) one_pos

/-- The half squared distance `w ↦ (1 / 2) * infDist w R ^ 2` to a nonempty closed convex set `R`
in a Hilbert space `H` has `1`-Lipschitz gradient `w ↦ w - Metric.nearestPointProj R w`. -/
theorem hasLipschitzGrad_half_infDist_sq {R : Set H} (hne : R.Nonempty) (hclosed : IsClosed R)
    (hconv : Convex ℝ R) :
    TauCeti.HasLipschitzGrad 1 (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w R ^ 2)
      (fun w ↦ w - Metric.nearestPointProj R w) := by
  have hprop := (isRhoConvex_charIndicator hne hconv).isProper
  have hepi := VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv
  have hlsc := VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed
  have heq_f : (fun w ↦ (1 / 2 : ℝ) * Metric.infDist w R ^ 2) =
      TauCeti.moreauEnvelope (VariationalAnalysis.charIndicator R) 1 := by
    ext w; rw [moreauEnvelope_charIndicator_eq_div_infDist_sq hne hclosed hconv one_pos w]
    norm_num; ring
  have heq_g : (fun w ↦ w - Metric.nearestPointProj R w) =
      fun w ↦ ((1 : ℝ≥0) : ℝ)⁻¹ •
        (w - TauCeti.proximalMap (VariationalAnalysis.charIndicator R) 1 w) := by
    ext w; simp [proximalMap_charIndicator_eq_nearestPointProj hne hclosed hconv one_pos w]
  refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
  · rw [heq_f]
    have hg := (TauCeti.hasGradientAt_moreauEnvelope hprop hepi hlsc one_pos w).hasFDerivAt
    exact hg.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp [proximalMap_charIndicator_eq_nearestPointProj hne hclosed hconv one_pos w])
  · have hlip := TauCeti.lipschitzWith_smul_sub_proximalMap hprop hepi hlsc (τ := 1) one_pos
    have hd := hlip.dist_le_mul x y
    rw [heq_g]
    simpa only [inv_one, NNReal.coe_one, one_mul, one_smul, dist_eq_norm] using hd

/-- Convexity of the Moreau conjugate potential `w ↦ (1 / 2) * ‖w‖ ^ 2 - (1 / 2) * infDist w R ^ 2`
for a nonempty closed convex set `R` in a Hilbert space `H`. -/
theorem convexOn_half_norm_sq_sub_half_infDist_sq {R : Set H} (hne : R.Nonempty)
    (hclosed : IsClosed R) (hconv : Convex ℝ R) :
    ConvexOn ℝ Set.univ (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2) * Metric.infDist w R ^ 2) :=
  sub_half_norm_sq_convexOn_of_hasLipschitzGrad (hasLipschitzGrad_half_infDist_sq hne hclosed hconv)

/-- The Moreau conjugate potential `w ↦ (1 / 2) * ‖w‖ ^ 2 - (1 / 2) * infDist w R ^ 2` for a
nonempty closed convex set `R` in a Hilbert space `H` has `1`-Lipschitz gradient
`Metric.nearestPointProj R`. -/
theorem hasLipschitzGrad_half_norm_sq_sub_half_infDist_sq {R : Set H} (hne : R.Nonempty)
    (hclosed : IsClosed R) (hconv : Convex ℝ R) :
    TauCeti.HasLipschitzGrad 1
      (fun w ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2) * Metric.infDist w R ^ 2)
      (Metric.nearestPointProj R) := by
  have hdist := hasLipschitzGrad_half_infDist_sq hne hclosed hconv
  have hlip_prox := TauCeti.lipschitzWith_proximalMap
    (isRhoConvex_charIndicator hne hconv).isProper
    (VariationalAnalysis.convex_epigraph_charIndicator_iff.2 hconv)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.2 hclosed) (τ := 1) one_pos
  refine ⟨zero_le_one, fun w ↦ ?_, fun x y ↦ ?_⟩
  · have hquad : HasFDerivAt (fun u : H ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ w) w := by
      refine (((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_mul (1 / 2 : ℝ)).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, innerSL_apply_apply]
      ring
    exact (hquad.sub (hdist.hasFDerivAt w)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by
      simp only [sub_apply, innerSL_apply_apply, inner_sub_left]; ring)
  · have hd := hlip_prox.dist_le_mul x y
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm,
      proximalMap_charIndicator_eq_nearestPointProj hne hclosed hconv one_pos] using hd

/-- For a finite nonempty family of nonempty closed convex sets `R j` in a Hilbert space `H`,
`Metric.metricProjSet (⋃ j, R j) w` is nonempty at every `w : H`. -/
theorem nonempty_metricProjSet_iUnion_of_isClosed_convex {ι : Type*} [Finite ι] [Nonempty ι]
    {R : ι → Set H} (hR : ∀ j, (R j).Nonempty ∧ IsClosed (R j) ∧ Convex ℝ (R j)) (w : H) :
    (Metric.metricProjSet (⋃ j, R j) w).Nonempty := by
  have hp_mem : ∀ j, Metric.nearestPointProj (R j) w ∈ R j ∧
      ∀ q ∈ R j, dist w (Metric.nearestPointProj (R j) w) ≤ dist w q := fun j ↦ by
    have hunp : w ∈ Metric.unpSet (R j) := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (hR j).1 (hR j).2.1 (hR j).2.2]
      exact Set.mem_univ w
    exact Metric.mem_metricProjSet_iff.mp
      (Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp)
  obtain ⟨j₀, hj₀⟩ :=
    exists_eq_ciInf_of_finite (f := fun j ↦ dist w (Metric.nearestPointProj (R j) w))
  refine ⟨Metric.nearestPointProj (R j₀) w, Metric.mem_metricProjSet_iff.mpr
    ⟨Set.mem_iUnion.2 ⟨j₀, (hp_mem j₀).1⟩, fun q hq ↦ ?_⟩⟩
  obtain ⟨j, hjq⟩ := Set.mem_iUnion.1 hq
  calc dist w (Metric.nearestPointProj (R j₀) w)
      = ⨅ k, dist w (Metric.nearestPointProj (R k) w) := hj₀
    _ ≤ dist w (Metric.nearestPointProj (R j) w) :=
        ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) j
    _ ≤ dist w q := (hp_mem j).2 q hjq

end HilbertDist

/-- **Proximal resolvent of the half squared distance**: in any real inner product space `H`, if
`Metric.metricProjSet S z` is nonempty for all `z : H` and `0 < lam`, then the proximal resolvent
of `z ↦ (1 / 2) * infDist z S ^ 2` with step `lam` at `w` is the `(lam / (1 + lam))`-averaged
metric projection `((lam / (1 + lam)) • · + (1 / (1 + lam)) • w) '' Metric.metricProjSet S w`. -/
theorem moreauYosidaResolvent_half_infDist_sq_eq_image_metricProjSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H}
    (hproj : ∀ z, (Metric.metricProjSet S z).Nonempty) {lam : ℝ≥0} (hlam : 0 < lam) (w : H) :
    TauCeti.moreauYosidaResolvent
        (fun z ↦ (((1 / 2 : ℝ) * Metric.infDist z S ^ 2 : ℝ) : EReal)) lam w =
      (fun p ↦ ((lam : ℝ) / (1 + (lam : ℝ))) • p + (1 / (1 + (lam : ℝ))) • w) ''
        Metric.metricProjSet S w := by
  have hlam' : (0 : ℝ) < lam := NNReal.coe_pos.2 hlam
  have h1lam : (0 : ℝ) < 1 + (lam : ℝ) := by linarith
  have hsq_decomp : ∀ z p : H,
      (1 / 2 : ℝ) * dist z p ^ 2 + dist w z ^ 2 / (2 * (lam : ℝ)) =
        ((1 + (lam : ℝ)) / (2 * (lam : ℝ))) *
          ‖z - (((lam : ℝ) / (1 + (lam : ℝ))) • p + (1 / (1 + (lam : ℝ))) • w)‖ ^ 2 +
        dist w p ^ 2 / (2 * (1 + (lam : ℝ))) := fun z p ↦ by
    have hdiff : z - (((lam : ℝ) / (1 + (lam : ℝ))) • p + (1 / (1 + (lam : ℝ))) • w) =
        (1 + (lam : ℝ))⁻¹ • ((z - w) + (lam : ℝ) • (z - p)) := by
      have hne : (1 + (lam : ℝ)) ≠ 0 := h1lam.ne'
      calc z - (((lam : ℝ) / (1 + (lam : ℝ))) • p + (1 / (1 + (lam : ℝ))) • w)
          = (1 + (lam : ℝ))⁻¹ • ((1 + (lam : ℝ)) • z - ((lam : ℝ) • p + w)) := by
            rw [smul_sub, smul_add, inv_smul_smul₀ hne, div_eq_inv_mul, mul_smul, one_div]
        _ = (1 + (lam : ℝ))⁻¹ • ((z - w) + (lam : ℝ) • (z - p)) := by
            congr 1; rw [add_smul, one_smul, smul_sub]; abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, norm_sub_rev w z, hdiff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 h1lam.le), mul_pow, norm_add_sq_real, norm_smul,
      Real.norm_of_nonneg hlam'.le, mul_pow, real_inner_smul_right]
    have hw_sub_p : ‖w - p‖ ^ 2 = ‖z - p‖ ^ 2 + ‖z - w‖ ^ 2 - 2 * ⟪z - w, z - p⟫ := by
      rw [show w - p = (z - p) - (z - w) by abel, norm_sub_sq_real, real_inner_comm (z - p)]
      ring
    rw [hw_sub_p]; field_simp [hlam'.ne', h1lam.ne']; ring
  ext z
  rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hlam, ← EReal.coe_add,
    EReal.coe_le_coe_iff, Set.mem_image]
  constructor
  · intro hmin
    obtain ⟨s, hs⟩ := hproj z
    obtain ⟨s₀, hs₀⟩ := hproj w
    obtain ⟨hs_mem, _⟩ := Metric.mem_metricProjSet_iff.mp hs
    obtain ⟨hs₀_mem, hs₀_min⟩ := Metric.mem_metricProjSet_iff.mp hs₀
    have hzs_dist : Metric.infDist z S = dist z s :=
      (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hs).2.symm
    let z₀ : H := ((lam : ℝ) / (1 + (lam : ℝ))) • s₀ + (1 / (1 + (lam : ℝ))) • w
    have hz₀_le : (1 / 2 : ℝ) * Metric.infDist z₀ S ^ 2 + dist w z₀ ^ 2 / (2 * (lam : ℝ)) ≤
        dist w s₀ ^ 2 / (2 * (1 + (lam : ℝ))) := by
      have hinf_le : Metric.infDist z₀ S ≤ dist z₀ s₀ := Metric.infDist_le_dist_of_mem hs₀_mem
      have hsq_le : Metric.infDist z₀ S ^ 2 ≤ dist z₀ s₀ ^ 2 :=
        pow_le_pow_left₀ Metric.infDist_nonneg hinf_le 2
      have hd0 := hsq_decomp z₀ s₀
      have hnorm0 : z₀ - (((lam : ℝ) / (1 + (lam : ℝ))) • s₀ + (1 / (1 + (lam : ℝ))) • w) = 0 :=
        sub_self z₀
      rw [hnorm0, norm_zero] at hd0; nlinarith
    have hlow : dist w s₀ ^ 2 / (2 * (1 + (lam : ℝ))) ≤ dist w s ^ 2 / (2 * (1 + (lam : ℝ))) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hs₀_min s hs_mem) 2) (by positivity)
    have hdec_z := hsq_decomp z s
    have hmin_z₀ := hmin z₀
    rw [hzs_dist] at hmin_z₀
    have hc_pos : 0 < (1 + (lam : ℝ)) / (2 * (lam : ℝ)) := by positivity
    have hterm_nonneg : 0 ≤ ((1 + (lam : ℝ)) / (2 * (lam : ℝ))) *
        ‖z - (((lam : ℝ) / (1 + (lam : ℝ))) • s + (1 / (1 + (lam : ℝ))) • w)‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    have hterm_zero : ‖z - (((lam : ℝ) / (1 + (lam : ℝ))) • s + (1 / (1 + (lam : ℝ))) • w)‖ ^ 2 ≤
        0 := by nlinarith
    have hz_eq : z = ((lam : ℝ) / (1 + (lam : ℝ))) • s + (1 / (1 + (lam : ℝ))) • w :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (sq_eq_zero_iff.mp
        (le_antisymm hterm_zero (sq_nonneg _))).le)
    have hdist_sq_le : dist w s ^ 2 / (2 * (1 + (lam : ℝ))) ≤
        dist w s₀ ^ 2 / (2 * (1 + (lam : ℝ))) := by nlinarith
    have hdist_le : dist w s ≤ dist w s₀ := (sq_le_sq₀ dist_nonneg dist_nonneg).mp <|
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 * (1 + (lam : ℝ)))).mp hdist_sq_le
    exact ⟨s, Metric.mem_metricProjSet_iff.mpr ⟨hs_mem, fun q hq ↦ hdist_le.trans (hs₀_min q hq)⟩,
      hz_eq.symm⟩
  · rintro ⟨p, hp, rfl⟩ z'
    obtain ⟨hp_mem, hp_min⟩ := Metric.mem_metricProjSet_iff.mp hp
    obtain ⟨q, hq⟩ := hproj z'
    obtain ⟨hq_mem, _⟩ := Metric.mem_metricProjSet_iff.mp hq
    have hz'q : Metric.infDist z' S = dist z' q :=
      (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2.symm
    let zₚ : H := ((lam : ℝ) / (1 + (lam : ℝ))) • p + (1 / (1 + (lam : ℝ))) • w
    have hinf_le : Metric.infDist zₚ S ^ 2 ≤ dist zₚ p ^ 2 :=
      pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hp_mem) 2
    have hdec_p := hsq_decomp zₚ p
    rw [sub_self, norm_zero] at hdec_p
    have hdec_q := hsq_decomp z' q
    have hwp_le : dist w p ^ 2 / (2 * (1 + (lam : ℝ))) ≤
        dist w q ^ 2 / (2 * (1 + (lam : ℝ))) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (hp_min q hq_mem) 2) (by positivity)
    have hnonneg : 0 ≤ ((1 + (lam : ℝ)) / (2 * (lam : ℝ))) *
        ‖z' - (((lam : ℝ) / (1 + (lam : ℝ))) • q + (1 / (1 + (lam : ℝ))) • w)‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    rw [hz'q]; change (1 / 2 : ℝ) * Metric.infDist zₚ S ^ 2 + dist w zₚ ^ 2 / (2 * (lam : ℝ)) ≤ _
    nlinarith

end SquaredDistCalculus

section Witnesses

/-- Separation witness: `x ↦ ((-|x| : ℝ) : EReal)` on `ℝ` is `IsMinRhoConvex 0`. -/
theorem isMinRhoConvex_neg_abs :
    IsMinRhoConvex 0 (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) := by
  let gᵢ : Fin 2 → ℝ → EReal := fun j x ↦ if j.val = 0 then (x : EReal) else ((-x : ℝ) : EReal)
  rw [isMinRhoConvex_iff]
  refine ⟨2, by norm_num, gᵢ, fun j ↦ ?_, fun x ↦ ?_⟩
  · fin_cases j
    · refine ⟨isRhoConvex_zero_iff_convex_epigraph.2 ⟨TauCeti.isProper_coe _, ?_⟩,
        continuous_coe_real_ereal.lowerSemicontinuous⟩
      exact fun p hp q hq a b ha hb _ ↦ by
        simp only [gᵢ, ↓reduceIte, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add,
          Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith
    · refine ⟨isRhoConvex_zero_iff_convex_epigraph.2 ⟨TauCeti.isProper_coe _, ?_⟩,
        (continuous_coe_real_ereal.comp continuous_neg).lowerSemicontinuous⟩
      exact fun p hp q hq a b ha hb _ ↦ by
        simp only [gᵢ, Nat.one_ne_zero, ↓reduceIte, Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst,
          Prod.snd_add, Prod.smul_snd, smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢; nlinarith
  · have hmin : ⨅ j : Fin 2, gᵢ j x = min (x : EReal) ((-x : ℝ) : EReal) := by
      refine le_antisymm (le_min (iInf_le _ 0) (iInf_le _ 1)) (le_iInf fun j ↦ ?_)
      fin_cases j <;> simp [gᵢ]
    rw [hmin]
    rcases le_total x 0 with hx | hx
    · rw [abs_of_nonpos hx, neg_neg, min_eq_left (EReal.coe_le_coe_iff.2 (by linarith))]
    · rw [abs_of_nonneg hx, min_eq_right (EReal.coe_le_coe_iff.2 (by linarith))]

/-- Separation witness: `x ↦ ((-|x| : ℝ) : EReal)` on `ℝ` is not `ρ`-convex for any `ρ : ℝ`. -/
theorem not_isRhoConvex_neg_abs (ρ : ℝ) :
    ¬ IsRhoConvex ρ (fun x : ℝ ↦ ((-|x| : ℝ) : EReal)) := by
  intro hg
  set t : ℝ := (|ρ| + 1)⁻¹
  have ht : 0 < t := inv_pos.2 (by positivity)
  have hpt (s : ℝ) (hs : |s| = t) : (s, -t - (ρ / 2) * t ^ 2) ∈
      {p : ℝ × ℝ | ((-|p.1| : ℝ) : EReal) - (((ρ / 2) * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤
        (p.2 : EReal)} := by
    simp only [Set.mem_ofPred_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff, Real.norm_eq_abs,
      hs, le_refl]
  have hmid := hg.convex_epigraph_sub (hpt (-t) (by rw [abs_neg, abs_of_pos ht]))
    (hpt t (abs_of_pos ht)) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hmid
  rw [show (1 / 2 : ℝ) * -t + (1 / 2 : ℝ) * t = 0 by ring] at hmid
  simp only [abs_zero, neg_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_zero] at hmid
  have hpos_term : 0 < 1 + (ρ / 2) * t := by
    have h1 : (-(|ρ| + 1)) * t ≤ ρ * t :=
      mul_le_mul_of_nonneg_right (by linarith [neg_abs_le ρ]) ht.le
    have h2 : (|ρ| + 1) * t = 1 := mul_inv_cancel₀ (by positivity)
    linarith
  linarith [mul_pos ht hpos_term]

end Witnesses

end Optimization

end

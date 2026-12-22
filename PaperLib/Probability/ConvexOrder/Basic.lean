module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convex Stochastic Orders, Barycenters, and Peacocks

This module develops the foundational theory of convex stochastic orders and peacocks
(*Processus Croissant pour l'Ordre Convexe*) on real normed spaces and on `ℝ`:

1. Integrability of Lipschitz functions under finite Borel measures with integrable identity, and
   convexity, Lipschitz continuity, and integrability of finite suprema of continuous affine
   functionals.
2. The unrestricted convex stochastic order `ProbabilityTheory.IsConvexOrderLe` on a real normed
   space `E`, preservation of expectations of continuous linear functionals, Bochner barycenters,
   finite-dimensional transitivity, and the Lipschitz test-function characterization on `ℝ`.
3. Two-point barycentric balayage weights and atomic measures on `ℝ`, together with exact
   barycenter identity and Jensen dominance over a Dirac mass.
4. Probability measures with finite first moment (`ProbabilityTheory.HasFiniteFirstMoment`), the
   continuous-convex order (`ProbabilityTheory.ConvexOrder`), equivalence with
   `ProbabilityTheory.IsConvexOrderLe` in finite dimensions, Lipschitz reduction and preorder
   transitivity on second-countable Borel spaces, Jensen barycenter lower bounds, peacocks
   (`ProbabilityTheory.IsPeacock`), and non-vacuity / non-tautology witnesses.

## Main declarations

* `ProbabilityTheory.integrable_of_lipschitzWith_of_integrable_id`: every `K`-Lipschitz real-valued
  map on a normed group is integrable under a finite measure with integrable identity.
* `ProbabilityTheory.convexOn_finset_sup'_affine`,
  `ProbabilityTheory.lipschitzWith_finset_sup'_affine`,
  `ProbabilityTheory.integrable_finset_sup'_affine`: convexity, Lipschitz regularity, and
  integrability of finite suprema of continuous affine functionals.
* `ProbabilityTheory.IsConvexOrderLe`: unrestricted convex order between measures with integrable
  identities.
* `ProbabilityTheory.isConvexOrderLe_iff_forall_lipschitz`: characterization of
  `ProbabilityTheory.IsConvexOrderLe` for probability measures on `ℝ` via Lipschitz convex test
  functions.
* `ProbabilityTheory.baryWeightLeft`, `ProbabilityTheory.baryWeightRight`,
  `ProbabilityTheory.twoPointBalayage`, `ProbabilityTheory.barycentricBalayageMeasure`: two-point
  barycentric balayage weights, functional, and measure on `ℝ`.
* `ProbabilityTheory.HasFiniteFirstMoment`: probability measures with integrable identity.
* `ProbabilityTheory.ConvexOrder`: convex stochastic order tested against continuous convex
  integrable functions.
* `ProbabilityTheory.convexOrder_iff_forall_lipschitz`, `ProbabilityTheory.ConvexOrder.trans`:
  Lipschitz reduction and transitivity of `ProbabilityTheory.ConvexOrder` on second-countable Borel
  normed spaces.
* `ProbabilityTheory.IsPeacock`: families of probability measures with finite first moment
  increasing in `ProbabilityTheory.ConvexOrder`.

## References

* Joshua Habiger, Pratyaydipta Rudra, *Minimally Discrete and Minimally Randomized p-Values*,
  arXiv:2602.18656 (2026) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### Lipschitz integrability and finite suprema of continuous affine functionals -/

section LipschitzAffineHelpers

/-- Every `K`-Lipschitz function `f : E → ℝ` on a normed additive group `E` with open-set
measurability is integrable with respect to any finite measure `μ` under which the identity map is
integrable. -/
theorem integrable_of_lipschitzWith_of_integrable_id
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {K : ℝ≥0} {f : E → ℝ}
    (hμ : Integrable (id : E → E) μ) (hlip : LipschitzWith K f) : Integrable f μ := by
  refine ((integrable_const ‖f 0‖).add (hμ.norm.const_mul (K : ℝ))).mono'
    hlip.continuous.aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
  have hd : ‖f x - f 0‖ ≤ (K : ℝ) * ‖x‖ := by
    simpa only [dist_eq_norm, sub_zero] using hlip.dist_le_mul x 0
  calc ‖f x‖ = ‖f 0 + (f x - f 0)‖ := by rw [add_sub_cancel]
    _ ≤ ‖f 0‖ + ‖f x - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + (K : ℝ) * ‖x‖ := add_le_add_right hd _

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` on a real normed space `E` is convex on `Set.univ`. -/
theorem convexOn_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    ConvexOn ℝ Set.univ (fun x ↦ s.sup' hs fun i ↦ u i + L i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  refine (Finset.sup'_le_iff hs _).mpr fun i hi ↦ ?_
  have hlin : u i + L i (a • x + b • y) = a * (u i + L i x) + b * (u i + L i y) := by
    rw [(L i).map_add, (L i).map_smul, (L i).map_smul, smul_eq_mul, smul_eq_mul]
    calc u i + (a * L i x + b * L i y)
        = (a + b) * u i + (a * L i x + b * L i y) := by rw [hab, one_mul]
      _ = a * (u i + L i x) + b * (u i + L i y) := by ring
  rw [hlin, smul_eq_mul, smul_eq_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ u j + L j x) hi) ha)
    (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j ↦ u j + L j y) hi) hb)

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` on a real normed space `E` is Lipschitz with constant `s.sup' hs (‖L ·‖₊)`. -/
theorem lipschitzWith_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    LipschitzWith (s.sup' hs fun i ↦ ‖L i‖₊) (fun x ↦ s.sup' hs fun i ↦ u i + L i x) := by
  refine LipschitzWith.of_le_add_mul _ fun x y ↦ ?_
  refine (Finset.sup'_le_iff hs _).mpr fun i hi ↦ ?_
  have hsub : u i + L i x = (u i + L i y) + L i (x - y) := by
    rw [(L i).map_sub]
    ring
  have hnorm : L i (x - y) ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) * dist x y := by
    have hK : (‖L i‖₊ : ℝ) ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) := by
      exact_mod_cast Finset.le_sup' (fun j ↦ ‖L j‖₊) hi
    calc L i (x - y) ≤ ‖L i (x - y)‖ := Real.le_norm_self _
      _ ≤ ‖L i‖ * ‖x - y‖ := (L i).le_opNorm (x - y)
      _ = (‖L i‖₊ : ℝ) * dist x y := by rw [coe_nnNorm, dist_eq_norm]
      _ ≤ (s.sup' hs fun j ↦ ‖L j‖₊ : ℝ≥0) * dist x y :=
          mul_le_mul_of_nonneg_right hK dist_nonneg
  rw [hsub]
  exact add_le_add (Finset.le_sup' (fun j ↦ u j + L j y) hi) hnorm

/-- The pointwise supremum of a nonempty finite family of continuous affine functionals
`x ↦ u i + L i x` is integrable under any finite Borel-compatible measure `μ` with integrable
identity. -/
theorem integrable_finset_sup'_affine {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : Integrable (id : E → E) μ) (s : Finset ι) (hs : s.Nonempty) (u : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) :
    Integrable (fun x ↦ s.sup' hs fun i ↦ u i + L i x) μ :=
  integrable_of_lipschitzWith_of_integrable_id hμ (lipschitzWith_finset_sup'_affine s hs u L)

private lemma tendsto_finset_range_sup'_atTop {u : ℕ → ℝ} {b : ℝ}
    (hle : ∀ i, u i ≤ b) (hsup : (⨆ i, u i) = b) :
    Tendsto (fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u)
      atTop (𝓝 b) := by
  let S : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u
  have hmono : Monotone S := fun M N hMN ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  refine tendsto_atTop_isLUB hmono ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨N, rfl⟩
    exact (Finset.sup'_le_iff Finset.nonempty_range_add_one u).mpr fun i _ ↦ hle i
  · rw [← hsup]
    exact ciSup_le fun i ↦
      (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (hc (Set.mem_range_self i))

/-- Internal approximation engine: on a second-countable Borel real normed space, if expectation
dominance holds for all Lipschitz convex functions between two finite measures with integrable
identities, then it holds for every continuous convex integrable function via Bourbaki countable
affine minorants and Lebesgue dominated convergence. -/
private lemma integral_le_of_forall_lipschitz_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : Integrable (id : E → E) μ) (hν : Integrable (id : E → E) ν)
    (hlip_le : ∀ (K : ℝ≥0) (g : E → ℝ), ConvexOn ℝ Set.univ g → LipschitzWith K g →
      ∫ x, g x ∂μ ≤ ∫ y, g y ∂ν)
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  obtain ⟨L, U, hle, hsup⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
  let g : ℕ → E → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  have hg_conv : ∀ N, ConvexOn ℝ Set.univ (g N) := fun N ↦
    convexOn_finset_sup'_affine _ _ U L
  have hg_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (g N) :=
    fun N ↦ lipschitzWith_finset_sup'_affine _ _ U L
  have hg_le : ∀ N x, g N x ≤ f x := fun N x ↦ by
    refine (Finset.sup'_le_iff Finset.nonempty_range_add_one
      (fun i ↦ U i + L i x)).mpr fun i _ ↦ ?_
    have hix : L i x + U i ≤ f x := hle i x
    linarith
  have hg_bound : ∀ N x, ‖g N x‖ ≤ ‖g 0 x‖ + ‖f x‖ := fun N x ↦ by
    have h0 : g 0 x ≤ g N x :=
      Finset.sup'_mono _ (Finset.range_mono (Nat.le_add_left 1 N)) Finset.nonempty_range_add_one
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le (g 0 x), abs_nonneg (f x)],
      by linarith [le_abs_self (f x), abs_nonneg (g 0 x), hg_le N x]⟩
  have hg_tendsto : ∀ x, Tendsto (fun N ↦ g N x) atTop (𝓝 (f x)) := fun x ↦ by
    have hle_x : ∀ i, U i + L i x ≤ f x := fun i ↦ by
      have hix : L i x + U i ≤ f x := hle i x
      linarith
    have hsup_x : (⨆ i, U i + L i x) = f x := by
      have hx := congrFun hsup x
      simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using hx
    exact tendsto_finset_range_sup'_atTop hle_x hsup_x
  have h_tend {ξ : Measure E} [IsFiniteMeasure ξ] (hξ : Integrable (id : E → E) ξ)
      (hfξ : Integrable f ξ) : Tendsto (fun N ↦ ∫ x, g N x ∂ξ) atTop (𝓝 (∫ x, f x ∂ξ)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖g 0 x‖ + ‖f x‖)
      (fun N ↦ (hg_lip N).continuous.aestronglyMeasurable)
      ((integrable_finset_sup'_affine hξ _ _ U L).norm.add hfξ.norm)
      (fun N ↦ ae_of_all ξ (hg_bound N)) (ae_of_all ξ hg_tendsto)
  exact le_of_tendsto_of_tendsto (h_tend hμ hfμ) (h_tend hν hfν)
    (Eventually.of_forall fun N ↦ hlip_le _ (g N) (hg_conv N) (hg_lip N))

end LipschitzAffineHelpers

/-! ### Unrestricted convex stochastic order `IsConvexOrderLe` -/

section IsConvexOrderLe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- Two measures `μ` and `ν` on a real normed space `E` satisfy the **unrestricted convex order**
`IsConvexOrderLe μ ν` if the identity map is integrable under both `μ` and `ν`, and
`∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every convex function `f : E → ℝ` on `Set.univ` that is
integrable under both `μ` and `ν`. -/
def IsConvexOrderLe (μ ν : Measure E) : Prop :=
  Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
    ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

/-- Definitional unfolding of `ProbabilityTheory.IsConvexOrderLe`. -/
lemma isConvexOrderLe_def (μ ν : Measure E) :
    IsConvexOrderLe μ ν =
      (Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsConvexOrderLe` in terms of first-moment integrability
and domination of integrals of convex functions. -/
@[simp, grind =]
lemma isConvexOrderLe_iff {μ ν : Measure E} :
    IsConvexOrderLe μ ν ↔
      Integrable (id : E → E) μ ∧ Integrable (id : E → E) ν ∧
        ∀ ⦃f : E → ℝ⦄, ConvexOn ℝ Set.univ f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  rfl

/-- The left measure in `IsConvexOrderLe μ ν` has integrable identity map. -/
lemma IsConvexOrderLe.integrable_left {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    Integrable (id : E → E) μ :=
  h.1

/-- The right measure in `IsConvexOrderLe μ ν` has integrable identity map. -/
lemma IsConvexOrderLe.integrable_right {μ ν : Measure E} (h : IsConvexOrderLe μ ν) :
    Integrable (id : E → E) ν :=
  h.2.1

/-- Monotonicity of integrals of convex functions under `ProbabilityTheory.IsConvexOrderLe`. -/
lemma IsConvexOrderLe.integral_le {μ ν : Measure E} (h : IsConvexOrderLe μ ν) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν :=
  h.2.2 hf hfμ hfν

/-- Reflexivity of `ProbabilityTheory.IsConvexOrderLe` on any measure with integrable identity. -/
lemma IsConvexOrderLe.refl {μ : Measure E} (hμ : Integrable (id : E → E) μ) :
    IsConvexOrderLe μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ ↦ le_rfl⟩

/-- If `IsConvexOrderLe μ ν` holds on a real normed space `E`, then every continuous linear
functional `L : E →L[ℝ] ℝ` has equal integral under `μ` and `ν`. -/
theorem IsConvexOrderLe.integral_continuousLinearMap_eq {μ ν : Measure E}
    (h : IsConvexOrderLe μ ν) (L : E →L[ℝ] ℝ) :
    ∫ x, L x ∂μ = ∫ y, L y ∂ν := by
  have hLμ : Integrable L μ := L.integrable_comp h.integrable_left
  have hLν : Integrable L ν := L.integrable_comp h.integrable_right
  have hle₁ : ∫ x, L x ∂μ ≤ ∫ y, L y ∂ν :=
    h.integral_le (L.toLinearMap.convexOn convex_univ) hLμ hLν
  have hle₂ : ∫ x, (-L) x ∂μ ≤ ∫ y, (-L) y ∂ν :=
    h.integral_le ((-L).toLinearMap.convexOn convex_univ) hLμ.neg hLν.neg
  simp only [neg_apply, integral_neg, neg_le_neg_iff] at hle₂
  exact le_antisymm hle₁ hle₂

/-- On a real Banach space `E`, `IsConvexOrderLe μ ν` implies equality of Bochner integrals
`∫ x, x ∂μ = ∫ y, y ∂ν`. -/
theorem IsConvexOrderLe.integral_id_eq [CompleteSpace E] {μ ν : Measure E}
    (h : IsConvexOrderLe μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  have h1 : ∫ x, L x ∂μ = L (∫ x, x ∂μ) := L.integral_comp_comm h.integrable_left
  have h2 : ∫ y, L y ∂ν = L (∫ y, y ∂ν) := L.integral_comp_comm h.integrable_right
  rw [← h1, ← h2]
  exact h.integral_continuousLinearMap_eq L

/-- Transitivity of `ProbabilityTheory.IsConvexOrderLe` for finite Borel measures on a
finite-dimensional real normed space `E`. -/
theorem IsConvexOrderLe.trans [FiniteDimensional ℝ E] [BorelSpace E] {μ ν η : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h₁ : IsConvexOrderLe μ ν) (h₂ : IsConvexOrderLe ν η) :
    IsConvexOrderLe μ η := by
  refine ⟨h₁.integrable_left, h₂.integrable_right, fun f hf hfμ hfη ↦ ?_⟩
  refine integral_le_of_forall_lipschitz_of_convexOn h₁.integrable_left h₂.integrable_right
    (fun K g hg hlip ↦ ?_) hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hfμ hfη
  exact (h₁.integral_le hg
    (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_left hlip)
    (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_right hlip)).trans
    (h₂.integral_le hg
      (integrable_of_lipschitzWith_of_integrable_id h₁.integrable_right hlip)
      (integrable_of_lipschitzWith_of_integrable_id h₂.integrable_right hlip))

end IsConvexOrderLe

section IsConvexOrderLeReal

/-- For probability measures `μ` and `ν` on `ℝ`, `IsConvexOrderLe μ ν` holds if and only if both
measures have integrable identity and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for every globally
Lipschitz convex function `f : ℝ → ℝ`. -/
theorem isConvexOrderLe_iff_forall_lipschitz {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsConvexOrderLe μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧
        ∀ (K : ℝ≥0) (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → LipschitzWith K f →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, fun K f hf hlip ↦
    h.integral_le hf (integrable_of_lipschitzWith_of_integrable_id h.integrable_left hlip)
      (integrable_of_lipschitzWith_of_integrable_id h.integrable_right hlip)⟩, ?_⟩
  rintro ⟨hμ, hν, hlip_le⟩
  refine ⟨hμ, hν, fun f hf hfμ hfν ↦ ?_⟩
  exact integral_le_of_forall_lipschitz_of_convexOn hμ hν hlip_le hf
    (continuousOn_univ.mp (hf.continuousOn isOpen_univ)) hfμ hfν

end IsConvexOrderLeReal

/-! ### Two-point barycentric balayage on `ℝ` -/

section BarycentricBalayage

/-- Left barycentric weight `(b - x) / (b - a)` of a point `x` in the interval `[a, b]`. -/
noncomputable def baryWeightLeft (a x b : ℝ) : ℝ := (b - x) / (b - a)

/-- Definitional unfolding of `ProbabilityTheory.baryWeightLeft`. -/
lemma baryWeightLeft_def (a x : ℝ) : baryWeightLeft a x = fun b ↦ (b - x) / (b - a) := by rfl

/-- Evaluation formula for `ProbabilityTheory.baryWeightLeft`. -/
@[simp, grind =]
lemma baryWeightLeft_apply (a x b : ℝ) : baryWeightLeft a x b = (b - x) / (b - a) := by rfl

/-- Right barycentric weight `(x - a) / (b - a)` of a point `x` in the interval `[a, b]`. -/
noncomputable def baryWeightRight (a x b : ℝ) : ℝ := (x - a) / (b - a)

/-- Definitional unfolding of `ProbabilityTheory.baryWeightRight`. -/
lemma baryWeightRight_def (a x : ℝ) : baryWeightRight a x = fun b ↦ (x - a) / (b - a) := by rfl

/-- Evaluation formula for `ProbabilityTheory.baryWeightRight`. -/
@[simp, grind =]
lemma baryWeightRight_apply (a x b : ℝ) : baryWeightRight a x b = (x - a) / (b - a) := by rfl

/-- Two-point barycentric balayage `((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b` of a
real-valued function `f` across `[a, b]`. -/
noncomputable def twoPointBalayage (f : ℝ → ℝ) (a x b : ℝ) : ℝ :=
  baryWeightLeft a x b * f a + baryWeightRight a x b * f b

/-- Definitional unfolding of `ProbabilityTheory.twoPointBalayage`. -/
lemma twoPointBalayage_def (f : ℝ → ℝ) (a x : ℝ) :
    twoPointBalayage f a x = fun b ↦ baryWeightLeft a x b * f a + baryWeightRight a x b * f b := by
  rfl

/-- Evaluation formula for `ProbabilityTheory.twoPointBalayage`. -/
@[simp, grind =]
lemma twoPointBalayage_apply (f : ℝ → ℝ) (a x b : ℝ) :
    twoPointBalayage f a x b = baryWeightLeft a x b * f a + baryWeightRight a x b * f b := by rfl

/-- Two-point barycentric balayage measure on `{a, b} ⊆ ℝ` with weights `baryWeightLeft a x b` at
`a` and `baryWeightRight a x b` at `b`. -/
noncomputable def barycentricBalayageMeasure (a x b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (baryWeightLeft a x b) • Measure.dirac a +
    ENNReal.ofReal (baryWeightRight a x b) • Measure.dirac b

/-- Definitional unfolding of `ProbabilityTheory.barycentricBalayageMeasure`. -/
lemma barycentricBalayageMeasure_def (a x b : ℝ) :
    barycentricBalayageMeasure a x b =
      ENNReal.ofReal (baryWeightLeft a x b) • Measure.dirac a +
        ENNReal.ofReal (baryWeightRight a x b) • Measure.dirac b := by
  rfl

/-- Measure of a measurable set `s ⊆ ℝ` under `ProbabilityTheory.barycentricBalayageMeasure`. -/
@[simp, grind =]
lemma barycentricBalayageMeasure_apply (a x b : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    barycentricBalayageMeasure a x b s =
      ENNReal.ofReal (baryWeightLeft a x b) * s.indicator 1 a +
        ENNReal.ofReal (baryWeightRight a x b) * s.indicator 1 b := by
  simp [barycentricBalayageMeasure, Measure.dirac_apply' _ hs]

/-- For `a < b` and `x ≤ b`, the left barycentric weight `baryWeightLeft a x b` is nonnegative. -/
lemma baryWeightLeft_nonneg {a x b : ℝ} (hab : a < b) (hxb : x ≤ b) :
    0 ≤ baryWeightLeft a x b :=
  div_nonneg (sub_nonneg.mpr hxb) (sub_pos.mpr hab).le

/-- For `a < b` and `a ≤ x`, the right barycentric weight `baryWeightRight a x b` is nonnegative. -/
lemma baryWeightRight_nonneg {a x b : ℝ} (hab : a < b) (hax : a ≤ x) :
    0 ≤ baryWeightRight a x b :=
  div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab).le

/-- For `a < b`, the barycentric weights `baryWeightLeft a x b` and `baryWeightRight a x b` sum to
`1`. -/
theorem baryWeightLeft_add_baryWeightRight {a x b : ℝ} (hab : a < b) :
    baryWeightLeft a x b + baryWeightRight a x b = 1 := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [baryWeightLeft_apply, baryWeightRight_apply, ← add_div, sub_add_sub_cancel, div_self hne]

/-- For `a < b`, the barycentric combination `baryWeightLeft a x b * a + baryWeightRight a x b * b`
equals `x`. -/
theorem baryWeightLeft_mul_add_baryWeightRight_mul {a x b : ℝ} (hab : a < b) :
    baryWeightLeft a x b * a + baryWeightRight a x b * b = x := by
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  rw [baryWeightLeft_apply, baryWeightRight_apply, div_mul_eq_mul_div, div_mul_eq_mul_div,
    ← add_div]
  calc ((b - x) * a + (x - a) * b) / (b - a)
      = x * (b - a) / (b - a) := congrArg (· / (b - a)) (by ring)
    _ = x := mul_div_cancel_right₀ x hne

/-- For `a < b` and `x ∈ [a, b]`, `barycentricBalayageMeasure a x b` is a probability measure on
`ℝ`. -/
theorem isProbabilityMeasure_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) : IsProbabilityMeasure (barycentricBalayageMeasure a x b) := by
  refine ⟨?_⟩
  rw [barycentricBalayageMeasure_apply a x b MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (baryWeightLeft_nonneg hab hxb) (baryWeightRight_nonneg hab hax),
    baryWeightLeft_add_baryWeightRight hab, ENNReal.ofReal_one]

/-- Every function `f : ℝ → F` into a normed additive group is integrable under
`barycentricBalayageMeasure a x b`. -/
lemma integrable_barycentricBalayageMeasure {F : Type*} [NormedAddCommGroup F] (a x b : ℝ)
    (f : ℝ → F) : Integrable f (barycentricBalayageMeasure a x b) := by
  rw [barycentricBalayageMeasure_def]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

/-- For `a < b` and `x ∈ [a, b]`, the integral of any `f : ℝ → ℝ` against
`barycentricBalayageMeasure a x b` equals the weighted two-point combination
`baryWeightLeft a x b * f a + baryWeightRight a x b * f b`. -/
theorem integral_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b)
    (f : ℝ → ℝ) :
    ∫ y, f y ∂(barycentricBalayageMeasure a x b) =
      baryWeightLeft a x b * f a + baryWeightRight a x b * f b := by
  have ha : Integrable f (ENNReal.ofReal (baryWeightLeft a x b) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hb : Integrable f (ENNReal.ofReal (baryWeightRight a x b) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [barycentricBalayageMeasure_def, integral_add_measure ha hb,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (baryWeightLeft_nonneg hab hxb),
    ENNReal.toReal_ofReal (baryWeightRight_nonneg hab hax)]

/-- For `a < b` and `x ∈ [a, b]`, the barycenter of `barycentricBalayageMeasure a x b` is `x`. -/
theorem integral_id_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) :
    ∫ y, y ∂(barycentricBalayageMeasure a x b) = x := by
  rw [integral_barycentricBalayageMeasure hab hax hxb (fun y ↦ y)]
  exact baryWeightLeft_mul_add_baryWeightRight_mul hab

/-- When `a < x` and `x < b`, `barycentricBalayageMeasure a x b` assigns mass `0` to `{x}`. -/
lemma barycentricBalayageMeasure_singleton_eq_zero_of_lt {a x b : ℝ} (hax : a < x) (hxb : x < b) :
    barycentricBalayageMeasure a x b {x} = 0 := by
  rw [barycentricBalayageMeasure_apply a x b (measurableSet_singleton x)]
  simp [Set.mem_singleton_iff, hax.ne, hxb.ne']

/-- The symmetric two-point balayage `barycentricBalayageMeasure (-1) 0 1` assigns mass `0` to
`{0}`. -/
lemma barycentricBalayageMeasure_zero_singleton :
    barycentricBalayageMeasure (-1) 0 1 {0} = 0 :=
  barycentricBalayageMeasure_singleton_eq_zero_of_lt (by norm_num) (by norm_num)

/-- For `a < b` and `x ∈ [a, b]`, the Dirac mass `Measure.dirac x` precedes
`barycentricBalayageMeasure a x b` in `ProbabilityTheory.IsConvexOrderLe`. -/
theorem isConvexOrderLe_dirac_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) :
    IsConvexOrderLe (Measure.dirac x) (barycentricBalayageMeasure a x b) := by
  refine ⟨integrable_dirac (by simp), integrable_barycentricBalayageMeasure a x b id,
    fun f hf _ _ ↦ ?_⟩
  rw [integral_dirac, integral_barycentricBalayageMeasure hab hax hxb f]
  have hjensen := hf.2 (Set.mem_univ a) (Set.mem_univ b)
    (baryWeightLeft_nonneg hab hxb) (baryWeightRight_nonneg hab hax)
    (baryWeightLeft_add_baryWeightRight hab)
  simp only [smul_eq_mul] at hjensen
  rwa [baryWeightLeft_mul_add_baryWeightRight_mul hab] at hjensen

end BarycentricBalayage

/-! ### Finite first moments, continuous-convex order `ConvexOrder`, and peacocks -/

section PeacockConvexOrder

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A measure `μ` on a normed additive group `E` has a **finite first moment** if it is a
probability measure and the identity map `x ↦ x` is `μ`-integrable. -/
def HasFiniteFirstMoment (μ : Measure E) : Prop :=
  IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ

/-- Definitional unfolding of `ProbabilityTheory.HasFiniteFirstMoment`. -/
lemma hasFiniteFirstMoment_def (μ : Measure E) :
    HasFiniteFirstMoment μ = (IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ) := by
  rfl

/-- Characterization of `ProbabilityTheory.HasFiniteFirstMoment` as a probability measure with
integrable identity map. -/
@[simp, grind =]
lemma hasFiniteFirstMoment_iff {μ : Measure E} :
    HasFiniteFirstMoment μ ↔ IsProbabilityMeasure μ ∧ Integrable (id : E → E) μ := by
  rfl

/-- A measure satisfying `ProbabilityTheory.HasFiniteFirstMoment` is a probability measure. -/
lemma HasFiniteFirstMoment.isProbabilityMeasure {μ : Measure E} (hμ : HasFiniteFirstMoment μ) :
    IsProbabilityMeasure μ :=
  hμ.1

/-- A measure satisfying `ProbabilityTheory.HasFiniteFirstMoment` has integrable identity map. -/
lemma HasFiniteFirstMoment.integrable_id {μ : Measure E} (hμ : HasFiniteFirstMoment μ) :
    Integrable (id : E → E) μ :=
  hμ.2

/-- Every Dirac measure `Measure.dirac x` on a normed additive group with open-set measurability
has a finite first moment. -/
lemma hasFiniteFirstMoment_dirac [OpensMeasurableSpace E] (x : E) :
    HasFiniteFirstMoment (Measure.dirac x) :=
  ⟨Measure.dirac.isProbabilityMeasure, integrable_dirac (by simp)⟩

/-- For `a < b` and `x ∈ [a, b]`, `barycentricBalayageMeasure a x b` has a finite first moment. -/
lemma hasFiniteFirstMoment_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) : HasFiniteFirstMoment (barycentricBalayageMeasure a x b) :=
  ⟨isProbabilityMeasure_barycentricBalayageMeasure hab hax hxb,
    integrable_barycentricBalayageMeasure a x b id⟩

variable [NormedSpace ℝ E]

/-- Two measures `μ` and `ν` on a real normed space `E` stand in **convex order**
(`ConvexOrder μ ν`) if both have finite first moments and `∫ x, f x ∂μ ≤ ∫ y, f y ∂ν` holds for
every continuous convex function `f : E → ℝ` integrable under both `μ` and `ν`. -/
def ConvexOrder (μ ν : Measure E) : Prop :=
  HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
    ∀ f : E → ℝ, ConvexOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
      ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν

/-- Definitional unfolding of `ProbabilityTheory.ConvexOrder`. -/
lemma convexOrder_def (μ ν : Measure E) :
    ConvexOrder μ ν =
      (HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : E → ℝ, ConvexOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν) := by
  rfl

/-- Characterization of `ProbabilityTheory.ConvexOrder` in terms of finite first moments and
domination of integrals of continuous convex functions. -/
@[simp, grind =]
lemma convexOrder_iff {μ ν : Measure E} :
    ConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ f : E → ℝ, ConvexOn ℝ Set.univ f → Continuous f → Integrable f μ → Integrable f ν →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  rfl

/-- The left measure in `ConvexOrder μ ν` has a finite first moment. -/
lemma ConvexOrder.hasFiniteFirstMoment_left {μ ν : Measure E} (h : ConvexOrder μ ν) :
    HasFiniteFirstMoment μ :=
  h.1

/-- The right measure in `ConvexOrder μ ν` has a finite first moment. -/
lemma ConvexOrder.hasFiniteFirstMoment_right {μ ν : Measure E} (h : ConvexOrder μ ν) :
    HasFiniteFirstMoment ν :=
  h.2.1

/-- Monotonicity of integrals of continuous convex functions under `ProbabilityTheory.ConvexOrder`.
-/
lemma ConvexOrder.integral_le {μ ν : Measure E} (h : ConvexOrder μ ν) {f : E → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hfμ : Integrable f μ) (hfν : Integrable f ν) :
    ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν :=
  h.2.2 f hf hfc hfμ hfν

/-- Any pair of probability measures ordered by `ProbabilityTheory.IsConvexOrderLe` on a real
normed space satisfies `ProbabilityTheory.ConvexOrder`. -/
theorem IsConvexOrderLe.convexOrder {μ ν : Measure E}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : IsConvexOrderLe μ ν) :
    ConvexOrder μ ν :=
  ⟨⟨inferInstance, h.integrable_left⟩, ⟨inferInstance, h.integrable_right⟩,
    fun _ hf _ hfμ hfν ↦ h.integral_le hf hfμ hfν⟩

/-- On a finite-dimensional real normed space `E`, `ProbabilityTheory.ConvexOrder` implies
`ProbabilityTheory.IsConvexOrderLe` since every convex function on `E` is continuous. -/
theorem ConvexOrder.isConvexOrderLe [FiniteDimensional ℝ E] {μ ν : Measure E}
    (h : ConvexOrder μ ν) : IsConvexOrderLe μ ν :=
  ⟨h.hasFiniteFirstMoment_left.integrable_id, h.hasFiniteFirstMoment_right.integrable_id,
    fun _ hf hfμ hfν ↦ h.integral_le hf (continuousOn_univ.mp (hf.continuousOn isOpen_univ))
      hfμ hfν⟩

/-- On a finite-dimensional real normed space `E`, `ConvexOrder μ ν` holds if and only if `μ` and
`ν` are probability measures satisfying `IsConvexOrderLe μ ν`. -/
theorem convexOrder_iff_isConvexOrderLe [FiniteDimensional ℝ E] {μ ν : Measure E} :
    ConvexOrder μ ν ↔ IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧ IsConvexOrderLe μ ν :=
  ⟨fun h ↦ ⟨h.hasFiniteFirstMoment_left.isProbabilityMeasure,
      h.hasFiniteFirstMoment_right.isProbabilityMeasure, h.isConvexOrderLe⟩,
    fun ⟨hμ, hν, h⟩ ↦ @IsConvexOrderLe.convexOrder _ _ _ _ _ _ hμ hν h⟩

/-- On a second-countable Borel real normed space `E`, `ConvexOrder μ ν` is equivalent to finite
first moments together with expectation dominance over all Lipschitz convex functions `E → ℝ`. -/
theorem convexOrder_iff_forall_lipschitz [SecondCountableTopology E] [BorelSpace E]
    {μ ν : Measure E} :
    ConvexOrder μ ν ↔
      HasFiniteFirstMoment μ ∧ HasFiniteFirstMoment ν ∧
        ∀ (K : ℝ≥0) (f : E → ℝ), ConvexOn ℝ Set.univ f → LipschitzWith K f →
          ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.hasFiniteFirstMoment_left, h.hasFiniteFirstMoment_right,
    fun K f hf hlip ↦ ?_⟩, ?_⟩
  · have : IsProbabilityMeasure μ := h.hasFiniteFirstMoment_left.isProbabilityMeasure
    have : IsProbabilityMeasure ν := h.hasFiniteFirstMoment_right.isProbabilityMeasure
    exact h.integral_le hf hlip.continuous
      (integrable_of_lipschitzWith_of_integrable_id h.hasFiniteFirstMoment_left.integrable_id hlip)
      (integrable_of_lipschitzWith_of_integrable_id h.hasFiniteFirstMoment_right.integrable_id hlip)
  · rintro ⟨hμ, hν, hlip_le⟩
    have : IsProbabilityMeasure μ := hμ.isProbabilityMeasure
    have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
    exact ⟨hμ, hν, fun f hf hfc hfμ hfν ↦
      integral_le_of_forall_lipschitz_of_convexOn hμ.integrable_id hν.integrable_id hlip_le
        hf hfc hfμ hfν⟩

/-- Reflexivity of `ProbabilityTheory.ConvexOrder` on measures with finite first moment. -/
lemma ConvexOrder.refl {μ : Measure E} (hμ : HasFiniteFirstMoment μ) : ConvexOrder μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-- Preorder transitivity of `ProbabilityTheory.ConvexOrder` on a second-countable Borel real
normed space `E`. -/
theorem ConvexOrder.trans [SecondCountableTopology E] [BorelSpace E] {μ ν η : Measure E}
    (h₁ : ConvexOrder μ ν) (h₂ : ConvexOrder ν η) :
    ConvexOrder μ η := by
  rw [convexOrder_iff_forall_lipschitz] at h₁ h₂ ⊢
  exact ⟨h₁.1, h₂.2.1, fun K f hf hlip ↦ (h₁.2.2 K f hf hlip).trans (h₂.2.2 K f hf hlip)⟩

/-- If `ConvexOrder μ ν` holds on a real normed space `E`, then every continuous linear functional
`L : E →L[ℝ] ℝ` has the same expectation under `μ` and `ν`. -/
theorem ConvexOrder.integral_continuousLinearMap_eq {μ ν : Measure E}
    (h : ConvexOrder μ ν) (L : E →L[ℝ] ℝ) :
    ∫ x, L x ∂μ = ∫ y, L y ∂ν := by
  have hLμ : Integrable L μ := L.integrable_comp h.hasFiniteFirstMoment_left.integrable_id
  have hLν : Integrable L ν := L.integrable_comp h.hasFiniteFirstMoment_right.integrable_id
  have hle₁ : ∫ x, L x ∂μ ≤ ∫ y, L y ∂ν :=
    h.integral_le (L.toLinearMap.convexOn convex_univ) L.continuous hLμ hLν
  have hle₂ : ∫ x, (-L) x ∂μ ≤ ∫ y, (-L) y ∂ν :=
    h.integral_le ((-L).toLinearMap.convexOn convex_univ) (-L).continuous hLμ.neg hLν.neg
  simp only [neg_apply, integral_neg, neg_le_neg_iff] at hle₂
  exact le_antisymm hle₁ hle₂

/-- On a real Banach space `E`, `ConvexOrder μ ν` implies equality of Bochner barycenters
`∫ x, x ∂μ = ∫ y, y ∂ν`. -/
theorem ConvexOrder.integral_id_eq [CompleteSpace E] {μ ν : Measure E} (h : ConvexOrder μ ν) :
    ∫ x, x ∂μ = ∫ y, y ∂ν := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
  have h1 : ∫ x, L x ∂μ = L (∫ x, x ∂μ) :=
    L.integral_comp_comm h.hasFiniteFirstMoment_left.integrable_id
  have h2 : ∫ y, L y ∂ν = L (∫ y, y ∂ν) :=
    L.integral_comp_comm h.hasFiniteFirstMoment_right.integrable_id
  rw [← h1, ← h2]
  exact h.integral_continuousLinearMap_eq L

/-- By Jensen's inequality, any measure `ν` with finite first moment on a complete Borel real
normed space `E` dominates the Dirac mass at its Bochner barycenter `m = ∫ y, y ∂ν` in
`ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_dirac_of_integral_id_eq [CompleteSpace E] [BorelSpace E]
    {ν : Measure E} (hν : HasFiniteFirstMoment ν) {m : E} (hm : ∫ y, y ∂ν = m) :
    ConvexOrder (Measure.dirac m) ν := by
  have : IsProbabilityMeasure ν := hν.isProbabilityMeasure
  refine ⟨hasFiniteFirstMoment_dirac m, hν, fun f hf hfc _ hfν ↦ ?_⟩
  rw [integral_dirac, ← hm]
  exact hf.map_integral_le hfc.continuousOn isClosed_univ (ae_of_all ν fun _ ↦ mem_univ _)
    hν.integrable_id hfν

/-- For `a < b` and `x ∈ [a, b]`, `Measure.dirac x` precedes `barycentricBalayageMeasure a x b` in
`ProbabilityTheory.ConvexOrder`. -/
theorem convexOrder_dirac_barycentricBalayageMeasure {a x b : ℝ} (hab : a < b) (hax : a ≤ x)
    (hxb : x ≤ b) :
    ConvexOrder (Measure.dirac x) (barycentricBalayageMeasure a x b) := by
  have : IsProbabilityMeasure (barycentricBalayageMeasure a x b) :=
    isProbabilityMeasure_barycentricBalayageMeasure hab hax hxb
  exact (isConvexOrderLe_dirac_barycentricBalayageMeasure hab hax hxb).convexOrder

/-- A family of measures `μ : T → Measure E` indexed by a preordered time type `T` is a **peacock**
(*Processus Croissant pour l'Ordre Convexe*) if every `μ t` has a finite first moment and
`ConvexOrder (μ s) (μ t)` holds whenever `s ≤ t`. -/
def IsPeacock {T : Type*} [Preorder T] (μ : T → Measure E) : Prop :=
  (∀ t, HasFiniteFirstMoment (μ t)) ∧ ∀ ⦃s t : T⦄, s ≤ t → ConvexOrder (μ s) (μ t)

/-- Definitional unfolding of `ProbabilityTheory.IsPeacock`. -/
lemma isPeacock_def {T : Type*} [Preorder T] (μ : T → Measure E) :
    IsPeacock μ =
      ((∀ t, HasFiniteFirstMoment (μ t)) ∧ ∀ ⦃s t : T⦄, s ≤ t → ConvexOrder (μ s) (μ t)) := by
  rfl

/-- Characterization of `ProbabilityTheory.IsPeacock` as a family of finite-first-moment measures
monotone in convex order. -/
@[simp, grind =]
lemma isPeacock_iff {T : Type*} [Preorder T] {μ : T → Measure E} :
    IsPeacock μ ↔
      (∀ t, HasFiniteFirstMoment (μ t)) ∧ ∀ ⦃s t : T⦄, s ≤ t → ConvexOrder (μ s) (μ t) := by
  rfl

/-- Every marginal `μ t` of a peacock has a finite first moment. -/
lemma IsPeacock.hasFiniteFirstMoment {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) (t : T) : HasFiniteFirstMoment (μ t) :=
  hμ.1 t

/-- Marginals of a peacock are ordered by `ProbabilityTheory.ConvexOrder` along `s ≤ t`. -/
lemma IsPeacock.convexOrder {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) {s t : T} (hst : s ≤ t) : ConvexOrder (μ s) (μ t) :=
  hμ.2 hst

/-- Along a peacock `μ : T → Measure E`, the expectation `t ↦ ∫ x, f x ∂(μ t)` of any continuous
convex function `f : E → ℝ` integrable under all `μ t` is monotone. -/
theorem IsPeacock.monotone_integral_of_convexOn {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) (hfc : Continuous f)
    (hf_int : ∀ t, Integrable f (μ t)) : Monotone (fun t ↦ ∫ x, f x ∂(μ t)) :=
  fun _ _ hst ↦ (hμ.convexOrder hst).integral_le hf hfc (hf_int _) (hf_int _)

/-- Every peacock on a real Banach space `E` has constant Bochner barycenter across comparable
indices `s ≤ t`. -/
theorem IsPeacock.integral_id_eq [CompleteSpace E] {T : Type*} [Preorder T] {μ : T → Measure E}
    (hμ : IsPeacock μ) {s t : T} (hst : s ≤ t) : ∫ x, x ∂(μ s) = ∫ y, y ∂(μ t) :=
  (hμ.convexOrder hst).integral_id_eq

/-- Precomposing a peacock with a monotone map between preorders yields a peacock. -/
lemma IsPeacock.comp_monotone {T S : Type*} [Preorder T] [Preorder S] {μ : T → Measure E}
    (hμ : IsPeacock μ) {φ : S → T} (hφ : Monotone φ) : IsPeacock (μ ∘ φ) :=
  ⟨fun s ↦ hμ.hasFiniteFirstMoment (φ s), fun _ _ hst ↦ hμ.convexOrder (hφ hst)⟩

/-- Any constant family of measures with finite first moment indexed by a preorder `T` is a
peacock. -/
lemma isPeacock_const (T : Type*) [Preorder T] {ν : Measure E} (hν : HasFiniteFirstMoment ν) :
    IsPeacock (fun _ : T ↦ ν) :=
  ⟨fun _ ↦ hν, fun _ _ _ ↦ ConvexOrder.refl hν⟩

/-! ### Non-vacuity and non-tautology witnesses -/

/-- Lebesgue measure `volume` on `ℝ` does not satisfy `ProbabilityTheory.HasFiniteFirstMoment`. -/
theorem not_hasFiniteFirstMoment_volume : ¬ HasFiniteFirstMoment (volume : Measure ℝ) := by
  intro h
  have h1 : (volume : Measure ℝ) Set.univ = 1 := h.isProbabilityMeasure.measure_univ
  simp at h1

/-- Distinct Dirac masses on `ℝ` are never comparable in `ProbabilityTheory.ConvexOrder`. -/
lemma not_convexOrder_dirac_of_ne {a b : ℝ} (hab : a ≠ b) :
    ¬ ConvexOrder (Measure.dirac a) (Measure.dirac b) := by
  intro h
  have heq : ∫ x, x ∂(Measure.dirac a) = ∫ y, y ∂(Measure.dirac b) := h.integral_id_eq
  simp only [integral_dirac] at heq
  exact hab heq

private lemma dirac_zero_ne_barycentricBalayageMeasure :
    Measure.dirac (0 : ℝ) ≠ barycentricBalayageMeasure (-1) 0 1 := by
  intro heq
  have hval := congrArg (fun m : Measure ℝ ↦ m ({0} : Set ℝ)) heq
  rw [Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)),
    Set.indicator_of_mem (Set.mem_singleton (0 : ℝ)),
    Pi.one_apply, barycentricBalayageMeasure_zero_singleton] at hval
  exact one_ne_zero hval

/-- Strict non-vacuity witness for `ProbabilityTheory.ConvexOrder`: `Measure.dirac 0` is strictly
preceded by `barycentricBalayageMeasure (-1) 0 1` on `ℝ`. -/
theorem exists_ne_convexOrder : ∃ μ ν : Measure ℝ, μ ≠ ν ∧ ConvexOrder μ ν :=
  ⟨Measure.dirac 0, barycentricBalayageMeasure (-1) 0 1,
    dirac_zero_ne_barycentricBalayageMeasure,
    convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `ProbabilityTheory.ConvexOrder`: `Measure.dirac 0` and
`Measure.dirac 1` on `ℝ` are not in convex order. -/
theorem exists_not_convexOrder : ∃ μ ν : Measure ℝ, ¬ ConvexOrder μ ν :=
  ⟨Measure.dirac 0, Measure.dirac 1, not_convexOrder_dirac_of_ne zero_ne_one⟩

/-- Non-constant positive witness for `ProbabilityTheory.IsPeacock`: the two-step family on `Bool`
moving from `Measure.dirac 0` to `barycentricBalayageMeasure (-1) 0 1` is a nontrivial peacock. -/
theorem exists_nontrivial_isPeacock :
    ∃ μ : Bool → Measure ℝ, μ false ≠ μ true ∧ IsPeacock μ := by
  let μ : Bool → Measure ℝ := fun b ↦
    if b then barycentricBalayageMeasure (-1) 0 1 else Measure.dirac 0
  have h0 : HasFiniteFirstMoment (Measure.dirac (0 : ℝ)) := hasFiniteFirstMoment_dirac 0
  have h1 : HasFiniteFirstMoment (barycentricBalayageMeasure (-1) 0 1) :=
    hasFiniteFirstMoment_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
  refine ⟨μ, ?_, ⟨?_, ?_⟩⟩
  · simpa [μ] using dirac_zero_ne_barycentricBalayageMeasure
  · intro b
    cases b
    · exact h0
    · exact h1
  · intro s t hst
    cases s <;> cases t
    · exact ConvexOrder.refl h0
    · exact convexOrder_dirac_barycentricBalayageMeasure (by norm_num) (by norm_num) (by norm_num)
    · exact absurd hst (by decide)
    · exact ConvexOrder.refl h1

/-- Non-tautology witness for `ProbabilityTheory.IsPeacock`: the drifting Dirac family
`t ↦ Measure.dirac (t : ℝ)` on `ℝ≥0` is not a peacock. -/
theorem exists_not_isPeacock : ∃ μ : ℝ≥0 → Measure ℝ, ¬ IsPeacock μ := by
  refine ⟨fun t ↦ Measure.dirac (t : ℝ), fun h ↦ ?_⟩
  have h01 := h.convexOrder (zero_le_one : (0 : ℝ≥0) ≤ 1)
  simp only [NNReal.coe_zero, NNReal.coe_one] at h01
  exact not_convexOrder_dirac_of_ne zero_ne_one h01

end PeacockConvexOrder

end ProbabilityTheory

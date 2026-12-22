module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.DensityLength
public import TauCeti.Analysis.ConstantSpeed

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Affine

/-!
# Curve Families, Rectifiable Curves, and Arc-Length Line Integrals

This module develops topological curve families, affine subcurves, Fuglede--Väisälä minorization,
and Kuratowski's entrance and exit minorization theorems; rectifiable curves on $[0, 1]$,
unit-speed natural parameterization, and arc-length line integrals in metric spaces with monotone
and antitone reparameterization invariance; and Euclidean parametric line-integral formulas
bridging to `TauCeti.densityLength`.

## Main declarations

- `Metric.affineSubcurve`, `Metric.connectingCurves`, `Metric.CurveFamilyMinorized`,
  `Metric.curveFamilyMinorized_connectingCurves_entrance`,
  `Metric.curveFamilyMinorized_connectingCurves_exit`: affine subcurves, connecting curve families,
  curve family minorization, and Kuratowski's entrance and exit theorems.
- `Metric.IsRectifiableCurve`, `MeasureTheory.curveELIntegral`, `MeasureTheory.curveLIntegral`,
  `MeasureTheory.curveELIntegral_comp_of_monotoneOn`,
  `MeasureTheory.curveELIntegral_comp_of_antitoneOn`: rectifiable curves, arc-length line integrals,
  and monotone and antitone reparameterization invariance.
- `MeasureTheory.lintegral_naturalParameterization_eq_of_absolutelyContinuousOnInterval`,
  `MeasureTheory.curveELIntegral_eq_of_absolutelyContinuousOnInterval`,
  `MeasureTheory.curveLIntegral_affineSubcurve_eq_ofReal_densityLength`: Euclidean parametric
  line-integral formulas and the bridge to `TauCeti.densityLength`.

## References

* Anders Björn, Jana Björn, *Quasicontinuity of $N^{1,\infty}$ functions and the
  Vitali-Carathéodory property on general metric spaces*, arXiv:2605.22674 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped ENNReal Topology

namespace Metric

section AffineSubcurveAndMinorization
variable {X : Type*}

/-- The affine reparameterization $\gamma_{[a, b]}(t) = \gamma((1 - t)a + tb)$ via `lineMap`. -/
noncomputable def affineSubcurve (γ : ℝ → X) (a b t : ℝ) : X := γ (AffineMap.lineMap a b t)

/-- Pointwise evaluation of `Metric.affineSubcurve`. -/
@[simp, grind =] lemma affineSubcurve_apply (γ : ℝ → X) (a b t : ℝ) :
    affineSubcurve γ a b t = γ (AffineMap.lineMap a b t) := rfl

/-- The affine subcurve on $[0, 1]$ recovers $\gamma$. -/
@[simp] lemma affineSubcurve_zero_one (γ : ℝ → X) : affineSubcurve γ 0 1 = γ := by
  ext t; simp [AffineMap.lineMap_apply_ring']

/-- A degenerate affine subcurve with equal endpoints is constant at $\gamma(a)$. -/
@[simp] lemma affineSubcurve_same (γ : ℝ → X) (a : ℝ) : affineSubcurve γ a a = fun _ ↦ γ a := by
  ext t; simp

/-- Orientation reversal via $a = 1, b = 0$ satisfies $\gamma_{[1, 0]}(t) = \gamma(1 - t)$. -/
lemma affineSubcurve_one_zero (γ : ℝ → X) (t : ℝ) : affineSubcurve γ 1 0 t = γ (1 - t) :=
  congrArg γ (by simp [AffineMap.lineMap_apply_ring']; ring)

/-- Iterated affine subcurves compose via `AffineMap.lineMap` on the endpoint parameters. -/
lemma affineSubcurve_affineSubcurve (γ : ℝ → X) (a₁ b₁ a₂ b₂ : ℝ) :
    affineSubcurve (affineSubcurve γ a₁ b₁) a₂ b₂ =
      affineSubcurve γ (AffineMap.lineMap a₁ b₁ a₂) (AffineMap.lineMap a₁ b₁ b₂) := by
  ext t; simp only [affineSubcurve_apply, AffineMap.lineMap_apply_ring']; ring_nf

/-- Curve family minorization ($\Gamma_1 > \Gamma_2$) via affine subcurves on $[0, 1]$. -/
def CurveFamilyMinorized (Γ₁ Γ₂ : Set (ℝ → X)) : Prop :=
  ∀ γ ∈ Γ₁, ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, affineSubcurve γ a b ∈ Γ₂

/-- Definitional equation for `Metric.CurveFamilyMinorized`. -/
lemma curveFamilyMinorized_def (Γ₁ Γ₂ : Set (ℝ → X)) : CurveFamilyMinorized Γ₁ Γ₂ =
    ∀ γ ∈ Γ₁, ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, affineSubcurve γ a b ∈ Γ₂ := rfl

/-- Characterization of `Metric.CurveFamilyMinorized`. -/
@[simp, grind =] lemma curveFamilyMinorized_iff {Γ₁ Γ₂ : Set (ℝ → X)} :
    CurveFamilyMinorized Γ₁ Γ₂ ↔
      ∀ γ ∈ Γ₁, ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, affineSubcurve γ a b ∈ Γ₂ := Iff.rfl

/-- Curve family minorization is reflexive. -/
lemma CurveFamilyMinorized.refl (Γ : Set (ℝ → X)) : CurveFamilyMinorized Γ Γ := fun γ hγ ↦
  ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, (affineSubcurve_zero_one γ).symm ▸ hγ⟩

/-- Curve family minorization is transitive. -/
lemma CurveFamilyMinorized.trans {Γ₁ Γ₂ Γ₃ : Set (ℝ → X)} (h₁₂ : CurveFamilyMinorized Γ₁ Γ₂)
    (h₂₃ : CurveFamilyMinorized Γ₂ Γ₃) : CurveFamilyMinorized Γ₁ Γ₃ := fun γ hγ ↦ by
  obtain ⟨a₁, ha₁, b₁, hb₁, hsub₁⟩ := h₁₂ γ hγ
  obtain ⟨a₂, ha₂, b₂, hb₂, hsub₂⟩ := h₂₃ (affineSubcurve γ a₁ b₁) hsub₁
  rw [affineSubcurve_affineSubcurve] at hsub₂
  exact ⟨AffineMap.lineMap a₁ b₁ a₂, (convex_Icc (0 : ℝ) 1).lineMap_mem ha₁ hb₁ ha₂,
    AffineMap.lineMap a₁ b₁ b₂, (convex_Icc (0 : ℝ) 1).lineMap_mem ha₁ hb₁ hb₂, hsub₂⟩

/-- Every subset $\Gamma_1 \subseteq \Gamma_2$ is minorized by $\Gamma_2$. -/
lemma curveFamilyMinorized_of_subset {Γ₁ Γ₂ : Set (ℝ → X)} (h : Γ₁ ⊆ Γ₂) :
    CurveFamilyMinorized Γ₁ Γ₂ := fun γ hγ ↦
  ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, (affineSubcurve_zero_one γ).symm ▸ h hγ⟩

end AffineSubcurveAndMinorization
section ConnectingCurveFamilies
variable {X : Type*} [TopologicalSpace X]

/-- The family $\Gamma(E, F, D)$ of curves continuous on $[0, 1]$ joining $E$ to $F$ inside $D$. -/
def connectingCurves (E F D : Set X) : Set (ℝ → X) :=
  {γ | ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ E ∧ γ 1 ∈ F ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D}

/-- Definitional equation for `Metric.connectingCurves`. -/
lemma connectingCurves_def (E F D : Set X) : connectingCurves E F D =
    {γ | ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ E ∧ γ 1 ∈ F ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D} := rfl

/-- Membership characterization for `Metric.connectingCurves`. -/
@[simp, grind =] lemma mem_connectingCurves_iff {E F D : Set X} {γ : ℝ → X} :
    γ ∈ connectingCurves E F D ↔
      ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ E ∧ γ 1 ∈ F ∧ ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ D := Iff.rfl

/-- Inclusion monotonicity of `Metric.connectingCurves` in all three set arguments. -/
lemma connectingCurves_mono {E₁ E₂ F₁ F₂ D₁ D₂ : Set X} (hE : E₁ ⊆ E₂) (hF : F₁ ⊆ F₂)
    (hD : D₁ ⊆ D₂) : connectingCurves E₁ F₁ D₁ ⊆ connectingCurves E₂ F₂ D₂ :=
  fun _ ⟨hc, h0, h1, hint⟩ ↦ ⟨hc, hE h0, hF h1, fun t ht ↦ hD (hint t ht)⟩

/-- Enlarging $E, F, D$ minorizes $\Gamma(E_1, F_1, D_1)$ by $\Gamma(E_2, F_2, D_2)$. -/
theorem curveFamilyMinorized_connectingCurves_mono {E₁ E₂ F₁ F₂ D₁ D₂ : Set X} (hE : E₁ ⊆ E₂)
    (hF : F₁ ⊆ F₂) (hD : D₁ ⊆ D₂) :
    CurveFamilyMinorized (connectingCurves E₁ F₁ D₁) (connectingCurves E₂ F₂ D₂) :=
  curveFamilyMinorized_of_subset (connectingCurves_mono hE hF hD)

/-- Reversing orientation via $a = 1, b = 0$ minorizes $\Gamma(E, F, D)$ by $\Gamma(F, E, D)$. -/
theorem curveFamilyMinorized_connectingCurves_symm (E F D : Set X) :
    CurveFamilyMinorized (connectingCurves E F D) (connectingCurves F E D) :=
  fun _ ⟨hc, h0, h1, hi⟩ ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, 0, ⟨le_rfl, zero_le_one⟩,
    hc.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩),
    by simp [h1], by simp [h0], fun _ ht ↦ hi _
      (openSegment_eq_Ioo (zero_lt_one : (0 : ℝ) < 1) ▸
        openSegment_symm ℝ (1 : ℝ) 0 ▸ lineMap_mem_openSegment ℝ 1 0 ht)⟩

/-- Kuratowski's topological entrance minorization theorem onto $\partial A$. -/
theorem curveFamilyMinorized_connectingCurves_entrance {E F D A : Set X} (hA : IsOpen A)
    (hEA : Disjoint E A) (hFA : F ⊆ A) :
    CurveFamilyMinorized (connectingCurves E F D) (connectingCurves (frontier A) F (A ∩ D)) := by
  intro γ ⟨hc, h0, h1, hint⟩; let S : Set ℝ := Icc (0 : ℝ) 1 ∩ γ ⁻¹' Aᶜ
  have hS_closed : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc hA.isClosed_compl
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have haS : sSup S ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨le_rfl, zero_le_one⟩, disjoint_left.mp hEA h0⟩ hS_bdd
  set a := sSup S; have ha_lt_one : a < 1 := lt_of_le_of_ne haS.1.2 fun h ↦ haS.2 (h ▸ hFA h1)
  have ha_gt : ∀ u, a < u → u ≤ 1 → γ u ∈ A := fun u hau hu1 ↦ by
    by_contra hnot; exact hau.not_ge (le_csSup hS_bdd ⟨⟨haS.1.1.trans hau.le, hu1⟩, hnot⟩)
  have ha_front : γ a ∈ frontier A := by
    refine ⟨mem_closure_iff_nhds.mpr fun U hU ↦ ?_, interior_subset.mt haS.2⟩
    obtain ⟨V, hV_open, haV, hsub⟩ := mem_nhdsWithin.mp (hc a haS.1 hU)
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hV_open a haV
    let u := min 1 (a + δ / 2); have hau : a < u := lt_min ha_lt_one (by linarith)
    have huV : u ∈ V := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hau)]
      linarith [min_le_right 1 (a + δ / 2)])
    exact ⟨γ u, hsub ⟨huV, haS.1.1.trans hau.le, min_le_left _ _⟩, ha_gt u hau (min_le_left _ _)⟩
  refine ⟨a, haS.1, 1, ⟨zero_le_one, le_rfl⟩,
    hc.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap haS.1 ⟨zero_le_one, le_rfl⟩),
    by simpa using ha_front, by simpa using h1, fun t ht ↦ ?_⟩
  have hmem : AffineMap.lineMap a 1 t ∈ Ioo a 1 :=
    openSegment_eq_Ioo ha_lt_one ▸ lineMap_mem_openSegment ℝ a 1 ht
  exact ⟨ha_gt _ hmem.1 hmem.2.le, hint _ ⟨haS.1.1.trans_lt hmem.1, hmem.2⟩⟩

/-- Kuratowski's topological exit minorization theorem onto $\partial A$. -/
theorem curveFamilyMinorized_connectingCurves_exit {E F D A : Set X} (hA : IsOpen A) (hEA : E ⊆ A)
    (hFA : Disjoint F A) :
    CurveFamilyMinorized (connectingCurves E F D) (connectingCurves E (frontier A) (A ∩ D)) :=
  (curveFamilyMinorized_connectingCurves_symm E F D).trans <|
    (curveFamilyMinorized_connectingCurves_entrance hA hFA hEA).trans <|
      curveFamilyMinorized_connectingCurves_symm (frontier A) E (A ∩ D)

/-- On $\mathbb{R}$, the identity map belongs to $\Gamma(\{0\}, \{1\}, (0, 1))$. -/
theorem id_mem_connectingCurves_zero_one :
    (id : ℝ → ℝ) ∈ connectingCurves {(0 : ℝ)} {1} (Ioo 0 1) :=
  ⟨continuous_id.continuousOn, rfl, rfl, fun _ ht ↦ ht⟩

/-- On $\mathbb{R}$, the constant curve $0$ does not belong to $\Gamma(\{0\}, \{1\}, (0, 1))$. -/
theorem const_zero_not_mem_connectingCurves_zero_one :
    (fun _ : ℝ ↦ (0 : ℝ)) ∉ connectingCurves {(0 : ℝ)} {1} (Ioo 0 1) := fun h ↦ zero_ne_one h.2.2.1

/-- Nontrivial positive witness on $\mathbb{R}$ for `Metric.connectingCurves`. -/
theorem exists_mem_connectingCurves_real :
    ∃ γ, γ ∈ connectingCurves {(0 : ℝ)} {1} (Ioo 0 1) := ⟨id, id_mem_connectingCurves_zero_one⟩

/-- Nontrivial negative witness on $\mathbb{R}$ for `Metric.connectingCurves`. -/
theorem exists_not_mem_connectingCurves_real :
    ∃ γ, γ ∉ connectingCurves {(0 : ℝ)} {1} (Ioo 0 1) :=
  ⟨fun _ ↦ 0, const_zero_not_mem_connectingCurves_zero_one⟩

/-- On $\mathbb{R}$, $\Gamma(\{0\}, \{1\}, (0, 1)) > \Gamma(\{1/2\}, \{1\}, (1/2, 1))$. -/
theorem curveFamilyMinorized_zero_one_half_one :
    CurveFamilyMinorized (connectingCurves {(0 : ℝ)} {1} (Ioo 0 1))
      (connectingCurves {1 / 2} {1} (Ioo (1 / 2) 1)) := by
  have hent := curveFamilyMinorized_connectingCurves_entrance (E := {(0 : ℝ)}) (F := {(1 : ℝ)})
    (D := Ioo (0 : ℝ) 1) (A := Ioi (1 / 2 : ℝ)) isOpen_Ioi
    (disjoint_singleton_left.mpr (by norm_num)) (singleton_subset_iff.mpr (by norm_num))
  have hinter : Ioi (1 / 2 : ℝ) ∩ Ioo 0 1 = Ioo (1 / 2) 1 := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith, h2⟩⟩
  rwa [frontier_Ioi, hinter] at hent

/-- On $\mathbb{R}$, $\Gamma(\{1/2\}, \{1\}, (1/2, 1)) \not> \Gamma(\{0\}, \{1\}, (0, 1))$. -/
theorem not_curveFamilyMinorized_half_one_zero_one :
    ¬ CurveFamilyMinorized (connectingCurves {(1 / 2 : ℝ)} {1} (Ioo (1 / 2) 1))
      (connectingCurves {0} {1} (Ioo 0 1)) := by
  let η : ℝ → ℝ := fun t ↦ (1 + t) / 2
  have hη : η ∈ connectingCurves {(1 / 2 : ℝ)} {1} (Ioo (1 / 2) 1) :=
    ⟨((continuous_const.add continuous_id).div_const 2).continuousOn, by norm_num [η],
      by norm_num [η], fun t ht ↦ ⟨by dsimp [η]; linarith [ht.1], by dsimp [η]; linarith [ht.2]⟩⟩
  rintro hmin; obtain ⟨a, ha, _, _, hsub⟩ := hmin η hη
  have ha0 : (1 + a) / 2 = 0 := by simpa [η] using hsub.2.1
  linarith [ha.1]

/-- Nontrivial positive witness on $\mathbb{R}$ for `Metric.CurveFamilyMinorized`. -/
theorem exists_curveFamilyMinorized_real :
    ∃ Γ₁ Γ₂ : Set (ℝ → ℝ), Γ₁.Nonempty ∧ Γ₁ ≠ Γ₂ ∧ CurveFamilyMinorized Γ₁ Γ₂ :=
  ⟨connectingCurves {(0 : ℝ)} {1} (Ioo 0 1), connectingCurves {1 / 2} {1} (Ioo (1 / 2) 1),
    ⟨id, id_mem_connectingCurves_zero_one⟩, fun heq ↦ by
      have h0 := (heq ▸ id_mem_connectingCurves_zero_one).2.1; norm_num [mem_singleton_iff] at h0,
    curveFamilyMinorized_zero_one_half_one⟩

/-- Nontrivial negative witness on $\mathbb{R}$ for `Metric.CurveFamilyMinorized`. -/
theorem exists_not_curveFamilyMinorized_real :
    ∃ Γ₁ Γ₂ : Set (ℝ → ℝ), Γ₁.Nonempty ∧ Γ₂.Nonempty ∧ ¬ CurveFamilyMinorized Γ₁ Γ₂ :=
  ⟨connectingCurves {(1 / 2 : ℝ)} {1} (Ioo (1 / 2) 1), connectingCurves {0} {1} (Ioo 0 1),
    ⟨fun t ↦ (1 + t) / 2, ((continuous_const.add continuous_id).div_const 2).continuousOn,
      by norm_num, by norm_num, fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩,
    ⟨id, id_mem_connectingCurves_zero_one⟩, not_curveFamilyMinorized_half_one_zero_one⟩

end ConnectingCurveFamilies
section PseudoEMetricRectifiableCurves
variable {X : Type*} [PseudoEMetricSpace X] {γ : ℝ → X}

/-- A map $\gamma : \mathbb{R} \to X$ is rectifiable on $[0, 1]$ if it is continuous and of bounded
variation on $[0, 1]$. -/
def IsRectifiableCurve (γ : ℝ → X) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1)

/-- Definitional equation for `Metric.IsRectifiableCurve`. -/
lemma isRectifiableCurve_def (γ : ℝ → X) :
    IsRectifiableCurve γ = (ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1)) := rfl

/-- Characterization of `Metric.IsRectifiableCurve`. -/
@[simp, grind =] lemma isRectifiableCurve_iff :
    IsRectifiableCurve γ ↔ ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1) := Iff.rfl

/-- Rectifiability on $[0, 1]$ depends only on the values of $\gamma$ on $[0, 1]$. -/
theorem isRectifiableCurve_congr {γ₁ γ₂ : ℝ → X} (heq : EqOn γ₁ γ₂ (Icc 0 1)) :
    IsRectifiableCurve γ₁ ↔ IsRectifiableCurve γ₂ := by
  simp only [isRectifiableCurve_iff]
  refine ⟨fun ⟨hc, hbv⟩ ↦ ⟨hc.congr heq.symm, ?_⟩, fun ⟨hc, hbv⟩ ↦ ⟨hc.congr heq, ?_⟩⟩
  · rwa [BoundedVariationOn, ← eVariationOn.eq_of_eqOn heq]
  · rwa [BoundedVariationOn, eVariationOn.eq_of_eqOn heq]

/-- Cumulative variation $t \mapsto V_{[0, t]}(\gamma)$ is monotone nondecreasing on $[0, 1]$. -/
theorem IsRectifiableCurve.monotoneOn_variationOnFromTo (hγ : IsRectifiableCurve γ) :
    MonotoneOn (variationOnFromTo γ (Icc 0 1) 0) (Icc 0 1) :=
  variationOnFromTo.monotoneOn hγ.2.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩

/-- Cumulative variation $t \mapsto V_{[0, t]}(\gamma)$ is continuous on $[0, 1]$. -/
theorem IsRectifiableCurve.continuousOn_variationOnFromTo (hγ : IsRectifiableCurve γ) :
    ContinuousOn (variationOnFromTo γ (Icc 0 1) 0) (Icc 0 1) :=
  fun t ht ↦ (hγ.2.locallyBoundedVariationOn.continuousWithinAt_variationOnFromTo_iff
    ⟨le_rfl, zero_le_one⟩ ht).mpr (hγ.1 t ht)

/-- Composing a rectifiable curve with a continuous monotone self-map of $[0, 1]$ is rectifiable. -/
theorem IsRectifiableCurve.comp_monotoneOn (hγ : IsRectifiableCurve γ) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) (hψm : MonotoneOn ψ (Icc 0 1))
    (hmaps : MapsTo ψ (Icc 0 1) (Icc 0 1)) : IsRectifiableCurve (γ ∘ ψ) :=
  ⟨hγ.1.comp hψ hmaps, by
    rw [BoundedVariationOn, eVariationOn.comp_eq_of_monotoneOn γ ψ hψm]
    exact ne_top_of_le_ne_top hγ.2 (eVariationOn.mono γ hmaps.image_subset)⟩

/-- Composing a rectifiable curve with a continuous antitone self-map of $[0, 1]$ is rectifiable. -/
theorem IsRectifiableCurve.comp_antitoneOn (hγ : IsRectifiableCurve γ) {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Icc 0 1)) (hψm : AntitoneOn ψ (Icc 0 1))
    (hmaps : MapsTo ψ (Icc 0 1) (Icc 0 1)) : IsRectifiableCurve (γ ∘ ψ) :=
  ⟨hγ.1.comp hψ hmaps, by
    rw [BoundedVariationOn, eVariationOn.comp_eq_of_antitoneOn γ ψ hψm]
    exact ne_top_of_le_ne_top hγ.2 (eVariationOn.mono γ hmaps.image_subset)⟩

/-- Total variation of $\gamma_{[a, b]}$ on $[0, 1]$ equals total variation on $\mathrm{uIcc}$. -/
theorem eVariationOn_affineSubcurve_eq (γ : ℝ → X) (a b : ℝ) :
    eVariationOn (affineSubcurve γ a b) (Icc 0 1) = eVariationOn γ (uIcc a b) := by
  change eVariationOn (γ ∘ AffineMap.lineMap (k := ℝ) a b) _ = _
  rw [← segment_eq_uIcc, segment_eq_image_lineMap]
  rcases le_total a b with hab | hba
  · exact eVariationOn.comp_eq_of_monotoneOn γ _ fun _ _ _ _ _ ↦ by
      simp only [AffineMap.lineMap_apply_ring']; nlinarith
  · exact eVariationOn.comp_eq_of_antitoneOn γ _ fun _ _ _ _ _ ↦ by
      simp only [AffineMap.lineMap_apply_ring']; nlinarith

/-- Arc length of $\gamma_{[a, b]}$ equals $V_{[0, \max(a, b)]}(\gamma) -
V_{[0, \min(a, b)]}(\gamma)$ for $a, b \in [0, 1]$. -/
theorem IsRectifiableCurve.toReal_eVariationOn_affineSubcurve_eq (hγ : IsRectifiableCurve γ)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (eVariationOn (Metric.affineSubcurve γ a b) (Icc 0 1)).toReal =
      variationOnFromTo γ (Icc 0 1) 0 (max a b) - variationOnFromTo γ (Icc 0 1) 0 (min a b) := by
  have hsub : Icc (min a b) (max a b) ⊆ Icc 0 1 := uIcc_subset_Icc ha hb
  rw [eVariationOn_affineSubcurve_eq, uIcc,
    variationOnFromTo.sub_right hγ.2.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩
      (hsub ⟨min_le_max, le_rfl⟩) (hsub ⟨le_rfl, min_le_max⟩),
    variationOnFromTo.eq_of_le _ _ min_le_max, inter_eq_self_of_subset_right hsub]

/-- Every affine subcurve $\gamma_{[a, b]}$ ($a, b \in [0, 1]$) of a rectifiable curve is
rectifiable on $[0, 1]$. -/
theorem IsRectifiableCurve.affineSubcurve (hγ : IsRectifiableCurve γ) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IsRectifiableCurve (Metric.affineSubcurve γ a b) :=
  ⟨hγ.1.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
      ((convex_Icc (0 : ℝ) 1).mapsTo_lineMap ha hb), by
    rw [BoundedVariationOn, eVariationOn_affineSubcurve_eq]
    exact ne_top_of_le_ne_top hγ.2 (eVariationOn.mono γ (uIcc_subset_Icc ha hb))⟩

/-- The identity map on $\mathbb{R}$ is a rectifiable curve on $[0, 1]$. -/
theorem isRectifiableCurve_id_real : IsRectifiableCurve (id : ℝ → ℝ) :=
  ⟨continuous_id.continuousOn, by
    simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      (LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval (a := 0)
        (b := 1)).boundedVariationOn⟩

/-- Nontrivial positive witness on $\mathbb{R}$ for `Metric.IsRectifiableCurve`. -/
theorem exists_isRectifiableCurve_real : ∃ γ : ℝ → ℝ, IsRectifiableCurve γ :=
  ⟨id, isRectifiableCurve_id_real⟩

/-- Nontrivial negative witness on $\mathbb{R}$ for `Metric.IsRectifiableCurve`. -/
theorem exists_not_isRectifiableCurve_real : ∃ γ : ℝ → ℝ, ¬ IsRectifiableCurve γ := by
  let γ₀ : ℝ → ℝ := Set.indicator {(1 : ℝ)} (fun _ ↦ (1 : ℝ)); refine ⟨γ₀, fun ⟨hcont, _⟩ ↦ ?_⟩
  have hmem : (1 / 2 : ℝ) ∈ γ₀ '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one hcont ⟨by norm_num [γ₀], by norm_num [γ₀]⟩
  rcases hmem with ⟨t, _, ht⟩; by_cases h1 : t = 1 <;> simp [γ₀, h1] at ht

end PseudoEMetricRectifiableCurves
section MetricRectifiableCurves
variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- Cumulative variation maps $[0, 1]$ onto $[0, \ell(\gamma)]$. -/
theorem IsRectifiableCurve.image_variationOnFromTo_Icc (hγ : IsRectifiableCurve γ) :
    variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 = Icc 0 (eVariationOn γ (Icc 0 1)).toReal :=
  hγ.2.image_variationOnFromTo_Icc hγ.1 zero_le_one

/-- Uniqueness of arc-length factorization on $[0, \ell(\gamma)]$. -/
theorem IsRectifiableCurve.eqOn_naturalParameterization {g : ℝ → X} (hγ : IsRectifiableCurve γ)
    (hg : EqOn (g ∘ variationOnFromTo γ (Icc 0 1) 0) γ (Icc 0 1)) :
    EqOn g (naturalParameterization γ (Icc 0 1) 0) (Icc 0 (eVariationOn γ (Icc 0 1)).toReal) :=
  hγ.2.eqOn_naturalParameterization hγ.1 zero_le_one hg

/-- Evaluating the natural parameterization at $V_{[0, t]}(\gamma)$ ($t \in [0, 1]$) gives
$\gamma(t)$. -/
theorem IsRectifiableCurve.naturalParameterization_variationOnFromTo (hγ : IsRectifiableCurve γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    naturalParameterization γ (Icc 0 1) 0 (variationOnFromTo γ (Icc 0 1) 0 t) = γ t :=
  hγ.2.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo ⟨le_rfl, zero_le_one⟩ ht

/-- The natural parameterization of a rectifiable curve has unit speed on $[0, \ell(\gamma)]$. -/
theorem IsRectifiableCurve.hasUnitSpeedOn_naturalParameterization (hγ : IsRectifiableCurve γ) :
    HasUnitSpeedOn (naturalParameterization γ (Icc 0 1) 0)
      (Icc 0 (eVariationOn γ (Icc 0 1)).toReal) :=
  hγ.2.hasUnitSpeedOn_naturalParameterization hγ.1 zero_le_one

/-- The natural parameterization of a rectifiable curve is $1$-Lipschitz on $[0, \ell(\gamma)]$. -/
theorem IsRectifiableCurve.lipschitzOnWith_naturalParameterization (hγ : IsRectifiableCurve γ) :
    LipschitzOnWith 1 (naturalParameterization γ (Icc 0 1) 0)
      (Icc 0 (eVariationOn γ (Icc 0 1)).toReal) :=
  hγ.hasUnitSpeedOn_naturalParameterization.lipschitzOnWith

/-- Every $s \in (0, \ell(\gamma))$ has an interior preimage $t \in (0, 1)$ with
$\gamma^\circ(s) = \gamma(t)$. -/
theorem IsRectifiableCurve.exists_mem_Ioo_naturalParameterization_eq (hγ : IsRectifiableCurve γ)
    {s : ℝ} (hs : s ∈ Ioo 0 (eVariationOn γ (Icc 0 1)).toReal) :
    ∃ t ∈ Ioo (0 : ℝ) 1, variationOnFromTo γ (Icc 0 1) 0 t = s ∧
      naturalParameterization γ (Icc 0 1) 0 s = γ t := by
  obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 :=
    hγ.image_variationOnFromTo_Icc.symm ▸ ⟨hs.1.le, hs.2.le⟩
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl,
    hγ.naturalParameterization_variationOnFromTo ht⟩
  · rintro rfl; exact hs.1.ne (variationOnFromTo.self γ (Icc 0 1) 0).symm
  · rintro rfl; exact hs.2.ne (by rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self])

/-- Along a rectifiable curve, $\mathrm{dist}(\gamma(v), \gamma(u)) \le
V_{[0, v]}(\gamma) - V_{[0, u]}(\gamma)$ for $0 \le u \le v \le 1$. -/
theorem IsRectifiableCurve.dist_le_variationOnFromTo_sub (hγ : IsRectifiableCurve γ) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) (huv : u ≤ v) :
    dist (γ v) (γ u) ≤ variationOnFromTo γ (Icc 0 1) 0 v - variationOnFromTo γ (Icc 0 1) 0 u := by
  simpa only [dist_comm (γ u), abs_of_nonneg
    (sub_nonneg.mpr (hγ.monotoneOn_variationOnFromTo hu hv huv))] using
    hγ.2.locallyBoundedVariationOn.dist_le_abs_sub_variationOnFromTo ⟨le_rfl, zero_le_one⟩ hv hu

end MetricRectifiableCurves
end Metric

namespace MeasureTheory
open Metric
section MetricLineIntegral
variable {X : Type*} [MetricSpace X] {γ : ℝ → X}

/-- Extended-real arc-length line integral $\int_\gamma \rho \, ds$ on $[0, \ell(\gamma)]$, equal
to $0$ when $\gamma$ is not rectifiable on $[0, 1]$. -/
noncomputable def curveELIntegral (ρ : X → ℝ≥0∞) (γ : ℝ → X) : ℝ≥0∞ :=
  @ite _ (Metric.IsRectifiableCurve γ) (Classical.propDecidable _)
    (∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal,
      ρ (naturalParameterization γ (Icc 0 1) 0 s)) 0

/-- Definitional equation for `MeasureTheory.curveELIntegral`. -/
lemma curveELIntegral_def (ρ : X → ℝ≥0∞) (γ : ℝ → X) :
    curveELIntegral ρ γ = @ite _ (Metric.IsRectifiableCurve γ) (Classical.propDecidable _)
      (∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal,
        ρ (naturalParameterization γ (Icc 0 1) 0 s)) 0 := rfl

/-- Along a rectifiable curve, `curveELIntegral` integrates $\rho \circ \gamma^\circ$ over
$[0, \ell(\gamma)]$. -/
theorem curveELIntegral_of_isRectifiableCurve {γ : ℝ → X} (hγ : Metric.IsRectifiableCurve γ)
    (ρ : X → ℝ≥0∞) : curveELIntegral ρ γ =
      ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal,
        ρ (naturalParameterization γ (Icc 0 1) 0 s) :=
  ite_eq_left (h := Classical.propDecidable _) hγ

/-- Dot-notation alias for `MeasureTheory.curveELIntegral_of_isRectifiableCurve`. -/
theorem _root_.Metric.IsRectifiableCurve.curveELIntegral_eq (hγ : IsRectifiableCurve γ)
    (ρ : X → ℝ≥0∞) : curveELIntegral ρ γ =
      ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc 0 1)).toReal,
        ρ (naturalParameterization γ (Icc 0 1) 0 s) :=
  curveELIntegral_of_isRectifiableCurve hγ ρ

/-- Along a non-rectifiable curve on $[0, 1]$, `MeasureTheory.curveELIntegral` vanishes. -/
@[grind =] theorem curveELIntegral_of_not_isRectifiableCurve {γ : ℝ → X}
    (hγ : ¬ Metric.IsRectifiableCurve γ) (ρ : X → ℝ≥0∞) : curveELIntegral ρ γ = 0 :=
  ite_eq_right (h := Classical.propDecidable _) hγ

/-- `MeasureTheory.curveELIntegral` depends only on the values of $\gamma$ on $[0, 1]$. -/
theorem curveELIntegral_congr (ρ : X → ℝ≥0∞) {γ₁ γ₂ : ℝ → X} (heq : EqOn γ₁ γ₂ (Icc 0 1)) :
    curveELIntegral ρ γ₁ = curveELIntegral ρ γ₂ := by
  by_cases hγ₁ : IsRectifiableCurve γ₁
  · have hγ₂ : IsRectifiableCurve γ₂ := (isRectifiableCurve_congr heq).mp hγ₁
    have hlen : eVariationOn γ₁ (Icc 0 1) = eVariationOn γ₂ (Icc 0 1) := eVariationOn.eq_of_eqOn heq
    have hv : EqOn (variationOnFromTo γ₁ (Icc 0 1) 0) (variationOnFromTo γ₂ (Icc 0 1) 0)
        (Icc 0 1) := fun t ht ↦ by
      rw [variationOnFromTo.eq_of_le _ _ ht.1, variationOnFromTo.eq_of_le _ _ ht.1,
        eVariationOn.eq_of_eqOn (heq.mono inter_subset_left)]
    have hnp : EqOn (naturalParameterization γ₁ (Icc 0 1) 0)
        (naturalParameterization γ₂ (Icc 0 1) 0) (Icc 0 (eVariationOn γ₂ (Icc 0 1)).toReal) :=
      hγ₂.eqOn_naturalParameterization fun t ht ↦ by
        rw [Function.comp_apply, ← hv ht, hγ₁.naturalParameterization_variationOnFromTo ht, heq ht]
    rw [hγ₁.curveELIntegral_eq, hγ₂.curveELIntegral_eq, hlen]
    exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ congrArg ρ (hnp hs)
  · have hγ₂ : ¬ IsRectifiableCurve γ₂ := fun h ↦ hγ₁ ((isRectifiableCurve_congr heq).mpr h)
    rw [curveELIntegral_of_not_isRectifiableCurve hγ₁,
      curveELIntegral_of_not_isRectifiableCurve hγ₂]

/-- Pointwise monotonicity of `MeasureTheory.curveELIntegral` in the density $\rho$. -/
theorem curveELIntegral_mono {ρ₁ ρ₂ : X → ℝ≥0∞} (h : ρ₁ ≤ ρ₂) (γ : ℝ → X) :
    curveELIntegral ρ₁ γ ≤ curveELIntegral ρ₂ γ := by
  by_cases hγ : IsRectifiableCurve γ
  · rw [hγ.curveELIntegral_eq, hγ.curveELIntegral_eq]
    exact setLIntegral_mono' measurableSet_Icc fun _ _ ↦ h _
  · simp [curveELIntegral_of_not_isRectifiableCurve hγ]

/-- Integrating the zero density along any curve gives $0$. -/
@[simp] theorem curveELIntegral_zero (γ : ℝ → X) : curveELIntegral 0 γ = 0 := by
  classical simp [curveELIntegral_def]

/-- Along a rectifiable curve, integrating a constant $c$ gives $c \cdot \ell(\gamma)$. -/
theorem curveELIntegral_const {γ : ℝ → X} (hγ : IsRectifiableCurve γ) (c : ℝ≥0∞) :
    curveELIntegral (fun _ ↦ c) γ = c * ENNReal.ofReal (eVariationOn γ (Icc 0 1)).toReal := by
  simp [hγ.curveELIntegral_eq, Real.volume_Icc]

/-- Scaling a density by a finite constant $c \ne \top$ scales `curveELIntegral` by $c$. -/
theorem curveELIntegral_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤) (ρ : X → ℝ≥0∞) (γ : ℝ → X) :
    curveELIntegral (fun x ↦ c * ρ x) γ = c * curveELIntegral ρ γ := by
  by_cases hγ : IsRectifiableCurve γ
  · rw [hγ.curveELIntegral_eq, hγ.curveELIntegral_eq, lintegral_const_mul' _ _ hc]
  · simp [curveELIntegral_of_not_isRectifiableCurve hγ]

/-- Monotone reparameterization invariance of `MeasureTheory.curveELIntegral` onto $[a, b]$. -/
theorem curveELIntegral_comp_of_monotoneOn {ρ : X → ℝ≥0∞} {φ : ℝ → ℝ} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b))
    (hφ : ContinuousOn φ (Icc 0 1)) (hφm : MonotoneOn φ (Icc 0 1)) (hφ0 : φ 0 = a) (hφ1 : φ 1 = b) :
    curveELIntegral ρ (γ ∘ φ) = ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
      ρ (naturalParameterization γ (Icc a b) a s) := by
  have hlen : eVariationOn (γ ∘ φ) (Icc 0 1) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_monotoneOn γ φ hφm, hφ.image_Icc_of_monotoneOn zero_le_one hφm,
      hφ0, hφ1]
  have hrect : IsRectifiableCurve (γ ∘ φ) := ⟨hcont.comp hφ fun _ ht ↦
    ⟨hφ0 ▸ hφm ⟨le_rfl, zero_le_one⟩ ht ht.1, hφ1 ▸ hφm ht ⟨zero_le_one, le_rfl⟩ ht.2⟩,
    by rwa [BoundedVariationOn, hlen]⟩
  rw [hrect.curveELIntegral_eq, hlen]
  exact setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ congrArg ρ
    (hγ.eqOn_naturalParameterization_comp_of_monotoneOn hcont zero_le_one hφ hφm hφ0 hφ1 hs)

/-- Antitone reparameterization invariance of `MeasureTheory.curveELIntegral` onto $[a, b]$. -/
theorem curveELIntegral_comp_of_antitoneOn {ρ : X → ℝ≥0∞} {φ : ℝ → ℝ} {a b : ℝ}
    (hγ : BoundedVariationOn γ (Icc a b)) (hcont : ContinuousOn γ (Icc a b))
    (hφ : ContinuousOn φ (Icc 0 1)) (hφm : AntitoneOn φ (Icc 0 1)) (hφ0 : φ 0 = b) (hφ1 : φ 1 = a) :
    curveELIntegral ρ (γ ∘ φ) = ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
      ρ (naturalParameterization γ (Icc a b) a s) := by
  have hlen : eVariationOn (γ ∘ φ) (Icc 0 1) = eVariationOn γ (Icc a b) := by
    rw [eVariationOn.comp_eq_of_antitoneOn γ φ hφm, hφ.image_Icc_of_antitoneOn zero_le_one hφm,
      hφ0, hφ1]
  have hrect : IsRectifiableCurve (γ ∘ φ) := ⟨hcont.comp hφ fun _ ht ↦
    ⟨hφ1 ▸ hφm ht ⟨zero_le_one, le_rfl⟩ ht.2, hφ0 ▸ hφm ⟨le_rfl, zero_le_one⟩ ht ht.1⟩,
    by rwa [BoundedVariationOn, hlen]⟩
  rw [hrect.curveELIntegral_eq, hlen]
  refine (setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ congrArg ρ
    (hγ.eqOn_naturalParameterization_comp_of_antitoneOn hcont zero_le_one hφ hφm hφ0 hφ1 hs)).trans
    ?_
  simpa only [preimage_const_sub_Icc, sub_self, sub_zero] using
    (volume.measurePreserving_sub_left
      (eVariationOn γ (Icc a b)).toReal).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subLeft _) (fun s ↦ ρ (naturalParameterization γ (Icc a b) a s))
      (Icc 0 (eVariationOn γ (Icc a b)).toReal)

/-- Invariance of `curveELIntegral` under continuous monotone surjections onto $[0, 1]$. -/
theorem _root_.Metric.IsRectifiableCurve.curveELIntegral_comp_of_monotoneOn
    (hγ : IsRectifiableCurve γ) (ρ : X → ℝ≥0∞) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hψm : MonotoneOn ψ (Icc 0 1)) (hsurj : ψ '' Icc 0 1 = Icc 0 1) :
    curveELIntegral ρ (γ ∘ ψ) = curveELIntegral ρ γ := by
  have himg := (hψ.image_Icc_of_monotoneOn zero_le_one hψm).symm.trans hsurj
  have h01 := hψm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hγ.curveELIntegral_eq]
  exact MeasureTheory.curveELIntegral_comp_of_monotoneOn hγ.2 hγ.1 hψ hψm
    (by rw [← csInf_Icc h01, himg, csInf_Icc zero_le_one])
    (by rw [← csSup_Icc h01, himg, csSup_Icc zero_le_one])

/-- Invariance of `curveELIntegral` under continuous antitone surjections onto $[0, 1]$. -/
theorem _root_.Metric.IsRectifiableCurve.curveELIntegral_comp_of_antitoneOn
    (hγ : IsRectifiableCurve γ) (ρ : X → ℝ≥0∞) {ψ : ℝ → ℝ} (hψ : ContinuousOn ψ (Icc 0 1))
    (hψm : AntitoneOn ψ (Icc 0 1)) (hsurj : ψ '' Icc 0 1 = Icc 0 1) :
    curveELIntegral ρ (γ ∘ ψ) = curveELIntegral ρ γ := by
  have himg := (hψ.image_Icc_of_antitoneOn zero_le_one hψm).symm.trans hsurj
  have h10 := hψm ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hγ.curveELIntegral_eq]
  exact MeasureTheory.curveELIntegral_comp_of_antitoneOn hγ.2 hγ.1 hψ hψm
    (by rw [← csSup_Icc h10, himg, csSup_Icc zero_le_one])
    (by rw [← csInf_Icc h10, himg, csInf_Icc zero_le_one])

/-- Arc-length line integral $\int_\gamma \rho_+ \, ds$ of $\rho : X \to \mathbb{R}$, vanishing if
$\gamma$ is not rectifiable on $[0, 1]$. -/
noncomputable def curveLIntegral (ρ : X → ℝ) (γ : ℝ → X) : ℝ≥0∞ :=
  curveELIntegral (fun x ↦ ENNReal.ofReal (ρ x)) γ

/-- Reduction of `MeasureTheory.curveLIntegral` to `MeasureTheory.curveELIntegral`. -/
@[simp, grind =] lemma curveLIntegral_apply (ρ : X → ℝ) (γ : ℝ → X) :
    curveLIntegral ρ γ = curveELIntegral (fun x ↦ ENNReal.ofReal (ρ x)) γ := rfl

/-- Subcurve formula for `MeasureTheory.curveELIntegral` on $[0, 1]$. -/
theorem _root_.Metric.IsRectifiableCurve.curveELIntegral_affineSubcurve_eq
    (hγ : IsRectifiableCurve γ) (ρ : X → ℝ≥0∞) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : curveELIntegral ρ (affineSubcurve γ a b) =
      ∫⁻ s in Icc (variationOnFromTo γ (Icc 0 1) 0 (min a b))
          (variationOnFromTo γ (Icc 0 1) 0 (max a b)),
        ρ (naturalParameterization γ (Icc 0 1) 0 s) := by
  let v := variationOnFromTo γ (Icc 0 1) 0; let s₁ := v (min a b); let s₂ := v (max a b)
  have hsub : Icc (min a b) (max a b) ⊆ Icc 0 1 := uIcc_subset_Icc ha hb
  have hbv : BoundedVariationOn γ (Icc (min a b) (max a b)) :=
    ne_top_of_le_ne_top hγ.2 (eVariationOn.mono γ hsub)
  have hcont : ContinuousOn γ (Icc (min a b) (max a b)) := hγ.1.mono hsub
  have hlen : (eVariationOn γ (Icc (min a b) (max a b))).toReal = s₂ - s₁ := by
    simpa [s₁, s₂, v, eVariationOn_affineSubcurve_eq, uIcc] using
      hγ.toReal_eVariationOn_affineSubcurve_eq ha hb
  have hshift : ∀ u ∈ Icc (0 : ℝ) (s₂ - s₁),
      naturalParameterization γ (Icc (min a b) (max a b)) (min a b) u =
        naturalParameterization γ (Icc 0 1) 0 (s₁ + u) := fun u hu ↦ by
    obtain ⟨t, ht, rfl⟩ : u ∈ variationOnFromTo γ (Icc (min a b) (max a b)) (min a b) ''
        Icc (min a b) (max a b) := by
      rw [hbv.image_variationOnFromTo_Icc hcont min_le_max, hlen]; exact hu
    have hadd : s₁ + variationOnFromTo γ (Icc (min a b) (max a b)) (min a b) t =
        variationOnFromTo γ (Icc 0 1) 0 t := by
      change variationOnFromTo γ (Icc 0 1) 0 (min a b) + _ = _
      rw [variationOnFromTo.eq_of_le _ _ ht.1,
        inter_eq_self_of_subset_right (Icc_subset_Icc_right ht.2),
        ← inter_eq_self_of_subset_right (s := Icc 0 1) ((Icc_subset_Icc_right ht.2).trans hsub),
        ← variationOnFromTo.eq_of_le _ _ ht.1,
        variationOnFromTo.add hγ.2.locallyBoundedVariationOn ⟨le_rfl, zero_le_one⟩
          (hsub ⟨le_rfl, min_le_max⟩) (hsub ht)]
    rw [hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
        ⟨le_rfl, min_le_max⟩ ht, hadd, hγ.naturalParameterization_variationOnFromTo (hsub ht)]
  have hcomp_eq : curveELIntegral ρ (affineSubcurve γ a b) =
      ∫⁻ u in Icc (0 : ℝ) (eVariationOn γ (Icc (min a b) (max a b))).toReal,
        ρ (naturalParameterization γ (Icc (min a b) (max a b)) (min a b) u) := by
    change curveELIntegral ρ (γ ∘ AffineMap.lineMap (k := ℝ) a b) = _
    rcases le_total a b with hab | hba
    · exact MeasureTheory.curveELIntegral_comp_of_monotoneOn hbv hcont
        (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
        (fun _ _ _ _ hxy ↦ by simp only [AffineMap.lineMap_apply_ring']; nlinarith)
        (by simp [min_eq_left hab]) (by simp [max_eq_right hab])
    · exact MeasureTheory.curveELIntegral_comp_of_antitoneOn hbv hcont
        (AffineMap.lineMap_continuous (R := ℝ)).continuousOn
        (fun _ _ _ _ hxy ↦ by simp only [AffineMap.lineMap_apply_ring']; nlinarith)
        (by simp [max_eq_left hba]) (by simp [min_eq_right hba])
  rw [hcomp_eq, hlen]
  refine (setLIntegral_congr_fun measurableSet_Icc fun u hu ↦ congrArg ρ (hshift u hu)).trans ?_
  simpa only [preimage_const_add_Icc, sub_self] using
    (measurePreserving_add_left volume s₁).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft s₁) (fun s ↦ ρ (naturalParameterization γ (Icc 0 1) 0 s))
      (Icc s₁ s₂)

/-- Subcurve monotonicity for extended-real density arc-length line integrals. -/
theorem _root_.Metric.IsRectifiableCurve.curveELIntegral_affineSubcurve_le
    (hγ : IsRectifiableCurve γ) (ρ : X → ℝ≥0∞) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : curveELIntegral ρ (affineSubcurve γ a b) ≤ curveELIntegral ρ γ := by
  rw [hγ.curveELIntegral_affineSubcurve_eq ρ ha hb, hγ.curveELIntegral_eq]
  have hmin : min a b ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc ha hb) ⟨le_rfl, min_le_max⟩
  have hmax : max a b ∈ Icc (0 : ℝ) 1 := (uIcc_subset_Icc ha hb) ⟨min_le_max, le_rfl⟩
  exact lintegral_mono_set (Icc_subset_Icc
    (by simpa [variationOnFromTo.self] using
      hγ.monotoneOn_variationOnFromTo ⟨le_rfl, zero_le_one⟩ hmin hmin.1)
    (by simpa [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self] using
      hγ.monotoneOn_variationOnFromTo hmax ⟨zero_le_one, le_rfl⟩ hmax.2))

/-- Subcurve formula for real-density arc-length line integrals on a metric space. -/
theorem _root_.Metric.IsRectifiableCurve.curveLIntegral_affineSubcurve_eq
    (hγ : IsRectifiableCurve γ) (ρ : X → ℝ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : curveLIntegral ρ (affineSubcurve γ a b) =
      ∫⁻ s in Icc (variationOnFromTo γ (Icc 0 1) 0 (min a b))
          (variationOnFromTo γ (Icc 0 1) 0 (max a b)),
        ENNReal.ofReal (ρ (naturalParameterization γ (Icc 0 1) 0 s)) :=
  hγ.curveELIntegral_affineSubcurve_eq (fun x ↦ ENNReal.ofReal (ρ x)) ha hb

/-- Subcurve monotonicity for real-density arc-length line integrals on a metric space. -/
theorem _root_.Metric.IsRectifiableCurve.curveLIntegral_affineSubcurve_le
    (hγ : IsRectifiableCurve γ) (ρ : X → ℝ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : curveLIntegral ρ (affineSubcurve γ a b) ≤ curveLIntegral ρ γ :=
  hγ.curveELIntegral_affineSubcurve_le (fun x ↦ ENNReal.ofReal (ρ x)) ha hb

end MetricLineIntegral
section ParametricLineIntegral
variable {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}

private lemma lintegral_comp_lineMap_Icc (a b : ℝ) (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Icc (0 : ℝ) 1, g (AffineMap.lineMap a b t) * ENNReal.ofReal |b - a| =
      ∫⁻ s in uIcc a b, g s := by
  rcases eq_or_ne b a with rfl | hab; · simp [Measure.restrict_singleton]
  · have hne : b - a ≠ 0 := sub_ne_zero.mpr hab
    have hp : 0 < |b - a| := abs_pos.mpr hne
    have hline : ∀ t : ℝ, AffineMap.lineMap a b t = (b - a) * t + a := fun t ↦ by
      rw [AffineMap.lineMap_apply_ring']; ring
    have haff := TauCeti.setLIntegral_comp_mul_add_uIoc g hne a 0 1
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, uIoc,
      min_eq_left (zero_le_one : (0 : ℝ) ≤ 1), max_eq_right (zero_le_one : (0 : ℝ) ≤ 1),
      restrict_Ioc_eq_restrict_Icc] at haff
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    simp_rw [hline]
    rw [haff, mul_right_comm, abs_inv, ← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_mul, uIcc]

/-- An absolutely continuous curve $\gamma : \mathbb{R} \to \mathbb{R}^n$ on $\mathrm{uIcc}(a, b)$
is differentiable almost everywhere on $\mathrm{uIcc}(a, b)$. -/
theorem ae_differentiableAt_of_absolutelyContinuousOnInterval
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ∀ᵐ t : ℝ, t ∈ uIcc a b → DifferentiableAt ℝ γ t :=
  hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc

/-- Every map $\gamma : \mathbb{R} \to \mathbb{R}^n$ absolutely continuous on $[0, 1]$ is
rectifiable on $[0, 1]$. -/
theorem isRectifiableCurve_of_absolutelyContinuousOnInterval
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) : IsRectifiableCurve γ :=
  ⟨uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hγ.continuousOn,
    uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hγ.boundedVariationOn⟩

/-- Parametric arc-length change-of-variables formula on $[a, b]$ ($a \le b$) in $\mathbb{R}^n$. -/
theorem lintegral_naturalParameterization_eq_of_absolutelyContinuousOnInterval (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    ∫⁻ s in Icc (0 : ℝ) (eVariationOn γ (Icc a b)).toReal,
        ρ (naturalParameterization γ (Icc a b) a s) =
      ∫⁻ t in Icc a b, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ := by
  have hbv : BoundedVariationOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.boundedVariationOn
  have hcont : ContinuousOn γ (Icc a b) := uIcc_of_le hab ▸ hγ.continuousOn
  have hs_ac : AbsolutelyContinuousOnInterval (variationOnFromTo γ (Icc a b) a) a b :=
    uIcc_of_le hab ▸ hγ.absolutelyContinuousOnInterval_variationOnFromTo
  let s := variationOnFromTo γ (Icc a b) a; let L := (eVariationOn γ (Icc a b)).toReal
  have hmono := variationOnFromTo.monotoneOn hbv.locallyBoundedVariationOn (left_mem_Icc.mpr hab)
  have hs_eq : EqOn s (fun u ↦ ∫ τ in a..u, ‖deriv γ τ‖) (Icc a b) := fun u hu ↦ by
    have hsub : uIcc a u ⊆ uIcc a b := uIcc_of_le hu.1 ▸ uIcc_of_le hab ▸ Icc_subset_Icc_right hu.2
    rw [show s u = (eVariationOn γ (Icc a u)).toReal by
        dsimp only [s]
        rw [variationOnFromTo.eq_of_le _ _ hu.1,
          inter_eq_self_of_subset_right (Icc_subset_Icc_right hu.2)],
      ← uIcc_of_le hu.1, ← (hγ.mono hsub).integral_norm_deriv_eq_eVariationOn_toReal hu.1]
  have hnull : volume {t ∈ Ioo a b | ¬ HasDerivAt s ‖deriv γ t‖ t} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hγ.intervalIntegrable_deriv_of_finiteDimensional.norm.ae_hasDerivAt_integral]
      with t ht ⟨hm, hn⟩
    exact hn ((ht (uIcc_of_le hab ▸ ⟨hm.1.le, hm.2.le⟩) a left_mem_uIcc).congr_of_eventuallyEq
      (eventually_of_mem (Icc_mem_nhds hm.1 hm.2) hs_eq))
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let D : Set ℝ := Ioo a b \ N; have hD_meas : MeasurableSet D := measurableSet_Ioo.diff hN_meas
  have hD_sub : D ⊆ Icc a b := sdiff_subset.trans Ioo_subset_Icc_self
  have hD_ae : (D : Set ℝ) =ᵐ[volume] Icc a b :=
    (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right hN_zero)).trans Ioo_ae_eq_Icc
  have hD_has : ∀ t ∈ D, HasDerivAt s ‖deriv γ t‖ t := fun t ht ↦
    not_not.mp fun h ↦ ht.2 (hN_sub ⟨ht.1, h⟩)
  have hD_diff : ∀ t ∈ D, HasDerivWithinAt s (deriv s t) D t := fun t ht ↦
    (hD_has t ht).differentiableAt.hasDerivAt.hasDerivWithinAt
  have hD_eq : ∀ t ∈ D, deriv s t = ‖deriv γ t‖ := fun t ht ↦ (hD_has t ht).deriv
  have hs_ftc : ∫ t in a..b, deriv s t = L := by
    simpa [s, L, variationOnFromTo.self, variationOnFromTo.eq_of_le _ _ hab] using
      hs_ac.integral_deriv_eq_sub
  have hs_int : IntegrableOn (deriv s) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hs_ac.intervalIntegrable_deriv
  have hs_nn : 0 ≤ᵐ[volume.restrict (Icc a b)] deriv s := by
    rw [← Measure.restrict_congr_set hD_ae, EventuallyLE, ae_restrict_iff' hD_meas]
    exact .of_forall fun t ht ↦ (hD_eq t ht).symm ▸ norm_nonneg _
  have hvol_D : volume (s '' D) = ENNReal.ofReal L := by
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hD_meas hD_diff (hmono.mono hD_sub),
      Measure.restrict_congr_set hD_ae, ← ofReal_integral_eq_lintegral_ofReal hs_int hs_nn,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, hs_ftc]
  have himg_sub : s '' D ⊆ Icc 0 L :=
    (image_mono hD_sub).trans (hbv.image_variationOnFromTo_Icc hcont hab).le
  have himg_ae : (s '' D : Set ℝ) =ᵐ[volume] Icc 0 L :=
    ae_eq_set.mpr ⟨measure_mono_null (fun x hx ↦ hx.2 (himg_sub hx.1)) measure_empty, by
      rw [measure_sdiff himg_sub (hD_meas.image_of_monotoneOn (hmono.mono hD_sub)).nullMeasurableSet
        (hvol_D ▸ ENNReal.ofReal_ne_top), Real.volume_Icc, sub_zero, hvol_D, tsub_self]⟩
  rw [← Measure.restrict_congr_set himg_ae,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hD_meas hD_diff (hmono.mono hD_sub),
    ← Measure.restrict_congr_set hD_ae]
  exact setLIntegral_congr_fun hD_meas fun t ht ↦ by
    rw [hD_eq t ht, hbv.locallyBoundedVariationOn.naturalParameterization_variationOnFromTo
      (left_mem_Icc.mpr hab) (hD_sub ht), mul_comm]

/-- Parametric formula for `MeasureTheory.curveELIntegral` along an absolutely continuous curve. -/
theorem curveELIntegral_eq_of_absolutelyContinuousOnInterval
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    curveELIntegral ρ γ = ∫⁻ t in Icc (0 : ℝ) 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ :=
  ((isRectifiableCurve_of_absolutelyContinuousOnInterval hγ).curveELIntegral_eq ρ).trans
    (lintegral_naturalParameterization_eq_of_absolutelyContinuousOnInterval zero_le_one hγ ρ)

/-- Parametric formula for `MeasureTheory.curveLIntegral` along an absolutely continuous curve. -/
theorem curveLIntegral_eq_of_absolutelyContinuousOnInterval
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    curveLIntegral ρ γ = ∫⁻ t in Icc 0 1, ENNReal.ofReal (ρ (γ t)) * ENNReal.ofReal ‖deriv γ t‖ :=
  curveELIntegral_eq_of_absolutelyContinuousOnInterval hγ (fun x ↦ ENNReal.ofReal (ρ x))

/-- Speed-integral formula $V_{[0, 1]}(\gamma) = \int_{[0, 1]} \|\gamma'(t)\| \, dt$. -/
theorem eVariationOn_eq_lintegral_norm_deriv_of_absolutelyContinuousOnInterval
    (hγ : AbsolutelyContinuousOnInterval γ 0 1) :
    eVariationOn γ (Icc 0 1) = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv γ t‖ := by
  simpa only [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1), uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    restrict_Ioc_eq_restrict_Icc, ofReal_norm] using
    hγ.eVariationOn_eq_lintegral_enorm_deriv

/-- Every curve continuous on $[0, 1]$ and differentiable on $(0, 1)$ with finite speed integral is
absolutely continuous on $[0, 1]$. -/
theorem absolutelyContinuousOnInterval_of_differentiableOn (hcont : ContinuousOn γ (Icc 0 1))
    (hdiff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t)
    (hlen : (∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv γ t‖) < ⊤) :
    AbsolutelyContinuousOnInterval γ 0 1 := by
  have hint : IntervalIntegrable (deriv γ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ⟨aestronglyMeasurable_deriv γ _,
        show (∫⁻ t in Icc (0 : ℝ) 1, ‖deriv γ t‖ₑ) < ⊤ by simpa only [ofReal_norm] using hlen⟩
  exact (uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hcont
    |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable countable_empty
      (fun t ht ↦ (hdiff t (by simpa [min_eq_left zero_le_one, max_eq_right zero_le_one] using
        ht.1)).hasDerivAt) hint)

/-- Interior differentiability with finite speed integral implies rectifiability on $[0, 1]$. -/
theorem isRectifiableCurve_of_differentiableOn (hcont : ContinuousOn γ (Icc 0 1))
    (hdiff : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ γ t)
    (hlen : (∫⁻ t in Icc 0 1, ENNReal.ofReal ‖deriv γ t‖) < ⊤) : IsRectifiableCurve γ :=
  isRectifiableCurve_of_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_of_differentiableOn hcont hdiff hlen)

/-- Parametric formula for `MeasureTheory.curveELIntegral` under interior differentiability. -/
theorem curveELIntegral_eq_of_differentiableOn (hcont : ContinuousOn γ (Icc 0 1))
    (hdiff : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ γ t)
    (hlen : (∫⁻ t in Icc 0 1, ENNReal.ofReal ‖deriv γ t‖) < ⊤)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    curveELIntegral ρ γ = ∫⁻ t in Icc 0 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ :=
  curveELIntegral_eq_of_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_of_differentiableOn hcont hdiff hlen) ρ

/-- Parametric formula for `MeasureTheory.curveLIntegral` under interior differentiability. -/
theorem curveLIntegral_eq_of_differentiableOn (hcont : ContinuousOn γ (Icc 0 1))
    (hdiff : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ γ t)
    (hlen : (∫⁻ t in Icc 0 1, ENNReal.ofReal ‖deriv γ t‖) < ⊤) (ρ : EuclideanSpace ℝ (Fin n) → ℝ) :
    curveLIntegral ρ γ = ∫⁻ t in Icc 0 1, ENNReal.ofReal (ρ (γ t)) * ENNReal.ofReal ‖deriv γ t‖ :=
  curveELIntegral_eq_of_differentiableOn hcont hdiff hlen (fun x ↦ ENNReal.ofReal (ρ x))

private lemma norm_deriv_affineSubcurve_eq (γ : ℝ → EuclideanSpace ℝ (Fin n)) (a b t : ℝ) :
    ‖deriv (affineSubcurve γ a b) t‖ = |b - a| * ‖deriv γ (AffineMap.lineMap a b t)‖ := by
  have hfun : affineSubcurve γ a b = fun s ↦ (fun u ↦ γ (a + u)) ((b - a) * s) := funext fun s ↦ by
    rw [affineSubcurve_apply, AffineMap.lineMap_apply_ring']; exact congrArg γ (by ring)
  rw [hfun, deriv_comp_mul_left (b - a) (fun u ↦ γ (a + u)) t,
    deriv_comp_const_add γ a ((b - a) * t),
    show a + (b - a) * t = AffineMap.lineMap a b t by rw [AffineMap.lineMap_apply_ring']; ring,
    norm_smul, Real.norm_eq_abs]

/-- Absolute continuity of $\gamma_{[a, b]}$ under interior differentiability on $\mathrm{uIoo}$. -/
theorem absolutelyContinuousOnInterval_affineSubcurve_of_differentiableOn
    (hcont : ContinuousOn γ (uIcc a b)) (hdiff : ∀ s ∈ uIoo a b, DifferentiableAt ℝ γ s)
    (hlen : (∫⁻ s in uIcc a b, ENNReal.ofReal ‖deriv γ s‖) < ⊤) :
    AbsolutelyContinuousOnInterval (affineSubcurve γ a b) 0 1 := by
  rcases eq_or_ne b a with rfl | hab
  · simpa using (LipschitzWith.const (γ b)).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hsub_cont : ContinuousOn (affineSubcurve γ a b) (Icc 0 1) :=
      hcont.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn fun _ ht ↦
        segment_eq_uIcc a b ▸ lineMap_mem_segment ℝ a b ht
    have hsub_diff : ∀ t ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (affineSubcurve γ a b) t := fun t ht ↦
      (hdiff _ (by rw [uIoo, ← openSegment_eq_Ioo' (Ne.symm hab)]
                   exact lineMap_mem_openSegment ℝ a b ht)).comp t <| by
        rw [show (AffineMap.lineMap (k := ℝ) a b : ℝ → ℝ) = fun s ↦ s * (b - a) + a from
          funext (AffineMap.lineMap_apply_ring' a b)]
        exact (differentiableAt_id.mul_const (b - a)).add_const a
    have hsub_len : (∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal ‖deriv (affineSubcurve γ a b) t‖) < ⊤ := by
      simp_rw [norm_deriv_affineSubcurve_eq, ENNReal.ofReal_mul (abs_nonneg _),
        mul_comm (ENNReal.ofReal |b - a|)]
      rwa [lintegral_comp_lineMap_Icc a b (fun s ↦ ENNReal.ofReal ‖deriv γ s‖)]
    exact absolutelyContinuousOnInterval_of_differentiableOn hsub_cont hsub_diff hsub_len

/-- Rectifiability of $\gamma_{[a, b]}$ under interior differentiability on $\mathrm{uIoo}$. -/
theorem isRectifiableCurve_affineSubcurve_of_differentiableOn (hcont : ContinuousOn γ (uIcc a b))
    (hdiff : ∀ s ∈ uIoo a b, DifferentiableAt ℝ γ s)
    (hlen : (∫⁻ s in uIcc a b, ENNReal.ofReal ‖deriv γ s‖) < ⊤) :
    IsRectifiableCurve (affineSubcurve γ a b) :=
  isRectifiableCurve_of_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_affineSubcurve_of_differentiableOn hcont hdiff hlen)

/-- Parametric subcurve formula for `MeasureTheory.curveELIntegral` on $\mathrm{uIcc}(a, b)$. -/
theorem curveELIntegral_affineSubcurve_eq_of_differentiableOn (hcont : ContinuousOn γ (uIcc a b))
    (hdiff : ∀ s ∈ uIoo a b, DifferentiableAt ℝ γ s)
    (hlen : (∫⁻ s in uIcc a b, ENNReal.ofReal ‖deriv γ s‖) < ⊤)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : curveELIntegral ρ (affineSubcurve γ a b) =
      ∫⁻ s in uIcc a b, ρ (γ s) * ENNReal.ofReal ‖deriv γ s‖ := by
  rw [curveELIntegral_eq_of_absolutelyContinuousOnInterval
    (absolutelyContinuousOnInterval_affineSubcurve_of_differentiableOn hcont hdiff hlen) ρ]
  have hcongr : ∀ t : ℝ, ρ (affineSubcurve γ a b t) *
      ENNReal.ofReal ‖deriv (affineSubcurve γ a b) t‖ =
      (ρ (γ (AffineMap.lineMap a b t)) *
        ENNReal.ofReal ‖deriv γ (AffineMap.lineMap a b t)‖) * ENNReal.ofReal |b - a| := fun t ↦ by
    rw [norm_deriv_affineSubcurve_eq, ENNReal.ofReal_mul (abs_nonneg _), affineSubcurve_apply]
    ac_rfl
  simp_rw [hcongr]
  exact lintegral_comp_lineMap_Icc a b (fun s ↦ ρ (γ s) * ENNReal.ofReal ‖deriv γ s‖)

/-- Parametric subcurve formula for `MeasureTheory.curveLIntegral` on $\mathrm{uIcc}(a, b)$. -/
theorem curveLIntegral_affineSubcurve_eq_of_differentiableOn (hcont : ContinuousOn γ (uIcc a b))
    (hdiff : ∀ s ∈ uIoo a b, DifferentiableAt ℝ γ s)
    (hlen : (∫⁻ s in uIcc a b, ENNReal.ofReal ‖deriv γ s‖) < ⊤)
    (ρ : EuclideanSpace ℝ (Fin n) → ℝ) : curveLIntegral ρ (affineSubcurve γ a b) =
      ∫⁻ s in uIcc a b, ENNReal.ofReal (ρ (γ s)) * ENNReal.ofReal ‖deriv γ s‖ :=
  curveELIntegral_affineSubcurve_eq_of_differentiableOn hcont hdiff hlen
    (fun x ↦ ENNReal.ofReal (ρ x))

/-- Bridge to `TauCeti.densityLength` when $\rho \ge 0$ along $\gamma$ on $\mathrm{uIcc}(a, b)$. -/
theorem curveLIntegral_affineSubcurve_eq_ofReal_densityLength (hcont : ContinuousOn γ (uIcc a b))
    (hdiff : ∀ s ∈ uIoo a b, DifferentiableAt ℝ γ s)
    (hlen : (∫⁻ s in uIcc a b, ENNReal.ofReal ‖deriv γ s‖) < ⊤)
    {ρ : EuclideanSpace ℝ (Fin n) → ℝ} (hρ : ∀ s ∈ uIcc a b, 0 ≤ ρ (γ s))
    (hint : IntegrableOn (fun s ↦ ρ (γ s) * ‖deriv γ s‖) (uIcc a b)) :
    curveLIntegral ρ (affineSubcurve γ a b) = ENNReal.ofReal (TauCeti.densityLength ρ γ a b) := by
  have hnn := ae_restrict_of_forall_mem (μ := volume) measurableSet_uIcc fun s hs ↦
    mul_nonneg (hρ s hs) (norm_nonneg (deriv γ s))
  rw [curveLIntegral_affineSubcurve_eq_of_differentiableOn hcont hdiff hlen ρ,
    TauCeti.densityLength_def, ofReal_integral_eq_lintegral_ofReal hint hnn]
  exact setLIntegral_congr_fun measurableSet_uIcc fun s hs ↦ (ENNReal.ofReal_mul (hρ s hs)).symm

end ParametricLineIntegral
end MeasureTheory

module

public import PaperLib.Analysis.Quasiconformal.LinearDilatation
public import PaperLib.Analysis.Quasiconformal.Modulus

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Geometric $K$-Quasiconformal Mappings and Diffeomorphism Modulus Quasi-Invariance

This module develops Väisälä's geometric theory of $K$-quasiconformal mappings between open subsets
of $\mathbb{R}^n$ (J. Väisälä, *Lectures on $n$-Dimensional Quasiconformal Mappings*, §§13–15). We
introduce curve families supported in a subset and pushforward curve families under arbitrary maps,
establish $[0, 1]$-restriction invariance of admissible densities and conformal modulus,
define geometric $K$-quasiconformal and quasiconformal mappings via two-sided conformal modulus
bounds, prove their groupoid closure laws, open-subdomain restriction, and connecting-curve
transport, and establish the $C^1$ diffeomorphism outer-dilatation modulus inequality,
analytic-to-geometric quasiconformality, and conformal modulus invariance of Euclidean similarities
and spherical inversions.

## Main declarations

- `Metric.IsCurveFamilySupportedIn`, `Metric.pushforwardCurveFamily`,
  `Metric.image_domRestrict_Icc_pushforwardCurveFamily_connectingCurves`,
  `Metric.pushforwardCurveFamily_connectingCurves_homeomorph`: curve families supported in a subset,
  pushforward curve families $f_*(\Gamma)$, and connecting-curve transport.
- `MeasureTheory.admissibleDensities_eq_of_image_domRestrict_Icc`,
  `MeasureTheory.curvePModulus_eq_of_image_domRestrict_Icc`,
  `MeasureTheory.conformalModulusExt_eq_of_image_domRestrict_Icc`,
  `MeasureTheory.conformalModulusExt_pushforward_congr`,
  `MeasureTheory.conformalModulusExt_pushforward_connectingCurves`: $[0, 1]$-restriction invariance
  and pushforward congruence for curve modulus.
- `MeasureTheory.IsQuasiconformalMapOn`, `MeasureTheory.IsQuasiconformalOn`,
  `MeasureTheory.isQuasiconformalMapOn_iff_exists_homeomorph`: Väisälä's geometric
  $K$-quasiconformal and quasiconformal mappings on open subsets of $\mathbb{R}^n$ and the
  subtype-homeomorphism characterization.
- `MeasureTheory.IsQuasiconformalMapOn.mono_dilatation`, `MeasureTheory.isQuasiconformalMapOn_id`,
  `MeasureTheory.IsQuasiconformalMapOn.invFunOn`, `MeasureTheory.IsQuasiconformalMapOn.of_invOn`,
  `MeasureTheory.IsQuasiconformalMapOn.comp`, `MeasureTheory.IsQuasiconformalMapOn.isOpen_image`,
  `MeasureTheory.IsQuasiconformalMapOn.restrict_open`: groupoid and open-restriction laws.
- `MeasureTheory.conformalModulusExt_le_mul_of_contDiffOn`,
  `MeasureTheory.isQuasiconformalMapOn_of_contDiffOn`,
  `MeasureTheory.isQuasiconformalMapOn_add_continuousLinearEquiv`,
  `MeasureTheory.isQuasiconformalMapOn_similarity`,
  `MeasureTheory.isQuasiconformalMapOn_inversion`,
  `MeasureTheory.conformalModulusExt_pushforward_similarity`,
  `MeasureTheory.conformalModulusExt_pushforward_inversion`: $C^1$ diffeomorphism quasi-invariance
  and conformal invariance of similarities and spherical inversions.

## References

* Jack Burkart, Alastair N. Fletcher, Daniel A. Nicks, *Interpolating quasiregular power
  mappings*, arXiv:2411.10190 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open PaperLib.MeasureTheory
open scoped ENNReal Topology

namespace Metric

section SupportedAndPushforward

/-- A curve family $\Gamma$ in $X$ is supported in $U \subseteq X$ if $\gamma([0, 1]) \subseteq U$
for every $\gamma \in \Gamma$. -/
def IsCurveFamilySupportedIn {X : Type*} (U : Set X) (Γ : Set (ℝ → X)) : Prop :=
  ∀ γ ∈ Γ, Set.MapsTo γ (Icc 0 1) U

/-- Definitional equation for `Metric.IsCurveFamilySupportedIn`. -/
lemma isCurveFamilySupportedIn_def {X : Type*} (U : Set X) (Γ : Set (ℝ → X)) :
    IsCurveFamilySupportedIn U Γ = ∀ γ ∈ Γ, Set.MapsTo γ (Icc 0 1) U := rfl

/-- Characterization of `Metric.IsCurveFamilySupportedIn`. -/
@[simp, grind =] lemma isCurveFamilySupportedIn_iff {X : Type*} {U : Set X} {Γ : Set (ℝ → X)} :
    IsCurveFamilySupportedIn U Γ ↔ ∀ γ ∈ Γ, Set.MapsTo γ (Icc 0 1) U := Iff.rfl

/-- The empty curve family is supported in every subset $U \subseteq X$. -/
lemma isCurveFamilySupportedIn_empty {X : Type*} (U : Set X) :
    IsCurveFamilySupportedIn U (∅ : Set (ℝ → X)) := fun _ ↦ False.elim

/-- Every curve family in $X$ is supported in `Set.univ`. -/
lemma isCurveFamilySupportedIn_univ {X : Type*} (Γ : Set (ℝ → X)) :
    IsCurveFamilySupportedIn (univ : Set X) Γ := fun _ _ _ _ ↦ trivial

/-- Enlarging the ambient subset preserves `Metric.IsCurveFamilySupportedIn`. -/
theorem IsCurveFamilySupportedIn.mono_set {X : Type*} {U₁ U₂ : Set X} {Γ : Set (ℝ → X)}
    (hU : U₁ ⊆ U₂) (hΓ : IsCurveFamilySupportedIn U₁ Γ) : IsCurveFamilySupportedIn U₂ Γ :=
  fun γ hγ ↦ (hΓ γ hγ).mono_right hU

/-- Restricting to a smaller curve family preserves `Metric.IsCurveFamilySupportedIn`. -/
theorem IsCurveFamilySupportedIn.mono_family {X : Type*} {U : Set X} {Γ₁ Γ₂ : Set (ℝ → X)}
    (hsub : Γ₁ ⊆ Γ₂) (hΓ : IsCurveFamilySupportedIn U Γ₂) : IsCurveFamilySupportedIn U Γ₁ :=
  fun γ hγ ↦ hΓ γ (hsub hγ)

/-- Nontrivial positive witness on $\mathbb{R}$ for `Metric.IsCurveFamilySupportedIn`. -/
theorem exists_isCurveFamilySupportedIn_real :
    ∃ (U : Set ℝ) (Γ : Set (ℝ → ℝ)), Γ.Nonempty ∧ U ≠ univ ∧ IsCurveFamilySupportedIn U Γ :=
  ⟨Icc 0 1, {id}, ⟨id, mem_singleton id⟩, fun h ↦ by
      have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 1 := h.symm ▸ mem_univ (2 : ℝ)
      linarith [h2.2],
    fun γ hγ _ ht ↦ mem_singleton_iff.mp hγ ▸ ht⟩

/-- Nontrivial negative witness on $\mathbb{R}$ for `Metric.IsCurveFamilySupportedIn`. -/
theorem exists_not_isCurveFamilySupportedIn_real :
    ∃ (U : Set ℝ) (Γ : Set (ℝ → ℝ)), U.Nonempty ∧ Γ.Nonempty ∧ ¬ IsCurveFamilySupportedIn U Γ :=
  ⟨{0}, {id}, ⟨0, rfl⟩, ⟨id, mem_singleton id⟩, fun h ↦
    one_ne_zero (mem_singleton_iff.mp (h id (mem_singleton id) ⟨zero_le_one, le_rfl⟩))⟩

/-- Pushforward curve family $f_*(\Gamma) = \{f \circ \gamma : \gamma \in \Gamma\}$. -/
def pushforwardCurveFamily {X Y : Type*} (f : X → Y) (Γ : Set (ℝ → X)) : Set (ℝ → Y) :=
  (f ∘ ·) '' Γ

/-- Definitional equation for `Metric.pushforwardCurveFamily`. -/
lemma pushforwardCurveFamily_def {X Y : Type*} (f : X → Y) (Γ : Set (ℝ → X)) :
    pushforwardCurveFamily f Γ = (f ∘ ·) '' Γ := rfl

/-- Membership characterization for `Metric.pushforwardCurveFamily`. -/
@[simp, grind =] lemma mem_pushforwardCurveFamily_iff {X Y : Type*} {f : X → Y}
    {Γ : Set (ℝ → X)} {δ : ℝ → Y} :
    δ ∈ pushforwardCurveFamily f Γ ↔ ∃ γ ∈ Γ, f ∘ γ = δ := Iff.rfl

/-- Pushing forward the empty curve family yields the empty curve family. -/
@[simp] lemma pushforwardCurveFamily_empty {X Y : Type*} (f : X → Y) :
    pushforwardCurveFamily f (∅ : Set (ℝ → X)) = ∅ := image_empty _

/-- Pushing forward a curve family along the identity map leaves it unchanged. -/
@[simp] lemma pushforwardCurveFamily_id {X : Type*} (Γ : Set (ℝ → X)) :
    pushforwardCurveFamily (id : X → X) Γ = Γ := by simp [pushforwardCurveFamily_def]

/-- Functoriality $(g \circ f)_*(\Gamma) = g_*(f_*(\Gamma))$ of `Metric.pushforwardCurveFamily`. -/
theorem pushforwardCurveFamily_comp {X Y Z : Type*} (g : Y → Z) (f : X → Y) (Γ : Set (ℝ → X)) :
    pushforwardCurveFamily (g ∘ f) Γ = pushforwardCurveFamily g (pushforwardCurveFamily f Γ) := by
  ext δ; simp only [mem_pushforwardCurveFamily_iff, exists_exists_and_eq_and, Function.comp_assoc]

/-- Global pushforward congruence when every curve in $\Gamma$ maps all of $\mathbb{R}$ into $U$. -/
theorem pushforwardCurveFamily_congr_of_mapsTo_univ {X Y : Type*} {f g : X → Y} {U : Set X}
    {Γ : Set (ℝ → X)} (hfg : EqOn f g U) (hΓ : ∀ γ ∈ Γ, range γ ⊆ U) :
    pushforwardCurveFamily f Γ = pushforwardCurveFamily g Γ :=
  image_congr fun γ hγ ↦ funext fun t ↦ hfg (hΓ γ hγ (mem_range_self t))

/-- On $[0, 1]$, two maps agreeing on $U$ induce identical restricted pushforward curve families
for any curve family $\Gamma$ supported in $U$. -/
theorem image_domRestrict_Icc_pushforwardCurveFamily_congr {X Y : Type*} {f g : X → Y} {U : Set X}
    {Γ : Set (ℝ → X)} (hfg : EqOn f g U) (hΓ : IsCurveFamilySupportedIn U Γ) :
    (Icc (0 : ℝ) 1).domRestrict '' pushforwardCurveFamily f Γ =
      (Icc (0 : ℝ) 1).domRestrict '' pushforwardCurveFamily g Γ := by
  rw [pushforwardCurveFamily_def, pushforwardCurveFamily_def, image_image, image_image]
  exact image_congr fun γ hγ ↦ funext fun t ↦ hfg (hΓ γ hγ t.property)

/-- Pushing forward a curve family supported in $U$ along $f : U \to V$ yields a curve family
supported in $V$. -/
theorem IsCurveFamilySupportedIn.pushforward {X Y : Type*} {f : X → Y} {U : Set X} {V : Set Y}
    {Γ : Set (ℝ → X)} (hf : MapsTo f U V) (hΓ : IsCurveFamilySupportedIn U Γ) :
    IsCurveFamilySupportedIn V (pushforwardCurveFamily f Γ) := by
  rintro _ ⟨γ, hγ, rfl⟩; exact hf.comp (hΓ γ hγ)

end SupportedAndPushforward

section ConnectingCurveTransport
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If $E, F, D \subseteq U$, then $\Gamma(E, F, D)$ is supported in $U$. -/
theorem isCurveFamilySupportedIn_connectingCurves {E F D U : Set X}
    (hE : E ⊆ U) (hF : F ⊆ U) (hD : D ⊆ U) :
    IsCurveFamilySupportedIn U (connectingCurves E F D) := by
  intro γ hγ t ht
  rcases mem_connectingCurves_iff.mp hγ with ⟨_, h0, h1, hint⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h0t; · exact hE h0
  rcases eq_or_lt_of_le ht.2 with rfl | ht1 <;> [exact hF h1; exact hD (hint t ⟨h0t, ht1⟩)]

/-- Forward inclusion $f_*(\Gamma(E, F, D)) \subseteq \Gamma(f(E), f(F), f(D))$ for a map $f$
continuous on $U$ when $E, F, D \subseteq U$. -/
theorem pushforwardCurveFamily_connectingCurves_subset {f : X → Y} {U E F D : Set X}
    (hcf : ContinuousOn f U) (hE : E ⊆ U) (hF : F ⊆ U) (hD : D ⊆ U) :
    pushforwardCurveFamily f (connectingCurves E F D) ⊆
      connectingCurves (f '' E) (f '' F) (f '' D) := by
  rintro _ ⟨γ, hγ, rfl⟩
  have hsupp := isCurveFamilySupportedIn_connectingCurves hE hF hD γ hγ
  rcases mem_connectingCurves_iff.mp hγ with ⟨hc, h0, h1, hint⟩
  exact mem_connectingCurves_iff.mpr
    ⟨hcf.comp hc hsupp, ⟨γ 0, h0, rfl⟩, ⟨γ 1, h1, rfl⟩, fun t ht ↦ ⟨γ t, hint t ht, rfl⟩⟩

/-- Transport of connecting curve families restricted to $[0, 1]$ under a homeomorphism between
$U \subseteq X$ and $V \subseteq Y$. -/
theorem image_domRestrict_Icc_pushforwardCurveFamily_connectingCurves [Nonempty X] {f : X → Y}
    {U E F D : Set X} {V : Set Y} (hbij : BijOn f U V) (hcf : ContinuousOn f U)
    (hcg : ContinuousOn (Function.invFunOn f U) V) (hE : E ⊆ U) (hF : F ⊆ U) (hD : D ⊆ U) :
    (Icc (0 : ℝ) 1).domRestrict '' pushforwardCurveFamily f (connectingCurves E F D) =
      (Icc (0 : ℝ) 1).domRestrict '' connectingCurves (f '' E) (f '' F) (f '' D) := by
  refine Subset.antisymm
    (image_mono (pushforwardCurveFamily_connectingCurves_subset hcf hE hF hD)) ?_
  have hinv := hbij.invOn_invFunOn
  rintro _ ⟨δ, hδ, rfl⟩
  have hsuppV := isCurveFamilySupportedIn_connectingCurves
    (hbij.mapsTo.mono_left hE).image_subset (hbij.mapsTo.mono_left hF).image_subset
    (hbij.mapsTo.mono_left hD).image_subset δ hδ
  rcases mem_connectingCurves_iff.mp hδ with ⟨hc, ⟨x0, hx0, hδ0⟩, ⟨x1, hx1, hδ1⟩, hint⟩
  let p : ℝ → ℝ := fun t ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hp_cont : Continuous p := continuous_subtypeVal.comp continuous_projIcc
  have hp_maps : MapsTo p (Icc 0 1) (Icc 0 1) :=
    fun t _ ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t).property
  have hp_id : ∀ t ∈ Icc (0 : ℝ) 1, p t = t :=
    fun t ht ↦ congrArg Subtype.val (projIcc_of_mem zero_le_one ht)
  let γ : ℝ → X := fun t ↦ Function.invFunOn f U (δ (p t))
  have hγ_mem : γ ∈ connectingCurves E F D := by
    refine mem_connectingCurves_iff.mpr
      ⟨hcg.comp (hc.comp hp_cont.continuousOn hp_maps) (hsuppV.comp hp_maps),
        ?_, ?_, fun t ht ↦ ?_⟩
    · change Function.invFunOn f U (δ (p 0)) ∈ E
      rwa [hp_id 0 ⟨le_rfl, zero_le_one⟩, ← hδ0, hinv.1 (hE hx0)]
    · change Function.invFunOn f U (δ (p 1)) ∈ F
      rwa [hp_id 1 ⟨zero_le_one, le_rfl⟩, ← hδ1, hinv.1 (hF hx1)]
    · obtain ⟨x, hx, htx⟩ := hint t ht
      change Function.invFunOn f U (δ (p t)) ∈ D
      rwa [hp_id t ⟨ht.1.le, ht.2.le⟩, ← htx, hinv.1 (hD hx)]
  refine ⟨f ∘ γ, ⟨γ, hγ_mem, rfl⟩, ?_⟩
  ext ⟨t, ht⟩
  change f (Function.invFunOn f U (δ (p t))) = δ t
  rw [hp_id t ht, hinv.2 (hsuppV ht)]

/-- Global equality $f_*(\Gamma(E, F, D)) = \Gamma(f(E), f(F), f(D))$ for a global homeomorphism
$f : X \simeq_t Y$. -/
theorem pushforwardCurveFamily_connectingCurves_homeomorph (f : X ≃ₜ Y) (E F D : Set X) :
    pushforwardCurveFamily f (connectingCurves E F D) =
      connectingCurves (f '' E) (f '' F) (f '' D) := by
  refine Subset.antisymm (pushforwardCurveFamily_connectingCurves_subset
    f.continuous.continuousOn (subset_univ E) (subset_univ F) (subset_univ D)) fun δ hδ ↦ ?_
  have hpre : f.symm ∘ δ ∈ connectingCurves (f.symm '' (f '' E))
      (f.symm '' (f '' F)) (f.symm '' (f '' D)) :=
    pushforwardCurveFamily_connectingCurves_subset f.symm.continuous.continuousOn
      (subset_univ _) (subset_univ _) (subset_univ _) ⟨δ, hδ, rfl⟩
  have hs : ∀ S : Set X, f.symm '' (f '' S) ⊆ S := by
    rintro S _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
  exact ⟨f.symm ∘ δ, connectingCurves_mono (hs E) (hs F) (hs D) hpre,
    funext fun t ↦ f.apply_symm_apply (δ t)⟩

end ConnectingCurveTransport

end Metric

namespace MeasureTheory

open Metric

section RestrictionCongruence

/-- Curve families having identical restrictions to $[0, 1]$ share the same admissible densities. -/
theorem admissibleDensities_eq_of_image_domRestrict_Icc {X : Type*} [MetricSpace X]
    [MeasurableSpace X] {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : (Icc (0 : ℝ) 1).domRestrict '' Γ₁ = (Icc (0 : ℝ) 1).domRestrict '' Γ₂) :
    admissibleDensities Γ₁ = admissibleDensities Γ₂ := by
  ext ρ; simp only [mem_admissibleDensities_iff]
  refine ⟨fun ⟨hm, hadm⟩ ↦ ⟨hm, fun γ₂ hγ₂ hr₂ ↦ ?_⟩, fun ⟨hm, hadm⟩ ↦ ⟨hm, fun γ₁ hγ₁ hr₁ ↦ ?_⟩⟩
  · obtain ⟨γ₁, hγ₁, hres⟩ : (Icc (0 : ℝ) 1).domRestrict γ₂ ∈ (Icc (0 : ℝ) 1).domRestrict '' Γ₁ :=
      h.symm ▸ mem_image_of_mem _ hγ₂
    have heq : EqOn γ₁ γ₂ (Icc 0 1) := fun t ht ↦ congrFun hres ⟨t, ht⟩
    exact curveELIntegral_congr ρ heq ▸ hadm γ₁ hγ₁ ((isRectifiableCurve_congr heq).mpr hr₂)
  · obtain ⟨γ₂, hγ₂, hres⟩ : (Icc (0 : ℝ) 1).domRestrict γ₁ ∈ (Icc (0 : ℝ) 1).domRestrict '' Γ₂ :=
      h ▸ mem_image_of_mem _ hγ₁
    have heq : EqOn γ₂ γ₁ (Icc 0 1) := fun t ht ↦ congrFun hres ⟨t, ht⟩
    exact curveELIntegral_congr ρ heq ▸ hadm γ₂ hγ₂ ((isRectifiableCurve_congr heq).mpr hr₁)

/-- Curve families having identical restrictions to $[0, 1]$ have equal $p$-modulus. -/
theorem curvePModulus_eq_of_image_domRestrict_Icc {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (μ : Measure X) (p : ℝ) {Γ₁ Γ₂ : Set (ℝ → X)}
    (h : (Icc (0 : ℝ) 1).domRestrict '' Γ₁ = (Icc (0 : ℝ) 1).domRestrict '' Γ₂) :
    curvePModulus μ p Γ₁ = curvePModulus μ p Γ₂ := by
  rw [curvePModulus_def, curvePModulus_def, admissibleDensities_eq_of_image_domRestrict_Icc h]

/-- Curve families in $\mathbb{R}^n$ having identical restrictions to $[0, 1]$ have equal extended
conformal modulus. -/
theorem conformalModulusExt_eq_of_image_domRestrict_Icc {n : ℕ}
    {Γ₁ Γ₂ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (h : (Icc (0 : ℝ) 1).domRestrict '' Γ₁ = (Icc (0 : ℝ) 1).domRestrict '' Γ₂) :
    conformalModulusExt n Γ₁ = conformalModulusExt n Γ₂ := by
  rw [conformalModulusExt_def, conformalModulusExt_def, conformalPModulusExt_def,
    conformalPModulusExt_def, curvePModulus_eq_of_image_domRestrict_Icc volume (n : ℝ) h]

/-- Congruence of `PaperLib.MeasureTheory.conformalModulusExt` on `Metric.pushforwardCurveFamily`
for maps agreeing on the supporting set $U$. -/
theorem conformalModulusExt_pushforward_congr {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (hfg : EqOn f g U) (hΓ : IsCurveFamilySupportedIn U Γ) :
    conformalModulusExt n (pushforwardCurveFamily f Γ) =
      conformalModulusExt n (pushforwardCurveFamily g Γ) :=
  conformalModulusExt_eq_of_image_domRestrict_Icc
    (image_domRestrict_Icc_pushforwardCurveFamily_congr hfg hΓ)

/-- Transport of `PaperLib.MeasureTheory.curvePModulus` on `Metric.connectingCurves` under a
homeomorphism between subsets $U \subseteq X$ and $V \subseteq Y$. -/
theorem curvePModulus_pushforward_connectingCurves {X Y : Type*} [TopologicalSpace X] [Nonempty X]
    [MetricSpace Y] [MeasurableSpace Y] (μ : Measure Y) (p : ℝ) {f : X → Y}
    {U E F D : Set X} {V : Set Y} (hbij : BijOn f U V) (hcf : ContinuousOn f U)
    (hcg : ContinuousOn (Function.invFunOn f U) V) (hE : E ⊆ U) (hF : F ⊆ U) (hD : D ⊆ U) :
    curvePModulus μ p (pushforwardCurveFamily f (connectingCurves E F D)) =
      curvePModulus μ p (connectingCurves (f '' E) (f '' F) (f '' D)) :=
  curvePModulus_eq_of_image_domRestrict_Icc μ p
    (image_domRestrict_Icc_pushforwardCurveFamily_connectingCurves hbij hcf hcg hE hF hD)

/-- Transport of `PaperLib.MeasureTheory.conformalModulusExt` on `Metric.connectingCurves` under a
homeomorphism between subsets $U, V \subseteq \mathbb{R}^n$. -/
theorem conformalModulusExt_pushforward_connectingCurves {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V E F D : Set (EuclideanSpace ℝ (Fin n))} (hbij : BijOn f U V) (hcf : ContinuousOn f U)
    (hcg : ContinuousOn (Function.invFunOn f U) V) (hE : E ⊆ U) (hF : F ⊆ U) (hD : D ⊆ U) :
    conformalModulusExt n (pushforwardCurveFamily f (connectingCurves E F D)) =
      conformalModulusExt n (connectingCurves (f '' E) (f '' F) (f '' D)) := by
  rw [conformalModulusExt_def, conformalModulusExt_def, conformalPModulusExt_def,
    conformalPModulusExt_def]
  exact curvePModulus_pushforward_connectingCurves volume (n : ℝ) hbij hcf hcg hE hF hD

/-- Transport of the real conformal modulus `PaperLib.MeasureTheory.conformalModulus` on
`Metric.connectingCurves` under a homeomorphism between subsets $U, V \subseteq \mathbb{R}^n$. -/
theorem conformalModulus_pushforward_connectingCurves {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V E F D : Set (EuclideanSpace ℝ (Fin n))} (hbij : BijOn f U V) (hcf : ContinuousOn f U)
    (hcg : ContinuousOn (Function.invFunOn f U) V) (hE : E ⊆ U) (hF : F ⊆ U) (hD : D ⊆ U) :
    conformalModulus n (pushforwardCurveFamily f (connectingCurves E F D)) =
      conformalModulus n (connectingCurves (f '' E) (f '' F) (f '' D)) := by
  rw [conformalModulus_eq_toReal, conformalModulus_eq_toReal,
    conformalModulusExt_pushforward_connectingCurves hbij hcf hcg hE hF hD]

end RestrictionCongruence

section GeometricQuasiconformalDefs

/-- Väisälä's geometric definition of a $K$-quasiconformal mapping of an open set $U \subseteq
\mathbb{R}^n$ onto an open set $V \subseteq \mathbb{R}^n$: $K \ge 1$, $f$ maps $U$
homeomorphically onto $V$, and $M(\Gamma) \le K M(f_*(\Gamma))$ and $M(f_*(\Gamma)) \le K
M(\Gamma)$ hold for every curve family $\Gamma$ supported in $U$. -/
def IsQuasiconformalMapOn {n : ℕ} (K : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U V : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  1 ≤ K ∧ IsOpen U ∧ IsOpen V ∧ Set.BijOn f U V ∧ ContinuousOn f U ∧
    ContinuousOn (Function.invFunOn f U) V ∧
    ∀ Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)), Metric.IsCurveFamilySupportedIn U Γ →
      conformalModulusExt n Γ ≤ ENNReal.ofReal K *
        conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ∧
      conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ≤
        ENNReal.ofReal K * conformalModulusExt n Γ

/-- Definitional equation for `MeasureTheory.IsQuasiconformalMapOn`. -/
lemma isQuasiconformalMapOn_def {n : ℕ} (K : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U V : Set (EuclideanSpace ℝ (Fin n))) :
    IsQuasiconformalMapOn K f U V =
      (1 ≤ K ∧ IsOpen U ∧ IsOpen V ∧ Set.BijOn f U V ∧ ContinuousOn f U ∧
        ContinuousOn (Function.invFunOn f U) V ∧
        ∀ Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)), Metric.IsCurveFamilySupportedIn U Γ →
          conformalModulusExt n Γ ≤ ENNReal.ofReal K *
            conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ∧
          conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ≤
            ENNReal.ofReal K * conformalModulusExt n Γ) := rfl

/-- Characterization of `MeasureTheory.IsQuasiconformalMapOn`. -/
@[simp, grind =] lemma isQuasiconformalMapOn_iff {n : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} :
    IsQuasiconformalMapOn K f U V ↔
      1 ≤ K ∧ IsOpen U ∧ IsOpen V ∧ Set.BijOn f U V ∧ ContinuousOn f U ∧
        ContinuousOn (Function.invFunOn f U) V ∧
        ∀ Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)), Metric.IsCurveFamilySupportedIn U Γ →
          conformalModulusExt n Γ ≤ ENNReal.ofReal K *
            conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ∧
          conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ≤
            ENNReal.ofReal K * conformalModulusExt n Γ := Iff.rfl

/-- `IsQuasiconformalMapOn` depends only on the values of $f$ on $U$. -/
theorem IsQuasiconformalMapOn.congr {n : ℕ} {K : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hfg : EqOn f g U)
    (hf : IsQuasiconformalMapOn K f U V) : IsQuasiconformalMapOn K g U V := by
  rcases hf with ⟨hK, hU, hV, hbij, hcf, hcg, hmod⟩
  have hbij_g : BijOn g U V := hbij.congr hfg
  have hinv_eq : EqOn (Function.invFunOn f U) (Function.invFunOn g U) V := fun y hy ↦ by
    have hxU : Function.invFunOn g U y ∈ U := hbij_g.surjOn.mapsTo_invFunOn hy
    have hfy : f (Function.invFunOn g U y) = y :=
      (hfg hxU).trans (hbij_g.surjOn.rightInvOn_invFunOn hy)
    exact hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) hxU
      ((hbij.surjOn.rightInvOn_invFunOn hy).trans hfy.symm)
  refine ⟨hK, hU, hV, hbij_g, hcf.congr hfg.symm, hcg.congr hinv_eq.symm, fun Γ hΓ ↦ ?_⟩
  rw [← conformalModulusExt_pushforward_congr hfg hΓ]
  exact hmod Γ hΓ

/-- Characterization of `MeasureTheory.IsQuasiconformalMapOn` via an explicit subtype
homeomorphism $h : U \simeq_t V$ representing $f$ on $U$. -/
theorem isQuasiconformalMapOn_iff_exists_homeomorph {n : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} :
    IsQuasiconformalMapOn K f U V ↔
      1 ≤ K ∧ IsOpen U ∧ IsOpen V ∧ (∃ h : U ≃ₜ V, ∀ x : U, (h x : _) = f x) ∧
        ∀ Γ : Set (ℝ → EuclideanSpace ℝ (Fin n)), Metric.IsCurveFamilySupportedIn U Γ →
          conformalModulusExt n Γ ≤ ENNReal.ofReal K *
            conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ∧
          conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) ≤
            ENNReal.ofReal K * conformalModulusExt n Γ := by
  constructor
  · rintro ⟨hK, hU, hV, hbij, hcf, hcg, hmod⟩
    have hinv := hbij.invOn_invFunOn
    refine ⟨hK, hU, hV, ⟨{
      toFun := fun x ↦ ⟨f x, hbij.mapsTo x.property⟩
      invFun := fun y ↦ ⟨Function.invFunOn f U y, hbij.surjOn.mapsTo_invFunOn y.property⟩
      left_inv := fun x ↦ Subtype.ext (hinv.1 x.property)
      right_inv := fun y ↦ Subtype.ext (hinv.2 y.property)
      continuous_toFun := (continuousOn_iff_continuous_domRestrict.mp hcf).subtype_mk _
      continuous_invFun := (continuousOn_iff_continuous_domRestrict.mp hcg).subtype_mk _
    }, fun _ ↦ rfl⟩, hmod⟩
  · rintro ⟨hK, hU, hV, ⟨h, hcoe⟩, hmod⟩
    have hbij : BijOn f U V := by
      refine ⟨fun x hx ↦ hcoe ⟨x, hx⟩ ▸ (h ⟨x, hx⟩).property, fun x₁ hx₁ x₂ hx₂ heq ↦ ?_,
        fun y hy ↦ ⟨h.symm ⟨y, hy⟩, (h.symm ⟨y, hy⟩).property, ?_⟩⟩
      · exact congrArg Subtype.val (h.injective
          (Subtype.ext ((hcoe ⟨x₁, hx₁⟩).trans (heq.trans (hcoe ⟨x₂, hx₂⟩).symm))))
      · rw [← hcoe (h.symm ⟨y, hy⟩), h.apply_symm_apply]
    have hcf : ContinuousOn f U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdom : U.domRestrict f = fun x : U ↦ (h x : EuclideanSpace ℝ (Fin n)) :=
        funext fun x ↦ (hcoe x).symm
      rw [hdom]; exact continuous_subtypeVal.comp h.continuous
    have hcg : ContinuousOn (Function.invFunOn f U) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hdom : V.domRestrict (Function.invFunOn f U) =
          fun y : V ↦ (h.symm y : EuclideanSpace ℝ (Fin n)) := funext fun y ↦ by
        have hy : f (h.symm y) = y := by rw [← hcoe (h.symm y), h.apply_symm_apply]
        have hex : ∃ a ∈ U, f a = (y : EuclideanSpace ℝ (Fin n)) :=
          ⟨h.symm y, (h.symm y).property, hy⟩
        exact hbij.injOn (Function.invFunOn_mem hex) (h.symm y).property
          ((Function.invFunOn_eq hex).trans hy.symm)
      rw [hdom]; exact continuous_subtypeVal.comp h.symm.continuous
    exact ⟨hK, hU, hV, hbij, hcf, hcg, hmod⟩

/-- A mapping $f$ of $U$ onto $V$ is quasiconformal if it is $K$-quasiconformal for some
$K \in \mathbb{R}$. -/
def IsQuasiconformalOn {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U V : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ K : ℝ, IsQuasiconformalMapOn K f U V

/-- Definitional equation for `MeasureTheory.IsQuasiconformalOn`. -/
lemma isQuasiconformalOn_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (U V : Set (EuclideanSpace ℝ (Fin n))) :
    IsQuasiconformalOn f U V = ∃ K : ℝ, IsQuasiconformalMapOn K f U V := rfl

/-- Characterization of `MeasureTheory.IsQuasiconformalOn`. -/
@[simp, grind =] lemma isQuasiconformalOn_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} :
    IsQuasiconformalOn f U V ↔ ∃ K : ℝ, IsQuasiconformalMapOn K f U V := Iff.rfl

end GeometricQuasiconformalDefs

section GroupoidLaws

/-- Dilatation parameter monotonicity: if $K_1 \le K_2$ and $f : U \to V$ is $K_1$-quasiconformal,
then $f$ is $K_2$-quasiconformal. -/
theorem IsQuasiconformalMapOn.mono_dilatation {n : ℕ} {K₁ K₂ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hK : K₁ ≤ K₂) (hf : IsQuasiconformalMapOn K₁ f U V) :
    IsQuasiconformalMapOn K₂ f U V := by
  rcases hf with ⟨hK₁, hU, hV, hbij, hcf, hcg, hmod⟩
  refine ⟨hK₁.trans hK, hU, hV, hbij, hcf, hcg, fun Γ hΓ ↦ ?_⟩
  rcases hmod Γ hΓ with ⟨h1, h2⟩
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- The identity mapping on any open subset $U \subseteq \mathbb{R}^n$ is $1$-quasiconformal. -/
theorem isQuasiconformalMapOn_id {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsQuasiconformalMapOn 1 id U U := by
  have hbij : BijOn (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) U U := bijOn_id U
  have hinv : EqOn (Function.invFunOn (id : EuclideanSpace ℝ (Fin n) → _) U) id U :=
    fun x hx ↦ hbij.injOn.leftInvOn_invFunOn hx
  refine ⟨le_rfl, hU, hU, hbij, continuousOn_id, continuousOn_id.congr hinv, fun Γ _ ↦ ?_⟩
  simp

/-- Inverse symmetry: if $f : U \to V$ is $K$-quasiconformal, then `Function.invFunOn f U` is
$K$-quasiconformal from $V$ onto $U$. -/
theorem IsQuasiconformalMapOn.invFunOn {n : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiconformalMapOn K f U V) :
    IsQuasiconformalMapOn K (Function.invFunOn f U) V U := by
  rcases hf with ⟨hK, hU, hV, hbij, hcf, hcg, hmod⟩
  let g := Function.invFunOn f U
  have hinv := hbij.invOn_invFunOn
  have hbij_g : BijOn g V U := hinv.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo
  have hinv_g : EqOn (Function.invFunOn g V) f U := fun x hx ↦
    hbij_g.injOn (hbij_g.surjOn.mapsTo_invFunOn hx) (hbij.mapsTo hx)
      ((hbij_g.surjOn.rightInvOn_invFunOn hx).trans (hinv.1 hx).symm)
  refine ⟨hK, hV, hU, hbij_g, hcg, hcf.congr hinv_g, fun Γ' hΓ' ↦ ?_⟩
  have hfg : EqOn (f ∘ g) id V := fun y hy ↦ hinv.2 hy
  have hcongr : conformalModulusExt n (pushforwardCurveFamily f (pushforwardCurveFamily g Γ')) =
      conformalModulusExt n Γ' := by
    rw [← pushforwardCurveFamily_comp,
      conformalModulusExt_pushforward_congr hfg hΓ', pushforwardCurveFamily_id]
  rcases hmod (pushforwardCurveFamily g Γ') (hΓ'.pushforward hbij_g.mapsTo) with ⟨h1, h2⟩
  rw [hcongr] at h1 h2; exact ⟨h2, h1⟩

/-- Any left inverse $g : V \to U$ of a $K$-quasiconformal map $f : U \to V$ is
$K$-quasiconformal from $V$ onto $U$. -/
theorem IsQuasiconformalMapOn.of_invOn {n : ℕ} {K : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiconformalMapOn K f U V)
    (hmaps : MapsTo g V U) (hleft : LeftInvOn g f U) :
    IsQuasiconformalMapOn K g V U := by
  have hbij := hf.2.2.2.1
  have hright : EqOn (f ∘ g) id V := fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy; exact congrArg f (hleft hx)
  exact hf.invFunOn.congr fun y hy ↦ hbij.injOn (hbij.surjOn.mapsTo_invFunOn hy) (hmaps hy)
    ((hbij.surjOn.rightInvOn_invFunOn hy).trans (hright hy).symm)

/-- Groupoid composition: if $f : U \to V$ is $K_1$-quasiconformal and $g : V \to W$ is
$K_2$-quasiconformal, then $g \circ f : U \to W$ is $(K_1 K_2)$-quasiconformal. -/
theorem IsQuasiconformalMapOn.comp {n : ℕ} {K₁ K₂ : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U V W : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiconformalMapOn K₁ f U V)
    (hg : IsQuasiconformalMapOn K₂ g V W) :
    IsQuasiconformalMapOn (K₁ * K₂) (g ∘ f) U W := by
  rcases hf with ⟨hK₁, hU, _, hbij_f, hcf, hcf_inv, hmod_f⟩
  rcases hg with ⟨hK₂, _, hW, hbij_g, hcg, hcg_inv, hmod_g⟩
  have hbij : BijOn (g ∘ f) U W := hbij_g.comp hbij_f
  have hinv_comp : EqOn (Function.invFunOn f U ∘ Function.invFunOn g V)
      (Function.invFunOn (g ∘ f) U) W := fun z hz ↦ by
    have hyV : Function.invFunOn g V z ∈ V := hbij_g.surjOn.mapsTo_invFunOn hz
    have hgf : (g ∘ f) (Function.invFunOn f U (Function.invFunOn g V z)) = z := by
      dsimp only [Function.comp_apply]
      rw [hbij_f.surjOn.rightInvOn_invFunOn hyV, hbij_g.surjOn.rightInvOn_invFunOn hz]
    exact hbij.injOn (hbij_f.surjOn.mapsTo_invFunOn hyV) (hbij.surjOn.mapsTo_invFunOn hz)
      (hgf.trans (hbij.surjOn.rightInvOn_invFunOn hz).symm)
  refine ⟨one_le_mul_of_one_le_of_one_le hK₁ hK₂, hU, hW, hbij, hcg.comp hcf hbij_f.mapsTo,
    (hcf_inv.comp hcg_inv hbij_g.surjOn.mapsTo_invFunOn).congr hinv_comp.symm, fun Γ hΓ ↦ ?_⟩
  rw [pushforwardCurveFamily_comp, ENNReal.ofReal_mul (zero_le_one.trans hK₁)]
  rcases hmod_f Γ hΓ with ⟨hf1, hf2⟩
  rcases hmod_g (pushforwardCurveFamily f Γ) (hΓ.pushforward hbij_f.mapsTo) with ⟨hg1, hg2⟩
  refine ⟨hf1.trans ?_, hg2.trans ?_⟩
  · rw [mul_assoc]; gcongr
  · rw [mul_comm (ENNReal.ofReal K₁), mul_assoc]; gcongr

/-- Every $K$-quasiconformal mapping $f : U \to V$ maps open subsets $U' \subseteq U$ to open
subsets of $\mathbb{R}^n$. -/
theorem IsQuasiconformalMapOn.isOpen_image {n : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U U' V : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiconformalMapOn K f U V)
    (hsub : U' ⊆ U) (hU' : IsOpen U') : IsOpen (f '' U') := by
  rcases hf with ⟨_, _, hV, hbij, _, hcg, _⟩
  have heq : f '' U' = V ∩ Function.invFunOn f U ⁻¹' U' := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨hbij.mapsTo (hsub hx), ?_⟩,
      fun ⟨hyV, hyU'⟩ ↦ ⟨Function.invFunOn f U y, hyU', hbij.surjOn.rightInvOn_invFunOn hyV⟩⟩
    change Function.invFunOn f U (f x) ∈ U'
    rwa [hbij.injOn.leftInvOn_invFunOn (hsub hx)]
  rw [heq]; exact hcg.isOpen_inter_preimage hV hU'

/-- Restriction of a $K$-quasiconformal mapping $f : U \to V$ to an open subset $U' \subseteq U$ is
$K$-quasiconformal onto $f(U')$. -/
theorem IsQuasiconformalMapOn.restrict_open {n : ℕ} {K : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {U U' V : Set (EuclideanSpace ℝ (Fin n))} (hf : IsQuasiconformalMapOn K f U V)
    (hsub : U' ⊆ U) (hU' : IsOpen U') : IsQuasiconformalMapOn K f U' (f '' U') := by
  have hopen_img := hf.isOpen_image hsub hU'
  rcases hf with ⟨hK, _, _, hbij, hcf, hcg, hmod⟩
  have hbij' : BijOn f U' (f '' U') := (hbij.injOn.mono hsub).bijOn_image
  have hinv_eq : EqOn (Function.invFunOn f U) (Function.invFunOn f U') (f '' U') := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hbij.injOn.leftInvOn_invFunOn (hsub hx), hbij'.injOn.leftInvOn_invFunOn hx]
  refine ⟨hK, hU', hopen_img, hbij', hcf.mono hsub,
    (hcg.mono (hbij.mapsTo.mono_left hsub).image_subset).congr hinv_eq.symm,
    fun Γ hΓ ↦ hmod Γ (hΓ.mono_set hsub)⟩

end GroupoidLaws

section DiffeomorphismModulusQuasiInvariance

/-- Outer-dilatation modulus inequality for $C^1$ diffeomorphisms on open subsets of
$\mathbb{R}^n$ ($n \ge 1$): if $H_O(Df(x)) \le K_O$ on $U$, then $M(\Gamma) \le K_O M(f_*(\Gamma))$
for every curve family $\Gamma$ supported in $U$. -/
theorem conformalModulusExt_le_mul_of_contDiffOn {n : ℕ} (hn : 0 < n)
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K_O : ℝ} {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hV : IsOpen V) (hbij : Set.BijOn f U V) (hf : ContDiffOn ℝ 1 f U)
    (hdf : ∀ x ∈ U, HasFDerivAt f (df x : _ →L[ℝ] _) x) (hK : 1 ≤ K_O)
    (hdil : ∀ x ∈ U, (df x).outerDilatation ≤ K_O) (hsupp : Metric.IsCurveFamilySupportedIn U Γ) :
    conformalModulusExt n Γ ≤
      ENNReal.ofReal K_O * conformalModulusExt n (Metric.pushforwardCurveFamily f Γ) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hK_pos : 0 < ENNReal.ofReal K_O := ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le hK)
  rw [conformalModulusExt_def n (pushforwardCurveFamily f Γ), conformalPModulusExt_def,
    curvePModulus_def, mul_comm (ENNReal.ofReal K_O),
    ← ENNReal.div_le_iff_le_mul (.inl hK_pos.ne') (.inl ENNReal.ofReal_ne_top)]
  refine le_sInf ?_; rintro _ ⟨σ, hσ_mem, rfl⟩
  rw [ENNReal.div_le_iff_le_mul (.inl hK_pos.ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
  rcases mem_admissibleDensities_iff.mp hσ_mem with ⟨hσ_meas, hσ_adm⟩
  let ρ : E → ℝ≥0∞ := U.indicator fun x ↦ σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖
  have hρ_meas : Measurable ρ := by
    refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
    · have h1 : U.domRestrict ρ = fun x : U ↦ σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖ := by
        ext x; exact indicator_of_mem x.property (fun y ↦ σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖)
      rw [h1]
      have hcf : Continuous fun x : U ↦ f x :=
        continuousOn_iff_continuous_domRestrict.mp hf.continuousOn
      have hcfd : Continuous fun x : U ↦ ‖fderiv ℝ f x‖ :=
        continuousOn_iff_continuous_domRestrict.mp
          (hf.continuousOn_fderiv_of_isOpen hU le_rfl).norm
      exact (hσ_meas.comp hcf.measurable).mul hcfd.measurable.ennreal_ofReal
    · have h2 : Uᶜ.domRestrict ρ = fun _ : (Uᶜ : Set E) ↦ (0 : ℝ≥0∞) := by
        ext x; exact indicator_of_notMem x.property (fun y ↦
          σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖)
      rw [h2]; exact measurable_const
  have hρ_adm : ρ ∈ admissibleDensities Γ := by
    refine mem_admissibleDensities_iff.mpr ⟨hρ_meas, fun γ hγ hrect ↦ ?_⟩
    have hrect_pair := isRectifiableCurve_iff.mp hrect
    let L := (eVariationOn γ (Icc 0 1)).toReal
    let β₀ := naturalParameterization γ (Icc 0 1) 0; let β := f ∘ β₀
    have hK_comp : IsCompact (γ '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hrect_pair.1
    have hKU : γ '' Icc 0 1 ⊆ U := (isCurveFamilySupportedIn_iff.mp hsupp γ hγ).image_subset
    have hloc : LocallyLipschitzOn U f := fun x hx ↦ by
      obtain ⟨C, t, ht, hft⟩ := (hf.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
      exact ⟨C, t, nhdsWithin_le_nhds ht, hft⟩
    obtain ⟨C, hC⟩ := (hloc.mono hKU).exists_lipschitzOnWith_of_compact hK_comp
    have hβ₀_maps : MapsTo β₀ (Icc 0 L) (γ '' Icc 0 1) := fun s hs ↦ by
      obtain ⟨t, ht, rfl⟩ : s ∈ variationOnFromTo γ (Icc 0 1) 0 '' Icc 0 1 :=
        hrect.image_variationOnFromTo_Icc.symm ▸ hs
      exact ⟨t, ht, (hrect.naturalParameterization_variationOnFromTo ht).symm⟩
    have hL_nonneg : 0 ≤ L := ENNReal.toReal_nonneg
    have hβ_lip : LipschitzOnWith (C * 1) β (uIcc 0 L) := by
      rw [uIcc_of_le hL_nonneg]
      exact hC.comp hrect.lipschitzOnWith_naturalParameterization hβ₀_maps
    have hβ_ac : AbsolutelyContinuousOnInterval β 0 L := hβ_lip.absolutelyContinuousOnInterval
    have hfγ_rect : IsRectifiableCurve (f ∘ γ) :=
      isRectifiableCurve_iff.mpr
        ⟨hf.continuousOn.comp hrect_pair.1 (isCurveFamilySupportedIn_iff.mp hsupp γ hγ),
          hC.comp_boundedVariationOn (mapsTo_image γ (Icc 0 1)) hrect_pair.2⟩
    have h1_le : 1 ≤ curveELIntegral σ (f ∘ γ) :=
      hσ_adm (f ∘ γ) (mem_pushforwardCurveFamily_iff.mpr ⟨γ, hγ, rfl⟩) hfγ_rect
    rcases hL_nonneg.eq_or_lt with hL0 | hL_pos
    · exfalso
      have hvar0 : eVariationOn γ (Icc 0 1) = 0 := by
        rw [← ENNReal.ofReal_toReal hrect_pair.2,
          show (eVariationOn γ (Icc 0 1)).toReal = 0 from hL0.symm, ENNReal.ofReal_zero]
      have hconst : ((f ∘ γ) '' Icc 0 1).Subsingleton := by
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
        exact congrArg f (edist_le_zero.mp (hvar0 ▸ eVariationOn.edist_le γ ht₁ ht₂))
      have hzero : curveELIntegral σ (f ∘ γ) = 0 := by
        rw [curveELIntegral_of_isRectifiableCurve hfγ_rect, eVariationOn.constant_on hconst,
          ENNReal.toReal_zero, Icc_self, Measure.restrict_singleton, Real.volume_singleton,
          zero_smul, lintegral_zero_measure]
      exact (zero_lt_one (α := ℝ≥0∞)).not_ge (hzero ▸ h1_le)
    · let φ := variationOnFromTo γ (Icc 0 1) 0
      have hφ_eqOn : EqOn (f ∘ γ) (β ∘ φ) (Icc 0 1) := fun t ht ↦
        congrArg f (hrect.naturalParameterization_variationOnFromTo ht).symm
      have hβ_bv : BoundedVariationOn β (Icc 0 L) := uIcc_of_le hL_pos.le ▸ hβ_ac.boundedVariationOn
      have hβ_cont : ContinuousOn β (Icc 0 L) := uIcc_of_le hL_pos.le ▸ hβ_ac.continuousOn
      have hφ0 : φ 0 = 0 := variationOnFromTo.self γ (Icc 0 1) 0
      have hφ1 : φ 1 = L := by
        dsimp only [φ, L]; rw [variationOnFromTo.eq_of_le _ _ zero_le_one, inter_self]
      have hint_eq : curveELIntegral σ (f ∘ γ) =
          ∫⁻ s in Icc (0 : ℝ) L, σ (β s) * ENNReal.ofReal ‖deriv β s‖ := by
        rw [curveELIntegral_congr σ hφ_eqOn,
          curveELIntegral_comp_of_monotoneOn hβ_bv hβ_cont hrect.continuousOn_variationOnFromTo
            hrect.monotoneOn_variationOnFromTo hφ0 hφ1,
          lintegral_naturalParameterization_eq_of_absolutelyContinuousOnInterval hL_pos.le hβ_ac σ]
      have hβ₀_lip : LipschitzOnWith 1 β₀ (uIcc 0 L) := by
        rw [uIcc_of_le hL_pos.le]; exact hrect.lipschitzOnWith_naturalParameterization
      have hae : ∀ᵐ s ∂volume.restrict (Icc 0 L),
          σ (β s) * ENNReal.ofReal ‖deriv β s‖ ≤ ρ (β₀ s) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have h0 : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff, measure_singleton]
        have hL_ne : ∀ᵐ s : ℝ, s ≠ L := by simp [ae_iff, measure_singleton]
        filter_upwards [ae_differentiableAt_of_absolutelyContinuousOnInterval
          hβ₀_lip.absolutelyContinuousOnInterval, h0, hL_ne] with s hdiff hs0 hsL hs_mem
        have hdβ₀ : DifferentiableAt ℝ β₀ s := hdiff (uIcc_of_le hL_pos.le ▸ hs_mem)
        have hβ₀_U : β₀ s ∈ U := hKU (hβ₀_maps hs_mem)
        have hchain : HasDerivAt β ((df (β₀ s) : E →L[ℝ] E) (deriv β₀ s)) s :=
          (hdf (β₀ s) hβ₀_U).comp_hasDerivAt s hdβ₀.hasDerivAt
        have hnhds : Icc 0 L ∈ 𝓝 s :=
          Icc_mem_nhds (lt_of_le_of_ne hs_mem.1 hs0.symm) (lt_of_le_of_ne hs_mem.2 hsL)
        have hnorm1 : ‖deriv β₀ s‖ ≤ 1 := by
          simpa using
            norm_deriv_le_of_lipschitzOn hnhds hrect.lipschitzOnWith_naturalParameterization
        have hnorm_β : ‖deriv β s‖ ≤ ‖fderiv ℝ f (β₀ s)‖ := by
          rw [hchain.deriv, ← (hdf (β₀ s) hβ₀_U).fderiv]
          exact ((fderiv ℝ f (β₀ s)).le_opNorm (deriv β₀ s)).trans
            (mul_le_of_le_one_right (norm_nonneg _) hnorm1)
        rw [show ρ (β₀ s) = σ (f (β₀ s)) * ENNReal.ofReal ‖fderiv ℝ f (β₀ s)‖ from
          indicator_of_mem hβ₀_U _]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hnorm_β) _
      exact h1_le.trans (hint_eq.trans_le
        ((lintegral_mono_ae hae).trans_eq (curveELIntegral_of_isRectifiableCurve hrect ρ).symm))
  have hmod_le : conformalModulusExt n Γ ≤ ∫⁻ x, ρ x ^ (n : ℝ) := by
    rw [conformalModulusExt_def, conformalPModulusExt_def, curvePModulus_def]
    exact sInf_le (mem_image_of_mem _ hρ_adm)
  refine hmod_le.trans ?_
  have hρ_pow : ∀ x, ρ x ^ (n : ℝ) =
      U.indicator (fun y ↦ (σ (f y) * ENNReal.ofReal ‖fderiv ℝ f y‖) ^ (n : ℝ)) x := fun x ↦ by
    by_cases hx : x ∈ U
    · simp [ρ, indicator_of_mem hx]
    · simp [ρ, indicator_of_notMem hx, ENNReal.zero_rpow_of_pos (Nat.cast_pos.mpr hn)]
  rw [lintegral_congr hρ_pow, lintegral_indicator hU.measurableSet]
  let J : E → ℝ := fun x ↦ |LinearMap.det ((df x : E →L[ℝ] E) : E →ₗ[ℝ] E)|
  have hpt : ∀ x ∈ U, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ) ≤
      ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) := by
    intro x hx
    rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
      ENNReal.rpow_natCast (ENNReal.ofReal _), ← ENNReal.ofReal_pow (norm_nonneg _),
      (hdf x hx).fderiv]
    have hop := (df x).opNorm_pow_eq_outerDilatation_mul_normDet
    rw [finrank_euclideanSpace_fin] at hop
    have hdet : ((df x : E →ₗ[ℝ] E)).normDet = J x := LinearMap.normDet_eq_abs_det _
    have hle : ‖(df x : E →L[ℝ] E)‖ ^ n ≤ K_O * J x := by
      rw [hop, hdet]; exact mul_le_mul_of_nonneg_right (hdil x hx) (abs_nonneg _)
    calc σ (f x) ^ (n : ℝ) * ENNReal.ofReal (‖(df x : E →L[ℝ] E)‖ ^ n)
        ≤ σ (f x) ^ (n : ℝ) * ENNReal.ofReal (K_O * J x) :=
          mul_le_mul_right (ENNReal.ofReal_le_ofReal hle) _
      _ = ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) := by
          rw [ENNReal.ofReal_mul (zero_le_one.trans hK)]; ac_rfl
  calc ∫⁻ x in U, (σ (f x) * ENNReal.ofReal ‖fderiv ℝ f x‖) ^ (n : ℝ)
      ≤ ∫⁻ x in U, ENNReal.ofReal K_O * (ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ)) :=
        setLIntegral_mono' hU.measurableSet hpt
    _ = ENNReal.ofReal K_O * ∫⁻ x in U, ENNReal.ofReal (J x) * σ (f x) ^ (n : ℝ) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal K_O * ∫⁻ y in V, σ y ^ (n : ℝ) := by
        rw [← hbij.image_eq, ← lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
          hU.measurableSet (fun x hx ↦ (hdf x hx).hasFDerivWithinAt) hbij.injOn
          (fun y ↦ σ y ^ (n : ℝ))]
    _ ≤ ENNReal.ofReal K_O *
          ((∫⁻ y in V, σ y ^ (n : ℝ)) + ∫⁻ y in Vᶜ, σ y ^ (n : ℝ)) := by
        gcongr; exact le_self_add
    _ = ENNReal.ofReal K_O * ∫⁻ y, σ y ^ (n : ℝ) := by
        rw [lintegral_add_compl _ hV.measurableSet]

/-- Analytic-to-geometric quasiconformality: every $C^1$ diffeomorphism $f : U \to V$ between open
subsets of $\mathbb{R}^n$ ($n \ge 1$) with $H_O(Df(x)) \le K$ and $H_I(Df(x)) \le K$ on $U$ is
$K$-quasiconformal. -/
theorem isQuasiconformalMapOn_of_contDiffOn {n : ℕ} (hn : 0 < n)
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)}
    {K : ℝ} (hU : IsOpen U) (hV : IsOpen V) (hbij : Set.BijOn f U V) (hf : ContDiffOn ℝ 1 f U)
    (hdf : ∀ x ∈ U, HasFDerivAt f (df x : _ →L[ℝ] _) x) (hK : 1 ≤ K)
    (hdil : ∀ x ∈ U, (df x).outerDilatation ≤ K ∧ (df x).innerDilatation ≤ K) :
    IsQuasiconformalMapOn K f U V := by
  let g := Function.invFunOn f U
  have hinv := hbij.invOn_invFunOn
  have hbij_g : BijOn g V U := hinv.symm.bijOn hbij.surjOn.mapsTo_invFunOn hbij.mapsTo
  have hg_reg : ∀ y ∈ V, ContDiffAt ℝ 1 g y ∧
      HasFDerivAt g ((df (g y)).symm : _ →L[ℝ] _) y := by
    intro y hy
    let x := g y
    have hxU : x ∈ U := hbij.surjOn.mapsTo_invFunOn hy
    have hfxy : f x = y := hinv.2 hy
    have hcd : ContDiffAt ℝ 1 f x := hf.contDiffAt (hU.mem_nhds hxU)
    have hsfd : HasStrictFDerivAt f (df x : _ →L[ℝ] _) x :=
      hcd.hasStrictFDerivAt (hdf x hxU) one_ne_zero
    have hleft : ∀ᶠ z in 𝓝 x, g (f z) = z :=
      eventually_of_mem (hU.mem_nhds hxU) fun z hz ↦ hinv.1 hz
    have hev : g =ᶠ[𝓝 (f x)] hcd.localInverse (hdf x hxU) one_ne_zero :=
      hsfd.localInverse_unique hleft
    have hcd_g : ContDiffAt ℝ 1 g y :=
      hfxy ▸ (hcd.to_localInverse (hdf x hxU) one_ne_zero).congr_of_eventuallyEq hev
    have hfd_g : HasFDerivAt g ((df x).symm : _ →L[ℝ] _) y :=
      hfxy ▸ (hsfd.to_local_left_inverse hleft).hasFDerivAt
    exact ⟨hcd_g, hfd_g⟩
  have hg_cd : ContDiffOn ℝ 1 g V := fun y hy ↦ (hg_reg y hy).1.contDiffWithinAt
  refine ⟨hK, hU, hV, hbij, hf.continuousOn, hg_cd.continuousOn, fun Γ hΓ ↦ ⟨?_, ?_⟩⟩
  · exact conformalModulusExt_le_mul_of_contDiffOn hn hU hV hbij hf hdf hK
      (fun x hx ↦ (hdil x hx).1) hΓ
  · have hg_dil : ∀ y ∈ V, ((df (g y)).symm).outerDilatation ≤ K := fun y hy ↦ by
      rw [ContinuousLinearEquiv.outerDilatation_symm]
      exact (hdil (g y) (hbij.surjOn.mapsTo_invFunOn hy)).2
    have hle := conformalModulusExt_le_mul_of_contDiffOn hn hV hU hbij_g hg_cd
      (fun y hy ↦ (hg_reg y hy).2) hK hg_dil (hΓ.pushforward hbij.mapsTo)
    have hgf : EqOn (g ∘ f) id U := fun x hx ↦ hinv.1 hx
    have hcongr : conformalModulusExt n (pushforwardCurveFamily g (pushforwardCurveFamily f Γ)) =
        conformalModulusExt n Γ := by
      rw [← pushforwardCurveFamily_comp, conformalModulusExt_pushforward_congr hgf hΓ,
        pushforwardCurveFamily_id]
    rwa [hcongr] at hle

/-- Every invertible affine map $x \mapsto y_0 + e(x)$ on $\mathbb{R}^n$ ($n \ge 1$) is
$K(e)$-quasiconformal on $\mathbb{R}^n$. -/
theorem isQuasiconformalMapOn_add_continuousLinearEquiv {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsQuasiconformalMapOn e.maxDilatation (fun x ↦ y₀ + e x) univ univ := by
  refine isQuasiconformalMapOn_of_contDiffOn (df := fun _ ↦ e) hn isOpen_univ isOpen_univ ?_
    (contDiff_const.add e.contDiff).contDiffOn (fun _ _ ↦ e.hasFDerivAt.const_add y₀)
    e.one_le_maxDilatation
    (fun _ _ ↦ by rw [e.maxDilatation_def]; exact ⟨le_max_left _ _, le_max_right _ _⟩)
  refine ⟨mapsTo_univ _ _, fun x₁ _ x₂ _ h ↦ e.injective (add_left_cancel h), fun y _ ↦ ?_⟩
  refine ⟨e.symm (-y₀ + y), trivial, ?_⟩
  dsimp only; rw [e.apply_symm_apply]; abel

/-- Open-set restriction of an invertible affine map $x \mapsto y_0 + e(x)$ in $\mathbb{R}^n$
($n \ge 1$) is $K(e)$-quasiconformal onto its image. -/
theorem isQuasiconformalMapOn_add_continuousLinearEquiv_image {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n))
    (e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsQuasiconformalMapOn e.maxDilatation (fun x ↦ y₀ + e x) U ((fun x ↦ y₀ + e x) '' U) :=
  (isQuasiconformalMapOn_add_continuousLinearEquiv hn y₀ e).restrict_open (subset_univ U) hU

/-- Every Euclidean similarity $x \mapsto y_0 + c \, O(x)$ ($c \ne 0$, $O \in \mathrm{O}(n)$) on
$\mathbb{R}^n$ ($n \ge 1$) is globally $1$-quasiconformal. -/
theorem isQuasiconformalMapOn_similarity {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsQuasiconformalMapOn 1 (fun x ↦ y₀ + c • O x) univ univ := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    O.toContinuousLinearEquiv.trans (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
  have hmax : e.maxDilatation = 1 := by simp [e]
  exact hmax ▸ isQuasiconformalMapOn_add_continuousLinearEquiv hn y₀ e

/-- Restriction of a Euclidean similarity $x \mapsto y_0 + c \, O(x)$ ($c \ne 0$) to any open set
$U \subseteq \mathbb{R}^n$ ($n \ge 1$) is $1$-quasiconformal onto its image. -/
theorem isQuasiconformalMapOn_similarity_image {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsQuasiconformalMapOn 1 (fun x ↦ y₀ + c • O x) U ((fun x ↦ y₀ + c • O x) '' U) :=
  (isQuasiconformalMapOn_similarity hn y₀ hc O).restrict_open (subset_univ U) hU

/-- Euclidean similarities preserve the extended conformal modulus `conformalModulusExt` in
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem conformalModulusExt_pushforward_similarity {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalModulusExt n (Metric.pushforwardCurveFamily (fun x ↦ y₀ + c • O x) Γ) =
      conformalModulusExt n Γ := by
  have hmod := (isQuasiconformalMapOn_similarity hn y₀ hc O).2.2.2.2.2.2 Γ
    (isCurveFamilySupportedIn_univ Γ)
  simp only [ENNReal.ofReal_one, one_mul] at hmod
  exact le_antisymm hmod.2 hmod.1

/-- Euclidean similarities preserve the real conformal modulus `conformalModulus` in
$\mathbb{R}^n$ ($n \ge 1$). -/
theorem conformalModulus_pushforward_similarity {n : ℕ} (hn : 0 < n)
    (y₀ : EuclideanSpace ℝ (Fin n)) {c : ℝ} (hc : c ≠ 0)
    (O : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))) :
    conformalModulus n (Metric.pushforwardCurveFamily (fun x ↦ y₀ + c • O x) Γ) =
      conformalModulus n Γ := by
  rw [conformalModulus_eq_toReal, conformalModulus_eq_toReal,
    conformalModulusExt_pushforward_similarity hn y₀ hc O Γ]

/-- Spherical inversion $\iota_{c, R}$ ($R \ne 0$) is a $1$-quasiconformal self-homeomorphism of
$\mathbb{R}^n \setminus \{c\}$ for $n \ge 1$. -/
theorem isQuasiconformalMapOn_inversion {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : R ≠ 0) :
    IsQuasiconformalMapOn 1 (EuclideanGeometry.inversion c R) {c}ᶜ {c}ᶜ := by
  let U : Set (EuclideanSpace ℝ (Fin n)) := {c}ᶜ
  let f := EuclideanGeometry.inversion c R
  let df : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if hx : x = c then ContinuousLinearEquiv.refl ℝ _ else
      EuclideanGeometry.inversionFDerivEquiv c x R hR hx
  have hbij : BijOn f U U := by
    refine ⟨fun x hx ↦ (EuclideanGeometry.inversion_eq_center hR).not.mpr hx,
      fun x₁ _ x₂ _ heq ↦ ?_,
      fun y hy ↦ ⟨f y, (EuclideanGeometry.inversion_eq_center hR).not.mpr hy,
        EuclideanGeometry.inversion_inversion c hR y⟩⟩
    simpa [f, EuclideanGeometry.inversion_inversion c hR] using congrArg f heq
  refine isQuasiconformalMapOn_of_contDiffOn (df := df) hn isOpen_compl_singleton
    isOpen_compl_singleton hbij
    (fun x hx ↦ (EuclideanGeometry.contDiffAt_inversion hx).contDiffWithinAt)
    (fun x hx ↦ ?_) le_rfl (fun x hx ↦ ?_)
  · have hne : x ≠ c := hx
    simpa [df, hne] using EuclideanGeometry.hasFDerivAt_inversionFDerivEquiv c x R hR hne
  · have hne : x ≠ c := hx
    simp [df, hne]

/-- Spherical inversion $\iota_{c, R}$ ($R \ne 0$) preserves `conformalModulusExt` for every curve
family supported in $\mathbb{R}^n \setminus \{c\}$ ($n \ge 1$). -/
theorem conformalModulusExt_pushforward_inversion {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : R ≠ 0)
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (hΓ : Metric.IsCurveFamilySupportedIn {c}ᶜ Γ) :
    conformalModulusExt n (Metric.pushforwardCurveFamily (EuclideanGeometry.inversion c R) Γ) =
      conformalModulusExt n Γ := by
  have hmod := (isQuasiconformalMapOn_inversion hn c hR).2.2.2.2.2.2 Γ hΓ
  simp only [ENNReal.ofReal_one, one_mul] at hmod
  exact le_antisymm hmod.2 hmod.1

/-- Spherical inversion $\iota_{c, R}$ ($R \ne 0$) preserves the real conformal modulus for every
curve family supported in $\mathbb{R}^n \setminus \{c\}$ ($n \ge 1$). -/
theorem conformalModulus_pushforward_inversion {n : ℕ} (hn : 0 < n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : R ≠ 0)
    {Γ : Set (ℝ → EuclideanSpace ℝ (Fin n))} (hΓ : Metric.IsCurveFamilySupportedIn {c}ᶜ Γ) :
    conformalModulus n (Metric.pushforwardCurveFamily (EuclideanGeometry.inversion c R) Γ) =
      conformalModulus n Γ := by
  rw [conformalModulus_eq_toReal, conformalModulus_eq_toReal,
    conformalModulusExt_pushforward_inversion hn c hR hΓ]

end DiffeomorphismModulusQuasiInvariance

section PlanarWitnesses

/-- Nontrivial positive witness on $\mathbb{R}^2$ for `MeasureTheory.IsQuasiconformalMapOn`. -/
theorem exists_isQuasiconformalMapOn_plane :
    ∃ (K : ℝ) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      1 < K ∧ f ≠ id ∧ IsQuasiconformalMapOn K f univ univ := by
  let e := ContinuousLinearEquiv.planarStretchEquiv 2 zero_lt_two
  have hmax : e.maxDilatation = 2 :=
    ContinuousLinearEquiv.maxDilatation_planarStretchEquiv (by norm_num : (1 : ℝ) ≤ 2)
  refine ⟨2, fun x ↦ 0 + e x, one_lt_two, fun heq ↦ ?_,
    hmax ▸ isQuasiconformalMapOn_add_continuousLinearEquiv Nat.two_pos 0 e⟩
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0)
    (congrFun heq (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
  simp [e] at h0

/-- Nontrivial negative witness on $\mathbb{R}^2$ for `MeasureTheory.IsQuasiconformalMapOn`. -/
theorem exists_not_isQuasiconformalMapOn_plane :
    ∃ (K : ℝ) (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      1 ≤ K ∧ Continuous f ∧ ¬ IsQuasiconformalMapOn K f univ univ := by
  refine ⟨1, fun _ ↦ 0, le_rfl, continuous_const, fun h ↦ ?_⟩
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    h.2.2.2.1.injOn trivial trivial rfl
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  simp at h0

/-- Nontrivial positive witness on $\mathbb{R}^2$ for `MeasureTheory.IsQuasiconformalOn`. -/
theorem exists_isQuasiconformalOn_plane :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      f ≠ id ∧ IsQuasiconformalOn f univ univ := by
  obtain ⟨K, f, _, hne, hf⟩ := exists_isQuasiconformalMapOn_plane
  exact ⟨f, hne, K, hf⟩

/-- Nontrivial negative witness on $\mathbb{R}^2$ for `MeasureTheory.IsQuasiconformalOn`. -/
theorem exists_not_isQuasiconformalOn_plane :
    ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      Continuous f ∧ ¬ IsQuasiconformalOn f univ univ := by
  refine ⟨fun _ ↦ 0, continuous_const, fun ⟨_, h⟩ ↦ ?_⟩
  have heq : (0 : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    h.2.2.2.1.injOn trivial trivial rfl
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  simp at h0

end PlanarWitnesses

end MeasureTheory

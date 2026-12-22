module

public import PaperLib.Analysis.Complex.InnerFunction.Radial
public import PaperLib.Dynamics.Complex.ClassK.Connectivity
public import PaperLib.Dynamics.Complex.ClassK.Properties

import PaperLib.Dynamics.Complex.ClassK.ParabolicBasinRecurrence
import PaperLib.Dynamics.Complex.ClassKClassification.InvariantComponent
import PaperLib.Dynamics.Complex.ClassKClassification.RepellingDensity
import Mathlib.MeasureTheory.Group.Circle
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Classification and Parabolic Recurrence for Class $\mathbb{K}$ Maps

Global iteration theory of class $\mathbb{K}$ meromorphic maps on the Riemann sphere `OnePoint ℂ`
(building on `PaperLib.Dynamics.Complex.ClassK.Properties`,
`PaperLib.Dynamics.Complex.ClassK.Connectivity`,
`PaperLib.Dynamics.Complex.ClassK.ParabolicBasinRecurrence`, and the constructive engines in
`PaperLib.Dynamics.Complex.ClassKClassification`):

1. **Global Fatou–Julia and invariant-component classification theorems**:
   - `Dynamics.bakerDominguezHerring_fatou_julia` (Baker–Domínguez–Herring 2001, Theorem A):
     Fatou/Julia iterate invariance, nonemptiness and perfection of $\mathcal{J}(f)$, and density
     of repelling periodic points in $\mathcal{J}(f)$ for non-Möbius $f \in \mathbb{K}$.
   - `Dynamics.bakerDominguezHerring_classification_invariantFatouComponent`
     (Baker–Domínguez–Herring 2001, Theorem C): five-way classification of invariant Fatou
     components into attracting basins, parabolic basins, Siegel disks, Herman rings, and Baker
     domains.
2. **Iterate invariance, Julia topology, and simply connected classification corollaries**:
   - `Dynamics.IsClassK.sphereFatouSet_iterate_eq`, `Dynamics.IsClassK.sphereJuliaSet_iterate_eq`,
     `Dynamics.IsClassK.nonempty_sphereJuliaSet`, `Dynamics.IsClassK.perfect_sphereJuliaSet`,
     `Dynamics.IsClassK.sphereJuliaSet_eq_closure_repellingPeriodicPts`,
     `Dynamics.IsClassK.isInvariantFatouComponent_iterate`, and
     `Dynamics.IsClassK.classification_simplyConnected_invariantFatouComponent`.
3. **Parabolic recurrence, base cases, and sharpness witnesses**:
   - `Dynamics.doeringMane_conservative_parabolicBasin` and
     `Dynamics.IsParabolicBasin.conservative_innerRadialMap_associatedDiskMap`
     (Doering–Mañé 1991, Theorem 6.1): conservativity (recurrence) of the radial boundary
     extension of an inner function associated to a simply connected parabolic basin of
     $f \in \mathbb{K}$ with respect to `Complex.unitCircleMeasure`, proved via
     `Dynamics.conservative_innerRadialMap_of_isParabolicBasin`.
   - `Dynamics.IsAttractingBasin.conservative_innerRadialMap` and
     `Dynamics.IsSiegelDisk.conservative_innerRadialMap`: recurrence of the associated inner
     boundary map for attracting basins and Siegel disks.
   - `Dynamics.isInnerFunction_hyperbolicBlaschke_and_fixedPt_one` and
     `Dynamics.not_conservative_innerRadialMap_hyperbolicBlaschke`: sharpness counterexample
     showing that a hyperbolic Möbius inner function $b_{-1/3}(z) = (3z+1)/(z+3)$ with boundary
     Denjoy–Wolff point $1$ has a non-conservative boundary map, complementing the non-Möbius
     sharpness witnesses (`id`, `transSphere 1`) in
     `PaperLib.Dynamics.Complex.ClassK.Connectivity`.

## Main declarations

* `Dynamics.bakerDominguezHerring_fatou_julia`,
  `Dynamics.bakerDominguezHerring_classification_invariantFatouComponent`
* `Dynamics.IsClassK.sphereFatouSet_iterate_eq`, `Dynamics.IsClassK.sphereJuliaSet_iterate_eq`,
  `Dynamics.IsClassK.nonempty_sphereJuliaSet`, `Dynamics.IsClassK.perfect_sphereJuliaSet`,
  `Dynamics.IsClassK.sphereJuliaSet_eq_closure_repellingPeriodicPts`,
  `Dynamics.IsClassK.isInvariantFatouComponent_iterate`,
  `Dynamics.IsClassK.classification_simplyConnected_invariantFatouComponent`
* `Dynamics.doeringMane_conservative_parabolicBasin`,
  `Dynamics.IsParabolicBasin.conservative_innerRadialMap_associatedDiskMap`,
  `Dynamics.IsAttractingBasin.conservative_innerRadialMap`,
  `Dynamics.IsSiegelDisk.conservative_innerRadialMap`,
  `Dynamics.isInnerFunction_hyperbolicBlaschke_and_fixedPt_one`,
  `Dynamics.not_conservative_innerRadialMap_hyperbolicBlaschke`

## References

* Anna Jové, *Periodic boundary points for simply connected Fatou components of transcendental
  maps*, arXiv:2404.11094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Function MeasureTheory Metric OnePoint Set Topology
open scoped Manifold OnePoint

/-! ### Global Fatou–Julia Structure and Invariant Fatou Component Classification -/

/-- **Baker–Domínguez–Herring Fatou–Julia Structure Theorem** (Baker–Domínguez–Herring 2001,
Theorem A): for every non-Möbius map $f$ of class $\mathbb{K}$ with singularity set $E$:
1. for every $k \ge 1$, the spherical Fatou set of $f^{[k]}$ coincides with $\mathcal{F}(E, f)$;
2. the spherical Julia set $\mathcal{J}(E, f)$ is nonempty and perfect; and
3. the repelling periodic points of $f$ are dense in $\mathcal{J}(E, f)$. -/
theorem bakerDominguezHerring_fatou_julia
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    (∀ k : ℕ, 1 ≤ k → sphereFatouSet (iterateDom E f k)ᶜ (f^[k]) = sphereFatouSet E f) ∧
      (sphereJuliaSet E f).Nonempty ∧
      Perfect (sphereJuliaSet E f) ∧
      sphereJuliaSet E f =
        closure {z : OnePoint ℂ | ∃ p : ℕ, 0 < p ∧ z ∈ iterateDom E f p ∧
          IsPeriodicPt f p z ∧
          1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ))} :=
  bakerDominguezHerring_fatou_julia_core hf hnm

/-- **Baker–Domínguez–Herring Classification of Invariant Fatou Components**
(Baker–Domínguez–Herring 2001, Theorem C): every invariant Fatou component of a non-Möbius
map of class $\mathbb{K}$ is an attracting basin, a parabolic basin, a Siegel disk, a Herman
ring, or a Baker domain. -/
theorem bakerDominguezHerring_classification_invariantFatouComponent
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f)
    (hU : IsInvariantFatouComponent E f U) :
    IsAttractingBasin E f U ∨ IsParabolicBasin E f U ∨ IsSiegelDisk E f U ∨
      IsHermanRing E f U ∨ IsBakerDomain E f U :=
  bakerDominguezHerring_classification_core hf hnm hU

/-! ### Iterate Invariance, Julia Topology, and Simply Connected Classification -/

/-- Fatou-set iterate invariance for every map $f \in \mathbb{K}$ and $k \ge 1$, combining BDH
Theorem A in the non-Möbius case with the rational proof in the Möbius case. -/
theorem IsClassK.sphereFatouSet_iterate_eq {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) {k : ℕ} (hk : 1 ≤ k) :
    sphereFatouSet (iterateDom E f k)ᶜ (f^[k]) = sphereFatouSet E f := by
  by_cases hmob : IsMobiusSphere f
  · have hE : E = ∅ := (hf.isMobiusSphere_iff_empty_and_injective.mp hmob).1
    subst hE
    have hdom : (iterateDom (∅ : Set (OnePoint ℂ)) f k)ᶜ = ∅ := by
      ext z
      simp [iterateDom_def]
    rw [hdom]
    exact hf.sphereFatouSet_iterate_eq_of_empty hk
  · exact (bakerDominguezHerring_fatou_julia hf hmob).1 k hk

/-- Julia-set iterate invariance for every map $f \in \mathbb{K}$ and $k \ge 1$. -/
theorem IsClassK.sphereJuliaSet_iterate_eq {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) {k : ℕ} (hk : 1 ≤ k) :
    sphereJuliaSet (iterateDom E f k)ᶜ (f^[k]) = sphereJuliaSet E f := by
  simp only [sphereJuliaSet_def, hf.sphereFatouSet_iterate_eq hk]

/-- The spherical Julia set of any non-Möbius class-$\mathbb{K}$ map is nonempty. -/
theorem IsClassK.nonempty_sphereJuliaSet {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    (sphereJuliaSet E f).Nonempty :=
  (bakerDominguezHerring_fatou_julia hf hnm).2.1

/-- The spherical Julia set of any non-Möbius class-$\mathbb{K}$ map is perfect. -/
theorem IsClassK.perfect_sphereJuliaSet {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    Perfect (sphereJuliaSet E f) :=
  (bakerDominguezHerring_fatou_julia hf hnm).2.2.1

/-- Repelling periodic points are dense in the spherical Julia set of any non-Möbius
class-$\mathbb{K}$ map. -/
theorem IsClassK.sphereJuliaSet_eq_closure_repellingPeriodicPts
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f) :
    sphereJuliaSet E f =
      closure {z : OnePoint ℂ | ∃ p : ℕ, 0 < p ∧ z ∈ iterateDom E f p ∧
        IsPeriodicPt f p z ∧
        1 < @norm ℂ _ (mfderiv 𝓘(ℂ) 𝓘(ℂ) (f^[p]) z (1 : ℂ))} :=
  (bakerDominguezHerring_fatou_julia hf hnm).2.2.2

/-- Every $p$-periodic Fatou component of $f \in \mathbb{K}$ is an invariant Fatou component of
the $p$-th iterate $f^{[p]}$. -/
theorem IsClassK.isInvariantFatouComponent_iterate
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)} {p : ℕ}
    (hf : IsClassK E f) (hU : IsPeriodicFatouComponent E f U p) :
    IsInvariantFatouComponent (iterateDom E f p)ᶜ (f^[p]) U := by
  refine ⟨?_, hU.2.2⟩
  rcases hU.2.1 with ⟨z, hzF, rfl⟩
  exact ⟨z, (hf.sphereFatouSet_iterate_eq hU.1).symm ▸ hzF,
    by rw [hf.sphereFatouSet_iterate_eq hU.1]⟩

/-- Four-way classification of simply connected invariant Fatou components of non-Möbius
class-$\mathbb{K}$ maps, excluding Herman rings by their non-simple-connectivity. -/
theorem IsClassK.classification_simplyConnected_invariantFatouComponent
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}
    (hf : IsClassK E f) (hnm : ¬ IsMobiusSphere f)
    (hU : IsInvariantFatouComponent E f U) (hsc : IsSimplyConnected U) :
    IsAttractingBasin E f U ∨ IsParabolicBasin E f U ∨
      IsSiegelDisk E f U ∨ IsBakerDomain E f U := by
  rcases bakerDominguezHerring_classification_invariantFatouComponent hf hnm hU with
    h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact absurd hsc h.not_isSimplyConnected
  · exact Or.inr (Or.inr (Or.inr h))

/-! ### Parabolic Recurrence, Base Cases, and Sharpness Witnesses -/

/-- **Doering–Mañé Recurrence Theorem for Parabolic Basins** (Doering–Mañé 1991, Theorem 6.1):
for a class $\mathbb{K}$ map $f$ with a simply
connected parabolic basin $U$, Riemann map $\varphi \colon \mathbb{D} \to U$, and conjugate inner
function $g \colon \mathbb{D} \to \mathbb{D}$ satisfying $\varphi \circ g = f \circ \varphi$ on
$\mathbb{D}$, the radial boundary extension `Complex.innerRadialMap g` is conservative (recurrent)
with respect to `Complex.unitCircleMeasure`. -/
theorem doeringMane_conservative_parabolicBasin
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} {g : ℂ → ℂ}
    (hf : IsClassK E f) (hU : IsParabolicBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hg : Complex.IsInnerFunction g)
    (hconj : EqOn (φ ∘ g) (f ∘ φ) (Metric.ball 0 1)) :
    Conservative (Complex.innerRadialMap g) Complex.unitCircleMeasure :=
  conservative_innerRadialMap_of_isParabolicBasin hf hU hφ_bij hφ_md hg hconj

/-- Specialization of Doering–Mañé parabolic recurrence directly to `associatedDiskMap φ f`. -/
theorem IsParabolicBasin.conservative_innerRadialMap_associatedDiskMap
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ}
    (hf : IsClassK E f) (hU : IsParabolicBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hg : Complex.IsInnerFunction (associatedDiskMap φ f)) :
    Conservative (Complex.innerRadialMap (associatedDiskMap φ f)) Complex.unitCircleMeasure :=
  doeringMane_conservative_parabolicBasin hf hU hφ_bij hφ_md hg
    (fun _ hw ↦ conj_associatedDiskMap hU.1.2 hφ_bij hw)

/-- **Base Case 1 (Attracting basin recurrence)**: for an
attracting basin $U$ of $f \in \mathbb{K}$, any conjugate inner function $g$ has an interior fixed
point in $\mathbb{D}$ and therefore has a conservative radial boundary extension on
$(S^1, \lambda)$. -/
theorem IsAttractingBasin.conservative_innerRadialMap
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} {g : ℂ → ℂ}
    (hf : IsClassK E f) (hA : IsAttractingBasin E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hg : Complex.IsInnerFunction g)
    (hconj : EqOn (φ ∘ g) (f ∘ φ) (Metric.ball 0 1)) :
    Conservative (Complex.innerRadialMap g) Complex.unitCircleMeasure := by
  obtain ⟨w₀, hw₀B, hfix, -, -, -⟩ := hA.associatedDiskMap_exists_fixedPt hf hφ_bij hφ_md
  have hgw₀ : g w₀ = w₀ := by
    have h1 : φ (g w₀) = φ w₀ := by
      have hc := hconj hw₀B
      simp only [Function.comp_apply] at hc
      rw [hc, ← conj_associatedDiskMap hA.1.2 hφ_bij hw₀B, hfix]
    exact hφ_bij.injOn (hg.mapsTo hw₀B) hw₀B h1
  exact hg.conservative_innerRadialMap_of_exists_fixedPt hw₀B hgw₀

/-- **Base Case 2 (Siegel disk recurrence)**: for a Siegel
disk $U$ of $f \in \mathbb{K}$, any conjugate inner function $g$ is an elliptic automorphism of
$\mathbb{D}$ (hence has an interior fixed point) and therefore has a conservative radial boundary
extension on $(S^1, \lambda)$. -/
theorem IsSiegelDisk.conservative_innerRadialMap
    {E : Set (OnePoint ℂ)} {f : OnePoint ℂ → OnePoint ℂ}
    {U : Set (OnePoint ℂ)} {φ : ℂ → OnePoint ℂ} {g : ℂ → ℂ}
    (hf : IsClassK E f) (hS : IsSiegelDisk E f U)
    (hφ_bij : BijOn φ (Metric.ball 0 1) U)
    (hφ_md : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) φ (Metric.ball 0 1))
    (hg : Complex.IsInnerFunction g)
    (hconj : EqOn (φ ∘ g) (f ∘ φ) (Metric.ball 0 1)) :
    Conservative (Complex.innerRadialMap g) Complex.unitCircleMeasure := by
  have hell := hS.associatedDiskMap_isEllipticAut hf hφ_bij hφ_md
  obtain ⟨-, -, w₀, hw₀B, hfix⟩ := Complex.isEllipticAut_iff.mp hell
  have hgw₀ : g w₀ = w₀ := by
    have h1 : φ (g w₀) = φ w₀ := by
      have hc := hconj hw₀B
      simp only [Function.comp_apply] at hc
      rw [hc, ← conj_associatedDiskMap hS.1.2 hφ_bij hw₀B, hfix]
    exact hφ_bij.injOn (hg.mapsTo hw₀B) hw₀B h1
  exact hg.conservative_innerRadialMap_of_exists_fixedPt hw₀B hgw₀

/-- **Sharpness Setup**: the hyperbolic Möbius automorphism
$b_{-1/3}(z) = (z + 1/3) / (1 + z/3) = (3z + 1) / (z + 3)$ is an inner function fixing the
boundary point $1 \in S^1$, with no fixed point in $\mathbb{D}$ and boundary derivative
$1/2 < 1$. -/
theorem isInnerFunction_hyperbolicBlaschke_and_fixedPt_one :
    let g := Complex.blaschkeFactor (-1 / 3 : ℂ)
    Complex.IsInnerFunction g ∧ g 1 = 1 ∧ (∀ w ∈ Metric.ball (0 : ℂ) 1, g w ≠ w) ∧
      HasDerivAt g (1 / 2 : ℂ) 1 := by
  intro g
  have ha : ‖(-1 / 3 : ℂ)‖ < 1 := by norm_num
  have hstar : starRingEnd ℂ (-1 / 3 : ℂ) = (-1 / 3 : ℂ) := by
    simp [starRingEnd_apply]
  have hg_eq : ∀ z : ℂ, g z = (3 * z + 1) / (z + 3) := fun z ↦ by
    dsimp only [g, Complex.blaschkeFactor_def]
    rw [hstar]
    by_cases hden : z + 3 = 0
    · have h1 : 1 - (-1 / 3 : ℂ) * z = 0 := by linear_combination (1 / 3 : ℂ) * hden
      rw [hden, h1, div_zero, div_zero]
    · have h1 : 1 - (-1 / 3 : ℂ) * z ≠ 0 := fun h ↦ hden (by linear_combination 3 * h)
      rw [div_eq_div_iff h1 hden]
      ring
  refine ⟨Complex.isInnerFunction_blaschkeFactor ha, ?_, ?_, ?_⟩
  · rw [hg_eq]
    norm_num
  · intro w hw hfix
    rw [hg_eq] at hfix
    have hden : w + 3 ≠ 0 := by
      intro h0
      have hw3 : w = -3 := eq_neg_of_add_eq_zero_left h0
      have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
      rw [hw3] at hlt
      norm_num at hlt
    have hsq : w ^ 2 = 1 := by
      have hm := (div_eq_iff hden).mp hfix
      linear_combination -hm
    have hnorm1 : ‖w‖ = 1 := by
      have h1 : ‖w‖ ^ 2 = 1 := by simpa [norm_pow] using congrArg norm hsq
      nlinarith [norm_nonneg w]
    linarith [mem_ball_zero_iff.mp hw]
  · have heq : g = fun z : ℂ ↦ (3 * z + 1) / (z + 3) := funext hg_eq
    rw [heq]
    have hnum : HasDerivAt (fun z : ℂ ↦ 3 * z + 1) (3 : ℂ) 1 := by
      simpa using ((hasDerivAt_id (1 : ℂ)).const_mul (3 : ℂ)).add_const (1 : ℂ)
    have hden : HasDerivAt (fun z : ℂ ↦ z + 3) (1 : ℂ) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).add_const (3 : ℂ)
    have hdiv := hnum.div hden (by norm_num : (1 : ℂ) + 3 ≠ 0)
    convert hdiv using 1
    norm_num

/-- **Sharpness Witness for Doering–Mañé Theorem 6.1**: the
hyperbolic inner function $b_{-1/3}(z) = (3z + 1) / (z + 3)$ has a boundary Denjoy–Wolff point at
$1 \in S^1$, yet its radial boundary map
`Complex.innerRadialMap (Complex.blaschkeFactor (-1 / 3 : ℂ))` is **not** conservative with
respect to `Complex.unitCircleMeasure`. Thus the parabolic-basin hypothesis in
`Dynamics.doeringMane_conservative_parabolicBasin` cannot be
weakened to arbitrary inner functions with a boundary Denjoy–Wolff point. -/
theorem not_conservative_innerRadialMap_hyperbolicBlaschke :
    ¬ Conservative (Complex.innerRadialMap (Complex.blaschkeFactor (-1 / 3 : ℂ)))
      Complex.unitCircleMeasure := by
  let g : ℂ → ℂ := Complex.blaschkeFactor (-1 / 3 : ℂ)
  have ha : ‖(-1 / 3 : ℂ)‖ < 1 := by norm_num
  have hstar : starRingEnd ℂ (-1 / 3 : ℂ) = (-1 / 3 : ℂ) := by
    simp [starRingEnd_apply]
  have hg_eq : ∀ z : ℂ, g z = (3 * z + 1) / (z + 3) := fun z ↦ by
    dsimp only [g, Complex.blaschkeFactor_def]
    rw [hstar]
    by_cases hden : z + 3 = 0
    · have h1 : 1 - (-1 / 3 : ℂ) * z = 0 := by linear_combination (1 / 3 : ℂ) * hden
      rw [hden, h1, div_zero, div_zero]
    · have h1 : 1 - (-1 / 3 : ℂ) * z ≠ 0 := fun h ↦ hden (by linear_combination 3 * h)
      rw [div_eq_div_iff h1 hden]
      ring
  have hden_ne : ∀ ξ ∈ Complex.unitCircleSet, ξ + 3 ≠ 0 := fun ξ hξ h0 ↦ by
    have h3 : ξ = -3 := eq_neg_of_add_eq_zero_left h0
    have h1 : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ
    rw [h3] at h1
    norm_num at h1
  have hrad_eq : ∀ ξ ∈ Complex.unitCircleSet, Complex.innerRadialMap g ξ = g ξ := fun ξ hξ ↦ by
    refine Complex.innerRadialMap_of_continuousAt hξ ?_
    have heq : g = fun z : ℂ ↦ (3 * z + 1) / (z + 3) := funext hg_eq
    rw [heq]
    exact ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      (continuousAt_id.add continuousAt_const) (hden_ne ξ hξ)
  have hmaps_S1 : ∀ ξ ∈ Complex.unitCircleSet, g ξ ∈ Complex.unitCircleSet := fun ξ hξ ↦
    Complex.mem_unitCircleSet_iff.mpr
      (Complex.norm_blaschkeFactor_eq_one ha (by simpa [Complex.unitCircleSet_def] using hξ))
  have hre_ge : ∀ ξ ∈ Complex.unitCircleSet, (0 : ℝ) ≤ ξ.re → (3 / 5 : ℝ) ≤ (g ξ).re := by
    intro ξ hξ hre0
    rw [hg_eq]
    have hnorm1 : ‖ξ‖ = 1 := Complex.mem_unitCircleSet_iff.mp hξ
    have hsq : ξ.re ^ 2 + ξ.im ^ 2 = 1 := by
      have hns := Complex.sq_norm ξ
      rw [hnorm1, one_pow] at hns
      simpa [Complex.normSq_apply, sq] using hns.symm
    have hns_den : Complex.normSq (ξ + 3) = 10 + 6 * ξ.re := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.re_ofNat,
        Complex.im_ofNat, add_zero]
      nlinarith [hsq]
    have hns_pos : 0 < 10 + 6 * ξ.re := by linarith
    rw [Complex.div_re, hns_den]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, add_zero, Complex.one_re,
      Complex.one_im]
    have hnum_eq : (3 * ξ.re + 1) * (ξ.re + 3) + 3 * ξ.im * ξ.im = 6 + 10 * ξ.re := by
      nlinarith [hsq]
    rw [show (3 * ξ.re + 1) * (ξ.re + 3) / (10 + 6 * ξ.re) +
          3 * ξ.im * ξ.im / (10 + 6 * ξ.re) =
        ((3 * ξ.re + 1) * (ξ.re + 3) + 3 * ξ.im * ξ.im) / (10 + 6 * ξ.re) by ring, hnum_eq]
    rw [le_div_iff₀ hns_pos]
    linarith
  have hiter_ge : ∀ n : ℕ, 1 ≤ n → ∀ ξ ∈ Complex.unitCircleSet, (0 : ℝ) ≤ ξ.re →
      (Complex.innerRadialMap g)^[n] ξ ∈ Complex.unitCircleSet ∧
        (3 / 5 : ℝ) ≤ ((Complex.innerRadialMap g)^[n] ξ).re := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      intro ξ hξ hre0
      cases m with
      | zero =>
        rw [Function.iterate_one, hrad_eq ξ hξ]
        exact ⟨hmaps_S1 ξ hξ, hre_ge ξ hξ hre0⟩
      | succ k =>
        obtain ⟨hm_S1, hm_re⟩ := ih (by omega) ξ hξ hre0
        rw [Function.iterate_succ_apply', hrad_eq _ hm_S1]
        exact ⟨hmaps_S1 _ hm_S1, hre_ge _ hm_S1 (by linarith)⟩
  let S : Set ℂ := Complex.unitCircleSet ∩ {z : ℂ | (0 : ℝ) < z.re ∧ z.re < 3 / 5}
  have hS_meas : MeasurableSet S :=
    Complex.measurableSet_unitCircleSet.inter
      ((measurableSet_lt measurable_const Complex.measurable_re).inter
        (measurableSet_lt Complex.measurable_re measurable_const))
  have hS_pos : Complex.unitCircleMeasure S ≠ 0 := by
    rw [← Complex.map_toCircle_volume_eq_unitCircleMeasure]
    have hcont_tc : Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle (T := 1))
    rw [Measure.map_apply hcont_tc.measurable hS_meas]
    let U : Set UnitAddCircle :=
      (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹'
        {z : ℂ | (0 : ℝ) < z.re ∧ z.re < 3 / 5}
    have hU_open : IsOpen U :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).preimage hcont_tc
    have hU_sub : U ⊆ (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) ⁻¹' S := fun t ht ↦
      ⟨Complex.mem_unitCircleSet_iff.mpr (Circle.norm_coe _), ht⟩
    have hU_ne : U.Nonempty := by
      refine ⟨((1 / 6 : ℝ) : UnitAddCircle), ?_⟩
      change (0 : ℝ) < (AddCircle.toCircle ((1 / 6 : ℝ) : UnitAddCircle) : ℂ).re ∧
        (AddCircle.toCircle ((1 / 6 : ℝ) : UnitAddCircle) : ℂ).re < 3 / 5
      have hre_val : (AddCircle.toCircle ((1 / 6 : ℝ) : UnitAddCircle) : ℂ).re = 1 / 2 := by
        rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.exp_mul_I]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re,
          Complex.ofReal_im, mul_one, sub_zero]
        have h2 : (2 : ℝ) * Real.pi / 1 * (1 / 6) = Real.pi / 3 := by ring
        rw [h2, Real.cos_pi_div_three]
        ring
      rw [hre_val]
      norm_num
    have hvol_pos : (0 : ENNReal) < (volume : Measure UnitAddCircle) U := by
      have hvol_haar : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
        simp [AddCircle.volume_eq_smul_haarAddCircle]
      rw [hvol_haar]
      exact hU_open.measure_pos AddCircle.haarAddCircle hU_ne
    exact ne_of_gt (hvol_pos.trans_le (measure_mono hU_sub))
  intro hcons
  obtain ⟨ξ, hξS, n, hn_pos, hret⟩ := hcons.exists_mem_iterate_mem hS_meas.nullMeasurableSet hS_pos
  have hge := (hiter_ge n (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn_pos)) ξ hξS.1 hξS.2.1.le).2
  change 3 / 5 ≤ ((Complex.innerRadialMap (Complex.blaschkeFactor (-1 / 3 : ℂ)))^[n] ξ).re at hge
  linarith [hret.2.2]

end Dynamics

module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline
public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Analysis.Complex.Circle

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Geometry.Sphere.Connected

/-!
# Antipodal Jordan-Curve Lifts of Pseudolines on the 2-Sphere

This module establishes the two-sheeted spherical lift of pseudolines in the real projective plane
$\mathbb{RP}^2$, together with stereographic projection helpers from the punctured unit 2-sphere
$S^2 \setminus \{q\}$ onto $\mathbb{C}$:

1. **Stereographic projection on $S^2$**: Homeomorphism
   `PaperLib.LineArrangement.sphere2StereoHomeomorph q : ({q}ᶜ : Set S²) ≃ₜ ℂ` and inverse
   embedding `PaperLib.LineArrangement.sphere2StereoEmb q : ℂ → S²`, together with continuity,
   injectivity, openness, and round-trip lemmas.
2. **Antipodal Jordan-curve lift on $S^2$**: For every pseudoline $L \subseteq \mathbb{RP}^2$
   (`TopologicalSpace.IsPseudoline L`), the double-cover preimage $\pi^{-1}(L) \subseteq S^2$
   admits an antipodally equivariant homeomorphism $S^1 \simeq_t \pi^{-1}(L)$, and its spherical
   complement $S^2 \setminus \pi^{-1}(L)$ splits into two disjoint antipodal open connected
   hemispheres $H^+$ and $H^- = -H^+$.
3. **Hemisphere identification under stereographic projection**: For any puncture point
   $q_0 \in H^-$, the Jordan interior of the stereographic image of $\pi^{-1}(L)$ coincides with
   the preimage of $H^+$ under `sphere2StereoEmb q₀`.

All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.LineArrangement.sphere2StereoHomeomorph`, `PaperLib.LineArrangement.sphere2StereoEmb`:
  stereographic homeomorphism `({q}ᶜ : Set S²) ≃ₜ ℂ` and inverse embedding `ℂ → S²`.

## Main results

- `PaperLib.LineArrangement.exists_antipodal_homeomorph_circle_preimage_of_isPseudoline`:
  antipodally equivariant homeomorphism `Circle ≃ₜ ↥(TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L)` for
  any pseudoline `L` in $\mathbb{RP}^2$.
- `PaperLib.LineArrangement.exists_antipodal_hemispheres_of_isPseudoline`: decomposition of the
  complement of `TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L` in $S^2$ into two disjoint antipodal open
  connected hemispheres.
- `PaperLib.LineArrangement.jordanInside_sphere2StereoEmb_eq_hemisphere`: identification of the
  Jordan interior of `sphere2StereoEmb q₀ ⁻¹' (mk 2 ⁻¹' L)` with `sphere2StereoEmb q₀ ⁻¹' Hpos`.

## References

- B. Grünbaum, *Arrangements and Spreads*, CBMS Regional Conference Series in Mathematics, vol. 10,
  American Mathematical Society, Providence, RI, 1972, Chapter 3, ISBN 978-0-8218-1659-2.
- A. Björner, M. Las Vergnas, B. Sturmfels, N. White, G. M. Ziegler, *Oriented Matroids*, 2nd ed.,
  Encyclopedia of Mathematics and Its Applications, vol. 46, Cambridge University Press, 1999,
  Chapter 6, ISBN 978-0-521-77750-6.
* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

open Metric Set Topology TauCeti
open scoped LinearAlgebra.Projectivization unitInterval

namespace PaperLib.LineArrangement

/-! ### 1. Sphere, Antipodal Map, and Stereographic Projection Helpers -/

section SphereAndCircleHelpers

private abbrev Sphere2 : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private noncomputable abbrev rp2Mk : Sphere2 → TauCeti.RealProjectiveSpace 2 :=
  TauCeti.RealProjectiveSpace.mk 2

private lemma neg_ne_self_sphere2 (x : Sphere2) : -x ≠ x := by
  intro h
  have hval : -(x : EuclideanSpace ℝ (Fin 3)) = (x : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val h
  have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hval.symm
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) = 0 :=
    (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
  rw [hx0, norm_zero] at hnorm
  exact zero_ne_one hnorm

private lemma connectedSpace_sphere2 : ConnectedSpace Sphere2 := by
  have _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp [finrank_euclideanSpace]⟩
  exact isConnected_iff_connectedSpace.mp
    (TauCeti.isConnected_sphere_of_one_le (E := EuclideanSpace ℝ (Fin 3)) (n := 2) (by decide))

private lemma not_isOpen_singleton_of_connectedSpace {X : Type*} [TopologicalSpace X]
    [T1Space X] [ConnectedSpace X] {x y : X} (hxy : x ≠ y) :
    ¬ IsOpen ({x} : Set X) := by
  intro hopen
  have hcl : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hopen⟩
  have huniv : ({x} : Set X) = Set.univ :=
    (isClopen_iff.mp hcl).resolve_left (singleton_nonempty x).ne_empty
  exact hxy.symm (mem_singleton_iff.mp (huniv ▸ mem_univ y))

private lemma mem_closure_compl_singleton_of_connectedSpace {X : Type*} [TopologicalSpace X]
    [T1Space X] [ConnectedSpace X] {x y : X} (hxy : x ≠ y) :
    x ∈ closure ({x}ᶜ : Set X) := by
  by_contra hx
  have hopen : IsOpen ((closure ({x}ᶜ : Set X))ᶜ) := isClosed_closure.isOpen_compl
  have heq : (closure ({x}ᶜ : Set X))ᶜ = {x} := by
    ext z
    exact ⟨fun hz ↦ by_contra fun hzx ↦ hz (subset_closure hzx), fun h ↦ h ▸ hx⟩
  exact not_isOpen_singleton_of_connectedSpace hxy (heq ▸ hopen)

private noncomputable def negHomeomorphSphere2 : Sphere2 ≃ₜ Sphere2 where
  toEquiv := Equiv.neg Sphere2
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

private lemma neg_image_invol (s : Set Sphere2) : Neg.neg '' (Neg.neg '' s) = s := by
  ext x
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, h⟩ ↦ by simpa [← h] using hz,
    fun hx ↦ ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩

private lemma rp2Mk_preimage_image_of_neg_eq {s : Set Sphere2} (hs : Neg.neg '' s = s) :
    rp2Mk ⁻¹' (rp2Mk '' s) = s := by
  ext x
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 y x).mp hxy with rfl | rfl
  · exact hy
  · rw [← hs]; exact ⟨-x, by simpa using hy, neg_neg x⟩

private lemma disjoint_rp2Mk_image_of_neg_eq {s t : Set Sphere2}
    (hs : Neg.neg '' s = s) (hdisj : Disjoint s t) :
    Disjoint (rp2Mk '' s) (rp2Mk '' t) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  have hy' : y ∈ rp2Mk ⁻¹' (rp2Mk '' s) := ⟨x, hx, hxy.symm⟩
  rw [rp2Mk_preimage_image_of_neg_eq hs] at hy'
  exact Set.disjoint_left.mp hdisj hy' hy

private lemma circle_exp_pi : Circle.exp Real.pi = (-1 : Circle) :=
  Subtype.ext Complex.exp_pi_mul_I

private lemma circle_neg_ne_self (z : Circle) : -z ≠ z := by
  intro h
  have hval : -(z : ℂ) = (z : ℂ) := congrArg Subtype.val h
  have hz0 : (z : ℂ) = 0 :=
    (mul_eq_zero.mp (by linear_combination -hval : (2 : ℂ) * (z : ℂ) = 0)).resolve_left two_ne_zero
  exact Circle.coe_ne_zero z hz0

/-- Stereographic projection from the punctured unit 2-sphere $S^2 \setminus \{q\}$ onto
$\mathbb{C}$, obtained by composing `stereographic' 2 q` with the standard orthonormal basis
$(1, i)$ of $\mathbb{C}$ over $\mathbb{R}$. -/
noncomputable def sphere2StereoHomeomorph
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ({q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ ℂ := by
  let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨by simp [finrank_euclideanSpace]⟩
  let st := stereographic' 2 q
  let e1 : ({q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ≃ₜ
      EuclideanSpace ℝ (Fin 2) :=
    ((Homeomorph.setCongr (stereographic'_source q).symm).trans st.toHomeomorphSourceTarget).trans
      ((Homeomorph.setCongr (stereographic'_target q)).trans (Homeomorph.Set.univ _))
  exact e1.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph

/-- Inverse stereographic embedding $\mathbb{C} \hookrightarrow S^2$ based at the puncture point
$q \in S^2$. -/
noncomputable def sphere2StereoEmb
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  fun z ↦ ((sphere2StereoHomeomorph q).symm z).val

/-- Definitional unfolding of `PaperLib.LineArrangement.sphere2StereoEmb`. -/
lemma sphere2StereoEmb_def (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere2StereoEmb q = fun z ↦ ((sphere2StereoHomeomorph q).symm z).val := by rfl

/-- Evaluation formula for `PaperLib.LineArrangement.sphere2StereoEmb`. -/
lemma sphere2StereoEmb_apply (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (z : ℂ) :
    sphere2StereoEmb q z = ((sphere2StereoHomeomorph q).symm z).val := by rfl

/-- The inverse stereographic embedding `sphere2StereoEmb q` is continuous. -/
theorem continuous_sphere2StereoEmb (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Continuous (sphere2StereoEmb q) :=
  continuous_subtypeVal.comp (sphere2StereoHomeomorph q).symm.continuous

/-- The inverse stereographic embedding `sphere2StereoEmb q` is injective. -/
theorem injective_sphere2StereoEmb (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Injective (sphere2StereoEmb q) :=
  Subtype.val_injective.comp (sphere2StereoHomeomorph q).symm.injective

/-- The inverse stereographic embedding `sphere2StereoEmb q` is an open map. -/
theorem isOpenMap_sphere2StereoEmb (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsOpenMap (sphere2StereoEmb q) :=
  isOpen_compl_singleton.isOpenMap_subtypeVal.comp (sphere2StereoHomeomorph q).symm.isOpenMap

/-- The range of `sphere2StereoEmb q` is the punctured sphere $S^2 \setminus \{q\}$. -/
theorem range_sphere2StereoEmb (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Set.range (sphere2StereoEmb q) =
      ({q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  ext x
  exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ ((sphere2StereoHomeomorph q).symm z).property,
    fun hx ↦ ⟨sphere2StereoHomeomorph q ⟨x, hx⟩, by simp [sphere2StereoEmb]⟩⟩

/-- No point in the image of `sphere2StereoEmb q` equals the puncture point `q`. -/
theorem sphere2StereoEmb_ne (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (z : ℂ) :
    sphere2StereoEmb q z ≠ q :=
  ((sphere2StereoHomeomorph q).symm z).property

/-- Left inverse relation between `sphere2StereoEmb q` and `sphere2StereoHomeomorph q`. -/
@[simp]
theorem sphere2StereoEmb_sphere2StereoHomeomorph
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (x : ({q}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))) :
    sphere2StereoEmb q (sphere2StereoHomeomorph q x) = x.val := by
  simp [sphere2StereoEmb]

/-- Right inverse relation between `sphere2StereoHomeomorph q` and `sphere2StereoEmb q`. -/
@[simp]
theorem sphere2StereoHomeomorph_sphere2StereoEmb
    (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (z : ℂ) :
    sphere2StereoHomeomorph q ⟨sphere2StereoEmb q z, sphere2StereoEmb_ne q z⟩ = z := by
  simp [sphere2StereoEmb]

private noncomputable abbrev stereoEquiv (q : Sphere2) : ({q}ᶜ : Set Sphere2) ≃ₜ ℂ :=
  sphere2StereoHomeomorph q

private noncomputable abbrev stereoEmb (q : Sphere2) : ℂ → Sphere2 :=
  sphere2StereoEmb q

private lemma continuous_stereoEmb (q : Sphere2) : Continuous (stereoEmb q) :=
  continuous_sphere2StereoEmb q

private lemma injective_stereoEmb (q : Sphere2) : Function.Injective (stereoEmb q) :=
  injective_sphere2StereoEmb q

private lemma isOpenMap_stereoEmb (q : Sphere2) : IsOpenMap (stereoEmb q) :=
  isOpenMap_sphere2StereoEmb q

private lemma range_stereoEmb (q : Sphere2) : Set.range (stereoEmb q) = ({q}ᶜ : Set Sphere2) :=
  range_sphere2StereoEmb q

private lemma stereoEmb_ne (q : Sphere2) (z : ℂ) : stereoEmb q z ≠ q :=
  sphere2StereoEmb_ne q z

private lemma stereoEmb_stereoEquiv (q : Sphere2) (x : ({q}ᶜ : Set Sphere2)) :
    stereoEmb q (sphere2StereoHomeomorph q x) = x.val :=
  sphere2StereoEmb_sphere2StereoHomeomorph q x

private lemma stereoEquiv_stereoEmb (q : Sphere2) (z : ℂ) :
    sphere2StereoHomeomorph q ⟨stereoEmb q z, stereoEmb_ne q z⟩ = z :=
  sphere2StereoHomeomorph_sphere2StereoEmb q z

private lemma stereoEmb_image_preimage {q : Sphere2} {S : Set Sphere2} (hq : q ∉ S) :
    stereoEmb q '' (stereoEmb q ⁻¹' S) = S := by
  rw [image_preimage_eq_iff, range_stereoEmb]
  exact fun y hy hyq ↦ hq (mem_singleton_iff.mp hyq ▸ hy)

private lemma stereoEmb_filledHull_eq {q : Sphere2} {S : Set Sphere2} (hq : q ∉ S) :
    stereoEmb q '' TauCeti.filledHull (stereoEmb q ⁻¹' S) =
      stereoEmb q '' TauCeti.jordanInside (stereoEmb q ⁻¹' S) ∪ S := by
  nth_rw 3 [← stereoEmb_image_preimage hq]
  rw [← image_union]
  congr 1
  ext z
  rw [TauCeti.jordanInside_def]
  by_cases hz : z ∈ stereoEmb q ⁻¹' S
  · simp [hz, TauCeti.subset_filledHull hz]
  · simp [hz]

private lemma isJordanCurve_preimage_stereoEmb {q : Sphere2} {S : Set Sphere2}
    (hq : q ∉ S) (he : Nonempty (Circle ≃ₜ ↥S)) :
    TauCeti.IsJordanCurve (stereoEmb q ⁻¹' S) := by
  obtain ⟨e⟩ := he
  rw [TauCeti.isJordanCurve_iff]
  let f : Circle → ℂ := fun z ↦ stereoEquiv q ⟨(e z).val, fun h ↦ hq (h ▸ (e z).property)⟩
  have hf_cont : Continuous f :=
    (stereoEquiv q).continuous.comp <|
      (continuous_subtypeVal.comp e.continuous).subtype_mk _
  have hf_inj : Function.Injective f := fun z₁ z₂ h ↦ by
    have h1 := (stereoEquiv q).injective h
    exact e.injective (Subtype.ext (congrArg (fun x : ({q}ᶜ : Set Sphere2) ↦ x.val) h1))
  have hf_range : Set.range f = stereoEmb q ⁻¹' S := by
    ext w
    refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun hw ↦ ⟨e.symm ⟨stereoEmb q w, hw⟩, ?_⟩⟩
    · rw [← hz]; change stereoEmb q (stereoEquiv q _) ∈ S; rw [stereoEmb_stereoEquiv]; exact
        (e z).property
    · simp [f]
  let g : Circle → ↥(stereoEmb q ⁻¹' S) := fun z ↦ ⟨f z, hf_range ▸ mem_range_self z⟩
  have hg_bij : Function.Bijective g :=
    ⟨fun z₁ z₂ h ↦ hf_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
      obtain ⟨z, hz⟩ := hf_range.symm ▸ hw; exact ⟨z, Subtype.ext hz⟩⟩
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hg_bij)
    (hf_cont.subtype_mk _)).symm⟩

end SphereAndCircleHelpers

/-! ### 2. Antipodal Jordan-Curve Lift and Hemispheres for a Single Pseudoline -/

section SinglePseudolineLift

private noncomputable def pseudolineLoop {L : Set (TauCeti.RealProjectiveSpace 2)}
    (e : Circle ≃ₜ ↥L) : C(I, TauCeti.RealProjectiveSpace 2) :=
  ⟨fun t ↦ (e (Circle.exp (2 * Real.pi * (t : ℝ))) : TauCeti.RealProjectiveSpace 2),
    continuous_subtypeVal.comp <| e.continuous.comp <|
      Circle.exp.continuous.comp (continuous_const.mul continuous_subtypeVal)⟩

private noncomputable def pseudolineLoopLift {L : Set (TauCeti.RealProjectiveSpace 2)}
    (e : Circle ≃ₜ ↥L) {x₀ : Sphere2} (hx₀ : rp2Mk x₀ = (e 1 : TauCeti.RealProjectiveSpace 2)) :
    C(I, Sphere2) :=
  (TauCeti.RealProjectiveSpace.isCoveringMap_mk (n := 2)).liftPath (pseudolineLoop e) x₀ (by
    change (e (Circle.exp (2 * Real.pi * (0 : ℝ))) : TauCeti.RealProjectiveSpace 2) = rp2Mk x₀
    simp [hx₀])

private lemma liftPath_range_props {L : Set (TauCeti.RealProjectiveSpace 2)}
    (e : Circle ≃ₜ ↥L) {x₀ : Sphere2} (hx₀ : rp2Mk x₀ = (e 1 : TauCeti.RealProjectiveSpace 2)) :
    let γLift : C(I, Sphere2) := pseudolineLoopLift e hx₀
    (∀ t, rp2Mk (γLift t) =
        (e (Circle.exp (2 * Real.pi * (t : ℝ))) : TauCeti.RealProjectiveSpace 2)) ∧
    γLift 0 = x₀ ∧
    (γLift 1 = x₀ ∨ γLift 1 = -x₀) ∧
    (∀ {s t : I}, (s : ℝ) < 1 → (t : ℝ) < 1 → γLift s = γLift t → s = t) ∧
    (∀ {s t : I}, (s : ℝ) < 1 → (t : ℝ) < 1 → γLift s ≠ -γLift t) ∧
    (rp2Mk ⁻¹' L = Set.range γLift ∪ Neg.neg '' Set.range γLift) := by
  intro γLift
  let γ : C(I, TauCeti.RealProjectiveSpace 2) := pseudolineLoop e
  have hlifts : ∀ t : I, rp2Mk (γLift t) = γ t := fun t ↦
    congrFun ((TauCeti.RealProjectiveSpace.isCoveringMap_mk (n := 2)).liftPath_lifts
      (γ := γ) (e := x₀) (γ_0 := by
        change (e (Circle.exp (2 * Real.pi * (0 : ℝ))) : TauCeti.RealProjectiveSpace 2) = rp2Mk x₀
        simp [hx₀])) t
  have h0 : γLift 0 = x₀ :=
    (TauCeti.RealProjectiveSpace.isCoveringMap_mk (n := 2)).liftPath_zero γ x₀ _
  have h1 : γLift 1 = x₀ ∨ γLift 1 = -x₀ := by
    apply (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 (γLift 1) x₀).mp
    change rp2Mk (γLift 1) = rp2Mk x₀
    rw [hlifts 1]
    change (e (Circle.exp (2 * Real.pi * (1 : ℝ))) : TauCeti.RealProjectiveSpace 2) = rp2Mk x₀
    simp [Circle.exp_two_pi, hx₀]
  have hexp_eq : ∀ {s t : I}, (s : ℝ) < 1 → (t : ℝ) < 1 →
      rp2Mk (γLift s) = rp2Mk (γLift t) → s = t := by
    intro s t hs ht hmk
    rw [hlifts s, hlifts t] at hmk
    have heq : Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) :=
      e.injective (Subtype.ext hmk)
    have h2pi := (Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith [Real.pi_pos]))
      ⟨by nlinarith [s.property.1, Real.pi_pos], by nlinarith [hs, Real.pi_pos]⟩
      ⟨by nlinarith [t.property.1, Real.pi_pos], by nlinarith [ht, Real.pi_pos]⟩ heq
    exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) h2pi)
  have hanti : ∀ {s t : I}, (s : ℝ) < 1 → (t : ℝ) < 1 → γLift s ≠ -γLift t :=
    fun {s t} hs ht hst ↦ by
      have := hexp_eq hs ht (by
        rw [hst]; exact TauCeti.RealProjectiveSpace.mk_neg 2 (γLift t))
      subst this
      exact neg_ne_self_sphere2 (γLift s) hst.symm
  have hpre : rp2Mk ⁻¹' L = Set.range γLift ∪ Neg.neg '' Set.range γLift := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · let z : Circle := e.symm ⟨rp2Mk x, hx⟩
      have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
      obtain ⟨u, hu, hzu⟩ := AddCircle.eq_coe_Ico ((AddCircle.homeomorphCircle one_ne_zero).symm z)
      have hz_eq : z = Circle.exp (2 * Real.pi * u) := by
        have := congrArg (AddCircle.homeomorphCircle one_ne_zero) hzu
        simp only [Homeomorph.apply_symm_apply, AddCircle.homeomorphCircle_apply,
          AddCircle.toCircle_apply_mk, div_one] at this
        exact this.symm
      let t : I := ⟨u, hu.1, hu.2.le⟩
      have hmk : rp2Mk x = rp2Mk (γLift t) := by
        rw [hlifts t]
        change rp2Mk x = (e (Circle.exp (2 * Real.pi * u)) : TauCeti.RealProjectiveSpace 2)
        rw [← hz_eq]; simp [z]
      rcases (TauCeti.RealProjectiveSpace.mk_eq_mk_iff 2 x (γLift t)).mp hmk with rfl | rfl
      · exact Or.inl ⟨t, rfl⟩
      · exact Or.inr ⟨γLift t, ⟨t, rfl⟩, rfl⟩
    · rcases hx with ⟨t, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩
      · change rp2Mk (γLift t) ∈ L; rw [hlifts t]; exact (e _).property
      · change TauCeti.RealProjectiveSpace.mk 2 (-γLift t) ∈ L
        rw [TauCeti.RealProjectiveSpace.mk_neg]
        change rp2Mk (γLift t) ∈ L; rw [hlifts t]; exact (e _).property
  exact ⟨hlifts, h0, h1, fun hs ht hst ↦ hexp_eq hs ht (congrArg rp2Mk hst), hanti, hpre⟩

private lemma circle_homeomorph_range_of_closed_lift {γLift : C(I, Sphere2)}
    (h01 : γLift 0 = γLift 1)
    (hinj : ∀ {s t : I}, (s : ℝ) < 1 → (t : ℝ) < 1 → γLift s = γLift t → s = t) :
    Nonempty (Circle ≃ₜ ↥(Set.range γLift)) := by
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g : ℝ → Sphere2 := fun u ↦ γLift (Set.projIcc 0 1 zero_le_one u)
  have hg01 : g 0 = g (0 + 1) := by
    simp only [g, zero_add]
    have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
    have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
    rw [hp0, hp1, h01]
  let G : AddCircle (1 : ℝ) → Sphere2 := AddCircle.liftIco (1 : ℝ) 0 g
  have hG_cont : Continuous G :=
    AddCircle.liftIco_continuous hg01 (γLift.continuous.comp continuous_projIcc).continuousOn
  have hG_inj : Function.Injective G := by
    intro a b hab
    obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨v, hv, rfl⟩ := AddCircle.eq_coe_Ico b
    dsimp only [G] at hab
    rw [AddCircle.liftIco_zero_coe_apply hu, AddCircle.liftIco_zero_coe_apply hv] at hab
    have hpu : Set.projIcc (0 : ℝ) 1 zero_le_one u = ⟨u, hu.1, hu.2.le⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨hu.1, hu.2.le⟩
    have hpv : Set.projIcc (0 : ℝ) 1 zero_le_one v = ⟨v, hv.1, hv.2.le⟩ :=
      Set.projIcc_of_mem zero_le_one ⟨hv.1, hv.2.le⟩
    dsimp only [g] at hab; rw [hpu, hpv] at hab
    exact congrArg ((↑) : ℝ → AddCircle (1 : ℝ)) (congrArg Subtype.val (hinj hu.2 hv.2 hab))
  have hG_range : Set.range G = Set.range γLift := by
    ext y
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨t, ht⟩ ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
      rw [← ha]; dsimp only [G]
      rw [AddCircle.liftIco_zero_coe_apply hu]; exact ⟨_, rfl⟩
    · subst ht
      by_cases ht : (t : ℝ) < 1
      · refine ⟨((t : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        dsimp only [G]; rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, ht⟩]
        dsimp only [g]; congr 1; exact Set.projIcc_of_mem zero_le_one t.property
      · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
        refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
        dsimp only [G]; rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, zero_lt_one⟩]
        dsimp only [g]
        have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
        rw [hp0, ht1, h01]
  let eAdd : AddCircle (1 : ℝ) ≃ₜ ↥(Set.range γLift) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun a ↦ ⟨G a, hG_range ▸ mem_range_self a⟩)
        ⟨fun a b h ↦ hG_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
          obtain ⟨a, ha⟩ := hG_range.symm ▸ hy; exact ⟨a, Subtype.ext ha⟩⟩)
      (hG_cont.subtype_mk _)
  exact ⟨(AddCircle.homeomorphCircle one_ne_zero).symm.trans eAdd⟩

private lemma liftPath_one_eq_neg {L : Set (TauCeti.RealProjectiveSpace 2)}
    (hL : TopologicalSpace.IsPseudoline L)
    (e : Circle ≃ₜ ↥L) {x₀ : Sphere2}
    (hx₀ : rp2Mk x₀ = (e 1 : TauCeti.RealProjectiveSpace 2)) :
    pseudolineLoopLift e hx₀ 1 = -x₀ := by
  let γLift : C(I, Sphere2) := pseudolineLoopLift e hx₀
  classical
  obtain ⟨_, h0, h1_or, hinj, hanti, hpre⟩ := liftPath_range_props e hx₀
  rcases h1_or with h1 | h1
  · exfalso
    let C₁ : Set Sphere2 := Set.range γLift
    have hdisj_C₁ : Disjoint C₁ (Neg.neg '' C₁) := by
      rw [Set.disjoint_left]
      rintro _ ⟨s, rfl⟩ ⟨_, ⟨t, rfl⟩, hst⟩
      have hst' : γLift s = -γLift t := hst.symm
      have hzlt : ((0 : I) : ℝ) < 1 := by norm_num
      by_cases hs : (s : ℝ) < 1 <;> by_cases ht : (t : ℝ) < 1
      · exact hanti hs ht hst'
      · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
        rw [ht1, h1, ← h0] at hst'; exact hanti hs hzlt hst'
      · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (not_lt.mp hs))
        rw [hs1, h1, ← h0] at hst'; exact hanti hzlt ht hst'
      · have hs1 : s = 1 := Subtype.ext (le_antisymm s.property.2 (not_lt.mp hs))
        have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
        rw [hs1, ht1, h1, ← h0] at hst'; exact neg_ne_self_sphere2 (γLift 0) hst'.symm
    obtain ⟨eC₁⟩ := circle_homeomorph_range_of_closed_lift (h0.trans h1.symm) hinj
    let q : Sphere2 := -x₀
    have hq_mem : q ∈ Neg.neg '' C₁ := ⟨x₀, ⟨0, h0⟩, rfl⟩
    have hq_notMem : q ∉ C₁ := fun hqC ↦ Set.disjoint_left.mp hdisj_C₁ hqC hq_mem
    let J₁ : Set ℂ := stereoEmb q ⁻¹' C₁
    have hJ₁ : TauCeti.IsJordanCurve J₁ := isJordanCurve_preimage_stereoEmb hq_notMem ⟨eC₁⟩
    let B₁ : Set Sphere2 := stereoEmb q '' TauCeti.jordanInside J₁
    have hB₁_open : IsOpen B₁ := isOpenMap_stereoEmb q _ hJ₁.isOpen_jordanInside
    have hB₁_conn : IsConnected B₁ :=
      hJ₁.isConnected_jordanInside.image (stereoEmb q) (continuous_stereoEmb q).continuousOn
    have hclB₁ : closure B₁ = stereoEmb q '' TauCeti.filledHull J₁ := by
      refine Subset.antisymm
        (closure_minimal (image_mono (TauCeti.jordanInside_subset_filledHull J₁))
          (hJ₁.isCompact_filledHull.image (continuous_stereoEmb q)).isClosed) ?_
      rw [← hJ₁.closure_jordanInside]
      exact image_closure_subset_closure_image (continuous_stereoEmb q)
    have hclB₁_union : closure B₁ = B₁ ∪ C₁ := by
      rw [hclB₁, stereoEmb_filledHull_eq hq_notMem]
    have hdisj_B₁_C₁ : Disjoint B₁ C₁ := by
      rw [← stereoEmb_image_preimage hq_notMem]
      exact disjoint_image_of_injective (injective_stereoEmb q)
        (TauCeti.disjoint_jordanInside_self J₁)
    have hfrB₁ : frontier B₁ = C₁ := by
      rw [hB₁_open.frontier_eq, hclB₁_union, union_sdiff_cancel_left hdisj_B₁_C₁.inter_eq.subset]
    -- Show `Disjoint B₁ (Neg.neg '' C₁)` via connectedness of `(Neg.neg '' C₁) \ {q}`.
    have hdisj_B₁_negC₁ : Disjoint B₁ (Neg.neg '' C₁) := by
      let K : Set ℂ := stereoEmb q ⁻¹' (Neg.neg '' C₁)
      let eNegC₁ : Circle ≃ₜ ↥(Neg.neg '' C₁) := eC₁.trans (negHomeomorphSphere2.image C₁)
      let w₀ : Circle := eNegC₁.symm ⟨q, hq_mem⟩
      let fK : ({w₀}ᶜ : Set Circle) → ℂ := fun z ↦
        stereoEquiv q ⟨(eNegC₁ z.val).val, fun h ↦ z.property
          (eNegC₁.injective ((Subtype.ext h : eNegC₁ z.val = ⟨q, hq_mem⟩).trans
            (eNegC₁.apply_symm_apply _).symm))⟩
      have hK_eq : K = Set.range fK := by
        ext z
        refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
        · have hne : eNegC₁.symm ⟨stereoEmb q z, hz⟩ ≠ w₀ := fun heq ↦
            stereoEmb_ne q z (congrArg Subtype.val
              ((eNegC₁.apply_symm_apply _).symm.trans ((congrArg eNegC₁ heq).trans
                (eNegC₁.apply_symm_apply _))))
          exact ⟨⟨eNegC₁.symm ⟨stereoEmb q z, hz⟩, hne⟩, by simp [fK]⟩
        · rw [← hw]; change stereoEmb q (stereoEquiv q _) ∈ Neg.neg '' C₁
          rw [stereoEmb_stereoEquiv]; exact (eNegC₁ w.val).property
      have hK_preconn : IsPreconnected K := by
        rw [hK_eq, ← Set.image_univ]
        have _ : ConnectedSpace ({w₀}ᶜ : Set Circle) :=
          isConnected_iff_connectedSpace.mp (Circle.isPathConnected_compl_singleton w₀).isConnected
        have hfK_cont : Continuous fK :=
          (stereoEquiv q).continuous.comp <|
            (continuous_subtypeVal.comp
              (eNegC₁.continuous.comp continuous_subtypeVal)).subtype_mk _
        exact (isConnected_univ.image fK hfK_cont.continuousOn).isPreconnected
      rcases hJ₁.subset_jordanInside_or_jordanOutside hK_preconn
          (hdisj_C₁.symm.preimage (stereoEmb q)) with hKin | hKout
      · exfalso
        have hsub : (Neg.neg '' C₁) \ {q} ⊆ closure B₁ := by
          rintro y ⟨hy, hyq⟩
          rw [hclB₁]
          refine ⟨stereoEquiv q ⟨y, hyq⟩,
            TauCeti.jordanInside_subset_filledHull J₁ (hKin ?_), stereoEmb_stereoEquiv q ⟨y, hyq⟩⟩
          change stereoEmb q (stereoEquiv q ⟨y, hyq⟩) ∈ Neg.neg '' C₁
          rwa [stereoEmb_stereoEquiv]
        have hw₀_cl : w₀ ∈ closure ({w₀}ᶜ : Set Circle) :=
          mem_closure_compl_singleton_of_connectedSpace (circle_neg_ne_self w₀).symm
        have hq_cl : q ∈ closure ((Neg.neg '' C₁) \ {q}) := by
          have hmem : (⟨q, hq_mem⟩ : ↥(Neg.neg '' C₁)) = eNegC₁ w₀ :=
            (eNegC₁.apply_symm_apply ⟨q, hq_mem⟩).symm
          have hsub_im : (fun w : Circle ↦ (eNegC₁ w).val) '' ({w₀}ᶜ : Set Circle) ⊆
              (Neg.neg '' C₁) \ {q} := by
            rintro _ ⟨w, hw, rfl⟩
            exact ⟨(eNegC₁ w).property,
              fun h ↦ hw (eNegC₁.injective (Subtype.ext (h.trans (congrArg Subtype.val hmem))))⟩
          have h1' := image_closure_subset_closure_image
            (continuous_subtypeVal.comp eNegC₁.continuous) ⟨w₀, hw₀_cl, rfl⟩
          change (eNegC₁ w₀).val ∈ closure ((fun w : Circle ↦ (eNegC₁ w).val) ''
              ({w₀}ᶜ : Set Circle))
            at h1'
          rw [← hmem] at h1'
          exact closure_mono hsub_im h1'
        obtain ⟨z, -, hz⟩ := hclB₁ ▸ (closure_minimal hsub isClosed_closure) hq_cl
        exact stereoEmb_ne q z hz
      · rw [Set.disjoint_left]
        rintro _ ⟨z, hzI, rfl⟩ hneg
        exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside J₁) hzI (hKout hneg)
    -- Mirror `B₁` to `B₂ := -B₁` and contradict connectedness of `Lᶜ`.
    let B₂ : Set Sphere2 := Neg.neg '' B₁
    have hB₂_open : IsOpen B₂ := negHomeomorphSphere2.isOpenMap _ hB₁_open
    have hclB₂ : closure B₂ = B₂ ∪ Neg.neg '' C₁ := by
      change closure (negHomeomorphSphere2 '' B₁) = _
      rw [← negHomeomorphSphere2.image_closure B₁, hclB₁_union, image_union]; rfl
    have hdisj_B₂_negC₁ : Disjoint B₂ (Neg.neg '' C₁) :=
      disjoint_image_of_injective negHomeomorphSphere2.injective hdisj_B₁_C₁
    have hdisj_B₂_C₁ : Disjoint B₂ C₁ := by
      rw [← neg_image_invol C₁]
      exact disjoint_image_of_injective negHomeomorphSphere2.injective hdisj_B₁_negC₁
    have hfrB₂ : frontier B₂ = Neg.neg '' C₁ := by
      rw [hB₂_open.frontier_eq, hclB₂, union_sdiff_cancel_left hdisj_B₂_negC₁.inter_eq.subset]
    have hdisj_B₁_B₂ : Disjoint B₁ B₂ := by
      rw [Set.disjoint_left]
      intro y hy₁ hy₂
      have hB₁_cov : B₁ ⊆ B₂ ∪ (closure B₂)ᶜ := fun x hx ↦
        if hx2 : x ∈ B₂ then Or.inl hx2 else Or.inr fun hcl ↦ by
          rcases hclB₂ ▸ hcl with hx2' | hxC
          · exact hx2 hx2'
          · exact Set.disjoint_left.mp hdisj_B₁_negC₁ hx hxC
      have hsub12 : B₁ ⊆ B₂ :=
        hB₁_conn.isPreconnected.subset_left_of_subset_union hB₂_open isClosed_closure.isOpen_compl
          (disjoint_compl_right.mono_left subset_closure) hB₁_cov ⟨y, hy₁, hy₂⟩
      have hB₁_eq_B₂ : B₁ = B₂ := Subset.antisymm hsub12 (by
        have := image_mono (f := Neg.neg) hsub12; rwa [neg_image_invol] at this)
      have hC₁_eq_neg : C₁ = Neg.neg '' C₁ :=
        calc C₁ = frontier B₁ := hfrB₁.symm
          _ = frontier B₂ := by rw [hB₁_eq_B₂]
          _ = Neg.neg '' C₁ := hfrB₂
      exact Set.disjoint_left.mp hdisj_C₁ ⟨0, h0⟩ (hC₁_eq_neg ▸ ⟨0, h0⟩)
    have hdisj_cl : Disjoint (closure B₁) (closure B₂) := by
      rw [hclB₁_union, hclB₂]
      exact (hdisj_B₁_B₂.union_right hdisj_B₁_negC₁).union_left
        (hdisj_B₂_C₁.symm.union_right hdisj_C₁)
    let W : Set Sphere2 := B₁ ∪ B₂
    let A : Set Sphere2 := (closure B₁ ∪ closure B₂)ᶜ
    have hA_ne : A.Nonempty := by
      by_contra hA_empty
      rw [Set.not_nonempty_iff_eq_empty, compl_empty_iff] at hA_empty
      have hcl1_eq : closure B₁ = (closure B₂)ᶜ := by
        ext x
        exact ⟨fun hx hx2 ↦ Set.disjoint_left.mp hdisj_cl hx hx2,
          fun hx2 ↦ (hA_empty ▸ mem_univ x : x ∈ closure B₁ ∪ closure B₂).resolve_right hx2⟩
      have hcl1_clopen : IsClopen (closure B₁) :=
        ⟨isClosed_closure, hcl1_eq ▸ isClosed_closure.isOpen_compl⟩
      have _ : ConnectedSpace Sphere2 := connectedSpace_sphere2
      have hcl1_univ : closure B₁ = Set.univ :=
        (isClopen_iff.mp hcl1_clopen).resolve_left (hB₁_conn.nonempty.mono subset_closure).ne_empty
      obtain ⟨y, hy⟩ := hB₁_conn.nonempty
      exact Set.disjoint_left.mp hdisj_cl (hcl1_univ ▸ mem_univ (-y)) (subset_closure ⟨y, hy, rfl⟩)
    have hW_neg : Neg.neg '' W = W := by
      dsimp only [W, B₂]; rw [image_union, neg_image_invol, union_comm]
    have hcl_union_eq : closure B₁ ∪ closure B₂ = W ∪ rp2Mk ⁻¹' L := by
      rw [hclB₁_union, hclB₂, hpre]; ext x; simp only [W, B₂, mem_union]; tauto
    have hdisj_W_pre : Disjoint W (rp2Mk ⁻¹' L) := by
      rw [hpre]
      exact (hdisj_B₁_C₁.union_right hdisj_B₁_negC₁).union_left
        (hdisj_B₂_C₁.union_right hdisj_B₂_negC₁)
    have hWA_union : W ∪ A = (rp2Mk ⁻¹' L)ᶜ := by
      ext x
      simp only [A, hcl_union_eq, mem_union, mem_compl_iff, not_or]
      exact ⟨fun h ↦ h.elim (fun hxW hxL ↦ Set.disjoint_left.mp hdisj_W_pre hxW hxL) fun h ↦ h.2,
        fun hxL ↦ if hxW : x ∈ W then Or.inl hxW else Or.inr ⟨hxW, hxL⟩⟩
    have hdisj_WA : Disjoint W A :=
      Set.disjoint_left.mpr fun x hxW hxA ↦ hxA (hcl_union_eq ▸ Or.inl hxW)
    have hπ_disj : Disjoint (rp2Mk '' W) (rp2Mk '' A) :=
      disjoint_rp2Mk_image_of_neg_eq hW_neg hdisj_WA
    have hπ_cov : Lᶜ ⊆ rp2Mk '' W ∪ rp2Mk '' A := fun p hp ↦ by
      obtain ⟨x, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 p
      rw [← image_union, hWA_union]; exact mem_image_of_mem rp2Mk hp
    have hπW_inter : (Lᶜ ∩ rp2Mk '' W).Nonempty := by
      obtain ⟨x, hxW⟩ := hB₁_conn.nonempty.mono subset_union_left
      exact ⟨rp2Mk x, fun hxL ↦ Set.disjoint_left.mp hdisj_W_pre hxW hxL, ⟨x, hxW, rfl⟩⟩
    have hπA_inter : (Lᶜ ∩ rp2Mk '' A).Nonempty := by
      obtain ⟨x, hxA⟩ := hA_ne
      exact ⟨rp2Mk x, fun hxL ↦ hxA (hcl_union_eq ▸ Or.inr hxL), ⟨x, hxA, rfl⟩⟩
    have hnot := hL.isConnected_compl.isPreconnected _ _
      (TauCeti.RealProjectiveSpace.isOpenMap_mk 2 W (hB₁_open.union hB₂_open))
      (TauCeti.RealProjectiveSpace.isOpenMap_mk 2 A
        (isClosed_closure.union isClosed_closure).isOpen_compl)
      hπ_cov hπW_inter hπA_inter
    rw [hπ_disj.inter_eq, inter_empty] at hnot
    exact hnot.ne_empty rfl
  · exact h1

/-- **Antipodal Jordan-curve lift of a pseudoline**: For every pseudoline
$L \subseteq \mathbb{RP}^2$, its double-cover preimage $\pi^{-1}(L) \subseteq S^2$ admits an
antipodally equivariant homeomorphism $S^1 \simeq_t \pi^{-1}(L)$. -/
theorem exists_antipodal_homeomorph_circle_preimage_of_isPseudoline
    {L : Set (TauCeti.RealProjectiveSpace 2)} (hL : TopologicalSpace.IsPseudoline L) :
    ∃ e : Circle ≃ₜ ↥(TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L),
      ∀ z : Circle,
        (e (-z) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = -(e z : _) := by
  obtain ⟨eL⟩ := hL.nonempty_homeomorph_circle
  let e : Circle ≃ₜ ↥L := eL.symm
  obtain ⟨x₀, hx₀⟩ :=
    TauCeti.RealProjectiveSpace.mk_surjective 2 (e 1 : TauCeti.RealProjectiveSpace 2)
  let γLift : C(I, Sphere2) := pseudolineLoopLift e hx₀
  obtain ⟨_, h0, _, hinj, hanti, hpre⟩ := liftPath_range_props e hx₀
  change γLift 0 = x₀ at h0
  change rp2Mk ⁻¹' L = Set.range γLift ∪ Neg.neg '' Set.range γLift at hpre
  have h1 : γLift 1 = -x₀ := liftPath_one_eq_neg hL e hx₀
  have _ : Fact ((0 : ℝ) < 2) := ⟨by norm_num⟩
  let h : ℝ → Sphere2 := fun u ↦
    if u ≤ 1 then γLift (Set.projIcc 0 1 zero_le_one u)
    else -γLift (Set.projIcc 0 1 zero_le_one (u - 1))
  have hp0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
  have hp1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
  have hh02 : h 0 = h (0 + 2) := by
    simp only [h, zero_add, zero_le_one, ↓reduceIte, show ¬ (2 : ℝ) ≤ 1 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, hp0, hp1, h0, h1, neg_neg]
  have hh_cont : ContinuousOn h (Set.Icc 0 (0 + 2)) := by
    rw [zero_add, ← Set.Icc_union_Icc_eq_Icc zero_le_one (by norm_num : (1 : ℝ) ≤ 2)]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact (γLift.continuous.comp (continuous_projIcc (h := zero_le_one))).continuousOn.congr
        fun u hu ↦ by simp [h, hu.2]
    · refine ((γLift.continuous.comp
        ((continuous_projIcc (h := zero_le_one)).comp
          (continuous_id.sub (continuous_const (y := (1 : ℝ)))))).neg).continuousOn.congr
        fun u hu ↦ ?_
      rcases eq_or_lt_of_le hu.1 with rfl | hlt
      · simp [h, h1, h0]
      · simp [h, not_le.mpr hlt]
  let H : AddCircle (2 : ℝ) → Sphere2 := AddCircle.liftIco (2 : ℝ) 0 h
  have hH_cont : Continuous H := AddCircle.liftIco_continuous hh02 hh_cont
  have hH_shift : ∀ a : AddCircle (2 : ℝ), H (a + ((1 : ℝ) : AddCircle (2 : ℝ))) = -H a := by
    intro a
    obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
    dsimp only [H]
    rw [AddCircle.liftIco_zero_coe_apply hu, ← AddCircle.coe_add]
    by_cases hu1 : u < 1
    · rw [AddCircle.liftIco_zero_coe_apply ⟨by linarith [hu.1], by linarith⟩]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simp only [h, zero_add, zero_le_one, le_refl, ↓reduceIte, hp0, hp1, h0, h1]
      · simp [h, hu1.le, show ¬ u + 1 ≤ 1 by linarith]
    · have hge : 1 ≤ u := not_lt.mp hu1
      have hmod : ((u + 1 : ℝ) : AddCircle (2 : ℝ)) = ((u - 1 : ℝ) : AddCircle (2 : ℝ)) := by
        rw [show u + 1 = (u - 1) + 2 by ring, AddCircle.coe_add_period]
      rw [hmod, AddCircle.liftIco_zero_coe_apply ⟨by linarith, by linarith [hu.2]⟩]
      dsimp only [h]
      rcases eq_or_lt_of_le hge with rfl | hgt
      · simp only [sub_self, zero_le_one, ↓reduceIte, le_refl, hp0, hp1, h0, h1, neg_neg]
      · simp [show u - 1 ≤ 1 by linarith [hu.2], not_le.mpr hgt]
  have hH_inj : Function.Injective H := by
    intro a b hab
    obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
    obtain ⟨v, hv, rfl⟩ := AddCircle.eq_coe_Ico b
    dsimp only [H] at hab
    rw [AddCircle.liftIco_zero_coe_apply hu, AddCircle.liftIco_zero_coe_apply hv] at hab
    have hval : ∀ x (hx : x ∈ Set.Ico (0 : ℝ) 2),
        (∀ hx1 : x < 1, h x = γLift ⟨x, hx.1, hx1.le⟩) ∧
        (∀ hx1 : 1 ≤ x, h x = -γLift ⟨x - 1, by linarith, by linarith [hx.2]⟩) := fun x hx ↦
      ⟨fun hx1 ↦ by
        simp only [h, hx1.le, ↓reduceIte]; congr 1
        exact Set.projIcc_of_mem zero_le_one ⟨hx.1, hx1.le⟩,
      fun hx1 ↦ by
        rcases eq_or_lt_of_le hx1 with rfl | hgt
        · simp only [h, le_refl, ↓reduceIte, hp1, h1,
          ← h0]; congr 2; exact Subtype.ext (by norm_num)
        · simp only [h, not_le.mpr hgt, ↓reduceIte]; congr 2
          exact Set.projIcc_of_mem zero_le_one ⟨by linarith [hx1], by linarith [hx.2]⟩⟩
    by_cases hu1 : u < 1 <;> by_cases hv1 : v < 1
    · rw [(hval u hu).1 hu1, (hval v hv).1 hv1] at hab
      exact congrArg ((↑) : ℝ → AddCircle (2 : ℝ)) (congrArg Subtype.val (hinj hu1 hv1 hab))
    · rw [(hval u hu).1 hu1, (hval v hv).2 (not_lt.mp hv1)] at hab
      exact False.elim (hanti hu1 (by change v - 1 < 1; linarith [hv.2]) hab)
    · rw [(hval u hu).2 (not_lt.mp hu1), (hval v hv).1 hv1] at hab
      exact False.elim (hanti hv1 (by change u - 1 < 1; linarith [hu.2]) hab.symm)
    · rw [(hval u hu).2 (not_lt.mp hu1), (hval v hv).2 (not_lt.mp hv1)] at hab
      have := congrArg Subtype.val (hinj (by change u - 1 < 1; linarith [hu.2])
        (by change v - 1 < 1; linarith [hv.2]) (neg_injective hab))
      exact congrArg ((↑) : ℝ → AddCircle (2 : ℝ)) (by linarith)
  have hH_range : Set.range H = rp2Mk ⁻¹' L := by
    rw [hpre]
    ext y
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨u, hu, rfl⟩ := AddCircle.eq_coe_Ico a
      rw [← ha]; dsimp only [H]
      rw [AddCircle.liftIco_zero_coe_apply hu]; dsimp only [h]
      split_ifs
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, ⟨_, rfl⟩, rfl⟩
    · rcases hy with ⟨t, rfl⟩ | ⟨_, ⟨t, rfl⟩, rfl⟩
      · by_cases ht : (t : ℝ) < 1
        · refine ⟨((t : ℝ) : AddCircle (2 : ℝ)), ?_⟩
          dsimp only [H]
          rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1, by linarith⟩]
          simp only [h, ht.le, ↓reduceIte]; congr 1
          exact Set.projIcc_of_mem zero_le_one t.property
        · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
          refine ⟨((1 : ℝ) : AddCircle (2 : ℝ)), ?_⟩
          dsimp only [H]
          rw [AddCircle.liftIco_zero_coe_apply ⟨zero_le_one, by norm_num⟩]
          simp only [h, le_refl, ↓reduceIte, hp1, ht1]
      · by_cases ht : (t : ℝ) < 1
        · refine ⟨(((t : ℝ) + 1 : ℝ) : AddCircle (2 : ℝ)), ?_⟩
          dsimp only [H]
          rw [AddCircle.liftIco_zero_coe_apply ⟨by linarith [t.property.1], by linarith⟩]
          by_cases ht0 : (t : ℝ) = 0
          · have ht0' : t = 0 := Subtype.ext ht0
            rw [ht0', show ((0 : I) : ℝ) + 1 = 1 by norm_num]
            simp only [h, le_refl, ↓reduceIte, hp1, h1, h0]
          · have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
            simp only [h, show ¬ ((t : ℝ) + 1 ≤ 1) by linarith, ↓reduceIte, add_sub_cancel_right]
            congr 2
            exact Set.projIcc_of_mem zero_le_one t.property
        · have ht1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (not_lt.mp ht))
          refine ⟨((0 : ℝ) : AddCircle (2 : ℝ)), ?_⟩
          dsimp only [H]
          rw [AddCircle.liftIco_zero_coe_apply ⟨le_rfl, by norm_num⟩]
          simp only [h, zero_le_one, ↓reduceIte, hp0, ht1, h0, h1, neg_neg]
  let eAdd : AddCircle (2 : ℝ) ≃ₜ ↥(rp2Mk ⁻¹' L) :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun a ↦ ⟨H a, hH_range ▸ mem_range_self a⟩)
        ⟨fun a b hab ↦ hH_inj (congrArg Subtype.val hab), fun ⟨y, hy⟩ ↦ by
          obtain ⟨a, ha⟩ := hH_range.symm ▸ hy; exact ⟨a, Subtype.ext ha⟩⟩)
      (hH_cont.subtype_mk _)
  let eA : AddCircle (2 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle (by norm_num : (2 : ℝ) ≠ 0)
  have heA_shift : ∀ z : Circle, eA.symm (-z) = eA.symm z + ((1 : ℝ) : AddCircle (2 : ℝ)) := by
    intro z
    apply eA.injective
    rw [eA.apply_symm_apply]
    simp only [eA, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_add,
      AddCircle.toCircle_apply_mk, show (2 * Real.pi / 2 * 1 : ℝ) = Real.pi by ring,
      circle_exp_pi, mul_neg_one]
    have hz := eA.apply_symm_apply z
    dsimp only [eA] at hz
    rw [AddCircle.homeomorphCircle_apply] at hz
    rw [hz]
  refine ⟨eA.symm.trans eAdd, fun z ↦ ?_⟩
  change H (eA.symm (-z)) = -H (eA.symm z)
  rw [heA_shift, hH_shift]

/-- **Antipodal hemispheres of a pseudoline lift**: For every pseudoline
$L \subseteq \mathbb{RP}^2$, the complement $S^2 \setminus \pi^{-1}(L)$ decomposes into two
disjoint antipodal open connected hemispheres $H^+$ and $H^- = -H^+$. -/
theorem exists_antipodal_hemispheres_of_isPseudoline
    {L : Set (TauCeti.RealProjectiveSpace 2)} (hL : TopologicalSpace.IsPseudoline L) :
    ∃ Hpos Hneg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsOpen Hpos ∧ IsOpen Hneg ∧ IsConnected Hpos ∧ IsConnected Hneg ∧
      Disjoint Hpos Hneg ∧ Hneg = Neg.neg '' Hpos ∧
      Hpos ∪ Hneg = (TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L)ᶜ := by
  classical
  obtain ⟨eLift, -⟩ := exists_antipodal_homeomorph_circle_preimage_of_isPseudoline hL
  obtain ⟨p₀, hp₀⟩ := hL.nonempty_compl
  obtain ⟨q₀, hq₀_mk⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 p₀
  have hq₀ : q₀ ∉ rp2Mk ⁻¹' L := by
    change TauCeti.RealProjectiveSpace.mk 2 q₀ ∉ L; rwa [hq₀_mk]
  let C₀ : Set ℂ := stereoEmb q₀ ⁻¹' (rp2Mk ⁻¹' L)
  have hC₀ : TauCeti.IsJordanCurve C₀ := isJordanCurve_preimage_stereoEmb hq₀ ⟨eLift⟩
  let Hpos : Set Sphere2 := stereoEmb q₀ '' TauCeti.jordanInside C₀
  let Hneg : Set Sphere2 := (rp2Mk ⁻¹' L ∪ Hpos)ᶜ
  have hHpos_open : IsOpen Hpos := isOpenMap_stereoEmb q₀ _ hC₀.isOpen_jordanInside
  have hHpos_conn : IsConnected Hpos :=
    hC₀.isConnected_jordanInside.image (stereoEmb q₀) (continuous_stereoEmb q₀).continuousOn
  have hfilled_eq : rp2Mk ⁻¹' L ∪ Hpos = stereoEmb q₀ '' TauCeti.filledHull C₀ := by
    rw [stereoEmb_filledHull_eq hq₀, union_comm]
  have hHneg_open : IsOpen Hneg := by
    dsimp only [Hneg]; rw [hfilled_eq]
    exact (hC₀.isCompact_filledHull.image (continuous_stereoEmb q₀)).isClosed.isOpen_compl
  have hHneg_eq : Hneg = insert q₀ (stereoEmb q₀ '' TauCeti.jordanOutside C₀) := by
    ext x
    by_cases hx : x = q₀
    · rw [hx]
      simp only [Hneg, hfilled_eq, mem_compl_iff, mem_image, mem_insert_iff, true_or, iff_true]
      rintro ⟨z, -, hz⟩; exact stereoEmb_ne q₀ z hz
    · let z := stereoEquiv q₀ ⟨x, hx⟩
      have hx_eq : stereoEmb q₀ z = x := stereoEmb_stereoEquiv q₀ ⟨x, hx⟩
      rw [← hx_eq]
      simp only [Hneg, hfilled_eq, mem_compl_iff, mem_insert_iff, stereoEmb_ne q₀ z, false_or,
        (injective_stereoEmb q₀).mem_set_image, TauCeti.jordanOutside_def]
  have hHneg_conn : IsConnected Hneg := by
    let S : Set Sphere2 := stereoEmb q₀ '' TauCeti.jordanOutside C₀
    have hS_conn : IsConnected S :=
      hC₀.isConnected_jordanOutside.image (stereoEmb q₀) (continuous_stereoEmb q₀).continuousOn
    have hS_sub : S ⊆ Hneg := hHneg_eq.symm ▸ subset_insert q₀ S
    have hHneg_sub_cl : Hneg ⊆ closure S := fun x hx ↦ by
      rcases mem_insert_iff.mp (hHneg_eq ▸ hx) with hx_eq | hxS
      · rw [hx_eq]
        by_contra hq_cl
        have heq_q : (closure S)ᶜ ∩ Hneg = {q₀} := by
          ext y
          simp only [mem_inter_iff, mem_compl_iff, hHneg_eq, mem_insert_iff]
          exact ⟨fun ⟨hy_cl, h⟩ ↦ h.resolve_right fun hyS ↦ hy_cl (subset_closure hyS),
            fun h ↦ by rw [mem_singleton_iff.mp h]; exact ⟨hq_cl, Or.inl rfl⟩⟩
        have _ : ConnectedSpace Sphere2 := connectedSpace_sphere2
        exact not_isOpen_singleton_of_connectedSpace (neg_ne_self_sphere2 q₀).symm
          (heq_q ▸ isClosed_closure.isOpen_compl.inter hHneg_open)
      · exact subset_closure hxS
    exact ⟨hS_conn.nonempty.mono hS_sub, hS_conn.isPreconnected.subset_closure hS_sub hHneg_sub_cl⟩
  have hdisj_Hpos_L : Disjoint Hpos (rp2Mk ⁻¹' L) := by
    rw [← stereoEmb_image_preimage hq₀]
    exact disjoint_image_of_injective (injective_stereoEmb q₀)
      (TauCeti.disjoint_jordanInside_self C₀)
  have hdisj : Disjoint Hpos Hneg := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ hx2 (Or.inr hx1)
  have hunion : Hpos ∪ Hneg = (rp2Mk ⁻¹' L)ᶜ := by
    ext x
    simp only [Hneg, mem_union, mem_compl_iff, not_or]
    exact ⟨fun h ↦ h.elim (fun hx1 hxL ↦ Set.disjoint_left.mp hdisj_Hpos_L hx1 hxL) fun h ↦ h.1,
      fun hxL ↦ if hx1 : x ∈ Hpos then Or.inl hx1 else Or.inr ⟨hxL, hx1⟩⟩
  have hneg_pre : Neg.neg '' (rp2Mk ⁻¹' L)ᶜ = (rp2Mk ⁻¹' L)ᶜ := by
    ext x
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ by simpa [TauCeti.RealProjectiveSpace.mk_neg] using hy,
      fun hx ↦ ⟨-x, by simpa [TauCeti.RealProjectiveSpace.mk_neg] using hx, neg_neg x⟩⟩
  have hneg_Hpos_sub : Neg.neg '' Hpos ⊆ Hpos ∪ Hneg := by
    rw [hunion, ← hneg_pre]; exact image_mono fun x hx ↦ hunion ▸ Or.inl hx
  have hneg_eq : Hneg = Neg.neg '' Hpos := by
    rcases (hHpos_conn.image Neg.neg continuous_neg.continuousOn).isPreconnected.subset_or_subset
        hHpos_open hHneg_open hdisj hneg_Hpos_sub with hsub_pos | hsub_neg
    · exfalso
      have hHpos_neg : Neg.neg '' Hpos = Hpos := Subset.antisymm hsub_pos (by
        have := image_mono (f := Neg.neg) hsub_pos; rwa [neg_image_invol] at this)
      have hπ_disj : Disjoint (rp2Mk '' Hpos) (rp2Mk '' Hneg) :=
        disjoint_rp2Mk_image_of_neg_eq hHpos_neg hdisj
      have hπ_cov : Lᶜ ⊆ rp2Mk '' Hpos ∪ rp2Mk '' Hneg := fun p hp ↦ by
        obtain ⟨x, rfl⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 p
        rw [← image_union, hunion]; exact mem_image_of_mem rp2Mk hp
      have hπ1_ne : (Lᶜ ∩ rp2Mk '' Hpos).Nonempty := by
        obtain ⟨x, hx⟩ := hHpos_conn.nonempty
        exact ⟨rp2Mk x, fun hxL ↦ Set.disjoint_left.mp hdisj_Hpos_L hx hxL, ⟨x, hx, rfl⟩⟩
      have hπ2_ne : (Lᶜ ∩ rp2Mk '' Hneg).Nonempty := by
        obtain ⟨x, hx⟩ := hHneg_conn.nonempty
        exact ⟨rp2Mk x, fun hxL ↦ hx (Or.inl hxL), ⟨x, hx, rfl⟩⟩
      have hnot := hL.isConnected_compl.isPreconnected _ _
        (TauCeti.RealProjectiveSpace.isOpenMap_mk 2 Hpos hHpos_open)
        (TauCeti.RealProjectiveSpace.isOpenMap_mk 2 Hneg hHneg_open) hπ_cov hπ1_ne hπ2_ne
      rw [hπ_disj.inter_eq, inter_empty] at hnot
      exact hnot.ne_empty rfl
    · have hneg_Hneg_sub : Neg.neg '' Hneg ⊆ Hpos ∪ Hneg := by
        rw [hunion, ← hneg_pre]; exact image_mono fun x hx ↦ hunion ▸ Or.inr hx
      obtain ⟨x₀, hx₀⟩ := hHpos_conn.nonempty
      have hsub_pos : Neg.neg '' Hneg ⊆ Hpos :=
        (hHneg_conn.image Neg.neg
          continuous_neg.continuousOn).isPreconnected.subset_left_of_subset_union
          hHpos_open hHneg_open hdisj hneg_Hneg_sub
          ⟨x₀, ⟨-x₀, hsub_neg ⟨x₀, hx₀, rfl⟩, neg_neg x₀⟩, hx₀⟩
      refine Subset.antisymm ?_ hsub_neg
      have := image_mono (f := Neg.neg) hsub_pos; rwa [neg_image_invol] at this
  exact ⟨Hpos, Hneg, hHpos_open, hHneg_open, hHpos_conn, hHneg_conn, hdisj, hneg_eq, hunion⟩

/-- **Hemisphere identification under stereographic projection**: For a pseudoline
$L \subseteq \mathbb{RP}^2$ whose spherical complement decomposes into disjoint open connected
hemispheres $H^+$ and $H^-$, and any puncture point $q_0 \in H^-$, the Jordan interior of the
stereographic preimage of $\pi^{-1}(L)$ coincides with the preimage of $H^+$ under
`sphere2StereoEmb q₀`. -/
theorem jordanInside_sphere2StereoEmb_eq_hemisphere
    {L : Set (TauCeti.RealProjectiveSpace 2)} (hL : TopologicalSpace.IsPseudoline L)
    {Hpos Hneg : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hHpos_open : IsOpen Hpos) (hHneg_open : IsOpen Hneg)
    (hHpos_conn : IsConnected Hpos) (hHneg_conn : IsConnected Hneg)
    (hdisj : Disjoint Hpos Hneg)
    (hunion : Hpos ∪ Hneg = (TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L)ᶜ)
    {q₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hq₀ : q₀ ∈ Hneg) :
    TauCeti.jordanInside (sphere2StereoEmb q₀ ⁻¹' (TauCeti.RealProjectiveSpace.mk 2 ⁻¹' L)) =
      sphere2StereoEmb q₀ ⁻¹' Hpos := by
  classical
  obtain ⟨eLift, -⟩ := exists_antipodal_homeomorph_circle_preimage_of_isPseudoline hL
  have hq₀_notL : q₀ ∉ rp2Mk ⁻¹' L := by
    have hmem : q₀ ∈ (rp2Mk ⁻¹' L)ᶜ := hunion ▸ Or.inr hq₀
    exact hmem
  let C₀ : Set ℂ := stereoEmb q₀ ⁻¹' (rp2Mk ⁻¹' L)
  have hC₀ : TauCeti.IsJordanCurve C₀ := isJordanCurve_preimage_stereoEmb hq₀_notL ⟨eLift⟩
  let U : Set Sphere2 := stereoEmb q₀ '' TauCeti.jordanInside C₀
  have hU_open : IsOpen U := isOpenMap_stereoEmb q₀ _ hC₀.isOpen_jordanInside
  have hU_conn : IsConnected U :=
    hC₀.isConnected_jordanInside.image (stereoEmb q₀) (continuous_stereoEmb q₀).continuousOn
  have hfilled_eq : rp2Mk ⁻¹' L ∪ U = stereoEmb q₀ '' TauCeti.filledHull C₀ := by
    rw [stereoEmb_filledHull_eq hq₀_notL, union_comm]
  have hV_open : IsOpen (rp2Mk ⁻¹' L ∪ U)ᶜ := by
    rw [hfilled_eq]
    exact (hC₀.isCompact_filledHull.image (continuous_stereoEmb q₀)).isClosed.isOpen_compl
  have hdisj_UV : Disjoint U (rp2Mk ⁻¹' L ∪ U)ᶜ := disjoint_compl_right.mono_left subset_union_right
  have hU_sub : U ⊆ Hpos ∪ Hneg := by
    rw [hunion]
    rintro _ ⟨z, hzI, rfl⟩ hzL
    exact Set.disjoint_left.mp (TauCeti.disjoint_jordanInside_self C₀) hzI hzL
  have hU_sub_Hpos : U ⊆ Hpos := by
    rcases hU_conn.isPreconnected.subset_or_subset hHpos_open hHneg_open hdisj hU_sub with h | h
    · exact h
    · exfalso
      have hHneg_cov : Hneg ⊆ U ∪ (rp2Mk ⁻¹' L ∪ U)ᶜ := fun x hx ↦
        if hxU : x ∈ U then Or.inl hxU else Or.inr fun hxLU ↦ by
          have hx_notL : x ∉ rp2Mk ⁻¹' L := by
            have hmem : x ∈ (rp2Mk ⁻¹' L)ᶜ := hunion ▸ Or.inr hx
            exact hmem
          exact hxLU.elim hx_notL hxU
      have hq₀_V : q₀ ∈ (rp2Mk ⁻¹' L ∪ U)ᶜ := by
        rw [hfilled_eq]; rintro ⟨z, -, hz⟩; exact stereoEmb_ne q₀ z hz
      have hHneg_sub_V := hHneg_conn.isPreconnected.subset_right_of_subset_union hU_open hV_open
        hdisj_UV hHneg_cov ⟨q₀, hq₀, hq₀_V⟩
      obtain ⟨x, hxU⟩ := hU_conn.nonempty
      exact hHneg_sub_V (h hxU) (Or.inr hxU)
  have hHpos_sub_U : Hpos ⊆ U := by
    have hHpos_cov : Hpos ⊆ U ∪ (rp2Mk ⁻¹' L ∪ U)ᶜ := fun x hx ↦
      if hxU : x ∈ U then Or.inl hxU else Or.inr fun hxLU ↦ by
        have hx_notL : x ∉ rp2Mk ⁻¹' L := by
          have hmem : x ∈ (rp2Mk ⁻¹' L)ᶜ := hunion ▸ Or.inl hx
          exact hmem
        exact hxLU.elim hx_notL hxU
    obtain ⟨x, hxU⟩ := hU_conn.nonempty
    exact hHpos_conn.isPreconnected.subset_left_of_subset_union hU_open hV_open hdisj_UV
      hHpos_cov ⟨x, hU_sub_Hpos hxU, hxU⟩
  ext z
  rw [Set.mem_preimage, ← Subset.antisymm hU_sub_Hpos hHpos_sub_U]
  exact (injective_stereoEmb q₀).mem_set_image.symm

end SinglePseudolineLift

end PaperLib.LineArrangement

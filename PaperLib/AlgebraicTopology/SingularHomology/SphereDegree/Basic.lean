module

public import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# Algebraic Mapping Degree on Spheres: Definition and Core Structural Laws

For every dimension `n : ℕ` (including `n = 0`) and every unital ring `R`, the reduced singular
homology module `H̃_n(S^n; R)` of `TopCat.sphere n` is canonically isomorphic to `R` via the
standard orthonormal orientation of `ℝ^{n+1}` (`TauCeti.reducedSingularHomologyTopCatSphereIso`).
Conjugating the induced endomorphism on `H̃_n(S^n; R)` by this orientation isomorphism defines the
algebraic mapping degree `TauCeti.sphereDegree R f : R` (and its integral specialization
`TauCeti.sphereIntDegree f : ℤ`) across arbitrary topological and coefficient universes.

This foundational module establishes the definition and core structural laws that depend only on
the orientation isomorphism and homology functoriality:
1. **Generator action on lifted coefficients**: `H̃_n(f)` sends the standard generator
   `θ⁻¹(ULift.up 1)` to `sphereDegree R f • θ⁻¹(ULift.up 1)`.
2. **Functoriality and homotopy invariance**: `sphereDegree_id = 1`,
   `sphereDegree R (g.comp f) = sphereDegree R f * sphereDegree R g` (and commuted forms over
   commutative rings / `ℤ`), homotopy invariance, and invertibility under homotopy equivalences
   and homeomorphisms (`sphereIntDegree ∈ {1, -1}`).
3. **Non-surjective vanishing and surjectivity criterion**: non-surjective maps (and in particular
   constant maps) factor through a contractible punctured sphere and therefore have degree `0`;
   conversely, any self-map of `S^n` with nonzero degree is surjective.

## Main declarations

- `TauCeti.sphereDegree`, `TauCeti.sphereDegree_def`: algebraic mapping degree of a continuous
  self-map `f : C(TopCat.sphere n, TopCat.sphere n)` over any unital ring `R`.
- `TauCeti.sphereIntDegree`, `TauCeti.sphereIntDegree_def`: integral algebraic mapping degree
  `deg(f) ∈ ℤ`.
- `TauCeti.reducedSingularHomologyFunctor_map_topCatSphere_apply_inv`: generator action on
  `H̃_n(S^n; ULift R)`.
- `TauCeti.sphereDegree_id`, `TauCeti.sphereIntDegree_id`, `TauCeti.sphereDegree_comp`,
  `TauCeti.sphereDegree_comp_comm`, `TauCeti.sphereIntDegree_comp`,
  `TauCeti.sphereIntDegree_comp_comm`: identity and composition laws.
- `TauCeti.sphereDegree_eq_of_homotopy`, `TauCeti.sphereDegree_eq_of_homotopic`,
  `TauCeti.sphereIntDegree_eq_of_homotopy`, `TauCeti.sphereIntDegree_eq_of_homotopic`,
  `TauCeti.isUnit_sphereDegree_homotopyEquiv`,
  `TauCeti.sphereIntDegree_homotopyEquiv_eq_one_or_neg_one`,
  `TauCeti.sphereIntDegree_homeomorph_eq_one_or_neg_one`: homotopy invariance and homotopy
  equivalence invertibility.
- `TauCeti.sphereDegree_eq_zero_of_not_surjective`,
  `TauCeti.sphereIntDegree_eq_zero_of_not_surjective`, `TauCeti.sphereDegree_const`,
  `TauCeti.sphereIntDegree_const`, `TauCeti.surjective_of_sphereDegree_ne_zero`,
  `TauCeti.surjective_of_sphereIntDegree_ne_zero`: non-surjective vanishing, constant maps, and
  surjectivity from nonzero degree.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Metric

universe w u

namespace TauCeti

/-! ### Definition of algebraic mapping degree on spheres -/

section Defs

private abbrev sphereHomOf {n : ℕ} (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    TopCat.sphere.{w} n ⟶ TopCat.sphere.{w} n :=
  TopCat.ofHom f

/-- The `R`-valued algebraic mapping degree of a continuous self-map `f` of `TopCat.sphere n`
(`n ≥ 0`), defined by conjugating the induced endomorphism on the reduced singular homology module
`H̃_n(S^n; R)` by the standard orientation isomorphism
`TauCeti.reducedSingularHomologyTopCatSphereIso`. -/
def sphereDegree (R : Type u) [Ring R] {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) : R :=
  let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
  let e := reducedSingularHomologyTopCatSphereIso.{w} M n
  ((e.inv ≫ (reducedSingularHomologyFunctor M n).map (sphereHomOf f) ≫ e.hom)
    (ULift.up (1 : R))).down

/-- Explicit definition of `TauCeti.sphereDegree`. -/
theorem sphereDegree_def (R : Type u) [Ring R] {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereDegree R f =
      let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
      let e := reducedSingularHomologyTopCatSphereIso.{w} M n
      ((e.inv ≫ (reducedSingularHomologyFunctor M n).map (TopCat.ofHom f) ≫ e.hom)
        (ULift.up (1 : R))).down :=
  (rfl)

/-- The integer-valued algebraic mapping degree `deg(f) ∈ ℤ` of a continuous self-map `f` of
`TopCat.sphere n` (`n ≥ 0`). -/
def sphereIntDegree {n : ℕ} (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) : ℤ :=
  sphereDegree ℤ f

/-- Explicit definition of `TauCeti.sphereIntDegree`. -/
theorem sphereIntDegree_def {n : ℕ} (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereIntDegree f = sphereDegree ℤ f :=
  (rfl)

end Defs

/-! ### Functoriality, homotopy invariance, and surjectivity laws -/

section CoreLaws

private lemma conj_reducedSingularHomologyTopCatSphereIso_apply (R : Type u) [Ring R] {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) (r : R) :
    let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
    let e := reducedSingularHomologyTopCatSphereIso.{w} M n
    (e.inv ≫ (reducedSingularHomologyFunctor M n).map (sphereHomOf f) ≫ e.hom) (ULift.up r) =
      ULift.up (r * sphereDegree R f) := by
  intro M e
  have hr : (ULift.up r : M) = r • (ULift.up (1 : R) : M) := ULift.ext (mul_one r).symm
  rw [hr, map_smul]
  exact ULift.ext rfl

/-- On `H̃_n(S^n; ULift R)`, `f` sends the standard generator `θ⁻¹(1)` to
`sphereDegree R f • θ⁻¹(1)`. -/
theorem reducedSingularHomologyFunctor_map_topCatSphere_apply_inv (R : Type u) [Ring R] {n : ℕ}
    (f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
    let e := reducedSingularHomologyTopCatSphereIso.{w} M n
    ((reducedSingularHomologyFunctor M n).map (TopCat.ofHom f)) (e.inv (ULift.up (1 : R))) =
      sphereDegree R f • e.inv (ULift.up (1 : R)) := by
  intro M e
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [map_smul, Iso.inv_hom_id_apply]
  have h1 := conj_reducedSingularHomologyTopCatSphereIso_apply R f 1
  dsimp only at h1
  rw [one_mul, ModuleCat.comp_apply, ModuleCat.comp_apply] at h1
  exact h1.trans (ULift.ext (mul_one (sphereDegree R f)).symm)

/-- The identity map of `S^n` has `R`-degree `1`. -/
@[simp]
theorem sphereDegree_id (R : Type u) [Ring R] (n : ℕ) :
    sphereDegree R (ContinuousMap.id (TopCat.sphere.{w} n)) = 1 := by
  let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
  have hid : sphereHomOf (ContinuousMap.id (TopCat.sphere.{w} n)) = 𝟙 (TopCat.sphere.{w} n) := rfl
  change (((reducedSingularHomologyTopCatSphereIso.{w} M n).inv ≫
    (reducedSingularHomologyFunctor M n).map (sphereHomOf (.id _)) ≫
      (reducedSingularHomologyTopCatSphereIso.{w} M n).hom) (ULift.up (1 : R))).down = 1
  rw [hid, CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  rfl

/-- The identity map of `S^n` has integral degree `1`. -/
@[simp]
theorem sphereIntDegree_id (n : ℕ) :
    sphereIntDegree (ContinuousMap.id (TopCat.sphere.{w} n)) = 1 :=
  sphereDegree_id ℤ n

/-- **Multiplicativity of degree under composition.** Over any ring `R`,
`deg_R(g ∘ f) = deg_R(f) * deg_R(g)`. -/
@[simp]
theorem sphereDegree_comp (R : Type u) [Ring R] {n : ℕ}
    (g f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereDegree R (g.comp f) = sphereDegree R f * sphereDegree R g := by
  let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
  let e := reducedSingularHomologyTopCatSphereIso.{w} M n
  have hcomp : sphereHomOf (g.comp f) = sphereHomOf f ≫ sphereHomOf g := rfl
  have h1 : e.inv ≫ (reducedSingularHomologyFunctor M n).map (sphereHomOf (g.comp f)) ≫ e.hom =
      (e.inv ≫ (reducedSingularHomologyFunctor M n).map (sphereHomOf f) ≫ e.hom) ≫
        (e.inv ≫ (reducedSingularHomologyFunctor M n).map (sphereHomOf g) ≫ e.hom) := by
    rw [hcomp, Functor.map_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have heval := congrArg (fun φ : M ⟶ M ↦ (φ (ULift.up (1 : R))).down) h1
  change sphereDegree R (g.comp f) = _ at heval
  rw [heval, ModuleCat.comp_apply, conj_reducedSingularHomologyTopCatSphereIso_apply R f 1,
    one_mul, conj_reducedSingularHomologyTopCatSphereIso_apply R g (sphereDegree R f)]

/-- Over a commutative ring `R`, `deg_R(g ∘ f) = deg_R(g) * deg_R(f)`. -/
theorem sphereDegree_comp_comm (R : Type u) [CommRing R] {n : ℕ}
    (g f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereDegree R (g.comp f) = sphereDegree R g * sphereDegree R f := by
  rw [sphereDegree_comp, mul_comm]

/-- Integral degree is multiplicative under composition: `deg(g ∘ f) = deg(f) * deg(g)`. -/
@[simp]
theorem sphereIntDegree_comp {n : ℕ} (g f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereIntDegree (g.comp f) = sphereIntDegree f * sphereIntDegree g :=
  sphereDegree_comp ℤ g f

/-- Commuted form of integral degree multiplicativity: `deg(g ∘ f) = deg(g) * deg(f)`. -/
theorem sphereIntDegree_comp_comm {n : ℕ} (g f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)) :
    sphereIntDegree (g.comp f) = sphereIntDegree g * sphereIntDegree f :=
  sphereDegree_comp_comm ℤ g f

/-- **Homotopy invariance of sphere degree.** A homotopy between `f` and `g` implies
`sphereDegree R f = sphereDegree R g`. -/
theorem sphereDegree_eq_of_homotopy (R : Type u) [Ring R] {n : ℕ}
    {f g : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (H : f.Homotopy g) :
    sphereDegree R f = sphereDegree R g := by
  let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
  have hmap : (reducedSingularHomologyFunctor M n).map (sphereHomOf f) =
      (reducedSingularHomologyFunctor M n).map (sphereHomOf g) :=
    reducedSingularHomologyFunctor_map_eq_of_homotopy M
      (H : TopCat.Homotopy (sphereHomOf f) (sphereHomOf g)) n
  exact congrArg
    (fun φ ↦ (((reducedSingularHomologyTopCatSphereIso.{w} M n).inv ≫ φ ≫
      (reducedSingularHomologyTopCatSphereIso.{w} M n).hom) (ULift.up (1 : R))).down) hmap

/-- Homotopic self-maps of `S^n` have equal `R`-degrees. -/
theorem sphereDegree_eq_of_homotopic (R : Type u) [Ring R] {n : ℕ}
    {f g : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (h : f.Homotopic g) :
    sphereDegree R f = sphereDegree R g :=
  sphereDegree_eq_of_homotopy R h.some

/-- Integral degree is invariant under homotopy. -/
theorem sphereIntDegree_eq_of_homotopy {n : ℕ}
    {f g : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (H : f.Homotopy g) :
    sphereIntDegree f = sphereIntDegree g :=
  sphereDegree_eq_of_homotopy ℤ H

/-- Homotopic self-maps of `S^n` have equal integral degrees. -/
theorem sphereIntDegree_eq_of_homotopic {n : ℕ}
    {f g : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (h : f.Homotopic g) :
    sphereIntDegree f = sphereIntDegree g :=
  sphereDegree_eq_of_homotopic ℤ h

/-- **Degree of a homotopy equivalence.** Every self-homotopy equivalence `e` of `S^n` has a
two-sided unit degree `IsUnit (sphereDegree R e.toFun)` in `R`. -/
theorem isUnit_sphereDegree_homotopyEquiv (R : Type u) [Ring R] {n : ℕ}
    (e : ContinuousMap.HomotopyEquiv (TopCat.sphere.{w} n) (TopCat.sphere.{w} n)) :
    IsUnit (sphereDegree R e.toFun) := by
  refine ⟨⟨sphereDegree R e.toFun, sphereDegree R e.invFun, ?_, ?_⟩, rfl⟩
  · rw [← sphereDegree_comp, sphereDegree_eq_of_homotopic R e.left_inv, sphereDegree_id]
  · rw [← sphereDegree_comp, sphereDegree_eq_of_homotopic R e.right_inv, sphereDegree_id]

/-- Every self-homotopy equivalence of `S^n` has integral degree `1` or `-1`. -/
theorem sphereIntDegree_homotopyEquiv_eq_one_or_neg_one {n : ℕ}
    (e : ContinuousMap.HomotopyEquiv (TopCat.sphere.{w} n) (TopCat.sphere.{w} n)) :
    sphereIntDegree e.toFun = 1 ∨ sphereIntDegree e.toFun = -1 :=
  Int.isUnit_iff.mp (isUnit_sphereDegree_homotopyEquiv ℤ e)

/-- Every self-homeomorphism of `S^n` has integral degree `1` or `-1`. -/
theorem sphereIntDegree_homeomorph_eq_one_or_neg_one {n : ℕ}
    (e : TopCat.sphere.{w} n ≃ₜ TopCat.sphere.{w} n) :
    sphereIntDegree e.toContinuousMap = 1 ∨
      sphereIntDegree e.toContinuousMap = -1 :=
  sphereIntDegree_homotopyEquiv_eq_one_or_neg_one e.toHomotopyEquiv

/-- **Non-surjective maps have degree zero.** If `f : S^n → S^n` misses a point, then `f` factors
through a punctured sphere (which is contractible), so `sphereDegree R f = 0`. -/
theorem sphereDegree_eq_zero_of_not_surjective (R : Type u) [Ring R] {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ¬ Function.Surjective f) :
    sphereDegree R f = 0 := by
  rw [Function.Surjective] at hf
  push Not at hf
  obtain ⟨p, hp⟩ := hf
  let hS := diskBoundaryHomeomorph.{w} (n + 1)
  let q : sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1 := hS p
  let Punc : TopCat.{w} :=
    TopCat.of ↥({q}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (ULift.{w} (Fin (n + 1)))) 1))
  let f₁ : TopCat.sphere.{w} n ⟶ Punc :=
    TopCat.ofHom ⟨fun x ↦ ⟨hS (f x), fun hq ↦ hp x (hS.injective hq)⟩,
      (hS.continuous.comp f.continuous).subtype_mk _⟩
  let f₂ : Punc ⟶ TopCat.sphere.{w} n :=
    TopCat.ofHom ⟨fun y ↦ hS.symm y.val, hS.symm.continuous.comp continuous_subtypeVal⟩
  have hfac : sphereHomOf f = f₁ ≫ f₂ :=
    TopCat.ext fun x ↦ (hS.symm_apply_apply (f x)).symm
  let M : ModuleCat.{max w u} R := ModuleCat.of R (ULift.{w, u} R)
  have hz : IsZero ((reducedSingularHomologyFunctor M n).obj Punc) :=
    isZero_reducedSingularHomologyFunctor_sphere_compl_singleton M q n
  have hmap0 : (reducedSingularHomologyFunctor M n).map (sphereHomOf f) = 0 := by
    rw [hfac, Functor.map_comp, hz.eq_of_tgt ((reducedSingularHomologyFunctor M n).map f₁) 0,
      zero_comp]
  change (((reducedSingularHomologyTopCatSphereIso.{w} M n).inv ≫
    (reducedSingularHomologyFunctor M n).map (sphereHomOf f) ≫
      (reducedSingularHomologyTopCatSphereIso.{w} M n).hom) (ULift.up (1 : R))).down = 0
  rw [hmap0, zero_comp, comp_zero]
  rfl

/-- Non-surjective continuous self-maps of `S^n` have integral degree `0`. -/
theorem sphereIntDegree_eq_zero_of_not_surjective {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : ¬ Function.Surjective f) :
    sphereIntDegree f = 0 :=
  sphereDegree_eq_zero_of_not_surjective ℤ hf

/-- Every constant self-map of `S^n` (`n ≥ 0`) has `R`-degree `0`. -/
@[simp]
theorem sphereDegree_const (R : Type u) [Ring R] {n : ℕ} (c : TopCat.sphere.{w} n) :
    sphereDegree R (ContinuousMap.const (TopCat.sphere.{w} n) c) = 0 := by
  refine sphereDegree_eq_zero_of_not_surjective R fun hsurj ↦ ?_
  obtain ⟨_, hx⟩ := hsurj (diskBoundaryNeg.{w} (n + 1) c)
  have hneg : (c.down : EuclideanSpace ℝ (Fin (n + 1))) = -c.down.val := by
    have hval := congrArg (fun y : TopCat.sphere.{w} n ↦ (y.down : EuclideanSpace ℝ (Fin (n + 1))))
      hx
    exact hval.trans (congrArg Subtype.val (diskBoundaryNeg_apply_down c))
  have hzero : (c.down : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    have h2 : (2 : ℝ) • (c.down : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
      rw [two_smul]
      nth_rw 2 [hneg]
      exact add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hnorm : ‖(c.down : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    mem_sphere_zero_iff_norm.1 c.down.property
  rw [hzero, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every constant self-map of `S^n` (`n ≥ 0`) has integral degree `0`. -/
@[simp]
theorem sphereIntDegree_const {n : ℕ} (c : TopCat.sphere.{w} n) :
    sphereIntDegree (ContinuousMap.const (TopCat.sphere.{w} n) c) = 0 :=
  sphereDegree_const ℤ c

/-- **Surjectivity from nonzero degree.** Over any ring `R`, any continuous self-map `f` of `S^n`
with `sphereDegree R f ≠ 0` is surjective (in particular when `[Nontrivial R]`). -/
theorem surjective_of_sphereDegree_ne_zero {R : Type u} [Ring R] {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : sphereDegree R f ≠ 0) :
    Function.Surjective f := by
  by_contra hns
  exact hf (sphereDegree_eq_zero_of_not_surjective R hns)

/-- Any continuous self-map of `S^n` with nonzero integral degree is surjective. -/
theorem surjective_of_sphereIntDegree_ne_zero {n : ℕ}
    {f : C(TopCat.sphere.{w} n, TopCat.sphere.{w} n)} (hf : sphereIntDegree f ≠ 0) :
    Function.Surjective f :=
  surjective_of_sphereDegree_ne_zero hf

end CoreLaws

end TauCeti

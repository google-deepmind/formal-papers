module

public import PaperLib.Topology.SurfaceMappingClass.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Topology.FilledHull
public import TauCeti.Topology.Homotopy.Isotopy.Basic
public import TauCeti.Topology.JordanCurve.Basic

import PaperLib.Topology.SurfaceMappingClass.AnnulusStripCover
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Homotopy.AmbientIsotopic.Basic

/-!
# Universal Covering, Lattice-Equivariant Isotopies, and Vertical Curves on the Two-Torus

This module provides the universal covering map `PaperLib.LowComplexityTorus.torusCover :
ℂ → Circle × Circle`, `ℤ²`-equivariant lifting and descent primitives for homeomorphisms and
ambient isotopies, periodic extension of disjoint-translate and Jordan-disk isotopies, and the
rotated vertical torus curve predicate with local left-stub extraction.

## Main definitions

- `PaperLib.LowComplexityTorus.torusCover`: the universal covering map
  `z ↦ (Circle.exp (2π z.re), Circle.exp (2π z.im))` from `ℂ` to `Circle × Circle`.
- `PaperLib.LowComplexityTorus.latticeVec`: the lattice translation vector `m + n * i` in `ℂ`.
- `PaperLib.LowComplexityTorus.IsZ2Equiv`: `ℤ²`-equivariance for `ℂ ≃ₜ ℂ`.
- `PaperLib.LowComplexityTorus.IsZ2EquivIsotopy`: `ℤ²`-equivariance for `TauCeti.AmbientIsotopy ℂ`.
- `PaperLib.LowComplexityTorus.IsVertTorusCurve`: simple `(-I)`-quasi-periodic curve disjoint from
  horizontal integer translates and having finitely many transverse vertical crossings per period.
- `PaperLib.LowComplexityTorus.vertTorusCrossings`: vertical crossing parameters in `[0, 1)`.

## Main results

- `PaperLib.LowComplexityTorus.isCoveringMap_torusCover`,
  `PaperLib.LowComplexityTorus.isOpenQuotientMap_torusCover`,
  `PaperLib.LowComplexityTorus.torusCover_surjective`,
  `PaperLib.LowComplexityTorus.torusCover_eq_iff`: covering-map, open quotient, and fiber
  properties of `torusCover`.
- `PaperLib.LowComplexityTorus.exists_z2Equiv_lift_of_homotopic_id`,
  `PaperLib.LowComplexityTorus.exists_torus_lift_ambientIsotopy`: lifting of homotopic-to-identity
  torus homeomorphisms and ambient isotopies to `ℤ²`-equivariant maps on `ℂ`.
- `PaperLib.LowComplexityTorus.exists_torus_ambientIsotopy_of_z2Equiv`,
  `PaperLib.LowComplexityTorus.mk_eq_of_z2Equiv_ambientIsotopy`,
  `PaperLib.LowComplexityTorus.exists_z2Equiv_shift_isotopy`,
  `PaperLib.LowComplexityTorus.exists_z2Equiv_ambientIsotopy_of_disjoint_translates`,
  `PaperLib.LowComplexityTorus.exists_extend_filledHull_to_torus`: isotopy descent, mapping-class
  preservation, periodic extension, and Jordan-disk extension on `Circle × Circle`.
- `PaperLib.LowComplexityTorus.exists_vertTorus_left_stub_left`,
  `PaperLib.LowComplexityTorus.exists_vertTorus_left_stub_right`: local left-stub extraction at
  endpoints of a right-sided excursion of an `IsVertTorusCurve`.

## References

- B. Farb and D. Margalit, *A Primer on Mapping Class Groups*, Princeton Univ. Press, 2011.
- J. Stillwell, *Classical Topology and Combinatorial Group Theory*, Springer, 1993.
- D. B. A. Epstein, *Curves on 2-manifolds and isotopies*, Acta Math. 115 (1966), 83–107.
- H. Zieschang, E. Vogt, and H.-D. Coldewey, *Surfaces and Planar Discontinuous Groups*,
  Springer Lecture Notes in Math. 835, 1980.
-/

public section

noncomputable section

open Set Metric Topology Filter Function Complex
open scoped Real unitInterval

namespace PaperLib.LowComplexityTorus

/-! ### 1. Universal Covering Map and `ℤ²`-Equivariance -/

/-- The universal covering map `ℂ → Circle × Circle` wrapping `z` to
`(Circle.exp (2π z.re), Circle.exp (2π z.im))`. -/
def torusCover (z : ℂ) : Circle × Circle :=
  (Circle.exp (2 * Real.pi * z.re), Circle.exp (2 * Real.pi * z.im))

private lemma torusCover_apply_aux (z : ℂ) :
    torusCover z = (Circle.exp (2 * Real.pi * z.re), Circle.exp (2 * Real.pi * z.im)) := rfl

/-- Evaluation formula for `torusCover`. -/
@[simp]
theorem torusCover_apply (z : ℂ) :
    torusCover z = (Circle.exp (2 * Real.pi * z.re), Circle.exp (2 * Real.pi * z.im)) :=
  torusCover_apply_aux z

/-- Continuity of `torusCover`. -/
theorem continuous_torusCover : Continuous torusCover :=
  (Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_re)).prodMk
    (Circle.exp.continuous.comp (continuous_const.mul Complex.continuous_im))

/-- `torusCover : ℂ → Circle × Circle` is a covering map. -/
theorem isCoveringMap_torusCover : IsCoveringMap torusCover := by
  have h2pi : (2 * π : ℝ) ≠ 0 := by positivity
  let a : ℝ ≃ₜ ℝ := Homeomorph.mulLeft₀ (2 * π) h2pi
  have ha : IsCoveringMap (Circle.exp ∘ a) := Circle.isCoveringMap_exp.comp_homeomorph a
  have hprod : IsCoveringMap (Prod.map (Circle.exp ∘ a) (Circle.exp ∘ a)) := ha.prodMap ha
  exact hprod.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph

/-- Surjectivity of `torusCover`. -/
theorem torusCover_surjective : Surjective torusCover := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective a
  obtain ⟨y, rfl⟩ := Circle.exp_surjective b
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  refine ⟨((x / (2 * Real.pi) : ℝ) : ℂ) + ((y / (2 * Real.pi) : ℝ) : ℂ) * Complex.I, ?_⟩
  simp only [torusCover_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im,
    Complex.mul_im, zero_add]
  rw [mul_div_cancel₀ _ h2pi, mul_div_cancel₀ _ h2pi]

/-- `torusCover` is an open map. -/
theorem isOpenMap_torusCover : IsOpenMap torusCover :=
  isCoveringMap_torusCover.isOpenMap

/-- `torusCover` is an open quotient map. -/
theorem isOpenQuotientMap_torusCover : IsOpenQuotientMap torusCover :=
  ⟨torusCover_surjective, continuous_torusCover, isOpenMap_torusCover⟩

/-- Lattice shift by `(m, n) ∈ ℤ × ℤ` in `ℂ`. -/
def latticeVec (m n : ℤ) : ℂ := (m : ℂ) + (n : ℂ) * Complex.I

private lemma latticeVec_apply_aux (m n : ℤ) :
    latticeVec m n = (m : ℂ) + (n : ℂ) * Complex.I := rfl

/-- Evaluation formula for `latticeVec`. -/
@[simp]
theorem latticeVec_apply (m n : ℤ) :
    latticeVec m n = (m : ℂ) + (n : ℂ) * Complex.I :=
  latticeVec_apply_aux m n

/-- `torusCover` is invariant under `ℤ²`-lattice shifts. -/
theorem torusCover_add_latticeVec (z : ℂ) (m n : ℤ) :
    torusCover (z + latticeVec m n) = torusCover z := by
  simp only [torusCover_apply, latticeVec_apply, Complex.add_re, Complex.intCast_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self,
    add_zero, Complex.add_im, Complex.mul_im, zero_add]
  apply Prod.ext
  · dsimp only
    rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (m : ℝ), Circle.exp_int_mul_two_pi,
      mul_one]
  · dsimp only
    rw [mul_add, Circle.exp_add, mul_comm (2 * Real.pi) (n : ℝ), Circle.exp_int_mul_two_pi,
      mul_one]

/-- `torusCover` is invariant under expanded `ℤ²`-lattice shifts `z + m + n * i`. -/
theorem torusCover_add_lattice (z : ℂ) (m n : ℤ) :
    torusCover (z + (m : ℂ) + (n : ℂ) * Complex.I) = torusCover z := by
  rw [add_assoc]
  exact torusCover_add_latticeVec z m n

/-- Fiber characterization of `torusCover`: two points have the same image iff they differ by a
`ℤ²`-lattice vector. -/
theorem torusCover_eq_iff {z₁ z₂ : ℂ} :
    torusCover z₁ = torusCover z₂ ↔ ∃ m n : ℤ, z₁ = z₂ + latticeVec m n := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [torusCover_apply] at h1 h2
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h2
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hre : z₁.re = z₂.re + (m : ℝ) := by
      apply mul_left_cancel₀ h2pi
      linarith
    have him : z₁.im = z₂.im + (n : ℝ) := by
      apply mul_left_cancel₀ h2pi
      linarith
    refine ⟨m, n, Complex.ext ?_ ?_⟩
    · simp [latticeVec_apply, hre]
    · simp [latticeVec_apply, him]
  · rintro ⟨m, n, rfl⟩
    exact torusCover_add_latticeVec z₂ m n

/-- A homeomorphism `H : ℂ ≃ₜ ℂ` is `ℤ²`-equivariant when it commutes with all lattice shifts. -/
@[expose] def IsZ2Equiv (H : ℂ ≃ₜ ℂ) : Prop :=
  ∀ (m n : ℤ) (z : ℂ), H (z + latticeVec m n) = H z + latticeVec m n

/-- An ambient isotopy `Φ` of `ℂ` is `ℤ²`-equivariant when every time slice commutes with all
lattice shifts. -/
@[expose] def IsZ2EquivIsotopy (Φ : TauCeti.AmbientIsotopy ℂ) : Prop :=
  ∀ (t : I) (m n : ℤ) (z : ℂ),
    Φ.toContinuousMap (t, z + latticeVec m n) = Φ.toContinuousMap (t, z) + latticeVec m n

theorem IsZ2Equiv.symm {H : ℂ ≃ₜ ℂ} (hH : IsZ2Equiv H) : IsZ2Equiv H.symm := fun m n w => by
  apply H.injective
  rw [H.apply_symm_apply, hH m n, H.apply_symm_apply]

theorem IsZ2Equiv.trans {H₁ H₂ : ℂ ≃ₜ ℂ} (h₁ : IsZ2Equiv H₁) (h₂ : IsZ2Equiv H₂) :
    IsZ2Equiv (H₁.trans H₂) := fun m n z => by
  change H₂ (H₁ (z + latticeVec m n)) = H₂ (H₁ z) + latticeVec m n
  rw [h₁ m n z, h₂ m n (H₁ z)]

theorem IsZ2EquivIsotopy.homeomorph {Φ : TauCeti.AmbientIsotopy ℂ} (hΦ : IsZ2EquivIsotopy Φ)
    (t : I) : IsZ2Equiv (Φ.homeomorph t) := fun m n z => by
  simp only [TauCeti.AmbientIsotopy.homeomorph_apply]
  exact hΦ t m n z

theorem IsZ2EquivIsotopy.finalHomeomorph {Φ : TauCeti.AmbientIsotopy ℂ} (hΦ : IsZ2EquivIsotopy Φ) :
    IsZ2Equiv Φ.finalHomeomorph := fun m n z => by
  simp only [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  exact hΦ 1 m n z

theorem IsZ2EquivIsotopy.symm {Φ : TauCeti.AmbientIsotopy ℂ} (hΦ : IsZ2EquivIsotopy Φ) :
    IsZ2EquivIsotopy Φ.symm := fun t m n w => by
  have h1 := (hΦ.homeomorph t).symm m n w
  rw [← TauCeti.AmbientIsotopy.homeomorph_symm] at h1
  simpa only [TauCeti.AmbientIsotopy.homeomorph_apply] using h1

/-! ### 2. Lifting Homotopies, Homeomorphisms, and Ambient Isotopies Along `torusCover` -/

/-- Lift a continuous map `I × ℂ → Circle × Circle` along `torusCover` via convexity of
`[0, 1] × ℂ ⊆ ℝ × ℂ`. -/
private lemma exists_lift_I_prod_C (G : C(I × ℂ, Circle × Circle)) (z₀ : ℂ)
    (h0 : torusCover z₀ = G (0, 0)) :
    ∃ F : C(I × ℂ, ℂ), F (0, 0) = z₀ ∧ ∀ p, torusCover (F p) = G p := by
  let S : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ univ
  have hS_conv : Convex ℝ S := (convex_Icc (0 : ℝ) 1).prod convex_univ
  let eS : (I × ℂ) ≃ₜ ↥S :=
    { toFun := fun p ↦ ⟨(p.1.val, p.2), ⟨p.1.property, trivial⟩⟩
      invFun := fun q ↦ (⟨q.val.1, q.property.1⟩, q.val.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let q₀ : ↥S := eS (0, 0)
  let fS : C(↥S, Circle × Circle) := G.comp eS.symm.toContinuousMap
  obtain ⟨L, ⟨hL0, hLcov⟩, -⟩ :=
    isCoveringMap_torusCover.existsUnique_continuousMap_lifts_of_convex hS_conv fS q₀ z₀
      (by simpa [fS, q₀] using h0)
  refine ⟨L.comp eS.toContinuousMap, by simpa [q₀] using hL0, fun p ↦ ?_⟩
  have h1 := congrFun hLcov (eS p); simpa [fS] using h1

/-- Every self-homeomorphism `h : Circle × Circle ≃ₜ Circle × Circle` homotopic to the identity
lifts along `torusCover` to a `ℤ²`-equivariant homeomorphism `H : ℂ ≃ₜ ℂ`. -/
theorem exists_z2Equiv_lift_of_homotopic_id (h : Circle × Circle ≃ₜ Circle × Circle)
    (hh : h.toContinuousMap.Homotopic (ContinuousMap.id (Circle × Circle))) :
    ∃ H : ℂ ≃ₜ ℂ, IsZ2Equiv H ∧ ∀ z : ℂ, torusCover (H z) = h (torusCover z) := by
  obtain ⟨H⟩ := hh.symm
  let G : C(I × ℂ, Circle × Circle) :=
    ⟨fun p ↦ H (p.1, torusCover p.2), H.continuous.comp (continuous_fst.prodMk
      (continuous_torusCover.comp continuous_snd))⟩
  have hG0 : G (0, 0) = torusCover 0 := by simp [G]
  obtain ⟨Gtilde, hGtilde0, hGtilde_cov⟩ := exists_lift_I_prod_C G 0 hG0.symm
  have hcov (t : I) (z : ℂ) : torusCover (Gtilde (t, z)) = H (t, torusCover z) :=
    hGtilde_cov (t, z)
  have hzero (z : ℂ) : Gtilde (0, z) = z := by
    have hcomp := isCoveringMap_torusCover.eq_of_comp_eq
      (Gtilde.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
      (funext fun w ↦ by change torusCover (Gtilde (0, w)) = torusCover w; rw [hcov]; simp)
      0 (by simpa using hGtilde0)
    exact congrFun hcomp z
  have hequiv (t : I) (m n : ℤ) (z : ℂ) :
      Gtilde (t, z + latticeVec m n) = Gtilde (t, z) + latticeVec m n := by
    have hcomp := isCoveringMap_torusCover.eq_of_comp_eq
      (g₁ := fun s : I ↦ Gtilde (s, z + latticeVec m n))
      (g₂ := fun s : I ↦ Gtilde (s, z) + latticeVec m n)
      (by fun_prop) (by fun_prop)
      (funext fun s ↦ by
        change torusCover (Gtilde (s, z + latticeVec m n)) =
          torusCover (Gtilde (s, z) + latticeVec m n)
        rw [hcov, torusCover_add_latticeVec, torusCover_add_latticeVec, hcov])
      0 (by rw [hzero, hzero])
    exact congrFun hcomp t
  let fFun : ℂ → ℂ := fun z ↦ Gtilde (1, z)
  have hf_cont : Continuous fFun := Gtilde.continuous.comp (continuous_const.prodMk continuous_id)
  have hf_cov (z : ℂ) : torusCover (fFun z) = h (torusCover z) := by
    change torusCover (Gtilde (1, z)) = h (torusCover z); rw [hcov]; simp
  let Ginv : C(ℂ, Circle × Circle) :=
    ⟨fun z ↦ h.symm (torusCover z), h.symm.continuous.comp continuous_torusCover⟩
  have hGinv0 : torusCover 0 = Ginv (fFun 0) := by
    change torusCover 0 = h.symm (torusCover (fFun 0)); rw [hf_cov, h.symm_apply_apply]
  obtain ⟨gFun, hg0, hg_cov⟩ :=
    (isCoveringMap_torusCover.existsUnique_continuousMap_lifts Ginv (fFun 0) 0 hGinv0).exists
  have hg_cov' (w : ℂ) : torusCover (gFun w) = h.symm (torusCover w) := congrFun hg_cov w
  have hgf (z : ℂ) : gFun (fFun z) = z := by
    have hcomp := isCoveringMap_torusCover.eq_of_comp_eq
      (gFun.continuous.comp hf_cont) continuous_id
      (funext fun w ↦ by
        change torusCover (gFun (fFun w)) = torusCover w
        rw [hg_cov', hf_cov, h.symm_apply_apply])
      0 (by simpa using hg0)
    exact congrFun hcomp z
  have hfg (z : ℂ) : fFun (gFun z) = z := by
    have hcomp := isCoveringMap_torusCover.eq_of_comp_eq
      (hf_cont.comp gFun.continuous) continuous_id
      (funext fun w ↦ by
        change torusCover (fFun (gFun w)) = torusCover w
        rw [hf_cov, hg_cov', h.apply_symm_apply])
      (fFun 0) (by change fFun (gFun (fFun 0)) = fFun 0; rw [hg0])
    exact congrFun hcomp z
  exact ⟨{ toFun := fFun, invFun := gFun, left_inv := hgf, right_inv := hfg,
           continuous_toFun := hf_cont, continuous_invFun := gFun.continuous },
    fun m n z ↦ hequiv 1 m n z, hf_cov⟩

/-- Lift an `AmbientIsotopy (Circle × Circle)` along `torusCover` to a `ℤ²`-equivariant
`AmbientIsotopy ℂ`. -/
theorem exists_torus_lift_ambientIsotopy (Φ : TauCeti.AmbientIsotopy (Circle × Circle)) :
    ∃ Ψ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Ψ ∧
      ∀ (t : I) (z : ℂ), torusCover (Ψ.toContinuousMap (t, z)) =
        Φ.toContinuousMap (t, torusCover z) := by
  let G : C(I × ℂ, Circle × Circle) :=
    ⟨fun p ↦ Φ.toContinuousMap (p.1, torusCover p.2),
      Φ.continuous.comp (continuous_fst.prodMk (continuous_torusCover.comp continuous_snd))⟩
  have hG0 : torusCover 0 = G (0, 0) := by
    change torusCover 0 = Φ.toContinuousMap (0, torusCover 0); rw [Φ.map_zero_left]
  obtain ⟨F, hF0', hFcov'⟩ := exists_lift_I_prod_C G 0 hG0
  have hFcov (t : I) (z : ℂ) : torusCover (F (t, z)) = Φ.toContinuousMap (t, torusCover z) :=
    hFcov' (t, z)
  have hF0 (z : ℂ) : F (0, z) = z := by
    exact congrFun (isCoveringMap_torusCover.eq_of_comp_eq
      (F.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
      (funext fun w ↦ by
        change torusCover (F (0, w)) = torusCover w; rw [hFcov, Φ.map_zero_left])
      0 (by simpa using hF0')) z
  have hFshift (t : I) (m n : ℤ) (z : ℂ) :
      F (t, z + latticeVec m n) = F (t, z) + latticeVec m n := by
    exact congrFun (isCoveringMap_torusCover.eq_of_comp_eq
      (g₁ := fun s : I ↦ F (s, z + latticeVec m n))
      (g₂ := fun s : I ↦ F (s, z) + latticeVec m n)
      (by fun_prop) (by fun_prop)
      (funext fun s ↦ by
        change torusCover (F (s, z + latticeVec m n)) =
          torusCover (F (s, z) + latticeVec m n)
        rw [hFcov, torusCover_add_latticeVec, torusCover_add_latticeVec, hFcov])
      0 (by rw [hF0, hF0])) t
  let Ginv : C(I × ℂ, Circle × Circle) :=
    ⟨fun p ↦ (Φ.totalHomeomorph.symm (p.1, torusCover p.2)).2,
      continuous_snd.comp (Φ.totalHomeomorph.symm.continuous.comp
        (continuous_fst.prodMk (continuous_torusCover.comp continuous_snd)))⟩
  have hGinv0 : torusCover 0 = Ginv (0, 0) := by
    change torusCover 0 = (Φ.totalHomeomorph.symm (0, torusCover 0)).2
    have h0 : Φ.totalHomeomorph (0, torusCover 0) = (0, torusCover 0) := by
      rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply, Φ.map_zero_left]
    have := congrArg Prod.snd (Φ.totalHomeomorph.symm_apply_apply (0, torusCover 0))
    simpa [h0] using this.symm
  obtain ⟨Finv, hFinv0', hFinvcov'⟩ := exists_lift_I_prod_C Ginv 0 hGinv0
  have hFinvcov (t : I) (z : ℂ) :
      torusCover (Finv (t, z)) = (Φ.totalHomeomorph.symm (t, torusCover z)).2 :=
    hFinvcov' (t, z)
  have hFinv0 (z : ℂ) : Finv (0, z) = z := by
    exact congrFun (isCoveringMap_torusCover.eq_of_comp_eq
      (Finv.continuous.comp (continuous_const.prodMk continuous_id)) continuous_id
      (funext fun w ↦ by
        change torusCover (Finv (0, w)) = torusCover w; rw [hFinvcov]
        have h0 : Φ.totalHomeomorph (0, torusCover w) = (0, torusCover w) := by
          rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply, Φ.map_zero_left]
        have := congrArg Prod.snd (Φ.totalHomeomorph.symm_apply_apply (0, torusCover w))
        simpa [h0] using this)
      0 (by simpa using hFinv0')) z
  have hleft (p : I × ℂ) : Finv (p.1, F p) = p.2 := by
    exact congrFun (isCoveringMap_torusCover.eq_of_comp_eq
      (Finv.continuous.comp (continuous_fst.prodMk F.continuous)) continuous_snd
      (funext fun q ↦ by
        change torusCover (Finv (q.1, F q)) = torusCover q.2
        rw [hFinvcov, hFcov]
        have := congrArg Prod.snd (Φ.totalHomeomorph.symm_apply_apply (q.1, torusCover q.2))
        simpa [TauCeti.AmbientIsotopy.totalHomeomorph_apply] using this)
      (0, 0) (by change Finv (0, F (0, 0)) = 0; rw [hF0, hFinv0])) p
  have hright (p : I × ℂ) : F (p.1, Finv p) = p.2 := by
    exact congrFun (isCoveringMap_torusCover.eq_of_comp_eq
      (F.continuous.comp (continuous_fst.prodMk Finv.continuous)) continuous_snd
      (funext fun q ↦ by
        change torusCover (F (q.1, Finv q)) = torusCover q.2
        rw [hFcov, hFinvcov]
        have ht := Φ.totalHomeomorph_symm_fst (q.1, torusCover q.2)
        have hv := congrArg Prod.snd (Φ.totalHomeomorph.apply_symm_apply (q.1, torusCover q.2))
        rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply] at hv; dsimp only at hv
        rw [← Prod.mk.eta (p := Φ.totalHomeomorph.symm (q.1, torusCover q.2)), ht] at hv
        exact hv)
      (0, 0) (by change F (0, Finv (0, 0)) = 0; rw [hFinv0, hF0])) p
  let Htot : (I × ℂ) ≃ₜ (I × ℂ) :=
    { toFun := fun p ↦ (p.1, F p)
      invFun := fun p ↦ (p.1, Finv p)
      left_inv := fun p ↦ Prod.ext rfl (hleft p)
      right_inv := fun p ↦ Prod.ext rfl (hright p)
      continuous_toFun := continuous_fst.prodMk F.continuous
      continuous_invFun := continuous_fst.prodMk Finv.continuous }
  exact ⟨{ toContinuousMap := F
           isHomeomorph_total' := Htot.isHomeomorph
           map_zero_left' := hF0 }, hFshift, hFcov⟩

/-! ### 3. Descending `ℤ²`-Equivariant Ambient Isotopies to `Circle × Circle` -/

/-- Every `ℤ²`-equivariant ambient isotopy `Φ` of `ℂ` descends along `torusCover` to an ambient
isotopy `Ψ` of `Circle × Circle`. -/
theorem exists_torus_ambientIsotopy_of_z2Equiv (Φ : TauCeti.AmbientIsotopy ℂ)
    (hΦ : IsZ2EquivIsotopy Φ) :
    ∃ Ψ : TauCeti.AmbientIsotopy (Circle × Circle),
      ∀ (t : I) (z : ℂ), Ψ.toContinuousMap (t, torusCover z) =
        torusCover (Φ.toContinuousMap (t, z)) := by
  let q : C(I × ℂ, I × (Circle × Circle)) :=
    ⟨Prod.map id torusCover, continuous_id.prodMap continuous_torusCover⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap isOpenQuotientMap_torusCover).isQuotientMap
  let fwd0 : C(I × ℂ, Circle × Circle) :=
    ⟨fun p => torusCover (Φ.toContinuousMap p), continuous_torusCover.comp Φ.continuous⟩
  have hfwd0 : FactorsThrough fwd0 q := by
    rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ heq
    obtain ⟨rfl, hcov⟩ := Prod.mk.inj heq
    obtain ⟨m, n, rfl⟩ := torusCover_eq_iff.mp hcov
    change torusCover (Φ.toContinuousMap (t₁, z₂ + latticeVec m n)) =
      torusCover (Φ.toContinuousMap (t₁, z₂))
    rw [hΦ t₁ m n z₂, torusCover_add_latticeVec]
  let bwd0 : C(I × ℂ, Circle × Circle) :=
    ⟨fun p => torusCover (Φ.symm.toContinuousMap p), continuous_torusCover.comp Φ.symm.continuous⟩
  have hbwd0 : FactorsThrough bwd0 q := by
    rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ heq
    obtain ⟨rfl, hcov⟩ := Prod.mk.inj heq
    obtain ⟨m, n, rfl⟩ := torusCover_eq_iff.mp hcov
    change torusCover (Φ.symm.toContinuousMap (t₁, z₂ + latticeVec m n)) =
      torusCover (Φ.symm.toContinuousMap (t₁, z₂))
    rw [hΦ.symm t₁ m n z₂, torusCover_add_latticeVec]
  let fwd : C(I × (Circle × Circle), Circle × Circle) := hq.lift fwd0 hfwd0
  let bwd : C(I × (Circle × Circle), Circle × Circle) := hq.lift bwd0 hbwd0
  have hfwd_eq : ∀ (t : I) (z : ℂ), fwd (t, torusCover z) = torusCover (Φ.toContinuousMap (t, z)) :=
    fun t z => DFunLike.congr_fun (hq.lift_comp fwd0 hfwd0) (t, z)
  have hbwd_eq : ∀ (t : I) (z : ℂ),
      bwd (t, torusCover z) = torusCover (Φ.symm.toContinuousMap (t, z)) :=
    fun t z => DFunLike.congr_fun (hq.lift_comp bwd0 hbwd0) (t, z)
  let totalH : I × (Circle × Circle) ≃ₜ I × (Circle × Circle) :=
    { toFun := fun p => (p.1, fwd p)
      invFun := fun p => (p.1, bwd p)
      left_inv := fun ⟨t, w⟩ => by
        obtain ⟨z, rfl⟩ := torusCover_surjective w
        ext1
        · rfl
        · dsimp only
          rw [hfwd_eq, hbwd_eq, Φ.symm_apply_apply_slice t z]
      right_inv := fun ⟨t, w⟩ => by
        obtain ⟨z, rfl⟩ := torusCover_surjective w
        ext1
        · rfl
        · dsimp only
          rw [hbwd_eq, hfwd_eq, Φ.apply_symm_apply_slice t z]
      continuous_toFun := continuous_fst.prodMk fwd.continuous
      continuous_invFun := continuous_fst.prodMk bwd.continuous }
  let Ψ : TauCeti.AmbientIsotopy (Circle × Circle) :=
    { toContinuousMap := fwd
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun w => by
        obtain ⟨z, rfl⟩ := torusCover_surjective w
        change fwd (0, torusCover z) = torusCover z
        rw [hfwd_eq, Φ.map_zero_left z] }
  exact ⟨Ψ, hfwd_eq⟩

/-- Updating a `ℤ²`-equivariant lift `H` of `h` by a `ℤ²`-equivariant ambient isotopy `Φ` preserves
the mapping class of `h` in `MappingClassGroup (Circle × Circle)`. -/
theorem mk_eq_of_z2Equiv_ambientIsotopy {h : Circle × Circle ≃ₜ Circle × Circle} {H : ℂ ≃ₜ ℂ}
    (hcov : ∀ z : ℂ, torusCover (H z) = h (torusCover z))
    {Φ : TauCeti.AmbientIsotopy ℂ} (hΦ : IsZ2EquivIsotopy Φ) :
    ∃ h' : Circle × Circle ≃ₜ Circle × Circle,
      Homeomorph.MappingClassGroup.mk h = Homeomorph.MappingClassGroup.mk h' ∧
      ∀ z : ℂ, torusCover (Φ.finalHomeomorph (H z)) = h' (torusCover z) := by
  obtain ⟨Ψ, hΨ⟩ := exists_torus_ambientIsotopy_of_z2Equiv Φ hΦ
  let h' : Circle × Circle ≃ₜ Circle × Circle := h.trans Ψ.finalHomeomorph
  refine ⟨h', ?_, ?_⟩
  · have hmul : h' = Ψ.finalHomeomorph * h := rfl
    rw [hmul, map_mul, Homeomorph.MappingClassGroup.mk_eq_one_iff.mpr ⟨Ψ, rfl⟩, one_mul]
  · intro z
    change torusCover (Φ.finalHomeomorph (H z)) = Ψ.finalHomeomorph (h (torusCover z))
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
      ← hcov z, hΨ 1 (H z)]

/-- Straight-line translation isotopy `(t, z) ↦ z + t • v` is `ℤ²`-equivariant. -/
theorem exists_z2Equiv_shift_isotopy (v : ℂ) :
    ∃ Φ : TauCeti.AmbientIsotopy ℂ, IsZ2EquivIsotopy Φ ∧
      ∀ z : ℂ, Φ.finalHomeomorph z = z + v := by
  let fwd : C(I × ℂ, ℂ) :=
    ⟨fun p => p.2 + ((p.1 : ℝ) : ℂ) * v,
      continuous_snd.add
        ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
          continuous_const)⟩
  let totalH : I × ℂ ≃ₜ I × ℂ :=
    { toFun := fun p => (p.1, fwd p)
      invFun := fun p => (p.1, p.2 - ((p.1 : ℝ) : ℂ) * v)
      left_inv := fun ⟨t, z⟩ => by ext <;> simp [fwd]
      right_inv := fun ⟨t, z⟩ => by ext <;> simp [fwd]
      continuous_toFun := continuous_fst.prodMk fwd.continuous
      continuous_invFun := continuous_fst.prodMk (continuous_snd.sub
        ((Complex.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).mul
          continuous_const)) }
  let Φ : TauCeti.AmbientIsotopy ℂ :=
    { toContinuousMap := fwd
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun z => by simp [fwd] }
  refine ⟨Φ, fun t m n z => ?_, fun z => ?_⟩
  · change (z + latticeVec m n) + ((t : ℝ) : ℂ) * v = (z + ((t : ℝ) : ℂ) * v) + latticeVec m n
    ring
  · rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change z + (((1 : I) : ℝ) : ℂ) * v = z + v
    simp

/-! ### 4. Periodic Extension of Disjoint-Translate and Jordan-Disk Isotopies -/

private lemma periodicMap_of_disjoint_translates {U : Set ℂ} (hU_bdd : Bornology.IsBounded U)
    (hdisj : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      Disjoint U ((fun z : ℂ => z + latticeVec m n) '' U))
    {F : C(I × ℂ, ℂ)}
    (hfix : ∀ (t : I) (z : ℂ), z ∉ U → F (t, z) = z)
    (hmaps : ∀ (t : I) (z : ℂ), z ∈ U → F (t, z) ∈ U) :
    ∃ G : C(I × ℂ, ℂ),
      (∀ (t : I) (m n : ℤ) (z : ℂ), G (t, z + latticeVec m n) = G (t, z) + latticeVec m n) ∧
      (∀ (t : I) (z : ℂ), z ∈ U → G (t, z) = F (t, z)) ∧
      (∀ (t : I) (z : ℂ), (∀ m n : ℤ, z - latticeVec m n ∉ U) → G (t, z) = z) := by
  classical
  have huniq : ∀ {z : ℂ} {m₁ n₁ m₂ n₂ : ℤ},
      z - latticeVec m₁ n₁ ∈ U → z - latticeVec m₂ n₂ ∈ U → (m₁, n₁) = (m₂, n₂) := by
    intro z m₁ n₁ m₂ n₂ h₁ h₂
    by_contra hne
    have hdiff : (m₂ - m₁, n₂ - n₁) ≠ (0, 0) := by
      intro h0
      apply hne
      have hm : m₂ - m₁ = 0 := congrArg Prod.fst h0
      have hn : n₂ - n₁ = 0 := congrArg Prod.snd h0
      exact Prod.ext (sub_eq_zero.mp hm).symm (sub_eq_zero.mp hn).symm
    have hmem : z - latticeVec m₁ n₁ ∈
        (fun w : ℂ => w + latticeVec (m₂ - m₁) (n₂ - n₁)) '' U := by
      refine ⟨z - latticeVec m₂ n₂, h₂, ?_⟩
      simp only [latticeVec_apply]
      push_cast
      ring
    exact disjoint_left.mp (hdisj (m₂ - m₁) (n₂ - n₁) hdiff) h₁ hmem
  let gFun : I × ℂ → ℂ := fun p =>
    if h : ∃ q : ℤ × ℤ, p.2 - latticeVec q.1 q.2 ∈ U then
      F (p.1, p.2 - latticeVec (Classical.choose h).1 (Classical.choose h).2) +
        latticeVec (Classical.choose h).1 (Classical.choose h).2
    else p.2
  have hgFun_mem : ∀ (t : I) (m n : ℤ) (z : ℂ), z - latticeVec m n ∈ U →
      gFun (t, z) = F (t, z - latticeVec m n) + latticeVec m n := by
    intro t m n z hz
    have hex : ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U := ⟨(m, n), hz⟩
    have hchoose := Classical.choose_spec hex
    have heq : Classical.choose hex = (m, n) := huniq hchoose hz
    simp only [gFun, hex, ↓reduceDIte]
    rw [heq]
  have hgFun_notMem : ∀ (t : I) (z : ℂ), (∀ m n : ℤ, z - latticeVec m n ∉ U) →
      gFun (t, z) = z := by
    intro t z hz
    have hnex : ¬ ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U := by
      rintro ⟨⟨m, n⟩, hm⟩
      exact hz m n hm
    simp only [gFun, hnex, ↓reduceDIte]
  have hgFun_cont : Continuous gFun := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, z₀⟩
    obtain ⟨R, hR⟩ := hU_bdd.subset_ball (0 : ℂ)
    let N : ℤ := ⌈|z₀.re| + |z₀.im| + max R 0 + 2⌉
    let box : Finset (ℤ × ℤ) := (Finset.Icc (-N) N) ×ˢ (Finset.Icc (-N) N)
    have hbox_cover : ∀ (z : ℂ), z ∈ ball z₀ 1 → ∀ (m n : ℤ),
        z - latticeVec m n ∈ U → (m, n) ∈ box := by
      intro z hz m n hmem
      have hdist : ‖z - z₀‖ < 1 := mem_ball_iff_norm.mp hz
      have hU_norm : ‖z - latticeVec m n‖ < R := mem_ball_zero_iff.mp (hR hmem)
      have hlat : ‖latticeVec m n‖ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖z - latticeVec m n‖ := by
        calc ‖latticeVec m n‖
            = ‖(z - z₀) + z₀ - (z - latticeVec m n)‖ := by ring_nf
          _ ≤ ‖(z - z₀) + z₀‖ + ‖z - latticeVec m n‖ := norm_sub_le _ _
          _ ≤ ‖z - z₀‖ + ‖z₀‖ + ‖z - latticeVec m n‖ := by linarith [norm_add_le (z - z₀) z₀]
      have hz₀_le : ‖z₀‖ ≤ |z₀.re| + |z₀.im| := Complex.norm_le_abs_re_add_abs_im z₀
      have hm_le : |(m : ℝ)| ≤ ‖latticeVec m n‖ := by
        have hre : (latticeVec m n).re = (m : ℝ) := by simp [latticeVec_apply]
        rw [← hre]
        exact Complex.abs_re_le_norm (latticeVec m n)
      have hn_le : |(n : ℝ)| ≤ ‖latticeVec m n‖ := by
        have him : (latticeVec m n).im = (n : ℝ) := by simp [latticeVec_apply]
        rw [← him]
        exact Complex.abs_im_le_norm (latticeVec m n)
      have hRle : R ≤ max R 0 := le_max_left R 0
      have hN_ge : |z₀.re| + |z₀.im| + max R 0 + 2 ≤ (N : ℝ) := Int.le_ceil _
      have hm_abs : |(m : ℝ)| ≤ (N : ℝ) := by linarith
      have hn_abs : |(n : ℝ)| ≤ (N : ℝ) := by linarith
      have hm_int : -N ≤ m ∧ m ≤ N := by
        rw [abs_le] at hm_abs
        exact ⟨by exact_mod_cast hm_abs.1, by exact_mod_cast hm_abs.2⟩
      have hn_int : -N ≤ n ∧ n ≤ N := by
        rw [abs_le] at hn_abs
        exact ⟨by exact_mod_cast hn_abs.1, by exact_mod_cast hn_abs.2⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hm_int, Finset.mem_Icc.mpr hn_int⟩
    let step (q : ℤ × ℤ) (t : I) (w : ℂ) : ℂ := F (t, w - latticeVec q.1 q.2) + latticeVec q.1 q.2
    have hstep_cont : ∀ q : ℤ × ℤ, Continuous (fun p : I × ℂ => step q p.1 p.2) := fun q =>
      (F.continuous.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const))).add
        continuous_const
    let compList (l : List (ℤ × ℤ)) (t : I) (w : ℂ) : ℂ :=
      l.foldr (fun q acc => step q t acc) w
    have hcompList_cont : ∀ l : List (ℤ × ℤ), Continuous (fun p : I × ℂ => compList l p.1 p.2) := by
      intro l
      induction l with
      | nil => exact continuous_snd
      | cons q qs ih =>
        exact (hstep_cont q).comp (continuous_fst.prodMk ih)
    have hcompList_eq : ∀ (l : List (ℤ × ℤ)) (t : I) (w : ℂ),
        (∀ q ∈ l, w - latticeVec q.1 q.2 ∉ U) → compList l t w = w := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons q qs ih =>
        intro t w hnot
        have hqs : compList qs t w = w :=
          ih t w (fun q' hq' => hnot q' (List.mem_cons_of_mem q hq'))
        change step q t (compList qs t w) = w
        rw [hqs]
        dsimp only [step]
        rw [hfix t (w - latticeVec q.1 q.2) (hnot q List.mem_cons_self)]
        ring
    have hcompList_hit : ∀ (l : List (ℤ × ℤ)) (t : I) (w : ℂ) (q₀ : ℤ × ℤ),
        l.Nodup → q₀ ∈ l → w - latticeVec q₀.1 q₀.2 ∈ U →
        compList l t w = F (t, w - latticeVec q₀.1 q₀.2) + latticeVec q₀.1 q₀.2 := by
      intro l
      induction l with
      | nil => intro _ _ _ _ hmem; cases hmem
      | cons q qs ih =>
        intro t w q₀ hnd hmem hU
        rw [List.nodup_cons] at hnd
        rcases List.mem_cons.mp hmem with rfl | htail
        · have hnot_qs : ∀ q' ∈ qs, w - latticeVec q'.1 q'.2 ∉ U := by
            intro q' hq' hU'
            have heq : q₀ = q' := by
              have h := huniq hU hU'
              exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
            exact hnd.1 (heq ▸ hq')
          change step q₀ t (compList qs t w) = _
          rw [hcompList_eq qs t w hnot_qs]
        · have hqs := ih t w q₀ hnd.2 htail hU
          change step q t (compList qs t w) = _
          rw [hqs]
          have hstill : (F (t, w - latticeVec q₀.1 q₀.2) + latticeVec q₀.1 q₀.2) -
              latticeVec q₀.1 q₀.2 ∈ U := by
            simpa using hmaps t (w - latticeVec q₀.1 q₀.2) hU
          have hnot_q : (F (t, w - latticeVec q₀.1 q₀.2) + latticeVec q₀.1 q₀.2) -
              latticeVec q.1 q.2 ∉ U := by
            intro hUq
            have heq : q₀ = q := by
              have h := huniq hstill hUq
              exact Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
            exact hnd.1 (heq ▸ htail)
          dsimp only [step]
          rw [hfix t _ hnot_q]
          ring
    let l : List (ℤ × ℤ) := box.toList
    have hnd : l.Nodup := Finset.nodup_toList box
    have hagree : ∀ p ∈ (univ : Set I) ×ˢ ball z₀ 1, gFun p = compList l p.1 p.2 := by
      rintro ⟨t, z⟩ ⟨-, hz⟩
      by_cases hex : ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U
      · rcases hex with ⟨⟨m, n⟩, hmem⟩
        have hbox : (m, n) ∈ l := Finset.mem_toList.mpr (hbox_cover z hz m n hmem)
        rw [hgFun_mem t m n z hmem, hcompList_hit l t z (m, n) hnd hbox hmem]
      · have hnot : ∀ m n : ℤ, z - latticeVec m n ∉ U := fun m n hm => hex ⟨(m, n), hm⟩
        rw [hgFun_notMem t z hnot, hcompList_eq l t z (fun q _ => hnot q.1 q.2)]
    have hnhds : (univ : Set I) ×ˢ ball z₀ 1 ∈ 𝓝 (t₀, z₀) :=
      (isOpen_univ.prod isOpen_ball).mem_nhds ⟨trivial, mem_ball_self zero_lt_one⟩
    exact ((hcompList_cont l).continuousAt).congr (Filter.eventuallyEq_of_mem hnhds fun p hp =>
      (hagree p hp).symm)
  let G : C(I × ℂ, ℂ) := ⟨gFun, hgFun_cont⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · intro t m n z
    by_cases hex : ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U
    · rcases hex with ⟨⟨a, b⟩, hab⟩
      have hshift : (z + latticeVec m n) - latticeVec (a + m) (b + n) = z - latticeVec a b := by
        simp only [latticeVec_apply]
        push_cast
        ring
      have hab' : (z + latticeVec m n) - latticeVec (a + m) (b + n) ∈ U := hshift ▸ hab
      change gFun (t, z + latticeVec m n) = gFun (t, z) + latticeVec m n
      rw [hgFun_mem t (a + m) (b + n) (z + latticeVec m n) hab', hgFun_mem t a b z hab, hshift]
      simp only [latticeVec_apply]
      push_cast
      ring
    · have hnot : ∀ a b : ℤ, z - latticeVec a b ∉ U := fun a b h => hex ⟨(a, b), h⟩
      have hnot' : ∀ a b : ℤ, (z + latticeVec m n) - latticeVec a b ∉ U := by
        intro a b h
        have hshift : (z + latticeVec m n) - latticeVec a b = z - latticeVec (a - m) (b - n) := by
          simp only [latticeVec_apply]
          push_cast
          ring
        exact hnot (a - m) (b - n) (hshift ▸ h)
      change gFun (t, z + latticeVec m n) = gFun (t, z) + latticeVec m n
      rw [hgFun_notMem t (z + latticeVec m n) hnot', hgFun_notMem t z hnot]
  · intro t z hz
    have hz0 : z - latticeVec 0 0 ∈ U := by
      simpa [latticeVec_apply] using hz
    change gFun (t, z) = F (t, z)
    rw [hgFun_mem t 0 0 z hz0]
    simp [latticeVec_apply]
  · exact hgFun_notMem

/-- Extend any ambient isotopy `Φ` of `ℂ` supported in a bounded set `U` whose nontrivial
`ℤ²`-translates are pairwise disjoint to a `ℤ²`-equivariant ambient isotopy `Ψ` of `ℂ` agreeing
with `Φ` on `U` and fixing the complement of all `ℤ²`-translates of `U` pointwise. -/
theorem exists_z2Equiv_ambientIsotopy_of_disjoint_translates {U : Set ℂ}
    (hU_bdd : Bornology.IsBounded U)
    (hdisj : ∀ m n : ℤ, (m, n) ≠ (0, 0) →
      Disjoint U ((fun z : ℂ => z + latticeVec m n) '' U))
    (Φ : TauCeti.AmbientIsotopy ℂ)
    (hfix : ∀ (t : I) (z : ℂ), z ∉ U → Φ.toContinuousMap (t, z) = z) :
    ∃ Ψ : TauCeti.AmbientIsotopy ℂ,
      IsZ2EquivIsotopy Ψ ∧
      (∀ (t : I) (z : ℂ), z ∈ U → Ψ.toContinuousMap (t, z) = Φ.toContinuousMap (t, z)) ∧
      (∀ (t : I) (z : ℂ), (∀ m n : ℤ, z - latticeVec m n ∉ U) →
        Ψ.toContinuousMap (t, z) = z) := by
  have hmaps : ∀ (t : I) (z : ℂ), z ∈ U → Φ.toContinuousMap (t, z) ∈ U := by
    intro t z hz
    by_contra hnot
    have h1 := hfix t (Φ.toContinuousMap (t, z)) hnot
    have hinj := (Φ.homeomorph t).injective
    have heq : Φ.toContinuousMap (t, z) = z := hinj (by
      simp only [TauCeti.AmbientIsotopy.homeomorph_apply]
      exact h1)
    exact hnot (heq.symm ▸ hz)
  have hfix_symm : ∀ (t : I) (z : ℂ), z ∉ U → Φ.symm.toContinuousMap (t, z) = z := by
    intro t z hz
    have h1 := hfix t z hz
    have h2 : Φ.symm.toContinuousMap (t, Φ.toContinuousMap (t, z)) = z :=
      Φ.symm_apply_apply_slice t z
    rwa [h1] at h2
  have hmaps_symm : ∀ (t : I) (z : ℂ), z ∈ U → Φ.symm.toContinuousMap (t, z) ∈ U := by
    intro t z hz
    by_contra hnot
    have h1 := hfix_symm t (Φ.symm.toContinuousMap (t, z)) hnot
    have hinj := (Φ.symm.homeomorph t).injective
    have heq : Φ.symm.toContinuousMap (t, z) = z := hinj (by
      simp only [TauCeti.AmbientIsotopy.homeomorph_apply]
      exact h1)
    exact hnot (heq.symm ▸ hz)
  obtain ⟨G, hG_eq, hG_U, hG_out⟩ :=
    periodicMap_of_disjoint_translates hU_bdd hdisj hfix hmaps
  obtain ⟨Gs, hGs_eq, hGs_U, hGs_out⟩ :=
    periodicMap_of_disjoint_translates hU_bdd hdisj hfix_symm hmaps_symm
  have hG_shift : ∀ (t : I) (m n : ℤ) (z : ℂ), z - latticeVec m n ∈ U →
      G (t, z) = Φ.toContinuousMap (t, z - latticeVec m n) + latticeVec m n := by
    intro t m n z hz
    have hsub : z = (z - latticeVec m n) + latticeVec m n := by ring
    conv_lhs => rw [hsub]
    rw [hG_eq t m n (z - latticeVec m n), hG_U t (z - latticeVec m n) hz]
  have hGs_shift : ∀ (t : I) (m n : ℤ) (z : ℂ), z - latticeVec m n ∈ U →
      Gs (t, z) = Φ.symm.toContinuousMap (t, z - latticeVec m n) + latticeVec m n := by
    intro t m n z hz
    have hsub : z = (z - latticeVec m n) + latticeVec m n := by ring
    conv_lhs => rw [hsub]
    rw [hGs_eq t m n (z - latticeVec m n), hGs_U t (z - latticeVec m n) hz]
  let totalH : I × ℂ ≃ₜ I × ℂ :=
    { toFun := fun p => (p.1, G p)
      invFun := fun p => (p.1, Gs p)
      left_inv := fun ⟨t, z⟩ => by
        ext1
        · rfl
        · dsimp only
          by_cases hex : ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U
          · rcases hex with ⟨⟨m, n⟩, hm⟩
            rw [hG_shift t m n z hm]
            have hm' : (Φ.toContinuousMap (t, z - latticeVec m n) + latticeVec m n) -
                latticeVec m n ∈ U := by
              simpa using hmaps t (z - latticeVec m n) hm
            rw [hGs_shift t m n _ hm']
            have hsub : (Φ.toContinuousMap (t, z - latticeVec m n) + latticeVec m n) -
                latticeVec m n = Φ.toContinuousMap (t, z - latticeVec m n) := by ring
            rw [hsub, Φ.symm_apply_apply_slice t (z - latticeVec m n)]
            ring
          · have hnot : ∀ m n : ℤ, z - latticeVec m n ∉ U := fun m n h => hex ⟨(m, n), h⟩
            rw [hG_out t z hnot, hGs_out t z hnot]
      right_inv := fun ⟨t, z⟩ => by
        ext1
        · rfl
        · dsimp only
          by_cases hex : ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U
          · rcases hex with ⟨⟨m, n⟩, hm⟩
            rw [hGs_shift t m n z hm]
            have hm' : (Φ.symm.toContinuousMap (t, z - latticeVec m n) + latticeVec m n) -
                latticeVec m n ∈ U := by
              simpa using hmaps_symm t (z - latticeVec m n) hm
            rw [hG_shift t m n _ hm']
            have hsub : (Φ.symm.toContinuousMap (t, z - latticeVec m n) + latticeVec m n) -
                latticeVec m n = Φ.symm.toContinuousMap (t, z - latticeVec m n) := by ring
            rw [hsub, Φ.apply_symm_apply_slice t (z - latticeVec m n)]
            ring
          · have hnot : ∀ m n : ℤ, z - latticeVec m n ∉ U := fun m n h => hex ⟨(m, n), h⟩
            rw [hGs_out t z hnot, hG_out t z hnot]
      continuous_toFun := continuous_fst.prodMk G.continuous
      continuous_invFun := continuous_fst.prodMk Gs.continuous }
  let Ψ : TauCeti.AmbientIsotopy ℂ :=
    { toContinuousMap := G
      isHomeomorph_total' := totalH.isHomeomorph
      map_zero_left' := fun z => by
        change G (0, z) = z
        by_cases hex : ∃ q : ℤ × ℤ, z - latticeVec q.1 q.2 ∈ U
        · rcases hex with ⟨⟨m, n⟩, hm⟩
          rw [hG_shift 0 m n z hm, Φ.map_zero_left]
          ring
        · exact hG_out 0 z (fun m n h => hex ⟨(m, n), h⟩) }
  exact ⟨Ψ, hG_eq, hG_U, hG_out⟩

/-- Extend a boundary-fixing ambient isotopy `Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J)`
of a Jordan disk `TauCeti.filledHull J` disjoint from all nonzero `ℤ²`-translates to an ambient
isotopy `Φ : TauCeti.AmbientIsotopy (Circle × Circle)` together with its `ℤ²`-equivariant lift
`Ψ : TauCeti.AmbientIsotopy ℂ`. -/
theorem exists_extend_filledHull_to_torus {J : Set ℂ} (hJ : TauCeti.IsJordanCurve J)
    (hJ_disj : ∀ (m n : ℤ), (m ≠ 0 ∨ n ≠ 0) → Disjoint (TauCeti.filledHull J)
      ((fun z ↦ z + (m : ℂ) + (n : ℂ) * Complex.I) '' TauCeti.filledHull J))
    (Φ_J : TauCeti.AmbientIsotopy (TauCeti.filledHull J))
    (hΦfix : ∀ s : I, ∀ u : TauCeti.filledHull J,
      (u : ℂ) ∈ J → Φ_J.toContinuousMap (s, u) = u) :
    ∃ (Φ : TauCeti.AmbientIsotopy (Circle × Circle)) (Ψ : TauCeti.AmbientIsotopy ℂ),
      (∀ t z, torusCover (Ψ.toContinuousMap (t, z)) = Φ.toContinuousMap (t, torusCover z)) ∧
      (∀ (t : I) (u : TauCeti.filledHull J) (m n : ℤ),
        Ψ.toContinuousMap (t, (u : ℂ) + (m : ℂ) + (n : ℂ) * Complex.I) =
          (Φ_J.toContinuousMap (t, u) : ℂ) + (m : ℂ) + (n : ℂ) * Complex.I) ∧
      (∀ (t : I) (z : ℂ),
        (∀ m n : ℤ, z - (m : ℂ) - (n : ℂ) * Complex.I ∉ TauCeti.filledHull J) →
        Ψ.toContinuousMap (t, z) = z) := by
  have hCptD : CompactSpace (TauCeti.filledHull J) := isCompact_iff_compactSpace.mp <|
    Metric.isCompact_iff_isClosed_bounded.mpr
      ⟨hJ.isClosed.isClosed_filledHull, TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded⟩
  let ι : TauCeti.filledHull J → Circle × Circle := fun u ↦ torusCover u.val
  have hιc : Continuous ι := continuous_torusCover.comp continuous_subtypeVal
  have hιi : Injective ι := fun u v huv ↦ by
    obtain ⟨m, n, hmn⟩ := torusCover_eq_iff.mp huv
    rw [latticeVec_apply] at hmn
    by_cases h0 : m = 0 ∧ n = 0
    · obtain ⟨rfl, rfl⟩ := h0; exact Subtype.ext (by simpa using hmn)
    · exfalso
      exact Set.disjoint_left.mp (hJ_disj m n (not_and_or.mp h0)) u.property
        ⟨v.val, v.property, by linear_combination -hmn⟩
  let B : Set (TauCeti.filledHull J) := {u | (u : ℂ) ∈ J}
  have hopen : IsOpen (ι '' Bᶜ) := by
    have himg : ι '' Bᶜ = torusCover '' (TauCeti.filledHull J \ J) := by
      ext p; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u.val, ⟨u.property, hu⟩, rfl⟩
      · rintro ⟨z, ⟨hzD, hzJ⟩, rfl⟩; exact ⟨⟨z, hzD⟩, hzJ, rfl⟩
    rw [himg]; exact isOpenMap_torusCover _ hJ.isClosed.isOpen_filledHull_sdiff
  obtain ⟨Φ, hΦin, hΦout⟩ :=
    @TauCeti.exists_extendAmbientIsotopy_of_open_interior (TauCeti.filledHull J)
      (Circle × Circle) _ hCptD _ _ B ι hιc hιi hopen Φ_J hΦfix
  obtain ⟨Ψ, hΨshift, hΨcov⟩ := exists_torus_lift_ambientIsotopy Φ
  refine ⟨Φ, Ψ, hΨcov, fun t u m n ↦ ?_, fun t z hz ↦ ?_⟩
  · have h0 : Ψ.toContinuousMap (t, u.val) = (Φ_J.toContinuousMap (t, u) : ℂ) :=
      congrFun (isCoveringMap_torusCover.eq_of_comp_eq
        (Ψ.continuous.comp (continuous_id.prodMk continuous_const))
        (continuous_subtypeVal.comp (Φ_J.continuous.comp (continuous_id.prodMk continuous_const)))
        (funext fun s ↦ by
          change torusCover (Ψ.toContinuousMap (s, u.val)) = ι (Φ_J.toContinuousMap (s, u))
          rw [hΨcov]; exact hΦin s u)
        0 (by
          change Ψ.toContinuousMap (0, u.val) = (Φ_J.toContinuousMap (0, u) : ℂ)
          rw [Ψ.map_zero_left, Φ_J.map_zero_left])) t
    have hs := hΨshift t m n u.val
    rw [latticeVec_apply] at hs
    rw [add_assoc, hs, h0, add_assoc]
  · have hnot : torusCover z ∉ range ι := by
      rintro ⟨u, hu⟩
      obtain ⟨m, n, hmn⟩ := torusCover_eq_iff.mp hu.symm
      rw [latticeVec_apply] at hmn
      exact hz m n (by
        have : z - (m : ℂ) - (n : ℂ) * Complex.I = u.val := by linear_combination hmn
        rw [this]; exact u.property)
    exact congrFun (isCoveringMap_torusCover.eq_of_comp_eq
      (Ψ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
      (funext fun s ↦ by
        change torusCover (Ψ.toContinuousMap (s, z)) = torusCover z
        rw [hΨcov]; exact hΦout s hnot)
      0 (Ψ.map_zero_left z)) t

/-! ### 5. Rotated Vertical Torus Curves and Local Left-Stub Geometry -/

/-- A simple `(-I)`-quasi-periodic curve `γ : ℝ → ℂ` (`γ (t + 1) = γ t - Complex.I`) disjoint from
all nonzero horizontal integer shifts `γ + m` (`m ≠ 0`), having finitely many transverse crossings
per period `[0, 1)` against the integer-shifted vertical lines `ℤ + x₀`. -/
structure IsVertTorusCurve (x₀ : ℝ) (γ : ℝ → ℂ) : Prop where
  continuous : Continuous γ
  injective : Injective γ
  quasi_periodic : ∀ t : ℝ, γ (t + 1) = γ t - Complex.I
  disjoint_shift : ∀ (m : ℤ), m ≠ 0 → ∀ s t : ℝ, γ s + (m : ℂ) ≠ γ t
  finite_crossings : ({t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀}).Finite
  local_segment : ∀ t : ℝ, (∃ k : ℤ, (γ t).re = (k : ℝ) + x₀) →
    ∃ (r : ℝ), 0 < r ∧ ∃ (u v : ℂ), u.re < (γ t).re ∧ (γ t).re < v.re ∧
      ball (γ t) r ∩ range γ = ball (γ t) r ∩ segment ℝ u v

/-- Set of vertical crossing parameters in the fundamental period `[0, 1)`. -/
def vertTorusCrossings (x₀ : ℝ) (γ : ℝ → ℂ) : Set ℝ :=
  {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀}

private lemma vertTorusCrossings_def_aux (x₀ : ℝ) (γ : ℝ → ℂ) :
    vertTorusCrossings x₀ γ = {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀} := rfl

/-- Membership characterization for `vertTorusCrossings`. -/
theorem vertTorusCrossings_def (x₀ : ℝ) (γ : ℝ → ℂ) :
    vertTorusCrossings x₀ γ = {t ∈ Ico (0 : ℝ) 1 | ∃ k : ℤ, (γ t).re = (k : ℝ) + x₀} :=
  vertTorusCrossings_def_aux x₀ γ

/-- Integer-period quasi-periodicity of an `IsVertTorusCurve`: `γ (t + n) = γ t - n * i`. -/
theorem IsVertTorusCurve.add_int {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    (t : ℝ) (n : ℤ) : γ (t + (n : ℝ)) = γ t - (n : ℂ) * Complex.I := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show t + (((k : ℤ) + 1 : ℤ) : ℝ) = (t + ((k : ℤ) : ℝ)) + 1 by push_cast; ring,
      hγ.quasi_periodic, ih]; push_cast; ring
  | pred k ih =>
    have h1 := hγ.quasi_periodic (t + ((-(k : ℤ) - 1 : ℤ) : ℝ))
    rw [show t + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = t + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring] at h1
    rw [ih] at h1; push_cast at h1 ⊢; linear_combination -h1

/-- Real part of an `IsVertTorusCurve` is `1`-periodic. -/
theorem IsVertTorusCurve.re_periodic {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    (t : ℝ) (n : ℤ) : (γ (t + (n : ℝ))).re = (γ t).re := by
  rw [hγ.add_int]; simp

/-- Imaginary part of an `IsVertTorusCurve` shifts by `-n` when the parameter increases by `n`. -/
theorem IsVertTorusCurve.im_add_int {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    (t : ℝ) (n : ℤ) : (γ (t + (n : ℝ))).im = (γ t).im - (n : ℝ) := by
  rw [hγ.add_int]; simp

/-- Core left-endpoint stub helper for any continuous injective curve `γ : ℝ → ℂ` whose imaginary
part shifts by `±n` on integer parameter increments. -/
private lemma exists_left_stub_core {γ : ℝ → ℂ} (hγc : Continuous γ) (hγi : Injective γ)
    (him_shift : ∀ (t : ℝ) (n : ℤ), |(γ (t + (n : ℝ))).im - (γ t).im| = |(n : ℝ)|)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) (hba_re : (γ b₀).re = (γ a₀).re)
    (hright : ∀ t ∈ Ioo a₀ b₀, (γ a₀).re < (γ t).re)
    {r_s : ℝ} (hr_sp : 0 < r_s) {u_s v_s : ℂ} (hu_s : u_s.re < (γ a₀).re)
    (hv_s : (γ a₀).re < v_s.re)
    (hloc_s : ball (γ a₀) r_s ∩ range γ = ball (γ a₀) r_s ∩ segment ℝ u_s v_s) :
    ∃ ε_s > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε_s,
      ∃ (t_ε : ℝ) (r_ε : ℝ), 0 < r_ε ∧
        (γ t_ε).re = (γ a₀).re - ε ∧
        dist (γ t_ε) (γ a₀) < r_s / 2 ∧
        t_ε < a₀ ∧ a₀ - t_ε < 1 / 4 ∧
        (∀ s ∈ Ico t_ε a₀, γ s ∈ ball (γ a₀) (r_s / 2) ∧
          (γ a₀).re - ε ≤ (γ s).re ∧ (γ s).re < (γ a₀).re) ∧
        (∀ c : ℝ, b₀ ≤ c → ball (γ t_ε) r_ε ∩ (γ '' Icc t_ε c) =
          ball (γ t_ε) r_ε ∩ segment ℝ (γ t_ε) (γ a₀)) := by
  let p_s : ℂ := γ a₀
  have hps_seg : p_s ∈ segment ℝ u_s v_s :=
    ((Set.ext_iff.mp hloc_s p_s).mp ⟨mem_ball_self hr_sp, mem_range_self a₀⟩).2
  have hun : 0 < ‖p_s - u_s‖ := norm_pos_iff.mpr fun h ↦
    (sub_pos.mpr hu_s).ne' (by simpa using congrArg Complex.re h)
  obtain ⟨δ_c₀, hδ_c₀p, hδ_c₀⟩ := Metric.continuousAt_iff.mp (hγc.continuousAt (x := a₀))
    (r_s / 2) (half_pos hr_sp)
  let δ_c : ℝ := min δ_c₀ (1 / 4)
  have hδ_cp : 0 < δ_c := lt_min hδ_c₀p (by norm_num)
  have hδ_c : ∀ s : ℝ, dist s a₀ < δ_c → dist (γ s) p_s < r_s / 2 := fun s hs ↦
    hδ_c₀ (lt_of_lt_of_le hs (min_le_left _ _))
  obtain ⟨M0, hM0⟩ := isBounded_iff_forall_norm_le.mp
    (isCompact_Icc.image hγc : IsCompact (γ '' Icc (a₀ - 1) (a₀ + 1))).isBounded
  let N_im : ℕ := Nat.ceil (2 * M0 + 2)
  have him_far (s : ℝ) (hs : (N_im : ℝ) + 1 < |s - a₀|) : 1 < dist (γ s) p_s := by
    let n : ℤ := ⌊s - a₀⌋
    have hs_in : s - (n : ℝ) ∈ Icc (a₀ - 1) (a₀ + 1) := by
      have := Int.floor_le (s - a₀); have := Int.lt_floor_add_one (s - a₀)
      exact ⟨by linarith, by linarith⟩
    have hn_im : |(γ s).im - (γ (s - (n : ℝ))).im| = |(n : ℝ)| := by
      have := him_shift (s - (n : ℝ)) n; rwa [sub_add_cancel] at this
    have h1 : |(γ (s - (n : ℝ))).im| ≤ M0 :=
      (Complex.abs_im_le_norm _).trans (hM0 _ ⟨s - (n : ℝ), hs_in, rfl⟩)
    have h2 : |p_s.im| ≤ M0 :=
      (Complex.abs_im_le_norm _).trans (hM0 _ ⟨a₀, ⟨by linarith, by linarith⟩, rfl⟩)
    have hn_ge : 2 * M0 + 2 ≤ |(n : ℝ)| := by
      have hN : 2 * M0 + 2 ≤ (N_im : ℝ) := Nat.le_ceil _
      have hfl := Int.floor_le (s - a₀); have hfl2 := Int.lt_floor_add_one (s - a₀)
      rcases le_or_gt 0 (s - a₀) with h0 | h0
      · rw [abs_of_nonneg h0] at hs
        rw [abs_of_nonneg (show (0 : ℝ) ≤ n by exact_mod_cast Int.floor_nonneg.mpr h0)]; linarith
      · rw [abs_of_neg h0] at hs
        have hn_neg : (n : ℝ) ≤ 0 := by exact_mod_cast Int.floor_nonpos h0.le
        rw [abs_of_nonpos hn_neg]; linarith
    have hdist_im : |(γ s).im - p_s.im| ≤ dist (γ s) p_s := by
      simpa [Complex.dist_eq] using Complex.abs_im_le_norm (γ s - p_s)
    have htri : |(γ s).im - (γ (s - (n : ℝ))).im| ≤
        |(γ s).im - p_s.im| + |p_s.im| + |(γ (s - (n : ℝ))).im| := by
      have h3 := abs_add_le ((γ s).im - p_s.im) (p_s.im - (γ (s - (n : ℝ))).im)
      have h4 := abs_sub p_s.im (γ (s - (n : ℝ))).im
      rw [show (γ s).im - p_s.im + (p_s.im - (γ (s - (n : ℝ))).im) =
        (γ s).im - (γ (s - (n : ℝ))).im by ring] at h3
      linarith
    linarith
  let K_far : Set ℂ := γ '' (Icc (a₀ - ((N_im : ℝ) + 1)) (a₀ - δ_c / 2) ∪
    Icc (a₀ + δ_c / 2) (a₀ + ((N_im : ℝ) + 1)))
  have hps_not_far : p_s ∉ K_far := by
    rintro ⟨s, hL | hR, hEq⟩
    · have := hγi hEq; subst this; linarith [hL.2]
    · have := hγi hEq; subst this; linarith [hR.1]
  obtain ⟨r_far0, hr_far0p, hr_far0⟩ := Metric.isOpen_iff.mp
    ((isCompact_Icc.union isCompact_Icc).image hγc).isClosed.isOpen_compl p_s hps_not_far
  let r_far : ℝ := min r_far0 1
  have hr_farp : 0 < r_far := lt_min hr_far0p zero_lt_one
  have hr_far : ∀ s : ℝ, γ s ∈ ball p_s r_far → dist s a₀ < δ_c / 2 := fun s hs ↦ by
    by_contra hge; push Not at hge
    have hlt1 : dist (γ s) p_s < 1 := lt_of_lt_of_le (mem_ball.mp hs) (min_le_right _ _)
    have hleN : |s - a₀| ≤ (N_im : ℝ) + 1 := le_of_not_gt fun hgt ↦ by linarith [him_far s hgt]
    have hs_in : s ∈ Icc (a₀ - ((N_im : ℝ) + 1)) (a₀ - δ_c / 2) ∪
        Icc (a₀ + δ_c / 2) (a₀ + ((N_im : ℝ) + 1)) := by
      rw [Real.dist_eq] at hge
      rcases le_or_gt a₀ s with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hge hleN; exact Or.inr ⟨by linarith, by linarith⟩
      · rw [abs_of_neg (sub_neg.mpr h)] at hge hleN; exact Or.inl ⟨by linarith, by linarith⟩
    exact hr_far0 (ball_subset_ball (min_le_left _ _) hs) ⟨s, hs_in, rfl⟩
  let r_lim : ℝ := min (r_s / 4) (r_far / 2)
  have hr_limp : 0 < r_lim := lt_min (by linarith) (half_pos hr_farp)
  let ε_s : ℝ := min ((p_s.re - u_s.re) / 2) (r_lim * (p_s.re - u_s.re) / (2 * ‖p_s - u_s‖))
  have hε_sp : 0 < ε_s := lt_min (half_pos (sub_pos.mpr hu_s))
    (div_pos (mul_pos hr_limp (sub_pos.mpr hu_s)) (mul_pos two_pos hun))
  refine ⟨ε_s, hε_sp, fun ε hε ↦ ?_⟩
  let lam : ℝ := ε / (p_s.re - u_s.re)
  have hlam_pos : 0 < lam := div_pos hε.1 (sub_pos.mpr hu_s)
  have hlam_lt1 : lam < 1 :=
    (div_lt_one (sub_pos.mpr hu_s)).mpr (by linarith [lt_of_lt_of_le hε.2 (min_le_left _ _)])
  let q_ε : ℂ := (1 - lam) • p_s + lam • u_s
  have hq_seg : q_ε ∈ segment ℝ u_s v_s :=
    (convex_segment u_s v_s) hps_seg (left_mem_segment ℝ u_s v_s) (by linarith) hlam_pos.le
      (by ring)
  have hq_dist : dist q_ε p_s < r_lim := by
    rw [Complex.dist_eq, show q_ε - p_s = lam • (u_s - p_s) by
      simp only [q_ε, Complex.real_smul]; apply Complex.ext <;> simp <;> ring,
      norm_smul, Real.norm_of_nonneg hlam_pos.le, norm_sub_rev]
    have hε_bd : ε < r_lim * (p_s.re - u_s.re) / (2 * ‖p_s - u_s‖) :=
      lt_of_lt_of_le hε.2 (min_le_right _ _)
    have hmul : lam * ‖p_s - u_s‖ < r_lim / 2 := by
      dsimp only [lam]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (sub_pos.mpr hu_s)]
      linarith [(lt_div_iff₀ (mul_pos two_pos hun)).mp hε_bd]
    linarith
  have hq_re : q_ε.re = p_s.re - ε := by
    have : q_ε.re = (1 - lam) * p_s.re + lam * u_s.re := by
      simp only [q_ε, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    rw [this]; dsimp only [lam]
    have hne : p_s.re - u_s.re ≠ 0 := (sub_pos.mpr hu_s).ne'
    field_simp [hne]; ring
  obtain ⟨t_ε, ht_ε⟩ := ((Set.ext_iff.mp hloc_s q_ε).mpr
    ⟨mem_ball.mpr (lt_of_lt_of_le hq_dist ((min_le_left _ _).trans (by linarith))), hq_seg⟩).2
  have ht_ε_dist : dist (γ t_ε) p_s < r_s / 2 := by
    rw [ht_ε]; exact lt_of_lt_of_le hq_dist ((min_le_left _ _).trans (by linarith))
  have ht_ε_near : dist t_ε a₀ < δ_c / 2 := hr_far t_ε <| by
    rw [ht_ε]; exact mem_ball.mpr (lt_of_lt_of_le hq_dist ((min_le_right _ _).trans (by linarith)))
  have hseg_re_inj {s₁ s₂ : ℝ} (h1 : γ s₁ ∈ ball p_s r_s) (h2 : γ s₂ ∈ ball p_s r_s)
      (hreq : (γ s₁).re = (γ s₂).re) : s₁ = s₂ := by
    have hS1 := ((Set.ext_iff.mp hloc_s (γ s₁)).mp ⟨h1, mem_range_self s₁⟩).2
    have hS2 := ((Set.ext_iff.mp hloc_s (γ s₂)).mp ⟨h2, mem_range_self s₂⟩).2
    rw [segment_eq_image] at hS1 hS2; rcases hS1 with ⟨c1, -, hc1⟩; rcases hS2 with ⟨c2, -, hc2⟩
    have hceq : c1 = c2 := by
      have e1 := congrArg Complex.re hc1; have e2 := congrArg Complex.re hc2
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at e1 e2; nlinarith
    exact hγi (hc1.symm.trans (hceq ▸ hc2))
  have ht_lt : t_ε < a₀ := by
    by_contra hge; push Not at hge
    have hne : t_ε ≠ a₀ := fun h ↦ by linarith [h ▸ ht_ε ▸ hq_re, hε.1]
    have hgt : a₀ < t_ε := lt_of_le_of_ne hge hne.symm
    rcases lt_or_ge t_ε b₀ with hltb | hgeb
    · linarith [hright t_ε ⟨hgt, hltb⟩, ht_ε ▸ hq_re, hε.1]
    · have hdist_b : dist b₀ a₀ < δ_c / 2 := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab.le)]
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgt.le)] at ht_ε_near; linarith
      exact hab.ne (hseg_re_inj (mem_ball_self hr_sp)
        (ball_subset_ball (by linarith) (mem_ball.mpr (hδ_c b₀ (by linarith)))) hba_re.symm)
  have hB : ∀ s ∈ Icc t_ε a₀, γ s ∈ ball p_s (r_s / 2) := fun s hs ↦ mem_ball.mpr <| hδ_c s <| by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_lt.le)] at ht_ε_near; linarith [hs.1]
  have hMon : ∀ s ∈ Icc t_ε a₀, (γ t_ε).re ≤ (γ s).re ∧ (γ s).re ≤ (γ a₀).re := fun s hs ↦ by
    have hre_lt : (γ t_ε).re < (γ a₀).re := by rw [ht_ε, hq_re]; linarith [hε.1]
    constructor
    · by_contra hlt; push Not at hlt
      obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc hs.2
        (Complex.continuous_re.comp hγc).continuousOn ⟨hlt.le, hre_lt.le⟩
      have hw_eq := hseg_re_inj (ball_subset_ball (by linarith) (hB t_ε ⟨le_rfl, ht_lt.le⟩))
        (ball_subset_ball (by linarith) (hB w ⟨hs.1.trans hw.1, hw.2⟩)) hwre.symm
      have hne : s ≠ t_ε := fun h ↦ hlt.ne (by rw [h])
      have : s ≤ t_ε := hw_eq ▸ hw.1
      exact hne (le_antisymm this hs.1)
    · by_contra hgt; push Not at hgt
      obtain ⟨w, hw, hwre⟩ := intermediate_value_Icc hs.1
        (Complex.continuous_re.comp hγc).continuousOn ⟨hre_lt.le, hgt.le⟩
      have hw_eq := hseg_re_inj (ball_subset_ball (by linarith) (hB a₀ ⟨ht_lt.le, le_rfl⟩))
        (ball_subset_ball (by linarith) (hB w ⟨hw.1, hw.2.trans hs.2⟩)) hwre.symm
      have hne : s ≠ a₀ := fun h ↦ hgt.ne' (by rw [h])
      have : a₀ ≤ s := hw_eq ▸ hw.2
      exact hne (le_antisymm hs.2 this)
  have hSeg : ∀ s ∈ Icc t_ε a₀, γ s ∈ segment ℝ (γ t_ε) (γ a₀) := fun s hs ↦ by
    have hxS := ((Set.ext_iff.mp hloc_s (γ t_ε)).mp
      ⟨ball_subset_ball (by linarith) (hB t_ε ⟨le_rfl, ht_lt.le⟩), mem_range_self t_ε⟩).2
    have hyS := ((Set.ext_iff.mp hloc_s (γ a₀)).mp ⟨mem_ball_self hr_sp, mem_range_self a₀⟩).2
    have hsS := ((Set.ext_iff.mp hloc_s (γ s)).mp
      ⟨ball_subset_ball (by linarith) (hB s hs), mem_range_self s⟩).2
    rw [segment_eq_image] at hxS hyS hsS ⊢
    rcases hxS with ⟨cx, -, hcx⟩; rcases hyS with ⟨cy, -, hcy⟩; rcases hsS with ⟨cs, -, hcs⟩
    have hrx : (γ t_ε).re = (1 - cx) * u_s.re + cx * v_s.re := by
      rw [← hcx]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hry : (γ a₀).re = (1 - cy) * u_s.re + cy * v_s.re := by
      rw [← hcy]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hrs : (γ s).re = (1 - cs) * u_s.re + cs * v_s.re := by
      rw [← hcs]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    have hlt_c : cx < cy := by
      have : (γ t_ε).re < (γ a₀).re := by rw [ht_ε, hq_re]; linarith [hε.1]
      nlinarith
    have hmon' := hMon s hs; rw [hrx, hry, hrs] at hmon'
    refine ⟨(cs - cx) / (cy - cx), ⟨div_nonneg (by nlinarith) (by linarith),
      (div_le_one (by linarith)).mpr (by nlinarith)⟩, ?_⟩
    rw [← hcx, ← hcy, ← hcs]; simp only [Complex.real_smul]
    have hne : (cy : ℂ) - (cx : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hlt_c.ne'
    push_cast; field_simp [hne]; ring
  let r_ε : ℝ := min (r_s / 4) (min (dist q_ε p_s / 2) (r_far / 2))
  have hr_εp : 0 < r_ε := lt_min (by linarith) (lt_min (half_pos (dist_pos.mpr fun h ↦ by
    have := congrArg Complex.re h; rw [hq_re] at this; linarith [hε.1])) (half_pos hr_farp))
  have hgap_lt : a₀ - t_ε < 1 / 4 := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht_lt.le)] at ht_ε_near
    linarith [min_le_right δ_c₀ (1 / 4)]
  refine ⟨t_ε, r_ε, hr_εp, by rw [ht_ε, hq_re], ht_ε_dist, ht_lt, hgap_lt,
    fun s hs ↦ ⟨hB s ⟨hs.1, hs.2.le⟩, by simpa [ht_ε, hq_re] using (hMon s ⟨hs.1, hs.2.le⟩).1,
      lt_of_le_of_ne (hMon s ⟨hs.1, hs.2.le⟩).2 fun hEq ↦ hs.2.ne <|
        hseg_re_inj (ball_subset_ball (by linarith) (hB s ⟨hs.1, hs.2.le⟩))
          (mem_ball_self hr_sp) hEq⟩, fun c hc ↦ ?_⟩
  ext w; simp only [mem_inter_iff]; constructor
  · rintro ⟨hwB, ⟨s, hs, rfl⟩⟩
    have hw_ps : γ s ∈ ball p_s r_s := mem_ball.mpr <| (dist_triangle (γ s) (γ t_ε) p_s).trans_lt <|
      by linarith [lt_of_lt_of_le (mem_ball.mp hwB) (min_le_left _ _), ht_ε_dist]
    refine ⟨hwB, ?_⟩
    by_cases hsa : s ≤ a₀
    · exact hSeg s ⟨hs.1, hsa⟩
    · push Not at hsa
      have hdist_s : dist s a₀ < δ_c / 2 := hr_far s <| mem_ball.mpr <|
        (dist_triangle (γ s) (γ t_ε) p_s).trans_lt <| by
          have h1 : dist (γ s) (γ t_ε) < r_far / 2 :=
            lt_of_lt_of_le (mem_ball.mp hwB) ((min_le_right _ _).trans (min_le_right _ _))
          have h2 : dist (γ t_ε) p_s < r_far / 2 := by
            rw [ht_ε]; exact lt_of_lt_of_le hq_dist (min_le_right _ _)
          linarith
      have hs_lt_b : s < b₀ := by
        by_contra hgeb; push Not at hgeb
        have hdist_b : dist b₀ a₀ < δ_c / 2 := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hab.le)]
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hsa.le)] at hdist_s; linarith
        exact hab.ne (hseg_re_inj (mem_ball_self hr_sp)
          (ball_subset_ball (by linarith) (mem_ball.mpr (hδ_c b₀ (by linarith)))) hba_re.symm)
      exfalso
      have h1 : p_s.re < (γ s).re := hright s ⟨hsa, hs_lt_b⟩
      have h2 : dist (γ s) q_ε < dist q_ε p_s / 2 := by
        have hlt_r := mem_ball.mp hwB
        rw [ht_ε] at hlt_r
        exact lt_of_lt_of_le hlt_r ((min_le_right _ _).trans (min_le_left _ _))
      have hS_s := ((Set.ext_iff.mp hloc_s (γ s)).mp ⟨hw_ps, mem_range_self s⟩).2
      have h6 : dist (γ s) q_ε ≥ dist q_ε p_s := by
        rw [segment_eq_image] at hS_s hps_seg
        rcases hS_s with ⟨cs, -, hcs⟩; rcases hps_seg with ⟨cp, -, hcp⟩
        have hcs_re : (γ s).re = (1 - cs) * u_s.re + cs * v_s.re := by
          rw [← hcs]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hcp_re : p_s.re = (1 - cp) * u_s.re + cp * v_s.re := by
          rw [← hcp]; simp only [Complex.add_re, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        have hcq : q_ε = (1 - (1 - lam) * cp) • u_s + ((1 - lam) * cp) • v_s := by
          dsimp only [q_ε]; rw [← hcp]; simp only [Complex.real_smul]; push_cast; ring
        have hdist_sq : ∀ a b : ℝ,
            dist ((1 - a) • u_s + a • v_s) ((1 - b) • u_s + b • v_s) = |a - b| * ‖v_s - u_s‖ := by
          intro a b; rw [Complex.dist_eq, show ((1 - a) • u_s + a • v_s) -
            ((1 - b) • u_s + b • v_s) = (a - b) • (v_s - u_s) by
              simp only [Complex.real_smul]; push_cast; ring, norm_smul, Real.norm_eq_abs]
        rw [← hcs, hcq, hdist_sq, ← hcp, hdist_sq]
        have huv : 0 < v_s.re - u_s.re := by linarith only [hu_s, hv_s]
        have hcp_pos : 0 < cp := by
          have : cp * (v_s.re - u_s.re) = p_s.re - u_s.re := by linarith only [hcp_re]
          nlinarith only [this, hu_s, huv]
        have hcs_gt : cp < cs := by
          have : (cs - cp) * (v_s.re - u_s.re) = (γ s).re - p_s.re := by
            linarith only [hcs_re, hcp_re]
          nlinarith only [this, h1, huv]
        have hnn1 : 0 ≤ cs - (1 - lam) * cp := by nlinarith only [hlam_pos, hcp_pos, hcs_gt]
        have hnp2 : (1 - lam) * cp - cp ≤ 0 := by nlinarith only [hlam_pos, hcp_pos]
        rw [abs_of_nonneg hnn1, abs_of_nonpos hnp2]
        exact mul_le_mul_of_nonneg_right (by linarith only [hcs_gt]) (norm_nonneg _)
      have hdpos : 0 < dist q_ε p_s := dist_pos.mpr fun h ↦ by
        have := congrArg Complex.re h; linarith only [this, hq_re, hε.1]
      linarith only [h2, h6, hdpos]
  · rintro ⟨hwB, hwS⟩
    have hw_ps : w ∈ ball p_s r_s := mem_ball.mpr <| (dist_triangle w (γ t_ε) p_s).trans_lt <|
      by linarith [lt_of_lt_of_le (mem_ball.mp hwB) (min_le_left _ _), ht_ε_dist]
    obtain ⟨s, rfl⟩ := ((Set.ext_iff.mp hloc_s w).mpr
      ⟨hw_ps, (convex_segment u_s v_s).segment_subset (ht_ε ▸ hq_seg) hps_seg hwS⟩).2
    have hs_re : (γ t_ε).re ≤ (γ s).re ∧ (γ s).re ≤ p_s.re := by
      rw [segment_eq_image] at hwS; rcases hwS with ⟨u, hu, huEq⟩
      have := congrArg Complex.re huEq
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at this
      rw [ht_ε, hq_re] at this ⊢; dsimp only [p_s] at this ⊢
      exact ⟨by nlinarith only [this, hu.1, hu.2, hε.1], by nlinarith only [this, hu.1, hu.2, hε.1]⟩
    obtain ⟨s', hs', hs're⟩ := intermediate_value_Icc ht_lt.le
      (Complex.continuous_re.comp hγc).continuousOn hs_re
    have hs_eq := hseg_re_inj hw_ps (ball_subset_ball (by linarith) (hB s' hs')) hs're.symm
    exact ⟨hwB, s, ⟨hs_eq ▸ hs'.1, (hs_eq ▸ hs'.2).trans (hab.le.trans hc)⟩, rfl⟩

/-- Left-hand stub extraction at the left endpoint `a₀` of a right-sided excursion `(a₀, b₀)`. -/
theorem exists_vertTorus_left_stub_left {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) (hba_re : (γ b₀).re = (γ a₀).re)
    (hright : ∀ t ∈ Ioo a₀ b₀, (γ a₀).re < (γ t).re)
    {r_s : ℝ} (hr_sp : 0 < r_s) {u_s v_s : ℂ} (hu_s : u_s.re < (γ a₀).re)
    (hv_s : (γ a₀).re < v_s.re)
    (hloc_s : ball (γ a₀) r_s ∩ range γ = ball (γ a₀) r_s ∩ segment ℝ u_s v_s) :
    ∃ ε_s > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε_s,
      ∃ (t_ε : ℝ) (r_ε : ℝ), 0 < r_ε ∧
        (γ t_ε).re = (γ a₀).re - ε ∧
        dist (γ t_ε) (γ a₀) < r_s / 2 ∧
        t_ε < a₀ ∧ a₀ - t_ε < 1 / 4 ∧
        (∀ s ∈ Ico t_ε a₀, γ s ∈ ball (γ a₀) (r_s / 2) ∧
          (γ a₀).re - ε ≤ (γ s).re ∧ (γ s).re < (γ a₀).re) ∧
        (∀ c : ℝ, b₀ ≤ c → ball (γ t_ε) r_ε ∩ (γ '' Icc t_ε c) =
          ball (γ t_ε) r_ε ∩ segment ℝ (γ t_ε) (γ a₀)) :=
  exists_left_stub_core hγ.continuous hγ.injective
    (fun t n ↦ by rw [hγ.im_add_int]; simp [abs_neg]) hab hba_re hright hr_sp hu_s hv_s hloc_s

/-- Left-hand stub extraction at the right endpoint `b₀` of a right-sided excursion `(a₀, b₀)`,
obtained by parameter reversal from `exists_left_stub_core`. -/
theorem exists_vertTorus_left_stub_right {x₀ : ℝ} {γ : ℝ → ℂ} (hγ : IsVertTorusCurve x₀ γ)
    {a₀ b₀ : ℝ} (hab : a₀ < b₀) (hab_re : (γ a₀).re = (γ b₀).re)
    (hright : ∀ t ∈ Ioo a₀ b₀, (γ b₀).re < (γ t).re)
    {r_s : ℝ} (hr_sp : 0 < r_s) {u_s v_s : ℂ} (hu_s : u_s.re < (γ b₀).re)
    (hv_s : (γ b₀).re < v_s.re)
    (hloc_s : ball (γ b₀) r_s ∩ range γ = ball (γ b₀) r_s ∩ segment ℝ u_s v_s) :
    ∃ ε_s > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε_s,
      ∃ (t_ε : ℝ) (r_ε : ℝ), 0 < r_ε ∧
        (γ t_ε).re = (γ b₀).re - ε ∧
        dist (γ t_ε) (γ b₀) < r_s / 2 ∧
        b₀ < t_ε ∧ t_ε - b₀ < 1 / 4 ∧
        (∀ s ∈ Ioc b₀ t_ε, γ s ∈ ball (γ b₀) (r_s / 2) ∧
          (γ b₀).re - ε ≤ (γ s).re ∧ (γ s).re < (γ b₀).re) ∧
        (∀ c : ℝ, c ≤ a₀ → ball (γ t_ε) r_ε ∩ (γ '' Icc c t_ε) =
          ball (γ t_ε) r_ε ∩ segment ℝ (γ t_ε) (γ b₀)) := by
  let γ_rev : ℝ → ℂ := fun t ↦ γ (-t)
  have hrev_range : range γ_rev = range γ := by
    ext z; simp only [mem_range, γ_rev]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, ht⟩, fun ⟨t, ht⟩ ↦ ⟨-t, by simpa using ht⟩⟩
  have hrev_im : ∀ (t : ℝ) (n : ℤ), |(γ_rev (t + (n : ℝ))).im - (γ_rev t).im| = |(n : ℝ)| := by
    intro t n; dsimp only [γ_rev]
    rw [show -(t + (n : ℝ)) = (-t) + ((-n : ℤ) : ℝ) by push_cast; ring, hγ.im_add_int]; simp
  obtain ⟨ε_s, hε_sp, hcore⟩ :=
    exists_left_stub_core (γ := γ_rev) (hγ.continuous.comp continuous_neg)
      (hγ.injective.comp neg_injective) hrev_im (neg_lt_neg hab) (by simpa [γ_rev] using hab_re)
    (fun t ht ↦ by simpa [γ_rev] using hright (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    hr_sp (by simpa [γ_rev] using hu_s) (by simpa [γ_rev] using hv_s)
    (by simpa [γ_rev, hrev_range] using hloc_s)
  refine ⟨ε_s, hε_sp, fun ε hε ↦ ?_⟩
  obtain ⟨u_ε, r_ε, hr_εp, hu_re, hu_dist, hu_lt, hu_gap, hu_Ico, hu_loc⟩ := hcore ε hε
  refine ⟨-u_ε, r_ε, hr_εp, by simpa [γ_rev] using hu_re, by simpa [γ_rev] using hu_dist,
    by linarith, by linarith, fun s hs ↦ ?_, fun c hc ↦ ?_⟩
  · simpa [γ_rev] using hu_Ico (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  · have himg : γ_rev '' Icc u_ε (-c) = γ '' Icc c (-u_ε) := by
      ext z; simp only [mem_image, mem_Icc, γ_rev]
      exact ⟨fun ⟨t, ht, hEq⟩ ↦ ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, hEq⟩,
        fun ⟨t, ht, hEq⟩ ↦ ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa using hEq⟩⟩
    simpa [γ_rev, himg] using hu_loc (-c) (by linarith)

end PaperLib.LowComplexityTorus

end

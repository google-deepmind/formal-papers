module

public import PaperLib.LowDimTopology.ThreeManifold.MappingTorus
public import PaperLib.Topology.Surface.Basic
public import PaperLib.Topology.Surface.KleinBottle.DoubleCover

import TauCeti.AlgebraicTopology.FundamentalGroup.BasepointChange
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.FundamentalGroup.Product
import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.FundamentalGroup.Classification

/-!
# The Topological Klein Bottle, Orientation Double Cover, and Fundamental Group

This module develops the topological Klein bottle (`TauCeti.KleinBottle`) as the mapping torus of
complex inversion on `Circle`, establishes its two-sheeted torus orientation double cover and
topological surface structure, computes its non-abelian torsion-free fundamental group
`ℤ ⋊_{-1} ℤ`, proves homotopy and homeomorphism non-equivalence with `S¹ × S¹` and `ℝP²`, and
defines its horizontal reflection involution.

## Main declarations

* `TauCeti.circleInvHomeomorph`, `TauCeti.circleInvHomeomorph_def`,
  `TauCeti.circleInvHomeomorph_apply`, `TauCeti.KleinBottle`, `TauCeti.KleinBottle.basepoint`,
  `TauCeti.KleinBottle.basepoint_def`, `TauCeti.KleinBottle.torusDoubleCover`,
  `TauCeti.KleinBottle.isDoubleCover_torusDoubleCover`,
  `TauCeti.KleinBottle.instSecondCountableTopology`,
  `TauCeti.KleinBottle.instIsTopologicalSurface`: topological Klein bottle `M_ι`, its surface
  structure, and its two-sheeted torus cover `Circle × UnitAddCircle → KleinBottle`.
* `TauCeti.KleinBottle.fundamentalGroupMulEquiv`,
  `TauCeti.KleinBottle.exists_mul_ne_mul_fundamentalGroup`,
  `TauCeti.KleinBottle.instIsMulTorsionFreeFundamentalGroup`,
  `TauCeti.KleinBottle.eq_one_of_isOfFinOrder_fundamentalGroup`,
  `TauCeti.KleinBottle.isEmpty_homotopyEquiv_torus`,
  `TauCeti.KleinBottle.isEmpty_homeomorph_torus`,
  `TauCeti.KleinBottle.isEmpty_homotopyEquiv_realProjectiveSpaceTwo`,
  `TauCeti.KleinBottle.isEmpty_homeomorph_realProjectiveSpaceTwo`: semidirect-product presentation
  `π₁(K, x₀) ≃* FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))`, non-abelianness,
  torsion-freeness, and homotopy/homeomorphism non-equivalence with `S¹ × S¹` and `ℝP²`.
* `TauCeti.KleinBottle.horizontalReflect`, `TauCeti.KleinBottle.horizontalReflect_apply_mk`:
  involutive horizontal reflection on `KleinBottle`.

## References

* Ryan A. Robinett, Lorenzo Orecchia, Samantha J. Riesenfeld, *Manifold learning and
  optimization using tangent space proxies*, arXiv:2501.12678 (2025) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Function Set Topology
open scoped ContinuousMap PaperLib.MappingTorus

namespace TauCeti

/-- The inversion self-homeomorphism `z ↦ z⁻¹` on the complex unit circle `Circle`. -/
def circleInvHomeomorph : Circle ≃ₜ Circle :=
  Homeomorph.inv Circle

/-- Definitional unfolding of `circleInvHomeomorph`. -/
theorem circleInvHomeomorph_def : circleInvHomeomorph = Homeomorph.inv Circle := by
  ext z; rfl

/-- `circleInvHomeomorph` acts on `Circle` by inversion `z ↦ z⁻¹`. -/
@[simp, grind =] theorem circleInvHomeomorph_apply (z : Circle) : circleInvHomeomorph z = z⁻¹ := by
  rw [circleInvHomeomorph_def]; rfl

/-- `circleInvHomeomorph` equals its own inverse homeomorphism. -/
@[simp, grind =]
theorem circleInvHomeomorph_symm : circleInvHomeomorph.symm = circleInvHomeomorph := by
  ext z; exact congrArg Subtype.val (circleInvHomeomorph.symm_apply_eq.mpr <| by
    rw [circleInvHomeomorph_apply, circleInvHomeomorph_apply, inv_inv])

/-- `circleInvHomeomorph` is an involution on `Circle`. -/
theorem circleInvHomeomorph_involutive : Involutive circleInvHomeomorph := fun z ↦ by simp

/-- The *topological Klein bottle* `K := M_ι`, defined as the mapping torus of the inversion
homeomorphism `z ↦ z⁻¹` on `Circle`. -/
abbrev KleinBottle : Type :=
  MappingTorus circleInvHomeomorph

namespace KleinBottle

/-- The canonical basepoint `x₀ = [1, 0]_ι` of `KleinBottle`. -/
def basepoint : KleinBottle :=
  MappingTorus.incl circleInvHomeomorph 1

/-- Definitional unfolding of `KleinBottle.basepoint` as `[1, 0]_ι`. -/
theorem basepoint_def : basepoint = MappingTorus.mk circleInvHomeomorph 1 0 := by
  change MappingTorus.incl circleInvHomeomorph 1 = _
  rw [MappingTorus.incl_apply]

/-- The orientation double cover `Circle × UnitAddCircle → KleinBottle` sending
`(z, [t]) ↦ [z, 2t]_ι`. -/
def torusDoubleCover : C(Circle × UnitAddCircle, KleinBottle) :=
  MappingTorus.involutiveProductCover circleInvHomeomorph circleInvHomeomorph_involutive

/-- Definitional unfolding of `KleinBottle.torusDoubleCover`. -/
theorem torusDoubleCover_def :
    torusDoubleCover =
      MappingTorus.involutiveProductCover circleInvHomeomorph circleInvHomeomorph_involutive := by
  ext ⟨z, θ⟩; rfl

/-- `KleinBottle.torusDoubleCover` sends `(z, ↑t)` to `[z, 2t]_ι`. -/
@[simp, grind =] theorem torusDoubleCover_coe (z : Circle) (t : ℝ) :
    torusDoubleCover (z, (t : UnitAddCircle)) =
      MappingTorus.mk circleInvHomeomorph z (2 * t) := by
  rw [torusDoubleCover_def, MappingTorus.involutiveProductCover_coe]

/-- `KleinBottle.torusDoubleCover` is a two-sheeted covering map (`IsDoubleCover`). -/
theorem isDoubleCover_torusDoubleCover : IsDoubleCover torusDoubleCover := by
  rw [torusDoubleCover_def]
  exact MappingTorus.isDoubleCover_involutiveProductCover
    circleInvHomeomorph circleInvHomeomorph_involutive

/-- `KleinBottle.torusDoubleCover` is surjective. -/
theorem surjective_torusDoubleCover : Surjective torusDoubleCover :=
  isDoubleCover_torusDoubleCover.surjective

/-- Every fiber of `KleinBottle.torusDoubleCover` is finite of cardinality `2`. -/
theorem finite_and_natCard_fiber_torusDoubleCover (x : KleinBottle) :
    Finite (torusDoubleCover ⁻¹' {x}) ∧ Nat.card (torusDoubleCover ⁻¹' {x}) = 2 :=
  ⟨isDoubleCover_torusDoubleCover.finite_fiber x, isDoubleCover_torusDoubleCover.natCard_fiber x⟩

/-- `KleinBottle` is second-countable, as the open quotient image of `Circle × UnitAddCircle` under
`torusDoubleCover`. -/
instance instSecondCountableTopology : SecondCountableTopology KleinBottle :=
  isDoubleCover_torusDoubleCover.isOpenQuotientMap.secondCountableTopology

/-- `KleinBottle` is a topological surface without boundary. -/
instance instIsTopologicalSurface : IsTopologicalSurface KleinBottle := by
  have : IsTopologicalSurface (Circle × UnitAddCircle) :=
    ((Homeomorph.refl Circle).prodCongr (AddCircle.homeomorphCircle one_ne_zero)).symm
      |>.isTopologicalSurface
  exact isDoubleCover_torusDoubleCover.isCoveringMap.isLocalHomeomorph.isTopologicalSurface_codomain
    surjective_torusDoubleCover

/-! ### Fundamental Group of the Klein Bottle and Non-Equivalence -/

private def basepointPath : Path (circleInvHomeomorph 1) (1 : Circle) :=
  (Path.refl (1 : Circle)).cast (by simp) rfl

private lemma monodromyAut_circleInv_eq :
    PaperLib.MappingTorus.monodromyAut circleInvHomeomorph basepointPath =
      (Circle.fundamentalGroupMulEquiv 1).trans
        ((MulEquiv.inv (Multiplicative ℤ)).trans (Circle.fundamentalGroupMulEquiv 1).symm) := by
  apply MulEquiv.ext
  intro γ
  apply (Circle.fundamentalGroupMulEquiv 1).injective
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  obtain ⟨p, hp⟩ := Quotient.exists_rep γ.toPath
  have hγ : γ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :=
    CategoryTheory.End.ext hp.symm
  rw [hγ, PaperLib.MappingTorus.monodromyAut_apply]
  let q : Path (1 : Circle) 1 :=
    basepointPath.symm.trans
      (((p.map circleInvHomeomorph.continuous).cast rfl rfl).trans basepointPath)
  have hq_eq : FundamentalGroup.fundamentalGroupMulEquivOfPath basepointPath
      (FundamentalGroup.homeomorphMulEquiv circleInvHomeomorph 1
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply,
      FundamentalGroup.homeomorphMulEquiv_apply, FundamentalGroup.mapOfEq_apply]
    apply CategoryTheory.End.ext
    change Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk basepointPath).symm
        (Path.Homotopic.Quotient.trans
          ((Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk p)
            ⟨circleInvHomeomorph, circleInvHomeomorph.continuous⟩).cast rfl rfl)
          (Path.Homotopic.Quotient.mk basepointPath)) = _
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_cast, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
  rw [hq_eq, Circle.fundamentalGroupMulEquiv_fromPath, Circle.fundamentalGroupMulEquiv_fromPath]
  have hdeg_q : Circle.degree q = -Circle.degree p := by
    have hang : Circle.angleChange q = (-Circle.degree p : ℤ) * (2 * Real.pi) := by
      dsimp only [q]
      rw [Circle.angleChange_trans, Circle.angleChange_trans, Circle.angleChange_symm,
        Circle.angleChange_congr ((p.map circleInvHomeomorph.continuous).cast rfl rfl) p.inv
          (fun t ↦ by simp),
        Circle.angleChange_inv, Circle.angleChange_eq_degree_mul]
      push_cast
      ring
    rw [Circle.angleChange_eq_degree_mul] at hang
    exact_mod_cast mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) hang
  rw [hdeg_q]
  rfl

private def freeByCyclicCircleCongr :
    FreeByCyclic (FundamentalGroup Circle 1)
        (PaperLib.MappingTorus.monodromyAut circleInvHomeomorph basepointPath) ≃*
      FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) :=
  SemidirectProduct.congr (Circle.fundamentalGroupMulEquiv 1) (MulEquiv.refl (Multiplicative ℤ))
    fun g ↦ by
      obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective g
      apply MulEquiv.ext
      intro a
      simp only [MulEquiv.refl_apply, zpowersHom_apply, toAdd_ofAdd]
      induction n using Int.induction_on generalizing a with
      | zero => simp
      | succ k ih =>
        rw [zpow_add_one, zpow_add_one, MulEquiv.trans_apply, MulEquiv.trans_apply,
          MulAut.mul_apply, MulAut.mul_apply]
        have hstep :=
          ih ((PaperLib.MappingTorus.monodromyAut circleInvHomeomorph basepointPath)⁻¹ a)
        rw [MulEquiv.trans_apply, MulEquiv.trans_apply] at hstep
        rw [hstep]
        congr 1
        have h1 := congrArg (fun e : FundamentalGroup Circle 1 ≃* _ ↦ e.symm a)
          monodromyAut_circleInv_eq
        simpa [MulEquiv.symm_trans_apply] using congrArg (Circle.fundamentalGroupMulEquiv 1) h1
      | pred k ih =>
        rw [sub_eq_add_neg, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one, inv_inv, inv_inv,
          MulEquiv.trans_apply, MulEquiv.trans_apply, MulAut.mul_apply, MulAut.mul_apply]
        have hstep :=
          ih ((PaperLib.MappingTorus.monodromyAut circleInvHomeomorph basepointPath) a)
        rw [MulEquiv.trans_apply, MulEquiv.trans_apply] at hstep
        rw [hstep]
        congr 1
        have h1 := congrArg (fun e : FundamentalGroup Circle 1 ≃* _ ↦ e a)
          monodromyAut_circleInv_eq
        simpa using congrArg (Circle.fundamentalGroupMulEquiv 1) h1

/-- Explicit group isomorphism identifying `π₁(KleinBottle, basepoint)` with the semidirect product
`ℤ ⋊_{-1} ℤ = FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))`. -/
def fundamentalGroupMulEquiv :
    FundamentalGroup KleinBottle basepoint ≃*
      FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) :=
  (PaperLib.MappingTorus.fundamentalGroupMulEquiv circleInvHomeomorph basepointPath).symm.trans
    freeByCyclicCircleCongr

/-- The fundamental group `π₁(KleinBottle, basepoint)` is non-abelian. -/
theorem exists_mul_ne_mul_fundamentalGroup :
    ∃ g h : FundamentalGroup KleinBottle basepoint, g * h ≠ h * g := by
  let a : FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) :=
    SemidirectProduct.inl (Multiplicative.ofAdd 1)
  let b : FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ)) :=
    FreeByCyclic.t (MulEquiv.inv (Multiplicative ℤ))
  refine ⟨fundamentalGroupMulEquiv.symm b, fundamentalGroupMulEquiv.symm a, fun heq ↦ ?_⟩
  have hba : b * a = a * b := by
    simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg fundamentalGroupMulEquiv heq
  have h2 : b⁻¹ * (b * a) = b⁻¹ * (a * b) := congrArg (b⁻¹ * ·) hba
  rw [inv_mul_cancel_left, ← mul_assoc, FreeByCyclic.t_inv_mul_inl_mul_t] at h2
  have h3 : (1 : ℤ) = -1 := Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective h2)
  omega

private lemma isMulTorsionFree_kleinGroup :
    IsMulTorsionFree (FreeByCyclic (Multiplicative ℤ) (MulEquiv.inv (Multiplicative ℤ))) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hg hfin
  obtain ⟨m, hm_pos, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hm_int : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hright : (SemidirectProduct.rightHom g) ^ m = 1 := by rw [← map_pow, hgm, map_one]
  have hb0 : Multiplicative.toAdd g.right = 0 := by
    have hpow : (m : ℤ) * Multiplicative.toAdd g.right = 0 := by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hright
    exact (mul_eq_zero.mp hpow).resolve_left hm_int
  have hg_inl : g = SemidirectProduct.inl g.left := by
    conv_lhs => rw [← FreeByCyclic.eq_inl_mul_t_zpow _ g, hb0, zpow_zero, mul_one]
  rw [hg_inl, ← map_pow] at hgm
  have hleft_pow : g.left ^ m = 1 := SemidirectProduct.inl_injective hgm
  have ha0 : Multiplicative.toAdd g.left = 0 := by
    have hpow : (m : ℤ) * Multiplicative.toAdd g.left = 0 := by
      simpa [toAdd_pow] using congrArg Multiplicative.toAdd hleft_pow
    exact (mul_eq_zero.mp hpow).resolve_left hm_int
  have hgleft : g.left = 1 := by rw [← ofAdd_toAdd g.left, ha0, ofAdd_zero]
  exact hg (by rw [hg_inl, hgleft, map_one])

/-- The fundamental group `π₁(KleinBottle, basepoint)` is torsion-free (`IsMulTorsionFree`). -/
instance instIsMulTorsionFreeFundamentalGroup :
    IsMulTorsionFree (FundamentalGroup KleinBottle basepoint) := by
  rw [isMulTorsionFree_iff_not_isOfFinOrder]
  intro g hg hfin
  have h1 : fundamentalGroupMulEquiv g ≠ 1 :=
    fun h ↦ hg (fundamentalGroupMulEquiv.injective (h.trans fundamentalGroupMulEquiv.map_one.symm))
  exact (isMulTorsionFree_iff_not_isOfFinOrder.mp isMulTorsionFree_kleinGroup) h1
    (fundamentalGroupMulEquiv.toMonoidHom.isOfFinOrder hfin)

/-- Every element of finite order in `π₁(KleinBottle, basepoint)` is trivial. -/
theorem eq_one_of_isOfFinOrder_fundamentalGroup
    {g : FundamentalGroup KleinBottle basepoint} (hg : IsOfFinOrder g) :
    g = 1 := by
  by_contra hne
  exact (isMulTorsionFree_iff_not_isOfFinOrder.mp inferInstance) hne hg

/-- `KleinBottle` is not homotopy equivalent to the two-torus `Circle × Circle`. -/
theorem isEmpty_homotopyEquiv_torus : IsEmpty (KleinBottle ≃ₕ Circle × Circle) :=
  ⟨fun e ↦ by
    obtain ⟨iso⟩ := e.nonempty_fundamentalGroupMulEquiv basepoint (1, 1)
    let torusIso : FundamentalGroup (Circle × Circle) (1, 1) ≃*
        Multiplicative ℤ × Multiplicative ℤ :=
      (FundamentalGroup.prodMulEquiv 1 1).trans
        ((Circle.fundamentalGroupMulEquiv 1).prodCongr (Circle.fundamentalGroupMulEquiv 1))
    let totalIso := iso.trans torusIso
    obtain ⟨g, h, hne⟩ := exists_mul_ne_mul_fundamentalGroup
    exact hne (totalIso.injective (by rw [map_mul, map_mul, mul_comm]))⟩

/-- `KleinBottle` is not homeomorphic to the two-torus `Circle × Circle`. -/
theorem isEmpty_homeomorph_torus : IsEmpty (KleinBottle ≃ₜ Circle × Circle) :=
  ⟨fun e ↦ isEmpty_homotopyEquiv_torus.false e.toHomotopyEquiv⟩

/-- `KleinBottle` is not homotopy equivalent to the real projective plane
`RealProjectiveSpace 2`. -/
theorem isEmpty_homotopyEquiv_realProjectiveSpaceTwo :
    IsEmpty (KleinBottle ≃ₕ RealProjectiveSpace 2) :=
  ⟨fun e ↦ by
    let iso : FundamentalGroup KleinBottle basepoint ≃* ℤˣ :=
      (e.fundamentalGroupMulEquiv basepoint).trans
        (RealProjectiveSpace.fundamentalGroupMulEquivAt 2 (by omega) (e basepoint))
    let g : FundamentalGroup KleinBottle basepoint := iso.symm (-1 : ℤˣ)
    have hg_fin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, by
      change (iso.symm (-1 : ℤˣ)) ^ 2 = 1
      rw [← map_pow, show (-1 : ℤˣ) ^ 2 = 1 by decide, map_one]⟩
    have hunit : (-1 : ℤˣ) = 1 := by
      simpa [g] using congrArg iso (eq_one_of_isOfFinOrder_fundamentalGroup hg_fin)
    revert hunit; decide⟩

/-- `KleinBottle` is not homeomorphic to the real projective plane `RealProjectiveSpace 2`. -/
theorem isEmpty_homeomorph_realProjectiveSpaceTwo :
    IsEmpty (KleinBottle ≃ₜ RealProjectiveSpace 2) :=
  ⟨fun e ↦ isEmpty_homotopyEquiv_realProjectiveSpaceTwo.false e.toHomotopyEquiv⟩

/-! ### Horizontal Reflection on the Klein Bottle -/

private def circleHorizontalReflect : C(Circle, Circle) :=
  ⟨fun z ↦ -z⁻¹, continuous_inv.neg⟩

private lemma semiconj_circleHorizontalReflect :
    Semiconj circleHorizontalReflect circleInvHomeomorph circleInvHomeomorph := fun z ↦ by
  change -z⁻¹⁻¹ = (-z⁻¹)⁻¹; simp

/-- Horizontal reflection `[z, t]_ι ↦ [-z̄, t]_ι` (equivalently `[-z⁻¹, t]_ι`) as an involutive
self-homeomorphism of `KleinBottle`. -/
def horizontalReflect : KleinBottle ≃ₜ KleinBottle where
  toFun := MappingTorus.map circleInvHomeomorph circleInvHomeomorph
    circleHorizontalReflect semiconj_circleHorizontalReflect
  invFun := MappingTorus.map circleInvHomeomorph circleInvHomeomorph
    circleHorizontalReflect semiconj_circleHorizontalReflect
  left_inv z := by
    obtain ⟨⟨w, t⟩, rfl⟩ := MappingTorus.mk_surjective circleInvHomeomorph z
    change MappingTorus.map _ _ _ _ (MappingTorus.map _ _ _ _ (MappingTorus.mk _ w t)) = _
    rw [MappingTorus.map_mk, MappingTorus.map_mk]
    change MappingTorus.mk circleInvHomeomorph (-(-w⁻¹)⁻¹) t = _; simp
  right_inv z := by
    obtain ⟨⟨w, t⟩, rfl⟩ := MappingTorus.mk_surjective circleInvHomeomorph z
    change MappingTorus.map _ _ _ _ (MappingTorus.map _ _ _ _ (MappingTorus.mk _ w t)) = _
    rw [MappingTorus.map_mk, MappingTorus.map_mk]
    change MappingTorus.mk circleInvHomeomorph (-(-w⁻¹)⁻¹) t = _; simp
  continuous_toFun := (MappingTorus.map _ _ _ _).continuous
  continuous_invFun := (MappingTorus.map _ _ _ _).continuous

/-- `KleinBottle.horizontalReflect` maps `mk circleInvHomeomorph z t` to
`mk circleInvHomeomorph (-z⁻¹) t` (whose fiber coordinate in `ℂ` is `-star (z : ℂ)`). -/
@[simp, grind =] theorem horizontalReflect_apply_mk (z : Circle) (t : ℝ) :
    horizontalReflect (MappingTorus.mk circleInvHomeomorph z t) =
      MappingTorus.mk circleInvHomeomorph (-z⁻¹) t := by
  change MappingTorus.map _ _ _ _ (MappingTorus.mk circleInvHomeomorph z t) = _
  rw [MappingTorus.map_mk]; rfl

end KleinBottle

end TauCeti

end

end

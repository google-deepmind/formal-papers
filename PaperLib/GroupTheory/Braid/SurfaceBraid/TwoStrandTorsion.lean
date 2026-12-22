module

public import PaperLib.Algebra.Order.LeftOrderable
public import PaperLib.GroupTheory.Braid.SurfaceBraid.ConfigurationBraid

import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.AlgebraicTopology.FundamentalGroup.HomotopyEquiv
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Geometry.Manifold.Instances.Stiefel.SpecialOrthogonal
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.Connected
import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.UniversalCover
import TauCeti.Topology.Covering.Prod

/-!
# Two-Strand Torsion in Surface Braid Groups of $S^2$ and $\mathbb{R}\mathrm{P}^2$

This module computes, under standard Lean axioms, the exact finite orders and
non-left-orderability of the $2$-strand pure and full braid groups of the $2$-sphere $S^2$ and
the real projective plane $\mathbb{R}\mathrm{P}^2$:

1. **Two-strand braids on $S^2$**:
   - `Topology.OrderedConfigurationSpace.compactTwoSphereTwoHomotopyEquiv`: explicit deformation
     retraction `OrderedConfigurationSpace CompactTwoSphere (Fin 2) ≃ₕ CompactTwoSphere` via
     first-coordinate projection and the antipodal section $x \mapsto (x, -x)$.
   - `Topology.OrderedConfigurationSpace.simplyConnectedSpace_compactTwoSphere_two`: $F_2(S^2)$ is
     simply connected, so $P_2(S^2, p_0)$ is trivial.
   - `Topology.SurfaceBraidGroup.permHomMulEquivCompactTwoSphere`:
     $B_2(S^2, p_0) \simeq^* \mathfrak{S}_2$, hence $|B_2(S^2, p_0)| = 2$ and $B_2(S^2, p_0)$ is
     not left-orderable (`Topology.SurfaceBraidGroup.not_isLeftOrderable_compactTwoSphere_two`).
2. **Two-strand braids on $\mathbb{R}\mathrm{P}^2$**:
   - A $4$-sheeted covering map `rp2TwoCoverSet → F_2(ℝP²)` built from the antipodal double cover
     $S^2 \to \mathbb{R}\mathrm{P}^2$, together with a Gram--Schmidt deformation retraction onto
     the orthonormal $2$-frame Stiefel manifold
     `TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 ≃ₜ SO(3)`.
   - `Topology.SurfacePureBraidGroup.natCard_compactRealProjectivePlane_two`:
     $|P_2(\mathbb{R}\mathrm{P}^2, p_0)| = 8$, hence $P_2(\mathbb{R}\mathrm{P}^2, p_0)$ is not
     left-orderable.
   - `Topology.SurfaceBraidGroup.natCard_compactRealProjectivePlane_two`:
     $|B_2(\mathbb{R}\mathrm{P}^2, p_0)| = 16$, hence $B_2(\mathbb{R}\mathrm{P}^2, p_0)$ is not
     left-orderable.

## Main declarations

- `Topology.OrderedConfigurationSpace.compactTwoSphereTwoHomotopyEquiv`,
  `Topology.OrderedConfigurationSpace.simplyConnectedSpace_compactTwoSphere_two`,
  `Topology.SurfacePureBraidGroup.instSubsingletonCompactTwoSphereTwo`,
  `Topology.SurfaceBraidGroup.permHomMulEquivCompactTwoSphere`,
  `Topology.SurfaceBraidGroup.natCard_compactTwoSphere_two`,
  `Topology.SurfaceBraidGroup.finite_compactTwoSphere_two`,
  `Topology.SurfaceBraidGroup.not_isLeftOrderable_compactTwoSphere_two`
- `Topology.SurfacePureBraidGroup.natCard_compactRealProjectivePlane_two`,
  `Topology.SurfacePureBraidGroup.finite_compactRealProjectivePlane_two`,
  `Topology.SurfacePureBraidGroup.not_isLeftOrderable_compactRealProjectivePlane_two`,
  `Topology.SurfaceBraidGroup.natCard_compactRealProjectivePlane_two`,
  `Topology.SurfaceBraidGroup.finite_compactRealProjectivePlane_two`,
  `Topology.SurfaceBraidGroup.not_isLeftOrderable_compactRealProjectivePlane_two`

## References

* R. M. de A. Cruz, *Intermediate subgroups of braid groups are not bi-orderable*,
  arXiv:2510.24947 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Function Metric Set TopologicalSpace PaperLib.Topology
open scoped ContinuousMap RealInnerProductSpace

namespace Topology

/-! ### 1. Exact Orders and Non-Left-Orderability of $P_2(S^2)$ and $B_2(S^2)$ -/

namespace OrderedConfigurationSpace

open PaperLib.Topology.OrderedConfigurationSpace

private lemma sphereTwo_retract_vec_ne_zero {x y : CompactTwoSphere} (hxy : x ≠ y)
    (t : unitInterval) :
    (t : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) -
      (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h0
  have heq : (t : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) =
      (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3)) := sub_eq_zero.mp h0
  have hn := congrArg norm heq
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, mul_one,
    Real.norm_of_nonneg t.property.1, Real.norm_of_nonneg (sub_nonneg.mpr t.property.2)] at hn
  have ht : (t : ℝ) = 1 / 2 := by linarith
  rw [ht, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at heq
  exact hxy (Subtype.ext (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) heq).symm)

private lemma sphereTwo_retract_normalize_ne {x y : CompactTwoSphere} (hxy : x ≠ y)
    (t : unitInterval) :
    NormedSpace.normalize ((t : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) -
      (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3))) ≠ (x : EuclideanSpace ℝ (Fin 3)) := by
  set w := (t : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) -
    (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3))
  have hw0 : w ≠ 0 := sphereTwo_retract_vec_ne_zero hxy t
  intro hnorm_eq
  have hw_eq : w = ‖w‖ • (x : EuclideanSpace ℝ (Fin 3)) := by
    have h := (NormedSpace.norm_smul_normalize w).symm
    rwa [hnorm_eq] at h
  have hcomb : (t : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) =
       (‖w‖ + (1 - (t : ℝ))) • (x : EuclideanSpace ℝ (Fin 3)) := by
    calc
      (t : ℝ) • (y : EuclideanSpace ℝ (Fin 3)) =
          w + (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3)) := by simp [w]
      _ = ‖w‖ • (x : EuclideanSpace ℝ (Fin 3)) +
            (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3)) :=
          congrArg (· + (1 - (t : ℝ)) • (x : EuclideanSpace ℝ (Fin 3))) hw_eq
      _ = (‖w‖ + (1 - (t : ℝ))) • (x : EuclideanSpace ℝ (Fin 3)) := (add_smul _ _ _).symm
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hn := congrArg norm hcomb
  rw [norm_smul, norm_smul, norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one, mul_one,
    Real.norm_of_nonneg t.property.1,
    Real.norm_of_nonneg (by linarith [t.property.2])] at hn
  have ht : (t : ℝ) ≠ 0 := by linarith [t.property.2]
  rw [← hn] at hcomb
  exact hxy (Subtype.ext (smul_right_injective _ ht hcomb).symm)

private lemma sphere_neg_ne_self (x : CompactTwoSphere) : -x ≠ x := by
  intro h
  have hv : -(x : EuclideanSpace ℝ (Fin 3)) = (x : EuclideanSpace ℝ (Fin 3)) :=
    congrArg Subtype.val h
  have h0 : (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
    have h2 : (2 : ℝ) • (x : EuclideanSpace ℝ (Fin 3)) = 0 := by
      have : (x : EuclideanSpace ℝ (Fin 3)) + (x : EuclideanSpace ℝ (Fin 3)) = 0 :=
        eq_neg_iff_add_eq_zero.mp hv.symm
      rwa [← two_smul ℝ] at this
    exact smul_eq_zero_iff_right (by norm_num : (2 : ℝ) ≠ 0) |>.mp h2
  have hn := norm_eq_of_mem_sphere x
  simp [h0] at hn

private lemma vecTwo_injective {α : Type*} {a b : α} (hab : a ≠ b) :
    Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact False.elim (hab hij)
  · exact False.elim (hab hij.symm)
  · rfl

/-- Explicit deformation retraction homotopy equivalence
`OrderedConfigurationSpace CompactTwoSphere (Fin 2) ≃ₕ CompactTwoSphere`, projecting onto the
first coordinate with antipodal section `x ↦ (x, -x)`. -/
def compactTwoSphereTwoHomotopyEquiv :
    OrderedConfigurationSpace CompactTwoSphere (Fin 2) ≃ₕ CompactTwoSphere where
  toFun := ⟨fun p ↦ p 0, continuous_eval 0⟩
  invFun := ⟨fun x ↦ ⟨![x, -x], vecTwo_injective (sphere_neg_ne_self x).symm⟩,
    continuous_iff.mpr fun i ↦ by
      fin_cases i
      · exact continuous_id
      · exact continuous_neg⟩
  left_inv := ⟨{
    toFun := fun tp ↦ ⟨![tp.2 0,
        ⟨NormedSpace.normalize ((tp.1 : ℝ) • (tp.2 1 : EuclideanSpace ℝ (Fin 3)) -
            (1 - (tp.1 : ℝ)) • (tp.2 0 : EuclideanSpace ℝ (Fin 3))), by
          rw [mem_sphere_zero_iff_norm]
          exact NormedSpace.norm_normalize
            (sphereTwo_retract_vec_ne_zero (tp.2.apply_ne (by decide)) tp.1)⟩],
      vecTwo_injective fun hij ↦ sphereTwo_retract_normalize_ne (tp.2.apply_ne (by decide)) tp.1
        (congrArg (fun s : CompactTwoSphere ↦ (s : EuclideanSpace ℝ (Fin 3))) hij.symm)⟩
    continuous_toFun := continuous_iff.mpr fun i ↦ by
      have ht : Continuous
          (fun tp : unitInterval × OrderedConfigurationSpace CompactTwoSphere (Fin 2) ↦
            (tp.1 : ℝ)) := continuous_subtypeVal.comp continuous_fst
      have hp0 : Continuous
          (fun tp : unitInterval × OrderedConfigurationSpace CompactTwoSphere (Fin 2) ↦
            (tp.2 0 : EuclideanSpace ℝ (Fin 3))) :=
        continuous_subtypeVal.comp ((continuous_eval 0).comp continuous_snd)
      have hp1 : Continuous
          (fun tp : unitInterval × OrderedConfigurationSpace CompactTwoSphere (Fin 2) ↦
            (tp.2 1 : EuclideanSpace ℝ (Fin 3))) :=
        continuous_subtypeVal.comp ((continuous_eval 1).comp continuous_snd)
      have hw : Continuous
          (fun tp : unitInterval × OrderedConfigurationSpace CompactTwoSphere (Fin 2) ↦
            (tp.1 : ℝ) • (tp.2 1 : EuclideanSpace ℝ (Fin 3)) -
              (1 - (tp.1 : ℝ)) • (tp.2 0 : EuclideanSpace ℝ (Fin 3))) :=
        (ht.smul hp1).sub ((continuous_const.sub ht).smul hp0)
      have hnorm : Continuous
          (fun tp : unitInterval × OrderedConfigurationSpace CompactTwoSphere (Fin 2) ↦
            ‖(tp.1 : ℝ) • (tp.2 1 : EuclideanSpace ℝ (Fin 3)) -
              (1 - (tp.1 : ℝ)) • (tp.2 0 : EuclideanSpace ℝ (Fin 3))‖⁻¹) :=
        hw.norm.inv₀ fun tp ↦ norm_ne_zero_iff.mpr
          (sphereTwo_retract_vec_ne_zero (tp.2.apply_ne (by decide)) tp.1)
      fin_cases i
      · exact ((continuous_eval 0).comp continuous_snd).congr fun _ ↦ rfl
      · exact ((hnorm.smul hw).congr fun _ ↦ rfl).subtype_mk _
    map_zero_left := fun p ↦ ext fun i ↦ by
      fin_cases i
      · rfl
      · refine Subtype.ext ?_
        have hn : ‖(p 0 : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere (p 0)
        change NormedSpace.normalize ((0 : ℝ) • (p 1 : EuclideanSpace ℝ (Fin 3)) -
            (1 - (0 : ℝ)) • (p 0 : EuclideanSpace ℝ (Fin 3))) = -(p 0 : EuclideanSpace ℝ (Fin 3))
        simp [NormedSpace.normalize_neg, NormedSpace.normalize_eq_self_of_norm_eq_one hn]
    map_one_left := fun p ↦ ext fun i ↦ by
      fin_cases i
      · rfl
      · refine Subtype.ext ?_
        have hn : ‖(p 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := norm_eq_of_mem_sphere (p 1)
        change NormedSpace.normalize ((1 : ℝ) • (p 1 : EuclideanSpace ℝ (Fin 3)) -
            (1 - (1 : ℝ)) • (p 0 : EuclideanSpace ℝ (Fin 3))) = (p 1 : EuclideanSpace ℝ (Fin 3))
        simp [NormedSpace.normalize_eq_self_of_norm_eq_one hn] }⟩
  right_inv := ⟨{
    toFun := fun tx ↦ tx.2
    continuous_toFun := continuous_snd
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }⟩

/-- `OrderedConfigurationSpace CompactTwoSphere (Fin 2)` is simply connected. -/
theorem simplyConnectedSpace_compactTwoSphere_two :
    SimplyConnectedSpace (OrderedConfigurationSpace CompactTwoSphere (Fin 2)) := by
  have _ : SimplyConnectedSpace CompactTwoSphere :=
    TauCeti.simplyConnectedSpace_sphere_euclideanSpace (n := 2) le_rfl
  exact compactTwoSphereTwoHomotopyEquiv.simplyConnectedSpace

end OrderedConfigurationSpace

namespace SurfacePureBraidGroup

/-- The $2$-strand pure braid group $P_2(S^2, p_0)$ of the $2$-sphere is trivial
(`Subsingleton`). -/
instance instSubsingletonCompactTwoSphereTwo
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Subsingleton (SurfacePureBraidGroup CompactTwoSphere p₀) := by
  have _ := OrderedConfigurationSpace.simplyConnectedSpace_compactTwoSphere_two
  infer_instance

/-- Exact cardinality $|P_2(S^2, p_0)| = 1$. -/
theorem natCard_compactTwoSphere_two
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Nat.card (SurfacePureBraidGroup CompactTwoSphere p₀) = 1 :=
  Nat.card_unique

/-- $P_2(S^2, p_0)$ is finite. -/
instance instFiniteCompactTwoSphereTwo
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Finite (SurfacePureBraidGroup CompactTwoSphere p₀) :=
  inferInstance

end SurfacePureBraidGroup

namespace SurfaceBraidGroup

/-- For any $2$-strand base configuration $p_0 \in F_2(S^2)$, the permutation monodromy
homomorphism is a group isomorphism
`SurfaceBraidGroup CompactTwoSphere p₀ ≃* Equiv.Perm (Fin 2)`. -/
def permHomMulEquivCompactTwoSphere
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    SurfaceBraidGroup CompactTwoSphere p₀ ≃* Equiv.Perm (Fin 2) :=
  MulEquiv.ofBijective (permHom p₀) ⟨by
    rw [← MonoidHom.ker_eq_bot_iff, ker_permHom_eq_range_pureToFull]
    have _ : Subsingleton ↥(pureToFull p₀).range :=
      Function.Surjective.subsingleton (f := (pureToFull p₀).rangeRestrict)
        (fun ⟨y, hy⟩ ↦ let ⟨x, hx⟩ := hy; ⟨x, Subtype.ext hx⟩)
    exact Subgroup.eq_bot_of_subsingleton _,
    permHom_surjective_of_isSurfaceWithBoundary isSurfaceWithBoundary_compactTwoSphere p₀⟩

/-- Exact cardinality $|B_2(S^2, p_0)| = 2$. -/
@[simp]
theorem natCard_compactTwoSphere_two
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Nat.card (SurfaceBraidGroup CompactTwoSphere p₀) = 2 := by
  rw [Nat.card_congr (permHomMulEquivCompactTwoSphere p₀).toEquiv, Nat.card_perm, Nat.card_fin]
  rfl

/-- $B_2(S^2, p_0)$ is finite. -/
theorem finite_compactTwoSphere_two
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Finite (SurfaceBraidGroup CompactTwoSphere p₀) :=
   Finite.of_equiv _ (permHomMulEquivCompactTwoSphere p₀).symm.toEquiv

/-- `Finite` instance on `SurfaceBraidGroup CompactTwoSphere p₀`. -/
instance instFiniteCompactTwoSphereTwo
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Finite (SurfaceBraidGroup CompactTwoSphere p₀) :=
  finite_compactTwoSphere_two p₀

/-- $B_2(S^2, p_0)$ is nontrivial. -/
instance instNontrivialCompactTwoSphereTwo
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    Nontrivial (SurfaceBraidGroup CompactTwoSphere p₀) :=
  (permHomMulEquivCompactTwoSphere p₀).toEquiv.nontrivial

private lemma not_isLeftOrderable_of_finite_nontrivial {G : Type*} [Group G] [Finite G]
    [Nontrivial G] : ¬ Group.IsLeftOrderable G := by
  intro hlo
  have htf := hlo.isMulTorsionFree
  obtain ⟨g, hg1⟩ := exists_ne (1 : G)
  have hcard : 0 < Nat.card G := Nat.card_pos
  have hpow : g ^ Nat.card G = 1 := pow_card_eq_one'
  have heq : g ^ Nat.card G = (1 : G) ^ Nat.card G := by simp [hpow]
  exact hg1 (htf.eq_of_pow_eq_pow_of_commute hcard.ne' (Commute.one_right g) heq)

/-- **Non-left-orderability of $B_2(S^2, p_0)$**: because $B_2(S^2, p_0)$ is finite of order $2$,
it is not left-orderable. -/
theorem not_isLeftOrderable_compactTwoSphere_two
    (p₀ : OrderedConfigurationSpace CompactTwoSphere (Fin 2)) :
    ¬ Group.IsLeftOrderable (SurfaceBraidGroup CompactTwoSphere p₀) :=
  not_isLeftOrderable_of_finite_nontrivial

end SurfaceBraidGroup

/-! ### 2. Exact Orders and Non-Left-Orderability of $P_2(\mathbb{R}\mathrm{P}^2)$ and
$B_2(\mathbb{R}\mathrm{P}^2)$ -/

section RealProjectivePlaneTwo

private def rp2TwoCoverSet : Set (CompactTwoSphere × CompactTwoSphere) :=
  {uv | uv.1 ≠ uv.2 ∧ uv.1 ≠ -uv.2}

private def rp2ProdConfigSet :
    Set (CompactRealProjectivePlane × CompactRealProjectivePlane) :=
  {xy | xy.1 ≠ xy.2}

private lemma preimage_rp2ProdConfigSet_eq :
    Prod.map (TauCeti.RealProjectiveSpace.mk 2) (TauCeti.RealProjectiveSpace.mk 2) ⁻¹'
      rp2ProdConfigSet = rp2TwoCoverSet := by
  ext ⟨u, v⟩
  simp [rp2ProdConfigSet, rp2TwoCoverSet, TauCeti.RealProjectiveSpace.mk_eq_mk_iff]

private def rp2OrderedTwoHomeomorphProd :
    OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2) ≃ₜ ↥rp2ProdConfigSet where
  toFun p := ⟨(p 0, p 1), p.apply_ne (by decide)⟩
  invFun q := ⟨![q.val.1, q.val.2], fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (q.property (by simpa using hij))
    · exact False.elim (q.property (by simpa using hij.symm))
    · rfl⟩
  left_inv p := by ext i; fin_cases i <;> rfl
  right_inv q := by ext <;> rfl
  continuous_toFun :=
    ((OrderedConfigurationSpace.continuous_eval 0).prodMk
      (OrderedConfigurationSpace.continuous_eval 1)).subtype_mk _
  continuous_invFun := OrderedConfigurationSpace.continuous_iff.mpr fun i ↦ by
    fin_cases i
    · exact continuous_fst.comp continuous_subtypeVal
    · exact continuous_snd.comp continuous_subtypeVal

private def rp2TwoCoverMap :
    ↥rp2TwoCoverSet → OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2) :=
  rp2OrderedTwoHomeomorphProd.symm ∘
    rp2ProdConfigSet.restrictPreimage
      (Prod.map (TauCeti.RealProjectiveSpace.mk 2) (TauCeti.RealProjectiveSpace.mk 2)) ∘
    Homeomorph.setCongr preimage_rp2ProdConfigSet_eq.symm

private lemma isCoveringMap_rp2TwoCoverMap : IsCoveringMap rp2TwoCoverMap := by
  have hprod : IsCoveringMap
      (Prod.map (TauCeti.RealProjectiveSpace.mk 2) (TauCeti.RealProjectiveSpace.mk 2)) :=
    (TauCeti.RealProjectiveSpace.isCoveringMap_mk 2).prodMap
      (TauCeti.RealProjectiveSpace.isCoveringMap_mk 2)
  exact ((hprod.restrictPreimage rp2ProdConfigSet).comp_homeomorph
    (Homeomorph.setCongr preimage_rp2ProdConfigSet_eq.symm)).homeomorph_comp
    rp2OrderedTwoHomeomorphProd.symm

private lemma rp2TwoCoverMap_apply_eq (w : ↥rp2TwoCoverSet) :
    rp2TwoCoverMap w =
      ⟨![TauCeti.RealProjectiveSpace.mk 2 w.val.1, TauCeti.RealProjectiveSpace.mk 2 w.val.2],
        fun i j hij ↦ by
          have hne : TauCeti.RealProjectiveSpace.mk 2 w.val.1 ≠
              TauCeti.RealProjectiveSpace.mk 2 w.val.2 := by
            rw [ne_eq, TauCeti.RealProjectiveSpace.mk_eq_mk_iff]
            exact not_or.mpr w.property
          fin_cases i <;> fin_cases j
          · rfl
          · exact False.elim (hne (by simpa using hij))
          · exact False.elim (hne (by simpa using hij.symm))
          · rfl⟩ := by
  rfl

private lemma intUnits_neg_one_smul_sphere (x : CompactTwoSphere) : (-1 : ℤˣ) • x = -x :=
  TauCeti.Sphere.neg_one_smul x

private lemma rp2TwoCoverMap_fiber_natCard
    (p : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Nat.card (rp2TwoCoverMap ⁻¹' {p}) = 4 := by
  obtain ⟨u₀, hu₀⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 (p 0)
  obtain ⟨v₀, hv₀⟩ := TauCeti.RealProjectiveSpace.mk_surjective 2 (p 1)
  have hp01 : p 0 ≠ p 1 := p.apply_ne (by decide)
  have hmk_smul (ε : ℤˣ) (x : CompactTwoSphere) :
      TauCeti.RealProjectiveSpace.mk 2 (ε • x) = TauCeti.RealProjectiveSpace.mk 2 x := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rw [one_smul]
    · rw [intUnits_neg_one_smul_sphere, TauCeti.RealProjectiveSpace.mk_neg]
  have toFun_mem : ∀ ε : ℤˣ × ℤˣ, (ε.1 • u₀, ε.2 • v₀) ∈ rp2TwoCoverSet := fun ε ↦ by
    refine ⟨fun h ↦ hp01 ?_, fun h ↦ hp01 ?_⟩
    · have hm := congrArg (TauCeti.RealProjectiveSpace.mk 2) h
      dsimp only at hm
      rwa [hmk_smul, hmk_smul, hu₀, hv₀] at hm
    · have hm := congrArg (TauCeti.RealProjectiveSpace.mk 2) h
      dsimp only at hm
      rw [hmk_smul, TauCeti.RealProjectiveSpace.mk_neg, hmk_smul, hu₀, hv₀] at hm
      exact hm
  have toFun_fib : ∀ ε : ℤˣ × ℤˣ,
      (⟨(ε.1 • u₀, ε.2 • v₀), toFun_mem ε⟩ : ↥rp2TwoCoverSet) ∈
        rp2TwoCoverMap ⁻¹' {p} := fun ε ↦ by
    rw [Set.mem_preimage, Set.mem_singleton_iff, rp2TwoCoverMap_apply_eq]
    ext i
    fin_cases i
    · change TauCeti.RealProjectiveSpace.mk 2 (ε.1 • u₀) = p 0
      rw [hmk_smul, hu₀]
    · change TauCeti.RealProjectiveSpace.mk 2 (ε.2 • v₀) = p 1
      rw [hmk_smul, hv₀]
  let toF : ℤˣ × ℤˣ → rp2TwoCoverMap ⁻¹' {p} := fun ε ↦
    ⟨⟨(ε.1 • u₀, ε.2 • v₀), toFun_mem ε⟩, toFun_fib ε⟩
  let invF : rp2TwoCoverMap ⁻¹' {p} → ℤˣ × ℤˣ := fun w ↦
    (if w.val.val.1 = u₀ then 1 else -1, if w.val.val.2 = v₀ then 1 else -1)
  have hleft : Function.LeftInverse invF toF := fun ⟨ε₁, ε₂⟩ ↦ by
    dsimp [invF, toF]
    refine Prod.ext ?_ ?_
    · dsimp only
      rcases Int.units_eq_one_or ε₁ with rfl | rfl
      · split_ifs with h
        · rfl
        · exact False.elim (h (one_smul _ _))
      · split_ifs with h
        · exact False.elim (OrderedConfigurationSpace.sphere_neg_ne_self u₀
            ((intUnits_neg_one_smul_sphere u₀).symm.trans h))
        · rfl
    · dsimp only
      rcases Int.units_eq_one_or ε₂ with rfl | rfl
      · split_ifs with h
        · rfl
        · exact False.elim (h (one_smul _ _))
      · split_ifs with h
        · exact False.elim (OrderedConfigurationSpace.sphere_neg_ne_self v₀
            ((intUnits_neg_one_smul_sphere v₀).symm.trans h))
        · rfl
  have hright : Function.RightInverse invF toF := fun w ↦ by
    have hw : rp2TwoCoverMap w.val = p := w.property
    rw [rp2TwoCoverMap_apply_eq] at hw
    have h1 : TauCeti.RealProjectiveSpace.mk 2 w.val.val.1 = p 0 :=
      congrArg (fun f : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2) ↦ f 0) hw
    have h2 : TauCeti.RealProjectiveSpace.mk 2 w.val.val.2 = p 1 :=
      congrArg (fun f : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2) ↦ f 1) hw
    rw [← hu₀, TauCeti.RealProjectiveSpace.mk_eq_mk_iff] at h1
    rw [← hv₀, TauCeti.RealProjectiveSpace.mk_eq_mk_iff] at h2
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ ?_))
    · rcases h1 with h1 | h1
      · dsimp only [toF, invF]
        split_ifs with h
        · rw [one_smul, h1]
        · exact False.elim (h h1)
      · dsimp only [toF, invF]
        split_ifs with h
        · exact False.elim (OrderedConfigurationSpace.sphere_neg_ne_self u₀ (h1.symm.trans h))
        · rw [intUnits_neg_one_smul_sphere, h1]
    · rcases h2 with h2 | h2
      · dsimp only [toF, invF]
        split_ifs with h
        · rw [one_smul, h2]
        · exact False.elim (h h2)
      · dsimp only [toF, invF]
        split_ifs with h
        · exact False.elim (OrderedConfigurationSpace.sphere_neg_ne_self v₀ (h2.symm.trans h))
        · rw [intUnits_neg_one_smul_sphere, h2]
  let fibEquiv : ℤˣ × ℤˣ ≃ rp2TwoCoverMap ⁻¹' {p} := ⟨toF, invF, hleft, hright⟩
  rw [Nat.card_congr fibEquiv.symm, Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_units_int]

private lemma gramSchmidt_vec_ne_zero {u v : CompactTwoSphere} (huv : (u, v) ∈ rp2TwoCoverSet)
    (t : ℝ) :
    (v : EuclideanSpace ℝ (Fin 3)) -
      (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
        (u : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  intro h0
  have hv_eq : (v : EuclideanSpace ℝ (Fin 3)) =
      (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
        (u : EuclideanSpace ℝ (Fin 3)) := sub_eq_zero.mp h0
  have hn := congrArg norm hv_eq
  rw [norm_eq_of_mem_sphere v, norm_smul, norm_eq_of_mem_sphere u, mul_one,
    Real.norm_eq_abs] at hn
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn.symm with hc | hc
  · rw [hc, one_smul] at hv_eq
    exact huv.1 (Subtype.ext hv_eq.symm)
  · rw [hc, neg_one_smul] at hv_eq
    exact huv.2 (Subtype.ext (neg_eq_iff_eq_neg.mp hv_eq.symm))

private lemma gramSchmidt_normalize_mem_cover {u v : CompactTwoSphere}
    (huv : (u, v) ∈ rp2TwoCoverSet) (t : ℝ) :
    (u, (⟨NormedSpace.normalize ((v : EuclideanSpace ℝ (Fin 3)) -
        (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
          (u : EuclideanSpace ℝ (Fin 3))), by
      rw [mem_sphere_zero_iff_norm]
      exact NormedSpace.norm_normalize (gramSchmidt_vec_ne_zero huv t)⟩ : CompactTwoSphere)) ∈
      rp2TwoCoverSet := by
  set w := (v : EuclideanSpace ℝ (Fin 3)) -
    (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
       (u : EuclideanSpace ℝ (Fin 3))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hu_eq : (u : EuclideanSpace ℝ (Fin 3)) = NormedSpace.normalize w :=
      congrArg Subtype.val h
    have hw_smul : w = ‖w‖ • (u : EuclideanSpace ℝ (Fin 3)) := by
      have hw0 := (NormedSpace.norm_smul_normalize w).symm
      rwa [← hu_eq] at hw0
    have hv_smul : (v : EuclideanSpace ℝ (Fin 3)) =
        (‖w‖ + t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
          (u : EuclideanSpace ℝ (Fin 3)) := by
      calc
        (v : EuclideanSpace ℝ (Fin 3)) =
            w + (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
              (u : EuclideanSpace ℝ (Fin 3)) := by simp [w]
        _ = ‖w‖ • (u : EuclideanSpace ℝ (Fin 3)) +
              (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
                (u : EuclideanSpace ℝ (Fin 3)) :=
            congrArg (· + (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
              (u : EuclideanSpace ℝ (Fin 3))) hw_smul
        _ = (‖w‖ + t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
              (u : EuclideanSpace ℝ (Fin 3)) := (add_smul _ _ _).symm
    have hn := congrArg norm hv_smul
    rw [norm_eq_of_mem_sphere v, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_eq_abs] at hn
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn.symm with hc | hc
    · rw [hc, one_smul] at hv_smul; exact huv.1 (Subtype.ext hv_smul.symm)
    · rw [hc, neg_one_smul] at hv_smul
      exact huv.2 (Subtype.ext (neg_eq_iff_eq_neg.mp hv_smul.symm))
  · have hu_eq : (u : EuclideanSpace ℝ (Fin 3)) = -NormedSpace.normalize w :=
      congrArg Subtype.val h
    have hw_smul : w = (-‖w‖) • (u : EuclideanSpace ℝ (Fin 3)) := by
      have hw0 := (NormedSpace.norm_smul_normalize w).symm
      have hu_neg : NormedSpace.normalize w = -(u : EuclideanSpace ℝ (Fin 3)) := by
        exact (neg_eq_iff_eq_neg.mpr hu_eq).symm
      rw [hu_neg, smul_neg, ← neg_smul] at hw0
      exact hw0
    have hv_smul : (v : EuclideanSpace ℝ (Fin 3)) =
        (-‖w‖ + t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
          (u : EuclideanSpace ℝ (Fin 3)) := by
      calc
        (v : EuclideanSpace ℝ (Fin 3)) =
            w + (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
              (u : EuclideanSpace ℝ (Fin 3)) := by simp [w]
        _ = (-‖w‖) • (u : EuclideanSpace ℝ (Fin 3)) +
              (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
                (u : EuclideanSpace ℝ (Fin 3)) :=
            congrArg (· + (t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
              (u : EuclideanSpace ℝ (Fin 3))) hw_smul
        _ = (-‖w‖ + t * ⟪(u : EuclideanSpace ℝ (Fin 3)), (v : EuclideanSpace ℝ (Fin 3))⟫) •
              (u : EuclideanSpace ℝ (Fin 3)) := (add_smul _ _ _).symm
    have hn := congrArg norm hv_smul
    rw [norm_eq_of_mem_sphere v, norm_smul, norm_eq_of_mem_sphere u, mul_one,
      Real.norm_eq_abs] at hn
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hn.symm with hc | hc
    · rw [hc, one_smul] at hv_smul; exact huv.1 (Subtype.ext hv_smul.symm)
    · rw [hc, neg_one_smul] at hv_smul
      exact huv.2 (Subtype.ext (neg_eq_iff_eq_neg.mp hv_smul.symm))

private lemma stiefel_mem_rp2TwoCoverSet
    (f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    (⟨f.val 0, mem_sphere_zero_iff_norm.mpr (TauCeti.norm_eq_one_of_mem_stiefel f.property 0)⟩,
      ⟨f.val 1,
        mem_sphere_zero_iff_norm.mpr (TauCeti.norm_eq_one_of_mem_stiefel f.property 1)⟩) ∈
      rp2TwoCoverSet := by
  obtain ⟨h0, _, h01⟩ := TauCeti.mem_stiefel_two_iff.mp f.property
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hv : f.val 0 = f.val 1 := congrArg Subtype.val h
    rw [← hv, real_inner_self_eq_norm_sq, h0] at h01
    norm_num at h01
  · have hv : f.val 0 = -f.val 1 := congrArg Subtype.val h
    have : f.val 1 = -f.val 0 := neg_eq_iff_eq_neg.mp hv.symm
    rw [this, inner_neg_right, real_inner_self_eq_norm_sq, h0] at h01
    norm_num at h01

private def rp2TwoCoverHomotopyEquivStiefel :
    ↥rp2TwoCoverSet ≃ₕ TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 where
  toFun :=
    { toFun := fun uv ↦ ⟨![uv.val.1.val,
        NormedSpace.normalize ((uv.val.2 : EuclideanSpace ℝ (Fin 3)) -
          ⟪(uv.val.1 : EuclideanSpace ℝ (Fin 3)), (uv.val.2 : EuclideanSpace ℝ (Fin 3))⟫ •
            (uv.val.1 : EuclideanSpace ℝ (Fin 3)))], by
        rw [TauCeti.mem_stiefel_two_iff]
        set u := (uv.val.1 : EuclideanSpace ℝ (Fin 3))
        set v := (uv.val.2 : EuclideanSpace ℝ (Fin 3))
        have hw0 : v - ⟪u, v⟫ • u ≠ 0 := by
          simpa using gramSchmidt_vec_ne_zero uv.property 1
        refine ⟨norm_eq_of_mem_sphere uv.val.1, NormedSpace.norm_normalize hw0, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, NormedSpace.normalize,
          inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq]
        rw [norm_eq_of_mem_sphere uv.val.1]
        ring⟩
      continuous_toFun := by
        have hu : Continuous fun uv : ↥rp2TwoCoverSet ↦ (uv.val.1 : EuclideanSpace ℝ (Fin 3)) :=
          continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)
        have hv : Continuous fun uv : ↥rp2TwoCoverSet ↦ (uv.val.2 : EuclideanSpace ℝ (Fin 3)) :=
          continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)
        have hinner : Continuous fun uv : ↥rp2TwoCoverSet ↦
            ⟪(uv.val.1 : EuclideanSpace ℝ (Fin 3)), (uv.val.2 : EuclideanSpace ℝ (Fin 3))⟫ :=
          Continuous.inner hu hv
        have hw : Continuous fun uv : ↥rp2TwoCoverSet ↦
            (uv.val.2 : EuclideanSpace ℝ (Fin 3)) -
              ⟪(uv.val.1 : EuclideanSpace ℝ (Fin 3)), (uv.val.2 : EuclideanSpace ℝ (Fin 3))⟫ •
                (uv.val.1 : EuclideanSpace ℝ (Fin 3)) :=
          hv.sub (hinner.smul hu)
        have hnorm : Continuous fun uv : ↥rp2TwoCoverSet ↦
            ‖(uv.val.2 : EuclideanSpace ℝ (Fin 3)) -
              ⟪(uv.val.1 : EuclideanSpace ℝ (Fin 3)), (uv.val.2 : EuclideanSpace ℝ (Fin 3))⟫ •
                (uv.val.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ :=
          hw.norm.inv₀ fun uv ↦ norm_ne_zero_iff.mpr
            (by simpa using gramSchmidt_vec_ne_zero uv.property 1)
        refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
        fin_cases i
        · exact hu
        · change Continuous fun uv : ↥rp2TwoCoverSet ↦
            ‖(uv.val.2 : EuclideanSpace ℝ (Fin 3)) -
              ⟪(uv.val.1 : EuclideanSpace ℝ (Fin 3)), (uv.val.2 : EuclideanSpace ℝ (Fin 3))⟫ •
                (uv.val.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
              ((uv.val.2 : EuclideanSpace ℝ (Fin 3)) -
                ⟪(uv.val.1 : EuclideanSpace ℝ (Fin 3)), (uv.val.2 : EuclideanSpace ℝ (Fin 3))⟫ •
                  (uv.val.1 : EuclideanSpace ℝ (Fin 3)))
          exact hnorm.smul hw }
  invFun :=
    { toFun := fun f ↦ ⟨(⟨f.val 0, mem_sphere_zero_iff_norm.mpr
           (TauCeti.norm_eq_one_of_mem_stiefel f.property 0)⟩,
        ⟨f.val 1, mem_sphere_zero_iff_norm.mpr (TauCeti.norm_eq_one_of_mem_stiefel f.property 1)⟩),
        stiefel_mem_rp2TwoCoverSet f⟩
      continuous_toFun := by
        have hf0 : Continuous fun f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦ f.val 0 :=
          (continuous_apply 0).comp continuous_subtypeVal
        have hf1 : Continuous fun f : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2 ↦ f.val 1 :=
          (continuous_apply 1).comp continuous_subtypeVal
        exact Continuous.subtype_mk
          ((hf0.subtype_mk _).prodMk (hf1.subtype_mk _)) _ }
  left_inv := ⟨{
    toFun := fun tuv ↦
      let s : ℝ := 1 - (tuv.1 : ℝ)
      ⟨(tuv.2.val.1, ⟨NormedSpace.normalize
          ((tuv.2.val.2 : EuclideanSpace ℝ (Fin 3)) -
            (s * ⟪(tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)),
              (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3))⟫) •
              (tuv.2.val.1 : EuclideanSpace ℝ (Fin 3))), by
        rw [mem_sphere_zero_iff_norm]
        exact NormedSpace.norm_normalize (gramSchmidt_vec_ne_zero tuv.2.property s)⟩),
       gramSchmidt_normalize_mem_cover tuv.2.property s⟩
    continuous_toFun := by
      have hs : Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦ 1 - (tuv.1 : ℝ) :=
        continuous_const.sub (continuous_subtypeVal.comp continuous_fst)
      have hu : Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦
          (tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)) :=
        continuous_subtypeVal.comp
          (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd))
      have hv : Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦
          (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3)) :=
        continuous_subtypeVal.comp
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_snd))
      have hinner : Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦
          ⟪(tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)), (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3))⟫ :=
        Continuous.inner hu hv
      have hw : Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦
          (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3)) -
            ((1 - (tuv.1 : ℝ)) *
              ⟪(tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)),
                (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3))⟫) •
              (tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)) :=
        hv.sub ((hs.mul hinner).smul hu)
      have hnorm : Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦
          ‖(tuv.2.val.2 : EuclideanSpace ℝ (Fin 3)) -
            ((1 - (tuv.1 : ℝ)) *
              ⟪(tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)),
                (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3))⟫) •
              (tuv.2.val.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ :=
        hw.norm.inv₀ fun tuv ↦ norm_ne_zero_iff.mpr
          (gramSchmidt_vec_ne_zero tuv.2.property (1 - (tuv.1 : ℝ)))
      refine Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)).prodMk
          (Continuous.subtype_mk ?_ _)) _
      change Continuous fun tuv : unitInterval × ↥rp2TwoCoverSet ↦
        ‖(tuv.2.val.2 : EuclideanSpace ℝ (Fin 3)) -
          ((1 - (tuv.1 : ℝ)) *
            ⟪(tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)),
              (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3))⟫) •
            (tuv.2.val.1 : EuclideanSpace ℝ (Fin 3))‖⁻¹ •
          ((tuv.2.val.2 : EuclideanSpace ℝ (Fin 3)) -
            ((1 - (tuv.1 : ℝ)) *
              ⟪(tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)),
                (tuv.2.val.2 : EuclideanSpace ℝ (Fin 3))⟫) •
              (tuv.2.val.1 : EuclideanSpace ℝ (Fin 3)))
      exact hnorm.smul hw
    map_zero_left := fun uv ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (by
      dsimp
      simp)))
    map_one_left := fun uv ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (by
      dsimp
      simp [NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere uv.val.2)]))) }⟩
  right_inv := ⟨{
    toFun := fun tf ↦ tf.2
    continuous_toFun := continuous_snd
    map_zero_left := fun f ↦ by
      obtain ⟨_, h1, h01⟩ := TauCeti.mem_stiefel_two_iff.mp f.property
      ext i
      fin_cases i
      · rfl
      · dsimp
        rw [h01, zero_smul, sub_zero, NormedSpace.normalize_eq_self_of_norm_eq_one h1]
    map_one_left := fun _ ↦ rfl }⟩

private lemma pathConnectedSpace_specialOrthogonalThree :
    PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := by
  have _ : PathConnectedSpace (CliffordAlgebra.realCliffordSpinGroupZero 3) :=
    CliffordAlgebra.pathConnectedSpace_realCliffordSpinGroupZero_add_two 1
  have hsurj : Function.Surjective (CliffordAlgebra.realCliffordSpinDoubleCoverZero 3).rightHom :=
    (CliffordAlgebra.realCliffordSpinDoubleCoverZero 3).rightHom_surjective
  have hcont : Continuous (CliffordAlgebra.realCliffordSpinDoubleCoverZero 3).rightHom :=
    (CliffordAlgebra.isCoveringMap_realCliffordSpinDoubleCoverZero_rightHom 3).continuous
  have _ : PathConnectedSpace
      (TauCeti.QuadraticMap.specialOrthogonalGroup (TauCeti.realCliffordForm 3 0)) :=
    hsurj.pathConnectedSpace hcont
  exact (TauCeti.QuadraticMap.matrixSpecialOrthogonalContinuousMulEquivRealCliffordForm
    3).symm.toHomeomorph.pathConnectedSpace

namespace SurfacePureBraidGroup

/-- **Exact cardinality $|P_2(\mathbb{R}\mathrm{P}^2, p_0)| = 8$** (Van Buskirk, 1966): the
$2$-strand pure braid group of the real projective plane has order $8$. -/
@[simp]
theorem natCard_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Nat.card (SurfacePureBraidGroup CompactRealProjectivePlane p₀) = 8 := by
  have _ : PathConnectedSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) :=
    pathConnectedSpace_specialOrthogonalThree
  let hEquiv : ↥rp2TwoCoverSet ≃ₕ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    rp2TwoCoverHomotopyEquivStiefel.trans
      TauCeti.stiefelTwoHomeomorphSpecialOrthogonalGroup.toHomotopyEquiv
  have _ : PathConnectedSpace ↥rp2TwoCoverSet := hEquiv.symm.pathConnectedSpace
  have hfib_card := rp2TwoCoverMap_fiber_natCard p₀
  have hfib_ne : Nonempty (rp2TwoCoverMap ⁻¹' {p₀}) :=
    (Nat.card_pos_iff.mp (by omega : 0 < Nat.card (rp2TwoCoverMap ⁻¹' {p₀}))).1
  obtain ⟨e₀⟩ := hfib_ne
  obtain ⟨eSO⟩ := hEquiv.nonempty_fundamentalGroupMulEquiv (e₀ : ↥rp2TwoCoverSet) 1
  have hcard_E : Nat.card (FundamentalGroup ↥rp2TwoCoverSet (e₀ : ↥rp2TwoCoverSet)) = 2 := by
    rw [Nat.card_congr eSO.toEquiv,
      Nat.card_congr
        (TauCeti.specialOrthogonalGroupFundamentalGroupMulEquiv 3 (by norm_num)).toEquiv,
      Nat.card_eq_fintype_card]
    rfl
  let cov := isCoveringMap_rp2TwoCoverMap
  have hindex :
      (FundamentalGroup.mapOfEq ⟨rp2TwoCoverMap, cov.continuous⟩ e₀.property).range.index = 4 := by
    rw [← cov.card_fiber_eq_index e₀, hfib_card]
  have hcard_range :
      Nat.card (FundamentalGroup.mapOfEq ⟨rp2TwoCoverMap, cov.continuous⟩ e₀.property).range =
        2 := by
    rw [Nat.card_congr
      (MonoidHom.ofInjective (cov.mapOfEq_injective e₀.property)).symm.toEquiv, hcard_E]
  have hmul := Subgroup.card_mul_index
    (FundamentalGroup.mapOfEq ⟨rp2TwoCoverMap, cov.continuous⟩ e₀.property).range
  rw [hcard_range, hindex] at hmul
  exact hmul.symm

/-- $P_2(\mathbb{R}\mathrm{P}^2, p_0)$ is finite. -/
theorem finite_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Finite (SurfacePureBraidGroup CompactRealProjectivePlane p₀) :=
  Nat.finite_of_card_ne_zero (by simp)

/-- `Finite` instance on `SurfacePureBraidGroup CompactRealProjectivePlane p₀`. -/
instance instFiniteCompactRealProjectivePlaneTwo
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Finite (SurfacePureBraidGroup CompactRealProjectivePlane p₀) :=
  finite_compactRealProjectivePlane_two p₀

/-- $P_2(\mathbb{R}\mathrm{P}^2, p_0)$ is nontrivial. -/
instance instNontrivialCompactRealProjectivePlaneTwo
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Nontrivial (SurfacePureBraidGroup CompactRealProjectivePlane p₀) :=
  Finite.one_lt_card_iff_nontrivial.mp (by simp)

/-- **Non-left-orderability of $P_2(\mathbb{R}\mathrm{P}^2, p_0)$**: because
$P_2(\mathbb{R}\mathrm{P}^2, p_0)$ is finite of order $8$, it is not left-orderable. -/
theorem not_isLeftOrderable_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    ¬ Group.IsLeftOrderable (SurfacePureBraidGroup CompactRealProjectivePlane p₀) :=
  SurfaceBraidGroup.not_isLeftOrderable_of_finite_nontrivial

end SurfacePureBraidGroup

namespace SurfaceBraidGroup

/-- **Exact cardinality $|B_2(\mathbb{R}\mathrm{P}^2, p_0)| = 16$** (Van Buskirk, 1966): the
$2$-strand full braid group of the real projective plane has order $16$. -/
@[simp]
theorem natCard_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Nat.card (SurfaceBraidGroup CompactRealProjectivePlane p₀) = 16 := by
  have hmul := Subgroup.card_mul_index (pureToFull p₀).range
  have hrange : Nat.card (pureToFull p₀).range = 8 := by
    rw [Nat.card_congr (MonoidHom.ofInjective (pureToFull_injective p₀)).symm.toEquiv,
      SurfacePureBraidGroup.natCard_compactRealProjectivePlane_two]
  have hidx := index_range_pureToFull_of_isSurfaceWithBoundary
    isSurfaceWithBoundary_compactRealProjectivePlane p₀
  rw [hrange, hidx] at hmul
  simpa using hmul.symm

/-- $B_2(\mathbb{R}\mathrm{P}^2, p_0)$ is finite. -/
theorem finite_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Finite (SurfaceBraidGroup CompactRealProjectivePlane p₀) :=
  Nat.finite_of_card_ne_zero (by simp)

/-- `Finite` instance on `SurfaceBraidGroup CompactRealProjectivePlane p₀`. -/
instance instFiniteCompactRealProjectivePlaneTwo
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Finite (SurfaceBraidGroup CompactRealProjectivePlane p₀) :=
  finite_compactRealProjectivePlane_two p₀

/-- $B_2(\mathbb{R}\mathrm{P}^2, p_0)$ is nontrivial. -/
instance instNontrivialCompactRealProjectivePlaneTwo
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    Nontrivial (SurfaceBraidGroup CompactRealProjectivePlane p₀) :=
  Finite.one_lt_card_iff_nontrivial.mp (by simp)

/-- **Non-left-orderability of $B_2(\mathbb{R}\mathrm{P}^2, p_0)$**: because
$B_2(\mathbb{R}\mathrm{P}^2, p_0)$ is finite of order $16$, it is not left-orderable. -/
theorem not_isLeftOrderable_compactRealProjectivePlane_two
    (p₀ : OrderedConfigurationSpace CompactRealProjectivePlane (Fin 2)) :
    ¬ Group.IsLeftOrderable (SurfaceBraidGroup CompactRealProjectivePlane p₀) :=
  not_isLeftOrderable_of_finite_nontrivial

end SurfaceBraidGroup

end RealProjectivePlaneTwo

end Topology

end

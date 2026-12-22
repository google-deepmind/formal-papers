module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeOneSummand

import PaperLib.Analysis.OperatorAlgebraClassification.CornerFactor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Central Carriers, Projection Cores, and the Corner-Center Theorem

This module develops central carriers and projection cores for concrete von Neumann algebras
`M : VonNeumannAlgebra H` on a complex Hilbert space `H`, proves Miers's core-free existence and
off-diagonal commutant lemmas, and establishes the corner-center theorem
$\mathcal{Z}(p M p) = \mathcal{Z}(M) p$ together with concrete base-case and sharpness witnesses.

## Main declarations

* `VonNeumannAlgebra.centralCarrier`, `VonNeumannAlgebra.isCentralStarProjection_centralCarrier`,
  `VonNeumannAlgebra.centralCarrier_mem_center`, `VonNeumannAlgebra.centralCarrier_mul_self`,
  `VonNeumannAlgebra.mul_centralCarrier_self`, `VonNeumannAlgebra.centralCarrier_le_of_mul_eq`,
  `VonNeumannAlgebra.centralCarrier_eq_projInfFamily`,
  `VonNeumannAlgebra.forall_mul_mul_eq_zero_iff_mul_centralCarrier`,
  `VonNeumannAlgebra.centralCarrier_zero`, `VonNeumannAlgebra.centralCarrier_one`,
  `VonNeumannAlgebra.centralCarrier_mul_proj_of_central`: central carrier of $a \in M$ and its
  algebraic and lattice characterizations.
* `VonNeumannAlgebra.projCore`, `VonNeumannAlgebra.isCentralStarProjection_projCore`,
  `VonNeumannAlgebra.projCore_projLe`,
  `VonNeumannAlgebra.projLe_projCore_of_isCentralStarProjection`,
  `VonNeumannAlgebra.projCore_eq_projSupFamily`,
  `VonNeumannAlgebra.projCore_le_of_mem_center_le`, `VonNeumannAlgebra.IsCoreFree`,
  `VonNeumannAlgebra.isCoreFree_iff_centralCarrier_one_sub`,
  `VonNeumannAlgebra.IsCoreFree.one_sub`: projection core $1 - c(1 - p)$ and core-free
  $*$-projections.
* `VonNeumannAlgebra.exists_proj_isCoreFree_centralCarrier_eq`,
  `VonNeumannAlgebra.exists_proj_ne_zero_isCoreFree_centralCarrier_one`,
  `VonNeumannAlgebra.mem_center_of_commute_offDiag`,
  `VonNeumannAlgebra.isCentralStarProjection_of_proj_mul_one_sub_eq_zero`: Miers's core-free and
  off-diagonal commutant lemmas.
* `VonNeumannAlgebra.exists_mem_center_mul_eq_of_commute_corner`: the corner-center theorem
  $\mathcal{Z}(p M p) = \mathcal{Z}(M) p$.
* `VonNeumannAlgebra.exists_proj_ne_zero_isCoreFree_centralCarrier_one_top_euclideanSpace_two`,
  `VonNeumannAlgebra.projCore_eq_self_of_diagVonNeumannAlgebra`,
  `VonNeumannAlgebra.not_exists_proj_ne_zero_isCoreFree_diagVonNeumannAlgebra`: base-case and
  sharpness witnesses on $\mathcal{B}(\mathbb{C}^2)$ and diagonal matrices.

## References

* Xiaofei Qi, Jinchuan Hou, *Strong skew commutativity preserving maps on von Neumann algebras*,
  arXiv:1204.1841 (2012) (source licensed under CC BY 3.0).
-/

public section

open scoped InnerProductSpace ComplexOrder
open TauCeti

namespace VonNeumannAlgebra

/-! ### Section 1: Central Carriers and Projection Cores -/

section CentralCarrierAndCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable abbrev orbitSubspace (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    Submodule ℂ H :=
  (Submodule.span ℂ {w : H | ∃ r ∈ M, ∃ v : H, r (a v) = w}).topologicalClosure

private lemma apply_mul_mem_orbitSubspace {M : VonNeumannAlgebra H} {a r : H →L[ℂ] H}
    (hr : r ∈ M) (v : H) : r (a v) ∈ orbitSubspace M a :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r, hr, v, rfl⟩)

private lemma apply_mem_orbitSubspace (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) (v : H) :
    a v ∈ orbitSubspace M a := by
  simpa using apply_mul_mem_orbitSubspace (one_mem M) v

private lemma commute_starProjection_of_invariant {U : Submodule ℂ H}
    [U.HasOrthogonalProjection] {y : H →L[ℂ] H}
    (hy : ∀ u ∈ U, y u ∈ U) (hsy : ∀ u ∈ U, (star y) u ∈ U) :
    y * U.starProjection = U.starProjection * y := by
  ext x
  change y (U.starProjection x) = U.starProjection (y x)
  have h1 : U.starProjection (y (U.starProjection x)) = y (U.starProjection x) :=
    U.starProjection_eq_self_iff.mpr (hy _ (U.starProjection_apply_mem x))
  have h2 : U.starProjection (y (x - U.starProjection x)) = 0 := by
    rw [U.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
    intro u hu
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
    exact (Submodule.mem_orthogonal U _).mp (U.sub_starProjection_mem_orthogonal x) _ (hsy u hu)
  have hsplit : y x = y (U.starProjection x) + y (x - U.starProjection x) := by
    rw [← map_add, add_sub_cancel]
  rw [hsplit, map_add, h1, h2, add_zero]

private lemma inv_orbitSubspace_of_mem (M : VonNeumannAlgebra H) (a : H →L[ℂ] H)
    {t : H →L[ℂ] H} (ht : t ∈ M) : ∀ u ∈ orbitSubspace M a, t u ∈ orbitSubspace M a := by
  have hle : orbitSubspace M a ≤ (orbitSubspace M a).comap t.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage t.continuous)
    rintro _ ⟨r, hr, v, rfl⟩
    change t (r (a v)) ∈ orbitSubspace M a
    rw [← mul_apply_eq_comp]
    exact apply_mul_mem_orbitSubspace (mul_mem ht hr) v
  exact fun u hu ↦ hle hu

private lemma starProjection_orbitSubspace_mem_commutant
    (M : VonNeumannAlgebra H) (a : H →L[ℂ] H) :
    (orbitSubspace M a).starProjection ∈ M.commutant := by
  rw [mem_commutant_iff]; intro t ht
  exact commute_starProjection_of_invariant
    (inv_orbitSubspace_of_mem M a ht) (inv_orbitSubspace_of_mem M a (star_mem ht))

private lemma inv_orbitSubspace_of_mem_commutant (M : VonNeumannAlgebra H)
    {a : H →L[ℂ] H} (ha : a ∈ M) {y : H →L[ℂ] H} (hy : y ∈ M.commutant) :
    ∀ u ∈ orbitSubspace M a, y u ∈ orbitSubspace M a := by
  have hle : orbitSubspace M a ≤ (orbitSubspace M a).comap y.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage y.continuous)
    rintro _ ⟨r, hr, v, rfl⟩
    change y (r (a v)) ∈ orbitSubspace M a
    have hyr : y * r = r * y := (mem_commutant_iff.mp hy r hr).symm
    have hya : y * a = a * y := (mem_commutant_iff.mp hy a ha).symm
    have hact : y (r (a v)) = r (a (y v)) := by
      simp only [← mul_apply_eq_comp]
      calc (y * r * a) v = ((y * r) * a) v := rfl
        _ = (r * (y * a)) v := by rw [hyr, mul_assoc]
        _ = (r * a * y) v := by rw [hya, mul_assoc]
    rw [hact]
    exact apply_mul_mem_orbitSubspace hr (y v)
  exact fun u hu ↦ hle hu

private lemma starProjection_orbitSubspace_mem
    (M : VonNeumannAlgebra H) {a : H →L[ℂ] H} (ha : a ∈ M) :
    (orbitSubspace M a).starProjection ∈ M := by
  nth_rw 1 [← M.commutant_commutant]
  rw [mem_commutant_iff]; intro y hy
  exact commute_starProjection_of_invariant
    (inv_orbitSubspace_of_mem_commutant M ha hy)
    (inv_orbitSubspace_of_mem_commutant M ha (star_mem hy))

variable {M : VonNeumannAlgebra H}

/-- The **central carrier** $c(a)$ of $a \in M$, defined as the orthogonal projection onto the
closed $M$-invariant subspace generated by $\{r(a v) : r \in M,\, v \in H\}$. -/
noncomputable def centralCarrier (a : M) : M :=
  ⟨(orbitSubspace M a.val).starProjection, starProjection_orbitSubspace_mem M a.property⟩

/-- Definitional unfolding of `VonNeumannAlgebra.centralCarrier`. -/
theorem centralCarrier_def (a : M) :
    ((centralCarrier a : M) : H →L[ℂ] H) =
      (Submodule.span ℂ
        {w : H | ∃ r ∈ M, ∃ v : H, r (a.val v) = w}).topologicalClosure.starProjection := by
  rfl

/-- The central carrier `centralCarrier a` is a central $*$-projection of `M`. -/
theorem isCentralStarProjection_centralCarrier (a : M) :
    StarProjection.IsCentralStarProjection (centralCarrier a) := by
  refine ⟨⟨Subtype.ext ?_, Subtype.ext ?_⟩, fun x ↦ Subtype.ext ?_⟩
  · rw [MulMemClass.coe_mul, centralCarrier_def]
    exact isStarProjection_starProjection.isIdempotentElem.eq
  · rw [StarMemClass.coe_star, centralCarrier_def]
    exact isStarProjection_starProjection.isSelfAdjoint.star_eq
  · exact mem_commutant_iff.mp (starProjection_orbitSubspace_mem_commutant M a.val)
      (x : H →L[ℂ] H) x.property

/-- The central carrier `centralCarrier a` lies in the center `M.center`. -/
theorem centralCarrier_mem_center (a : M) :
    ((centralCarrier a : M) : H →L[ℂ] H) ∈ M.center :=
  mem_center_iff.mpr
    ⟨(centralCarrier a).property, starProjection_orbitSubspace_mem_commutant M a.val⟩

/-- Left absorption of the central carrier: `centralCarrier a * a = a`. -/
@[simp]
theorem centralCarrier_mul_self (a : M) : centralCarrier a * a = a := by
  apply Subtype.ext; ext v
  change (orbitSubspace M a.val).starProjection (a.val v) = a.val v
  exact Submodule.starProjection_eq_self_iff.mpr (apply_mem_orbitSubspace M a.val v)

/-- Right absorption of the central carrier: `a * centralCarrier a = a`. -/
@[simp]
theorem mul_centralCarrier_self (a : M) : a * centralCarrier a = a := by
  rw [(isCentralStarProjection_centralCarrier a).mul_comm a, centralCarrier_mul_self]

/-- Minimality of the central carrier: any central $*$-projection $z \in M$ satisfying
$z a = a$ lies above `centralCarrier a`. -/
theorem centralCarrier_le_of_mul_eq {a z : M}
    (hz : StarProjection.IsCentralStarProjection z) (hza : z * a = a) :
    StarProjection.ProjLe (centralCarrier a) z := by
  rw [StarProjection.projLe_iff]
  have hle : orbitSubspace M a.val ≤ LinearMap.ker (1 - (z : H →L[ℂ] H)).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (1 - (z : H →L[ℂ] H)).isClosed_ker
    rintro _ ⟨r, hr, v, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply,
      one_apply_eq_self, sub_eq_zero]
    have hzr : (z : H →L[ℂ] H) * r = r * (z : H →L[ℂ] H) :=
      congrArg Subtype.val (hz.mul_comm ⟨r, hr⟩).symm
    have hza' : (z : H →L[ℂ] H) * a.val = a.val := congrArg Subtype.val hza
    have hcomp : ((z : H →L[ℂ] H) * r * a.val) v = (r * a.val) v := by rw [hzr, mul_assoc, hza']
    simpa only [mul_apply_eq_comp] using hcomp.symm
  have hzc : z * centralCarrier a = centralCarrier a := by
    apply Subtype.ext; ext x
    have hmem : (centralCarrier a : H →L[ℂ] H) x ∈ orbitSubspace M a.val := by
      rw [centralCarrier_def]
      exact Submodule.starProjection_apply_mem _ x
    have hker := LinearMap.mem_ker.mp (hle hmem)
    rw [ContinuousLinearMap.coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero] at hker
    exact hker.symm
  exact (hz.mul_comm (centralCarrier a)).trans hzc

/-- Lattice characterization of the central carrier: `centralCarrier a` is the projection infimum
over all central $*$-projections $z \in M$ satisfying $z a = a$. -/
theorem centralCarrier_eq_projInfFamily (a : M) :
    centralCarrier a =
      projInfFamily (fun z : {z : M // StarProjection.IsCentralStarProjection z ∧ z * a = a} ↦
        z.val) := by
  let I := {z : M // StarProjection.IsCentralStarProjection z ∧ z * a = a}
  let q : M := projInfFamily (fun z : I ↦ z.val)
  have hq_le : StarProjection.ProjLe q (centralCarrier a) := by
    let z₀ : I := ⟨centralCarrier a, isCentralStarProjection_centralCarrier a,
      centralCarrier_mul_self a⟩
    exact projLe_projInfFamily (fun z : I ↦ z.val) (fun z ↦ z.property.1.isStarProjection) z₀
  have hle_q : StarProjection.ProjLe (centralCarrier a) q := by
    have hsub : orbitSubspace M a.val ≤
        ⨅ z : I, (z.val : H →L[ℂ] H).range.topologicalClosure := by
      refine le_iInf fun z ↦ ?_
      have hzc : z.val * centralCarrier a = centralCarrier a :=
        (centralCarrier_le_of_mul_eq z.property.1 z.property.2).mul_eq_right
          (isCentralStarProjection_centralCarrier a).isStarProjection z.property.1.isStarProjection
      refine (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (ContinuousLinearMap.IsIdempotentElem.isClosed_range
          (isStarProjection_coe z.property.1.isStarProjection).isIdempotentElem)).trans
        (Submodule.le_topologicalClosure _)
      rintro u hu
      have hmem : u ∈ orbitSubspace M a.val :=
        Submodule.le_topologicalClosure _ (Submodule.subset_span hu)
      have hproj : (centralCarrier a : H →L[ℂ] H) u = u := by
        rw [centralCarrier_def]
        exact Submodule.starProjection_eq_self_iff.mpr hmem
      refine ⟨u, ?_⟩
      calc (z.val : H →L[ℂ] H) u = (z.val : H →L[ℂ] H) ((centralCarrier a : H →L[ℂ] H) u) := by
            rw [hproj]
        _ = (z.val * centralCarrier a : M).val u := (mul_apply_eq_comp _ _ u).symm
        _ = (centralCarrier a : H →L[ℂ] H) u := by rw [hzc]
        _ = u := hproj
    have instProj :=
      hasOrthogonalProjection_iInf (fun z : I ↦ (z.val : H →L[ℂ] H).range.topologicalClosure)
    have hproj := Submodule.projLe_starProjection_iff.mpr hsub
    rw [StarProjection.projLe_iff] at hproj ⊢
    apply Subtype.ext
    rw [MulMemClass.coe_mul, centralCarrier_def]
    change (orbitSubspace M a.val).starProjection * (q : H →L[ℂ] H) =
      (orbitSubspace M a.val).starProjection
    rw [projInfFamily_def]
    exact hproj
  exact StarProjection.ProjLe.antisymm (isCentralStarProjection_centralCarrier a).isStarProjection
    (isStarProjection_projInfFamily _) hle_q hq_le

/-- Annihilation characterization of the central carrier:
`(∀ r : M, x * r * a = 0) ↔ x * centralCarrier a = 0`. -/
theorem forall_mul_mul_eq_zero_iff_mul_centralCarrier {x a : M} :
    (∀ r : M, x * r * a = 0) ↔ x * centralCarrier a = 0 := by
  have hc_central := isCentralStarProjection_centralCarrier a
  refine ⟨fun h ↦ ?_, fun hx r ↦ ?_⟩
  · apply Subtype.ext; ext w
    have hker : orbitSubspace M a.val ≤ LinearMap.ker ((x : H →L[ℂ] H) : H →ₗ[ℂ] H) := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
        (x : H →L[ℂ] H).isClosed_ker
      rintro _ ⟨r, hr, v, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      simpa [mul_apply_eq_comp] using DFunLike.congr_fun (congrArg Subtype.val (h ⟨r, hr⟩)) v
    change (x : H →L[ℂ] H) ((centralCarrier a : H →L[ℂ] H) w) = 0
    rw [centralCarrier_def]
    exact LinearMap.mem_ker.mp (hker (Submodule.starProjection_apply_mem _ w))
  · calc x * r * a = x * r * (centralCarrier a * a) := by rw [centralCarrier_mul_self]
      _ = (x * centralCarrier a) * r * a := by
          rw [mul_assoc x r, ← mul_assoc r, hc_central.mul_comm r,
            mul_assoc (centralCarrier a), ← mul_assoc, ← mul_assoc]
      _ = 0 := by rw [hx, zero_mul, zero_mul]

/-- The central carrier of `0` is `0`. -/
@[simp]
theorem centralCarrier_zero (M : VonNeumannAlgebra H) : centralCarrier (0 : M) = 0 := by
  have hle : StarProjection.ProjLe (centralCarrier (0 : M)) (0 : M) :=
    centralCarrier_le_of_mul_eq StarProjection.isCentralStarProjection_zero (zero_mul 0)
  simpa [StarProjection.projLe_iff] using hle.symm

/-- The central carrier of `1` is `1`. -/
@[simp]
theorem centralCarrier_one (M : VonNeumannAlgebra H) : centralCarrier (1 : M) = 1 := by
  simpa using centralCarrier_mul_self (1 : M)

/-- Central-projection invariance of the central carrier: if $c \in M$ is a central
$*$-projection and $c(p) = 1$, then $c(c p) = c$. -/
theorem centralCarrier_mul_proj_of_central {c p : M}
    (hc : StarProjection.IsCentralStarProjection c) (hp : centralCarrier p = 1) :
    centralCarrier (c * p) = c := by
  have hle1 : StarProjection.ProjLe (centralCarrier (c * p)) c :=
    centralCarrier_le_of_mul_eq hc (by rw [← mul_assoc, hc.isStarProjection.isIdempotentElem.eq])
  have hle2 : StarProjection.ProjLe c (centralCarrier (c * p)) := by
    have hkill : (1 - centralCarrier (c * p)) * centralCarrier (c * p) = 0 := by
      rw [sub_mul, one_mul,
        (isCentralStarProjection_centralCarrier (c * p)).isStarProjection.isIdempotentElem.eq,
        sub_self]
    have hkill_r := forall_mul_mul_eq_zero_iff_mul_centralCarrier.mpr hkill
    have hkill_p : ∀ r : M, ((1 - centralCarrier (c * p)) * c) * r * p = 0 := fun r ↦ by
      calc ((1 - centralCarrier (c * p)) * c) * r * p
          = (1 - centralCarrier (c * p)) * (c * r) * p := by simp only [mul_assoc]
        _ = (1 - centralCarrier (c * p)) * r * (c * p) := by
            rw [← hc.mul_comm r, ← mul_assoc (1 - centralCarrier (c * p)) r c, mul_assoc]
        _ = 0 := hkill_r r
    have hkill_cp := forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp hkill_p
    rw [hp, mul_one, sub_mul, one_mul, sub_eq_zero] at hkill_cp
    rw [StarProjection.projLe_iff, (isCentralStarProjection_centralCarrier (c * p)).mul_comm c]
    exact hkill_cp.symm
  exact StarProjection.ProjLe.antisymm
    (isCentralStarProjection_centralCarrier (c * p)).isStarProjection
    hc.isStarProjection hle1 hle2

private lemma isCentralStarProjection_one_sub {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) :=
  ⟨hz.isStarProjection.one_sub, fun x ↦ by
    rw [mul_sub, sub_mul, mul_one, one_mul, hz.mul_comm x]⟩

/-- The **projection core** $p^\circ = 1 - c(1 - p)$ of $p \in M$, giving the largest central
$*$-projection dominated by $p$. -/
noncomputable def projCore (p : M) : M := 1 - centralCarrier (1 - p)

/-- Definitional unfolding of `VonNeumannAlgebra.projCore`. -/
theorem projCore_def (p : M) : projCore p = 1 - centralCarrier (1 - p) := by rfl

/-- The projection core `projCore p` is a central $*$-projection of `M`. -/
theorem isCentralStarProjection_projCore (p : M) :
    StarProjection.IsCentralStarProjection (projCore p) := by
  rw [projCore_def]
  exact isCentralStarProjection_one_sub (isCentralStarProjection_centralCarrier (1 - p))

/-- The projection core lies below `p`: `StarProjection.ProjLe (projCore p) p`. -/
theorem projCore_projLe (p : M) : StarProjection.ProjLe (projCore p) p := by
  rw [StarProjection.projLe_iff, projCore_def]
  have hmul : (1 - centralCarrier (1 - p)) * (1 - p) = 0 := by
    rw [sub_mul, one_mul, centralCarrier_mul_self (1 - p), sub_self]
  rw [mul_sub, mul_one, sub_eq_zero] at hmul
  exact hmul.symm

/-- Maximality of the projection core among central projections: if $z \in M$ is a central
$*$-projection with $z \le_{\mathrm{proj}} p$, then $z \le_{\mathrm{proj}} \mathrm{projCore}(p)$.
-/
theorem projLe_projCore_of_isCentralStarProjection {z p : M}
    (hz : StarProjection.IsCentralStarProjection z) (hzp : StarProjection.ProjLe z p) :
    StarProjection.ProjLe z (projCore p) := by
  have h1z : (1 - z) * (1 - p) = 1 - p := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hzp.mul_eq, sub_self, sub_zero]
  have hle := centralCarrier_le_of_mul_eq (isCentralStarProjection_one_sub hz) h1z
  rw [StarProjection.projLe_iff] at hle ⊢
  rw [mul_sub, mul_one] at hle
  rw [projCore_def, mul_sub, mul_one,
    (isCentralStarProjection_centralCarrier (1 - p)).mul_comm z, sub_eq_self.mp hle, sub_zero]

/-- Lattice characterization of the projection core: `projCore p` is the projection supremum
over all central $*$-projections $z \in M$ satisfying $z \le_{\mathrm{proj}} p$. -/
theorem projCore_eq_projSupFamily (p : M) :
    projCore p =
      projSupFamily (fun z : {z : M // StarProjection.IsCentralStarProjection z ∧
        StarProjection.ProjLe z p} ↦ z.val) := by
  let I := {w : M // StarProjection.IsCentralStarProjection w ∧ w * (1 - p) = 1 - p}
  let J := {z : M // StarProjection.IsCentralStarProjection z ∧ StarProjection.ProjLe z p}
  let e : I ≃ J :=
    { toFun := fun w ↦ ⟨1 - w.val, isCentralStarProjection_one_sub w.property.1, by
        rw [StarProjection.projLe_iff]
        have h : (1 - w.val) * (1 - p) = 0 := by rw [sub_mul, one_mul, w.property.2, sub_self]
        rw [mul_sub, mul_one, sub_eq_zero] at h; exact h.symm⟩
      invFun := fun z ↦ ⟨1 - z.val, isCentralStarProjection_one_sub z.property.1, by
        rw [sub_mul, one_mul, mul_sub, mul_one, z.property.2.mul_eq, sub_self, sub_zero]⟩
      left_inv := fun w ↦ Subtype.ext (sub_sub_cancel 1 w.val)
      right_inv := fun z ↦ Subtype.ext (sub_sub_cancel 1 z.val) }
  rw [projCore_def, centralCarrier_eq_projInfFamily (1 - p),
    one_sub_projInfFamily _ (fun w : I ↦ w.property.1.isStarProjection)]
  apply Subtype.ext; rw [projSupFamily_def, projSupFamily_def]
  congr 2
  exact Equiv.iSup_comp (g := fun z : J ↦ (z.val : H →L[ℂ] H).range.topologicalClosure) e

private lemma commute_of_mem_center {z : M} (hz : (z : H →L[ℂ] H) ∈ M.center) (x : M) :
    Commute z x :=
  Subtype.ext (mul_comm_of_mem_center hz x.property)

/-- $C^*$-order maximality of the projection core: if $p \in M$ is a $*$-projection and
$z \in \mathcal{Z}(M)$ is self-adjoint with $z \le p$ in the $C^*$-order on $M$, then
$z \le \mathrm{projCore}(p)$. -/
theorem projCore_le_of_mem_center_le {p z : M} (hp : IsStarProjection p)
    (hz : (z : H →L[ℂ] H) ∈ M.center) (hz_sa : IsSelfAdjoint z) (hzp : z ≤ p) :
    z ≤ projCore p := by
  let c := centralCarrier (1 - p)
  let q := projCore p
  have hq_proj := (isCentralStarProjection_projCore p).isStarProjection
  have hp_sub_z : 0 ≤ p - z := sub_nonneg.mpr hzp
  have hq_piece : q * z ≤ q := by
    have hconj : 0 ≤ star q * (p - z) * q := star_left_conjugate_nonneg hp_sub_z q
    have hcalc : star q * (p - z) * q = q - q * z := by
      calc star q * (p - z) * q = q * (p - z) * q := by rw [hq_proj.isSelfAdjoint.star_eq]
        _ = q * p * q - q * z * q := by rw [mul_sub, sub_mul]
        _ = q * q - z * (q * q) := by
            rw [show q * p = q from (projCore_projLe p).mul_eq,
              ← (commute_of_mem_center hz q).eq, mul_assoc]
        _ = q - q * z := by rw [hq_proj.isIdempotentElem.eq, (commute_of_mem_center hz q).eq]
    rwa [hcalc, sub_nonneg] at hconj
  have h1p_sa : star (1 - p) = 1 - p := hp.one_sub.isSelfAdjoint.star_eq
  have h1p_idem : (1 - p) * (1 - p) = 1 - p := hp.one_sub.isIdempotentElem.eq
  have hz_1p_nonpos : 0 ≤ -(z * (1 - p)) := by
    have hconj : 0 ≤ star (1 - p) * (p - z) * (1 - p) :=
      star_left_conjugate_nonneg hp_sub_z (1 - p)
    have h1p_p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
    have hcalc : star (1 - p) * (p - z) * (1 - p) = -(z * (1 - p)) := by
      calc star (1 - p) * (p - z) * (1 - p)
          = (1 - p) * (p - z) * (1 - p) := by rw [h1p_sa]
        _ = ((1 - p) * p - (1 - p) * z) * (1 - p) := by rw [mul_sub (1 - p) p z]
        _ = (1 - p) * p * (1 - p) - (1 - p) * z * (1 - p) := by rw [sub_mul]
        _ = -(z * ((1 - p) * (1 - p))) := by
            rw [h1p_p, zero_mul, zero_sub, ← (commute_of_mem_center hz (1 - p)).eq, mul_assoc]
        _ = -(z * (1 - p)) := by rw [h1p_idem]
    rwa [hcalc] at hconj
  have hzpos_comm : ∀ x : M, Commute (z⁺) x := fun x ↦ by
    rw [CFC.posPart_def]
    exact (commute_of_mem_center hz x).cfcₙ_real (·⁺)
  let s : M := CFC.sqrt (z⁺)
  have hs_comm : ∀ x : M, Commute s x := fun x ↦ (hzpos_comm x).cfcₙ_nnreal _
  have hs_sq : s * s = z⁺ := CFC.sqrt_mul_sqrt_self (z⁺) (CFC.posPart_nonneg z)
  have hs_sa : star s = s := (CFC.sqrt_nonneg (z⁺)).isSelfAdjoint.star_eq
  have hzpos_mul_z : z⁺ * z = z⁺ * z⁺ := by
    conv_lhs => rhs; rw [← CFC.posPart_sub_negPart z hz_sa]
    rw [mul_sub, CFC.posPart_mul_negPart z, sub_zero]
  have hzpos_sq_1p_nonpos : 0 ≤ -(z⁺ * z⁺ * (1 - p)) := by
    have hconj : 0 ≤ star s * (-(z * (1 - p))) * s :=
      star_left_conjugate_nonneg hz_1p_nonpos s
    have hcalc : star s * (-(z * (1 - p))) * s = -(z⁺ * z⁺ * (1 - p)) := by
      calc star s * (-(z * (1 - p))) * s
          = -(s * (z * (1 - p)) * s) := by rw [hs_sa, mul_neg, neg_mul]
        _ = -((s * s) * z * (1 - p)) := by
            rw [mul_assoc s (z * (1 - p)) s, ← (hs_comm (z * (1 - p))).eq,
              ← mul_assoc s s, ← mul_assoc (s * s)]
        _ = -(z⁺ * z * (1 - p)) := by rw [hs_sq]
        _ = -(z⁺ * z⁺ * (1 - p)) := by rw [hzpos_mul_z]
    rwa [hcalc] at hconj
  have hsq_pos : star (z⁺ * (1 - p)) * (z⁺ * (1 - p)) = z⁺ * z⁺ * (1 - p) := by
    have hcomm := (hzpos_comm (1 - p)).eq
    calc star (z⁺ * (1 - p)) * (z⁺ * (1 - p))
        = (1 - p) * z⁺ * (z⁺ * (1 - p)) := by
            rw [star_mul, h1p_sa, (CFC.posPart_nonneg z).isSelfAdjoint.star_eq]
      _ = z⁺ * (1 - p) * (z⁺ * (1 - p)) := by rw [hcomm]
      _ = z⁺ * ((1 - p) * z⁺) * (1 - p) := by rw [← mul_assoc, mul_assoc z⁺]
      _ = z⁺ * (z⁺ * (1 - p)) * (1 - p) := by rw [← hcomm]
      _ = z⁺ * z⁺ * ((1 - p) * (1 - p)) := by rw [mul_assoc, mul_assoc, ← mul_assoc z⁺ z⁺]
      _ = z⁺ * z⁺ * (1 - p) := by rw [h1p_idem]
  have hzpos_1p_eq : z⁺ * (1 - p) = 0 := by
    have hstar : star (z⁺ * (1 - p)) * (z⁺ * (1 - p)) = 0 :=
      hsq_pos.trans (le_antisymm (neg_nonneg.mp hzpos_sq_1p_nonpos)
        (hsq_pos ▸ star_mul_self_nonneg (z⁺ * (1 - p))))
    have hn : ‖z⁺ * (1 - p)‖ * ‖z⁺ * (1 - p)‖ = 0 := by
      rw [← CStarRing.norm_star_mul_self, hstar, norm_zero]
    exact norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  have hzpos_c : z⁺ * c = 0 :=
    forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      rw [(hzpos_comm r).eq, mul_assoc r, hzpos_1p_eq, mul_zero]
  have hc_comm : ∀ x : M, c * x = x * c := fun x ↦
    ((isCentralStarProjection_centralCarrier (1 - p)).mul_comm x).symm
  have hc_piece : c * z ≤ 0 := by
    have hcz_eq : c * z = -(c * z⁻) := by
      calc c * z = c * (z⁺ - z⁻) := by
              conv_lhs => rhs; rw [← CFC.posPart_sub_negPart z hz_sa]
        _ = c * z⁺ - c * z⁻ := mul_sub c (z⁺) (z⁻)
        _ = -(c * z⁻) := by rw [hc_comm (z⁺), hzpos_c, zero_sub]
    rw [hcz_eq, neg_nonpos]
    let t : M := CFC.sqrt (z⁻)
    have hsq : star (c * t) * (c * t) = c * z⁻ := by
      have hc_sa : star c = c :=
        (isCentralStarProjection_centralCarrier (1 - p)).isStarProjection.isSelfAdjoint.star_eq
      have hc_idem : c * c = c :=
        (isCentralStarProjection_centralCarrier (1 - p)).isStarProjection.isIdempotentElem.eq
      calc star (c * t) * (c * t)
          = t * c * (c * t) := by
              rw [star_mul, hc_sa, (CFC.sqrt_nonneg (z⁻)).isSelfAdjoint.star_eq]
        _ = ((c * t) * c) * t := by rw [← mul_assoc (t * c) c t, ← hc_comm t]
        _ = (c * c) * (t * t) := by
            rw [mul_assoc c t c, ← hc_comm t, ← mul_assoc c c t, mul_assoc (c * c)]
        _ = c * z⁻ := by rw [hc_idem, CFC.sqrt_mul_sqrt_self (z⁻) (CFC.negPart_nonneg z)]
    exact hsq ▸ star_mul_self_nonneg (c * t)
  calc z = (q + c) * z := by
        have hqc : q + c = 1 := by simp [q, c, projCore_def]
        rw [hqc, one_mul]
    _ = q * z + c * z := add_mul q c z
    _ ≤ q + 0 := add_le_add hq_piece hc_piece
    _ = q := add_zero q

/-- A $*$-projection $p \in M$ is **core-free** if $\mathrm{projCore}(p) = 0$. -/
def IsCoreFree (p : M) : Prop :=
  IsStarProjection p ∧ projCore p = 0

/-- Definitional unfolding of `VonNeumannAlgebra.IsCoreFree`. -/
theorem isCoreFree_def (p : M) :
    IsCoreFree p = (IsStarProjection p ∧ projCore p = 0) := by rfl

/-- Characterization of `VonNeumannAlgebra.IsCoreFree`. -/
@[simp, grind =]
theorem isCoreFree_iff {p : M} :
    IsCoreFree p ↔ IsStarProjection p ∧ projCore p = 0 := by rfl

/-- Characterization of `IsCoreFree p` via the central carrier of $1 - p$. -/
theorem isCoreFree_iff_centralCarrier_one_sub {p : M} :
    IsCoreFree p ↔ IsStarProjection p ∧ centralCarrier (1 - p) = 1 := by
  rw [isCoreFree_iff, projCore_def, sub_eq_zero, eq_comm]

/-- A core-free element is a $*$-projection. -/
theorem IsCoreFree.isStarProjection {p : M} (hp : IsCoreFree p) : IsStarProjection p := hp.1

/-- A core-free element has zero projection core. -/
theorem IsCoreFree.projCore_eq_zero {p : M} (hp : IsCoreFree p) : projCore p = 0 := hp.2

/-- Complement of a core-free $*$-projection with central carrier $1$ is core-free. -/
theorem IsCoreFree.one_sub {p : M} (hp : IsCoreFree p) (hc : centralCarrier p = 1) :
    IsCoreFree (1 - p) := by
  refine ⟨hp.1.one_sub, ?_⟩
  rw [projCore_def, sub_sub_cancel, hc, sub_self]

end CentralCarrierAndCore

/-! ### Section 2: Miers's Core-Free and Off-Diagonal Commutant Lemmas -/

section MiersLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- **Miers's core-free existence lemma:** if `M` has no Type $\mathrm{I}_1$ central summand,
then every central $*$-projection $c \in M$ is the central carrier of a core-free $*$-projection
$p \in M$. -/
theorem exists_proj_isCoreFree_centralCarrier_eq (hM : ¬ M.HasTypeIOneCentralSummand)
    {c : M} (hc : StarProjection.IsCentralStarProjection c) :
    ∃ p : M, IsCoreFree p ∧ centralCarrier p = c := by
  obtain ⟨e, he, h1, h2⟩ :=
    exists_proj_peirce_nondegenerate_of_not_hasTypeIOneCentralSummand hM
  have hce : centralCarrier e = 1 := by
    have hkill : (1 - centralCarrier e) * centralCarrier e = 0 := by
      rw [sub_mul, one_mul,
        (isCentralStarProjection_centralCarrier e).isStarProjection.isIdempotentElem.eq, sub_self]
    exact (sub_eq_zero.mp (h1 _ (forall_mul_mul_eq_zero_iff_mul_centralCarrier.mpr hkill))).symm
  refine ⟨c * e, ?_, centralCarrier_mul_proj_of_central hc hce⟩
  rw [isCoreFree_iff_centralCarrier_one_sub]
  refine ⟨hc.isStarProjection_mul he, ?_⟩
  let x : M := 1 - centralCarrier (1 - c * e)
  have hx_kill : ∀ r : M, x * r * (1 - c * e) = 0 :=
    forall_mul_mul_eq_zero_iff_mul_centralCarrier.mpr <| by
      dsimp only [x]
      rw [sub_mul, one_mul,
        (isCentralStarProjection_centralCarrier (1 - c * e)).isStarProjection.isIdempotentElem.eq,
        sub_self]
  have hc_idem : c * c = c := hc.isStarProjection.isIdempotentElem.eq
  have hx_1c : x * (1 - c) = 0 := by
    have h1c := hx_kill (1 - c)
    have hmul : (1 - c) * (1 - c * e) = 1 - c := by
      rw [mul_sub, mul_one, ← mul_assoc, sub_mul, one_mul, hc_idem, sub_self, zero_mul, sub_zero]
    rwa [mul_assoc, hmul] at h1c
  have hx_c : x * c = 0 := by
    refine h2 (x * c) fun r ↦ ?_
    have hrc := hx_kill r
    have hmul : c * (1 - e) = (1 - c * e) * c := by
      rw [mul_sub, sub_mul, mul_one, one_mul, mul_assoc c e c, hc.mul_comm e,
        ← mul_assoc c c e, hc_idem]
    calc (x * c) * r * (1 - e) = x * r * (c * (1 - e)) := by
          rw [mul_assoc x c r, ← hc.mul_comm r, ← mul_assoc x r c,
            mul_assoc (x * r) c (1 - e)]
      _ = (x * r * (1 - c * e)) * c := by rw [hmul, ← mul_assoc]
      _ = 0 := by rw [hrc, zero_mul]
  have hx0 : x = 0 := by
    calc x = x * ((1 - c) + c) := by rw [sub_add_cancel, mul_one]
      _ = x * (1 - c) + x * c := mul_add x (1 - c) c
      _ = 0 := by rw [hx_1c, hx_c, add_zero]
  exact (sub_eq_zero.mp hx0).symm

/-- On a nontrivial Hilbert space, if `M` has no Type $\mathrm{I}_1$ central summand, then `M`
contains a nonzero core-free $*$-projection of central carrier `1`. -/
theorem exists_proj_ne_zero_isCoreFree_centralCarrier_one [Nontrivial H]
    (hM : ¬ M.HasTypeIOneCentralSummand) :
    ∃ p : M, p ≠ 0 ∧ IsCoreFree p ∧ centralCarrier p = 1 := by
  obtain ⟨p, hp_cf, hp_cc⟩ :=
    exists_proj_isCoreFree_centralCarrier_eq hM StarProjection.isCentralStarProjection_one
  refine ⟨p, fun hp0 ↦ ?_, hp_cf, hp_cc⟩
  rw [hp0, centralCarrier_zero] at hp_cc
  exact zero_ne_one (congrArg Subtype.val hp_cc)

/-- **Miers's off-diagonal commutant lemma:** if $p, q \in M$ are complementary $*$-projections
with equal central carriers and $t \in M$ commutes with every $p x q$ and $q x p$ ($x \in M$),
then $t \in \mathcal{Z}(M)$. -/
theorem mem_center_of_commute_offDiag {p q t : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p + q = 1) (hc : centralCarrier p = centralCarrier q)
    (hpxq : ∀ x : M, t * (p * x * q) = (p * x * q) * t)
    (hqxp : ∀ x : M, t * (q * x * p) = (q * x * p) * t) :
    (t : H →L[ℂ] H) ∈ M.center := by
  have hq_eq : q = 1 - p := eq_sub_of_add_eq' hpq
  have hp_mul_q : p * q = 0 := by rw [hq_eq, mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self]
  have hq_mul_p : q * p = 0 := by rw [hq_eq, sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self]
  have hcp1 : centralCarrier p = 1 := by
    calc centralCarrier p = centralCarrier p * (p + q) := by rw [hpq, mul_one]
      _ = centralCarrier p * p + centralCarrier q * q := by rw [mul_add, hc]
      _ = 1 := by rw [centralCarrier_mul_self, centralCarrier_mul_self, hpq]
  have hcq1 : centralCarrier q = 1 := hc.symm.trans hcp1
  have hoff_kill : ∀ {a b : M}, a * b = 0 → centralCarrier a = 1 →
      (∀ x : M, t * (b * x * a) = (b * x * a) * t) → a * t * b = 0 := fun {a b} hab hca hcomm ↦ by
    have h0 := forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun x ↦ by
      calc (a * t * b) * x * a = a * (t * (b * x * a)) := by simp only [mul_assoc]
        _ = (a * b) * x * a * t := by rw [hcomm x]; simp only [mul_assoc]
        _ = 0 := by rw [hab, zero_mul, zero_mul, zero_mul]
    rwa [hca, mul_one] at h0
  have hqtp : q * t * p = 0 := hoff_kill hq_mul_p hcq1 hpxq
  have hptq : p * t * q = 0 := hoff_kill hp_mul_q hcp1 hqxp
  have hpt : p * t = t * p := by
    have h1 : p * t = p * t * p := by
      calc p * t = p * t * (p + q) := by rw [hpq, mul_one]
        _ = p * t * p := by rw [mul_add, hptq, add_zero]
    have h2 : t * p = p * t * p := by
      calc t * p = (p + q) * t * p := by rw [hpq, one_mul]
        _ = p * t * p := by rw [add_mul, add_mul, hqtp, add_zero]
    exact h1.trans h2.symm
  have hqt : q * t = t * q := by rw [hq_eq, sub_mul, mul_sub, one_mul, mul_one, hpt]
  have hdiag_comm : ∀ {p' q' : M}, IsStarProjection p' → centralCarrier q' = 1 → p' * t = t * p' →
      (∀ x : M, t * (p' * x * q') = (p' * x * q') * t) →
      ∀ y : M, (p' * t * p') * (p' * y * p') = (p' * y * p') * (p' * t * p') := by
    intro p' q' hp' hcq' hp't h_off y
    have ht1 : p' * t * p' = p' * t := by
      rw [mul_assoc, ← hp't, ← mul_assoc, hp'.isIdempotentElem.eq]
    have ht2 : p' * t * p' = t * p' := ht1.trans hp't
    have hpp : ∀ u : M, p' * (p' * u) = p' * u := fun u ↦ by
      rw [← mul_assoc, hp'.isIdempotentElem.eq]
    have h0 : ((p' * t * p') * (p' * y * p') - (p' * y * p') * (p' * t * p')) *
        centralCarrier q' = 0 :=
      forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun x ↦ by
        have hL : ((p' * t * p') * (p' * y * p')) * x * q' =
            p' * ((p' * (y * p' * x) * q') * t) := by
          rw [ht1, ← h_off (y * p' * x)]; simp only [mul_assoc]
        have hR : ((p' * y * p') * (p' * t * p')) * x * q' =
            p' * ((p' * (y * p' * x) * q') * t) := by
          calc ((p' * y * p') * (p' * t * p')) * x * q'
              = (p' * y * p') * (t * (p' * x * q')) := by rw [ht2]; simp only [mul_assoc]
            _ = (p' * y * p') * ((p' * x * q') * t) := by rw [h_off x]
            _ = p' * ((p' * (y * p' * x) * q') * t) := by simp only [mul_assoc, hpp]
        rw [sub_mul, sub_mul, hL, hR, sub_self]
    rwa [hcq', mul_one, sub_eq_zero] at h0
  let t₁₁ := p * t * p
  let t₂₂ := q * t * q
  have ht_decomp : t = t₁₁ + t₂₂ := by
    calc t = (p + q) * t * (p + q) := by rw [hpq, one_mul, mul_one]
      _ = t₁₁ + t₂₂ := by
          simp only [t₁₁, t₂₂, add_mul, mul_add, hptq, hqtp, add_zero, zero_add]
  have ht₁₁_comm := hdiag_comm hp hcq1 hpt hpxq
  have ht₂₂_comm := hdiag_comm hq hcp1 hqt hqxp
  have ht_comm : ∀ y : M, y * t = t * y := fun y ↦ by
    have h_p : t * (p * y * p) = (p * y * p) * t := by
      have hz1 : t₂₂ * (p * y * p) = 0 := by
        dsimp only [t₂₂]; simp only [mul_assoc]
        rw [← mul_assoc q p, hq_mul_p, zero_mul, mul_zero, mul_zero]
      have hz2 : (p * y * p) * t₂₂ = 0 := by
        dsimp only [t₂₂]; simp only [mul_assoc]
        rw [← mul_assoc p q, hp_mul_q, zero_mul, mul_zero, mul_zero]
      rw [ht_decomp, add_mul, mul_add, hz1, hz2, add_zero, add_zero, ht₁₁_comm y]
    have h_q : t * (q * y * q) = (q * y * q) * t := by
      have hz1 : t₁₁ * (q * y * q) = 0 := by
        dsimp only [t₁₁]; simp only [mul_assoc]
        rw [← mul_assoc p q, hp_mul_q, zero_mul, mul_zero, mul_zero]
      have hz2 : (q * y * q) * t₁₁ = 0 := by
        dsimp only [t₁₁]; simp only [mul_assoc]
        rw [← mul_assoc q p, hq_mul_p, zero_mul, mul_zero, mul_zero]
      rw [ht_decomp, add_mul, mul_add, hz1, hz2, zero_add, zero_add, ht₂₂_comm y]
    calc y * t = ((p + q) * y * (p + q)) * t := by rw [hpq, one_mul, mul_one]
      _ = ((p * y * p + p * y * q) + (q * y * p + q * y * q)) * t := by
          simp only [add_mul, mul_add]; abel
      _ = t * ((p * y * p + p * y * q) + (q * y * p + q * y * q)) := by
          simp only [add_mul, mul_add, h_p, hpxq y, hqxp y, h_q]
      _ = t * y := by
          have hy : (p * y * p + p * y * q) + (q * y * p + q * y * q) = y := by
            calc (p * y * p + p * y * q) + (q * y * p + q * y * q)
                = (p + q) * y * (p + q) := by simp only [add_mul, mul_add]; abel
              _ = y := by rw [hpq, one_mul, mul_one]
          rw [hy]
  exact mem_center_iff.mpr ⟨t.property, mem_commutant_iff.mpr fun y hy ↦
    congrArg Subtype.val (ht_comm ⟨y, hy⟩)⟩

/-- **Corner off-diagonal annihilation claim:** if $p \in M$ is a $*$-projection satisfying
$p a (1 - p) = 0$ for every $a \in M$, then $p$ is a central $*$-projection of $M$. -/
theorem isCentralStarProjection_of_proj_mul_one_sub_eq_zero {p : M} (hp : IsStarProjection p)
    (h : ∀ a : M, p * a * (1 - p) = 0) :
    StarProjection.IsCentralStarProjection p := by
  refine ⟨hp, fun a ↦ ?_⟩
  have h1 : p * a = p * a * p := sub_eq_zero.mp (by simpa [mul_sub] using h a)
  have h2 : a * p = p * a * p := by
    have hs := congrArg star (h (star a))
    simp only [star_mul, star_star, star_zero, hp.isSelfAdjoint.star_eq,
      hp.one_sub.isSelfAdjoint.star_eq, mul_assoc] at hs
    exact sub_eq_zero.mp (by simpa [sub_mul, mul_assoc] using hs)
  exact h2.trans h1.symm

end MiersLemmas

/-! ### Section 3: The Corner-Center Theorem -/

section CornerCenter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma exists_corner_sqrt_complement {p s : M} (hp : IsStarProjection p)
    (hs_p : s * p = s) (hs_comm : ∀ x : M, s * (p * x * p) = (p * x * p) * s) :
    ∃ r : M, p * r = r ∧ (∀ x : M, r * (p * x * p) = (p * x * p) * r) ∧
      star s * s + star r * r = ((‖s‖ ^ 2 : ℝ) : ℂ) • p := by
  let d : M := algebraMap ℝ M (‖s‖ ^ 2) * p - star s * s
  have hp_sa : star p = p := hp.isSelfAdjoint.star_eq
  have hp_idem : p * p = p := hp.isIdempotentElem.eq
  have hps_star : p * star s = star s := by
    simpa [star_mul, hp_sa] using congrArg star hs_p
  have hd_nn : 0 ≤ d := by
    have h0 : 0 ≤ algebraMap ℝ M (‖s‖ ^ 2) - star s * s :=
      sub_nonneg.mpr (CStarAlgebra.star_mul_le_algebraMap_norm_sq s)
    have hconj := star_left_conjugate_nonneg h0 p
    have hcalc : star p * (algebraMap ℝ M (‖s‖ ^ 2) - star s * s) * p = d := by
      calc star p * (algebraMap ℝ M (‖s‖ ^ 2) - star s * s) * p
          = (p * algebraMap ℝ M (‖s‖ ^ 2) - p * (star s * s)) * p := by
              rw [hp_sa, mul_sub]
        _ = (p * algebraMap ℝ M (‖s‖ ^ 2)) * p - (p * star s) * (s * p) := by
              rw [sub_mul, ← mul_assoc p (star s) s, mul_assoc (p * star s) s p]
        _ = algebraMap ℝ M (‖s‖ ^ 2) * (p * p) - star s * s := by
              rw [← (Algebra.commute_algebraMap_left (‖s‖ ^ 2) p).eq, mul_assoc,
                hps_star, hs_p]
        _ = d := by rw [hp_idem]
    rwa [hcalc] at hconj
  have h1p_p : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp_idem, sub_self]
  have hp_1p : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp_idem, sub_self]
  have hd_left : (1 - p) * d = 0 := by
    have h1p_star : (1 - p) * star s = 0 := by rw [sub_mul, one_mul, hps_star, sub_self]
    rw [mul_sub, ← mul_assoc (1 - p),
      ← (Algebra.commute_algebraMap_left (‖s‖ ^ 2) (1 - p)).eq, mul_assoc, h1p_p, mul_zero,
      ← mul_assoc (1 - p), h1p_star, zero_mul, sub_self]
  have hd_right : d * (1 - p) = 0 := by
    have hs_1p : s * (1 - p) = 0 := by rw [mul_sub, mul_one, hs_p, sub_self]
    rw [sub_mul, mul_assoc (algebraMap ℝ M (‖s‖ ^ 2)), hp_1p, mul_zero,
      mul_assoc (star s), hs_1p, mul_zero, sub_self]
  have hd_comm : ∀ x : M, Commute d (p * x * p) := fun x ↦ by
    have hstar_comm : star s * (p * x * p) = (p * x * p) * star s := by
      have h0 := congrArg star (hs_comm (star x))
      simp only [star_mul, star_star, hp_sa, mul_assoc] at h0
      simpa only [mul_assoc] using h0.symm
    have hp_comm : Commute p (p * x * p) := by
      rw [commute_iff_eq, ← mul_assoc p (p * x) p, ← mul_assoc p p x, hp_idem,
        mul_assoc (p * x) p p, hp_idem]
    exact ((Algebra.commute_algebraMap_left (‖s‖ ^ 2) (p * x * p)).mul_left hp_comm).sub_left
      (Commute.mul_left hstar_comm (hs_comm x))
  let r : M := CFC.sqrt d
  have hr_sa : star r = r := (CFC.sqrt_nonneg d).isSelfAdjoint.star_eq
  have hr_sq : r * r = d := CFC.sqrt_mul_sqrt_self d hd_nn
  have hr_1p_comm : Commute r (1 - p) :=
    (show Commute d (1 - p) from hd_right.trans hd_left.symm).cfcₙ_nnreal _
  have hstar_1pr : star ((1 - p) * r) * ((1 - p) * r) = 0 := by
    calc star ((1 - p) * r) * ((1 - p) * r)
        = (r * (1 - p)) * ((1 - p) * r) := by
            rw [star_mul, hr_sa, hp.one_sub.isSelfAdjoint.star_eq]
      _ = r * ((1 - p) * (1 - p)) * r := by simp only [mul_assoc]
      _ = (1 - p) * (r * r) := by
            rw [hp.one_sub.isIdempotentElem.eq, hr_1p_comm.eq, mul_assoc]
      _ = (1 - p) * d := by rw [hr_sq]
      _ = 0 := hd_left
  have hn : ‖(1 - p) * r‖ * ‖(1 - p) * r‖ = 0 := by
    rw [← CStarRing.norm_star_mul_self, hstar_1pr, norm_zero]
  have h1p_r : (1 - p) * r = 0 := norm_eq_zero.mp (mul_self_eq_zero.mp hn)
  refine ⟨r, (sub_eq_zero.mp (by rwa [sub_mul, one_mul] at h1p_r)).symm,
    fun x ↦ ((hd_comm x).cfcₙ_nnreal _).eq, ?_⟩
  rw [hr_sa, hr_sq, add_sub_cancel, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
    ← IsScalarTower.algebraMap_smul ℂ (‖s‖ ^ 2) p, Complex.coe_algebraMap]

private lemma corner_orbit_norm_bound {p s r : M} (hp : IsStarProjection p)
    (hp_s : p * s = s) (hp_r : p * r = r)
    (hs_comm : ∀ x : M, s * (p * x * p) = (p * x * p) * s)
    (hr_comm : ∀ x : M, r * (p * x * p) = (p * x * p) * r) {C : ℝ} (hC : 0 ≤ C)
    (hsum_sq : star s * s + star r * r = ((C ^ 2 : ℝ) : ℂ) • p) (f : (M × H) →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (s.val (p.val av.2))) f‖ ≤
      C * ‖Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (p.val av.2)) f‖ := by
  let c₀ : ℂ := ((C ^ 2 : ℝ) : ℂ)
  let Φ := Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (p.val av.2))
  let Ψs := Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (s.val (p.val av.2)))
  let Ψr := Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (r.val (p.val av.2)))
  have hp' : IsStarProjection (p : H →L[ℂ] H) := isStarProjection_coe hp
  have hinner_pair : ∀ (i j : M × H),
      ⟪i.1.val (s.val (p.val i.2)), j.1.val (s.val (p.val j.2))⟫_ℂ +
        ⟪i.1.val (r.val (p.val i.2)), j.1.val (r.val (p.val j.2))⟫_ℂ =
      c₀ * ⟪i.1.val (p.val i.2), j.1.val (p.val j.2)⟫_ℂ := fun i j ↦ by
    let y : M := star i.1 * j.1
    have hterm : ∀ {u : M} (hpu : p * u = u) (hcu : u * (p * y * p) = (p * y * p) * u),
        ⟪i.1.val (u.val (p.val i.2)), j.1.val (u.val (p.val j.2))⟫_ℂ =
          ⟪p.val i.2, ((star u * u) * (p * y * p)).val (p.val j.2)⟫_ℂ := fun {u} hpu hcu ↦ by
      have hstar_pu : star u * p = star u := by
        simpa [star_mul, hp.isSelfAdjoint.star_eq] using congrArg star hpu
      have hprod : star u * y * u = (star u * u) * (p * y * p) := by
        calc star u * y * u = (star u * p) * y * (p * u) := by rw [hstar_pu, hpu]
          _ = star u * ((p * y * p) * u) := by simp only [mul_assoc]
          _ = (star u * u) * (p * y * p) := by rw [← hcu]; simp only [mul_assoc]
      rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
      change _ = ⟪p.val i.2, ((star u * u) * (p * y * p)).val (p.val j.2)⟫_ℂ
      rw [← hprod]; rfl
    rw [hterm hp_s (hs_comm y), hterm hp_r (hr_comm y), ← inner_add_right]
    have h1 : (star s * s) * (p * y * p) + (star r * r) * (p * y * p) = c₀ • (p * y * p) := by
      rw [← add_mul, hsum_sq, smul_mul_assoc, ← mul_assoc p (p * y) p, ← mul_assoc p p y,
        hp.isIdempotentElem.eq]
    rw [show ((star s * s) * (p * y * p)).val (p.val j.2) +
        ((star r * r) * (p * y * p)).val (p.val j.2) =
        ((c₀ • (p * y * p) : M).val) (p.val j.2) from
      DFunLike.congr_fun (congrArg Subtype.val h1) (p.val j.2)]
    rw [SetLike.val_smul, smul_apply, inner_smul_right]
    congr 1
    have hpj : p.val (p.val j.2) = p.val j.2 := by
      simpa [mul_apply_eq_comp] using
        DFunLike.congr_fun (congrArg Subtype.val hp.isIdempotentElem.eq) j.2
    have hpi : p.val (p.val i.2) = p.val i.2 := by
      simpa [mul_apply_eq_comp] using
        DFunLike.congr_fun (congrArg Subtype.val hp.isIdempotentElem.eq) i.2
    calc ⟪p.val i.2, (p * y * p).val (p.val j.2)⟫_ℂ
        = ⟪p.val i.2, p.val (y.val (p.val (p.val j.2)))⟫_ℂ := rfl
      _ = ⟪(star p.val) (p.val i.2), y.val (p.val j.2)⟫_ℂ := by
          rw [hpj, ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪p.val i.2, y.val (p.val j.2)⟫_ℂ := by rw [hp'.isSelfAdjoint.star_eq, hpi]
      _ = ⟪i.1.val (p.val i.2), j.1.val (p.val j.2)⟫_ℂ := by
          change ⟪p.val i.2, (star i.1.val * j.1.val) (p.val j.2)⟫_ℂ = _
          rw [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
            ContinuousLinearMap.adjoint_inner_right]
  have hinner_sum : ∀ (g : M × H → H),
      ⟪Finsupp.linearCombination ℂ g f, Finsupp.linearCombination ℂ g f⟫_ℂ =
        ∑ i ∈ f.support, ∑ j ∈ f.support, star (f i) * f j * ⟪g i, g j⟫_ℂ := fun g ↦ by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply]; ring
  have hid : ⟪Ψs f, Ψs f⟫_ℂ + ⟪Ψr f, Ψr f⟫_ℂ = c₀ * ⟪Φ f, Φ f⟫_ℂ := by
    rw [hinner_sum, hinner_sum, hinner_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_add, hinner_pair i j]; ring
  have hid_re := congrArg Complex.re hid
  simp only [Complex.add_re, inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap,
    ← Complex.ofReal_pow, Complex.ofReal_re, c₀, ← Complex.ofReal_mul] at hid_re
  have hsq : ‖Ψs f‖ ^ 2 ≤ (C * ‖Φ f‖) ^ 2 := by
    rw [mul_pow, ← hid_re]; exact le_add_of_nonneg_right (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp hsq

/-- **Corner-center theorem ($\mathcal{Z}(p M p) = \mathcal{Z}(M) p$):** for every
$*$-projection $p \in M$ and every $s \in M$ with $p s p = s$ that commutes with $p x p$ for all
$x \in M$, there exists $z \in M$ with $z \in \mathcal{Z}(M)$, $z p = s$, $z c(p) = z$, and
`IsSelfAdjoint s → IsSelfAdjoint z`. -/
theorem exists_mem_center_mul_eq_of_commute_corner {p s : M} (hp : IsStarProjection p)
    (hs_corner : p * s * p = s) (hs_comm : ∀ x : M, s * (p * x * p) = (p * x * p) * s) :
    ∃ z : M, (z : H →L[ℂ] H) ∈ M.center ∧ z * p = s ∧ z * centralCarrier p = z ∧
      (IsSelfAdjoint s → IsSelfAdjoint z) := by
  classical
  have hp_s : p * s = s := by
    calc p * s = p * (p * s * p) := by rw [hs_corner]
      _ = (p * p) * s * p := by simp only [mul_assoc]
      _ = s := by rw [hp.isIdempotentElem.eq, hs_corner]
  have hs_p : s * p = s := by rw [← hs_corner, mul_assoc (p * s), hp.isIdempotentElem.eq]
  obtain ⟨r, hp_r, hr_comm, hsum_sq⟩ := exists_corner_sqrt_complement hp hs_p hs_comm
  let Φ := Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (p.val av.2))
  let Ψs := Finsupp.linearCombination ℂ (fun av : M × H ↦ av.1.val (s.val (p.val av.2)))
  have hnorm_bound : ∀ f : (M × H) →₀ ℂ, ‖Ψs f‖ ≤ ‖s‖ * ‖Φ f‖ :=
    corner_orbit_norm_bound hp hp_s hp_r hs_comm hr_comm (norm_nonneg s) hsum_sq
  let U₀ : Submodule ℂ H := Submodule.span ℂ {w : H | ∃ r ∈ M, ∃ v : H, r (p.val v) = w}
  have hrange : LinearMap.range Φ = U₀ := by
    rw [Finsupp.range_linearCombination]; congr 1; ext w
    exact ⟨fun ⟨⟨r, v⟩, hw⟩ ↦ ⟨r, r.property, v, hw⟩, fun ⟨r, hr, v, hw⟩ ↦ ⟨⟨⟨r, hr⟩, v⟩, hw⟩⟩
  have hker : LinearMap.ker Φ ≤ LinearMap.ker Ψs := fun f hf ↦ by
    rw [LinearMap.mem_ker] at hf ⊢
    have h0 := hnorm_bound f
    rw [hf, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  let T_lin : LinearMap.range Φ →ₗ[ℂ] H :=
    ((LinearMap.ker Φ).liftQ Ψs hker).comp Φ.quotKerEquivRange.symm.toLinearMap
  have hT_lin_Φ : ∀ f : (M × H) →₀ ℂ,
      T_lin ⟨Φ f, LinearMap.mem_range_self Φ f⟩ = Ψs f := fun f ↦ by
    dsimp only [T_lin, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    have hq : Φ.quotKerEquivRange.symm ⟨Φ f, LinearMap.mem_range_self Φ f⟩ =
        Submodule.Quotient.mk f := by
      apply Φ.quotKerEquivRange.injective
      rw [Φ.quotKerEquivRange.apply_symm_apply]; rfl
    rw [hq, Submodule.liftQ_apply]
  let T₀ : LinearMap.range Φ →L[ℂ] H := T_lin.mkContinuous ‖s‖ fun u ↦ by
    obtain ⟨f, hf⟩ := u.property
    have hu : u = ⟨Φ f, LinearMap.mem_range_self Φ f⟩ := Subtype.ext hf.symm
    rw [hu, hT_lin_Φ f]
    exact hnorm_bound f
  let K₀ : Submodule ℂ H := orbitSubspace M p.val
  let e : LinearMap.range Φ →L[ℂ] K₀ :=
    (LinearMap.range Φ).subtypeL.codRestrict K₀ fun u ↦
      Submodule.le_topologicalClosure _ (by change ↑u ∈ U₀; rw [← hrange]; exact u.property)
  have he_dense : DenseRange e := by
    rw [denseRange_iff_closure_range, Set.eq_univ_iff_forall]
    intro ⟨x, hx⟩
    have hx' : x ∈ closure (U₀ : Set H) := by
      change x ∈ (U₀.topologicalClosure : Set H) at hx
      simpa only [Submodule.topologicalClosure_coe] using hx
    rw [Metric.mem_closure_iff] at hx' ⊢
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := hx' ε hε
    have hy' : y ∈ LinearMap.range Φ := by rw [hrange]; exact hy
    exact ⟨e ⟨y, hy'⟩, ⟨⟨y, hy'⟩, rfl⟩, hxy⟩
  have he_unif : IsUniformInducing e :=
    (Isometry.of_dist_eq (f := e) fun _ _ ↦ rfl).isUniformInducing
  let z₀ : H →L[ℂ] H := (ContinuousLinearMap.extend T₀ e).comp K₀.orthogonalProjectionOnto
  have hz₀_gen : ∀ (A : M) (v : H), z₀ (A.val (p.val v)) = A.val (s.val (p.val v)) := fun A v ↦ by
    let f : (M × H) →₀ ℂ := Finsupp.single (A, v) 1
    have hΦ : Φ f = A.val (p.val v) := by simp [Φ, f]
    have hΨ : Ψs f = A.val (s.val (p.val v)) := by simp [Ψs, f]
    let u : LinearMap.range Φ := ⟨Φ f, LinearMap.mem_range_self Φ f⟩
    have hproj : K₀.orthogonalProjectionOnto (A.val (p.val v)) = e u := by
      apply Subtype.ext
      change K₀.starProjection (A.val (p.val v)) = Φ f
      rw [hΦ, Submodule.starProjection_eq_self_iff.mpr (apply_mul_mem_orbitSubspace A.property v)]
    change (ContinuousLinearMap.extend T₀ e) (K₀.orthogonalProjectionOnto (A.val (p.val v))) = _
    rw [hproj, ContinuousLinearMap.extend_eq T₀ he_dense he_unif u]
    change T_lin u = _; rw [hT_lin_Φ f, hΨ]
  have hcomm_of_gen : ∀ (Y : H →L[ℂ] H),
      Y * K₀.starProjection = K₀.starProjection * Y →
      (∀ (A : M) (v : H), Y (z₀ (A.val (p.val v))) = z₀ (Y (A.val (p.val v)))) →
      Y * z₀ = z₀ * Y := fun Y hYK hYgen ↦ by
    have hU : ∀ u ∈ K₀, Y (z₀ u) = z₀ (Y u) := fun u hu ↦ by
      have hle : K₀ ≤ LinearMap.ker (Y.comp z₀ - z₀.comp Y).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
          (Y.comp z₀ - z₀.comp Y).isClosed_ker
        rintro _ ⟨A, hA, v, rfl⟩
        simpa [LinearMap.mem_ker, sub_eq_zero] using hYgen ⟨A, hA⟩ v
      simpa [LinearMap.mem_ker, sub_eq_zero] using hle hu
    have hker_proj : ∀ w : H, K₀.starProjection w = 0 → z₀ w = 0 := fun w hw ↦ by
      have hw0 : K₀.orthogonalProjectionOnto w = 0 := Subtype.ext hw
      change (ContinuousLinearMap.extend T₀ e) (K₀.orthogonalProjectionOnto w) = 0
      rw [hw0, map_zero]
    ext x
    have hsplit : x = K₀.starProjection x + (x - K₀.starProjection x) := (add_sub_cancel _ _).symm
    have h1 := hU _ (K₀.starProjection_apply_mem x)
    have hperp : K₀.starProjection (x - K₀.starProjection x) = 0 := by
      have hk := (isStarProjection_starProjection :
        IsStarProjection K₀.starProjection).isIdempotentElem.eq
      rw [map_sub, ← mul_apply_eq_comp K₀.starProjection K₀.starProjection x, hk, sub_self]
    have hYperp : K₀.starProjection (Y (x - K₀.starProjection x)) = 0 := by
      have hc := DFunLike.congr_fun hYK (x - K₀.starProjection x)
      change Y (K₀.starProjection (x - K₀.starProjection x)) =
        K₀.starProjection (Y (x - K₀.starProjection x)) at hc
      rw [← hc, hperp, map_zero]
    have h2 : Y (z₀ (x - K₀.starProjection x)) = z₀ (Y (x - K₀.starProjection x)) := by
      rw [hker_proj _ hperp, hker_proj _ hYperp, map_zero]
    calc (Y * z₀) x = Y (z₀ (K₀.starProjection x + (x - K₀.starProjection x))) := by
          rw [← hsplit]; rfl
      _ = z₀ (Y (K₀.starProjection x + (x - K₀.starProjection x))) := by
          rw [map_add, map_add, h1, h2, ← map_add, ← map_add]
      _ = (z₀ * Y) x := by rw [← hsplit]; rfl
  have hz₀_comm_M : z₀ ∈ M.commutant := by
    rw [mem_commutant_iff]; intro B hB
    have hBK : B * K₀.starProjection = K₀.starProjection * B :=
      mem_commutant_iff.mp (starProjection_orbitSubspace_mem_commutant M p.val) B hB
    refine hcomm_of_gen B hBK fun A v ↦ ?_
    rw [hz₀_gen A v, ← mul_apply_eq_comp B A.val (s.val (p.val v)),
      ← mul_apply_eq_comp B A.val (p.val v)]
    exact (hz₀_gen (⟨B, hB⟩ * A) v).symm
  have hz₀_mem : z₀ ∈ M := by
    rw [← M.commutant_commutant, mem_commutant_iff]; intro T hT
    have hTK : T * K₀.starProjection = K₀.starProjection * T :=
      (mem_commutant_iff.mp hT K₀.starProjection
          (starProjection_orbitSubspace_mem M p.property)).symm
    refine hcomm_of_gen T hTK fun A v ↦ ?_
    have hTA := (mem_commutant_iff.mp hT A.val A.property).symm
    have hTs := (mem_commutant_iff.mp hT s.val s.property).symm
    have hTp := (mem_commutant_iff.mp hT p.val p.property).symm
    rw [hz₀_gen A v]
    calc T (A.val (s.val (p.val v))) = A.val (s.val (p.val (T v))) := by
          simp only [← mul_apply_eq_comp]
          congr 1
          calc T * (A.val * (s.val * p.val)) = (T * A.val) * (s.val * p.val) :=
              (mul_assoc _ _ _).symm
            _ = A.val * (T * s.val) * p.val := by rw [hTA]; simp only [mul_assoc]
            _ = A.val * s.val * (T * p.val) := by rw [hTs]; simp only [mul_assoc]
            _ = A.val * (s.val * (p.val * T)) := by rw [hTp]; simp only [mul_assoc]
      _ = z₀ (A.val (p.val (T v))) := (hz₀_gen A (T v)).symm
      _ = z₀ (T (A.val (p.val v))) := by
          congr 1; simp only [← mul_apply_eq_comp]
          congr 1
          calc A.val * (p.val * T) = A.val * (T * p.val) := by rw [hTp]
            _ = (A.val * T) * p.val := (mul_assoc _ _ _).symm
            _ = T * (A.val * p.val) := by rw [← hTA, mul_assoc]
  let z : M := ⟨z₀, hz₀_mem⟩
  have hz_center : (z : H →L[ℂ] H) ∈ M.center := mem_center_iff.mpr ⟨hz₀_mem, hz₀_comm_M⟩
  have hz_p : z * p = s := by
    apply Subtype.ext; ext v
    have h1 := hz₀_gen 1 v
    change z₀ (p.val v) = s.val (p.val v) at h1
    rw [MulMemClass.coe_mul, mul_apply_eq_comp]
    change z₀ (p.val v) = s.val v
    rw [h1]
    exact DFunLike.congr_fun (congrArg Subtype.val hs_p) v
  have hz_c : z * centralCarrier p = z := by
    apply Subtype.ext; ext x
    change z₀ ((centralCarrier p : H →L[ℂ] H) x) = z₀ x
    rw [centralCarrier_def]
    change (ContinuousLinearMap.extend T₀ e)
      (K₀.orthogonalProjectionOnto (K₀.starProjection x)) =
      (ContinuousLinearMap.extend T₀ e) (K₀.orthogonalProjectionOnto x)
    congr 1; apply Subtype.ext
    change K₀.starProjection (K₀.starProjection x) = K₀.starProjection x
    have hk := (isStarProjection_starProjection :
      IsStarProjection K₀.starProjection).isIdempotentElem.eq
    rw [← mul_apply_eq_comp, hk]
  refine ⟨z, hz_center, hz_p, hz_c, fun hs_sa ↦ ?_⟩
  let w : M := star z - z
  have hstar_z_center : ((star z : M) : H →L[ℂ] H) ∈ M.center := by
    refine mem_center_iff.mpr ⟨(star z).property, mem_commutant_iff.mpr fun y hy ↦ ?_⟩
    have h1 := congrArg star (mul_comm_of_mem_center hz_center (star_mem hy))
    simpa [star_mul, star_star] using h1
  have hw_center : (w : H →L[ℂ] H) ∈ M.center :=
    M.center.sub_mem hstar_z_center hz_center
  have hw_p : w * p = 0 := by
    have hsz : star z * p = s := by
      have h0 := congrArg star hz_p
      simpa [star_mul, hp.isSelfAdjoint.star_eq, hs_sa.star_eq,
        (commute_of_mem_center hz_center p).eq] using h0
    dsimp only [w]; rw [sub_mul, hsz, hz_p, sub_self]
  have hw_c : w * centralCarrier p = 0 :=
    forall_mul_mul_eq_zero_iff_mul_centralCarrier.mp fun r ↦ by
      rw [(commute_of_mem_center hw_center r).eq, mul_assoc, hw_p, mul_zero]
  have hwc_eq : w * centralCarrier p = w := by
    have hszc : star z * centralCarrier p = star z := by
      have hc_sa :=
        (isCentralStarProjection_centralCarrier p).isStarProjection.isSelfAdjoint.star_eq
      have h0 := congrArg star hz_c
      simpa [star_mul, hc_sa, (commute_of_mem_center hz_center (centralCarrier p)).eq] using h0
    dsimp only [w]; rw [sub_mul, hszc, hz_c]
  exact sub_eq_zero.mp (hwc_eq.symm.trans hw_c)

end CornerCenter

/-! ### Section 4: Concrete Base-Case and Sharpness Witnesses -/

section ConcreteWitnesses

private noncomputable def coordMatrixUnit (i j : Fin 2) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) j).comp
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 2 ↦ ℂ)).toContinuousLinearMap).smulRight
    (PiLp.single 2 i (1 : ℂ))

@[simp]
private lemma coordMatrixUnit_apply (i j : Fin 2) (v : EuclideanSpace ℂ (Fin 2)) :
    coordMatrixUnit i j v = v j • PiLp.single 2 i (1 : ℂ) := by rfl

private lemma eq_zero_or_one_of_central_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (hH : ∃ v : H, v ≠ 0)
    {z : (⊤ : VonNeumannAlgebra H)} (hz : StarProjection.IsCentralStarProjection z) :
    z = 0 ∨ z = 1 := by
  have hz_bot : (z : H →L[ℂ] H) ∈ (⊥ : VonNeumannAlgebra H) := by
    rw [← center_top, mem_center_iff]
    refine ⟨mem_top, mem_commutant_iff.mpr fun g _ ↦ ?_⟩
    simpa only [MulMemClass.coe_mul] using congrArg Subtype.val (hz.mul_comm ⟨g, mem_top⟩)
  obtain ⟨k, hk⟩ := mem_bot.mp hz_bot
  have hsq : k ^ 2 • (1 : H →L[ℂ] H) = k • (1 : H →L[ℂ] H) := by
    have h0 := congrArg Subtype.val hz.isStarProjection.isIdempotentElem.eq
    rwa [MulMemClass.coe_mul, ← hk, Algebra.algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one,
      ← sq] at h0
  obtain ⟨v, hv⟩ := hH
  have hv_eq : (k ^ 2 - k) • v = 0 := by
    have h0 := DFunLike.congr_fun hsq v
    simp only [smul_apply, one_apply_eq_self, sub_smul] at h0 ⊢
    exact sub_eq_zero.mpr h0
  rcases smul_eq_zero.mp hv_eq with hk0 | hv0
  · rcases mul_eq_zero.mp (by linear_combination hk0 : k * (k - 1) = 0) with rfl | h1
    · left; exact Subtype.ext (by simp [← hk])
    · right; have hk1 : k = 1 := eq_of_sub_eq_zero h1
      exact Subtype.ext (by simpa [hk1] using hk.symm)
  · exact absurd hv0 hv

/-- Positive witness: `⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))` admits a nonzero
core-free $*$-projection (`e₀₀`) with central carrier `1`. -/
theorem exists_proj_ne_zero_isCoreFree_centralCarrier_one_top_euclideanSpace_two :
    ∃ p : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
      p ≠ 0 ∧ IsCoreFree p ∧ centralCarrier p = 1 := by
  have hH : ∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 :=
    ⟨PiLp.single 2 (0 : Fin 2) (1 : ℂ), fun h ↦ by
      have h0 := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0) h; simp at h0⟩
  let e₀₀ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) := ⟨coordMatrixUnit 0 0, mem_top⟩
  have he_proj : IsStarProjection e₀₀ := by
    refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
    · ext v i
      change coordMatrixUnit 0 0 (coordMatrixUnit 0 0 v) i = coordMatrixUnit 0 0 v i
      simp only [coordMatrixUnit_apply, PiLp.smul_apply, smul_eq_mul]
      fin_cases i <;> simp
    · rw [StarMemClass.coe_star, ContinuousLinearMap.star_eq_adjoint, eq_comm,
        ContinuousLinearMap.eq_adjoint_iff]
      intro x y
      simp [e₀₀, PiLp.inner_apply]
  have he_ne : e₀₀ ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 0)
      (DFunLike.congr_fun (congrArg Subtype.val h0) (PiLp.single 2 0 1))
    simp [e₀₀] at hv
  have he_cf : IsCoreFree e₀₀ := by
    refine ⟨he_proj, ?_⟩
    rcases eq_zero_or_one_of_central_top hH (isCentralStarProjection_projCore e₀₀) with h0 | h1
    · exact h0
    · exfalso
      have hle := (projCore_projLe e₀₀).mul_eq
      rw [h1, one_mul] at hle
      have hv := congrArg (fun w : EuclideanSpace ℂ (Fin 2) ↦ w 1)
        (DFunLike.congr_fun (congrArg Subtype.val hle) (PiLp.single 2 1 1))
      simp [e₀₀] at hv
  have he_cc : centralCarrier e₀₀ = 1 := by
    rcases eq_zero_or_one_of_central_top hH (isCentralStarProjection_centralCarrier e₀₀) with
      h0 | h1
    · exfalso; apply he_ne
      have hm := centralCarrier_mul_self e₀₀
      rw [h0, zero_mul] at hm
      exact hm.symm
    · exact h1
  exact ⟨e₀₀, he_ne, he_cf, he_cc⟩

/-- Sharpness witness: in `diagVonNeumannAlgebra`, every $*$-projection equals its own projection
core (`projCore p = p`). -/
theorem projCore_eq_self_of_diagVonNeumannAlgebra {p : diagVonNeumannAlgebra}
    (hp : IsStarProjection p) : projCore p = p := by
  have hp_central : StarProjection.IsCentralStarProjection p :=
    ⟨hp, fun x ↦ Subtype.ext (mul_comm_of_mem_diagVonNeumannAlgebra x.property p.property)⟩
  exact StarProjection.ProjLe.antisymm (isCentralStarProjection_projCore p).isStarProjection hp
    (projCore_projLe p) (projLe_projCore_of_isCentralStarProjection hp_central
      (StarProjection.projLe_refl hp))

/-- Sharpness witness: `diagVonNeumannAlgebra` (which has a Type $\mathrm{I}_1$ central summand)
contains no nonzero core-free projection. -/
theorem not_exists_proj_ne_zero_isCoreFree_diagVonNeumannAlgebra :
    ¬ ∃ p : diagVonNeumannAlgebra, p ≠ 0 ∧ IsCoreFree p := by
  rintro ⟨p, hp0, hp_cf⟩
  apply hp0
  rw [← projCore_eq_self_of_diagVonNeumannAlgebra hp_cf.isStarProjection, hp_cf.projCore_eq_zero]

end ConcreteWitnesses

end VonNeumannAlgebra

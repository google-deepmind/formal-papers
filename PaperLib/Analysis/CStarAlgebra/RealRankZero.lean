module

public import PaperLib.Analysis.CStarAlgebra.Hereditary
public import PaperLib.Analysis.CStarAlgebra.PureState
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.CStarAlgebra.Quotient

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.TwoSidedIdeal.BigOperators
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.GapInverse
import TauCeti.Analysis.CStarAlgebra.SelfAdjointSpectrumInterval

/-!
# Real Rank Zero, Primitive Ideal Space, and Topological Dimension Zero

This module develops two fundamental structural invariants of (possibly non-unital) complex
$C^*$-algebras:

1. **Real rank zero** (`CStarAlgebra.HasRealRankZero`, Brown–Pedersen 1991): density of invertible
   self-adjoint elements among all self-adjoint elements of `Unitization ℂ A`, together with its
   unital characterization, $*$-isomorphism invariance, permanence under surjective
   $*$-homomorphisms, quotients, projection corners $p A p$ (via Schur complements), and binary
   products, as well as positive witnesses ($\mathbb{C}$, $\mathrm{M}_n(\mathbb{C})$) and negative
   witnesses ($C(\mathbb{T}, D)$ and $C([0, 1], D)$ for any nontrivial unital $D$).
2. **Primitive ideal space and topological dimension zero** (`CStarAlgebra.IsPrimitiveIdeal`,
   `CStarAlgebra.PrimIdealSpace`, `CStarAlgebra.HasTopologicalDimensionZero`, Pasnicu–Rørdam 2007):
   kernels of topologically irreducible $*$-representations equipped with the Jacobson hull-kernel
   topology, the $T_0$ separation axiom, $*$-isomorphism homeomorphism invariance, identification
   $\mathrm{Prim}(C(X, \mathbb{C})) \simeq_t X$ for compact Hausdorff $X$, and positive/negative
   witnesses for having a basis of compact-open sets.

## Main declarations

- `CStarAlgebra.HasRealRankZero`, `CStarAlgebra.hasRealRankZero_def`,
  `CStarAlgebra.hasRealRankZero_iff`, `CStarAlgebra.hasRealRankZero_iff_unital`,
  `StarAlgEquiv.hasRealRankZero_iff`, `CStarAlgebra.HasRealRankZero.of_surjective`,
  `CStarAlgebra.HasRealRankZero.quotient`, `CStarAlgebra.HasRealRankZero.corner`,
  `CStarAlgebra.hasRealRankZero_prod_iff`, `CStarAlgebra.hasRealRankZero_complex`,
  `CStarAlgebra.hasRealRankZero_cstarMatrix`,
  `CStarAlgebra.not_hasRealRankZero_continuousMap_unitInterval`,
  `CStarAlgebra.not_hasRealRankZero_continuousMap_circle`.
- `CStarAlgebra.IsPrimitiveIdeal`, `CStarAlgebra.isPrimitiveIdeal_def`,
  `CStarAlgebra.isPrimitiveIdeal_iff`, `CStarAlgebra.IsPrimitiveIdeal.isClosed`,
  `CStarAlgebra.IsPrimitiveIdeal.ne_top`, `CStarAlgebra.IsPrimitiveIdeal.le_or_le_of_inf_le`,
  `CStarAlgebra.PrimIdealSpace`, `CStarAlgebra.primOpen`,
  `CStarAlgebra.instTopologicalSpacePrimIdealSpace`, `CStarAlgebra.instT0SpacePrimIdealSpace`,
  `CStarAlgebra.HasTopologicalDimensionZero`, `CStarAlgebra.hasTopologicalDimensionZero_def`,
  `CStarAlgebra.hasTopologicalDimensionZero_iff`, `StarAlgEquiv.primIdealSpaceHomeomorph`,
  `StarAlgEquiv.hasTopologicalDimensionZero_iff`,
  `CStarAlgebra.hasTopologicalDimensionZero_of_finite_primIdealSpace`,
  `CStarAlgebra.hasTopologicalDimensionZero_of_subsingleton_primIdealSpace`,
  `CStarAlgebra.hasTopologicalDimensionZero_complex`,
  `CStarAlgebra.hasTopologicalDimensionZero_cstarMatrix`,
  `CStarAlgebra.hasTopologicalDimensionZero_complex_prod`,
  `CStarAlgebra.primIdealSpaceContinuousMapHomeomorph`,
  `CStarAlgebra.not_hasTopologicalDimensionZero_continuousMap_unitInterval`,
  `CStarAlgebra.not_hasTopologicalDimensionZero_continuousMap_circle`.
-/

@[expose] public section

open Filter Topology TopologicalSpace
open scoped CStarAlgebra ComplexOrder

namespace CStarAlgebra

/-! ### Section 1: Real Rank Zero -/

section RealRankZero

/-- A (possibly non-unital) complex $C^*$-algebra `A` has **real rank zero** (Brown–Pedersen) if
the invertible self-adjoint elements of `Unitization ℂ A` are norm-dense in the self-adjoint
elements of `Unitization ℂ A`. -/
def HasRealRankZero (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ x : Unitization ℂ A, IsSelfAdjoint x → ∀ ε : ℝ, 0 < ε →
    ∃ y : Unitization ℂ A, IsSelfAdjoint y ∧ IsUnit y ∧ ‖y - x‖ < ε

/-- Definitional equality for `CStarAlgebra.HasRealRankZero`. -/
theorem hasRealRankZero_def (A : Type*) [NonUnitalCStarAlgebra A] :
    HasRealRankZero A =
      (∀ x : Unitization ℂ A, IsSelfAdjoint x → ∀ ε : ℝ, 0 < ε →
        ∃ y : Unitization ℂ A, IsSelfAdjoint y ∧ IsUnit y ∧ ‖y - x‖ < ε) := rfl

/-- Characterization of `CStarAlgebra.HasRealRankZero` by density of invertible self-adjoint
elements in `Unitization ℂ A`. -/
@[simp, grind =]
theorem hasRealRankZero_iff (A : Type*) [NonUnitalCStarAlgebra A] :
    HasRealRankZero A ↔
      ∀ x : Unitization ℂ A, IsSelfAdjoint x → ∀ ε : ℝ, 0 < ε →
        ∃ y : Unitization ℂ A, IsSelfAdjoint y ∧ IsUnit y ∧ ‖y - x‖ < ε := Iff.rfl

private def unitizationSplitEquiv (A : Type*) [CStarAlgebra A] :
    Unitization ℂ A ≃⋆ₐ[ℂ] ℂ × A where
  toFun x := (x.fst, x.fst • (1 : A) + x.snd)
  invFun p := Unitization.inl p.1 + ((p.2 - p.1 • (1 : A) : A) : Unitization ℂ A)
  left_inv x := Unitization.ext (by simp) (by simp)
  right_inv p := Prod.ext (by simp) (by simp)
  map_mul' x y := Prod.ext (by simp [Unitization.fst_mul]) <| by
    simp only [Prod.snd_mul, Unitization.fst_mul, Unitization.snd_mul, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add, smul_smul]
    rw [mul_comm y.fst x.fst]; abel
  map_add' x y := Prod.ext (by simp) <| by
    simp only [Prod.snd_add, Unitization.fst_add, Unitization.snd_add, add_smul]; abel
  map_smul' c x := Prod.ext (by simp) <| by
    simp only [Prod.smul_snd, Unitization.fst_smul, Unitization.snd_smul, smul_add, smul_smul,
      smul_eq_mul]
  map_star' x := Prod.ext (by simp) <| by
    simp only [Prod.snd_star, Unitization.fst_star, Unitization.snd_star, star_add, star_smul,
      star_one]

private lemma exists_isSelfAdjoint_isUnit_complex_near {z : ℂ} (hz : IsSelfAdjoint z)
    {ε : ℝ} (hε : 0 < ε) : ∃ w : ℂ, IsSelfAdjoint w ∧ IsUnit w ∧ ‖w - z‖ < ε := by
  by_cases h0 : z = 0
  · exact ⟨((ε / 2 : ℝ) : ℂ), by simp [IsSelfAdjoint],
      isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (half_pos hε).ne'), by
        rw [h0, sub_zero, Complex.norm_real, Real.norm_of_nonneg (half_pos hε).le]
        exact half_lt_self hε⟩
  · exact ⟨z, hz, isUnit_iff_ne_zero.mpr h0, by simpa using hε⟩

/-- **Unital characterization of real rank zero:** a unital complex $C^*$-algebra `A` has real
rank zero if and only if invertible self-adjoint elements of `A` are norm-dense in the
self-adjoint elements of `A`. -/
theorem hasRealRankZero_iff_unital (A : Type*) [CStarAlgebra A] :
    HasRealRankZero A ↔
      ∀ a : A, IsSelfAdjoint a → ∀ ε : ℝ, 0 < ε →
        ∃ b : A, IsSelfAdjoint b ∧ IsUnit b ∧ ‖b - a‖ < ε := by
  let e := unitizationSplitEquiv A
  have he_iso : Isometry e := StarAlgEquiv.isometry e
  constructor
  · intro hA a ha ε hε
    have hx_sa : IsSelfAdjoint (e.symm (0, a)) :=
      (show IsSelfAdjoint ((0 : ℂ), a) from Prod.ext (by simp) ha).map e.symm
    obtain ⟨y, hy_sa, hy_unit, hy_dist⟩ := hA (e.symm (0, a)) hx_sa ε hε
    refine ⟨(e y).2, congrArg Prod.snd (hy_sa.map e), (Prod.isUnit_iff.mp (hy_unit.map e)).2, ?_⟩
    have hnorm : ‖e y - ((0 : ℂ), a)‖ < ε := by
      have hdist := he_iso.dist_eq y (e.symm (0, a))
      rw [e.apply_symm_apply, dist_eq_norm, dist_eq_norm] at hdist
      exact hdist.symm ▸ hy_dist
    exact (norm_snd_le (e y - ((0 : ℂ), a))).trans_lt hnorm
  · intro hA x hx ε hε
    have hex_sa : IsSelfAdjoint (e x) := hx.map e
    obtain ⟨w, hw_sa, hw_unit, hw_dist⟩ :=
      exists_isSelfAdjoint_isUnit_complex_near (congrArg Prod.fst hex_sa) hε
    obtain ⟨b, hb_sa, hb_unit, hb_dist⟩ := hA (e x).2 (congrArg Prod.snd hex_sa) ε hε
    let p : ℂ × A := (w, b)
    refine ⟨e.symm p, (show IsSelfAdjoint p from Prod.ext hw_sa hb_sa).map e.symm,
      (Prod.isUnit_iff.mpr ⟨hw_unit, hb_unit⟩).map e.symm, ?_⟩
    have hdist : ‖e.symm p - x‖ = ‖p - e x‖ := by
      have h := he_iso.dist_eq (e.symm p) x
      rw [e.apply_symm_apply, dist_eq_norm, dist_eq_norm] at h; exact h.symm
    rw [hdist, Prod.norm_def]; exact max_lt hw_dist hb_dist

private def unitizationStarAlgEquiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    Unitization ℂ A ≃⋆ₐ[ℂ] Unitization ℂ B :=
  StarAlgEquiv.ofStarAlgHom
    (Unitization.starMap e.toNonUnitalStarAlgHom)
    (Unitization.starMap e.symm.toNonUnitalStarAlgHom)
    (StarAlgHom.ext fun x ↦ Unitization.ext
      (by simp [Unitization.algebraMap_eq_inl]) (by simp [Unitization.algebraMap_eq_inl]))
    (StarAlgHom.ext fun x ↦ Unitization.ext
      (by simp [Unitization.algebraMap_eq_inl]) (by simp [Unitization.algebraMap_eq_inl]))

private theorem hasRealRankZero_of_equiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (hA : HasRealRankZero A) :
    HasRealRankZero B := by
  let E := unitizationStarAlgEquiv e
  have hE_iso : Isometry E := StarAlgEquiv.isometry E
  intro x hx ε hε
  obtain ⟨y, hy_sa, hy_unit, hy_dist⟩ := hA (E.symm x) (hx.map E.symm) ε hε
  refine ⟨E y, hy_sa.map E, hy_unit.map E, ?_⟩
  have hnorm : ‖E y - x‖ = ‖y - E.symm x‖ := by
    simpa [dist_eq_norm, E.apply_symm_apply] using hE_iso.dist_eq y (E.symm x)
  exact hnorm.symm ▸ hy_dist

/-- Real rank zero is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.hasRealRankZero_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasRealRankZero A ↔ HasRealRankZero B :=
  ⟨hasRealRankZero_of_equiv e, hasRealRankZero_of_equiv e.symm⟩

/-- Real rank zero passes to every surjective $*$-homomorphic image. -/
theorem HasRealRankZero.of_surjective {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] {π : A →⋆ₙₐ[ℂ] B} (hπ : Function.Surjective π)
    (hA : HasRealRankZero A) : HasRealRankZero B := by
  let piU : Unitization ℂ A →⋆ₐ[ℂ] Unitization ℂ B := Unitization.starMap π
  intro y hy ε hε
  obtain ⟨a, ha⟩ := hπ y.snd
  let x₀ : Unitization ℂ A := Unitization.inl y.fst + (a : Unitization ℂ A)
  have hx₀ : piU x₀ = y := Unitization.ext
    (by simp [piU, x₀, Unitization.algebraMap_eq_inl])
    (by simp [piU, x₀, Unitization.algebraMap_eq_inl, ha])
  let x : Unitization ℂ A := (2⁻¹ : ℂ) • (x₀ + star x₀)
  have hx_sa : IsSelfAdjoint x := by
    rw [IsSelfAdjoint, star_smul, star_add, star_star, add_comm]; simp [x]
  have hπx : piU x = y := by
    rw [map_smul, map_add, map_star, hx₀, hy.star_eq, ← two_smul ℂ y, smul_smul]; norm_num
  obtain ⟨x', hx'_sa, hx'_unit, hx'_dist⟩ := hA x hx_sa ε hε
  refine ⟨piU x', hx'_sa.map piU, hx'_unit.map piU, ?_⟩
  rw [← hπx, ← map_sub]
  exact (NonUnitalStarAlgHom.norm_apply_le piU.toNonUnitalStarAlgHom (x' - x)).trans_lt hx'_dist

/-- Real rank zero passes to quotients `A ⧸ I` by any norm-closed two-sided ideal `I`. -/
theorem HasRealRankZero.quotient {A : Type*} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (hA : HasRealRankZero A) :
    HasRealRankZero (A ⧸ I) :=
  hA.of_surjective (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I)

private lemma norm_le_one_of_isStarProjection {B : Type*} [NonUnitalCStarAlgebra B]
    {p : B} (hp : IsStarProjection p) : ‖p‖ ≤ 1 := by
  have hsq : ‖p‖ ^ 2 = ‖p‖ := by
    rw [sq, ← CStarRing.norm_star_mul_self, hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]
  nlinarith [norm_nonneg p]

private lemma norm_sandwich_le {B : Type*} [NonUnitalCStarAlgebra B] {a b c : B}
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) : ‖a * b * c‖ ≤ ‖b‖ := by
  calc ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖b‖ * 1 := by gcongr
    _ = ‖b‖ := by ring

private lemma isUnit_one_add_of_sq_zero {R : Type*} [Ring R] {z : R} (hz : z * z = 0) :
    IsUnit (1 + z) :=
  ⟨⟨1 + z, 1 - z, by noncomm_ring [hz], by noncomm_ring [hz]⟩, rfl⟩

private lemma spectrum_shift_mem {B : Type*} [CStarAlgebra B] {b : B} {t r : ℝ}
    (ht : t ∈ spectrum ℝ b) : t - r ∈ spectrum ℝ (b - algebraMap ℝ B r) := by
  rw [spectrum.mem_iff] at ht ⊢
  have heq : algebraMap ℝ B (t - r) - (b - algebraMap ℝ B r) = algebraMap ℝ B t - b := by
    rw [map_sub]; abel
  exact heq.symm ▸ ht

private lemma proj_mul_left_eq {R : Type*} [Ring R] {p x : R} (hp : p * p = p)
    (hpxp : p * x * p = x) : p * x = x := by
  calc p * x = (p * p) * x * p := by nth_rw 1 [← hpxp]; noncomm_ring
    _ = x := by rw [hp, hpxp]

private lemma proj_mul_right_eq {R : Type*} [Ring R] {p x : R} (hp : p * p = p)
    (hpxp : p * x * p = x) : x * p = x := by
  calc x * p = p * x * (p * p) := by nth_rw 1 [← hpxp]; noncomm_ring
    _ = x := by rw [hp, hpxp]

/-- **Corner permanence for real rank zero (Brown–Pedersen):** if `A` has real rank zero and
`p ∈ A` is a $*$-projection, then the unital corner `p A p` (`hp.corner`) has real rank zero. -/
theorem HasRealRankZero.corner {A : Type*} [NonUnitalCStarAlgebra A]
    (hA : HasRealRankZero A) {p : A} (hp : IsStarProjection p) :
    HasRealRankZero hp.corner := by
  rw [hasRealRankZero_iff_unital]
  intro x hx ε hε
  let inrH := Unitization.inrNonUnitalStarAlgHom ℂ A
  let pU : Unitization ℂ A := inrH p
  let q : Unitization ℂ A := 1 - pU
  have hpU_sq : pU * pU = pU := by rw [← map_mul, hp.isIdempotentElem.eq]
  have hpU_st : star pU = pU := by rw [← map_star, hp.isSelfAdjoint.star_eq]
  have hpU : IsStarProjection pU := ⟨hpU_sq, hpU_st⟩
  have hq_sq : q * q = q := by dsimp only [q]; noncomm_ring [hpU_sq]
  have hq_st : star q = q := by rw [star_sub, star_one, hpU_st]
  have hq : IsStarProjection q := ⟨hq_sq, hq_st⟩
  have hpq : pU * q = 0 := by dsimp only [q]; noncomm_ring [hpU_sq]
  have hqp : q * pU = 0 := by dsimp only [q]; noncomm_ring [hpU_sq]
  have hpU_norm : ‖pU‖ ≤ 1 := norm_le_one_of_isStarProjection hpU
  have hq_norm : ‖q‖ ≤ 1 := norm_le_one_of_isStarProjection hq
  let xU : Unitization ℂ A := inrH (x : A)
  have hxU_sa : IsSelfAdjoint xU := by
    rw [IsSelfAdjoint, ← map_star]; exact congrArg inrH (congrArg Subtype.val hx.star_eq)
  have hpxUp : pU * xU * pU = xU := by rw [← map_mul, ← map_mul]; exact congrArg inrH x.property
  have hpxU : pU * xU = xU := proj_mul_left_eq hpU_sq hpxUp
  have hxUp : xU * pU = xU := proj_mul_right_eq hpU_sq hpxUp
  have hqxU : q * xU = 0 := by rw [← hpxU, ← mul_assoc, hqp, zero_mul]
  have hxUq : xU * q = 0 := by rw [← hxUp, mul_assoc, hpq, mul_zero]
  set δ : ℝ := min (ε / 4) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_eps : δ ≤ ε / 4 := min_le_left _ _
  have hδ_qtr : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨y, hy_sa, hy_unit, hy_dist⟩ := hA (xU + q) (hxU_sa.add hq.isSelfAdjoint) δ hδ_pos
  let A₀ : Unitization ℂ A := pU * y * pU
  let B₀ : Unitization ℂ A := pU * y * q
  let D₀ : Unitization ℂ A := q * y * q
  have hA₀_norm : ‖A₀ - xU‖ < δ := by
    have h : A₀ - xU = pU * (y - (xU + q)) * pU := by
      dsimp only [A₀]; rw [mul_sub, sub_mul, mul_add, add_mul, hpq, zero_mul, add_zero, hpxUp]
    rw [h]; exact (norm_sandwich_le hpU_norm hpU_norm).trans_lt hy_dist
  have hB₀_norm : ‖B₀‖ < δ := by
    have h : pU * (y - (xU + q)) * q = B₀ := by
      calc pU * (y - (xU + q)) * q
          = pU * y * q - (pU * xU * q + pU * q * q) := by noncomm_ring
        _ = B₀ := by
            dsimp only [B₀]; rw [mul_assoc pU xU q, hxUq, mul_zero, hpq, zero_mul, add_zero,
              sub_zero]
    rw [← h]; exact (norm_sandwich_le hpU_norm hq_norm).trans_lt hy_dist
  have hD₀_norm : ‖D₀ - q‖ < δ := by
    have h : q * (y - (xU + q)) * q = D₀ - q := by
      calc q * (y - (xU + q)) * q
          = q * y * q - (q * xU * q + q * q * q) := by noncomm_ring
        _ = D₀ - q := by dsimp only [D₀]; rw [hqxU, zero_mul, zero_add, hq_sq, hq_sq]
    rw [← h]; exact (norm_sandwich_le hq_norm hq_norm).trans_lt hy_dist
  let d : hq.corner := ⟨D₀, hq.mul_mem_corner y⟩
  have hd_sa : IsSelfAdjoint d := Subtype.ext <| by
    change star (q * y * q) = q * y * q
    rw [star_mul, star_mul, hq_st, hy_sa.star_eq, mul_assoc]
  have hd_inv_props : IsUnit d ∧ ‖Ring.inverse d‖ ≤ 2 := by
    by_cases hq0 : q = 0
    · have hzero (a : Unitization ℂ A) (ha : q * a * q = a) : a = 0 := by
        rw [← ha, hq0, zero_mul, zero_mul]
      have hsub : Subsingleton hq.corner := ⟨fun u v ↦ Subtype.ext <| by
        rw [hzero u.val u.property, hzero v.val v.property]⟩
      have hd1 : d = 1 := Subsingleton.elim d 1
      refine ⟨hd1 ▸ isUnit_one, ?_⟩
      have h0 : Ring.inverse d = 0 := Subsingleton.elim _ 0
      rw [h0, norm_zero]; norm_num
    · have hq1 : ‖q‖ = 1 := by
        have hsq : ‖q‖ * ‖q‖ = ‖q‖ := by
          rw [← CStarRing.norm_star_mul_self, hq_st, hq_sq]
        exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hq0) (by simpa using hsq)
      have : NormOneClass hq.corner := ⟨hq1⟩
      have hd_gap : ∀ t ∈ spectrum ℝ d, (1 / 2 : ℝ) ≤ |t| := fun t ht ↦ by
        have ht1 : t - 1 ∈ spectrum ℝ (d - 1) := by
          simpa using spectrum_shift_mem (r := (1 : ℝ)) ht
        have hnorm_le : |t - 1| ≤ ‖d - 1‖ := by
          simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht1
        have hle : |t - 1| < 1 / 4 :=
          hnorm_le.trans_lt (show ‖d - 1‖ < 1 / 4 from hD₀_norm.trans_le hδ_qtr)
        rw [abs_of_pos (by linarith [(abs_lt.mp hle).1])]; linarith [(abs_lt.mp hle).1]
      obtain ⟨hu, hn⟩ := IsometricContinuousFunctionalCalculus.isUnit_and_norm_ringInverse_le
        (𝕜 := ℝ) hd_sa (r := 1 / 2) (by norm_num)
        (fun t ht ↦ by simpa only [Real.norm_eq_abs] using hd_gap t ht)
      exact ⟨hu, by simpa using hn⟩
  obtain ⟨hd_unit, hdInv_norm⟩ := hd_inv_props
  let dInv : hq.corner := Ring.inverse d
  let Dinv : Unitization ℂ A := dInv.val
  have hDinv_norm : ‖Dinv‖ ≤ 2 := hdInv_norm
  have hDinv_sa : IsSelfAdjoint Dinv := congrArg Subtype.val
    (show star dInv = dInv by dsimp only [dInv]; rw [← Ring.inverse_star, hd_sa.star_eq])
  have hD₀_Dinv : D₀ * Dinv = q := congrArg Subtype.val (Ring.mul_inverse_cancel d hd_unit)
  have hDinv_D₀ : Dinv * D₀ = q := congrArg Subtype.val (Ring.inverse_mul_cancel d hd_unit)
  have hqDinv : q * Dinv = Dinv := proj_mul_left_eq hq_sq dInv.property
  have hDinvq : Dinv * q = Dinv := proj_mul_right_eq hq_sq dInv.property
  have hpDinv : pU * Dinv = 0 := by rw [← hqDinv, ← mul_assoc, hpq, zero_mul]
  have hDinvp : Dinv * pU = 0 := by rw [← hDinvq, mul_assoc, hqp, mul_zero]
  let sU : Unitization ℂ A := A₀ - B₀ * Dinv * star B₀
  have hsU_sa : IsSelfAdjoint sU := by
    refine IsSelfAdjoint.sub ?_ ?_
    · rw [IsSelfAdjoint]; change star (pU * y * pU) = pU * y * pU
      rw [star_mul, star_mul, hpU_st, hy_sa.star_eq, mul_assoc]
    · change star (B₀ * Dinv * star B₀) = B₀ * Dinv * star B₀
      rw [star_mul (B₀ * Dinv) (star B₀), star_star, star_mul B₀ Dinv, hDinv_sa.star_eq,
        ← mul_assoc]
  have hsU_eq_inr : inrH sU.snd = sU := Unitization.ext
    (by simp [sU, A₀, B₀, pU, inrH, sub_eq_add_neg, Unitization.fst_mul])
    (by simp [inrH])
  have hpsUp : pU * sU * pU = sU := by
    have hB₀p : pU * B₀ = B₀ := by dsimp only [B₀]; rw [← mul_assoc, ← mul_assoc, hpU_sq]
    have hstarB₀p : star B₀ * pU = star B₀ := by
      simpa [star_mul, hpU_st] using congrArg star hB₀p
    dsimp only [sU]; rw [mul_sub, sub_mul]; congr 1
    · calc pU * (pU * y * pU) * pU = (pU * pU) * y * (pU * pU) := by noncomm_ring
        _ = pU * y * pU := by rw [hpU_sq]
    · calc pU * (B₀ * Dinv * star B₀) * pU = (pU * B₀) * Dinv * (star B₀ * pU) := by noncomm_ring
        _ = B₀ * Dinv * star B₀ := by rw [hB₀p, hstarB₀p]
  have hpsU : pU * sU = sU := proj_mul_left_eq hpU_sq hpsUp
  have hsUp : sU * pU = sU := proj_mul_right_eq hpU_sq hpsUp
  have hS_mem : sU.snd ∈ hp.corner := Unitization.inr_injective <| by
    change inrH (p * sU.snd * p) = inrH sU.snd; rw [map_mul, map_mul, hsU_eq_inr, hpsUp]
  let S : hp.corner := ⟨sU.snd, hS_mem⟩
  have hS_sa : IsSelfAdjoint S := Subtype.ext <| Unitization.inr_injective <| by
    change inrH (star sU.snd) = inrH sU.snd; rw [map_star, hsU_eq_inr, hsU_sa.star_eq]
  have hS_dist : ‖S - x‖ < ε := by
    have hnorm_eq : ‖S - x‖ = ‖sU - xU‖ := by
      have h1 : (((S - x : hp.corner) : A) : Unitization ℂ A) = sU - xU := by
        change inrH (sU.snd - (x : A)) = sU - xU; rw [map_sub, hsU_eq_inr]
      rw [show ‖S - x‖ = ‖((S - x : hp.corner) : A)‖ from rfl,
        ← Unitization.norm_inr (𝕜 := ℂ) ((S - x : hp.corner) : A), h1]
    rw [hnorm_eq, show sU - xU = (A₀ - xU) - B₀ * Dinv * star B₀ by dsimp only [sU]; abel]
    have hprod : ‖B₀ * Dinv * star B₀‖ ≤ 2 * δ ^ 2 := by
      calc ‖B₀ * Dinv * star B₀‖ ≤ ‖B₀‖ * ‖Dinv‖ * ‖star B₀‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖B₀‖ * ‖Dinv‖ * ‖B₀‖ := by rw [norm_star]
        _ ≤ δ * 2 * δ := by gcongr
        _ = 2 * δ ^ 2 := by ring
    have hsq : 2 * δ ^ 2 ≤ δ / 2 := by nlinarith
    linarith [norm_sub_le (A₀ - xU) (B₀ * Dinv * star B₀)]
  have hS_unit : IsUnit S := by
    have hstarB₀ : star B₀ = q * y * pU := by
      dsimp only [B₀]; rw [star_mul, star_mul, hq_st, hy_sa.star_eq, hpU_st, mul_assoc]
    have hschur : (1 + B₀ * Dinv) * (sU + D₀) * (1 + Dinv * star B₀) = y := by
      have h1 : B₀ * Dinv * sU = 0 := by
        rw [← hpsU, mul_assoc B₀ Dinv (pU * sU), ← mul_assoc Dinv pU sU, hDinvp, zero_mul, mul_zero]
      have h2 : sU * Dinv * star B₀ = 0 := by
        rw [← hsUp, mul_assoc sU pU Dinv, hpDinv, mul_zero, zero_mul]
      have hmid : (1 + B₀ * Dinv) * (sU + D₀) = sU + D₀ + B₀ := by
        rw [add_mul, one_mul, mul_add, h1, zero_add, mul_assoc B₀ Dinv D₀, hDinv_D₀]
        dsimp only [B₀]; rw [mul_assoc, hq_sq]
      rw [hmid, mul_add, mul_one, add_mul, add_mul, ← mul_assoc sU Dinv (star B₀), h2, zero_add,
        ← mul_assoc D₀ Dinv (star B₀), hD₀_Dinv, ← mul_assoc B₀ Dinv (star B₀)]
      have hqst : q * star B₀ = star B₀ := by rw [hstarB₀, ← mul_assoc, ← mul_assoc, hq_sq]
      rw [hqst, show sU + D₀ + B₀ + (star B₀ + B₀ * Dinv * star B₀) = A₀ + B₀ + star B₀ + D₀ by
        dsimp only [sU]; abel, hstarB₀]
      calc A₀ + B₀ + q * y * pU + D₀ = (pU + q) * y * (pU + q) := by
            dsimp only [A₀, B₀, D₀]; noncomm_ring
        _ = y := by rw [show pU + q = 1 by dsimp only [q]; abel, one_mul, mul_one]
    obtain ⟨uL, huL⟩ : IsUnit (1 + B₀ * Dinv) := isUnit_one_add_of_sq_zero <| by
      calc (B₀ * Dinv) * (B₀ * Dinv) = B₀ * (Dinv * pU) * y * q * Dinv := by
            dsimp only [B₀]; noncomm_ring
        _ = 0 := by rw [hDinvp, mul_zero, zero_mul, zero_mul, zero_mul]
    obtain ⟨uR, huR⟩ : IsUnit (1 + Dinv * star B₀) := isUnit_one_add_of_sq_zero <| by
      calc (Dinv * star B₀) * (Dinv * star B₀) = Dinv * q * y * (pU * Dinv) * star B₀ := by
            rw [hstarB₀]; noncomm_ring
        _ = 0 := by rw [hpDinv, mul_zero, zero_mul]
    have hSD_unit : IsUnit (sU + D₀) := by
      have hm : (uL : Unitization ℂ A) * (sU + D₀) = y * (↑(uR⁻¹) : Unitization ℂ A) := by
        rw [← hschur, ← huL, ← huR, mul_assoc, Units.mul_inv, mul_one]
      have hval : sU + D₀ = (↑(uL⁻¹) : Unitization ℂ A) * y * (↑(uR⁻¹) : Unitization ℂ A) := by
        calc sU + D₀ = (↑(uL⁻¹) : Unitization ℂ A) * ((uL : Unitization ℂ A) * (sU + D₀)) := by
              rw [← mul_assoc, Units.inv_mul, one_mul]
          _ = (↑(uL⁻¹) : Unitization ℂ A) * y * (↑(uR⁻¹) : Unitization ℂ A) := by
              rw [hm, mul_assoc]
      exact hval ▸ (uL⁻¹.isUnit.mul hy_unit).mul uR⁻¹.isUnit
    obtain ⟨u, hu⟩ := hSD_unit
    let v : Unitization ℂ A := ↑(u⁻¹)
    have hpSD : pU * (sU + D₀) = sU := by
      rw [mul_add, hpsU, show pU * D₀ = 0 by dsimp only [D₀]; rw [← mul_assoc, ← mul_assoc, hpq,
        zero_mul, zero_mul], add_zero]
    have hSDp : (sU + D₀) * pU = sU := by
      rw [add_mul, hsUp,
        show D₀ * pU = 0 by dsimp only [D₀]; rw [mul_assoc, hqp, mul_zero], add_zero]
    have hpv : pU * v = v * pU := by
      have hcu : pU * (u : Unitization ℂ A) = (u : Unitization ℂ A) * pU := by rw [hu, hpSD, hSDp]
      calc pU * v = (v * (u : Unitization ℂ A)) * pU * v := by
            dsimp only [v]; rw [Units.inv_mul, one_mul]
        _ = v * ((u : Unitization ℂ A) * pU) * v := by noncomm_ring
        _ = v * (pU * (u : Unitization ℂ A)) * v := by rw [hcu]
        _ = v * pU * ((u : Unitization ℂ A) * v) := by noncomm_ring
        _ = v * pU := by dsimp only [v]; rw [Units.mul_inv, mul_one]
    let tU : Unitization ℂ A := pU * v * pU
    have htU_eq_inr : inrH tU.snd = tU := Unitization.ext
      (by simp [tU, pU, inrH, Unitization.fst_mul]) (by simp [inrH])
    have hT_mem : tU.snd ∈ hp.corner := Unitization.inr_injective <| by
      change inrH (p * tU.snd * p) = inrH tU.snd; rw [map_mul, map_mul, htU_eq_inr]; dsimp only [tU]
      calc pU * (pU * v * pU) * pU = (pU * pU) * v * (pU * pU) := by noncomm_ring
        _ = pU * v * pU := by rw [hpU_sq]
    let T : hp.corner := ⟨tU.snd, hT_mem⟩
    refine ⟨⟨S, T, Subtype.ext <| Unitization.inr_injective (R := ℂ) <| ?_,
      Subtype.ext <| Unitization.inr_injective (R := ℂ) <| ?_⟩, rfl⟩
    · change inrH (sU.snd * tU.snd) = pU; rw [map_mul, hsU_eq_inr, htU_eq_inr]
      calc sU * tU = ((u : Unitization ℂ A) * pU) * (pU * v * pU) := by rw [hu, hSDp]
        _ = (u : Unitization ℂ A) * (pU * pU) * v * pU := by noncomm_ring
        _ = (u : Unitization ℂ A) * (pU * v) * pU := by rw [hpU_sq]; noncomm_ring
        _ = ((u : Unitization ℂ A) * v) * (pU * pU) := by rw [hpv]; noncomm_ring
        _ = pU := by dsimp only [v]; rw [Units.mul_inv, one_mul, hpU_sq]
    · change inrH (tU.snd * sU.snd) = pU; rw [map_mul, hsU_eq_inr, htU_eq_inr]
      calc tU * sU = (pU * v * pU) * (pU * (u : Unitization ℂ A)) := by rw [hu, hpSD]
        _ = pU * (v * pU) * (u : Unitization ℂ A) := by
          calc (pU * v * pU) * (pU * (u : Unitization ℂ A))
              = pU * v * (pU * pU) * (u : Unitization ℂ A) := by noncomm_ring
            _ = pU * (v * pU) * (u : Unitization ℂ A) := by rw [hpU_sq]; noncomm_ring
        _ = (pU * pU) * (v * (u : Unitization ℂ A)) := by rw [← hpv]; noncomm_ring
        _ = pU := by dsimp only [v]; rw [Units.inv_mul, mul_one, hpU_sq]
  exact ⟨S, hS_sa, hS_unit, hS_dist⟩

/-- $\mathbb{C}$ has real rank zero. -/
theorem hasRealRankZero_complex : HasRealRankZero ℂ := by
  rw [hasRealRankZero_iff_unital]
  exact fun z hz ε hε ↦ exists_isSelfAdjoint_isUnit_complex_near hz hε

/-- Every complex matrix $C^*$-algebra $\mathrm{M}_n(\mathbb{C})$ has real rank zero. -/
theorem hasRealRankZero_cstarMatrix (n : ℕ) :
    HasRealRankZero (CStarMatrix (Fin n) (Fin n) ℂ) := by
  rw [hasRealRankZero_iff_unital]
  intro H hH ε hε
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
      ⟨fun _ _ ↦ CStarMatrix.ext fun i _ ↦ Fin.elim0 i⟩
    refine ⟨0, IsSelfAdjoint.zero _, ?_, by simpa [Subsingleton.elim H 0] using hε⟩
    rw [Subsingleton.elim (0 : CStarMatrix (Fin 0) (Fin 0) ℂ) 1]; exact isUnit_one
  · let M : Matrix (Fin n) (Fin n) ℂ := CStarMatrix.ofMatrix.symm H
    let p : Polynomial ℂ := (-M).charpoly
    have hp_ne : p ≠ 0 := (Matrix.charpoly_monic (-M)).ne_zero
    have hinf : (Complex.ofReal '' Set.Ioo (0 : ℝ) ε).Infinite :=
      (Set.Ioo_infinite hε).image (fun _ _ _ _ h ↦ Complex.ofReal_injective h)
    have hfin : {z : ℂ | p.IsRoot z}.Finite :=
      p.roots.toFinset.finite_toSet.subset fun z hz ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp_ne]; exact hz
    obtain ⟨_, ⟨t, ht, rfl⟩, hnotroot⟩ := (hinf.sdiff hfin).nonempty
    have hdet_ne : Matrix.det (M + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) ≠ 0 := fun hdet0 ↦
      hnotroot (show p.IsRoot (t : ℂ) by
        rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
        have heq : Matrix.scalar (Fin n) (t : ℂ) - (-M) =
            M + (t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, add_comm]
        exact heq ▸ hdet0)
    obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_ne)
    let B : CStarMatrix (Fin n) (Fin n) ℂ := H + (t : ℂ) • 1
    have hB_symm : CStarMatrix.ofMatrix.symm B = (u : Matrix (Fin n) (Fin n) ℂ) := by
      rw [hu]; rfl
    have hB_unit : IsUnit B :=
      ⟨⟨B, CStarMatrix.ofMatrix ↑(u⁻¹),
        CStarMatrix.ofMatrix.symm.injective (by
          rw [CStarMatrix.ofMatrix_symm_mul, hB_symm, Equiv.symm_apply_apply, Units.mul_inv]; rfl),
        CStarMatrix.ofMatrix.symm.injective (by
          rw [CStarMatrix.ofMatrix_symm_mul, hB_symm, Equiv.symm_apply_apply,
            Units.inv_mul]; rfl)⟩, rfl⟩
    have hB_sa : IsSelfAdjoint B := hH.add <| by
      rw [IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
    have hB_dist : ‖B - H‖ < ε := by
      rw [show B - H = (t : ℂ) • (1 : CStarMatrix (Fin n) (Fin n) ℂ) by dsimp only [B]; abel,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      have h1 : ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ 1 :=
        norm_le_one_of_isStarProjection (.one _)
      calc t * ‖(1 : CStarMatrix (Fin n) (Fin n) ℂ)‖ ≤ t * 1 :=
            mul_le_mul_of_nonneg_left h1 ht.1.le
        _ < ε := by linarith [ht.2]
    exact ⟨B, hB_sa, hB_unit, hB_dist⟩

private lemma norm_unitization_inl_le {A : Type*} [NonUnitalCStarAlgebra A] (z : ℂ) :
    ‖(Unitization.inl z : Unitization ℂ A)‖ ≤ ‖z‖ := by
  rw [← Unitization.algebraMap_eq_inl, Algebra.algebraMap_eq_smul_one, norm_smul]
  have h1 : ‖(1 : Unitization ℂ A)‖ ≤ 1 := norm_le_one_of_isStarProjection (.one _)
  nlinarith [norm_nonneg z]

private lemma exists_unit_same_fst_near {A : Type*} [NonUnitalCStarAlgebra A]
    (hA : HasRealRankZero A) {z₀ : ℝ} (hz₀ : z₀ ≠ 0) {a : A}
    (ha : IsSelfAdjoint a) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Unitization ℂ A, u.fst = (z₀ : ℂ) ∧ IsSelfAdjoint u ∧ IsUnit u ∧
      ‖u - (Unitization.inl (z₀ : ℂ) + (a : Unitization ℂ A))‖ < ε := by
  let x : Unitization ℂ A := Unitization.inl (z₀ : ℂ) + (a : Unitization ℂ A)
  have hx_sa : IsSelfAdjoint x := by
    rw [IsSelfAdjoint, star_add, ← Unitization.inl_star, Complex.star_def, Complex.conj_ofReal,
      ← Unitization.inr_star, ha.star_eq]
  set δ : ℝ := min 1 (min (|z₀| / 2) (min (ε / 2) (|z₀| * ε / (4 * (‖x‖ + 1)))))
  have hδ_pos : 0 < δ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
      (by have : 0 < |z₀| := abs_pos.mpr hz₀; positivity)))
  obtain ⟨u₀, hu₀_sa, hu₀_unit, hu₀_dist⟩ := hA x hx_sa δ hδ_pos
  have hu₀_im : u₀.fst.im = 0 := Complex.conj_eq_iff_im.mp
    (by simpa [Unitization.fst_star] using
      congrArg (fun v : Unitization ℂ A ↦ v.fst) hu₀_sa.star_eq)
  set r : ℝ := u₀.fst.re
  have hr_eq : (r : ℂ) = u₀.fst := Complex.ext rfl (by simpa using hu₀_im.symm)
  have hfst_le : ‖u₀.fst - (z₀ : ℂ)‖ ≤ ‖u₀ - x‖ := by
    let aug : Unitization ℂ A →⋆ₐ[ℂ] ℂ :=
      { toFun := fun v ↦ v.fst, map_one' := Unitization.fst_one,
        map_mul' := Unitization.fst_mul, map_zero' := Unitization.fst_zero,
        map_add' := Unitization.fst_add,
        commutes' := fun c ↦ by simp [Unitization.algebraMap_eq_inl],
        map_star' := Unitization.fst_star }
    have hmap : aug (u₀ - x) = u₀.fst - (z₀ : ℂ) := by
      rw [map_sub]
      change u₀.fst - (Unitization.inl (z₀ : ℂ) + (a : Unitization ℂ A)).fst = u₀.fst - (z₀ : ℂ)
      simp
    exact hmap ▸ NonUnitalStarAlgHom.norm_apply_le aug.toNonUnitalStarAlgHom (u₀ - x)
  have hr_dist : |r - z₀| < δ := by
    have : ‖u₀.fst - (z₀ : ℂ)‖ = |r - z₀| := by
      rw [← hr_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact this ▸ hfst_le.trans_lt hu₀_dist
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ |z₀| / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ ≤ |z₀| * ε / (4 * (‖x‖ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hr_abs : |z₀| / 2 < |r| := by
    have := abs_sub_abs_le_abs_sub z₀ r; rw [abs_sub_comm] at this; linarith
  have hr_ne : r ≠ 0 := fun h0 ↦ by
    have hz_half : 0 < |z₀| / 2 := by positivity
    rw [h0, abs_zero] at hr_abs; linarith
  let c : ℝ := z₀ / r
  let u : Unitization ℂ A := (c : ℂ) • u₀
  refine ⟨u, by simp only [u, Unitization.fst_smul, smul_eq_mul, ← hr_eq, ← Complex.ofReal_mul, c,
      div_mul_cancel₀ _ hr_ne],
    by rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hu₀_sa.star_eq],
    by
      rw [show u = algebraMap ℂ (Unitization ℂ A) (c : ℂ) * u₀ by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]]
      exact ((isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (div_ne_zero hz₀ hr_ne))).map
        (algebraMap ℂ (Unitization ℂ A))).mul hu₀_unit, ?_⟩
  have hdecomp : u - x = ((c - 1 : ℝ) : ℂ) • u₀ + (u₀ - x) := by
    dsimp only [u]; rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]; abel
  have hc1 : |c - 1| ≤ 2 * |r - z₀| / |z₀| := by
    rw [show c - 1 = (z₀ - r) / r by dsimp only [c]; field_simp [hr_ne], abs_div, abs_sub_comm,
      div_le_div_iff₀ (abs_pos.mpr hr_ne) (abs_pos.mpr hz₀)]
    nlinarith [abs_nonneg (r - z₀)]
  have hu₀_norm : ‖u₀‖ ≤ ‖x‖ + 1 := by
    have : ‖u₀‖ ≤ ‖u₀ - x‖ + ‖x‖ := by simpa using norm_add_le (u₀ - x) x
    linarith
  have hterm1 : ‖((c - 1 : ℝ) : ℂ) • u₀‖ < ε / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hz_pos : 0 < |z₀| := abs_pos.mpr hz₀
    have h2' := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * (‖x‖ + 1))).mp (hr_dist.trans_le hδ4)
    have h3 : 2 * |r - z₀| / |z₀| < ε / (2 * (‖x‖ + 1)) := by
      rw [div_lt_div_iff₀ hz_pos (by positivity)]; nlinarith
    calc |c - 1| * ‖u₀‖ ≤ (2 * |r - z₀| / |z₀|) * (‖x‖ + 1) :=
          mul_le_mul hc1 hu₀_norm (norm_nonneg _) (by positivity)
      _ < (ε / (2 * (‖x‖ + 1))) * (‖x‖ + 1) := mul_lt_mul_of_pos_right h3 (by positivity)
      _ = ε / 2 := by field_simp
  rw [hdecomp]
  linarith [norm_add_le (((c - 1 : ℝ) : ℂ) • u₀) (u₀ - x), hu₀_dist]

private lemma unitization_dist_shift_lt {C : Type*} [NonUnitalCStarAlgebra C]
    {r z₀ ε : ℝ} (hz₀ : |z₀ - r| < ε / 2) {w p : Unitization ℂ C} {c : C}
    (hp1 : p.fst = (r : ℂ)) (hp2 : p.snd = c)
    (hw : ‖w - (Unitization.inl (z₀ : ℂ) + (c : Unitization ℂ C))‖ < ε / 2) :
    ‖w - p‖ < ε := by
  have hdiff : p - (Unitization.inl (z₀ : ℂ) + (c : Unitization ℂ C)) =
      Unitization.inl ((r - z₀ : ℝ) : ℂ) := Unitization.ext
    (by rw [sub_eq_add_neg, Unitization.fst_add, Unitization.fst_neg, hp1]; simp [sub_eq_add_neg])
    (by rw [sub_eq_add_neg, Unitization.snd_add, Unitization.snd_neg, hp2]; simp)
  calc ‖w - p‖ = ‖(w - (Unitization.inl (z₀ : ℂ) + (c : Unitization ℂ C))) -
        (p - (Unitization.inl (z₀ : ℂ) + (c : Unitization ℂ C)))‖ := by congr 1; abel
    _ ≤ ‖w - (Unitization.inl (z₀ : ℂ) + (c : Unitization ℂ C))‖ +
          ‖Unitization.inl (A := C) ((r - z₀ : ℝ) : ℂ)‖ := by rw [hdiff]; exact norm_sub_le _ _
    _ ≤ ‖w - (Unitization.inl (z₀ : ℂ) + (c : Unitization ℂ C))‖ + |z₀ - r| := by
        gcongr
        exact (norm_unitization_inl_le _).trans (by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm])
    _ < ε := by linarith

/-- A binary product $A \times B$ of (possibly non-unital) $C^*$-algebras has real rank zero if and
only if both $A$ and $B$ have real rank zero. -/
theorem hasRealRankZero_prod_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] :
    HasRealRankZero (A × B) ↔ HasRealRankZero A ∧ HasRealRankZero B := by
  constructor
  · intro hAB
    exact ⟨hAB.of_surjective (fun a ↦ ⟨(a, 0), rfl⟩ :
        Function.Surjective (NonUnitalStarAlgHom.fst ℂ A B)),
      hAB.of_surjective (fun b ↦ ⟨(0, b), rfl⟩ :
        Function.Surjective (NonUnitalStarAlgHom.snd ℂ A B))⟩
  · rintro ⟨hA, hB⟩ x hx ε hε
    let π₁ := Unitization.starMap (NonUnitalStarAlgHom.fst ℂ A B)
    let π₂ := Unitization.starMap (NonUnitalStarAlgHom.snd ℂ A B)
    let Φ := StarAlgHom.prod π₁ π₂
    have hπ₁_fst (v : Unitization ℂ (A × B)) : (π₁ v).fst = v.fst := by
      simp [π₁, Unitization.algebraMap_eq_inl]
    have hπ₁_snd (v : Unitization ℂ (A × B)) : (π₁ v).snd = v.snd.1 := by
      simp [π₁, Unitization.algebraMap_eq_inl]
    have hπ₂_fst (v : Unitization ℂ (A × B)) : (π₂ v).fst = v.fst := by
      simp [π₂, Unitization.algebraMap_eq_inl]
    have hπ₂_snd (v : Unitization ℂ (A × B)) : (π₂ v).snd = v.snd.2 := by
      simp [π₂, Unitization.algebraMap_eq_inl]
    have hΦ_inj : Function.Injective Φ := fun u v h ↦ Unitization.ext
      (by rw [← hπ₁_fst u, ← hπ₁_fst v]; exact congrArg (fun p ↦ p.1.fst) h)
      (Prod.ext (by rw [← hπ₁_snd u, ← hπ₁_snd v]; exact congrArg (fun p ↦ p.1.snd) h)
        (by rw [← hπ₂_snd u, ← hπ₂_snd v]; exact congrArg (fun p ↦ p.2.snd) h))
    have hΦ_iso : Isometry Φ := NonUnitalStarAlgHom.isometry Φ.toNonUnitalStarAlgHom hΦ_inj
    have hfst_im : x.fst.im = 0 := Complex.conj_eq_iff_im.mp
      (by simpa [Unitization.fst_star] using
        congrArg (fun v : Unitization ℂ (A × B) ↦ v.fst) hx.star_eq)
    set r : ℝ := x.fst.re
    have hr_eq : (r : ℂ) = x.fst := Complex.ext rfl (by simpa using hfst_im.symm)
    let z₀ : ℝ := if r = 0 then ε / 4 else r
    have hz₀_ne : z₀ ≠ 0 := by dsimp only [z₀]; split_ifs with h <;> [positivity; exact h]
    have hz₀_dist : |z₀ - r| < ε / 2 := by
      dsimp only [z₀]; split_ifs with h
      · rw [h, sub_zero, abs_of_pos (by positivity)]; linarith
      · rw [sub_self, abs_zero]; positivity
    have hx_snd_sa : star x.snd = x.snd := by
      simpa [Unitization.snd_star] using
        congrArg (fun v : Unitization ℂ (A × B) ↦ v.snd) hx.star_eq
    obtain ⟨u, hu_fst, hu_sa, hu_unit, hu_dist⟩ :=
      exists_unit_same_fst_near hA hz₀_ne (congrArg Prod.fst hx_snd_sa) (half_pos hε)
    obtain ⟨v, hv_fst, hv_sa, hv_unit, hv_dist⟩ :=
      exists_unit_same_fst_near hB hz₀_ne (congrArg Prod.snd hx_snd_sa) (half_pos hε)
    let y : Unitization ℂ (A × B) :=
      Unitization.inl (z₀ : ℂ) + ((u.snd, v.snd) : Unitization ℂ (A × B))
    have hπ₁y : π₁ y = u := Unitization.ext
      (by rw [hπ₁_fst]; simp [y, hu_fst]) (by rw [hπ₁_snd]; simp [y])
    have hπ₂y : π₂ y = v := Unitization.ext
      (by rw [hπ₂_fst]; simp [y, hv_fst]) (by rw [hπ₂_snd]; simp [y])
    have hy_sa : IsSelfAdjoint y := hΦ_inj <| by
      rw [map_star]
      exact Prod.ext (by simp [Φ, hπ₁y, hu_sa.star_eq]) (by simp [Φ, hπ₂y, hv_sa.star_eq])
    have hy_unit : IsUnit y := by
      obtain ⟨uU, huU⟩ := hu_unit
      obtain ⟨vU, hvU⟩ := hv_unit
      have hfstu : (↑(uU⁻¹) : Unitization ℂ A).fst = (z₀ : ℂ)⁻¹ :=
        eq_inv_of_mul_eq_one_right <| by
          rw [← hu_fst, ← Unitization.fst_mul, ← huU, Units.mul_inv, Unitization.fst_one]
      have hfstv : (↑(vU⁻¹) : Unitization ℂ B).fst = (z₀ : ℂ)⁻¹ :=
        eq_inv_of_mul_eq_one_right <| by
          rw [← hv_fst, ← Unitization.fst_mul, ← hvU, Units.mul_inv, Unitization.fst_one]
      let yInv : Unitization ℂ (A × B) := Unitization.inl (z₀ : ℂ)⁻¹ +
        (((↑(uU⁻¹) : Unitization ℂ A).snd, (↑(vU⁻¹) : Unitization ℂ B).snd) : Unitization ℂ (A × B))
      have hπ₁i : π₁ yInv = ↑(uU⁻¹) := Unitization.ext
        (by rw [hπ₁_fst]; simp [yInv, hfstu]) (by rw [hπ₁_snd]; simp [yInv])
      have hπ₂i : π₂ yInv = ↑(vU⁻¹) := Unitization.ext
        (by rw [hπ₂_fst]; simp [yInv, hfstv]) (by rw [hπ₂_snd]; simp [yInv])
      exact ⟨⟨y, yInv,
        hΦ_inj <| Prod.ext (by simp [Φ, map_mul, hπ₁y, hπ₁i, ← huU])
          (by simp [Φ, map_mul, hπ₂y, hπ₂i, ← hvU]),
        hΦ_inj <| Prod.ext (by simp [Φ, map_mul, hπ₁y, hπ₁i, ← huU])
          (by simp [Φ, map_mul, hπ₂y, hπ₂i, ← hvU])⟩, rfl⟩
    have hy_dist : ‖y - x‖ < ε := by
      have hnorm : ‖y - x‖ = max ‖u - π₁ x‖ ‖v - π₂ x‖ := by
        simpa [dist_eq_norm, Prod.norm_def, Φ, hπ₁y, hπ₂y] using (hΦ_iso.dist_eq y x).symm
      rw [hnorm]
      exact max_lt
        (unitization_dist_shift_lt hz₀_dist (by rw [hπ₁_fst, hr_eq]) (hπ₁_snd x) hu_dist)
        (unitization_dist_shift_lt hz₀_dist (by rw [hπ₂_fst, hr_eq]) (hπ₂_snd x) hv_dist)
    exact ⟨y, hy_sa, hy_unit, hy_dist⟩

private lemma not_hasRealRankZero_continuousMap_of_connected {X D : Type*}
    [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [CStarAlgebra D] [Nontrivial D] (φ : C(X, ℝ)) {x₀ x₁ : X}
    (hφ₀ : φ x₀ = 1) (hφ₁ : φ x₁ = -1) :
    ¬ HasRealRankZero C(X, D) := by
  rw [hasRealRankZero_iff_unital]
  intro hRR
  let f : C(X, D) :=
    ⟨fun x ↦ ((φ x : ℝ) : ℂ) • (1 : D),
      (Complex.continuous_ofReal.comp φ.continuous).smul continuous_const⟩
  have hf_sa : IsSelfAdjoint f := by
    ext x; change star (((φ x : ℝ) : ℂ) • (1 : D)) = ((φ x : ℝ) : ℂ) • (1 : D)
    rw [star_smul, star_one, Complex.star_def, Complex.conj_ofReal]
  obtain ⟨g, hg_sa, hg_unit, hg_dist⟩ := hRR f hf_sa (1 / 2) (by norm_num)
  have hg_norm : IsStarNormal g := hg_sa.isStarNormal
  have h0_notMem : (0 : ℂ) ∉ spectrum ℂ g := fun h0 ↦ by
    rw [spectrum.mem_iff, map_zero, zero_sub] at h0; exact h0 hg_unit.neg
  have hre_ne : ∀ z ∈ spectrum ℂ g, z.re ≠ 0 := fun z hz hre ↦ by
    have hst : cfc (star : ℂ → ℂ) g = cfc (id : ℂ → ℂ) g := by
      rw [cfc_star_id (R := ℂ) g, cfc_id ℂ g, hg_sa.star_eq]
    have him : z.im = 0 := Complex.conj_eq_iff_im.mp
      (eqOn_of_cfc_eq_cfc (a := g) (f := star) (g := id) hst
        continuous_star.continuousOn continuous_id.continuousOn hg_norm hz)
    exact h0_notMem ((Complex.ext hre him : z = 0) ▸ hz)
  let χ : ℂ → ℂ := fun z ↦ if 0 < z.re then 1 else 0
  have hχ_cont : ContinuousOn χ (spectrum ℂ g) := by
    intro z hz
    rcases lt_or_gt_of_ne (hre_ne z hz) with hneg | hpos
    · exact ((continuousAt_const (y := (0 : ℂ))).congr (Filter.eventually_of_mem
        ((isOpen_Iio.preimage Complex.continuous_re).mem_nhds hneg) fun w hw ↦ by
          have hw' : w.re < 0 := hw
          simp [χ, not_lt.mpr hw'.le])).continuousWithinAt
    · exact ((continuousAt_const (y := (1 : ℂ))).congr (Filter.eventually_of_mem
        ((isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hpos) fun w hw ↦ by
          have hw' : 0 < w.re := hw
          simp [χ, hw'])).continuousWithinAt
  let P : C(X, D) := cfc χ g
  have hP_proj : IsStarProjection P := by
    refine ⟨?_, ?_⟩
    · change cfc χ g * cfc χ g = cfc χ g
      rw [← cfc_mul χ χ g hχ_cont hχ_cont]
      exact cfc_congr fun z _ ↦ by dsimp only [χ]; split_ifs <;> simp
    · change star (cfc χ g) = cfc χ g
      rw [← cfc_star χ g]
      exact cfc_congr fun z _ ↦ by dsimp only [χ]; split_ifs <;> simp
  have heval (x : X) : P x = cfc χ (g x) := by
    let ev : C(X, D) →⋆ₐ[ℂ] D :=
      { toFun := fun h ↦ h x, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl,
        map_star' := fun _ ↦ rfl }
    have hev_cont : Continuous ev := LipschitzWith.continuous (K := 1) fun u v ↦ by
      change edist (u x) (v x) ≤ 1 * edist u v
      simpa [edist_dist] using
        ENNReal.ofReal_le_ofReal (ContinuousMap.dist_apply_le_dist (f := u) (g := v) x)
    exact ev.map_cfc χ g hχ_cont hev_cont hg_norm (hg_sa.map ev).isStarNormal
  have hgx_norm (x : X) : IsStarNormal (g x) :=
    (show IsSelfAdjoint (g x) from congrArg (fun h : C(X, D) ↦ h x) hg_sa.star_eq).isStarNormal
  have hspec_shift {b : D} {z c : ℂ} (hz : z ∈ spectrum ℂ b) :
      z - c ∈ spectrum ℂ (b - algebraMap ℂ D c) := by
    rw [spectrum.mem_iff] at hz ⊢
    rwa [map_sub, sub_sub_sub_cancel_right]
  have hPx₀ : P x₀ = 1 := by
    rw [heval x₀]
    have hnear : ‖g x₀ - 1‖ < 1 / 2 := by
      have hfx₀ : f x₀ = 1 := by simp [f, hφ₀]
      exact hfx₀ ▸ (ContinuousMap.norm_coe_le_norm (g - f) x₀).trans_lt hg_dist
    have hcongr : cfc χ (g x₀) = cfc (fun _ : ℂ ↦ (1 : ℂ)) (g x₀) := by
      refine cfc_congr fun z hz ↦ ?_
      have hz1 : z - 1 ∈ spectrum ℂ (g x₀ - 1) := by simpa using hspec_shift (c := (1 : ℂ)) hz
      have hle : |z.re - 1| < 1 / 2 := by
        have hre : |z.re - 1| ≤ ‖z - 1‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (z - 1)
        exact hre.trans_lt ((spectrum.norm_le_norm_of_mem hz1).trans_lt hnear)
      simp [χ, show 0 < z.re by linarith [(abs_lt.mp hle).1]]
    rw [hcongr, cfc_const_one ℂ (g x₀) (hgx_norm x₀)]
  have hPx₁ : P x₁ = 0 := by
    rw [heval x₁]
    have hnear : ‖g x₁ - (-1)‖ < 1 / 2 := by
      have hfx₁ : f x₁ = -1 := by simp [f, hφ₁]
      exact hfx₁ ▸ (ContinuousMap.norm_coe_le_norm (g - f) x₁).trans_lt hg_dist
    have hcongr : cfc χ (g x₁) = cfc (0 : ℂ → ℂ) (g x₁) := by
      refine cfc_congr fun z hz ↦ ?_
      have hz1 : z - (-1) ∈ spectrum ℂ (g x₁ - (-1)) := by
        simpa using hspec_shift (c := (-1 : ℂ)) hz
      have hle : |z.re + 1| < 1 / 2 := by
        have hre : |z.re + 1| ≤ ‖z - (-1)‖ := by
          simpa [sub_neg_eq_add, Complex.add_re] using Complex.abs_re_le_norm (z - (-1))
        exact hre.trans_lt ((spectrum.norm_le_norm_of_mem hz1).trans_lt hnear)
      simp [χ, not_lt.mpr (show z.re ≤ 0 by linarith [(abs_lt.mp hle).2])]
    rw [hcongr, cfc_zero ℂ (g x₁)]
  have hrange : IsPreconnected (Set.range fun x : X ↦ ‖P x‖) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image (fun x ↦ ‖P x‖) (continuous_norm.comp P.continuous).continuousOn
  have h0_mem : (0 : ℝ) ∈ Set.range fun x : X ↦ ‖P x‖ := ⟨x₁, by simp [hPx₁]⟩
  have h1_mem : (1 : ℝ) ∈ Set.range fun x : X ↦ ‖P x‖ := ⟨x₀, by simp [hPx₀]⟩
  obtain ⟨x, hx⟩ : (1 / 2 : ℝ) ∈ Set.range fun x : X ↦ ‖P x‖ :=
    hrange.Icc_subset h0_mem h1_mem ⟨by norm_num, by norm_num⟩
  have hsq : ‖P x‖ ^ 2 = ‖P x‖ := by
    have hpx : IsStarProjection (P x) :=
      ⟨congrArg (fun h : C(X, D) ↦ h x) hP_proj.isIdempotentElem.eq,
       congrArg (fun h : C(X, D) ↦ h x) hP_proj.isSelfAdjoint.star_eq⟩
    rw [sq, ← CStarRing.norm_star_mul_self, hpx.isSelfAdjoint.star_eq, hpx.isIdempotentElem.eq]
  have hx' : ‖P x‖ = 1 / 2 := hx
  nlinarith

/-- For any nontrivial unital $C^*$-algebra `D`, $C([0, 1], D)$ does not have real rank zero. -/
theorem not_hasRealRankZero_continuousMap_unitInterval (D : Type*) [CStarAlgebra D]
    [Nontrivial D] : ¬ HasRealRankZero C(unitInterval, D) :=
  not_hasRealRankZero_continuousMap_of_connected
    ⟨fun t : unitInterval ↦ 2 * (t : ℝ) - 1,
      (continuous_const.mul continuous_subtypeVal).sub continuous_const⟩
    (x₀ := 1) (x₁ := 0) (by norm_num) (by norm_num)

/-- For any nontrivial unital $C^*$-algebra `D`, $C(\mathbb{T}, D)$ does not have real rank zero. -/
theorem not_hasRealRankZero_continuousMap_circle (D : Type*) [CStarAlgebra D]
    [Nontrivial D] : ¬ HasRealRankZero C(Circle, D) :=
  not_hasRealRankZero_continuousMap_of_connected
    ⟨fun z : Circle ↦ (z : ℂ).re, Complex.continuous_re.comp continuous_subtypeVal⟩
    (x₀ := 1) (x₁ := -1) (by simp) (by simp)

end RealRankZero

/-! ### Section 2: Primitive Ideal Space and Topological Dimension Zero -/

section PrimitiveIdealSpace

universe u

/-- A two-sided ideal `P` of a complex $C^*$-algebra `A : Type u` is **primitive** if it is the
kernel of a topologically irreducible $*$-representation of `A` on a Hilbert space in `Type u`. -/
def IsPrimitiveIdeal {A : Type u} [NonUnitalCStarAlgebra A] (P : TwoSidedIdeal A) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ P = TwoSidedIdeal.ker π

/-- Definitional equality for `CStarAlgebra.IsPrimitiveIdeal`. -/
theorem isPrimitiveIdeal_def {A : Type u} [NonUnitalCStarAlgebra A] (P : TwoSidedIdeal A) :
    IsPrimitiveIdeal P =
      (∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ P = TwoSidedIdeal.ker π) := rfl

/-- Characterization of `CStarAlgebra.IsPrimitiveIdeal` as kernels of irreducible
$*$-representations. -/
@[simp, grind =]
theorem isPrimitiveIdeal_iff {A : Type u} [NonUnitalCStarAlgebra A] {P : TwoSidedIdeal A} :
    IsPrimitiveIdeal P ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), π.IsIrreducible ∧ P = TwoSidedIdeal.ker π := Iff.rfl

/-- Every primitive ideal of a $C^*$-algebra is norm-closed. -/
theorem IsPrimitiveIdeal.isClosed {A : Type u} [NonUnitalCStarAlgebra A] {P : TwoSidedIdeal A}
    (hP : IsPrimitiveIdeal P) : IsClosed (P : Set A) := by
  rcases hP with ⟨_, _, _, _, π, -, rfl⟩; exact NonUnitalStarAlgHom.isClosed_ker π

/-- Every primitive ideal of a $C^*$-algebra is proper (`P ≠ ⊤`). -/
theorem IsPrimitiveIdeal.ne_top {A : Type u} [NonUnitalCStarAlgebra A] {P : TwoSidedIdeal A}
    (hP : IsPrimitiveIdeal P) : P ≠ ⊤ := by
  rcases hP with ⟨_, _, _, _, π, hπ, rfl⟩
  intro htop
  exact hπ.1 (NonUnitalStarAlgHom.ext fun a ↦ (TwoSidedIdeal.mem_ker π).mp (by rw [htop]; trivial))

/-- Every primitive ideal is prime in the ideal lattice: if `I ⊓ J ≤ P`, then `I ≤ P` or `J ≤ P`. -/
theorem IsPrimitiveIdeal.le_or_le_of_inf_le {A : Type u} [NonUnitalCStarAlgebra A]
    {P I J : TwoSidedIdeal A} (hP : IsPrimitiveIdeal P) (hIJ : I ⊓ J ≤ P) :
    I ≤ P ∨ J ≤ P := by
  by_contra h; push Not at h; obtain ⟨hI, hJ⟩ := h
  rcases hP with ⟨H, _, _, _, π, hπ, rfl⟩
  obtain ⟨a, haI, hπa⟩ : ∃ a ∈ I, π a ≠ 0 := by
    by_contra ha; push Not at ha; exact hI fun a haI ↦ (TwoSidedIdeal.mem_ker π).mpr (ha a haI)
  obtain ⟨b, hbJ, hπb⟩ : ∃ b ∈ J, π b ≠ 0 := by
    by_contra hb; push Not at hb; exact hJ fun b hbJ ↦ (TwoSidedIdeal.mem_ker π).mpr (hb b hbJ)
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H, π b ξ ≠ 0 := by
    by_contra h0; push Not at h0; exact hπb (ContinuousLinearMap.ext h0)
  obtain ⟨η, hη⟩ : ∃ η : H, π a η ≠ 0 := by
    by_contra h0; push Not at h0; exact hπa (ContinuousLinearMap.ext h0)
  have hdense : DenseRange (fun x : A ↦ π x (π b ξ)) :=
    (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hπ).2 _ hξ
  obtain ⟨x, hx⟩ := hdense.exists_mem_open (isOpen_ne.preimage (π a).continuous) ⟨η, hη⟩
  have hzero : π (a * x * b) = 0 := (TwoSidedIdeal.mem_ker π).mp <|
    hIJ ⟨I.mul_mem_right _ b (I.mul_mem_right a x haI), J.mul_mem_left (a * x) b hbJ⟩
  apply hx
  have hval : π (a * x * b) ξ = π a (π x (π b ξ)) := by simp [map_mul, mul_apply_eq_comp]
  rw [← hval, hzero, zero_apply]

/-- The **primitive ideal space** $\mathrm{Prim}(A)$ of a complex $C^*$-algebra `A`. -/
@[ext]
structure PrimIdealSpace (A : Type u) [NonUnitalCStarAlgebra A] : Type u where
  /-- The underlying primitive two-sided ideal. -/
  ideal : TwoSidedIdeal A
  /-- Witness that `ideal` is primitive. -/
  isPrimitive : IsPrimitiveIdeal ideal

/-- The hull-kernel open set $U_J = \{P \in \mathrm{Prim}(A) : J \not\le P\}$ associated to a
two-sided ideal `J` of `A`. -/
def primOpen {A : Type u} [NonUnitalCStarAlgebra A] (J : TwoSidedIdeal A) :
    Set (PrimIdealSpace A) :=
  {P | ¬ (J ≤ P.ideal)}

/-- Definitional unfolding of `CStarAlgebra.primOpen`. -/
theorem primOpen_def {A : Type u} [NonUnitalCStarAlgebra A] (J : TwoSidedIdeal A) :
    primOpen J = {P : PrimIdealSpace A | ¬ (J ≤ P.ideal)} := rfl

/-- Membership characterization of `CStarAlgebra.primOpen`. -/
@[simp, grind =]
theorem mem_primOpen_iff {A : Type u} [NonUnitalCStarAlgebra A] {J : TwoSidedIdeal A}
    {P : PrimIdealSpace A} : P ∈ primOpen J ↔ ¬ (J ≤ P.ideal) := Iff.rfl

/-- `primOpen ⊥ = ∅`. -/
@[simp]
theorem primOpen_bot {A : Type u} [NonUnitalCStarAlgebra A] :
    primOpen (⊥ : TwoSidedIdeal A) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ h ↦ h bot_le

/-- `primOpen ⊤ = Set.univ`. -/
@[simp]
theorem primOpen_top {A : Type u} [NonUnitalCStarAlgebra A] :
    primOpen (⊤ : TwoSidedIdeal A) = Set.univ :=
  Set.eq_univ_of_forall fun P h ↦ P.isPrimitive.ne_top (top_unique h)

/-- `primOpen` preserves binary intersections: $U_{I \cap J} = U_I \cap U_J$. -/
@[simp]
theorem primOpen_inf {A : Type u} [NonUnitalCStarAlgebra A] (I J : TwoSidedIdeal A) :
    primOpen (I ⊓ J) = primOpen I ∩ primOpen J := by
  ext P; simp only [mem_primOpen_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun hI ↦ h (inf_le_left.trans hI), fun hJ ↦ h (inf_le_right.trans hJ)⟩,
    fun ⟨hI, hJ⟩ hIJ ↦ (P.isPrimitive.le_or_le_of_inf_le hIJ).elim hI hJ⟩

/-- `primOpen` sends arbitrary ideal suprema to unions:
$U_{\bigsqcup S} = \bigcup_{J \in S} U_J$. -/
theorem primOpen_sSup {A : Type u} [NonUnitalCStarAlgebra A] (S : Set (TwoSidedIdeal A)) :
    primOpen (sSup S) = ⋃ J ∈ S, primOpen J := by
  ext P; simp only [mem_primOpen_iff, Set.mem_iUnion, sSup_le_iff]; push Not
  exact ⟨fun ⟨J, hJS, hJ⟩ ↦ ⟨J, hJS, hJ⟩, fun ⟨J, hJS, hJ⟩ ↦ ⟨J, hJS, hJ⟩⟩

/-- The **Jacobson hull-kernel topology** on `PrimIdealSpace A`. -/
instance instTopologicalSpacePrimIdealSpace (A : Type u) [NonUnitalCStarAlgebra A] :
    TopologicalSpace (PrimIdealSpace A) where
  IsOpen U := ∃ J : TwoSidedIdeal A, U = primOpen J
  isOpen_univ := ⟨⊤, primOpen_top.symm⟩
  isOpen_inter := by rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩; exact ⟨I ⊓ J, (primOpen_inf I J).symm⟩
  isOpen_sUnion := fun S hS ↦ ⟨sSup {J : TwoSidedIdeal A | primOpen J ∈ S}, by
    rw [primOpen_sSup]; ext P
    simp only [Set.mem_sUnion, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨U, hUS, hPU⟩ ↦ by obtain ⟨J, rfl⟩ := hS U hUS; exact ⟨J, hUS, hPU⟩,
      fun ⟨J, hJS, hPJ⟩ ↦ ⟨primOpen J, hJS, hPJ⟩⟩⟩

/-- Characterization of open sets in `PrimIdealSpace A`. -/
theorem isOpen_primIdealSpace_iff {A : Type u} [NonUnitalCStarAlgebra A]
    {U : Set (PrimIdealSpace A)} :
    IsOpen U ↔ ∃ J : TwoSidedIdeal A, U = primOpen J := Iff.rfl

/-- Every hull-kernel set `primOpen J` is open in `PrimIdealSpace A`. -/
theorem isOpen_primOpen {A : Type u} [NonUnitalCStarAlgebra A] (J : TwoSidedIdeal A) :
    IsOpen (primOpen J) := ⟨J, rfl⟩

/-- `PrimIdealSpace A` with the Jacobson hull-kernel topology is always a $T_0$ space. -/
instance instT0SpacePrimIdealSpace (A : Type u) [NonUnitalCStarAlgebra A] :
    T0Space (PrimIdealSpace A) := by
  rw [t0Space_iff_inseparable]
  intro P Q hPQ
  refine PrimIdealSpace.ext (le_antisymm ?_ ?_)
  · by_contra hle; exact ((hPQ.mem_open_iff (isOpen_primOpen P.ideal)).mpr hle) le_rfl
  · by_contra hle; exact ((hPQ.mem_open_iff (isOpen_primOpen Q.ideal)).mp hle) le_rfl

/-- A complex $C^*$-algebra `A` has **topological dimension zero** (Brown–Pedersen /
Pasnicu–Rørdam) if `PrimIdealSpace A` admits a topological basis consisting of compact-open
subsets. -/
def HasTopologicalDimensionZero (A : Type u) [NonUnitalCStarAlgebra A] : Prop :=
  IsTopologicalBasis {U : Set (PrimIdealSpace A) | IsOpen U ∧ IsCompact U}

/-- Definitional equality for `CStarAlgebra.HasTopologicalDimensionZero`. -/
theorem hasTopologicalDimensionZero_def (A : Type u) [NonUnitalCStarAlgebra A] :
    HasTopologicalDimensionZero A =
      IsTopologicalBasis {U : Set (PrimIdealSpace A) | IsOpen U ∧ IsCompact U} := rfl

/-- Characterization of `CStarAlgebra.HasTopologicalDimensionZero` as having a basis of
compact-open subsets of `PrimIdealSpace A`. -/
@[simp, grind =]
theorem hasTopologicalDimensionZero_iff (A : Type u) [NonUnitalCStarAlgebra A] :
    HasTopologicalDimensionZero A ↔
      IsTopologicalBasis {U : Set (PrimIdealSpace A) | IsOpen U ∧ IsCompact U} := Iff.rfl

private lemma isTopologicalBasis_compactOpen_of_homeomorph {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : X ≃ₜ Y)
    (hX : IsTopologicalBasis {U : Set X | IsOpen U ∧ IsCompact U}) :
    IsTopologicalBasis {V : Set Y | IsOpen V ∧ IsCompact V} := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ hV ↦ hV.1) fun y V hyV hVo ↦ ?_
  obtain ⟨U, ⟨hUo, hUc⟩, hyU, hUsub⟩ :=
    hX.exists_subset_of_mem_open (show f.symm y ∈ f ⁻¹' V by simpa using hyV)
      (hVo.preimage f.continuous)
  refine ⟨f '' U, ⟨f.isOpenMap U hUo, hUc.image f.continuous⟩,
    ⟨f.symm y, hyU, f.apply_symm_apply y⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact hUsub hx

/-- Pulling back a primitive ideal along a $*$-isomorphism preserves primitivity. -/
theorem _root_.StarAlgEquiv.isPrimitiveIdeal_comap {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) {P : TwoSidedIdeal B}
    (hP : IsPrimitiveIdeal P) : IsPrimitiveIdeal (P.comap e.toNonUnitalStarAlgHom) := by
  rcases hP with ⟨H, _, _, _, π, hπ, rfl⟩
  let π' : A →⋆ₙₐ[ℂ] (H →L[ℂ] H) := π.comp e.toNonUnitalStarAlgHom
  have hπ'_irr : π'.IsIrreducible :=
    ⟨fun h0 ↦ hπ.1 (NonUnitalStarAlgHom.ext fun b ↦ by
      simpa [π'] using DFunLike.congr_fun h0 (e.symm b)),
     fun K hK hinv ↦ hπ.2 K hK fun b ξ hξ ↦ by simpa [π'] using hinv (e.symm b) ξ hξ⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, π', hπ'_irr,
    TwoSidedIdeal.ext fun a ↦ by simp [π', TwoSidedIdeal.mem_comap, TwoSidedIdeal.mem_ker]⟩

/-- A $*$-isomorphism `e : A ≃⋆ₐ[ℂ] B` induces a canonical homeomorphism
`PrimIdealSpace A ≃ₜ PrimIdealSpace B`. -/
noncomputable def _root_.StarAlgEquiv.primIdealSpaceHomeomorph {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    PrimIdealSpace A ≃ₜ PrimIdealSpace B where
  toFun P := ⟨P.ideal.comap e.symm.toNonUnitalStarAlgHom, e.symm.isPrimitiveIdeal_comap
      P.isPrimitive⟩
  invFun Q := ⟨Q.ideal.comap e.toNonUnitalStarAlgHom, e.isPrimitiveIdeal_comap Q.isPrimitive⟩
  left_inv P := PrimIdealSpace.ext <| TwoSidedIdeal.ext fun a ↦ by simp [TwoSidedIdeal.mem_comap]
  right_inv Q := PrimIdealSpace.ext <| TwoSidedIdeal.ext fun b ↦ by simp [TwoSidedIdeal.mem_comap]
  continuous_toFun := by
    rw [continuous_def]; rintro _ ⟨J, rfl⟩
    refine ⟨J.comap e.toNonUnitalStarAlgHom, Set.ext fun P ↦ ?_⟩
    simp only [Set.mem_preimage, mem_primOpen_iff]
    exact not_congr
      ⟨fun h a ha ↦ by
         simpa [TwoSidedIdeal.mem_comap] using h ((TwoSidedIdeal.mem_comap _).mp ha),
       fun h b hb ↦ by
         have hb' : e.symm b ∈ J.comap e.toNonUnitalStarAlgHom := by
           simpa [TwoSidedIdeal.mem_comap] using hb
         exact (TwoSidedIdeal.mem_comap e.symm.toNonUnitalStarAlgHom).mpr (h hb')⟩
  continuous_invFun := by
    rw [continuous_def]; rintro _ ⟨I, rfl⟩
    refine ⟨I.comap e.symm.toNonUnitalStarAlgHom, Set.ext fun Q ↦ ?_⟩
    simp only [Set.mem_preimage, mem_primOpen_iff]
    exact not_congr
      ⟨fun h b hb ↦ by
         simpa [TwoSidedIdeal.mem_comap] using h ((TwoSidedIdeal.mem_comap _).mp hb),
       fun h a ha ↦ by
         have ha' : e a ∈ I.comap e.symm.toNonUnitalStarAlgHom := by
           simpa [TwoSidedIdeal.mem_comap] using ha
         exact (TwoSidedIdeal.mem_comap e.toNonUnitalStarAlgHom).mpr (h ha')⟩

/-- Having topological dimension zero is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.hasTopologicalDimensionZero_iff {A B : Type u}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    HasTopologicalDimensionZero A ↔ HasTopologicalDimensionZero B :=
  ⟨isTopologicalBasis_compactOpen_of_homeomorph e.primIdealSpaceHomeomorph,
   isTopologicalBasis_compactOpen_of_homeomorph e.primIdealSpaceHomeomorph.symm⟩

/-- If `PrimIdealSpace A` is finite, then every open subset is compact and `A` has topological
dimension zero. -/
theorem hasTopologicalDimensionZero_of_finite_primIdealSpace {A : Type u}
    [NonUnitalCStarAlgebra A] [Finite (PrimIdealSpace A)] :
    HasTopologicalDimensionZero A := by
  rw [hasTopologicalDimensionZero_iff]
  have heq : {U : Set (PrimIdealSpace A) | IsOpen U ∧ IsCompact U} =
      {U : Set (PrimIdealSpace A) | IsOpen U} :=
    Set.ext fun U ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, (Set.toFinite U).isCompact⟩⟩
  rw [heq]; exact isTopologicalBasis_opens

/-- If `PrimIdealSpace A` is a subsingleton, then `A` has topological dimension zero. -/
theorem hasTopologicalDimensionZero_of_subsingleton_primIdealSpace {A : Type u}
    [NonUnitalCStarAlgebra A] [Subsingleton (PrimIdealSpace A)] :
    HasTopologicalDimensionZero A :=
  hasTopologicalDimensionZero_of_finite_primIdealSpace

/-- $\mathbb{C}$ has topological dimension zero. -/
theorem hasTopologicalDimensionZero_complex : HasTopologicalDimensionZero ℂ := by
  have : Subsingleton (PrimIdealSpace ℂ) := ⟨fun P Q ↦ PrimIdealSpace.ext <| by
    have hbot (R : PrimIdealSpace ℂ) : R.ideal = ⊥ := by
      by_contra hne
      obtain ⟨z, hz, hz0⟩ : ∃ z ∈ R.ideal, z ≠ 0 := by
        by_contra h; push Not at h
        exact hne (TwoSidedIdeal.ext fun w ↦
          ⟨fun hw ↦ by rw [TwoSidedIdeal.mem_bot]; exact h w hw,
           fun hw ↦ by rw [TwoSidedIdeal.mem_bot] at hw; exact hw.symm ▸ R.ideal.zero_mem⟩)
      have h1 : (1 : ℂ) ∈ R.ideal := by
        simpa [inv_mul_cancel₀ hz0] using R.ideal.mul_mem_left z⁻¹ z hz
      exact R.isPrimitive.ne_top (TwoSidedIdeal.ext fun w ↦
        ⟨fun _ ↦ trivial, fun _ ↦ by simpa using R.ideal.mul_mem_left w 1 h1⟩)
    rw [hbot P, hbot Q]⟩
  exact hasTopologicalDimensionZero_of_subsingleton_primIdealSpace

/-- Every complex matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ has topological dimension zero. -/
theorem hasTopologicalDimensionZero_cstarMatrix (k : ℕ) :
    HasTopologicalDimensionZero (CStarMatrix (Fin k) (Fin k) ℂ) := by
  have : Subsingleton (PrimIdealSpace (CStarMatrix (Fin k) (Fin k) ℂ)) :=
    ⟨fun P Q ↦ PrimIdealSpace.ext <| by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exfalso
        have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
          ⟨fun _ _ ↦ CStarMatrix.ext fun i _ ↦ Fin.elim0 i⟩
        exact P.isPrimitive.ne_top (TwoSidedIdeal.ext fun M ↦
          ⟨fun _ ↦ trivial, fun _ ↦ (Subsingleton.elim M 0).symm ▸ P.ideal.zero_mem⟩)
      · have hbot (R : PrimIdealSpace (CStarMatrix (Fin k) (Fin k) ℂ)) : R.ideal = ⊥ := by
          by_contra hne
          obtain ⟨M, hMR, hM0⟩ : ∃ M ∈ R.ideal, M ≠ 0 := by
            by_contra h; push Not at h
            exact hne (TwoSidedIdeal.ext fun N ↦
              ⟨fun hN ↦ by rw [TwoSidedIdeal.mem_bot]; exact h N hN,
               fun hN ↦ by rw [TwoSidedIdeal.mem_bot] at hN; exact hN.symm ▸ R.ideal.zero_mem⟩)
          obtain ⟨a, b, hab⟩ : ∃ a b : Fin k, M a b ≠ 0 := by
            by_contra h; push Not at h; exact hM0 (CStarMatrix.ext fun a b ↦ h a b)
          let E (i j : Fin k) : CStarMatrix (Fin k) (Fin k) ℂ :=
            CStarMatrix.ofMatrix (Matrix.single i j (1 : ℂ))
          have hunit (i : Fin k) : E i i ∈ R.ideal := by
            have hprod : ((M a b)⁻¹ • E i a) * M * E b i = E i i := by
              apply CStarMatrix.ofMatrix.symm.injective; ext r s
              rw [CStarMatrix.ofMatrix_symm_mul, CStarMatrix.ofMatrix_symm_mul]
              change (((M a b)⁻¹ • Matrix.single i a (1 : ℂ)) * CStarMatrix.ofMatrix.symm M *
                Matrix.single b i (1 : ℂ)) r s = Matrix.single i i (1 : ℂ) r s
              simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply,
                smul_eq_mul]
              rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp),
                Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]
              by_cases hir : i = r <;> by_cases his : i = s <;>
                simp [hir, his, inv_mul_cancel₀ hab]
            rw [← hprod]; exact R.ideal.mul_mem_right _ _ (R.ideal.mul_mem_left _ _ hMR)
          have h1 : (1 : CStarMatrix (Fin k) (Fin k) ℂ) ∈ R.ideal := by
            have hsum : (1 : CStarMatrix (Fin k) (Fin k) ℂ) = ∑ i : Fin k, E i i := by
              ext r s
              change (1 : Matrix (Fin k) (Fin k) ℂ) r s =
                (∑ i : Fin k, Matrix.single i i (1 : ℂ)) r s
              rw [Matrix.one_apply, Matrix.sum_apply]
              rw [Finset.sum_eq_single r (fun _ _ h ↦ by simp [Matrix.single, h]) (by simp)]
              by_cases hrs : r = s <;> simp [Matrix.single, hrs]
            rw [hsum]; exact R.ideal.finsetSum_mem Finset.univ _ fun i _ ↦ hunit i
          exact R.isPrimitive.ne_top (TwoSidedIdeal.ext fun N ↦
            ⟨fun _ ↦ trivial, fun _ ↦ by simpa using R.ideal.mul_mem_left N 1 h1⟩)
        rw [hbot P, hbot Q]⟩
  exact hasTopologicalDimensionZero_of_subsingleton_primIdealSpace

/-- $\mathbb{C} \times \mathbb{C}$ has topological dimension zero. -/
theorem hasTopologicalDimensionZero_complex_prod : HasTopologicalDimensionZero (ℂ × ℂ) := by
  let I₁ : TwoSidedIdeal (ℂ × ℂ) := TwoSidedIdeal.ker (NonUnitalStarAlgHom.fst ℂ ℂ ℂ)
  let I₂ : TwoSidedIdeal (ℂ × ℂ) := TwoSidedIdeal.ker (NonUnitalStarAlgHom.snd ℂ ℂ ℂ)
  have hclass (P : PrimIdealSpace (ℂ × ℂ)) : P.ideal = I₁ ∨ P.ideal = I₂ := by
    have hinf : I₁ ⊓ I₂ ≤ P.ideal := by
      rintro ⟨a, b⟩ ⟨ha, hb⟩
      have ha0 : a = 0 := ha; have hb0 : b = 0 := hb; subst ha0; subst hb0
      exact P.ideal.zero_mem
    rcases P.isPrimitive.le_or_le_of_inf_le hinf with h1 | h2
    · left; refine le_antisymm (fun ⟨a, b⟩ hab ↦ ?_) h1
      by_contra ha0
      have hmul : (a⁻¹, (0 : ℂ)) * (a, b) = (1, 0) :=
        Prod.ext (inv_mul_cancel₀ ha0) (zero_mul b)
      have h10 : ((1 : ℂ), (0 : ℂ)) ∈ P.ideal :=
        hmul ▸ P.ideal.mul_mem_left (a⁻¹, (0 : ℂ)) (a, b) hab
      have hadd : ((1 : ℂ), (0 : ℂ)) + (0, 1) = (1 : ℂ × ℂ) :=
        Prod.ext (add_zero 1) (zero_add 1)
      have h11 : (1 : ℂ × ℂ) ∈ P.ideal :=
        hadd ▸ P.ideal.add_mem h10 (h1 (by rfl : ((0 : ℂ), 1) ∈ I₁))
      exact P.isPrimitive.ne_top (TwoSidedIdeal.ext fun x ↦
        ⟨fun _ ↦ trivial, fun _ ↦ by simpa using P.ideal.mul_mem_left x 1 h11⟩)
    · right; refine le_antisymm (fun ⟨a, b⟩ hab ↦ ?_) h2
      by_contra hb0
      have hmul : ((0 : ℂ), b⁻¹) * (a, b) = (0, 1) :=
        Prod.ext (zero_mul a) (inv_mul_cancel₀ hb0)
      have h01 : ((0 : ℂ), (1 : ℂ)) ∈ P.ideal :=
        hmul ▸ P.ideal.mul_mem_left ((0 : ℂ), b⁻¹) (a, b) hab
      have hadd : ((1 : ℂ), (0 : ℂ)) + (0, 1) = (1 : ℂ × ℂ) :=
        Prod.ext (add_zero 1) (zero_add 1)
      have h11 : (1 : ℂ × ℂ) ∈ P.ideal :=
        hadd ▸ P.ideal.add_mem (h2 (by rfl : ((1 : ℂ), 0) ∈ I₂)) h01
      exact P.isPrimitive.ne_top (TwoSidedIdeal.ext fun x ↦
        ⟨fun _ ↦ trivial, fun _ ↦ by simpa using P.ideal.mul_mem_left x 1 h11⟩)
  have : Finite (PrimIdealSpace (ℂ × ℂ)) :=
    Finite.of_injective (fun P : PrimIdealSpace (ℂ × ℂ) ↦ (P.ideal = I₁ : Prop)) fun P Q h ↦
      PrimIdealSpace.ext <| by
        rcases hclass P with hP | hP <;> rcases hclass Q with hQ | hQ
        · rw [hP, hQ]
        · exfalso; have hI : I₂ = I₁ := (eq_iff_iff.mp h).mp hP ▸ hQ.symm
          exact one_ne_zero (hI ▸ (rfl : ((1 : ℂ), (0 : ℂ)) ∈ I₂) : ((1 : ℂ), (0 : ℂ)) ∈ I₁)
        · exfalso; have hI : I₂ = I₁ := (eq_iff_iff.mp h).mpr hQ ▸ hP.symm
          exact one_ne_zero (hI ▸ (rfl : ((1 : ℂ), (0 : ℂ)) ∈ I₂) : ((1 : ℂ), (0 : ℂ)) ∈ I₁)
        · rw [hP, hQ]
  exact hasTopologicalDimensionZero_of_finite_primIdealSpace

/-- For any compact space `X : Type` and point `x : X`, the kernel of point evaluation at `x`
is a primitive ideal of $C(X, \mathbb{C})$. -/
theorem isPrimitiveIdeal_ker_eval {X : Type} [TopologicalSpace X] [CompactSpace X] (x : X) :
    IsPrimitiveIdeal
      (TwoSidedIdeal.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom) := by
  let π : C(X, ℂ) →⋆ₙₐ[ℂ] (ℂ →L[ℂ] ℂ) :=
    ((StarAlgHom.ofId ℂ (ℂ →L[ℂ] ℂ)).comp
      (ContinuousMap.evalStarAlgHom ℂ ℂ x)).toNonUnitalStarAlgHom
  have hπ_irr : π.IsIrreducible := by
    refine ⟨fun h0 ↦ by simpa [π] using DFunLike.congr_fun (DFunLike.congr_fun h0 1) 1,
      fun K _ _ ↦ (eq_or_ne K ⊥).imp_right fun hbot ↦ ?_⟩
    obtain ⟨c, hcK, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    exact eq_top_iff.mpr fun z _ ↦ by
      simpa [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc0] using K.smul_mem (z * c⁻¹) hcK
  refine ⟨ℂ, inferInstance, inferInstance, inferInstance, π, hπ_irr, TwoSidedIdeal.ext fun f ↦ ?_⟩
  simp only [TwoSidedIdeal.mem_ker, StarAlgHom.coe_toNonUnitalStarAlgHom,
    ContinuousMap.evalStarAlgHom_apply, π, StarAlgHom.comp_apply, StarAlgHom.ofId_apply]
  exact ⟨fun h0 ↦ by simp [h0],
    fun h0 ↦ by simpa [Algebra.algebraMap_eq_smul_one] using DFunLike.congr_fun h0 1⟩

/-- For every compact Hausdorff space `X : Type`, the primitive ideal space
`PrimIdealSpace C(X, ℂ)` is homeomorphic to `X` via `x ↦ ker (ev_x)`. -/
noncomputable def primIdealSpaceContinuousMapHomeomorph (X : Type)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    X ≃ₜ PrimIdealSpace C(X, ℂ) := by
  let evalKer (x : X) : PrimIdealSpace C(X, ℂ) :=
    ⟨TwoSidedIdeal.ker (ContinuousMap.evalStarAlgHom ℂ ℂ x).toNonUnitalStarAlgHom,
      isPrimitiveIdeal_ker_eval x⟩
  have hinj : Function.Injective evalKer := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (Set.disjoint_singleton.mpr hne)
    let g : C(X, ℂ) := ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hker : (evalKer x).ideal = (evalKer y).ideal := congrArg PrimIdealSpace.ideal hxy
    have hgx_mem : g ∈ (evalKer x).ideal := by
      rw [TwoSidedIdeal.mem_ker]
      change (f x : ℂ) = 0
      rw [hf0 (Set.mem_singleton x), Pi.zero_apply, Complex.ofReal_zero]
    have hgy_mem : g ∈ (evalKer y).ideal := hker ▸ hgx_mem
    have hgy : g y = 0 := hgy_mem
    simp [g, hf1 (Set.mem_singleton y)] at hgy
  have hsurj : Function.Surjective evalKer := fun P ↦ by
    rcases P.isPrimitive with ⟨H, _, _, _, π, hπ, hPeq⟩
    have hnt : Nontrivial H :=
      (NonUnitalStarAlgHom.isIrreducible_iff_nontrivial_and_forall_denseRange.mp hπ).1
    have hcomm : π.commutant = ⊥ :=
      (NonUnitalStarAlgHom.isIrreducible_iff_ne_zero_and_commutant_eq_bot.mp hπ).2
    have hscal : ∀ f : C(X, ℂ), ∃ c : ℂ, π f = algebraMap ℂ (H →L[ℂ] H) c := fun f ↦ by
      have hmem : π f ∈ π.commutant := NonUnitalStarAlgHom.mem_commutant_iff.mpr fun g ↦ by
        rw [← map_mul, ← map_mul, mul_comm]
      rw [hcomm, VonNeumannAlgebra.mem_bot] at hmem
      rcases hmem with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
    choose χ hχ using hscal
    have hχ_inj : ∀ {c₁ c₂ : ℂ}, algebraMap ℂ (H →L[ℂ] H) c₁ = algebraMap ℂ (H →L[ℂ] H) c₂ →
        c₁ = c₂ := fun h ↦ by
      obtain ⟨ξ, hξ⟩ := exists_ne (0 : H)
      have h1 := DFunLike.congr_fun h ξ
      simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self] at h1
      exact smul_left_injective ℂ hξ h1
    have hχ_one : χ 1 = 1 := by
      have ⟨f, hf⟩ : ∃ f : C(X, ℂ), χ f ≠ 0 := by
        by_contra h0; push Not at h0
        exact hπ.1 (NonUnitalStarAlgHom.ext fun f ↦ by rw [hχ f, h0 f, map_zero]; rfl)
      exact mul_left_cancel₀ hf <| by
        rw [mul_one]; exact hχ_inj (by rw [map_mul, ← hχ f, ← hχ 1, ← map_mul, mul_one])
    have hker_eq (f : C(X, ℂ)) : f ∈ P.ideal ↔ χ f = 0 := by
      rw [hPeq, TwoSidedIdeal.mem_ker, hχ f]
      exact ⟨fun h ↦ hχ_inj (by rw [h, map_zero]), fun h ↦ by rw [h, map_zero]⟩
    have hex_pt : ∃ x : X, ∀ f ∈ P.ideal, f x = 0 := by
      by_contra hno; push Not at hno
      obtain ⟨s, hsP, hsfin, hscov⟩ := isCompact_univ.elim_finite_subcover_image
        (fun (f : C(X, ℂ)) _ ↦ isOpen_ne.preimage f.continuous)
        (fun x _ ↦ by obtain ⟨f, hfP, hfx⟩ := hno x; exact Set.mem_iUnion₂.mpr ⟨f, hfP, hfx⟩)
      let F : Finset C(X, ℂ) := hsfin.toFinset
      let g : C(X, ℂ) := ∑ f ∈ F, star f * f
      have hgP : g ∈ P.ideal := P.ideal.finsetSum_mem F _ fun f hf ↦
        P.ideal.mul_mem_left (star f) f (hsP (hsfin.mem_toFinset.mp hf))
      have hg_ne (x : X) : g x ≠ 0 := fun hgx ↦ by
        obtain ⟨f, hfs, hfx⟩ := Set.mem_iUnion₂.mp (hscov (Set.mem_univ x))
        have hsum_re : (g x).re = ∑ k ∈ F, ‖k x‖ ^ 2 := by
          have hgx_eq : g x = ∑ k ∈ F, star (k x) * k x := by
            simp [g]
          rw [hgx_eq, Complex.re_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp
          (by rw [← hsum_re, hgx, Complex.zero_re]) f (hsfin.mem_toFinset.mpr hfs)
        exact hfx (norm_eq_zero.mp (sq_eq_zero_iff.mp hterm))
      let gInv : C(X, ℂ) := ⟨fun x ↦ (g x)⁻¹, continuous_iff_continuousAt.mpr fun x ↦
        g.continuous.continuousAt.inv₀ (hg_ne x)⟩
      have h1P : (1 : C(X, ℂ)) ∈ P.ideal := by
        have h1eq : (1 : C(X, ℂ)) = gInv * g :=
          ContinuousMap.ext fun x ↦ (inv_mul_cancel₀ (hg_ne x)).symm
        rw [h1eq]; exact P.ideal.mul_mem_left gInv g hgP
      exact one_ne_zero (hχ_one ▸ (hker_eq 1).mp h1P)
    obtain ⟨x, hx⟩ := hex_pt
    refine ⟨x, PrimIdealSpace.ext <| TwoSidedIdeal.ext fun f ↦ ⟨fun hfx ↦ ?_, fun hfP ↦ hx f hfP⟩⟩
    have hfx' : f x = 0 := hfx
    have hsub : f - χ f • (1 : C(X, ℂ)) ∈ P.ideal := (hker_eq _).mpr <| hχ_inj <| by
      rw [← hχ, map_sub, map_smul, hχ f, hχ 1, hχ_one, map_one, map_zero,
        Algebra.algebraMap_eq_smul_one, sub_self]
    have h0 : f x - χ f = 0 := by simpa using hx _ hsub
    rw [hfx', zero_sub, neg_eq_zero] at h0
    exact (hker_eq f).mpr h0
  let eBij : X ≃ PrimIdealSpace C(X, ℂ) := Equiv.ofBijective evalKer ⟨hinj, hsurj⟩
  refine Equiv.toHomeomorphOfIsInducing eBij ?_
  rw [Topology.isInducing_iff]
  ext U
  constructor
  · intro hU
    let J : TwoSidedIdeal C(X, ℂ) :=
      TwoSidedIdeal.mk' {f : C(X, ℂ) | ∀ x ∈ Uᶜ, f x = 0}
        (by intro _ _; rfl) (fun hf hg x hx ↦ by simp [hf x hx, hg x hx])
        (fun hf x hx ↦ by simp [hf x hx]) (fun {a _} hf x hx ↦ by simp [hf x hx])
        (fun {_ b} hf x hx ↦ by simp [hf x hx])
    have hmemJ (f : C(X, ℂ)) : f ∈ J ↔ ∀ y ∈ Uᶜ, f y = 0 := by
      rw [← SetLike.mem_coe, TwoSidedIdeal.coe_mk']; rfl
    refine ⟨primOpen J, isOpen_primOpen J, Set.ext fun x ↦ ?_⟩
    simp only [Set.mem_preimage, mem_primOpen_iff]
    constructor
    · intro hle; by_contra hxU; apply hle; intro f hfJ
      exact (hmemJ f).mp hfJ x hxU
    · intro hxU hle
      obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed
        hU.isClosed_compl (isClosed_singleton (x := x))
        (Set.disjoint_singleton_right.mpr (not_not.mpr hxU))
      let g : C(X, ℂ) := ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
      have hgJ : g ∈ J := (hmemJ g).mpr fun y hy ↦ by simp [g, hφ0 hy]
      have hgx : g x = 0 := hle hgJ
      simp [g, hφ1 (Set.mem_singleton x)] at hgx
  · rintro ⟨_, ⟨J, rfl⟩, rfl⟩
    have heq : eBij ⁻¹' primOpen J = ⋃ f ∈ (J : Set C(X, ℂ)), {x : X | f x ≠ 0} := by
      ext x; simp only [Set.mem_preimage, mem_primOpen_iff, Set.mem_iUnion, Set.mem_ofPred_eq]
      exact ⟨fun hnot ↦ by by_contra h; push Not at h; exact hnot fun f hf ↦ h f hf,
        fun ⟨f, hfJ, hfx⟩ hle ↦ hfx (hle hfJ)⟩
    rw [heq]; exact isOpen_biUnion fun f _ ↦ isOpen_ne.preimage f.continuous

private lemma not_hasTopologicalDimensionZero_of_connected {X : Type}
    [TopologicalSpace X] [CompactSpace X] [T2Space X] [ConnectedSpace X] [Nontrivial X] :
    ¬ HasTopologicalDimensionZero C(X, ℂ) := by
  intro hdim
  have hbasis := isTopologicalBasis_compactOpen_of_homeomorph
    (primIdealSpaceContinuousMapHomeomorph X).symm hdim
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, ⟨hUo, hUc⟩, hxU, hUsub⟩ :=
    hbasis.exists_subset_of_mem_open (Set.mem_compl_singleton_iff.mpr hxy) isOpen_compl_singleton
  rcases isClopen_iff.mp ⟨hUc.isClosed, hUo⟩ with rfl | rfl
  · exact hxU
  · exact hUsub (Set.mem_univ y) rfl

/-- $C([0, 1], \mathbb{C})$ does not have topological dimension zero. -/
theorem not_hasTopologicalDimensionZero_continuousMap_unitInterval :
    ¬ HasTopologicalDimensionZero C(unitInterval, ℂ) :=
  not_hasTopologicalDimensionZero_of_connected (X := unitInterval)

/-- $C(\mathbb{T}, \mathbb{C})$ does not have topological dimension zero. -/
theorem not_hasTopologicalDimensionZero_continuousMap_circle :
    ¬ HasTopologicalDimensionZero C(Circle, ℂ) := by
  have : Nontrivial Circle :=
    ⟨⟨1, -1, fun h ↦ by have := congrArg Subtype.val h; norm_num at this⟩⟩
  exact not_hasTopologicalDimensionZero_of_connected (X := Circle)

end PrimitiveIdealSpace

end CStarAlgebra

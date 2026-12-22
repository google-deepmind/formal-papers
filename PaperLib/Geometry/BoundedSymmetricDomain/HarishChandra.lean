/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.BoundedSymmetricDomain.JordanTriple
public import PaperLib.Geometry.BoundedSymmetricDomain.KahlerSubmanifold
public import PaperLib.Geometry.BoundedSymmetricDomain.SesquiPolynomial
public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Harish-Chandra Bounded Symmetric Domains, Curvature Pinching, and Scaled Products

Peirce cubic and spectral box-orthogonality lemmas on `Complex.HermitianJordanTriple`,
Harish-Chandra bounded symmetric domains `PaperLib.Complex.HarishChandraDomain` with canonical
Kähler potential metrics via upstream `TauCeti.leviForm`, holomorphic sectional curvature pinching
bounds, joint-Peirce spin-element irreducibility
`PaperLib.Complex.HarishChandraDomain.IsIrreducible`, Hilbert unit-ball and unit-disk models, and
`L²` scaled products (`PaperLib.Complex.piLpDomain`, `PaperLib.Complex.scaledProductPotential`,
`PaperLib.Complex.scaledProductMetric`), proved under standard Lean axioms. Polydisks,
`matrixTwoHarishChandraDomain`, and binary products `prodHarishChandraDomain` live in
`HarishChandraPolydisk` / `HarishChandraProduct`.

## Main definitions

* `PaperLib.Complex.HarishChandraDomain`: axiomatic Harish-Chandra bounded symmetric domain
  packaging a positive Hermitian Jordan triple, spectral unit ball, rank, sesqui-polynomial generic
  norm, Peirce-one dimension, and transitive biholomorphic symmetries.
* `PaperLib.Complex.HarishChandraDomain.genus`,
  `PaperLib.Complex.HarishChandraDomain.kahlerPotential`,
  `PaperLib.Complex.HarishChandraDomain.kahlerMetric`,
  `PaperLib.Complex.HarishChandraDomain.IsIrreducible`: genus, canonical Kähler potential and
  metric, and joint-Peirce spin-element irreducibility.
* `PaperLib.Complex.unitBallHarishChandraDomain`, `PaperLib.Complex.unitDiskHarishChandraDomain`,
  `PaperLib.Complex.piLpDomain`, `PaperLib.Complex.scaledProductPotential`,
  `PaperLib.Complex.scaledProductMetric`: rank-1 classical models and weighted `L²` products.

## Main results

* `PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_comm`,
  `PaperLib.Complex.HermitianJordanTriple.boxOp_eq_zero_comm`,
  `PaperLib.Complex.HermitianJordanTriple.IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal`,
  `PaperLib.Complex.HermitianJordanTriple.boxOp_sum_smul_self`,
  `PaperLib.Complex.HermitianJordanTriple.isBoxOrthogonal_of_sum_smul`.
* `PaperLib.Complex.leviForm_neg_apply_of_even`,
  `PaperLib.Complex.HarishChandraDomain.kahlerBisectionalCurvature_nonpos`,
  `PaperLib.Complex.HarishChandraDomain.neg_two_mul_sq_le_kahlerBisectionalCurvature_self`,
  `PaperLib.Complex.HarishChandraDomain.kahlerBisectionalCurvature_self_le_neg_two_div_rank_mul_sq`.
* `PaperLib.Complex.isKahlerPotentialMetricOn_scaledProductMetric`,
  `PaperLib.Complex.kahlerChristoffel_scaledProductMetric_apply`,
  `PaperLib.Complex.kahlerBisectionalCurvature_scaledProductMetric`.

## References

* Harish-Chandra (1956), *Representations of Semisimple Lie Groups, V & VI*, Amer. J. Math. 78,
  1–41 & 564–628, doi:10.2307/2372481, doi:10.2307/2372674.
* I. Satake (1981), *Algebraic Structures of Symmetric Domains*, Princeton Univ. Press,
  doi:10.1515/9781400856800.
* N. Mok (1989), *Metric Rigidity Theorems on Hermitian Locally Symmetric Manifolds*, World
  Scientific, doi:10.1142/0773.
* J. Faraut and A. Korányi (1994), *Analysis on Symmetric Cones*, Oxford Univ. Press,
  doi:10.1093/oso/9780198534778.001.0001.
-/

public section

open Filter Function Metric Set
open scoped ComplexConjugate ContDiff Matrix Topology

namespace PaperLib.Complex

open _root_.Complex

namespace HermitianJordanTriple

open _root_.Complex.HermitianJordanTriple
section PeirceAndBoxOrthogonality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (J : HermitianJordanTriple E)
/-- Symmetry of box-orthogonality: `J.IsBoxOrthogonal u v ↔ J.IsBoxOrthogonal v u`. -/
theorem isBoxOrthogonal_comm (u v : E) : J.IsBoxOrthogonal u v ↔ J.IsBoxOrthogonal v u := by
  have h : inner ℂ u (J.triple v v u) = starRingEnd ℂ (inner ℂ v (J.triple u u v)) := by
    calc inner ℂ u (J.triple v v u)
        = starRingEnd ℂ (inner ℂ (J.triple v v u) u) := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ (inner ℂ (J.triple u v v) u) := by rw [J.triple_symm v v u]
      _ = starRingEnd ℂ (inner ℂ v (J.triple v u u)) := by rw [J.inner_triple_left u v v u]
      _ = starRingEnd ℂ (inner ℂ v (J.triple u u v)) := by rw [J.triple_symm v u u]
  rw [J.isBoxOrthogonal_iff, J.isBoxOrthogonal_iff, ← J.inner_triple_self_eq_zero_iff u v,
    ← J.inner_triple_self_eq_zero_iff v u, h, map_eq_zero]

/-- Adjoint vanishing symmetry for box operators: `J.boxOp u v = 0 ↔ J.boxOp v u = 0`. -/
theorem boxOp_eq_zero_comm (u v : E) : J.boxOp u v = 0 ↔ J.boxOp v u = 0 := by
  have imp (a b : E) (hab : J.boxOp a b = 0) : J.boxOp b a = 0 := by
    ext y; refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    have h0 : J.triple a b (J.triple b a y) = 0 := by
      simpa only [boxOp_apply, LinearMap.zero_apply] using congr($hab (J.boxOp b a y))
    rw [boxOp_apply, ← J.inner_triple_left a b (J.triple b a y) y, h0, inner_zero_left]
  exact ⟨imp u v, imp v u⟩

private lemma peirce_q_and_l_of_triple_self {e : E} (he : J.triple e e e = (2 : ℂ) • e) (w : E) :
    J.triple e (J.triple e w e) e = (2 : ℂ) • (J.boxOp e e (J.boxOp e e w) - J.boxOp e e w) ∧
    J.boxOp e e (J.triple e w e) = (2 : ℂ) • J.triple e w e := by
  have hLw (z : E) : J.triple z e e = J.boxOp e e z := by rw [J.triple_symm z e e, ← J.boxOp_apply]
  have hid1 := J.jordan_triple_id w e e e e
  rw [he, map_smul, hLw w, hLw (J.boxOp e e w), ← J.boxOp_apply e e (J.boxOp e e w)] at hid1
  have hQQ : J.triple e (J.triple e w e) e =
      (2 : ℂ) • (J.boxOp e e (J.boxOp e e w) - J.boxOp e e w) := by
    calc J.triple e (J.triple e w e) e = J.boxOp e e (J.boxOp e e w) + J.boxOp e e (J.boxOp e e w) -
          (J.boxOp e e (J.boxOp e e w) - J.triple e (J.triple e w e) e +
            J.boxOp e e (J.boxOp e e w)) := by abel
      _ = (2 : ℂ) • (J.boxOp e e (J.boxOp e e w) - J.boxOp e e w) := by rw [← hid1]; module
  have hid2 := J.jordan_triple_id e e e w e
  rw [he, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    ← J.boxOp_apply e e w, ← J.boxOp_apply e e (J.triple e w e)] at hid2
  have hid3 := J.jordan_triple_id e w e e e
  rw [he, map_smul, hLw w, hLw (J.triple e w e), ← J.boxOp_apply e e (J.triple e w e)] at hid3
  have h3 : (3 : ℂ) • J.boxOp e e (J.triple e w e) = (3 : ℂ) • ((2 : ℂ) • J.triple e w e) := by
    calc (3 : ℂ) • J.boxOp e e (J.triple e w e)
        = (J.boxOp e e (J.triple e w e) - J.triple e (J.boxOp e e w) e +
            J.boxOp e e (J.triple e w e)) + J.boxOp e e (J.triple e w e) +
            J.triple e (J.boxOp e e w) e := by module
      _ = (3 : ℂ) • ((2 : ℂ) • J.triple e w e) := by rw [← hid3, hid2]; module
  exact ⟨hQQ, (smul_right_inj (by norm_num : (3 : ℂ) ≠ 0)).mp h3⟩

private lemma peirce_cubic_of_triple_self {e : E} (he : J.triple e e e = (2 : ℂ) • e) (w : E) :
    J.boxOp e e (J.boxOp e e (J.boxOp e e w)) - (3 : ℂ) • J.boxOp e e (J.boxOp e e w) + (2 : ℂ) •
    J.boxOp e e w = 0 := by
  let L : E →ₗ[ℂ] E := J.boxOp e e; obtain ⟨hQQ, -⟩ := peirce_q_and_l_of_triple_self J he w
  have hLQ := (peirce_q_and_l_of_triple_self J he (J.triple e w e)).2
  rw [hQQ, map_smul, map_sub] at hLQ
  have h2 : (2 : ℂ) • (L (L (L w)) - (3 : ℂ) • L (L w) + (2 : ℂ) • L w) = 0 := by
    calc (2 : ℂ) • (L (L (L w)) - (3 : ℂ) • L (L w) + (2 : ℂ) • L w)
        = (2 : ℂ) • (L (L (L w)) - L (L w)) - (2 : ℂ) • ((2 : ℂ) • (L (L w) - L w)) := by module
      _ = 0 := sub_eq_zero.mpr hLQ
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Peirce zero-two operator vanishing**: if `e` is a unit tripotent of `J` and
`J.IsBoxOrthogonal e v`, then `J.boxOp e v = 0`. -/
theorem IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal {J : HermitianJordanTriple E} {e v : E}
    (he : J.IsUnitTripotent e) (horth : J.IsBoxOrthogonal e v) : J.boxOp e v = 0 := by
  let L : E →ₗ[ℂ] E := J.boxOp e e; let T : E →ₗ[ℂ] E := J.boxOp e v
  let S : E →ₗ[ℂ] E := J.boxOp v e; let D : E →ₗ[ℂ] E := L - (2 : ℂ) • LinearMap.id
  have hev0 : J.triple e e v = 0 := J.isBoxOrthogonal_iff.mp horth
  have hve0 : J.triple v e e = 0 := by rw [J.triple_symm v e e, hev0]
  have hcommT : L.comp T - T.comp L = (2 : ℂ) • T := by
    have hc := J.commutator_boxOp e e e v
    rw [he.triple_self, hev0, boxOp_zero_right, sub_zero] at hc
    exact hc.trans (LinearMap.ext fun z ↦ by simp [T, boxOp_apply])
  have hTL (z : E) : T (L z) = D (T z) := by
    have hz := congr($hcommT z)
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] at hz
    calc T (L z) = L (T z) - (L (T z) - T (L z)) := by abel
      _ = D (T z) := by rw [hz]; rfl
  have hLT (x : E) : L (T x) = (2 : ℂ) • T x := by
    have hT_cub : D (D (D (T x))) - (3 : ℂ) • D (D (T x)) + (2 : ℂ) • D (T x) = 0 := by
      simpa only [map_zero, map_add, map_sub, map_smul, show J.boxOp e e = L from rfl, hTL] using
        congrArg T (peirce_cubic_of_triple_self J he.triple_self x)
    have hD_cub : D (D (D (T x))) + (3 : ℂ) • D (D (T x)) + (2 : ℂ) • D (T x) = 0 :=
      (by simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_sub,
            map_smul]; module : _ = _).trans (peirce_cubic_of_triple_self J he.triple_self (T x))
    have h6 : (6 : ℂ) • D (D (T x)) = 0 := by
      calc (6 : ℂ) • D (D (T x)) = (D (D (D (T x))) + (3 : ℂ) • D (D (T x)) + (2 : ℂ) • D (T x)) -
            (D (D (D (T x))) - (3 : ℂ) • D (D (T x)) + (2 : ℂ) • D (T x)) := by module
        _ = 0 := by rw [hD_cub, hT_cub, sub_self]
    have hDD : D (D (T x)) = 0 := (smul_eq_zero.mp h6).resolve_left (by norm_num)
    have hadj (a b : E) : inner ℂ (D a) b = inner ℂ a (D b) := by
      simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, L, boxOp_apply,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofNat,
        J.inner_triple_self_left]
    have hD0 : inner ℂ (D (T x)) (D (T x)) = 0 := by rw [hadj, hDD, inner_zero_right]
    simpa only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
      using inner_self_eq_zero.mp hD0
  have hcommS : L.comp S - S.comp L = -((2 : ℂ) • S) := by
    have hc := J.commutator_boxOp e e v e
    rw [hev0, he.triple_self, boxOp_zero_left, zero_sub] at hc
    exact hc.trans (LinearMap.ext fun z ↦ by simp [S, boxOp_apply, map_smulₛₗ, Complex.conj_ofNat])
  ext x; let y : E := J.triple e (T x) e
  have hQy : J.triple e y e = (4 : ℂ) • T x := by
    have hQQ := (peirce_q_and_l_of_triple_self J he.triple_self (T x)).1
    change J.triple e y e = (2 : ℂ) • (L (L (T x)) - L (T x)) at hQQ
    rw [hQQ, hLT x, map_smul, hLT x]; module
  have hLST : L (S (T x)) = 0 := by
    have hs := congr($hcommS (T x))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      hLT x, map_smul] at hs
    exact (sub_eq_iff_eq_add.mp hs).trans (neg_add_cancel _)
  have hid_y : (4 : ℂ) • S (T x) = -J.triple e (T y) e := by
    have h := J.jordan_triple_id v e e y e
    rw [hve0, hQy, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero, zero_sub,
      add_zero, map_smul, ← J.boxOp_apply v e (T x), ← J.boxOp_apply e v y] at h; exact h
  have h8 : (8 : ℂ) • S (T x) = 0 := by
    have hLy := (peirce_q_and_l_of_triple_self J he.triple_self (T y)).2
    have hL4 : L ((4 : ℂ) • S (T x)) = -(L (J.triple e (T y) e)) := by rw [hid_y, map_neg]
    rw [map_smul, hLST, smul_zero, show L (J.triple e (T y) e) = J.boxOp e e (J.triple e (T y) e)
      from rfl, hLy, ← smul_neg, ← hid_y, smul_smul] at hL4
    exact (by norm_num : (2 : ℂ) * 4 = 8) ▸ hL4.symm
  have hST : S (T x) = 0 := (smul_eq_zero.mp h8).resolve_left (by norm_num)
  have hinner : inner ℂ (T x) (T x) = 0 := by
    calc inner ℂ (T x) (T x) = inner ℂ (J.triple e v x) (T x) := by rw [← J.boxOp_apply]
      _ = inner ℂ x (J.triple v e (T x)) := J.inner_triple_left e v x (T x)
      _ = inner ℂ x (S (T x)) := by rw [← J.boxOp_apply]
      _ = 0 := by rw [hST, inner_zero_right]
  exact (inner_self_eq_zero (𝕜 := ℂ)).mp hinner

/-- Symmetric companion to `boxOp_eq_zero_of_isBoxOrthogonal`: `J.boxOp v e = 0`. -/
theorem IsUnitTripotent.boxOp_right_eq_zero_of_isBoxOrthogonal {J : HermitianJordanTriple E} {e v :
    E} (he : J.IsUnitTripotent e) (horth : J.IsBoxOrthogonal e v) : J.boxOp v e = 0 :=
  (boxOp_eq_zero_comm J e v).mp (IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal he horth)

/-- **Spectral diagonalization of self-box operators** along pairwise box-orthogonal unit
tripotents. -/
theorem boxOp_sum_smul_self {ι : Type*} [Fintype ι] {e : ι → E} (he : ∀ i, J.IsUnitTripotent (e i))
    (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) (c : ι → ℂ) : J.boxOp (∑ i, c i • e
    i) (∑ i, c i • e i) = ∑ i, ((‖c i‖ ^ 2 : ℝ) : ℂ) • J.boxOp (e i) (e i) := by
  classical
  ext w; simp only [J.boxOp_apply, map_sum, LinearMap.sum_apply, map_smul, map_smulₛₗ,
    LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  · rw [smul_smul, mul_comm, Complex.mul_conj', ofReal_pow]
  · rw [← J.boxOp_apply (e j) (e i) w,
      IsUnitTripotent.boxOp_eq_zero_of_isBoxOrthogonal (he j) (horth hji),
      LinearMap.zero_apply, smul_zero]

/-- If `∑ i, c i • e i` is box-orthogonal to `w` along orthogonal unit tripotents `e`, then
`J.IsBoxOrthogonal (e i) w` whenever `c i ≠ 0`. -/
theorem isBoxOrthogonal_of_sum_smul {ι : Type*} [Fintype ι] {e : ι → E} (he : ∀ i,
    J.IsUnitTripotent (e i)) (horth : Pairwise fun i j ↦ J.IsBoxOrthogonal (e i) (e j)) {c : ι → ℂ}
    {w : E} (hw : J.IsBoxOrthogonal (∑ i, c i • e i) w) {i : ι} (hci : c i ≠ 0) : J.IsBoxOrthogonal
    (e i) w := by
  have hbox := congr($(boxOp_sum_smul_self J he horth c) w)
  rw [boxOp_apply, J.isBoxOrthogonal_iff.mp hw] at hbox
  have hsum0 : ∑ j, ‖c j‖ ^ 2 * (inner ℂ w (J.triple (e j) (e j) w)).re = 0 := by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, boxOp_apply, inner_sum,
      inner_smul_right, inner_zero_right, zero_re, re_sum, re_ofReal_mul] using
      congrArg Complex.re (congrArg (inner ℂ w) hbox.symm)
  have hterm0 : ‖c i‖ ^ 2 * (inner ℂ w (J.triple (e i) (e i) w)).re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (J.re_inner_triple_self_nonneg (e j) w)).mp hsum0 i
      (Finset.mem_univ i)
  exact J.isBoxOrthogonal_iff.mpr ((J.re_inner_triple_self_eq_zero_iff (e i) w).mp
    ((mul_eq_zero.mp hterm0).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.mpr hci))))
end PeirceAndBoxOrthogonality
end HermitianJordanTriple

/-! ### Harish-Chandra bounded symmetric domains and canonical Kähler geometry -/

private lemma orthonormal_norm_sum_real_smul_sq {E ι : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {e : ι → E} (he : Orthonormal ℂ e) (s : ι → ℝ) : ‖∑ i, (s i : ℂ) • e i‖
    ^ 2 = ∑ i, s i ^ 2 := by
  classical
  rw [← (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm, sum_inner]
  have hsum : (∑ i, inner ℂ ((s i : ℂ) • e i) (∑ j, (s j : ℂ) • e j)) =
      ∑ i, ((s i ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_sum, Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [inner_smul_left, inner_smul_right, he.2 hji.symm, mul_zero, mul_zero])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he.1 i]
    simp [conj_ofReal, sq]
  rw [hsum, RCLike.re_eq_complex_re, re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ofReal_re (s i ^ 2)

private lemma fderiv_neg_apply_of_even {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : V → W} (hf : ∀ z, f (-z) = f z) (z : V) : fderiv
    ℝ f (-z) = -fderiv ℝ f z := by
  let negL : V →L[ℝ] V := -ContinuousLinearMap.id ℝ V
  by_cases hd : DifferentiableAt ℝ f z
  · have hd0 : HasFDerivAt f (fderiv ℝ f z) (negL (-z)) := by simpa [negL] using hd.hasFDerivAt
    have hcomp : HasFDerivAt f ((fderiv ℝ f z).comp negL) (-z) :=
      (hd0.comp (-z) negL.hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by simp [negL, hf])
    ext v; simp [hcomp.fderiv, negL]
  · have hd' : ¬ DifferentiableAt ℝ f (-z) := fun hdz ↦ hd <|
      ((show DifferentiableAt ℝ f (negL z) from hdz).comp z negL.differentiableAt
        ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [negL, hf])
    rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd, neg_zero]

/-- Reflection invariance of `TauCeti.leviForm` for globally even real-valued functions. -/
theorem leviForm_neg_apply_of_even {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℝ}
    (hf : ∀ z, f (-z) = f z) (z : V) : TauCeti.leviForm f (-z) = TauCeti.leviForm f z := by
  let negL : V →L[ℝ] V := -ContinuousLinearMap.id ℝ V; let g : V → V →L[ℝ] ℝ := fderiv ℝ f
  have hodd (w : V) : g (-w) = -g w := fderiv_neg_apply_of_even hf w
  have hg_even : fderiv ℝ g (-z) = fderiv ℝ g z := by
    by_cases hd : DifferentiableAt ℝ g z
    · have hd0 : HasFDerivAt g (fderiv ℝ g z) (negL (-z)) := by simpa [negL] using hd.hasFDerivAt
      have hcomp : HasFDerivAt g (-(fderiv ℝ g z).comp negL) (-z) :=
        ((hd0.comp (-z) negL.hasFDerivAt).neg).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by simp [Function.comp_def, negL, hodd])
      ext u v; simp [hcomp.fderiv, negL]
    · have hd' : ¬ DifferentiableAt ℝ g (-z) := fun hdz ↦ hd <|
        (((show DifferentiableAt ℝ g (negL z) from hdz).comp z negL.differentiableAt).neg
          ).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by simp [negL, hodd])
      rw [fderiv_zero_of_not_differentiableAt hd', fderiv_zero_of_not_differentiableAt hd]
  rw [TauCeti.leviForm_def, TauCeti.leviForm_def]
  change (fderiv ℝ g (-z)).toBilinForm.leviForm = (fderiv ℝ g z).toBilinForm.leviForm; rw [hg_even]

/-- A Harish-Chandra bounded symmetric domain in `E`, packaging `jordan`, `domain`, `rank ≥ 1`,
`genericNorm`, `peirceDim`, and transitive symmetries `symmetry` preserving `-log Re N(z, z)`. -/
@[ext] structure HarishChandraDomain (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] where
  /-- Ambient positive Hermitian Jordan triple encoding the origin curvature tensor. -/
  jordan : HermitianJordanTriple E
  /-- Underlying Harish-Chandra open spectral unit ball `D ⊆ E`. -/
  domain : Set E
  /-- Rank `r ≥ 1` of maximal orthogonal unit-tripotent frames. -/
  rank : ℕ
  /-- Normalized Hermitian sesqui-polynomial generic norm `N(z, w)`. -/
  genericNorm : E → E → ℂ
  /-- Complex Peirce-one dimension `p(D)` (so the genus is `p(D) + 2`). -/
  peirceDim : ℕ
  /-- Family of biholomorphic symmetries `symmetry a` exchanging `a ∈ domain` and `0`. -/
  symmetry : E → E → E
  /-- Positivity of the rank: `1 ≤ rank`. -/
  rank_pos : 1 ≤ rank
  /-- Openness of `domain` in `E`. -/
  isOpen_domain : IsOpen domain
  /-- Metric boundedness of `domain` in `E`. -/
  isBounded_domain : Bornology.IsBounded domain
  /-- Real convexity of `domain`. -/
  convex_domain : Convex ℝ domain
  /-- Complex balancedness of `domain`. -/
  balanced_domain : ∀ z ∈ domain, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ domain
  /-- Origin membership `0 ∈ domain`. -/
  zero_mem_domain : (0 : E) ∈ domain
  /-- `genericNorm` is a normalized Hermitian sesqui-polynomial on `E`. -/
  isSesquiPolynomial_genericNorm : IsSesquiPolynomial genericNorm
  /-- Origin-reflection invariance of the diagonal generic norm. -/
  genericNorm_neg : ∀ z : E, genericNorm (-z) (-z) = genericNorm z z
  /-- Strict positivity of `Re genericNorm(z, z)` on `domain`. -/
  re_genericNorm_pos : ∀ z ∈ domain, 0 < (genericNorm z z).re
  /-- Exhaustion compactness of `{z ∈ domain | ε ≤ Re genericNorm(z, z)}` for `0 < ε`. -/
  isCompact_sublevel : ∀ ε : ℝ, 0 < ε → IsCompact {z ∈ domain | ε ≤ (genericNorm z z).re}
  /-- Upper bound `m ≤ rank` on pairwise box-orthogonal unit-tripotent families. -/
  card_le_rank_of_isUnitTripotent : ∀ {m : ℕ} (e : Fin m → E), (∀ i, jordan.IsUnitTripotent (e i)) →
    (∀ i j, i ≠ j → jordan.IsBoxOrthogonal (e i) (e j)) → m ≤ rank
  /-- Spectral singular-value decomposition along `rank` box-orthogonal unit tripotents. -/
  exists_spectral_frame : ∀ z : E, ∃ (e : Fin rank → E) (s : Fin rank → ℝ),
    (∀ i, jordan.IsUnitTripotent (e i)) ∧ (∀ i j, i ≠ j → jordan.IsBoxOrthogonal (e i) (e j)) ∧
    (∀ i, 0 ≤ s i) ∧ z = ∑ i, (s i : ℂ) • e i ∧ (z ∈ domain ↔ ∀ i, s i < 1)
  /-- Product factorization of `genericNorm` on any maximal orthogonal unit-tripotent frame. -/
  genericNorm_sum_isUnitTripotent : ∀ (e : Fin rank → E), (∀ i, jordan.IsUnitTripotent (e i)) →
    (∀ i j, i ≠ j → jordan.IsBoxOrthogonal (e i) (e j)) → ∀ ζ η : Fin rank → ℂ,
      genericNorm (∑ i, ζ i • e i) (∑ i, η i • e i) = ∏ i, (1 - ζ i * starRingEnd ℂ (η i))
  /-- Normalization of the canonical Kähler metric at `0` to `inner ℂ`. -/
  leviForm_potential_zero : ∀ u v : E,
    TauCeti.leviForm (fun z ↦ -Real.log (genericNorm z z).re) 0 u v = inner ℂ u v
  /-- Fourth-order Levi curvature identity at `0` recovering `jordan.triple`. -/
  re_leviForm_leviForm_potential_zero : ∀ u v : E, (TauCeti.leviForm (fun z ↦
    (TauCeti.leviForm (fun w ↦ -Real.log (genericNorm w w).re) z v v).re) 0 u u).re =
      (inner ℂ v (jordan.triple u u v)).re
  /-- Basepoint vanishing `symmetry a a = 0` for `a ∈ domain`. -/
  symmetry_self : ∀ a ∈ domain, symmetry a a = 0
  /-- Origin image `symmetry a 0 = a` for `a ∈ domain`. -/
  symmetry_zero : ∀ a ∈ domain, symmetry a 0 = a
  /-- Each `symmetry a` (`a ∈ domain`) is a biholomorphic automorphism of `domain`. -/
  isBiholomorphicOn_symmetry : ∀ a ∈ domain, IsBiholomorphicOn (symmetry a) domain domain
  /-- Pullback invariance of the canonical Kähler Levi form under `symmetry a`. -/
  leviForm_potential_symmetry : ∀ a ∈ domain, ∀ z ∈ domain, ∀ u v : E,
      TauCeti.leviForm (fun w ↦ -Real.log (genericNorm w w).re) (symmetry a z)
        (fderiv ℂ (symmetry a) z u) (fderiv ℂ (symmetry a) z v) =
        TauCeti.leviForm (fun w ↦ -Real.log (genericNorm w w).re) z u v
  /-- Complex Jacobian determinant norm-squared identity at `a ∈ domain`. -/
  norm_det_fderiv_symmetry_sq : ∀ a ∈ domain,
    ‖LinearMap.det (fderiv ℂ (symmetry a) a).toLinearMap‖ ^ 2 =
      ((genericNorm a a).re) ^ (-((peirceDim + 2 : ℕ) : ℝ))
namespace HarishChandraDomain
section CanonicalMetricAndCurvature
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  (D : HarishChandraDomain E)
/-- The genus `g(D) = p(D) + 2` of a Harish-Chandra domain `D`. -/
def genus : ℕ := D.peirceDim + 2

theorem genus_def : D.genus = D.peirceDim + 2 := by rfl

@[simp] theorem two_le_genus : 2 ≤ D.genus := Nat.le_add_left 2 D.peirceDim

/-- Canonical Kähler potential `-log Re N(z, z)` of `D`. -/
noncomputable def kahlerPotential (z : E) : ℝ := -Real.log (D.genericNorm z z).re

theorem kahlerPotential_def (z : E) : D.kahlerPotential z = -Real.log (D.genericNorm z z).re := by
  rfl

@[simp] theorem kahlerPotential_zero : D.kahlerPotential 0 = 0 := by
  rw [kahlerPotential_def, D.isSesquiPolynomial_genericNorm.apply_zero_zero, one_re, Real.log_one,
    neg_zero]

/-- Reflection invariance `D.kahlerPotential (-z) = D.kahlerPotential z`. -/
theorem kahlerPotential_neg (z : E) : D.kahlerPotential (-z) = D.kahlerPotential z := by
  rw [kahlerPotential_def, kahlerPotential_def, D.genericNorm_neg]

/-- `D.kahlerPotential` is real-smooth (`C^∞`) on `D.domain`. -/
theorem contDiffOn_kahlerPotential : ContDiffOn ℝ ⊤ D.kahlerPotential D.domain := fun z hz ↦
  ((D.isSesquiPolynomial_genericNorm.contDiff_diag.contDiffAt.log
    (D.re_genericNorm_pos z hz).ne').neg).contDiffWithinAt

/-- Canonical Kähler metric `TauCeti.leviForm D.kahlerPotential` of `D`. -/
noncomputable def kahlerMetric : E → E →ₗ⋆[ℂ] E →ₗ[ℂ] ℂ := TauCeti.leviForm D.kahlerPotential

theorem kahlerMetric_def : D.kahlerMetric = TauCeti.leviForm D.kahlerPotential := by rfl

@[simp] theorem kahlerMetric_zero (u v : E) : D.kahlerMetric 0 u v = inner ℂ u v :=
  D.leviForm_potential_zero u v

/-- Global evenness `D.kahlerMetric (-z) = D.kahlerMetric z` for all `z : E`. -/
theorem kahlerMetric_neg (z : E) : D.kahlerMetric (-z) = D.kahlerMetric z :=
  leviForm_neg_apply_of_even D.kahlerPotential_neg z

/-- Entrywise `C^∞` smoothness of `z' ↦ D.kahlerMetric z' w v` at any `z ∈ D.domain`. -/
theorem contDiffAt_kahlerMetric_apply {z : E} (hz : z ∈ D.domain) (w v : E) : ContDiffAt ℝ ⊤ (fun
    z' ↦ D.kahlerMetric z' w v) z := by
  have hD2 : ContDiffAt ℝ ⊤ (fderiv ℝ (fderiv ℝ D.kahlerPotential)) z :=
    ((D.contDiffOn_kahlerPotential.contDiffAt (D.isOpen_domain.mem_nhds hz)).fderiv_right
      le_top).fderiv_right le_top
  have hc (a b : E) : ContDiffAt ℝ ⊤ (fun z' ↦ (fderiv ℝ (fderiv ℝ D.kahlerPotential) z' a b : ℂ))
      z := ofRealCLM.contDiff.contDiffAt.comp z
    ((hD2.clm_apply contDiffAt_const).clm_apply contDiffAt_const)
  rw [show (fun z' ↦ D.kahlerMetric z' w v) = fun z' ↦ (4 : ℂ)⁻¹ *
      (((fderiv ℝ (fderiv ℝ D.kahlerPotential) z' w v : ℂ) +
        (fderiv ℝ (fderiv ℝ D.kahlerPotential) z' (I • w) (I • v) : ℂ)) + I *
        ((fderiv ℝ (fderiv ℝ D.kahlerPotential) z' (I • w) v : ℂ) -
          (fderiv ℝ (fderiv ℝ D.kahlerPotential) z' w (I • v) : ℂ)))
    from funext fun z' ↦ by
      rw [D.kahlerMetric_def, TauCeti.leviForm_def, LinearMap.BilinForm.leviForm_apply]; simp]
  exact (((hc w v).add (hc (I • w) (I • v))).add
    (((hc (I • w) v).sub (hc w (I • v))).const_smul I)).const_smul (4 : ℂ)⁻¹

/-- Bijectivity of `fderiv ℂ (D.symmetry a) z` for `a, z ∈ D.domain`. -/
theorem fderiv_symmetry_bijective {a z : E} (ha : a ∈ D.domain) (hz : z ∈ D.domain) : Bijective
    (fderiv ℂ (D.symmetry a) z) := by
  obtain ⟨hfd, hbij, g, hgd, hleft, hright⟩ :=
    isBiholomorphicOn_iff.mp (D.isBiholomorphicOn_symmetry a ha)
  have hgD : MapsTo g D.domain D.domain := fun w hw ↦ by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hw; simpa only [hleft hx] using hx
  let e := fderivEquivOfOpen D.isOpen_domain D.isOpen_domain hbij.mapsTo hgD hleft hright hfd hgd hz
  have hcoe : (e : E → E) = fderiv ℂ (D.symmetry a) z := funext fun v ↦
    fderivEquivOfOpen_apply D.isOpen_domain D.isOpen_domain hbij.mapsTo hgD hleft hright hfd hgd
      hz v
  exact hcoe ▸ e.bijective

/-- Strict positivity of the canonical Kähler metric on nonzero tangent vectors over `D.domain`. -/
theorem re_kahlerMetric_pos {z v : E} (hz : z ∈ D.domain) (hv : v ≠ 0) : 0 < (D.kahlerMetric z v
    v).re := by
  have hiso : D.kahlerMetric (D.symmetry z z) (fderiv ℂ (D.symmetry z) z v)
      (fderiv ℂ (D.symmetry z) z v) = D.kahlerMetric z v v :=
    D.leviForm_potential_symmetry z hz z hz v v
  rw [D.symmetry_self z hz, D.kahlerMetric_zero, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow] at hiso
  rw [← hiso, ofReal_re]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hv <|
    (D.fderiv_symmetry_bijective hz hz).injective (h0.trans (map_zero _).symm))

/-- `(D.kahlerPotential, D.kahlerMetric)` is a Kähler potential metric on `D.domain`. -/
theorem isKahlerPotentialMetricOn : IsKahlerPotentialMetricOn D.kahlerPotential D.kahlerMetric
    D.domain :=
  isKahlerPotentialMetricOn_iff.mpr ⟨D.isOpen_domain, D.contDiffOn_kahlerPotential.of_le le_top,
    fun _ _ ↦ rfl, fun _ hz _ hv ↦ D.re_kahlerMetric_pos hz hv⟩

/-- For every `a ∈ D.domain`, `D.symmetry a` is a holomorphic Kähler isometry of `D.domain`. -/
theorem isHolomorphicIsometryOn_symmetry {a : E} (ha : a ∈ D.domain) : IsHolomorphicIsometryOn
    D.kahlerMetric D.kahlerMetric D.domain D.domain (D.symmetry a) := by
  obtain ⟨hfd, hbij, -⟩ := isBiholomorphicOn_iff.mp (D.isBiholomorphicOn_symmetry a ha)
  exact isHolomorphicIsometryOn_iff.mpr
    ⟨hbij.mapsTo, hfd, fun z hz u v ↦ D.leviForm_potential_symmetry a ha z hz u v⟩

/-- On `D.domain`, `Re N(z, z) ≤ 1`. -/
theorem re_genericNorm_le_one {z : E} (hz : z ∈ D.domain) : (D.genericNorm z z).re ≤ 1 := by
  obtain ⟨e, s, he, horth, hs_nn, hzeq, hzdom⟩ := D.exists_spectral_frame z
  have hs_lt := hzdom.mp hz
  have hgen := D.genericNorm_sum_isUnitTripotent e he horth (fun i ↦ (s i : ℂ)) (fun i ↦ (s i : ℂ))
  have hprod : ∏ i, (1 - (s i : ℂ) * starRingEnd ℂ (s i : ℂ)) = ((∏ i, (1 - s i ^ 2) : ℝ) : ℂ) := by
    rw [ofReal_prod]; exact Finset.prod_congr rfl fun i _ ↦ by simp [conj_ofReal, sq]
  rw [hzeq, hgen, hprod, ofReal_re]
  exact Finset.prod_le_one₀ (fun i _ ↦ by nlinarith [hs_nn i, hs_lt i])
    (fun i _ ↦ by nlinarith [sq_nonneg (s i)])

private lemma spectral_dic_of_triple_self {e : Fin D.rank → E} {s : Fin D.rank → ℝ} (he : ∀ i,
    D.jordan.IsUnitTripotent (e i)) (horth : Pairwise fun i j ↦ D.jordan.IsBoxOrthogonal (e i) (e
    j)) (hs_nn : ∀ i, 0 ≤ s i) (htrip : D.jordan.triple (∑ i, (s i : ℂ) • e i) (∑ i, (s i : ℂ) • e
    i) (∑ i, (s i : ℂ) • e i) = (2 : ℂ) • ∑ i, (s i : ℂ) • e i) (i : Fin D.rank) : s i = 0 ∨ s i =
    1 := by
  have hortho := D.jordan.orthonormal_of_isUnitTripotent he horth
  have hts := D.jordan.triple_sum_of_isUnitTripotent he horth
    (fun j ↦ (s j : ℂ)) (fun j ↦ (s j : ℂ)) (fun j ↦ (s j : ℂ))
  rw [htrip, Finset.smul_sum] at hts
  have hsub : ∑ j, (((2 : ℂ) * (s j : ℂ)) -
      ((2 : ℂ) * (s j : ℂ) * star (s j : ℂ) * (s j : ℂ))) • e j = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, smul_smul, ← hts, sub_self]
  have hre := congrArg Complex.re
    (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hortho.linearIndependent _ hsub i))
  simp only [Complex.star_def, conj_ofReal, ← ofReal_ofNat, ← ofReal_mul, ofReal_re] at hre
  have hfac : s i * ((s i - 1) * (s i + 1)) = 0 := by linear_combination -hre / 2
  rcases mul_eq_zero.mp hfac with h0 | h1
  · exact Or.inl h0
  · rcases mul_eq_zero.mp h1 with h1a | h1b
    · exact Or.inr (sub_eq_zero.mp h1a)
    · exact Or.inl (by linarith [hs_nn i])

/-- Any nonzero vector `x : E` satisfying `{x, x, x} = 2 • x` has `1 ≤ ‖x‖ ^ 2`. -/
theorem one_le_norm_sq_of_triple_self_eq_two_smul {x : E} (hx0 : x ≠ 0) (htrip : D.jordan.triple x
    x x = (2 : ℂ) • x) : 1 ≤ ‖x‖ ^ 2 := by
  obtain ⟨e, s, he, horth, hs_nn, hxeq, -⟩ := D.exists_spectral_frame x
  have hortho := D.jordan.orthonormal_of_isUnitTripotent he horth
  have hex : ∃ i, s i ≠ 0 := by by_contra h; push Not at h; apply hx0; rw [hxeq]; simp [h]
  obtain ⟨i₀, hi₀⟩ := hex
  have hs1 : s i₀ = 1 :=
    (D.spectral_dic_of_triple_self he horth hs_nn (hxeq ▸ htrip) i₀).resolve_left hi₀
  rw [hxeq, orthonormal_norm_sum_real_smul_sq hortho, show (1 : ℝ) = s i₀ ^ 2 by rw [hs1, one_pow]]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (s i)) (Finset.mem_univ i₀)

/-- Every unit tripotent of `D.jordan` belongs to a maximal orthogonal unit-tripotent frame. -/
theorem exists_frame_mem_of_isUnitTripotent {e₀ : E} (he₀ : D.jordan.IsUnitTripotent e₀) : ∃ (e :
    Fin D.rank → E) (i₀ : Fin D.rank), (∀ i, D.jordan.IsUnitTripotent (e i)) ∧ (∀ i j, i ≠ j →
    D.jordan.IsBoxOrthogonal (e i) (e j)) ∧ e i₀ = e₀ := by
  obtain ⟨e, s, he, horth, hs_nn, heq, -⟩ := D.exists_spectral_frame e₀
  have hortho := D.jordan.orthonormal_of_isUnitTripotent he horth
  have hsum1 : ∑ i, s i ^ 2 = 1 := by
    have hn := congrArg (· ^ 2) he₀.norm_eq_one
    rwa [one_pow, heq, orthonormal_norm_sum_real_smul_sq hortho] at hn
  have hs_dic := D.spectral_dic_of_triple_self he horth hs_nn (heq ▸ he₀.triple_self)
  have hex : ∃ i₀, s i₀ = 1 := by
    by_contra hall; push Not at hall
    simp [fun i ↦ (hs_dic i).resolve_right (hall i)] at hsum1
  obtain ⟨i₀, hi₀⟩ := hex
  have hother {j : Fin D.rank} (hj : j ≠ i₀) : s j = 0 := by
    have her := Finset.add_sum_erase Finset.univ (fun i ↦ s i ^ 2) (Finset.mem_univ i₀)
    rw [hsum1, hi₀, one_pow] at her
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg _).mp
      (by linarith) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  refine ⟨e, i₀, he, horth, ?_⟩
  rw [heq, Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hother hj])
    (fun h ↦ (h (Finset.mem_univ i₀)).elim), hi₀, ofReal_one, one_smul]

/-- Every sub-unit linear combination of a maximal orthogonal unit-tripotent frame lies in
`D.domain`. -/
theorem sum_smul_mem_domain_of_isUnitTripotent {e : Fin D.rank → E} (he : ∀ i,
    D.jordan.IsUnitTripotent (e i)) (horth : ∀ i j, i ≠ j → D.jordan.IsBoxOrthogonal (e i) (e j))
    {ζ : Fin D.rank → ℂ} (hζ : ∀ i, ‖ζ i‖ < 1) : (∑ i, ζ i • e i) ∈ D.domain := by
  let z₀ : E := ∑ i, ζ i • e i; let ε : ℝ := ∏ i, (1 - ‖ζ i‖ ^ 2)
  have hε_pos : 0 < ε := Finset.prod_pos fun i _ ↦ by nlinarith [hζ i, norm_nonneg (ζ i)]
  let K : Set E := {z ∈ D.domain | ε ≤ (D.genericNorm z z).re}
  let γ : Set.Icc (0 : ℝ) 1 → E := fun t ↦ (t.val : ℂ) • z₀
  have hγ_cont : Continuous γ :=
    (ofRealCLM.continuous.comp continuous_subtypeVal).smul continuous_const
  have hγ_ge (t : Set.Icc (0 : ℝ) 1) : ε ≤ (D.genericNorm (γ t) (γ t)).re := by
    have hγ_eq : γ t = ∑ i, ((t.val : ℂ) * ζ i) • e i := by simp [γ, z₀, Finset.smul_sum, smul_smul]
    have hgen := D.genericNorm_sum_isUnitTripotent e he horth
      (fun i ↦ (t.val : ℂ) * ζ i) (fun i ↦ (t.val : ℂ) * ζ i)
    have hprod : ∏ i, (1 - ((t.val : ℂ) * ζ i) * starRingEnd ℂ ((t.val : ℂ) * ζ i)) =
        ((∏ i, (1 - t.val ^ 2 * ‖ζ i‖ ^ 2) : ℝ) : ℂ) := by
      rw [ofReal_prod]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_mul, conj_ofReal, show (1 : ℂ) -
          (t.val : ℂ) * ζ i * ((t.val : ℂ) * starRingEnd ℂ (ζ i))
        = 1 - (t.val : ℂ) ^ 2 * (ζ i * starRingEnd ℂ (ζ i)) by ring, mul_conj']; push_cast; ring
    rw [hγ_eq, hgen, hprod, ofReal_re]
    have ht2 : t.val ^ 2 ≤ 1 := by nlinarith [t.property.1, t.property.2]
    exact Finset.prod_le_prod₀ (fun i _ ↦ by nlinarith [hζ i, norm_nonneg (ζ i)])
      (fun i _ ↦ by nlinarith [sq_nonneg ‖ζ i‖])
  have hpre_eq : γ ⁻¹' D.domain = γ ⁻¹' K := Set.ext fun t ↦ ⟨fun ht ↦ ⟨ht, hγ_ge t⟩, fun ht ↦ ht.1⟩
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hclopen : IsClopen (γ ⁻¹' D.domain) :=
    ⟨hpre_eq ▸ (D.isCompact_sublevel ε hε_pos).isClosed.preimage hγ_cont,
      D.isOpen_domain.preimage hγ_cont⟩
  have h0 : (⟨0, left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ γ ⁻¹' D.domain := by
    simpa [γ] using D.zero_mem_domain
  have huniv := hclopen.eq_univ ⟨_, h0⟩
  have h1 : (⟨1, right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1) ∈ γ ⁻¹' D.domain := by
    rw [huniv]; trivial
  simpa [γ, z₀] using h1

/-- Origin holomorphic bisectional curvature of `D` equals `-Re ⟨v, {u, u, v}⟩`. -/
theorem kahlerBisectionalCurvature_zero (u v : E) : kahlerBisectionalCurvature D.kahlerMetric 0 u v
    = -(inner ℂ v (D.jordan.triple u u v)).re := by
  rw [kahlerBisectionalCurvature_at_origin D.kahlerMetric_neg]
  exact congrArg Neg.neg (D.re_leviForm_leviForm_potential_zero u v)

/-- Every unit tripotent `e` of `D.jordan` has holomorphic sectional curvature `-2` at `0`. -/
theorem kahlerBisectionalCurvature_zero_unitTripotent {e : E} (he : D.jordan.IsUnitTripotent e) :
    kahlerBisectionalCurvature D.kahlerMetric 0 e e = -2 := by
  rw [D.kahlerBisectionalCurvature_zero, he.triple_self, inner_smul_right,
    inner_self_eq_norm_sq_to_K, he.norm_eq_one]; norm_num

/-- **Nonpositive holomorphic bisectional curvature**: `R_D(z; u, v) ≤ 0` on `D.domain`. -/
theorem kahlerBisectionalCurvature_nonpos {z : E} (hz : z ∈ D.domain) (u v : E) :
    kahlerBisectionalCurvature D.kahlerMetric z u v ≤ 0 := by
  have heq := (D.isBiholomorphicOn_symmetry z hz).kahlerBisectionalCurvature_eq
    D.isKahlerPotentialMetricOn D.isKahlerPotentialMetricOn (D.isHolomorphicIsometryOn_symmetry hz)
    hz u v
  rw [D.symmetry_self z hz, D.kahlerBisectionalCurvature_zero] at heq
  linarith [D.jordan.re_inner_triple_self_nonneg (fderiv ℂ (D.symmetry z) z u)
    (fderiv ℂ (D.symmetry z) z v)]

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤
    a i) : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hax : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have has : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    nlinarith [ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)]

private lemma sq_sum_le_card_mul_sum_sq {r : ℕ} (a : Fin r → ℝ) : (∑ i, a i) ^ 2 ≤ (r : ℝ) * ∑ i, a
    i ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2 =
      2 * ((r : ℝ) * ∑ i, a i ^ 2 - (∑ i, a i) ^ 2) := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum,
      ← Finset.sum_mul]; ring
  linarith

private lemma exists_spectral_metric_and_curvature {z : E} (hz : z ∈ D.domain) (v : E) : ∃ s : Fin
    D.rank → ℝ, (D.kahlerMetric z v v).re = ∑ i, s i ^ 2 ∧ kahlerBisectionalCurvature
    D.kahlerMetric z v v = -2 * ∑ i, (s i ^ 2) ^ 2 := by
  let w : E := fderiv ℂ (D.symmetry z) z v
  have hcurv := (D.isBiholomorphicOn_symmetry z hz).kahlerBisectionalCurvature_eq
    D.isKahlerPotentialMetricOn D.isKahlerPotentialMetricOn (D.isHolomorphicIsometryOn_symmetry hz)
    hz v v
  have hmet : D.kahlerMetric (D.symmetry z z) w w = D.kahlerMetric z v v :=
    D.leviForm_potential_symmetry z hz z hz v v
  rw [D.symmetry_self z hz] at hcurv; rw [D.symmetry_self z hz, D.kahlerMetric_zero] at hmet
  obtain ⟨e, s, he, horth, _, hweq, -⟩ := D.exists_spectral_frame w
  have hortho := D.jordan.orthonormal_of_isUnitTripotent he horth; refine ⟨s, ?_, ?_⟩
  · rw [← hmet, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← ofReal_pow,
      ofReal_re, hweq, orthonormal_norm_sum_real_smul_sq hortho]
  · rw [← hcurv, D.kahlerBisectionalCurvature_zero, show fderiv ℂ (D.symmetry z) z v = w from rfl,
      hweq, D.jordan.re_inner_triple_sum_self_of_isUnitTripotent he horth, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [norm_real, sq_abs]; ring

/-- **Lower holomorphic sectional curvature pinching bound**:
`-2 * (g_D z v v).re ^ 2 ≤ R_D(z; v, v)` for all `z ∈ D.domain` and `v : E`. -/
theorem neg_two_mul_sq_le_kahlerBisectionalCurvature_self {z : E} (hz : z ∈ D.domain) (v : E) : -2
    * (D.kahlerMetric z v v).re ^ 2 ≤ kahlerBisectionalCurvature D.kahlerMetric z v v := by
  obtain ⟨s, hgw, hcw⟩ := D.exists_spectral_metric_and_curvature hz v; rw [hgw, hcw]
  linarith [sum_sq_le_sq_sum_of_nonneg Finset.univ (a := fun i ↦ s i ^ 2) fun i _ ↦ sq_nonneg _]

/-- **Upper holomorphic sectional curvature pinching bound**:
`R_D(z; v, v) ≤ -(2 / D.rank) * (g_D z v v).re ^ 2` for all `z ∈ D.domain` and `v : E`. -/
theorem kahlerBisectionalCurvature_self_le_neg_two_div_rank_mul_sq {z : E} (hz : z ∈ D.domain) (v :
    E) : kahlerBisectionalCurvature D.kahlerMetric z v v ≤ -(2 / (D.rank : ℝ)) * (D.kahlerMetric z
    v v).re ^ 2 := by
  obtain ⟨s, hgw, hcw⟩ := D.exists_spectral_metric_and_curvature hz v
  have hr_pos : (0 : ℝ) < D.rank := Nat.cast_pos.mpr D.rank_pos
  have hcs := sq_sum_le_card_mul_sum_sq (fun i ↦ s i ^ 2)
  have hmul : (2 / (D.rank : ℝ)) * (∑ i, s i ^ 2) ^ 2 ≤ 2 * ∑ i, (s i ^ 2) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos]; linarith
  rw [hgw, hcw]; linarith

/-- Joint-Peirce spin-element irreducibility of a Harish-Chandra domain `D`. -/
def IsIrreducible : Prop := ∀ (e : Fin D.rank → E), (∀ i, D.jordan.IsUnitTripotent (e i)) →
    (∀ i j, i ≠ j → D.jordan.IsBoxOrthogonal (e i) (e j)) → ∀ i k : Fin D.rank, i ≠ k →
      ∃ u : E, D.jordan.triple (e i) (e i) u = u ∧ D.jordan.triple (e k) (e k) u = u ∧
        D.jordan.triple (e i) u (e k) = u ∧ D.jordan.triple (e i) u (e i) = 0 ∧
        D.jordan.triple (e k) u (e k) = 0 ∧ D.jordan.triple u u u = (2 : ℂ) • u ∧
        D.jordan.triple u (e i) u = (2 : ℂ) • e k ∧ D.jordan.triple u (e k) u = (2 : ℂ) • e i

theorem isIrreducible_def : D.IsIrreducible = (∀ (e : Fin D.rank → E), (∀ i,
    D.jordan.IsUnitTripotent (e i)) → (∀ i j, i ≠ j → D.jordan.IsBoxOrthogonal (e i) (e j)) → ∀ i k
    : Fin D.rank, i ≠ k → ∃ u : E, D.jordan.triple (e i) (e i) u = u ∧ D.jordan.triple (e k) (e k)
    u = u ∧ D.jordan.triple (e i) u (e k) = u ∧ D.jordan.triple (e i) u (e i) = 0 ∧ D.jordan.triple
    (e k) u (e k) = 0 ∧ D.jordan.triple u u u = (2 : ℂ) • u ∧ D.jordan.triple u (e i) u = (2 : ℂ) •
    e k ∧ D.jordan.triple u (e k) u = (2 : ℂ) • e i) := by rfl

@[grind =] theorem isIrreducible_iff : D.IsIrreducible ↔ ∀ (e : Fin D.rank → E), (∀ i,
    D.jordan.IsUnitTripotent (e i)) → (∀ i j, i ≠ j → D.jordan.IsBoxOrthogonal (e i) (e j)) → ∀ i k
    : Fin D.rank, i ≠ k → ∃ u : E, D.jordan.triple (e i) (e i) u = u ∧ D.jordan.triple (e k) (e k)
    u = u ∧ D.jordan.triple (e i) u (e k) = u ∧ D.jordan.triple (e i) u (e i) = 0 ∧ D.jordan.triple
    (e k) u (e k) = 0 ∧ D.jordan.triple u u u = (2 : ℂ) • u ∧ D.jordan.triple u (e i) u = (2 : ℂ) •
    e k ∧ D.jordan.triple u (e k) u = (2 : ℂ) • e i := by rfl
end CanonicalMetricAndCurvature
end HarishChandraDomain

/-! ### Classical rank-`1` Hilbert unit-ball and unit-disk models -/

private lemma norm_det_sq_eq_det_gram {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup
    V] [InnerProductSpace ℂ V] (b : OrthonormalBasis ι ℂ V) (L : V →ₗ[ℂ] V) : ((‖LinearMap.det L‖ ^
    2 : ℝ) : ℂ) = (Matrix.of fun i j ↦ inner ℂ (L (b i)) (L (b j))).det := by
  let M : Matrix ι ι ℂ := LinearMap.toMatrix b.toBasis b.toBasis L
  have hgram : (Matrix.of fun i j ↦ inner ℂ (L (b i)) (L (b j))) = Mᴴ * M := by
    ext i j; simp [M, Matrix.mul_apply, LinearMap.toMatrix_apply, b.coe_toBasis,
      b.coe_toBasis_repr_apply, b.repr_apply_apply, b.sum_inner_mul_inner]
  rw [hgram, Matrix.det_mul, Matrix.det_conjTranspose, ← LinearMap.det_toMatrix b.toBasis L,
    Complex.star_def, mul_comm, Complex.mul_conj', ofReal_pow]

private lemma unitBallPotential_eq_neg_log (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ
    E] : (fun z : E ↦ -Real.log (unitBallGenericNorm z z).re) = unitBallPotential := by
  ext z; simp [unitBallPotential_def, unitBallGenericNorm_def, inner_self_eq_norm_sq_to_K,
    ← ofReal_pow]

/-- Classical Harish-Chandra bounded symmetric domain of `Metric.ball (0 : E) 1`. -/
noncomputable def unitBallHarishChandraDomain (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] : HarishChandraDomain E where
  jordan := unitBallJordanTriple E
  domain := Metric.ball 0 1
  rank := 1
  genericNorm := unitBallGenericNorm
  peirceDim := Module.finrank ℂ E - 1
  symmetry := unitBallMobius
  rank_pos := le_rfl
  isOpen_domain := isOpen_ball
  isBounded_domain := isBounded_ball
  convex_domain := convex_ball 0 1
  balanced_domain z hz c hc := unitBall_open_bounded_convex_balanced.2.2.2 c hc ⟨z, hz, rfl⟩
  zero_mem_domain := mem_ball_self zero_lt_one
  isSesquiPolynomial_genericNorm := (funext₂ unitBallGenericNorm_def :
      unitBallGenericNorm = fun z ξ : E ↦ 1 - inner ℂ ξ z) ▸ isSesquiPolynomial_one_sub_inner
  genericNorm_neg z := by simp [unitBallGenericNorm_def]
  re_genericNorm_pos z hz := by
    rw [unitBallGenericNorm_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← ofReal_pow, sub_re, one_re, ofReal_re]; rw [mem_ball_zero_iff] at hz
    nlinarith [norm_nonneg z]
  isCompact_sublevel ε hε := by
    convert isCompact_unitBall_sublevel (E := E) hε using 3 with z
    rw [unitBallGenericNorm_def, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← ofReal_pow, sub_re, one_re, ofReal_re]
  card_le_rank_of_isUnitTripotent e he horth := by
    simpa using unitBallJordanTriple_card_le_one_of_isUnitTripotent he horth
  exists_spectral_frame z := by
    by_cases hz0 : z = 0
    · obtain ⟨e₀, he₀⟩ := exists_isUnitTripotent_witness (E := E)
      exact ⟨fun _ ↦ e₀, fun _ ↦ 0, fun _ ↦ he₀, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
        fun _ ↦ le_rfl, by simp [hz0], by simp [hz0, zero_lt_one]⟩
    · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let e₀ : E := ((‖z‖⁻¹ : ℝ) : ℂ) • z
      have he₀ : (unitBallJordanTriple E).IsUnitTripotent e₀ := by
        rw [unitBallJordanTriple_isUnitTripotent_iff, norm_smul, norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
      refine ⟨fun _ ↦ e₀, fun _ ↦ ‖z‖, fun _ ↦ he₀,
        fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, fun _ ↦ norm_nonneg z, ?_, by simp⟩
      simp [e₀, smul_smul, mul_inv_cancel₀ hpos.ne']
  genericNorm_sum_isUnitTripotent e he _ ζ η := by
    simp only [Fin.sum_univ_one, Fin.prod_univ_one, unitBallGenericNorm_def, inner_smul_left,
      inner_smul_right, inner_self_eq_norm_sq_to_K, (he 0).norm_eq_one, RCLike.ofReal_one,
      one_pow, mul_one, mul_comm (ζ 0)]
  leviForm_potential_zero u v := by
    rw [unitBallPotential_eq_neg_log E]; exact leviForm_unitBallPotential_zero u v
  re_leviForm_leviForm_potential_zero u v := by
    rw [unitBallPotential_eq_neg_log E, re_leviForm_leviForm_unitBallPotential_zero,
      unitBallJordanTriple_re_inner_triple_self]
  symmetry_self a _ := unitBallMobius_self a
  symmetry_zero a _ := unitBallMobius_zero_right a
  isBiholomorphicOn_symmetry _ ha := isBiholomorphicOn_unitBallMobius ha
  leviForm_potential_symmetry _ ha _ hz u v := by
    rw [unitBallPotential_eq_neg_log E]; exact leviForm_unitBallPotential_unitBallMobius ha hz u v
  norm_det_fderiv_symmetry_sq a ha := by
    let n := Module.finrank ℂ E; have hn_pos : 0 < n := Module.finrank_pos
    let L : E →ₗ[ℂ] E := (fderiv ℂ (unitBallMobius a) a).toLinearMap
    have hL_in (u v : E) : inner ℂ (L u) (L v) = TauCeti.leviForm unitBallPotential a u v := by
      have h := leviForm_unitBallPotential_unitBallMobius ha ha u v
      rwa [unitBallMobius_self, leviForm_unitBallPotential_zero] at h
    have hre_a : (unitBallGenericNorm a a).re = 1 - ‖a‖ ^ 2 := by
      simp [unitBallGenericNorm_def, inner_self_eq_norm_sq_to_K, ← ofReal_pow]
    have h1a : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
    rw [hre_a, show n - 1 + 2 = n + 1 by omega]
    by_cases ha0 : a = 0
    · let b := stdOrthonormalBasis ℂ E
      have hgram : (Matrix.of fun i j : Fin n ↦ inner ℂ (L (b i)) (L (b j))) = 1 := by
        ext i j; rw [Matrix.of_apply, hL_in, ha0, leviForm_unitBallPotential_zero,
          orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
      have hd := norm_det_sq_eq_det_gram b L; rw [hgram, Matrix.det_one] at hd
      rw [ofReal_injective (hd.trans ofReal_one.symm), ha0, norm_zero, zero_pow two_ne_zero,
        sub_zero, Real.one_rpow]
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let e₀ : E := ((‖a‖⁻¹ : ℝ) : ℂ) • a; let i₀ : Fin n := ⟨0, hn_pos⟩
      have he₀ : ‖e₀‖ = 1 := by
        rw [norm_smul, norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le),
          inv_mul_cancel₀ ha_pos.ne']
      have ha_eq : a = (‖a‖ : ℂ) • e₀ := by simp [e₀, smul_smul, mul_inv_cancel₀ ha_pos.ne']
      have horth_sub : Orthonormal ℂ (({i₀} : Set (Fin n)).domRestrict fun _ ↦ e₀) :=
        ⟨fun _ ↦ he₀, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩
      obtain ⟨b, hb⟩ := horth_sub.exists_orthonormalBasis_extension_of_card_eq (by simp [n])
      have hbi₀ : b i₀ = e₀ := hb i₀ rfl
      have hb_a (i : Fin n) : inner ℂ (b i) a = if i = i₀ then (‖a‖ : ℂ) else 0 := by
        split_ifs with hi
        · rw [hi, hbi₀]; nth_rw 1 [ha_eq]
          rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he₀]
          simp only [RCLike.ofReal_one, one_pow, mul_one]
        · rw [ha_eq, inner_smul_right, ← hbi₀, b.orthonormal.2 hi, mul_zero]
      have ha_b (i : Fin n) : inner ℂ a (b i) = if i = i₀ then (‖a‖ : ℂ) else 0 := by
        rw [← inner_conj_symm, hb_a]; split_ifs <;> simp [conj_ofReal]
      let q : ℝ := (1 - ‖a‖ ^ 2)⁻¹
      let d : Fin n → ℂ := fun i ↦ if i = i₀ then ((q ^ 2 : ℝ) : ℂ) else (q : ℂ)
      have hgram : (Matrix.of fun i j ↦ inner ℂ (L (b i)) (L (b j))) = Matrix.diagonal d := by
        ext i j; rw [Matrix.of_apply, hL_in, leviForm_unitBallPotential ha,
          orthonormal_iff_ite.mp b.orthonormal, hb_a, ha_b]
        by_cases hij : i = j
        · subst hij; rw [Matrix.diagonal_apply_eq]; by_cases hi : i = i₀
          · subst hi; dsimp only [d, q]; simp only [↓reduceIte]
            have h1ac : (1 : ℂ) - (‖a‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h1a.ne'
            push_cast; field_simp [h1ac]; ring
          · simp [hi, d, q]
        · rw [Matrix.diagonal_apply_ne _ hij]
          by_cases hi : i = i₀
          · subst hi; simp [hij, Ne.symm hij]
          · simp [hij, hi]
      have hdet : (Matrix.diagonal d).det = ((q ^ (n + 1) : ℝ) : ℂ) := by
        rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ i₀),
          Finset.prod_congr rfl (g := fun _ ↦ (q : ℂ))
            (fun i hi ↦ by simp [d, Finset.ne_of_mem_erase hi]),
          Finset.prod_const, show (Finset.univ.erase i₀).card = n - 1 by simp,
          show d i₀ = ((q ^ 2 : ℝ) : ℂ) by simp [d], ← ofReal_pow, ← ofReal_mul, ← pow_add,
          show 2 + (n - 1) = n + 1 by omega]
      rw [ofReal_injective ((norm_det_sq_eq_det_gram b L).trans (hgram.symm ▸ hdet)),
        Real.rpow_neg h1a.le, Real.rpow_natCast, inv_pow]
section UnitBallSimp
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [Nontrivial E]
@[simp] theorem unitBallHarishChandraDomain_jordan : (unitBallHarishChandraDomain E).jordan =
    unitBallJordanTriple E := by rfl

@[simp] theorem unitBallHarishChandraDomain_domain : (unitBallHarishChandraDomain E).domain =
    Metric.ball 0 1 := by rfl

@[simp] theorem unitBallHarishChandraDomain_rank : (unitBallHarishChandraDomain E).rank = 1 := by
  rfl

@[simp] theorem unitBallHarishChandraDomain_genericNorm : (unitBallHarishChandraDomain
    E).genericNorm = unitBallGenericNorm := by rfl

@[simp] theorem unitBallHarishChandraDomain_peirceDim : (unitBallHarishChandraDomain E).peirceDim =
    Module.finrank ℂ E - 1 := by rfl

/-- Every Hilbert unit ball `unitBallHarishChandraDomain E` has rank `1` and is irreducible. -/
theorem isIrreducible_unitBallHarishChandraDomain : (unitBallHarishChandraDomain E).IsIrreducible
    := by
  rw [HarishChandraDomain.isIrreducible_iff, unitBallHarishChandraDomain_rank]
  exact fun _ _ _ i k hik ↦ (hik (Subsingleton.elim i k)).elim
end UnitBallSimp
/-- Canonical Harish-Chandra bounded symmetric domain on `ball (0 : ℂ) 1` (`genus = 2`). -/
noncomputable def unitDiskHarishChandraDomain : HarishChandraDomain ℂ :=
  { unitBallHarishChandraDomain ℂ with
    peirceDim := 0, norm_det_fderiv_symmetry_sq := fun a ha ↦ by
      simpa using (unitBallHarishChandraDomain ℂ).norm_det_fderiv_symmetry_sq a ha }

@[simp] theorem unitDiskHarishChandraDomain_jordan : unitDiskHarishChandraDomain.jordan =
    unitBallJordanTriple ℂ := by simp [unitDiskHarishChandraDomain]

@[simp] theorem unitDiskHarishChandraDomain_domain : unitDiskHarishChandraDomain.domain =
    Metric.ball (0 : ℂ) 1 := by simp [unitDiskHarishChandraDomain]

@[simp] theorem unitDiskHarishChandraDomain_rank : unitDiskHarishChandraDomain.rank = 1 := by
  simp [unitDiskHarishChandraDomain]

@[simp] theorem unitDiskHarishChandraDomain_genericNorm : unitDiskHarishChandraDomain.genericNorm =
    unitBallGenericNorm := by simp [unitDiskHarishChandraDomain]

@[simp] theorem unitDiskHarishChandraDomain_peirceDim :
    unitDiskHarishChandraDomain.peirceDim = 0 := by rfl

@[simp] theorem unitDiskHarishChandraDomain_genus : unitDiskHarishChandraDomain.genus = 2 := by
  rfl

/-! ### Scaled `L²` direct-product domains, metrics, connection, and curvature -/

section PiLpDomainSet
/-- Coordinatewise product subset `{z : PiLp 2 E | ∀ j, z j ∈ U j}` in an `L²` direct sum. -/
def piLpDomain {ι : Type*} {E : ι → Type*} (U : ∀ j, Set (E j)) : Set (PiLp 2 E) :=
  {z | ∀ j, z j ∈ U j}

theorem piLpDomain_def {ι : Type*} {E : ι → Type*} (U : ∀ j, Set (E j)) : piLpDomain U = {z | ∀ j,
    z j ∈ U j} := by rfl

@[grind =] theorem mem_piLpDomain_iff {ι : Type*} {E : ι → Type*} {U : ∀ j, Set (E j)} {z :
    PiLp 2 E} : z ∈ piLpDomain U ↔ ∀ j, z j ∈ U j := by rfl

/-- Openness of `piLpDomain U` when `ι` is finite and each `U j` is open. -/
theorem isOpen_piLpDomain {ι : Type*} [Finite ι] {E : ι → Type*} [∀ j, TopologicalSpace (E j)]
    {U : ∀ j, Set (E j)} (hU : ∀ j, IsOpen (U j)) : IsOpen (piLpDomain U) := by
  rw [show piLpDomain U = ⋂ j, {z : PiLp 2 E | z.ofLp j ∈ U j} by ext z; simp [mem_piLpDomain_iff]]
  exact isOpen_iInter_of_finite fun j ↦ (hU j).preimage ((continuous_apply j).comp
    (PiLp.continuous_ofLp 2 E))

/-- Metric boundedness of `piLpDomain U` when `ι` is finite and each `U j` is bounded. -/
theorem isBounded_piLpDomain {ι : Type*} [Finite ι] {E : ι → Type*} [∀ j, NormedAddCommGroup (E
    j)] {U : ∀ j, Set (E j)} (hU : ∀ j, Bornology.IsBounded (U j)) : Bornology.IsBounded
    (piLpDomain U) := by
  cases nonempty_fintype ι; choose C hC using fun j ↦ isBounded_iff_forall_norm_le.mp (hU j)
  refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt (∑ j, C j ^ 2), fun z hz ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg z), PiLp.norm_sq_eq_of_L2 E z]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
    pow_le_pow_left₀ (norm_nonneg _) (hC j (z j) (hz j)) 2)

/-- Real convexity of `piLpDomain U` when each `U j` is convex. -/
theorem convex_piLpDomain {ι : Type*} {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j,
    NormedSpace ℝ (E j)] {U : ∀ j, Set (E j)} (hU : ∀ j, Convex ℝ (U j)) : Convex ℝ (piLpDomain U)
    := fun _ hx _ hy _ _ ha hb hab j ↦ hU j (hx j) (hy j) ha hb hab

/-- Complex balancedness of `piLpDomain U` when each `U j` is balanced. -/
theorem balanced_piLpDomain {ι : Type*} {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j,
    NormedSpace ℂ (E j)] {U : ∀ j, Set (E j)} (hU : ∀ j, ∀ z ∈ U j, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ U j)
    : ∀ z ∈ piLpDomain U, ∀ c : ℂ, ‖c‖ ≤ 1 → c • z ∈ piLpDomain U :=
  fun z hz c hc j ↦ hU j (z j) (hz j) c hc

/-- Origin membership `0 ∈ piLpDomain U` when `0 ∈ U j` for every `j`. -/
theorem zero_mem_piLpDomain {ι : Type*} {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)] {U : ∀ j,
    Set (E j)} (hU : ∀ j, (0 : E j) ∈ U j) : (0 : PiLp 2 E) ∈ piLpDomain U :=
  fun j ↦ hU j
end PiLpDomainSet
section ScaledProduct
variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ j, NormedAddCommGroup (E j)]
  [∀ j, InnerProductSpace ℂ (E j)] [∀ j, FiniteDimensional ℂ (E j)]
/-- Weighted Kähler potential `∑ j, lam j * (D j).kahlerPotential (z j)` on `PiLp 2 E`. -/
noncomputable def scaledProductPotential (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) (z :
    PiLp 2 E) : ℝ := ∑ j, lam j * (D j).kahlerPotential (z j)

theorem scaledProductPotential_def (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) (z : PiLp 2
    E) : scaledProductPotential D lam z = ∑ j, lam j * (D j).kahlerPotential (z j) := by rfl

@[simp] theorem scaledProductPotential_zero (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) :
    scaledProductPotential D lam 0 = 0 := by simp [scaledProductPotential_def]

/-- Reflection invariance of `scaledProductPotential`. -/
theorem scaledProductPotential_neg (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) (z : PiLp 2
    E) : scaledProductPotential D lam (-z) = scaledProductPotential D lam z :=
  Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.neg_apply, (D j).kahlerPotential_neg]

/-- Smoothness (`C^∞`) of `scaledProductPotential D lam` on `piLpDomain (fun j ↦ (D j).domain)`. -/
theorem contDiffOn_scaledProductPotential (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) :
    ContDiffOn ℝ ⊤ (scaledProductPotential D lam) (piLpDomain fun j ↦ (D j).domain) :=
  fun z hz ↦ ContDiffWithinAt.sum fun j _ ↦ contDiffWithinAt_const.mul <|
    (ContDiffAt.comp (g := (D j).kahlerPotential) z
      ((D j).contDiffOn_kahlerPotential.contDiffAt ((D j).isOpen_domain.mem_nhds (hz j)))
      (((PiLp.proj (𝕜 := ℂ) 2 E j).restrictScalars ℝ).contDiff.contDiffAt.of_le
        le_top)).contDiffWithinAt

/-- Scaled product Kähler metric `TauCeti.leviForm (scaledProductPotential D lam)` on `PiLp 2 E`. -/
noncomputable def scaledProductMetric (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) : PiLp 2 E
    → PiLp 2 E →ₗ⋆[ℂ] PiLp 2 E →ₗ[ℂ] ℂ := TauCeti.leviForm (scaledProductPotential D lam)

theorem scaledProductMetric_def (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) :
    scaledProductMetric D lam = TauCeti.leviForm (scaledProductPotential D lam) := by rfl

/-- Global evenness `scaledProductMetric D lam (-z) = scaledProductMetric D lam z`. -/
theorem scaledProductMetric_neg (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) (z : PiLp 2 E) :
    scaledProductMetric D lam (-z) = scaledProductMetric D lam z :=
  leviForm_neg_apply_of_even (scaledProductPotential_neg D lam) z

/-- Block-diagonal decomposition of `scaledProductMetric D lam` on `piLpDomain`. -/
theorem scaledProductMetric_apply (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) {z : PiLp 2 E}
    (hz : z ∈ piLpDomain fun j ↦ (D j).domain) (u v : PiLp 2 E) : scaledProductMetric D lam z u v =
    ∑ j, (lam j : ℂ) * (D j).kahlerMetric (z j) (u j) (v j) := by
  let pr (j : ι) := PiLp.proj (𝕜 := ℂ) 2 E j
  have hfn : scaledProductPotential D lam =
      ∑ j ∈ Finset.univ, lam j • ((D j).kahlerPotential ∘ pr j) := by
    ext w; simp [scaledProductPotential_def, pr]
  have hcd (j : ι) : ContDiffAt ℝ 2 ((D j).kahlerPotential) (pr j z) :=
    ((D j).contDiffOn_kahlerPotential.contDiffAt ((D j).isOpen_domain.mem_nhds (hz j))).of_le le_top
  have hsum := TauCeti.leviForm_sum (x := z) Finset.univ
    (f := fun j ↦ lam j • ((D j).kahlerPotential ∘ pr j)) fun j _ ↦
      contDiffAt_const.smul (ContDiffAt.comp (g := (D j).kahlerPotential) z (hcd j)
        (((pr j).restrictScalars ℝ).contDiff.contDiffAt.of_le le_top))
  rw [scaledProductMetric_def, hfn, hsum, LinearMap.sum_apply, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [TauCeti.leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
      TauCeti.leviForm_comp_apply (hcd j) ((pr j).contDiff.contDiffAt.of_le le_top),
      (pr j).fderiv, (D j).kahlerMetric_def]; rfl

@[simp] theorem scaledProductMetric_zero (D : ∀ j, HarishChandraDomain (E j)) (lam : ι → ℝ) (u v :
    PiLp 2 E) : scaledProductMetric D lam 0 u v = ∑ j, (lam j : ℂ) * inner ℂ (u j) (v j) := by
  rw [scaledProductMetric_apply D lam (zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain)]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [(D j).kahlerMetric_zero]

/-- Strict positivity of `scaledProductMetric D lam` when `∀ j, 0 < lam j`. -/
theorem re_scaledProductMetric_pos (D : ∀ j, HarishChandraDomain (E j)) {lam : ι → ℝ} (hlam : ∀ j,
    0 < lam j) {z v : PiLp 2 E} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) (hv : v ≠ 0) : 0 <
    (scaledProductMetric D lam z v v).re := by
  have hex : ∃ j₀, v j₀ ≠ 0 := by by_contra h; push Not at h; exact hv (PiLp.ext h)
  obtain ⟨j₀, hj₀⟩ := hex; rw [scaledProductMetric_apply D lam hz v v, re_sum]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · rw [re_ofReal_mul]
    by_cases hvj : v j = 0; · simp [hvj]
    · exact mul_nonneg (hlam j).le ((D j).re_kahlerMetric_pos (hz j) hvj).le
  · rw [re_ofReal_mul]; exact mul_pos (hlam j₀) ((D j₀).re_kahlerMetric_pos (hz j₀) hj₀)

/-- `scaledProductMetric D lam` is a Kähler potential metric when `∀ j, 0 < lam j`. -/
theorem isKahlerPotentialMetricOn_scaledProductMetric (D : ∀ j, HarishChandraDomain (E j)) {lam : ι
    → ℝ} (hlam : ∀ j, 0 < lam j) : IsKahlerPotentialMetricOn (scaledProductPotential D lam)
    (scaledProductMetric D lam) (piLpDomain fun j ↦ (D j).domain) :=
  isKahlerPotentialMetricOn_iff.mpr ⟨isOpen_piLpDomain fun j ↦ (D j).isOpen_domain,
    (contDiffOn_scaledProductPotential D lam).of_le le_top, fun _ _ ↦ rfl,
    fun _ hz _ hv ↦ re_scaledProductMetric_pos D hlam hz hv⟩

/-- Componentwise decoupling of `kahlerChristoffel` for `scaledProductMetric D lam`. -/
theorem kahlerChristoffel_scaledProductMetric_apply (D : ∀ j, HarishChandraDomain (E j)) {lam : ι →
    ℝ} (hlam : ∀ j, 0 < lam j) {z : PiLp 2 E} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) (u v :
    PiLp 2 E) (j : ι) : kahlerChristoffel (scaledProductMetric D lam) z u v j = kahlerChristoffel
    (D j).kahlerMetric (z j) (u j) (v j) := by
  let Γ : PiLp 2 E := WithLp.toLp 2 fun k ↦ kahlerChristoffel (D k).kahlerMetric (z k) (u k) (v k)
  let pr (k : ι) := PiLp.proj (𝕜 := ℂ) 2 E k
  have hU : IsOpen (piLpDomain fun k ↦ (D k).domain) :=
    isOpen_piLpDomain fun k ↦ (D k).isOpen_domain
  have hinj := metricOp_injective_of_re_pos fun w hw ↦ re_scaledProductMetric_pos D hlam hz hw
  have hkd (k : ι) (wk : E k) : DifferentiableAt ℝ (fun y ↦ (D k).kahlerMetric y wk (v k)) (z k) :=
    (((D k).contDiffAt_kahlerMetric_apply (hz k) wk (v k)).of_le le_top).differentiableAt
      one_ne_zero
  have hcomp_d (k : ι) (w : PiLp 2 E) :
      DifferentiableAt ℝ (fun z' ↦ (lam k : ℂ) • (D k).kahlerMetric (pr k z') (w k) (v k)) z :=
    (DifferentiableAt.comp (g := fun y ↦ (D k).kahlerMetric y (w k) (v k)) z (hkd k (w k))
      ((pr k).differentiableAt.restrictScalars ℝ)).const_smul (lam k : ℂ)
  have hev (w : PiLp 2 E) : (fun z' ↦ scaledProductMetric D lam z' w v) =ᶠ[𝓝 z]
      fun z' ↦ ∑ k, (lam k : ℂ) • (D k).kahlerMetric (pr k z') (w k) (v k) := by
    filter_upwards [hU.mem_nhds hz] with z' hz'
    simpa [pr, smul_eq_mul] using scaledProductMetric_apply D lam hz' w v
  have hd_all (w : PiLp 2 E) : DifferentiableAt ℝ (fun z' ↦ scaledProductMetric D lam z' w v) z :=
    (DifferentiableAt.fun_sum fun k _ ↦ hcomp_d k w).congr_of_eventuallyEq (hev w)
  have hΓ_eq : Γ = kahlerChristoffel (scaledProductMetric D lam) z u v :=
    eq_kahlerChristoffel_of_forall_eq hinj hd_all fun w ↦ by
      have hfd : fderiv ℝ (fun z' ↦ scaledProductMetric D lam z' w v) z =
          ∑ k, fderiv ℝ (fun z' ↦ (lam k : ℂ) • (D k).kahlerMetric (pr k z') (w k) (v k)) z :=
        (hev w).fderiv_eq.trans (fderiv_fun_sum fun k _ ↦ hcomp_d k w)
      have hwirt : wirtingerDeriv (fun z' ↦ scaledProductMetric D lam z' w v) z u =
          ∑ k, (lam k : ℂ) * wirtingerDeriv (fun y ↦ (D k).kahlerMetric y (w k) (v k)) (z k)
            (u k) := by
        rw [wirtingerDeriv_apply, hfd, FunLike.coe_sum, Finset.sum_apply, Finset.sum_apply,
          Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hwk : wirtingerDeriv (fun z' ↦ (lam k : ℂ) • (D k).kahlerMetric (pr k z') (w k)
              (v k)) z u = (lam k : ℂ) * wirtingerDeriv (fun y ↦ (D k).kahlerMetric y (w k) (v k))
              (z k) (u k) := by
          rw [wirtingerDeriv_const_smul, LinearMap.smul_apply, smul_eq_mul,
            show (fun w' ↦ (D k).kahlerMetric (pr k w') (w k) (v k)) =
              (fun y ↦ (D k).kahlerMetric y (w k) (v k)) ∘ pr k from rfl,
            wirtingerDeriv_comp_holomorphic_apply (hkd k (w k)) (pr k).differentiableAt u,
            (pr k).fderiv]; rfl
        rw [← hwk, wirtingerDeriv_apply]
      rw [hwirt, scaledProductMetric_apply D lam hz w Γ]
      exact Finset.sum_congr rfl fun k _ ↦ congrArg ((lam k : ℂ) * ·) <|
        kahlerChristoffel_spec (metricOp_injective_of_re_pos fun y hy ↦
          (D k).re_kahlerMetric_pos (hz k) hy) (fun wk ↦ hkd k wk) (u k) (w k)
  exact congrArg (fun x : PiLp 2 E ↦ x j) hΓ_eq.symm

/-- Weighted sum decomposition of `kahlerBisectionalCurvature` on `scaledProductMetric D lam`. -/
theorem kahlerBisectionalCurvature_scaledProductMetric (D : ∀ j, HarishChandraDomain (E j)) {lam :
    ι → ℝ} (hlam : ∀ j, 0 < lam j) {z : PiLp 2 E} (hz : z ∈ piLpDomain fun j ↦ (D j).domain) (u v :
    PiLp 2 E) : kahlerBisectionalCurvature (scaledProductMetric D lam) z u v = ∑ j, lam j *
    kahlerBisectionalCurvature (D j).kahlerMetric (z j) (u j) (v j) := by
  let pr (j : ι) := PiLp.proj (𝕜 := ℂ) 2 E j
  let g (j : ι) : E j → ℝ := fun y ↦ ((D j).kahlerMetric y (v j) (v j)).re
  have hU := isOpen_piLpDomain fun j ↦ (D j).isOpen_domain
  have hev : (fun w ↦ (scaledProductMetric D lam w v v).re) =ᶠ[𝓝 z]
      ∑ j ∈ Finset.univ, lam j • (g j ∘ pr j) := by
    filter_upwards [hU.mem_nhds hz] with w hw
    simp [scaledProductMetric_apply D lam hw v v, g, pr, re_sum]
  have hgj (j : ι) : ContDiffAt ℝ 2 (g j) (pr j z) := Complex.reCLM.contDiff.contDiffAt.comp _
      (((D j).contDiffAt_kahlerMetric_apply (hz j) (v j) (v j)).of_le le_top)
  have hsum := TauCeti.leviForm_sum (x := z) Finset.univ (f := fun j ↦ lam j • (g j ∘ pr j))
    fun j _ ↦ contDiffAt_const.smul (ContDiffAt.comp (g := g j) z (hgj j)
      (((pr j).restrictScalars ℝ).contDiff.contDiffAt.of_le le_top))
  rw [kahlerBisectionalCurvature_def, congr($((TauCeti.leviForm_congr_of_eventuallyEq hev).trans
      hsum) u u), LinearMap.sum_apply, LinearMap.sum_apply, re_sum, ← Finset.sum_neg_distrib,
    scaledProductMetric_apply D lam hz, re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [TauCeti.leviForm_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    re_ofReal_mul, TauCeti.leviForm_comp_apply (hgj j) ((pr j).contDiff.contDiffAt.of_le le_top),
    (pr j).fderiv, re_ofReal_mul, kahlerChristoffel_scaledProductMetric_apply D hlam hz u v j,
    kahlerBisectionalCurvature_def]; dsimp only [g, pr]; rw [PiLp.proj_apply, PiLp.proj_apply]; ring

/-- Origin bisectional curvature formula for `scaledProductMetric D lam`. -/
theorem kahlerBisectionalCurvature_scaledProductMetric_zero (D : ∀ j, HarishChandraDomain (E j))
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) (u v : PiLp 2 E) : kahlerBisectionalCurvature
    (scaledProductMetric D lam) 0 u v = -∑ j, lam j * (inner ℂ (v j) ((D j).jordan.triple (u j) (u
    j) (v j))).re := by
  rw [kahlerBisectionalCurvature_scaledProductMetric D hlam
    (zero_mem_piLpDomain fun j ↦ (D j).zero_mem_domain), ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by
    simp [(D j).kahlerBisectionalCurvature_zero]

/-- Nonpositivity of `kahlerBisectionalCurvature` on `scaledProductMetric D lam`. -/
theorem kahlerBisectionalCurvature_scaledProductMetric_nonpos (D : ∀ j, HarishChandraDomain (E j))
    {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {z : PiLp 2 E} (hz : z ∈ piLpDomain fun j ↦ (D j).domain)
    (u v : PiLp 2 E) : kahlerBisectionalCurvature (scaledProductMetric D lam) z u v ≤ 0 := by
  rw [kahlerBisectionalCurvature_scaledProductMetric D hlam hz]
  exact Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonneg_of_nonpos (hlam j).le
    ((D j).kahlerBisectionalCurvature_nonpos (hz j) (u j) (v j))

/-- Vanishing of mixed bisectional curvature across distinct factor inclusions `j₁ ≠ j₂`. -/
theorem kahlerBisectionalCurvature_scaledProductMetric_single_of_ne [DecidableEq ι] (D : ∀ j,
    HarishChandraDomain (E j)) {lam : ι → ℝ} (hlam : ∀ j, 0 < lam j) {z : PiLp 2 E} (hz : z ∈
    piLpDomain fun j ↦ (D j).domain) {j₁ j₂ : ι} (hne : j₁ ≠ j₂) (u₁ : E j₁) (v₂ : E j₂) :
    kahlerBisectionalCurvature (scaledProductMetric D lam) z (PiLp.single 2 j₁ u₁) (PiLp.single 2
    j₂ v₂) = 0 := by
  rw [kahlerBisectionalCurvature_scaledProductMetric D hlam hz]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hj : j = j₁
  · subst hj; simp [hne, kahlerBisectionalCurvature_zero_right]
  · simp [hj, kahlerBisectionalCurvature_zero_left]
end ScaledProduct
/-- Every nontrivial finite-dimensional `E` carries an irreducible `HarishChandraDomain`. -/
private theorem exists_isIrreducible_harishChandraDomain_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Nontrivial E] : ∃ D : HarishChandraDomain E,
    D.IsIrreducible :=
  ⟨unitBallHarishChandraDomain E, isIrreducible_unitBallHarishChandraDomain E⟩
end PaperLib.Complex
end

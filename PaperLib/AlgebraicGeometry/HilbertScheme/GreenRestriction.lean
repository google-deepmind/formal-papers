/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.HilbertScheme.MacaulayLower
public import PaperLib.RingTheory.MvPolynomial.Apolarity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Perfect

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing

/-!
# Green's Hyperplane Restriction Theorem and Dual-Lower Bounds
This module proves Green's hyperplane restriction theorem (Green 1989; Gasharov 1998; Bruns and
Herzog 1998, Theorem 4.3.2) over an arbitrary infinite field $K$ of arbitrary characteristic for
all $n \ge 0$ ($n + 1 \ge 1$ variables) and all $d \ge 1$ unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), together with its existence, dual-lower
Zariski-open, and topological density corollaries:

1. **Hyperplane restriction**: quotient $K[X_\sigma] / (\sum_i a_i X_i)$, restricted ambient space
   and image, codimension, and coordinate-elimination isomorphism `hyperplaneSubst`.
2. **Cleared-denominator rank semicontinuity**: `clearedHyperplaneSubst` and
   `exists_poly_hyperplaneRestrictCodim_le`.
3. **Colon subspaces and double-hyperplane inequality**: `colonHomogeneousSubmodule`, codimension
   splitting, and `hyperplaneRestrictCodim_le_double_hyperplane`.
4. **Green's theorem and dual-lower bounds**: `green_hyperplane_restriction`,
   `exists_hyperplaneRestrictCodim_le_macaulayLowerGreen`,
   `exists_eval_ne_zero_hyperplaneRestrict_finrank_ge`, and density over perfect $T_1$ fields.
5. **Base cases, characteristic-$2$ tightness, and sharpness**: unconditional base cases,
   `charTwo_squares_hyperplaneRestrictCodim_eq`, and counterexamples for genericity, $1 \le d$,
   and the infinite-field hypothesis.

## Main definitions

* `PaperLib.MvPolynomial.hyperplaneRestrictQuot`,
  `PaperLib.MvPolynomial.hyperplaneAmbientHomogeneous`,
  `PaperLib.MvPolynomial.hyperplaneRestrictImage`, `PaperLib.MvPolynomial.hyperplaneRestrictCodim`
* `PaperLib.MvPolynomial.hyperplaneSubst`, `PaperLib.MvPolynomial.hyperplaneSubstHomogeneous`,
  `PaperLib.MvPolynomial.hyperplaneSubstQuotEquiv`,
  `PaperLib.MvPolynomial.hyperplaneAmbientHomogeneousEquiv`
* `PaperLib.MvPolynomial.clearedHyperplaneSubst`, `PaperLib.MvPolynomial.mulHomogeneousSubmodule`,
  `PaperLib.MvPolynomial.colonHomogeneousSubmodule`,
  `PaperLib.MvPolynomial.hyperplaneSubstLinearFormCoords`,
  `PaperLib.MvPolynomial.hyperplanePullback`

## Main results

* `PaperLib.MvPolynomial.exists_poly_hyperplaneRestrictCodim_le`
* `PaperLib.MvPolynomial.finrank_quotient_eq_hyperplaneRestrictCodim_add_colon`,
  `PaperLib.MvPolynomial.hyperplaneRestrictCodim_le_double_hyperplane`
* `PaperLib.MvPolynomial.green_hyperplane_restriction`,
  `PaperLib.MvPolynomial.exists_hyperplaneRestrictCodim_le_macaulayLowerGreen`,
  `PaperLib.MvPolynomial.exists_eval_ne_zero_hyperplaneRestrict_finrank_ge`,
  `PaperLib.MvPolynomial.dense_setOf_hyperplaneRestrict_finrank_ge`,
  `PaperLib.MvPolynomial.exists_dense_hyperplaneRestrict_finrank_ge`
* `PaperLib.MvPolynomial.charTwo_squares_hyperplaneRestrictCodim_eq`,
  `PaperLib.MvPolynomial.exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_of_eval_eq_zero`,
  `PaperLib.MvPolynomial.exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_degree_zero`,
  `PaperLib.MvPolynomial.exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_finiteField`

## References

* M. Green, *Restrictions of linear series to hyperplanes, and some results of Macaulay and
  Gotzmann*, Lecture Notes in Math. 1389, Springer, 1989, pp. 76–86, doi:10.1007/bfb0085925.
* V. Gasharov, *Green and Gotzmann theorems for polynomial rings with restricted powers of the
  variables*, J. Pure Appl. Algebra 130 (1998), 113–118, doi:10.1016/s0022-4049(97)00095-9.
* W. Bruns and J. Herzog, *Cohen–Macaulay Rings*, 2nd ed., Cambridge University Press, 1998,
  Section 4.3, Theorem 4.3.2, doi:10.1017/cbo9780511608681.
* Yun Gao, Sui-Chung Ng, *A hyperplane restriction theorem for holomorphic mappings and its
  application for the gap conjecture*, arXiv:2110.07673 (2021) (source licensed under CC BY
  4.0). -/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial

/-! ### 1. Hyperplane restriction of homogeneous polynomial subspaces -/

section HyperplaneQuotient

variable {σ K : Type*} [CommRing K] [Fintype σ]

/-- The quotient `K`-algebra map
`MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ Ideal.span {linearForm a}` representing restriction to
the hyperplane `∑ i, a i * X i = 0`. -/
noncomputable def hyperplaneRestrictQuot (a : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K ⧸ Ideal.span {linearForm a} :=
  Ideal.Quotient.mkₐ K (Ideal.span {linearForm a})

/-- Evaluation of `hyperplaneRestrictQuot a` on a polynomial `p`. -/
@[grind =]
theorem hyperplaneRestrictQuot_apply (a : σ → K) (p : MvPolynomial σ K) :
    hyperplaneRestrictQuot a p = Ideal.Quotient.mk (Ideal.span {linearForm a}) p := by
  rw [hyperplaneRestrictQuot]; rfl

/-- The defining linear form `linearForm a` vanishes under `hyperplaneRestrictQuot a`. -/
@[simp, grind =]
theorem hyperplaneRestrictQuot_linearForm (a : σ → K) :
    hyperplaneRestrictQuot a (linearForm a) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- `hyperplaneRestrictQuot a` is surjective. -/
theorem hyperplaneRestrictQuot_surjective (a : σ → K) :
    Function.Surjective (hyperplaneRestrictQuot a) :=
  Ideal.Quotient.mkₐ_surjective K _

/-- The kernel of `hyperplaneRestrictQuot a` is `Ideal.span {linearForm a}`. -/
theorem ker_hyperplaneRestrictQuot (a : σ → K) :
    RingHom.ker (hyperplaneRestrictQuot a :
      MvPolynomial σ K →+* MvPolynomial σ K ⧸ Ideal.span {linearForm a}) =
      Ideal.span {linearForm a} := Ideal.mk_ker

end HyperplaneQuotient

section HyperplaneAmbient

variable {σ : Type*} [Fintype σ]

/-- The ambient degree-`d` homogeneous piece restricted to the hyperplane `linearForm a = 0`,
as a `K`-submodule of `MvPolynomial σ K ⧸ Ideal.span {linearForm a}`. -/
noncomputable def hyperplaneAmbientHomogeneous (K : Type*) [CommRing K] (a : σ → K) (d : ℕ) :
    Submodule K (MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :=
  (homogeneousSubmodule σ K d).map (hyperplaneRestrictQuot a).toLinearMap

end HyperplaneAmbient

section HyperplaneQuotient

variable {σ K : Type*} [CommRing K] [Fintype σ]

/-- Membership characterization for `hyperplaneAmbientHomogeneous K a d`. -/
@[grind =]
theorem mem_hyperplaneAmbientHomogeneous_iff (a : σ → K) (d : ℕ)
    (q : MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :
    q ∈ hyperplaneAmbientHomogeneous K a d ↔
      ∃ p : MvPolynomial σ K, p.IsHomogeneous d ∧ hyperplaneRestrictQuot a p = q := by
  simp [hyperplaneAmbientHomogeneous]

/-- The image of a homogeneous degree-`d` subspace `W ⊆ K[X]_d` under restriction to the
hyperplane `linearForm a = 0`. -/
noncomputable def hyperplaneRestrictImage (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    Submodule K (MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :=
  W.map ((hyperplaneRestrictQuot a).toLinearMap.comp (homogeneousSubmodule σ K d).subtype)

/-- Membership characterization for `hyperplaneRestrictImage a W`. -/
@[grind =]
theorem mem_hyperplaneRestrictImage_iff (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d))
    (q : MvPolynomial σ K ⧸ Ideal.span {linearForm a}) :
    q ∈ hyperplaneRestrictImage a W ↔
      ∃ p ∈ W, hyperplaneRestrictQuot a p.val = q := by
  simp [hyperplaneRestrictImage]

/-- Every restricted subspace `hyperplaneRestrictImage a W` is contained in
`hyperplaneAmbientHomogeneous K a d`. -/
theorem hyperplaneRestrictImage_le_ambient (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    hyperplaneRestrictImage a W ≤ hyperplaneAmbientHomogeneous K a d := by
  rintro q hq
  obtain ⟨p, _, rfl⟩ := (mem_hyperplaneRestrictImage_iff a W q).mp hq
  exact (mem_hyperplaneAmbientHomogeneous_iff a d _).mpr ⟨p.val, p.property, rfl⟩

/-- Restricting the full degree-`d` homogeneous space `⊤` yields
`hyperplaneAmbientHomogeneous K a d`. -/
@[simp, grind =]
theorem hyperplaneRestrictImage_top (a : σ → K) (d : ℕ) :
    hyperplaneRestrictImage a (⊤ : Submodule K (homogeneousSubmodule σ K d)) =
      hyperplaneAmbientHomogeneous K a d := by
  ext q; simp only [mem_hyperplaneRestrictImage_iff, Submodule.mem_top, true_and,
    mem_hyperplaneAmbientHomogeneous_iff]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.val, p.property, hp⟩, fun ⟨p, hp, hq⟩ ↦ ⟨⟨p, hp⟩, hq⟩⟩

/-- Restricting the zero subspace `⊥` yields `⊥`. -/
@[simp, grind =]
theorem hyperplaneRestrictImage_bot (a : σ → K) (d : ℕ) :
    hyperplaneRestrictImage a (⊥ : Submodule K (homogeneousSubmodule σ K d)) = ⊥ := by
  simp [hyperplaneRestrictImage]

/-- `hyperplaneRestrictImage a` is monotone in `W`. -/
theorem hyperplaneRestrictImage_mono (a : σ → K) (d : ℕ) :
    Monotone (hyperplaneRestrictImage a (d := d)) := fun _ _ h ↦ Submodule.map_mono h

/-- The codimension of the hyperplane restriction `hyperplaneRestrictImage a W` inside
`hyperplaneAmbientHomogeneous K a d`. -/
noncomputable def hyperplaneRestrictCodim (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) : ℕ :=
  Module.finrank K (hyperplaneAmbientHomogeneous K a d) -
    Module.finrank K (hyperplaneRestrictImage a W)

/-- Unfolding formula for `hyperplaneRestrictCodim a W` over an arbitrary commutative ring `K`. -/
theorem hyperplaneRestrictCodim_def (a : σ → K) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule σ K d)) :
    hyperplaneRestrictCodim a W =
      Module.finrank K (hyperplaneAmbientHomogeneous K a d) -
        Module.finrank K (hyperplaneRestrictImage a W) := by
  rw [hyperplaneRestrictCodim]

/-- The hyperplane restriction codimension of the full subspace `⊤` is `0`. -/
@[simp, grind =]
theorem hyperplaneRestrictCodim_top (a : σ → K) (d : ℕ) :
    hyperplaneRestrictCodim a (⊤ : Submodule K (homogeneousSubmodule σ K d)) = 0 := by
  rw [hyperplaneRestrictCodim, hyperplaneRestrictImage_top, Nat.sub_self]

/-- `hyperplaneAmbientHomogeneous K a d` is finite over `K`. -/
instance hyperplaneAmbientHomogeneous_moduleFinite (a : σ → K) (d : ℕ) :
    Module.Finite K (hyperplaneAmbientHomogeneous K a d) :=
  Module.Finite.map _ _

/-- `hyperplaneRestrictImage a W` is finite over `K`. -/
instance hyperplaneRestrictImage_moduleFinite {F : Type*} [Field F] (a : σ → F) {d : ℕ}
    (W : Submodule F (homogeneousSubmodule σ F d)) :
    Module.Finite F (hyperplaneRestrictImage a W) :=
  Module.Finite.of_injective (Submodule.inclusion (hyperplaneRestrictImage_le_ambient a W))
    (Submodule.inclusion_injective _)

/-- Over a field `F`, `hyperplaneRestrictCodim a W` equals the `F`-dimension of the quotient of
`hyperplaneAmbientHomogeneous F a d` by the restricted subspace `hyperplaneRestrictImage a W`. -/
theorem hyperplaneRestrictCodim_eq_finrank_quotient {F : Type*} [Field F] (a : σ → F) {d : ℕ}
    (W : Submodule F (homogeneousSubmodule σ F d)) :
    hyperplaneRestrictCodim a W =
      Module.finrank F
        (hyperplaneAmbientHomogeneous F a d ⧸
          (hyperplaneRestrictImage a W).comap (hyperplaneAmbientHomogeneous F a d).subtype) := by
  have hsub := (Submodule.equivMapOfInjective (hyperplaneAmbientHomogeneous F a d).subtype
    Subtype.coe_injective
    ((hyperplaneRestrictImage a W).comap (hyperplaneAmbientHomogeneous F a d).subtype)).finrank_eq
  rw [Submodule.map_comap_subtype,
    inf_eq_right.mpr (hyperplaneRestrictImage_le_ambient a W)] at hsub
  rw [Submodule.finrank_quotient, hsub, hyperplaneRestrictCodim]

end HyperplaneQuotient

section HyperplaneSubst

variable {n : ℕ} {K : Type*} [Field K]

/-- Coordinate-elimination `K`-algebra homomorphism `K[X_0, ..., X_n] →ₐ[K] K[X_0, ..., X_{n-1}]`
substituting `X j ↦ -(a j)⁻¹ * ∑ k, a (j.succAbove k) * X k` and `X (j.succAbove k) ↦ X k`. -/
noncomputable def hyperplaneSubst (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval (Fin.succAboveCases j (- C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k) X)

/-- `hyperplaneSubst a j` sends `X j` to `-C (a j)⁻¹ * ∑ k, C (a (j.succAbove k)) * X k`. -/
@[simp, grind =]
theorem hyperplaneSubst_X_self (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    hyperplaneSubst a j (X j) = - C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k := by
  simp [hyperplaneSubst]

/-- `hyperplaneSubst a j` sends `X (j.succAbove k)` to `X k`. -/
@[simp, grind =]
theorem hyperplaneSubst_X_succAbove (a : Fin (n + 1) → K) (j : Fin (n + 1)) (k : Fin n) :
    hyperplaneSubst a j (X (j.succAbove k)) = X k := by
  simp [hyperplaneSubst]

/-- When `a j ≠ 0`, `hyperplaneSubst a j` annihilates `linearForm a`. -/
@[simp, grind =]
theorem hyperplaneSubst_linearForm {a : Fin (n + 1) → K} {j : Fin (n + 1)} (haj : a j ≠ 0) :
    hyperplaneSubst a j (linearForm a) = 0 := by
  rw [linearForm_def, Fin.sum_univ_succAbove _ j, map_add, map_mul, hyperplaneSubst_X_self, map_sum]
  simp only [map_mul, hyperplaneSubst_X_succAbove]
  simp only [hyperplaneSubst, aeval_C, algebraMap_eq]
  calc C (a j) * (-C (a j)⁻¹ * ∑ x : Fin n, C (a (j.succAbove x)) * X x) +
        ∑ x : Fin n, C (a (j.succAbove x)) * X x
      = (-(C (a j) * C (a j)⁻¹) + 1) * ∑ x : Fin n, C (a (j.succAbove x)) * X x := by ring
    _ = 0 := by rw [← map_mul, mul_inv_cancel₀ haj, map_one, neg_add_cancel, zero_mul]

/-- `hyperplaneSubst a j` preserves homogeneity of degree `d`. -/
theorem isHomogeneous_hyperplaneSubst (a : Fin (n + 1) → K) (j : Fin (n + 1))
    {p : MvPolynomial (Fin (n + 1)) K} {d : ℕ} (hp : p.IsHomogeneous d) :
    (hyperplaneSubst a j p).IsHomogeneous d := by
  have hgen : ∀ i : Fin (n + 1),
      (Fin.succAboveCases j (-C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X k) X i :
        MvPolynomial (Fin n) K).IsHomogeneous 1 := fun i ↦ by
    by_cases hij : i = j
    · subst hij
      simpa [Fin.succAboveCases, map_neg, neg_mul] using (IsHomogeneous.sum _ _ _ fun k _ ↦
        isHomogeneous_C_mul_X (a (i.succAbove k)) k).C_mul (-(a i)⁻¹)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; simpa using isHomogeneous_X K k
  simpa [hyperplaneSubst] using hp.aeval _ hgen

/-- `hyperplaneSubst a j` restricted as a `K`-linear map between degree-`d` homogeneous
components. -/
noncomputable def hyperplaneSubstHomogeneous (a : Fin (n + 1) → K) (j : Fin (n + 1)) (d : ℕ) :
    homogeneousSubmodule (Fin (n + 1)) K d →ₗ[K] homogeneousSubmodule (Fin n) K d where
  toFun p := ⟨hyperplaneSubst a j p.val,
    (mem_homogeneousSubmodule d _).mpr
      (isHomogeneous_hyperplaneSubst a j ((mem_homogeneousSubmodule d p.val).mp p.property))⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

/-- Evaluation of `hyperplaneSubstHomogeneous` on underlying polynomials. -/
@[simp, grind =]
theorem coe_hyperplaneSubstHomogeneous (a : Fin (n + 1) → K) (j : Fin (n + 1)) (d : ℕ)
    (p : homogeneousSubmodule (Fin (n + 1)) K d) :
    (hyperplaneSubstHomogeneous a j d p : MvPolynomial (Fin n) K) = hyperplaneSubst a j p.val := by
  rw [hyperplaneSubstHomogeneous]; rfl

private lemma hyperplaneSubst_comp_rename (a : Fin (n + 1) → K) (j : Fin (n + 1)) :
    (hyperplaneSubst a j).comp (rename j.succAbove) = AlgHom.id K (MvPolynomial (Fin n) K) := by
  ext k; simp

private lemma hyperplaneRestrictQuot_comp_rename_subst {a : Fin (n + 1) → K} {j : Fin (n + 1)}
    (haj : a j ≠ 0) (p : MvPolynomial (Fin (n + 1)) K) :
    hyperplaneRestrictQuot a (rename j.succAbove (hyperplaneSubst a j p)) =
      hyperplaneRestrictQuot a p := by
  have hcomp : ((hyperplaneRestrictQuot a).comp (rename j.succAbove)).comp (hyperplaneSubst a j) =
      hyperplaneRestrictQuot a := by
    ext i; refine Fin.succAboveCases j ?_ (fun _ ↦ by simp) i
    dsimp only [AlgHom.coe_comp, Function.comp_apply]
    rw [hyperplaneSubst_X_self, show rename j.succAbove (-C (a j)⁻¹ *
      ∑ k : Fin n, C (a (j.succAbove k)) * X k) =
      -C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X (j.succAbove k) by simp,
      eq_comm, ← sub_eq_zero, ← map_sub, hyperplaneRestrictQuot_apply,
      Ideal.Quotient.eq_zero_iff_mem]
    have hdiff : X j - -C (a j)⁻¹ * ∑ k : Fin n, C (a (j.succAbove k)) * X (j.succAbove k) =
        C (a j)⁻¹ * linearForm a := by
      rw [linearForm_def, Fin.sum_univ_succAbove _ j, mul_add, ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ haj, map_one, one_mul]
      simp only [Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
    exact hdiff ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
  exact AlgHom.congr_fun hcomp p

/-- When `a j ≠ 0`, `hyperplaneSubst a j` descends to a `K`-algebra isomorphism
`(MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span {linearForm a}) ≃ₐ[K] MvPolynomial (Fin n) K`. -/
noncomputable def hyperplaneSubstQuotEquiv (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) :
    (MvPolynomial (Fin (n + 1)) K ⧸ Ideal.span {linearForm a}) ≃ₐ[K] MvPolynomial (Fin n) K :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (Ideal.span {linearForm a}) (hyperplaneSubst a j) fun _ hp ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp; simp [hyperplaneSubst_linearForm haj])
    ((hyperplaneRestrictQuot a).comp (rename j.succAbove))
    (by
      refine algHom_ext fun k ↦ ?_
      change hyperplaneSubst a j (rename j.succAbove (X k)) = X k; simp)
    (by
      refine Ideal.Quotient.algHom_ext K (algHom_ext fun i ↦ ?_)
      exact hyperplaneRestrictQuot_comp_rename_subst haj (X i))

/-- Forward application of `hyperplaneSubstQuotEquiv` on a quotient class. -/
@[simp, grind =]
theorem hyperplaneSubstQuotEquiv_apply (a : Fin (n + 1) → K) {j : Fin (n + 1)} (haj : a j ≠ 0)
    (p : MvPolynomial (Fin (n + 1)) K) :
    hyperplaneSubstQuotEquiv a haj (hyperplaneRestrictQuot a p) = hyperplaneSubst a j p := by
  change (hyperplaneSubstQuotEquiv a haj).toAlgHom (hyperplaneRestrictQuot a p) = _
  rw [hyperplaneSubstQuotEquiv, AlgEquiv.toAlgHom_ofAlgHom, hyperplaneRestrictQuot,
    ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

/-- Inverse application of `hyperplaneSubstQuotEquiv`. -/
@[simp, grind =]
theorem hyperplaneSubstQuotEquiv_symm_apply (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (r : MvPolynomial (Fin n) K) :
    (hyperplaneSubstQuotEquiv a haj).symm r = hyperplaneRestrictQuot a (rename j.succAbove r) := by
  rw [hyperplaneSubstQuotEquiv]; rfl

/-- Under `hyperplaneSubstQuotEquiv a haj`, `hyperplaneAmbientHomogeneous K a d` maps onto
`homogeneousSubmodule (Fin n) K d`. -/
theorem map_hyperplaneAmbientHomogeneous_hyperplaneSubstQuotEquiv (a : Fin (n + 1) → K)
    {j : Fin (n + 1)} (haj : a j ≠ 0) (d : ℕ) :
    (hyperplaneAmbientHomogeneous K a d).map (hyperplaneSubstQuotEquiv a haj).toLinearMap =
      homogeneousSubmodule (Fin n) K d := by
  ext r; simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply,
    mem_hyperplaneAmbientHomogeneous_iff, mem_homogeneousSubmodule]
  refine ⟨fun ⟨_, ⟨p, hp, rfl⟩, hr⟩ ↦ ?_, fun hr ↦
    ⟨hyperplaneRestrictQuot a (rename j.succAbove r),
      ⟨rename j.succAbove r, hr.rename_isHomogeneous, rfl⟩, by
        rw [hyperplaneSubstQuotEquiv_apply]
        exact AlgHom.congr_fun (hyperplaneSubst_comp_rename a j) r⟩⟩
  rw [← hr, hyperplaneSubstQuotEquiv_apply]; exact isHomogeneous_hyperplaneSubst a j hp

/-- Under `hyperplaneSubstQuotEquiv a haj`, `hyperplaneRestrictImage a W` maps onto
`(W.map (hyperplaneSubstHomogeneous a j d)).map (homogeneousSubmodule (Fin n) K d).subtype`. -/
theorem map_hyperplaneRestrictImage_hyperplaneSubstQuotEquiv (a : Fin (n + 1) → K)
    {j : Fin (n + 1)} (haj : a j ≠ 0) {d : ℕ}
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    (hyperplaneRestrictImage a W).map (hyperplaneSubstQuotEquiv a haj).toLinearMap =
      (W.map (hyperplaneSubstHomogeneous a j d)).map
        (homogeneousSubmodule (Fin n) K d).subtype := by
  ext r
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, mem_hyperplaneRestrictImage_iff,
    Submodule.coe_subtype]
  exact ⟨fun ⟨_, ⟨p, hpW, rfl⟩, hr⟩ ↦
      ⟨hyperplaneSubstHomogeneous a j d p, ⟨p, hpW, rfl⟩,
        (hyperplaneSubstQuotEquiv_apply a haj p.val).symm.trans hr⟩,
    fun ⟨_, ⟨p, hpW, rfl⟩, hr⟩ ↦
      ⟨hyperplaneRestrictQuot a p.val, ⟨p, hpW, rfl⟩,
        (hyperplaneSubstQuotEquiv_apply a haj p.val).trans hr⟩⟩

/-- When `a j ≠ 0`, `hyperplaneSubstQuotEquiv` restricts to a `K`-linear equivalence between
`hyperplaneAmbientHomogeneous K a d` and `homogeneousSubmodule (Fin n) K d`. -/
noncomputable def hyperplaneAmbientHomogeneousEquiv (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (d : ℕ) :
    hyperplaneAmbientHomogeneous K a d ≃ₗ[K] homogeneousSubmodule (Fin n) K d :=
  ((hyperplaneSubstQuotEquiv a haj).toLinearEquiv.submoduleMap
    (hyperplaneAmbientHomogeneous K a d)).trans
    (LinearEquiv.ofEq _ _ (map_hyperplaneAmbientHomogeneous_hyperplaneSubstQuotEquiv a haj d))

/-- Forward application of `hyperplaneAmbientHomogeneousEquiv`. -/
@[simp, grind =]
theorem coe_hyperplaneAmbientHomogeneousEquiv_apply (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) (d : ℕ) (q : hyperplaneAmbientHomogeneous K a d) :
    (hyperplaneAmbientHomogeneousEquiv a haj d q : MvPolynomial (Fin n) K) =
      hyperplaneSubstQuotEquiv a haj q.val := by
  rw [hyperplaneAmbientHomogeneousEquiv]; rfl

/-- When `a j ≠ 0`, the dimension of `hyperplaneRestrictImage a W` equals the dimension of
`W.map (hyperplaneSubstHomogeneous a j d)`. -/
theorem finrank_hyperplaneRestrictImage_eq_finrank_map (a : Fin (n + 1) → K) {j : Fin (n + 1)}
    (haj : a j ≠ 0) {d : ℕ} (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    Module.finrank K (hyperplaneRestrictImage a W) =
      Module.finrank K (W.map (hyperplaneSubstHomogeneous a j d)) := by
  rw [(Submodule.equivMapOfInjective (hyperplaneSubstQuotEquiv a haj).toLinearMap
      (hyperplaneSubstQuotEquiv a haj).injective (hyperplaneRestrictImage a W)).finrank_eq,
    map_hyperplaneRestrictImage_hyperplaneSubstQuotEquiv a haj W,
    ← (Submodule.equivMapOfInjective (homogeneousSubmodule (Fin n) K d).subtype
      Subtype.coe_injective (W.map (hyperplaneSubstHomogeneous a j d))).finrank_eq]

/-- For any nonzero `a : Fin (n + 1) → K`, `Module.finrank K (hyperplaneAmbientHomogeneous K a d) =
n.multichoose d`. -/
theorem finrank_hyperplaneAmbientHomogeneous_of_ne_zero {a : Fin (n + 1) → K} (ha : a ≠ 0)
    (d : ℕ) :
    Module.finrank K (hyperplaneAmbientHomogeneous K a d) = n.multichoose d := by
  obtain ⟨j, haj⟩ := Function.ne_iff.mp ha
  rw [(hyperplaneAmbientHomogeneousEquiv a haj d).finrank_eq,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]

/-- For `1 ≤ n` and nonzero `a : Fin (n + 1) → K`,
`Module.finrank K (hyperplaneAmbientHomogeneous K a d) = (n - 1 + d).choose d`. -/
theorem finrank_hyperplaneAmbientHomogeneous (hn : 1 ≤ n) {a : Fin (n + 1) → K} (ha : a ≠ 0)
    (d : ℕ) :
    Module.finrank K (hyperplaneAmbientHomogeneous K a d) = (n - 1 + d).choose d := by
  rw [finrank_hyperplaneAmbientHomogeneous_of_ne_zero ha d, Nat.multichoose_eq]; congr 1; omega

/-- When `a j ≠ 0`, the kernel of `hyperplaneSubst a j` is `Ideal.span {linearForm a}`. -/
theorem ker_hyperplaneSubst {a : Fin (n + 1) → K} {j : Fin (n + 1)} (haj : a j ≠ 0) :
    RingHom.ker (hyperplaneSubst a j : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) K) =
      Ideal.span {linearForm a} := by
  ext p
  rw [RingHom.mem_ker, RingHom.coe_coe, ← hyperplaneSubstQuotEquiv_apply a haj p,
    map_eq_zero_iff _ (hyperplaneSubstQuotEquiv a haj).injective,
    hyperplaneRestrictQuot_apply, Ideal.Quotient.eq_zero_iff_mem]

/-- For every `a`, `j`, and `d`, `hyperplaneSubstHomogeneous a j d` is surjective. -/
theorem hyperplaneSubstHomogeneous_surjective (a : Fin (n + 1) → K) (j : Fin (n + 1)) (d : ℕ) :
    Function.Surjective (hyperplaneSubstHomogeneous a j d) := fun r ↦
  ⟨⟨rename j.succAbove r.val, (mem_homogeneousSubmodule d _).mpr
    (((mem_homogeneousSubmodule d r.val).mp r.property).rename_isHomogeneous)⟩,
    Subtype.ext (AlgHom.congr_fun (hyperplaneSubst_comp_rename a j) r.val)⟩

end HyperplaneSubst

/-! ### 2. Cleared-Denominator Semicontinuity of Hyperplane Restriction Rank -/

section ClearedSubst

/-- Cleared-denominator coordinate-elimination `K`-algebra homomorphism
`K[X_0, ..., X_n] →ₐ[K] (K[Y_0, ..., Y_n])[Z_0, ..., Z_{n-1}]` sending
`X j ↦ -∑ k, Y (j.succAbove k) * Z k` and `X (j.succAbove k) ↦ Y j * Z k`. -/
noncomputable def clearedHyperplaneSubst (K : Type*) [CommRing K] (n : ℕ) (j : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) K →ₐ[K]
      MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1)) K) :=
  aeval (Fin.succAboveCases j
    (- ∑ k : Fin n, C (X (j.succAbove k)) * X k)
    (fun k ↦ C (X j) * X k))

/-- `clearedHyperplaneSubst K n j` sends `X j` to `-∑ k, C (X (j.succAbove k)) * X k`. -/
@[simp, grind =]
theorem clearedHyperplaneSubst_X_self (K : Type*) [CommRing K] (n : ℕ) (j : Fin (n + 1)) :
    clearedHyperplaneSubst K n j (X j) = - ∑ k : Fin n, C (X (j.succAbove k)) * X k := by
  simp [clearedHyperplaneSubst]

/-- `clearedHyperplaneSubst K n j` sends `X (j.succAbove k)` to `C (X j) * X k`. -/
@[simp, grind =]
theorem clearedHyperplaneSubst_X_succAbove (K : Type*) [CommRing K] (n : ℕ)
    (j : Fin (n + 1)) (k : Fin n) :
    clearedHyperplaneSubst K n j (X (j.succAbove k)) = C (X j) * X k := by
  simp [clearedHyperplaneSubst]

/-- Specializing coefficients of `clearedHyperplaneSubst K n j f` at `a` with `a j ≠ 0` scales
`hyperplaneSubst a j f` by `a j ^ d` for every degree-`d` homogeneous polynomial `f`. -/
theorem map_eval_clearedHyperplaneSubst {K : Type*} [Field K] {n d : ℕ}
    {j : Fin (n + 1)} {a : Fin (n + 1) → K} (haj : a j ≠ 0)
    {f : MvPolynomial (Fin (n + 1)) K} (hf : f.IsHomogeneous d) :
    map (eval a) (clearedHyperplaneSubst K n j f) = C (a j ^ d) * hyperplaneSubst a j f := by
  let g : Fin (n + 1) → MvPolynomial (Fin n) K := fun i ↦ hyperplaneSubst a j (X i)
  have hcomp : (map (eval a)).comp (clearedHyperplaneSubst K n j).toRingHom =
      eval₂Hom (C : K →+* MvPolynomial (Fin n) K)
        ((C (a j) : MvPolynomial (Fin n) K) • g) := by
    refine ringHom_ext (fun _ ↦ by simp [clearedHyperplaneSubst]) fun i ↦ ?_
    refine Fin.succAboveCases j ?_ (fun k ↦ by simp [g]) i
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      clearedHyperplaneSubst_X_self, map_neg, map_sum, map_mul, map_C, eval_X, map_X,
      eval₂Hom_X', Pi.smul_apply, smul_eq_mul, g, hyperplaneSubst_X_self]
    rw [← mul_assoc, mul_neg, ← map_mul, mul_inv_cancel₀ haj, map_one, neg_mul, one_mul]
  have hsubst : (hyperplaneSubst a j).toRingHom =
      eval₂Hom (C : K →+* MvPolynomial (Fin n) K) g :=
    ringHom_ext (fun _ ↦ by simp [hyperplaneSubst]) (fun _ ↦ by simp [g])
  calc map (eval a) (clearedHyperplaneSubst K n j f)
      = eval₂ (C : K →+* MvPolynomial (Fin n) K)
          ((C (a j) : MvPolynomial (Fin n) K) • g) f := RingHom.congr_fun hcomp f
    _ = C (a j ^ d) * eval₂ C g f := hf.eval₂_smul C (a j) g
    _ = C (a j ^ d) * hyperplaneSubst a j f :=
      congrArg (C (a j ^ d) * ·) (RingHom.congr_fun hsubst f).symm

private lemma exists_linearIndependent_submatrix_row {K ι κ : Type*} [Field K]
    [Finite ι] [Finite κ] (A : Matrix ι κ K) :
    ∃ ρ : Fin A.rank → ι, LinearIndependent K (A.submatrix ρ id).row := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent K (Set.range A.row)
  have : Fintype t := @Fintype.ofFinite t ((Set.finite_range A.row).subset ht_sub).to_subtype
  have hcard : Fintype.card t = A.rank := by
    have h := (finrank_span_eq_card ht_li).symm
    rwa [Subtype.range_coe, ht_span, A.finrank_span_range_row] at h
  have e : Fin A.rank ≃ t := (Fintype.equivFinOfCardEq hcard).symm
  choose ρ hρ using fun i : Fin A.rank ↦ ht_sub (e i).property
  exact ⟨ρ, (_root_.funext hρ : (A.submatrix ρ id).row = Subtype.val ∘ e) ▸
    ht_li.comp e e.injective⟩

private lemma exists_det_ne_zero_submatrix_of_rank {K ι κ : Type*} [Field K]
    [Finite ι] [Finite κ] (A : Matrix ι κ K) :
    ∃ (ρ : Fin A.rank → ι) (κ' : Fin A.rank → κ), (A.submatrix ρ κ').det ≠ 0 := by
  obtain ⟨ρ, hρ⟩ := exists_linearIndependent_submatrix_row A
  have hAt : (A.submatrix ρ id).transpose.rank = A.rank := by
    rw [Matrix.rank_transpose]; simpa using hρ.rank_matrix
  obtain ⟨κ₀, hκ₀⟩ := exists_linearIndependent_submatrix_row (A.submatrix ρ id).transpose
  let κ' : Fin A.rank → κ := κ₀ ∘ Fin.cast hAt.symm
  have hC_rank : (A.submatrix ρ κ').rank = Fintype.card (Fin A.rank) := by
    rw [← Matrix.rank_transpose]
    exact (hκ₀.comp (Fin.cast hAt.symm) (Fin.cast_injective _)).rank_matrix
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hC_rank
  let e := LinearEquiv.ofBijective (A.submatrix ρ κ').mulVecLin
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let N := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul : A.submatrix ρ κ' * N = 1 := by
    have hcomp : (A.submatrix ρ κ').mulVecLin.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun x ↦ e.apply_symm_apply x
    simpa [N, LinearMap.toMatrix'_comp, Matrix.toMatrix'_mulVecLin] using
      congrArg (LinearMap.toMatrix' (R := K) (m := Fin A.rank) (n := Fin A.rank)) hcomp
  refine ⟨ρ, κ', fun h0 ↦ zero_ne_one (α := K) ?_⟩
  rw [← Matrix.det_one (R := K) (n := Fin A.rank), ← hmul, Matrix.det_mul, h0, zero_mul]

/-- **Zariski-open rank semicontinuity for hyperplane restriction**: if there exists a nonzero
`u : Fin (n + 1) → K` with `hyperplaneRestrictCodim u W ≤ t`, then there exists a nonzero
polynomial `P : MvPolynomial (Fin (n + 1)) K` such that every `a` with `eval a P ≠ 0` satisfies
`a ≠ 0` and `hyperplaneRestrictCodim a W ≤ t`. -/
theorem exists_poly_hyperplaneRestrictCodim_le {K : Type*} [Field K] {n d t : ℕ}
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d))
    {u : Fin (n + 1) → K} (hu : u ≠ 0) (hut : hyperplaneRestrictCodim u W ≤ t) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a P ≠ 0 →
        a ≠ 0 ∧ hyperplaneRestrictCodim a W ≤ t := by
  classical
  obtain ⟨j, huj⟩ := Function.ne_iff.mp hu
  let bW := Module.finBasis K W
  let M := {β : Fin n →₀ ℕ // β.degree = d}
  let bH : Module.Basis M K (homogeneousSubmodule (Fin n) K d) :=
    TauCeti.homogeneousMonomialBasis d
  have : Fintype M := @Fintype.ofFinite M (Module.Finite.finite_basis bH)
  let eH : homogeneousSubmodule (Fin n) K d ≃ₗ[K] (M → K) :=
    bH.repr.trans (Finsupp.linearEquivFunOnFinite K K M)
  let B : Matrix (Fin (Module.finrank K W)) M (MvPolynomial (Fin (n + 1)) K) :=
    fun s β ↦ (clearedHyperplaneSubst K n j (bW s).val.val).coeff β.val
  have hrow_eq : ∀ (a : Fin (n + 1) → K) (haj : a j ≠ 0) (s : Fin (Module.finrank K W)),
      (B.map (eval a)).row s = (a j ^ d) • eH (hyperplaneSubstHomogeneous a j d (bW s).val) := by
    intro a haj s; ext β
    simp only [Matrix.row_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, eH,
      LinearEquiv.trans_apply, Finsupp.linearEquivFunOnFinite_apply, bH]
    dsimp only [B]
    rw [TauCeti.homogeneousMonomialBasis_repr_apply, coe_hyperplaneSubstHomogeneous, ← coeff_map,
      map_eval_clearedHyperplaneSubst haj ((mem_homogeneousSubmodule d _).mp (bW s).val.property),
      coeff_C_mul]
  have hrank_eq : ∀ (a : Fin (n + 1) → K) (haj : a j ≠ 0),
      (B.map (eval a)).rank = Module.finrank K (hyperplaneRestrictImage a W) := by
    intro a haj; rw [← Matrix.finrank_span_range_row]
    let φ : homogeneousSubmodule (Fin n) K d ≃ₗ[K] (M → K) :=
      eH.trans (LinearEquiv.smulOfNeZero K (M → K) (a j ^ d) (pow_ne_zero d haj))
    let ψ : W →ₗ[K] (M → K) :=
      φ.toLinearMap.comp ((hyperplaneSubstHomogeneous a j d).comp W.subtype)
    have hrange : Set.range (B.map (eval a)).row = ψ '' Set.range bW := by
      ext v; simp only [Set.mem_range, Set.mem_image, ψ, φ, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply,
        Submodule.coe_subtype]
      exact ⟨fun ⟨s, hs⟩ ↦ ⟨bW s, ⟨s, rfl⟩, (hrow_eq a haj s).symm.trans hs⟩,
        fun ⟨_, ⟨s, rfl⟩, hv⟩ ↦ ⟨s, (hrow_eq a haj s).trans hv⟩⟩
    have hψ_range : LinearMap.range ψ =
        (W.map (hyperplaneSubstHomogeneous a j d)).map φ.toLinearMap := by
      rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
    rw [hrange, ← Submodule.map_span, bW.span_eq, Submodule.map_top, hψ_range,
      φ.finrank_map_eq, finrank_hyperplaneRestrictImage_eq_finrank_map a haj W]
  obtain ⟨ρ, κ', hdet_u⟩ := exists_det_ne_zero_submatrix_of_rank (B.map (eval u))
  let P : MvPolynomial (Fin (n + 1)) K := X j * (B.submatrix ρ κ').det
  have heval_P : ∀ a : Fin (n + 1) → K,
      eval a P = a j * ((B.map (eval a)).submatrix ρ κ').det := fun a ↦ by
    simp only [P, map_mul, eval_X, RingHom.map_det]; rfl
  refine ⟨P, fun h0 ↦ (mul_eq_zero.mp (by rw [← heval_P, h0, map_zero])).elim huj hdet_u,
    fun a hPa ↦ ?_⟩
  rw [heval_P, mul_ne_zero_iff] at hPa
  have ha_ne : a ≠ 0 := fun h ↦ hPa.1 (congrFun h j)
  have hm_le : (B.map (eval u)).rank ≤ (B.map (eval a)).rank := by
    have h := Matrix.rank_submatrix_le (B.map (eval a)) ρ κ'
    rwa [Matrix.rank_of_det_ne_zero hPa.2, Fintype.card_fin] at h
  rw [hrank_eq u huj, hrank_eq a hPa.1] at hm_le
  refine ⟨ha_ne, ?_⟩
  rw [hyperplaneRestrictCodim, finrank_hyperplaneAmbientHomogeneous_of_ne_zero ha_ne d,
    ← finrank_hyperplaneAmbientHomogeneous_of_ne_zero hu d]
  rw [hyperplaneRestrictCodim] at hut; omega

end ClearedSubst

/-! ### 3. Colon Subspaces and the Double-Hyperplane Restriction Inequality -/

section ColonAndDoubleHyperplane

variable {σ K : Type*} [CommRing K]

/-- Multiplication by a degree-`1` homogeneous polynomial `h`, viewed as a `K`-linear map from
`homogeneousSubmodule σ K (d - 1)` to `homogeneousSubmodule σ K d` (`1 ≤ d`). -/
noncomputable def mulHomogeneousSubmodule {h : MvPolynomial σ K} (hh : h.IsHomogeneous 1)
    (d : ℕ) (hd : 1 ≤ d) :
    homogeneousSubmodule σ K (d - 1) →ₗ[K] homogeneousSubmodule σ K d where
  toFun f := ⟨h * f.val, by
    simpa [Nat.add_sub_cancel' hd] using
      hh.mul ((mem_homogeneousSubmodule (d - 1) f.val).mp f.property)⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

/-- Underlying polynomial of `mulHomogeneousSubmodule hh d hd f`. -/
@[simp, grind =]
theorem coe_mulHomogeneousSubmodule {h : MvPolynomial σ K} (hh : h.IsHomogeneous 1)
    (d : ℕ) (hd : 1 ≤ d) (f : homogeneousSubmodule σ K (d - 1)) :
    (mulHomogeneousSubmodule hh d hd f : MvPolynomial σ K) = h * f.val := by
  rw [mulHomogeneousSubmodule]; rfl

/-- The degree-`(d - 1)` **colon subspace** `(W : h) = {f ∈ S_{d - 1} : h * f ∈ W}` of a
homogeneous degree-`d` subspace `W ⊆ K[X_σ]_d` (`1 ≤ d`) by a degree-`1` form `h`. -/
noncomputable def colonHomogeneousSubmodule {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule σ K d))
    {h : MvPolynomial σ K} (hh : h.IsHomogeneous 1) :
    Submodule K (homogeneousSubmodule σ K (d - 1)) :=
  W.comap (mulHomogeneousSubmodule hh d hd)

/-- Membership characterization for `colonHomogeneousSubmodule`. -/
theorem mem_colonHomogeneousSubmodule_iff {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule σ K d))
    {h : MvPolynomial σ K} (hh : h.IsHomogeneous 1)
    (f : homogeneousSubmodule σ K (d - 1)) :
    f ∈ colonHomogeneousSubmodule hd W hh ↔ mulHomogeneousSubmodule hh d hd f ∈ W := Iff.rfl

/-- For `1 ≤ d`, the kernel of `hyperplaneRestrictQuot a` restricted to `homogeneousSubmodule σ K d`
equals the image `linearForm a * S_{d - 1}` of `mulHomogeneousSubmodule`. -/
theorem ker_hyperplaneRestrictHomogeneous [Fintype σ] (a : σ → K) {d : ℕ} (hd : 1 ≤ d) :
    LinearMap.ker ((hyperplaneRestrictQuot a).toLinearMap.comp
        (homogeneousSubmodule σ K d).subtype) =
      LinearMap.range (mulHomogeneousSubmodule (isHomogeneous_linearForm a) d hd) := by
  ext f; simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype,
    AlgHom.toLinearMap_apply, LinearMap.mem_range]
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
  · rw [hyperplaneRestrictQuot_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hf
    obtain ⟨q, hfq⟩ := hf
    refine ⟨⟨homogeneousComponent (d - 1) q, homogeneousComponent_mem (d - 1) q⟩, Subtype.ext ?_⟩
    change linearForm a * homogeneousComponent (d - 1) q = f.val
    have hsum : f.val = ∑ m ∈ Finset.range (q.totalDegree + 1),
        if d = 1 + m then linearForm a * homogeneousComponent m q else 0 := by
      calc f.val = homogeneousComponent d f.val :=
            (homogeneousComponent_eq_self ((mem_homogeneousSubmodule d f.val).mp f.property)).symm
        _ = homogeneousComponent d (linearForm a *
              ∑ m ∈ Finset.range (q.totalDegree + 1), homogeneousComponent m q) := by
            rw [hfq, sum_homogeneousComponent]
        _ = _ := by
            rw [Finset.mul_sum, map_sum]
            exact Finset.sum_congr rfl fun m _ ↦ homogeneousComponent_of_mem
              ((isHomogeneous_linearForm a).mul (homogeneousComponent_isHomogeneous m q))
    rw [hsum]
    by_cases hmem : d - 1 ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single (d - 1) (fun m _ hm ↦ by simp [show d ≠ 1 + m by omega])
        (fun h ↦ absurd hmem h)]
      simp [Nat.add_sub_cancel' hd]
    · have hgt : q.totalDegree < d - 1 := by simp only [Finset.mem_range] at hmem; omega
      rw [homogeneousComponent_eq_zero (d - 1) q hgt, mul_zero]
      exact (Finset.sum_eq_zero fun m hm ↦ by
        simp only [Finset.mem_range] at hm; simp [show d ≠ 1 + m by omega]).symm
  · rw [← hg]; change hyperplaneRestrictQuot a (linearForm a * g.val) = 0
    rw [map_mul, hyperplaneRestrictQuot_linearForm, zero_mul]

/-- Over a field `F`, for `1 ≤ d`, `hyperplaneRestrictCodim a W` equals
`finrank F (S_d ⧸ (W ⊔ linearForm a * S_{d - 1}))`. -/
theorem hyperplaneRestrictCodim_eq_finrank_quotient_sup {F : Type*} [Field F] [Fintype σ]
    (a : σ → F) {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule F (homogeneousSubmodule σ F d)) :
    hyperplaneRestrictCodim a W =
      Module.finrank F
        (homogeneousSubmodule σ F d ⧸
          (W ⊔ LinearMap.range (mulHomogeneousSubmodule (isHomogeneous_linearForm a) d hd))) := by
  let π : homogeneousSubmodule σ F d →ₗ[F] hyperplaneAmbientHomogeneous F a d :=
    LinearMap.codRestrict (hyperplaneAmbientHomogeneous F a d)
      ((hyperplaneRestrictQuot a).toLinearMap.comp (homogeneousSubmodule σ F d).subtype)
      (fun p ↦ (mem_hyperplaneAmbientHomogeneous_iff a d _).mpr ⟨p.val, p.property, rfl⟩)
  have hπ_surj : Function.Surjective π := fun ⟨q, hq⟩ ↦ by
    obtain ⟨p, hp, rfl⟩ := (mem_hyperplaneAmbientHomogeneous_iff a d q).mp hq
    exact ⟨⟨p, hp⟩, rfl⟩
  let W_img := (hyperplaneRestrictImage a W).comap (hyperplaneAmbientHomogeneous F a d).subtype
  let θ := W_img.mkQ.comp π
  have hker : LinearMap.ker θ =
      W ⊔ LinearMap.range (mulHomogeneousSubmodule (isHomogeneous_linearForm a) d hd) := by
    ext f; simp only [θ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, W_img, Submodule.mem_comap, Submodule.coe_subtype,
      mem_hyperplaneRestrictImage_iff]
    rw [← ker_hyperplaneRestrictHomogeneous a hd]
    refine ⟨fun ⟨w, hwW, hw_eq⟩ ↦ ?_, fun hf ↦ ?_⟩
    · have hsub : f - w ∈ LinearMap.ker ((hyperplaneRestrictQuot a).toLinearMap.comp
          (homogeneousSubmodule σ F d).subtype) := by
        change hyperplaneRestrictQuot a (f.val - w.val) = 0
        rw [map_sub, sub_eq_zero]; exact hw_eq.symm
      simpa [add_sub_cancel] using Submodule.add_mem_sup hwW hsub
    · obtain ⟨w, hwW, k, hk, rfl⟩ := Submodule.mem_sup.mp hf
      change hyperplaneRestrictQuot a k.val = 0 at hk
      exact ⟨w, hwW, by
        change hyperplaneRestrictQuot a w.val = hyperplaneRestrictQuot a (w.val + k.val)
        rw [map_add, hk, add_zero]⟩
  rw [hyperplaneRestrictCodim_eq_finrank_quotient a W,
    ← (LinearMap.quotKerEquivOfSurjective θ
      ((Submodule.mkQ_surjective W_img).comp hπ_surj)).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker).finrank_eq]

/-- **Codimension splitting along a linear form (quotient form)**: for `1 ≤ d`,
`finrank (S_d ⧸ W) = hyperplaneRestrictCodim u W + finrank (S_{d - 1} ⧸ (W : linearForm u))`. -/
theorem finrank_quotient_eq_hyperplaneRestrictCodim_add_colon {F : Type*} [Field F] [Fintype σ]
    {d : ℕ} (hd : 1 ≤ d) (W : Submodule F (homogeneousSubmodule σ F d)) (u : σ → F) :
    Module.finrank F (homogeneousSubmodule σ F d ⧸ W) =
      hyperplaneRestrictCodim u W +
        Module.finrank F
          (homogeneousSubmodule σ F (d - 1) ⧸
            colonHomogeneousSubmodule hd W (isHomogeneous_linearForm u)) := by
  let M := mulHomogeneousSubmodule (isHomogeneous_linearForm u) d hd
  let μ := W.mkQ.comp M
  have hker_μ : LinearMap.ker μ = colonHomogeneousSubmodule hd W (isHomogeneous_linearForm u) := by
    ext f; simp [μ, M, colonHomogeneousSubmodule, Submodule.Quotient.mk_eq_zero]
  let q := (LinearMap.range μ).mkQ.comp W.mkQ
  have hker_q : LinearMap.ker q = W ⊔ LinearMap.range M := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.range_comp,
      Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm]
  have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range μ)
  rw [← (LinearMap.quotKerEquivRange μ).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker_μ).finrank_eq,
    ← (LinearMap.quotKerEquivOfSurjective q
      ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective W))).finrank_eq,
    (Submodule.quotEquivOfEq _ _ hker_q).finrank_eq,
    ← hyperplaneRestrictCodim_eq_finrank_quotient_sup u hd W] at hadd
  exact hadd.symm

/-- **Codimension splitting along a linear form (difference form)**: for `1 ≤ d`,
`finrank S_d - finrank W = hyperplaneRestrictCodim u W + (finrank S_{d - 1} - finrank (W : ℓ_u))`.
-/
theorem finrank_sub_eq_hyperplaneRestrictCodim_add_colon {F : Type*} [Field F] [Fintype σ]
    {d : ℕ} (hd : 1 ≤ d) (W : Submodule F (homogeneousSubmodule σ F d)) (u : σ → F) :
    Module.finrank F (homogeneousSubmodule σ F d) - Module.finrank F W =
      hyperplaneRestrictCodim u W +
        (Module.finrank F (homogeneousSubmodule σ F (d - 1)) -
          Module.finrank F (colonHomogeneousSubmodule hd W (isHomogeneous_linearForm u))) := by
  have h1 := Submodule.finrank_quotient_add_finrank W
  have h2 := Submodule.finrank_quotient_add_finrank
    (colonHomogeneousSubmodule hd W (isHomogeneous_linearForm u))
  have h3 := finrank_quotient_eq_hyperplaneRestrictCodim_add_colon hd W u; omega

/-- Coefficient vector of `hyperplaneSubst u j (linearForm v)` in `Fin n → F`:
`k ↦ v (j.succAbove k) - (u j)⁻¹ * u (j.succAbove k) * v j`. -/
noncomputable def hyperplaneSubstLinearFormCoords {n : ℕ} {F : Type*} [Field F]
    (u : Fin (n + 1) → F) (j : Fin (n + 1)) (v : Fin (n + 1) → F) : Fin n → F :=
  fun k ↦ v (j.succAbove k) - (u j)⁻¹ * u (j.succAbove k) * v j

/-- Coordinate evaluation of `hyperplaneSubstLinearFormCoords u j v`. -/
@[simp, grind =]
theorem hyperplaneSubstLinearFormCoords_apply {n : ℕ} {F : Type*} [Field F]
    (u : Fin (n + 1) → F) (j : Fin (n + 1)) (v : Fin (n + 1) → F) (k : Fin n) :
    hyperplaneSubstLinearFormCoords u j v k =
      v (j.succAbove k) - (u j)⁻¹ * u (j.succAbove k) * v j := by
  simp [hyperplaneSubstLinearFormCoords]

/-- Applying `hyperplaneSubst u j` to `linearForm v` yields the linear form with coefficients
`hyperplaneSubstLinearFormCoords u j v`. -/
theorem hyperplaneSubst_linearForm_eq {n : ℕ} {F : Type*} [Field F]
    (u : Fin (n + 1) → F) (j : Fin (n + 1)) (v : Fin (n + 1) → F) :
    hyperplaneSubst u j (linearForm v) =
      linearForm (hyperplaneSubstLinearFormCoords u j v) := by
  rw [linearForm_def, Fin.sum_univ_succAbove _ j, map_add, map_mul, hyperplaneSubst_X_self,
    map_sum, linearForm_def]
  simp only [map_mul, hyperplaneSubst_X_succAbove]
  simp only [hyperplaneSubst, aeval_C, algebraMap_eq]
  rw [neg_mul, mul_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [hyperplaneSubstLinearFormCoords, map_sub, map_mul]; ring

/-- **Double-hyperplane restriction inequality**: for `2 ≤ d`, `u j ≠ 0`, and any `v`,
`hyperplaneRestrictCodim v W ≤ hyperplaneRestrictCodim (Λ v) (W.map φ_{u, j}) +
hyperplaneRestrictCodim v (W : linearForm u)`. -/
theorem hyperplaneRestrictCodim_le_double_hyperplane {n d : ℕ} {F : Type*} [Field F]
    (hd : 2 ≤ d) {u : Fin (n + 1) → F} {j : Fin (n + 1)} (huj : u j ≠ 0)
    (v : Fin (n + 1) → F) (W : Submodule F (homogeneousSubmodule (Fin (n + 1)) F d)) :
    hyperplaneRestrictCodim v W ≤
      hyperplaneRestrictCodim (hyperplaneSubstLinearFormCoords u j v)
        (W.map (hyperplaneSubstHomogeneous u j d)) +
      hyperplaneRestrictCodim v
        (colonHomogeneousSubmodule (by omega) W (isHomogeneous_linearForm u)) := by
  have hd1 : 1 ≤ d := by omega
  have hdm1 : 1 ≤ d - 1 := by omega
  let h1 := isHomogeneous_linearForm u; let h2 := isHomogeneous_linearForm v
  let M1 := mulHomogeneousSubmodule h1 d hd1
  let M2 := mulHomogeneousSubmodule h2 d hd1
  let M2' := mulHomogeneousSubmodule h2 (d - 1) hdm1
  let W' := colonHomogeneousSubmodule hd1 W h1
  let A := W ⊔ LinearMap.range M2; let B := W' ⊔ LinearMap.range M2'
  let μ := A.mkQ.comp M1
  have hB_le : B ≤ LinearMap.ker μ := by
    refine sup_le (fun f hf ↦ by
      simpa [μ, Submodule.Quotient.mk_eq_zero] using
        Submodule.mem_sup_left (show M1 f ∈ W from hf)) ?_
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_sup_right ⟨mulHomogeneousSubmodule h1 (d - 1) hdm1 g, Subtype.ext ?_⟩
    change linearForm v * (linearForm u * g.val) = linearForm u * (linearForm v * g.val); ring
  let μbar := B.liftQ μ hB_le
  let q := (LinearMap.range μbar).mkQ.comp A.mkQ
  have hker_q : LinearMap.ker q = A ⊔ LinearMap.range M1 := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, Submodule.range_liftQ, LinearMap.range_comp,
      Submodule.comap_map_eq, Submodule.ker_mkQ, sup_comm]
  have hquot_split :
      Module.finrank F (homogeneousSubmodule (Fin (n + 1)) F d ⧸ A) ≤
        Module.finrank F (homogeneousSubmodule (Fin (n + 1)) F d ⧸ (A ⊔ LinearMap.range M1)) +
        Module.finrank F (homogeneousSubmodule (Fin (n + 1)) F (d - 1) ⧸ B) := by
    have hadd := Submodule.finrank_quotient_add_finrank (LinearMap.range μbar)
    have him_le := μbar.finrank_range_le
    rw [← (LinearMap.quotKerEquivOfSurjective q
      ((Submodule.mkQ_surjective _).comp (Submodule.mkQ_surjective A))).finrank_eq,
      (Submodule.quotEquivOfEq _ _ hker_q).finrank_eq] at hadd
    omega
  let φ := hyperplaneSubstHomogeneous u j d; let Wtilde := W.map φ
  let M2tilde := mulHomogeneousSubmodule
    (isHomogeneous_linearForm (hyperplaneSubstLinearFormCoords u j v)) d hd1
  have hker_φ : LinearMap.ker φ = LinearMap.range M1 := by
    rw [← ker_hyperplaneRestrictHomogeneous u hd1]; ext f
    simp only [LinearMap.mem_ker, φ, Subtype.ext_iff, coe_hyperplaneSubstHomogeneous,
      Submodule.coe_zero, LinearMap.comp_apply, Submodule.coe_subtype, AlgHom.toLinearMap_apply]
    rw [← hyperplaneSubstQuotEquiv_apply u huj f.val,
      map_eq_zero_iff _ (hyperplaneSubstQuotEquiv u huj).injective]
  have hmap_M2 : (LinearMap.range M2).map φ = LinearMap.range M2tilde := by
    ext r; simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨fun ⟨_, ⟨g, rfl⟩, hr⟩ ↦ ⟨hyperplaneSubstHomogeneous u j (d - 1) g, Subtype.ext ?_⟩,
      fun ⟨g', hr⟩ ↦ ?_⟩
    · rw [← hr]; change linearForm (hyperplaneSubstLinearFormCoords u j v) *
        hyperplaneSubst u j g.val = hyperplaneSubst u j (linearForm v * g.val)
      rw [map_mul, hyperplaneSubst_linearForm_eq]
    · obtain ⟨g, rfl⟩ := hyperplaneSubstHomogeneous_surjective u j (d - 1) g'
      refine ⟨M2 g, ⟨g, rfl⟩, Subtype.ext ?_⟩
      rw [← hr]; change hyperplaneSubst u j (linearForm v * g.val) =
        linearForm (hyperplaneSubstLinearFormCoords u j v) * hyperplaneSubst u j g.val
      rw [map_mul, hyperplaneSubst_linearForm_eq]
  have hker_map : (LinearMap.ker φ).map φ = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun _ ⟨_, hx, hy⟩ ↦ hy.symm.trans hx
  have hmap_sup : (A ⊔ LinearMap.range M1).map φ = Wtilde ⊔ LinearMap.range M2tilde := by
    rw [Submodule.map_sup, Submodule.map_sup, ← hker_φ, hker_map, sup_bot_eq, hmap_M2]
  let θ := (Wtilde ⊔ LinearMap.range M2tilde).mkQ.comp φ
  have hker_θ : LinearMap.ker θ = A ⊔ LinearMap.range M1 := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← hmap_sup, Submodule.comap_map_eq, hker_φ,
      sup_eq_left.mpr le_sup_right]
  have hθ_surj : Function.Surjective θ :=
    (Submodule.mkQ_surjective _).comp (hyperplaneSubstHomogeneous_surjective u j d)
  have hmid :
      Module.finrank F (homogeneousSubmodule (Fin (n + 1)) F d ⧸ (A ⊔ LinearMap.range M1)) =
        hyperplaneRestrictCodim (hyperplaneSubstLinearFormCoords u j v) Wtilde := by
    rw [hyperplaneRestrictCodim_eq_finrank_quotient_sup _ hd1 Wtilde,
      ← (LinearMap.quotKerEquivOfSurjective θ hθ_surj).finrank_eq,
      (Submodule.quotEquivOfEq _ _ hker_θ).finrank_eq]
  rw [hyperplaneRestrictCodim_eq_finrank_quotient_sup v hd1 W,
    hyperplaneRestrictCodim_eq_finrank_quotient_sup v hdm1 W', ← hmid]
  exact hquot_split

end ColonAndDoubleHyperplane

/-! ### 4. Green's Hyperplane Restriction Theorem and Dual-Lower Corollaries -/

section GreenTheorem

/-- **Nonvanishing of multivariate polynomials on infinite boxes**: if `Q : MvPolynomial (Fin m) K`
is nonzero over a field `K` and `U i ⊆ K` is infinite for every `i : Fin m`, then there exists
`a ∈ Set.pi Set.univ U` with `eval a Q ≠ 0`. -/
theorem exists_eval_ne_zero_in_infinite_box {K : Type*} [Field K] {m : ℕ}
    {Q : MvPolynomial (Fin m) K} (hQ : Q ≠ 0)
    (U : Fin m → Set K) (hU : ∀ i, (U i).Infinite) :
    ∃ a ∈ Set.pi Set.univ U, eval a Q ≠ 0 := by
  by_contra h; push Not at h; exact hQ (funext_set U hU fun a ha ↦ by simpa using h a ha)

/-- **Base case `n = 0` (one variable)**: for every field `K`, `1 ≤ d`, and subspace
`W ⊆ K[X_0]_d`, `P = X 0` is nonzero and every `a` with `eval a (X 0) ≠ 0` satisfies `a ≠ 0` and
`hyperplaneRestrictCodim a W = 0 ≤ (finrank S_d - finrank W)_{<d>}`. -/
theorem green_hyperplane_restriction_zero {K : Type*} [Field K] {d : ℕ} (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule (Fin 1) K d)) :
    (X (0 : Fin 1) : MvPolynomial (Fin 1) K) ≠ 0 ∧
      ∀ a : Fin 1 → K, eval a (X (0 : Fin 1)) ≠ 0 →
        a ≠ 0 ∧ hyperplaneRestrictCodim a W = 0 ∧
          hyperplaneRestrictCodim a W ≤
            PaperLib.Nat.macaulayLowerGreen d
              (Module.finrank K (homogeneousSubmodule (Fin 1) K d) - Module.finrank K W) := by
  refine ⟨X_ne_zero 0, fun a ha0 ↦ ?_⟩
  have ha_ne : a ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hcodim : hyperplaneRestrictCodim a W = 0 := by
    rw [hyperplaneRestrictCodim, finrank_hyperplaneAmbientHomogeneous_of_ne_zero ha_ne d]
    rcases d with _ | d' <;> [omega; simp]
  exact ⟨ha_ne, hcodim, hcodim ▸ Nat.zero_le _⟩

/-- **Base case `d = 1`**: for every field `K`, `n : ℕ`, and subspace `W ⊆ K[X_0, ..., X_n]_1`,
there exists a nonzero polynomial `P` such that every `a` with `eval a P ≠ 0` satisfies `a ≠ 0`
and `hyperplaneRestrictCodim a W ≤ (finrank S_1 - finrank W)_{<1>}`. -/
theorem green_hyperplane_restriction_deg_one {K : Type*} [Field K] {n : ℕ}
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K 1)) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a P ≠ 0 →
        a ≠ 0 ∧ hyperplaneRestrictCodim a W ≤
          PaperLib.Nat.macaulayLowerGreen 1
            (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K 1) - Module.finrank K W) := by
  by_cases htop : W = ⊤
  · subst htop
    exact ⟨X (0 : Fin (n + 1)), X_ne_zero 0, fun a ha0 ↦ ⟨fun h ↦ ha0 (by simp [h]), by simp⟩⟩
  · obtain ⟨ψ, hψ_ne, hψ_ker⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.mpr htop)
    let xvec : Fin (n + 1) → homogeneousSubmodule (Fin (n + 1)) K 1 :=
      fun i ↦ ⟨X i, isHomogeneous_X K i⟩
    let v : Fin (n + 1) → K := fun i ↦ ψ (xvec i)
    have hspan_x : Submodule.span K (Set.range xvec) = ⊤ := by
      rw [eq_top_iff, ← (TauCeti.homogeneousMonomialBasis (σ := Fin (n + 1)) (R := K) 1).span_eq]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨α, hα⟩, rfl⟩
      have hsum : ∑ i : Fin (n + 1), α i = 1 := by simpa [Finsupp.degree_eq_sum] using hα
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra h; push Not at h; simp [h] at hsum
      have hα_eq : α = Finsupp.single i 1 := Finsupp.ext fun k ↦ by
        by_cases hki : k = i
        · subst hki
          have := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k) (f := α)
          simp only [Finsupp.single_eq_same]; omega
        · have := Finset.add_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            (Finset.mem_univ k) (Ne.symm hki) (f := α)
          simp only [Finsupp.single_eq_of_ne hki]; omega
      exact Submodule.subset_span ⟨i, Subtype.ext (by simp [xvec, hα_eq, X])⟩
    have hv_ne : v ≠ 0 := fun hv0 ↦ hψ_ne <| LinearMap.ext fun f ↦ by
      have hf : f ∈ Submodule.span K (Set.range xvec) := by rw [hspan_x]; trivial
      refine Submodule.span_induction (p := fun g _ ↦ ψ g = 0) ?_ (map_zero ψ)
        (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
        (fun _ _ _ hx ↦ by rw [map_smul, hx, smul_zero]) hf
      rintro _ ⟨i, rfl⟩; exact congrFun hv0 i
    refine ⟨linearForm v, mt linearForm_eq_zero_iff.mp hv_ne, fun a hPa ↦ ?_⟩
    let ℓ : homogeneousSubmodule (Fin (n + 1)) K 1 := ⟨linearForm a, isHomogeneous_linearForm a⟩
    have hℓ_eq : ℓ = ∑ i : Fin (n + 1), a i • xvec i :=
      Subtype.ext (by simp [ℓ, linearForm_def, xvec, smul_eq_C_mul])
    have hψℓ : ψ ℓ ≠ 0 := by
      rw [hℓ_eq, map_sum]; simpa [eval_linearForm, v, mul_comm] using hPa
    have hℓ_ne : ℓ ≠ 0 := fun h0 ↦ hψℓ (by rw [h0, map_zero])
    refine ⟨fun ha0 ↦ hℓ_ne (Subtype.ext (by simp [ℓ, ha0])), ?_⟩
    let K₁ := LinearMap.range (mulHomogeneousSubmodule (isHomogeneous_linearForm a) 1 le_rfl)
    have hK₁_eq : K₁ = K ∙ ℓ := by
      ext f; simp only [K₁, LinearMap.mem_range, Submodule.mem_span_singleton]
      refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.val.coeff 0, Subtype.ext ?_⟩,
        fun ⟨c, hc⟩ ↦ ⟨⟨C c, isHomogeneous_C _ _⟩, Subtype.ext ?_⟩⟩
      · have hg0 : C (g.val.coeff 0) = g.val := by
          simpa [homogeneousComponent_zero] using
            homogeneousComponent_eq_self ((mem_homogeneousSubmodule 0 g.val).mp g.property)
        rw [← hg]; change g.val.coeff 0 • linearForm a = linearForm a * g.val
        rw [smul_eq_C_mul, hg0, mul_comm]
      · rw [← hc]; change linearForm a * C c = c • linearForm a; rw [smul_eq_C_mul, mul_comm]
    have hinf : W ⊓ K₁ = ⊥ := by
      rw [Submodule.eq_bot_iff, hK₁_eq]
      rintro f ⟨hfW, hfK⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hfK
      have h0 : c * ψ ℓ = 0 := by
        simpa [smul_eq_mul] using (LinearMap.mem_ker.mp (hψ_ker hfW) : ψ (c • ℓ) = 0)
      rcases mul_eq_zero.mp h0 with rfl | h
      · simp
      · exact absurd h hψℓ
    have hK₁_fin : Module.finrank K K₁ = 1 := by rw [hK₁_eq, finrank_span_singleton hℓ_ne]
    have hfin_sup := Submodule.finrank_sup_add_finrank_inf_eq W K₁
    rw [hinf, finrank_bot, add_zero, hK₁_fin] at hfin_sup
    have hfin_q := Submodule.finrank_quotient_add_finrank (W ⊔ K₁)
    rw [hyperplaneRestrictCodim_eq_finrank_quotient_sup a le_rfl W,
      PaperLib.Nat.macaulayLowerGreen_one]
    change Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K 1 ⧸ (W ⊔ K₁)) ≤ _
    omega

/-- Linear coordinate-elimination pullback `K[T_0, ..., T_{n-1}] →ₐ[K] K[Y_0, ..., Y_n]` sending
`T_k ↦ Y (j.succAbove k) - (u j)⁻¹ * u (j.succAbove k) * Y j`. -/
noncomputable def hyperplanePullback {n : ℕ} {K : Type*} [Field K]
    (u : Fin (n + 1) → K) (j : Fin (n + 1)) :
    MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K :=
  aeval (fun k : Fin n ↦ X (j.succAbove k) - C ((u j)⁻¹ * u (j.succAbove k)) * X j)

/-- `hyperplanePullback u j` sends `X k` to
`X (j.succAbove k) - C ((u j)⁻¹ * u (j.succAbove k)) * X j`. -/
@[simp, grind =]
theorem hyperplanePullback_X {n : ℕ} {K : Type*} [Field K]
    (u : Fin (n + 1) → K) (j : Fin (n + 1)) (k : Fin n) :
    hyperplanePullback u j (X k) =
      X (j.succAbove k) - C ((u j)⁻¹ * u (j.succAbove k)) * X j := by
  simp [hyperplanePullback]

/-- `hyperplanePullback u j` is injective (it admits a left inverse sending `Y_j ↦ 0` and
`Y (j.succAbove k) ↦ T_k`). -/
theorem hyperplanePullback_injective {n : ℕ} {K : Type*} [Field K]
    (u : Fin (n + 1) → K) (j : Fin (n + 1)) :
    Function.Injective (hyperplanePullback u j) := by
  let τ : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin n) K :=
    aeval (Fin.succAboveCases j 0 X)
  have hcomp : τ.comp (hyperplanePullback u j) = AlgHom.id K (MvPolynomial (Fin n) K) := by
    ext k; simp [τ, hyperplanePullback]
  intro x y hxy
  simpa [← AlgHom.comp_apply, hcomp] using congrArg τ hxy

/-- Evaluating `hyperplanePullback u j P₁` at `v` equals evaluating `P₁` at
`hyperplaneSubstLinearFormCoords u j v`. -/
@[simp, grind =]
theorem eval_hyperplanePullback {n : ℕ} {K : Type*} [Field K]
    (u : Fin (n + 1) → K) (j : Fin (n + 1)) (P₁ : MvPolynomial (Fin n) K) (v : Fin (n + 1) → K) :
    eval v (hyperplanePullback u j P₁) = eval (hyperplaneSubstLinearFormCoords u j v) P₁ := by
  have hcomp : (eval v).comp (hyperplanePullback u j).toRingHom =
      (eval (hyperplaneSubstLinearFormCoords u j v) : MvPolynomial (Fin n) K →+* K) :=
    ringHom_ext (fun _ ↦ by simp [hyperplanePullback])
      (fun _ ↦ by simp [hyperplanePullback, hyperplaneSubstLinearFormCoords])
  exact RingHom.congr_fun hcomp P₁

private lemma green_hyperplane_restriction_aux {K : Type*} [Field K] [Infinite K] :
    ∀ s n d : ℕ, n + d = s → 1 ≤ d →
      ∀ W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d),
        ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
          ∀ a : Fin (n + 1) → K, eval a P ≠ 0 →
            a ≠ 0 ∧ hyperplaneRestrictCodim a W ≤
              PaperLib.Nat.macaulayLowerGreen d
                (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) -
                  Module.finrank K W) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro n d hnd hd W
    rcases n with _ | m
    · obtain ⟨hX, hgen⟩ := green_hyperplane_restriction_zero hd W
      exact ⟨X 0, hX, fun a ha ↦ ⟨(hgen a ha).1, (hgen a ha).2.2⟩⟩
    · by_cases hd1 : d = 1
      · subst hd1; exact green_hyperplane_restriction_deg_one W
      · have hd2 : 2 ≤ d := by omega
        let S : Set ℕ := {k | ∃ u : Fin (m + 2) → K, u ≠ 0 ∧ hyperplaneRestrictCodim u W = k}
        have hS_ne : S.Nonempty :=
          ⟨hyperplaneRestrictCodim (Pi.single (0 : Fin (m + 2)) (1 : K)) W, Pi.single 0 1,
            fun h0 ↦ by have := congrFun h0 0; simp at this, rfl⟩
        classical
        let c₁ := Nat.find hS_ne
        obtain ⟨u, hu, hc₁_eq⟩ := Nat.find_spec hS_ne
        change hyperplaneRestrictCodim u W = c₁ at hc₁_eq
        have hc₁_min : ∀ v : Fin (m + 2) → K, v ≠ 0 → c₁ ≤ hyperplaneRestrictCodim v W :=
          fun v hv ↦ Nat.find_min' hS_ne ⟨v, hv, rfl⟩
        obtain ⟨j, huj⟩ := Function.ne_iff.mp hu
        let Wtilde := W.map (hyperplaneSubstHomogeneous u j d)
        have hcodim_tilde :
            Module.finrank K (homogeneousSubmodule (Fin (m + 1)) K d) -
              Module.finrank K Wtilde = c₁ := by
          rw [← hc₁_eq, hyperplaneRestrictCodim,
            finrank_hyperplaneAmbientHomogeneous_of_ne_zero hu d,
            finrank_hyperplaneRestrictImage_eq_finrank_map u huj W,
            TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin]
        obtain ⟨P₁, hP₁_ne, hgen₁⟩ := ih (m + d) (by omega) m d rfl hd Wtilde
        let Q₁ := hyperplanePullback u j P₁
        have hQ₁_ne : Q₁ ≠ 0 := fun h0 ↦
          hP₁_ne (hyperplanePullback_injective u j (h0.trans (map_zero _).symm))
        let W' := colonHomogeneousSubmodule hd W (isHomogeneous_linearForm u)
        let c₂ := Module.finrank K (homogeneousSubmodule (Fin (m + 2)) K (d - 1)) -
          Module.finrank K W'
        have hsplit : Module.finrank K (homogeneousSubmodule (Fin (m + 2)) K d) -
            Module.finrank K W = c₁ + c₂ :=
          hc₁_eq ▸ finrank_sub_eq_hyperplaneRestrictCodim_add_colon hd W u
        obtain ⟨Q₂, hQ₂_ne, hgen₂⟩ :=
          ih ((m + 1) + (d - 1)) (by omega) (m + 1) (d - 1) rfl (by omega) W'
        obtain ⟨v, _, hvQ⟩ := exists_eval_ne_zero_in_infinite_box (mul_ne_zero hQ₁_ne hQ₂_ne)
          (fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
        rw [map_mul, mul_ne_zero_iff] at hvQ
        have hbound₁ : hyperplaneRestrictCodim (hyperplaneSubstLinearFormCoords u j v) Wtilde ≤
            PaperLib.Nat.macaulayLowerGreen d c₁ := by
          rw [← hcodim_tilde]; exact (hgen₁ _ (by simpa [Q₁] using hvQ.1)).2
        obtain ⟨hv_ne, hbound₂⟩ := hgen₂ v hvQ.2
        have hc₁_le_green : c₁ ≤ PaperLib.Nat.macaulayLowerGreen d (c₁ + c₂) :=
          PaperLib.Nat.le_macaulayLowerGreen_add hd2 <| (hc₁_min v hv_ne).trans <|
            (hyperplaneRestrictCodim_le_double_hyperplane hd2 huj v W).trans
              (Nat.add_le_add hbound₁ hbound₂)
        rw [hsplit]
        exact exists_poly_hyperplaneRestrictCodim_le W hu (hc₁_eq.le.trans hc₁_le_green)

/-- **Green's Hyperplane Restriction Theorem** (Green 1989; Gasharov 1998; Bruns--Herzog 1998,
Theorem 4.3.2): over any infinite field `K` of arbitrary characteristic, for all `n : ℕ`, `1 ≤ d`,
and any subspace `W ⊆ K[X_0, ..., X_n]_d`, there exists a nonzero polynomial
`P : MvPolynomial (Fin (n + 1)) K` such that for every `a : Fin (n + 1) → K` with `eval a P ≠ 0`,
we have `a ≠ 0` and
`hyperplaneRestrictCodim a W ≤ PaperLib.Nat.macaulayLowerGreen d (finrank S_d - finrank W)`. -/
theorem green_hyperplane_restriction {K : Type*} [Field K] [Infinite K]
    (n d : ℕ) (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a P ≠ 0 →
        a ≠ 0 ∧ hyperplaneRestrictCodim a W ≤
          PaperLib.Nat.macaulayLowerGreen d
            (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) - Module.finrank K W) :=
  green_hyperplane_restriction_aux (n + d) n d rfl hd W

/-- **Existence of a hyperplane satisfying Green's bound**: over any infinite field `K` of
arbitrary characteristic, for all `n : ℕ`, `1 ≤ d`, and `W ⊆ K[X_0, ..., X_n]_d`, there exists a
nonzero `a : Fin (n + 1) → K` with
`hyperplaneRestrictCodim a W ≤ PaperLib.Nat.macaulayLowerGreen d (finrank S_d - finrank W)`. -/
theorem exists_hyperplaneRestrictCodim_le_macaulayLowerGreen {K : Type*} [Field K] [Infinite K]
    (n d : ℕ) (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)) :
    ∃ a : Fin (n + 1) → K, a ≠ 0 ∧
      hyperplaneRestrictCodim a W ≤
        PaperLib.Nat.macaulayLowerGreen d
          (Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) - Module.finrank K W) := by
  obtain ⟨P, hP, hgen⟩ := green_hyperplane_restriction n d hd W
  obtain ⟨a, _, hPa⟩ := exists_eval_ne_zero_in_infinite_box hP
    (fun _ ↦ Set.univ) (fun _ ↦ Set.infinite_univ)
  exact ⟨a, hgen a hPa⟩

private lemma exists_eval_ne_zero_hyperplaneRestrict_finrank_ge_strong {K : Type*} [Field K]
    [Infinite K] {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, eval a P ≠ 0 →
        a ≠ 0 ∧
          PaperLib.Nat.macaulayLowerDual n N + 1 ≤
            Module.finrank K (hyperplaneRestrictImage a W) := by
  obtain ⟨P, hP, hgreen⟩ := green_hyperplane_restriction n d hd W
  refine ⟨P, hP, fun a hPa ↦ ?_⟩
  obtain ⟨ha, hcodim⟩ := hgreen a hPa
  refine ⟨ha, ?_⟩
  have hambient_V : Module.finrank K (homogeneousSubmodule (Fin (n + 1)) K d) =
      (n + d).choose d := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    congr 1; omega
  have hW_le : Module.finrank K W ≤ (n + d).choose d := hambient_V ▸ Submodule.finrank_le W
  let B := (n + d).choose d - (N + 1)
  have hgreen_a := hcodim.trans
    (PaperLib.Nat.macaulayLowerGreen_mono d (by rw [hambient_V]; omega : _ ≤ B))
  have hbinom := PaperLib.Nat.macaulayLowerDual_add_macaulayLowerGreen hn hd (by omega : N + B = _)
  have hambient_H : Module.finrank K (hyperplaneAmbientHomogeneous K a d) =
      (n + d - 1).choose d := by
    rw [finrank_hyperplaneAmbientHomogeneous hn ha d]; congr 1; omega
  have hle_H : Module.finrank K (hyperplaneRestrictImage a W) ≤ (n + d - 1).choose d :=
    hambient_H ▸ Submodule.finrank_mono (hyperplaneRestrictImage_le_ambient a W)
  have hpos_H : 1 ≤ (n + d - 1).choose d := Nat.choose_pos (by omega)
  rw [hyperplaneRestrictCodim, hambient_H] at hgreen_a
  omega

/-- **Dual-lower hyperplane restriction bound (Zariski open locus)**: over any infinite field `K`
of arbitrary characteristic, if `1 ≤ n`, `1 ≤ d`, and `N + 1 ≤ Module.finrank K W`, then there
exists a nonzero polynomial `P` such that for every nonzero `a` with `eval a P ≠ 0`,
`PaperLib.Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W)`. -/
theorem exists_eval_ne_zero_hyperplaneRestrict_finrank_ge {K : Type*} [Field K] [Infinite K]
    {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W) :
    ∃ P : MvPolynomial (Fin (n + 1)) K, P ≠ 0 ∧
      ∀ a : Fin (n + 1) → K, a ≠ 0 → eval a P ≠ 0 →
        PaperLib.Nat.macaulayLowerDual n N + 1 ≤
          Module.finrank K (hyperplaneRestrictImage a W) := by
  obtain ⟨P, hP, hgen⟩ := exists_eval_ne_zero_hyperplaneRestrict_finrank_ge_strong hn hd hW
  exact ⟨P, hP, fun a _ hPa ↦ (hgen a hPa).2⟩

/-- Over any field `K` of arbitrary characteristic equipped with a perfect `T1Space` topology
(without assuming continuity of the field operations), the set of nonzero directions
`a : Fin (n + 1) → K` satisfying
`PaperLib.Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W)` is dense
whenever `1 ≤ n`, `1 ≤ d`, and `N + 1 ≤ Module.finrank K W`. -/
theorem dense_setOf_hyperplaneRestrict_finrank_ge {K : Type*} [Field K]
    [TopologicalSpace K] [T1Space K] [PerfectSpace K]
    {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W) :
    Dense {a : Fin (n + 1) → K |
      a ≠ 0 ∧
        PaperLib.Nat.macaulayLowerDual n N + 1 ≤
          Module.finrank K (hyperplaneRestrictImage a W)} := by
  have : Infinite K :=
    Set.infinite_univ_iff.mp (infinite_of_mem_nhds (0 : K) Filter.univ_mem)
  obtain ⟨P, hP, hgen⟩ := exists_eval_ne_zero_hyperplaneRestrict_finrank_ge_strong hn hd hW
  exact (dense_setOf_eval_ne_zero P hP).mono fun a hPa ↦ hgen a hPa

/-- In any nonempty open set `U ⊆ (Fin (n + 1) → K)` over any perfect `T1Space` field `K` of
arbitrary characteristic, there exists a nonzero `a ∈ U` with
`PaperLib.Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W)`. -/
theorem exists_dense_hyperplaneRestrict_finrank_ge {K : Type*} [Field K]
    [TopologicalSpace K] [T1Space K] [PerfectSpace K]
    {n d N : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    {W : Submodule K (homogeneousSubmodule (Fin (n + 1)) K d)}
    (hW : N + 1 ≤ Module.finrank K W)
    {U : Set (Fin (n + 1) → K)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ a ∈ U, a ≠ 0 ∧
      PaperLib.Nat.macaulayLowerDual n N + 1 ≤ Module.finrank K (hyperplaneRestrictImage a W) :=
  dense_iff_inter_open.mp (dense_setOf_hyperplaneRestrict_finrank_ge hn hd hW) U hU hUne

end GreenTheorem

/-! ### 5. Base Cases, Positive-Characteristic Tightness, and Sharpness -/

section BaseAndSharpness

/-- **Base case (`W = ⊤`)**: for every field `K`, finite index type `σ`, `d : ℕ`, and
`a : σ → K`, Green's hyperplane restriction bound holds unconditionally for the full degree-`d`
subspace `⊤`. -/
theorem hyperplaneRestrictCodim_top_le_macaulayLowerGreen {σ K : Type*} [Field K] [Fintype σ]
    (d : ℕ) (a : σ → K) :
    hyperplaneRestrictCodim a (⊤ : Submodule K (homogeneousSubmodule σ K d)) ≤
      PaperLib.Nat.macaulayLowerGreen d
        (Module.finrank K (homogeneousSubmodule σ K d) -
          Module.finrank K (⊤ : Submodule K (homogeneousSubmodule σ K d))) := by
  simp

/-- **Base case (`n = 1`, projective line $\mathbb{P}^1_K$)**: over every field `K` and
for every `1 ≤ d`, Green's hyperplane restriction bound holds unconditionally in two homogeneous
variables. -/
theorem green_hyperplane_restriction_fin_two {K : Type*} [Field K] (d : ℕ) (hd : 1 ≤ d)
    (W : Submodule K (homogeneousSubmodule (Fin 2) K d)) :
    ∃ P : MvPolynomial (Fin 2) K, P ≠ 0 ∧
      ∀ a : Fin 2 → K, a ≠ 0 → eval a P ≠ 0 →
        hyperplaneRestrictCodim a W ≤
          PaperLib.Nat.macaulayLowerGreen d
            (Module.finrank K (homogeneousSubmodule (Fin 2) K d) - Module.finrank K W) := by
  by_cases hW : W = ⊥
  · subst hW
    refine ⟨1, one_ne_zero, fun a ha _ ↦ ?_⟩
    have hambient_H : Module.finrank K (hyperplaneAmbientHomogeneous K a d) = 1 := by
      rw [finrank_hyperplaneAmbientHomogeneous le_rfl ha d]; simp
    have hgreen : PaperLib.Nat.macaulayLowerGreen d (d + 1) = 1 := by
      rw [show d + 1 = (d + 1).choose d by rw [Nat.choose_succ_self_right],
        PaperLib.Nat.macaulayLowerGreen_choose hd (by omega)]; simp
    rw [hyperplaneRestrictCodim, hyperplaneRestrictImage_bot, finrank_bot, hambient_H,
      TauCeti.finrank_homogeneousSubmodule_fin_two, finrank_bot, Nat.sub_zero, Nat.sub_zero, hgreen]
  · obtain ⟨f, hfW, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    let rot : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![X 1, -X 0]
    let rotInv : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K := aeval ![-X 1, X 0]
    have hrot_inv : rotInv.comp rot = AlgHom.id K (MvPolynomial (Fin 2) K) := by
      ext i; fin_cases i <;> simp [rot, rotInv]
    have hP0 : rot f.val ≠ 0 := fun h0 ↦ hf0 <| Subtype.ext <| by
      have := (AlgHom.congr_fun hrot_inv f.val).symm
      rw [AlgHom.comp_apply, h0, map_zero] at this; exact this
    refine ⟨rot f.val, hP0, fun a ha hPa ↦ ?_⟩
    have hambient_H : Module.finrank K (hyperplaneAmbientHomogeneous K a d) = 1 := by
      rw [finrank_hyperplaneAmbientHomogeneous le_rfl ha d]; simp
    have heval_P : eval a (rot f.val) = eval ![a 1, -a 0] f.val := by
      have hcomp : (eval a).comp rot.toRingHom =
          (eval ![a 1, -a 0] : MvPolynomial (Fin 2) K →+* K) :=
        ringHom_ext (fun _ ↦ by simp [rot]) (fun i ↦ by fin_cases i <;> simp [rot])
      exact RingHom.congr_fun hcomp f.val
    have hker_lin : Ideal.span {linearForm a} ≤ RingHom.ker (eval ![a 1, -a 0]) := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, eval_linearForm, Fin.sum_univ_two]
      simp [mul_comm, add_neg_cancel]
    have hne_bot : hyperplaneRestrictImage a W ≠ ⊥ := fun hbot ↦ by
      have hmem : hyperplaneRestrictQuot a f.val = 0 :=
        (Submodule.mem_bot K).mp <| hbot ▸ (mem_hyperplaneRestrictImage_iff a W _).mpr ⟨f, hfW, rfl⟩
      rw [hyperplaneRestrictQuot_apply, Ideal.Quotient.eq_zero_iff_mem] at hmem
      exact hPa (heval_P.trans (hker_lin hmem))
    have hpos : 1 ≤ Module.finrank K (hyperplaneRestrictImage a W) :=
      Submodule.one_le_finrank_iff.mpr hne_bot
    rw [hyperplaneRestrictCodim, hambient_H,
      show 1 - Module.finrank K (hyperplaneRestrictImage a W) = 0 by omega]
    exact Nat.zero_le _

private lemma linearIndependent_X_sq {K : Type*} [Field K] (m : ℕ) :
    LinearIndependent K (fun i : Fin m ↦
      (⟨X i ^ 2, isHomogeneous_X_pow i 2⟩ : homogeneousSubmodule (Fin m) K 2)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc k
  have hval : (∑ i : Fin m, c i • (X i ^ 2 : MvPolynomial (Fin m) K)) = 0 := by
    simpa [map_sum, map_smul] using congrArg (homogeneousSubmodule (Fin m) K 2).subtype hc
  have hcoeff := congrArg (fun p : MvPolynomial (Fin m) K ↦ p.coeff (Finsupp.single k 2)) hval
  simp only [coeff_sum, smul_eq_C_mul, coeff_C_mul] at hcoeff
  have hX2 : ∀ i : Fin m, (X i ^ 2 : MvPolynomial (Fin m) K).coeff (Finsupp.single k 2) =
      if i = k then 1 else 0 := fun i ↦ by
    rw [show (X i ^ 2 : MvPolynomial (Fin m) K) = monomial (Finsupp.single i 2) 1 by
      simp [monomial_eq, Finsupp.prod_single_index], coeff_monomial]
    by_cases hik : i = k
    · subst hik; simp
    · simp [hik, show Finsupp.single k 2 ≠ Finsupp.single i 2 from fun h ↦ by
        have := congrArg (fun d : Fin m →₀ ℕ ↦ d i) h; simp [Finsupp.single_eq_of_ne hik] at this]
  simp_rw [hX2] at hcoeff; simpa using hcoeff

/-- **Characteristic-2 non-vacuity and tightness**: over any field `K` of characteristic `2`, the
subspace `W = span_K {X_0^2, X_1^2, X_2^2} ⊆ K[X_0, X_1, X_2]_2` has dimension `3`, codimension
`3` (`3_{<2>} = 1`), and for every nonzero `a : Fin 3 → K`, `hyperplaneRestrictImage a W` has
dimension `2` and attains exact equality `hyperplaneRestrictCodim a W = 1 = 3_{<2>}`. -/
theorem charTwo_squares_hyperplaneRestrictCodim_eq (K : Type*) [Field K] [CharP K 2] :
    let W : Submodule K (homogeneousSubmodule (Fin 3) K 2) :=
      Submodule.span K (Set.range fun i : Fin 3 ↦
        (⟨X i ^ 2, isHomogeneous_X_pow i 2⟩ : homogeneousSubmodule (Fin 3) K 2))
    Module.finrank K W = 3 ∧
      Module.finrank K (homogeneousSubmodule (Fin 3) K 2) - Module.finrank K W = 3 ∧
      PaperLib.Nat.macaulayLowerGreen 2 3 = 1 ∧
      ∀ a : Fin 3 → K, a ≠ 0 →
        Module.finrank K (hyperplaneRestrictImage a W) = 2 ∧
        hyperplaneRestrictCodim a W = 1 ∧
        hyperplaneRestrictCodim a W =
          PaperLib.Nat.macaulayLowerGreen 2
            (Module.finrank K (homogeneousSubmodule (Fin 3) K 2) - Module.finrank K W) := by
  intro W
  have hW_finrank : Module.finrank K W = 3 := by
    rw [finrank_span_eq_card (linearIndependent_X_sq (K := K) 3), Fintype.card_fin]
  have hV_finrank : Module.finrank K (homogeneousSubmodule (Fin 3) K 2) = 6 := by
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin, Nat.multichoose_eq]
    decide
  have hlg : PaperLib.Nat.macaulayLowerGreen 2 3 = 1 :=
    (PaperLib.Nat.macaulayLowerGreen_choose (d := 2) (m := 3) (by omega) (by omega)).trans rfl
  refine ⟨hW_finrank, by omega, hlg, fun a ha ↦ ?_⟩
  obtain ⟨j, haj⟩ := Function.ne_iff.mp ha
  let W₂ : Submodule K (homogeneousSubmodule (Fin 2) K 2) :=
    Submodule.span K (Set.range fun k : Fin 2 ↦
      (⟨X k ^ 2, isHomogeneous_X_pow k 2⟩ : homogeneousSubmodule (Fin 2) K 2))
  have hmap_eq : W.map (hyperplaneSubstHomogeneous a j 2) = W₂ := by
    rw [Submodule.map_span]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      refine Fin.succAboveCases j ?_ (fun k ↦ Submodule.subset_span ⟨k, Subtype.ext (by simp)⟩) i
      have hsq : hyperplaneSubst a j (X j ^ 2) =
          C (((a j)⁻¹ * a (j.succAbove 0)) ^ 2) * X 0 ^ 2 +
          C (((a j)⁻¹ * a (j.succAbove 1)) ^ 2) * X 1 ^ 2 := by
        rw [map_pow, hyperplaneSubst_X_self, Fin.sum_univ_two, neg_mul, neg_sq, mul_pow,
          add_pow_two]
        have h2 : (2 : MvPolynomial (Fin 2) K) = 0 := by
          simpa [CharTwo.two_eq_zero (R := K)] using
            (map_ofNat (C : K →+* MvPolynomial (Fin 2) K) 2).symm
        rw [mul_assoc (2 : MvPolynomial (Fin 2) K), h2, zero_mul, add_zero, mul_add, mul_pow,
          mul_pow, ← mul_assoc, ← mul_assoc, ← map_pow, ← map_pow, ← map_pow, ← map_mul,
          ← map_mul, ← mul_pow, ← mul_pow]
      rw [show hyperplaneSubstHomogeneous a j 2 ⟨X j ^ 2, isHomogeneous_X_pow j 2⟩ =
          (((a j)⁻¹ * a (j.succAbove 0)) ^ 2) •
            (⟨X 0 ^ 2, isHomogeneous_X_pow 0 2⟩ : homogeneousSubmodule (Fin 2) K 2) +
          (((a j)⁻¹ * a (j.succAbove 1)) ^ 2) •
            (⟨X 1 ^ 2, isHomogeneous_X_pow 1 2⟩ : homogeneousSubmodule (Fin 2) K 2) from
        Subtype.ext (by simpa [smul_eq_C_mul] using hsq)]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    · rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨⟨X (j.succAbove k) ^ 2, isHomogeneous_X_pow _ 2⟩,
        ⟨j.succAbove k, rfl⟩, Subtype.ext (by simp)⟩
  have himg_finrank : Module.finrank K (hyperplaneRestrictImage a W) = 2 := by
    rw [finrank_hyperplaneRestrictImage_eq_finrank_map a haj W, hmap_eq,
      finrank_span_eq_card (linearIndependent_X_sq (K := K) 2), Fintype.card_fin]
  have hH_finrank : Module.finrank K (hyperplaneAmbientHomogeneous K a 2) = 3 := by
    rw [finrank_hyperplaneAmbientHomogeneous (by decide : 1 ≤ 2) ha 2]; decide
  have hcodim : hyperplaneRestrictCodim a W = 1 := by
    rw [hyperplaneRestrictCodim, hH_finrank, himg_finrank]
  exact ⟨himg_finrank, hcodim, by rw [hcodim, hV_finrank, hW_finrank, hlg]⟩

/-- **Sharpness counterexample (genericity hypothesis `eval a P ≠ 0`)**: dropping the genericity
condition allows Green's hyperplane restriction bound to fail over every field `K`. Explicitly,
in `Fin 3` and degree `1`, `W = span {X 0}` has codimension `2` (`2_{<1>} = 1`), yet restricting
to `a = ![1, 0, 0]` (`linearForm a = X 0`) yields hyperplane codimension `2 > 1`. -/
theorem exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_of_eval_eq_zero
    (K : Type*) [Field K] :
    ∃ (W : Submodule K (homogeneousSubmodule (Fin 3) K 1)) (a : Fin 3 → K),
      a ≠ 0 ∧
        PaperLib.Nat.macaulayLowerGreen 1
            (Module.finrank K (homogeneousSubmodule (Fin 3) K 1) - Module.finrank K W) <
          hyperplaneRestrictCodim a W := by
  let W : Submodule K (homogeneousSubmodule (Fin 3) K 1) := K ∙ ⟨X 0, isHomogeneous_X K 0⟩
  let a : Fin 3 → K := ![1, 0, 0]
  have ha : a ≠ 0 := fun h ↦ by have h0 : a (0 : Fin 3) = 0 := congrFun h 0; simp [a] at h0
  have hW_finrank : Module.finrank K W = 1 :=
    finrank_span_singleton fun h ↦ X_ne_zero (0 : Fin 3) (congrArg Subtype.val h)
  have hV_finrank : Module.finrank K (homogeneousSubmodule (Fin 3) K 1) = 3 := by
    simp [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Nat.multichoose_eq]
  have hlin : linearForm a = X 0 := by rw [linearForm_def, Fin.sum_univ_three]; simp [a]
  have himg_bot : hyperplaneRestrictImage a W = ⊥ := (Submodule.eq_bot_iff _).mpr fun q hq ↦ by
    obtain ⟨p, hpW, rfl⟩ := (mem_hyperplaneRestrictImage_iff a W q).mp hq
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpW
    change hyperplaneRestrictQuot a (c • X 0) = 0
    rw [map_smul, ← hlin, hyperplaneRestrictQuot_linearForm, smul_zero]
  have hH_finrank : Module.finrank K (hyperplaneAmbientHomogeneous K a 1) = 2 := by
    rw [finrank_hyperplaneAmbientHomogeneous (by decide : 1 ≤ 2) ha 1]; decide
  refine ⟨W, a, ha, ?_⟩
  rw [hyperplaneRestrictCodim, himg_bot, finrank_bot, hH_finrank, hV_finrank, hW_finrank,
    PaperLib.Nat.macaulayLowerGreen_one]; omega

/-- **Sharpness counterexample (positive-degree hypothesis `1 ≤ d`)**: at `d = 0`, Green's bound
fails over every field `K` even for general hyperplanes because
`PaperLib.Nat.macaulayLowerGreen 0 _ = 0` whereas `W = ⊥` in `Fin 2` has hyperplane codimension `1`
on every `a ≠ 0`. -/
theorem exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_degree_zero
    (K : Type*) [Field K] :
    ∃ (W : Submodule K (homogeneousSubmodule (Fin 2) K 0)) (a : Fin 2 → K),
      a ≠ 0 ∧
        PaperLib.Nat.macaulayLowerGreen 0
            (Module.finrank K (homogeneousSubmodule (Fin 2) K 0) - Module.finrank K W) <
          hyperplaneRestrictCodim a W := by
  let a : Fin 2 → K := ![1, 0]
  have ha : a ≠ 0 := fun h ↦ by have h0 : a (0 : Fin 2) = 0 := congrFun h 0; simp [a] at h0
  have hH_finrank : Module.finrank K (hyperplaneAmbientHomogeneous K a 0) = 1 := by
    rw [finrank_hyperplaneAmbientHomogeneous (by decide : 1 ≤ 1) ha 0]; decide
  refine ⟨⊥, a, ha, ?_⟩
  rw [hyperplaneRestrictCodim, hyperplaneRestrictImage_bot, hH_finrank,
    PaperLib.Nat.macaulayLowerGreen_zero_left, finrank_bot]; decide

/-- **Sharpness counterexample (infinite-field hypothesis)**: over `ZMod 2`, in `Fin 2` and degree
`3`, the 1-dimensional subspace `W = span {X_0 * X_1 * (X_0 + X_1)}` has codimension `3`
(`3_{<3>} = 0`), yet every nonzero `a : Fin 2 → ZMod 2` has `hyperplaneRestrictCodim a W = 1 > 0`.
Consequently no nonzero `a` satisfies Green's bound and every polynomial `P` whose nonvanishing
implies Green's bound vanishes identically on `Fin 2 → ZMod 2`. -/
theorem exists_hyperplaneRestrictCodim_gt_macaulayLowerGreen_finiteField :
    ∃ W : Submodule (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3),
      Module.finrank (ZMod 2) W = 1 ∧
      Module.finrank (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3) -
          Module.finrank (ZMod 2) W = 3 ∧
      PaperLib.Nat.macaulayLowerGreen 3 3 = 0 ∧
      (∀ a : Fin 2 → ZMod 2, a ≠ 0 →
        PaperLib.Nat.macaulayLowerGreen 3
            (Module.finrank (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3) -
              Module.finrank (ZMod 2) W) <
          hyperplaneRestrictCodim a W) ∧
      (∀ P : MvPolynomial (Fin 2) (ZMod 2),
        (∀ a : Fin 2 → ZMod 2, eval a P ≠ 0 →
          a ≠ 0 ∧ hyperplaneRestrictCodim a W ≤
            PaperLib.Nat.macaulayLowerGreen 3
              (Module.finrank (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3) -
                Module.finrank (ZMod 2) W)) →
        ∀ a : Fin 2 → ZMod 2, eval a P = 0) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let fpoly : MvPolynomial (Fin 2) (ZMod 2) := X 0 * X 1 * (X 0 + X 1)
  let f : homogeneousSubmodule (Fin 2) (ZMod 2) 3 :=
    ⟨fpoly, ((isHomogeneous_X (ZMod 2) 0).mul (isHomogeneous_X (ZMod 2) 1)).mul
      ((isHomogeneous_X (ZMod 2) 0).add (isHomogeneous_X (ZMod 2) 1))⟩
  have hf_ne : f ≠ 0 := fun h0 ↦ by
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) (ZMod 2) ↦
      p.coeff (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1)) (congrArg Subtype.val h0)
    have h1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
        Finsupp.single 0 2 + Finsupp.single 1 1 := by rw [add_right_comm, ← Finsupp.single_add]
    have h2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
        Finsupp.single 0 1 + Finsupp.single 1 2 := by rw [add_assoc, ← Finsupp.single_add]
    have hne : (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠
        Finsupp.single 0 1 + Finsupp.single 1 2 := fun h ↦ by
      have h0' := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h; simp at h0'
    change fpoly.coeff _ = (0 : MvPolynomial (Fin 2) (ZMod 2)).coeff _ at hcoeff
    simp [fpoly, mul_add, X, monomial_mul_monomial, h1, h2, coeff_monomial, hne] at hcoeff
  let W : Submodule (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3) := (ZMod 2) ∙ f
  have hW_finrank : Module.finrank (ZMod 2) W = 1 := finrank_span_singleton hf_ne
  have hV_finrank : Module.finrank (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3) = 4 :=
    TauCeti.finrank_homogeneousSubmodule_fin_two (ZMod 2) 3
  have hlg : PaperLib.Nat.macaulayLowerGreen 3 3 = 0 :=
    PaperLib.Nat.macaulayLowerGreen_eq_zero_of_le le_rfl
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 :=
    fun x ↦ by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hall : ∀ a : Fin 2 → ZMod 2, a ≠ 0 →
      PaperLib.Nat.macaulayLowerGreen 3
          (Module.finrank (ZMod 2) (homogeneousSubmodule (Fin 2) (ZMod 2) 3) -
            Module.finrank (ZMod 2) W) <
        hyperplaneRestrictCodim a W := by
    intro a ha
    have hf_mem : fpoly ∈ Ideal.span {linearForm a} := by
      rw [linearForm_def, Fin.sum_univ_two, Ideal.mem_span_singleton]
      rcases h01 (a 0) with h0 | h0 <;> rcases h01 (a 1) with h1 | h1
      · exfalso; apply ha; ext i; fin_cases i <;> simp [h0, h1]
      · refine ⟨X 0 * (X 0 + X 1), ?_⟩
        simp only [fpoly, h0, h1, map_zero, zero_mul, zero_add, map_one, one_mul]
        rw [mul_comm (X 0) (X 1), mul_assoc]
      · refine ⟨X 1 * (X 0 + X 1), ?_⟩
        simp only [fpoly, h0, h1, map_zero, zero_mul, add_zero, map_one, one_mul, mul_assoc]
      · exact ⟨X 0 * X 1, by simp only [fpoly, h0, h1, map_one, one_mul]; exact mul_comm _ _⟩
    have himg_bot : hyperplaneRestrictImage a W = ⊥ := (Submodule.eq_bot_iff _).mpr fun q hq ↦ by
      obtain ⟨p, hpW, rfl⟩ := (mem_hyperplaneRestrictImage_iff a W q).mp hq
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hpW
      change hyperplaneRestrictQuot a (c • fpoly) = 0
      rw [map_smul, hyperplaneRestrictQuot_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf_mem,
        smul_zero]
    have hH_finrank : Module.finrank (ZMod 2) (hyperplaneAmbientHomogeneous (ZMod 2) a 3) = 1 := by
      rw [finrank_hyperplaneAmbientHomogeneous le_rfl ha 3]; simp
    rw [hyperplaneRestrictCodim, himg_bot, finrank_bot, hH_finrank, hV_finrank, hW_finrank,
      show 4 - 1 = 3 from rfl, hlg]
    exact Nat.zero_lt_one
  refine ⟨W, hW_finrank, by omega, hlg, hall, fun P hP a ↦ ?_⟩
  by_contra hPa; obtain ⟨ha, hle⟩ := hP a hPa; exact (hall a ha).not_ge hle

end BaseAndSharpness

end PaperLib.MvPolynomial

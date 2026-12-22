/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Banach Spaces with the Daugavet Property and the Finite-Rank Daugavet Theorem

This module develops the general operator-theoretic and geometric foundations of the Daugavet
property for normed spaces, culminating in the Kadets–Shvidkoy–Sirotkin–Werner geometric slice
characterization and finite-rank Daugavet theorem under standard Lean axioms.

A normed $\mathbb{K}$-vector space $X$ has the *Daugavet property*
(`PaperLib.Daugavet.HasDaugavetProperty`) if every bounded operator of rank at most one
$T = f \otimes y$ (`f.smulRight y : x ↦ f x • y` for $f \in X^*$ and $y \in X$) satisfies the
Daugavet norm identity $\|\mathrm{Id}_X + T\| = 1 + \|T\|$.

We establish:
- Basic algebraic and isometric properties: automatic nontriviality (`‖Id_X‖ = 1`), sign symmetry
  $\|\mathrm{Id}_X - f \otimes y\| = 1 + \|f \otimes y\|$, invariance under linear isometric
  equivalences (`PaperLib.Daugavet.LinearIsometryEquiv.hasDaugavetProperty_iff`), and equivalence
  over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with the rank-one Daugavet equation
  (`PaperLib.Daugavet.hasDaugavetProperty_iff_rank_one`).
- The Kadets–Shvidkoy–Sirotkin–Werner geometric unit-sphere characterization
  (`PaperLib.Daugavet.HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt` and
  `PaperLib.Daugavet.hasDaugavetProperty_iff_forall_sphere`): $X$ has the Daugavet property if
  and only if $X$ is nontrivial and for every $y \in S_X$, $f \in S_{X^*}$, and $\varepsilon > 0$,
  there exists $x \in S_X$ with $\mathrm{Re}\,f(x) > 1 - \varepsilon$ and
  $\|x + y\| > 2 - \varepsilon$.
- The Kadets–Shvidkoy–Sirotkin–Werner finite-rank Daugavet theorem
  (`PaperLib.Daugavet.HasDaugavetProperty.norm_id_add_of_finiteDimensional_range` and
  `PaperLib.Daugavet.HasDaugavetProperty.norm_id_sub_of_finiteDimensional_range`): if $X$ has the
  Daugavet property over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, then every bounded finite-rank
  operator $T \in \mathcal{L}_{\mathbb{K}}(X, X)$ satisfies $\|\mathrm{Id}_X \pm T\| = 1 + \|T\|$.
  The proof factors $T$ through the finite-dimensional dual $V = W^*$ of the span $W \le X^*$ of
  the coordinate functionals of $T$ and strongly exposes an approximate norm-attaining point of the
  compact unit ball $B_V$ via farthest-point maximization of an auxiliary Euclidean norm.
- Infinite-dimensionality of spaces with the Daugavet property
  (`PaperLib.Daugavet.HasDaugavetProperty.not_finiteDimensional`), deduced from
  $0 = \|\mathrm{Id}_X - \mathrm{Id}_X\| \ne 1 + \|\mathrm{Id}_X\|$, together with concrete
  negative benchmarks on $\mathbb{K}$ and $\mathbb{R}^n$.

## Main definitions

- `PaperLib.Daugavet.HasDaugavetProperty`: typeclass asserting
  `‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖ = 1 + ‖f.smulRight y‖` for all `f : StrongDual 𝕜 X`
  and `y : X`.

## Main results

- `PaperLib.Daugavet.hasDaugavetProperty_def`, `PaperLib.Daugavet.HasDaugavetProperty.norm_id`,
  `PaperLib.Daugavet.norm_eq_zero_of_norm_id_ne_one`,
  `PaperLib.Daugavet.HasDaugavetProperty.nontrivial`,
  `PaperLib.Daugavet.not_hasDaugavetProperty_of_subsingleton`,
  `PaperLib.Daugavet.HasDaugavetProperty.norm_id_sub_smulRight`,
  `PaperLib.Daugavet.LinearIsometryEquiv.norm_id_eq`,
  `PaperLib.Daugavet.LinearIsometryEquiv.hasDaugavetProperty_iff`.
- `PaperLib.Daugavet.hasDaugavetProperty_iff_rank_one`: rank-one operator characterization over
  `RCLike 𝕜`.
- `PaperLib.Daugavet.HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt`,
  `PaperLib.Daugavet.hasDaugavetProperty_iff_norm_id_and_forall_sphere`,
  `PaperLib.Daugavet.hasDaugavetProperty_iff_norm_id_and_forall_slice`,
  `PaperLib.Daugavet.hasDaugavetProperty_iff_forall_sphere`,
  `PaperLib.Daugavet.hasDaugavetProperty_iff_forall_slice`: Kadets–Shvidkoy–Sirotkin–Werner
  unit-sphere and unit-ball slice lemmas and characterizations.
- `PaperLib.Daugavet.HasDaugavetProperty.norm_id_add_of_finiteDimensional_range`,
  `PaperLib.Daugavet.HasDaugavetProperty.norm_id_sub_of_finiteDimensional_range`: finite-rank
  Daugavet theorem over `RCLike 𝕜`.
- `PaperLib.Daugavet.HasDaugavetProperty.not_finiteDimensional`,
  `PaperLib.Daugavet.not_hasDaugavetProperty_self`,
  `PaperLib.Daugavet.not_hasDaugavetProperty_euclideanSpace`: infinite-dimensionality obstruction
  and finite-dimensional negative witnesses.

## References

- V. M. Kadets, R. V. Shvidkoy, G. G. Sirotkin, and D. Werner, *Banach spaces with the Daugavet
  property*, Trans. Amer. Math. Soc. 352 (2000), 855–873.
  DOI: `10.1090/S0002-9947-99-02377-6`.
- D. Werner, *Recent progress on the Daugavet property*, Irish Math. Soc. Bull. 46 (2001), 77–97.
  DOI: `10.33232/BIMS.0046.77.97`.
* Tomasz Kania, Grzegorz Lewicki, *Finite-codimensional subspaces of Daugavet spaces: projection
  constants and minimal projections*, arXiv:2604.10771 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Daugavet

/-- A (semi)normed `𝕜`-space `X` has the **Daugavet property** if every continuous operator of rank
at most one `f.smulRight y` (`x ↦ f x • y`) satisfies the Daugavet norm equation
`‖Id + f.smulRight y‖ = 1 + ‖f.smulRight y‖`. -/
class HasDaugavetProperty (𝕜 X : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] : Prop where
  /-- Every rank-at-most-one operator `f.smulRight y` (`x ↦ f x • y`) satisfies the Daugavet
  norm identity `‖Id + T‖ = 1 + ‖T‖`. -/
  norm_id_add_smulRight :
    ∀ (f : StrongDual 𝕜 X) (y : X),
      ‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖ = 1 + ‖f.smulRight y‖

section Seminormed

variable {𝕜 X : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Unfolding characterization of `PaperLib.Daugavet.HasDaugavetProperty`. -/
theorem hasDaugavetProperty_def :
    HasDaugavetProperty 𝕜 X ↔
      ∀ (f : StrongDual 𝕜 X) (y : X),
        ‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖ = 1 + ‖f.smulRight y‖ :=
  ⟨fun h ↦ h.norm_id_add_smulRight, fun h ↦ ⟨h⟩⟩

/-- In any space with the Daugavet property, the identity operator has operator norm `1`. -/
theorem HasDaugavetProperty.norm_id [HasDaugavetProperty 𝕜 X] :
    ‖ContinuousLinearMap.id 𝕜 X‖ = 1 := by
  have h := HasDaugavetProperty.norm_id_add_smulRight (0 : StrongDual 𝕜 X) (0 : X)
  have hzero : (0 : StrongDual 𝕜 X).smulRight (0 : X) = 0 := by ext; simp
  simpa [hzero] using h

/-- Every space with the Daugavet property is nontrivial. -/
theorem HasDaugavetProperty.nontrivial [HasDaugavetProperty 𝕜 X] : Nontrivial X := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have hid : ContinuousLinearMap.id 𝕜 X = 0 := by
    ext x
    exact Subsingleton.elim _ _
  have hnorm := HasDaugavetProperty.norm_id (𝕜 := 𝕜) (X := X)
  rw [hid, norm_zero] at hnorm
  norm_num at hnorm

/-- No subsingleton space has the Daugavet property. -/
theorem not_hasDaugavetProperty_of_subsingleton [Subsingleton X] :
    ¬ HasDaugavetProperty 𝕜 X := fun h ↦ by
  have hnt : Nontrivial X := @HasDaugavetProperty.nontrivial 𝕜 X _ _ _ h
  exact false_of_nontrivial_of_subsingleton X

/-- Sign symmetry of the Daugavet identity for rank-at-most-one perturbations:
`‖Id - f.smulRight y‖ = 1 + ‖f.smulRight y‖`. -/
theorem HasDaugavetProperty.norm_id_sub_smulRight [HasDaugavetProperty 𝕜 X]
    (f : StrongDual 𝕜 X) (y : X) :
    ‖ContinuousLinearMap.id 𝕜 X - f.smulRight y‖ = 1 + ‖f.smulRight y‖ := by
  have hneg : f.smulRight (-y) = -f.smulRight y := by
    ext x
    simp
  calc
    ‖ContinuousLinearMap.id 𝕜 X - f.smulRight y‖
        = ‖ContinuousLinearMap.id 𝕜 X + f.smulRight (-y)‖ := by rw [hneg, sub_eq_add_neg]
    _ = 1 + ‖f.smulRight (-y)‖ := HasDaugavetProperty.norm_id_add_smulRight f (-y)
    _ = 1 + ‖f.smulRight y‖ := by rw [hneg, norm_neg]

/-- In any seminormed `𝕜`-space, if `‖Id_X‖ ≠ 1`, then every vector has norm `0`. -/
theorem norm_eq_zero_of_norm_id_ne_one (h : ‖ContinuousLinearMap.id 𝕜 X‖ ≠ 1) (x : X) :
    ‖x‖ = 0 := by
  by_contra hx0
  have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
  have hle1 : ‖ContinuousLinearMap.id 𝕜 X‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hge1 : 1 ≤ ‖ContinuousLinearMap.id 𝕜 X‖ := by
    have h1 := (ContinuousLinearMap.id 𝕜 X).le_opNorm x
    rw [ContinuousLinearMap.id_apply] at h1
    exact le_of_mul_le_mul_right (by simpa using h1) hx_pos
  exact h (le_antisymm hle1 hge1)

end Seminormed

namespace LinearIsometryEquiv

private theorem hasDaugavetProperty_of_equiv {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) (hX : Daugavet.HasDaugavetProperty 𝕜 X) :
    Daugavet.HasDaugavetProperty 𝕜 Y := by
  refine ⟨fun g y ↦ ?_⟩
  let f : StrongDual 𝕜 X := g.comp (e.toContinuousLinearEquiv : X →L[𝕜] Y)
  let x₀ : X := e.symm y
  have hconj : ∀ (S : X →L[𝕜] X) (T : Y →L[𝕜] Y),
      (∀ b : Y, T b = e (S (e.symm b))) → ‖T‖ = ‖S‖ := by
    intro S T hST
    apply le_antisymm
    · refine T.opNorm_le_bound (norm_nonneg S) fun b ↦ ?_
      rw [hST b, e.norm_map]
      exact (S.le_opNorm (e.symm b)).trans_eq (by rw [e.symm.norm_map])
    · refine S.opNorm_le_bound (norm_nonneg T) fun a ↦ ?_
      have hSa : e (S a) = T (e a) := by simp [hST (e a)]
      rw [← e.norm_map (S a), hSa]
      exact (T.le_opNorm (e a)).trans_eq (by rw [e.norm_map])
  have hT : ‖g.smulRight y‖ = ‖f.smulRight x₀‖ :=
    hconj (f.smulRight x₀) (g.smulRight y) fun b ↦ by simp [f, x₀]
  have hIdT :
      ‖ContinuousLinearMap.id 𝕜 Y + g.smulRight y‖ =
        ‖ContinuousLinearMap.id 𝕜 X + f.smulRight x₀‖ :=
    hconj (ContinuousLinearMap.id 𝕜 X + f.smulRight x₀)
      (ContinuousLinearMap.id 𝕜 Y + g.smulRight y) fun b ↦ by simp [f, x₀]
  rw [hIdT, hT]
  exact hX.norm_id_add_smulRight f x₀

/-- Linear isometric equivalences preserve the operator norm of the identity map. -/
theorem norm_id_eq {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) :
    ‖ContinuousLinearMap.id 𝕜 X‖ = ‖ContinuousLinearMap.id 𝕜 Y‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousLinearMap.id 𝕜 X).opNorm_le_bound (norm_nonneg _) fun x ↦ ?_
    simpa [e.norm_map] using (ContinuousLinearMap.id 𝕜 Y).le_opNorm (e x)
  · refine (ContinuousLinearMap.id 𝕜 Y).opNorm_le_bound (norm_nonneg _) fun y ↦ ?_
    simpa [e.symm.norm_map] using (ContinuousLinearMap.id 𝕜 X).le_opNorm (e.symm y)

/-- Linear isometric equivalences preserve the Daugavet property. -/
theorem hasDaugavetProperty_iff {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (e : X ≃ₗᵢ[𝕜] Y) :
    Daugavet.HasDaugavetProperty 𝕜 X ↔ Daugavet.HasDaugavetProperty 𝕜 Y :=
  ⟨hasDaugavetProperty_of_equiv e, hasDaugavetProperty_of_equiv e.symm⟩

end LinearIsometryEquiv

section RCLikeSeminormed

variable {𝕜 X : Type*} [RCLike 𝕜] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- If `S : X →L[𝕜] Y` satisfies `0 ≤ c < ‖S‖`, then some unit vector `u` satisfies `c < ‖S u‖`. -/
private lemma exists_norm_eq_one_lt_norm_apply {Y : Type*} [SeminormedAddCommGroup Y]
    [NormedSpace 𝕜 Y] (S : X →L[𝕜] Y) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < ‖S‖) :
    ∃ u : X, ‖u‖ = 1 ∧ c < ‖S u‖ := by
  by_contra h
  push Not at h
  have hbound : ‖S‖ ≤ c := by
    refine S.opNorm_le_bound hc0 fun x ↦ ?_
    rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hxnorm
    · have hSx : ‖S x‖ ≤ 0 := by simpa [← hx0] using S.le_opNorm x
      linarith [mul_nonneg hc0 (norm_nonneg x)]
    · have hx_cast : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hxnorm.ne'
      let u : X := ((‖x‖ : 𝕜)⁻¹) • x
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hxnorm,
          inv_mul_cancel₀ hxnorm.ne']
      have hSu : ‖S u‖ ≤ c := h u hu
      have hx_eq : x = (‖x‖ : 𝕜) • u := by
        simp [u, smul_smul, mul_inv_cancel₀ hx_cast]
      calc
        ‖S x‖ = ‖x‖ * ‖S u‖ := by
          conv_lhs => rw [hx_eq]
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hxnorm]
        _ ≤ c * ‖x‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hSu hxnorm.le
  exact not_le_of_gt hc hbound

/-- Convexity lower bound along rays: if `‖x‖ ≤ 1`, `‖y‖ ≤ 1`, `0 ≤ c`, and `2 - δ ≤ ‖x + y‖`,
then `1 + c - max 1 c * δ ≤ ‖x + (c : 𝕜) • y‖`. -/
private lemma norm_add_smul_ge_of_norm_add_ge {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {c δ : ℝ} (hc : 0 ≤ c) (hxy : 2 - δ ≤ ‖x + y‖) :
    1 + c - max 1 c * δ ≤ ‖x + (c : 𝕜) • y‖ := by
  rcases le_total c 1 with hc1 | hc1
  · have hmax : max 1 c = 1 := max_eq_left hc1
    have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
    have hsplit : x + y = (x + (c : 𝕜) • y) + ((1 - c : ℝ) : 𝕜) • y := by
      rw [add_assoc, ← add_smul]
      have hcoef : (c : 𝕜) + ((1 - c : ℝ) : 𝕜) = 1 := by
        push_cast
        ring
      rw [hcoef, one_smul]
    have htri : ‖x + y‖ ≤ ‖x + (c : 𝕜) • y‖ + (1 - c) := by
      calc
        ‖x + y‖ ≤ ‖x + (c : 𝕜) • y‖ + ‖((1 - c : ℝ) : 𝕜) • y‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
        _ = ‖x + (c : 𝕜) • y‖ + (1 - c) * ‖y‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg h1c]
        _ ≤ ‖x + (c : 𝕜) • y‖ + (1 - c) := by
          nlinarith
    rw [hmax]
    linarith
  · have hmax : max 1 c = c := max_eq_right hc1
    have hc1' : 0 ≤ c - 1 := sub_nonneg.mpr hc1
    have hsplit : (c : 𝕜) • (x + y) = ((c - 1 : ℝ) : 𝕜) • x + (x + (c : 𝕜) • y) := by
      have hx1 : ((c - 1 : ℝ) : 𝕜) • x + x = (c : 𝕜) • x := by
        calc
          ((c - 1 : ℝ) : 𝕜) • x + x = ((c - 1 : ℝ) : 𝕜) • x + (1 : 𝕜) • x := by rw [one_smul]
          _ = (((c - 1 : ℝ) : 𝕜) + 1) • x := (add_smul _ _ x).symm
          _ = (c : 𝕜) • x := by congr 1; push_cast; ring
      rw [smul_add, ← add_assoc, hx1]
    have htri : c * ‖x + y‖ ≤ (c - 1) + ‖x + (c : 𝕜) • y‖ := by
      calc
        c * ‖x + y‖ = ‖(c : 𝕜) • (x + y)‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
        _ ≤ ‖((c - 1 : ℝ) : 𝕜) • x‖ + ‖x + (c : 𝕜) • y‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
        _ = (c - 1) * ‖x‖ + ‖x + (c : 𝕜) • y‖ := by
          rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc1']
        _ ≤ (c - 1) + ‖x + (c : 𝕜) • y‖ := by
          nlinarith
    have hcmul : c * (2 - δ) ≤ c * ‖x + y‖ := mul_le_mul_of_nonneg_left hxy hc
    rw [hmax]
    linarith

/-- Polarized norm-squared identity `‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * Re(star b * a) + ‖b‖ ^ 2`
over `RCLike 𝕜`. -/
private lemma norm_add_sq_rclike (a b : 𝕜) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re (star b * a) + ‖b‖ ^ 2 := by
  have hsa : (RCLike.re a) ^ 2 + (RCLike.im a) ^ 2 = ‖a‖ ^ 2 := by
    simpa [sq] using (RCLike.norm_sq_eq_def (z := a)).symm
  have hsb : (RCLike.re b) ^ 2 + (RCLike.im b) ^ 2 = ‖b‖ ^ 2 := by
    simpa [sq] using (RCLike.norm_sq_eq_def (z := b)).symm
  have hsab : (RCLike.re (a + b)) ^ 2 + (RCLike.im (a + b)) ^ 2 = ‖a + b‖ ^ 2 := by
    simpa [sq] using (RCLike.norm_sq_eq_def (z := a + b)).symm
  have hre : RCLike.re (star b * a) = RCLike.re b * RCLike.re a + RCLike.im b * RCLike.im a := by
    simp [RCLike.mul_re]
  simp only [map_add] at hsab
  linarith

/-- For `z : 𝕜` with `‖z‖ ≤ 1`, `‖z - 1‖ ^ 2 ≤ 2 * (1 - RCLike.re z)`. -/
private lemma norm_sub_one_sq_le_two_mul_one_sub_re {z : 𝕜} (hz : ‖z‖ ≤ 1) :
    ‖z - 1‖ ^ 2 ≤ 2 * (1 - RCLike.re z) := by
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  have h1 := norm_add_sq_rclike z (-1 : 𝕜)
  rw [← sub_eq_add_neg] at h1
  simp only [star_neg, star_one, neg_mul, one_mul, map_neg, norm_neg, norm_one, one_pow] at h1
  linarith

/-- **Kadets–Shvidkoy–Sirotkin–Werner Geometric Slice Lemma.** If `X` has the Daugavet property
over `RCLike 𝕜`, then for every unit vector `y : X`, every unit functional `f : StrongDual 𝕜 X`,
and every `ε > 0`, every weak slice `{x ∈ B_X : Re(f x) > 1 - ε}` contains a unit vector `x`
satisfying `2 - ε < ‖x + y‖`. -/
theorem HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt [HasDaugavetProperty 𝕜 X]
    {y : X} (hy : ‖y‖ = 1) {f : StrongDual 𝕜 X} (hf : ‖f‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : X, ‖x‖ = 1 ∧ 1 - ε < RCLike.re (f x) ∧ 2 - ε < ‖x + y‖ := by
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : 2 * δ ≤ ε := by linarith [min_le_right (1 / 2) (ε / 2)]
  let T : X →L[𝕜] X := f.smulRight y
  have hnormT : ‖T‖ = 1 := by simp [T, ContinuousLinearMap.norm_smulRight_apply, hf, hy]
  have hIdT : ‖ContinuousLinearMap.id 𝕜 X + T‖ = 2 := by
    rw [HasDaugavetProperty.norm_id_add_smulRight f y, hnormT]; norm_num
  obtain ⟨u, hu_norm, hu_gt⟩ :=
    exists_norm_eq_one_lt_norm_apply (ContinuousLinearMap.id 𝕜 X + T)
      (c := 2 - δ) (by linarith) (by linarith [hIdT])
  have hu_add : 2 - δ < ‖u + f u • y‖ := by simpa [T] using hu_gt
  let α : 𝕜 := f u
  have hα_le : ‖α‖ ≤ 1 := (f.le_opNorm u).trans_eq (by rw [hf, hu_norm, mul_one])
  have hα_gt : 1 - δ < ‖α‖ := by
    have htri : ‖u + α • y‖ ≤ 1 + ‖α‖ :=
      (norm_add_le u (α • y)).trans_eq (by simp [hu_norm, norm_smul, hy])
    linarith
  have hα_pos : 0 < ‖α‖ := by linarith
  have hα_ne : α ≠ 0 := norm_ne_zero_iff.mp hα_pos.ne'
  let ω : 𝕜 := (‖α‖ : 𝕜) / α
  have hω_norm : ‖ω‖ = 1 := by
    rw [norm_div, RCLike.norm_ofReal, abs_of_pos hα_pos, div_self hα_pos.ne']
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by linarith [hω_norm])
  let x : X := ω • u
  have hx_norm : ‖x‖ = 1 := by simp [x, norm_smul, hω_norm, hu_norm]
  have hfx : f x = (‖α‖ : 𝕜) := by simp [x, α, ω, div_mul_cancel₀ _ hα_ne]
  have hre : 1 - ε < RCLike.re (f x) := by rw [hfx, RCLike.ofReal_re]; linarith
  have hωinv : ω⁻¹ = α / (‖α‖ : 𝕜) := by simp [ω]
  have hdiff_norm : ‖α - ω⁻¹‖ = 1 - ‖α‖ := by
    have hα_cast_ne : (‖α‖ : 𝕜) ≠ 0 := by exact_mod_cast hα_pos.ne'
    have halg : α - ω⁻¹ = α * (((‖α‖ - 1 : ℝ) : 𝕜) / (‖α‖ : 𝕜)) := by
      rw [hωinv]; push_cast; field_simp [hα_cast_ne]
    rw [halg, norm_mul, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos hα_pos,
      abs_of_nonpos (by linarith)]
    field_simp [hα_pos.ne']; ring
  have hsum_norm : ‖x + y‖ = ‖u + ω⁻¹ • y‖ := by
    have hfactor : x + y = ω • (u + ω⁻¹ • y) := by
      simp [x, smul_add, smul_smul, mul_inv_cancel₀ hω_ne]
    rw [hfactor, norm_smul, hω_norm, one_mul]
  have hsum_gt : 2 - ε < ‖x + y‖ := by
    have hsplit : u + α • y = (u + ω⁻¹ • y) + (α - ω⁻¹) • y := by
      rw [add_assoc, ← add_smul, add_sub_cancel]
    have htri : ‖u + α • y‖ ≤ ‖u + ω⁻¹ • y‖ + (1 - ‖α‖) := by
      calc
        ‖u + α • y‖ ≤ ‖u + ω⁻¹ • y‖ + ‖(α - ω⁻¹) • y‖ := by
          conv_lhs => rw [hsplit]
          exact norm_add_le _ _
        _ = ‖u + ω⁻¹ • y‖ + (1 - ‖α‖) := by rw [norm_smul, hdiff_norm, hy, mul_one]
    rw [hsum_norm]; linarith
  exact ⟨x, hx_norm, hre, hsum_gt⟩

private lemma hasDaugavetProperty_of_norm_id_and_forall_ball_slice
    (hId : ‖ContinuousLinearMap.id 𝕜 X‖ = 1)
    (hS : ∀ (y : X), ‖y‖ = 1 → ∀ (f : StrongDual 𝕜 X), ‖f‖ = 1 → ∀ (ε : ℝ), 0 < ε →
      ∃ x : X, ‖x‖ ≤ 1 ∧ 1 - ε < RCLike.re (f x) ∧ 2 - ε < ‖x + y‖) :
    HasDaugavetProperty 𝕜 X := by
  refine ⟨fun f y ↦ ?_⟩
  have hle : ‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖ ≤ 1 + ‖f.smulRight y‖ := by
    calc
      ‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖
          ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖f.smulRight y‖ := norm_add_le _ _
      _ = 1 + ‖f.smulRight y‖ := by rw [hId]
  refine le_antisymm hle ?_
  rcases eq_or_lt_of_le (norm_nonneg f) with hf0 | hf_pos
  · have hT0 : ‖f.smulRight y‖ = 0 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, ← hf0, zero_mul]
    have hge : 1 ≤ ‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖ := by
      have htri := norm_sub_le (ContinuousLinearMap.id 𝕜 X + f.smulRight y) (f.smulRight y)
      rw [add_sub_cancel_right, hId, hT0, add_zero] at htri
      exact htri
    linarith
  rcases eq_or_lt_of_le (norm_nonneg y) with hy0 | hy_pos
  · have hT0 : ‖f.smulRight y‖ = 0 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, ← hy0, mul_zero]
    have hge : 1 ≤ ‖ContinuousLinearMap.id 𝕜 X + f.smulRight y‖ := by
      have htri := norm_sub_le (ContinuousLinearMap.id 𝕜 X + f.smulRight y) (f.smulRight y)
      rw [add_sub_cancel_right, hId, hT0, add_zero] at htri
      exact htri
    linarith
  let T : X →L[𝕜] X := f.smulRight y
  change 1 + ‖T‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + T‖
  let c : ℝ := ‖f‖ * ‖y‖
  have hc_pos : 0 < c := mul_pos hf_pos hy_pos
  rw [ContinuousLinearMap.norm_smulRight_apply f y]
  let f₁ : StrongDual 𝕜 X := ((‖f‖ : 𝕜)⁻¹) • f
  let y₁ : X := ((‖y‖ : 𝕜)⁻¹) • y
  have hf₁ : ‖f₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hf_pos, inv_mul_cancel₀ hf_pos.ne']
  have hy₁ : ‖y₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']
  by_contra hlt; push Not at hlt
  let η : ℝ := (1 + c) - ‖ContinuousLinearMap.id 𝕜 X + T‖
  have hη_pos : 0 < η := sub_pos.mpr hlt
  let M : ℝ := max 1 c
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 c)
  have hc_le_M : c ≤ M := le_max_right 1 c
  let δ : ℝ := min (η / (4 * M)) ((η / (4 * M)) ^ 2 / 2)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨x, hx_le, hx_re, hx_sum⟩ := hS y₁ hy₁ f₁ hf₁ δ hδ_pos
  have hf₁x_le : ‖f₁ x‖ ≤ 1 :=
    (f₁.le_opNorm x).trans (by simpa [hf₁] using mul_le_of_le_one_right zero_le_one hx_le)
  have hf₁_sub_sq : ‖f₁ x - 1‖ ^ 2 ≤ (η / (4 * M)) ^ 2 := by
    have h1 := norm_sub_one_sq_le_two_mul_one_sub_re hf₁x_le
    linarith [min_le_right (η / (4 * M)) ((η / (4 * M)) ^ 2 / 2)]
  have hf₁_sub : ‖f₁ x - 1‖ ≤ η / (4 * M) := by
    nlinarith [norm_nonneg (f₁ x - 1), show 0 ≤ η / (4 * M) by positivity]
  have hray : 1 + c - M * δ ≤ ‖x + (c : 𝕜) • y₁‖ :=
    norm_add_smul_ge_of_norm_add_ge hx_le hy₁.le hc_pos.le hx_sum.le
  have hMδ : M * δ ≤ η / 4 := by
    calc
      M * δ ≤ M * (η / (4 * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
      _ = η / 4 := by field_simp [hM_pos.ne']
  have herr_norm : ‖((c : 𝕜) * (f₁ x - 1)) • y₁‖ ≤ η / 4 := by
    calc
      ‖((c : 𝕜) * (f₁ x - 1)) • y₁‖ = c * ‖f₁ x - 1‖ := by
        rw [norm_smul, norm_mul, RCLike.norm_ofReal, abs_of_pos hc_pos, hy₁, mul_one]
      _ ≤ M * (η / (4 * M)) := mul_le_mul hc_le_M hf₁_sub (norm_nonneg _) hM_pos.le
      _ = η / 4 := by field_simp [hM_pos.ne']
  have hIdTx_eq :
      (ContinuousLinearMap.id 𝕜 X + T) x =
        (x + (c : 𝕜) • y₁) + ((c : 𝕜) * (f₁ x - 1)) • y₁ := by
    have hTx : T x = ((c : 𝕜) * f₁ x) • y₁ := by
      have hf_cast : (‖f‖ : 𝕜) ≠ 0 := by exact_mod_cast hf_pos.ne'
      have hy_cast : (‖y‖ : 𝕜) ≠ 0 := by exact_mod_cast hy_pos.ne'
      simp only [T, c, f₁, y₁, ContinuousLinearMap.smulRight_apply,
        _root_.smul_apply, smul_eq_mul, smul_smul]
      congr 1; push_cast; field_simp [hf_cast, hy_cast]
    rw [_root_.add_apply, ContinuousLinearMap.id_apply, hTx, add_assoc]
    congr 1; rw [← add_smul]; congr 1; ring
  have hrev :
      ‖x + (c : 𝕜) • y₁‖ ≤
        ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ + ‖((c : 𝕜) * (f₁ x - 1)) • y₁‖ := by
    have heq :
        x + (c : 𝕜) • y₁ =
          (ContinuousLinearMap.id 𝕜 X + T) x - ((c : 𝕜) * (f₁ x - 1)) • y₁ := by
      rw [hIdTx_eq, add_sub_cancel_right]
    conv_lhs => rw [heq]
    exact norm_sub_le _ _
  have hle_op : ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + T‖ :=
    ((ContinuousLinearMap.id 𝕜 X + T).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx_le)
  linarith

/-- **Unit-sphere slice characterization of the Daugavet property on seminormed spaces.**
Over `RCLike 𝕜`, a seminormed space `X` has the Daugavet property if and only if
`‖Id_X‖ = 1` and for all unit vectors `y : X`, unit functionals `f : StrongDual 𝕜 X`, and
`ε > 0`, there exists a unit vector `x : X` with `1 - ε < RCLike.re (f x)` and
`2 - ε < ‖x + y‖`. -/
theorem hasDaugavetProperty_iff_norm_id_and_forall_sphere :
    HasDaugavetProperty 𝕜 X ↔
      ‖ContinuousLinearMap.id 𝕜 X‖ = 1 ∧
        ∀ (y : X), ‖y‖ = 1 →
          ∀ (f : StrongDual 𝕜 X), ‖f‖ = 1 →
            ∀ (ε : ℝ), 0 < ε →
              ∃ x : X, ‖x‖ = 1 ∧ 1 - ε < RCLike.re (f x) ∧ 2 - ε < ‖x + y‖ := by
  constructor
  · intro hD
    exact ⟨HasDaugavetProperty.norm_id (𝕜 := 𝕜) (X := X),
      fun y hy f hf ε hε ↦ HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt hy hf hε⟩
  · rintro ⟨hId, hS⟩
    refine hasDaugavetProperty_of_norm_id_and_forall_ball_slice hId fun y hy f hf ε hε ↦ ?_
    obtain ⟨x, hx_norm, hx_re, hx_sum⟩ := hS y hy f hf ε hε
    exact ⟨x, hx_norm.le, hx_re, hx_sum⟩

/-- **Unit-ball slice characterization of the Daugavet property on seminormed spaces.**
Over `RCLike 𝕜`, a seminormed space `X` has the Daugavet property if and only if `‖Id_X‖ = 1`
and for every `y ∈ Metric.sphere (0 : X) 1`, every `f ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1`,
`α > 0`, and `ε > 0`, there exists `x : X` with `‖x‖ ≤ 1`, `1 - α < RCLike.re (f x)`, and
`2 - ε ≤ ‖y - x‖`. -/
theorem hasDaugavetProperty_iff_norm_id_and_forall_slice :
    HasDaugavetProperty 𝕜 X ↔
      ‖ContinuousLinearMap.id 𝕜 X‖ = 1 ∧
        ∀ y ∈ Metric.sphere (0 : X) 1,
          ∀ f ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
            ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
              ∃ x : X, ‖x‖ ≤ 1 ∧ 1 - α < RCLike.re (f x) ∧ 2 - ε ≤ ‖y - x‖ := by
  constructor
  · intro hD
    refine ⟨HasDaugavetProperty.norm_id (𝕜 := 𝕜) (X := X), fun y hy f hf α hα ε hε ↦ ?_⟩
    have hy' : ‖-y‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hy
    have hf' : ‖f‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hf
    obtain ⟨x, hx_norm, hx_re, hx_sum⟩ :=
      HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt hy' hf' (lt_min hα hε)
    have hsub : ‖y - x‖ = ‖x + -y‖ := by rw [show y - x = -(x + -y) by abel, norm_neg]
    exact ⟨x, hx_norm.le, lt_of_le_of_lt (sub_le_sub_left (min_le_left _ _) 1) hx_re,
      hsub ▸ le_trans (sub_le_sub_left (min_le_right _ _) 2) hx_sum.le⟩
  · rintro ⟨hId, hS⟩
    refine hasDaugavetProperty_of_norm_id_and_forall_ball_slice hId fun y hy f hf ε hε ↦ ?_
    have hy' : -y ∈ Metric.sphere (0 : X) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hy
    have hf' : f ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hf
    obtain ⟨x, hx_le, hx_re, hx_sub⟩ := hS (-y) hy' f hf' ε hε (ε / 2) (half_pos hε)
    have hadd : ‖x + y‖ = ‖-y - x‖ := by rw [show -y - x = -(x + y) by abel, norm_neg]
    exact ⟨x, hx_le, hx_re, hadd ▸ lt_of_lt_of_le (by linarith) hx_sub⟩

end RCLikeSeminormed

section RCLike

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Finite-rank coordinate representation of a continuous linear operator with finite-dimensional
range over `RCLike 𝕜`. -/
private lemma exists_fin_sum_smulRight_of_finiteDimensional_range (T : X →L[𝕜] X)
    [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] :
    ∃ (m : ℕ) (f : Fin m → StrongDual 𝕜 X)
      (b : Module.Basis (Fin m) 𝕜 (LinearMap.range T.toLinearMap)),
      m = Module.finrank 𝕜 (LinearMap.range T.toLinearMap) ∧
        ∀ x : X, T x = ∑ j : Fin m, f j x • (b j : X) := by
  let R_T : Submodule 𝕜 X := LinearMap.range T.toLinearMap
  let m : ℕ := Module.finrank 𝕜 R_T
  let b : Module.Basis (Fin m) 𝕜 R_T := Module.finBasis 𝕜 R_T
  let T_cod : X →L[𝕜] R_T := T.codRestrict R_T (fun x ↦ LinearMap.mem_range_self T.toLinearMap x)
  let f : Fin m → StrongDual 𝕜 X := fun j ↦ (b.coord j).toContinuousLinearMap.comp T_cod
  refine ⟨m, f, b, rfl, fun x ↦ ?_⟩
  have hrepr : T_cod x = ∑ j : Fin m, b.repr (T_cod x) j • b j := (b.sum_repr (T_cod x)).symm
  have hval : (T_cod x : X) = ∑ j : Fin m, b.repr (T_cod x) j • (b j : X) := by
    conv_lhs => rw [hrepr, Submodule.coe_sum]
    rfl
  exact hval

/-- Over `RCLike 𝕜`, a normed space `X` has the Daugavet property if and only if `X` is nontrivial
and every continuous rank-one operator `T : X →L[𝕜] X` satisfies `‖Id + T‖ = 1 + ‖T‖`. -/
theorem hasDaugavetProperty_iff_rank_one :
    HasDaugavetProperty 𝕜 X ↔
      Nontrivial X ∧
        ∀ T : X →L[𝕜] X,
          Module.finrank 𝕜 (LinearMap.range T.toLinearMap) = 1 →
            ‖ContinuousLinearMap.id 𝕜 X + T‖ = 1 + ‖T‖ := by
  constructor
  · intro hD
    refine ⟨HasDaugavetProperty.nontrivial (𝕜 := 𝕜) (X := X), fun T hrank ↦ ?_⟩
    have hfd : FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap) :=
      FiniteDimensional.of_finrank_pos (by omega)
    obtain ⟨m, f, b, hm, hTx⟩ := exists_fin_sum_smulRight_of_finiteDimensional_range T
    have hm1 : m = 1 := hm.trans hrank
    subst hm1
    have hTeq : T = (f 0).smulRight (b 0 : X) := by
      ext x
      simpa using hTx x
    rw [hTeq]
    exact HasDaugavetProperty.norm_id_add_smulRight (f 0) (b 0 : X)
  · rintro ⟨hnt, hrank1⟩
    refine ⟨fun f y ↦ ?_⟩
    by_cases hf : f = 0
    · subst hf
      have hz : (0 : StrongDual 𝕜 X).smulRight y = 0 := by ext; simp
      simp [hz, ContinuousLinearMap.norm_id]
    by_cases hy : y = 0
    · subst hy
      have hz : f.smulRight (0 : X) = 0 := by ext; simp
      simp [hz, ContinuousLinearMap.norm_id]
    let T : X →L[𝕜] X := f.smulRight y
    have hrange : LinearMap.range T.toLinearMap = Submodule.span 𝕜 {y} := by
      apply le_antisymm
      · rintro _ ⟨x, rfl⟩
        exact Submodule.smul_mem _ (f x) (Submodule.subset_span (Set.mem_singleton y))
      · rw [Submodule.span_singleton_le_iff_mem]
        have hex : ∃ x₀ : X, f x₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hf
          ext x
          exact hall x
        obtain ⟨x₀, hx₀⟩ := hex
        refine ⟨(f x₀)⁻¹ • x₀, ?_⟩
        change f ((f x₀)⁻¹ • x₀) • y = y
        rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx₀, one_smul]
    have hfin : Module.finrank 𝕜 (LinearMap.range T.toLinearMap) = 1 := by
      rw [hrange, finrank_span_singleton hy]
    exact hrank1 T hfin

/-- **Unit-sphere slice characterization of the Daugavet property.** Over `RCLike 𝕜`, a normed
space `X` has the Daugavet property if and only if `X` is nontrivial and for all unit vectors
`y : X`, unit functionals `f : StrongDual 𝕜 X`, and `ε > 0`, there exists a unit vector `x : X`
with `1 - ε < RCLike.re (f x)` and `2 - ε < ‖x + y‖`. -/
theorem hasDaugavetProperty_iff_forall_sphere :
    HasDaugavetProperty 𝕜 X ↔
      Nontrivial X ∧
        ∀ (y : X), ‖y‖ = 1 →
          ∀ (f : StrongDual 𝕜 X), ‖f‖ = 1 →
            ∀ (ε : ℝ), 0 < ε →
              ∃ x : X, ‖x‖ = 1 ∧ 1 - ε < RCLike.re (f x) ∧ 2 - ε < ‖x + y‖ := by
  rw [hasDaugavetProperty_iff_norm_id_and_forall_sphere]
  refine and_congr_left' ⟨fun hId ↦ ?_, fun _ ↦ ContinuousLinearMap.norm_id⟩
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hid : ContinuousLinearMap.id 𝕜 X = 0 := by ext x; exact Subsingleton.elim _ _
  rw [hid, norm_zero] at hId
  norm_num at hId

/-- **Unit-ball slice characterization of the Daugavet property.** Over `RCLike 𝕜`, a normed space
`X` has the Daugavet property if and only if `X` is nontrivial and for all
`y ∈ Metric.sphere (0 : X) 1`, `f ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1`, `α > 0`, and `ε > 0`,
there exists `x : X` with `‖x‖ ≤ 1`, `1 - α < RCLike.re (f x)`, and `2 - ε ≤ ‖y - x‖`. -/
theorem hasDaugavetProperty_iff_forall_slice :
    HasDaugavetProperty 𝕜 X ↔
      Nontrivial X ∧
        ∀ y ∈ Metric.sphere (0 : X) 1,
          ∀ f ∈ Metric.sphere (0 : StrongDual 𝕜 X) 1,
            ∀ α : ℝ, 0 < α → ∀ ε : ℝ, 0 < ε →
              ∃ x : X, ‖x‖ ≤ 1 ∧ 1 - α < RCLike.re (f x) ∧ 2 - ε ≤ ‖y - x‖ := by
  rw [hasDaugavetProperty_iff_norm_id_and_forall_slice]
  refine and_congr_left' ⟨fun hId ↦ ?_, fun _ ↦ ContinuousLinearMap.norm_id⟩
  by_contra hsub
  rw [not_nontrivial_iff_subsingleton] at hsub
  have hid : ContinuousLinearMap.id 𝕜 X = 0 := by ext x; exact Subsingleton.elim _ _
  rw [hid, norm_zero] at hId
  norm_num at hId

/-! ### Finite-dimensional dual factorization and farthest-point strong exposition -/

/-- Canonical contractive evaluation map `X →L[𝕜] StrongDual 𝕜 W` into the dual of a subspace
`W ≤ StrongDual 𝕜 X`. -/
private noncomputable def dualSubmoduleEvalCLM (W : Submodule 𝕜 (StrongDual 𝕜 X)) :
    X →L[𝕜] StrongDual 𝕜 W :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        LinearMap.mkContinuous
          { toFun := fun w : W ↦ (w : StrongDual 𝕜 X) x
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
          ‖x‖
          (fun w ↦ by simpa [mul_comm] using (w : StrongDual 𝕜 X).le_opNorm x)
      map_add' := fun x₁ x₂ ↦ by ext w; exact map_add (w : StrongDual 𝕜 X) x₁ x₂
      map_smul' := fun c x ↦ by ext w; exact map_smul (w : StrongDual 𝕜 X) c x }
    1
    (fun x ↦ by simpa using LinearMap.mkContinuous_norm_le _ (norm_nonneg x) _)

private lemma dualSubmoduleEvalCLM_apply (W : Submodule 𝕜 (StrongDual 𝕜 X)) (x : X) (w : W) :
    dualSubmoduleEvalCLM W x w = (w : StrongDual 𝕜 X) x :=
  rfl

private lemma norm_dualSubmoduleEvalCLM_le (W : Submodule 𝕜 (StrongDual 𝕜 X)) (x : X) :
    ‖dualSubmoduleEvalCLM W x‖ ≤ ‖x‖ :=
  (dualSubmoduleEvalCLM W x).opNorm_le_bound (norm_nonneg x) fun w ↦ by
    simpa [dualSubmoduleEvalCLM_apply, mul_comm] using (w : StrongDual 𝕜 X).le_opNorm x

/-- Auxiliary Euclidean squared norm `∑ k, ‖Φ (e k)‖ ^ 2` on `StrongDual 𝕜 W` with respect to a
finite basis `e`. -/
private noncomputable def dualBasisSqNorm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {d : ℕ} (e : Module.Basis (Fin d) 𝕜 E) (Φ : StrongDual 𝕜 E) : ℝ :=
  ∑ k : Fin d, ‖Φ (e k)‖ ^ 2

private lemma dualBasisSqNorm_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {d : ℕ} (e : Module.Basis (Fin d) 𝕜 E) (Φ : StrongDual 𝕜 E) :
    0 ≤ dualBasisSqNorm e Φ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma norm_apply_le_sqrt_dualBasisSqNorm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] {d : ℕ} (e : Module.Basis (Fin d) 𝕜 E) (Φ : StrongDual 𝕜 E) (k : Fin d) :
    ‖Φ (e k)‖ ≤ Real.sqrt (dualBasisSqNorm e Φ) := by
  rw [← Real.sqrt_sq (norm_nonneg (Φ (e k)))]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖Φ (e l)‖) (Finset.mem_univ k))

private lemma dualBasisSqNorm_add {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    {d : ℕ} (e : Module.Basis (Fin d) 𝕜 E) (A B : StrongDual 𝕜 E) :
    dualBasisSqNorm e (A + B) =
      dualBasisSqNorm e A +
        2 * (∑ k : Fin d, RCLike.re (star (B (e k)) * A (e k))) +
        dualBasisSqNorm e B := by
  simp only [dualBasisSqNorm, _root_.add_apply]
  have hcongr :
      (∑ k : Fin d, ‖A (e k) + B (e k)‖ ^ 2) =
        ∑ k : Fin d,
          (‖A (e k)‖ ^ 2 + 2 * RCLike.re (star (B (e k)) * A (e k)) + ‖B (e k)‖ ^ 2) :=
    Finset.sum_congr rfl fun k _ ↦ norm_add_sq_rclike (A (e k)) (B (e k))
  rw [hcongr, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Farthest-point maximization on the compact unit ball of `StrongDual 𝕜 W`: for any
`Φ₀ ∈ closedBall 0 1`, direction `v₀ : StrongDual 𝕜 W`, and `η > 0`, maximizing
`Φ ↦ dualBasisSqNorm e (Φ - (Φ₀ - lam • v₀))` yields `Φ₁ ∈ closedBall 0 1` and `f₀ : W` strongly
exposing `Φ₁` with quadratic modulus `2` while losing at most `η` in the `v₀`-inner product. -/
private lemma exists_strongly_exposed_dual_ball {W : Submodule 𝕜 (StrongDual 𝕜 X)}
    [FiniteDimensional 𝕜 W] {d : ℕ} (e : Module.Basis (Fin d) 𝕜 W)
    {Φ₀ : StrongDual 𝕜 W} (hΦ₀_ball : Φ₀ ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1)
    (v₀ : StrongDual 𝕜 W) {η : ℝ} (hη_pos : 0 < η) :
    ∃ (Φ₁ : StrongDual 𝕜 W) (f₀ : W),
      Φ₁ ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1 ∧
      (∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₀ (e k))) - η <
        ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₁ (e k)) ∧
      ∀ Φ ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1,
        dualBasisSqNorm e (Φ - Φ₁) ≤ 2 * (RCLike.re (Φ₁ f₀) - RCLike.re (Φ f₀)) := by
  let M_B : ℝ := ∑ k : Fin d, (2 * ‖e k‖) ^ 2
  have hM_B_nonneg : 0 ≤ M_B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hball_diff :
      ∀ Φ ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1, dualBasisSqNorm e (Φ - Φ₀) ≤ M_B := by
    intro Φ hΦ
    rw [Metric.mem_closedBall, dist_zero_right] at hΦ
    have hΦ₀_le : ‖Φ₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΦ₀_ball
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hdiff : ‖(Φ - Φ₀) (e k)‖ ≤ 2 * ‖e k‖ := by
      calc
        ‖(Φ - Φ₀) (e k)‖ ≤ ‖Φ - Φ₀‖ * ‖e k‖ := (Φ - Φ₀).le_opNorm (e k)
        _ ≤ (‖Φ‖ + ‖Φ₀‖) * ‖e k‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le Φ Φ₀) (norm_nonneg _)
        _ ≤ 2 * ‖e k‖ := by nlinarith [norm_nonneg (e k)]
    nlinarith [norm_nonneg ((Φ - Φ₀) (e k)), norm_nonneg (e k)]
  let lam : ℝ := (M_B + 1) / (2 * η)
  have hlam_pos : 0 < lam := by positivity
  let center : StrongDual 𝕜 W := Φ₀ - (lam : 𝕜) • v₀
  have hcomp : IsCompact (Metric.closedBall (0 : StrongDual 𝕜 W) 1) :=
    @isCompact_closedBall (StrongDual 𝕜 W) _
      (FiniteDimensional.proper_rclike 𝕜 (StrongDual 𝕜 W)) 0 1
  have hball_ne : (Metric.closedBall (0 : StrongDual 𝕜 W) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hcont : Continuous (fun Φ : StrongDual 𝕜 W ↦ dualBasisSqNorm e (Φ - center)) := by
    unfold dualBasisSqNorm
    fun_prop
  obtain ⟨Φ₁, hΦ₁_ball, hΦ₁_max⟩ := hcomp.exists_isMaxOn hball_ne hcont.continuousOn
  have hcmp : dualBasisSqNorm e (Φ₀ - center) ≤ dualBasisSqNorm e (Φ₁ - center) :=
    isMaxOn_iff.mp hΦ₁_max Φ₀ hΦ₀_ball
  have h0_eq : Φ₀ - center = (0 : StrongDual 𝕜 W) + (lam : 𝕜) • v₀ := by simp [center]
  have h1_eq : Φ₁ - center = (Φ₁ - Φ₀) + (lam : 𝕜) • v₀ :=
    (sub_sub_eq_add_sub Φ₁ Φ₀ _).trans (by abel)
  rw [h0_eq, h1_eq, dualBasisSqNorm_add, dualBasisSqNorm_add] at hcmp
  have hzero_sq : dualBasisSqNorm e 0 = 0 := by simp [dualBasisSqNorm]
  have hzero_cross :
      ∑ k : Fin d, RCLike.re (star (((lam : 𝕜) • v₀) (e k)) * (0 : StrongDual 𝕜 W) (e k)) = 0 := by
    simp
  have hcross_lam :
      ∑ k : Fin d, RCLike.re (star (((lam : 𝕜) • v₀) (e k)) * (Φ₁ - Φ₀) (e k)) =
        lam *
          ((∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₁ (e k))) -
            ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₀ (e k))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul, star_mul', RCLike.star_def,
      RCLike.conj_ofReal, mul_assoc, RCLike.re_ofReal_mul, mul_sub, map_sub]
  rw [hzero_sq, hzero_cross, mul_zero, zero_add, zero_add, hcross_lam] at hcmp
  have hψ_ineq :
      0 ≤ dualBasisSqNorm e (Φ₁ - Φ₀) +
        2 * lam *
          ((∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₁ (e k))) -
            ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₀ (e k))) := by
    linarith
  have hquot_lt : dualBasisSqNorm e (Φ₁ - Φ₀) < (2 * lam) * η := by
    have hle_MB : dualBasisSqNorm e (Φ₁ - Φ₀) ≤ M_B := hball_diff Φ₁ hΦ₁_ball
    have hprod : (2 * lam) * η = M_B + 1 := by
      simp only [lam]
      field_simp [hη_pos.ne']
    linarith
  have hψ_gt :
      (∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₀ (e k))) - η <
        ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₁ (e k)) := by
    nlinarith [hψ_ineq, hquot_lt, hlam_pos]
  let Z : StrongDual 𝕜 W := Φ₁ - center
  let f₀ : W := ∑ k : Fin d, star (Z (e k)) • e k
  refine ⟨Φ₁, f₀, hΦ₁_ball, hψ_gt, ?_⟩
  intro Φ hΦ
  have hle_max : dualBasisSqNorm e (Φ - center) ≤ dualBasisSqNorm e Z :=
    isMaxOn_iff.mp hΦ₁_max Φ hΦ
  have hsplit_Z : Φ - center = (Φ - Φ₁) + Z := by simp [Z]
  rw [hsplit_Z, dualBasisSqNorm_add] at hle_max
  have hf₀_cross :
      (∑ k : Fin d, RCLike.re (star (Z (e k)) * (Φ - Φ₁) (e k))) =
        RCLike.re (Φ f₀) - RCLike.re (Φ₁ f₀) := by
    have heval : ∀ Ψ : StrongDual 𝕜 W, Ψ f₀ = ∑ k : Fin d, star (Z (e k)) * Ψ (e k) := fun Ψ ↦ by
      simp [f₀, map_sum, map_smul]
    rw [heval Φ, heval Φ₁, ← map_sub, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_sub]
  linarith

/-- Farthest-point perturbation step for a finite-rank operator `T`: given `0 < ε < ‖T‖`, constructs
a unit functional `f_norm` and a vector `z₁` (`‖z₁‖ > ‖T‖ - ε / 2`) together with constants
`C₁, N₀ > 0` such that every unit vector `x` with `1 - δ < Re(f_norm x)` satisfies
`‖T x - z₁‖ ≤ C₁ * √(2 * N₀ * δ)`. -/
private lemma exists_strongly_exposed_finite_rank_approx (T : X →L[𝕜] X)
    [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε < ‖T‖) :
    ∃ (f_norm : StrongDual 𝕜 X) (z₁ : X) (C₁ N₀ : ℝ),
      ‖f_norm‖ = 1 ∧ ‖T‖ - ε / 2 < ‖z₁‖ ∧ 0 < C₁ ∧ 0 < N₀ ∧
        ∀ {x : X} {δ : ℝ}, ‖x‖ = 1 → 0 ≤ δ → 1 - δ < RCLike.re (f_norm x) →
          ‖T x - z₁‖ ≤ C₁ * Real.sqrt (2 * N₀ * δ) := by
  obtain ⟨m, f, b, -, hTx⟩ := exists_fin_sum_smulRight_of_finiteDimensional_range T
  let W : Submodule 𝕜 (StrongDual 𝕜 X) := Submodule.span 𝕜 (Set.range f)
  have hW_fd : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  let fw : Fin m → W := fun j ↦ ⟨f j, Submodule.subset_span ⟨j, rfl⟩⟩
  let R : X →L[𝕜] StrongDual 𝕜 W := dualSubmoduleEvalCLM W
  let T_hat : StrongDual 𝕜 W →L[𝕜] X :=
    ∑ j : Fin m, (ContinuousLinearMap.apply 𝕜 𝕜 (fw j)).smulRight (b j : X)
  have hT_hat_apply : ∀ Φ : StrongDual 𝕜 W, T_hat Φ = ∑ j : Fin m, Φ (fw j) • (b j : X) :=
    fun Φ ↦ by simp [T_hat]
  have hT_hat_R : ∀ x : X, T_hat (R x) = T x := fun x ↦ by
    rw [hT_hat_apply, hTx x]
    rfl
  obtain ⟨u₀, hu₀_norm, hu₀_gt⟩ :=
    exists_norm_eq_one_lt_norm_apply T (c := ‖T‖ - ε / 4) (by linarith) (by linarith)
  let Φ₀ : StrongDual 𝕜 W := R u₀
  have hΦ₀_ball : Φ₀ ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_dualSubmoduleEvalCLM_le W u₀).trans hu₀_norm.le
  have hTΦ₀_gt : ‖T‖ - ε / 4 < ‖T_hat Φ₀‖ := by simpa [Φ₀, hT_hat_R] using hu₀_gt
  have hTΦ₀_pos : 0 < ‖T_hat Φ₀‖ := by linarith
  obtain ⟨yStar, hyStar_norm, hyStar_val⟩ := exists_dual_vector 𝕜 (T_hat Φ₀) hTΦ₀_pos.ne'
  let d : ℕ := Module.finrank 𝕜 W
  let e : Module.Basis (Fin d) 𝕜 W := Module.finBasis 𝕜 W
  have hΦ_expand : ∀ (Φ : StrongDual 𝕜 W) (w : W), Φ w = ∑ k : Fin d, e.repr w k * Φ (e k) := by
    intro Φ w
    conv_lhs => rw [← e.sum_repr w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_eq_mul]
  let C_T : ℝ := ∑ j : Fin m, (∑ k : Fin d, ‖e.repr (fw j) k‖) * ‖(b j : X)‖
  have hT_hat_le_sqrt :
      ∀ Φ : StrongDual 𝕜 W, ‖T_hat Φ‖ ≤ C_T * Real.sqrt (dualBasisSqNorm e Φ) := by
    intro Φ
    rw [hT_hat_apply, Finset.sum_mul]
    calc
      ‖∑ j : Fin m, Φ (fw j) • (b j : X)‖
          ≤ ∑ j : Fin m, ‖Φ (fw j) • (b j : X)‖ := norm_sum_le _ _
      _ = ∑ j : Fin m, ‖Φ (fw j)‖ * ‖(b j : X)‖ :=
          Finset.sum_congr rfl fun _ _ ↦ norm_smul _ _
      _ ≤ ∑ j : Fin m, ((∑ k : Fin d, ‖e.repr (fw j) k‖) * ‖(b j : X)‖) *
            Real.sqrt (dualBasisSqNorm e Φ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hfw_le :
              ‖Φ (fw j)‖ ≤
                (∑ k : Fin d, ‖e.repr (fw j) k‖) * Real.sqrt (dualBasisSqNorm e Φ) := by
            rw [hΦ_expand Φ (fw j)]
            calc
              ‖∑ k : Fin d, e.repr (fw j) k * Φ (e k)‖
                  ≤ ∑ k : Fin d, ‖e.repr (fw j) k * Φ (e k)‖ := norm_sum_le _ _
              _ = ∑ k : Fin d, ‖e.repr (fw j) k‖ * ‖Φ (e k)‖ :=
                  Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _
              _ ≤ ∑ k : Fin d, ‖e.repr (fw j) k‖ * Real.sqrt (dualBasisSqNorm e Φ) :=
                  Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                    (norm_apply_le_sqrt_dualBasisSqNorm e Φ k) (norm_nonneg _)
              _ = (∑ k : Fin d, ‖e.repr (fw j) k‖) * Real.sqrt (dualBasisSqNorm e Φ) := by
                  rw [Finset.sum_mul]
          calc
            ‖Φ (fw j)‖ * ‖(b j : X)‖
                ≤ ((∑ k : Fin d, ‖e.repr (fw j) k‖) * Real.sqrt (dualBasisSqNorm e Φ)) *
                    ‖(b j : X)‖ := mul_le_mul_of_nonneg_right hfw_le (norm_nonneg _)
            _ = ((∑ k : Fin d, ‖e.repr (fw j) k‖) * ‖(b j : X)‖) *
                  Real.sqrt (dualBasisSqNorm e Φ) := by ring
  let coeff : Fin d → 𝕜 := fun k ↦ star (∑ j : Fin m, e.repr (fw j) k * yStar (b j : X))
  let v₀ : StrongDual 𝕜 W := (e.constr 𝕜 coeff).toContinuousLinearMap
  have hyStar_eq_sum :
      ∀ Φ : StrongDual 𝕜 W,
        RCLike.re (yStar (T_hat Φ)) = ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ (e k)) := by
    intro Φ
    have hval : yStar (T_hat Φ) = ∑ k : Fin d, star (v₀ (e k)) * Φ (e k) := by
      rw [hT_hat_apply, map_sum]
      calc
        ∑ j : Fin m, yStar (Φ (fw j) • (b j : X))
            = ∑ j : Fin m, (∑ k : Fin d, e.repr (fw j) k * Φ (e k)) * yStar (b j : X) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [map_smul, smul_eq_mul, hΦ_expand Φ (fw j)]
        _ = ∑ k : Fin d, (∑ j : Fin m, e.repr (fw j) k * yStar (b j : X)) * Φ (e k) := by
              simp_rw [Finset.sum_mul, mul_right_comm _ _ (yStar (b _ : X))]
              rw [Finset.sum_comm]
        _ = ∑ k : Fin d, star (v₀ (e k)) * Φ (e k) := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              have hv : v₀ (e k) = coeff k := by simp [v₀]
              rw [hv, star_star]
    rw [hval, map_sum]
  obtain ⟨Φ₁, f₀, hΦ₁_ball, hψ_gt, hexpose⟩ :=
    @exists_strongly_exposed_dual_ball 𝕜 X _ _ _ W hW_fd d e Φ₀ hΦ₀_ball v₀ (ε / 4) (by positivity)
  have hM₁_gt : ‖T‖ - ε / 2 < ‖T_hat Φ₁‖ := by
    have h0 : ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₀ (e k)) = ‖T_hat Φ₀‖ := by
      rw [← hyStar_eq_sum Φ₀, hyStar_val, RCLike.ofReal_re]
    have h1 : ∑ k : Fin d, RCLike.re (star (v₀ (e k)) * Φ₁ (e k)) ≤ ‖T_hat Φ₁‖ := by
      rw [← hyStar_eq_sum Φ₁]
      exact (RCLike.re_le_norm _).trans (by simpa [hyStar_norm] using yStar.le_opNorm (T_hat Φ₁))
    linarith
  have hC_T_nonneg : 0 ≤ C_T :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _)
  have hsq_Φ₁_pos : 0 < dualBasisSqNorm e Φ₁ := by
    by_contra hle0
    have hzero : dualBasisSqNorm e Φ₁ = 0 :=
      le_antisymm (not_lt.mp hle0) (dualBasisSqNorm_nonneg e Φ₁)
    have hT0' : ‖T_hat Φ₁‖ ≤ 0 := by simpa [hzero] using hT_hat_le_sqrt Φ₁
    linarith
  have hre_Φ₁f₀_pos : 0 < RCLike.re (Φ₁ f₀) := by
    have hneg_ball : -Φ₁ ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_neg]
      simpa [Metric.mem_closedBall, dist_zero_right] using hΦ₁_ball
    have htest := hexpose (-Φ₁) hneg_ball
    have hsq_neg : dualBasisSqNorm e (-Φ₁ - Φ₁) = 4 * dualBasisSqNorm e Φ₁ := by
      have htwo : -Φ₁ - Φ₁ = (-2 : 𝕜) • Φ₁ := by ext w; simp; ring
      rw [htwo]
      simp only [dualBasisSqNorm, _root_.smul_apply, smul_eq_mul, norm_mul, mul_pow,
        ← Finset.mul_sum]
      congr 1
      norm_num
    have hre_neg : RCLike.re ((-Φ₁) f₀) = -RCLike.re (Φ₁ f₀) := by simp
    linarith
  let g₀ : StrongDual 𝕜 X := (f₀ : StrongDual 𝕜 X)
  have hg₀_norm_ge : RCLike.re (Φ₁ f₀) ≤ ‖g₀‖ := by
    have hΦ₁_le : ‖Φ₁‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΦ₁_ball
    calc
      RCLike.re (Φ₁ f₀) ≤ ‖Φ₁ f₀‖ := RCLike.re_le_norm _
      _ ≤ ‖Φ₁‖ * ‖f₀‖ := Φ₁.le_opNorm f₀
      _ ≤ 1 * ‖f₀‖ := mul_le_mul_of_nonneg_right hΦ₁_le (norm_nonneg f₀)
      _ = ‖g₀‖ := by simp [g₀]
  have hg₀_norm_le : ‖g₀‖ ≤ RCLike.re (Φ₁ f₀) := by
    refine g₀.opNorm_le_bound hre_Φ₁f₀_pos.le fun x ↦ ?_
    by_cases hx : x = 0
    · simp [hx]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hx_cast : (‖x‖ : 𝕜) ≠ 0 := by exact_mod_cast hx_pos.ne'
    let u : X := ((‖x‖ : 𝕜)⁻¹) • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']
    suffices hu_bound : ‖g₀ u‖ ≤ RCLike.re (Φ₁ f₀) by
      have hx_eq : x = (‖x‖ : 𝕜) • u := by simp [u, smul_smul, mul_inv_cancel₀ hx_cast]
      calc
        ‖g₀ x‖ = ‖x‖ * ‖g₀ u‖ := by
          conv_lhs => rw [hx_eq]
          rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos hx_pos]
        _ ≤ RCLike.re (Φ₁ f₀) * ‖x‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hu_bound hx_pos.le
    by_cases hgu : g₀ u = 0
    · simp [hgu, hre_Φ₁f₀_pos.le]
    have hgu_pos : 0 < ‖g₀ u‖ := norm_pos_iff.mpr hgu
    let ω : 𝕜 := (‖g₀ u‖ : 𝕜) / g₀ u
    have hω_norm : ‖ω‖ = 1 := by
      rw [norm_div, RCLike.norm_ofReal, abs_of_pos hgu_pos, div_self hgu_pos.ne']
    have hRωu_ball : R (ω • u) ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_dualSubmoduleEvalCLM_le W (ω • u)).trans (by simp [norm_smul, hω_norm, hu_norm])
    have hRωu_eval : RCLike.re (R (ω • u) f₀) = ‖g₀ u‖ := by
      rw [dualSubmoduleEvalCLM_apply, map_smul, smul_eq_mul]
      change RCLike.re (ω * g₀ u) = ‖g₀ u‖
      rw [show ω * g₀ u = (‖g₀ u‖ : 𝕜) from div_mul_cancel₀ _ hgu, RCLike.ofReal_re]
    have htest := hexpose (R (ω • u)) hRωu_ball
    have hsq_nn := dualBasisSqNorm_nonneg e (R (ω • u) - Φ₁)
    linarith
  have hg₀_norm : ‖g₀‖ = RCLike.re (Φ₁ f₀) := le_antisymm hg₀_norm_le hg₀_norm_ge
  have hg₀_pos : 0 < ‖g₀‖ := by linarith
  let N₀ : ℝ := ‖g₀‖
  let f_norm : StrongDual 𝕜 X := ((N₀ : 𝕜)⁻¹) • g₀
  have hf_norm : ‖f_norm‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hg₀_pos, inv_mul_cancel₀ hg₀_pos.ne']
  let C₁ : ℝ := C_T + 1
  refine ⟨f_norm, T_hat Φ₁, C₁, N₀, hf_norm, hM₁_gt, by linarith, hg₀_pos, ?_⟩
  intro x δ hx_norm _ hre_x
  have hRx_ball : R x ∈ Metric.closedBall (0 : StrongDual 𝕜 W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_dualSubmoduleEvalCLM_le W x).trans hx_norm.le
  have hRx_re : RCLike.re (Φ₁ f₀) - RCLike.re (R x f₀) < N₀ * δ := by
    have hRxf₀ : R x f₀ = (N₀ : 𝕜) * f_norm x := by
      have hN₀_cast : (N₀ : 𝕜) ≠ 0 := by exact_mod_cast hg₀_pos.ne'
      rw [dualSubmoduleEvalCLM_apply]
      simp [f_norm, g₀, mul_inv_cancel_left₀ hN₀_cast]
    have hre_mul : RCLike.re (R x f₀) = N₀ * RCLike.re (f_norm x) := by
      rw [hRxf₀, RCLike.re_ofReal_mul]
    have hmul_gt : N₀ * (1 - δ) < N₀ * RCLike.re (f_norm x) :=
      mul_lt_mul_of_pos_left hre_x hg₀_pos
    linarith [hg₀_norm]
  have hsq_Rx : dualBasisSqNorm e (R x - Φ₁) ≤ 2 * N₀ * δ := by
    have hexp_Rx := hexpose (R x) hRx_ball
    linarith
  calc
    ‖T x - T_hat Φ₁‖ = ‖T_hat (R x - Φ₁)‖ := by rw [map_sub, hT_hat_R]
    _ ≤ C_T * Real.sqrt (dualBasisSqNorm e (R x - Φ₁)) := hT_hat_le_sqrt (R x - Φ₁)
    _ ≤ C₁ * Real.sqrt (2 * N₀ * δ) :=
      mul_le_mul (by linarith) (Real.sqrt_le_sqrt hsq_Rx) (Real.sqrt_nonneg _) (by linarith)

/-- **Kadets–Shvidkoy–Sirotkin–Werner Finite-Rank Daugavet Theorem.** If `X` has the Daugavet
property over `RCLike 𝕜`, then every continuous linear operator `T : X →L[𝕜] X` with
finite-dimensional range satisfies the Daugavet equation `‖Id + T‖ = 1 + ‖T‖`. -/
theorem HasDaugavetProperty.norm_id_add_of_finiteDimensional_range [HasDaugavetProperty 𝕜 X]
    (T : X →L[𝕜] X) [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] :
    ‖ContinuousLinearMap.id 𝕜 X + T‖ = 1 + ‖T‖ := by
  have hnt : Nontrivial X := HasDaugavetProperty.nontrivial (𝕜 := 𝕜) (X := X)
  have hle : ‖ContinuousLinearMap.id 𝕜 X + T‖ ≤ 1 + ‖T‖ := by
    calc
      ‖ContinuousLinearMap.id 𝕜 X + T‖ ≤ ‖ContinuousLinearMap.id 𝕜 X‖ + ‖T‖ := norm_add_le _ _
      _ = 1 + ‖T‖ := by rw [ContinuousLinearMap.norm_id]
  refine le_antisymm hle ?_
  by_cases hT0 : ‖T‖ = 0
  · have hTeq : T = 0 := norm_eq_zero.mp hT0
    subst hTeq
    simp [ContinuousLinearMap.norm_id]
  have hT_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm hT0)
  suffices hall : ∀ ε : ℝ, 0 < ε → ε < ‖T‖ → 1 + ‖T‖ - ε ≤ ‖ContinuousLinearMap.id 𝕜 X + T‖ by
    by_contra hlt
    push Not at hlt
    let ε : ℝ := min ((1 + ‖T‖ - ‖ContinuousLinearMap.id 𝕜 X + T‖) / 2) (‖T‖ / 2)
    have hge := hall ε (lt_min (by linarith) (half_pos hT_pos))
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hT_pos))
    have hε_le : ε ≤ (1 + ‖T‖ - ‖ContinuousLinearMap.id 𝕜 X + T‖) / 2 := min_le_left _ _
    linarith
  intro ε hε_pos hε_lt
  obtain ⟨f_norm, z₁, C₁, N₀, hf_norm, hz₁_gt, hC₁_pos, hN₀_pos, happrox⟩ :=
    exists_strongly_exposed_finite_rank_approx T hε_pos hε_lt
  let M₁ : ℝ := ‖z₁‖
  have hM₁_pos : 0 < M₁ := by linarith
  let y₁ : X := ((M₁ : 𝕜)⁻¹) • z₁
  have hy₁ : ‖y₁‖ = 1 := by
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hM₁_pos, inv_mul_cancel₀ hM₁_pos.ne']
  let K_max : ℝ := max 1 M₁
  have hK_max_pos : 0 < K_max := lt_of_lt_of_le zero_lt_one (le_max_left 1 M₁)
  let δ : ℝ := min ((ε / 4) / K_max) (((ε / 4) / C₁) ^ 2 / (2 * N₀))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨x, hx_norm, hx_re, hx_sum⟩ :=
    HasDaugavetProperty.exists_norm_eq_one_re_gt_and_norm_add_gt hy₁ hf_norm hδ_pos
  have hTx_approx : ‖T x - z₁‖ ≤ ε / 4 := by
    have h1 := happrox hx_norm hδ_pos.le hx_re
    have h2Nδ : 2 * N₀ * δ ≤ ((ε / 4) / C₁) ^ 2 := by
      calc
        2 * N₀ * δ ≤ (2 * N₀) * (((ε / 4) / C₁) ^ 2 / (2 * N₀)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ((ε / 4) / C₁) ^ 2 := by field_simp [hN₀_pos.ne']
    have hsqrt_le : Real.sqrt (2 * N₀ * δ) ≤ (ε / 4) / C₁ := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (ε / 4) / C₁)]; exact Real.sqrt_le_sqrt h2Nδ
    calc
      ‖T x - z₁‖ ≤ C₁ * Real.sqrt (2 * N₀ * δ) := h1
      _ ≤ C₁ * ((ε / 4) / C₁) := mul_le_mul_of_nonneg_left hsqrt_le hC₁_pos.le
      _ = ε / 4 := by field_simp [hC₁_pos.ne']
  have hM₁y₁ : (M₁ : 𝕜) • y₁ = z₁ := by
    have hM₁_cast : (M₁ : 𝕜) ≠ 0 := by exact_mod_cast hM₁_pos.ne'
    simp [y₁, smul_smul, mul_inv_cancel₀ hM₁_cast]
  have hray_x : 1 + M₁ - ε / 4 ≤ ‖x + z₁‖ := by
    have h1 := norm_add_smul_ge_of_norm_add_ge (𝕜 := 𝕜) hx_norm.le hy₁.le hM₁_pos.le hx_sum.le
    rw [hM₁y₁] at h1
    have hKδ : K_max * δ ≤ ε / 4 := by
      calc
        K_max * δ ≤ K_max * ((ε / 4) / K_max) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hK_max_pos.le
        _ = ε / 4 := by field_simp [hK_max_pos.ne']
    linarith
  have hIdTx_ge : 1 + ‖T‖ - ε ≤ ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ := by
    have hsplit : x + z₁ = (x + T x) - (T x - z₁) := by abel
    have hrev : ‖x + z₁‖ ≤ ‖x + T x‖ + ‖T x - z₁‖ := by
      conv_lhs => rw [hsplit]
      exact norm_sub_le _ _
    change 1 + ‖T‖ - ε ≤ ‖x + T x‖; linarith
  have hle_op : ‖(ContinuousLinearMap.id 𝕜 X + T) x‖ ≤ ‖ContinuousLinearMap.id 𝕜 X + T‖ := by
    simpa [hx_norm] using (ContinuousLinearMap.id 𝕜 X + T).le_opNorm x
  linarith

/-- Sign-symmetric finite-rank Daugavet theorem: every continuous linear operator `T : X →L[𝕜] X`
with finite-dimensional range on a space with the Daugavet property satisfies
`‖Id - T‖ = 1 + ‖T‖`. -/
theorem HasDaugavetProperty.norm_id_sub_of_finiteDimensional_range [HasDaugavetProperty 𝕜 X]
    (T : X →L[𝕜] X) [FiniteDimensional 𝕜 (LinearMap.range T.toLinearMap)] :
    ‖ContinuousLinearMap.id 𝕜 X - T‖ = 1 + ‖T‖ := by
  have hrange : LinearMap.range (-T : X →L[𝕜] X).toLinearMap = LinearMap.range T.toLinearMap :=
    LinearMap.range_neg T.toLinearMap
  have hfd : FiniteDimensional 𝕜 (LinearMap.range (-T : X →L[𝕜] X).toLinearMap) := by rwa [hrange]
  simpa [sub_eq_add_neg] using
    HasDaugavetProperty.norm_id_add_of_finiteDimensional_range (𝕜 := 𝕜) (-T)

/-- No finite-dimensional normed space over `RCLike 𝕜` has the Daugavet property. -/
theorem HasDaugavetProperty.not_finiteDimensional [HasDaugavetProperty 𝕜 X] :
    ¬ FiniteDimensional 𝕜 X := by
  intro hfd
  have hsub :=
    HasDaugavetProperty.norm_id_sub_of_finiteDimensional_range (𝕜 := 𝕜)
      (ContinuousLinearMap.id 𝕜 X)
  have hnt : Nontrivial X := HasDaugavetProperty.nontrivial (𝕜 := 𝕜) (X := X)
  simp only [sub_self, norm_zero, ContinuousLinearMap.norm_id] at hsub
  linarith

end RCLike

/-- The base field `𝕜` over `RCLike 𝕜` does not have the Daugavet property. -/
theorem not_hasDaugavetProperty_self (𝕜 : Type*) [RCLike 𝕜] :
    ¬ HasDaugavetProperty 𝕜 𝕜 := fun h ↦
  @HasDaugavetProperty.not_finiteDimensional 𝕜 𝕜 _ _ _ h inferInstance

/-- Finite-dimensional real Euclidean space `EuclideanSpace ℝ (Fin n)` does not have the Daugavet
property for any `n : ℕ`. -/
theorem not_hasDaugavetProperty_euclideanSpace (n : ℕ) :
    ¬ HasDaugavetProperty ℝ (EuclideanSpace ℝ (Fin n)) := fun h ↦
  @HasDaugavetProperty.not_finiteDimensional ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ h inferInstance

end PaperLib.Daugavet

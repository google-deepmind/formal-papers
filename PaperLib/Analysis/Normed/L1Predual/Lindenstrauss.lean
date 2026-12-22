module

public import Mathlib.Data.List.TFAE
public import PaperLib.Analysis.Normed.L1Predual.Basic
public import PaperLib.Analysis.Normed.L1Predual.FourBall

import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import PaperLib.Analysis.Normed.L1Predual.Injective
import PaperLib.Analysis.Normed.L1Predual.Extensions
import PaperLib.Analysis.Normed.L1Predual.Kakutani

/-!
# Lindenstrauss's Characterization of $L_1$-Preduals and Standard Corollaries

This module proves Lindenstrauss's five-way characterization
`PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae` (J. Lindenstrauss,
*Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964), Theorem 6.1) under standard
Lean axioms, together with its standard consequences and base-case and sharpness examples.

## Main declarations

* `PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae`: the five-way Lindenstrauss
  equivalence for a real Banach space `X` relating `IsL1Predual X`,
  `HasCompactOperatorExtension.{u, v} X`, `HasFiniteDimExtensionProperty.{u, v} X`,
  `HasDoubleDualOperatorExtension.{u, v} X`, and `HasFourBallIntersectionProperty X`.
* `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.hasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_hasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.hasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_hasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.hasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_hasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasFourBallIntersectionProperty`: extracted
  equivalences across arbitrary domain universes.
* `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.doubleDual`,
  `PaperLib.Analysis.Normed.L1Predual.IsL1Predual.of_doubleDual`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_doubleDual_iff`: invariance of `IsL1Predual`
  between a Banach space and its bidual `X**` (with downward descent `IsL1Predual.of_doubleDual`
  holding even without completeness of `X`).
* `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.isL1Predual`: inheritance of
  `IsL1Predual` by arbitrary (possibly non-closed) locally complemented subspaces of an
  $L_1$-predual Banach space.
* `PaperLib.Analysis.Normed.L1Predual.lp_isL1Predual_top`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_isL1Predual_top`: canonical $L_1$-predual instances for
  $\ell^\infty$ sequence spaces.
* `PaperLib.Analysis.Normed.L1Predual.real_hasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.real_hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.real_hasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.lindenstrauss_sharpness_euclidean_two`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_top_hyperplane_sharpness`: base-case and
  hypothesis-sharpness examples.

## Source correspondence

* —
  `PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae`,
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.isL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_doubleDual_iff`.
* —
  `PaperLib.Analysis.Normed.L1Predual.lindenstrauss_isL1Predual_tfae`.
* —
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_iff_hasFourBallIntersectionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.isL1Predual_doubleDual_iff`,
  `PaperLib.Analysis.Normed.L1Predual.IsLocallyComplemented.isL1Predual`,
  `PaperLib.Analysis.Normed.L1Predual.lp_isL1Predual_top`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_isL1Predual_top`.
* —
  `PaperLib.Analysis.Normed.L1Predual.real_hasCompactOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.real_hasFiniteDimExtensionProperty`,
  `PaperLib.Analysis.Normed.L1Predual.real_hasDoubleDualOperatorExtension`,
  `PaperLib.Analysis.Normed.L1Predual.lindenstrauss_sharpness_euclidean_two`,
  `PaperLib.Analysis.Normed.L1Predual.piLp_top_hyperplane_sharpness`.

## References

* J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
  Theorem 6.1, DOI: `10.1090/memo/0048`.
* J. Dixmier, *Sur un théorème de Banach*, Duke Math. J. **15** (1948), 1057–1071,
  DOI: `10.1215/s0012-7094-48-01595-6`.
* A. J. Lazar and J. Lindenstrauss, *Banach spaces whose duals are $L_1$ spaces and their
  representing matrices*, Acta Math. **126** (1971), 165–193, DOI: `10.1007/bf02392030`.
* H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer-Verlag, Berlin (1974), DOI: `10.1007/978-3-642-65762-7`.
* Å. Lima, *Intersection properties of balls and subspaces in Banach spaces*, Trans. Amer. Math.
  Soc. **227** (1977), 1–62, DOI: `10.1090/s0002-9947-1977-0430747-4`.
* J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer-Verlag, Berlin (1977),
  DOI: `10.1007/978-3-642-66557-8`.
* N. J. Kalton, *Locally complemented subspaces and $\mathcal{L}_p$-spaces for $0 < p < 1$*,
  Math. Nachr. **115** (1984), 71–97, DOI: `10.1002/mana.19841150107`.
* P. Harmand, D. Werner, and W. Werner, *M-Ideals in Banach Spaces and Banach Algebras*,
  Lecture Notes in Mathematics **1547**, Springer-Verlag, Berlin (1993),
  DOI: `10.1007/bfb0084355`.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory Metric
open scoped ENNReal

universe u v

namespace PaperLib.Analysis.Normed.L1Predual

section LindenstraussTheorem

/-- **Lindenstrauss's Characterization of $L_1$-Preduals.**

For any real Banach space `X : Type u` and any domain universe `v`, the following five
properties are equivalent:
1. `IsL1Predual X`: `StrongDual ℝ X` is linearly isometric to `Lp ℝ 1 μ` for some measure space.
2. `HasCompactOperatorExtension.{u, v} X`: every compact operator from a Banach space `Y : Type v`
   isometrically embedded into a Banach space `Z : Type v` extends with norm at most `(1 + ε) * ‖T‖`
   to a compact operator on `Z`.
3. `HasFiniteDimExtensionProperty.{u, v} X`: every bounded operator from a space `Z : Type v` of
   dimension at most `3` extends with norm at most `(1 + ε) * ‖T‖` to any superspace `V : Type v`
   with `finrank V = finrank Z + 1`.
4. `HasDoubleDualOperatorExtension.{u, v} X`: every bounded operator into `X**` extends with
   exact preservation of operator norm (`‖T_hat‖ = ‖T‖`).
5. `HasFourBallIntersectionProperty X`: every four pairwise intersecting closed balls in `X`
   have nonempty intersection.

Reference: J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964),
Theorem 6.1. -/
theorem lindenstrauss_isL1Predual_tfae (X : Type u)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    List.TFAE
      [IsL1Predual X,
       HasCompactOperatorExtension.{u, v} X,
       HasFiniteDimExtensionProperty.{u, v} X,
       HasDoubleDualOperatorExtension.{u, v} X,
       HasFourBallIntersectionProperty X] := by
  tfae_have 1 → 4 := isL1Predual_hasDoubleDualOperatorExtension
  tfae_have 4 → 2 := hasDoubleDualOperatorExtension_hasCompactOperatorExtension
  tfae_have 2 → 3 := fun h ↦ h.hasFiniteDimExtensionProperty
  tfae_have 3 → 1 := fun h ↦
    hasAlmostFourBallIntersectionProperty_isL1Predual X
      (hasFiniteDimExtensionProperty_hasAlmostFourBallIntersectionProperty h)
  tfae_have 4 → 5 := hasDoubleDualOperatorExtension_hasFourBallIntersectionProperty
  tfae_have 5 → 1 := fun h ↦
    hasAlmostFourBallIntersectionProperty_isL1Predual X
      (hasFourBallIntersectionProperty_hasAlmostFourBallIntersectionProperty h)
  tfae_finish

end LindenstraussTheorem

section Corollaries

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every $L_1$-predual Banach space admits `(1 + ε)`-extensions of compact operators across any
Banach-space domain universe `v`. -/
theorem IsL1Predual.hasCompactOperatorExtension [CompleteSpace X] (hX : IsL1Predual X) :
    HasCompactOperatorExtension.{u, v} X :=
  ((lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 2).mp hX

/-- A real Banach space with the `(1 + ε)`-compact operator extension property at domain universe
`v` is an $L_1$-predual. -/
theorem IsL1Predual.of_hasCompactOperatorExtension [CompleteSpace X]
    (hX : HasCompactOperatorExtension.{u, v} X) : IsL1Predual X :=
  ((lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 2).mpr hX

/-- Characterization of $L_1$-predual Banach spaces by `(1 + ε)`-extension of compact operators. -/
theorem isL1Predual_iff_hasCompactOperatorExtension [CompleteSpace X] :
    IsL1Predual X ↔ HasCompactOperatorExtension.{u, v} X :=
  (lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 2

/-- Every $L_1$-predual Banach space satisfies Lindenstrauss's finite-dimensional extension
property at any domain universe `v`. -/
theorem IsL1Predual.hasFiniteDimExtensionProperty [CompleteSpace X] (hX : IsL1Predual X) :
    HasFiniteDimExtensionProperty.{u, v} X :=
  ((lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 3).mp hX

/-- A real Banach space satisfying Lindenstrauss's finite-dimensional extension property at any
domain universe `v` is an $L_1$-predual. -/
theorem IsL1Predual.of_hasFiniteDimExtensionProperty [CompleteSpace X]
    (hX : HasFiniteDimExtensionProperty.{u, v} X) : IsL1Predual X :=
  ((lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 3).mpr hX

/-- Characterization of $L_1$-predual Banach spaces by Lindenstrauss's finite-dimensional
extension property. -/
theorem isL1Predual_iff_hasFiniteDimExtensionProperty [CompleteSpace X] :
    IsL1Predual X ↔ HasFiniteDimExtensionProperty.{u, v} X :=
  (lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 3

/-- Every $L_1$-predual Banach space admits norm-preserving extensions of bounded linear operators
into its bidual `X**`. -/
theorem IsL1Predual.hasDoubleDualOperatorExtension [CompleteSpace X] (hX : IsL1Predual X) :
    HasDoubleDualOperatorExtension.{u, v} X :=
  ((lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 4).mp hX

/-- If every bounded linear operator into `X**` admits a norm-preserving extension, then the Banach
space `X` is an $L_1$-predual. -/
theorem IsL1Predual.of_hasDoubleDualOperatorExtension [CompleteSpace X]
    (hX : HasDoubleDualOperatorExtension.{u, v} X) : IsL1Predual X :=
  ((lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 4).mpr hX

/-- Characterization of $L_1$-predual Banach spaces by norm-preserving extension of bounded linear
operators into the bidual `X**`. -/
theorem isL1Predual_iff_hasDoubleDualOperatorExtension [CompleteSpace X] :
    IsL1Predual X ↔ HasDoubleDualOperatorExtension.{u, v} X :=
  (lindenstrauss_isL1Predual_tfae.{u, v} X).out 1 4

/-- Every $L_1$-predual Banach space satisfies the 4-ball intersection property. -/
theorem IsL1Predual.hasFourBallIntersectionProperty [CompleteSpace X] (hX : IsL1Predual X) :
    HasFourBallIntersectionProperty X :=
  ((lindenstrauss_isL1Predual_tfae.{u, u} X).out 1 5).mp hX

/-- Every real Banach space satisfying the 4-ball intersection property is an $L_1$-predual. -/
theorem IsL1Predual.of_hasFourBallIntersectionProperty [CompleteSpace X]
    (hX : HasFourBallIntersectionProperty X) : IsL1Predual X :=
  ((lindenstrauss_isL1Predual_tfae.{u, u} X).out 1 5).mpr hX

/-- Characterization of $L_1$-predual Banach spaces by the 4-ball intersection property. -/
theorem isL1Predual_iff_hasFourBallIntersectionProperty [CompleteSpace X] :
    IsL1Predual X ↔ HasFourBallIntersectionProperty X :=
  (lindenstrauss_isL1Predual_tfae.{u, u} X).out 1 5

/-- The bidual `X**` of any $L_1$-predual Banach space `X` is an $L_1$-predual. -/
theorem IsL1Predual.doubleDual [CompleteSpace X] (hX : IsL1Predual X) :
    IsL1Predual (StrongDual ℝ (StrongDual ℝ X)) :=
  IsL1Predual.of_hasFiniteDimExtensionProperty.{u, u}
    (hX.hasDoubleDualOperatorExtension.{u, u}.hasFiniteDimExtensionProperty_doubleDual)

/-- Every locally complemented subspace `Y ≤ X` (even non-closed) of an $L_1$-predual Banach space
`X` is itself an $L_1$-predual. -/
theorem IsLocallyComplemented.isL1Predual [CompleteSpace X] {Y : Submodule ℝ X}
    (hY : IsLocallyComplemented Y) (hX : IsL1Predual X) : IsL1Predual Y := by
  have hfinX : HasFiniteDimExtensionProperty.{u, u} X :=
    hX.hasFiniteDimExtensionProperty
  have hfinY : HasFiniteDimExtensionProperty.{u, u} Y :=
    hY.hasFiniteDimExtensionProperty hfinX
  have hfinCl : HasFiniteDimExtensionProperty.{u, u} ↥Y.topologicalClosure :=
    hasFiniteDimExtensionProperty_topologicalClosure hfinY
  have hL1Cl : IsL1Predual ↥Y.topologicalClosure :=
    IsL1Predual.of_hasFiniteDimExtensionProperty hfinCl
  exact (isL1Predual_topologicalClosure_iff Y).mp hL1Cl

/-- Downward bidual descent: for *any* real normed space `X` (not necessarily complete), if its
bidual `X**` is an $L_1$-predual, then `X` is an $L_1$-predual (combining local complementation of
`X` in `X**` via the Principle of Local Reflexivity with `IsLocallyComplemented.isL1Predual`). -/
theorem IsL1Predual.of_doubleDual (hX : IsL1Predual (StrongDual ℝ (StrongDual ℝ X))) :
    IsL1Predual X := by
  let j : X →ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ X) := NormedSpace.inclusionInDoubleDualLi ℝ
  let Y : Submodule ℝ (StrongDual ℝ (StrongDual ℝ X)) := LinearMap.range j.toLinearMap
  have hY_loc : IsLocallyComplemented Y := isLocallyComplemented_range_inclusionInDoubleDual X
  have hY_L1 : IsL1Predual Y := hY_loc.isL1Predual hX
  exact (isL1Predual_iff_of_linearIsometryEquiv j.equivRange).mpr hY_L1

/-- A real Banach space `X` is an $L_1$-predual if and only if its bidual `X**` is an
$L_1$-predual. -/
theorem isL1Predual_doubleDual_iff [CompleteSpace X] :
    IsL1Predual X ↔ IsL1Predual (StrongDual ℝ (StrongDual ℝ X)) :=
  ⟨IsL1Predual.doubleDual, IsL1Predual.of_doubleDual⟩

end Corollaries

section SequenceSpaces

/-- Every real supremum sequence space `lp (fun _ : α ↦ ℝ) ⊤` ($\ell^\infty(\alpha)$) is an
$L_1$-predual. -/
theorem lp_isL1Predual_top (α : Type u) :
    IsL1Predual (lp (fun _ : α ↦ ℝ) ⊤) :=
  IsL1Predual.of_hasFourBallIntersectionProperty
    (lp_hasFourBallIntersectionProperty_top α)

/-- Every finite real supremum space `PiLp ∞ (fun _ : α ↦ ℝ)` ($\ell^\infty(\alpha)$) is an
$L_1$-predual. -/
theorem piLp_isL1Predual_top (α : Type u) [Fintype α] :
    IsL1Predual (PiLp ∞ (fun _ : α ↦ ℝ)) := by
  have _ : CompleteSpace (PiLp ∞ (fun _ : α ↦ ℝ)) := FiniteDimensional.completeSpace ℝ _
  exact IsL1Predual.of_hasFourBallIntersectionProperty
    (piLp_hasFourBallIntersectionProperty_top α)

end SequenceSpaces

section BaseCasesAndSharpness

private lemma real_isCompactOperator_of_strongDual {Z : Type v} [SeminormedAddCommGroup Z]
    [NormedSpace ℝ Z] (g : StrongDual ℝ Z) : IsCompactOperator g := by
  refine (isCompactOperator_iff_image_closedBall_subset_compact g.toLinearMap one_pos).mpr ?_
  refine ⟨closedBall (0 : ℝ) ‖g‖, isCompact_closedBall 0 ‖g‖, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_closedBall_zero_iff] at hz ⊢
  calc ‖g z‖
    _ ≤ ‖g‖ * ‖z‖ := g.le_opNorm z
    _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hz (norm_nonneg g)
    _ = ‖g‖ := mul_one _

/-- Base-case (under standard Lean axioms): `ℝ` satisfies `HasCompactOperatorExtension.{0, v} ℝ`
in every domain universe `v` by the Hahn--Banach theorem. -/
theorem real_hasCompactOperatorExtension :
    HasCompactOperatorExtension.{0, v} ℝ := by
  intro Y Z _ _ _ _ _ _ ι T _ ε hε
  let p : Submodule ℝ Z := LinearMap.range ι.toLinearMap
  let e : Y ≃ₗᵢ[ℝ] p := ι.equivRange
  let f : StrongDual ℝ p := T.comp e.symm.toLinearIsometry.toContinuousLinearMap
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq p f
  have hf_norm : ‖f‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w ↦ ?_
    calc ‖f w‖
      _ = ‖T (e.symm w)‖ := rfl
      _ ≤ ‖T‖ * ‖e.symm w‖ := T.le_opNorm _
      _ = ‖T‖ * ‖w‖ := by rw [e.symm.norm_map]
  refine ⟨g, real_isCompactOperator_of_strongDual g, ?_, ?_⟩
  · ext y
    have hy : g (⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ : p) =
        f ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ :=
      hg_ext ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩
    have hey : e.symm ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ = y := e.symm_apply_apply y
    change g (ι y) = T y
    rw [hy]
    dsimp only [f]
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hey]
  · calc ‖g‖
      _ = ‖f‖ := hg_norm
      _ ≤ ‖T‖ := hf_norm
      _ ≤ (1 + ε) * ‖T‖ := le_mul_of_one_le_left (norm_nonneg T) (by linarith)

/-- Base-case (under standard Lean axioms): `ℝ` satisfies `HasFiniteDimExtensionProperty.{0, v} ℝ`
in every domain universe `v` by the Hahn--Banach theorem. -/
theorem real_hasFiniteDimExtensionProperty :
    HasFiniteDimExtensionProperty.{0, v} ℝ :=
  real_hasCompactOperatorExtension.hasFiniteDimExtensionProperty

/-- Base-case (under standard Lean axioms): `ℝ` satisfies
`HasDoubleDualOperatorExtension.{0, v} ℝ` in every domain universe `v` by the Hahn--Banach
theorem and canonical reflexivity of `ℝ`. -/
theorem real_hasDoubleDualOperatorExtension :
    HasDoubleDualOperatorExtension.{0, v} ℝ := by
  let J := NormedSpace.inclusionInDoubleDualLi ℝ (E := ℝ)
  have hJ_surj : Function.Surjective J := by
    intro φ
    refine ⟨φ (ContinuousLinearMap.id ℝ ℝ), ?_⟩
    ext f
    have hf_eq : f = (f 1) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp
    calc
      J (φ (ContinuousLinearMap.id ℝ ℝ)) f = f (φ (ContinuousLinearMap.id ℝ ℝ)) := rfl
      _ = ((f 1) • ContinuousLinearMap.id ℝ ℝ) (φ (ContinuousLinearMap.id ℝ ℝ)) := by
        rw [← hf_eq]
      _ = f 1 * φ (ContinuousLinearMap.id ℝ ℝ) := by simp [smul_eq_mul]
      _ = φ ((f 1) • ContinuousLinearMap.id ℝ ℝ) := by rw [map_smul, smul_eq_mul, mul_comm]
      _ = φ f := by rw [← hf_eq]
  let e : ℝ ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ ℝ) :=
    LinearIsometryEquiv.ofSurjective J hJ_surj
  intro Y Z _ _ _ _ _ _ ι T
  let p : Submodule ℝ Z := LinearMap.range ι.toLinearMap
  let eY : Y ≃ₗᵢ[ℝ] p := ι.equivRange
  let invE : StrongDual ℝ (StrongDual ℝ ℝ) →L[ℝ] ℝ :=
    e.symm.toLinearIsometry.toContinuousLinearMap
  let toE : ℝ →L[ℝ] StrongDual ℝ (StrongDual ℝ ℝ) :=
    e.toLinearIsometry.toContinuousLinearMap
  let invY : p →L[ℝ] Y := eY.symm.toLinearIsometry.toContinuousLinearMap
  let S : StrongDual ℝ p := (invE.comp T).comp invY
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq p S
  let T_hat : Z →L[ℝ] StrongDual ℝ (StrongDual ℝ ℝ) := toE.comp g
  refine ⟨T_hat, ?_, ?_⟩
  · ext y f
    have hy : g (⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ : p) =
        S ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ :=
      hg_ext ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩
    have hey : eY.symm ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ = y := eY.symm_apply_apply y
    change e (g (ι y)) f = T y f
    have hS : S ⟨ι y, LinearMap.mem_range_self ι.toLinearMap y⟩ = e.symm (T y) := by
      dsimp only [S]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, hey]
    rw [hy, hS, e.apply_symm_apply]
  · have hT_hat : ‖T_hat‖ = ‖g‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg g) fun z ↦ ?_
        change ‖e (g z)‖ ≤ ‖g‖ * ‖z‖
        rw [e.norm_map]
        exact g.le_opNorm z
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T_hat) fun z ↦ ?_
        calc ‖g z‖
          _ = ‖e (g z)‖ := (e.norm_map _).symm
          _ = ‖T_hat z‖ := rfl
          _ ≤ ‖T_hat‖ * ‖z‖ := T_hat.le_opNorm z
    have hS_norm : ‖S‖ = ‖T‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun w ↦ ?_
        change ‖e.symm (T (eY.symm w))‖ ≤ ‖T‖ * ‖w‖
        rw [e.symm.norm_map]
        simpa only [eY.symm.norm_map] using T.le_opNorm (eY.symm w)
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun y ↦ ?_
        calc ‖T y‖
          _ = ‖e.symm (T (eY.symm (eY y)))‖ := by rw [eY.symm_apply_apply, e.symm.norm_map]
          _ = ‖S (eY y)‖ := rfl
          _ ≤ ‖S‖ * ‖eY y‖ := S.le_opNorm (eY y)
          _ = ‖S‖ * ‖y‖ := by rw [eY.norm_map]
    rw [hT_hat, hg_norm, hS_norm]

/- All five clauses of `lindenstrauss_isL1Predual_tfae` hold simultaneously on `ℝ` (in every
domain universe `v`) under standard Lean axioms. -/
example :
    IsL1Predual ℝ ∧
      HasCompactOperatorExtension.{0, v} ℝ ∧
      HasFiniteDimExtensionProperty.{0, v} ℝ ∧
      HasDoubleDualOperatorExtension.{0, v} ℝ ∧
      HasFourBallIntersectionProperty ℝ :=
  ⟨real_isL1Predual, real_hasCompactOperatorExtension,
    real_hasFiniteDimExtensionProperty,
    real_hasDoubleDualOperatorExtension,
    real_hasFourBallIntersectionProperty⟩

/-- Sharpness/negative example (under standard Lean axioms): `EuclideanSpace ℝ (Fin 2)`
simultaneously fails `IsL1Predual` and `HasFourBallIntersectionProperty`. -/
theorem lindenstrauss_sharpness_euclidean_two :
    ¬ IsL1Predual (EuclideanSpace ℝ (Fin 2)) ∧
      ¬ HasFourBallIntersectionProperty (EuclideanSpace ℝ (Fin 2)) :=
  ⟨not_isL1Predual_euclidean_two, not_hasFourBallIntersectionProperty_euclidean_two⟩

/-- Sharpness example (under standard Lean axioms) for subspace inheritance:
`PiLp ∞ (fun _ : Fin 3 ↦ ℝ)` satisfies the 4-ball intersection property, yet its closed zero-sum
hyperplane fails it when local complementation is omitted. -/
theorem piLp_top_hyperplane_sharpness :
    let φ_base : (Fin 3 → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ x 0 + x 1 + x 2
        map_add' := fun x y ↦ by dsimp; ring
        map_smul' := fun r x ↦ by dsimp; ring }
    let H : Submodule ℝ (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) :=
      LinearMap.ker (φ_base.comp (WithLp.linearEquiv ∞ ℝ (Fin 3 → ℝ)).toLinearMap)
    HasFourBallIntersectionProperty (PiLp ∞ (fun _ : Fin 3 ↦ ℝ)) ∧
      Nontrivial H ∧ ¬ HasFourBallIntersectionProperty H :=
  ⟨piLp_hasFourBallIntersectionProperty_top (Fin 3),
    not_hasFourBallIntersectionProperty_ker_sum_piLp_top.1,
    not_hasFourBallIntersectionProperty_ker_sum_piLp_top.2⟩

end BaseCasesAndSharpness

end PaperLib.Analysis.Normed.L1Predual

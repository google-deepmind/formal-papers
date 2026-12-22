module

public import PaperLib.Algebra.Group.GroupPolynomial
public import PaperLib.Analysis.FunctionalEquation.CauchyDifference
public import PaperLib.Analysis.FunctionalEquation.Quadratic

import PaperLib.Algebra.Group.DjokovicPolynomial
import Mathlib.Algebra.Module.Injective
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Cauchy Additive Maps, Jordan--von Neumann Parallelogram Maps, and Degree-$\le 2$ Group Polynomials

This module develops Cauchy additive maps, Jordan--von Neumann parallelogram-law maps (factored onto
the canonical predicate `FunctionalEquation.IsQuadraticMap` from
`PaperLib.Analysis.FunctionalEquation.Quadratic`), their relationship to canonical group polynomials
(`GroupPolynomial.IsGroupPolynomialOfDegLe`, `GroupPolynomial.IsGroupPolynomial`,
`GroupPolynomial.groupPolynomialDegree`, and
`PaperLib.GroupPolynomial.IsGeneralizedPolynomialOfDegLe` from
`PaperLib.Algebra.Group.DjokovicPolynomial`), and subgroup extensions of parallelogram-law maps
into $\mathbb{Q}$-modules, proved under standard Lean axioms:

1. **Cauchy additive maps (`FiniteDifference.IsCauchyAdditive`)**:
   additive maps $l : X \to Y$ satisfy $l(0) = 0$, $l(-x) = -l(x)$, $l(m \cdot x) = m \cdot l(x)$,
   `GroupPolynomial.IsGroupPolynomialOfDegLe 1 l`, and the degree dichotomy
   $l = 0 \lor \mathrm{groupPolynomialDegree}(l) = 1$.
2. **Sharpness of $\mathbb{Q}$-divisibility over $\mathbb{Z}$ (`FiniteDifference.intChooseTwo`)**:
   the integer binomial map $x \mapsto x(x - 1)/2$ on $\mathbb{Z}$ satisfies
   `GroupPolynomial.IsGroupPolynomialOfDegLe 2 intChooseTwo` yet admits no representation
   $C_2(0) + l(x) + B(x, x)$ with $l$ Cauchy additive and $B$ biadditive over $\mathbb{Z}$.
3. **Jordan--von Neumann parallelogram maps (`FiniteDifference.IsParallelogramLaw`)**:
   maps $P : X \to Y$ satisfying $P(x + y) + P(x - y) = 2 \cdot (P(x) + P(y))$ (defined via
   `FunctionalEquation.IsQuadraticMap`) satisfy $(\Delta_h^2 P)(x) = 2 \cdot P(h)$ and
   `GroupPolynomial.IsGroupPolynomialOfDegLe 2 P`; into a $\mathbb{Q}$-module $Y$, they coincide
   with diagonals $x \mapsto B(x, x)$ of symmetric biadditive maps, satisfy $P(0) = 0$,
   $P(-x) = P(x)$, $P(m \cdot x) = m^2 \cdot P(x)$, and the dichotomy
   $P = 0 \lor \mathrm{groupPolynomialDegree}(P) = 2$, and extend from any subgroup $G \le X$
   to $X$.
4. **Degree-$\le 2$ group polynomial decomposition
   (`FiniteDifference.isGroupPolynomialOfDegLe_two_iff`)**:
   into a $\mathbb{Q}$-module $Y$, `GroupPolynomial.IsGroupPolynomialOfDegLe 2 T` holds if and only
   if $T(x) = P(x) + l(x) + r$ for a parallelogram-law map $P$, a Cauchy additive map $l$, and a
   constant $r \in Y$.

## Main declarations

* `FiniteDifference.IsCauchyAdditive`,
  `FiniteDifference.IsCauchyAdditive.isGroupPolynomialOfDegLe_one`,
  `FiniteDifference.IsCauchyAdditive.eq_zero_or_groupPolynomialDegree_eq_one`: Cauchy additive
  maps and their degree-`1` dichotomy.
* `FiniteDifference.intChooseTwo`, `FiniteDifference.isGroupPolynomialOfDegLe_two_intChooseTwo`,
  `FiniteDifference.not_exists_int_biadditive_intChooseTwo`: integer sharpness witness on `ℤ`.
* `FiniteDifference.IsParallelogramLaw`, `FiniteDifference.IsParallelogramLaw.fwdDiff_two_eq`,
  `FiniteDifference.IsParallelogramLaw.isGroupPolynomialOfDegLe_two`,
  `FiniteDifference.isParallelogramLaw_iff_exists_symm_biadditive`,
  `FiniteDifference.IsParallelogramLaw.eq_zero_or_groupPolynomialDegree_eq_two`: parallelogram-law
  maps, biadditive diagonal representation, and degree-`2` dichotomy.
* `FiniteDifference.exists_isParallelogramLaw_extends`: subgroup extension of parallelogram-law maps
  into `ℚ`-modules via Baer's criterion `Module.Baer ℤ`.
* `FiniteDifference.isGroupPolynomialOfDegLe_two_iff`,
  `FiniteDifference.exists_parallelogram_cauchy_of_groupPolynomialDegree_le_two`: decomposition of
  group polynomials of degree `≤ 2` into parallelogram, Cauchy additive, and constant terms.

## References

* G. M. Feldman, *Solution of the Kac--Bernstein functional equation on Abelian groups in the
  class of positive functions*, arXiv:2102.01592 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped fwdDiff

namespace FiniteDifference

section CauchyAdditive

variable {X Y : Type*} [AddCommMonoid X] [AddCommGroup Y] {l : X → Y}

/-- A map `l : X → Y` satisfies Cauchy's functional equation if `l (x + y) = l x + l y`. -/
@[expose]
def IsCauchyAdditive (l : X → Y) : Prop :=
  ∀ x y : X, l (x + y) = l x + l y

/-- Definitional expansion of `IsCauchyAdditive`. -/
theorem isCauchyAdditive_def (l : X → Y) :
    IsCauchyAdditive l = (∀ x y : X, l (x + y) = l x + l y) :=
  rfl

/-- Logical characterization of `IsCauchyAdditive`. -/
@[simp, grind =]
theorem isCauchyAdditive_iff :
    IsCauchyAdditive l ↔ ∀ x y : X, l (x + y) = l x + l y :=
  Iff.rfl

/-- Every Cauchy additive map sends `0` to `0`. -/
theorem IsCauchyAdditive.apply_zero (hl : IsCauchyAdditive l) : l 0 = 0 := by
  have h := hl 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

private def toAddMonoidHomOfCauchy (hl : IsCauchyAdditive l) : X →+ Y where
  toFun := l
  map_zero' := hl.apply_zero
  map_add' := hl

/-- `ℕ`-homogeneity of a Cauchy additive map. -/
theorem IsCauchyAdditive.map_nsmul (hl : IsCauchyAdditive l) (m : ℕ) (x : X) :
    l (m • x) = m • l x :=
  _root_.map_nsmul (toAddMonoidHomOfCauchy hl) m x

/-- Every Cauchy additive map is a group polynomial of degree at most `1`. -/
theorem IsCauchyAdditive.isGroupPolynomialOfDegLe_one (hl : IsCauchyAdditive l) :
    GroupPolynomial.IsGroupPolynomialOfDegLe 1 l := by
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_succ_iff]
  intro h₁
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff]
  intro h₂
  ext x
  simp only [fwdDiff_apply, Pi.zero_apply]
  rw [hl, hl, hl]
  abel

/-- Every Cauchy additive map is a group polynomial. -/
theorem IsCauchyAdditive.isGroupPolynomial (hl : IsCauchyAdditive l) :
    GroupPolynomial.IsGroupPolynomial l :=
  hl.isGroupPolynomialOfDegLe_one.isGroupPolynomial

/-- Degree dichotomy for Cauchy additive maps:
`l = 0 ∨ GroupPolynomial.groupPolynomialDegree l = 1`. -/
theorem IsCauchyAdditive.eq_zero_or_groupPolynomialDegree_eq_one (hl : IsCauchyAdditive l) :
    l = 0 ∨ GroupPolynomial.groupPolynomialDegree l = 1 := by
  by_cases hl0 : l = 0
  · exact Or.inl hl0
  · refine Or.inr (le_antisymm hl.isGroupPolynomialOfDegLe_one.groupPolynomialDegree_le ?_)
    by_contra hlt
    have hdeg0 : GroupPolynomial.IsGroupPolynomialOfDegLe 0 l :=
      hl.isGroupPolynomial.groupPolynomialDegree_le_iff.mp (by omega)
    exact hl0 (funext fun x ↦ by
      have h0 := congr_fun (GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff.mp hdeg0 x) 0
      simp only [fwdDiff_apply, zero_add, Pi.zero_apply] at h0
      exact (sub_eq_zero.mp h0).trans hl.apply_zero)

end CauchyAdditive

section CauchyAdditiveGroup

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {l : X → Y}

/-- Oddness of a Cauchy additive map on an additive group. -/
theorem IsCauchyAdditive.map_neg (hl : IsCauchyAdditive l) (x : X) : l (-x) = -l x :=
  _root_.map_neg (toAddMonoidHomOfCauchy hl) x

/-- Subtraction preservation of a Cauchy additive map on an additive group. -/
theorem IsCauchyAdditive.map_sub (hl : IsCauchyAdditive l) (x y : X) : l (x - y) = l x - l y :=
  _root_.map_sub (toAddMonoidHomOfCauchy hl) x y

/-- `ℤ`-homogeneity of a Cauchy additive map on an additive group. -/
theorem IsCauchyAdditive.map_zsmul (hl : IsCauchyAdditive l) (m : ℤ) (x : X) :
    l (m • x) = m • l x :=
  _root_.map_zsmul (toAddMonoidHomOfCauchy hl) m x

end CauchyAdditiveGroup

section IntSharpness

/-- Integer binomial polynomial `x ↦ x * (x - 1) / 2` on `ℤ`. -/
@[expose]
def intChooseTwo (x : ℤ) : ℤ :=
  x * (x - 1) / 2

/-- Definitional expansion of `intChooseTwo`. -/
theorem intChooseTwo_def (x : ℤ) : intChooseTwo x = x * (x - 1) / 2 :=
  rfl

/-- Exact doubling identity `2 * intChooseTwo x = x * (x - 1)` for every `x : ℤ`. -/
theorem two_mul_intChooseTwo (x : ℤ) : 2 * intChooseTwo x = x * (x - 1) := by
  rcases Int.even_or_odd x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [intChooseTwo_def, show (k + k) * (k + k - 1) = 2 * (k * (2 * k - 1)) by ring]
    omega
  · rw [intChooseTwo_def, show (2 * k + 1) * (2 * k + 1 - 1) = 2 * ((2 * k + 1) * k) by ring]
    omega

@[simp]
theorem intChooseTwo_zero : intChooseTwo 0 = 0 := by decide

@[simp]
theorem intChooseTwo_one : intChooseTwo 1 = 0 := by decide

@[simp]
theorem intChooseTwo_neg_one : intChooseTwo (-1) = 1 := by decide

/-- `intChooseTwo` is a group polynomial of degree at most `2` on `ℤ`. -/
theorem isGroupPolynomialOfDegLe_two_intChooseTwo :
    GroupPolynomial.IsGroupPolynomialOfDegLe 2 intChooseTwo := by
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_succ_iff]
  intro h₁
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_succ_iff]
  intro h₂
  rw [GroupPolynomial.isGroupPolynomialOfDegLe_zero_iff]
  intro h₃
  ext x
  apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
  simp only [fwdDiff_apply, Pi.zero_apply, mul_sub, mul_add, mul_zero, two_mul_intChooseTwo]
  ring

/-- **Sharpness of `ℚ`-divisibility in Djoković's representation**: `intChooseTwo` has degree `≤ 2`
over `ℤ`, yet admits no representation `intChooseTwo 0 + l x + B x x` over `ℤ`. -/
theorem not_exists_int_biadditive_intChooseTwo : ¬ ∃ (l : ℤ → ℤ) (B : ℤ → ℤ → ℤ),
    IsCauchyAdditive l ∧ Function.IsBiadditive B ∧
      ∀ x : ℤ, intChooseTwo x = intChooseTwo 0 + l x + B x x := by
  rintro ⟨l, B, hl, ⟨hB1, hB2⟩, heq⟩
  have hB0_l : ∀ y : ℤ, B 0 y = 0 := fun y ↦
    add_left_cancel ((zero_add (0 : ℤ) ▸ hB1 0 0 y).symm.trans (add_zero _).symm)
  have hB0_r : ∀ x : ℤ, B x 0 = 0 := fun x ↦
    add_left_cancel ((zero_add (0 : ℤ) ▸ hB2 x 0 0).symm.trans (add_zero _).symm)
  have hBl := hB1 (-1) 1 1
  rw [neg_add_cancel, hB0_l] at hBl
  have hBr := hB2 (-1) (-1) 1
  rw [neg_add_cancel, hB0_r] at hBr
  have h1 := heq 1
  have hm1 := heq (-1)
  rw [intChooseTwo_one, intChooseTwo_zero] at h1
  rw [intChooseTwo_neg_one, intChooseTwo_zero, hl.map_neg] at hm1
  omega

end IntSharpness

section ParallelogramLaw

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {P : X → Y}

/-- `P : X → Y` satisfies the Jordan--von Neumann parallelogram law if
`P (x + y) + P (x - y) = 2 • (P x + P y)` for all `x, y : X`
(factored onto the canonical predicate `FunctionalEquation.IsQuadraticMap`). -/
@[expose]
def IsParallelogramLaw (P : X → Y) : Prop :=
  FunctionalEquation.IsQuadraticMap P

/-- Definitional expansion of `IsParallelogramLaw`. -/
theorem isParallelogramLaw_def (P : X → Y) :
    IsParallelogramLaw P = (∀ x y : X, P (x + y) + P (x - y) = 2 • (P x + P y)) :=
  propext (by simp only [IsParallelogramLaw, FunctionalEquation.isQuadraticMap_iff, nsmul_add])

/-- Logical characterization of `IsParallelogramLaw`. -/
@[simp, grind =]
theorem isParallelogramLaw_iff :
    IsParallelogramLaw P ↔ ∀ x y : X, P (x + y) + P (x - y) = 2 • (P x + P y) := by
  simp only [IsParallelogramLaw, FunctionalEquation.isQuadraticMap_iff, nsmul_add]

/-- Every second forward difference `(fwdDiff h)^[2] P x` equals `2 • P h`. -/
theorem IsParallelogramLaw.fwdDiff_two_eq (hP : IsParallelogramLaw P) (h x : X) :
    Δ_[h]^[2] P x = 2 • P h := by
  have hp := hP (x + h) h
  rw [add_sub_cancel_right] at hp
  change (P (x + h + h) - P (x + h)) - (P (x + h) - P x) = 2 • P h
  rw [show (P (x + h + h) - P (x + h)) - (P (x + h) - P x) =
    (P (x + h + h) + P x) - 2 • P (x + h) by rw [two_nsmul]; abel,
    hp, add_sub_cancel_left]

end ParallelogramLaw

section ParallelogramLawRat

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Module ℚ Y] {P T : X → Y}

/-- Into a `ℚ`-module, `P 0 = 0` for every parallelogram-law map `P`. -/
theorem IsParallelogramLaw.apply_zero (hP : IsParallelogramLaw P) : P 0 = 0 :=
  FunctionalEquation.IsQuadraticMap.map_zero hP

/-- Evenness `P (-x) = P x` of a parallelogram-law map into a `ℚ`-module. -/
theorem IsParallelogramLaw.map_neg (hP : IsParallelogramLaw P) (x : X) : P (-x) = P x := by
  simpa using FunctionalEquation.IsQuadraticMap.map_zsmul hP (-1) x

/-- Doubling homogeneity `P (2 • x) = 4 • P x` into a `ℚ`-module. -/
theorem IsParallelogramLaw.map_two_nsmul (hP : IsParallelogramLaw P) (x : X) :
    P (2 • x) = 4 • P x :=
  FunctionalEquation.IsQuadraticMap.map_two_nsmul hP x

/-- Every parallelogram-law map into a `ℚ`-module is a group polynomial of degree at most `2`. -/
theorem IsParallelogramLaw.isGroupPolynomialOfDegLe_two (hP : IsParallelogramLaw P) :
    GroupPolynomial.IsGroupPolynomialOfDegLe 2 P :=
  PaperLib.GroupPolynomial.isGroupPolynomialOfDegLe_of_forall_fwdDiff_iter_eq_zero fun x h ↦ by
    rw [show (2 + 1 : ℕ) = 1 + 2 by rfl, Function.iterate_add_apply,
      show Δ_[h]^[2] P = fun _ ↦ 2 • P h from funext (hP.fwdDiff_two_eq h),
      Function.iterate_one, fwdDiff_const]

/-- Every parallelogram-law map into a `ℚ`-module is a group polynomial. -/
theorem IsParallelogramLaw.isGroupPolynomial (hP : IsParallelogramLaw P) :
    GroupPolynomial.IsGroupPolynomial P :=
  hP.isGroupPolynomialOfDegLe_two.isGroupPolynomial

/-- **Jordan--von Neumann Biadditive Representation**: into a `ℚ`-module, `IsParallelogramLaw P`
holds iff `P x = B x x` for a symmetric biadditive map `B : X → X → Y`. -/
theorem isParallelogramLaw_iff_exists_symm_biadditive :
    IsParallelogramLaw P ↔ ∃ B : X → X → Y, (∀ x y : X, B x y = B y x) ∧
      Function.IsBiadditive B ∧ ∀ x : X, P x = B x x := by
  refine ⟨fun hP ↦ ?_, fun ⟨B, _, hB, hPB⟩ ↦ ?_⟩
  · obtain ⟨A, hAsymm, hAdiag⟩ :=
      FunctionalEquation.IsQuadraticMap.exists_symmetric_biadditive hP
    exact ⟨fun x y ↦ A x y, hAsymm,
      ⟨fun x₁ x₂ y ↦ by simp [map_add], fun x y₁ y₂ ↦ map_add (A x) y₁ y₂⟩,
      fun x ↦ (hAdiag x).symm⟩
  · let A : X →+ X →+ Y :=
      AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ B x y) (hB.2 x))
        fun x₁ x₂ ↦ by ext y; exact hB.1 x₁ x₂ y
    exact FunctionalEquation.isQuadraticMap_of_biadditive (A := A) fun x ↦ (hPB x).symm

/-- Quadratic `ℤ`-homogeneity `P (m • x) = (m ^ 2) • P x` into a `ℚ`-module. -/
theorem IsParallelogramLaw.map_zsmul (hP : IsParallelogramLaw P) (m : ℤ) (x : X) :
    P (m • x) = (m ^ 2) • P x :=
  FunctionalEquation.IsQuadraticMap.map_zsmul hP m x

/-- Degree dichotomy for parallelogram-law maps into a `ℚ`-module: `P = 0` or `deg = 2`. -/
theorem IsParallelogramLaw.eq_zero_or_groupPolynomialDegree_eq_two (hP : IsParallelogramLaw P) :
    P = 0 ∨ GroupPolynomial.groupPolynomialDegree P = 2 := by
  by_cases hP0 : P = 0
  · exact Or.inl hP0
  · refine Or.inr (le_antisymm hP.isGroupPolynomialOfDegLe_two.groupPolynomialDegree_le ?_)
    by_contra hlt
    have hdeg1 : GroupPolynomial.IsGroupPolynomialOfDegLe 1 P :=
      hP.isGroupPolynomial.groupPolynomialDegree_le_iff.mp (by omega)
    apply hP0
    ext x
    have h0 := hdeg1.fwdDiff_iter_apply_eq_zero 0 x
    rw [hP.fwdDiff_two_eq, ← Nat.cast_smul_eq_nsmul ℚ 2, Nat.cast_ofNat] at h0
    exact (smul_eq_zero.mp h0).resolve_left (by norm_num)

private lemma baer_int_of_ratModule {M : Type*} [AddCommGroup M] [Module ℚ M] :
    Module.Baer ℤ M := fun I g ↦ by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | hm := eq_or_ne m 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  let gm : M := g ⟨m, Submodule.subset_span (Set.mem_singleton m)⟩
  refine ⟨LinearMap.toSpanSingleton ℤ M ((m : ℚ)⁻¹ • gm), fun n hn ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hn with ⟨k, rfl⟩
  rw [map_zsmul, LinearMap.toSpanSingleton_apply, ← Int.cast_smul_eq_zsmul ℚ m,
    smul_inv_smul₀ (Int.cast_ne_zero.mpr hm), ← map_zsmul g, SetLike.mk_smul_mk]

/-- **Subgroup Extension of Parallelogram-Law Maps**: every parallelogram-law map `P₀ : G → Y`
from `G : AddSubgroup X` into a `ℚ`-module `Y` extends to `P : X → Y` satisfying the law. -/
theorem exists_isParallelogramLaw_extends (G : AddSubgroup X) {P₀ : G → Y}
    (hP₀ : IsParallelogramLaw P₀) : ∃ P : X → Y, IsParallelogramLaw P ∧ ∀ g : G, P g = P₀ g := by
  obtain ⟨Φ₀, _, hP₀Φ⟩ := FunctionalEquation.IsQuadraticMap.exists_symmetric_biadditive hP₀
  obtain ⟨Φ₁, hΦ₁⟩ := (baer_int_of_ratModule (M := G →+ Y)).extension_property_addMonoidHom
    G.subtype G.subtype_injective Φ₀
  obtain ⟨Ψ₂, hΨ₂⟩ := (baer_int_of_ratModule (M := X →+ Y)).extension_property_addMonoidHom
    G.subtype G.subtype_injective Φ₁.flip
  refine ⟨fun x ↦ Ψ₂ x x, FunctionalEquation.isQuadraticMap_of_biadditive (A := Ψ₂) fun _ ↦ rfl,
    fun g ↦ ?_⟩
  have hext₂ := DFunLike.congr_fun (DFunLike.congr_fun hΨ₂ g) (g : X)
  have hext₁ := DFunLike.congr_fun (DFunLike.congr_fun hΦ₁ g) g
  change Ψ₂ (g : X) (g : X) = Φ₁ (g : X) g at hext₂
  change Φ₁ (g : X) g = Φ₀ g g at hext₁
  dsimp only
  rw [hext₂, hext₁, hP₀Φ g]

/-- **Degree-`≤ 2` Group Polynomial Decomposition**: into a `ℚ`-module, `T` has group polynomial
degree `≤ 2` iff `T x = P x + l x + r` with `IsParallelogramLaw P` and `IsCauchyAdditive l`. -/
theorem isGroupPolynomialOfDegLe_two_iff :
    GroupPolynomial.IsGroupPolynomialOfDegLe 2 T ↔ ∃ (P l : X → Y) (r : Y),
      IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ ∀ x : X, T x = P x + l x + r := by
  refine ⟨fun hT ↦ ?_, fun ⟨P, l, r, hP, hl, hTeq⟩ ↦ ?_⟩
  · obtain ⟨a₀, a, _, hTeq⟩ :=
      PaperLib.GroupPolynomial.IsGroupPolynomialOfDegLe.isGeneralizedPolynomialOfDegLe hT
    have hc : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ match i with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
      | ⟨n + 2, h⟩ => absurd h (by omega)
    let A : X →+ X →+ Y :=
      AddMonoidHom.mk' (fun x ↦ AddMonoidHom.mk' (fun y ↦ a 1 ![x, y]) fun y₁ y₂ ↦ by
        have hu : ∀ z : X, (![x, z] : Fin 2 → X) = Function.update ![x, 0] 1 z := fun z ↦ by
          ext i; rcases hc i with rfl | rfl <;> rfl
        rw [hu (y₁ + y₂), hu y₁, hu y₂, (a 1).map_update_add]) fun x₁ x₂ ↦ by
        ext y
        have hu : ∀ z : X, (![z, y] : Fin 2 → X) = Function.update ![0, y] 0 z := fun z ↦ by
          ext i; rcases hc i with rfl | rfl <;> rfl
        change a 1 ![x₁ + x₂, y] = a 1 ![x₁, y] + a 1 ![x₂, y]
        rw [hu (x₁ + x₂), hu x₁, hu x₂, (a 1).map_update_add]
    have hP : IsParallelogramLaw (a 1).evalDiag :=
      FunctionalEquation.isQuadraticMap_of_biadditive (A := A) fun x ↦ by
        rw [MultilinearMap.evalDiag_apply]
        change a 1 ![x, x] = a 1 (fun _ ↦ x)
        congr 1
        ext i
        rcases hc i with rfl | rfl <;> rfl
    have hl : IsCauchyAdditive (a 0).evalDiag := fun x y ↦ by
      have harg : ∀ z : X, (fun _ : Fin ((0 : Fin 2).val + 1) ↦ z) =
          Function.update (0 : Fin ((0 : Fin 2).val + 1) → X) 0 z :=
        fun z ↦ by ext i; rw [Fin.eq_zero i]; simp
      change (a 0) (fun _ ↦ x + y) = (a 0) (fun _ ↦ x) + (a 0) (fun _ ↦ y)
      rw [harg (x + y), harg x, harg y, (a 0).map_update_add]
    refine ⟨(a 1).evalDiag, (a 0).evalDiag, a₀, hP, hl, fun x ↦ ?_⟩
    rw [hTeq x, Fin.sum_univ_two]
    abel
  · rw [show T = P + l + fun _ ↦ r from funext hTeq]
    exact (hP.isGroupPolynomialOfDegLe_two.add
      (hl.isGroupPolynomialOfDegLe_one.mono (by omega))).add
        (GroupPolynomial.isGroupPolynomialOfDegLe_const 2 r)

/-- Any group polynomial `T : X → Y` with `GroupPolynomial.groupPolynomialDegree T ≤ 2` into a
`ℚ`-module decomposes into a parallelogram-law term, a Cauchy additive term, and a constant. -/
theorem exists_parallelogram_cauchy_of_groupPolynomialDegree_le_two
    (hT : GroupPolynomial.IsGroupPolynomial T)
    (hdeg : GroupPolynomial.groupPolynomialDegree T ≤ 2) :
    ∃ (P l : X → Y) (r : Y),
      IsParallelogramLaw P ∧ IsCauchyAdditive l ∧ ∀ x : X, T x = P x + l x + r :=
  isGroupPolynomialOfDegLe_two_iff.mp (hT.groupPolynomialDegree_le_iff.mp hdeg)

end ParallelogramLawRat

end FiniteDifference

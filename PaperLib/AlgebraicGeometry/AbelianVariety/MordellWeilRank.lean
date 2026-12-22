module

public import PaperLib.AlgebraicGeometry.AbelianVariety.MordellWeil

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
import TauCeti.GroupTheory.Index.NSmul

/-!
# Mordell–Weil Rank, Kummer Galois Cocycles, and Structural Corollaries

This module defines the Mordell–Weil rank `mordellWeilRank A := Module.finrank ℤ (RationalPoints A)`
of an abelian variety `A` over an arbitrary field `K`, establishes its (under standard Lean axioms)
algebraic and
geometric invariance properties (isomorphism invariance, vanishing for finite point groups,
dimension-`0` varieties, and finite base fields, identification with `W.toAffine.Point` for elliptic
Weierstrass curves, additivity on products, isogeny invariance for finitely generated point groups,
and characterization via free `ℤ^R` embeddings), constructs the canonical base-change homomorphism
`RationalPoints.baseChangeMap : A(K) →+ A_L(L)` and proves its injectivity, develops the (Lean with
standard axioms) Kummer Galois cocycle homomorphism `kummerHom` and relative algebraic closure
descent
`IsRelativelyAlgClosed`, and derives the full suite of structural consequences of the Mordell–Weil
theorem `mordellWeil_fg` over number fields.

## Main declarations

In `namespace TauCeti.AlgebraicGeometry.AbelianVariety`:

* `mordellWeilRank`, `mordellWeilRank_ofIso`, `mordellWeilRank_eq_zero_of_finite`,
  `mordellWeilRank_eq_zero_of_dim_eq_zero`, `mordellWeilRank_eq_zero_of_finiteField`,
  `mordellWeilRank_toAbelianVariety`, `mordellWeilRank_prod_of_fg`,
  `mordellWeilRank_eq_of_isIsogeny_of_fg`, `le_mordellWeilRank_of_injective_fin_int`,
  `exists_injective_fin_int_iff_le_mordellWeilRank_of_fg`, `finite_torsion_of_fg`,
  `nonempty_addEquiv_fin_mordellWeilRank_prod_torsion_of_fg`,
  `mordellWeilRank_eq_zero_iff_finite_of_fg`, `mordellWeilRank_pos_iff_infinite_of_fg`,
  `countable_rationalPoints_of_fg`, `natCard_quotient_range_mulBy_eq_of_fg`,
  `IsIsogeny.finite_ker_rationalPointsMap_of_fg`,
  `IsIsogeny.finite_quotient_range_rationalPointsMap_of_fg`, and
  `mordellWeilRank_le_baseChange_of_fg`: proved under standard Lean axioms, Mordell–Weil rank API,
  free-embedding characterization, and finite-generation
  structural consequences.
* `RationalPoints.baseChangeMap` and `RationalPoints.baseChangeMap_injective`:
  the canonical injective base-change homomorphism `A(K) →+ (A.baseChange L)(L)`.
* `IsIndivisibleBy`, `IsIndivisible`, `stabilizer_eq_of_isCoprime_zsmul`, `kummerHom`,
  `kummerHom_eq_one_iff`, and `kummerHom_injective_of_stabilizer_eq_bot`:
  indivisible points, Bézout stabilizer equality, and the Kummer Galois cocycle homomorphism on an
  arbitrary additive `G`-module, with concrete nontrivial witnesses on `ℤ` and `ℤ × ZMod 2`.
* `IsRelativelyAlgClosed`, `galois_fix_of_isAlgebraic_of_isRelativelyAlgClosed`, and
  `isRelativelyAlgClosed_of_isAlgClosed`:
  relative algebraic closure and Galois fixation in field towers, with positive and negative
  witnesses.
* `mordellWeil_rank_consequences_of_numberField`:
  bundled structural consequences of `mordellWeil_fg` over number fields.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry MonObj
open TauCeti.AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open PaperLib.AlgebraicGeometry.AbelianVariety
open scoped Hom

universe u

noncomputable section

/-! ### Private (under standard Lean axioms) `ℤ`-module rank helpers -/

section RankHelpers

private lemma finrank_prod_int {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ M] [Module.Finite ℤ N] :
    Module.finrank ℤ (M × N) = Module.finrank ℤ M + Module.finrank ℤ N := by
  let π : M × N →ₗ[ℤ] M := LinearMap.fst ℤ M N
  have hrn : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) +
      Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ (M × N) :=
    (LinearMap.ker π).finrank_quotient_add_finrank
  have hq : Module.finrank ℤ ((M × N) ⧸ LinearMap.ker π) = Module.finrank ℤ M :=
    (π.quotKerEquivOfSurjective Prod.fst_surjective).finrank_eq
  have hk : Module.finrank ℤ (LinearMap.ker π) = Module.finrank ℤ N := by
    rw [LinearMap.ker_fst]
    exact LinearMap.finrank_range_of_inj (LinearMap.inr_injective (R := ℤ) (M := M) (M₂ := N))
  omega

private lemma finrank_le_of_comp_eq_zsmul {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module.Finite ℤ N] (φ : M →+ N) (ψ : N →+ M) {n : ℤ} (hn : n ≠ 0)
    (hcomp : ψ.comp φ = n • AddMonoidHom.id M) :
    Module.finrank ℤ M ≤ Module.finrank ℤ N := by
  have hker : LinearMap.ker φ.toIntLinearMap ≤ Submodule.torsion ℤ M := by
    intro x hx
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨n, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, ?_⟩
    change n • x = 0
    have h1 : ψ (φ x) = n • x := by
      simpa using DFunLike.congr_fun hcomp x
    have h2 : φ x = 0 := hx
    rw [← h1, h2, map_zero]
  rw [← finrank_quotient_eq_of_le_torsion hker,
    φ.toIntLinearMap.quotKerEquivRange.finrank_eq]
  exact Submodule.finrank_le (LinearMap.range φ.toIntLinearMap)

end RankHelpers

/-! ### standard Lean axioms Mordell–Weil rank and free embeddings -/

section MordellWeilRank

variable {K : Type u} [Field K]

/-- The **Mordell–Weil rank** of an abelian variety `A` over a field `K`, defined as the
`ℤ`-module rank `Module.finrank ℤ (RationalPoints A)` of its group of `K`-rational points. -/
def mordellWeilRank (A : AbelianVariety K) : ℕ :=
  Module.finrank ℤ (RationalPoints A)

/-- Defining formula for `mordellWeilRank A` as `Module.finrank ℤ (RationalPoints A)`. -/
theorem mordellWeilRank_def (A : AbelianVariety K) :
    mordellWeilRank A = Module.finrank ℤ (RationalPoints A) := by
  rw [mordellWeilRank]

/-- Isomorphic abelian varieties over `K` have the same Mordell–Weil rank. -/
theorem mordellWeilRank_ofIso {A B : AbelianVariety K} (e : A ≅ B) :
    mordellWeilRank A = mordellWeilRank B := by
  rw [mordellWeilRank_def, mordellWeilRank_def]
  exact (RationalPoints.ofIso e).toIntLinearEquiv.finrank_eq

/-- Any abelian variety over `K` with finitely many `K`-rational points has Mordell–Weil rank
`0`. -/
theorem mordellWeilRank_eq_zero_of_finite (A : AbelianVariety K) [Finite (RationalPoints A)] :
    mordellWeilRank A = 0 := by
  rw [mordellWeilRank_def]
  exact Module.IsTorsion.finrank_eq_zero
    (isAddTorsion_iff_isTorsion_int.mp (isAddTorsion_of_finite (G := RationalPoints A)))

/-- Every `0`-dimensional abelian variety over an arbitrary field `K` has Mordell–Weil rank `0`. -/
theorem mordellWeilRank_eq_zero_of_dim_eq_zero {A : AbelianVariety K} (h : A.dim = 0) :
    mordellWeilRank A = 0 := by
  have : Subsingleton (RationalPoints A) := subsingleton_rationalPoints_of_dim_eq_zero h
  exact mordellWeilRank_eq_zero_of_finite A

/-- Every abelian variety over a finite field `k` has Mordell–Weil rank `0`. -/
theorem mordellWeilRank_eq_zero_of_finiteField {k : Type u} [Field k] [Finite k]
    (A : AbelianVariety k) :
    mordellWeilRank A = 0 := by
  have : Finite (RationalPoints A) := finite_rationalPoints_of_finiteField A
  exact mordellWeilRank_eq_zero_of_finite A

/-- For an elliptic Weierstrass curve `W` over `K`, the Mordell–Weil rank of `W.toAbelianVariety`
equals `Module.finrank ℤ W.toAffine.Point`. -/
theorem mordellWeilRank_toAbelianVariety [DecidableEq K] (W : WeierstrassCurve K)
    [W.IsElliptic] :
    mordellWeilRank W.toAbelianVariety = Module.finrank ℤ W.toAffine.Point := by
  rw [mordellWeilRank_def]
  exact (toAbelianVarietyRationalPointsAddEquiv W).toIntLinearEquiv.finrank_eq

/-- Additivity of the Mordell–Weil rank on products of abelian varieties with finitely generated
rational points. -/
theorem mordellWeilRank_prod_of_fg (A B : AbelianVariety K)
    [hA : AddGroup.FG (RationalPoints A)] [hB : AddGroup.FG (RationalPoints B)] :
    mordellWeilRank (A.prod B) = mordellWeilRank A + mordellWeilRank B := by
  have : Module.Finite ℤ (RationalPoints A) := Module.Finite.iff_addGroup_fg.mpr hA
  have : Module.Finite ℤ (RationalPoints B) := Module.Finite.iff_addGroup_fg.mpr hB
  rw [mordellWeilRank_def, mordellWeilRank_def, mordellWeilRank_def,
    (rationalPointsProdAddEquiv A B).toIntLinearEquiv.finrank_eq]
  exact finrank_prod_int

/-- Isogenous abelian varieties with finitely generated groups of `K`-rational points have equal
Mordell–Weil rank. -/
theorem mordellWeilRank_eq_of_isIsogeny_of_fg {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f)
    [hA : AddGroup.FG (RationalPoints A)] [hB : AddGroup.FG (RationalPoints B)] :
    mordellWeilRank A = mordellWeilRank B := by
  have : Module.Finite ℤ (RationalPoints A) := Module.Finite.iff_addGroup_fg.mpr hA
  have : Module.Finite ℤ (RationalPoints B) := Module.Finite.iff_addGroup_fg.mpr hB
  have hdeg : ((degree f : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (IsIsogeny.degree_pos hf).ne'
  have hAB : (RationalPoints.map (IsIsogeny.dual hf)).comp (RationalPoints.map f) =
      ((degree f : ℕ) : ℤ) • AddMonoidHom.id (RationalPoints A) := by
    rw [← RationalPoints.map_comp, IsIsogeny.comp_dual hf, RationalPoints.map_mulBy]
  have hBA : (RationalPoints.map f).comp (RationalPoints.map (IsIsogeny.dual hf)) =
      ((degree f : ℕ) : ℤ) • AddMonoidHom.id (RationalPoints B) := by
    rw [← RationalPoints.map_comp, IsIsogeny.dual_comp hf, RationalPoints.map_mulBy]
  rw [mordellWeilRank_def, mordellWeilRank_def]
  exact le_antisymm
    (finrank_le_of_comp_eq_zsmul (RationalPoints.map f) (RationalPoints.map (IsIsogeny.dual hf))
      hdeg hAB)
    (finrank_le_of_comp_eq_zsmul (RationalPoints.map (IsIsogeny.dual hf)) (RationalPoints.map f)
      hdeg hBA)

/-- If `A(K)` is finitely generated and admits an injective homomorphism from `Fin R → ℤ`, then
`R ≤ mordellWeilRank A`. -/
theorem le_mordellWeilRank_of_injective_fin_int {A : AbelianVariety K}
    [hA : AddGroup.FG (RationalPoints A)] {R : ℕ}
    (φ : (Fin R → ℤ) →+ RationalPoints A) (hφ : Function.Injective φ) :
    R ≤ mordellWeilRank A := by
  have : Module.Finite ℤ (RationalPoints A) := Module.Finite.iff_addGroup_fg.mpr hA
  rw [mordellWeilRank_def, ← Module.finrank_fin_fun ℤ (n := R)]
  exact LinearMap.finrank_le_finrank_of_injective (f := φ.toIntLinearMap) hφ

/-- Characterization of the Mordell–Weil rank via free `ℤ^R` embeddings for any abelian variety
with finitely generated `K`-rational points: there exists an injective homomorphism
`(Fin R → ℤ) →+ A(K)` if and only if `R ≤ mordellWeilRank A`. -/
theorem exists_injective_fin_int_iff_le_mordellWeilRank_of_fg (A : AbelianVariety K)
    [AddGroup.FG (RationalPoints A)] (R : ℕ) :
    (∃ φ : (Fin R → ℤ) →+ RationalPoints A, Function.Injective φ) ↔
      R ≤ mordellWeilRank A := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ le_mordellWeilRank_of_injective_fin_int φ hφ, fun hR ↦ ?_⟩
  rw [mordellWeilRank_def] at hR
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank (R := ℤ) (M := RationalPoints A) hR
  let linMap : (Fin R → ℤ) →ₗ[ℤ] RationalPoints A := Fintype.linearCombination ℤ v
  refine ⟨linMap.toAddMonoidHom, ?_⟩
  exact (injective_iff_map_eq_zero linMap).mpr fun g hg ↦
    funext fun i ↦ Fintype.linearIndependent_iff.mp hv g hg i

end MordellWeilRank

/-! ### Indivisible points, Bézout stabilizer equality, and Kummer Galois cocycle -/

section IndivisibleAndKummer

section Indivisible

variable {A : Type*} [AddCommGroup A]

/-- A point `P : A` is **indivisible by `n : ℤ`** if `P` has infinite additive order and every
relation `d • Q = P` with `d ∣ n` forces `d = 1` or `d = -1`. -/
def IsIndivisibleBy (n : ℤ) (P : A) : Prop :=
  ¬ IsOfFinAddOrder P ∧ ∀ (d : ℤ) (Q : A), d ∣ n → d • Q = P → d = 1 ∨ d = -1

@[simp, grind =]
theorem isIndivisibleBy_iff {n : ℤ} {P : A} :
    IsIndivisibleBy n P ↔
      ¬ IsOfFinAddOrder P ∧ ∀ (d : ℤ) (Q : A), d ∣ n → d • Q = P → d = 1 ∨ d = -1 :=
  Iff.rfl

/-- An element indivisible by `n` has infinite additive order. -/
theorem IsIndivisibleBy.not_isOfFinAddOrder {n : ℤ} {P : A} (h : IsIndivisibleBy n P) :
    ¬ IsOfFinAddOrder P :=
  h.1

/-- If `P` is indivisible by `n`, `d ∣ n`, and `d • Q = P`, then `d = 1` or `d = -1`. -/
theorem IsIndivisibleBy.eq_one_or_neg_one_of_dvd_of_zsmul {n d : ℤ} {P Q : A}
    (h : IsIndivisibleBy n P) (hd : d ∣ n) (hQ : d • Q = P) : d = 1 ∨ d = -1 :=
  h.2 d Q hd hQ

/-- A point `P : A` is **indivisible** if it is indivisible by every natural number `m > 1`. -/
def IsIndivisible (P : A) : Prop :=
  ∀ m : ℕ, 1 < m → IsIndivisibleBy (m : ℤ) P

/-- Defining characterization of `IsIndivisible`. -/
theorem isIndivisible_def {P : A} :
    IsIndivisible P ↔ ∀ m : ℕ, 1 < m → IsIndivisibleBy (m : ℤ) P :=
  Iff.rfl

/-- An indivisible element has infinite additive order. -/
theorem IsIndivisible.not_isOfFinAddOrder {P : A} (h : IsIndivisible P) :
    ¬ IsOfFinAddOrder P :=
  (h 2 one_lt_two).not_isOfFinAddOrder

/-- An indivisible element `P : A` is indivisible by every integer `n`. -/
theorem IsIndivisible.isIndivisibleBy {P : A} (h : IsIndivisible P) (n : ℤ) :
    IsIndivisibleBy n P := by
  refine ⟨h.not_isOfFinAddOrder, fun d Q _ hQ ↦ ?_⟩
  by_contra! hd
  have hd0 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hQ
    exact h.not_isOfFinAddOrder (hQ ▸ IsOfFinAddOrder.zero)
  have hlt : 1 < d.natAbs := by omega
  have hdiv := (h d.natAbs hlt).eq_one_or_neg_one_of_dvd_of_zsmul (Int.dvd_natAbs.mpr dvd_rfl) hQ
  rcases hdiv with rfl | rfl <;> omega

@[simp, grind =]
theorem isIndivisible_iff {P : A} :
    IsIndivisible P ↔
      ¬ IsOfFinAddOrder P ∧ ∀ (d : ℤ) (Q : A), d • Q = P → d = 1 ∨ d = -1 :=
  ⟨fun h ↦ ⟨h.not_isOfFinAddOrder,
      fun d _ hQ ↦ (h.isIndivisibleBy 0).eq_one_or_neg_one_of_dvd_of_zsmul (dvd_zero d) hQ⟩,
    fun ⟨hfin, hdiv⟩ _ _ ↦ ⟨hfin, fun d Q _ hQ ↦ hdiv d Q hQ⟩⟩

/-- If `P` is indivisible by `m` and `P = l • P₁`, then `l` and `m` are coprime. -/
theorem IsIndivisibleBy.isCoprime_of_eq_zsmul {m l : ℤ} {P P₁ : A}
    (hP : IsIndivisibleBy m P) (hl : P = l • P₁) : IsCoprime l m := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have hgl : (Int.gcd l m : ℤ) ∣ l := Int.gcd_dvd_left l m
  have hgm : (Int.gcd l m : ℤ) ∣ m := Int.gcd_dvd_right l m
  rcases hgl with ⟨k, hkl⟩
  have hP_eq : (Int.gcd l m : ℤ) • (k • P₁) = P := by
    rw [← mul_smul, ← hkl, ← hl]
  have hg := hP.eq_one_or_neg_one_of_dvd_of_zsmul hgm hP_eq
  omega

/-- Concrete positive witness: `1 : ℤ` is indivisible in `ℤ`. -/
theorem isIndivisible_one_int : IsIndivisible (1 : ℤ) := by
  rw [isIndivisible_iff]
  refine ⟨?_, fun d Q hQ ↦ Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨Q, hQ.symm⟩)⟩
  rw [isOfFinAddOrder_iff_nsmul_eq_zero]
  push Not
  intro n hn
  simp only [nsmul_eq_mul]
  omega

/-- Concrete positive witness: `1 : ℤ` is indivisible by every integer `n`. -/
theorem isIndivisibleBy_one_int (n : ℤ) : IsIndivisibleBy n (1 : ℤ) :=
  isIndivisible_one_int.isIndivisibleBy n

/-- Concrete negative witness: `2 : ℤ` is not indivisible by `2`. -/
theorem not_isIndivisibleBy_two_two_int : ¬ IsIndivisibleBy 2 (2 : ℤ) := by
  intro h
  have h2 := h.eq_one_or_neg_one_of_dvd_of_zsmul (d := 2) (Q := 1) dvd_rfl (by ring)
  omega

/-- Concrete negative witness: `2 : ℤ` is not indivisible in `ℤ`. -/
theorem not_isIndivisible_two_int : ¬ IsIndivisible (2 : ℤ) :=
  fun h ↦ not_isIndivisibleBy_two_two_int (isIndivisible_def.mp h 2 one_lt_two)

end Indivisible

section KummerCocycle

open MulAction

variable {G A : Type*} [Group G] [AddCommGroup A] [DistribMulAction G A]

private lemma sub_zsmul_mem_torsionBy {m l : ℤ} {P P₁ Q Q₁ : A}
    (hQ : m • Q = P) (hQ₁ : m • Q₁ = P₁) (hl : P = l • P₁) :
    Q - l • Q₁ ∈ AddSubgroup.torsionBy A m := by
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, smul_sub,
    hQ, smul_comm m l Q₁, hQ₁, hl, sub_self]

private lemma sub_bezout_mem_torsionBy {m l u v : ℤ} {P P₁ Q Q₁ : A}
    (hQ : m • Q = P) (hQ₁ : m • Q₁ = P₁) (hl : P = l • P₁) (huv : u * l + v * m = 1) :
    Q₁ - (u • Q + v • P₁) ∈ AddSubgroup.torsionBy A m := by
  have hbez : P₁ = u • P + (v * m) • P₁ := by
    calc P₁ = (1 : ℤ) • P₁ := (one_smul ℤ P₁).symm
      _ = (u * l + v * m) • P₁ := by rw [huv]
      _ = u • (l • P₁) + (v * m) • P₁ := by rw [add_smul, mul_smul]
      _ = u • P + (v * m) • P₁ := by rw [hl]
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, smul_sub,
    smul_add, smul_comm m u Q, hQ, smul_comm m v P₁, ← mul_smul, hQ₁, ← hbez, sub_self]

/-- **Bézout stabilizer equality**: if `G` fixes `P₁` and `AddSubgroup.torsionBy A m` pointwise,
and `m • Q = P`, `m • Q₁ = P₁`, `P = l • P₁` with `IsCoprime l m`, then
`stabilizer G Q = stabilizer G Q₁`. -/
theorem stabilizer_eq_of_isCoprime_zsmul {m l : ℤ} {P P₁ Q Q₁ : A}
    (hQ : m • Q = P) (hQ₁ : m • Q₁ = P₁) (hl : P = l • P₁) (hcop : IsCoprime l m)
    (hP₁ : ∀ σ : G, σ • P₁ = P₁)
    (hT : ∀ σ : G, ∀ T ∈ AddSubgroup.torsionBy A m, σ • T = T) :
    stabilizer G Q = stabilizer G Q₁ := by
  rcases hcop with ⟨u, v, huv⟩
  ext σ
  simp only [mem_stabilizer_iff]
  constructor
  · intro hσQ
    have hfix := hT σ _ (sub_bezout_mem_torsionBy hQ hQ₁ hl huv)
    rw [smul_sub, smul_add, smul_comm σ u Q, hσQ, smul_comm σ v P₁, hP₁ σ] at hfix
    exact sub_left_inj.mp hfix
  · intro hσQ₁
    have hfix := hT σ _ (sub_zsmul_mem_torsionBy hQ hQ₁ hl)
    rw [smul_sub, smul_comm σ l Q₁, hσQ₁] at hfix
    exact sub_left_inj.mp hfix

private lemma sub_mem_torsionBy_of_smul_zsmul_eq {Q : A} {m : ℤ}
    (hinv : ∀ g : G, g • (m • Q) = m • Q) (g : G) :
    g • Q - Q ∈ AddSubgroup.torsionBy A m := by
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff, smul_sub,
    smul_comm m g Q, hinv g, sub_self]

/-- The **Kummer Galois homomorphism** `κ : G →* Multiplicative (AddSubgroup.torsionBy A m)`
sending `g ↦ g • Q - Q`, defined whenever `m • Q` is `G`-invariant and `G` fixes
`AddSubgroup.torsionBy A m` pointwise. -/
def kummerHom {Q : A} {m : ℤ}
    (hinv : ∀ g : G, g • (m • Q) = m • Q)
    (hT : ∀ g : G, ∀ T ∈ AddSubgroup.torsionBy A m, g • T = T) :
    G →* Multiplicative (AddSubgroup.torsionBy A m) where
  toFun g := Multiplicative.ofAdd ⟨g • Q - Q, sub_mem_torsionBy_of_smul_zsmul_eq hinv g⟩
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    have h_act : g • (h • Q - Q) = h • Q - Q :=
      hT g (h • Q - Q) (sub_mem_torsionBy_of_smul_zsmul_eq hinv h)
    rw [smul_sub] at h_act
    change (g * h) • Q - Q = (g • Q - Q) + (h • Q - Q)
    rw [mul_smul]
    calc
      g • h • Q - Q = (g • h • Q - g • Q) + (g • Q - Q) := by abel
      _ = (g • Q - Q) + (h • Q - Q) := by rw [h_act, add_comm]

/-- Underlying value in `A` of `kummerHom hinv hT g`. -/
@[simp, grind =]
theorem kummerHom_apply {Q : A} {m : ℤ}
    (hinv : ∀ g : G, g • (m • Q) = m • Q)
    (hT : ∀ g : G, ∀ T ∈ AddSubgroup.torsionBy A m, g • T = T) (g : G) :
    ((Multiplicative.toAdd (kummerHom hinv hT g) : AddSubgroup.torsionBy A m) : A) =
      g • Q - Q := by
  rw [kummerHom]
  rfl

/-- An element `g : G` lies in the kernel of `kummerHom` if and only if it stabilizes `Q`. -/
@[simp, grind =]
theorem kummerHom_eq_one_iff {Q : A} {m : ℤ}
    (hinv : ∀ g : G, g • (m • Q) = m • Q)
    (hT : ∀ g : G, ∀ T ∈ AddSubgroup.torsionBy A m, g • T = T) (g : G) :
    kummerHom hinv hT g = 1 ↔ g ∈ stabilizer G Q := by
  rw [← toAdd_eq_zero, Subtype.ext_iff, AddSubgroup.coe_zero, kummerHom_apply, sub_eq_zero,
    mem_stabilizer_iff]

/-- If `stabilizer G Q = ⊥`, then the Kummer homomorphism `kummerHom` is injective. -/
theorem kummerHom_injective_of_stabilizer_eq_bot {Q : A} {m : ℤ}
    (hinv : ∀ g : G, g • (m • Q) = m • Q)
    (hT : ∀ g : G, ∀ T ∈ AddSubgroup.torsionBy A m, g • T = T)
    (hstab : stabilizer G Q = ⊥) :
    Function.Injective (kummerHom hinv hT) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [MonoidHom.mem_ker, kummerHom_eq_one_iff, hstab] at hg
  exact hg

end KummerCocycle

section KummerWitness

open MulAction

/-- Distributive shear action of `Multiplicative (ZMod 2)` on `ℤ × ZMod 2` given by
`g • (a, b) = (a, b + g * a)`. -/
@[instance_reducible]
def kummerShearAction : DistribMulAction (Multiplicative (ZMod 2)) (ℤ × ZMod 2) where
  smul g p := (p.1, p.2 + Multiplicative.toAdd g * (p.1 : ZMod 2))
  one_smul p := by
    change (p.1, p.2 + Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) * (p.1 : ZMod 2)) = p
    ext <;> simp
  mul_smul g h p := by
    ext
    · rfl
    · change p.2 + Multiplicative.toAdd (g * h) * (p.1 : ZMod 2) =
        p.2 + Multiplicative.toAdd h * (p.1 : ZMod 2) + Multiplicative.toAdd g * (p.1 : ZMod 2)
      rw [toAdd_mul]
      ring
  smul_zero g := by
    change ((0 : ℤ), (0 : ZMod 2) + Multiplicative.toAdd g * ((0 : ℤ) : ZMod 2)) = (0, 0)
    ext <;> simp
  smul_add g p q := by
    ext
    · rfl
    · change (p.2 + q.2) + Multiplicative.toAdd g * ((p.1 + q.1 : ℤ) : ZMod 2) =
        (p.2 + Multiplicative.toAdd g * (p.1 : ZMod 2)) +
          (q.2 + Multiplicative.toAdd g * (q.1 : ZMod 2))
      push_cast
      ring

attribute [local instance] kummerShearAction

/-- Under `kummerShearAction`, `2 • (1, 0)` is fixed by every element of
`Multiplicative (ZMod 2)`. -/
theorem kummerShear_smul_two_smul (g : Multiplicative (ZMod 2)) :
    g • ((2 : ℤ) • ((1, 0) : ℤ × ZMod 2)) = (2 : ℤ) • ((1, 0) : ℤ × ZMod 2) := by
  ext
  · rfl
  · change 0 + Multiplicative.toAdd g * ((2 : ℤ) : ZMod 2) = 0
    simp [CharTwo.two_eq_zero]

/-- Under `kummerShearAction`, every `2`-torsion element of `ℤ × ZMod 2` is fixed pointwise. -/
theorem kummerShear_smul_torsion_eq (g : Multiplicative (ZMod 2))
    (T : ℤ × ZMod 2) (hT : T ∈ AddSubgroup.torsionBy (ℤ × ZMod 2) (2 : ℤ)) :
    g • T = T := by
  rw [AddSubgroup.torsionBy, Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff] at hT
  have h1 : (2 : ℤ) * T.1 = 0 := by simpa using congrArg Prod.fst hT
  have hT1 : T.1 = 0 := by omega
  ext
  · rfl
  · change T.2 + Multiplicative.toAdd g * (T.1 : ZMod 2) = T.2
    simp [hT1]

/-- Under `kummerShearAction`, `(1, 0) : ℤ × ZMod 2` has trivial stabilizer. -/
theorem kummerShear_stabilizer_eq_bot :
    stabilizer (Multiplicative (ZMod 2)) ((1, 0) : ℤ × ZMod 2) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [mem_stabilizer_iff] at hg
  have h2 : (0 : ZMod 2) + Multiplicative.toAdd g * ((1 : ℤ) : ZMod 2) = 0 :=
    congrArg Prod.snd hg
  apply Multiplicative.toAdd.injective
  simpa using h2

/-- Concrete nontrivial witness on `ℤ × ZMod 2`: the shear Kummer homomorphism is injective and
distinct from the trivial homomorphism `1`. -/
theorem kummerShear_kummerHom_injective_and_ne_one :
    Function.Injective (kummerHom kummerShear_smul_two_smul kummerShear_smul_torsion_eq) ∧
      kummerHom kummerShear_smul_two_smul kummerShear_smul_torsion_eq ≠ 1 := by
  refine ⟨kummerHom_injective_of_stabilizer_eq_bot kummerShear_smul_two_smul
      kummerShear_smul_torsion_eq kummerShear_stabilizer_eq_bot, fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (1 : ZMod 2))
  have h2 := congrArg (fun x ↦ ((Multiplicative.toAdd x :
    AddSubgroup.torsionBy (ℤ × ZMod 2) (2 : ℤ)) : ℤ × ZMod 2).2) h1
  change (0 : ZMod 2) + (1 : ZMod 2) * ((1 : ℤ) : ZMod 2) - 0 = 0 at h2
  simp at h2

end KummerWitness

end IndivisibleAndKummer

/-! ### Relative algebraic closure and Galois fixation -/

section RelativeAlgebraicClosure

/-- A field `K₀` is **relatively algebraically closed** in a field extension `K₂ / K₀` if every
element of `K₂` algebraic over `K₀` already lies in `Set.range (algebraMap K₀ K₂)`. -/
def IsRelativelyAlgClosed (K₀ K₂ : Type*) [Field K₀] [Field K₂] [Algebra K₀ K₂] : Prop :=
  ∀ x : K₂, IsAlgebraic K₀ x → x ∈ Set.range (algebraMap K₀ K₂)

@[simp, grind =]
theorem isRelativelyAlgClosed_iff (K₀ K₂ : Type*) [Field K₀] [Field K₂] [Algebra K₀ K₂] :
    IsRelativelyAlgClosed K₀ K₂ ↔
      ∀ x : K₂, IsAlgebraic K₀ x → x ∈ Set.range (algebraMap K₀ K₂) :=
  Iff.rfl

/-- In a tower of fields `K₀ ⊂ K₁ ⊂ K₂` with `K₀` relatively algebraically closed in `K₂`, every
element `x : K₂` algebraic over `K₀` is fixed by every `K₁`-algebra automorphism of `K₂`. -/
theorem galois_fix_of_isAlgebraic_of_isRelativelyAlgClosed {K₀ K₁ K₂ : Type*}
    [Field K₀] [Field K₁] [Field K₂] [Algebra K₀ K₁] [Algebra K₀ K₂] [Algebra K₁ K₂]
    [IsScalarTower K₀ K₁ K₂] (hrel : IsRelativelyAlgClosed K₀ K₂)
    {x : K₂} (halg : IsAlgebraic K₀ x) (σ : K₂ ≃ₐ[K₁] K₂) :
    σ x = x := by
  rcases hrel x halg with ⟨c, rfl⟩
  exact (σ.restrictScalars K₀).commutes c

/-- Every algebraically closed field `K₀` is relatively algebraically closed in every field
extension `K₂ / K₀`. -/
theorem isRelativelyAlgClosed_of_isAlgClosed (K₀ K₂ : Type*) [Field K₀] [IsAlgClosed K₀]
    [Field K₂] [Algebra K₀ K₂] :
    IsRelativelyAlgClosed K₀ K₂ := by
  intro x hx
  have hbot : IntermediateField.adjoin K₀ ({x} : Set K₂) = ⊥ := by
    have : Algebra.IsAlgebraic K₀ (IntermediateField.adjoin K₀ ({x} : Set K₂)) :=
      IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
    exact IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic _
  have hx_mem : x ∈ (⊥ : IntermediateField K₀ K₂) :=
    hbot ▸ IntermediateField.mem_adjoin_simple_self K₀ x
  exact IntermediateField.mem_bot.mp hx_mem

/-- Positive witness: `AlgebraicClosure ℚ` is relatively algebraically closed in the strictly
larger rational function field `RatFunc (AlgebraicClosure ℚ)`. -/
theorem isRelativelyAlgClosed_algebraicClosure_ratFunc :
    IsRelativelyAlgClosed (AlgebraicClosure ℚ) (RatFunc (AlgebraicClosure ℚ)) ∧
      (RatFunc.X : RatFunc (AlgebraicClosure ℚ)) ∉
        Set.range (algebraMap (AlgebraicClosure ℚ) (RatFunc (AlgebraicClosure ℚ))) := by
  refine ⟨isRelativelyAlgClosed_of_isAlgClosed _ _, ?_⟩
  rintro ⟨c, hc⟩
  have halg : IsAlgebraic (AlgebraicClosure ℚ) (RatFunc.X : RatFunc (AlgebraicClosure ℚ)) :=
    hc ▸ isAlgebraic_algebraMap c
  rcases halg with ⟨p, hp_ne, hp_eval⟩
  apply hp_ne
  apply RatFunc.algebraMap_injective (AlgebraicClosure ℚ)
  rw [map_zero, ← RatFunc.aeval_X_left_eq_algebraMap, hp_eval]

/-- Negative witness: `ℚ` is not relatively algebraically closed in `AlgebraicClosure ℚ`,
witnessed by a root of `X ^ 2 + 1`. -/
theorem not_isRelativelyAlgClosed_rat_algebraicClosure :
    ¬ IsRelativelyAlgClosed ℚ (AlgebraicClosure ℚ) := by
  intro hrel
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial (AlgebraicClosure ℚ)).degree ≠ 0 := by
    have h2 : (Polynomial.X ^ 2 + 1 : Polynomial (AlgebraicClosure ℚ)).degree = 2 := by
      compute_degree!
    simp [h2]
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root _ hdeg
  have halg : IsAlgebraic ℚ α := by
    refine ⟨Polynomial.X ^ 2 + 1, ?_, ?_⟩
    · intro h
      have h2 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree = 2 := by
        compute_degree!
      simp [h] at h2
    · simpa [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one, Polynomial.IsRoot.def] using hα
  rcases hrel α halg with ⟨q, hq⟩
  have hsq : algebraMap ℚ (AlgebraicClosure ℚ) (q ^ 2 + 1) = 0 := by
    rw [map_add, map_pow, map_one, hq]
    simpa [Polynomial.IsRoot.def] using hα
  have hq0 : q ^ 2 + 1 = 0 :=
    (algebraMap ℚ (AlgebraicClosure ℚ)).injective (by rwa [map_zero])
  nlinarith [sq_nonneg q]

end RelativeAlgebraicClosure

/-! ### Under standard Lean axioms, structural consequences of finite generation -/

section FinitelyGeneratedConsequences

variable {K : Type u} [Field K]

private def moduleTorsionAddEquiv {G : Type*} [AddCommGroup G] :
    Submodule.torsion ℤ G ≃+ AddCommGroup.torsion G where
  toFun x := ⟨x.val, by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    obtain ⟨⟨a, ha⟩, hax⟩ := (Submodule.mem_torsion_iff x.val).mp x.property
    refine ⟨a.natAbs, Int.natAbs_pos.mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha), ?_⟩
    have hsmul : a • x.val = 0 := hax
    rcases Int.natAbs_eq a with h | h
    · rw [← natCast_zsmul, ← h]
      exact hsmul
    · rw [← neg_eq_zero, ← natCast_zsmul, ← neg_smul, ← h]
      exact hsmul⟩
  invFun x := ⟨x.val, by
    rw [Submodule.mem_torsion_iff]
    have hx := x.property
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')⟩, ?_⟩
    change (n : ℤ) • x.val = 0
    rwa [natCast_zsmul]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

private lemma exists_rank_and_torsion_addEquiv_of_fg {G : Type*} [AddCommGroup G]
    [hG : AddGroup.FG G] :
    ∃ r : ℕ, Nonempty (G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G) := by
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr hG
  obtain ⟨r, ⟨g⟩⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := G ⧸ Submodule.torsion ℤ G)
  obtain ⟨f, hf⟩ := Module.projective_lifting_property _ LinearMap.id
    (Submodule.torsion ℤ G).mkQ_surjective
  have hexact : LinearMap.range (Submodule.torsion ℤ G).subtype =
      LinearMap.ker (Submodule.torsion ℤ G).mkQ := by
    rw [Submodule.range_subtype, Submodule.ker_mkQ]
  let e₁ : G ≃ₗ[ℤ] Submodule.torsion ℤ G × (G ⧸ Submodule.torsion ℤ G) :=
    (lequivProdOfRightSplitExact (Submodule.torsion ℤ G).injective_subtype hexact hf).symm
  let e₂ : G ≃+ Submodule.torsion ℤ G × (Fin r →₀ ℤ) :=
    e₁.toAddEquiv.trans ((AddEquiv.refl _).prodCongr g.toAddEquiv)
  let e₃ : G ≃+ (Fin r → ℤ) × AddCommGroup.torsion G :=
    e₂.trans <| AddEquiv.prodComm.trans <|
      Finsupp.addEquivFunOnFinite.prodCongr moduleTorsionAddEquiv
  exact ⟨r, ⟨e₃⟩⟩

/-- If `A(K)` is finitely generated, then its torsion subgroup `AddCommGroup.torsion A(K)` is
finite. -/
theorem finite_torsion_of_fg (A : AbelianVariety K) [hA : AddGroup.FG (RationalPoints A)] :
    Finite (AddCommGroup.torsion (RationalPoints A)) := by
  have : Module.Finite ℤ (RationalPoints A) := Module.Finite.iff_addGroup_fg.mpr hA
  have : Module.Finite ℤ (Submodule.torsion ℤ (RationalPoints A)) :=
    Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have hfin : Finite (Submodule.torsion ℤ (RationalPoints A)) :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ (RationalPoints A))
      (Submodule.torsion_isTorsion (R := ℤ) (M := RationalPoints A))
  exact Finite.of_equiv _ (moduleTorsionAddEquiv (G := RationalPoints A)).toEquiv

/-- If `A(K)` is finitely generated, then `A(K)` is additively isomorphic to
`(Fin (mordellWeilRank A) → ℤ) × AddCommGroup.torsion (RationalPoints A)`. -/
theorem nonempty_addEquiv_fin_mordellWeilRank_prod_torsion_of_fg (A : AbelianVariety K)
    [AddGroup.FG (RationalPoints A)] :
    Nonempty (RationalPoints A ≃+
      (Fin (mordellWeilRank A) → ℤ) × AddCommGroup.torsion (RationalPoints A)) := by
  obtain ⟨r, ⟨e⟩⟩ := exists_rank_and_torsion_addEquiv_of_fg (G := RationalPoints A)
  have hfinTor : Finite (AddCommGroup.torsion (RationalPoints A)) := finite_torsion_of_fg A
  have : Module.Finite ℤ (AddCommGroup.torsion (RationalPoints A)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  have htor_rk : Module.finrank ℤ (AddCommGroup.torsion (RationalPoints A)) = 0 :=
    Module.IsTorsion.finrank_eq_zero
      (isAddTorsion_iff_isTorsion_int.mp isAddTorsion_of_finite)
  have hr : mordellWeilRank A = r := by
    rw [mordellWeilRank_def, e.toIntLinearEquiv.finrank_eq, finrank_prod_int,
      Module.finrank_fin_fun, htor_rk, add_zero]
  exact hr ▸ ⟨e⟩

/-- If `A(K)` is finitely generated, then `mordellWeilRank A = 0` if and only if `A(K)` is finite.
-/
theorem mordellWeilRank_eq_zero_iff_finite_of_fg (A : AbelianVariety K)
    [hA : AddGroup.FG (RationalPoints A)] :
    mordellWeilRank A = 0 ↔ Finite (RationalPoints A) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ mordellWeilRank_eq_zero_of_finite A⟩
  have : Module.Finite ℤ (RationalPoints A) := Module.Finite.iff_addGroup_fg.mpr hA
  have htor : Module.IsTorsion ℤ (RationalPoints A) :=
    (Module.finrank_eq_zero_iff_isTorsion (R := ℤ) (M := RationalPoints A)).mp
      (mordellWeilRank_def A ▸ h)
  exact Module.finite_of_fg_torsion (RationalPoints A) htor

/-- If `A(K)` is finitely generated, then `0 < mordellWeilRank A` if and only if `A(K)` is
infinite. -/
theorem mordellWeilRank_pos_iff_infinite_of_fg (A : AbelianVariety K)
    [AddGroup.FG (RationalPoints A)] :
    0 < mordellWeilRank A ↔ Infinite (RationalPoints A) := by
  rw [Nat.pos_iff_ne_zero, ne_eq, mordellWeilRank_eq_zero_iff_finite_of_fg,
    not_finite_iff_infinite]

/-- If `A(K)` is finitely generated, then `A(K)` is countable. -/
theorem countable_rationalPoints_of_fg (A : AbelianVariety K)
    [AddGroup.FG (RationalPoints A)] :
    Countable (RationalPoints A) := by
  obtain ⟨e⟩ := nonempty_addEquiv_fin_mordellWeilRank_prod_torsion_of_fg A
  have : Finite (AddCommGroup.torsion (RationalPoints A)) := finite_torsion_of_fg A
  exact Countable.of_equiv _ e.symm.toEquiv

/-- Exact weak Mordell–Weil index formula for finitely generated rational-point groups: for any
positive integer `n`, the cardinality of `A(K) / [n](A(K))` equals
`n ^ mordellWeilRank A * Nat.card (AddSubgroup.torsionBy (RationalPoints A) n)`. -/
theorem natCard_quotient_range_mulBy_eq_of_fg (A : AbelianVariety K)
    [AddGroup.FG (RationalPoints A)] {n : ℕ} (hn : 0 < n) :
    Nat.card (RationalPoints A ⧸ (RationalPoints.map (mulBy A n)).range) =
      n ^ mordellWeilRank A * Nat.card (AddSubgroup.torsionBy (RationalPoints A) (n : ℤ)) := by
  obtain ⟨e⟩ := nonempty_addEquiv_fin_mordellWeilRank_prod_torsion_of_fg A
  have hfinTor : Finite (AddCommGroup.torsion (RationalPoints A)) := finite_torsion_of_fg A
  have hmap : RationalPoints.map (mulBy A n) = nsmulAddMonoidHom (α := RationalPoints A) n := by
    refine DFunLike.ext _ _ fun x ↦ ?_
    rw [RationalPoints.map_mulBy]
    exact natCast_zsmul x n
  have hker_eq : (nsmulAddMonoidHom (α := RationalPoints A) n).ker =
      AddSubgroup.torsionBy (RationalPoints A) (n : ℤ) := by
    ext x
    rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply, AddSubgroup.torsionBy.nsmul_iff]
  rw [hmap, ← AddSubgroup.index_eq_card, ← hker_eq,
    e.index_range_nsmulAddMonoidHom n, e.card_ker_nsmulAddMonoidHom n]
  have hprod :
      nsmulAddMonoidHom
          (α := (Fin (mordellWeilRank A) → ℤ) × AddCommGroup.torsion (RationalPoints A)) n =
        (nsmulAddMonoidHom (α := Fin (mordellWeilRank A) → ℤ) n).prodMap
          (nsmulAddMonoidHom (α := AddCommGroup.torsion (RationalPoints A)) n) := by
    ext x <;> simp
  have hkerF : (nsmulAddMonoidHom (α := Fin (mordellWeilRank A) → ℤ) n).ker = ⊥ :=
    (AddMonoidHom.ker_eq_bot_iff _).mpr
      (AddSubgroup.nsmulAddMonoidHom_injective_of_isTorsionFree hn.ne')
  rw [hprod, AddMonoidHom.range_prodMap, AddSubgroup.index_prod, AddSubgroup.index_range_nsmul,
    Module.finrank_fin_fun, AddSubgroup.index_range, AddMonoidHom.ker_prodMap,
    Nat.card_congr (AddSubgroup.prodEquiv _ _).toEquiv, Nat.card_prod, hkerF]
  simp

/-- For an isogeny `f : A ⟶ B` with `A(K)` finitely generated, the kernel of `f_* : A(K) →+ B(K)`
is finite. -/
theorem IsIsogeny.finite_ker_rationalPointsMap_of_fg {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f) [AddGroup.FG (RationalPoints A)] :
    Finite (RationalPoints.map f).ker := by
  have : Finite (AddCommGroup.torsion (RationalPoints A)) := finite_torsion_of_fg A
  refine Finite.of_injective
    (fun x : (RationalPoints.map f).ker ↦
      (⟨x.val, isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨degree f, IsIsogeny.degree_pos hf, by
        have h1 : RationalPoints.map (f ≫ IsIsogeny.dual hf) x.val =
            ((degree f : ℕ) : ℤ) • x.val := by
          rw [IsIsogeny.comp_dual hf, RationalPoints.map_mulBy]
          rfl
        have hx : RationalPoints.map f x.val = 0 := x.property
        rw [← natCast_zsmul, ← h1, RationalPoints.map_comp, AddMonoidHom.comp_apply, hx,
          map_zero]⟩⟩ : AddCommGroup.torsion (RationalPoints A))) ?_
  intro x y hxy
  exact Subtype.ext
    (congrArg (Subtype.val : AddCommGroup.torsion (RationalPoints A) → _) hxy)

/-- For an isogeny `f : A ⟶ B` with `B(K)` finitely generated, the cokernel quotient
`B(K) ⧸ (f_*(A(K)))` is finite. -/
theorem IsIsogeny.finite_quotient_range_rationalPointsMap_of_fg {A B : AbelianVariety K}
    {f : A ⟶ B} (hf : IsIsogeny f) [AddGroup.FG (RationalPoints B)] :
    Finite (RationalPoints B ⧸ (RationalPoints.map f).range) := by
  have hfinTor : Finite (AddCommGroup.torsion (RationalPoints B)) := finite_torsion_of_fg B
  have hfinBy : Finite (AddSubgroup.torsionBy (RationalPoints B) ((degree f : ℕ) : ℤ)) :=
    Finite.of_injective
      (fun x : AddSubgroup.torsionBy (RationalPoints B) ((degree f : ℕ) : ℤ) ↦
        (⟨x.val, isOfFinAddOrder_iff_nsmul_eq_zero.mpr
          ⟨degree f, IsIsogeny.degree_pos hf, AddSubgroup.torsionBy.nsmul_iff.mp x.property⟩⟩ :
          AddCommGroup.torsion (RationalPoints B)))
      fun _ _ h ↦ Subtype.ext
        (congrArg (Subtype.val : AddCommGroup.torsion (RationalPoints B) → _) h)
  have hcard_pos :
      0 < Nat.card (RationalPoints B ⧸ (RationalPoints.map (mulBy B (degree f))).range) := by
    rw [natCard_quotient_range_mulBy_eq_of_fg B (IsIsogeny.degree_pos hf)]
    exact Nat.mul_pos (pow_pos (IsIsogeny.degree_pos hf) _) Nat.card_pos
  have : Finite (RationalPoints B ⧸ (RationalPoints.map (mulBy B (degree f))).range) :=
    Nat.finite_of_card_ne_zero hcard_pos.ne'
  have hle : (RationalPoints.map (mulBy B (degree f))).range ≤ (RationalPoints.map f).range := by
    rintro y ⟨b, rfl⟩
    refine ⟨RationalPoints.map (IsIsogeny.dual hf) b, ?_⟩
    rw [← AddMonoidHom.comp_apply, ← RationalPoints.map_comp, IsIsogeny.dual_comp hf]
  let π : (RationalPoints B ⧸ (RationalPoints.map (mulBy B (degree f))).range) →+
      (RationalPoints B ⧸ (RationalPoints.map f).range) :=
    QuotientAddGroup.map _ _ (AddMonoidHom.id (RationalPoints B)) (by simpa using hle)
  refine Finite.of_surjective π fun q ↦ ?_
  induction q using QuotientAddGroup.induction_on with
  | H b => exact ⟨QuotientAddGroup.mk b, rfl⟩

/-- If `(A.baseChange L)(L)` is finitely generated for a field extension `L / K`, then the
Mordell–Weil rank of `A` does not decrease under base change to `L`. -/
theorem mordellWeilRank_le_baseChange_of_fg (A : AbelianVariety K) (L : Type u) [Field L]
    [Algebra K L] [hfgL : AddGroup.FG (RationalPoints (A.baseChange L))] :
    mordellWeilRank A ≤ mordellWeilRank (A.baseChange L) := by
  have : Module.Finite ℤ (RationalPoints (A.baseChange L)) := Module.Finite.iff_addGroup_fg.mpr hfgL
  rw [mordellWeilRank_def, mordellWeilRank_def]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (RationalPoints.baseChangeMap A L).toIntLinearMap)
    (RationalPoints.baseChangeMap_injective A L)

end FinitelyGeneratedConsequences

/-! ### Structural consequences of `mordellWeil_fg` over number fields -/

section MordellWeilRankCorollaries

/-- Bundled structural consequences of `mordellWeil_fg` for an abelian variety `A` over a number
field `K`:
1. canonical-rank splitting `A(K) ≃+ (Fin (mordellWeilRank A) → ℤ) × A(K)_tors`;
2. additivity of `mordellWeilRank` on products `A.prod B`;
3. isogeny invariance of `mordellWeilRank` and finiteness of kernel and cokernel on `K`-points;
4. rank vanishing iff `Finite A(K)` and positive rank iff `Infinite A(K)`;
5. countability of `A(K)`;
6. exact weak Mordell–Weil index `|A(K) / [n]A(K)| = n^r * |A(K)[n]|` for every `n > 0`;
7. rank monotonicity and torsion finiteness under every finite field extension `L / K`;
8. free `ℤ^R`-embedding characterization `∃ φ : (Fin R → ℤ) →+ A(K), Injective φ ↔ R ≤ rank`. -/
theorem mordellWeil_rank_consequences_of_numberField {K : Type u} [Field K] [NumberField K]
    (A : AbelianVariety K) :
    Nonempty (RationalPoints A ≃+
      (Fin (mordellWeilRank A) → ℤ) × AddCommGroup.torsion (RationalPoints A)) ∧
    (∀ B : AbelianVariety K,
      mordellWeilRank (A.prod B) = mordellWeilRank A + mordellWeilRank B) ∧
    (∀ {B : AbelianVariety K} {f : A ⟶ B}, IsIsogeny f →
      mordellWeilRank A = mordellWeilRank B ∧
      Finite (RationalPoints.map f).ker ∧
      Finite (RationalPoints B ⧸ (RationalPoints.map f).range)) ∧
    (mordellWeilRank A = 0 ↔ Finite (RationalPoints A)) ∧
    (0 < mordellWeilRank A ↔ Infinite (RationalPoints A)) ∧
    Countable (RationalPoints A) ∧
    (∀ {n : ℕ}, 0 < n →
      Nat.card (RationalPoints A ⧸ (RationalPoints.map (mulBy A n)).range) =
        n ^ mordellWeilRank A * Nat.card (AddSubgroup.torsionBy (RationalPoints A) (n : ℤ))) ∧
    (∀ (L : Type u) [Field L] [Algebra K L] [FiniteDimensional K L],
      mordellWeilRank A ≤ mordellWeilRank (A.baseChange L) ∧
      Finite (AddCommGroup.torsion (RationalPoints (A.baseChange L)))) ∧
    (∀ R : ℕ, (∃ φ : (Fin R → ℤ) →+ RationalPoints A, Function.Injective φ) ↔
      R ≤ mordellWeilRank A) :=
  have := mordellWeil_fg A
  ⟨nonempty_addEquiv_fin_mordellWeilRank_prod_torsion_of_fg A,
   fun B ↦ by have := mordellWeil_fg B; exact mordellWeilRank_prod_of_fg A B,
   fun {B _} hf ↦ by
     have := mordellWeil_fg B
     exact ⟨mordellWeilRank_eq_of_isIsogeny_of_fg hf,
       hf.finite_ker_rationalPointsMap_of_fg,
       hf.finite_quotient_range_rationalPointsMap_of_fg⟩,
   mordellWeilRank_eq_zero_iff_finite_of_fg A,
   mordellWeilRank_pos_iff_infinite_of_fg A,
   countable_rationalPoints_of_fg A,
   fun hn ↦ natCard_quotient_range_mulBy_eq_of_fg A hn,
   fun L _ _ _ ↦ by
     have : NumberField L := NumberField.of_module_finite (K := K) (L := L)
     have := mordellWeil_fg (A.baseChange L)
     exact ⟨mordellWeilRank_le_baseChange_of_fg A L, finite_torsion_of_fg (A.baseChange L)⟩,
   fun R ↦ exists_injective_fin_int_iff_le_mordellWeilRank_of_fg A R⟩

end MordellWeilRankCorollaries

end

end TauCeti.AlgebraicGeometry.AbelianVariety

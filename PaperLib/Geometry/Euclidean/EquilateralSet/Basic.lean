module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Equilateral Sets, Equilateral Dimension, and Kusner's Conjecture

This module develops the foundational distance-geometric theory of equilateral sets and equilateral
dimension (`PaperLib.Metric.equilateralDim`) in general distance spaces, normed spaces, and finite-
and infinite-dimensional $\ell_p$ spaces, together with canonical `Prop` formulations of Kusner's
conjectures and Walsh–Hadamard character orthogonality over `Fin k → ZMod 2`:

- **Core definitions and basic API**: `PaperLib.Metric.IsEquilateralWith`,
  `PaperLib.Metric.IsEquilateral`, and the `ℕ∞`-valued supremum `PaperLib.Metric.equilateralDim`
  over `[Dist X]`, finite-subset supremum equivalence
  (`PaperLib.Metric.equilateralDim_eq_iSup_finite`), subset monotonicity, isometric invariance
  (`PaperLib.Isometry.equilateralDim_le`, `PaperLib.IsometryEquiv.equilateralDim_eq`), translation
  and nonzero real scalar-multiplication invariance in real seminormed spaces, unit-distance
  normalization (`PaperLib.Metric.IsEquilateralWith.exists_smul_isEquilateralWith_one`,
  `PaperLib.Metric.equilateralDim_eq_iSup_isEquilateralWith_one`), and exact values on empty,
  subsingleton, two-point (`PaperLib.Metric.equilateralDim_of_natCard_eq_two`), and one-dimensional
  (`PaperLib.Metric.equilateralDim ℝ = 2`) spaces.
- **Haar ball-packing finiteness and attainment**: in any finite-dimensional real normed space `E`
  of dimension $d = \mathrm{finrank}_{\mathbb{R}} E$, additive Haar volume comparison of disjoint
  open balls of radius $r / 2$ inside a ball of radius $3r / 2$ yields finiteness
  (`PaperLib.Metric.IsEquilateral.finite_of_finiteDimensional`) and
  `S.encard ≤ 3 ^ Module.finrank ℝ E` for every equilateral set `S ⊆ E`
  (`PaperLib.Metric.encard_le_three_pow_finrank_of_isEquilateral`), whence
  `PaperLib.Metric.equilateralDim E` is finite and attained by a finite (and `1`-equilateral)
  subset (`PaperLib.Metric.exists_isEquilateral_encard_eq_equilateralDim`,
  `PaperLib.Metric.exists_isEquilateralWith_one_encard_eq_equilateralDim`).
- **Benchmark contrast witnesses and classical $\ell_p^n$ bounds**: infinite equilateral dimension
  `PaperLib.Metric.equilateralDim (lp (fun _ : ℕ ↦ ℝ) 2) = ⊤`
  (`PaperLib.Metric.equilateralDim_lp_nat_two`), the planar $\ell_\infty^2$ lower bound
  `4 ≤ PaperLib.Metric.equilateralDim (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))`
  (`PaperLib.Metric.four_le_equilateralDim_piLp_top_two`), the $\ell_1^n$ cross-polytope vertex set
  `PaperLib.Metric.piLpOneCrossPolytope` and lower bound
  `2 * n ≤ PaperLib.Metric.equilateralDim (PiLp 1 (fun _ : Fin n ↦ ℝ))`
  (`PaperLib.Metric.two_mul_le_equilateralDim_piLp_one`), the $\ell_p^n$ regular simplex
  `PaperLib.Metric.piLpSimplex` (with unique negative apex parameter
  `PaperLib.Metric.lpSimplexParam`) and lower bound
  `n + 1 ≤ PaperLib.Metric.equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ))` for
  $p \ge 1$ (`PaperLib.Metric.add_one_le_equilateralDim_piLp`), and exact values for $n = 0, 1$.
- **Kusner conjecture predicates**: `PaperLib.Metric.KusnerL1Conjecture`,
  `PaperLib.Metric.KusnerProperty`, and `PaperLib.Metric.KusnerFullConjecture`.
- **Walsh–Hadamard character orthogonality over $\mathbb{F}_2^k$**: the multiplicative sign
  character `PaperLib.ZMod.twoSign : ZMod 2 → ℝ` and the exact half-cardinality hyperplane/coset
  splits `PaperLib.ZMod.card_filter_dotProduct_eq_zero` and
  `PaperLib.ZMod.card_filter_dotProduct_eq_one` for nonzero vectors `v : Fin k → ZMod 2`.

## Main definitions

- `PaperLib.Metric.IsEquilateralWith`, `PaperLib.Metric.IsEquilateral`,
  `PaperLib.Metric.equilateralDim`
- `PaperLib.Metric.piLpOneCrossPolytope`, `PaperLib.Metric.lpSimplexParam`,
  `PaperLib.Metric.piLpSimplex`
- `PaperLib.Metric.KusnerL1Conjecture`, `PaperLib.Metric.KusnerProperty`,
  `PaperLib.Metric.KusnerFullConjecture`
- `PaperLib.ZMod.twoSign`

## Main results

- `PaperLib.Metric.equilateralDim_eq_iSup_finite`, `PaperLib.Metric.isEquilateral_iff_pairwise_eq`,
  `PaperLib.Metric.isEquilateral_iff_exists_pos`
- `PaperLib.Metric.le_equilateralDim_of_isEquilateral`,
  `PaperLib.Metric.natCast_ncard_le_equilateralDim_of_isEquilateral`,
  `PaperLib.Metric.equilateralDim_le_iff`
- `PaperLib.Isometry.isEquilateralWith_image_iff`, `PaperLib.Isometry.isEquilateral_image_iff`,
  `PaperLib.Isometry.equilateralDim_le`, `PaperLib.IsometryEquiv.equilateralDim_eq`
- `PaperLib.Metric.IsEquilateralWith.exists_smul_isEquilateralWith_one`,
  `PaperLib.Metric.equilateralDim_eq_iSup_isEquilateralWith_one`,
  `PaperLib.Metric.equilateralDim_of_natCard_eq_two`, `PaperLib.Metric.equilateralDim_real`
- `PaperLib.Metric.encard_le_three_pow_finrank_of_isEquilateral`,
  `PaperLib.Metric.IsEquilateral.finite_of_finiteDimensional`,
  `PaperLib.Metric.equilateralDim_le_three_pow_finrank`,
  `PaperLib.Metric.exists_isEquilateral_encard_eq_equilateralDim_of_lt_top`,
  `PaperLib.Metric.exists_isEquilateral_encard_eq_equilateralDim`,
  `PaperLib.Metric.exists_isEquilateralWith_one_encard_eq_equilateralDim`
- `PaperLib.Metric.equilateralDim_lp_nat_two`,
  `PaperLib.Metric.four_le_equilateralDim_piLp_top_two`,
  `PaperLib.Metric.isEquilateralWith_piLpOneCrossPolytope`,
  `PaperLib.Metric.ncard_piLpOneCrossPolytope`,
  `PaperLib.Metric.two_mul_le_equilateralDim_piLp_one`,
  `PaperLib.Metric.existsUnique_lpSimplexParam`, `PaperLib.Metric.isEquilateralWith_piLpSimplex`,
  `PaperLib.Metric.ncard_piLpSimplex`, `PaperLib.Metric.add_one_le_equilateralDim_piLp`,
  `PaperLib.Metric.equilateralDim_piLp_zero`, `PaperLib.Metric.equilateralDim_piLp_fin_one`
- `PaperLib.ZMod.twoSign_add`, `PaperLib.ZMod.abs_twoSign_sub_twoSign`,
  `PaperLib.ZMod.card_filter_dotProduct_eq_zero`, `PaperLib.ZMod.card_filter_dotProduct_eq_one`,
  `PaperLib.ZMod.card_filter_dotProduct_eq_zero_of_pos`,
  `PaperLib.ZMod.card_filter_dotProduct_eq_one_of_pos`,
  `PaperLib.ZMod.sum_twoSign_dotProduct_eq_zero`

## References

- C. M. Petty, *Equilateral sets in Minkowski spaces*, Proc. Amer. Math. Soc. **29** (1971),
  369–374, DOI `10.1090/s0002-9939-1971-0275294-8`.
- R. K. Guy, *An olla-podrida of open problems, often oddly posed*, Amer. Math. Monthly **90**
  (1983), 196–200, DOI `10.1080/00029890.1983.11971188`.
- A. C. Thompson, *Minkowski Geometry*, Encyclopedia Math. Appl. **63**, Cambridge University Press,
  1996, DOI `10.1017/cbo9781107325845`.
- J. H. Koolen, M. Laurent, and A. Schrijver, *Equilateral dimension of the rectilinear space*,
  Des. Codes Cryptogr. **21** (2000), 149–164, DOI `10.1023/a:1008391712305`.
- J. Matoušek, *Lectures on Discrete Geometry*, Grad. Texts in Math. **212**, Springer, New York,
  2002, DOI `10.1007/978-1-4613-0039-7`.
- N. Alon and P. Pudlák, *Equilateral sets in $\ell_p^n$*, Geom. Funct. Anal. **13** (2003),
  467–482, DOI `10.1007/s00039-003-0418-7`.
* Nathan Xiong, *Kusner's conjecture is false for $p>4$*, arXiv:2609.14794 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped ENNReal NNReal Pointwise
open Metric (ball ball_disjoint_ball mem_ball isOpen_ball nonempty_ball)

/-! ### 1. Equilateral Sets and Equilateral Dimension -/

namespace PaperLib.Metric

section Dist

/-- A subset `S` of a distance space `X` is *equilateral with common distance `r`* if every pair of
distinct points in `S` lies at distance `r`. -/
def IsEquilateralWith {X : Type*} [Dist X] (r : ℝ) (S : Set X) : Prop :=
  S.Pairwise fun x y ↦ dist x y = r

theorem isEquilateralWith_def {X : Type*} [Dist X] (r : ℝ) (S : Set X) :
    IsEquilateralWith r S = (S.Pairwise fun x y ↦ dist x y = r) := by
  rfl

@[grind =]
theorem isEquilateralWith_iff {X : Type*} [Dist X] {r : ℝ} {S : Set X} :
    IsEquilateralWith r S ↔ ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → x ≠ y → dist x y = r :=
  Iff.rfl

/-- A subset `S` of a distance space `X` is *equilateral* if all pairs of distinct points in `S`
share a common real distance `r`. -/
def IsEquilateral {X : Type*} [Dist X] (S : Set X) : Prop :=
  ∃ r : ℝ, IsEquilateralWith r S

theorem isEquilateral_def {X : Type*} [Dist X] (S : Set X) :
    IsEquilateral S = ∃ r : ℝ, IsEquilateralWith r S := by
  rfl

@[grind =]
theorem isEquilateral_iff_exists {X : Type*} [Dist X] {S : Set X} :
    IsEquilateral S ↔ ∃ r : ℝ, IsEquilateralWith r S :=
  Iff.rfl

/-- Quantifier-free characterization of `PaperLib.Metric.IsEquilateral`: every two pairs of
distinct points in `S` have equal distances. -/
theorem isEquilateral_iff_pairwise_eq {X : Type*} [Dist X] {S : Set X} :
    IsEquilateral S ↔
      ∀ ⦃x₁⦄, x₁ ∈ S → ∀ ⦃y₁⦄, y₁ ∈ S → x₁ ≠ y₁ →
        ∀ ⦃x₂⦄, x₂ ∈ S → ∀ ⦃y₂⦄, y₂ ∈ S → x₂ ≠ y₂ → dist x₁ y₁ = dist x₂ y₂ := by
  constructor
  · rintro ⟨r, hr⟩ x₁ hx₁ y₁ hy₁ hne₁ x₂ hx₂ y₂ hy₂ hne₂
    rw [hr hx₁ hy₁ hne₁, hr hx₂ hy₂ hne₂]
  · intro h
    by_cases hpair : ∃ x₁ ∈ S, ∃ y₁ ∈ S, x₁ ≠ y₁
    · obtain ⟨x₁, hx₁, y₁, hy₁, hne₁⟩ := hpair
      exact ⟨dist x₁ y₁, fun x hx y hy hxy ↦ h hx hy hxy hx₁ hy₁ hne₁⟩
    · push Not at hpair
      exact ⟨1, fun x hx y hy hxy ↦ (hxy (hpair x hx y hy)).elim⟩

/-- The empty set is `r`-equilateral for every `r : ℝ`. -/
theorem isEquilateralWith_empty {X : Type*} [Dist X] (r : ℝ) :
    IsEquilateralWith r (∅ : Set X) :=
  Set.pairwise_empty _

/-- The empty set is equilateral in every distance space. -/
theorem isEquilateral_empty {X : Type*} [Dist X] :
    IsEquilateral (∅ : Set X) :=
  ⟨1, isEquilateralWith_empty 1⟩

/-- Every singleton `{x}` is `r`-equilateral for every `r : ℝ`. -/
theorem isEquilateralWith_singleton {X : Type*} [Dist X] (r : ℝ) (x : X) :
    IsEquilateralWith r ({x} : Set X) :=
  Set.pairwise_singleton x _

/-- Every singleton `{x}` is equilateral in every distance space. -/
theorem isEquilateral_singleton {X : Type*} [Dist X] (x : X) :
    IsEquilateral ({x} : Set X) :=
  ⟨1, isEquilateralWith_singleton 1 x⟩

/-- Any subset of an `r`-equilateral set is `r`-equilateral. -/
theorem IsEquilateralWith.mono {X : Type*} [Dist X] {r : ℝ} {S T : Set X}
    (hT : IsEquilateralWith r T) (hST : S ⊆ T) : IsEquilateralWith r S :=
  Set.Pairwise.mono hST hT

/-- Any subset of an equilateral set is equilateral. -/
theorem IsEquilateral.mono {X : Type*} [Dist X] {S T : Set X}
    (hT : IsEquilateral T) (hST : S ⊆ T) : IsEquilateral S :=
  let ⟨r, hr⟩ := hT
  ⟨r, hr.mono hST⟩

/-- The *equilateral dimension* (or maximum equilateral set cardinality) of a distance space `X`,
valued in `ℕ∞`, defined as the supremum of `S.encard` over all equilateral subsets `S ⊆ X`. -/
noncomputable def equilateralDim (X : Type*) [Dist X] : ℕ∞ :=
  ⨆ (S : Set X) (_ : IsEquilateral S), S.encard

theorem equilateralDim_def (X : Type*) [Dist X] :
    equilateralDim X = ⨆ (S : Set X) (_ : IsEquilateral S), S.encard := by
  rfl

/-- Every equilateral subset `S ⊆ X` has extended cardinality at most `equilateralDim X`. -/
theorem le_equilateralDim_of_isEquilateral {X : Type*} [Dist X] {S : Set X}
    (hS : IsEquilateral S) : S.encard ≤ equilateralDim X :=
  le_iSup₂ (f := fun (T : Set X) (_ : IsEquilateral T) ↦ T.encard) S hS

/-- Every finite equilateral subset `S ⊆ X` has `(S.ncard : ℕ∞) ≤ equilateralDim X`. -/
theorem natCast_ncard_le_equilateralDim_of_isEquilateral {X : Type*} [Dist X] {S : Set X}
    (hS : IsEquilateral S) (hfin : S.Finite) : (S.ncard : ℕ∞) ≤ equilateralDim X :=
  hfin.cast_ncard_eq.trans_le (le_equilateralDim_of_isEquilateral hS)

/-- Upper-bound characterization of `PaperLib.Metric.equilateralDim`. -/
theorem equilateralDim_le_iff {X : Type*} [Dist X] {m : ℕ∞} :
    equilateralDim X ≤ m ↔ ∀ S : Set X, IsEquilateral S → S.encard ≤ m :=
  iSup₂_le_iff

/-- Because every infinite equilateral set contains arbitrarily large finite equilateral subsets,
`PaperLib.Metric.equilateralDim X` coincides with the supremum of `S.encard` restricted to finite
equilateral subsets `S ⊆ X`. -/
theorem equilateralDim_eq_iSup_finite (X : Type*) [Dist X] :
    equilateralDim X = ⨆ (S : Set X) (_ : IsEquilateral S) (_ : S.Finite), S.encard := by
  refine le_antisymm ?_ (iSup₂_le fun S hS ↦ iSup_le fun _ ↦ le_equilateralDim_of_isEquilateral hS)
  rw [equilateralDim_le_iff]
  intro S hS
  by_cases hfin : S.Finite
  · exact le_iSup_of_le S (le_iSup_of_le hS (le_iSup (fun _ : S.Finite ↦ S.encard) hfin))
  · have hinf : S.Infinite := hfin
    have htop : (⨆ (T : Set X) (_ : IsEquilateral T) (_ : T.Finite), T.encard) = ⊤ := by
      rw [ENat.eq_top_iff_forall_gt]
      intro m
      obtain ⟨F, hFS, hFcard⟩ := hinf.exists_subset_card_eq (m + 1)
      have hFeq : IsEquilateral (F : Set X) := hS.mono hFS
      have hFfin : (F : Set X).Finite := F.finite_toSet
      have hle : (F : Set X).encard ≤
          ⨆ (T : Set X) (_ : IsEquilateral T) (_ : T.Finite), T.encard :=
        le_iSup_of_le (F : Set X)
          (le_iSup_of_le hFeq (le_iSup (fun _ : (F : Set X).Finite ↦ (F : Set X).encard) hFfin))
      have hcard : (F : Set X).encard = ((m + 1 : ℕ) : ℕ∞) := by
        rw [Set.encard_coe_eq_coe_finsetCard, hFcard]
      exact (Nat.cast_lt.mpr (Nat.lt_succ_self m)).trans_le (hcard ▸ hle)
    rw [htop]
    exact le_top

/-- An empty distance space has equilateral dimension `0` (attained by `∅`). -/
@[simp]
theorem equilateralDim_of_isEmpty (X : Type*) [Dist X] [IsEmpty X] :
    equilateralDim X = 0 := by
  rw [← nonpos_iff_eq_zero, equilateralDim_le_iff]
  intro S _
  simp [Set.eq_empty_of_isEmpty S]

/-- Every nonempty distance space has equilateral dimension at least `1`. -/
theorem one_le_equilateralDim (X : Type*) [Dist X] [Nonempty X] :
    1 ≤ equilateralDim X := by
  obtain ⟨x⟩ := ‹Nonempty X›
  simpa using le_equilateralDim_of_isEquilateral (isEquilateral_singleton x)

/-- A nonempty subsingleton distance space has equilateral dimension `1`. -/
@[simp]
theorem equilateralDim_of_subsingleton (X : Type*) [Dist X] [Nonempty X] [Subsingleton X] :
    equilateralDim X = 1 := by
  refine le_antisymm ?_ (one_le_equilateralDim X)
  rw [equilateralDim_le_iff]
  intro S _
  exact Set.encard_le_one_iff_subsingleton.mpr S.subsingleton_of_subsingleton

private lemma natCast_succ_le_of_lt {k : ℕ} {b : ℕ∞} (h : (k : ℕ∞) < b) :
    ((k + 1 : ℕ) : ℕ∞) ≤ b := by
  cases b with
  | top => exact le_top
  | coe m => exact ENat.natCast_le_natCast.mpr (ENat.natCast_lt_natCast.mp h)

/-- Whenever `equilateralDim X < ⊤`, the supremum `equilateralDim X` is attained by a finite
equilateral subset `S ⊆ X`. -/
theorem exists_isEquilateral_encard_eq_equilateralDim_of_lt_top {X : Type*} [Dist X]
    (h : equilateralDim X < ⊤) :
    ∃ S : Set X, IsEquilateral S ∧ S.Finite ∧ S.encard = equilateralDim X := by
  have hcoe : ((equilateralDim X).toNat : ℕ∞) = equilateralDim X := ENat.natCast_toNat h.ne
  rcases eq_zero_or_pos (equilateralDim X).toNat with h0 | hpos
  · rw [h0, Nat.cast_zero] at hcoe
    exact ⟨∅, isEquilateral_empty, Set.finite_empty, by simp [← hcoe]⟩
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    have hlt : (m : ℕ∞) < equilateralDim X := by
      rw [← hcoe, hm]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
    simp only [equilateralDim_def, lt_iSup_iff, exists_prop] at hlt
    obtain ⟨S, hS, hmS⟩ := hlt
    have hle : S.encard ≤ ((m + 1 : ℕ) : ℕ∞) :=
      (le_equilateralDim_of_isEquilateral hS).trans_eq (by rw [← hcoe, hm])
    have hge : ((m + 1 : ℕ) : ℕ∞) ≤ S.encard := natCast_succ_le_of_lt hmS
    have heq : S.encard = equilateralDim X := by
      rw [← hcoe, hm]
      exact le_antisymm hle hge
    exact ⟨S, hS, Set.encard_lt_top_iff.mp (heq.trans_lt h), heq⟩

end Dist

section MetricAndIsometry

/-- In a metric space, a subset is equilateral if and only if it is equilateral with some strictly
positive common distance `r > 0`. -/
theorem isEquilateral_iff_exists_pos {X : Type*} [MetricSpace X] {S : Set X} :
    IsEquilateral S ↔ ∃ r > 0, IsEquilateralWith r S := by
  refine ⟨fun ⟨r, hr⟩ ↦ ?_, fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩⟩
  by_cases hpair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · obtain ⟨x, hx, y, hy, hxy⟩ := hpair
    exact ⟨r, hr hx hy hxy ▸ dist_pos.mpr hxy, hr⟩
  · push Not at hpair
    exact ⟨1, zero_lt_one, fun x hx y hy hxy ↦ (hxy (hpair x hx y hy)).elim⟩

/-- Every two-element subset of a pseudometric space is equilateral with distance `dist x y`. -/
theorem isEquilateralWith_pair {X : Type*} [PseudoMetricSpace X] (x y : X) :
    IsEquilateralWith (dist x y) ({x, y} : Set X) := by
  intro a ha b hb hab
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (hab rfl).elim
  · rfl
  · exact dist_comm a b
  · exact (hab rfl).elim

/-- Every two-element subset of a pseudometric space is equilateral. -/
theorem isEquilateral_pair {X : Type*} [PseudoMetricSpace X] (x y : X) :
    IsEquilateral ({x, y} : Set X) :=
  ⟨dist x y, isEquilateralWith_pair x y⟩

/-- Every nontrivial metric space has equilateral dimension at least `2`. -/
theorem two_le_equilateralDim (X : Type*) [MetricSpace X] [Nontrivial X] :
    2 ≤ equilateralDim X := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  simpa [Set.encard_pair hxy] using le_equilateralDim_of_isEquilateral (isEquilateral_pair x y)

/-- Every metric space of cardinality `2` has equilateral dimension `2`. -/
theorem equilateralDim_of_natCard_eq_two {X : Type*} [MetricSpace X] (h : Nat.card X = 2) :
    equilateralDim X = 2 := by
  have hfin : Finite X := Nat.finite_of_card_ne_zero (by omega)
  have hnt : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm ?_ (two_le_equilateralDim X)
  rw [equilateralDim_le_iff]
  intro S _
  calc
    S.encard ≤ (Set.univ : Set X).encard := Set.encard_mono (Set.subset_univ S)
    _ = 2 := by simp [Set.encard_univ, ENat.card_eq_coe_natCard, h]

end MetricAndIsometry

end PaperLib.Metric

namespace PaperLib.Isometry

section IsometryTransfer

open PaperLib.Metric

/-- Isometric embeddings preserve and reflect `PaperLib.Metric.IsEquilateralWith` on images. -/
theorem isEquilateralWith_image_iff {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {r : ℝ} {S : Set X} :
    IsEquilateralWith r (f '' S) ↔ IsEquilateralWith r S := by
  constructor
  · intro h x hx y hy hxy
    rw [← hf.dist_eq x y]
    exact h (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hy) (hf.injective.ne hxy)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [hf.dist_eq x y]
    exact h hx hy (ne_of_apply_ne f hne)

/-- Isometric embeddings preserve and reflect `PaperLib.Metric.IsEquilateral` on images. -/
theorem isEquilateral_image_iff {X Y : Type*} [MetricSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : Isometry f) {S : Set X} :
    IsEquilateral (f '' S) ↔ IsEquilateral S := by
  simp only [isEquilateral_iff_exists, isEquilateralWith_image_iff hf]

/-- An isometric embedding from a metric space `X` into a pseudometric space `Y` induces
`PaperLib.Metric.equilateralDim X ≤ PaperLib.Metric.equilateralDim Y`. -/
theorem equilateralDim_le {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) :
    equilateralDim X ≤ equilateralDim Y := by
  rw [equilateralDim_le_iff]
  intro S hS
  rw [← hf.injective.encard_image S]
  exact le_equilateralDim_of_isEquilateral ((isEquilateral_image_iff hf).mpr hS)

end IsometryTransfer

end PaperLib.Isometry

namespace PaperLib.IsometryEquiv

section IsometryEquivTransfer

open PaperLib.Metric

private theorem isometryEquiv_equilateralDim_le {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    equilateralDim X ≤ equilateralDim Y := by
  rw [equilateralDim_le_iff]
  intro S ⟨r, hr⟩
  rw [← e.injective.encard_image S]
  refine le_equilateralDim_of_isEquilateral ⟨r, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [e.dist_eq x y]
  exact hr hx hy (ne_of_apply_ne e hne)

/-- Isometric equivalences preserve `PaperLib.Metric.equilateralDim`. -/
theorem equilateralDim_eq {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (e : X ≃ᵢ Y) :
    equilateralDim X = equilateralDim Y :=
  le_antisymm (isometryEquiv_equilateralDim_le e) (isometryEquiv_equilateralDim_le e.symm)

end IsometryEquivTransfer

end PaperLib.IsometryEquiv

namespace PaperLib.Metric

section NormedSpace

/-- Left translation in a seminormed additive group preserves
`PaperLib.Metric.IsEquilateralWith`. -/
theorem isEquilateralWith_image_add_left {E : Type*} [SeminormedAddCommGroup E] {r : ℝ}
    {S : Set E} (a : E) :
    IsEquilateralWith r ((a + ·) '' S) ↔ IsEquilateralWith r S := by
  constructor
  · intro h x hx y hy hxy
    simpa [dist_add_left] using h (Set.mem_image_of_mem (a + ·) hx)
      (Set.mem_image_of_mem (a + ·) hy) ((add_right_injective a).ne hxy)
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [dist_add_left]
    exact h hx hy (ne_of_apply_ne (a + ·) hne)

/-- Left translation in a seminormed additive group preserves `PaperLib.Metric.IsEquilateral`. -/
theorem isEquilateral_image_add_left {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (a : E) :
    IsEquilateral ((a + ·) '' S) ↔ IsEquilateral S := by
  simp only [isEquilateral_iff_exists, isEquilateralWith_image_add_left]

/-- Pointwise `vadd` translation in a seminormed additive group preserves
`PaperLib.Metric.IsEquilateralWith`. -/
theorem isEquilateralWith_vadd_set_iff {E : Type*} [SeminormedAddCommGroup E] {r : ℝ} {S : Set E}
    (a : E) :
    IsEquilateralWith r (a +ᵥ S) ↔ IsEquilateralWith r S := by
  simpa [← Set.image_vadd] using isEquilateralWith_image_add_left a

/-- Pointwise `vadd` translation in a seminormed additive group preserves
`PaperLib.Metric.IsEquilateral`. -/
theorem isEquilateral_vadd_set_iff {E : Type*} [SeminormedAddCommGroup E] {S : Set E} (a : E) :
    IsEquilateral (a +ᵥ S) ↔ IsEquilateral S := by
  simpa [← Set.image_vadd] using isEquilateral_image_add_left a

/-- Nonzero real scalar multiplication scales the common distance of an equilateral set by `|c|`. -/
theorem isEquilateralWith_image_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {S : Set E} {c : ℝ} (hc : c ≠ 0) :
    IsEquilateralWith (|c| * r) ((c • ·) '' S) ↔ IsEquilateralWith r S := by
  have hinj : Function.Injective (fun x : E ↦ c • x) := smul_right_injective E hc
  constructor
  · intro h x hx y hy hxy
    have hd : dist (c • x) (c • y) = |c| * r :=
      h (Set.mem_image_of_mem (c • ·) hx) (Set.mem_image_of_mem (c • ·) hy) (hinj.ne hxy)
    rw [dist_smul₀, Real.norm_eq_abs] at hd
    exact mul_left_cancel₀ (abs_ne_zero.mpr hc) hd
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    rw [dist_smul₀, Real.norm_eq_abs, h hx hy (ne_of_apply_ne (c • ·) hne)]

/-- Nonzero real scalar multiplication preserves `PaperLib.Metric.IsEquilateralWith` with scaled
distance `|c| * r`. -/
theorem IsEquilateralWith.image_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} {S : Set E} (hS : IsEquilateralWith r S) {c : ℝ} (hc : c ≠ 0) :
    IsEquilateralWith (|c| * r) ((c • ·) '' S) :=
  (isEquilateralWith_image_smul_iff hc).mpr hS

/-- Nonzero real scalar multiplication preserves `PaperLib.Metric.IsEquilateral`. -/
theorem isEquilateral_image_smul_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {c : ℝ} (hc : c ≠ 0) :
    IsEquilateral ((c • ·) '' S) ↔ IsEquilateral S := by
  constructor
  · rintro ⟨r, hr⟩
    have hr' := hr.image_smul (inv_ne_zero hc)
    have himg : (c⁻¹ • ·) '' ((c • ·) '' S) = S := by
      ext x
      simp [inv_smul_smul₀ hc]
    rw [himg] at hr'
    exact ⟨|c⁻¹| * r, hr'⟩
  · rintro ⟨r, hr⟩
    exact ⟨|c| * r, hr.image_smul hc⟩

/-- Rescaling an `r`-equilateral set with `r > 0` by `r⁻¹` produces a `1`-equilateral set. -/
theorem IsEquilateralWith.image_inv_smul_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} {S : Set E} (hS : IsEquilateralWith r S) (hr : 0 < r) :
    IsEquilateralWith 1 ((r⁻¹ • ·) '' S) := by
  have h := hS.image_smul (inv_ne_zero hr.ne')
  rwa [abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne'] at h

/-- Unit-distance normalization: for `r > 0`, rescaling an `r`-equilateral set `S` by `c = r⁻¹ > 0`
produces a `1`-equilateral set `(c • ·) '' S` of the same extended cardinality. -/
theorem IsEquilateralWith.exists_smul_isEquilateralWith_one {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} {S : Set E} (hS : IsEquilateralWith r S) (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ IsEquilateralWith 1 ((c • ·) '' S) ∧ ((c • ·) '' S).encard = S.encard :=
  ⟨r⁻¹, inv_pos.mpr hr, hS.image_inv_smul_one hr,
    (smul_right_injective E (inv_ne_zero hr.ne')).encard_image S⟩

/-- Every equilateral set in a real normed space can be rescaled to a `1`-equilateral set of the
same extended cardinality. -/
theorem IsEquilateral.exists_isEquilateralWith_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : IsEquilateral S) :
    ∃ T : Set E, IsEquilateralWith 1 T ∧ T.encard = S.encard := by
  obtain ⟨r, hr_pos, hr⟩ := isEquilateral_iff_exists_pos.mp hS
  obtain ⟨c, -, h1, hcard⟩ := hr.exists_smul_isEquilateralWith_one hr_pos
  exact ⟨(c • ·) '' S, h1, hcard⟩

/-- In any real normed space `E`, `PaperLib.Metric.equilateralDim E` equals the supremum of
`S.encard` restricted to `1`-equilateral subsets `S ⊆ E`. -/
theorem equilateralDim_eq_iSup_isEquilateralWith_one (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    equilateralDim E = ⨆ (S : Set E) (_ : IsEquilateralWith 1 S), S.encard := by
  refine le_antisymm ?_ (iSup₂_le fun S hS ↦ le_equilateralDim_of_isEquilateral ⟨1, hS⟩)
  rw [equilateralDim_le_iff]
  intro S hS
  obtain ⟨T, hT1, hTcard⟩ := hS.exists_isEquilateralWith_one
  rw [← hTcard]
  exact le_iSup₂ (f := fun (U : Set E) (_ : IsEquilateralWith 1 U) ↦ U.encard) T hT1

/-- The real line `ℝ` has equilateral dimension `2`: any two distinct reals are equilateral, whereas
no three distinct reals lie at equal pairwise distances. -/
@[simp]
theorem equilateralDim_real : equilateralDim ℝ = 2 := by
  refine le_antisymm ?_ (two_le_equilateralDim ℝ)
  rw [equilateralDim_le_iff]
  intro S ⟨r, hr⟩
  by_contra! hgt
  have hgt' : ((2 : ℕ) : ℕ∞) < S.encard := hgt
  have h3 : ((3 : ℕ) : ℕ∞) ≤ S.encard := natCast_succ_le_of_lt hgt'
  obtain ⟨f, hfS, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective S 3).mp h3
  have h01 : f 0 ≠ f 1 := hfinj.ne (by decide)
  have h12 : f 1 ≠ f 2 := hfinj.ne (by decide)
  have h02 : f 0 ≠ f 2 := hfinj.ne (by decide)
  have hr_pos : 0 < r := hr (hfS 0) (hfS 1) h01 ▸ dist_pos.mpr h01
  have d01 : |f 0 - f 1| = r := by simpa [Real.dist_eq] using hr (hfS 0) (hfS 1) h01
  have d12 : |f 1 - f 2| = r := by simpa [Real.dist_eq] using hr (hfS 1) (hfS 2) h12
  have d02 : |f 0 - f 2| = r := by simpa [Real.dist_eq] using hr (hfS 0) (hfS 2) h02
  rcases eq_or_eq_neg_of_abs_eq d01 with h1 | h1 <;>
    rcases eq_or_eq_neg_of_abs_eq d12 with h2 | h2 <;>
    rcases eq_or_eq_neg_of_abs_eq d02 with h3' | h3'
  all_goals linarith

end NormedSpace

/-! ### 2. Haar Ball-Packing Bound and Attainment in Finite-Dimensional Normed Spaces -/

section FiniteDimensional

/-- In a finite-dimensional real normed space `E`, every equilateral set `S ⊆ E` has extended
cardinality at most `3 ^ Module.finrank ℝ E` by additive Haar ball packing. -/
theorem encard_le_three_pow_finrank_of_isEquilateral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsEquilateral S) :
    S.encard ≤ 3 ^ Module.finrank ℝ E := by
  classical
  set d := Module.finrank ℝ E
  have hpow_eq : (3 : ℕ∞) ^ d = ((3 ^ d : ℕ) : ℕ∞) := by simp
  by_cases hsub : S.Subsingleton
  · refine (Set.encard_le_one_iff_subsingleton.mpr hsub).trans ?_
    rw [hpow_eq, ← Nat.cast_one, Nat.cast_le]
    exact Nat.one_le_pow d 3 (by decide)
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Set.not_subsingleton_iff.mp hsub
    obtain ⟨r, hr⟩ := hS
    have hr_pos : 0 < r := hr hx₀ hy₀ hxy₀ ▸ dist_pos.mpr hxy₀
    rw [hpow_eq]
    by_contra! hlt
    have hcard_le : ((3 ^ d + 1 : ℕ) : ℕ∞) ≤ S.encard := natCast_succ_le_of_lt hlt
    obtain ⟨f, hfS, hfinj⟩ := (Set.le_encard_iff_exists_fin_injective S (3 ^ d + 1)).mp hcard_le
    let F : Finset E := Finset.univ.image f
    have hF_card : F.card = 3 ^ d + 1 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    have hFS : (F : Set E) ⊆ S := by
      intro z hz
      rw [Finset.mem_coe, Finset.mem_image] at hz
      obtain ⟨i, -, rfl⟩ := hz
      exact hfS i
    let _ : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    let μ : MeasureTheory.Measure E := MeasureTheory.Measure.addHaar
    have hdisj : (F : Set E).PairwiseDisjoint fun x ↦ ball x (r / 2) := by
      intro x hx y hy hxy
      exact ball_disjoint_ball (by linarith [hr (hFS hx) (hFS hy) hxy])
    have hsub_ball : (⋃ x ∈ F, ball x (r / 2)) ⊆ ball x₀ (3 * r / 2) := by
      intro z hz
      simp only [Set.mem_iUnion] at hz
      obtain ⟨x, hxF, hzx⟩ := hz
      rw [mem_ball] at hzx ⊢
      have hxx₀ : dist x x₀ ≤ r := by
        rcases eq_or_ne x x₀ with rfl | hne
        · simp [hr_pos.le]
        · exact (hr (hFS hxF) hx₀ hne).le
      linarith [dist_triangle z x x₀]
    have hmeas_le : (∑ x ∈ F, μ (ball x (r / 2))) ≤ μ (ball x₀ (3 * r / 2)) := by
      rw [← MeasureTheory.measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
      exact MeasureTheory.measure_mono hsub_ball
    have hball_half : ∀ x : E,
        μ (ball x (r / 2)) = ENNReal.ofReal ((r / 2) ^ d) * μ (ball (0 : E) 1) :=
      fun x ↦ μ.addHaar_ball_of_pos x (half_pos hr_pos)
    have hball_three :
        μ (ball x₀ (3 * r / 2)) =
          ((3 ^ d : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((r / 2) ^ d) * μ (ball (0 : E) 1)) := by
      rw [μ.addHaar_ball_of_pos x₀ (by positivity),
        show 3 * r / 2 = (3 : ℝ) * (r / 2) by ring, mul_pow,
        ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      congr 2
      rw [ENNReal.ofReal_pow (by positivity), Nat.cast_pow]
      norm_num [d]
    simp only [hball_half, Finset.sum_const, nsmul_eq_mul, hball_three] at hmeas_le
    let c : ℝ≥0∞ := ENNReal.ofReal ((r / 2) ^ d) * μ (ball (0 : E) 1)
    have hunit_ne_zero : μ (ball (0 : E) 1) ≠ 0 :=
      isOpen_ball.measure_ne_zero μ (nonempty_ball.mpr zero_lt_one)
    have hunit_ne_top : μ (ball (0 : E) 1) ≠ ⊤ := MeasureTheory.measure_ball_lt_top.ne
    have hpow_ne_zero : ENNReal.ofReal ((r / 2) ^ d) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (half_pos hr_pos) d)
    have hc_ne_zero : c ≠ 0 := mul_ne_zero hpow_ne_zero hunit_ne_zero
    have hc_ne_top : c ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hunit_ne_top
    have hF_le_ennreal : (F.card : ℝ≥0∞) ≤ ((3 ^ d : ℕ) : ℝ≥0∞) :=
      calc
        (F.card : ℝ≥0∞) = (F.card : ℝ≥0∞) * (c * c⁻¹) := by
          rw [ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, mul_one]
        _ = (F.card : ℝ≥0∞) * c * c⁻¹ := (mul_assoc _ _ _).symm
        _ ≤ ((3 ^ d : ℕ) : ℝ≥0∞) * c * c⁻¹ := by gcongr
        _ = ((3 ^ d : ℕ) : ℝ≥0∞) * (c * c⁻¹) := mul_assoc _ _ _
        _ = ((3 ^ d : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.mul_inv_cancel hc_ne_zero hc_ne_top, mul_one]
    have hF_le : F.card ≤ 3 ^ d := by exact_mod_cast hF_le_ennreal
    omega

/-- Every equilateral subset of a finite-dimensional real normed space is finite. -/
theorem IsEquilateral.finite_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E} (hS : IsEquilateral S) : S.Finite := by
  rw [← Set.encard_lt_top_iff]
  refine (encard_le_three_pow_finrank_of_isEquilateral hS).trans_lt ?_
  rw [show (3 : ℕ∞) ^ Module.finrank ℝ E = ((3 ^ Module.finrank ℝ E : ℕ) : ℕ∞) by simp]
  exact ENat.natCast_lt_top _

/-- In a finite-dimensional real normed space `E`, `equilateralDim E ≤ 3 ^ Module.finrank ℝ E`. -/
theorem equilateralDim_le_three_pow_finrank (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    equilateralDim E ≤ 3 ^ Module.finrank ℝ E :=
  equilateralDim_le_iff.mpr fun _ hS ↦ encard_le_three_pow_finrank_of_isEquilateral hS

/-- In every finite-dimensional real normed space `E`, the equilateral dimension is attained by a
finite equilateral subset `S ⊆ E`. -/
theorem exists_isEquilateral_encard_eq_equilateralDim (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ S : Set E, IsEquilateral S ∧ S.Finite ∧ S.encard = equilateralDim E := by
  refine exists_isEquilateral_encard_eq_equilateralDim_of_lt_top ?_
  refine (equilateralDim_le_three_pow_finrank E).trans_lt ?_
  rw [show (3 : ℕ∞) ^ Module.finrank ℝ E = ((3 ^ Module.finrank ℝ E : ℕ) : ℕ∞) by simp]
  exact ENat.natCast_lt_top _

/-- In every finite-dimensional real normed space `E`, the equilateral dimension is attained by a
finite `1`-equilateral subset `S ⊆ E`. -/
theorem exists_isEquilateralWith_one_encard_eq_equilateralDim (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    ∃ S : Set E, IsEquilateralWith 1 S ∧ S.Finite ∧ S.encard = equilateralDim E := by
  obtain ⟨T, hT, -, hTcard⟩ := exists_isEquilateral_encard_eq_equilateralDim E
  obtain ⟨S, hS1, hScard⟩ := hT.exists_isEquilateralWith_one
  exact ⟨S, hS1, IsEquilateral.finite_of_finiteDimensional ⟨1, hS1⟩, hScard.trans hTcard⟩

end FiniteDimensional

/-! ### 3. Benchmark Contrast Witnesses and Classical $\ell_p^n$ Bounds -/

section BenchmarkAndLpBounds

/-- In the infinite-dimensional Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2`, the standard unit
vectors `{lp.single 2 n 1 | n : ℕ}` form an infinite equilateral set at pairwise distance `√2`, so
`equilateralDim (lp (fun _ : ℕ ↦ ℝ) 2) = ⊤`. -/
theorem equilateralDim_lp_nat_two : equilateralDim (lp (fun _ : ℕ ↦ ℝ) 2) = ⊤ := by
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n 1
  have he_inj : Function.Injective e := by
    intro m n hmn
    by_contra hne
    have hval : (e m) m = (e n) m := congr_arg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x m) hmn
    simp only [e, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
    exact one_ne_zero hval
  have he_eq : IsEquilateralWith (Real.sqrt 2) (Set.range e) := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := ne_of_apply_ne e hne
    let f : ℕ → ℝ := fun i ↦ if i = m then 1 else -1
    have hsum_eq : ∑ i ∈ ({m, n} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) 2 i (f i) =
        e m - e n := by
      rw [Finset.sum_pair hmn]
      simp [e, f, hmn.symm, sub_eq_add_neg]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have hnorm_sq : ‖e m - e n‖ ^ (2 : ℝ) = 2 := by
      rw [← h2, ← hsum_eq, lp.norm_sum_single (by rw [h2]; positivity), Finset.sum_pair hmn, h2]
      norm_num [f, hmn.symm]
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (e m - e n))]
    congr 1
    simpa [Real.rpow_two] using hnorm_sq
  have hinf : (Set.range e).encard = ⊤ := (Set.infinite_range_of_injective he_inj).encard_eq
  exact top_unique (hinf ▸ le_equilateralDim_of_isEquilateral ⟨Real.sqrt 2, he_eq⟩)

/-- In planar $\ell_\infty^2$, the four vertices `{0, 1}^2` lie at pairwise distance `1`, giving
`4 ≤ equilateralDim (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ))`. -/
theorem four_le_equilateralDim_piLp_top_two :
    4 ≤ equilateralDim (PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)) := by
  let b : (Fin 2 → Bool) → PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) :=
    fun f ↦ WithLp.toLp ⊤ fun i ↦ if f i then 1 else 0
  have hb_inj : Function.Injective b := by
    intro f g hfg
    ext i
    have hi := congr_arg (fun x : PiLp ⊤ (fun _ : Fin 2 ↦ ℝ) ↦ x i) hfg
    dsimp [b] at hi
    cases hfi : f i <;> cases hgi : g i <;> simp [hfi, hgi] at hi ⊢
  have hb_eq : IsEquilateralWith 1 (Set.range b) := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hne
    have hfg : f ≠ g := ne_of_apply_ne b hne
    rw [PiLp.dist_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun i ↦ ?_
      dsimp [b]
      cases f i <;> cases g i <;> norm_num
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hfg
      refine le_trans ?_ (le_ciSup (Finite.bddAbove_range _) i)
      dsimp [b]
      cases hfi : f i <;> cases hgi : g i
      · exact (hi (hfi.trans hgi.symm)).elim
      · norm_num
      · norm_num
      · exact (hi (hfi.trans hgi.symm)).elim
  have hcard : (Set.range b).encard = 4 := by
    rw [hb_inj.encard_range, ENat.card_eq_coe_fintype_card]
    decide
  exact hcard ▸ le_equilateralDim_of_isEquilateral ⟨1, hb_eq⟩

/-- The cross-polytope vertex set `C_n = {± e_i | i : Fin n}` in `PiLp 1 (fun _ : Fin n ↦ ℝ)`. -/
def piLpOneCrossPolytope (n : ℕ) : Set (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  {x | ∃ i : Fin n, x = PiLp.single 1 i 1 ∨ x = -PiLp.single 1 i 1}

theorem piLpOneCrossPolytope_def (n : ℕ) :
    piLpOneCrossPolytope n =
      {x | ∃ i : Fin n, x = PiLp.single 1 i 1 ∨ x = -PiLp.single 1 i 1} := by
  rfl

@[grind =]
theorem mem_piLpOneCrossPolytope_iff {n : ℕ} {x : PiLp 1 (fun _ : Fin n ↦ ℝ)} :
    x ∈ piLpOneCrossPolytope n ↔
      ∃ i : Fin n, x = PiLp.single 1 i 1 ∨ x = -PiLp.single 1 i 1 :=
  Iff.rfl

private def crossPolytopeVertex (n : ℕ) (p : Bool × Fin n) : PiLp 1 (fun _ : Fin n ↦ ℝ) :=
  PiLp.single 1 p.2 (if p.1 then 1 else -1)

private lemma piLpOneCrossPolytope_eq_range (n : ℕ) :
    piLpOneCrossPolytope n = Set.range (crossPolytopeVertex n) := by
  ext x
  simp only [mem_piLpOneCrossPolytope_iff, Set.mem_range, Prod.exists, Bool.exists_bool,
    crossPolytopeVertex]
  constructor
  · rintro ⟨i, rfl | rfl⟩
    · exact Or.inr ⟨i, by simp⟩
    · refine Or.inl ⟨i, ?_⟩
      ext j
      by_cases hij : j = i <;> simp [hij]
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨i, Or.inr ?_⟩
      ext j
      by_cases hij : j = i <;> simp [hij]
    · exact ⟨i, Or.inl (by simp)⟩

/-- The cross-polytope vertex set `PaperLib.Metric.piLpOneCrossPolytope n` is finite for every
`n : ℕ`. -/
theorem finite_piLpOneCrossPolytope (n : ℕ) : (piLpOneCrossPolytope n).Finite := by
  rw [piLpOneCrossPolytope_eq_range]
  exact Set.finite_range _

/-- For every `n : ℕ`, the cross-polytope vertex set `PaperLib.Metric.piLpOneCrossPolytope n` in
$\ell_1^n$ is `2`-equilateral. -/
theorem isEquilateralWith_piLpOneCrossPolytope (n : ℕ) :
    IsEquilateralWith 2 (piLpOneCrossPolytope n) := by
  rw [piLpOneCrossPolytope_eq_range]
  rintro _ ⟨⟨s₁, i₁⟩, rfl⟩ _ ⟨⟨s₂, i₂⟩, rfl⟩ hne
  have hp_ne : (s₁, i₁) ≠ (s₂, i₂) := ne_of_apply_ne (crossPolytopeVertex n) hne
  rcases eq_or_ne i₁ i₂ with rfl | hi
  · have hs : s₁ ≠ s₂ := fun hs ↦ hp_ne (congr_arg (·, i₁) hs)
    dsimp [crossPolytopeVertex]
    rw [PiLp.dist_single_same, Real.dist_eq]
    cases s₁ <;> cases s₂ <;> first | exact (hs rfl).elim | norm_num
  · rw [PiLp.dist_eq_sum (by simp : 0 < (1 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    rw [Fintype.sum_eq_add i₁ i₂ hi]
    · simp only [crossPolytopeVertex, PiLp.single_apply, ↓reduceIte, ite_eq_right hi,
        ite_eq_right hi.symm, Real.dist_eq]
      cases s₁ <;> cases s₂ <;> norm_num
    · intro j hj
      simp [crossPolytopeVertex, hj.1, hj.2]

/-- Extended cardinality of the cross-polytope vertex set in $\ell_1^n$: `2 * n`. -/
theorem encard_piLpOneCrossPolytope (n : ℕ) :
    (piLpOneCrossPolytope n).encard = 2 * (n : ℕ∞) := by
  rw [piLpOneCrossPolytope_eq_range]
  have hv_inj : Function.Injective (crossPolytopeVertex n) := by
    rintro ⟨s₁, i₁⟩ ⟨s₂, i₂⟩ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have h1 := congr_arg (fun x : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ x i₁) h
      simp only [crossPolytopeVertex, PiLp.single_apply, ↓reduceIte, ite_eq_right hne] at h1
      cases s₁ <;> norm_num at h1
    subst hi
    have hs := congr_arg (fun x : PiLp 1 (fun _ : Fin n ↦ ℝ) ↦ x i₁) h
    simp only [crossPolytopeVertex, PiLp.single_apply, ↓reduceIte] at hs
    cases h1 : s₁ <;> cases h2 : s₂ <;> simp only [h1, h2, ↓reduceIte] at hs ⊢ <;> norm_num at hs
  rw [hv_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]

/-- Cardinality of the cross-polytope vertex set in $\ell_1^n$: `2 * n`. -/
theorem ncard_piLpOneCrossPolytope (n : ℕ) :
    (piLpOneCrossPolytope n).ncard = 2 * n := by
  have h := (finite_piLpOneCrossPolytope n).cast_ncard_eq.trans (encard_piLpOneCrossPolytope n)
  exact_mod_cast h

/-- Classical $\ell_1^n$ cross-polytope lower bound: the `2 * n` signed standard basis vectors
`± e_i` in `PiLp 1 (fun _ : Fin n ↦ ℝ)` lie at pairwise $\ell_1$ distance `2`, so
`2 * n ≤ equilateralDim (PiLp 1 (fun _ : Fin n ↦ ℝ))`. -/
theorem two_mul_le_equilateralDim_piLp_one (n : ℕ) :
    2 * (n : ℕ∞) ≤ equilateralDim (PiLp 1 (fun _ : Fin n ↦ ℝ)) :=
  encard_piLpOneCrossPolytope n ▸
    le_equilateralDim_of_isEquilateral ⟨2, isEquilateralWith_piLpOneCrossPolytope n⟩

/-- For every real `1 ≤ p` and integer `1 ≤ n`, there exists a unique negative real number `α < 0`
solving `(1 - α) ^ p + (n - 1) * (-α) ^ p = 2`. -/
theorem existsUnique_lpSimplexParam {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    ∃! α : ℝ, α < 0 ∧ (1 - α) ^ p + ((n : ℝ) - 1) * (-α) ^ p = 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ p + ((n : ℝ) - 1) * (-t) ^ p
  have hg_anti : StrictAntiOn g (Set.Iic 0) := by
    intro a _ b hb hab
    dsimp [g]
    have h1 : (1 - b) ^ p < (1 - a) ^ p :=
      Real.rpow_lt_rpow (by linarith [Set.mem_Iic.mp hb]) (by linarith) hp_pos
    have h2 : ((n : ℝ) - 1) * (-b) ^ p ≤ ((n : ℝ) - 1) * (-a) ^ p :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by linarith [Set.mem_Iic.mp hb]) (by linarith) hp_pos.le) hn1
    linarith
  have hg_cont : Continuous g := by
    refine Continuous.add ?_ (continuous_const.mul ?_)
    · exact (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hp_pos.le
    · exact continuous_id.neg.rpow_const fun _ ↦ Or.inr hp_pos.le
  have hg0 : g 0 = 1 := by simp [g, Real.zero_rpow hp_pos.ne']
  have hgm2 : 2 ≤ g (-2) := by
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ p := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3) hp
    have hterm : 0 ≤ ((n : ℝ) - 1) * (2 : ℝ) ^ p := mul_nonneg hn1 (by positivity)
    dsimp [g]
    norm_num
    linarith
  obtain ⟨α, hα_mem, hα_eq⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 0) hg_cont.continuousOn ⟨by linarith, hgm2⟩
  have hα_neg : α < 0 := by
    refine lt_of_le_of_ne hα_mem.2 ?_
    rintro rfl
    linarith
  refine ⟨α, ⟨hα_neg, hα_eq⟩, ?_⟩
  rintro β ⟨hβ_neg, hβ_eq⟩
  exact hg_anti.injOn hβ_neg.le hα_neg.le (hβ_eq.trans hα_eq.symm)

/-- The unique negative root `α < 0` of `(1 - α) ^ p + (n - 1) * (-α) ^ p = 2` for `1 ≤ p` and
`1 ≤ n` (defaulting to `-1` outside that domain). -/
noncomputable def lpSimplexParam (p : ℝ) (n : ℕ) : ℝ :=
  if h : 1 ≤ p ∧ 1 ≤ n then
    (existsUnique_lpSimplexParam h.1 h.2).choose
  else
    -1

theorem lpSimplexParam_def (p : ℝ) (n : ℕ) :
    lpSimplexParam p n =
      if h : 1 ≤ p ∧ 1 ≤ n then (existsUnique_lpSimplexParam h.1 h.2).choose else -1 := by
  rfl

/-- For `1 ≤ p` and `1 ≤ n`, the simplex apex parameter `PaperLib.Metric.lpSimplexParam p n` is
strictly negative. -/
theorem lpSimplexParam_neg {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    lpSimplexParam p n < 0 := by
  have h : 1 ≤ p ∧ 1 ≤ n := ⟨hp, hn⟩
  simpa [lpSimplexParam, h] using (existsUnique_lpSimplexParam hp hn).choose_spec.1.1

/-- Defining equation `(1 - α) ^ p + (n - 1) * (-α) ^ p = 2` for
`α = PaperLib.Metric.lpSimplexParam p n` when `1 ≤ p` and `1 ≤ n`. -/
theorem lpSimplexParam_spec {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) :
    (1 - lpSimplexParam p n) ^ p + ((n : ℝ) - 1) * (-lpSimplexParam p n) ^ p = 2 := by
  have h : 1 ≤ p ∧ 1 ≤ n := ⟨hp, hn⟩
  simpa [lpSimplexParam, h] using (existsUnique_lpSimplexParam hp hn).choose_spec.1.2

/-- Uniqueness of `PaperLib.Metric.lpSimplexParam p n` among negative roots of
`(1 - α) ^ p + (n - 1) * (-α) ^ p = 2`. -/
theorem eq_lpSimplexParam {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : α < 0)
    (heq : (1 - α) ^ p + ((n : ℝ) - 1) * (-α) ^ p = 2) :
    α = lpSimplexParam p n := by
  have h : 1 ≤ p ∧ 1 ≤ n := ⟨hp, hn⟩
  simpa [lpSimplexParam, h] using (existsUnique_lpSimplexParam hp hn).choose_spec.2 α ⟨hα, heq⟩

/-- The regular $(n + 1)$-simplex vertex set `Δ_n = {e_1, …, e_n} ∪ {α ∑_i e_i}` in
`PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)` with `α = PaperLib.Metric.lpSimplexParam p n`. -/
noncomputable def piLpSimplex (p : ℝ) (n : ℕ) :
    Set (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :=
  (Set.range fun i : Fin n ↦ PiLp.single (ENNReal.ofReal p) i (1 : ℝ)) ∪
    {lpSimplexParam p n • ∑ i : Fin n, PiLp.single (ENNReal.ofReal p) i (1 : ℝ)}

theorem piLpSimplex_def (p : ℝ) (n : ℕ) :
    piLpSimplex p n =
      (Set.range fun i : Fin n ↦ PiLp.single (ENNReal.ofReal p) i (1 : ℝ)) ∪
        {lpSimplexParam p n • ∑ i : Fin n, PiLp.single (ENNReal.ofReal p) i (1 : ℝ)} := by
  rfl

@[grind =]
theorem mem_piLpSimplex_iff {p : ℝ} {n : ℕ}
    {x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)} :
    x ∈ piLpSimplex p n ↔
      (∃ i : Fin n, PiLp.single (ENNReal.ofReal p) i (1 : ℝ) = x) ∨
        x = lpSimplexParam p n • ∑ i : Fin n, PiLp.single (ENNReal.ofReal p) i (1 : ℝ) := by
  rw [piLpSimplex_def, Set.mem_union, Set.mem_range, Set.mem_singleton_iff]

private noncomputable def simplexVertex (p : ℝ) (n : ℕ) :
    Option (Fin n) → PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)
  | some i => PiLp.single (ENNReal.ofReal p) i 1
  | none => WithLp.toLp (ENNReal.ofReal p) fun _ ↦ lpSimplexParam p n

private lemma piLpSimplex_eq_range (p : ℝ) (n : ℕ) :
    piLpSimplex p n = Set.range (simplexVertex p n) := by
  ext x
  simp only [mem_piLpSimplex_iff, Set.mem_range, Option.exists, simplexVertex]
  have hsum : lpSimplexParam p n •
      (∑ i : Fin n, PiLp.single (ENNReal.ofReal p) i (1 : ℝ)) =
      WithLp.toLp (ENNReal.ofReal p) (fun _ : Fin n ↦ lpSimplexParam p n) := by
    ext j
    simp
  rw [hsum, or_comm]
  exact or_congr ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩ Iff.rfl

/-- The simplex vertex set `PaperLib.Metric.piLpSimplex p n` is finite for every `p : ℝ` and
`n : ℕ`. -/
theorem finite_piLpSimplex (p : ℝ) (n : ℕ) : (piLpSimplex p n).Finite := by
  rw [piLpSimplex_eq_range]
  exact Set.finite_range _

/-- For every `1 ≤ p` and `n : ℕ`, the simplex vertex set `PaperLib.Metric.piLpSimplex p n` in
$\ell_p^n$ is `2 ^ (1 / p)`-equilateral. -/
theorem isEquilateralWith_piLpSimplex {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    IsEquilateralWith ((2 : ℝ) ^ (1 / p)) (piLpSimplex p n) := by
  rcases eq_zero_or_pos n with rfl | hn_pos
  · intro x _ y _ hxy
    exact (hxy (Subsingleton.elim x y)).elim
  · rw [piLpSimplex_eq_range]
    have hp_pos : 0 < p := zero_lt_one.trans_le hp
    have hq_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp_pos.le
    have hq_pos : 0 < (ENNReal.ofReal p).toReal := hq_toReal.symm ▸ hp_pos
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using hp⟩
    have hα_neg : lpSimplexParam p n < 0 := lpSimplexParam_neg hp hn_pos
    have hα_eq :
        (1 - lpSimplexParam p n) ^ p + ((n : ℝ) - 1) * (-lpSimplexParam p n) ^ p = 2 :=
      lpSimplexParam_spec hp hn_pos
    have hdist_some_none : ∀ i : Fin n,
        dist (simplexVertex p n (some i)) (simplexVertex p n none) = (2 : ℝ) ^ (1 / p) := by
      intro i
      rw [PiLp.dist_eq_sum hq_pos, hq_toReal]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hhead :
          dist (simplexVertex p n (some i) i) (simplexVertex p n none i) ^ p =
            (1 - lpSimplexParam p n) ^ p := by
        have hd : dist (simplexVertex p n (some i) i) (simplexVertex p n none i) =
            1 - lpSimplexParam p n := by
          change dist ((PiLp.single (β := fun _ : Fin n ↦ ℝ) (ENNReal.ofReal p) i 1) i)
            (lpSimplexParam p n) = 1 - lpSimplexParam p n
          rw [PiLp.single_eq_same, Real.dist_eq, abs_of_nonneg (by linarith)]
        rw [hd]
      have htail :
          (∑ k ∈ Finset.univ.erase i,
            dist (simplexVertex p n (some i) k) (simplexVertex p n none k) ^ p) =
            ((n : ℝ) - 1) * (-lpSimplexParam p n) ^ p := by
        have hcongr : ∀ k ∈ Finset.univ.erase i,
            dist (simplexVertex p n (some i) k) (simplexVertex p n none k) ^ p =
              (-lpSimplexParam p n) ^ p := by
          intro k hk
          have hki : k ≠ i := Finset.ne_of_mem_erase hk
          have hd : dist (simplexVertex p n (some i) k) (simplexVertex p n none k) =
              -lpSimplexParam p n := by
            change dist ((PiLp.single (β := fun _ : Fin n ↦ ℝ) (ENNReal.ofReal p) i 1) k)
              (lpSimplexParam p n) = -lpSimplexParam p n
            rw [PiLp.single_apply, ite_eq_right hki, Real.dist_eq, zero_sub, abs_neg,
              abs_of_nonpos hα_neg.le]
          rw [hd]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, nsmul_eq_mul,
          Nat.cast_sub hn_pos, Nat.cast_one]
      rw [hhead, htail, hα_eq]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
    have hab : a ≠ b := ne_of_apply_ne (simplexVertex p n) hne
    cases a with
    | none =>
      cases b with
      | none => exact (hab rfl).elim
      | some j => rw [dist_comm, hdist_some_none j]
    | some i =>
      cases b with
      | none => exact hdist_some_none i
      | some j =>
        have hij : i ≠ j := fun h ↦ hab (congr_arg some h)
        rw [PiLp.dist_eq_sum hq_pos, hq_toReal]
        congr 1
        rw [Fintype.sum_eq_add i j hij]
        · simp only [simplexVertex, PiLp.single_apply, ↓reduceIte, ite_eq_right hij,
            ite_eq_right hij.symm, Real.dist_eq]
          norm_num [Real.one_rpow]
        · intro k hk
          simp [simplexVertex, hk.1, hk.2, Real.zero_rpow hp_pos.ne']

/-- Extended cardinality of the simplex vertex set in $\ell_p^n$ (`1 ≤ p`): `n + 1`. -/
theorem encard_piLpSimplex {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (piLpSimplex p n).encard = (n : ℕ∞) + 1 := by
  rw [piLpSimplex_eq_range]
  have h_inj : Function.Injective (simplexVertex p n) := by
    rcases eq_zero_or_pos n with rfl | hn_pos
    · exact fun a b _ ↦ Subsingleton.elim a b
    · have hα_neg : lpSimplexParam p n < 0 := lpSimplexParam_neg hp hn_pos
      intro a b hab
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some j =>
          have hj : lpSimplexParam p n = 1 := by
            simpa [simplexVertex] using
              congr_arg (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) ↦ x j) hab
          linarith
      | some i =>
        cases b with
        | none =>
          have hi : (1 : ℝ) = lpSimplexParam p n := by
            simpa [simplexVertex] using
              congr_arg (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) ↦ x i) hab
          linarith
        | some j =>
          by_contra hij
          have hi : i ≠ j := fun h ↦ hij (congr_arg some h)
          have hval : (1 : ℝ) = 0 := by
            simpa [simplexVertex, hi] using
              congr_arg (fun x : PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ) ↦ x i) hab
          exact one_ne_zero hval
  rw [h_inj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_option, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one]

/-- Cardinality of the simplex vertex set in $\ell_p^n$ (`1 ≤ p`): `n + 1`. -/
theorem ncard_piLpSimplex {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (piLpSimplex p n).ncard = n + 1 := by
  have h := (finite_piLpSimplex p n).cast_ncard_eq.trans (encard_piLpSimplex hp n)
  exact_mod_cast h

/-- Classical $\ell_p^n$ simplex lower bound: for every real `p ≥ 1` and `n : ℕ`, augmenting the
`n` standard basis vectors by a symmetric negative multiple of the all-ones vector produces `n + 1`
equilateral points in `PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)`. -/
theorem add_one_le_equilateralDim_piLp {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    (n : ℕ∞) + 1 ≤ equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) :=
  encard_piLpSimplex hp n ▸
    le_equilateralDim_of_isEquilateral ⟨(2 : ℝ) ^ (1 / p), isEquilateralWith_piLpSimplex hp n⟩

/-- Zero-dimensional $\ell_p^0$ has equilateral dimension `1` for every `p : ℝ`. -/
theorem equilateralDim_piLp_zero (p : ℝ) :
    equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin 0 ↦ ℝ)) = 1 :=
  equilateralDim_of_subsingleton _

/-- One-dimensional $\ell_p^1$ is isometric to `ℝ` for every `p ≥ 1` and therefore has equilateral
dimension `2`. -/
theorem equilateralDim_piLp_fin_one {p : ℝ} (hp : 1 ≤ p) :
    equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin 1 ↦ ℝ)) = 2 := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hq_toReal : q.toReal = p := ENNReal.toReal_ofReal hp_pos.le
  have : Fact (1 ≤ q) := ⟨by simpa [q] using hp⟩
  let e : PiLp q (fun _ : Fin 1 ↦ ℝ) ≃ᵢ ℝ :=
    { toFun := fun x ↦ x 0
      invFun := fun r ↦ WithLp.toLp q fun _ ↦ r
      left_inv := fun x ↦ by
        ext i
        rw [Subsingleton.elim i 0]
      right_inv := fun _ ↦ rfl
      isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
        dsimp only
        rw [PiLp.dist_eq_sum (hq_toReal ▸ hp_pos), hq_toReal, Fin.sum_univ_one, one_div,
          Real.rpow_rpow_inv dist_nonneg hp_pos.ne'] }
  exact (PaperLib.IsometryEquiv.equilateralDim_eq e).trans equilateralDim_real

end BenchmarkAndLpBounds

/-! ### 4. Kusner Conjecture Predicates -/

section KusnerConjectures

/-- **Kusner's $\ell_1$ conjecture** (R. Kusner, in R. K. Guy, *An olla-podrida of open problems,
often oddly posed*, Amer. Math. Monthly **90** (1983), 196–200): for every integer `n ≥ 1`, the
maximum cardinality of an equilateral subset of $\ell_1^n$ equals `2 * n`. -/
def KusnerL1Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → equilateralDim (PiLp 1 (fun _ : Fin n ↦ ℝ)) = 2 * (n : ℕ∞)

theorem kusnerL1Conjecture_def :
    KusnerL1Conjecture =
      (∀ n : ℕ, 1 ≤ n → equilateralDim (PiLp 1 (fun _ : Fin n ↦ ℝ)) = 2 * (n : ℕ∞)) := by
  rfl

@[grind =]
theorem kusnerL1Conjecture_iff :
    KusnerL1Conjecture ↔
      ∀ n : ℕ, 1 ≤ n → equilateralDim (PiLp 1 (fun _ : Fin n ↦ ℝ)) = 2 * (n : ℕ∞) :=
  Iff.rfl

/-- **Kusner property at exponent `p`** (R. Kusner, in R. K. Guy, *Amer. Math. Monthly* **90**
(1983), 196–200; see also K. J. Swanepoel, *Combinatorial distance geometry in normed spaces*,
Bolyai Soc. Math. Stud. **27** (2018), 407–459): for every integer `n ≥ 1`, the maximum cardinality
of an equilateral subset of $\ell_p^n$ equals `n + 1`. -/
def KusnerProperty (p : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1

theorem kusnerProperty_def (p : ℝ) :
    KusnerProperty p =
      (∀ n : ℕ, 1 ≤ n →
        equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1) := by
  rfl

@[grind =]
theorem kusnerProperty_iff {p : ℝ} :
    KusnerProperty p ↔
      ∀ n : ℕ, 1 ≤ n →
        equilateralDim (PiLp (ENNReal.ofReal p) (fun _ : Fin n ↦ ℝ)) = (n : ℕ∞) + 1 :=
  Iff.rfl

/-- **Kusner's full conjecture** (R. Kusner, in R. K. Guy, *Amer. Math. Monthly* **90** (1983),
196–200): `PaperLib.Metric.KusnerL1Conjecture` holds at $p = 1$, and
`PaperLib.Metric.KusnerProperty p` holds for every real exponent $p > 1$. -/
def KusnerFullConjecture : Prop :=
  KusnerL1Conjecture ∧ ∀ p : ℝ, 1 < p → KusnerProperty p

theorem kusnerFullConjecture_def :
    KusnerFullConjecture = (KusnerL1Conjecture ∧ ∀ p : ℝ, 1 < p → KusnerProperty p) := by
  rfl

@[grind =]
theorem kusnerFullConjecture_iff :
    KusnerFullConjecture ↔ KusnerL1Conjecture ∧ ∀ p : ℝ, 1 < p → KusnerProperty p :=
  Iff.rfl

end KusnerConjectures

end PaperLib.Metric

/-! ### 5. Walsh–Hadamard Character Orthogonality over `Fin k → ZMod 2` -/

namespace PaperLib.ZMod

private lemma eq_zero_or_eq_one_of_zmod_two (x : ZMod 2) : x = 0 ∨ x = 1 := by
  match x with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

/-- The multiplicative sign character `ZMod 2 → ℝ` sending `0 ↦ 1` and `1 ↦ -1`. -/
def twoSign (x : ZMod 2) : ℝ :=
  (-1 : ℝ) ^ x.val

theorem twoSign_def (x : ZMod 2) : twoSign x = (-1 : ℝ) ^ x.val := by
  rfl

@[simp, grind =]
theorem twoSign_zero : twoSign 0 = 1 := by
  simp [twoSign]

@[simp, grind =]
theorem twoSign_one : twoSign 1 = -1 := by
  change (-1 : ℝ) ^ (1 : ℕ) = -1
  norm_num

/-- `PaperLib.ZMod.twoSign` converts addition in `ZMod 2` into multiplication in `ℝ`. -/
theorem twoSign_add (x y : ZMod 2) : twoSign (x + y) = twoSign x * twoSign y := by
  rcases eq_zero_or_eq_one_of_zmod_two x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_zmod_two y with rfl | rfl
  · simp
  · simp
  · simp
  · rw [show (1 + 1 : ZMod 2) = 0 from rfl]
    simp

@[simp]
theorem twoSign_sq (x : ZMod 2) : twoSign x ^ 2 = 1 := by
  rcases eq_zero_or_eq_one_of_zmod_two x with rfl | rfl <;> norm_num

@[simp]
theorem abs_twoSign (x : ZMod 2) : |twoSign x| = 1 := by
  rcases eq_zero_or_eq_one_of_zmod_two x with rfl | rfl <;> norm_num

/-- Every element of `ZMod 2` maps under `PaperLib.ZMod.twoSign` to `1` or `-1`. -/
theorem twoSign_eq_one_or_neg_one (x : ZMod 2) : twoSign x = 1 ∨ twoSign x = -1 := by
  rcases eq_zero_or_eq_one_of_zmod_two x with rfl | rfl <;> simp

/-- Distance between sign values: `|twoSign x - twoSign y|` is `0` when `x = y` and `2` when
`x ≠ y`. -/
theorem abs_twoSign_sub_twoSign (x y : ZMod 2) :
    |twoSign x - twoSign y| = if x = y then 0 else 2 := by
  rcases eq_zero_or_eq_one_of_zmod_two x with rfl | rfl <;>
    rcases eq_zero_or_eq_one_of_zmod_two y with rfl | rfl <;>
    norm_num [show (0 : ZMod 2) ≠ 1 by decide, show (1 : ZMod 2) ≠ 0 by decide]

private lemma card_filter_dotProduct_zero_eq_card_one {k : ℕ} {v : Fin k → ZMod 2}
    (hv : v ≠ 0) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0).card =
      (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1).card := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hvi₀ : v i₀ = 1 := by
    rcases eq_zero_or_eq_one_of_zmod_two (v i₀) with h | h
    · exact (hi₀ h).elim
    · exact h
  have hdot_shift : ∀ r : Fin k → ZMod 2, (r + Pi.single i₀ 1) ⬝ᵥ v = r ⬝ᵥ v + 1 := by
    intro r
    rw [add_dotProduct]
    have hsingle : Pi.single i₀ (1 : ZMod 2) ⬝ᵥ v = 1 := by
      simp [dotProduct, Pi.single_apply, hvi₀]
    rw [hsingle]
  have hinv : ∀ r : Fin k → ZMod 2, r + Pi.single i₀ 1 + Pi.single i₀ 1 = r := by
    intro r
    rw [add_assoc, ← Pi.single_add, show (1 + 1 : ZMod 2) = 0 from rfl, Pi.single_zero, add_zero]
  refine Finset.card_bij (fun r _ ↦ r + Pi.single i₀ 1) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    rw [hdot_shift, hr, zero_add]
  · intro r₁ _ r₂ _ h
    have := congr_arg (· + Pi.single i₀ 1) h
    simpa [hinv] using this
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r + Pi.single i₀ 1, ?_, hinv r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hdot_shift, hr]
    rfl

private lemma card_filter_dotProduct_zero_add_one {k : ℕ} (v : Fin k → ZMod 2) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0).card +
      (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1).card = 2 ^ k := by
  have hnot : (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ ¬ r ⬝ᵥ v = 0) =
      (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases eq_zero_or_eq_one_of_zmod_two (r ⬝ᵥ v) with h | h <;>
      simp [h, show (0 : ZMod 2) ≠ 1 by decide]
  rw [← hnot, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-- For every nonzero vector `v : Fin k → ZMod 2`, exactly `2 ^ k / 2` vectors `r : Fin k → ZMod 2`
satisfy `r ⬝ᵥ v = 0`. -/
theorem card_filter_dotProduct_eq_zero {k : ℕ} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0).card = 2 ^ k / 2 := by
  have heq := card_filter_dotProduct_zero_eq_card_one hv
  have hsum := card_filter_dotProduct_zero_add_one v
  omega

/-- For every nonzero vector `v : Fin k → ZMod 2`, exactly `2 ^ k / 2` vectors `r : Fin k → ZMod 2`
satisfy `r ⬝ᵥ v = 1`. -/
theorem card_filter_dotProduct_eq_one {k : ℕ} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1).card = 2 ^ k / 2 := by
  have heq := card_filter_dotProduct_zero_eq_card_one hv
  have hsum := card_filter_dotProduct_zero_add_one v
  omega

/-- When `1 ≤ k` and `v : Fin k → ZMod 2` is nonzero, the hyperplane `{r | r ⬝ᵥ v = 0}` has
cardinality `2 ^ (k - 1)`. -/
theorem card_filter_dotProduct_eq_zero_of_pos {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ZMod 2}
    (hv : v ≠ 0) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0).card = 2 ^ (k - 1) := by
  rw [card_filter_dotProduct_eq_zero hv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [pow_succ, Nat.mul_div_cancel _ two_pos]

/-- When `1 ≤ k` and `v : Fin k → ZMod 2` is nonzero, the affine hyperplane `{r | r ⬝ᵥ v = 1}` has
cardinality `2 ^ (k - 1)`. -/
theorem card_filter_dotProduct_eq_one_of_pos {k : ℕ} (hk : 1 ≤ k) {v : Fin k → ZMod 2}
    (hv : v ≠ 0) :
    (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1).card = 2 ^ (k - 1) := by
  rw [card_filter_dotProduct_eq_one hv]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp [pow_succ, Nat.mul_div_cancel _ two_pos]

/-- Walsh–Hadamard character orthogonality: for every nonzero vector `v : Fin k → ZMod 2`, the
character `r ↦ twoSign (r ⬝ᵥ v)` sums to `0` over `Fin k → ZMod 2`. -/
theorem sum_twoSign_dotProduct_eq_zero {k : ℕ} {v : Fin k → ZMod 2} (hv : v ≠ 0) :
    (∑ r : Fin k → ZMod 2, twoSign (r ⬝ᵥ v)) = 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0)]
  have h0 : (∑ r ∈ Finset.univ.filter (fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0), twoSign (r ⬝ᵥ v)) =
      ((Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0).card : ℝ) := by
    have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 0),
        twoSign (r ⬝ᵥ v) = (1 : ℝ) := fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_one]
  have h1 : (∑ r ∈ Finset.univ.filter (fun r : Fin k → ZMod 2 ↦ ¬ r ⬝ᵥ v = 0), twoSign (r ⬝ᵥ v)) =
      -((Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1).card : ℝ) := by
    have hfilt : (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ ¬ r ⬝ᵥ v = 0) =
        (Finset.univ.filter fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases eq_zero_or_eq_one_of_zmod_two (r ⬝ᵥ v) with h | h <;>
        simp [h, show (0 : ZMod 2) ≠ 1 by decide]
    have hc : ∀ r ∈ Finset.univ.filter (fun r : Fin k → ZMod 2 ↦ r ⬝ᵥ v = 1),
        twoSign (r ⬝ᵥ v) = (-1 : ℝ) := fun r hr ↦ by simp [(Finset.mem_filter.mp hr).2]
    rw [hfilt, Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  rw [h0, h1, card_filter_dotProduct_zero_eq_card_one hv, add_neg_cancel]

end PaperLib.ZMod

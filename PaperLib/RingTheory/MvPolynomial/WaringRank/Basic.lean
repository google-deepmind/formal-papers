module

public import PaperLib.RingTheory.MvPolynomial.Apolarity

import Mathlib.Algebra.MvPolynomial.Variables
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Waring Rank of Homogeneous Multivariate Polynomials

This module provides the `PaperLib.MvPolynomial` algebraic API for the degree-`d` Waring rank of
multivariate polynomials over a commutative semiring `R`, characteristic-zero finiteness, and sharp
low-rank witnesses over `ℚ`, backed by the canonical definitions `MvPolynomial.HasWaringRankAtMost`
and `MvPolynomial.waringRank` in `PaperLib.RingTheory.MvPolynomial.Apolarity`.

A polynomial `F : MvPolynomial σ R` has degree-`d` Waring rank at most `r`
(`PaperLib.MvPolynomial.HasWaringRankAtMost d r F`, an abbreviation for
`MvPolynomial.HasWaringRankAtMost d r F`) if it can be expressed as a weighted sum of `r` `d`-th
powers of homogeneous linear forms, `F = ∑ i : Fin r, C (c i) * l i ^ d`, where each `l i` is
homogeneous of degree `1`. The Waring rank `PaperLib.MvPolynomial.waringRank d F` (an abbreviation
for `MvPolynomial.waringRank F d`) is the infimum in `ℕ` of all such lengths `r`. Because
`sInf ∅ = 0` in `ℕ`, general characterizations of `waringRank d F ≤ r` and `waringRank d F = 0` are
guarded by the existence of a finite decomposition `∃ r, HasWaringRankAtMost d r F`; over a field
of characteristic zero (with any variable set), restricting to `Option F.vars` and invoking
`MvPolynomial.exists_hasWaringDecomp` supplies this existence hypothesis for every homogeneous
polynomial of degree `d`.

## Main declarations

* `PaperLib.MvPolynomial.HasWaringRankAtMost`, `PaperLib.MvPolynomial.waringRank`: Waring rank
  bound predicate and Waring rank function (abbreviating `MvPolynomial.HasWaringRankAtMost` and
  `MvPolynomial.waringRank`), with `PaperLib.MvPolynomial.hasWaringRankAtMost_def`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_iff`, `PaperLib.MvPolynomial.waringRank_def`, and
  `PaperLib.MvPolynomial.hasWaringRankAtMost_iff_hasWaringDecomp`.
* `PaperLib.MvPolynomial.hasWaringRankAtMost_zero_iff`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_zero_poly`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_one_of_isHomogeneous`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_pow_of_isHomogeneous`: base rank characterizations.
* `PaperLib.MvPolynomial.HasWaringRankAtMost.mono`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.add`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.C_mul`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.smul`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.sum`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.isHomogeneous`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.rename`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.aeval_linear`,
  `PaperLib.MvPolynomial.HasWaringRankAtMost.map`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_rename_equiv_iff`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_smul_iff_of_isUnit`: closure and functoriality rules.
* `PaperLib.MvPolynomial.waringRank_le_of_hasWaringRankAtMost`,
  `PaperLib.MvPolynomial.hasWaringRankAtMost_waringRank_of_exists`,
  `PaperLib.MvPolynomial.waringRank_le_iff_of_exists`, `PaperLib.MvPolynomial.waringRank_zero`,
  `PaperLib.MvPolynomial.waringRank_eq_zero_iff_of_exists`,
  `PaperLib.MvPolynomial.waringRank_add_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_sum_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_C_mul_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_smul_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_rename_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_aeval_linear_le_of_exists`,
  `PaperLib.MvPolynomial.waringRank_rename_equiv`,
  `PaperLib.MvPolynomial.waringRank_smul_of_isUnit`: general Waring rank inequalities and
  invariances.
* `PaperLib.MvPolynomial.exists_hasWaringRankAtMost_of_isHomogeneous`,
  `PaperLib.MvPolynomial.waringRank_le_iff`, `PaperLib.MvPolynomial.waringRank_eq_zero_iff`,
  `PaperLib.MvPolynomial.waringRank_add_le`, `PaperLib.MvPolynomial.waringRank_sum_le`,
  `PaperLib.MvPolynomial.waringRank_smul_le`, `PaperLib.MvPolynomial.waringRank_rename_le`,
  `PaperLib.MvPolynomial.waringRank_aeval_linear_le`,
  `PaperLib.MvPolynomial.waringRank_smul_of_ne_zero`: characteristic-zero finiteness and
  consequences.
* `PaperLib.MvPolynomial.waringRank_X_sq_eq_one`,
  `PaperLib.MvPolynomial.not_hasWaringRankAtMost_one_X_mul_X`,
  `PaperLib.MvPolynomial.waringRank_X_mul_X_eq_two`: non-vacuity and sharpness witnesses on
  `MvPolynomial (Fin 2) ℚ`.

## References

* A. Iarrobino and V. Kanev, *Power Sums, Gorenstein Algebras, and Determinantal Loci*,
  Springer-Verlag, Berlin, 1999, `doi:10.1007/bfb0093426`.
* J. M. Landsberg, *Tensors: Geometry and Applications*, American Mathematical Society,
  Providence, RI, 2012, `doi:10.1090/gsm/128`.
* J. Jelisiejew, *An upper bound for the Waring rank of a form*, Arch. Math. (2014),
  `doi:10.1007/s00013-014-0632-6`.
* E. Carlini, E. Ventura, and C. Guo, *Real and complex Waring rank of reducible cubic forms*,
  J. Pure Appl. Algebra (2016), `doi:10.1016/j.jpaa.2016.05.007`.
* Joshua Cooper, Grant Fickes, *Recurrence Ranks and Moment Sequences*, arXiv:2101.00302 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.MvPolynomial

open _root_.MvPolynomial hiding HasWaringRankAtMost hasWaringRankAtMost_def
  hasWaringRankAtMost_iff waringRank waringRank_def waringRank_zero

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-! ### 1. Definitions and Basic API -/

/-- A polynomial `F : MvPolynomial σ R` has degree-`d` Waring rank at most `r` if it is a
weighted sum of `r` `d`-th powers of homogeneous linear forms over `R`. -/
abbrev HasWaringRankAtMost (d r : ℕ) (F : MvPolynomial σ R) : Prop :=
  _root_.MvPolynomial.HasWaringRankAtMost d r F

/-- The degree-`d` Waring rank of a multivariate polynomial `F : MvPolynomial σ R`, defined as
the least `r : ℕ` such that `HasWaringRankAtMost d r F` (defaulting to `0` via `sInf ∅` when no
finite decomposition exists). -/
noncomputable abbrev waringRank (d : ℕ) (F : MvPolynomial σ R) : ℕ :=
  _root_.MvPolynomial.waringRank F d

/-- Definitional equality for `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_def (d r : ℕ) (F : MvPolynomial σ R) :
    HasWaringRankAtMost d r F =
      (∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
        (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F) :=
  rfl

/-- Characterization of `HasWaringRankAtMost` as an existential power-sum representation. -/
theorem hasWaringRankAtMost_iff (d r : ℕ) (F : MvPolynomial σ R) :
    HasWaringRankAtMost d r F ↔
      ∃ (c : Fin r → R) (l : Fin r → MvPolynomial σ R),
        (∀ i, (l i).IsHomogeneous 1) ∧ ∑ i : Fin r, C (c i) * l i ^ d = F :=
  Iff.rfl

/-- Definitional equality for `waringRank`. -/
theorem waringRank_def (d : ℕ) (F : MvPolynomial σ R) :
    waringRank d F = sInf {r : ℕ | HasWaringRankAtMost d r F} :=
  rfl

/-- Equivalence between `HasWaringRankAtMost` and `MvPolynomial.HasWaringDecomp` on nonempty
finite variable types over a field. -/
theorem hasWaringRankAtMost_iff_hasWaringDecomp {K : Type*} [Field K] [Fintype σ] [Nonempty σ]
    (d r : ℕ) (F : MvPolynomial σ K) :
    HasWaringRankAtMost d r F ↔ _root_.MvPolynomial.HasWaringDecomp F d r :=
  (_root_.MvPolynomial.hasWaringDecomp_iff_hasWaringRankAtMost F d r).symm

/-- A polynomial has degree-`d` Waring rank at most `0` if and only if it is `0`. -/
@[simp high]
theorem hasWaringRankAtMost_zero_iff {d : ℕ} {F : MvPolynomial σ R} :
    HasWaringRankAtMost d 0 F ↔ F = 0 := by
  constructor
  · rintro ⟨c, l, -, hsum⟩
    simpa using hsum.symm
  · rintro rfl
    exact ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- The zero polynomial has degree-`d` Waring rank at most `r` for every `r`. -/
@[simp]
theorem hasWaringRankAtMost_zero_poly (d r : ℕ) :
    HasWaringRankAtMost d r (0 : MvPolynomial σ R) :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ isHomogeneous_zero σ R 1, by simp⟩

/-- A scalar multiple of the `d`-th power of a linear form has degree-`d` Waring rank at most `1`.
-/
theorem hasWaringRankAtMost_one_of_isHomogeneous {d : ℕ} {l : MvPolynomial σ R}
    (hl : l.IsHomogeneous 1) (c : R) : HasWaringRankAtMost d 1 (C c * l ^ d) :=
  ⟨fun _ ↦ c, fun _ ↦ l, fun _ ↦ hl, by simp⟩

/-- The `d`-th power of a linear form has degree-`d` Waring rank at most `1`. -/
theorem hasWaringRankAtMost_pow_of_isHomogeneous {d : ℕ} {l : MvPolynomial σ R}
    (hl : l.IsHomogeneous 1) : HasWaringRankAtMost d 1 (l ^ d) := by
  simpa using hasWaringRankAtMost_one_of_isHomogeneous (d := d) hl 1

/-! ### 2. Closure, Homogeneity, and Functoriality -/

/-- The sum of polynomials of degree-`d` Waring rank at most `r₁` and `r₂` has degree-`d` Waring
rank at most `r₁ + r₂`. -/
theorem HasWaringRankAtMost.add {d r₁ r₂ : ℕ} {F₁ F₂ : MvPolynomial σ R}
    (hF₁ : HasWaringRankAtMost d r₁ F₁) (hF₂ : HasWaringRankAtMost d r₂ F₂) :
    HasWaringRankAtMost d (r₁ + r₂) (F₁ + F₂) := by
  rcases hF₁ with ⟨c₁, l₁, hl₁, h₁⟩
  rcases hF₂ with ⟨c₂, l₂, hl₂, h₂⟩
  refine ⟨Fin.addCases c₁ c₂, Fin.addCases l₁ l₂, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp [hl₁, hl₂]
  · rw [Fin.sum_univ_add]
    simp [Fin.addCases_left, Fin.addCases_right, h₁, h₂]

/-- `HasWaringRankAtMost` is monotone in the rank bound `r`. -/
theorem HasWaringRankAtMost.mono {d r₁ r₂ : ℕ} {F : MvPolynomial σ R}
    (hr : r₁ ≤ r₂) (hF : HasWaringRankAtMost d r₁ F) : HasWaringRankAtMost d r₂ F := by
  have h := hF.add (hasWaringRankAtMost_zero_poly d (r₂ - r₁))
  rwa [Nat.add_sub_of_le hr, add_zero] at h

/-- Multiplication by a constant polynomial preserves `HasWaringRankAtMost`. -/
theorem HasWaringRankAtMost.C_mul {d r : ℕ} {F : MvPolynomial σ R}
    (a : R) (hF : HasWaringRankAtMost d r F) : HasWaringRankAtMost d r (C a * F) := by
  rcases hF with ⟨c, l, hl, hsum⟩
  exact ⟨fun i ↦ a * c i, l, hl, by simp_rw [map_mul, mul_assoc, ← Finset.mul_sum, hsum]⟩

/-- Scalar multiplication preserves `HasWaringRankAtMost`. -/
theorem HasWaringRankAtMost.smul {d r : ℕ} {F : MvPolynomial σ R}
    (a : R) (hF : HasWaringRankAtMost d r F) : HasWaringRankAtMost d r (a • F) := by
  rw [smul_eq_C_mul]
  exact hF.C_mul a

/-- Finite sums preserve `HasWaringRankAtMost` with additive rank bounds. -/
theorem HasWaringRankAtMost.sum {ι : Type*} {d : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial σ R} {r : ι → ℕ}
    (hf : ∀ i ∈ s, HasWaringRankAtMost d (r i) (f i)) :
    HasWaringRankAtMost d (∑ i ∈ s, r i) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Any polynomial admitting a degree-`d` Waring decomposition is homogeneous of degree `d`. -/
theorem HasWaringRankAtMost.isHomogeneous {d r : ℕ} {F : MvPolynomial σ R}
    (hF : HasWaringRankAtMost d r F) : F.IsHomogeneous d := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  have hpow : (l i ^ d).IsHomogeneous d := by simpa using (hl i).pow d
  exact hpow.C_mul (c i)

/-- Renaming variables does not increase Waring rank bounds. -/
theorem HasWaringRankAtMost.rename {τ : Type*} {d r : ℕ} {F : MvPolynomial σ R}
    (e : σ → τ) (hF : HasWaringRankAtMost d r F) :
    HasWaringRankAtMost d r (_root_.MvPolynomial.rename e F) := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine ⟨c, fun i ↦ _root_.MvPolynomial.rename e (l i),
    fun i ↦ (hl i).rename_isHomogeneous, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, map_pow]

/-- Substituting homogeneous linear forms for variables does not increase Waring rank bounds. -/
theorem HasWaringRankAtMost.aeval_linear {τ : Type*} {d r : ℕ} {F : MvPolynomial σ R}
    {g : σ → MvPolynomial τ R} (hg : ∀ j, (g j).IsHomogeneous 1)
    (hF : HasWaringRankAtMost d r F) : HasWaringRankAtMost d r (aeval g F) := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine ⟨c, fun i ↦ aeval g (l i), fun i ↦ by simpa using (hl i).aeval g hg, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, map_pow, algebraMap_eq]

/-- Mapping coefficients along a ring homomorphism does not increase Waring rank bounds. -/
theorem HasWaringRankAtMost.map {S : Type*} [CommSemiring S] {d r : ℕ} {F : MvPolynomial σ R}
    (f : R →+* S) (hF : HasWaringRankAtMost d r F) :
    HasWaringRankAtMost d r (_root_.MvPolynomial.map f F) := by
  rcases hF with ⟨c, l, hl, rfl⟩
  refine ⟨fun i ↦ f (c i), fun i ↦ _root_.MvPolynomial.map f (l i),
    fun i ↦ (hl i).map f, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [map_mul, map_pow, map_C]

/-- Renaming variables along a bijection preserves `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_rename_equiv_iff {τ : Type*} (e : σ ≃ τ) {d r : ℕ}
    {F : MvPolynomial σ R} :
    HasWaringRankAtMost d r (rename e F) ↔ HasWaringRankAtMost d r F := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rename e⟩
  simpa [rename_rename] using h.rename e.symm

/-- Scaling by a unit of `R` preserves `HasWaringRankAtMost`. -/
theorem hasWaringRankAtMost_smul_iff_of_isUnit {d r : ℕ} {F : MvPolynomial σ R} {a : R}
    (ha : IsUnit a) : HasWaringRankAtMost d r (a • F) ↔ HasWaringRankAtMost d r F := by
  rcases ha with ⟨u, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul (u : R)⟩
  simpa [smul_smul] using h.smul (↑u⁻¹ : R)

/-! ### 3. General Properties of `waringRank` -/

/-- A length-`r` Waring decomposition bounds `waringRank d F` above by `r`. -/
theorem waringRank_le_of_hasWaringRankAtMost {d r : ℕ} {F : MvPolynomial σ R}
    (hF : HasWaringRankAtMost d r F) : waringRank d F ≤ r :=
  Nat.sInf_le hF

/-- Whenever `F` admits a finite degree-`d` Waring decomposition, it admits one of length equal to
`waringRank d F`. -/
theorem hasWaringRankAtMost_waringRank_of_exists {d : ℕ} {F : MvPolynomial σ R}
    (hex : ∃ r, HasWaringRankAtMost d r F) : HasWaringRankAtMost d (waringRank d F) F :=
  Nat.sInf_mem (s := {r : ℕ | HasWaringRankAtMost d r F}) hex

/-- When `F` admits some finite Waring decomposition, `waringRank d F ≤ r` is equivalent to
`HasWaringRankAtMost d r F`. -/
theorem waringRank_le_iff_of_exists {d r : ℕ} {F : MvPolynomial σ R}
    (hex : ∃ r₀, HasWaringRankAtMost d r₀ F) :
    waringRank d F ≤ r ↔ HasWaringRankAtMost d r F :=
  ⟨fun h ↦ (hasWaringRankAtMost_waringRank_of_exists hex).mono h,
    waringRank_le_of_hasWaringRankAtMost⟩

/-- The zero polynomial has Waring rank `0` in every degree. -/
theorem waringRank_zero (d : ℕ) : waringRank d (0 : MvPolynomial σ R) = 0 :=
  _root_.MvPolynomial.waringRank_zero d

/-- When `F` admits a finite Waring decomposition, its Waring rank is `0` if and only if `F = 0`.
-/
theorem waringRank_eq_zero_iff_of_exists {d : ℕ} {F : MvPolynomial σ R}
    (hex : ∃ r, HasWaringRankAtMost d r F) : waringRank d F = 0 ↔ F = 0 := by
  rw [← Nat.le_zero, waringRank_le_iff_of_exists hex, hasWaringRankAtMost_zero_iff]

/-- Waring rank is subadditive on polynomials admitting finite decompositions. -/
theorem waringRank_add_le_of_exists {d : ℕ} {F₁ F₂ : MvPolynomial σ R}
    (h₁ : ∃ r, HasWaringRankAtMost d r F₁) (h₂ : ∃ r, HasWaringRankAtMost d r F₂) :
    waringRank d (F₁ + F₂) ≤ waringRank d F₁ + waringRank d F₂ :=
  waringRank_le_of_hasWaringRankAtMost
    ((hasWaringRankAtMost_waringRank_of_exists h₁).add
      (hasWaringRankAtMost_waringRank_of_exists h₂))

/-- Waring rank is subadditive on finite sums of polynomials admitting finite decompositions. -/
theorem waringRank_sum_le_of_exists {ι : Type*} {d : ℕ} (s : Finset ι)
    {f : ι → MvPolynomial σ R} (hf : ∀ i ∈ s, ∃ r, HasWaringRankAtMost d r (f i)) :
    waringRank d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, waringRank d (f i) :=
  waringRank_le_of_hasWaringRankAtMost
    (HasWaringRankAtMost.sum s fun i hi ↦ hasWaringRankAtMost_waringRank_of_exists (hf i hi))

/-- Multiplying by a constant does not increase Waring rank when a decomposition exists. -/
theorem waringRank_C_mul_le_of_exists {d : ℕ} {F : MvPolynomial σ R} (a : R)
    (hF : ∃ r, HasWaringRankAtMost d r F) : waringRank d (C a * F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost ((hasWaringRankAtMost_waringRank_of_exists hF).C_mul a)

/-- Scalar multiplication does not increase Waring rank when a decomposition exists. -/
theorem waringRank_smul_le_of_exists {d : ℕ} {F : MvPolynomial σ R} (a : R)
    (hF : ∃ r, HasWaringRankAtMost d r F) : waringRank d (a • F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost ((hasWaringRankAtMost_waringRank_of_exists hF).smul a)

/-- Variable renaming does not increase Waring rank when a decomposition exists. -/
theorem waringRank_rename_le_of_exists {τ : Type*} {d : ℕ} {F : MvPolynomial σ R}
    (e : σ → τ) (hF : ∃ r, HasWaringRankAtMost d r F) :
    waringRank d (rename e F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost ((hasWaringRankAtMost_waringRank_of_exists hF).rename e)

/-- Linear substitution does not increase Waring rank when a decomposition exists. -/
theorem waringRank_aeval_linear_le_of_exists {τ : Type*} {d : ℕ} {F : MvPolynomial σ R}
    {g : σ → MvPolynomial τ R} (hg : ∀ j, (g j).IsHomogeneous 1)
    (hF : ∃ r, HasWaringRankAtMost d r F) : waringRank d (aeval g F) ≤ waringRank d F :=
  waringRank_le_of_hasWaringRankAtMost
    ((hasWaringRankAtMost_waringRank_of_exists hF).aeval_linear hg)

/-- Renaming variables along a bijection preserves Waring rank unconditionally. -/
theorem waringRank_rename_equiv {τ : Type*} (e : σ ≃ τ) (d : ℕ) (F : MvPolynomial σ R) :
    waringRank d (rename e F) = waringRank d F := by
  simp only [waringRank_def]
  congr 1
  ext r
  exact hasWaringRankAtMost_rename_equiv_iff e

/-- Scaling by a unit of `R` preserves Waring rank unconditionally. -/
theorem waringRank_smul_of_isUnit {d : ℕ} {F : MvPolynomial σ R} {a : R} (ha : IsUnit a) :
    waringRank d (a • F) = waringRank d F := by
  simp only [waringRank_def]
  congr 1
  ext r
  exact hasWaringRankAtMost_smul_iff_of_isUnit ha

end CommSemiring

/-! ### 4. Characteristic-Zero Finiteness via Polarization -/

section Field

variable {σ K : Type*} [Field K]

/-- Scaling by a nonzero field element preserves Waring rank unconditionally. -/
theorem waringRank_smul_of_ne_zero {d : ℕ} {F : MvPolynomial σ K} {a : K} (ha : a ≠ 0) :
    waringRank d (a • F) = waringRank d F :=
  waringRank_smul_of_isUnit ha.isUnit

variable [CharZero K]

/-- **Characteristic-zero Waring finiteness.** Over a field of characteristic zero, every
homogeneous polynomial of degree `d` admits a finite Waring decomposition. -/
theorem exists_hasWaringRankAtMost_of_isHomogeneous {d : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous d) : ∃ r, HasWaringRankAtMost d r F := by
  classical
  obtain ⟨F', hF'⟩ := exists_rename_coe_vars_eq F
  have hF'_hom : F'.IsHomogeneous d :=
    (IsHomogeneous.rename_isHomogeneous_iff Subtype.val_injective).mp (hF'.symm ▸ hF)
  have hF''_hom : (rename (some : F.vars → Option F.vars) F').IsHomogeneous d :=
    hF'_hom.rename_isHomogeneous
  obtain ⟨r, hr⟩ := _root_.MvPolynomial.exists_hasWaringDecomp hF''_hom
  let g : Option F.vars → MvPolynomial σ K := fun j ↦ j.elim 0 (fun i ↦ X i.val)
  have hg : ∀ j, (g j).IsHomogeneous 1 := by
    rintro (_ | i)
    · exact isHomogeneous_zero σ K 1
    · exact isHomogeneous_X K i.val
  have heq : aeval g (rename (some : F.vars → Option F.vars) F') = F := by
    rw [aeval_rename]
    have hcomp : g ∘ (some : F.vars → Option F.vars) = X ∘ Subtype.val := rfl
    rw [hcomp, ← rename_eq_aeval, hF']
  exact ⟨r, heq ▸ HasWaringRankAtMost.aeval_linear hg hr.hasWaringRankAtMost⟩

/-- Over a field of characteristic zero, `waringRank d F ≤ r` is equivalent to
`HasWaringRankAtMost d r F` for every degree-`d` homogeneous polynomial `F`. -/
theorem waringRank_le_iff {d r : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    waringRank d F ≤ r ↔ HasWaringRankAtMost d r F :=
  waringRank_le_iff_of_exists (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, a degree-`d` homogeneous polynomial has Waring rank `0`
if and only if it is `0`. -/
theorem waringRank_eq_zero_iff {d : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    waringRank d F = 0 ↔ F = 0 :=
  waringRank_eq_zero_iff_of_exists (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, Waring rank is subadditive on degree-`d` homogeneous
polynomials. -/
theorem waringRank_add_le {d : ℕ} {F₁ F₂ : MvPolynomial σ K}
    (h₁ : F₁.IsHomogeneous d) (h₂ : F₂.IsHomogeneous d) :
    waringRank d (F₁ + F₂) ≤ waringRank d F₁ + waringRank d F₂ :=
  waringRank_add_le_of_exists (exists_hasWaringRankAtMost_of_isHomogeneous h₁)
    (exists_hasWaringRankAtMost_of_isHomogeneous h₂)

/-- Over a field of characteristic zero, Waring rank is subadditive on finite sums of degree-`d`
homogeneous polynomials. -/
theorem waringRank_sum_le {ι : Type*} {d : ℕ} (s : Finset ι) {f : ι → MvPolynomial σ K}
    (hf : ∀ i ∈ s, (f i).IsHomogeneous d) :
    waringRank d (∑ i ∈ s, f i) ≤ ∑ i ∈ s, waringRank d (f i) :=
  waringRank_sum_le_of_exists s fun i hi ↦
    exists_hasWaringRankAtMost_of_isHomogeneous (hf i hi)

/-- Over a field of characteristic zero, scalar multiplication does not increase Waring rank on
degree-`d` homogeneous polynomials. -/
theorem waringRank_smul_le {d : ℕ} {F : MvPolynomial σ K} (a : K) (hF : F.IsHomogeneous d) :
    waringRank d (a • F) ≤ waringRank d F :=
  waringRank_smul_le_of_exists a (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, renaming variables does not increase Waring rank on
degree-`d` homogeneous polynomials. -/
theorem waringRank_rename_le {τ : Type*} {d : ℕ} {F : MvPolynomial σ K} (e : σ → τ)
    (hF : F.IsHomogeneous d) : waringRank d (rename e F) ≤ waringRank d F :=
  waringRank_rename_le_of_exists e (exists_hasWaringRankAtMost_of_isHomogeneous hF)

/-- Over a field of characteristic zero, substituting homogeneous linear forms does not increase
Waring rank on degree-`d` homogeneous polynomials. -/
theorem waringRank_aeval_linear_le {τ : Type*} {d : ℕ} {F : MvPolynomial σ K}
    {g : σ → MvPolynomial τ K} (hg : ∀ j, (g j).IsHomogeneous 1) (hF : F.IsHomogeneous d) :
    waringRank d (aeval g F) ≤ waringRank d F :=
  waringRank_aeval_linear_le_of_exists hg (exists_hasWaringRankAtMost_of_isHomogeneous hF)

end Field

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `MvPolynomial (Fin 2) ℚ` -/

section Witnesses

/-- In `ℚ[X₀, X₁]`, the square `X₀ ^ 2` has degree-`2` Waring rank equal to `1`. -/
theorem waringRank_X_sq_eq_one :
    waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ^ 2) = 1 :=
  _root_.MvPolynomial.waringRank_X_zero_sq_rat

/-- In `ℚ[X₀, X₁]`, the binary quadratic form `X₀ * X₁` has degree-`2` Waring rank
equal to `2`. -/
theorem waringRank_X_mul_X_eq_two :
    waringRank 2 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) = 2 :=
  _root_.MvPolynomial.waringRank_X_zero_mul_X_one_rat

/-- In `ℚ[X₀, X₁]`, the binary quadratic form `X₀ * X₁` does not have degree-`2`
Waring rank at most `1`. -/
theorem not_hasWaringRankAtMost_one_X_mul_X :
    ¬ HasWaringRankAtMost 2 1 ((X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) * X 1) := by
  intro h
  have hle := waringRank_le_of_hasWaringRankAtMost h
  rw [waringRank_X_mul_X_eq_two] at hle
  omega

end Witnesses

end PaperLib.MvPolynomial

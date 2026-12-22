module

public import PaperLib.RingTheory.PowerSeries.SkewPowerSeries.Specializations
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Algebra.Ring.GeomSum

/-!
# Valuation Order, Division Ring Structure, and Centers of Skew Laurent Series

Given an associative unital semiring or ring `R` and a ring automorphism `α : R ≃+* R`, the skew
Laurent series ring `PaperLib.SkewLaurentSeries R α` (`R[[x, x⁻¹; α]]`, realized as
`PaperLib.SkewPowerSeries R (Multiplicative ℤ) (PaperLib.RingEquiv.zpowersEndHom α)`) admits an
integer-indexed coefficient calculus, a discrete minimal valuation order, explicit geometric-series
inversion of positive-order perturbations, the Hilbert–Krylov–Malcev–Neumann division ring
structure when `R` is a division ring, and an exact characterization of its center over
commutative domains.

## Main definitions

* `PaperLib.SkewLaurentSeries.intCoeff`, `PaperLib.SkewLaurentSeries.intSupport`,
  `PaperLib.SkewLaurentSeries.minOrder`: integer-indexed coefficients `intCoeff f n =
  f.coeff (Multiplicative.ofAdd n)`, bounded-below integer support on
  `PaperLib.SkewLaurentSeries R α`, and minimal valuation order `ν(f) ∈ ℤ`.
* `PaperLib.SkewLaurentSeries.geomInv`, `PaperLib.SkewLaurentSeries.leadUnitInv`: formal
  geometric series `geomInv h = ∑_{k ≥ 0} h^k` and explicit leading-unit inverse.
* `PaperLib.SkewLaurentSeries.instNoZeroDivisors`, `PaperLib.SkewLaurentSeries.instIsDomain`,
  `PaperLib.SkewLaurentSeries.instInv`, `PaperLib.SkewLaurentSeries.instDivisionRing`: absence of
  zero divisors, domain permanence, explicit multiplicative inversion, and the
  Hilbert–Krylov–Malcev–Neumann `DivisionRing` instance on `PaperLib.SkewLaurentSeries D α` over
  any division ring `D`.

## Main results

* `PaperLib.SkewLaurentSeries.bddBelow_intSupport`, `PaperLib.SkewLaurentSeries.minOrder_eq_iff`,
  `PaperLib.SkewLaurentSeries.intCoeff_mul_minOrder`, `PaperLib.SkewLaurentSeries.minOrder_mul`:
  boundedness below of integer support, leading-term convolution formula
  `intCoeff (f * g) (minOrder f + minOrder g) =
    intCoeff f (minOrder f) * (α ^ minOrder f) (intCoeff g (minOrder g))`,
  and additivity of `minOrder`.
* `PaperLib.SkewLaurentSeries.one_sub_mul_geomInv`,
  `PaperLib.SkewLaurentSeries.geomInv_mul_one_sub`,
  `PaperLib.SkewLaurentSeries.isUnit_iff_isUnit_intCoeff_minOrder`: two-sided inversion of
  `1 - h` whenever `intCoeff h n = 0` for all `n ≤ 0`, and unit characterization via invertibility
  of the leading coefficient `intCoeff f (minOrder f)`.
* `PaperLib.SkewLaurentSeries.mem_center_iff`,
  `PaperLib.SkewLaurentSeries.exists_mul_ne_comm_complex_conj`,
  `PaperLib.SkewLaurentSeries.mem_center_complex_conj_iff`: characterization of
  `Subring.center (PaperLib.SkewLaurentSeries R α)` over commutative rings without nonzero zero
  divisors, and Hilbert's noncommutative division ring
  `PaperLib.SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv` under complex conjugation.

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 1995.
* T. Y. Lam, *A First Course in Noncommutative Rings*, Graduate Texts in Mathematics **131**,
  Springer-Verlag, New York, 1991. DOI `10.1007/978-1-4684-0406-7`.
* B. H. Neumann, *On Ordered Division Rings*, Transactions of the American Mathematical Society
  (1949). DOI `10.1090/s0002-9947-1949-0032593-5`.
* R. Mazurek and M. Ziembowski, *On Von Neumann Regular Rings of Skew Generalized Power Series*,
  Communications in Algebra (2008). DOI `10.1080/00927870801941150`.
* D. A. Jordan, *Primitivity in skew Laurent polynomial rings and related rings*, Mathematische
  Zeitschrift (1993). DOI `10.1007/bf03025725`.
* Elad Paran, *On a problem of Amitsur and Small*, arXiv:2412.06230 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib

namespace SkewLaurentSeries

/-! ### Integer-indexed coefficients and support -/

section Semiring

variable {R : Type*} [Semiring R] {α : R ≃+* R}

/-- The `n`-th integer coefficient `f.coeff (Multiplicative.ofAdd n)` of a skew Laurent series
`f : SkewLaurentSeries R α`. -/
@[expose]
def intCoeff (f : SkewLaurentSeries R α) (n : ℤ) : R :=
  f.coeff (Multiplicative.ofAdd n)

/-- Unfolded definition of `PaperLib.SkewLaurentSeries.intCoeff`. -/
theorem intCoeff_def (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff f n = f.coeff (Multiplicative.ofAdd n) := rfl

/-- Two skew Laurent series are equal if and only if all of their integer coefficients agree. -/
@[ext]
theorem ext_intCoeff {f g : SkewLaurentSeries R α} (h : ∀ n : ℤ, intCoeff f n = intCoeff g n) :
    f = g := by
  ext s
  exact h (Multiplicative.toAdd s)

/-- `PaperLib.SkewLaurentSeries.intCoeff` is injective as a map into `ℤ → R`. -/
theorem intCoeff_injective : Function.Injective (intCoeff : SkewLaurentSeries R α → ℤ → R) :=
  fun _ _ h ↦ ext_intCoeff (congrFun h)

@[simp, grind =]
theorem intCoeff_zero (n : ℤ) : intCoeff (0 : SkewLaurentSeries R α) n = 0 := rfl

@[simp, grind =]
theorem intCoeff_add (f g : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (f + g) n = intCoeff f n + intCoeff g n := rfl

@[simp, grind =]
theorem intCoeff_nsmul (k : ℕ) (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (k • f) n = k • intCoeff f n := rfl

/-- Integer coefficient of a constant series `SkewPowerSeries.C r`: equal to `r` at index `0` and
`0` elsewhere. -/
@[simp, grind =]
theorem intCoeff_C (r : R) (n : ℤ) :
    intCoeff (SkewPowerSeries.C r : SkewLaurentSeries R α) n = if n = 0 then r else 0 := by
  rw [intCoeff_def, SkewPowerSeries.C_apply]
  classical
  by_cases hn : n = 0
  · subst hn; simp
  · have hmul : Multiplicative.ofAdd n ≠ 1 := fun h ↦ hn (ofAdd_eq_one.1 h)
    simp [hn, hmul]

/-- Degree-zero coefficient of a constant skew Laurent series `SkewPowerSeries.C r`. -/
@[grind =]
theorem intCoeff_C_zero (r : R) :
    intCoeff (SkewPowerSeries.C r : SkewLaurentSeries R α) 0 = r := by
  simp

/-- Every nonzero-degree integer coefficient of a constant skew Laurent series `SkewPowerSeries.C r`
vanishes. -/
theorem intCoeff_C_of_ne (r : R) {n : ℤ} (hn : n ≠ 0) :
    intCoeff (SkewPowerSeries.C r : SkewLaurentSeries R α) n = 0 := by
  rw [intCoeff_C, ite_eq_right hn]

@[simp, grind =]
theorem intCoeff_one (n : ℤ) :
    intCoeff (1 : SkewLaurentSeries R α) n = if n = 0 then 1 else 0 := by
  rw [← map_one SkewPowerSeries.C, intCoeff_C]

@[simp, grind =]
theorem intCoeff_single (m : ℤ) (r : R) (n : ℤ) :
    intCoeff (SkewPowerSeries.single (Multiplicative.ofAdd m) r : SkewLaurentSeries R α) n =
      if n = m then r else 0 := by
  rw [intCoeff_def]
  classical
  by_cases hnm : n = m
  · subst hnm; simp
  · have hmul : Multiplicative.ofAdd n ≠ Multiplicative.ofAdd m :=
      fun h ↦ hnm (Multiplicative.ofAdd.injective h)
    simp [hnm, hmul]

@[simp, grind =]
theorem intCoeff_monomialOne (m n : ℤ) :
    intCoeff (SkewPowerSeries.monomialOne (Multiplicative.ofAdd m) : SkewLaurentSeries R α) n =
      if n = m then 1 else 0 := by
  rw [SkewPowerSeries.monomialOne_apply, intCoeff_single]

/-- Integer coefficient of the `m`-th integer power `(XUnit ^ m).val` of the indeterminate unit. -/
theorem intCoeff_XUnit_zpow (m n : ℤ) :
    intCoeff (((XUnit : (SkewLaurentSeries R α)ˣ) ^ m).val) n = if n = m then 1 else 0 := by
  rw [XUnit_zpow_val, intCoeff_monomialOne]

/-- Integer coefficient of the indeterminate `X` in `SkewLaurentSeries R α`. -/
@[simp, grind =]
theorem intCoeff_X (n : ℤ) :
    intCoeff (X : SkewLaurentSeries R α) n = if n = 1 then 1 else 0 := by
  rw [X_def, intCoeff_monomialOne]

/-- Integer coefficient of the inverse indeterminate `XInv` in `SkewLaurentSeries R α`. -/
@[simp, grind =]
theorem intCoeff_XInv (n : ℤ) :
    intCoeff (XInv : SkewLaurentSeries R α) n = if n = -1 then 1 else 0 := by
  rw [XInv_def, intCoeff_monomialOne]

/-- Left multiplication by a constant series `SkewPowerSeries.C r` scales every integer coefficient
on the left by `r`. -/
@[simp, grind =]
theorem intCoeff_C_mul (r : R) (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (SkewPowerSeries.C r * f) n = r * intCoeff f n :=
  SkewPowerSeries.coeff_C_mul r f (Multiplicative.ofAdd n)

/-- Right multiplication by a constant series `SkewPowerSeries.C r` multiplies the `n`-th
coefficient on the right by the twisted scalar `(α ^ n) r`. -/
@[simp, grind =]
theorem intCoeff_mul_C (f : SkewLaurentSeries R α) (r : R) (n : ℤ) :
    intCoeff (f * SkewPowerSeries.C r) n = intCoeff f n * (α ^ n) r := by
  rw [intCoeff_def, SkewPowerSeries.coeff_mul_C, RingEquiv.zpowersEndHom_ofAdd]
  rfl

@[simp, grind =]
theorem intCoeff_monomialOne_mul (m : ℤ) (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff ((SkewPowerSeries.monomialOne (Multiplicative.ofAdd m) : SkewLaurentSeries R α) * f)
        n = (α ^ m) (intCoeff f (n - m)) := by
  rw [intCoeff_def, SkewPowerSeries.monomialOne_apply,
    SkewPowerSeries.coeff_mul_of_subset (_root_.Set.isPWO_singleton (Multiplicative.ofAdd m))
      f.isPWO_support (SkewPowerSeries.support_single_subset _ _) _root_.Set.Subset.rfl]
  by_cases hfn : intCoeff f (n - m) = 0
  · rw [hfn, map_zero]
    refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff,
      SkewPowerSeries.mem_support] at huv
    rcases huv with ⟨hu, hvf, hmul⟩
    rw [hu] at hmul
    have hv : v = Multiplicative.ofAdd (n - m) := by
      apply Multiplicative.toAdd.injective
      have hadd := congrArg Multiplicative.toAdd hmul
      simp only [toAdd_mul, toAdd_ofAdd] at hadd ⊢
      omega
    exact (hvf (hv ▸ hfn)).elim
  · have hset :
        Finset.mulAntidiagonalStrict (_root_.Set.isPWO_singleton (Multiplicative.ofAdd m))
          f.isPWO_support (Multiplicative.ofAdd n) =
          {(Multiplicative.ofAdd m, Multiplicative.ofAdd (n - m))} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff,
        SkewPowerSeries.mem_support, _root_.Finset.mem_singleton, Prod.ext_iff]
      refine ⟨fun ⟨hu, _, hmul⟩ ↦ ⟨hu, ?_⟩, ?_⟩
      · rw [hu] at hmul
        apply Multiplicative.toAdd.injective
        have hadd := congrArg Multiplicative.toAdd hmul
        simp only [toAdd_mul, toAdd_ofAdd] at hadd ⊢
        omega
      · rintro ⟨hu, hv⟩
        rw [hu, hv]
        exact ⟨rfl, hfn, by rw [← ofAdd_add]; congr 1; omega⟩
    rw [hset, _root_.Finset.sum_singleton, SkewPowerSeries.coeff_single_same, one_mul,
      RingEquiv.zpowersEndHom_ofAdd]
    rfl

/-- Left multiplication by `(XUnit ^ m).val` shifts integer coefficients by `m` and applies
`α ^ m`. -/
theorem intCoeff_XUnit_zpow_mul (m : ℤ) (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (((XUnit : (SkewLaurentSeries R α)ˣ) ^ m).val * f) n =
      (α ^ m) (intCoeff f (n - m)) := by
  rw [XUnit_zpow_val, intCoeff_monomialOne_mul]

@[simp, grind =]
theorem intCoeff_mul_monomialOne (f : SkewLaurentSeries R α) (m n : ℤ) :
    intCoeff (f * (SkewPowerSeries.monomialOne (Multiplicative.ofAdd m) : SkewLaurentSeries R α))
        n = intCoeff f (n - m) := by
  rw [intCoeff_def, SkewPowerSeries.monomialOne_apply,
    SkewPowerSeries.coeff_mul_of_subset f.isPWO_support
      (_root_.Set.isPWO_singleton (Multiplicative.ofAdd m)) _root_.Set.Subset.rfl
      (SkewPowerSeries.support_single_subset _ _)]
  by_cases hfn : intCoeff f (n - m) = 0
  · rw [hfn]
    refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff,
      SkewPowerSeries.mem_support] at huv
    rcases huv with ⟨huf, hv, hmul⟩
    rw [hv] at hmul
    have hu : u = Multiplicative.ofAdd (n - m) := by
      apply Multiplicative.toAdd.injective
      have hadd := congrArg Multiplicative.toAdd hmul
      simp only [toAdd_mul, toAdd_ofAdd] at hadd ⊢
      omega
    exact (huf (hu ▸ hfn)).elim
  · have hset :
        Finset.mulAntidiagonalStrict f.isPWO_support
          (_root_.Set.isPWO_singleton (Multiplicative.ofAdd m)) (Multiplicative.ofAdd n) =
          {(Multiplicative.ofAdd (n - m), Multiplicative.ofAdd m)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_mulAntidiagonalStrict, _root_.Set.mem_singleton_iff,
        SkewPowerSeries.mem_support, _root_.Finset.mem_singleton, Prod.ext_iff]
      refine ⟨fun ⟨_, hv, hmul⟩ ↦ ⟨?_, hv⟩, ?_⟩
      · rw [hv] at hmul
        apply Multiplicative.toAdd.injective
        have hadd := congrArg Multiplicative.toAdd hmul
        simp only [toAdd_mul, toAdd_ofAdd] at hadd ⊢
        omega
      · rintro ⟨hu, hv⟩
        rw [hu, hv]
        exact ⟨hfn, rfl, by rw [← ofAdd_add]; congr 1; omega⟩
    rw [hset, _root_.Finset.sum_singleton, SkewPowerSeries.coeff_single_same, map_one, mul_one]
    rfl

/-- Right multiplication by `(XUnit ^ m).val` shifts integer coefficients by `m` without
twisting. -/
theorem intCoeff_mul_XUnit_zpow (f : SkewLaurentSeries R α) (m n : ℤ) :
    intCoeff (f * ((XUnit : (SkewLaurentSeries R α)ˣ) ^ m).val) n = intCoeff f (n - m) := by
  rw [XUnit_zpow_val, intCoeff_mul_monomialOne]

/-- Left multiplication by `X` shifts integer coefficients by `1` and applies `α`. -/
@[simp, grind =]
theorem intCoeff_X_mul (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (X * f) n = α (intCoeff f (n - 1)) := by
  rw [X_def, intCoeff_monomialOne_mul, zpow_one]

/-- Right multiplication by `X` shifts integer coefficients by `1`. -/
@[simp, grind =]
theorem intCoeff_mul_X (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (f * X) n = intCoeff f (n - 1) := by
  rw [X_def, intCoeff_mul_monomialOne]

/-- The integer support `{n : ℤ | intCoeff f n ≠ 0}` of a skew Laurent series `f`. -/
@[expose]
def intSupport (f : SkewLaurentSeries R α) : _root_.Set ℤ :=
  {n : ℤ | intCoeff f n ≠ 0}

/-- Unfolded definition of `PaperLib.SkewLaurentSeries.intSupport`. -/
theorem intSupport_def (f : SkewLaurentSeries R α) :
    intSupport f = {n : ℤ | intCoeff f n ≠ 0} := rfl

@[simp, grind =]
theorem mem_intSupport {f : SkewLaurentSeries R α} {n : ℤ} :
    n ∈ intSupport f ↔ intCoeff f n ≠ 0 := Iff.rfl

@[simp, grind =]
theorem intSupport_zero : intSupport (0 : SkewLaurentSeries R α) = ∅ := by
  ext n; simp

@[simp, grind =]
theorem intSupport_eq_empty_iff {f : SkewLaurentSeries R α} :
    intSupport f = ∅ ↔ f = 0 := by
  constructor
  · intro h
    ext n
    by_contra hne
    have hmem : n ∈ intSupport f := hne
    rw [h] at hmem
    exact hmem
  · rintro rfl
    exact intSupport_zero

@[simp, grind =]
theorem intSupport_nonempty_iff {f : SkewLaurentSeries R α} :
    (intSupport f).Nonempty ↔ f ≠ 0 := by
  rw [← _root_.Set.ne_empty_iff_nonempty, Ne, intSupport_eq_empty_iff]

/-- The integer support of any `f : SkewLaurentSeries R α` is partially well-ordered in `(ℤ, ≤)`. -/
theorem isPWO_intSupport (f : SkewLaurentSeries R α) : (intSupport f).IsPWO := by
  refine (f.isPWO_support.image_of_monotone fun _ _ hle ↦ hle).mono ?_
  intro n hn
  exact ⟨Multiplicative.ofAdd n, hn, rfl⟩

/-- The integer support of any `f : SkewLaurentSeries R α` is well-founded in `(ℤ, <)`. -/
theorem isWF_intSupport (f : SkewLaurentSeries R α) : (intSupport f).IsWF :=
  (isPWO_intSupport f).isWF

/-- The integer support of any `f : SkewLaurentSeries R α` is bounded below in `ℤ`. -/
theorem bddBelow_intSupport (f : SkewLaurentSeries R α) : BddBelow (intSupport f) := by
  rcases (intSupport f).eq_empty_or_nonempty with hemp | hne
  · rw [hemp]
    exact bddBelow_empty
  · exact ⟨(isWF_intSupport f).min hne, fun n hn ↦ (isWF_intSupport f).min_le hne hn⟩

/-! ### Minimal valuation order and leading-term calculus -/

/-- The minimal valuation order `minOrder f : ℤ` of a skew Laurent series `f`, equal to the least
integer `n` with `intCoeff f n ≠ 0` when `f ≠ 0` and to `0` when `f = 0`. -/
@[expose]
noncomputable def minOrder (f : SkewLaurentSeries R α) : ℤ := by
  classical
  exact if hf : (intSupport f).Nonempty then (isWF_intSupport f).min hf else 0

/-- By convention, `minOrder 0 = 0`. -/
@[simp, grind =]
theorem minOrder_zero : minOrder (0 : SkewLaurentSeries R α) = 0 := by
  simp [minOrder]

/-- For a nonzero skew Laurent series `f`, `minOrder f` equals the minimum of `intSupport f`. -/
theorem minOrder_of_ne_zero {f : SkewLaurentSeries R α} (hf : f ≠ 0) :
    minOrder f = (isWF_intSupport f).min (intSupport_nonempty_iff.2 hf) := by
  have hne : (intSupport f).Nonempty := intSupport_nonempty_iff.2 hf
  simp [minOrder, hne]

/-- For every nonzero skew Laurent series `f`, the leading coefficient `intCoeff f (minOrder f)` is
nonzero. -/
theorem intCoeff_minOrder_ne_zero {f : SkewLaurentSeries R α} (hf : f ≠ 0) :
    intCoeff f (minOrder f) ≠ 0 := by
  rw [minOrder_of_ne_zero hf]
  exact (isWF_intSupport f).min_mem (intSupport_nonempty_iff.2 hf)

/-- Every coefficient strictly below `minOrder f` vanishes. -/
theorem intCoeff_eq_zero_of_lt_minOrder {f : SkewLaurentSeries R α} {n : ℤ}
    (hn : n < minOrder f) : intCoeff f n = 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · rfl
  · by_contra hne
    rw [minOrder_of_ne_zero hf] at hn
    exact (isWF_intSupport f).not_lt_min (intSupport_nonempty_iff.2 hf) hne hn

/-- Every index with a nonzero coefficient is at least `minOrder f`. -/
theorem minOrder_le_of_intCoeff_ne_zero {f : SkewLaurentSeries R α} {n : ℤ}
    (hn : intCoeff f n ≠ 0) : minOrder f ≤ n := by
  by_contra! hlt
  exact hn (intCoeff_eq_zero_of_lt_minOrder hlt)

/-- Characterization of `minOrder f = m` for a nonzero skew Laurent series `f`. -/
theorem minOrder_eq_iff {f : SkewLaurentSeries R α} (hf : f ≠ 0) (m : ℤ) :
    minOrder f = m ↔ intCoeff f m ≠ 0 ∧ ∀ k < m, intCoeff f k = 0 := by
  constructor
  · rintro rfl
    exact ⟨intCoeff_minOrder_ne_zero hf, fun _ hk ↦ intCoeff_eq_zero_of_lt_minOrder hk⟩
  · rintro ⟨hm, hlt⟩
    refine le_antisymm (minOrder_le_of_intCoeff_ne_zero hm) ?_
    by_contra! hlt'
    exact intCoeff_minOrder_ne_zero hf (hlt (minOrder f) hlt')

/-- Every nonzero constant skew Laurent series `SkewPowerSeries.C r` (`r ≠ 0`) has minimal valuation
order `0`. -/
@[simp]
theorem minOrder_C {r : R} (hr : r ≠ 0) :
    minOrder (SkewPowerSeries.C r : SkewLaurentSeries R α) = 0 := by
  have hC : (SkewPowerSeries.C r : SkewLaurentSeries R α) ≠ 0 := fun h ↦
    hr (by simpa using congrArg (fun g : SkewLaurentSeries R α ↦ intCoeff g 0) h)
  rw [minOrder_eq_iff hC]
  exact ⟨by simpa using hr, fun k hk ↦ intCoeff_C_of_ne r hk.ne⟩

@[simp]
theorem minOrder_monomialOne [Nontrivial R] (n : ℤ) :
    minOrder (SkewPowerSeries.monomialOne (Multiplicative.ofAdd n) : SkewLaurentSeries R α) =
      n := by
  rw [← XUnit_zpow_val (α := α)]
  have hne : (((XUnit : (SkewLaurentSeries R α)ˣ) ^ n).val) ≠ 0 :=
    Units.ne_zero ((XUnit : (SkewLaurentSeries R α)ˣ) ^ n)
  rw [minOrder_eq_iff hne]
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [intCoeff_XUnit_zpow, ite_eq_left rfl]
    exact one_ne_zero
  · rw [intCoeff_XUnit_zpow, ite_eq_right hk.ne]

/-- Over a nontrivial semiring `R`, the `n`-th integer power `(XUnit ^ n).val` has minimal valuation
order `n`. -/
theorem minOrder_XUnit_zpow [Nontrivial R] (n : ℤ) :
    minOrder (((XUnit : (SkewLaurentSeries R α)ˣ) ^ n).val) = n := by
  rw [XUnit_zpow_val, minOrder_monomialOne]

/-- Over a nontrivial semiring `R`, the indeterminate `X` has minimal valuation order `1`. -/
@[simp]
theorem minOrder_X [Nontrivial R] : minOrder (X : SkewLaurentSeries R α) = 1 := by
  rw [X_def, minOrder_monomialOne]

@[simp]
theorem minOrder_one [Nontrivial R] : minOrder (1 : SkewLaurentSeries R α) = 0 := by
  rw [← map_one SkewPowerSeries.C]
  exact minOrder_C (one_ne_zero : (1 : R) ≠ 0)

/-- Convolution vanishing below `a + b`: if `intCoeff f i = 0` for `i < a` and `intCoeff g j = 0`
for `j < b`, then `intCoeff (f * g) n = 0` for every `n < a + b`. -/
theorem intCoeff_mul_eq_zero_of_lt {f g : SkewLaurentSeries R α} {a b n : ℤ}
    (hf : ∀ i < a, intCoeff f i = 0) (hg : ∀ j < b, intCoeff g j = 0) (hn : n < a + b) :
    intCoeff (f * g) n = 0 := by
  rw [intCoeff_def, SkewPowerSeries.coeff_mul]
  refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
  rw [SkewPowerSeries.mem_mulAntidiagonal, SkewPowerSeries.mem_support,
    SkewPowerSeries.mem_support] at huv
  rcases huv with ⟨huf, hvg, hmul⟩
  have hua : a ≤ Multiplicative.toAdd u := by
    by_contra! hlt
    exact huf (by simpa [intCoeff_def] using hf (Multiplicative.toAdd u) hlt)
  have hvb : b ≤ Multiplicative.toAdd v := by
    by_contra! hlt
    exact hvg (by simpa [intCoeff_def] using hg (Multiplicative.toAdd v) hlt)
  have hadd := congrArg Multiplicative.toAdd hmul
  simp only [toAdd_mul, toAdd_ofAdd] at hadd
  omega

/-- Leading-term convolution formula at `a + b`: if `intCoeff f i = 0` for `i < a` and
`intCoeff g j = 0` for `j < b`, then
`intCoeff (f * g) (a + b) = intCoeff f a * (α ^ a) (intCoeff g b)`. -/
theorem intCoeff_mul_eq_mul_of_eq {f g : SkewLaurentSeries R α} {a b : ℤ}
    (hf : ∀ i < a, intCoeff f i = 0) (hg : ∀ j < b, intCoeff g j = 0) :
    intCoeff (f * g) (a + b) = intCoeff f a * (α ^ a) (intCoeff g b) := by
  rw [intCoeff_def, SkewPowerSeries.coeff_mul]
  by_cases hfa : intCoeff f a = 0
  · rw [hfa, zero_mul]
    refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
    rw [SkewPowerSeries.mem_mulAntidiagonal, SkewPowerSeries.mem_support,
      SkewPowerSeries.mem_support] at huv
    rcases huv with ⟨huf, hvg, hmul⟩
    have hua : a ≤ Multiplicative.toAdd u := by
      by_contra! hlt
      exact huf (by simpa [intCoeff_def] using hf (Multiplicative.toAdd u) hlt)
    have hvb : b ≤ Multiplicative.toAdd v := by
      by_contra! hlt
      exact hvg (by simpa [intCoeff_def] using hg (Multiplicative.toAdd v) hlt)
    have hadd := congrArg Multiplicative.toAdd hmul
    simp only [toAdd_mul, toAdd_ofAdd] at hadd
    have hu : u = Multiplicative.ofAdd a := by
      apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
    exact (huf (hu ▸ hfa)).elim
  · by_cases hgb : intCoeff g b = 0
    · rw [hgb, map_zero, mul_zero]
      refine _root_.Finset.sum_eq_zero fun ⟨u, v⟩ huv ↦ ?_
      rw [SkewPowerSeries.mem_mulAntidiagonal, SkewPowerSeries.mem_support,
        SkewPowerSeries.mem_support] at huv
      rcases huv with ⟨huf, hvg, hmul⟩
      have hua : a ≤ Multiplicative.toAdd u := by
        by_contra! hlt
        exact huf (by simpa [intCoeff_def] using hf (Multiplicative.toAdd u) hlt)
      have hvb : b ≤ Multiplicative.toAdd v := by
        by_contra! hlt
        exact hvg (by simpa [intCoeff_def] using hg (Multiplicative.toAdd v) hlt)
      have hadd := congrArg Multiplicative.toAdd hmul
      simp only [toAdd_mul, toAdd_ofAdd] at hadd
      have hv : v = Multiplicative.ofAdd b := by
        apply Multiplicative.toAdd.injective; simp only [toAdd_ofAdd]; omega
      exact (hvg (hv ▸ hgb)).elim
    · have hset :
          f.mulAntidiagonal g (Multiplicative.ofAdd (a + b)) =
            {(Multiplicative.ofAdd a, Multiplicative.ofAdd b)} := by
        ext ⟨u, v⟩
        simp only [SkewPowerSeries.mem_mulAntidiagonal, SkewPowerSeries.mem_support,
          _root_.Finset.mem_singleton, Prod.ext_iff]
        refine ⟨fun ⟨huf, hvg, hmul⟩ ↦ ?_, ?_⟩
        · have hua : a ≤ Multiplicative.toAdd u := by
            by_contra! hlt
            exact huf (by simpa [intCoeff_def] using hf (Multiplicative.toAdd u) hlt)
          have hvb : b ≤ Multiplicative.toAdd v := by
            by_contra! hlt
            exact hvg (by simpa [intCoeff_def] using hg (Multiplicative.toAdd v) hlt)
          have hadd := congrArg Multiplicative.toAdd hmul
          simp only [toAdd_mul, toAdd_ofAdd] at hadd
          exact ⟨Multiplicative.toAdd.injective (by simp only [toAdd_ofAdd]; omega),
            Multiplicative.toAdd.injective (by simp only [toAdd_ofAdd]; omega)⟩
        · rintro ⟨hu, hv⟩
          rw [hu, hv]
          exact ⟨hfa, hgb, (ofAdd_add a b).symm⟩
      rw [hset, _root_.Finset.sum_singleton, RingEquiv.zpowersEndHom_ofAdd]
      rfl

/-- Leading-term product formula at `minOrder f + minOrder g` over any semiring `R`. -/
theorem intCoeff_mul_minOrder (f g : SkewLaurentSeries R α) :
    intCoeff (f * g) (minOrder f + minOrder g) =
      intCoeff f (minOrder f) * (α ^ minOrder f) (intCoeff g (minOrder g)) :=
  intCoeff_mul_eq_mul_of_eq
    (fun _ hi ↦ intCoeff_eq_zero_of_lt_minOrder hi)
    (fun _ hj ↦ intCoeff_eq_zero_of_lt_minOrder hj)

/-- Over a semiring without nonzero zero divisors, the minimal valuation order is additive on
nonzero skew Laurent series: `minOrder (f * g) = minOrder f + minOrder g`. -/
theorem minOrder_mul [NoZeroDivisors R] {f g : SkewLaurentSeries R α}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    minOrder (f * g) = minOrder f + minOrder g := by
  have hlead : intCoeff (f * g) (minOrder f + minOrder g) ≠ 0 := by
    rw [intCoeff_mul_minOrder]
    refine mul_ne_zero (intCoeff_minOrder_ne_zero hf) ?_
    intro h0
    exact intCoeff_minOrder_ne_zero hg ((map_eq_zero_iff (α ^ minOrder f)
      (α ^ minOrder f).injective).1 h0)
  have hfg : f * g ≠ 0 := fun h ↦ hlead (by simp [h])
  rw [minOrder_eq_iff hfg]
  exact ⟨hlead, fun k hk ↦ intCoeff_mul_eq_zero_of_lt
    (fun _ hi ↦ intCoeff_eq_zero_of_lt_minOrder hi)
    (fun _ hj ↦ intCoeff_eq_zero_of_lt_minOrder hj) hk⟩

/-- If `R` has no nonzero zero divisors, then `SkewLaurentSeries R α` has no nonzero zero
divisors. -/
instance instNoZeroDivisors [NoZeroDivisors R] (α : R ≃+* R) :
    NoZeroDivisors (SkewLaurentSeries R α) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    by_contra! hne
    rcases hne with ⟨hf, hg⟩
    have hlead : intCoeff (f * g) (minOrder f + minOrder g) ≠ 0 := by
      rw [intCoeff_mul_minOrder]
      refine mul_ne_zero (intCoeff_minOrder_ne_zero hf) ?_
      intro h0
      exact intCoeff_minOrder_ne_zero hg ((map_eq_zero_iff (α ^ minOrder f)
        (α ^ minOrder f).injective).1 h0)
    rw [hfg, intCoeff_zero] at hlead
    exact hlead rfl

end Semiring

/-! ### Ring calculus, formal geometric series, and unit characterization -/

section Ring

variable {R : Type*} [Ring R] {α : R ≃+* R}

@[simp, grind =]
theorem intCoeff_neg (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (-f) n = -intCoeff f n := rfl

@[simp, grind =]
theorem intCoeff_sub (f g : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (f - g) n = intCoeff f n - intCoeff g n := rfl

@[simp, grind =]
theorem intCoeff_zsmul (z : ℤ) (f : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (z • f) n = z • intCoeff f n := rfl

@[simp, grind =]
theorem intCoeff_sum {ι : Type*} (s : _root_.Finset ι) (F : ι → SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (∑ i ∈ s, F i) n = ∑ i ∈ s, intCoeff (F i) n := by
  classical
  induction s using _root_.Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [_root_.Finset.sum_insert ha, ih]

/-- If `R` is a domain, then `SkewLaurentSeries R α` is a domain. -/
instance instIsDomain [IsDomain R] (α : R ≃+* R) : IsDomain (SkewLaurentSeries R α) :=
  NoZeroDivisors.to_isDomain _

/-- If `intCoeff h n = 0` for all `n ≤ 0`, then `intCoeff (h ^ k) n = 0` for all `k : ℕ` and
`n < (k : ℤ)`. -/
theorem intCoeff_pow_eq_zero_of_lt {h : SkewLaurentSeries R α}
    (hh : ∀ n ≤ 0, intCoeff h n = 0) :
    ∀ (k : ℕ) {n : ℤ}, n < (k : ℤ) → intCoeff (h ^ k) n = 0
  | 0, n, hn => by
    have hn0 : n ≠ 0 := by omega
    rw [pow_zero, intCoeff_one, ite_eq_right hn0]
  | k + 1, n, hn => by
    rw [pow_succ]
    refine intCoeff_mul_eq_zero_of_lt (a := (k : ℤ)) (b := 1)
      (fun i hi ↦ intCoeff_pow_eq_zero_of_lt hh k hi)
      (fun j hj ↦ hh j (by omega)) ?_
    omega

private lemma isPWO_nonneg_ofAdd :
    ({s : Multiplicative ℤ | 0 ≤ Multiplicative.toAdd s}).IsPWO := by
  have huniv : (_root_.Set.univ : _root_.Set ℕ).IsPWO :=
    Set.isPWO_iff_isArtinian_and_isNarrow.2 Set.isArtinian_and_isNarrow_univ_nat
  have himg :
      ((fun k : ℕ ↦ Multiplicative.ofAdd (k : ℤ)) '' (_root_.Set.univ : _root_.Set ℕ)).IsPWO :=
    huniv.image_of_monotone fun a b hab ↦ by
      change (a : ℤ) ≤ (b : ℤ)
      omega
  refine himg.mono fun s hs ↦ ?_
  exact ⟨(Multiplicative.toAdd s).toNat, _root_.Set.mem_univ _, by
    change Multiplicative.ofAdd ↑(Multiplicative.toAdd s).toNat = s
    rw [Int.toNat_of_nonneg hs, ofAdd_toAdd]⟩

/-- The formal geometric series `geomInv h = ∑_{k ≥ 0} h^k` in `SkewLaurentSeries R α`, defined
with `n`-th integer coefficient `0` for `n < 0` and `∑ k ∈ Finset.range (n.toNat + 1),
intCoeff (h ^ k) n` for `n ≥ 0`. When `intCoeff h n = 0` for all `n ≤ 0`, `geomInv h` is the
two-sided multiplicative inverse of `1 - h`. -/
@[expose]
noncomputable def geomInv (h : SkewLaurentSeries R α) : SkewLaurentSeries R α where
  coeff s :=
    if Multiplicative.toAdd s < 0 then 0
    else ∑ k ∈ _root_.Finset.range ((Multiplicative.toAdd s).toNat + 1),
      intCoeff (h ^ k) (Multiplicative.toAdd s)
  isPWO_support' := by
    refine isPWO_nonneg_ofAdd.mono fun s hs ↦ ?_
    rw [Function.mem_support] at hs
    change 0 ≤ Multiplicative.toAdd s
    by_contra! hlt
    exact hs (ite_eq_left hlt)

/-- Integer-coefficient formula for `PaperLib.SkewLaurentSeries.geomInv`. -/
@[simp, grind =]
theorem intCoeff_geomInv (h : SkewLaurentSeries R α) (n : ℤ) :
    intCoeff (geomInv h) n =
      if n < 0 then 0 else ∑ k ∈ _root_.Finset.range (n.toNat + 1), intCoeff (h ^ k) n := rfl

private lemma intCoeff_geomInv_sub_geomSum_eq_zero {h : SkewLaurentSeries R α}
    (hh : ∀ m ≤ 0, intCoeff h m = 0) (N : ℕ) {j : ℤ} (hj : j < (N : ℤ)) :
    intCoeff (geomInv h - ∑ k ∈ _root_.Finset.range N, h ^ k) j = 0 := by
  rw [intCoeff_sub, intCoeff_geomInv, intCoeff_sum]
  by_cases hj0 : j < 0
  · rw [ite_eq_left hj0, zero_sub, neg_eq_zero]
    exact _root_.Finset.sum_eq_zero fun k _ ↦ intCoeff_pow_eq_zero_of_lt hh k (by omega)
  · rw [ite_eq_right hj0, sub_eq_zero]
    have hsub : _root_.Finset.range (j.toNat + 1) ⊆ _root_.Finset.range N :=
      _root_.Finset.range_mono (by
        have hjeq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
        omega)
    refine _root_.Finset.sum_subset hsub fun k _ hnot ↦ ?_
    rw [_root_.Finset.mem_range] at hnot
    have hkj : j < (k : ℤ) := by
      have : j.toNat + 1 ≤ k := by omega
      have hjeq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg (by omega)
      omega
    exact intCoeff_pow_eq_zero_of_lt hh k hkj

/-- Right geometric-series inversion: if `intCoeff h n = 0` for all `n ≤ 0`, then
`(1 - h) * geomInv h = 1`. -/
theorem one_sub_mul_geomInv {h : SkewLaurentSeries R α} (hh : ∀ n ≤ 0, intCoeff h n = 0) :
    (1 - h) * geomInv h = 1 := by
  ext n
  let N : ℕ := n.toNat + 1
  have hnN : n < (N : ℤ) := by dsimp [N]; omega
  let S : SkewLaurentSeries R α := ∑ k ∈ _root_.Finset.range N, h ^ k
  let rem : SkewLaurentSeries R α := geomInv h - S
  have hdecomp : geomInv h = S + rem := (add_sub_cancel S (geomInv h)).symm
  have hS : (1 - h) * S = 1 - h ^ N := mul_neg_geom_sum h N
  have hrem_vanish : ∀ j < (N : ℤ), intCoeff rem j = 0 :=
    fun _ hj ↦ intCoeff_geomInv_sub_geomSum_eq_zero hh N hj
  have hhrem : intCoeff (h * rem) n = 0 :=
    intCoeff_mul_eq_zero_of_lt (a := 1) (b := (N : ℤ))
      (fun i hi ↦ hh i (by omega)) hrem_vanish (by omega)
  rw [hdecomp, mul_add, hS, intCoeff_add, intCoeff_sub, sub_mul, one_mul, intCoeff_sub,
    hrem_vanish n hnN, hhrem, sub_zero, add_zero, intCoeff_pow_eq_zero_of_lt hh N hnN, sub_zero]

/-- Left geometric-series inversion: if `intCoeff h n = 0` for all `n ≤ 0`, then
`geomInv h * (1 - h) = 1`. -/
theorem geomInv_mul_one_sub {h : SkewLaurentSeries R α} (hh : ∀ n ≤ 0, intCoeff h n = 0) :
    geomInv h * (1 - h) = 1 := by
  ext n
  let N : ℕ := n.toNat + 1
  have hnN : n < (N : ℤ) := by dsimp [N]; omega
  let S : SkewLaurentSeries R α := ∑ k ∈ _root_.Finset.range N, h ^ k
  let rem : SkewLaurentSeries R α := geomInv h - S
  have hdecomp : geomInv h = S + rem := (add_sub_cancel S (geomInv h)).symm
  have hS : S * (1 - h) = 1 - h ^ N := geom_sum_mul_neg h N
  have hrem_vanish : ∀ j < (N : ℤ), intCoeff rem j = 0 :=
    fun _ hj ↦ intCoeff_geomInv_sub_geomSum_eq_zero hh N hj
  have hremh : intCoeff (rem * h) n = 0 :=
    intCoeff_mul_eq_zero_of_lt (a := (N : ℤ)) (b := 1)
      hrem_vanish (fun j hj ↦ hh j (by omega)) (by omega)
  rw [hdecomp, add_mul, hS, intCoeff_add, intCoeff_sub, mul_sub, mul_one, intCoeff_sub,
    hrem_vanish n hnN, hremh, sub_zero, add_zero, intCoeff_pow_eq_zero_of_lt hh N hnN, sub_zero]

/-- Any series `g : SkewLaurentSeries R α` with constant coefficient `1` and vanishing negative
coefficients has two-sided inverse `geomInv (1 - g)`. -/
theorem mul_geomInv_one_sub {g : SkewLaurentSeries R α}
    (hg0 : intCoeff g 0 = 1) (hgn : ∀ n < 0, intCoeff g n = 0) :
    g * geomInv (1 - g) = 1 := by
  have hh : ∀ n ≤ 0, intCoeff (1 - g) n = 0 := by
    intro n hn
    rcases hn.eq_or_lt with rfl | hlt
    · simp [hg0]
    · rw [intCoeff_sub, intCoeff_one, ite_eq_right hlt.ne, hgn n hlt, sub_zero]
  have h1 := one_sub_mul_geomInv hh
  rwa [sub_sub_cancel] at h1

/-- Left inverse counterpart to `PaperLib.SkewLaurentSeries.mul_geomInv_one_sub`. -/
theorem geomInv_one_sub_mul {g : SkewLaurentSeries R α}
    (hg0 : intCoeff g 0 = 1) (hgn : ∀ n < 0, intCoeff g n = 0) :
    geomInv (1 - g) * g = 1 := by
  have hh : ∀ n ≤ 0, intCoeff (1 - g) n = 0 := by
    intro n hn
    rcases hn.eq_or_lt with rfl | hlt
    · simp [hg0]
    · rw [intCoeff_sub, intCoeff_one, ite_eq_right hlt.ne, hgn n hlt, sub_zero]
  have h1 := geomInv_mul_one_sub hh
  rwa [sub_sub_cancel] at h1

/-- Any series `g : SkewLaurentSeries R α` with `intCoeff g 0 = 1` and `intCoeff g n = 0` for all
`n < 0` is a two-sided unit. -/
theorem isUnit_of_intCoeff_zero_eq_one {g : SkewLaurentSeries R α}
    (hg0 : intCoeff g 0 = 1) (hgn : ∀ n < 0, intCoeff g n = 0) : IsUnit g :=
  ⟨⟨g, geomInv (1 - g), mul_geomInv_one_sub hg0 hgn, geomInv_one_sub_mul hg0 hgn⟩, rfl⟩

/-- Explicit two-sided inverse `(XUnit ^ (-minOrder f)) * geomInv (1 - g) * C (u⁻¹)` constructed
for any `f : SkewLaurentSeries R α` and unit `u : Rˣ` equal to the leading coefficient
`intCoeff f (minOrder f)`. -/
@[expose]
noncomputable def leadUnitInv (f : SkewLaurentSeries R α) (u : Rˣ) : SkewLaurentSeries R α :=
  ((XUnit : (SkewLaurentSeries R α)ˣ) ^ (-minOrder f)).val *
    geomInv (1 - SkewPowerSeries.C (↑u⁻¹ : R) *
      (f * ((XUnit : (SkewLaurentSeries R α)ˣ) ^ (-minOrder f)).val)) *
    SkewPowerSeries.C (↑u⁻¹ : R)

/-- Right inverse identity `f * leadUnitInv f u = 1` when `↑u = intCoeff f (minOrder f)`. -/
theorem mul_leadUnitInv {f : SkewLaurentSeries R α} {u : Rˣ}
    (hu : (u : R) = intCoeff f (minOrder f)) :
    f * leadUnitInv f u = 1 := by
  let xm : SkewLaurentSeries R α := ((XUnit : (SkewLaurentSeries R α)ˣ) ^ minOrder f).val
  let xneg : SkewLaurentSeries R α := ((XUnit : (SkewLaurentSeries R α)ˣ) ^ (-minOrder f)).val
  have hx1 : xm * xneg = 1 := by
    dsimp [xm, xneg]
    rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  have hx2 : xneg * xm = 1 := by
    dsimp [xm, xneg]
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  let g : SkewLaurentSeries R α := SkewPowerSeries.C (↑u⁻¹ : R) * (f * xneg)
  have hg0 : intCoeff g 0 = 1 := by
    dsimp [g, xneg]
    rw [intCoeff_C_mul, intCoeff_mul_XUnit_zpow, sub_neg_eq_add, zero_add, ← hu, Units.inv_mul]
  have hgn : ∀ n < 0, intCoeff g n = 0 := by
    intro n hn
    dsimp [g, xneg]
    rw [intCoeff_C_mul, intCoeff_mul_XUnit_zpow,
      intCoeff_eq_zero_of_lt_minOrder (by omega), mul_zero]
  have hf_eq : f = SkewPowerSeries.C (u : R) * g * xm := by
    dsimp [g]
    calc
      f = 1 * (f * 1) := by rw [one_mul, mul_one]
      _ = (SkewPowerSeries.C (u : R) * SkewPowerSeries.C (↑u⁻¹ : R)) * (f * (xneg * xm)) := by
        rw [← map_mul, Units.mul_inv, map_one, hx2]
      _ = SkewPowerSeries.C (u : R) * (SkewPowerSeries.C (↑u⁻¹ : R) * (f * xneg)) * xm := by
        simp only [mul_assoc]
  have hdef : leadUnitInv f u = xneg * geomInv (1 - g) * SkewPowerSeries.C (↑u⁻¹ : R) := rfl
  calc
    f * leadUnitInv f u
      = (SkewPowerSeries.C (u : R) * g * xm) *
          (xneg * geomInv (1 - g) * SkewPowerSeries.C (↑u⁻¹ : R)) := by
        rw [hdef, hf_eq]
    _ = SkewPowerSeries.C (u : R) * (g * ((xm * xneg) * geomInv (1 - g))) *
          SkewPowerSeries.C (↑u⁻¹ : R) := by
        simp only [mul_assoc]
    _ = SkewPowerSeries.C (u : R) * SkewPowerSeries.C (↑u⁻¹ : R) := by
        rw [hx1, one_mul, mul_geomInv_one_sub hg0 hgn, mul_one]
    _ = 1 := by rw [← map_mul, Units.mul_inv, map_one]

/-- Left inverse identity `leadUnitInv f u * f = 1` when `↑u = intCoeff f (minOrder f)`. -/
theorem leadUnitInv_mul {f : SkewLaurentSeries R α} {u : Rˣ}
    (hu : (u : R) = intCoeff f (minOrder f)) :
    leadUnitInv f u * f = 1 := by
  let xm : SkewLaurentSeries R α := ((XUnit : (SkewLaurentSeries R α)ˣ) ^ minOrder f).val
  let xneg : SkewLaurentSeries R α := ((XUnit : (SkewLaurentSeries R α)ˣ) ^ (-minOrder f)).val
  have hx2 : xneg * xm = 1 := by
    dsimp [xm, xneg]
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  let g : SkewLaurentSeries R α := SkewPowerSeries.C (↑u⁻¹ : R) * (f * xneg)
  have hg0 : intCoeff g 0 = 1 := by
    dsimp [g, xneg]
    rw [intCoeff_C_mul, intCoeff_mul_XUnit_zpow, sub_neg_eq_add, zero_add, ← hu, Units.inv_mul]
  have hgn : ∀ n < 0, intCoeff g n = 0 := by
    intro n hn
    dsimp [g, xneg]
    rw [intCoeff_C_mul, intCoeff_mul_XUnit_zpow,
      intCoeff_eq_zero_of_lt_minOrder (by omega), mul_zero]
  have hf_eq : f = SkewPowerSeries.C (u : R) * g * xm := by
    dsimp [g]
    calc
      f = 1 * (f * 1) := by rw [one_mul, mul_one]
      _ = (SkewPowerSeries.C (u : R) * SkewPowerSeries.C (↑u⁻¹ : R)) * (f * (xneg * xm)) := by
        rw [← map_mul, Units.mul_inv, map_one, hx2]
      _ = SkewPowerSeries.C (u : R) * (SkewPowerSeries.C (↑u⁻¹ : R) * (f * xneg)) * xm := by
        simp only [mul_assoc]
  have hcu : SkewPowerSeries.C (↑u⁻¹ : R) * (SkewPowerSeries.C (u : R) : SkewLaurentSeries R α) =
      1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hdef : leadUnitInv f u = xneg * geomInv (1 - g) * SkewPowerSeries.C (↑u⁻¹ : R) := rfl
  calc
    leadUnitInv f u * f
      = (xneg * geomInv (1 - g) * SkewPowerSeries.C (↑u⁻¹ : R)) *
          (SkewPowerSeries.C (u : R) * g * xm) := by
        rw [hdef, hf_eq]
    _ = xneg * (geomInv (1 - g) *
          ((SkewPowerSeries.C (↑u⁻¹ : R) * SkewPowerSeries.C (u : R)) * g)) * xm := by
        simp only [mul_assoc]
    _ = xneg * xm := by
        rw [hcu, one_mul, geomInv_one_sub_mul hg0 hgn, mul_one]
    _ = 1 := hx2

/-- Every skew Laurent series whose leading coefficient `intCoeff f (minOrder f)` is a unit of `R`
is a two-sided unit of `SkewLaurentSeries R α`. -/
theorem isUnit_of_isUnit_intCoeff_minOrder {f : SkewLaurentSeries R α}
    (hu : IsUnit (intCoeff f (minOrder f))) : IsUnit f := by
  rcases hu with ⟨u, hu⟩
  exact ⟨⟨f, leadUnitInv f u, mul_leadUnitInv hu, leadUnitInv_mul hu⟩, rfl⟩

/-- Over any domain `R`, a skew Laurent series `f : SkewLaurentSeries R α` is a two-sided unit if
and only if its leading coefficient `intCoeff f (minOrder f)` is a two-sided unit in `R`. -/
theorem isUnit_iff_isUnit_intCoeff_minOrder [IsDomain R] {f : SkewLaurentSeries R α} :
    IsUnit f ↔ IsUnit (intCoeff f (minOrder f)) := by
  refine ⟨?_, isUnit_of_isUnit_intCoeff_minOrder⟩
  rintro ⟨⟨f, q, hfq, hqf⟩, rfl⟩
  have hf0 : f ≠ 0 := left_ne_zero_of_mul_eq_one hfq
  have hq0 : q ≠ 0 := right_ne_zero_of_mul_eq_one hfq
  have hord : minOrder f + minOrder q = 0 := by
    rw [← minOrder_mul hf0 hq0, hfq, minOrder_one]
  have hord' : minOrder q + minOrder f = 0 := by omega
  have h1 : intCoeff f (minOrder f) * (α ^ minOrder f) (intCoeff q (minOrder q)) = 1 := by
    have := congrArg (fun p : SkewLaurentSeries R α ↦ intCoeff p (minOrder f + minOrder q)) hfq
    rwa [intCoeff_mul_minOrder, hord, intCoeff_one, ite_eq_left rfl] at this
  have h2 : intCoeff q (minOrder q) * (α ^ minOrder q) (intCoeff f (minOrder f)) = 1 := by
    have := congrArg (fun p : SkewLaurentSeries R α ↦ intCoeff p (minOrder q + minOrder f)) hqf
    rwa [intCoeff_mul_minOrder, hord', intCoeff_one, ite_eq_left rfl] at this
  have h2' : (α ^ minOrder f) (intCoeff q (minOrder q)) * intCoeff f (minOrder f) = 1 := by
    have hmap := congrArg (α ^ minOrder f) h2
    rw [map_mul, map_one] at hmap
    have hcancel : (α ^ minOrder f) ((α ^ minOrder q) (intCoeff f (minOrder f))) =
        intCoeff f (minOrder f) := by
      change ((α ^ minOrder f * α ^ minOrder q : R ≃+* R)) (intCoeff f (minOrder f)) = _
      rw [← zpow_add, hord, zpow_zero]
      rfl
    rwa [hcancel] at hmap
  exact ⟨⟨intCoeff f (minOrder f), (α ^ minOrder f) (intCoeff q (minOrder q)), h1, h2'⟩, rfl⟩

end Ring

/-! ### Hilbert–Krylov–Malcev–Neumann division ring structure -/

section DivisionRing

variable {D : Type*} [DivisionRing D]

/-- Explicit multiplicative inversion on `SkewLaurentSeries D α` over a division ring `D`, mapping
`0 ↦ 0` and any `f ≠ 0` to
`X^(-minOrder f) * geomInv (1 - g) * C ((intCoeff f (minOrder f))⁻¹)`. -/
noncomputable instance instInv (α : D ≃+* D) : Inv (SkewLaurentSeries D α) where
  inv f := by
    classical
    exact if f = 0 then 0
      else
        let m := minOrder f
        let u := intCoeff f m
        ((XUnit : (SkewLaurentSeries D α)ˣ) ^ (-m)).val *
          geomInv (1 - SkewPowerSeries.C u⁻¹ *
            (f * ((XUnit : (SkewLaurentSeries D α)ˣ) ^ (-m)).val)) *
          SkewPowerSeries.C u⁻¹

/-- Unfolded formula for `f⁻¹` in `SkewLaurentSeries D α`. -/
theorem inv_def {α : D ≃+* D} (f : SkewLaurentSeries D α) [Decidable (f = 0)] :
    f⁻¹ =
      if f = 0 then 0
      else
        ((XUnit : (SkewLaurentSeries D α)ˣ) ^ (-minOrder f)).val *
          geomInv (1 - SkewPowerSeries.C (intCoeff f (minOrder f))⁻¹ *
            (f * ((XUnit : (SkewLaurentSeries D α)ˣ) ^ (-minOrder f)).val)) *
          SkewPowerSeries.C (intCoeff f (minOrder f))⁻¹ := by
  change @ite _ (f = 0) (Classical.propDecidable _) _ _ = if f = 0 then _ else _
  congr

private lemma inv_eq_leadUnitInv {α : D ≃+* D} {f : SkewLaurentSeries D α} (hf : f ≠ 0) :
    f⁻¹ = leadUnitInv f (Units.mk0 (intCoeff f (minOrder f)) (intCoeff_minOrder_ne_zero hf)) := by
  classical
  rw [inv_def, ite_eq_right hf]
  rfl

private theorem inv_zero' (α : D ≃+* D) : (0 : SkewLaurentSeries D α)⁻¹ = 0 := by
  classical
  rw [inv_def, ite_eq_left rfl]

private theorem mul_inv_cancel' {α : D ≃+* D} (f : SkewLaurentSeries D α) (hf : f ≠ 0) :
    f * f⁻¹ = 1 := by
  rw [inv_eq_leadUnitInv hf]
  exact mul_leadUnitInv rfl

/-- Right-inverse law `f * f⁻¹ = 1` for nonzero skew Laurent series over a division ring `D`. -/
theorem mul_inv_cancel_of_ne_zero {α : D ≃+* D} {f : SkewLaurentSeries D α} (hf : f ≠ 0) :
    f * f⁻¹ = 1 :=
  mul_inv_cancel' f hf

/-- Left-inverse law `f⁻¹ * f = 1` for nonzero skew Laurent series over a division ring `D`. -/
theorem inv_mul_cancel_of_ne_zero {α : D ≃+* D} {f : SkewLaurentSeries D α} (hf : f ≠ 0) :
    f⁻¹ * f = 1 := by
  rw [inv_eq_leadUnitInv hf]
  exact leadUnitInv_mul rfl

/-- **Hilbert–Krylov–Malcev–Neumann theorem** for skew Laurent series: for any division ring `D` and
ring automorphism `α : D ≃+* D`, `SkewLaurentSeries D α` is a division ring. -/
noncomputable instance instDivisionRing (α : D ≃+* D) : DivisionRing (SkewLaurentSeries D α) where
  mul_inv_cancel := private mul_inv_cancel'
  inv_zero := private inv_zero' α
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

end DivisionRing

/-! ### Center characterization and Hilbert's noncommutative division ring over `ℂ` -/

section Center

private lemma zpow_apply_eq_self_of_apply_eq_self {R : Type*} [Semiring R] {α : R ≃+* R} {r : R}
    (hr : α r = r) : ∀ m : ℤ, (α ^ m) r = r := by
  have hsymm : α.symm r = r := α.injective (by rw [α.apply_symm_apply, hr])
  have hnat : ∀ (β : R ≃+* R), β r = r → ∀ k : ℕ, (β ^ k) r = r := by
    intro β hβ k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ']
      exact (congrArg β ih).trans hβ
  intro m
  cases m with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat α hr k
  | negSucc k =>
    have hinv : (α ^ Int.negSucc k : R ≃+* R) = (α.symm : R ≃+* R) ^ (k + 1) := by
      rw [zpow_negSucc, ← inv_pow]; rfl
    rw [hinv]
    exact hnat α.symm hsymm (k + 1)

/-- Over any commutative ring `R`, a skew Laurent series `f : SkewLaurentSeries R α` whose
coefficients are fixed by `α` and whose nonzero coefficients only occur at exponents `n` with
`α ^ n = 1` lies in `Subring.center (SkewLaurentSeries R α)`. -/
theorem mem_center_of_fixed_of_zpow_eq_one {R : Type*} [CommRing R] {α : R ≃+* R}
    {f : SkewLaurentSeries R α} (hfix : ∀ n : ℤ, α (intCoeff f n) = intCoeff f n)
    (hpow : ∀ n : ℤ, intCoeff f n ≠ 0 → α ^ n = 1) :
    f ∈ Subring.center (SkewLaurentSeries R α) := by
  rw [Subring.mem_center_iff]
  intro g
  ext n
  simp only [intCoeff_def, SkewPowerSeries.coeff_mul]
  refine _root_.Finset.sum_nbij' (fun uv ↦ (uv.2, uv.1)) (fun vu ↦ (vu.2, vu.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [SkewPowerSeries.mem_mulAntidiagonal] at huv ⊢
    exact ⟨huv.2.1, huv.1, by rw [mul_comm, huv.2.2]⟩
  · rintro ⟨v, u⟩ hvu
    rw [SkewPowerSeries.mem_mulAntidiagonal] at hvu ⊢
    exact ⟨hvu.2.1, hvu.1, by rw [mul_comm, hvu.2.2]⟩
  · rintro ⟨_, _⟩ _; rfl
  · rintro ⟨_, _⟩ _; rfl
  · rintro ⟨u, v⟩ huv
    rw [SkewPowerSeries.mem_mulAntidiagonal, SkewPowerSeries.mem_support] at huv
    rcases huv with ⟨_, hvf, _⟩
    have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
    have hv : v = Multiplicative.ofAdd (Multiplicative.toAdd v) := (ofAdd_toAdd v).symm
    rw [hu, hv, RingEquiv.zpowersEndHom_ofAdd, RingEquiv.zpowersEndHom_ofAdd]
    change intCoeff g (Multiplicative.toAdd u) *
        (α ^ Multiplicative.toAdd u) (intCoeff f (Multiplicative.toAdd v)) =
      intCoeff f (Multiplicative.toAdd v) *
        (α ^ Multiplicative.toAdd v) (intCoeff g (Multiplicative.toAdd u))
    have hvf' : intCoeff f (Multiplicative.toAdd v) ≠ 0 := by rwa [hv] at hvf
    rw [zpow_apply_eq_self_of_apply_eq_self (hfix (Multiplicative.toAdd v))
        (Multiplicative.toAdd u),
      hpow (Multiplicative.toAdd v) hvf']
    change intCoeff g _ * intCoeff f _ = intCoeff f _ * intCoeff g _
    exact mul_comm _ _

/-- **Center of a skew Laurent series ring over a commutative domain**: for a commutative ring `R`
without nonzero zero divisors and any automorphism `α : R ≃+* R`, `f` belongs to
`Subring.center (SkewLaurentSeries R α)` if and only if `α (intCoeff f n) = intCoeff f n` for all
`n : ℤ` and `α ^ n = 1` whenever `intCoeff f n ≠ 0`. -/
theorem mem_center_iff {R : Type*} [CommRing R] [NoZeroDivisors R] {α : R ≃+* R}
    {f : SkewLaurentSeries R α} :
    f ∈ Subring.center (SkewLaurentSeries R α) ↔
      (∀ n : ℤ, α (intCoeff f n) = intCoeff f n) ∧
        (∀ n : ℤ, intCoeff f n ≠ 0 → α ^ n = 1) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hfix, hpow⟩ ↦ mem_center_of_fixed_of_zpow_eq_one hfix hpow⟩
  rw [Subring.mem_center_iff] at hf
  refine ⟨fun n ↦ ?_, fun n hfn ↦ ?_⟩
  · have hX := congrArg (fun p : SkewLaurentSeries R α ↦ intCoeff p (n + 1)) (hf X)
    simpa only [intCoeff_X_mul, intCoeff_mul_X, add_sub_cancel_right] using hX
  · ext r
    have hCr := congrArg (fun p : SkewLaurentSeries R α ↦ intCoeff p n)
      (hf (SkewPowerSeries.C (ω := RingEquiv.zpowersEndHom α) r))
    rw [intCoeff_C_mul, intCoeff_mul_C, mul_comm r (intCoeff f n)] at hCr
    have hzero : intCoeff f n * ((α ^ n) r - r) = 0 := by
      rw [mul_sub, hCr, sub_self]
    rcases mul_eq_zero.1 hzero with h0 | hsub
    · exact (hfn h0).elim
    · exact sub_eq_zero.1 hsub

/-- When `α` has infinite order in `Aut(R)` (`α ^ n = 1 → n = 0`), the center of
`SkewLaurentSeries R α` over a commutative domain `R` consists precisely of constant series fixed
by `α`. -/
theorem mem_center_iff_of_zpow_eq_one {R : Type*} [CommRing R] [NoZeroDivisors R] {α : R ≃+* R}
    (hinf : ∀ n : ℤ, α ^ n = 1 → n = 0) {f : SkewLaurentSeries R α} :
    f ∈ Subring.center (SkewLaurentSeries R α) ↔
      ∃ r : R, α r = r ∧ f = SkewPowerSeries.C r := by
  rw [mem_center_iff]
  constructor
  · rintro ⟨hfix, hpow⟩
    refine ⟨intCoeff f 0, hfix 0, ext_intCoeff fun n ↦ ?_⟩
    by_cases hn : n = 0
    · subst hn; simp
    · rw [intCoeff_C_of_ne _ hn]
      by_contra hfn
      exact hn (hinf n (hpow n hfn))
  · rintro ⟨r, hr, rfl⟩
    refine ⟨fun n ↦ ?_, fun n hfn ↦ ?_⟩
    · by_cases hn : n = 0
      · subst hn; simpa using hr
      · simp [hn]
    · by_cases hn : n = 0
      · subst hn; simp
      · exact (hfn (intCoeff_C_of_ne r hn)).elim

/-- In Hilbert's skew Laurent division ring `SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv` over
`ℂ` twisted by complex conjugation, `X` and `C Complex.I` do not commute. -/
theorem X_mul_C_I_ne_C_I_mul_X :
    (X : SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv) * SkewPowerSeries.C Complex.I ≠
      SkewPowerSeries.C Complex.I * X := by
  intro hcomm
  have h1 := congrArg
    (fun p : SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv ↦ intCoeff p 1) hcomm
  rw [X_mul_C, intCoeff_C_mul, intCoeff_C_mul, intCoeff_X, ite_eq_left rfl, mul_one, mul_one] at h1
  have hconj : (Complex.conjAe.toRingEquiv Complex.I : ℂ) = -Complex.I := by
    change (starRingEnd ℂ) Complex.I = -Complex.I
    exact Complex.conj_I
  rw [hconj] at h1
  have him := congrArg Complex.im h1
  simp at him
  linarith

/-- Concrete witness that `SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv` is a noncommutative
division ring (`∃ a b, a * b ≠ b * a`). -/
theorem exists_mul_ne_comm_complex_conj :
    ∃ a b : SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv, a * b ≠ b * a :=
  ⟨X, SkewPowerSeries.C Complex.I, X_mul_C_I_ne_C_I_mul_X⟩

private lemma conjAe_toRingEquiv_sq :
    (Complex.conjAe.toRingEquiv : ℂ ≃+* ℂ) ^ (2 : ℤ) = 1 := by
  ext z
  change Complex.conjAe (Complex.conjAe z) = z
  simp

private lemma conjAe_toRingEquiv_zpow_eq_one_iff (n : ℤ) :
    (Complex.conjAe.toRingEquiv : ℂ ≃+* ℂ) ^ n = 1 ↔ Even n := by
  constructor
  · intro h
    by_contra hnot
    rcases Int.not_even_iff_odd.1 hnot with ⟨k, rfl⟩
    have hk :
        (Complex.conjAe.toRingEquiv : ℂ ≃+* ℂ) ^ (2 * k + 1 : ℤ) =
          Complex.conjAe.toRingEquiv := by
      rw [zpow_add, zpow_mul, conjAe_toRingEquiv_sq, one_zpow, one_mul, zpow_one]
    rw [hk] at h
    have hI : (Complex.conjAe.toRingEquiv Complex.I : ℂ) = Complex.I :=
      DFunLike.congr_fun h Complex.I
    have hconj : (Complex.conjAe.toRingEquiv Complex.I : ℂ) = -Complex.I := by
      change (starRingEnd ℂ) Complex.I = -Complex.I
      exact Complex.conj_I
    rw [hconj] at hI
    have him := congrArg Complex.im hI
    simp at him
    linarith
  · rintro ⟨k, rfl⟩
    rw [← two_mul, zpow_mul, conjAe_toRingEquiv_sq, one_zpow]

/-- The center of Hilbert's skew Laurent division ring
`SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv` consists precisely of series with real
(`star`-fixed) coefficients supported in even integer degrees. -/
theorem mem_center_complex_conj_iff
    {f : SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv} :
    f ∈ Subring.center (SkewLaurentSeries ℂ Complex.conjAe.toRingEquiv) ↔
      (∀ n : ℤ, star (intCoeff f n) = intCoeff f n) ∧
        (∀ n : ℤ, intCoeff f n ≠ 0 → Even n) := by
  rw [mem_center_iff]
  simp only [conjAe_toRingEquiv_zpow_eq_one_iff]
  rfl

end Center

end SkewLaurentSeries

end PaperLib

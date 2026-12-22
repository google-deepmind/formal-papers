module

public import PaperLib.RingTheory.HahnSeries.ValuationSubring
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.IsRealClosed.Basic
public import Mathlib.GroupTheory.Divisible
public import TauCeti.RingTheory.HahnSeries.Map

import TauCeti.RingTheory.Polynomial.ScaleRoots

/-!
# Divisible Value Groups, Slope Normalization, Quadratic Extensions, and Closure Descent

This module develops the divisible-value-group normalization, quadratic scalar-extension
isomorphism, and polynomial/power descent machinery for Hahn series fields:

1. **Divisible ordered abelian groups (`HahnSeries.existsUnique_nsmul_eq`,
   `HahnSeries.le_iff_of_nsmul_eq`, `HahnSeries.nsmul_le_iff_of_nsmul_eq`)**: unique divisibility
   under `IsDivisibleBy Γ ℕ` and cross-multiplication order-comparison laws for `n • ·` on linearly
   ordered additive commutative groups.
2. **Newton slope normalization over divisible value groups
   (`HahnSeries.exists_monic_nonnegSubring_scaleRoots`,
   `HahnSeries.exists_monic_nonnegSubring_scaleRoots_of_nextCoeff_eq_zero`,
   `HahnSeries.isRoot_scaleRoots_single_mul`)**: every monic polynomial `P ∈ K⟦Γ⟧[X]` other than
   `X ^ P.natDegree` over a field `K` and a divisible linearly ordered abelian group `Γ` rescales
   via `Polynomial.scaleRoots` at a monomial `single s 1` to a monic polynomial
   `Q ∈ (nonnegSubring Γ K)[X]` of equal degree whose residue modulo `posOrderIdeal Γ K` is not
   `X ^ Q.natDegree` and preserves vanishing subleading coefficient (`nextCoeff = 0`).
3. **Quadratic extension algebra isomorphism (`HahnSeries.quadraticAlgebraAlgEquiv`,
   `HahnSeries.quadraticAlgebraNegOneZeroAlgEquiv`,
   `HahnSeries.instIsQuadraticExtensionQuadraticAlgebra`)**: canonical `R⟦Γ⟧`-algebra isomorphism
   `QuadraticAlgebra R⟦Γ⟧ (C a) (C b) ≃ₐ[R⟦Γ⟧] HahnSeries Γ (QuadraticAlgebra R a b)` over any
   linearly ordered cancellative additive commutative monoid `Γ` and commutative ring `R`, its
   `a = -1, b = 0` specialization, and its `Algebra.IsQuadraticExtension` instance.
4. **Integral-root bound, `n`-th power necessity, and descent of `IsAlgClosed` / `IsRealClosed`
   (`HahnSeries.mem_nonnegSubring_and_isRoot_coeff_zero_of_monic_isRoot`,
   `HahnSeries.exists_nsmul_eq_and_pow_eq_of_pow_eq`, `HahnSeries.isSquare_C_iff`,
   `HahnSeries.isAlgClosed_of_isAlgClosed_hahnSeries`,
   `HahnSeries.isDivisibleBy_of_isAlgClosed_hahnSeries`,
   `HahnSeries.isRealClosed_of_isRealClosed_hahnSeries`,
   `HahnSeries.isDivisibleBy_of_isRealClosed_hahnSeries`)**, together with concrete
   separating witnesses on `ℝ⟦ℤ⟧`, `ℂ⟦ℤ⟧`, and `ℚ⟦ℚ⟧`.

## Main declarations

* `HahnSeries.existsUnique_nsmul_eq`, `HahnSeries.le_iff_of_nsmul_eq`,
  `HahnSeries.nsmul_le_iff_of_nsmul_eq`
* `HahnSeries.isRoot_scaleRoots_single_mul`, `HahnSeries.exists_monic_nonnegSubring_scaleRoots`,
  `HahnSeries.exists_monic_nonnegSubring_scaleRoots_of_nextCoeff_eq_zero`
* `HahnSeries.instAlgebraQuadraticAlgebra`, `HahnSeries.quadraticAlgebraAlgEquiv`,
  `HahnSeries.quadraticAlgebraNegOneZeroAlgEquiv`,
  `HahnSeries.instIsQuadraticExtensionQuadraticAlgebra`
* `HahnSeries.nsmul_order_and_leadingCoeff_pow_of_pow_eq`,
  `HahnSeries.exists_nsmul_eq_and_pow_eq_of_pow_eq`, `HahnSeries.isSquare_C_iff`,
  `HahnSeries.not_isSquare_neg_one_hahnSeries_iff`,
  `HahnSeries.mem_nonnegSubring_and_isRoot_coeff_zero_of_monic_isRoot`
* `HahnSeries.isRootableBy_and_isDivisibleBy_of_forall_exists_pow_eq`,
  `HahnSeries.isAlgClosed_of_isAlgClosed_hahnSeries`,
  `HahnSeries.isDivisibleBy_of_isAlgClosed_hahnSeries`,
  `HahnSeries.isRealClosed_of_isRealClosed_hahnSeries`,
  `HahnSeries.isDivisibleBy_of_isRealClosed_hahnSeries`
* `HahnSeries.not_isSquare_single_one_int_real`,
  `HahnSeries.not_isRealClosed_hahnSeries_int_real`,
  `HahnSeries.not_isAlgClosed_hahnSeries_int_complex`,
  `HahnSeries.not_isRealClosed_hahnSeries_rat_rat`
-/

@[expose] public section

open Polynomial

namespace HahnSeries

/-! ### Divisible ordered abelian groups and unique division -/

section DivisibleOrdered

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- Unique divisibility by `n ≠ 0` in a divisible linearly ordered abelian group `Γ`. -/
theorem existsUnique_nsmul_eq [IsDivisibleBy Γ ℕ] {n : ℕ} (hn : n ≠ 0) (g : Γ) :
    ∃! h : Γ, n • h = g := by
  obtain ⟨h, hh⟩ := IsDivisibleBy.exists_div g hn
  exact ⟨h, hh, fun h' hh' ↦ nsmul_right_injective hn (hh'.trans hh.symm)⟩

/-- Cross-multiplication comparison at nonzero denominators `m` and `n` in a linearly ordered
abelian group `Γ`: if `m • x = a` and `n • y = b`, then `x ≤ y ↔ n • a ≤ m • b`. -/
theorem le_iff_of_nsmul_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) {a b x y : Γ}
    (hx : m • x = a) (hy : n • y = b) :
    x ≤ y ↔ n • a ≤ m • b := by
  rw [← nsmul_le_nsmul_iff_right (Nat.mul_ne_zero hm hn)]
  have hL : (m * n) • x = n • a := by rw [mul_comm, mul_nsmul', hx]
  have hR : (m * n) • y = m • b := by rw [mul_nsmul', hy]
  rw [hL, hR]

/-- Clearing a nonzero denominator `m` in `n • x ≤ b` when `m • x = a`. -/
theorem nsmul_le_iff_of_nsmul_eq {m n : ℕ} (hm : m ≠ 0) {a b x : Γ} (hx : m • x = a) :
    n • x ≤ b ↔ n • a ≤ m • b := by
  rw [← nsmul_le_nsmul_iff_right hm, ← mul_nsmul', mul_comm, mul_nsmul', hx]

end DivisibleOrdered

/-! ### Newton slope normalization over divisible value groups -/

section SlopeNormalization

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- Root-lifting along monomial `scaleRoots`: if `z : K⟦Γ⟧` is a root of `Q.map subtype`, then
`single s 1 * z` is a root of `(Q.map subtype).scaleRoots (single s 1)`. -/
theorem isRoot_scaleRoots_single_mul {Q : (nonnegSubring Γ K)[X]} {s : Γ} {z : K⟦Γ⟧}
    (hz : (Q.map (nonnegSubring Γ K).subtype).IsRoot z) :
    ((Q.map (nonnegSubring Γ K).subtype).scaleRoots (single s 1)).IsRoot (single s 1 * z) := by
  rw [IsRoot.def, scaleRoots_eval_mul, hz.eq_zero, mul_zero]

variable [IsDivisibleBy Γ ℕ]

/-- Newton slope normalization over a divisible linearly ordered abelian group `Γ`: for any monic
polynomial `P : K⟦Γ⟧[X]` with `0 < P.natDegree` and `P ≠ X ^ P.natDegree`, there exist an exponent
`s : Γ` and a monic polynomial `Q : (nonnegSubring Γ K)[X]` of equal degree such that
`P = (Q.map subtype).scaleRoots (single s 1)`, the constant-term reduction of `Q` is not
`X ^ Q.natDegree`, and vanishing of `P.nextCoeff` descends to the reduction of `Q`. -/
theorem exists_monic_nonnegSubring_scaleRoots {P : K⟦Γ⟧[X]} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) (hX : P ≠ X ^ P.natDegree) :
    ∃ (s : Γ) (Q : (nonnegSubring Γ K)[X]),
      Q.Monic ∧
      Q.natDegree = P.natDegree ∧
      P = (Q.map (nonnegSubring Γ K).subtype).scaleRoots (single s 1) ∧
      Q.map (constantCoeffRingHom Γ K) ≠ X ^ Q.natDegree ∧
      (P.nextCoeff = 0 → (Q.map (constantCoeffRingHom Γ K)).nextCoeff = 0) := by
  classical
  set m := P.natDegree
  have hJ : ({j ∈ Finset.range m | P.coeff j ≠ 0} : Finset ℕ).Nonempty := by
    by_contra hEmpty
    rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
    apply hX
    ext j
    rcases lt_trichotomy j m with hjm | rfl | hmj
    · have hj0 : P.coeff j = 0 := by
        by_contra hj
        have hmem : j ∈ ({j ∈ Finset.range m | P.coeff j ≠ 0} : Finset ℕ) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj⟩
        rw [hEmpty] at hmem
        exact Finset.notMem_empty j hmem
      rw [hj0, coeff_X_pow, ite_eq_right hjm.ne]
    · rw [hP.coeff_natDegree, coeff_X_pow_self]
    · rw [coeff_eq_zero_of_natDegree_lt hmj, coeff_X_pow, ite_eq_right hmj.ne']
  let q : ℕ → Γ := fun j ↦
    if hj : j < m then
      (IsDivisibleBy.exists_div (P.coeff j).order (Nat.sub_pos_of_lt hj).ne').choose
    else 0
  have hq : ∀ j < m, (m - j) • q j = (P.coeff j).order := fun j hj ↦ by
    simpa [q, hj] using
      (IsDivisibleBy.exists_div (P.coeff j).order (Nat.sub_pos_of_lt hj).ne').choose_spec
  obtain ⟨j₀, hj₀mem, hmin⟩ := Finset.exists_min_image _ q hJ
  obtain ⟨hj₀m, hj₀ne⟩ := Finset.mem_filter.mp hj₀mem
  rw [Finset.mem_range] at hj₀m
  set s : Γ := q j₀
  have hms_j₀ : (m - j₀) • s = (P.coeff j₀).order := hq j₀ hj₀m
  have hlifts : P.scaleRoots (single (-s) 1) ∈ lifts (nonnegSubring Γ K).subtype := by
    refine (lifts_iff_coeff_lifts _).mpr fun j ↦ ?_
    refine ⟨⟨(P.scaleRoots (single (-s) 1)).coeff j, ?_⟩, rfl⟩
    rw [mem_nonnegSubring_iff, coeff_scaleRoots, single_pow, one_pow]
    have hneg_smul : (m - j) • (-s) = -((m - j) • s) := smul_neg (m - j) s
    rw [hneg_smul]
    by_cases hj : P.coeff j = 0
    · simp [hj]
    rcases (le_natDegree_of_ne_zero hj).lt_or_eq with hjm | rfl
    · have hs_le : s ≤ q j :=
        hmin j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hj⟩)
      have hord_le : (m - j) • s ≤ (P.coeff j).order := by
        have h1 := (nsmul_right_strictMono (Nat.sub_pos_of_lt hjm).ne').monotone hs_le
        rwa [hq j hjm] at h1
      rw [orderTop_mul, ← order_eq_orderTop_of_ne_zero hj, orderTop_single one_ne_zero,
        ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_le_coe, ← sub_eq_add_neg]
      exact sub_nonneg.mpr hord_le
    · simp [m, hP.leadingCoeff]
  obtain ⟨Q, hQmap, hQdeg, hQmon⟩ := lifts_and_natDegree_eq_and_monic hlifts
    ((monic_scaleRoots_iff _).mpr hP)
  rw [natDegree_scaleRoots] at hQdeg
  have hQdeg_pos : 0 < Q.natDegree := hQdeg.symm ▸ hdeg
  have hPeq : P = (Q.map (nonnegSubring Γ K).subtype).scaleRoots (single s 1) := by
    rw [hQmap, ← scaleRoots_mul, single_mul_single, neg_add_cancel, one_mul, single_zero_one,
      scaleRoots_one]
  refine ⟨s, Q, hQmon, hQdeg, hPeq, ?_, ?_⟩
  · intro hred
    have h0 := congrArg (fun F ↦ F.coeff j₀) hred
    rw [coeff_map, constantCoeffRingHom_apply, coeff_X_pow,
      ite_eq_right (Nat.ne_of_lt (hQdeg ▸ hj₀m))] at h0
    have hQj₀ : (Q.coeff j₀ : K⟦Γ⟧) = P.coeff j₀ * single (-((m - j₀) • s)) 1 := by
      have hc := congrArg (fun F ↦ F.coeff j₀) hQmap
      have hneg_smul : (m - j₀) • (-s) = -((m - j₀) • s) := smul_neg (m - j₀) s
      simpa [coeff_map, coeff_scaleRoots, single_pow, one_pow, hneg_smul, m] using hc
    rw [hQj₀, hms_j₀, coeff_mul_single, mul_one, sub_neg_eq_add, zero_add] at h0
    exact coeff_order_eq_zero.not.mpr hj₀ne h0
  · intro hnext
    rw [nextCoeff_of_natDegree_pos (by rwa [hQmon.natDegree_map])]
    have h := congrArg nextCoeff hPeq
    rw [hnext, nextCoeff_scaleRoots, nextCoeff_map (Subring.subtype_injective _),
      nextCoeff_of_natDegree_pos hQdeg_pos] at h
    have hQnext : Q.coeff (Q.natDegree - 1) = 0 := by
      apply Subtype.ext
      exact (mul_eq_zero.mp h.symm).resolve_right (single_ne_zero one_ne_zero)
    rw [hQmon.natDegree_map, coeff_map, hQnext, map_zero]

/-- Depressed specialization of `exists_monic_nonnegSubring_scaleRoots` when `P.nextCoeff = 0`. -/
theorem exists_monic_nonnegSubring_scaleRoots_of_nextCoeff_eq_zero {P : K⟦Γ⟧[X]} (hP : P.Monic)
    (hdeg : 0 < P.natDegree) (hnext : P.nextCoeff = 0) (hX : P ≠ X ^ P.natDegree) :
    ∃ (s : Γ) (Q : (nonnegSubring Γ K)[X]),
      Q.Monic ∧
      Q.natDegree = P.natDegree ∧
      P = (Q.map (nonnegSubring Γ K).subtype).scaleRoots (single s 1) ∧
      (Q.map (constantCoeffRingHom Γ K)).nextCoeff = 0 ∧
      Q.map (constantCoeffRingHom Γ K) ≠ X ^ Q.natDegree := by
  obtain ⟨s, Q, hQmon, hQdeg, hPeq, hred, hnext_imp⟩ :=
    exists_monic_nonnegSubring_scaleRoots hP hdeg hX
  exact ⟨s, Q, hQmon, hQdeg, hPeq, hnext_imp hnext, hred⟩

end SlopeNormalization

/-! ### Quadratic extension algebra isomorphism for Hahn series -/

section QuadraticExtension

variable {Γ R : Type*} [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [CommRing R]

/-- Coefficientwise `R⟦Γ⟧`-algebra structure on `HahnSeries Γ (QuadraticAlgebra R a b)` induced by
`mapRingHom (algebraMap R (QuadraticAlgebra R a b))`. -/
noncomputable instance instAlgebraQuadraticAlgebra (a b : R) :
    Algebra R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R a b)) :=
  RingHom.toAlgebra (mapRingHom (algebraMap R (QuadraticAlgebra R a b)))

/-- Explicit formula for `algebraMap R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R a b))`. -/
@[simp, grind =]
theorem algebraMap_quadraticAlgebra_apply (a b : R) (x : R⟦Γ⟧) :
    algebraMap R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R a b)) x =
      mapRingHom (algebraMap R (QuadraticAlgebra R a b)) x :=
  rfl

private lemma isPWO_quadraticHahn_support (a b : R) (z : QuadraticAlgebra R⟦Γ⟧ (C a) (C b)) :
    (Function.support fun g : Γ ↦ (⟨z.re.coeff g, z.im.coeff g⟩ : QuadraticAlgebra R a b)).IsPWO :=
  (z.re.isPWO_support.union z.im.isPWO_support).mono fun g hg ↦ by
    rw [Function.mem_support, ne_eq, QuadraticAlgebra.ext_iff, not_and_or] at hg
    exact hg

private lemma coeff_mul_both_subset {x y : R⟦Γ⟧} {g : Γ} {s₁ s₂ : Set Γ}
    (hs₁ : s₁.IsPWO) (hs₂ : s₂.IsPWO) (hx : x.support ⊆ s₁) (hy : y.support ⊆ s₂) :
    (x * y).coeff g = ∑ ij ∈ Finset.antidiagonal hs₁ hs₂ g, x.coeff ij.1 * y.coeff ij.2 := by
  rw [coeff_mul_left' hs₁ hx]
  refine Finset.sum_subset
    (fun ij hij ↦ by
      obtain ⟨h1, h2, h3⟩ := Finset.mem_antidiagonal.mp hij
      exact Finset.mem_antidiagonal.mpr ⟨h1, hy h2, h3⟩)
    (fun ij hij hnot ↦ by
      have hy0 : y.coeff ij.2 = 0 := by
        by_contra hne
        obtain ⟨h1, _, h3⟩ := Finset.mem_antidiagonal.mp hij
        exact hnot (Finset.mem_antidiagonal.mpr ⟨h1, hne, h3⟩)
      rw [hy0, mul_zero])

private lemma quadraticHahn_map_mul (a b : R)
    (z₁ z₂ : QuadraticAlgebra R⟦Γ⟧ (C a) (C b)) :
    (⟨fun g ↦ ⟨(z₁ * z₂).re.coeff g, (z₁ * z₂).im.coeff g⟩,
      isPWO_quadraticHahn_support a b (z₁ * z₂)⟩ : HahnSeries Γ (QuadraticAlgebra R a b)) =
    ⟨fun g ↦ ⟨z₁.re.coeff g, z₁.im.coeff g⟩, isPWO_quadraticHahn_support a b z₁⟩ *
      ⟨fun g ↦ ⟨z₂.re.coeff g, z₂.im.coeff g⟩, isPWO_quadraticHahn_support a b z₂⟩ := by
  let w₁ : HahnSeries Γ (QuadraticAlgebra R a b) :=
    ⟨fun g ↦ ⟨z₁.re.coeff g, z₁.im.coeff g⟩, isPWO_quadraticHahn_support a b z₁⟩
  let w₂ : HahnSeries Γ (QuadraticAlgebra R a b) :=
    ⟨fun g ↦ ⟨z₂.re.coeff g, z₂.im.coeff g⟩, isPWO_quadraticHahn_support a b z₂⟩
  have hre₁ : z₁.re.support ⊆ w₁.support := fun _ hh hc ↦ hh congr(($hc).re)
  have him₁ : z₁.im.support ⊆ w₁.support := fun _ hh hc ↦ hh congr(($hc).im)
  have hre₂ : z₂.re.support ⊆ w₂.support := fun _ hh hc ↦ hh congr(($hc).re)
  have him₂ : z₂.im.support ⊆ w₂.support := fun _ hh hc ↦ hh congr(($hc).im)
  ext g
  · change (z₁.re * z₂.re + C a * z₁.im * z₂.im).coeff g =
      (QuadraticAlgebra.reₗ a b)
        (∑ ij ∈ Finset.antidiagonal w₁.isPWO_support w₂.isPWO_support g,
          w₁.coeff ij.1 * w₂.coeff ij.2)
    rw [C_mul_eq_smul, smul_mul_assoc, coeff_add, coeff_smul, smul_eq_mul,
      coeff_mul_both_subset w₁.isPWO_support w₂.isPWO_support hre₁ hre₂,
      coeff_mul_both_subset w₁.isPWO_support w₂.isPWO_support him₁ him₂,
      Finset.mul_sum, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [w₁, w₂, mul_assoc]
  · change (z₁.re * z₂.im + z₁.im * z₂.re + C b * z₁.im * z₂.im).coeff g =
      (QuadraticAlgebra.imₗ a b)
        (∑ ij ∈ Finset.antidiagonal w₁.isPWO_support w₂.isPWO_support g,
          w₁.coeff ij.1 * w₂.coeff ij.2)
    rw [C_mul_eq_smul, smul_mul_assoc, coeff_add, coeff_add, coeff_smul, smul_eq_mul,
      coeff_mul_both_subset w₁.isPWO_support w₂.isPWO_support hre₁ him₂,
      coeff_mul_both_subset w₁.isPWO_support w₂.isPWO_support him₁ hre₂,
      coeff_mul_both_subset w₁.isPWO_support w₂.isPWO_support him₁ him₂,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    simp [w₁, w₂, mul_assoc]

variable (Γ) in
/-- Canonical `R⟦Γ⟧`-algebra isomorphism identifying the quadratic extension
`QuadraticAlgebra R⟦Γ⟧ (C a) (C b)` with Hahn series `(QuadraticAlgebra R a b)⟦Γ⟧` over the
quadratic coefficient algebra. -/
noncomputable def quadraticAlgebraAlgEquiv (a b : R) :
    QuadraticAlgebra R⟦Γ⟧ (C a) (C b) ≃ₐ[R⟦Γ⟧] HahnSeries Γ (QuadraticAlgebra R a b) :=
  AlgEquiv.ofCommutes
    { toFun := fun z ↦
        ⟨fun g ↦ ⟨z.re.coeff g, z.im.coeff g⟩, by exact isPWO_quadraticHahn_support a b z⟩
      invFun := fun w ↦ ⟨w.map (QuadraticAlgebra.reₗ a b).toAddMonoidHom.toZeroHom,
        w.map (QuadraticAlgebra.imₗ a b).toAddMonoidHom.toZeroHom⟩
      left_inv := fun z ↦ by ext <;> rfl
      right_inv := fun w ↦ by ext <;> rfl
      map_mul' := fun z₁ z₂ ↦ by exact quadraticHahn_map_mul a b z₁ z₂
      map_add' := fun z₁ z₂ ↦ by ext <;> rfl }
    (fun x ↦ by ext <;> simp)

/-- Explicit coefficientwise characterization of `quadraticAlgebraAlgEquiv`. -/
theorem quadraticAlgebraAlgEquiv_def (a b : R) (z : QuadraticAlgebra R⟦Γ⟧ (C a) (C b)) (g : Γ) :
    (quadraticAlgebraAlgEquiv Γ a b z).coeff g = ⟨z.re.coeff g, z.im.coeff g⟩ :=
  rfl

/-- Real part of the `g`-th coefficient of `quadraticAlgebraAlgEquiv Γ a b z`. -/
@[simp, grind =]
theorem coeff_quadraticAlgebraAlgEquiv_re (a b : R)
    (z : QuadraticAlgebra R⟦Γ⟧ (C a) (C b)) (g : Γ) :
    ((quadraticAlgebraAlgEquiv Γ a b z).coeff g).re = z.re.coeff g :=
  rfl

/-- Imaginary part of the `g`-th coefficient of `quadraticAlgebraAlgEquiv Γ a b z`. -/
@[simp, grind =]
theorem coeff_quadraticAlgebraAlgEquiv_im (a b : R)
    (z : QuadraticAlgebra R⟦Γ⟧ (C a) (C b)) (g : Γ) :
    ((quadraticAlgebraAlgEquiv Γ a b z).coeff g).im = z.im.coeff g :=
  rfl

/-- `g`-th coefficient of the real part of `(quadraticAlgebraAlgEquiv Γ a b).symm w`. -/
@[simp, grind =]
theorem re_quadraticAlgebraAlgEquiv_symm_coeff (a b : R)
    (w : HahnSeries Γ (QuadraticAlgebra R a b)) (g : Γ) :
    ((quadraticAlgebraAlgEquiv Γ a b).symm w).re.coeff g = (w.coeff g).re :=
  rfl

/-- `g`-th coefficient of the imaginary part of `(quadraticAlgebraAlgEquiv Γ a b).symm w`. -/
@[simp, grind =]
theorem im_quadraticAlgebraAlgEquiv_symm_coeff (a b : R)
    (w : HahnSeries Γ (QuadraticAlgebra R a b)) (g : Γ) :
    ((quadraticAlgebraAlgEquiv Γ a b).symm w).im.coeff g = (w.coeff g).im :=
  rfl

/-- `quadraticAlgebraAlgEquiv` sends the canonical generator `ω` to the constant series `C ω`. -/
@[simp, grind =]
theorem quadraticAlgebraAlgEquiv_omega (a b : R) :
    quadraticAlgebraAlgEquiv Γ a b QuadraticAlgebra.omega = C QuadraticAlgebra.omega := by
  ext g <;> by_cases hg : g = 0 <;> simp [hg]

variable (Γ R) in
/-- Specialization of `quadraticAlgebraAlgEquiv` to `a = -1, b = 0`, identifying
`QuadraticAlgebra R⟦Γ⟧ (-1) 0` (`R⟦Γ⟧[i]`) with `(QuadraticAlgebra R (-1) 0)⟦Γ⟧` (`R[i]⟦Γ⟧`). -/
noncomputable def quadraticAlgebraNegOneZeroAlgEquiv :
    QuadraticAlgebra R⟦Γ⟧ (-1) 0 ≃ₐ[R⟦Γ⟧] HahnSeries Γ (QuadraticAlgebra R (-1) 0) :=
  (AlgEquiv.ofCommutes (e :=
    { toFun := fun z : QuadraticAlgebra R⟦Γ⟧ (-1) 0 ↦
        (⟨z.re, z.im⟩ : QuadraticAlgebra R⟦Γ⟧ (C (-1)) (C 0))
      invFun := fun z : QuadraticAlgebra R⟦Γ⟧ (C (-1)) (C 0) ↦
        (⟨z.re, z.im⟩ : QuadraticAlgebra R⟦Γ⟧ (-1) 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ by ext <;> simp
      map_add' := fun _ _ ↦ rfl }) fun _ ↦ rfl).trans (quadraticAlgebraAlgEquiv Γ (-1) 0)

/-- Explicit coefficientwise characterization of `quadraticAlgebraNegOneZeroAlgEquiv`. -/
theorem quadraticAlgebraNegOneZeroAlgEquiv_def (z : QuadraticAlgebra R⟦Γ⟧ (-1) 0) (g : Γ) :
    (quadraticAlgebraNegOneZeroAlgEquiv Γ R z).coeff g = ⟨z.re.coeff g, z.im.coeff g⟩ :=
  rfl

/-- Real part of the `g`-th coefficient of `quadraticAlgebraNegOneZeroAlgEquiv Γ R z`. -/
@[simp, grind =]
theorem coeff_quadraticAlgebraNegOneZeroAlgEquiv_re (z : QuadraticAlgebra R⟦Γ⟧ (-1) 0) (g : Γ) :
    ((quadraticAlgebraNegOneZeroAlgEquiv Γ R z).coeff g).re = z.re.coeff g :=
  rfl

/-- Imaginary part of the `g`-th coefficient of `quadraticAlgebraNegOneZeroAlgEquiv Γ R z`. -/
@[simp, grind =]
theorem coeff_quadraticAlgebraNegOneZeroAlgEquiv_im (z : QuadraticAlgebra R⟦Γ⟧ (-1) 0) (g : Γ) :
    ((quadraticAlgebraNegOneZeroAlgEquiv Γ R z).coeff g).im = z.im.coeff g :=
  rfl

/-- `g`-th coefficient of the real part of `(quadraticAlgebraNegOneZeroAlgEquiv Γ R).symm w`. -/
@[simp, grind =]
theorem re_quadraticAlgebraNegOneZeroAlgEquiv_symm_coeff
    (w : HahnSeries Γ (QuadraticAlgebra R (-1) 0)) (g : Γ) :
    ((quadraticAlgebraNegOneZeroAlgEquiv Γ R).symm w).re.coeff g = (w.coeff g).re :=
  rfl

/-- `g`-th coefficient of the imaginary part of `(quadraticAlgebraNegOneZeroAlgEquiv Γ R).symm w`.
-/
@[simp, grind =]
theorem im_quadraticAlgebraNegOneZeroAlgEquiv_symm_coeff
    (w : HahnSeries Γ (QuadraticAlgebra R (-1) 0)) (g : Γ) :
    ((quadraticAlgebraNegOneZeroAlgEquiv Γ R).symm w).im.coeff g = (w.coeff g).im :=
  rfl

/-- Whenever `R⟦Γ⟧` satisfies `StrongRankCondition` (for instance when `R` is a field and `Γ` is an
ordered abelian group), `(QuadraticAlgebra R a b)⟦Γ⟧` is a free rank-`2` quadratic extension of
`R⟦Γ⟧`. -/
instance instIsQuadraticExtensionQuadraticAlgebra [StrongRankCondition R⟦Γ⟧] (a b : R) :
    Algebra.IsQuadraticExtension R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R a b)) :=
  let e := quadraticAlgebraAlgEquiv Γ a b
  have : Module.Free R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R a b)) :=
    Module.Free.of_equiv e.toLinearEquiv
  have : Module.Finite R⟦Γ⟧ (HahnSeries Γ (QuadraticAlgebra R a b)) :=
    Module.Finite.equiv e.toLinearEquiv
  { finrank_eq_two' := by
      rw [← e.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two] }

end QuadraticExtension

/-! ### Integral-root bound and descent of `IsRootableBy`, `IsDivisibleBy`, and closures -/

section IntegralRootAndDescent

variable {Γ K : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field K]

/-- If `y ^ n = x` in `K⟦Γ⟧`, then `n • y.order = x.order` and
`y.leadingCoeff ^ n = x.leadingCoeff`. -/
theorem nsmul_order_and_leadingCoeff_pow_of_pow_eq {x y : K⟦Γ⟧} {n : ℕ} (hyn : y ^ n = x) :
    n • y.order = x.order ∧ y.leadingCoeff ^ n = x.leadingCoeff := by
  rw [← hyn, order_pow, HahnSeries.leadingCoeff_pow]
  exact ⟨rfl, rfl⟩

/-- Necessity direction of the `n`-th power criterion in `K⟦Γ⟧`: if `y ^ n = x`, then `x.order` is
an `n`-multiple in `Γ` and `x.leadingCoeff` is an `n`-th power in `K`. -/
theorem exists_nsmul_eq_and_pow_eq_of_pow_eq {x y : K⟦Γ⟧} {n : ℕ} (hyn : y ^ n = x) :
    (∃ h : Γ, n • h = x.order) ∧ (∃ c : K, c ^ n = x.leadingCoeff) :=
  ⟨⟨y.order, (nsmul_order_and_leadingCoeff_pow_of_pow_eq hyn).1⟩,
   ⟨y.leadingCoeff, (nsmul_order_and_leadingCoeff_pow_of_pow_eq hyn).2⟩⟩

/-- A constant monomial `single 0 r : K⟦Γ⟧` is a square in `K⟦Γ⟧` if and only if `r` is a square
in `K`. -/
@[simp, grind =]
theorem isSquare_single_zero_iff {r : K} :
    IsSquare (single (0 : Γ) r) ↔ IsSquare r := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨s, hs⟩ ↦ ⟨single 0 s, by rw [single_mul_single, zero_add, hs]⟩⟩
  have hu2 : u ^ 2 = single (0 : Γ) r := by simpa [sq] using hu.symm
  have hlc := (nsmul_order_and_leadingCoeff_pow_of_pow_eq hu2).2
  rw [leadingCoeff_of_single, sq] at hlc
  exact ⟨u.leadingCoeff, hlc.symm⟩

/-- A constant series `C r : K⟦Γ⟧` is a square in `K⟦Γ⟧` if and only if `r` is a square in `K`. -/
@[grind =]
theorem isSquare_C_iff {r : K} :
    IsSquare (C r : K⟦Γ⟧) ↔ IsSquare r :=
  isSquare_single_zero_iff

/-- `-1` is not a square in `K⟦Γ⟧` if and only if `-1` is not a square in `K`. -/
theorem not_isSquare_neg_one_hahnSeries_iff :
    ¬ IsSquare (-1 : K⟦Γ⟧) ↔ ¬ IsSquare (-1 : K) := by
  have h : (-1 : K⟦Γ⟧) = C (-1 : K) := by rw [map_neg, map_one]
  rw [h, isSquare_C_iff]

/-- Integral-root bound for constant-coefficient monic polynomials: if `p : K[X]` is monic and
`x : K⟦Γ⟧` is a root of `p.map C`, then `x ∈ nonnegSubring Γ K` and `x.coeff 0` is a root of `p` in
`K`. -/
theorem mem_nonnegSubring_and_isRoot_coeff_zero_of_monic_isRoot {p : K[X]} (hp : p.Monic)
    {x : K⟦Γ⟧} (hroot : (p.map (C : K →+* K⟦Γ⟧)).IsRoot x) :
    x ∈ nonnegSubring Γ K ∧ p.IsRoot (x.coeff 0) := by
  have hx_nonneg : x ∈ nonnegSubring Γ K := by
    by_contra hx_neg
    rw [mem_nonnegSubring_iff] at hx_neg
    have hx_lt : x.orderTop < 0 := lt_of_not_ge hx_neg
    have hx_ne : x ≠ 0 := by
      rintro rfl
      rw [orderTop_zero] at hx_lt
      exact not_top_lt hx_lt
    have hord_neg : x.order < 0 := by
      rwa [← order_eq_orderTop_of_ne_zero hx_ne, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hx_lt
    let d := p.natDegree
    let rest : K⟦Γ⟧ := ∑ j ∈ Finset.range d, C (p.coeff j) * x ^ j
    have heval : x ^ d + rest = 0 := by
      have h0 : eval₂ (C : K →+* K⟦Γ⟧) x p = 0 := by rwa [← eval_map]
      rw [eval₂_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, map_one, one_mul,
        add_comm] at h0
      exact h0
    have hxd : (x ^ d).orderTop = ((d • x.order : Γ) : WithTop Γ) := by
      rw [HahnSeries.orderTop_pow, ← order_eq_orderTop_of_ne_zero hx_ne, WithTop.coe_nsmul]
    have hrest_gt : (x ^ d).orderTop < rest.orderTop := by
      rw [hxd]
      by_cases hr0 : rest = 0
      · rw [hr0, orderTop_zero]
        exact WithTop.coe_lt_top _
      · obtain ⟨γ, hγ⟩ := WithTop.ne_top_iff_exists.mp (orderTop_ne_top.mpr hr0)
        rw [← hγ, WithTop.coe_lt_coe]
        by_contra! hle
        apply coeff_orderTop_ne hγ.symm
        change (coeff.addMonoidHom γ) rest = 0
        rw [map_sum]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        change (C (p.coeff j) * x ^ j).coeff γ = 0
        refine coeff_eq_zero_of_lt_orderTop ?_
        by_cases hcj : p.coeff j = 0
        · simp [hcj]
        · rw [orderTop_mul, C_apply, orderTop_single hcj, WithTop.coe_zero, zero_add,
            HahnSeries.orderTop_pow, ← order_eq_orderTop_of_ne_zero hx_ne,
            ← WithTop.coe_nsmul, WithTop.coe_lt_coe]
          refine lt_of_le_of_lt hle ?_
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hj
          have hkn : (k + 1) • x.order < 0 := by
            simpa using nsmul_right_strictMono (Nat.succ_ne_zero k) hord_neg
          rw [hk, add_assoc]
          simpa [add_nsmul] using add_lt_add_right hkn (j • x.order)
    have hord_sum := orderTop_add_eq_left hrest_gt
    rw [heval, orderTop_zero, hxd] at hord_sum
    exact WithTop.coe_ne_top hord_sum.symm
  refine ⟨hx_nonneg, ?_⟩
  rw [IsRoot.def]
  let x₀ : nonnegSubring Γ K := ⟨x, hx_nonneg⟩
  have hsub : eval x₀ (p.map (nonnegC Γ K)) = 0 := by
    apply Subtype.ext
    change ((nonnegSubring Γ K).subtype (eval x₀ (p.map (nonnegC Γ K)))) = 0
    rw [← eval₂_hom, eval₂_map]
    have hcomp : ((nonnegSubring Γ K).subtype).comp (nonnegC Γ K) = (C : K →+* K⟦Γ⟧) := by
      ext r; rfl
    rw [hcomp, ← eval_map]
    exact hroot
  have h0 := congrArg (constantCoeffRingHom Γ K) hsub
  rw [map_zero, ← eval₂_hom, eval₂_map, constantCoeffRingHom_comp_nonnegC, eval₂_id] at h0
  exact h0

/-- If every nonzero element of `K⟦Γ⟧` is an `n`-th power for every `n ≠ 0`, then `K` is rootable
by `ℕ` and `Γ` is divisible by `ℕ`. -/
theorem isRootableBy_and_isDivisibleBy_of_forall_exists_pow_eq
    (H : ∀ {n : ℕ}, n ≠ 0 → ∀ x : K⟦Γ⟧, x ≠ 0 → ∃ y : K⟦Γ⟧, y ^ n = x) :
    IsRootableBy K ℕ ∧ IsDivisibleBy Γ ℕ := by
  refine ⟨⟨fun a {n} hn ↦ ?_⟩, ⟨fun g {n} hn ↦ ?_⟩⟩
  · by_cases ha : a = 0
    · exact ⟨0, by simp [ha, zero_pow hn]⟩
    · obtain ⟨y, hy⟩ := H hn (C a) (C_ne_zero ha)
      refine ⟨y.leadingCoeff, ?_⟩
      simpa using (nsmul_order_and_leadingCoeff_pow_of_pow_eq hy).2
  · obtain ⟨y, hy⟩ := H hn (single g 1) (single_ne_zero one_ne_zero)
    refine ⟨y.order, ?_⟩
    simpa using (nsmul_order_and_leadingCoeff_pow_of_pow_eq hy).1

/-- If `K⟦Γ⟧` is algebraically closed, then the coefficient field `K` is algebraically closed. -/
theorem isAlgClosed_of_isAlgClosed_hahnSeries [IsAlgClosed K⟦Γ⟧] : IsAlgClosed K := by
  refine IsAlgClosed.of_exists_root K fun p hpmon hp_irr ↦ ?_
  have hdeg : 0 < (p.map (C : K →+* K⟦Γ⟧)).degree := by
    rw [degree_map_eq_of_injective C_injective]
    exact hp_irr.degree_pos
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map (C : K →+* K⟦Γ⟧)) hdeg.ne'
  exact ⟨x.coeff 0, (mem_nonnegSubring_and_isRoot_coeff_zero_of_monic_isRoot hpmon hx).2⟩

/-- If `K⟦Γ⟧` is algebraically closed, then the value group `Γ` is divisible by `ℕ`. -/
theorem isDivisibleBy_of_isAlgClosed_hahnSeries [IsAlgClosed K⟦Γ⟧] :
    IsDivisibleBy Γ ℕ := by
  refine ⟨fun g {n} hn ↦ ?_⟩
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (single g (1 : K)) (Nat.pos_of_ne_zero hn)
  refine ⟨y.order, ?_⟩
  simpa using (nsmul_order_and_leadingCoeff_pow_of_pow_eq hy).1

end IntegralRootAndDescent

section RealClosedDescent

variable {Γ R : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [Field R]

/-- If `R⟦Γ⟧` is real closed, then the coefficient field `R` is real closed. -/
theorem isRealClosed_of_isRealClosed_hahnSeries [IsRealClosed R⟦Γ⟧] :
    IsRealClosed R := by
  have hsum : ∀ {s : R}, IsSumSq s → IsSumSq (C s : R⟦Γ⟧) := by
    intro s hs
    induction hs with
    | zero => simp
    | @sq_add a s' _ ih =>
      rw [map_add, map_mul]
      exact IsSumSq.add (IsSumSq.mul_self (C a)) ih
  have : IsSemireal R := IsSemireal.of_not_isSumSq_neg_one fun hs ↦
    IsSemireal.not_isSumSq_neg_one R⟦Γ⟧ (by simpa using hsum hs)
  refine
    { isSquare_or_isSquare_neg := fun a ↦ ?_
      exists_isRoot_of_odd_natDegree := fun {f} hf ↦ ?_ }
  · rcases IsRealClosed.isSquare_or_isSquare_neg (C a : R⟦Γ⟧) with h | h
    · exact Or.inl (isSquare_C_iff.mp h)
    · rw [← map_neg] at h
      exact Or.inr (isSquare_C_iff.mp h)
  · have hf0 : f ≠ 0 := by rintro rfl; simp at hf
    let p : R[X] := Polynomial.C f.leadingCoeff⁻¹ * f
    have hpmon : p.Monic := monic_C_mul_of_mul_leadingCoeff_eq_one
      (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    have hpdeg : (p.map (C : R →+* R⟦Γ⟧)).natDegree = f.natDegree := by
      rw [hpmon.natDegree_map,
        natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0))]
    obtain ⟨x, hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hpdeg ▸ hf)
    have hpx := (mem_nonnegSubring_and_isRoot_coeff_zero_of_monic_isRoot hpmon hx).2
    rw [IsRoot.def, eval_mul, eval_C,
      mul_eq_zero_iff_left (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf0))] at hpx
    exact ⟨x.coeff 0, hpx⟩

/-- If `R⟦Γ⟧` is real closed, then the value group `Γ` is divisible by `ℕ`. -/
theorem isDivisibleBy_of_isRealClosed_hahnSeries [IsRealClosed R⟦Γ⟧] :
    IsDivisibleBy Γ ℕ := by
  have hdiv2 : ∀ h : Γ, ∃ w : Γ, 2 • w = h := fun h ↦ by
    rcases IsRealClosed.isSquare_or_isSquare_neg (single h (1 : R)) with ⟨u, hu⟩ | ⟨u, hu⟩
    · have hu2 : u ^ 2 = single h (1 : R) := by simpa [sq] using hu.symm
      exact ⟨u.order, by simpa using (nsmul_order_and_leadingCoeff_pow_of_pow_eq hu2).1⟩
    · have hneg : -(single h (1 : R)) = single h (-1 : R) := by
        ext q; by_cases hq : q = h <;> simp [hq]
      rw [hneg] at hu
      have hu2 : u ^ 2 = single h (-1 : R) := by simpa [sq] using hu.symm
      have hne : (-1 : R) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      exact ⟨u.order, by simpa [hne] using (nsmul_order_and_leadingCoeff_pow_of_pow_eq hu2).1⟩
  refine ⟨fun g {n} hn ↦ ?_⟩
  induction n using Nat.strong_induction_on generalizing g with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
    · have hm0 : m ≠ 0 := by omega
      obtain ⟨u, hu⟩ := hdiv2 g
      obtain ⟨v, hv⟩ := ih m (by omega) u hm0
      exact ⟨v, by rw [add_nsmul, hv, ← two_nsmul, hu]⟩
    · obtain ⟨u, hu⟩ := IsRealClosed.exists_eq_pow_of_odd (single g (1 : R)) hodd
      refine ⟨u.order, ?_⟩
      simpa using (nsmul_order_and_leadingCoeff_pow_of_pow_eq hu.symm).1

end RealClosedDescent

/-! ### Non-vacuity and separating witnesses -/

section Witnesses

/-- Over `Γ = ℤ` and `R = ℝ`, the uniformizer `t = single 1 1` is not a square in `ℝ⟦ℤ⟧`. -/
theorem not_isSquare_single_one_int_real :
    ¬ IsSquare (single (1 : ℤ) (1 : ℝ)) := by
  rintro ⟨u, hu⟩
  have hu2 : u ^ 2 = single (1 : ℤ) (1 : ℝ) := by simpa [sq] using hu.symm
  have hord := (nsmul_order_and_leadingCoeff_pow_of_pow_eq hu2).1
  rw [order_single one_ne_zero, nsmul_eq_mul] at hord
  omega

/-- Separating witness: although `ℝ` is real closed, `ℝ⟦ℤ⟧` is not real closed because `ℤ` is not
divisible by `2`. -/
theorem not_isRealClosed_hahnSeries_int_real :
    ¬ IsRealClosed ℝ⟦ℤ⟧ := by
  intro hrc
  have : IsRealClosed ℝ⟦ℤ⟧ := hrc
  have hdiv := isDivisibleBy_of_isRealClosed_hahnSeries (Γ := ℤ) (R := ℝ)
  obtain ⟨m, hm⟩ := hdiv.exists_div (1 : ℤ) (two_ne_zero : (2 : ℕ) ≠ 0)
  rw [nsmul_eq_mul] at hm
  omega

/-- Separating witness: although `ℂ` is algebraically closed, `ℂ⟦ℤ⟧` is not algebraically closed
because `ℤ` is not divisible by `2`. -/
theorem not_isAlgClosed_hahnSeries_int_complex :
    ¬ IsAlgClosed ℂ⟦ℤ⟧ := by
  intro hac
  have : IsAlgClosed ℂ⟦ℤ⟧ := hac
  have hdiv := isDivisibleBy_of_isAlgClosed_hahnSeries (Γ := ℤ) (K := ℂ)
  obtain ⟨m, hm⟩ := hdiv.exists_div (1 : ℤ) (two_ne_zero : (2 : ℕ) ≠ 0)
  rw [nsmul_eq_mul] at hm
  omega

/-- Separating witness: although the value group `ℚ` is divisible by `ℕ`, `ℚ⟦ℚ⟧` is not real closed
because `ℚ` is not real closed (`2` is not a square in `ℚ`). -/
theorem not_isRealClosed_hahnSeries_rat_rat :
    ¬ IsRealClosed ℚ⟦ℚ⟧ := by
  intro hrc
  have : IsRealClosed ℚ := @isRealClosed_of_isRealClosed_hahnSeries ℚ ℚ _ _ _ _ hrc
  have hsq : IsSquare (2 : ℚ) := IsSquare.of_nonneg (by norm_num : (0 : ℚ) ≤ 2)
  obtain ⟨k, hk⟩ := (Rat.isSquare_natCast_iff (n := 2)).mp (by simpa using hsq)
  rcases le_or_gt k 1 with hk1 | hk2
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl <;> omega
  · nlinarith

end Witnesses

end HahnSeries

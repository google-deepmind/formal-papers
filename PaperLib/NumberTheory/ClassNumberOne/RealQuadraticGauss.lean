module

public import TauCeti.NumberTheory.NumberField.Quadratic.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.Radicand

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-!
# Gauss's Real Quadratic Class Number One Conjecture

This module formalizes Gauss's 1801 open conjecture that infinitely many real quadratic number
fields have class number `1`, together with the canonical squarefree radicand classification of
real quadratic fields and unconditional positive and negative witnesses:

1. **Real quadratic radicand classification**: any positive integer `d ≥ 2` that is `Squarefree`
   satisfies `¬ IsSquare (d : ℤ)` (`NumberField.not_isSquare_intCast_of_two_le_of_squarefree`),
   and every real quadratic number field `K` (`[K : ℚ] = 2` with `0 < NumberField.discr K`, or
   equivalently `[IsTotallyReal K]`) is `ℚ`-isomorphic to `QuadraticAlgebra ℚ (d : ℚ) 0` for a
   unique squarefree natural number `d ≥ 2`
   (`NumberField.existsUnique_pos_squarefree_algEquiv_of_zero_lt_discr`,
   `NumberField.existsUnique_pos_squarefree_algEquiv_of_isTotallyReal`).
2. **Real quadratic class-number-one radicands and Gauss's conjecture**: defines the predicate
   `NumberField.IsRealQuadraticClassNumberOneRadicand` on `d : ℕ` (`2 ≤ d ∧ Squarefree d` and
   `NumberField.classNumber (QuadraticAlgebra ℚ (d : ℚ) 0) = 1`) and Gauss's 1801 conjecture
   `NumberField.GaussRealQuadraticClassNumberOneConjecture` as infinitude of this set, along with
   cofinality characterizations in terms of both the radicand `d` and the field discriminant
   `NumberField.discr (QuadraticAlgebra ℚ (d : ℚ) 0)`.
3. **Unconditional concrete witnesses and non-tautology checks**: certifies class number `1` at
   `d = 2` (`discr = 8`) and `d = 5` (`discr = 5`) via Minkowski bounds, while refuting the
   predicate at `d = 1` (split algebra), `d = 4` (non-squarefree), and the genuine squarefree real
   quadratic field `d = 10` (`h(ℚ(√10)) > 1` via the non-principal ideal `(2, √10)`).

## Main declarations

* `NumberField.not_isSquare_intCast_of_two_le_of_squarefree`: every squarefree natural number
  `d ≥ 2` is nonsquare over `ℤ`.
* `NumberField.existsUnique_pos_squarefree_algEquiv_of_isTotallyReal`,
  `NumberField.existsUnique_pos_squarefree_algEquiv_of_zero_lt_discr`: unique classification of
  real quadratic number fields by squarefree `d ≥ 2`.
* `NumberField.IsRealQuadraticClassNumberOneRadicand`,
  `NumberField.isRealQuadraticClassNumberOneRadicand_def`,
  `NumberField.isRealQuadraticClassNumberOneRadicand_iff`: class-number-one radicand predicate.
* `NumberField.GaussRealQuadraticClassNumberOneConjecture`,
  `NumberField.gaussRealQuadraticClassNumberOneConjecture_def`,
  `NumberField.gaussRealQuadraticClassNumberOneConjecture_iff_forall_le`,
  `NumberField.gaussRealQuadraticClassNumberOneConjecture_iff_forall_discr_le`: Gauss's 1801
  real quadratic class number one conjecture and cofinality equivalences.
* `NumberField.isRealQuadraticClassNumberOneRadicand_two`,
  `NumberField.isRealQuadraticClassNumberOneRadicand_five`,
  `NumberField.not_isRealQuadraticClassNumberOneRadicand_one`,
  `NumberField.not_isRealQuadraticClassNumberOneRadicand_four`,
  `NumberField.not_isRealQuadraticClassNumberOneRadicand_ten`: positive and negative witnesses.

## References

* C. F. Gauss, *Disquisitiones Arithmeticae*, Section V, Art. 304 (1801).
* Jan Buzek, Junaid Hasan, Jason Liu, Michael Naehrig, Anthony Vigil, *Finding twin smooth
  integers by solving Pell equations*, arXiv:2211.04315 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Polynomial

namespace NumberField

/-- Any squarefree natural number `d ≥ 2` is not the square of an integer. -/
theorem not_isSquare_intCast_of_two_le_of_squarefree {d : ℕ} (hd : 2 ≤ d)
    (hsf : Squarefree d) : ¬ IsSquare (d : ℤ) := by
  rintro ⟨r, hr⟩
  have hnat : d = r.natAbs * r.natAbs := by
    calc
      d = (d : ℤ).natAbs := (Int.natAbs_natCast d).symm
      _ = (r * r).natAbs := by rw [hr]
      _ = r.natAbs * r.natAbs := Int.natAbs_mul r r
  have hu : IsUnit r.natAbs := hsf r.natAbs (hnat ▸ dvd_rfl)
  have hr1 : r.natAbs = 1 := Nat.isUnit_iff.mp hu
  rw [hr1, mul_one] at hnat
  omega

private theorem radicand_two_le_of_isTotallyReal {d : ℤ} (hsf : Squarefree d)
    {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]
    (e : K ≃ₐ[ℚ] QuadraticAlgebra ℚ (d : ℚ) 0) : 2 ≤ d := by
  by_contra! hd1
  have hd_lt0 : d < 0 := by
    have h0 : d ≠ 0 := hsf.ne_zero
    have h1 : d ≠ 1 := by
      intro h1
      subst h1
      let a : QuadraticAlgebra ℚ (1 : ℚ) 0 := ⟨1, 1⟩
      let b : QuadraticAlgebra ℚ (1 : ℚ) 0 := ⟨1, -1⟩
      have hab : a * b = 0 := by
        ext <;> simp [a, b]
      have ha0 : a ≠ 0 := by
        intro h
        have := congrArg QuadraticAlgebra.re h
        norm_num [a] at this
      have hb0 : b ≠ 0 := by
        intro h
        have := congrArg QuadraticAlgebra.re h
        norm_num [b] at this
      have hmul : e.symm a * e.symm b = 0 := by
        rw [← map_mul, hab, map_zero]
      rcases mul_eq_zero.mp hmul with h | h
      · exact ha0 (e.symm.injective (h.trans (map_zero e.symm).symm))
      · exact hb0 (e.symm.injective (h.trans (map_zero e.symm).symm))
    omega
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hw : w.IsReal := IsTotallyReal.isReal w
  let φ : K →+* ℝ := InfinitePlace.embedding_of_isReal hw
  have hsq : (φ (e.symm QuadraticAlgebra.omega)) ^ 2 = (d : ℝ) := by
    have hω : (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (d : ℚ) 0) ^ 2 = ((d : ℤ) :
        QuadraticAlgebra ℚ (d : ℚ) 0) := by
      ext <;> simp [sq]
    have hmap : (e.symm QuadraticAlgebra.omega) ^ 2 = ((d : ℤ) : K) := by
      rw [← map_pow, hω, map_intCast]
    rw [← map_pow, hmap, map_intCast]
  have hnonneg : 0 ≤ (φ (e.symm QuadraticAlgebra.omega)) ^ 2 := sq_nonneg _
  have hneg : (d : ℝ) < 0 := Int.cast_lt_zero.mpr hd_lt0
  linarith

/-- **Unique radicand classification of totally real quadratic fields**: every totally real number
field `K` of degree `2` over `ℚ` is `ℚ`-isomorphic to `QuadraticAlgebra ℚ (d : ℚ) 0` for a
unique squarefree natural number `d ≥ 2`. -/
theorem existsUnique_pos_squarefree_algEquiv_of_isTotallyReal {K : Type*} [Field K]
    [NumberField K] [IsTotallyReal K] (hK : Module.finrank ℚ K = 2) :
    ∃! d : ℕ, 2 ≤ d ∧ Squarefree d ∧
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) := by
  obtain ⟨d₀, ⟨hd₀_sf, ⟨e₀⟩⟩, huniq⟩ := NumberField.existsUnique_squarefree_algEquiv hK
  have hd₀_ge : 2 ≤ d₀ := radicand_two_le_of_isTotallyReal hd₀_sf e₀
  refine ⟨d₀.toNat, ⟨by omega, ?_, ?_⟩, ?_⟩
  · have hcast : (d₀.toNat : ℤ) = d₀ := Int.toNat_of_nonneg (by omega)
    exact Int.squarefree_natCast.mp (hcast ▸ hd₀_sf)
  · have hcast : ((d₀.toNat : ℤ) : ℚ) = (d₀ : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hcast]
    exact ⟨e₀⟩
  · intro m ⟨hm2, hmsf, ⟨em⟩⟩
    have hm_int : Squarefree (m : ℤ) := Int.squarefree_natCast.mpr hmsf
    have hmeq : (m : ℤ) = d₀ := huniq (m : ℤ) ⟨hm_int, ⟨em⟩⟩
    omega

/-- **Unique radicand classification via discriminant positivity**: every quadratic number field `K`
(`Module.finrank ℚ K = 2`) with positive discriminant `0 < NumberField.discr K` is
`ℚ`-isomorphic to `QuadraticAlgebra ℚ (d : ℚ) 0` for a unique squarefree natural number `d ≥ 2`. -/
theorem existsUnique_pos_squarefree_algEquiv_of_zero_lt_discr {K : Type*} [Field K]
    [NumberField K] (hK : Module.finrank ℚ K = 2) (hpos : 0 < NumberField.discr K) :
    ∃! d : ℕ, 2 ≤ d ∧ Squarefree d ∧
      Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) := by
  have : IsTotallyReal K := IsTotallyReal.of_zero_lt_discr hpos (by omega)
  exact existsUnique_pos_squarefree_algEquiv_of_isTotallyReal hK

/-- A natural number `d` is a **real quadratic class-number-one radicand** if `d ≥ 2` is
squarefree and the real quadratic field `ℚ(√d)` (`QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0`) has class
number `1`. -/
def IsRealQuadraticClassNumberOneRadicand (d : ℕ) : Prop :=
  2 ≤ d ∧ Squarefree d ∧
    ∀ [Fact (¬ IsSquare (d : ℤ))],
      NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = 1

/-- Definitional unfolding of `IsRealQuadraticClassNumberOneRadicand`. -/
theorem isRealQuadraticClassNumberOneRadicand_def (d : ℕ) :
    IsRealQuadraticClassNumberOneRadicand d ↔
      2 ≤ d ∧ Squarefree d ∧
        ∀ [Fact (¬ IsSquare (d : ℤ))],
          NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = 1 :=
  Iff.rfl

/-- Characterization of `IsRealQuadraticClassNumberOneRadicand d` when a `Fact (¬ IsSquare (d : ℤ))`
instance is in context. -/
theorem isRealQuadraticClassNumberOneRadicand_iff (d : ℕ) [Fact (¬ IsSquare (d : ℤ))] :
    IsRealQuadraticClassNumberOneRadicand d ↔
      2 ≤ d ∧ Squarefree d ∧ NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = 1 := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2⟩, fun h ↦ ⟨h.1, h.2.1, @fun _ ↦ h.2.2⟩⟩

/-- **Gauss's Real Quadratic Class Number One Conjecture (1801)**: there are infinitely many
positive squarefree integers `d ≥ 2` such that the real quadratic field `ℚ(√d)` has class
number `1`. -/
def GaussRealQuadraticClassNumberOneConjecture : Prop :=
  Set.Infinite {d : ℕ | IsRealQuadraticClassNumberOneRadicand d}

/-- Definitional unfolding of `GaussRealQuadraticClassNumberOneConjecture`. -/
theorem gaussRealQuadraticClassNumberOneConjecture_def :
    GaussRealQuadraticClassNumberOneConjecture ↔
      Set.Infinite {d : ℕ | IsRealQuadraticClassNumberOneRadicand d} :=
  Iff.rfl

/-- Cofinality equivalence for Gauss's 1801 conjecture: infinitely many class-number-one radicands
`d` exist if and only if arbitrarily large `d ≥ N` exist with `h(ℚ(√d)) = 1`. -/
theorem gaussRealQuadraticClassNumberOneConjecture_iff_forall_le :
    GaussRealQuadraticClassNumberOneConjecture ↔
      ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ IsRealQuadraticClassNumberOneRadicand d := by
  rw [gaussRealQuadraticClassNumberOneConjecture_def, Set.infinite_iff_exists_gt]
  refine ⟨fun h N ↦ ?_, fun h N ↦ ?_⟩
  · obtain ⟨d, hd, hgt⟩ := h N
    exact ⟨d, hgt.le, hd⟩
  · obtain ⟨d, hge, hd⟩ := h (N + 1)
    exact ⟨d, hd, by omega⟩

/-- Field-discriminant form of Gauss's 1801 conjecture: there are infinitely many class-number-one
real quadratic radicands `d ≥ 2` if and only if arbitrarily large field discriminants
`NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ≥ N` occur with class number `1`. -/
theorem gaussRealQuadraticClassNumberOneConjecture_iff_forall_discr_le :
    GaussRealQuadraticClassNumberOneConjecture ↔
      ∀ N : ℕ, ∃ d : ℕ, 2 ≤ d ∧ Squarefree d ∧
        ∀ [Fact (¬ IsSquare (d : ℤ))],
          (N : ℤ) ≤ NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) ∧
            NumberField.classNumber (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) = 1 := by
  rw [gaussRealQuadraticClassNumberOneConjecture_iff_forall_le]
  constructor
  · intro h N
    obtain ⟨d, hNd, hd2, hdsf, hdcl⟩ := h N
    refine ⟨d, hd2, hdsf, @fun _ ↦ ?_⟩
    have hsf_int : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hdsf
    have hle : (N : ℤ) ≤ NumberField.discr (QuadraticAlgebra ℚ ((d : ℤ) : ℚ) 0) := by
      by_cases hmod : (d : ℤ) % 4 = 1
      · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf_int hmod]
        exact_mod_cast hNd
      · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf_int hmod]
        omega
    exact ⟨hle, hdcl⟩
  · intro h N
    obtain ⟨d, hd2, hdsf, hd⟩ := h (4 * N)
    have : Fact (¬ IsSquare (d : ℤ)) :=
      ⟨not_isSquare_intCast_of_two_le_of_squarefree hd2 hdsf⟩
    obtain ⟨hdiscr, hcl⟩ := hd
    have hsf_int : Squarefree (d : ℤ) := Int.squarefree_natCast.mpr hdsf
    have hNd : N ≤ d := by
      by_cases hmod : (d : ℤ) % 4 = 1
      · rw [QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsf_int hmod] at hdiscr
        omega
      · rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one hsf_int hmod] at hdiscr
        omega
    exact ⟨d, hNd, hd2, hdsf, @fun _ ↦ hcl⟩

/-- Positive witness: `d = 2` satisfies `IsRealQuadraticClassNumberOneRadicand 2`
(`h(ℚ(√2)) = 1`). -/
theorem isRealQuadraticClassNumberOneRadicand_two :
    IsRealQuadraticClassNumberOneRadicand 2 := by
  have : Fact (¬ IsSquare ((2 : ℕ) : ℤ)) :=
    ⟨not_isSquare_intCast_of_two_le_of_squarefree (by decide) Nat.prime_two.squarefree⟩
  exact (isRealQuadraticClassNumberOneRadicand_iff 2).mpr
    ⟨by decide, Nat.prime_two.squarefree,
      QuadraticAlgebra.classNumber_eq_one_of_natAbs_le_two (d := 2) (by decide)⟩

/-- Positive witness: `d = 5` satisfies `IsRealQuadraticClassNumberOneRadicand 5`
(`h(ℚ(√5)) = 1`). -/
theorem isRealQuadraticClassNumberOneRadicand_five :
    IsRealQuadraticClassNumberOneRadicand 5 := by
  have : Fact (¬ IsSquare ((5 : ℕ) : ℤ)) :=
    ⟨not_isSquare_intCast_of_two_le_of_squarefree (by decide) Nat.prime_five.squarefree⟩
  exact (isRealQuadraticClassNumberOneRadicand_iff 5).mpr
    ⟨by decide, Nat.prime_five.squarefree,
      QuadraticAlgebra.classNumber_eq_one_of_mod_four_eq_one_of_natAbs_le_nine (d := 5)
        (by decide) (by decide)⟩

/-- Negative domain guard: `d = 1` does not satisfy `IsRealQuadraticClassNumberOneRadicand 1`. -/
theorem not_isRealQuadraticClassNumberOneRadicand_one :
    ¬ IsRealQuadraticClassNumberOneRadicand 1 := by
  intro h
  have := h.1
  omega

/-- Negative domain guard: `d = 4` does not satisfy `IsRealQuadraticClassNumberOneRadicand 4`. -/
theorem not_isRealQuadraticClassNumberOneRadicand_four :
    ¬ IsRealQuadraticClassNumberOneRadicand 4 := by
  intro h
  have hu : IsUnit (2 : ℕ) := h.2.1 2 (by decide)
  exact (by decide : ¬ IsUnit (2 : ℕ)) hu

/-- Non-tautology witness: for the squarefree real quadratic radicand `d = 10`, the ideal
`(2, √10)` of `ℤ[√10]` is non-principal (since `x^2 - 10 y^2 = ±2` fails modulo `5`), so
`h(ℚ(√10)) ≠ 1` and `¬ IsRealQuadraticClassNumberOneRadicand 10`. -/
theorem not_isRealQuadraticClassNumberOneRadicand_ten :
    ¬ IsRealQuadraticClassNumberOneRadicand 10 := by
  intro h
  have hns : ¬ IsSquare (10 : ℤ) := by
    rintro ⟨r, hr⟩
    have hmod : (r : ZMod 4) * (r : ZMod 4) = (10 : ZMod 4) := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 4) hr.symm
    exact (by decide : ∀ x : ZMod 4, x * x ≠ (10 : ZMod 4)) (r : ZMod 4) hmod
  have : Fact (¬ IsSquare (10 : ℤ)) := ⟨hns⟩
  have hcl : NumberField.classNumber (QuadraticAlgebra ℚ ((10 : ℤ) : ℚ) 0) = 1 :=
    h.2.2
  have hsf : Squarefree (10 : ℤ) := Int.squarefree_natCast.mpr h.2.1
  have hd4 : (10 : ℤ) % 4 ≠ 1 := by decide
  have hpir : IsPrincipalIdealRing (QuadraticAlgebra ℤ 10 0) :=
    (QuadraticAlgebra.classNumber_eq_one_iff_isPrincipalIdealRing_of_mod_four_ne_one
      hsf hd4).mp hcl
  let R := QuadraticAlgebra ℤ 10 0
  let I : Ideal R := Ideal.span {(2 : R), QuadraticAlgebra.omega}
  obtain ⟨α, hI⟩ := (hpir.principal I).principal
  have h2_mem : (2 : R) ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hω_mem : (QuadraticAlgebra.omega : R) ∈ I :=
    Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [hI] at h2_mem hω_mem
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h2_mem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hω_mem
  let J : Ideal R :=
    { carrier := {z : R | (2 : ℤ) ∣ z.re}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy ↦ by
        change (2 : ℤ) ∣ (x + y).re
        rw [QuadraticAlgebra.re_add]
        exact dvd_add hx hy
      smul_mem' := fun c {x} hx ↦ by
        rcases hx with ⟨k, hk⟩
        refine ⟨c.re * k + 5 * c.im * x.im, ?_⟩
        change (c * x).re = _
        rw [QuadraticAlgebra.re_mul, hk]
        ring }
  have h2_re : (2 : R).re = 2 := by
    rw [← one_add_one_eq_two, QuadraticAlgebra.re_add, QuadraticAlgebra.re_one]
    norm_num
  have h2_im : (2 : R).im = 0 := by
    rw [← one_add_one_eq_two, QuadraticAlgebra.im_add, QuadraticAlgebra.im_one]
    norm_num
  have hIJ : I ≤ J := Ideal.span_le.mpr fun z hz ↦ by
    rcases hz with rfl | rfl
    · exact ⟨1, by rw [h2_re]; norm_num⟩
    · exact ⟨0, by simp⟩
  have hα_mem : α ∈ J := hIJ (hI ▸ Ideal.subset_span (Set.mem_singleton α))
  have h2re : (2 : ℤ) ∣ α.re := hα_mem
  let N : R → ℤ := fun z ↦ z.re ^ 2 - 10 * z.im ^ 2
  have hN_mul : ∀ x y : R, N (x * y) = N x * N y := fun x y ↦ by
    simp only [N, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, R]
    ring
  have hN2 : N (2 : R) = 4 := by dsimp only [N]; rw [h2_re, h2_im]; norm_num
  have hNω : N (QuadraticAlgebra.omega : R) = -10 := by
    dsimp only [N]
    rw [QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    norm_num
  have hNdvd4 : N α ∣ 4 := ⟨N u, by rw [← hN2, hu, hN_mul]⟩
  have hNdvd10 : N α ∣ -10 := ⟨N v, by rw [← hNω, hv, hN_mul]⟩
  have hNdvd2 : N α ∣ 2 := by
    have hsum := dvd_add (dvd_mul_of_dvd_right hNdvd4 (-2)) (dvd_mul_of_dvd_right hNdvd10 (-1))
    convert hsum using 1
    norm_num
  have h2N : (2 : ℤ) ∣ N α := by
    rcases h2re with ⟨k, hk⟩
    exact ⟨2 * k ^ 2 - 5 * α.im ^ 2, by dsimp only [N]; rw [hk]; ring⟩
  have hN_cases : N α = 2 ∨ N α = -2 := by
    rcases hNdvd2 with ⟨m, hm⟩
    rcases h2N with ⟨t, ht⟩
    have hmt : 2 * (t * m) = 2 := by rw [ht] at hm; linarith
    have hm1 : t * m = 1 := by omega
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hm1 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · left; omega
    · right; omega
  have hmod5 : (α.re : ZMod 5) ^ 2 = (2 : ZMod 5) ∨ (α.re : ZMod 5) ^ 2 = (-2 : ZMod 5) := by
    rcases hN_cases with h2 | hm2
    · left
      have := congrArg (Int.cast : ℤ → ZMod 5) h2
      simpa [N, show (10 : ZMod 5) = 0 by decide] using this
    · right
      have := congrArg (Int.cast : ℤ → ZMod 5) hm2
      simpa [N, show (10 : ZMod 5) = 0 by decide] using this
  rcases hmod5 with h2 | hm2
  · exact (by decide : ∀ x : ZMod 5, x ^ 2 ≠ (2 : ZMod 5)) (α.re : ZMod 5) h2
  · exact (by decide : ∀ x : ZMod 5, x ^ 2 ≠ (-2 : ZMod 5)) (α.re : ZMod 5) hm2

end NumberField

module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Order.Interval.Set.Nat
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme

/-!
# Weierstrass Semigroup Symmetry, Minimal Generators, and Monomial Curve Normalization

This module extends `TauCeti.NumberTheory.NumericalSemigroup.Basic` with numerical semigroup
symmetry, minimal generating sets (atoms) and the Apéry embedding-dimension bound, semigroup
subalgebras `k[S] ≤ k[X]`, and affine monomial curve schemes `C_S = Spec(k[S])` together with their
canonical normalization morphisms `ν_S : Spec(k[X]) ⟶ C_S`.

## Main declarations

- `AddSubmonoid.IsSymmetricNumerical`, `AddSubmonoid.isSymmetricNumerical_iff`: symmetry of a
  numerical semigroup (`c(S) = 2 δ(S)`).
- `AddSubmonoid.numericalConductor_pos`,
  `AddSubmonoid.numericalGaps_subset_Iio_numericalConductor`,
  `AddSubmonoid.mapsTo_sub_numericalConductor_sub_one`,
  `AddSubmonoid.injOn_sub_numericalConductor_sub_one`,
  `AddSubmonoid.isSymmetricNumerical_iff_ncard_eq_numericalGenus`,
  `AddSubmonoid.isSymmetricNumerical_iff_forall_mem_iff_notMem`: conductor positivity, gap
  inclusion below `c(S)`, gap reflection injection on `S ∩ [0, c(S))`, and symmetric duality
  characterizations, together with concrete `A_{2m}`, `E_6`, `E_8`, and `⟨3, 4, 5⟩` evaluations.
- `AddSubmonoid.IsMinimalGenerator`, `AddSubmonoid.minimalGenerators`,
  `AddSubmonoid.finite_minimalGenerators`, `AddSubmonoid.closure_minimalGenerators`,
  `AddSubmonoid.minimalGenerators_subset_of_closure_eq`,
  `AddSubmonoid.injOn_mod_numericalMultiplicity_minimalGenerators`,
  `AddSubmonoid.ncard_minimalGenerators_le_numericalMultiplicity`: minimal generators (atoms),
  finiteness, minimal generation under inclusion, residue injectivity modulo `m(S)`, and the Apéry
  bound `|𝒢(S)| ≤ m(S)`.
- `AddSubmonoid.semigroupSubalgebra`, `AddSubmonoid.mem_semigroupSubalgebra_iff`,
  `AddSubmonoid.monomialCurveScheme`, `AddSubmonoid.monomialCurveNormalization`,
  `AddSubmonoid.isIntegral_semigroupSubalgebra`,
  `AddSubmonoid.isIntegralHom_monomialCurveNormalization`,
  `AddSubmonoid.surjective_monomialCurveNormalization`,
  `AddSubmonoid.isIso_morphismRestrict_monomialCurveNormalization`,
  `AddSubmonoid.ringKrullDim_semigroupSubalgebra`,
  `AddSubmonoid.topologicalKrullDim_monomialCurveScheme`,
  `AddSubmonoid.monomialCurveOrigin`,
  `AddSubmonoid.not_isRegularLocalRing_stalk_cusp`,
  `AddSubmonoid.isRegularLocalRing_stalk_top`: monomial curve normalization integrality,
  surjectivity, principal-open isomorphism above the conductor, Krull dimension `1`, and
  irregularity of the semicubical cusp stalk versus regularity of the smooth line stalk.

## References

* Matheus Bernardini, Wanderson Tenório, Guilherme Tizziotti, *The corner element of generalized
  numerical semigroups*, arXiv:2201.06403 (2022) (source licensed under CC BY 4.0).
-/

public section

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial

namespace AddSubmonoid

section SymmetryAndGreuel

variable (S : AddSubmonoid ℕ)

/-- A numerical semigroup `S ≤ ℕ` is *symmetric* if `S` has finite complement in `ℕ` and its
conductor satisfies `c(S) = 2 δ(S)`. -/
def IsSymmetricNumerical : Prop :=
  S.IsNumericalSemigroup ∧ S.numericalConductor = 2 * S.numericalGenus

/-- Unfolding characterization of `AddSubmonoid.IsSymmetricNumerical`: `S` is symmetric if and only
if `S` is a numerical semigroup with `S.numericalConductor = 2 * S.numericalGenus`. -/
@[grind =]
theorem isSymmetricNumerical_iff :
    S.IsSymmetricNumerical ↔ S.IsNumericalSemigroup ∧ S.numericalConductor = 2 * S.numericalGenus :=
  Iff.rfl

/-- The full semigroup `⊤ : AddSubmonoid ℕ` is symmetric (`0 = 2 * 0`). -/
theorem isSymmetricNumerical_top : (⊤ : AddSubmonoid ℕ).IsSymmetricNumerical :=
  ⟨isNumericalSemigroup_top, by simp⟩

variable {S}

/-- When `S ≠ ⊤` is a numerical semigroup, `S.numericalConductor` is positive. -/
theorem numericalConductor_pos (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    0 < S.numericalConductor :=
  Nat.pos_of_ne_zero ((numericalConductor_eq_zero_iff hS).not.mpr hne)

/-- Every gap of a numerical semigroup `S` is strictly below `S.numericalConductor`. -/
theorem numericalGaps_subset_Iio_numericalConductor (hS : S.IsNumericalSemigroup) :
    S.numericalGaps ⊆ Set.Iio S.numericalConductor :=
  fun _ hn ↦ hS.lt_numericalConductor_of_notMem ((mem_numericalGaps _).mp hn)

/-- For a proper numerical semigroup `S ≠ ⊤`, reflection `a ↦ (c(S) - 1) - a` maps sporadic
elements `S ∩ [0, c(S))` into `S.numericalGaps`. -/
theorem mapsTo_sub_numericalConductor_sub_one (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    Set.MapsTo (fun a : ℕ ↦ S.numericalConductor - 1 - a)
      ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) S.numericalGaps := by
  have hc : S.numericalConductor ≠ 0 := (numericalConductor_pos hS hne).ne'
  rintro a ⟨haS, haLt⟩
  rw [Set.mem_Iio] at haLt
  rw [mem_numericalGaps]
  intro hmem
  have hsum : a + (S.numericalConductor - 1 - a) = S.numericalConductor - 1 := by omega
  have hc1 : S.numericalConductor - 1 ∈ S := hsum ▸ S.add_mem haS hmem
  exact numericalConductor_sub_one_notMem hc hc1

/-- Reflection `a ↦ (c(S) - 1) - a` is injective on `S ∩ [0, c(S))` whenever `S ≠ ⊤`. -/
theorem injOn_sub_numericalConductor_sub_one (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    Set.InjOn (fun a : ℕ ↦ S.numericalConductor - 1 - a)
      ((S : Set ℕ) ∩ Set.Iio S.numericalConductor) := by
  have hc : 0 < S.numericalConductor := numericalConductor_pos hS hne
  rintro a ⟨-, haLt⟩ b ⟨-, hbLt⟩ hab
  rw [Set.mem_Iio] at haLt hbLt
  dsimp only at hab
  omega

/-- A numerical semigroup `S` is symmetric if and only if `|S ∩ [0, c(S))| = δ(S)`. -/
theorem isSymmetricNumerical_iff_ncard_eq_numericalGenus (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔
      ((S : Set ℕ) ∩ Set.Iio S.numericalConductor).ncard = S.numericalGenus := by
  have hpart := S.ncard_inter_Iio_add_numericalGenus
  rw [isSymmetricNumerical_iff]
  refine ⟨fun ⟨_, hc⟩ ↦ by omega, fun hcard ↦ ⟨hS, by omega⟩⟩

/-- Gap-reflection duality characterization: a numerical semigroup `S` is symmetric if and only if
for all `n < c(S)`, `n ∈ S ↔ (c(S) - 1 - n) ∉ S`. -/
theorem isSymmetricNumerical_iff_forall_mem_iff_notMem (hS : S.IsNumericalSemigroup) :
    S.IsSymmetricNumerical ↔
      ∀ n < S.numericalConductor, (n ∈ S ↔ S.numericalConductor - 1 - n ∉ S) := by
  by_cases htop : S = ⊤
  · subst htop
    simp [isSymmetricNumerical_top]
  · rw [isSymmetricNumerical_iff_ncard_eq_numericalGenus hS]
    let f : ℕ → ℕ := fun a ↦ S.numericalConductor - 1 - a
    let A : Set ℕ := (S : Set ℕ) ∩ Set.Iio S.numericalConductor
    have hfinG : S.numericalGaps.Finite := hS.finite_numericalGaps
    have hinj : Set.InjOn f A := injOn_sub_numericalConductor_sub_one hS htop
    have hmaps : Set.MapsTo f A S.numericalGaps := mapsTo_sub_numericalConductor_sub_one hS htop
    have hsub : f '' A ⊆ S.numericalGaps := hmaps.image_subset
    have hcard_img : (f '' A).ncard = A.ncard := hinj.ncard_image
    constructor
    · intro hcard n hn
      have hEq : f '' A = S.numericalGaps :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_img, hcard, numericalGenus_def]) hfinG
      refine ⟨fun hnS ↦ (mem_numericalGaps _).mp (hmaps ⟨hnS, hn⟩), fun hnot ↦ ?_⟩
      have hmemG : f n ∈ S.numericalGaps := (mem_numericalGaps _).mpr hnot
      rw [← hEq] at hmemG
      obtain ⟨a, ⟨haS, haLt⟩, han⟩ := hmemG
      rw [Set.mem_Iio] at haLt
      have ha_eq : a = n := by dsimp [f] at han; omega
      exact ha_eq ▸ haS
    · intro hiff
      rw [← hcard_img, numericalGenus_def]
      congr 1
      apply Set.Subset.antisymm hsub
      intro g hg
      have hgLt : g < S.numericalConductor := numericalGaps_subset_Iio_numericalConductor hS hg
      have hsubLt : S.numericalConductor - 1 - g < S.numericalConductor := by omega
      have hgNot : g ∉ S := (mem_numericalGaps _).mp hg
      have hrev : S.numericalConductor - 1 - (S.numericalConductor - 1 - g) = g := by omega
      have hmemS : S.numericalConductor - 1 - g ∈ S := by
        rw [hiff _ hsubLt, hrev]
        exact hgNot
      exact ⟨S.numericalConductor - 1 - g, ⟨hmemS, hsubLt⟩, hrev⟩

end SymmetryAndGreuel

section ConcreteSemigroupExamples

/-- Membership characterization for the `A_{2m}` semigroup `⟨2, 2m + 1⟩`. -/
theorem mem_closure_two_odd {m n : ℕ} :
    n ∈ closure ({2, 2 * m + 1} : Set ℕ) ↔ Even n ∨ 2 * m + 1 ≤ n := by
  rw [mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨a, b, rfl⟩
    rcases eq_or_ne b 0 with rfl | hb
    · exact Or.inl ⟨a, by ring⟩
    · have hb1 : 1 ≤ b := Nat.pos_of_ne_zero hb
      have hmul : 1 * (2 * m + 1) ≤ b * (2 * m + 1) := Nat.mul_le_mul_right _ hb1
      exact Or.inr (by omega)
  · rintro (⟨k, rfl⟩ | hge)
    · exact ⟨k, 0, by omega⟩
    · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k, 0, by omega⟩
      · exact ⟨k - m, 1, by omega⟩

/-- For every `m : ℕ`, `⟨2, 2m + 1⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_two_odd (m : ℕ) :
    (closure ({2, 2 * m + 1} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨2 * m + 1, fun _ hn ↦ mem_closure_two_odd.mpr (Or.inr hn)⟩

/-- The gap set of `⟨2, 2m + 1⟩` consists of the first `m` odd integers `{2i + 1 : i < m}`. -/
theorem numericalGaps_closure_two_odd (m : ℕ) :
    (closure ({2, 2 * m + 1} : Set ℕ)).numericalGaps =
      (fun i : ℕ ↦ 2 * i + 1) '' Set.Iio m := by
  ext n
  simp only [mem_numericalGaps, mem_closure_two_odd, Set.mem_image, Set.mem_Iio]
  constructor
  · intro hn
    push Not at hn
    rcases hn.1 with ⟨k, rfl⟩
    exact ⟨k, by omega, rfl⟩
  · rintro ⟨i, hi, rfl⟩ (⟨k, hk⟩ | hge) <;> omega

/-- The `A_{2m}` numerical semigroup `⟨2, 2m + 1⟩` has genus `m`. -/
theorem numericalGenus_closure_two_odd (m : ℕ) :
    (closure ({2, 2 * m + 1} : Set ℕ)).numericalGenus = m := by
  rw [numericalGenus_def, numericalGaps_closure_two_odd,
    Set.ncard_image_of_injective _ (fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega),
    Set.ncard_Iio_nat]

/-- The `A_{2m}` numerical semigroup `⟨2, 2m + 1⟩` has conductor `2m`. -/
theorem numericalConductor_closure_two_odd (m : ℕ) :
    (closure ({2, 2 * m + 1} : Set ℕ)).numericalConductor = 2 * m := by
  rcases eq_or_ne m 0 with rfl | hm
  · have htop : closure ({2, 2 * 0 + 1} : Set ℕ) = ⊤ := by
      ext n
      simp only [mem_top, iff_true, mem_closure_two_odd]
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inl ⟨0, rfl⟩
      · exact Or.inr (by omega)
    simp [htop]
  · have hF : (closure ({2, 2 * m + 1} : Set ℕ)).numericalFrobenius = (2 * m - 1 : ℕ) := by
      rw [numericalFrobenius_eq_natCast_iff]
      refine ⟨?_, fun k hk ↦ mem_closure_two_odd.mpr ?_⟩
      · rw [mem_closure_two_odd]
        rintro (⟨r, hr⟩ | hge) <;> omega
      · rcases eq_or_ne k (2 * m) with rfl | hne
        · exact Or.inl ⟨m, by ring⟩
        · exact Or.inr (by omega)
    have h1 := numericalFrobenius_add_one (closure ({2, 2 * m + 1} : Set ℕ))
    rw [hF] at h1
    omega

/-- For every `m : ℕ`, the `A_{2m}` semigroup `⟨2, 2m + 1⟩` is symmetric. -/
theorem isSymmetricNumerical_closure_two_odd (m : ℕ) :
    (closure ({2, 2 * m + 1} : Set ℕ)).IsSymmetricNumerical :=
  ⟨isNumericalSemigroup_closure_two_odd m, by
    rw [numericalConductor_closure_two_odd, numericalGenus_closure_two_odd]⟩

private lemma numericalConductor_closure_pair {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hcop : a.Coprime b) :
    (closure ({a, b} : Set ℕ)).numericalConductor = a * b - a - b + 1 := by
  have hF : (closure ({a, b} : Set ℕ)).numericalFrobenius = (a * b - a - b : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    simpa using frobeniusNumber_iff.mp (frobeniusNumber_pair hcop ha hb)
  have h1 := numericalFrobenius_add_one (closure ({a, b} : Set ℕ))
  rw [hF] at h1
  omega

private theorem numericalGaps_closure_three_four :
    (closure ({3, 4} : Set ℕ)).numericalGaps = {1, 2, 5} := by
  ext n
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 3) (n := 4) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 5
  · simp only [mem_numericalGaps, mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first | omega | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩
  · simp only [mem_numericalGaps, hf.2 n (by omega), not_true, Set.mem_insert_iff,
      Set.mem_singleton_iff, false_iff]; omega

/-- The `E_6` semigroup `⟨3, 4⟩` has genus `3`. -/
theorem numericalGenus_closure_three_four :
    (closure ({3, 4} : Set ℕ)).numericalGenus = 3 := by
  rw [numericalGenus_def, numericalGaps_closure_three_four]; norm_num

/-- The `E_6` semigroup `⟨3, 4⟩` has conductor `6`. -/
theorem numericalConductor_closure_three_four :
    (closure ({3, 4} : Set ℕ)).numericalConductor = 6 := by
  simpa using numericalConductor_closure_pair (a := 3) (b := 4) (by decide) (by decide) (by decide)

/-- The `E_6` semigroup `⟨3, 4⟩` is a symmetric numerical semigroup. -/
theorem isSymmetricNumerical_closure_three_four :
    (closure ({3, 4} : Set ℕ)).IsSymmetricNumerical :=
  ⟨(isNumericalSemigroup_closure_pair_iff 3 4).mpr (by decide), by
    rw [numericalConductor_closure_three_four, numericalGenus_closure_three_four]⟩

private theorem numericalGaps_closure_three_five_eq :
    (closure ({3, 5} : Set ℕ)).numericalGaps = {1, 2, 4, 7} := by
  ext n
  have hf := frobeniusNumber_iff.mp
    (frobeniusNumber_pair (m := 3) (n := 5) (by decide) (by decide) (by decide))
  by_cases hn : n ≤ 7
  · simp only [mem_numericalGaps, mem_closure_pair, smul_eq_mul]
    interval_cases n <;> norm_num
    all_goals first | omega | exact ⟨1, 0, rfl⟩ | exact ⟨0, 1, rfl⟩ | exact ⟨2, 0, rfl⟩
  · simp only [mem_numericalGaps, hf.2 n (by omega), not_true, Set.mem_insert_iff,
      Set.mem_singleton_iff, false_iff]; omega

/-- The `E_8` semigroup `⟨3, 5⟩` has genus `4`. -/
theorem numericalGenus_closure_three_five :
    (closure ({3, 5} : Set ℕ)).numericalGenus = 4 := by
  rw [numericalGenus_def, numericalGaps_closure_three_five_eq]
  norm_num

/-- The `E_8` semigroup `⟨3, 5⟩` has conductor `8`. -/
theorem numericalConductor_closure_three_five :
    (closure ({3, 5} : Set ℕ)).numericalConductor = 8 := by
  simpa using numericalConductor_closure_pair (a := 3) (b := 5) (by decide) (by decide) (by decide)

/-- The `E_8` semigroup `⟨3, 5⟩` is a symmetric numerical semigroup. -/
theorem isSymmetricNumerical_closure_three_five :
    (closure ({3, 5} : Set ℕ)).IsSymmetricNumerical :=
  ⟨(isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide), by
    rw [numericalConductor_closure_three_five, numericalGenus_closure_three_five]⟩

private theorem mem_closure_three_four_five {n : ℕ} :
    n ∈ closure ({3, 4, 5} : Set ℕ) ↔ n = 0 ∨ 3 ≤ n := by
  constructor
  · intro hn
    refine closure_induction (fun x hx ↦ ?_) (Or.inl rfl)
      (fun _ _ _ _ hx hy ↦ ?_) hn
    · rcases hx with rfl | rfl | rfl <;> omega
    · rcases hx with rfl | hx <;> rcases hy with rfl | hy <;> omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · have h3 : (3 : ℕ) ∈ closure ({3, 4, 5} : Set ℕ) := subset_closure (by simp)
      have h4 : (4 : ℕ) ∈ closure ({3, 4, 5} : Set ℕ) := subset_closure (by simp)
      have h5 : (5 : ℕ) ∈ closure ({3, 4, 5} : Set ℕ) := subset_closure (by simp)
      have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      rcases hmod with h0 | h1 | h2
      · have h_eq : n = (n / 3) • 3 := by simp; omega
        rw [h_eq]; exact nsmul_mem h3 _
      · have h_eq : n = ((n - 4) / 3) • 3 + 4 := by simp; omega
        rw [h_eq]; exact add_mem (nsmul_mem h3 _) h4
      · have h_eq : n = ((n - 5) / 3) • 3 + 5 := by simp; omega
        rw [h_eq]; exact add_mem (nsmul_mem h3 _) h5

/-- The space-curve semigroup `⟨3, 4, 5⟩` is a numerical semigroup. -/
theorem isNumericalSemigroup_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨3, fun _ hn ↦ mem_closure_three_four_five.mpr (Or.inr hn)⟩

/-- The space-curve semigroup `⟨3, 4, 5⟩` has genus `2` (`gaps = {1, 2}`). -/
theorem numericalGenus_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).numericalGenus = 2 := by
  have hgaps : (closure ({3, 4, 5} : Set ℕ)).numericalGaps = {1, 2} := by
    ext n
    simp only [mem_numericalGaps, mem_closure_three_four_five, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    omega
  rw [numericalGenus_def, hgaps]
  norm_num

/-- The space-curve semigroup `⟨3, 4, 5⟩` has conductor `3`. -/
theorem numericalConductor_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).numericalConductor = 3 := by
  have hF : (closure ({3, 4, 5} : Set ℕ)).numericalFrobenius = (2 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff, mem_closure_three_four_five]
    exact ⟨by omega, fun k hk ↦ mem_closure_three_four_five.mpr (Or.inr (by omega))⟩
  have h1 := numericalFrobenius_add_one (closure ({3, 4, 5} : Set ℕ))
  rw [hF] at h1
  omega

/-- The space-curve semigroup `⟨3, 4, 5⟩` is a non-symmetric numerical semigroup (`c = 3 < 4`). -/
theorem not_isSymmetricNumerical_closure_three_four_five :
    ¬ (closure ({3, 4, 5} : Set ℕ)).IsSymmetricNumerical := by
  rw [isSymmetricNumerical_iff, numericalConductor_closure_three_four_five,
    numericalGenus_closure_three_four_five]
  omega

end ConcreteSemigroupExamples

section MinimalGeneratorsAndApery

variable (S : AddSubmonoid ℕ)

/-- An element `n : ℕ` is a *minimal generator* (or *atom*) of `S : AddSubmonoid ℕ` if `n ∈ S`,
`0 < n`, and `n` cannot be decomposed as `a + b` with positive `a, b ∈ S`. -/
def IsMinimalGenerator (n : ℕ) : Prop :=
  n ∈ S ∧ 0 < n ∧ ∀ a ∈ S, ∀ b ∈ S, 0 < a → 0 < b → n ≠ a + b

/-- Unfolding characterization of `AddSubmonoid.IsMinimalGenerator`: `n` is a minimal generator of
`S` if and only if `n ∈ S`, `0 < n`, and `n` is not a sum of two positive elements of `S`. -/
@[grind =]
theorem isMinimalGenerator_iff (n : ℕ) :
    S.IsMinimalGenerator n ↔ n ∈ S ∧ 0 < n ∧ ∀ a ∈ S, ∀ b ∈ S, 0 < a → 0 < b → n ≠ a + b := Iff.rfl

/-- The set `𝒢(S)` of minimal generators (atoms) of `S : AddSubmonoid ℕ`. -/
@[expose]
def minimalGenerators : Set ℕ :=
  {n : ℕ | S.IsMinimalGenerator n}

/-- Definitional unfolding of `AddSubmonoid.minimalGenerators`. -/
theorem minimalGenerators_def : S.minimalGenerators = {n : ℕ | S.IsMinimalGenerator n} := rfl

/-- Membership in `S.minimalGenerators` holds if and only if `S.IsMinimalGenerator n`. -/
@[simp, grind =]
theorem mem_minimalGenerators_iff {n : ℕ} : n ∈ S.minimalGenerators ↔ S.IsMinimalGenerator n :=
  Iff.rfl

/-- Every minimal generator of `S` lies in `S`. -/
theorem minimalGenerators_subset : S.minimalGenerators ⊆ (S : Set ℕ) :=
  fun _ hn ↦ hn.1

/-- Zero is never a minimal generator of `S`. -/
theorem zero_notMem_minimalGenerators : 0 ∉ S.minimalGenerators :=
  fun h ↦ (lt_irrefl 0) h.2.1

/-- The minimal generating set of `⊤ : AddSubmonoid ℕ` is `{1}`. -/
@[simp]
theorem minimalGenerators_top : (⊤ : AddSubmonoid ℕ).minimalGenerators = {1} := by
  ext n
  simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff, mem_top, true_and,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hpos, hnd⟩ ↦ ?_, fun rfl ↦ ⟨by omega, fun a b ha hb ↦ by omega⟩⟩
  by_contra hne
  exact hnd 1 trivial (n - 1) trivial (by omega) (by omega) (by omega)

/-- The minimal generating set `S.minimalGenerators` generates `S` for any `S : AddSubmonoid ℕ`. -/
@[simp, grind =]
theorem closure_minimalGenerators : closure S.minimalGenerators = S := by
  apply le_antisymm (closure_le.mpr S.minimalGenerators_subset)
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · exact zero_mem _
    · by_cases hmin : S.IsMinimalGenerator n
      · exact subset_closure hmin
      · rw [isMinimalGenerator_iff] at hmin
        push Not at hmin
        obtain ⟨a, haS, b, hbS, hapos, hbpos, rfl⟩ := hmin hn (Nat.pos_of_ne_zero hn0)
        exact add_mem (ih a (by omega) haS) (ih b (by omega) hbS)

variable {S}

/-- Inclusion minimality: any subset `G` with `closure G = S` contains `S.minimalGenerators`. -/
theorem minimalGenerators_subset_of_closure_eq {G : Set ℕ} (hclos : closure G = S) :
    S.minimalGenerators ⊆ G := by
  intro n hn
  have hn_clos : n ∈ closure G := hclos.symm ▸ hn.1
  have hrec : ∀ x ∈ closure G, x = 0 ∨ x ∈ G ∨
      ∃ a ∈ S, ∃ b ∈ S, 0 < a ∧ 0 < b ∧ x = a + b := fun x hx ↦ by
    refine closure_induction (fun g hg ↦ Or.inr (Or.inl hg)) (Or.inl rfl)
      (fun a b ha hb ha_ih hb_ih ↦ ?_) hx
    have haS : a ∈ S := hclos ▸ ha
    have hbS : b ∈ S := hclos ▸ hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb_ih
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa using ha_ih
      · exact Or.inr (Or.inr ⟨a, haS, b, hbS, Nat.pos_of_ne_zero ha0,
          Nat.pos_of_ne_zero hb0, rfl⟩)
  rcases hrec n hn_clos with rfl | hnG | ⟨a, haS, b, hbS, hapos, hbpos, hab⟩
  · exact (lt_irrefl 0 hn.2.1).elim
  · exact hnG
  · exact (hn.2.2 a haS b hbS hapos hbpos hab).elim

/-- Distinct minimal generators of `S` have distinct residues modulo every positive `m ∈ S`. -/
theorem injOn_mod_of_mem_minimalGenerators {m : ℕ} (hmS : m ∈ S) (hmpos : 0 < m) :
    Set.InjOn (· % m) S.minimalGenerators := by
  intro a ha b hb hmod
  dsimp only at hmod
  wlog hle : a ≤ b generalizing a b
  · exact (this hb ha hmod.symm (by omega)).symm
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · exfalso
    let q := b / m - a / m
    have ha_eq : a = m * (a / m) + a % m := (Nat.div_add_mod a m).symm
    have hb_eq : b = m * (b / m) + b % m := (Nat.div_add_mod b m).symm
    have hq_lt : a / m < b / m := by
      by_contra hnot
      have hle_q : b / m ≤ a / m := by omega
      have hmul_le : m * (b / m) ≤ m * (a / m) := Nat.mul_le_mul_left m hle_q
      omega
    have hqpos : 0 < q := by omega
    have hbm : b = a + q * m := by
      have hmul : q * m = m * (b / m) - m * (a / m) := by
        dsimp [q]
        rw [mul_comm, Nat.mul_sub_left_distrib]
      omega
    have hqmS : q * m ∈ S := by
      simpa [smul_eq_mul] using nsmul_mem hmS q
    exact hb.2.2 a ha.1 (q * m) hqmS ha.2.1 (Nat.mul_pos hqpos hmpos) hbm

/-- For every `S : AddSubmonoid ℕ`, `S.minimalGenerators` is finite. -/
theorem finite_minimalGenerators (S : AddSubmonoid ℕ) : S.minimalGenerators.Finite := by
  by_cases hbot : ∃ m ∈ S, 0 < m
  · obtain ⟨m, hmS, hmpos⟩ := hbot
    exact Set.Finite.of_finite_image
      ((Set.finite_lt_nat m).subset fun _ ⟨x, _, hxm⟩ ↦ hxm ▸ Nat.mod_lt x hmpos)
      (injOn_mod_of_mem_minimalGenerators hmS hmpos)
  · push Not at hbot
    have hemp : S.minimalGenerators = ∅ := by
      ext n
      simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hnS hnpos
      exact absurd hnpos (not_lt.mpr (hbot n hnS))
    rw [hemp]
    exact Set.finite_empty

/-- Distinct minimal generators of a numerical semigroup have distinct residues modulo
`S.numericalMultiplicity`. -/
theorem injOn_mod_numericalMultiplicity_minimalGenerators (hS : S.IsNumericalSemigroup) :
    Set.InjOn (· % S.numericalMultiplicity) S.minimalGenerators :=
  injOn_mod_of_mem_minimalGenerators (numericalMultiplicity_mem hS) (numericalMultiplicity_pos hS)

/-- **Apéry embedding-dimension bound**: for any numerical semigroup `S`, `|𝒢(S)| ≤ m(S)`. -/
theorem ncard_minimalGenerators_le_numericalMultiplicity (hS : S.IsNumericalSemigroup) :
    S.minimalGenerators.ncard ≤ S.numericalMultiplicity := by
  have hmpos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have hmaps : Set.MapsTo (· % S.numericalMultiplicity)
      S.minimalGenerators (Set.Iio S.numericalMultiplicity) :=
    fun n _ ↦ Nat.mod_lt n hmpos
  have hle := Set.ncard_le_ncard_of_injOn (· % S.numericalMultiplicity) hmaps
    (injOn_mod_numericalMultiplicity_minimalGenerators hS)
    (Set.finite_lt_nat S.numericalMultiplicity)
  rwa [Set.ncard_Iio_nat] at hle

end MinimalGeneratorsAndApery

section MonomialCurveScheme

/-- The *semigroup subalgebra* `k[S] ≤ k[X]` generated over `k` by `{X^n : n ∈ S}`. -/
@[expose]
noncomputable def semigroupSubalgebra (k : Type u) [CommRing k] (S : AddSubmonoid ℕ) :
    Subalgebra k k[X] :=
  Algebra.adjoin k ((fun n : ℕ ↦ (X : k[X]) ^ n) '' (S : Set ℕ))

/-- Definitional unfolding of `AddSubmonoid.semigroupSubalgebra`. -/
theorem semigroupSubalgebra_def (k : Type u) [CommRing k] (S : AddSubmonoid ℕ) :
    semigroupSubalgebra k S = Algebra.adjoin k ((fun n : ℕ ↦ (X : k[X]) ^ n) '' (S : Set ℕ)) :=
  rfl

/-- Support/coefficient characterization of `semigroupSubalgebra`: a polynomial `p ∈ k[X]` lies in
`k[S]` if and only if every exponent in `p.support` belongs to `S`. -/
@[grind =]
theorem mem_semigroupSubalgebra_iff {k : Type u} [CommRing k] {S : AddSubmonoid ℕ} {p : k[X]} :
    p ∈ semigroupSubalgebra k S ↔ ∀ n ∈ p.support, n ∈ S := by
  let A : Subalgebra k k[X] :=
    { carrier := {q : k[X] | ∀ n ∈ q.support, n ∈ S}
      mul_mem' := fun {a b} ha hb n hn ↦ by
        rw [Polynomial.mem_support_iff, Polynomial.coeff_mul] at hn
        obtain ⟨ij, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
        rw [Finset.mem_antidiagonal] at hij
        exact hij ▸ S.add_mem
          (ha ij.1 (Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne)))
          (hb ij.2 (Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne)))
      one_mem' := fun n hn ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · exact S.zero_mem
        · rw [Polynomial.mem_support_iff, Polynomial.coeff_one] at hn
          simp [hn0] at hn
      add_mem' := fun {a b} ha hb n hn ↦ by
        rcases Finset.mem_union.mp (Polynomial.support_add hn) with h | h
        · exact ha n h
        · exact hb n h
      zero_mem' := fun n hn ↦ by simp at hn
      algebraMap_mem' := fun c n hn ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · exact S.zero_mem
        · rw [Polynomial.algebraMap_eq, Polynomial.mem_support_iff, Polynomial.coeff_C] at hn
          simp [hn0] at hn }
  have hEq : semigroupSubalgebra k S = A := by
    apply le_antisymm
    · rw [semigroupSubalgebra_def, Algebra.adjoin_le_iff]
      rintro _ ⟨n, hn, rfl⟩ m hm
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hm
      split_ifs at hm with hmn
      · exact hmn ▸ hn
      · exact (hm rfl).elim
    · intro q hq
      rw [q.as_sum_support_C_mul_X_pow]
      refine (semigroupSubalgebra k S).sum_mem fun n hn ↦ ?_
      have hC : C (q.coeff n) ∈ semigroupSubalgebra k S := by
        rw [← Polynomial.algebraMap_eq]
        exact (semigroupSubalgebra k S).algebraMap_mem _
      have hX : X ^ n ∈ semigroupSubalgebra k S :=
        Algebra.subset_adjoin ⟨n, hq n hn, rfl⟩
      exact (semigroupSubalgebra k S).mul_mem hC hX
  rw [hEq]
  rfl

/-- Monomial membership over a nontrivial ring: `X^n ∈ k[S] ↔ n ∈ S`. -/
@[grind =]
theorem X_pow_mem_semigroupSubalgebra_iff {k : Type u} [CommRing k] [Nontrivial k]
    {S : AddSubmonoid ℕ} {n : ℕ} :
    (X : k[X]) ^ n ∈ semigroupSubalgebra k S ↔ n ∈ S := by
  rw [mem_semigroupSubalgebra_iff]
  refine ⟨fun h ↦ h n ?_, fun hn m hm ↦ ?_⟩
  · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_self]
    exact one_ne_zero
  · rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow] at hm
    split_ifs at hm with hmn
    · exact hmn ▸ hn
    · exact (hm rfl).elim

/-- The monomial `X^n` as a bundled element of `semigroupSubalgebra k S` when `n ∈ S`. -/
@[expose]
noncomputable def semigroupMonomial (k : Type u) [CommRing k] {S : AddSubmonoid ℕ} (n : ℕ)
    (hn : n ∈ S) : semigroupSubalgebra k S :=
  ⟨X ^ n, Algebra.subset_adjoin ⟨n, hn, rfl⟩⟩

/-- Definitional unfolding of `AddSubmonoid.semigroupMonomial`. -/
theorem semigroupMonomial_def (k : Type u) [CommRing k] {S : AddSubmonoid ℕ} (n : ℕ)
    (hn : n ∈ S) :
    semigroupMonomial k n hn =
      ⟨X ^ n, Algebra.subset_adjoin (s := (fun m : ℕ ↦ (X : k[X]) ^ m) '' (S : Set ℕ))
        ⟨n, hn, rfl⟩⟩ :=
  rfl

/-- The underlying polynomial of `semigroupMonomial k n hn` in `k[X]` is `X ^ n`. -/
@[simp, grind =]
theorem coe_semigroupMonomial (k : Type u) [CommRing k] {S : AddSubmonoid ℕ} (n : ℕ)
    (hn : n ∈ S) : (semigroupMonomial k n hn : k[X]) = X ^ n := rfl

/-- The affine *monomial curve scheme* `C_S = Spec(k[S])`. -/
@[expose]
noncomputable def monomialCurveScheme (k : Type u) [CommRing k] (S : AddSubmonoid ℕ) :
    Scheme.{u} :=
  Spec (.of (semigroupSubalgebra k S))

/-- Definitional unfolding of `AddSubmonoid.monomialCurveScheme`. -/
theorem monomialCurveScheme_def (k : Type u) [CommRing k] (S : AddSubmonoid ℕ) :
    monomialCurveScheme k S = Spec (.of (semigroupSubalgebra k S)) := rfl

/-- The canonical normalization morphism `ν_S : Spec(k[X]) ⟶ C_S` induced by `k[S] ↪ k[X]`. -/
@[expose]
noncomputable def monomialCurveNormalization (k : Type u) [CommRing k] (S : AddSubmonoid ℕ) :
    Spec (.of k[X]) ⟶ monomialCurveScheme k S :=
  Spec.map (CommRingCat.ofHom (semigroupSubalgebra k S).val.toRingHom)

/-- Definitional unfolding of `AddSubmonoid.monomialCurveNormalization`. -/
theorem monomialCurveNormalization_def (k : Type u) [CommRing k] (S : AddSubmonoid ℕ) :
    monomialCurveNormalization k S =
      Spec.map (CommRingCat.ofHom (semigroupSubalgebra k S).val.toRingHom) := rfl

/-- Over any commutative ring `k`, `k[X]` is integral over `k[S]` whenever `S` is a numerical
semigroup (`X` satisfies `T^{m(S)} - X^{m(S)} = 0`). -/
theorem isIntegral_semigroupSubalgebra (k : Type u) [CommRing k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    Algebra.IsIntegral (semigroupSubalgebra k S) k[X] := by
  let m := S.numericalMultiplicity
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  have hX_int : IsIntegral (semigroupSubalgebra k S) (X : k[X]) := by
    refine ⟨X ^ m - C (semigroupMonomial k m hm_mem), monic_X_pow_sub_C _ hm_pos.ne', ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C]
  rw [Algebra.isIntegral_def]
  intro p
  rw [p.as_sum_support_C_mul_X_pow]
  refine IsIntegral.sum _ fun n _ ↦ ?_
  have hcmem : C (p.coeff n) ∈ semigroupSubalgebra k S := by
    rw [← Polynomial.algebraMap_eq]
    exact (semigroupSubalgebra k S).algebraMap_mem _
  have hc : IsIntegral (semigroupSubalgebra k S) (C (p.coeff n)) :=
    isIntegral_algebraMap (x := (⟨C (p.coeff n), hcmem⟩ : semigroupSubalgebra k S))
  exact hc.mul (hX_int.pow n)

/-- The morphism `monomialCurveNormalization k S : Spec(k[X]) ⟶ C_S` is an integral morphism of
schemes for every numerical semigroup `S`. -/
theorem isIntegralHom_monomialCurveNormalization (k : Type u) [CommRing k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    IsIntegralHom (monomialCurveNormalization k S) := by
  have : Algebra.IsIntegral (semigroupSubalgebra k S) k[X] := isIntegral_semigroupSubalgebra k hS
  change IsIntegralHom (Spec.map (CommRingCat.ofHom (semigroupSubalgebra k S).val.toRingHom))
  rw [IsIntegralHom.SpecMap_iff]
  exact Algebra.isIntegral_def.mp this

/-- Over any commutative ring `k`, `monomialCurveNormalization k S` is surjective on underlying
points for every numerical semigroup `S` (by going-up / lying-over for `k[S] ↪ k[X]`). -/
theorem surjective_monomialCurveNormalization (k : Type u) [CommRing k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    Function.Surjective (monomialCurveNormalization k S) := by
  have : Algebra.IsIntegral (semigroupSubalgebra k S) k[X] := isIntegral_semigroupSubalgebra k hS
  have : FaithfulSMul (semigroupSubalgebra k S) k[X] :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  exact Algebra.IsIntegral.comap_surjective (semigroupSubalgebra k S) k[X]

/-- If a ring homomorphism `f : R →+* S` induces a bijection after localizing away from `r : R`,
then `Spec.map (CommRingCat.ofHom f)` restricts to an isomorphism over `PrimeSpectrum.basicOpen r`.
-/
theorem _root_.AlgebraicGeometry.Scheme.isIso_specMap_restrict_basicOpen
    {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hbi : Function.Bijective (Localization.awayMap f r)) :
    IsIso (Spec.map (CommRingCat.ofHom f) ∣_ PrimeSpectrum.basicOpen r) := by
  let hIsoArrow := SpecMapRestrictBasicOpenIso (CommRingCat.ofHom f) r
  have hIsoHom : IsIso (CommRingCat.ofHom (Localization.awayMap f r)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbi
  have hIsoSpec : IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap f r))) :=
    inferInstance
  exact (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff hIsoArrow |>.mpr hIsoSpec

/-- For any numerical semigroup `S` and `n ≥ c(S)`, the localization map
`k[S][X^{-n}] →+* k[X][X^{-n}]` is bijective (`X = X^{n+1} / X^n` when `n > 0`). -/
theorem bijective_awayMap_semigroupMonomial (k : Type u) [CommRing k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {n : ℕ} (hc : S.numericalConductor ≤ n) :
    Function.Bijective
      (Localization.awayMap (semigroupSubalgebra k S).val.toRingHom
        (semigroupMonomial k n (mem_of_numericalConductor_le hS hc))) := by
  let r := semigroupMonomial k n (mem_of_numericalConductor_le hS hc)
  refine ⟨Localization.awayMap_injective_iff.mpr fun a ha ↦ ⟨0, ?_⟩,
    Localization.awayMap_surjective_iff.mpr fun p ↦ ?_⟩
  · have ha0 : a = 0 := Subtype.ext ha
    simp [ha0]
  · have hmem : (X ^ n : k[X]) * p ∈ semigroupSubalgebra k S := by
      rw [mem_semigroupSubalgebra_iff]
      intro d hd
      rw [Polynomial.mem_support_iff, Polynomial.coeff_X_pow_mul'] at hd
      split_ifs at hd with hdn
      · exact mem_of_numericalConductor_le hS (hc.trans hdn)
      · exact (hd rfl).elim
    exact ⟨⟨X ^ n * p, hmem⟩, 1, by simp⟩

/-- For every `n ≥ c(S)` with `0 < n`, `monomialCurveNormalization k S` restricts to an isomorphism
over the proper principal open `D(T^n) ⊆ C_S` (and `D(T^n) < ⊤` when `[Nontrivial k]`). -/
theorem isIso_morphismRestrict_monomialCurveNormalization (k : Type u) [CommRing k]
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hc : S.numericalConductor ≤ n) (hn : 0 < n) :
    IsIso (monomialCurveNormalization k S ∣_
      (monomialCurveScheme k S).basicOpen
        ((Scheme.ΓSpecIso (.of (semigroupSubalgebra k S))).inv
          (semigroupMonomial k n (mem_of_numericalConductor_le hS hc)))) ∧
      (Nontrivial k →
        (monomialCurveScheme k S).basicOpen
          ((Scheme.ΓSpecIso (.of (semigroupSubalgebra k S))).inv
            (semigroupMonomial k n (mem_of_numericalConductor_le hS hc))) < ⊤) := by
  let r := semigroupMonomial k n (mem_of_numericalConductor_le hS hc)
  have hEqOpen : (monomialCurveScheme k S).basicOpen
      ((Scheme.ΓSpecIso (.of (semigroupSubalgebra k S))).inv r) = PrimeSpectrum.basicOpen r :=
    basicOpen_eq_of_affine (R := .of (semigroupSubalgebra k S)) r
  refine ⟨?_, fun hnt ↦ ?_⟩
  · have hIsoRestr : IsIso (monomialCurveNormalization k S ∣_ PrimeSpectrum.basicOpen r) :=
      AlgebraicGeometry.Scheme.isIso_specMap_restrict_basicOpen
        (semigroupSubalgebra k S).val.toRingHom r
        (bijective_awayMap_semigroupMonomial k hS hc)
    have hIsoEq := morphismRestrictEq (monomialCurveNormalization k S) hEqOpen
    exact (MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff hIsoEq |>.mpr hIsoRestr
  · rw [lt_top_iff_ne_top]
    intro htop
    have htop' : PrimeSpectrum.basicOpen r = ⊤ := hEqOpen.symm.trans htop
    obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal k
    have : 𝔪.IsPrime := h𝔪.isPrime
    let q₀ : PrimeSpectrum k[X] :=
      ⟨𝔪.comap (Polynomial.constantCoeff : k[X] →+* k),
        Ideal.IsPrime.comap (Polynomial.constantCoeff : k[X] →+* k)⟩
    let p₀ : PrimeSpectrum (semigroupSubalgebra k S) :=
      PrimeSpectrum.comap (semigroupSubalgebra k S).val.toRingHom q₀
    have hp₀ : p₀ ∈ PrimeSpectrum.basicOpen r := htop'.symm ▸ trivial
    have hr_not : r ∉ p₀.asIdeal := hp₀
    apply hr_not
    change Polynomial.constantCoeff (r : k[X]) ∈ 𝔪
    have h0 : Polynomial.constantCoeff (r : k[X]) = 0 := by
      rw [Polynomial.constantCoeff_apply]
      change (X ^ n : k[X]).coeff 0 = 0
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    rw [h0]
    exact 𝔪.zero_mem

/-- Over any field `k`, the semigroup subalgebra `k[S]` of a numerical semigroup `S` has Krull
dimension `1`. -/
theorem ringKrullDim_semigroupSubalgebra (k : Type u) [Field k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ringKrullDim (semigroupSubalgebra k S) = 1 := by
  have : Algebra.IsIntegral (semigroupSubalgebra k S) k[X] := isIntegral_semigroupSubalgebra k hS
  have : FaithfulSMul (semigroupSubalgebra k S) k[X] :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
  rw [← TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := semigroupSubalgebra k S)
    (S := k[X]), Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    zero_add]

/-- Over any field `k`, the monomial curve scheme `C_S = Spec(k[S])` of a numerical semigroup `S`
has topological Krull dimension `1`. -/
theorem topologicalKrullDim_monomialCurveScheme (k : Type u) [Field k] {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    topologicalKrullDim (monomialCurveScheme k S) = 1 := by
  change topologicalKrullDim (PrimeSpectrum (semigroupSubalgebra k S)) = 1
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_semigroupSubalgebra k hS]

/-- The origin point `0 ∈ C_S` of the monomial curve scheme `monomialCurveScheme k S` over a field
`k`, defined as the image under `monomialCurveNormalization k S` of `ker(constantCoeff)`. -/
@[expose]
noncomputable def monomialCurveOrigin (k : Type u) [Field k] (S : AddSubmonoid ℕ) :
    monomialCurveScheme k S :=
  monomialCurveNormalization k S
    ⟨RingHom.ker (Polynomial.constantCoeff : k[X] →+* k), RingHom.ker_isPrime _⟩

/-- Definitional unfolding of `AddSubmonoid.monomialCurveOrigin`. -/
theorem monomialCurveOrigin_def (k : Type u) [Field k] (S : AddSubmonoid ℕ) :
    monomialCurveOrigin k S =
      monomialCurveNormalization k S
        ⟨RingHom.ker (Polynomial.constantCoeff : k[X] →+* k), RingHom.ker_isPrime _⟩ := rfl

/-- Over any field `k`, the local stalk at the origin of the semicubical cusp `C_{⟨2, 3⟩}` is not
a regular local ring (`X = X^3 / X^2` is integral over the origin local ring `(k[X^2, X^3])_𝔪`
without lying in it). -/
theorem not_isRegularLocalRing_stalk_cusp (k : Type u) [Field k] :
    ¬ IsRegularLocalRing
      ((monomialCurveScheme k (closure ({2, 3} : Set ℕ))).presheaf.stalk
        (monomialCurveOrigin k (closure ({2, 3} : Set ℕ)))) := by
  let S := closure ({2, 3} : Set ℕ)
  let A := semigroupSubalgebra k S
  let p : PrimeSpectrum A := monomialCurveOrigin k S
  change ¬ IsRegularLocalRing ((Spec (.of A)).presheaf.stalk p)
  rw [TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff (.of A) p]
  intro hReg
  have : IsIntegrallyClosed (Localization.AtPrime p.asIdeal) :=
    TauCeti.IsRegularRing.isIntegrallyClosed _
  have h2mem : (2 : ℕ) ∈ S := subset_closure (by simp)
  have h3mem : (3 : ℕ) ∈ S := subset_closure (by simp)
  let a2 : A := semigroupMonomial k 2 h2mem
  let a3 : A := semigroupMonomial k 3 h3mem
  have ha2_ne : a2 ≠ 0 := fun h ↦ by
    have hcoeff : (a2 : k[X]).coeff 2 = 0 := by
      simpa using congrArg (fun z : A ↦ z.val.coeff 2) h
    rw [coe_semigroupMonomial, Polynomial.coeff_X_pow_self] at hcoeff
    exact one_ne_zero hcoeff
  let L := Localization.AtPrime p.asIdeal
  let K := FractionRing L
  have hinjAL : Function.Injective (algebraMap A L) :=
    IsLocalization.injective L p.asIdeal.primeCompl_le_nonZeroDivisors
  have hinjLK : Function.Injective (algebraMap L K) :=
    IsFractionRing.injective L K
  let xL : L := algebraMap A L a2
  let yL : L := algebraMap A L a3
  have hxL_ne : xL ≠ 0 := fun h ↦ ha2_ne (hinjAL (h.trans (map_zero _).symm))
  let tK : K := algebraMap L K yL / algebraMap L K xL
  have ht_sq : tK ^ 2 = algebraMap L K xL := by
    have hxK_ne : algebraMap L K xL ≠ 0 :=
      fun h ↦ hxL_ne (hinjLK (h.trans (map_zero _).symm))
    have hrel : yL ^ 2 = xL ^ 3 := by
      simp only [xL, yL, ← map_pow]
      congr 1
      apply Subtype.ext
      change (X ^ 3 : k[X]) ^ 2 = (X ^ 2 : k[X]) ^ 3
      ring
    have hrelK : (algebraMap L K yL) ^ 2 = (algebraMap L K xL) ^ 3 := by
      simpa only [map_pow] using congrArg (algebraMap L K) hrel
    have : IsDomain L := inferInstance
    dsimp [tK]
    rw [div_pow, hrelK]
    exact div_eq_iff (pow_ne_zero 2 hxK_ne) |>.mpr (by ring)
  have ht_int : IsIntegral L tK := by
    refine ⟨X ^ 2 - C xL, monic_X_pow_sub_C xL (by decide), ?_⟩
    simp [eval₂_sub, eval₂_X_pow, eval₂_C, ht_sq]
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp ht_int
  have hzx : z * xL = yL := by
    apply hinjLK
    have hxK_ne : algebraMap L K xL ≠ 0 :=
      fun h ↦ hxL_ne (hinjLK (h.trans (map_zero _).symm))
    rw [map_mul, hz]
    dsimp [tK]
    exact div_mul_cancel₀ _ hxK_ne
  obtain ⟨⟨u, s, hs⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl z
  have hzx' : IsLocalization.mk' L u ⟨s, hs⟩ * xL = yL := hzx
  have hus : u * a2 = s * a3 := by
    apply hinjAL
    have h1 : algebraMap A L s * (IsLocalization.mk' L u ⟨s, hs⟩ * xL) =
        algebraMap A L s * yL := congrArg (algebraMap A L s * ·) hzx'
    rw [← mul_assoc, IsLocalization.mk'_spec' L u ⟨s, hs⟩] at h1
    simpa only [xL, yL, map_mul] using h1
  have hu_val : u.val * X ^ 2 = s.val * X ^ 3 := congrArg Subtype.val hus
  have hs0 : s.val.coeff 0 ≠ 0 := by
    intro hs0
    apply hs
    change Polynomial.constantCoeff s.val = 0
    rwa [Polynomial.constantCoeff_apply]
  have hcoeff3 : (u.val * X ^ 2).coeff 3 = (s.val * X ^ 3).coeff 3 := congrArg (·.coeff 3) hu_val
  rw [mul_comm u.val, Polynomial.coeff_X_pow_mul, mul_comm s.val,
    Polynomial.coeff_X_pow_mul] at hcoeff3
  have hu1_ne : u.val.coeff 1 ≠ 0 := by simpa using hcoeff3.trans_ne hs0
  have hu1_mem : (1 : ℕ) ∈ S :=
    (mem_semigroupSubalgebra_iff.mp u.property) 1 (Polynomial.mem_support_iff.mpr hu1_ne)
  have h1not : (1 : ℕ) ∉ S := by
    intro h1
    rw [mem_closure_pair] at h1
    obtain ⟨a, b, hab⟩ := h1
    simp only [smul_eq_mul] at hab
    omega
  exact h1not hu1_mem

/-- Conversely, for the smooth line semigroup `⊤ = ℕ`, the origin stalk of `monomialCurveScheme k ⊤`
over any field `k` is a regular local ring (separating witness). -/
theorem isRegularLocalRing_stalk_top (k : Type u) [Field k] :
    IsRegularLocalRing
      ((monomialCurveScheme k ⊤).presheaf.stalk (monomialCurveOrigin k ⊤)) := by
  let A := semigroupSubalgebra k (⊤ : AddSubmonoid ℕ)
  let p : PrimeSpectrum A := monomialCurveOrigin k (⊤ : AddSubmonoid ℕ)
  change IsRegularLocalRing ((Spec (.of A)).presheaf.stalk p)
  rw [TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_Spec_iff (.of A) p]
  have htop : A = ⊤ := top_unique fun q _ ↦ mem_semigroupSubalgebra_iff.mpr fun _ _ ↦ trivial
  let eA : A ≃+* k[X] := (Subalgebra.equivOfEq A ⊤ htop).trans Subalgebra.topEquiv |>.toRingEquiv
  let q : Ideal k[X] := p.asIdeal.comap eA.symm.toRingHom
  have : q.IsPrime := Ideal.IsPrime.comap eA.symm.toRingHom
  have hRegQ : IsRegularLocalRing (Localization.AtPrime q) := inferInstance
  have hsub : q.primeCompl.map eA.symm = p.asIdeal.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, q, Ideal.mem_comap,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨eA x, by simpa using hx, eA.symm_apply_apply x⟩⟩
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q) (Localization.AtPrime p.asIdeal)
      eA.symm hsub)

end MonomialCurveScheme

end AddSubmonoid

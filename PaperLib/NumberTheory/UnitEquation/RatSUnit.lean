module

public import TauCeti.NumberTheory.UnitEquation.Nondegenerate
public import TauCeti.NumberTheory.UnitEquation.RatSUnit

import TauCeti.Data.Rat.AbcTriple

/-!
# Rational `S`-Unit Equations, Anharmonic Symmetries, Height Bounds, and Dyadic Classification

Let `S : Finset ℕ` be a finite set of natural numbers and let `U_S` denote the rational `S`-unit
subgroup `Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (Rat.HeightOneSpectrum.primesEquiv v : ℕ) ∈ S} ℚ`
of `ℚˣ`. Building on `TauCeti.bijOn_num_num_den_of_add_eq_one` and
`TauCeti.IsNondegenerateSolution`, this module develops the structural, height-theoretic, and
small-support classification theory of the two-term rational `S`-unit equation `x + y = 1`
following:

* **Solution set and coprime `abc` triple equivalence**: `TauCeti.ratSUnitSolutionSet S` packages
  solutions `(x, y) ∈ U_S × U_S` of `(x : ℚ) + y = 1`, proves nondegeneracy in two unknowns
  (`TauCeti.isNondegenerateSolution_of_mem_ratSUnitSolutionSet`), defines the reduced coprime
  integer `abc` triple set `TauCeti.ratSUnitAbcTripleSet S`, proves pairwise coprimality of
  `(u, v, w)`, and constructs the explicit choice-free equivalence
  `TauCeti.ratSUnitSolutionEquivAbcTriple S : ratSUnitSolutionSet S ≃ ratSUnitAbcTripleSet S`.
* **Anharmonic `S_3` symmetries**: the coordinate swap involution `TauCeti.ratSUnitSwapEquiv S`
  (`(x, y) ↦ (y, x)`) and inversion involution `TauCeti.ratSUnitInvEquiv S`
  (`(x, y) ↦ (x⁻¹, -y * x⁻¹)`), their induced permutations on coprime `abc` triples (`(v, u, w)`
  and `(|u'|, |v'|, w') = (w, |v|, |u|)`), their order-`3` composite
  `TauCeti.ratSUnitCycleEquiv S`, and the braid relation `τ ∘ ι ∘ τ = ι ∘ τ ∘ ι`.
* **Multiplicative Weil heights and simplex normalization**: exact formulas for
  `Height.mulHeight₁` of both coordinates in terms of `(u, v, w)`, invariance of
  `max (H x) (H y) = max (max |u| |v|) w` under the anharmonic group action, the two-sided height
  comparison `max (H x) (H y) ≤ 2 * min (H x) (H y)`, and normalization of every solution into
  `0 < x' ≤ 1 / 2 ≤ y' < 1` along its six-element anharmonic orbit.
* **Exact classifications for `S = ∅`, `S = {2}`, and `{2, 3}` separation**: emptiness for `S = ∅`,
  characterization of `{2}`-factored numbers as powers of `2`, complete enumeration of the three
  dyadic coprime triples `{(1, 1, 2), (2, -1, 1), (-1, 2, 1)}` and three dyadic solutions
  `{(1 / 2, 1 / 2), (2, -1), (-1, 2)}` of cardinality `3`, and explicit `{2, 3}` solutions
  `(1 / 9, 8 / 9)`, `(1 / 4, 3 / 4)`, and `(1 / 3, 2 / 3)` witnessing
  `ratSUnitSolutionSet {2} ⊂ ratSUnitSolutionSet {2, 3}`.

## Main declarations

- `TauCeti.ratSUnitSolutionSet`, `TauCeti.ratSUnitAbcTripleSet`,
  `TauCeti.ratSUnitSolutionEquivAbcTriple`,
  `TauCeti.isNondegenerateSolution_of_mem_ratSUnitSolutionSet`: rational `S`-unit solution set,
  coprime `abc` triple set, explicit equivalence, and two-term nondegeneracy
- `TauCeti.ratSUnitSwapEquiv`, `TauCeti.ratSUnitInvEquiv`, `TauCeti.ratSUnitCycleEquiv`,
  `TauCeti.ratSUnitCycleEquiv_iterate_three`, `TauCeti.ratSUnitSwapEquiv_inv_swap`,
  `TauCeti.ratSUnitSolutionEquivAbcTriple_swap`,
  `TauCeti.abs_ratSUnitSolutionEquivAbcTriple_inv`: anharmonic `S_3` involutions, `3`-cycle, braid
  relation, and induced permutations on `(u, v, w)`
- `TauCeti.mulHeight₁_fst_and_snd_of_mem_ratSUnitSolutionSet`,
  `TauCeti.mulHeight₁_snd_of_mem_ratSUnitSolutionSet`,
  `TauCeti.max_mulHeight₁_of_mem_ratSUnitSolutionSet`,
  `TauCeti.max_mulHeight₁_ratSUnitSwapEquiv`, `TauCeti.max_mulHeight₁_ratSUnitInvEquiv`,
  `TauCeti.max_mulHeight₁_le_two_mul_min_of_mem_ratSUnitSolutionSet`,
  `TauCeti.exists_mem_orbit_simplex_of_ratSUnitSolutionSet`: multiplicative Weil height formulas,
  `S_3`-invariance, factor-of-`2` height comparison, and simplex orbit normalization
- `TauCeti.ratSUnitAbcTripleSet_empty`, `TauCeti.ratSUnitSolutionSet_empty`,
  `TauCeti.mem_factoredNumbers_singleton_two_iff`,
  `TauCeti.ratSUnitAbcTripleSet_singleton_two`, `TauCeti.ratSUnitSolutionSet_singleton_two`,
  `TauCeti.card_ratSUnitAbcTripleSet_singleton_two`,
  `TauCeti.card_ratSUnitSolutionSet_singleton_two`,
  `TauCeti.ratSUnitSolutionSet_singleton_two_ssubset_two_three`: complete classifications for
  `S = ∅` and `S = {2}` and strict `{2} ⊂ {2, 3}` separation witnesses
-/

@[expose] public section

open IsDedekindDomain NumberField Rat.HeightOneSpectrum

namespace TauCeti

/-! ### Rational `S`-Unit Solution Set and Coprime `abc` Triple Equivalence -/

section SolutionAndTripleSets

/-- The set `𝓤(S)` of solutions `(x, y) ∈ ℚˣ × ℚˣ` of the two-term rational `S`-unit equation
`(x : ℚ) + y = 1` with both coordinates lying in the rational `S`-unit subgroup
`Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ`. -/
def ratSUnitSolutionSet (S : Finset ℕ) : Set (ℚˣ × ℚˣ) :=
  {p : ℚˣ × ℚˣ |
    p.1 ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ ∧
      p.2 ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ ∧
      (p.1 : ℚ) + p.2 = 1}

/-- Explicit set-builder definition of `TauCeti.ratSUnitSolutionSet`. -/
theorem ratSUnitSolutionSet_def (S : Finset ℕ) :
    ratSUnitSolutionSet S =
      {p : ℚˣ × ℚˣ |
        p.1 ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ ∧
          p.2 ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ ∧
          (p.1 : ℚ) + p.2 = 1} := rfl

/-- Membership characterization for `TauCeti.ratSUnitSolutionSet`. -/
@[simp, grind =]
theorem mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ} :
    p ∈ ratSUnitSolutionSet S ↔
      p.1 ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ ∧
        p.2 ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ ∧
        (p.1 : ℚ) + p.2 = 1 := Iff.rfl

/-- Enlarging the finite support `S ⊆ T` enlarges `ratSUnitSolutionSet`. -/
@[gcongr]
theorem ratSUnitSolutionSet_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    ratSUnitSolutionSet S ⊆ ratSUnitSolutionSet T := fun _ hp ↦
  ⟨Set.unit_mono ℚ (fun _ hv ↦ hST hv) hp.1,
    Set.unit_mono ℚ (fun _ hv ↦ hST hv) hp.2.1, hp.2.2⟩

/-- For `p ∈ ratSUnitSolutionSet S`, `(p.2 : ℚ) = 1 - p.1`. -/
theorem snd_eq_one_sub_fst_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) : (p.2 : ℚ) = 1 - p.1 :=
  eq_sub_of_add_eq' hp.2.2

/-- The first coordinate of any `p ∈ ratSUnitSolutionSet S` is distinct from `1`. -/
theorem fst_ne_one_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) : (p.1 : ℚ) ≠ 1 := fun h1 ↦
  p.2.ne_zero (add_eq_left.mp (h1 ▸ hp.2.2))

/-- The second coordinate of any `p ∈ ratSUnitSolutionSet S` is distinct from `1`. -/
theorem snd_ne_one_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) : (p.2 : ℚ) ≠ 1 := fun h1 ↦
  p.1.ne_zero (add_eq_right.mp (h1 ▸ hp.2.2))

/-- Both coordinates of any `p ∈ ratSUnitSolutionSet S` have the same reduced denominator. -/
theorem den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) : (p.2 : ℚ).den = (p.1 : ℚ).den := by
  rw [snd_eq_one_sub_fst_of_mem_ratSUnitSolutionSet hp]; simp

/-- For `p ∈ ratSUnitSolutionSet S`, the reduced numerators sum to the common denominator. -/
theorem num_add_num_eq_den_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    (p.1 : ℚ).num + (p.2 : ℚ).num = ((p.1 : ℚ).den : ℤ) := by
  rw [snd_eq_one_sub_fst_of_mem_ratSUnitSolutionSet hp, Rat.num_one_sub]; omega

/-- Every rational `S`-unit solution `p ∈ ratSUnitSolutionSet S` defines a nondegenerate two-term
solution of `1 · x + 1 · y = 1` over `ℚ`. -/
theorem isNondegenerateSolution_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    IsNondegenerateSolution ![1, 1] ![(p.1 : ℚ), (p.2 : ℚ)] := by
  rw [isNondegenerateSolution_fin_two_iff]; simp [hp.2.2]

/-- The set of reduced coprime integer `abc` triples `(u, v, w) ∈ ℤ × ℤ × ℤ` supported on `S`,
defined by `u + v = w`, `0 < w`, `IsCoprime u v`, and `|u|, |v|, |w| ∈ Nat.factoredNumbers S`. -/
def ratSUnitAbcTripleSet (S : Finset ℕ) : Set (ℤ × ℤ × ℤ) :=
  {t : ℤ × ℤ × ℤ |
    t.1 + t.2.1 = t.2.2 ∧ 0 < t.2.2 ∧ IsCoprime t.1 t.2.1 ∧
      t.1.natAbs ∈ Nat.factoredNumbers S ∧ t.2.1.natAbs ∈ Nat.factoredNumbers S ∧
      t.2.2.natAbs ∈ Nat.factoredNumbers S}

/-- Explicit set-builder definition of `TauCeti.ratSUnitAbcTripleSet`. -/
theorem ratSUnitAbcTripleSet_def (S : Finset ℕ) :
    ratSUnitAbcTripleSet S =
      {t : ℤ × ℤ × ℤ |
        t.1 + t.2.1 = t.2.2 ∧ 0 < t.2.2 ∧ IsCoprime t.1 t.2.1 ∧
          t.1.natAbs ∈ Nat.factoredNumbers S ∧ t.2.1.natAbs ∈ Nat.factoredNumbers S ∧
          t.2.2.natAbs ∈ Nat.factoredNumbers S} := rfl

/-- Membership characterization for `TauCeti.ratSUnitAbcTripleSet`. -/
@[simp, grind =]
theorem mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ ratSUnitAbcTripleSet S ↔
      t.1 + t.2.1 = t.2.2 ∧ 0 < t.2.2 ∧ IsCoprime t.1 t.2.1 ∧
        t.1.natAbs ∈ Nat.factoredNumbers S ∧ t.2.1.natAbs ∈ Nat.factoredNumbers S ∧
        t.2.2.natAbs ∈ Nat.factoredNumbers S := Iff.rfl

/-- Enlarging the finite support `S ⊆ T` enlarges `ratSUnitAbcTripleSet`. -/
@[gcongr]
theorem ratSUnitAbcTripleSet_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    ratSUnitAbcTripleSet S ⊆ ratSUnitAbcTripleSet T := fun _ ht ↦
  ⟨ht.1, ht.2.1, ht.2.2.1, Nat.factoredNumbers_mono hST ht.2.2.2.1,
    Nat.factoredNumbers_mono hST ht.2.2.2.2.1, Nat.factoredNumbers_mono hST ht.2.2.2.2.2⟩

/-- In any `t = (u, v, w) ∈ ratSUnitAbcTripleSet S`, `u` and `w` are coprime. -/
theorem isCoprime_fst_thd_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : IsCoprime t.1 t.2.2 := by
  rw [← ht.1]; simpa [add_comm] using ht.2.2.1.add_mul_left_right 1

/-- In any `t = (u, v, w) ∈ ratSUnitAbcTripleSet S`, `v` and `w` are coprime. -/
theorem isCoprime_snd_thd_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : IsCoprime t.2.1 t.2.2 := by
  rw [← ht.1]; simpa using ht.2.2.1.symm.add_mul_left_right 1

/-- The first entry `u` of any `t ∈ ratSUnitAbcTripleSet S` is nonzero. -/
theorem fst_ne_zero_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : t.1 ≠ 0 :=
  Int.natAbs_ne_zero.mp (Nat.ne_zero_of_mem_factoredNumbers ht.2.2.2.1)

/-- The second entry `v` of any `t ∈ ratSUnitAbcTripleSet S` is nonzero. -/
theorem snd_ne_zero_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : t.2.1 ≠ 0 :=
  Int.natAbs_ne_zero.mp (Nat.ne_zero_of_mem_factoredNumbers ht.2.2.2.2.1)

/-- The third entry `w` of any `t ∈ ratSUnitAbcTripleSet S` is nonzero. -/
theorem thd_ne_zero_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : t.2.2 ≠ 0 := ht.2.1.ne'

/-- For `t = (u, v, w) ∈ ratSUnitAbcTripleSet S`, the quotient `(u : ℚ) / w` is nonzero. -/
theorem fst_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : (t.1 : ℚ) / t.2.2 ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr (fst_ne_zero_of_mem_ratSUnitAbcTripleSet ht))
    (Int.cast_ne_zero.mpr (thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht))

/-- For `t = (u, v, w) ∈ ratSUnitAbcTripleSet S`, the quotient `(v : ℚ) / w` is nonzero. -/
theorem snd_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) : (t.2.1 : ℚ) / t.2.2 ≠ 0 :=
  div_ne_zero (Int.cast_ne_zero.mpr (snd_ne_zero_of_mem_ratSUnitAbcTripleSet ht))
    (Int.cast_ne_zero.mpr (thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht))

/-- Reconstructing `(u / w, v / w)` from `t = (u, v, w) ∈ ratSUnitAbcTripleSet S` produces a
member of `ratSUnitSolutionSet S`. -/
theorem mk0_div_mem_ratSUnitSolutionSet_of_mem_ratSUnitAbcTripleSet {S : Finset ℕ}
    {t : ℤ × ℤ × ℤ} (ht : t ∈ ratSUnitAbcTripleSet S) :
    (Units.mk0 ((t.1 : ℚ) / t.2.2) (fst_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht),
      Units.mk0 ((t.2.1 : ℚ) / t.2.2) (snd_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht)) ∈
        ratSUnitSolutionSet S := by
  have hw : 0 < t.2.2 := ht.2.1
  have hw0 : (t.2.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hw.ne'
  have huw := Int.isCoprime_iff_nat_coprime.mp (isCoprime_fst_thd_of_mem_ratSUnitAbcTripleSet ht)
  have hvw := Int.isCoprime_iff_nat_coprime.mp (isCoprime_snd_thd_of_mem_ratSUnitAbcTripleSet ht)
  have hmem (a : ℤ) (ha : Nat.Coprime a.natAbs t.2.2.natAbs)
      (haS : a.natAbs ∈ Nat.factoredNumbers S) (hne : (a : ℚ) / t.2.2 ≠ 0) :
      Units.mk0 ((a : ℚ) / t.2.2) hne ∈
        Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ := by
    refine mem_sUnits_rat_iff_num_den.mpr ⟨?_, ?_⟩
    · rwa [Units.val_mk0, Rat.num_div_eq_of_coprime hw ha]
    · rw [Units.val_mk0, ← Int.natAbs_natCast (((a : ℚ) / t.2.2).den),
        Rat.den_div_eq_of_coprime hw ha]
      exact ht.2.2.2.2.2
  refine ⟨hmem t.1 huw ht.2.2.2.1 (fst_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht),
    hmem t.2.1 hvw ht.2.2.2.2.1 (snd_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet ht), ?_⟩
  rw [Units.val_mk0, Units.val_mk0, ← add_div, ← Int.cast_add, ht.1, div_self hw0]

/-- `Set.BijOn` bridge identifying `TauCeti.ratSUnitSolutionSet S` with
`TauCeti.ratSUnitAbcTripleSet S` via `TauCeti.bijOn_num_num_den_of_add_eq_one`. -/
theorem bijOn_ratSUnitSolutionSet_ratSUnitAbcTripleSet (S : Finset ℕ) :
    Set.BijOn (fun p : ℚˣ × ℚˣ ↦ ((p.1 : ℚ).num, (p.2 : ℚ).num, ((p.1 : ℚ).den : ℤ)))
      (ratSUnitSolutionSet S) (ratSUnitAbcTripleSet S) :=
  bijOn_num_num_den_of_add_eq_one

/-- Explicit equivalence between rational `S`-unit solutions `(x, y) ∈ ratSUnitSolutionSet S` and
reduced coprime integer `abc` triples `(u, v, w) ∈ ratSUnitAbcTripleSet S`, sending `(x, y)` to
`(num x, num y, den x)` and `(u, v, w)` to `(u / w, v / w)` without invoking choice. -/
def ratSUnitSolutionEquivAbcTriple (S : Finset ℕ) :
    ratSUnitSolutionSet S ≃ ratSUnitAbcTripleSet S where
  toFun p := ⟨((p.val.1 : ℚ).num, (p.val.2 : ℚ).num, ((p.val.1 : ℚ).den : ℤ)),
    bijOn_num_num_den_of_add_eq_one.mapsTo p.property⟩
  invFun t := ⟨(Units.mk0 ((t.val.1 : ℚ) / t.val.2.2)
      (fst_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet t.property),
    Units.mk0 ((t.val.2.1 : ℚ) / t.val.2.2)
      (snd_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet t.property)),
    mk0_div_mem_ratSUnitSolutionSet_of_mem_ratSUnitAbcTripleSet t.property⟩
  left_inv p := Subtype.ext (Prod.ext (Units.ext (by simp [Rat.num_div_den]))
    (Units.ext (by simp [← den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet p.property,
      Rat.num_div_den])))
  right_inv t := by
    have hw : 0 < t.val.2.2 := t.property.2.1
    have huw :=
      Int.isCoprime_iff_nat_coprime.mp (isCoprime_fst_thd_of_mem_ratSUnitAbcTripleSet t.property)
    have hvw :=
      Int.isCoprime_iff_nat_coprime.mp (isCoprime_snd_thd_of_mem_ratSUnitAbcTripleSet t.property)
    refine Subtype.ext ?_
    simp only [Units.val_mk0, Rat.num_div_eq_of_coprime hw huw, Rat.num_div_eq_of_coprime hw hvw,
      Rat.den_div_eq_of_coprime hw huw]

/-- Forward evaluation of `TauCeti.ratSUnitSolutionEquivAbcTriple` on a rational `S`-unit
solution. -/
@[simp]
theorem ratSUnitSolutionEquivAbcTriple_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitSolutionEquivAbcTriple S p : ℤ × ℤ × ℤ) =
      ((p.val.1 : ℚ).num, (p.val.2 : ℚ).num, ((p.val.1 : ℚ).den : ℤ)) := rfl

/-- Inverse evaluation of `TauCeti.ratSUnitSolutionEquivAbcTriple` on a coprime `abc` triple. -/
@[simp]
theorem ratSUnitSolutionEquivAbcTriple_symm_apply (S : Finset ℕ) (t : ratSUnitAbcTripleSet S) :
    ((ratSUnitSolutionEquivAbcTriple S).symm t : ℚˣ × ℚˣ) =
      (Units.mk0 ((t.val.1 : ℚ) / t.val.2.2)
          (fst_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet t.property),
        Units.mk0 ((t.val.2.1 : ℚ) / t.val.2.2)
          (snd_div_thd_ne_zero_of_mem_ratSUnitAbcTripleSet t.property)) := rfl

/-- Rational evaluation of the first coordinate of `(ratSUnitSolutionEquivAbcTriple S).symm t`. -/
theorem coe_fst_ratSUnitSolutionEquivAbcTriple_symm (S : Finset ℕ) (t : ratSUnitAbcTripleSet S) :
    (((ratSUnitSolutionEquivAbcTriple S).symm t).val.1 : ℚ) = (t.val.1 : ℚ) / t.val.2.2 := rfl

/-- Rational evaluation of the second coordinate of `(ratSUnitSolutionEquivAbcTriple S).symm t`. -/
theorem coe_snd_ratSUnitSolutionEquivAbcTriple_symm (S : Finset ℕ) (t : ratSUnitAbcTripleSet S) :
    (((ratSUnitSolutionEquivAbcTriple S).symm t).val.2 : ℚ) = (t.val.2.1 : ℚ) / t.val.2.2 := rfl

/-- The cardinality of `ratSUnitSolutionSet S` agrees with that of `ratSUnitAbcTripleSet S`. -/
theorem card_ratSUnitSolutionSet (S : Finset ℕ) :
    Nat.card (ratSUnitSolutionSet S) = Nat.card (ratSUnitAbcTripleSet S) :=
  Nat.card_congr (ratSUnitSolutionEquivAbcTriple S)

end SolutionAndTripleSets

/-! ### Anharmonic `S_3` Action on Rational `S`-Unit Solutions -/

section AnharmonicAction

private theorem neg_one_mem_sUnits_rat (S : Finset ℕ) :
    (-1 : ℚˣ) ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ :=
  (mem_sUnits_rat_iff_forall_padicValRat_eq_zero (S := (S : Set ℕ))).mpr fun _ _ _ ↦ by simp

private theorem neg_mem_sUnits_rat {S : Finset ℕ} {x : ℚˣ}
    (hx : x ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ) :
    -x ∈ Set.unit {v : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv v : ℕ) ∈ S} ℚ := by
  simpa using Subgroup.mul_mem _ (neg_one_mem_sUnits_rat S) hx

/-- Swapping coordinates preserves `ratSUnitSolutionSet S`. -/
theorem swap_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) : (p.2, p.1) ∈ ratSUnitSolutionSet S :=
  ⟨hp.2.1, hp.1, (add_comm (p.2 : ℚ) p.1).trans hp.2.2⟩

/-- Applying the anharmonic inversion `(x, y) ↦ (x⁻¹, -y * x⁻¹)` preserves
`ratSUnitSolutionSet S`. -/
theorem inv_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    (p.1⁻¹, -p.2 * p.1⁻¹) ∈ ratSUnitSolutionSet S := by
  refine ⟨Subgroup.inv_mem _ hp.1,
    Subgroup.mul_mem _ (neg_mem_sUnits_rat hp.2.1) (Subgroup.inv_mem _ hp.1), ?_⟩
  have hx0 : (p.1 : ℚ) ≠ 0 := p.1.ne_zero
  have hxy : (p.1 : ℚ) + p.2 = 1 := hp.2.2
  push_cast; field_simp; linarith

/-- The anharmonic coordinate-swap involution `τ(x, y) = (y, x)` on `ratSUnitSolutionSet S`. -/
def ratSUnitSwapEquiv (S : Finset ℕ) :
    ratSUnitSolutionSet S ≃ ratSUnitSolutionSet S where
  toFun p := ⟨(p.val.2, p.val.1), swap_mem_ratSUnitSolutionSet p.property⟩
  invFun p := ⟨(p.val.2, p.val.1), swap_mem_ratSUnitSolutionSet p.property⟩
  left_inv _ := Subtype.ext (Prod.ext rfl rfl)
  right_inv _ := Subtype.ext (Prod.ext rfl rfl)

/-- Explicit definition of `TauCeti.ratSUnitSwapEquiv`. -/
theorem ratSUnitSwapEquiv_def (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ratSUnitSwapEquiv S p = ⟨(p.val.2, p.val.1), swap_mem_ratSUnitSolutionSet p.property⟩ := rfl

/-- Underlying pair formula for `TauCeti.ratSUnitSwapEquiv`. -/
@[simp]
theorem ratSUnitSwapEquiv_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitSwapEquiv S p : ℚˣ × ℚˣ) = (p.val.2, p.val.1) := rfl

/-- `TauCeti.ratSUnitSwapEquiv S` is its own inverse equivalence. -/
@[simp]
theorem ratSUnitSwapEquiv_symm (S : Finset ℕ) :
    (ratSUnitSwapEquiv S).symm = ratSUnitSwapEquiv S := rfl

/-- Applying `TauCeti.ratSUnitSwapEquiv S` twice returns the original solution. -/
@[simp]
theorem ratSUnitSwapEquiv_apply_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ratSUnitSwapEquiv S (ratSUnitSwapEquiv S p) = p :=
  (ratSUnitSwapEquiv S).left_inv p

/-- `TauCeti.ratSUnitSwapEquiv S` is an involution on `ratSUnitSolutionSet S`. -/
theorem ratSUnitSwapEquiv_involutive (S : Finset ℕ) :
    Function.Involutive (ratSUnitSwapEquiv S) := ratSUnitSwapEquiv_apply_apply S

/-- Under `ratSUnitSolutionEquivAbcTriple S`, `ratSUnitSwapEquiv S` maps `(u, v, w)` to
`(v, u, w)`. -/
theorem ratSUnitSolutionEquivAbcTriple_swap (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitSolutionEquivAbcTriple S (ratSUnitSwapEquiv S p) : ℤ × ℤ × ℤ) =
      ((ratSUnitSolutionEquivAbcTriple S p).val.2.1,
        (ratSUnitSolutionEquivAbcTriple S p).val.1,
        (ratSUnitSolutionEquivAbcTriple S p).val.2.2) := by
  simp [den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet p.property]

/-- The anharmonic inversion involution `ι(x, y) = (x⁻¹, -y * x⁻¹)` on `ratSUnitSolutionSet S`. -/
def ratSUnitInvEquiv (S : Finset ℕ) :
    ratSUnitSolutionSet S ≃ ratSUnitSolutionSet S where
  toFun p := ⟨(p.val.1⁻¹, -p.val.2 * p.val.1⁻¹), inv_mem_ratSUnitSolutionSet p.property⟩
  invFun p := ⟨(p.val.1⁻¹, -p.val.2 * p.val.1⁻¹), inv_mem_ratSUnitSolutionSet p.property⟩
  left_inv p := Subtype.ext (Prod.ext (inv_inv p.val.1)
    (Units.ext (by have := p.val.1.ne_zero; push_cast; field_simp)))
  right_inv p := Subtype.ext (Prod.ext (inv_inv p.val.1)
    (Units.ext (by have := p.val.1.ne_zero; push_cast; field_simp)))

/-- Explicit definition of `TauCeti.ratSUnitInvEquiv`. -/
theorem ratSUnitInvEquiv_def (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ratSUnitInvEquiv S p =
      ⟨(p.val.1⁻¹, -p.val.2 * p.val.1⁻¹), inv_mem_ratSUnitSolutionSet p.property⟩ := rfl

/-- Underlying pair formula for `TauCeti.ratSUnitInvEquiv`. -/
@[simp]
theorem ratSUnitInvEquiv_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitInvEquiv S p : ℚˣ × ℚˣ) = (p.val.1⁻¹, -p.val.2 * p.val.1⁻¹) := rfl

/-- `TauCeti.ratSUnitInvEquiv S` is its own inverse equivalence. -/
@[simp]
theorem ratSUnitInvEquiv_symm (S : Finset ℕ) :
    (ratSUnitInvEquiv S).symm = ratSUnitInvEquiv S := rfl

/-- Applying `TauCeti.ratSUnitInvEquiv S` twice returns the original solution. -/
@[simp]
theorem ratSUnitInvEquiv_apply_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ratSUnitInvEquiv S (ratSUnitInvEquiv S p) = p :=
  (ratSUnitInvEquiv S).left_inv p

/-- `TauCeti.ratSUnitInvEquiv S` is an involution on `ratSUnitSolutionSet S`. -/
theorem ratSUnitInvEquiv_involutive (S : Finset ℕ) :
    Function.Involutive (ratSUnitInvEquiv S) := ratSUnitInvEquiv_apply_apply S

/-- Under `ratSUnitInvEquiv S`, the absolute-value triple `(|u|, |v|, w)` of a solution transforms
as `(|u'|, |v'|, w') = (w, |v|, |u|)`. -/
theorem abs_ratSUnitSolutionEquivAbcTriple_inv (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (|(ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.1|,
      |(ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.2.1|,
      (ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.2.2) =
      ((ratSUnitSolutionEquivAbcTriple S p).val.2.2,
        |(ratSUnitSolutionEquivAbcTriple S p).val.2.1|,
        |(ratSUnitSolutionEquivAbcTriple S p).val.1|) := by
  rcases p with ⟨⟨x, y⟩, hp⟩
  have hx0 : (x : ℚ) ≠ 0 := x.ne_zero
  have hxnum0 : ((x : ℚ).num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (Rat.num_ne_zero.mpr hx0)
  have hden_inv : ((x : ℚ)⁻¹).den = (x : ℚ).num.natAbs := Rat.den_inv_of_ne_zero hx0
  have hden_snd : ((-y * x⁻¹ : ℚˣ) : ℚ).den = ((x : ℚ)⁻¹).den := by
    simpa using den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet (inv_mem_ratSUnitSolutionSet hp)
  have hy_den : (y : ℚ).den = (x : ℚ).den := den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet hp
  have hx_abs : |(x : ℚ)| = |((x : ℚ).num : ℚ)| / ((x : ℚ).den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den (x : ℚ)]
    rw [abs_div, Nat.abs_cast]
  have hy_abs : |(y : ℚ)| = |((y : ℚ).num : ℚ)| / ((x : ℚ).den : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den (y : ℚ)]
    rw [hy_den, abs_div, Nat.abs_cast]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [ratSUnitSolutionEquivAbcTriple_apply, ratSUnitInvEquiv_apply,
      Units.val_inv_eq_inv_val]
    rw [← Int.cast_inj (α := ℚ), Int.cast_abs, Int.cast_natCast, ← Rat.mul_den_eq_num,
      abs_mul, abs_inv, hden_inv, Nat.cast_natAbs, Int.cast_abs, abs_abs, hx_abs]
    field_simp [abs_ne_zero.mpr hxnum0]
  · simp only [ratSUnitSolutionEquivAbcTriple_apply, ratSUnitInvEquiv_apply]
    rw [← Int.cast_inj (α := ℚ), Int.cast_abs, Int.cast_abs, ← Rat.mul_den_eq_num, hden_snd,
      hden_inv]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, abs_mul, abs_mul, abs_neg, abs_inv, abs_abs, hx_abs, hy_abs]
    field_simp [abs_ne_zero.mpr hxnum0]
  · simp only [ratSUnitSolutionEquivAbcTriple_apply, ratSUnitInvEquiv_apply,
      Units.val_inv_eq_inv_val]
    rw [hden_inv, Int.natCast_natAbs]

/-- Natural-number `natAbs` form of `abs_ratSUnitSolutionEquivAbcTriple_inv`: `ratSUnitInvEquiv S`
sends `(|u|, |v|, |w|)` to `(|w|, |v|, |u|)`. -/
theorem natAbs_ratSUnitSolutionEquivAbcTriple_inv (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ((ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.1.natAbs,
      (ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.2.1.natAbs,
      (ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.2.2.natAbs) =
      ((ratSUnitSolutionEquivAbcTriple S p).val.2.2.natAbs,
        (ratSUnitSolutionEquivAbcTriple S p).val.2.1.natAbs,
        (ratSUnitSolutionEquivAbcTriple S p).val.1.natAbs) := by
  have h := abs_ratSUnitSolutionEquivAbcTriple_inv S p
  simp only [Prod.mk.injEq] at h ⊢
  have hw := (ratSUnitSolutionEquivAbcTriple S p).property.2.1.le
  have hw' := (ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).property.2.1.le
  exact ⟨by rw [← Int.ofNat_inj, Int.natCast_natAbs, h.1, Int.natAbs_of_nonneg hw],
    by rw [← Int.ofNat_inj, Int.natCast_natAbs, h.2.1, Int.natCast_natAbs],
    by rw [← Int.ofNat_inj, Int.natAbs_of_nonneg hw', h.2.2, Int.natCast_natAbs]⟩

/-- The order-`3` anharmonic cycle `σ := τ ∘ ι` on `ratSUnitSolutionSet S`, given on coordinates
by `(x, y) ↦ (-y * x⁻¹, x⁻¹)`. -/
def ratSUnitCycleEquiv (S : Finset ℕ) : ratSUnitSolutionSet S ≃ ratSUnitSolutionSet S :=
  (ratSUnitInvEquiv S).trans (ratSUnitSwapEquiv S)

/-- Explicit definition of `TauCeti.ratSUnitCycleEquiv`. -/
theorem ratSUnitCycleEquiv_def (S : Finset ℕ) :
    ratSUnitCycleEquiv S = (ratSUnitInvEquiv S).trans (ratSUnitSwapEquiv S) := rfl

/-- Forward evaluation of `TauCeti.ratSUnitCycleEquiv` on underlying pairs. -/
@[simp]
theorem ratSUnitCycleEquiv_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitCycleEquiv S p : ℚˣ × ℚˣ) = (-p.val.2 * p.val.1⁻¹, p.val.1⁻¹) := rfl

/-- Inverse evaluation of `TauCeti.ratSUnitCycleEquiv` on underlying pairs. -/
@[simp]
theorem ratSUnitCycleEquiv_symm_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ((ratSUnitCycleEquiv S).symm p : ℚˣ × ℚˣ) = (p.val.2⁻¹, -p.val.1 * p.val.2⁻¹) := rfl

/-- Applying `ratSUnitCycleEquiv S` twice sends `(x, y)` to `(y⁻¹, -x * y⁻¹)`. -/
theorem ratSUnitCycleEquiv_apply_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitCycleEquiv S (ratSUnitCycleEquiv S p) : ℚˣ × ℚˣ) =
      (p.val.2⁻¹, -p.val.1 * p.val.2⁻¹) := by
  have hx0 : (p.val.1 : ℚ) ≠ 0 := p.val.1.ne_zero
  have hy0 : (p.val.2 : ℚ) ≠ 0 := p.val.2.ne_zero
  refine Prod.ext (Units.ext ?_) (Units.ext ?_) <;>
    · simp only [ratSUnitCycleEquiv_apply]; push_cast; field_simp

/-- Applying `ratSUnitCycleEquiv S` three times is the identity on `ratSUnitSolutionSet S`. -/
theorem ratSUnitCycleEquiv_apply_apply_apply (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ratSUnitCycleEquiv S (ratSUnitCycleEquiv S (ratSUnitCycleEquiv S p)) = p := by
  have hx0 : (p.val.1 : ℚ) ≠ 0 := p.val.1.ne_zero
  have hy0 : (p.val.2 : ℚ) ≠ 0 := p.val.2.ne_zero
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;>
    · simp only [ratSUnitCycleEquiv_apply]; push_cast; field_simp

/-- The anharmonic `3`-cycle `TauCeti.ratSUnitCycleEquiv S` satisfies `σ^[3] p = p`. -/
@[simp]
theorem ratSUnitCycleEquiv_iterate_three (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    (ratSUnitCycleEquiv S)^[3] p = p :=
  ratSUnitCycleEquiv_apply_apply_apply S p

/-- Symmetric-group braid relation `τ ∘ ι ∘ τ = ι ∘ τ ∘ ι` for the anharmonic involutions on
`ratSUnitSolutionSet S`. -/
theorem ratSUnitSwapEquiv_inv_swap (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    ratSUnitSwapEquiv S (ratSUnitInvEquiv S (ratSUnitSwapEquiv S p)) =
      ratSUnitInvEquiv S (ratSUnitSwapEquiv S (ratSUnitInvEquiv S p)) := by
  have hx0 : (p.val.1 : ℚ) ≠ 0 := p.val.1.ne_zero
  have hy0 : (p.val.2 : ℚ) ≠ 0 := p.val.2.ne_zero
  refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_)) <;>
    · simp only [ratSUnitSwapEquiv_apply, ratSUnitInvEquiv_apply]; push_cast; field_simp

end AnharmonicAction

/-! ### Multiplicative Weil Heights, Symmetry Invariance, and Comparison Bounds -/

section WeilHeights

private theorem mulHeight₁_rat_eq_max_abs_num_den (q : ℚ) :
    Height.mulHeight₁ q = max |(q.num : ℝ)| ((q.den : ℤ) : ℝ) := by
  rw [Rat.mulHeight₁_eq_max, Nat.cast_max, Nat.cast_natAbs, Int.cast_abs, Int.cast_natCast]

/-- For `p ∈ ratSUnitSolutionSet S`, `Height.mulHeight₁ p.2 = max |(p.2 : ℚ).num| (p.1 : ℚ).den`. -/
theorem mulHeight₁_snd_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    Height.mulHeight₁ (p.2 : ℚ) = max |((p.2 : ℚ).num : ℝ)| (((p.1 : ℚ).den : ℤ) : ℝ) := by
  rw [mulHeight₁_rat_eq_max_abs_num_den, den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet hp]

/-- Simultaneous multiplicative Weil height formulas `H(x) = max |u| w` and `H(y) = max |v| w`
for any `p = (x, y) ∈ ratSUnitSolutionSet S` with `(u, v, w) = (num x, num y, den x)`. -/
theorem mulHeight₁_fst_and_snd_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    Height.mulHeight₁ (p.1 : ℚ) = max |((p.1 : ℚ).num : ℝ)| (((p.1 : ℚ).den : ℤ) : ℝ) ∧
      Height.mulHeight₁ (p.2 : ℚ) = max |((p.2 : ℚ).num : ℝ)| (((p.1 : ℚ).den : ℤ) : ℝ) :=
  ⟨mulHeight₁_rat_eq_max_abs_num_den (p.1 : ℚ), mulHeight₁_snd_of_mem_ratSUnitSolutionSet hp⟩

/-- For `p : ratSUnitSolutionSet S` with `(u, v, w) = ratSUnitSolutionEquivAbcTriple S p`,
`Height.mulHeight₁ p.1.1 = max |u| w`. -/
theorem mulHeight₁_fst_ratSUnitSolutionSet {S : Finset ℕ} (p : ratSUnitSolutionSet S) :
    Height.mulHeight₁ (p.val.1 : ℚ) =
      max |((ratSUnitSolutionEquivAbcTriple S p).val.1 : ℝ)|
        ((ratSUnitSolutionEquivAbcTriple S p).val.2.2 : ℝ) :=
  mulHeight₁_rat_eq_max_abs_num_den (p.val.1 : ℚ)

/-- For `p : ratSUnitSolutionSet S` with `(u, v, w) = ratSUnitSolutionEquivAbcTriple S p`,
`Height.mulHeight₁ p.1.2 = max |v| w`. -/
theorem mulHeight₁_snd_ratSUnitSolutionSet {S : Finset ℕ} (p : ratSUnitSolutionSet S) :
    Height.mulHeight₁ (p.val.2 : ℚ) =
      max |((ratSUnitSolutionEquivAbcTriple S p).val.2.1 : ℝ)|
        ((ratSUnitSolutionEquivAbcTriple S p).val.2.2 : ℝ) :=
  mulHeight₁_snd_of_mem_ratSUnitSolutionSet p.property

/-- For any `p = (x, y) ∈ ratSUnitSolutionSet S`, `max (H x) (H y) = max (max |u| |v|) w`. -/
theorem max_mulHeight₁_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ (p.1 : ℚ)) (Height.mulHeight₁ (p.2 : ℚ)) =
      max (max |((p.1 : ℚ).num : ℝ)| |((p.2 : ℚ).num : ℝ)|) (((p.1 : ℚ).den : ℤ) : ℝ) := by
  rw [mulHeight₁_rat_eq_max_abs_num_den (p.1 : ℚ), mulHeight₁_snd_of_mem_ratSUnitSolutionSet hp,
    max_max_max_comm, max_self]

/-- Subtype form of `max_mulHeight₁_of_mem_ratSUnitSolutionSet`. -/
theorem max_mulHeight₁_ratSUnitSolutionSet {S : Finset ℕ} (p : ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ (p.val.1 : ℚ)) (Height.mulHeight₁ (p.val.2 : ℚ)) =
      max (max |((ratSUnitSolutionEquivAbcTriple S p).val.1 : ℝ)|
        |((ratSUnitSolutionEquivAbcTriple S p).val.2.1 : ℝ)|)
        ((ratSUnitSolutionEquivAbcTriple S p).val.2.2 : ℝ) :=
  max_mulHeight₁_of_mem_ratSUnitSolutionSet p.property

/-- The maximum coordinate height `max (H x) (H y)` is invariant under `ratSUnitSwapEquiv S`. -/
theorem max_mulHeight₁_ratSUnitSwapEquiv (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ ((ratSUnitSwapEquiv S p).val.1 : ℚ))
        (Height.mulHeight₁ ((ratSUnitSwapEquiv S p).val.2 : ℚ)) =
      max (Height.mulHeight₁ (p.val.1 : ℚ)) (Height.mulHeight₁ (p.val.2 : ℚ)) := by simp [max_comm]

/-- The maximum coordinate height `max (H x) (H y)` is invariant under `ratSUnitInvEquiv S`. -/
theorem max_mulHeight₁_ratSUnitInvEquiv (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ ((ratSUnitInvEquiv S p).val.1 : ℚ))
        (Height.mulHeight₁ ((ratSUnitInvEquiv S p).val.2 : ℚ)) =
      max (Height.mulHeight₁ (p.val.1 : ℚ)) (Height.mulHeight₁ (p.val.2 : ℚ)) := by
  rw [max_mulHeight₁_ratSUnitSolutionSet (ratSUnitInvEquiv S p),
    max_mulHeight₁_ratSUnitSolutionSet p]
  have habs := abs_ratSUnitSolutionEquivAbcTriple_inv S p
  simp only [Prod.mk.injEq] at habs
  rw [show |((ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.1 : ℝ)| =
      ((ratSUnitSolutionEquivAbcTriple S p).val.2.2 : ℝ) by rw [← Int.cast_abs, habs.1],
    show |((ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.2.1 : ℝ)| =
      |((ratSUnitSolutionEquivAbcTriple S p).val.2.1 : ℝ)| by
      rw [← Int.cast_abs, habs.2.1, Int.cast_abs],
    show ((ratSUnitSolutionEquivAbcTriple S (ratSUnitInvEquiv S p)).val.2.2 : ℝ) =
      |((ratSUnitSolutionEquivAbcTriple S p).val.1 : ℝ)| by rw [habs.2.2, Int.cast_abs]]
  ac_rfl

/-- The maximum coordinate height `max (H x) (H y)` is invariant under `ratSUnitCycleEquiv S`. -/
theorem max_mulHeight₁_ratSUnitCycleEquiv (S : Finset ℕ) (p : ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ ((ratSUnitCycleEquiv S p).val.1 : ℚ))
        (Height.mulHeight₁ ((ratSUnitCycleEquiv S p).val.2 : ℚ)) =
      max (Height.mulHeight₁ (p.val.1 : ℚ)) (Height.mulHeight₁ (p.val.2 : ℚ)) := by
  change max (Height.mulHeight₁ ((ratSUnitSwapEquiv S (ratSUnitInvEquiv S p)).val.1 : ℚ))
      (Height.mulHeight₁ ((ratSUnitSwapEquiv S (ratSUnitInvEquiv S p)).val.2 : ℚ)) = _
  rw [max_mulHeight₁_ratSUnitSwapEquiv, max_mulHeight₁_ratSUnitInvEquiv]

/-- Two-sided Weil height comparison for rational `S`-unit solutions: for any
`p = (x, y) ∈ ratSUnitSolutionSet S`, `max (H x) (H y) ≤ 2 * min (H x) (H y)`. -/
theorem max_mulHeight₁_le_two_mul_min_of_mem_ratSUnitSolutionSet {S : Finset ℕ} {p : ℚˣ × ℚˣ}
    (hp : p ∈ ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ (p.1 : ℚ)) (Height.mulHeight₁ (p.2 : ℚ)) ≤
      2 * min (Height.mulHeight₁ (p.1 : ℚ)) (Height.mulHeight₁ (p.2 : ℚ)) := by
  have hsum : ((p.1 : ℚ).num : ℝ) + ((p.2 : ℚ).num : ℝ) = (((p.1 : ℚ).den : ℤ) : ℝ) := by
    exact_mod_cast num_add_num_eq_den_of_mem_ratSUnitSolutionSet hp
  have hw_nonneg : (0 : ℝ) ≤ (((p.1 : ℚ).den : ℤ) : ℝ) := by positivity
  set u : ℝ := ((p.1 : ℚ).num : ℝ)
  set v : ℝ := ((p.2 : ℚ).num : ℝ)
  set w : ℝ := (((p.1 : ℚ).den : ℤ) : ℝ)
  have hu_le : |u| ≤ w + |v| :=
    (show u = w - v by linarith) ▸ (abs_sub w v).trans (by rw [abs_of_nonneg hw_nonneg])
  have hv_le : |v| ≤ w + |u| :=
    (show v = w - u by linarith) ▸ (abs_sub w u).trans (by rw [abs_of_nonneg hw_nonneg])
  rw [mulHeight₁_rat_eq_max_abs_num_den (p.1 : ℚ), mulHeight₁_snd_of_mem_ratSUnitSolutionSet hp,
    mul_min_of_nonneg _ _ (by norm_num)]
  refine le_min (max_le (max_le ?_ ?_) (max_le ?_ ?_)) (max_le (max_le ?_ ?_) (max_le ?_ ?_)) <;>
    linarith [le_max_left |u| w, le_max_right |u| w, le_max_left |v| w, le_max_right |v| w]

/-- Subtype form of `max_mulHeight₁_le_two_mul_min_of_mem_ratSUnitSolutionSet`. -/
theorem max_mulHeight₁_le_two_mul_min_ratSUnitSolutionSet {S : Finset ℕ}
    (p : ratSUnitSolutionSet S) :
    max (Height.mulHeight₁ (p.val.1 : ℚ)) (Height.mulHeight₁ (p.val.2 : ℚ)) ≤
      2 * min (Height.mulHeight₁ (p.val.1 : ℚ)) (Height.mulHeight₁ (p.val.2 : ℚ)) :=
  max_mulHeight₁_le_two_mul_min_of_mem_ratSUnitSolutionSet p.property

end WeilHeights

/-! ### Simplex Normalization Along the Six-Element Anharmonic Orbit -/

section SimplexNormalization

private theorem exists_self_or_swap_simplex {S : Finset ℕ} (r : ratSUnitSolutionSet S)
    (h0 : 0 < (r.val.1 : ℚ)) (h1 : (r.val.1 : ℚ) < 1) :
    (0 < (r.val.1 : ℚ) ∧ (r.val.1 : ℚ) ≤ 1 / 2 ∧ 1 / 2 ≤ (r.val.2 : ℚ) ∧ (r.val.2 : ℚ) < 1) ∨
      (0 < ((ratSUnitSwapEquiv S r).val.1 : ℚ) ∧
        ((ratSUnitSwapEquiv S r).val.1 : ℚ) ≤ 1 / 2 ∧
        1 / 2 ≤ ((ratSUnitSwapEquiv S r).val.2 : ℚ) ∧
        ((ratSUnitSwapEquiv S r).val.2 : ℚ) < 1) := by
  have hsum : (r.val.1 : ℚ) + (r.val.2 : ℚ) = 1 := r.property.2.2
  rcases le_total (r.val.1 : ℚ) (r.val.2 : ℚ) with hle | hge
  · exact Or.inl ⟨h0, by linarith, by linarith, by linarith⟩
  · simp only [ratSUnitSwapEquiv_apply]
    exact Or.inr ⟨by linarith, by linarith, by linarith, h1⟩

/-- Every rational `S`-unit solution `p : ratSUnitSolutionSet S` can be carried by an element of
its six-element anharmonic orbit `{p, τ p, ι p, τ (ι p), ι (τ p), τ (ι (τ p))}` to a normalized
solution `q` satisfying `0 < x ≤ 1 / 2 ≤ y < 1`. -/
theorem exists_mem_orbit_simplex_of_ratSUnitSolutionSet (S : Finset ℕ)
    (p : ratSUnitSolutionSet S) :
    ∃ q ∈ ({p, ratSUnitSwapEquiv S p, ratSUnitInvEquiv S p,
        ratSUnitSwapEquiv S (ratSUnitInvEquiv S p),
        ratSUnitInvEquiv S (ratSUnitSwapEquiv S p),
        ratSUnitSwapEquiv S (ratSUnitInvEquiv S (ratSUnitSwapEquiv S p))} :
          Set (ratSUnitSolutionSet S)),
      0 < (q.val.1 : ℚ) ∧ (q.val.1 : ℚ) ≤ 1 / 2 ∧ 1 / 2 ≤ (q.val.2 : ℚ) ∧ (q.val.2 : ℚ) < 1 := by
  have hx0 : (p.val.1 : ℚ) ≠ 0 := p.val.1.ne_zero
  have hx1 : (p.val.1 : ℚ) ≠ 1 := fst_ne_one_of_mem_ratSUnitSolutionSet p.property
  have hsum : (p.val.1 : ℚ) + (p.val.2 : ℚ) = 1 := p.property.2.2
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · have hy_gt_one : 1 < (p.val.2 : ℚ) := by linarith
    have hr0 : 0 < ((ratSUnitInvEquiv S (ratSUnitSwapEquiv S p)).val.1 : ℚ) := by
      simp only [ratSUnitInvEquiv_apply, ratSUnitSwapEquiv_apply, Units.val_inv_eq_inv_val]
      positivity
    have hr1 : ((ratSUnitInvEquiv S (ratSUnitSwapEquiv S p)).val.1 : ℚ) < 1 := by
      simp only [ratSUnitInvEquiv_apply, ratSUnitSwapEquiv_apply, Units.val_inv_eq_inv_val]
      exact inv_lt_one_of_one_lt₀ hy_gt_one
    rcases exists_self_or_swap_simplex (ratSUnitInvEquiv S (ratSUnitSwapEquiv S p)) hr0 hr1 with
      h | h
    · exact ⟨ratSUnitInvEquiv S (ratSUnitSwapEquiv S p), by simp, h⟩
    · exact ⟨ratSUnitSwapEquiv S (ratSUnitInvEquiv S (ratSUnitSwapEquiv S p)), by simp, h⟩
  · rcases lt_or_gt_of_ne hx1 with hx_lt_one | hx_gt_one
    · rcases exists_self_or_swap_simplex p hx_pos hx_lt_one with h | h
      · exact ⟨p, by simp, h⟩
      · exact ⟨ratSUnitSwapEquiv S p, by simp, h⟩
    · have hr0 : 0 < ((ratSUnitInvEquiv S p).val.1 : ℚ) := by
        simp only [ratSUnitInvEquiv_apply, Units.val_inv_eq_inv_val]; positivity
      have hr1 : ((ratSUnitInvEquiv S p).val.1 : ℚ) < 1 := by
        simp only [ratSUnitInvEquiv_apply, Units.val_inv_eq_inv_val]
        exact inv_lt_one_of_one_lt₀ hx_gt_one
      rcases exists_self_or_swap_simplex (ratSUnitInvEquiv S p) hr0 hr1 with h | h
      · exact ⟨ratSUnitInvEquiv S p, by simp, h⟩
      · exact ⟨ratSUnitSwapEquiv S (ratSUnitInvEquiv S p), by simp, h⟩

end SimplexNormalization

/-! ### Complete Classifications for `S = ∅` and `S = {2}`, and `{2, 3}` Separation -/

section SmallSupportClassifications

/-- For `S = ∅`, no reduced coprime integer `abc` triples exist. -/
@[simp]
theorem ratSUnitAbcTripleSet_empty : ratSUnitAbcTripleSet ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun t ht ↦ ?_
  obtain ⟨huvw, hw, -, hu, hv, hwS⟩ := ht
  rw [Nat.factoredNumbers_empty, Set.mem_singleton_iff] at hu hv hwS
  omega

/-- For `S = ∅`, the rational `∅`-unit equation `x + y = 1` has no solutions. -/
@[simp]
theorem ratSUnitSolutionSet_empty : ratSUnitSolutionSet ∅ = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun p hp ↦ ?_
  have hmem : ((p.1 : ℚ).num, (p.2 : ℚ).num, ((p.1 : ℚ).den : ℤ)) ∈ ratSUnitAbcTripleSet ∅ :=
    bijOn_num_num_den_of_add_eq_one.mapsTo hp
  rwa [ratSUnitAbcTripleSet_empty] at hmem

/-- For `S = ∅`, `ratSUnitAbcTripleSet ∅` has cardinality `0`. -/
theorem card_ratSUnitAbcTripleSet_empty : Nat.card (ratSUnitAbcTripleSet ∅) = 0 := by simp

/-- For `S = ∅`, `ratSUnitSolutionSet ∅` has cardinality `0`. -/
theorem card_ratSUnitSolutionSet_empty : Nat.card (ratSUnitSolutionSet ∅) = 0 := by simp

/-- For any prime `p`, `n ∈ Nat.factoredNumbers {p}` if and only if `n = p ^ k` for some `k : ℕ`. -/
theorem mem_factoredNumbers_singleton_prime_iff {p n : ℕ} (hp : p.Prime) :
    n ∈ Nat.factoredNumbers {p} ↔ ∃ k : ℕ, n = p ^ k := by
  refine ⟨fun hn ↦ ⟨padicValNat p n, ?_⟩, ?_⟩
  · simpa using (prod_pow_padicValNat_eq_self_of_mem_factoredNumbers
      (S := {p}) (by simpa using hp) hn).symm
  · rintro ⟨k, rfl⟩
    refine Nat.mem_factoredNumbers'.mpr fun q hq hqdvd ↦ ?_
    rw [Finset.mem_singleton]
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqdvd)

/-- A natural number `n` belongs to `Nat.factoredNumbers {2}` if and only if `n` is a power of
`2`. -/
theorem mem_factoredNumbers_singleton_two_iff {n : ℕ} :
    n ∈ Nat.factoredNumbers {2} ↔ ∃ k : ℕ, n = 2 ^ k :=
  mem_factoredNumbers_singleton_prime_iff Nat.prime_two

private theorem not_both_pos_of_isCoprime_two_pow {x y : ℤ} {a b : ℕ}
    (hcop : IsCoprime x y) (hx : x.natAbs = 2 ^ a) (hy : y.natAbs = 2 ^ b) :
    a = 0 ∨ b = 0 := by
  by_contra! hab
  have h2x : 2 ∣ x.natAbs := hx ▸ dvd_pow_self 2 hab.1
  have h2y : 2 ∣ y.natAbs := hy ▸ dvd_pow_self 2 hab.2
  have hncop : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_nat_coprime.mp hcop
  have h21 : 2 ∣ 1 := hncop.gcd_eq_one ▸ Nat.dvd_gcd h2x h2y
  omega

/-- Complete classification of dyadic coprime integer `abc` triples (`S = {2}`):
`ratSUnitAbcTripleSet {2} = {(1, 1, 2), (2, -1, 1), (-1, 2, 1)}`. -/
theorem ratSUnitAbcTripleSet_singleton_two :
    ratSUnitAbcTripleSet {2} = {(1, 1, 2), (2, -1, 1), (-1, 2, 1)} := by
  have h1 : 1 ∈ Nat.factoredNumbers {2} := mem_factoredNumbers_singleton_two_iff.mpr ⟨0, rfl⟩
  have h2 : 2 ∈ Nat.factoredNumbers {2} := mem_factoredNumbers_singleton_two_iff.mpr ⟨1, rfl⟩
  ext ⟨u, v, w⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  refine ⟨fun ht ↦ ?_, ?_⟩
  · have huw : IsCoprime u w := isCoprime_fst_thd_of_mem_ratSUnitAbcTripleSet ht
    have hvw : IsCoprime v w := isCoprime_snd_thd_of_mem_ratSUnitAbcTripleSet ht
    obtain ⟨huvw, hw_pos, huv, huS, hvS, hwS⟩ := ht
    dsimp only at huvw hw_pos huv huS hvS hwS
    obtain ⟨a, ha⟩ := mem_factoredNumbers_singleton_two_iff.mp huS
    obtain ⟨b, hb⟩ := mem_factoredNumbers_singleton_two_iff.mp hvS
    obtain ⟨c, hc⟩ := mem_factoredNumbers_singleton_two_iff.mp hwS
    have hab := not_both_pos_of_isCoprime_two_pow huv ha hb
    have hac := not_both_pos_of_isCoprime_two_pow huw ha hc
    have hbc := not_both_pos_of_isCoprime_two_pow hvw hb hc
    have hu_pos : 0 < u.natAbs := ha ▸ Nat.pos_of_ne_zero (pow_ne_zero a (by norm_num))
    have hv_pos : 0 < v.natAbs := hb ▸ Nat.pos_of_ne_zero (pow_ne_zero b (by norm_num))
    rcases hab with rfl | rfl
    · simp only [pow_zero] at ha
      rcases hac with _ | rfl
      · rcases hbc with rfl | rfl
        · simp only [pow_zero] at hb; left; omega
        · simp only [pow_zero] at hc; right; right; omega
      · simp only [pow_zero] at hc; right; right; omega
    · simp only [pow_zero] at hb
      rcases hbc with _ | rfl
      · rcases hac with rfl | rfl
        · simp only [pow_zero] at ha; left; omega
        · simp only [pow_zero] at hc; right; left; omega
      · simp only [pow_zero] at hc; right; left; omega
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨by norm_num, by norm_num, isCoprime_one_left, h1, h1, h2⟩
    · exact ⟨by norm_num, by norm_num, isCoprime_one_right.neg_right, h2, h1, h1⟩
    · exact ⟨by norm_num, by norm_num, isCoprime_one_left.neg_left, h1, h2, h1⟩

/-- Membership characterization for `ratSUnitAbcTripleSet {2}`. -/
theorem mem_ratSUnitAbcTripleSet_singleton_two_iff {t : ℤ × ℤ × ℤ} :
    t ∈ ratSUnitAbcTripleSet {2} ↔ t = (1, 1, 2) ∨ t = (2, -1, 1) ∨ t = (-1, 2, 1) := by
  rw [ratSUnitAbcTripleSet_singleton_two]; simp

private theorem mk0_pair_mem_of_abc_mem {S : Finset ℕ} {t : ℤ × ℤ × ℤ}
    (ht : t ∈ ratSUnitAbcTripleSet S) {q₁ q₂ : ℚ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0)
    (heq₁ : q₁ = (t.1 : ℚ) / t.2.2) (heq₂ : q₂ = (t.2.1 : ℚ) / t.2.2) :
    (Units.mk0 q₁ hq₁, Units.mk0 q₂ hq₂) ∈ ratSUnitSolutionSet S := by
  convert mk0_div_mem_ratSUnitSolutionSet_of_mem_ratSUnitAbcTripleSet ht using 1
  exact Prod.ext (Units.ext heq₁) (Units.ext heq₂)

private theorem unit_eq_mk0_of_num_den {u : ℚˣ} {a w : ℤ} {q : ℚ} (hq : q ≠ 0)
    (ha : (u : ℚ).num = a) (hw : ((u : ℚ).den : ℤ) = w) (heq : (a : ℚ) / w = q) :
    u = Units.mk0 q hq :=
  Units.ext (by
    rw [Units.val_mk0, ← Rat.num_div_den (u : ℚ), ha, ← Int.cast_natCast (u : ℚ).den, hw, heq])

/-- Complete classification of solutions to the dyadic rational `S`-unit equation (`S = {2}`):
the solution set consists of the three pairs `(1 / 2, 1 / 2)`, `(2, -1)`, and `(-1, 2)`. -/
theorem ratSUnitSolutionSet_singleton_two :
    ratSUnitSolutionSet {2} =
      {(Units.mk0 (1 / 2) (by norm_num), Units.mk0 (1 / 2) (by norm_num)),
        (Units.mk0 2 (by norm_num), Units.mk0 (-1) (by norm_num)),
        (Units.mk0 (-1) (by norm_num), Units.mk0 2 (by norm_num))} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hp ↦ ?_, ?_⟩
  · rcases p with ⟨x, y⟩
    have ht : ((x : ℚ).num, (y : ℚ).num, ((x : ℚ).den : ℤ)) ∈ ratSUnitAbcTripleSet {2} :=
      (ratSUnitSolutionEquivAbcTriple {2} ⟨(x, y), hp⟩).property
    have hy_den : ((y : ℚ).den : ℤ) = ((x : ℚ).den : ℤ) :=
      congrArg Nat.cast (den_snd_eq_den_fst_of_mem_ratSUnitSolutionSet hp)
    rw [mem_ratSUnitAbcTripleSet_singleton_two_iff] at ht
    simp only [Prod.mk.injEq] at ht
    rcases ht with ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩ | ⟨hu, hv, hw⟩
    · left
      exact Prod.ext (unit_eq_mk0_of_num_den (by norm_num) hu hw (by norm_num))
        (unit_eq_mk0_of_num_den (by norm_num) hv (hy_den.trans hw) (by norm_num))
    · right; left
      exact Prod.ext (unit_eq_mk0_of_num_den (by norm_num) hu hw (by norm_num))
        (unit_eq_mk0_of_num_den (by norm_num) hv (hy_den.trans hw) (by norm_num))
    · right; right
      exact Prod.ext (unit_eq_mk0_of_num_den (by norm_num) hu hw (by norm_num))
        (unit_eq_mk0_of_num_den (by norm_num) hv (hy_den.trans hw) (by norm_num))
  · rintro (rfl | rfl | rfl)
    · exact mk0_pair_mem_of_abc_mem
        (mem_ratSUnitAbcTripleSet_singleton_two_iff.mpr (Or.inl rfl)) _ _
        (by norm_num) (by norm_num)
    · exact mk0_pair_mem_of_abc_mem
        (mem_ratSUnitAbcTripleSet_singleton_two_iff.mpr (Or.inr (Or.inl rfl))) _ _
        (by norm_num) (by norm_num)
    · exact mk0_pair_mem_of_abc_mem
        (mem_ratSUnitAbcTripleSet_singleton_two_iff.mpr (Or.inr (Or.inr rfl))) _ _
        (by norm_num) (by norm_num)

/-- There are exactly three dyadic coprime integer `abc` triples (`S = {2}`). -/
theorem card_ratSUnitAbcTripleSet_singleton_two :
    Nat.card (ratSUnitAbcTripleSet {2}) = 3 := by
  have hset : ratSUnitAbcTripleSet {2} =
      (({(1, 1, 2), (2, -1, 1), (-1, 2, 1)} : Finset (ℤ × ℤ × ℤ)) : Set (ℤ × ℤ × ℤ)) := by
    rw [ratSUnitAbcTripleSet_singleton_two]; simp
  rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  decide

/-- The dyadic rational `S`-unit equation (`S = {2}`) has exactly three solutions. -/
theorem card_ratSUnitSolutionSet_singleton_two :
    Nat.card (ratSUnitSolutionSet {2}) = 3 := by
  rw [card_ratSUnitSolutionSet, card_ratSUnitAbcTripleSet_singleton_two]

private theorem prime_pow_mem_factoredNumbers_two_three {p : ℕ} (hp : p = 2 ∨ p = 3) (k : ℕ) :
    p ^ k ∈ Nat.factoredNumbers {2, 3} := by
  rcases hp with rfl | rfl
  · exact Nat.factoredNumbers_mono (by simp)
      ((mem_factoredNumbers_singleton_prime_iff Nat.prime_two).mpr ⟨k, rfl⟩)
  · exact Nat.factoredNumbers_mono (by simp)
      ((mem_factoredNumbers_singleton_prime_iff Nat.prime_three).mpr ⟨k, rfl⟩)

/-- The Catalan triple `(1, 8, 9)` (`1 + 2^3 = 3^2`) belongs to `ratSUnitAbcTripleSet {2, 3}`. -/
theorem one_eight_nine_mem_ratSUnitAbcTripleSet_two_three :
    ((1, 8, 9) : ℤ × ℤ × ℤ) ∈ ratSUnitAbcTripleSet {2, 3} :=
  ⟨by norm_num, by norm_num, isCoprime_one_left,
    prime_pow_mem_factoredNumbers_two_three (Or.inl rfl) 0,
    prime_pow_mem_factoredNumbers_two_three (Or.inl rfl) 3,
    prime_pow_mem_factoredNumbers_two_three (Or.inr rfl) 2⟩

/-- The `{2, 3}`-supported triple `(1, 3, 4)` (`1 + 3 = 2^2`) belongs to
`ratSUnitAbcTripleSet {2, 3}`. -/
theorem one_three_four_mem_ratSUnitAbcTripleSet_two_three :
    ((1, 3, 4) : ℤ × ℤ × ℤ) ∈ ratSUnitAbcTripleSet {2, 3} :=
  ⟨by norm_num, by norm_num, isCoprime_one_left,
    prime_pow_mem_factoredNumbers_two_three (Or.inl rfl) 0,
    prime_pow_mem_factoredNumbers_two_three (Or.inr rfl) 1,
    prime_pow_mem_factoredNumbers_two_three (Or.inl rfl) 2⟩

/-- The `{2, 3}`-supported triple `(1, 2, 3)` (`1 + 2 = 3`) belongs to
`ratSUnitAbcTripleSet {2, 3}`. -/
theorem one_two_three_mem_ratSUnitAbcTripleSet_two_three :
    ((1, 2, 3) : ℤ × ℤ × ℤ) ∈ ratSUnitAbcTripleSet {2, 3} :=
  ⟨by norm_num, by norm_num, isCoprime_one_left,
    prime_pow_mem_factoredNumbers_two_three (Or.inl rfl) 0,
    prime_pow_mem_factoredNumbers_two_three (Or.inl rfl) 1,
    prime_pow_mem_factoredNumbers_two_three (Or.inr rfl) 1⟩

/-- Explicit `{2, 3}`-unit solution `(1 / 9, 8 / 9) ∈ ratSUnitSolutionSet {2, 3}`. -/
theorem one_ninth_eight_ninths_mem_ratSUnitSolutionSet_two_three :
    (Units.mk0 (1 / 9 : ℚ) (by norm_num), Units.mk0 (8 / 9 : ℚ) (by norm_num)) ∈
      ratSUnitSolutionSet {2, 3} :=
  mk0_pair_mem_of_abc_mem one_eight_nine_mem_ratSUnitAbcTripleSet_two_three _ _
    (by norm_num) (by norm_num)

/-- Explicit `{2, 3}`-unit solution `(1 / 4, 3 / 4) ∈ ratSUnitSolutionSet {2, 3}`. -/
theorem one_fourth_three_fourths_mem_ratSUnitSolutionSet_two_three :
    (Units.mk0 (1 / 4 : ℚ) (by norm_num), Units.mk0 (3 / 4 : ℚ) (by norm_num)) ∈
      ratSUnitSolutionSet {2, 3} :=
  mk0_pair_mem_of_abc_mem one_three_four_mem_ratSUnitAbcTripleSet_two_three _ _
    (by norm_num) (by norm_num)

/-- Explicit `{2, 3}`-unit solution `(1 / 3, 2 / 3) ∈ ratSUnitSolutionSet {2, 3}`. -/
theorem one_third_two_thirds_mem_ratSUnitSolutionSet_two_three :
    (Units.mk0 (1 / 3 : ℚ) (by norm_num), Units.mk0 (2 / 3 : ℚ) (by norm_num)) ∈
      ratSUnitSolutionSet {2, 3} :=
  mk0_pair_mem_of_abc_mem one_two_three_mem_ratSUnitAbcTripleSet_two_three _ _
    (by norm_num) (by norm_num)

/-- Non-membership witness: `(1 / 3, 2 / 3)` does not belong to the dyadic solution set
`ratSUnitSolutionSet {2}`. -/
theorem one_third_two_thirds_notMem_ratSUnitSolutionSet_singleton_two :
    (Units.mk0 (1 / 3 : ℚ) (by norm_num), Units.mk0 (2 / 3 : ℚ) (by norm_num)) ∉
      ratSUnitSolutionSet {2} := by
  rw [ratSUnitSolutionSet_singleton_two]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Units.ext_iff,
    Units.val_mk0]
  norm_num

/-- Enlarging `{2}` to `{2, 3}` strictly enlarges the coprime `abc` triple set. -/
theorem ratSUnitAbcTripleSet_singleton_two_ssubset_two_three :
    ratSUnitAbcTripleSet {2} ⊂ ratSUnitAbcTripleSet {2, 3} := by
  refine (Set.ssubset_iff_of_subset (ratSUnitAbcTripleSet_mono (by simp))).mpr ?_
  refine ⟨(1, 2, 3), one_two_three_mem_ratSUnitAbcTripleSet_two_three, ?_⟩
  rw [mem_ratSUnitAbcTripleSet_singleton_two_iff]; simp

/-- Enlarging `{2}` to `{2, 3}` strictly enlarges the rational `S`-unit solution set. -/
theorem ratSUnitSolutionSet_singleton_two_ssubset_two_three :
    ratSUnitSolutionSet {2} ⊂ ratSUnitSolutionSet {2, 3} := by
  refine (Set.ssubset_iff_of_subset (ratSUnitSolutionSet_mono (by simp))).mpr ?_
  exact ⟨(Units.mk0 (1 / 3 : ℚ) (by norm_num), Units.mk0 (2 / 3 : ℚ) (by norm_num)),
    one_third_two_thirds_mem_ratSUnitSolutionSet_two_three,
    one_third_two_thirds_notMem_ratSUnitSolutionSet_singleton_two⟩

end SmallSupportClassifications

end TauCeti


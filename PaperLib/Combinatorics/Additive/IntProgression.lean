module

public import PaperLib.Combinatorics.Additive.InverseLittlewood
public import PaperLib.Combinatorics.Additive.Kneser
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Data.Int.Interval

import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Finite Integer Arithmetic Progressions, Minimal Sumset Rigidity, and Three-Translate Stability

This module develops reusable additive-combinatorial infrastructure for finite arithmetic
progressions in `ℤ`, minimal sumset rigidity, cyclic subgroup lifting from `ZMod m`, balanced tail
translations, and the Bollobás–Leader–Tiba three-translates stability conjecture:

1. **Affine calculus on finite integer arithmetic progressions**
   (`Finset.intArithProg_one`, `Finset.intArithProg_nonempty`, `Finset.intArithProg_nonempty_iff`,
   `Finset.self_mem_intArithProg`, `Finset.card_intArithProg_of_ne_zero`,
   `Finset.intArithProg_neg_step`, `Finset.vadd_intArithProg`, `Finset.add_singleton_intArithProg`,
   `Finset.neg_intArithProg`, `Finset.image_mul_intArithProg`,
   `Finset.intArithProg_one_step_eq_Ico`, `Finset.intArithProg_subset_intArithProg_of_le`,
   `Finset.min'_intArithProg`,
   `Finset.max'_intArithProg`, `Finset.IsIntArithProgWith`, `Finset.IsIntArithProg`,
   `Finset.IsIntArithProgWith.exists_superset_card_eq`, and `Finset.cast_card_symmDiff_eq`):
   extending `Finset.intArithProg` (imported from
   `PaperLib.Combinatorics.Additive.InverseLittlewood`) with signed common differences,
   step-sign reversal, translation, negation, affine scaling, unit-step interval identification,
   extremal elements, length extension, and the real symmetric-difference cardinality identity.
2. **Common-difference rigidity of dense sub-progressions**
   (`Finset.IsIntArithProgWith.eq_or_neg_of_subset`,
   `Finset.IsIntArithProgWith.of_subset_of_card_lt`): if `B ⊆ Q ⊆ ℤ` with `2 ≤ #B`, `B` has common
   difference `d'`, `Q` has common difference `d`, and `#Q < 2 * #B - 1`, then `d' = d ∨ d' = -d`,
   so `B` also has common difference `d`.
3. **Minimal sumset rigidity in `ℤ`** (`Finset.card_add_ge_add_sub_one`,
   `Finset.exists_pos_isIntArithProgWith_of_card_add_le`,
   `Finset.exists_pos_isIntArithProgWith_of_card_eq_of_card_add_le`): `#A + #B - 1 ≤ #(A + B)` for
   nonempty `A, B ⊆ ℤ`, and `#(A + B) ≤ #A + #B - 1` (with `2 ≤ #A`, `2 ≤ #B` or `#A = #B ≥ 1`)
   forces a common positive step `d > 0` for both `A` and `B`.
4. **Cyclic subgroup lifting in `ZMod m`** (`Finset.natCard_addSubgroup_zmod_dvd`,
   `Finset.div_natCard_addSubgroup_zmod_pos`, `Finset.intCast_mem_addSubgroup_zmod_iff_dvd`,
   `Finset.filter_Icc_mem_addSubgroup_eq_intArithProg`, `Finset.card_addStabilizer_dvd_modulus`,
   `Finset.div_card_addStabilizer_pos`, `Finset.natCast_div_card_addStabilizer_pos`,
   `Finset.filter_Icc_mem_addStabilizer_eq_intArithProg`): lifting any `H : AddSubgroup (ZMod m)`
   (and in particular `s.addStabilizer`) to `Finset.Icc (0 : ℤ) m` yields the exact progression
   `intArithProg 0 (m / |H|) (|H| + 1)`.
5. **Balanced tail translation in `ℤ`** (`Finset.exists_vadd_card_tails_balanced`): translating any
   finite `S ⊆ ℤ` so `(t +ᵥ S) ∩ [0, ∞)` has size `k`, `(t +ᵥ S) ∩ (-∞, -m)` has size `k - τ`
   (`τ ∈ {0, 1}`, `τ ≤ k`), and `(t +ᵥ S) ∩ [-m, 0)` has size `#S - (2 * k - τ)`.
6. **Three-translates stability conjecture and witnesses**
   (`Finset.ThreeTranslatesStabilityConjecture`, `Finset.isIntArithProgWith_two_three_five`,
   `Finset.not_isIntArithProg_zero_one_three`,
   `Finset.exists_subset_isIntArithProgWith_card_eq_two_mul_sub_one_step_ne`): the
   Bollobás–Leader–Tiba three-translates stability conjecture, its positive-step conditional
   corollary, and concrete positive, negative, and sharpness witnesses.

## Main declarations

- `Finset.intArithProg_one`, `Finset.intArithProg_nonempty`, `Finset.intArithProg_nonempty_iff`,
  `Finset.self_mem_intArithProg`, `Finset.card_intArithProg_of_ne_zero`,
  `Finset.intArithProg_neg_step`, `Finset.vadd_intArithProg`, `Finset.add_singleton_intArithProg`,
  `Finset.neg_intArithProg`, `Finset.image_mul_intArithProg`, `Finset.intArithProg_one_step_eq_Ico`,
  `Finset.intArithProg_subset_intArithProg_of_le`, `Finset.min'_intArithProg`,
  `Finset.max'_intArithProg`: affine and order operations extending `Finset.intArithProg`.
- `Finset.IsIntArithProgWith`, `Finset.IsIntArithProg`, `Finset.isIntArithProgWith_def`,
  `Finset.isIntArithProg_def`, `Finset.isIntArithProgWith_iff`, `Finset.isIntArithProg_iff`,
  `Finset.IsIntArithProgWith.ne_zero`, `Finset.isIntArithProgWith_neg_step_iff`,
  `Finset.isIntArithProg_iff_exists_pos`, `Finset.isIntArithProgWith_empty`,
  `Finset.isIntArithProgWith_singleton`, `Finset.isIntArithProgWith_intArithProg`,
  `Finset.isIntArithProgWith_vadd_iff`, `Finset.isIntArithProgWith_add_singleton_iff`,
  `Finset.isIntArithProgWith_neg_iff`, `Finset.IsIntArithProgWith.image_mul`,
  `Finset.isIntArithProgWith_image_mul_iff`, `Finset.IsIntArithProgWith.exists_superset_card_eq`,
  `Finset.cast_card_symmDiff_eq`: progression predicates, invariance, extension, and
  symmetric-difference cardinality identity.
- `Finset.IsIntArithProgWith.eq_or_neg_of_subset`,
  `Finset.IsIntArithProgWith.of_subset_of_card_lt`: common-difference rigidity for dense
  sub-progressions.
- `Finset.card_add_ge_add_sub_one`, `Finset.exists_pos_isIntArithProgWith_of_card_add_le`,
  `Finset.exists_pos_isIntArithProgWith_of_card_eq_of_card_add_le`: minimal `2k - 1` sumset bound
  and inverse rigidity in `ℤ`.
- `Finset.natCard_addSubgroup_zmod_dvd`, `Finset.div_natCard_addSubgroup_zmod_pos`,
  `Finset.intCast_mem_addSubgroup_zmod_iff_dvd`,
  `Finset.filter_Icc_mem_addSubgroup_eq_intArithProg`,
  `Finset.card_filter_Icc_mem_addSubgroup`,
  `Finset.isIntArithProgWith_filter_Icc_mem_addSubgroup`,
  `Finset.card_addStabilizer_dvd_modulus`, `Finset.div_card_addStabilizer_pos`,
  `Finset.natCast_div_card_addStabilizer_pos`,
  `Finset.filter_Icc_mem_addStabilizer_eq_intArithProg`,
  `Finset.card_filter_Icc_mem_addStabilizer`,
  `Finset.isIntArithProgWith_filter_Icc_mem_addStabilizer`: cyclic subgroup and `addStabilizer`
  lifting to `Finset.Icc (0 : ℤ) m`.
- `Finset.exists_vadd_card_tails_balanced`: balanced tail shift across `(-∞, -m)`, `[-m, 0)`, and
  `[0, ∞)`.
- `Finset.ThreeTranslatesStabilityConjecture`, `Finset.threeTranslatesStabilityConjecture_def`,
  `Finset.threeTranslatesStabilityConjecture_iff`,
  `Finset.ThreeTranslatesStabilityConjecture.exists_pos_step`,
  `Finset.isIntArithProgWith_two_three_five`, `Finset.not_isIntArithProg_zero_one_three`,
  `Finset.exists_subset_isIntArithProgWith_card_eq_two_mul_sub_one_step_ne`: Bollobás–Leader–Tiba
  three-translates stability conjecture and concrete witnesses.

## References

* Bela Bollobas, Imre Leader, Marius Tiba, *A strengthening of Freiman's 3k-4 theorem*,
  arXiv:2204.09816 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise symmDiff

namespace Finset

/-! ### 1. Finite integer arithmetic progressions and affine calculus -/

@[simp, grind =]
theorem intArithProg_one (a d : ℤ) : intArithProg a d 1 = {a} := by
  rw [intArithProg_def, range_one, image_singleton, Nat.cast_zero, zero_mul, add_zero]

/-- When `0 < k`, the progression `intArithProg a d k` is nonempty. -/
theorem intArithProg_nonempty {k : ℕ} (hk : 0 < k) (a d : ℤ) :
    (intArithProg a d k).Nonempty :=
  ⟨a, mem_intArithProg_iff.mpr ⟨0, hk, by simp⟩⟩

@[simp]
theorem intArithProg_nonempty_iff {a d : ℤ} {k : ℕ} :
    (intArithProg a d k).Nonempty ↔ 0 < k := by
  refine ⟨fun ⟨_, hx⟩ ↦ ?_, fun hk ↦ intArithProg_nonempty hk a d⟩
  obtain ⟨i, hi, _⟩ := mem_intArithProg_iff.mp hx
  exact Nat.zero_lt_of_lt hi

/-- For `0 < k`, the base point `a` belongs to `intArithProg a d k`. -/
theorem self_mem_intArithProg {k : ℕ} (hk : 0 < k) (a d : ℤ) :
    a ∈ intArithProg a d k :=
  mem_intArithProg_iff.mpr ⟨0, hk, by simp⟩

/-- For any nonzero step `d ≠ 0`, `intArithProg a d k` has cardinality `k`. -/
theorem card_intArithProg_of_ne_zero {d : ℤ} (hd : d ≠ 0) (a : ℤ) (k : ℕ) :
    #(intArithProg a d k) = k := by
  rw [intArithProg_def, card_image_of_injective, card_range]
  intro i j hij
  dsimp only at hij
  have hmul : ((i : ℤ) - (j : ℤ)) * d = 0 := by linear_combination hij
  rcases mul_eq_zero.mp hmul with hsub | hd0
  · exact Nat.cast_injective (sub_eq_zero.mp hsub)
  · exact absurd hd0 hd

/-- Reversing the sign of the step rewrites `intArithProg a (-d) k` as a progression with step `d`
starting at `a - (k - 1) * d`. -/
theorem intArithProg_neg_step (a d : ℤ) (k : ℕ) :
    intArithProg a (-d) k = intArithProg (a - ((k : ℤ) - 1) * d) d k := by
  ext x
  simp only [mem_intArithProg_iff]
  constructor
  · rintro ⟨i, hik, rfl⟩
    refine ⟨k - 1 - i, by omega, ?_⟩
    have hcast : ((k - 1 - i : ℕ) : ℤ) = (k : ℤ) - 1 - (i : ℤ) := by omega
    rw [hcast]; ring
  · rintro ⟨j, hjk, rfl⟩
    refine ⟨k - 1 - j, by omega, ?_⟩
    have hcast : ((k - 1 - j : ℕ) : ℤ) = (k : ℤ) - 1 - (j : ℤ) := by omega
    rw [hcast]; ring

/-- Pointwise translation `t +ᵥ ·` shifts the base point of `intArithProg a d k` to `t + a`. -/
theorem vadd_intArithProg (t a d : ℤ) (k : ℕ) :
    t +ᵥ intArithProg a d k = intArithProg (t + a) d k := by
  ext x
  simp only [mem_vadd_finset, mem_intArithProg_iff, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨i, hik, rfl⟩, rfl⟩
    exact ⟨i, hik, by ring⟩
  · rintro ⟨i, hik, rfl⟩
    exact ⟨a + (i : ℤ) * d, ⟨i, hik, rfl⟩, by ring⟩

/-- Adding a singleton `{t}` shifts the base point of `intArithProg a d k` to `a + t`. -/
theorem add_singleton_intArithProg (a d t : ℤ) (k : ℕ) :
    intArithProg a d k + {t} = intArithProg (a + t) d k := by
  ext x
  simp only [mem_add, mem_singleton, exists_eq_left, mem_intArithProg_iff]
  constructor
  · rintro ⟨_, ⟨i, hik, rfl⟩, rfl⟩
    exact ⟨i, hik, by ring⟩
  · rintro ⟨i, hik, rfl⟩
    exact ⟨a + (i : ℤ) * d, ⟨i, hik, rfl⟩, by ring⟩

/-- Pointwise negation maps `intArithProg a d k` to `intArithProg (-a) (-d) k`. -/
theorem neg_intArithProg (a d : ℤ) (k : ℕ) :
    -intArithProg a d k = intArithProg (-a) (-d) k := by
  ext x
  simp only [mem_neg, mem_intArithProg_iff]
  constructor
  · rintro ⟨_, ⟨i, hik, rfl⟩, rfl⟩
    exact ⟨i, hik, by ring⟩
  · rintro ⟨i, hik, rfl⟩
    exact ⟨a + (i : ℤ) * d, ⟨i, hik, rfl⟩, by ring⟩

/-- Scaling by `s : ℤ` maps `intArithProg a d k` to `intArithProg (s * a) (s * d) k`. -/
theorem image_mul_intArithProg (s a d : ℤ) (k : ℕ) :
    (intArithProg a d k).image (s * ·) = intArithProg (s * a) (s * d) k := by
  ext x
  simp only [mem_image, mem_intArithProg_iff]
  constructor
  · rintro ⟨_, ⟨i, hik, rfl⟩, rfl⟩
    exact ⟨i, hik, by ring⟩
  · rintro ⟨i, hik, rfl⟩
    exact ⟨a + (i : ℤ) * d, ⟨i, hik, rfl⟩, by ring⟩

/-- A unit-step progression `intArithProg a 1 k` coincides with the half-open interval
`Finset.Ico a (a + k)`. -/
theorem intArithProg_one_step_eq_Ico (a : ℤ) (k : ℕ) :
    intArithProg a 1 k = Finset.Ico a (a + k) := by
  ext x
  simp only [mem_intArithProg_iff, mul_one, mem_Ico]
  constructor
  · rintro ⟨_, hik, rfl⟩
    omega
  · exact fun hx ↦ ⟨(x - a).toNat, by omega, by omega⟩

/-- Extending the length `k ≤ k'` yields a superset progression with the same base and step. -/
theorem intArithProg_subset_intArithProg_of_le {k k' : ℕ} (hkk' : k ≤ k') (a d : ℤ) :
    intArithProg a d k ⊆ intArithProg a d k' := by
  intro x hx
  obtain ⟨i, hik, rfl⟩ := mem_intArithProg_iff.mp hx
  exact mem_intArithProg_iff.mpr ⟨i, lt_of_lt_of_le hik hkk', rfl⟩

/-- When `0 < d` and `0 < k`, the minimum element of `intArithProg a d k` is `a`. -/
theorem min'_intArithProg {d : ℤ} {k : ℕ} (hd : 0 < d) (hk : 0 < k) (a : ℤ) :
    (intArithProg a d k).min' (intArithProg_nonempty hk a d) = a := by
  refine le_antisymm (min'_le _ _ (self_mem_intArithProg hk a d)) (le_min' _ _ _ fun x hx ↦ ?_)
  obtain ⟨i, _, rfl⟩ := mem_intArithProg_iff.mp hx
  have hnonneg : 0 ≤ (i : ℤ) * d := mul_nonneg (Nat.cast_nonneg i) hd.le
  omega

/-- When `0 < d` and `0 < k`, the maximum element of `intArithProg a d k` is
`a + (k - 1) * d`. -/
theorem max'_intArithProg {d : ℤ} {k : ℕ} (hd : 0 < d) (hk : 0 < k) (a : ℤ) :
    (intArithProg a d k).max' (intArithProg_nonempty hk a d) = a + ((k : ℤ) - 1) * d := by
  apply le_antisymm
  · refine max'_le _ _ _ fun x hx ↦ ?_
    obtain ⟨i, hik, rfl⟩ := mem_intArithProg_iff.mp hx
    have hmul : (i : ℤ) * d ≤ ((k : ℤ) - 1) * d :=
      mul_le_mul_of_nonneg_right (by omega) hd.le
    omega
  · refine le_max' _ _ (mem_intArithProg_iff.mpr ⟨k - 1, by omega, ?_⟩)
    have hcast : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
    rw [hcast]

private lemma min'_congr_eq {S T : Finset ℤ} (hST : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    S.min' hS = T.min' hT := by subst hST; rfl

private lemma max'_congr_eq {S T : Finset ℤ} (hST : S = T) (hS : S.Nonempty) (hT : T.Nonempty) :
    S.max' hS = T.max' hT := by subst hST; rfl

/-! ### 2. Progression predicates and invariance properties -/

/-- A finite subset `P : Finset ℤ` is an integer arithmetic progression with common difference
`d : ℤ` if `d ≠ 0` and `P = intArithProg a d #P` for some base point `a : ℤ`. -/
def IsIntArithProgWith (d : ℤ) (P : Finset ℤ) : Prop :=
  d ≠ 0 ∧ ∃ a : ℤ, P = intArithProg a d #P

/-- A finite subset `P : Finset ℤ` is an integer arithmetic progression if it is an arithmetic
progression with some nonzero common difference `d : ℤ`. -/
def IsIntArithProg (P : Finset ℤ) : Prop :=
  ∃ d : ℤ, P.IsIntArithProgWith d

/-- Definitional unfolding of `Finset.IsIntArithProgWith`. -/
theorem isIntArithProgWith_def (d : ℤ) (P : Finset ℤ) :
    P.IsIntArithProgWith d = (d ≠ 0 ∧ ∃ a : ℤ, P = intArithProg a d #P) :=
  rfl

/-- Definitional unfolding of `Finset.IsIntArithProg`. -/
theorem isIntArithProg_def (P : Finset ℤ) :
    P.IsIntArithProg = ∃ d : ℤ, P.IsIntArithProgWith d :=
  rfl

/-- Characterization of `Finset.IsIntArithProgWith`. -/
theorem isIntArithProgWith_iff {d : ℤ} {P : Finset ℤ} :
    P.IsIntArithProgWith d ↔ d ≠ 0 ∧ ∃ a : ℤ, P = intArithProg a d #P :=
  Iff.rfl

/-- Characterization of `Finset.IsIntArithProg`. -/
theorem isIntArithProg_iff {P : Finset ℤ} :
    P.IsIntArithProg ↔ ∃ d : ℤ, P.IsIntArithProgWith d :=
  Iff.rfl

/-- Any arithmetic-progression step `d` witnessing `P.IsIntArithProgWith d` is nonzero. -/
theorem IsIntArithProgWith.ne_zero {d : ℤ} {P : Finset ℤ} (hP : P.IsIntArithProgWith d) :
    d ≠ 0 :=
  hP.1

/-- Forgetting the specific common difference turns `P.IsIntArithProgWith d` into
`P.IsIntArithProg`. -/
theorem IsIntArithProgWith.isIntArithProg {d : ℤ} {P : Finset ℤ} (hP : P.IsIntArithProgWith d) :
    P.IsIntArithProg :=
  ⟨d, hP⟩

/-- Step-sign symmetry: `P` has common difference `-d` if and only if `P` has common difference
`d`. -/
theorem isIntArithProgWith_neg_step_iff (d : ℤ) (P : Finset ℤ) :
    P.IsIntArithProgWith (-d) ↔ P.IsIntArithProgWith d := by
  simp only [isIntArithProgWith_iff, neg_ne_zero]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha⟩ ↦
    ⟨a - ((#P : ℤ) - 1) * d, ha.trans (intArithProg_neg_step a d #P)⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  refine ⟨a + ((#P : ℤ) - 1) * d, ?_⟩
  rw [intArithProg_neg_step, add_sub_cancel_right]
  exact ha

/-- Every finite integer arithmetic progression admits a strictly positive common difference
`d > 0`. -/
theorem isIntArithProg_iff_exists_pos (P : Finset ℤ) :
    P.IsIntArithProg ↔ ∃ d > 0, P.IsIntArithProgWith d := by
  rw [isIntArithProg_iff]
  refine ⟨fun ⟨d, hdP⟩ ↦ ?_, fun ⟨d, _, hdP⟩ ↦ ⟨d, hdP⟩⟩
  rcases lt_or_gt_of_ne hdP.ne_zero with hneg | hpos
  · exact ⟨-d, neg_pos.mpr hneg, (isIntArithProgWith_neg_step_iff d P).mpr hdP⟩
  · exact ⟨d, hpos, hdP⟩

/-- The empty finset is an arithmetic progression with any nonzero common difference `d ≠ 0`. -/
theorem isIntArithProgWith_empty {d : ℤ} (hd : d ≠ 0) :
    (∅ : Finset ℤ).IsIntArithProgWith d :=
  ⟨hd, 0, by simp⟩

/-- Every singleton `{a}` is an arithmetic progression with any nonzero common difference
`d ≠ 0`. -/
theorem isIntArithProgWith_singleton {d : ℤ} (hd : d ≠ 0) (a : ℤ) :
    ({a} : Finset ℤ).IsIntArithProgWith d :=
  ⟨hd, a, by simp⟩

/-- For any `d ≠ 0`, `intArithProg a d k` is an arithmetic progression with common difference
`d`. -/
theorem isIntArithProgWith_intArithProg {d : ℤ} (hd : d ≠ 0) (a : ℤ) (k : ℕ) :
    (intArithProg a d k).IsIntArithProgWith d :=
  ⟨hd, a, by rw [card_intArithProg_of_ne_zero hd]⟩

/-- Translation invariance of `IsIntArithProgWith` under `t +ᵥ ·`. -/
theorem isIntArithProgWith_vadd_iff (t d : ℤ) (P : Finset ℤ) :
    (t +ᵥ P).IsIntArithProgWith d ↔ P.IsIntArithProgWith d := by
  simp only [isIntArithProgWith_iff, card_vadd_finset]
  refine and_congr_right fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ⟨-t + a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨t + a, ?_⟩⟩
  · simpa only [neg_vadd_vadd, vadd_intArithProg] using congrArg ((-t) +ᵥ ·) ha
  · simpa only [vadd_intArithProg] using congrArg (t +ᵥ ·) ha

/-- Translation invariance of `IsIntArithProgWith` under `+ {t}`. -/
theorem isIntArithProgWith_add_singleton_iff (t d : ℤ) (P : Finset ℤ) :
    (P + {t}).IsIntArithProgWith d ↔ P.IsIntArithProgWith d := by
  have heq : P + {t} = t +ᵥ P := by
    ext x
    simp only [mem_add, mem_singleton, exists_eq_left, mem_vadd_finset, vadd_eq_add]
    exact exists_congr fun y ↦ and_congr_right fun _ ↦ by rw [add_comm]
  rw [heq, isIntArithProgWith_vadd_iff]

/-- Negation invariance of `IsIntArithProgWith`. -/
theorem isIntArithProgWith_neg_iff (d : ℤ) (P : Finset ℤ) :
    (-P).IsIntArithProgWith d ↔ P.IsIntArithProgWith d := by
  constructor
  · intro h
    obtain ⟨hd, a, ha⟩ := (isIntArithProgWith_neg_step_iff d (-P)).mpr h
    exact ⟨neg_ne_zero.mp hd, -a, by
      simpa only [neg_neg, card_neg, neg_intArithProg] using congrArg (- ·) ha⟩
  · rintro ⟨hd, a, ha⟩
    refine (isIntArithProgWith_neg_step_iff d (-P)).mp ⟨neg_ne_zero.mpr hd, -a, ?_⟩
    simpa only [card_neg, neg_intArithProg] using congrArg (- ·) ha

/-- Scaling an arithmetic progression `P` of step `d` by `s ≠ 0` yields an arithmetic progression
of step `s * d`. -/
theorem IsIntArithProgWith.image_mul {s d : ℤ} (hs : s ≠ 0) {P : Finset ℤ}
    (hP : P.IsIntArithProgWith d) :
    (P.image (s * ·)).IsIntArithProgWith (s * d) := by
  obtain ⟨hd, a, ha⟩ := hP
  refine ⟨mul_ne_zero hs hd, s * a, ?_⟩
  rw [card_image_of_injective P (mul_right_injective₀ hs)]
  simpa only [image_mul_intArithProg] using congrArg (fun Q : Finset ℤ ↦ Q.image (s * ·)) ha

/-- For `s ≠ 0`, `P.image (s * ·)` has common difference `s * d` if and only if `P` has common
difference `d`. -/
theorem isIntArithProgWith_image_mul_iff {s d : ℤ} (hs : s ≠ 0) (P : Finset ℤ) :
    (P.image (s * ·)).IsIntArithProgWith (s * d) ↔ P.IsIntArithProgWith d := by
  refine ⟨?_, IsIntArithProgWith.image_mul hs⟩
  rintro ⟨hsd, b, hb⟩
  have hd : d ≠ 0 := right_ne_zero_of_mul hsd
  have hinj : Function.Injective (s * · : ℤ → ℤ) := mul_right_injective₀ hs
  rw [card_image_of_injective P hinj] at hb
  rcases P.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isIntArithProgWith_empty hd
  · obtain ⟨i₀, _, hi₀⟩ := mem_intArithProg_iff.mp (hb ▸ mem_image_of_mem (s * ·) hx₀)
    have hb_eq : b = s * (x₀ - (i₀ : ℤ) * d) := by linear_combination hi₀
    refine ⟨hd, x₀ - (i₀ : ℤ) * d, ?_⟩
    rw [hb_eq, ← image_mul_intArithProg] at hb
    ext x
    constructor <;> intro hx
    · obtain ⟨y, hy, hsy⟩ := mem_image.mp (hb ▸ mem_image_of_mem (s * ·) hx)
      exact hinj hsy ▸ hy
    · obtain ⟨y, hy, hsy⟩ := mem_image.mp (hb.symm ▸ mem_image_of_mem (s * ·) hx)
      exact hinj hsy ▸ hy

/-- Every integer arithmetic progression `P` with common difference `d` and `#P ≤ L` extends to a
superset progression `P' ⊇ P` of cardinality `L` and common difference `d`. -/
theorem IsIntArithProgWith.exists_superset_card_eq {d : ℤ} {P : Finset ℤ}
    (hP : P.IsIntArithProgWith d) {L : ℕ} (hL : #P ≤ L) :
    ∃ P' : Finset ℤ, P ⊆ P' ∧ #P' = L ∧ P'.IsIntArithProgWith d := by
  obtain ⟨hd, a, ha⟩ := hP
  exact ⟨intArithProg a d L, ha ▸ intArithProg_subset_intArithProg_of_le hL a d,
    card_intArithProg_of_ne_zero hd a L, isIntArithProgWith_intArithProg hd a L⟩

/-- Real-valued symmetric-difference cardinality identity
`#(A ∆ P) = #P - #A + 2 * #(A \ P)` for arbitrary finite sets `A, P`. -/
theorem cast_card_symmDiff_eq {α : Type*} [DecidableEq α] (A P : Finset α) :
    (#(symmDiff A P) : ℝ) = (#P : ℝ) - (#A : ℝ) + 2 * (#(A \ P) : ℝ) := by
  have hcard_symm : #(symmDiff A P) = #(A \ P) + #(P \ A) := by
    rw [symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hA : #(A \ P) + #(A ∩ P) = #A := card_sdiff_add_card_inter A P
  have hP : #(P \ A) + #(A ∩ P) = #P := inter_comm P A ▸ card_sdiff_add_card_inter P A
  have hnat : #(symmDiff A P) + #A = #P + 2 * #(A \ P) := by omega
  have hreal : ((#(symmDiff A P) + #A : ℕ) : ℝ) = ((#P + 2 * #(A \ P) : ℕ) : ℝ) :=
    congrArg Nat.cast hnat
  push_cast at hreal
  linarith

/-! ### 3. Common-difference rigidity of dense sub-progressions -/

/-- Common-difference rigidity: if `B ⊆ Q ⊆ ℤ` with `2 ≤ #B`, `B` has common difference `d'`, `Q`
has common difference `d`, and `#Q < 2 * #B - 1`, then `d' = d ∨ d' = -d`. -/
theorem IsIntArithProgWith.eq_or_neg_of_subset {B Q : Finset ℤ} {d' d : ℤ}
    (hBQ : B ⊆ Q) (hB2 : 2 ≤ #B) (hB : B.IsIntArithProgWith d') (hQ : Q.IsIntArithProgWith d)
    (hcard : #Q < 2 * #B - 1) :
    d' = d ∨ d' = -d := by
  set d₁ : ℤ := |d|
  set d₂ : ℤ := |d'|
  have hd₁_pos : 0 < d₁ := abs_pos.mpr hQ.ne_zero
  have hd₂_pos : 0 < d₂ := abs_pos.mpr hB.ne_zero
  have hQ₁ : Q.IsIntArithProgWith d₁ := by
    dsimp only [d₁]
    rcases abs_choice d with hd_eq | hd_neg
    · rwa [hd_eq]
    · rw [hd_neg]; exact (isIntArithProgWith_neg_step_iff d Q).mpr hQ
  have hB₂ : B.IsIntArithProgWith d₂ := by
    dsimp only [d₂]
    rcases abs_choice d' with hd'_eq | hd'_neg
    · rwa [hd'_eq]
    · rw [hd'_neg]; exact (isIntArithProgWith_neg_step_iff d' B).mpr hB
  obtain ⟨_, aQ, haQ⟩ := hQ₁
  obtain ⟨_, aB, haB⟩ := hB₂
  have hB_pos : 0 < #B := by omega
  have hQ_pos : 0 < #Q := lt_of_lt_of_le hB_pos (card_le_card hBQ)
  have haB_mem : aB ∈ Q := hBQ (haB ▸ self_mem_intArithProg hB_pos aB d₂)
  have haBd_mem : aB + d₂ ∈ Q :=
    hBQ (haB ▸ mem_intArithProg_iff.mpr ⟨1, hB2, by simp⟩)
  rw [haQ, mem_intArithProg_iff] at haB_mem haBd_mem
  obtain ⟨i₀, _, hi₀⟩ := haB_mem
  obtain ⟨i₁, _, hi₁⟩ := haBd_mem
  obtain ⟨c, hc⟩ : d₁ ∣ d₂ := ⟨(i₁ : ℤ) - (i₀ : ℤ), by linear_combination hi₀ - hi₁⟩
  have hc_pos : 0 < c := by
    by_contra hc_le
    push Not at hc_le
    linarith [mul_nonpos_of_nonneg_of_nonpos hd₁_pos.le hc_le]
  have hB_ne : B.Nonempty := card_pos.mp hB_pos
  have hQ_ne : Q.Nonempty := card_pos.mp hQ_pos
  have hmin_le : aQ ≤ aB := by
    have h1 : Q.min' hQ_ne ≤ B.min' hB_ne :=
      le_min' B hB_ne _ fun x hx ↦ min'_le Q x (hBQ hx)
    rwa [min'_congr_eq haQ hQ_ne (intArithProg_nonempty hQ_pos aQ d₁),
      min'_intArithProg hd₁_pos hQ_pos aQ,
      min'_congr_eq haB hB_ne (intArithProg_nonempty hB_pos aB d₂),
      min'_intArithProg hd₂_pos hB_pos aB] at h1
  have hmax_le : aB + ((#B : ℤ) - 1) * d₂ ≤ aQ + ((#Q : ℤ) - 1) * d₁ := by
    have h2 : B.max' hB_ne ≤ Q.max' hQ_ne :=
      max'_le B hB_ne _ fun x hx ↦ le_max' Q x (hBQ hx)
    rwa [max'_congr_eq haB hB_ne (intArithProg_nonempty hB_pos aB d₂),
      max'_intArithProg hd₂_pos hB_pos aB,
      max'_congr_eq haQ hQ_ne (intArithProg_nonempty hQ_pos aQ d₁),
      max'_intArithProg hd₁_pos hQ_pos aQ] at h2
  have hspan' : ((#B : ℤ) - 1) * c * d₁ ≤ ((#Q : ℤ) - 1) * d₁ := by
    have hspan : ((#B : ℤ) - 1) * (d₁ * c) ≤ ((#Q : ℤ) - 1) * d₁ := by rw [← hc]; linarith
    linear_combination hspan
  have hcle : ((#B : ℤ) - 1) * c ≤ (#Q : ℤ) - 1 := le_of_mul_le_mul_right hspan' hd₁_pos
  have hc1 : c = 1 := by
    by_contra hc_ne
    have h2le : ((#B : ℤ) - 1) * 2 ≤ ((#B : ℤ) - 1) * c :=
      mul_le_mul_of_nonneg_left (by omega : 2 ≤ c) (by omega : 0 ≤ (#B : ℤ) - 1)
    omega
  have habs_eq : |d'| = |d| := by
    change d₂ = d₁
    rw [hc, hc1, mul_one]
  exact abs_eq_abs.mp habs_eq

/-- If `B ⊆ Q ⊆ ℤ` with `2 ≤ #B`, `B` has common difference `d'`, `Q` has common difference `d`,
and `#Q < 2 * #B - 1`, then `B` is also an arithmetic progression with common difference `d`. -/
theorem IsIntArithProgWith.of_subset_of_card_lt {B Q : Finset ℤ} {d' d : ℤ}
    (hBQ : B ⊆ Q) (hB2 : 2 ≤ #B) (hB : B.IsIntArithProgWith d') (hQ : Q.IsIntArithProgWith d)
    (hcard : #Q < 2 * #B - 1) :
    B.IsIntArithProgWith d := by
  rcases hB.eq_or_neg_of_subset hBQ hB2 hQ hcard with rfl | rfl
  · exact hB
  · exact (isIntArithProgWith_neg_step_iff d B).mp hB

/-! ### 4. Minimal sumset rigidity in `ℤ` (`2k - 1` theorem) -/

/-- Minimal sumset cardinality lower bound in `ℤ`: for nonempty finite subsets `A, B ⊆ ℤ`,
`#A + #B - 1 ≤ #(A + B)`. -/
theorem card_add_ge_add_sub_one {A B : Finset ℤ} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A + B) :=
  cauchy_davenport_add_of_linearOrder_isCancelAdd hA hB

private lemma isIntArithProgWith_of_card_eq_two_of_card_add_le {A B : Finset ℤ}
    (hA : 2 ≤ #A) (hB2 : #B = 2) (hle : #(A + B) ≤ #A + #B - 1) :
    ∃ d > (0 : ℤ), A.IsIntArithProgWith d ∧ B.IsIntArithProgWith d := by
  have hA_ne : A.Nonempty := card_pos.mp (by omega)
  have hB_ne : B.Nonempty := card_pos.mp (by omega)
  set b₀ : ℤ := B.min' hB_ne
  set b₁ : ℤ := B.max' hB_ne
  have hb₀_mem : b₀ ∈ B := min'_mem B hB_ne
  have hb₁_mem : b₁ ∈ B := max'_mem B hB_ne
  have hb_lt : b₀ < b₁ := by
    by_contra hge
    push Not at hge
    have hsub : B ⊆ {b₀} := fun x hx ↦
      mem_singleton.mpr (le_antisymm ((le_max' B x hx).trans hge) (min'_le B x hx))
    have hc : #B ≤ 1 := (card_le_card hsub).trans (by simp)
    omega
  set d : ℤ := b₁ - b₀
  have hd_pos : 0 < d := sub_pos.mpr hb_lt
  have hB_eq : B = {b₀, b₁} := by
    refine (eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
    · rcases mem_insert.mp hx with rfl | hx'
      · exact hb₀_mem
      · exact (mem_singleton.mp hx') ▸ hb₁_mem
    · rw [card_pair hb_lt.ne, hB2]
  have hB_prog : B.IsIntArithProgWith d := by
    refine ⟨hd_pos.ne', b₀, ?_⟩
    rw [hB2, hB_eq]
    ext x
    simp only [mem_insert, mem_singleton, mem_intArithProg_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, by omega, by simp⟩
      · exact ⟨1, by omega, by simp [d]⟩
    · rintro ⟨i, hi, rfl⟩
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · left; simp
      · right; simp [d]
  set a_min : ℤ := A.min' hA_ne
  set a_max : ℤ := A.max' hA_ne
  have ha_min : a_min ∈ A := min'_mem A hA_ne
  have ha_max : a_max ∈ A := max'_mem A hA_ne
  have hmax_notMem : a_max + b₁ ∉ A + {b₀} := by
    intro hmem
    obtain ⟨a, ha, _, hsingleton, heq⟩ := mem_add.mp hmem
    rw [mem_singleton.mp hsingleton] at heq
    have hale : a ≤ a_max := le_max' A a ha
    omega
  have hmin_notMem : a_min + b₀ ∉ A + {b₁} := by
    intro hmem
    obtain ⟨a, ha, _, hsingleton, heq⟩ := mem_add.mp hmem
    rw [mem_singleton.mp hsingleton] at heq
    have hage : a_min ≤ a := min'_le A a ha
    omega
  have hsub_ins : insert (a_max + b₁) (A + {b₀}) ⊆ A + B :=
    insert_subset (add_mem_add ha_max hb₁_mem)
      (add_subset_add_left (singleton_subset_iff.mpr hb₀_mem))
  have hcard_ins : #(insert (a_max + b₁) (A + {b₀})) = #A + 1 := by
    rw [card_insert_of_notMem hmax_notMem, card_add_singleton]
  have hAB_eq : A + B = insert (a_max + b₁) (A + {b₀}) :=
    (eq_of_subset_of_card_le hsub_ins (by omega)).symm
  have hshift_sub : d +ᵥ (A.erase a_max) ⊆ A.erase a_min := by
    intro y hy
    obtain ⟨a, ha_er, rfl⟩ := mem_vadd_finset.mp hy
    obtain ⟨ha_ne, ha⟩ := mem_erase.mp ha_er
    have hmem_AB : a + b₁ ∈ A + B := add_mem_add ha hb₁_mem
    rw [hAB_eq, mem_insert] at hmem_AB
    have hab₀ : a + b₁ ∈ A + {b₀} :=
      hmem_AB.resolve_left fun h ↦ ha_ne (add_right_cancel h)
    obtain ⟨a', ha', _, hb₀', heq⟩ := mem_add.mp hab₀
    rw [mem_singleton.mp hb₀'] at heq
    have hda : d + a = a' := by linear_combination -heq
    rw [vadd_eq_add, hda]
    refine mem_erase.mpr ⟨fun hmin_eq ↦ hmin_notMem ?_, ha'⟩
    rw [← hmin_eq, heq]
    exact add_mem_add ha (mem_singleton_self b₁)
  have hshift_eq : d +ᵥ (A.erase a_max) = A.erase a_min := by
    refine eq_of_subset_of_card_le hshift_sub ?_
    rw [card_vadd_finset, card_erase_of_mem ha_min, card_erase_of_mem ha_max]
  have hsum_lhs : ∑ x ∈ d +ᵥ (A.erase a_max), x =
      ((#A : ℤ) - 1) * d + ((∑ x ∈ A, x) - a_max) := by
    have hvadd_img : d +ᵥ (A.erase a_max) = (A.erase a_max).image (d + ·) := by
      ext x; simp only [mem_vadd_finset, mem_image, vadd_eq_add]
    rw [hvadd_img, sum_image (fun _ _ _ _ hxy ↦ add_left_cancel hxy),
      sum_erase_eq_sub ha_max, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  have hspan_A : a_max - a_min = ((#A : ℤ) - 1) * d := by
    have heq_sum := congrArg (fun S : Finset ℤ ↦ ∑ x ∈ S, x) hshift_eq
    rw [hsum_lhs, sum_erase_eq_sub ha_min] at heq_sum
    linarith
  have hmem_step : ∀ i < #A, a_min + (i : ℤ) * d ∈ A := by
    intro i
    induction i with
    | zero => exact fun _ ↦ by simpa using ha_min
    | succ i ih =>
      intro hi
      have hmem_i : a_min + (i : ℤ) * d ∈ A := ih (Nat.lt_of_succ_lt hi)
      have hlt_max : a_min + (i : ℤ) * d < a_max := by
        have hmul : (i : ℤ) * d < ((#A : ℤ) - 1) * d :=
          mul_lt_mul_of_pos_right (by omega) hd_pos
        linarith
      have hvadd : d + (a_min + (i : ℤ) * d) ∈ d +ᵥ (A.erase a_max) :=
        mem_vadd_finset.mpr ⟨a_min + (i : ℤ) * d, mem_erase.mpr ⟨hlt_max.ne, hmem_i⟩, rfl⟩
      rw [hshift_eq] at hvadd
      convert (mem_erase.mp hvadd).2 using 1
      push_cast; ring
  refine ⟨d, hd_pos, ⟨hd_pos.ne', a_min, (eq_of_subset_of_card_le ?_ ?_).symm⟩, hB_prog⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_intArithProg_iff.mp hx
    exact hmem_step i hi
  · rw [card_intArithProg_of_ne_zero hd_pos.ne']

private lemma intArithProg_union_succ_base (a d : ℤ) {l : ℕ} (hl : 1 ≤ l) :
    intArithProg a d l ∪ intArithProg (a + d) d l = intArithProg a d (l + 1) := by
  ext x
  simp only [mem_union, mem_intArithProg_iff]
  constructor
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
    · exact ⟨i, by omega, rfl⟩
    · exact ⟨j + 1, by omega, by push_cast; ring⟩
  · rintro ⟨i, hi, rfl⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · exact Or.inl ⟨0, hl, rfl⟩
    · refine Or.inr ⟨i - 1, by omega, ?_⟩
      have hcast : ((i - 1 : ℕ) : ℤ) = (i : ℤ) - 1 := by omega
      rw [hcast]; ring

/-- **Minimal Sumset Rigidity in `ℤ`** (two-sided form): if `A, B ⊆ ℤ` satisfy `2 ≤ #A`, `2 ≤ #B`,
and `#(A + B) ≤ #A + #B - 1`, then there exists a positive integer `d > 0` such that both `A` and
`B` are arithmetic progressions with common difference `d`. -/
theorem exists_pos_isIntArithProgWith_of_card_add_le {A B : Finset ℤ}
    (hA : 2 ≤ #A) (hB : 2 ≤ #B) (hle : #(A + B) ≤ #A + #B - 1) :
    ∃ d > (0 : ℤ), A.IsIntArithProgWith d ∧ B.IsIntArithProgWith d := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, #B = m + 2 := ⟨#B - 2, by omega⟩
  induction m generalizing B with
  | zero =>
    exact isIntArithProgWith_of_card_eq_two_of_card_add_le hA hm hle
  | succ m ih =>
    set l : ℕ := m + 2
    have hl2 : 2 ≤ l := by omega
    have hB_card : #B = l + 1 := hm
    have hA_ne : A.Nonempty := card_pos.mp (by omega)
    have hB_ne : B.Nonempty := card_pos.mp (by omega)
    set a_min : ℤ := A.min' hA_ne
    set a_max : ℤ := A.max' hA_ne
    set b_min : ℤ := B.min' hB_ne
    set b_max : ℤ := B.max' hB_ne
    have hb_min : b_min ∈ B := min'_mem B hB_ne
    have hb_max : b_max ∈ B := max'_mem B hB_ne
    have hb_lt : b_min < b_max := by
      by_contra hge
      push Not at hge
      have hsub : B ⊆ {b_min} := fun x hx ↦
        mem_singleton.mpr (le_antisymm ((le_max' B x hx).trans hge) (min'_le B x hx))
      have hcard1 : #B ≤ 1 := (card_le_card hsub).trans (by simp)
      omega
    set B₁ : Finset ℤ := B.erase b_max
    set B₂ : Finset ℤ := B.erase b_min
    have hB₁_card : #B₁ = l := by rw [card_erase_of_mem hb_max, hB_card]; rfl
    have hB₂_card : #B₂ = l := by rw [card_erase_of_mem hb_min, hB_card]; rfl
    have hmax_notMem : a_max + b_max ∉ A + B₁ := by
      intro hmem
      obtain ⟨a, ha, b, hb, heq⟩ := mem_add.mp hmem
      obtain ⟨hb_ne, hbB⟩ := mem_erase.mp hb
      have hale : a ≤ a_max := le_max' A a ha
      have hblt : b < b_max := lt_of_le_of_ne (le_max' B b hbB) hb_ne
      omega
    have hmin_notMem : a_min + b_min ∉ A + B₂ := by
      intro hmem
      obtain ⟨a, ha, b, hb, heq⟩ := mem_add.mp hmem
      obtain ⟨hb_ne, hbB⟩ := mem_erase.mp hb
      have hage : a_min ≤ a := min'_le A a ha
      have hbgt : b_min < b := lt_of_le_of_ne (min'_le B b hbB) hb_ne.symm
      omega
    have hAB₁_le : #(A + B₁) ≤ #A + #B₁ - 1 := by
      have hsub : insert (a_max + b_max) (A + B₁) ⊆ A + B :=
        insert_subset (add_mem_add (max'_mem A hA_ne) hb_max)
          (add_subset_add_left (erase_subset _ _))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hmax_notMem] at hc
      rw [hB₁_card]
      omega
    have hAB₂_le : #(A + B₂) ≤ #A + #B₂ - 1 := by
      have hsub : insert (a_min + b_min) (A + B₂) ⊆ A + B :=
        insert_subset (add_mem_add (min'_mem A hA_ne) hb_min)
          (add_subset_add_left (erase_subset _ _))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem hmin_notMem] at hc
      rw [hB₂_card]
      omega
    obtain ⟨d₁, hd₁_pos, hAd₁, hB₁d₁⟩ := ih (hB₁_card.symm ▸ hl2) hAB₁_le hB₁_card
    obtain ⟨d₂, hd₂_pos, hAd₂, hB₂d₂⟩ := ih (hB₂_card.symm ▸ hl2) hAB₂_le hB₂_card
    have hd_eq : d₂ = d₁ := by
      rcases hAd₂.eq_or_neg_of_subset Subset.rfl hA hAd₁ (by omega) with rfl | hneg
      · rfl
      · omega
    rw [hd_eq] at hB₂d₂
    obtain ⟨_, u₁, hu₁⟩ := hB₁d₁
    obtain ⟨_, u₂, hu₂⟩ := hB₂d₂
    rw [hB₁_card] at hu₁
    rw [hB₂_card] at hu₂
    have hB₁_ne : B₁.Nonempty := card_pos.mp (by omega)
    have hB₂_ne : B₂.Nonempty := card_pos.mp (by omega)
    have hb_min_B₁ : b_min ∈ B₁ := mem_erase.mpr ⟨hb_lt.ne, hb_min⟩
    have hu₁_eq : u₁ = b_min := by
      have hmin₁ : B₁.min' hB₁_ne = u₁ :=
        (min'_congr_eq hu₁ hB₁_ne _).trans (min'_intArithProg hd₁_pos (by omega) u₁)
      have hmin₁' : B₁.min' hB₁_ne = b_min :=
        le_antisymm (min'_le B₁ b_min hb_min_B₁)
          (le_min' B₁ hB₁_ne b_min fun x hx ↦ min'_le B x (erase_subset _ _ hx))
      exact hmin₁.symm.trans hmin₁'
    rw [hu₁_eq] at hu₁
    have hb_step_B₁ : b_min + d₁ ∈ B₁ := by
      rw [hu₁, mem_intArithProg_iff]
      exact ⟨1, hl2, by simp⟩
    have hb_step_B₂ : b_min + d₁ ∈ B₂ :=
      mem_erase.mpr ⟨by omega, (mem_erase.mp hb_step_B₁).2⟩
    have hu₂_eq : u₂ = b_min + d₁ := by
      have hmin₂ : B₂.min' hB₂_ne = u₂ :=
        (min'_congr_eq hu₂ hB₂_ne _).trans (min'_intArithProg hd₁_pos (by omega) u₂)
      have hmin₂' : B₂.min' hB₂_ne = b_min + d₁ := by
        refine le_antisymm (min'_le B₂ _ hb_step_B₂) (le_min' B₂ hB₂_ne _ fun x hx ↦ ?_)
        obtain ⟨hx_ne_min, hxB⟩ := mem_erase.mp hx
        by_cases hx_max : x = b_max
        · subst hx_max
          exact (lt_of_le_of_ne (le_max' B _ (mem_erase.mp hb_step_B₁).2)
            (mem_erase.mp hb_step_B₁).1).le
        · have hxB₁ : x ∈ B₁ := mem_erase.mpr ⟨hx_max, hxB⟩
          rw [hu₁, mem_intArithProg_iff] at hxB₁
          obtain ⟨i, _, rfl⟩ := hxB₁
          have hi_pos : 1 ≤ i := by
            by_contra hi0
            have hi0' : i = 0 := by omega
            subst hi0'
            exact hx_ne_min (by simp)
          have hmul : d₁ ≤ (i : ℤ) * d₁ := by
            simpa using mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (i : ℤ)) hd₁_pos.le
          omega
      exact hmin₂.symm.trans hmin₂'
    rw [hu₂_eq] at hu₂
    have hB_union : B = B₁ ∪ B₂ := by
      ext x
      simp only [B₁, B₂, mem_union, mem_erase]
      refine ⟨fun hx ↦ ?_, fun h ↦ h.elim And.right And.right⟩
      by_cases h : x = b_max
      · exact Or.inr ⟨h ▸ hb_lt.ne', hx⟩
      · exact Or.inl ⟨h, hx⟩
    refine ⟨d₁, hd₁_pos, hAd₁, hd₁_pos.ne', b_min, ?_⟩
    rw [hB_card, hB_union, hu₁, hu₂, intArithProg_union_succ_base b_min d₁ (by omega)]

/-- **Minimal Sumset Rigidity in `ℤ`** (equal-cardinality form): if nonempty `A, B ⊆ ℤ` satisfy
`#A = #B` and `#(A + B) ≤ #A + #B - 1`, then there exists `d > 0` such that both `A` and `B` are
arithmetic progressions with common difference `d`. -/
theorem exists_pos_isIntArithProgWith_of_card_eq_of_card_add_le {A B : Finset ℤ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hAB : #A = #B) (hle : #(A + B) ≤ #A + #B - 1) :
    ∃ d > (0 : ℤ), A.IsIntArithProgWith d ∧ B.IsIntArithProgWith d := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hA.card_pos) with hA1 | hA2
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hA1.symm
    obtain ⟨b, rfl⟩ := card_eq_one.mp (hAB.symm.trans hA1.symm)
    exact ⟨1, zero_lt_one, isIntArithProgWith_singleton one_ne_zero a,
      isIntArithProgWith_singleton one_ne_zero b⟩
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hB.card_pos) with hB1 | hB2
    · omega
    · exact exists_pos_isIntArithProgWith_of_card_add_le hA2 hB2 hle

/-! ### 5. Cyclic subgroup lifting in `ZMod m` -/

/-- For `0 < m`, the cardinality of any additive subgroup `H : AddSubgroup (ZMod m)` divides `m`. -/
theorem natCard_addSubgroup_zmod_dvd {m : ℕ} (hm : 0 < m) (H : AddSubgroup (ZMod m)) :
    Nat.card H ∣ m := by
  have : NeZero m := ⟨hm.ne'⟩
  simpa [Nat.card_zmod] using H.card_addSubgroup_dvd_card

/-- For `0 < m` and `H : AddSubgroup (ZMod m)`, the quotient step `m / Nat.card H` is positive. -/
theorem div_natCard_addSubgroup_zmod_pos {m : ℕ} (hm : 0 < m) (H : AddSubgroup (ZMod m)) :
    0 < m / Nat.card H := by
  have : NeZero m := ⟨hm.ne'⟩
  exact Nat.div_pos (Nat.le_of_dvd hm (natCard_addSubgroup_zmod_dvd hm H)) Nat.card_pos

/-- For `0 < m` and any `H : AddSubgroup (ZMod m)`, an integer `x : ℤ` reduces modulo `m` into `H`
if and only if `((m / Nat.card H : ℕ) : ℤ) ∣ x`. -/
theorem intCast_mem_addSubgroup_zmod_iff_dvd {m : ℕ} (hm : 0 < m) (H : AddSubgroup (ZMod m))
    (x : ℤ) :
    (x : ZMod m) ∈ H ↔ ((m / Nat.card H : ℕ) : ℤ) ∣ x := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  have hex : ∃ n : ℕ, 0 < n ∧ (n : ZMod m) ∈ H :=
    ⟨m, hm, by simpa only [ZMod.natCast_self] using H.zero_mem⟩
  set d₀ : ℕ := Nat.find hex
  have hd₀_spec : 0 < d₀ ∧ (d₀ : ZMod m) ∈ H := Nat.find_spec hex
  have hd₀_pos : 0 < d₀ := hd₀_spec.1
  have hd₀_mem : ((d₀ : ℤ) : ZMod m) ∈ H := by simpa using hd₀_spec.2
  have hiff_d₀ : ∀ y : ℤ, (y : ZMod m) ∈ H ↔ (d₀ : ℤ) ∣ y := by
    intro y
    constructor
    · intro hy
      set r : ℤ := y % (d₀ : ℤ)
      set q : ℤ := y / (d₀ : ℤ)
      have hr_nonneg : 0 ≤ r := Int.emod_nonneg y (by omega)
      have hr_lt : r < (d₀ : ℤ) := Int.emod_lt_of_pos y (by omega)
      have hr_def : r = y - (d₀ : ℤ) * q := Int.emod_def y (d₀ : ℤ)
      have hr_mem : (r : ZMod m) ∈ H := by
        have hsub : (y : ZMod m) - q • ((d₀ : ℤ) : ZMod m) ∈ H :=
          H.sub_mem hy (H.zsmul_mem hd₀_mem q)
        have hcast_eq : (r : ZMod m) = (y : ZMod m) - q • ((d₀ : ℤ) : ZMod m) := by
          have h1 : (r : ZMod m) = ((y - q * (d₀ : ℤ) : ℤ) : ZMod m) := by
            congr 1; linear_combination hr_def
          rw [h1]; push_cast; simp [zsmul_eq_mul]
        rwa [hcast_eq]
      set rn : ℕ := r.toNat
      have hrn_eq : (rn : ℤ) = r := Int.toNat_of_nonneg hr_nonneg
      have hrn_lt : rn < d₀ := by omega
      have hrn_zero : rn = 0 := by
        by_contra hrn_ne
        have hrn_mem : (rn : ZMod m) ∈ H := by
          have : ((rn : ℤ) : ZMod m) ∈ H := hrn_eq ▸ hr_mem
          simpa using this
        exact Nat.find_min hex hrn_lt ⟨Nat.pos_of_ne_zero hrn_ne, hrn_mem⟩
      exact Int.dvd_of_emod_eq_zero (by omega : r = 0)
    · rintro ⟨q, rfl⟩
      have hcast : (((d₀ : ℤ) * q : ℤ) : ZMod m) = q • ((d₀ : ℤ) : ZMod m) := by
        push_cast; simp [zsmul_eq_mul, mul_comm]
      rw [hcast]
      exact H.zsmul_mem hd₀_mem q
  have hd₀_dvd_m : d₀ ∣ m := by
    have hm_mem : ((m : ℤ) : ZMod m) ∈ H := by
      simpa only [Int.cast_natCast, ZMod.natCast_self] using H.zero_mem
    exact Int.ofNat_dvd.mp ((hiff_d₀ m).mp hm_mem)
  obtain ⟨q₀, hmq₀⟩ := hd₀_dvd_m
  have hq₀_pos : 0 < q₀ := by
    by_contra hq0
    have hq0' : q₀ = 0 := by omega
    rw [hq0', mul_zero] at hmq₀; omega
  let toH : Fin q₀ → H := fun i ↦
    ⟨((i.val * d₀ : ℕ) : ZMod m), by
      have : (((i.val * d₀ : ℕ) : ℤ) : ZMod m) ∈ H :=
        (hiff_d₀ (i.val * d₀ : ℕ)).mpr ⟨i.val, by push_cast; ring⟩
      simpa using this⟩
  have hbij : Function.Bijective toH := by
    constructor
    · intro i j hij
      apply Fin.ext
      have hval : ((i.val * d₀ : ℕ) : ZMod m) = ((j.val * d₀ : ℕ) : ZMod m) :=
        congrArg Subtype.val hij
      have hmod : (m : ℤ) ∣ ((i.val * d₀ : ℕ) : ℤ) - ((j.val * d₀ : ℕ) : ℤ) := by
        rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
        simpa using hval.symm
      obtain ⟨c, hc⟩ := hmod
      have hc' : (d₀ : ℤ) * ((i.val : ℤ) - (j.val : ℤ) - (q₀ : ℤ) * c) = 0 := by
        have hmq_int : (m : ℤ) = (d₀ : ℤ) * (q₀ : ℤ) := by exact_mod_cast hmq₀
        rw [hmq_int] at hc
        push_cast at hc
        linear_combination hc
      have hrel : (i.val : ℤ) - (j.val : ℤ) = (q₀ : ℤ) * c := by
        rcases mul_eq_zero.mp hc' with hd0 | hsub
        · omega
        · linear_combination hsub
      have hi_lt : i.val < q₀ := i.isLt
      have hj_lt : j.val < q₀ := j.isLt
      have hc0 : c = 0 := by
        by_contra hc_ne
        rcases lt_or_gt_of_ne hc_ne with hneg | hpos
        · linarith [mul_le_mul_of_nonneg_left (by omega : c ≤ -1) (by omega : (0 : ℤ) ≤ q₀)]
        · have hge : (q₀ : ℤ) ≤ (q₀ : ℤ) * c := by
            simpa using mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ c) (by omega : (0 : ℤ) ≤ q₀)
          omega
      rw [hc0, mul_zero] at hrel; omega
    · rintro ⟨z, hz⟩
      have hz_val_lt : z.val < m := z.val_lt
      have hz_cast : ((z.val : ℕ) : ZMod m) = z := ZMod.natCast_zmod_val z
      have hz_int : ((z.val : ℤ) : ZMod m) ∈ H := by simpa [hz_cast] using hz
      obtain ⟨k, hk⟩ : d₀ ∣ z.val := Int.ofNat_dvd.mp ((hiff_d₀ z.val).mp hz_int)
      have hk_lt : k < q₀ := by
        rw [hk, hmq₀] at hz_val_lt
        exact Nat.lt_of_mul_lt_mul_left hz_val_lt
      refine ⟨⟨k, hk_lt⟩, Subtype.ext ?_⟩
      change ((k * d₀ : ℕ) : ZMod m) = z
      rw [mul_comm, ← hk, hz_cast]
  have hcard_H : Nat.card H = q₀ := by
    rw [← Nat.card_eq_of_bijective toH hbij, Nat.card_fin]
  have hd₀_eq : d₀ = m / Nat.card H := by
    rw [hcard_H, hmq₀, Nat.mul_div_left d₀ hq₀_pos]
  rw [← hd₀_eq]
  exact hiff_d₀ x

/-- Lifting an additive subgroup `H : AddSubgroup (ZMod m)` (`0 < m`) to `[0, m] ∩ ℤ` yields the
exact arithmetic progression `intArithProg 0 (m / Nat.card H) (Nat.card H + 1)`. -/
theorem filter_Icc_mem_addSubgroup_eq_intArithProg {m : ℕ} (hm : 0 < m)
    (H : AddSubgroup (ZMod m)) [DecidablePred (· ∈ H)] :
    (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod m) ∈ H) =
      intArithProg 0 ((m / Nat.card H : ℕ) : ℤ) (Nat.card H + 1) := by
  have hd_pos : 0 < m / Nat.card H := div_natCard_addSubgroup_zmod_pos hm H
  have hdh : (m / Nat.card H) * Nat.card H = m :=
    Nat.div_mul_cancel (natCard_addSubgroup_zmod_dvd hm H)
  ext x
  simp only [mem_filter, mem_Icc, intCast_mem_addSubgroup_zmod_iff_dvd hm H,
    mem_intArithProg_iff, zero_add]
  constructor
  · rintro ⟨⟨hx0, hxm⟩, ⟨q, rfl⟩⟩
    have hq0 : 0 ≤ q := by
      by_contra hq_neg
      push Not at hq_neg
      exact absurd (mul_neg_of_pos_of_neg (by exact_mod_cast hd_pos) hq_neg) (not_lt.mpr hx0)
    set i : ℕ := q.toNat
    have hi_eq : (i : ℤ) = q := Int.toNat_of_nonneg hq0
    have hi_le : i ≤ Nat.card H := by
      have hm_eq : (m : ℤ) = ((m / Nat.card H : ℕ) : ℤ) * (Nat.card H : ℤ) := by
        exact_mod_cast hdh.symm
      rw [← hi_eq, hm_eq] at hxm
      exact_mod_cast le_of_mul_le_mul_left hxm (by exact_mod_cast hd_pos)
    exact ⟨i, Nat.lt_succ_of_le hi_le, by rw [hi_eq, mul_comm]⟩
  · rintro ⟨i, hi, rfl⟩
    have hi_le : i ≤ Nat.card H := Nat.lt_succ_iff.mp hi
    refine ⟨⟨mul_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg _), ?_⟩, ⟨i, mul_comm _ _⟩⟩
    have hmul_nat : i * (m / Nat.card H) ≤ m := by
      calc i * (m / Nat.card H) ≤ Nat.card H * (m / Nat.card H) := Nat.mul_le_mul_right _ hi_le
        _ = (m / Nat.card H) * Nat.card H := mul_comm _ _
        _ = m := hdh
    exact_mod_cast hmul_nat

/-- The lift of `H : AddSubgroup (ZMod m)` (`0 < m`) to `[0, m] ∩ ℤ` has cardinality
`Nat.card H + 1`. -/
theorem card_filter_Icc_mem_addSubgroup {m : ℕ} (hm : 0 < m)
    (H : AddSubgroup (ZMod m)) [DecidablePred (· ∈ H)] :
    #((Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod m) ∈ H)) = Nat.card H + 1 := by
  rw [filter_Icc_mem_addSubgroup_eq_intArithProg hm H, card_intArithProg_of_ne_zero]
  exact_mod_cast (div_natCard_addSubgroup_zmod_pos hm H).ne'

/-- The lift of `H : AddSubgroup (ZMod m)` (`0 < m`) to `[0, m] ∩ ℤ` is an arithmetic progression
with common difference `((m / Nat.card H : ℕ) : ℤ)`. -/
theorem isIntArithProgWith_filter_Icc_mem_addSubgroup {m : ℕ} (hm : 0 < m)
    (H : AddSubgroup (ZMod m)) [DecidablePred (· ∈ H)] :
    ((Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod m) ∈ H)).IsIntArithProgWith
      ((m / Nat.card H : ℕ) : ℤ) := by
  rw [filter_Icc_mem_addSubgroup_eq_intArithProg hm H]
  refine isIntArithProgWith_intArithProg ?_ 0 (Nat.card H + 1)
  exact_mod_cast (div_natCard_addSubgroup_zmod_pos hm H).ne'

/-- For `0 < m` and a nonempty subset `s : Finset (ZMod m)`, `#s.addStabilizer` divides `m`. -/
theorem card_addStabilizer_dvd_modulus {m : ℕ} (hm : 0 < m) {s : Finset (ZMod m)}
    (hs : s.Nonempty) :
    #s.addStabilizer ∣ m := by
  rw [card_addStabilizer_eq_natCard hs]
  exact natCard_addSubgroup_zmod_dvd hm (AddAction.stabilizer (ZMod m) s)

/-- For `0 < m` and a nonempty subset `s : Finset (ZMod m)`, `0 < m / #s.addStabilizer`. -/
theorem div_card_addStabilizer_pos {m : ℕ} (hm : 0 < m) {s : Finset (ZMod m)}
    (hs : s.Nonempty) :
    0 < m / #s.addStabilizer := by
  rw [card_addStabilizer_eq_natCard hs]
  exact div_natCard_addSubgroup_zmod_pos hm (AddAction.stabilizer (ZMod m) s)

/-- Integer-cast positivity `0 < ((m / #s.addStabilizer : ℕ) : ℤ)` for `0 < m` and nonempty
`s : Finset (ZMod m)`. -/
theorem natCast_div_card_addStabilizer_pos {m : ℕ} (hm : 0 < m) {s : Finset (ZMod m)}
    (hs : s.Nonempty) :
    0 < ((m / #s.addStabilizer : ℕ) : ℤ) := by
  exact_mod_cast div_card_addStabilizer_pos hm hs

/-- Lifting `s.addStabilizer` (`0 < m`, `s : Finset (ZMod m)` nonempty) to `[0, m] ∩ ℤ` yields
`intArithProg 0 (m / #s.addStabilizer) (#s.addStabilizer + 1)`. -/
theorem filter_Icc_mem_addStabilizer_eq_intArithProg {m : ℕ} (hm : 0 < m) {s : Finset (ZMod m)}
    (hs : s.Nonempty) :
    (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod m) ∈ s.addStabilizer) =
      intArithProg 0 ((m / #s.addStabilizer : ℕ) : ℤ) (#s.addStabilizer + 1) := by
  classical
  have hcongr :
      (Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod m) ∈ s.addStabilizer) =
        (Finset.Icc (0 : ℤ) m).filter
          (fun x : ℤ ↦ (x : ZMod m) ∈ AddAction.stabilizer (ZMod m) s) :=
    filter_congr fun _ _ ↦ mem_addStabilizer_iff_mem_stabilizer hs
  rw [hcongr, filter_Icc_mem_addSubgroup_eq_intArithProg hm (AddAction.stabilizer (ZMod m) s),
    ← card_addStabilizer_eq_natCard hs]

/-- The lift of `s.addStabilizer` to `[0, m] ∩ ℤ` has cardinality `#s.addStabilizer + 1`. -/
theorem card_filter_Icc_mem_addStabilizer {m : ℕ} (hm : 0 < m) {s : Finset (ZMod m)}
    (hs : s.Nonempty) :
    #((Finset.Icc (0 : ℤ) m).filter (fun x : ℤ ↦ (x : ZMod m) ∈ s.addStabilizer)) =
      #s.addStabilizer + 1 := by
  rw [filter_Icc_mem_addStabilizer_eq_intArithProg hm hs,
    card_intArithProg_of_ne_zero (natCast_div_card_addStabilizer_pos hm hs).ne']

/-- The lift of `s.addStabilizer` to `[0, m] ∩ ℤ` is an arithmetic progression with common
difference `((m / #s.addStabilizer : ℕ) : ℤ)`. -/
theorem isIntArithProgWith_filter_Icc_mem_addStabilizer {m : ℕ} (hm : 0 < m)
    {s : Finset (ZMod m)} (hs : s.Nonempty) :
    ((Finset.Icc (0 : ℤ) m).filter
      (fun x : ℤ ↦ (x : ZMod m) ∈ s.addStabilizer)).IsIntArithProgWith
      ((m / #s.addStabilizer : ℕ) : ℤ) := by
  rw [filter_Icc_mem_addStabilizer_eq_intArithProg hm hs]
  exact isIntArithProgWith_intArithProg (natCast_div_card_addStabilizer_pos hm hs).ne' 0 _

/-! ### 6. Balanced tail translation in `ℤ` -/

private lemma exists_zero_or_one_of_step_le_two {u : ℕ → ℤ} {N : ℕ}
    (hu0 : u 0 ≤ 0) (huN : 0 ≤ u N) (hstep : ∀ n, u (n + 1) ≤ u n + 2) :
    ∃ n ≤ N, u n = 0 ∨ u n = 1 := by
  induction N with
  | zero => exact ⟨0, le_rfl, Or.inl (by omega)⟩
  | succ N ih =>
    by_cases hN : 0 ≤ u N
    · obtain ⟨n, hn, hu⟩ := ih hN
      exact ⟨n, Nat.le_succ_of_le hn, hu⟩
    · have hbd : u (N + 1) ≤ u N + 2 := hstep N
      exact ⟨N + 1, le_rfl, by omega⟩

private lemma card_tails_partition (T : Finset ℤ) (m : ℕ) :
    #(T.filter (0 ≤ ·)) + #(T.filter (· < -(m : ℤ))) +
      #(T.filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = #T := by
  have hsplit₁ : #(T.filter (0 ≤ ·)) + #(T.filter (fun x ↦ ¬ 0 ≤ x)) = #T :=
    card_filter_add_card_filter_not (0 ≤ ·)
  have hneg_eq : T.filter (fun x : ℤ ↦ ¬ 0 ≤ x) = T.filter (· < 0) :=
    filter_congr fun _ _ ↦ not_le
  have hsplit₂ :
      #((T.filter (· < 0)).filter (· < -(m : ℤ))) +
        #((T.filter (· < 0)).filter (fun x ↦ ¬ x < -(m : ℤ))) = #(T.filter (· < 0)) :=
    card_filter_add_card_filter_not (· < -(m : ℤ))
  have hf₁ : (T.filter (· < 0)).filter (· < -(m : ℤ)) = T.filter (· < -(m : ℤ)) := by
    ext x; simp only [mem_filter]; exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, by omega⟩, h.2⟩⟩
  have hf₂ :
      (T.filter (· < 0)).filter (fun x : ℤ ↦ ¬ x < -(m : ℤ)) =
        T.filter (fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) := by
    ext x; simp only [mem_filter, not_lt]; tauto
  rw [hneg_eq] at hsplit₁
  rw [hf₁, hf₂] at hsplit₂
  omega

/-- **Balanced tail translation in `ℤ`**: for every finite set `S : Finset ℤ` and `m : ℕ`, there
exist a shift `t : ℤ` and natural numbers `k, τ : ℕ` with `τ ≤ 1` and `τ ≤ k` such that
`(t +ᵥ S) ∩ [0, ∞)` has cardinality `k`, `(t +ᵥ S) ∩ (-∞, -m)` has cardinality `k - τ`, and
`(t +ᵥ S) ∩ [-m, 0)` has cardinality `#S - (2 * k - τ)`. -/
theorem exists_vadd_card_tails_balanced (S : Finset ℤ) (m : ℕ) :
    ∃ (t : ℤ) (k τ : ℕ), τ ≤ 1 ∧ τ ≤ k ∧
      #((t +ᵥ S).filter (0 ≤ ·)) = k ∧
      #((t +ᵥ S).filter (· < -(m : ℤ))) = k - τ ∧
      #((t +ᵥ S).filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = #S - (2 * k - τ) := by
  rcases S.eq_empty_or_nonempty with rfl | hS_ne
  · exact ⟨0, 0, 0, by omega, le_rfl, by simp, by simp, by simp⟩
  set f : ℤ → ℕ := fun t ↦ #((t +ᵥ S).filter (0 ≤ ·))
  set g : ℤ → ℕ := fun t ↦ #((t +ᵥ S).filter (· < -(m : ℤ)))
  have hf_eq : ∀ t : ℤ, f t = #(S.filter fun s ↦ -t ≤ s) := by
    intro t
    have hmap : (t +ᵥ S).filter (0 ≤ ·) = t +ᵥ S.filter (fun s ↦ -t ≤ s) := by
      ext x
      simp only [mem_filter, mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hx0⟩
        exact ⟨s, ⟨hs, by omega⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hts⟩, rfl⟩
        exact ⟨⟨s, hs, rfl⟩, by omega⟩
    dsimp only [f]
    rw [hmap, card_vadd_finset]
  have hg_eq : ∀ t : ℤ, g t = #(S.filter fun s ↦ s < -t - (m : ℤ)) := by
    intro t
    have hmap : (t +ᵥ S).filter (· < -(m : ℤ)) = t +ᵥ S.filter (fun s ↦ s < -t - (m : ℤ)) := by
      ext x
      simp only [mem_filter, mem_vadd_finset, vadd_eq_add]
      constructor
      · rintro ⟨⟨s, hs, rfl⟩, hxm⟩
        exact ⟨s, ⟨hs, by omega⟩, rfl⟩
      · rintro ⟨s, ⟨hs, hsm⟩, rfl⟩
        exact ⟨⟨s, hs, rfl⟩, by omega⟩
    dsimp only [g]
    rw [hmap, card_vadd_finset]
  have hf_step : ∀ t : ℤ, f (t + 1) ≤ f t + 1 := by
    intro t
    rw [hf_eq (t + 1), hf_eq t]
    refine (card_le_card fun s hs ↦ ?_).trans (card_insert_le (-(t + 1)) _)
    obtain ⟨hsS, hle⟩ := mem_filter.mp hs
    by_cases heq : s = -(t + 1)
    · exact mem_insert.mpr (Or.inl heq)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hsS, by omega⟩))
  have hg_step : ∀ t : ℤ, g t ≤ g (t + 1) + 1 := by
    intro t
    rw [hg_eq t, hg_eq (t + 1)]
    refine (card_le_card fun s hs ↦ ?_).trans (card_insert_le (-(t + 1) - (m : ℤ)) _)
    obtain ⟨hsS, hlt⟩ := mem_filter.mp hs
    by_cases heq : s = -(t + 1) - (m : ℤ)
    · exact mem_insert.mpr (Or.inl heq)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hsS, by omega⟩))
  set s_min : ℤ := S.min' hS_ne
  set s_max : ℤ := S.max' hS_ne
  set t₀ : ℤ := -s_max - (m : ℤ) - 1
  set t₁ : ℤ := -s_min
  have ht_le : t₀ ≤ t₁ := by
    have hmin_le : s_min ≤ s_max := min'_le S s_max (max'_mem S hS_ne)
    omega
  set N : ℕ := (t₁ - t₀).toNat
  have htN : t₀ + (N : ℤ) = t₁ := by
    have hcast : (N : ℤ) = t₁ - t₀ := Int.toNat_of_nonneg (by omega)
    omega
  have hf₀ : f t₀ = 0 := by
    rw [hf_eq t₀, card_eq_zero, filter_eq_empty_iff]
    exact fun s hs ↦ by have := le_max' S s hs; omega
  have hgN : g t₁ = 0 := by
    rw [hg_eq t₁, card_eq_zero, filter_eq_empty_iff]
    exact fun s hs ↦ by have := min'_le S s hs; omega
  let u : ℕ → ℤ := fun n ↦ (f (t₀ + (n : ℤ)) : ℤ) - (g (t₀ + (n : ℤ)) : ℤ)
  have hu0 : u 0 ≤ 0 := by simp only [u, Nat.cast_zero, add_zero, hf₀]; omega
  have huN : 0 ≤ u N := by simp only [u, htN, hgN]; omega
  have hustep : ∀ n : ℕ, u (n + 1) ≤ u n + 2 := by
    intro n
    have h1 := hf_step (t₀ + (n : ℤ))
    have h2 := hg_step (t₀ + (n : ℤ))
    have hadd : t₀ + ((n + 1 : ℕ) : ℤ) = t₀ + (n : ℤ) + 1 := by push_cast; ring
    simp only [u, hadd]; omega
  obtain ⟨n, _, hun⟩ := exists_zero_or_one_of_step_le_two hu0 huN hustep
  set t : ℤ := t₀ + (n : ℤ)
  have hpart := card_tails_partition (t +ᵥ S) m
  rw [card_vadd_finset] at hpart
  rcases hun with hu_zero | hu_one
  · refine ⟨t, f t, 0, by omega, Nat.zero_le _, rfl, ?_, ?_⟩
    · change (f t : ℤ) - (g t : ℤ) = 0 at hu_zero
      change g t = f t - 0; omega
    · change (f t : ℤ) - (g t : ℤ) = 0 at hu_zero
      change f t + g t + #((t +ᵥ S).filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = #S at hpart
      omega
  · refine ⟨t, f t, 1, le_rfl, ?_, rfl, ?_, ?_⟩
    · change (f t : ℤ) - (g t : ℤ) = 1 at hu_one; omega
    · change (f t : ℤ) - (g t : ℤ) = 1 at hu_one
      change g t = f t - 1; omega
    · change (f t : ℤ) - (g t : ℤ) = 1 at hu_one
      change f t + g t + #((t +ᵥ S).filter fun x ↦ -(m : ℤ) ≤ x ∧ x < 0) = #S at hpart
      omega

/-! ### 7. Bollobás–Leader–Tiba three-translates stability conjecture and concrete witnesses -/

/-- **Bollobás–Leader–Tiba Three-Translates Stability Conjecture**
(Bollobás, Leader, and Tiba, *A Strengthening of Freiman's `3k - 4` Theorem*, 2022): for every
`δ > 0`, there exists `ε > 0` such that whenever `A, B : Finset ℤ` satisfy `#A = #B` and
`#(A + {b₁, b₂, b₃}) ≤ (2 + ε) * #A - 1` for all `b₁, b₂, b₃ ∈ B`, there exist finite arithmetic
progressions `P, Q : Finset ℤ` with a common difference `d` such that `B ⊆ Q`,
`#(A ∆ P) ≤ δ * #A`, and `#(B ∆ Q) ≤ δ * #A`. -/
def ThreeTranslatesStabilityConjecture : Prop :=
  ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ A B : Finset ℤ, #A = #B →
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
      (#(A + {b₁, b₂, b₃}) : ℝ) ≤ (2 + ε) * (#A : ℝ) - 1) →
    ∃ P Q : Finset ℤ, ∃ d : ℤ,
      P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧ B ⊆ Q ∧
      (#(symmDiff A P) : ℝ) ≤ δ * (#A : ℝ) ∧
      (#(symmDiff B Q) : ℝ) ≤ δ * (#A : ℝ)

/-- Definitional unfolding of `Finset.ThreeTranslatesStabilityConjecture`. -/
theorem threeTranslatesStabilityConjecture_def :
    ThreeTranslatesStabilityConjecture =
      (∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ A B : Finset ℤ, #A = #B →
        (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
          (#(A + {b₁, b₂, b₃}) : ℝ) ≤ (2 + ε) * (#A : ℝ) - 1) →
        ∃ P Q : Finset ℤ, ∃ d : ℤ,
          P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧ B ⊆ Q ∧
          (#(symmDiff A P) : ℝ) ≤ δ * (#A : ℝ) ∧
          (#(symmDiff B Q) : ℝ) ≤ δ * (#A : ℝ)) :=
  rfl

/-- Logical equivalence unfolding `Finset.ThreeTranslatesStabilityConjecture`. -/
@[grind =]
theorem threeTranslatesStabilityConjecture_iff :
    ThreeTranslatesStabilityConjecture ↔
      ∀ δ > (0 : ℝ), ∃ ε > (0 : ℝ), ∀ A B : Finset ℤ, #A = #B →
        (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
          (#(A + {b₁, b₂, b₃}) : ℝ) ≤ (2 + ε) * (#A : ℝ) - 1) →
        ∃ P Q : Finset ℤ, ∃ d : ℤ,
          P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧ B ⊆ Q ∧
          (#(symmDiff A P) : ℝ) ≤ δ * (#A : ℝ) ∧
          (#(symmDiff B Q) : ℝ) ≤ δ * (#A : ℝ) :=
  Iff.rfl

/-- Conditional consequence of `ThreeTranslatesStabilityConjecture`: the shared common difference
`d` of the approximating progressions `P` and `Q` can always be chosen strictly positive
(`d > 0`). -/
theorem ThreeTranslatesStabilityConjecture.exists_pos_step
    (hConj : ThreeTranslatesStabilityConjecture) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > (0 : ℝ), ∀ A B : Finset ℤ, #A = #B →
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, ∀ b₃ ∈ B,
        (#(A + {b₁, b₂, b₃}) : ℝ) ≤ (2 + ε) * (#A : ℝ) - 1) →
      ∃ P Q : Finset ℤ, ∃ d > (0 : ℤ),
        P.IsIntArithProgWith d ∧ Q.IsIntArithProgWith d ∧ B ⊆ Q ∧
        (#(symmDiff A P) : ℝ) ≤ δ * (#A : ℝ) ∧
        (#(symmDiff B Q) : ℝ) ≤ δ * (#A : ℝ) := by
  obtain ⟨ε, hε, hε_prop⟩ := hConj δ hδ
  refine ⟨ε, hε, fun A B hAB h3 ↦ ?_⟩
  obtain ⟨P, Q, d, hP, hQ, hBQ, hAP, hBQ_diff⟩ := hε_prop A B hAB h3
  rcases lt_or_gt_of_ne hP.ne_zero with hneg | hpos
  · exact ⟨P, Q, -d, neg_pos.mpr hneg, (isIntArithProgWith_neg_step_iff d P).mpr hP,
      (isIntArithProgWith_neg_step_iff d Q).mpr hQ, hBQ, hAP, hBQ_diff⟩
  · exact ⟨P, Q, d, hpos, hP, hQ, hBQ, hAP, hBQ_diff⟩

/-- Concrete positive witness: `intArithProg 2 3 5 = {2, 5, 8, 11, 14}` is a 5-term arithmetic
progression with common difference `3`. -/
theorem isIntArithProgWith_two_three_five :
    (intArithProg 2 3 5).IsIntArithProgWith 3 :=
  isIntArithProgWith_intArithProg (by decide) 2 5

/-- Concrete negative witness: `{0, 1, 3} ⊆ ℤ` is not an arithmetic progression. -/
theorem not_isIntArithProg_zero_one_three :
    ¬ ({0, 1, 3} : Finset ℤ).IsIntArithProg := by
  intro h
  obtain ⟨d, hd_pos, _, a, ha⟩ := (isIntArithProg_iff_exists_pos _).mp h
  set T : Finset ℤ := {0, 1, 3}
  have hcard : #T = 3 := by decide
  have hT_ne : T.Nonempty := ⟨0, by simp [T]⟩
  rw [hcard] at ha
  have hmin : T.min' hT_ne = a :=
    (min'_congr_eq ha hT_ne _).trans (min'_intArithProg hd_pos (by decide) a)
  have hmax : T.max' hT_ne = a + ((3 : ℤ) - 1) * d :=
    (max'_congr_eq ha hT_ne _).trans (max'_intArithProg hd_pos (by decide) a)
  have hmin_val : T.min' hT_ne = 0 := by
    refine le_antisymm (min'_le T 0 (by simp [T])) (le_min' T hT_ne 0 fun x hx ↦ ?_)
    simp only [T, mem_insert, mem_singleton] at hx; omega
  have hmax_val : T.max' hT_ne = 3 := by
    refine le_antisymm (max'_le T hT_ne 3 fun x hx ↦ ?_) (le_max' T 3 (by simp [T]))
    simp only [T, mem_insert, mem_singleton] at hx; omega
  omega

/-- Sharpness witness for `IsIntArithProgWith.eq_or_neg_of_subset`: at the boundary
`#Q = 2 * #B - 1` (`B = {0, 2}`, `Q = {0, 1, 2}`), `B ⊆ Q`, `2 ≤ #B`, `B` has common difference
`2`, and `Q` has common difference `1`, yet `2 ≠ 1 ∧ 2 ≠ -1`. -/
theorem exists_subset_isIntArithProgWith_card_eq_two_mul_sub_one_step_ne :
    ∃ B Q : Finset ℤ, ∃ d' d : ℤ,
      B ⊆ Q ∧ 2 ≤ #B ∧ B.IsIntArithProgWith d' ∧ Q.IsIntArithProgWith d ∧
      #Q = 2 * #B - 1 ∧ d' ≠ d ∧ d' ≠ -d := by
  refine ⟨intArithProg 0 2 2, intArithProg 0 1 3, 2, 1, ?_, ?_,
    isIntArithProgWith_intArithProg (by decide) 0 2,
    isIntArithProgWith_intArithProg (by decide) 0 3, ?_, by decide, by decide⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_intArithProg_iff.mp hx
    exact mem_intArithProg_iff.mpr ⟨2 * i, by omega, by push_cast; ring⟩
  · rw [card_intArithProg_of_ne_zero (by decide)]
  · rw [card_intArithProg_of_ne_zero (by decide), card_intArithProg_of_ne_zero (by decide)]

end Finset

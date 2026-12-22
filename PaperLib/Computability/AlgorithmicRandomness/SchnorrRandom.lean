module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.UniversalTest
public import PaperLib.Computability.ComputableAnalysis.CauchyReal

import Mathlib.Computability.Halting
import TauCeti.Computability.RE

/-!
# Schnorr Randomness and Total Solovay Tests

This module develops Schnorr tests, Schnorr randomness, finite cylinder-list unions, total
Solovay tests, and the Downey–Griffiths characterization of Schnorr randomness via total Solovay
tests on binary Cantor space `ℕ → Bool` under standard Lean axioms:

- **Schnorr tests and Schnorr randomness**: `Computability.IsSchnorrTest` refines
  `Computability.IsMartinLofTest` by requiring a uniformly computable rational approximation family
  `μ : ℕ → ℕ → ℚ` satisfying `|(fairCoinMeasure (V m)).toReal - μ m k| ≤ 2 ^ (-k)` for all
  `m, k : ℕ`. `Computability.IsSchnorrRandom` defines Schnorr randomness as avoidance of
  `⋂ m : ℕ, V m` for every Schnorr test `V`, proving that Martin-Löf randomness implies Schnorr
  randomness, no computable sequence is Schnorr random, and Schnorr randomness has fair-coin
  measure `1`.
- **Total Solovay tests**: `Computability.cylinderListSet L` denotes the clopen union
  `⋃ σ ∈ L, PiNat.wordCylinder σ`, `Computability.IsTotalSolovayTest S` requires `Computable S`
  together with summability of `n ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal` and
  `cauchyRepReal.IsComputablePoint` of its sum, and `Computability.CapturesTotalSolovay S X`
  records infinitely-often capture `∃ᶠ n in Filter.atTop, X ∈ cylinderListSet (S n)`.
- **Downey–Griffiths characterization theorem and witnesses**:
  `Computability.isSchnorrRandom_iff_forall_totalSolovay` proves under standard Lean axioms
  that `X : ℕ → Bool` is Schnorr random if and only if no total Solovay test captures `X`,
  accompanied by positive and negative witnesses for Schnorr tests, total Solovay tests, and
  Schnorr random sequences.

## Main declarations

- `Computability.IsSchnorrTest`, `Computability.isSchnorrTest_def`,
  `Computability.isSchnorrTest_iff`, `Computability.IsSchnorrTest.isMartinLofTest`,
  `Computability.IsSchnorrTest.isComputableMap_measure`,
  `Computability.IsSchnorrTest.isComputablePoint_measure`,
  `Computability.IsSchnorrTest.isComputablePoint_tsum_measure`.
- `Computability.IsSchnorrRandom`, `Computability.isSchnorrRandom_def`,
  `Computability.isSchnorrRandom_iff`, `Computability.not_isSchnorrRandom_iff`,
  `Computability.IsMartinLofRandom.isSchnorrRandom`,
  `Computability.not_isSchnorrRandom_of_computable`,
  `Computability.countable_isSchnorrTest`, `Computability.ae_isSchnorrRandom`,
  `Computability.fairCoinMeasure_isSchnorrRandom`.
- `Computability.cylinderListSet`, `Computability.cylinderListSet_def`,
  `Computability.mem_cylinderListSet_iff`, `Computability.cylinderListMeasureRat`,
  `Computability.IsTotalSolovayTest`, `Computability.isTotalSolovayTest_def`,
  `Computability.isTotalSolovayTest_iff`, `Computability.IsTotalSolovayTest.computable`,
  `Computability.IsTotalSolovayTest.summable_measure`,
  `Computability.IsTotalSolovayTest.isComputablePoint_tsum`,
  `Computability.IsTotalSolovayTest.isSolovayTest`, `Computability.CapturesTotalSolovay`,
  `Computability.capturesTotalSolovay_def`, `Computability.capturesTotalSolovay_iff`.
- `Computability.isSchnorrRandom_iff_forall_totalSolovay`,
  `Computability.not_isSchnorrRandom_iff_exists_totalSolovay`.
- `Computability.exists_isSchnorrTest`, `Computability.exists_not_isSchnorrTest`,
  `Computability.exists_isMartinLofTest_not_isSchnorrTest`,
  `Computability.exists_isTotalSolovayTest`, `Computability.exists_not_isTotalSolovayTest`,
  `Computability.exists_capturesTotalSolovay`, `Computability.exists_not_capturesTotalSolovay`,
  `Computability.exists_isSchnorrRandom`, `Computability.exists_not_isSchnorrRandom`.

## References

* Ivan Titov, *Variants of Solovay reducibility*, arXiv:2410.15563 (2024) (source licensed under
  CC BY 4.0).
-/

public section

namespace Computability

open scoped ENNReal

section SchnorrTestsAndRandomness

private lemma rePred_and {α : Type*} [Primcodable α] {p q : α → Prop}
    (hp : REPred p) (hq : REPred q) : REPred (fun a ↦ p a ∧ q a) :=
  (hp.bind (hq.comp Computable.fst).to₂).of_eq fun a ↦ Part.ext fun u ↦ by cases u; simp

private lemma exists_code_for_pair {R : ℕ × List Bool → Prop} (hR : REPred R) :
    ∃ c : Nat.Partrec.Code,
      ∀ (m : ℕ) (σ : List Bool), R (m, σ) ↔ (c.eval (Encodable.encode (m, σ))).Dom := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hR
  refine ⟨c, fun m σ ↦ ?_⟩
  have ha := congr_fun hc (Encodable.encode (m, σ))
  simp only [Encodable.encodek] at ha
  rw [ha, Part.dom_iff_mem]
  simp

private lemma two_zpow_neg_cast_eq_inv_pow (n : ℕ) :
    (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ)⁻¹ ^ n := by
  rw [zpow_neg, zpow_natCast, inv_pow]

private lemma ofReal_two_zpow_neg_cast (n : ℕ) :
    ENNReal.ofReal ((2 : ℝ) ^ (-(n : ℤ))) = (2 : ℝ≥0∞)⁻¹ ^ n := by
  rw [two_zpow_neg_cast_eq_inv_pow, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num

private lemma nat_add_three_le_two_pow (k : ℕ) : k + 3 ≤ 2 ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k + 3 = (k + 2) + 1 by omega, pow_succ']
    omega

private lemma summable_two_inv_pow_real : Summable (fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ m) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

private lemma tsum_two_inv_pow_real_eq_two : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ m) = 2 := by
  rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

/-- A sequence `V : ℕ → Set (ℕ → Bool)` is a Schnorr test if it is a Martin-Löf test whose
level measures `(fairCoinMeasure (V m)).toReal` have a uniformly computable rational approximation
family `μ : ℕ → ℕ → ℚ` with error at most `2 ^ (-(k : ℤ))`. -/
@[expose]
def IsSchnorrTest (V : ℕ → Set (ℕ → Bool)) : Prop :=
  IsMartinLofTest V ∧
    ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧
      ∀ m k : ℕ, |(fairCoinMeasure (V m)).toReal - (μ m k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Definitional equality unfolding `Computability.IsSchnorrTest`. -/
lemma isSchnorrTest_def (V : ℕ → Set (ℕ → Bool)) :
    IsSchnorrTest V =
      (IsMartinLofTest V ∧
        ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧
          ∀ m k : ℕ, |(fairCoinMeasure (V m)).toReal - (μ m k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) :=
  rfl

/-- Logical characterization of `Computability.IsSchnorrTest`. -/
lemma isSchnorrTest_iff {V : ℕ → Set (ℕ → Bool)} :
    IsSchnorrTest V ↔
      IsMartinLofTest V ∧
        ∃ μ : ℕ → ℕ → ℚ, Computable₂ μ ∧
          ∀ m k : ℕ, |(fairCoinMeasure (V m)).toReal - (μ m k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) :=
  Iff.rfl

/-- Every Schnorr test is a Martin-Löf test. -/
lemma IsSchnorrTest.isMartinLofTest {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) :
    IsMartinLofTest V :=
  hV.1

/-- Every Schnorr test is a uniformly c.e. open sequence. -/
lemma IsSchnorrTest.isUniformCEOpenSeq {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) :
    IsUniformCEOpenSeq V :=
  hV.1.isUniformCEOpenSeq

/-- Level-`m` dyadic measure bound `fairCoinMeasure (V m) ≤ 2⁻¹ ^ m` for a Schnorr test `V`. -/
lemma IsSchnorrTest.measure_le {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) (m : ℕ) :
    fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m :=
  hV.1.measure_le m

/-- Real-valued level-`m` dyadic measure bound `(fairCoinMeasure (V m)).toReal ≤ 2 ^ (-(m : ℤ))`
for a Schnorr test `V`. -/
lemma IsSchnorrTest.measure_real_le {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) (m : ℕ) :
    (fairCoinMeasure (V m)).toReal ≤ (2 : ℝ) ^ (-(m : ℤ)) := by
  have hle : fairCoinMeasure (V m) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℤ))) := by
    rw [ofReal_two_zpow_neg_cast]
    exact hV.measure_le m
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle

/-- Every level `V m` of a Schnorr test is open in `ℕ → Bool`. -/
lemma IsSchnorrTest.isOpen {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) (m : ℕ) :
    IsOpen (V m) :=
  hV.1.isOpen m

/-- Every level `V m` of a Schnorr test is measurable in `ℕ → Bool`. -/
lemma IsSchnorrTest.measurableSet {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) (m : ℕ) :
    MeasurableSet (V m) :=
  hV.1.measurableSet m

/-- For every Schnorr test `V`, the captured set `⋂ m : ℕ, V m` has fair-coin measure `0`. -/
theorem IsSchnorrTest.measure_iInter_eq_zero {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) :
    fairCoinMeasure (⋂ m : ℕ, V m) = 0 :=
  hV.1.measure_iInter_eq_zero

/-- Every Schnorr test is a Solovay test. -/
theorem IsSchnorrTest.isSolovayTest {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) :
    IsSolovayTest V :=
  hV.1.isSolovayTest

/-- For every Schnorr test `V`, the level measure sequence `m ↦ (fairCoinMeasure (V m)).toReal` is
`(Weihrauch.Representation.natRep, cauchyRepReal)`-computable. -/
theorem IsSchnorrTest.isComputableMap_measure {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) :
    IsComputableMap Weihrauch.Representation.natRep cauchyRepReal
      ((fun m : ℕ ↦ (fairCoinMeasure (V m)).toReal) : ℕ →. ℝ) :=
  isComputableMap_nat_cauchyRepReal_iff.mpr hV.2

/-- For every Schnorr test `V` and level `m : ℕ`, `(fairCoinMeasure (V m)).toReal` is a
`cauchyRepReal`-computable point. -/
theorem IsSchnorrTest.isComputablePoint_measure {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V)
    (m : ℕ) : cauchyRepReal.IsComputablePoint (fairCoinMeasure (V m)).toReal :=
  hV.isComputableMap_measure.isComputablePoint_apply
    (Weihrauch.Representation.isComputablePoint_natRep m)

/-- Characterization of `Computability.IsSchnorrTest` via `IsComputableMap`. -/
theorem isSchnorrTest_iff_isComputableMap {V : ℕ → Set (ℕ → Bool)} :
    IsSchnorrTest V ↔
      IsMartinLofTest V ∧
        IsComputableMap Weihrauch.Representation.natRep cauchyRepReal
          ((fun m : ℕ ↦ (fairCoinMeasure (V m)).toReal) : ℕ →. ℝ) :=
  and_congr_right fun _ ↦ isComputableMap_nat_cauchyRepReal_iff.symm

/-- For every Schnorr test `V`, the real level-measure series
`∑' m : ℕ, (fairCoinMeasure (V m)).toReal` is summable. -/
theorem IsSchnorrTest.summable_measure_real {V : ℕ → Set (ℕ → Bool)} (hV : IsSchnorrTest V) :
    Summable (fun m : ℕ ↦ (fairCoinMeasure (V m)).toReal) :=
  Summable.of_nonneg_of_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun m ↦ (hV.measure_real_le m).trans_eq (two_zpow_neg_cast_eq_inv_pow m))
    summable_two_inv_pow_real

private def rowPrefixSum (μ : ℕ → ℕ → ℚ) (l : ℕ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => rowPrefixSum μ l n + μ n l

private lemma rowPrefixSum_zero (μ : ℕ → ℕ → ℚ) (l : ℕ) : rowPrefixSum μ l 0 = 0 := rfl

private lemma rowPrefixSum_succ (μ : ℕ → ℕ → ℚ) (l n : ℕ) :
    rowPrefixSum μ l (n + 1) = rowPrefixSum μ l n + μ n l := rfl

private lemma computable₂_rowPrefixSum {μ : ℕ → ℕ → ℚ} (hμ : Computable₂ μ) :
    Computable₂ (rowPrefixSum μ) := by
  have hrec := Computable.nat_rec (α := ℕ × ℕ) Computable.snd (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hμ.comp (Computable.fst.comp Computable.snd) (Computable.fst.comp Computable.fst))).to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨l, n⟩ ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [rowPrefixSum_succ, ← ih]

private lemma coe_rowPrefixSum (μ : ℕ → ℕ → ℚ) (l n : ℕ) :
    (rowPrefixSum μ l n : ℝ) = ∑ m ∈ Finset.range n, (μ m l : ℝ) := by
  induction n with
  | zero => simp [rowPrefixSum_zero]
  | succ n ih =>
    rw [rowPrefixSum_succ, Rat.cast_add, ih, Finset.sum_range_succ]

/-- For every Schnorr test `V`, the total level measure `∑' m : ℕ, (fairCoinMeasure (V m)).toReal`
is a `cauchyRepReal`-computable real number. -/
theorem IsSchnorrTest.isComputablePoint_tsum_measure {V : ℕ → Set (ℕ → Bool)}
    (hV : IsSchnorrTest V) :
    cauchyRepReal.IsComputablePoint (∑' m : ℕ, (fairCoinMeasure (V m)).toReal) := by
  obtain ⟨μ, hμ, herr⟩ := hV.2
  let v : ℕ → ℝ := fun m ↦ (fairCoinMeasure (V m)).toReal
  have hv_sum : Summable v := hV.summable_measure_real
  let qHat : ℕ → ℚ := fun k ↦ rowPrefixSum μ (2 * k + 5) (k + 3)
  have hqHat : Computable qHat :=
    (computable₂_rowPrefixSum hμ).comp
      (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const 5))
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3))
  let p : ℕ → ℕ := fun k ↦ @Encodable.encode ℚ Primcodable.toEncodable (qHat k)
  refine Weihrauch.Representation.isComputablePoint_iff.mpr
    ⟨p, Computable.encode.comp hqHat, mem_cauchyRepReal_of_abs_sub_le fun k ↦ ?_⟩
  have hofNat : Denumerable.ofNat ℚ (p k) = qHat k := Denumerable.ofNat_encode (qHat k)
  rw [hofNat]
  have hsplit : (∑' m : ℕ, v m) =
      (∑ m ∈ Finset.range (k + 3), v m) + ∑' j : ℕ, v (j + (k + 3)) :=
    (hv_sum.sum_add_tsum_nat_add (k + 3)).symm
  have hq_eq : (qHat k : ℝ) = ∑ m ∈ Finset.range (k + 3), (μ m (2 * k + 5) : ℝ) :=
    coe_rowPrefixSum μ (2 * k + 5) (k + 3)
  have hhead : |(∑ m ∈ Finset.range (k + 3), v m) - (qHat k : ℝ)| ≤
      (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
    rw [hq_eq, ← Finset.sum_sub_distrib]
    calc |(∑ m ∈ Finset.range (k + 3), (v m - (μ m (2 * k + 5) : ℝ)))|
        ≤ ∑ m ∈ Finset.range (k + 3), |v m - (μ m (2 * k + 5) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range (k + 3), (2 : ℝ) ^ (-((2 * k + 5 : ℕ) : ℤ)) :=
          Finset.sum_le_sum fun m _ ↦ herr m (2 * k + 5)
      _ = ((k + 3 : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 * k + 5 : ℕ) : ℤ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 ^ (k + 2) : ℕ) : ℝ) * (2 : ℝ) ^ (-((2 * k + 5 : ℕ) : ℤ)) := by
          gcongr
          exact_mod_cast nat_add_three_le_two_pow k
      _ ≤ (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
          push_cast
          rw [← zpow_natCast (2 : ℝ) (k + 2), ← zpow_add₀ (by norm_num)]
          refine zpow_le_zpow_right₀ (by norm_num) ?_
          omega
  have htail_sum : Summable (fun j : ℕ ↦ v (j + (k + 3))) :=
    hv_sum.comp_injective (add_left_injective (k + 3))
  have htail_dom : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) * (2 : ℝ)⁻¹ ^ j) :=
    summable_two_inv_pow_real.mul_left _
  have htail : |∑' j : ℕ, v (j + (k + 3))| ≤ (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
    have hnonneg : 0 ≤ ∑' j : ℕ, v (j + (k + 3)) :=
      htail_sum.hasSum.nonneg fun _ ↦ ENNReal.toReal_nonneg
    rw [abs_of_nonneg hnonneg]
    calc ∑' j : ℕ, v (j + (k + 3))
        ≤ ∑' j : ℕ, (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) * (2 : ℝ)⁻¹ ^ j := by
          refine htail_sum.tsum_le_tsum (fun j ↦ ?_) htail_dom
          refine (hV.measure_real_le (j + (k + 3))).trans_eq ?_
          rw [two_zpow_neg_cast_eq_inv_pow, two_zpow_neg_cast_eq_inv_pow, add_comm j (k + 3),
            pow_add]
      _ = (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) * ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j := tsum_mul_left
      _ = (2 : ℝ) ^ (-((k + 3 : ℕ) : ℤ)) * 2 := by rw [tsum_two_inv_pow_real_eq_two]
      _ = (2 : ℝ) ^ (-((k : ℤ) + 2)) := by
          rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
          congr 1
  have htri : |(∑' m : ℕ, v m) - (qHat k : ℝ)| ≤
      |(∑ m ∈ Finset.range (k + 3), v m) - (qHat k : ℝ)| + |∑' j : ℕ, v (j + (k + 3))| := by
    have heq : (∑' m : ℕ, v m) - (qHat k : ℝ) =
        ((∑ m ∈ Finset.range (k + 3), v m) - (qHat k : ℝ)) + ∑' j : ℕ, v (j + (k + 3)) := by
      rw [hsplit]
      ring
    rw [heq]
    exact abs_add_le _ _
  refine htri.trans ((add_le_add hhead htail).trans_eq ?_)
  rw [show -((k : ℤ) + 1) = -((k : ℤ) + 2) + 1 by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  ring

/-- An infinite binary sequence `X : ℕ → Bool` is Schnorr random if it avoids `⋂ m : ℕ, V m` for
every Schnorr test `V`. -/
@[expose]
def IsSchnorrRandom (X : ℕ → Bool) : Prop :=
  ∀ V : ℕ → Set (ℕ → Bool), IsSchnorrTest V → X ∉ ⋂ m : ℕ, V m

/-- Definitional equality unfolding `Computability.IsSchnorrRandom`. -/
lemma isSchnorrRandom_def (X : ℕ → Bool) :
    IsSchnorrRandom X = (∀ V : ℕ → Set (ℕ → Bool), IsSchnorrTest V → X ∉ ⋂ m : ℕ, V m) :=
  rfl

/-- Logical characterization of `Computability.IsSchnorrRandom`. -/
lemma isSchnorrRandom_iff {X : ℕ → Bool} :
    IsSchnorrRandom X ↔ ∀ V : ℕ → Set (ℕ → Bool), IsSchnorrTest V → X ∉ ⋂ m : ℕ, V m :=
  Iff.rfl

/-- `X` fails to be Schnorr random iff `X ∈ ⋂ m : ℕ, V m` for some Schnorr test `V`. -/
theorem not_isSchnorrRandom_iff {X : ℕ → Bool} :
    ¬ IsSchnorrRandom X ↔ ∃ V : ℕ → Set (ℕ → Bool), IsSchnorrTest V ∧ X ∈ ⋂ m : ℕ, V m := by
  rw [isSchnorrRandom_iff]
  push Not
  rfl

/-- Every Martin-Löf random sequence `X : ℕ → Bool` is Schnorr random. -/
theorem IsMartinLofRandom.isSchnorrRandom {X : ℕ → Bool} (hX : IsMartinLofRandom X) :
    IsSchnorrRandom X :=
  fun V hV ↦ hX V hV.isMartinLofTest

private lemma isSchnorrTest_prefixWord {X : ℕ → Bool} (hX : Computable X) :
    IsSchnorrTest (fun m : ℕ ↦ PiNat.wordCylinder (prefixWord X m)) := by
  have hcomp : ComputablePred (fun p : ℕ × List Bool ↦ p.2 = prefixWord X p.1) :=
    Computable.computablePred <|
      Primrec.eq.decide.to_comp.comp Computable.snd ((computable_prefixWord hX).comp Computable.fst)
  have hML : IsMartinLofTest (fun m : ℕ ↦ PiNat.wordCylinder (prefixWord X m)) := by
    refine isMartinLofTest_iff.mpr
      ⟨isUniformCEOpenSeq_iff.mpr ⟨fun p ↦ p.2 = prefixWord X p.1, hcomp.to_re, fun m ↦ ?_⟩,
        fun m ↦ by simp⟩
    ext Y
    simp [mem_wordCylinder_iff_prefixWord]
  let μ : ℕ → ℕ → ℚ := fun m _ ↦ (2 : ℚ) ^ (-(m : ℤ))
  have hμ : Computable₂ μ :=
    (computable_rat_zpow.comp (Computable.const (2 : ℚ))
      (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.fst))).to₂
  refine isSchnorrTest_iff.mpr ⟨hML, μ, hμ, fun m k ↦ ?_⟩
  have hmeas : (fairCoinMeasure (PiNat.wordCylinder (prefixWord X m))).toReal = (μ m k : ℝ) := by
    rw [fairCoinMeasure_wordCylinder, length_prefixWord, ENNReal.toReal_pow, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, ← two_zpow_neg_cast_eq_inv_pow]
    dsimp only [μ]
    push_cast
    rfl
  rw [hmeas, sub_self, abs_zero]
  exact zpow_nonneg (by positivity) _

/-- No computable binary sequence `X : ℕ → Bool` is Schnorr random. -/
theorem not_isSchnorrRandom_of_computable {X : ℕ → Bool} (hX : Computable X) :
    ¬ IsSchnorrRandom X :=
  not_isSchnorrRandom_iff.mpr
    ⟨fun m ↦ PiNat.wordCylinder (prefixWord X m), isSchnorrTest_prefixWord hX, by simp⟩

/-- The collection of all Schnorr tests on `ℕ → Bool` is countable. -/
theorem countable_isSchnorrTest :
    {V : ℕ → Set (ℕ → Bool) | IsSchnorrTest V}.Countable :=
  countable_isMartinLofTest.mono fun _ hV ↦ hV.isMartinLofTest

private lemma setOf_not_isSchnorrRandom_eq :
    {X : ℕ → Bool | ¬ IsSchnorrRandom X} =
      ⋃ V ∈ {V : ℕ → Set (ℕ → Bool) | IsSchnorrTest V}, ⋂ m : ℕ, V m := by
  ext X
  simp only [Set.mem_ofPred_eq, not_isSchnorrRandom_iff, Set.mem_iUnion, exists_prop]

private lemma compl_setOf_isSchnorrRandom :
    {X : ℕ → Bool | IsSchnorrRandom X}ᶜ = {X : ℕ → Bool | ¬ IsSchnorrRandom X} := by
  ext X
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]

/-- The set `{X | ¬ IsSchnorrRandom X}` of non-Schnorr-random sequences is measurable. -/
theorem measurableSet_not_isSchnorrRandom :
    MeasurableSet {X : ℕ → Bool | ¬ IsSchnorrRandom X} := by
  rw [setOf_not_isSchnorrRandom_eq]
  exact MeasurableSet.biUnion countable_isSchnorrTest fun _ hV ↦
    MeasurableSet.iInter hV.measurableSet

/-- The set `{X | IsSchnorrRandom X}` of Schnorr random sequences is measurable. -/
theorem measurableSet_isSchnorrRandom :
    MeasurableSet {X : ℕ → Bool | IsSchnorrRandom X} := by
  rw [← compl_compl {X : ℕ → Bool | IsSchnorrRandom X}, compl_setOf_isSchnorrRandom]
  exact measurableSet_not_isSchnorrRandom.compl

/-- The set `{X | ¬ IsSchnorrRandom X}` of non-Schnorr-random sequences has fair-coin measure
`0`. -/
theorem fairCoinMeasure_not_isSchnorrRandom :
    fairCoinMeasure {X : ℕ → Bool | ¬ IsSchnorrRandom X} = 0 := by
  rw [setOf_not_isSchnorrRandom_eq,
    MeasureTheory.measure_biUnion_null_iff countable_isSchnorrTest]
  exact fun _ hV ↦ hV.measure_iInter_eq_zero

/-- Almost every sequence `X : ℕ → Bool` with respect to `fairCoinMeasure` is Schnorr random. -/
theorem ae_isSchnorrRandom : ∀ᵐ X ∂fairCoinMeasure, IsSchnorrRandom X :=
  MeasureTheory.mem_ae_iff.mpr
    (compl_setOf_isSchnorrRandom.symm ▸ fairCoinMeasure_not_isSchnorrRandom)

/-- The set `{X | IsSchnorrRandom X}` of Schnorr random sequences has fair-coin measure `1`. -/
theorem fairCoinMeasure_isSchnorrRandom :
    fairCoinMeasure {X : ℕ → Bool | IsSchnorrRandom X} = 1 :=
  (MeasureTheory.prob_compl_eq_zero_iff measurableSet_isSchnorrRandom).mp
    (compl_setOf_isSchnorrRandom.symm ▸ fairCoinMeasure_not_isSchnorrRandom)

end SchnorrTestsAndRandomness

section TotalSolovayTests

/-- The clopen cylinder union `⋃ σ ∈ L, PiNat.wordCylinder σ` generated by a finite list
`L : List (List Bool)`. -/
@[expose]
def cylinderListSet (L : List (List Bool)) : Set (ℕ → Bool) :=
  ⋃ σ ∈ L, PiNat.wordCylinder σ

/-- Definitional equality unfolding `Computability.cylinderListSet`. -/
lemma cylinderListSet_def (L : List (List Bool)) :
    cylinderListSet L = ⋃ σ ∈ L, PiNat.wordCylinder σ :=
  rfl

/-- Membership characterization for `Computability.cylinderListSet`. -/
@[simp, grind =]
lemma mem_cylinderListSet_iff {L : List (List Bool)} {X : ℕ → Bool} :
    X ∈ cylinderListSet L ↔ ∃ σ ∈ L, X ∈ PiNat.wordCylinder σ := by
  simp [cylinderListSet]

/-- The cylinder union generated by the empty list `[]` is empty. -/
@[simp, grind =]
lemma cylinderListSet_nil : cylinderListSet [] = ∅ := by
  simp [cylinderListSet]

/-- The cylinder union generated by a singleton list `[σ]` is `PiNat.wordCylinder σ`. -/
@[simp, grind =]
lemma cylinderListSet_singleton (σ : List Bool) :
    cylinderListSet [σ] = PiNat.wordCylinder σ := by
  simp [cylinderListSet]

/-- `Computability.cylinderListSet` distributes over list concatenation `L₁ ++ L₂`. -/
@[simp, grind =]
lemma cylinderListSet_append (L₁ L₂ : List (List Bool)) :
    cylinderListSet (L₁ ++ L₂) = cylinderListSet L₁ ∪ cylinderListSet L₂ := by
  ext X
  simp only [mem_cylinderListSet_iff, List.mem_append, Set.mem_union]
  exact ⟨fun ⟨σ, hσ, hX⟩ ↦ hσ.elim (fun h ↦ Or.inl ⟨σ, h, hX⟩) (fun h ↦ Or.inr ⟨σ, h, hX⟩),
    fun h ↦ h.elim (fun ⟨σ, hσ, hX⟩ ↦ ⟨σ, Or.inl hσ, hX⟩)
      (fun ⟨σ, hσ, hX⟩ ↦ ⟨σ, Or.inr hσ, hX⟩)⟩

/-- Every `cylinderListSet L` is open in `ℕ → Bool`. -/
lemma isOpen_cylinderListSet (L : List (List Bool)) : IsOpen (cylinderListSet L) :=
  isOpen_iUnion fun σ ↦ isOpen_iUnion fun _ ↦ PiNat.isOpen_wordCylinder σ

/-- Every `cylinderListSet L` is closed in `ℕ → Bool`. -/
lemma isClosed_cylinderListSet (L : List (List Bool)) : IsClosed (cylinderListSet L) := by
  induction L with
  | nil => simp
  | cons σ L ih =>
    have hcons : cylinderListSet (σ :: L) = PiNat.wordCylinder σ ∪ cylinderListSet L := by
      ext X
      simp
    rw [hcons]
    exact (PiNat.isClosed_wordCylinder σ).union ih

/-- Every `cylinderListSet L` is measurable in `ℕ → Bool`. -/
lemma measurableSet_cylinderListSet (L : List (List Bool)) : MeasurableSet (cylinderListSet L) :=
  (isOpen_cylinderListSet L).measurableSet

/-- Every `cylinderListSet L` has finite fair-coin measure. -/
lemma fairCoinMeasure_cylinderListSet_ne_top (L : List (List Bool)) :
    fairCoinMeasure (cylinderListSet L) ≠ ⊤ :=
  MeasureTheory.measure_ne_top _ _

/-- Exact dyadic rational formula for the fair-coin measure of `cylinderListSet L`. -/
@[expose]
def cylinderListMeasureRat (L : List (List Bool)) : ℚ :=
  ((coveredWordsOfLength L (maxLenList L)).length : ℚ) * (2 : ℚ)⁻¹ ^ maxLenList L

/-- Definitional equality unfolding `Computability.cylinderListMeasureRat`. -/
lemma cylinderListMeasureRat_def (L : List (List Bool)) :
    cylinderListMeasureRat L =
      ((coveredWordsOfLength L (maxLenList L)).length : ℚ) * (2 : ℚ)⁻¹ ^ maxLenList L :=
  rfl

/-- `Computability.cylinderListMeasureRat` is computable on `List (List Bool)`. -/
theorem computable_cylinderListMeasureRat : Computable cylinderListMeasureRat := by
  have hcov : Computable (fun L : List (List Bool) ↦
      ((coveredWordsOfLength L (maxLenList L)).length : ℚ)) :=
    computable_rat_ofNat.comp (Primrec.list_length.comp
      (primrec_coveredWordsOfLength.comp Primrec.id primrec_maxLenList)).to_comp
  have hpow : Computable (fun L : List (List Bool) ↦ (2 : ℚ)⁻¹ ^ maxLenList L) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹) primrec_maxLenList.to_comp
  exact (computable_rat_mul.comp hcov hpow).of_eq fun _ ↦ rfl

/-- Coercing `cylinderListMeasureRat L` to `ℝ` equals
`(fairCoinMeasure (cylinderListSet L)).toReal`. -/
@[simp, grind =]
theorem coe_cylinderListMeasureRat (L : List (List Bool)) :
    (cylinderListMeasureRat L : ℝ) = (fairCoinMeasure (cylinderListSet L)).toReal := by
  rw [cylinderListMeasureRat_def, cylinderListSet_def,
    fairCoinMeasure_biUnion_eq_coveredWordsOfLength_maxLenList, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  push_cast
  rfl

/-- A sequence `S : ℕ → List (List Bool)` of finite binary word lists is a total Solovay test if
`S` is computable and the real series `∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal`
is summable with a `cauchyRepReal`-computable sum. -/
@[expose]
def IsTotalSolovayTest (S : ℕ → List (List Bool)) : Prop :=
  Computable S ∧
    Summable (fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal) ∧
    cauchyRepReal.IsComputablePoint
      (∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal)

/-- Definitional equality unfolding `Computability.IsTotalSolovayTest`. -/
lemma isTotalSolovayTest_def (S : ℕ → List (List Bool)) :
    IsTotalSolovayTest S =
      (Computable S ∧
        Summable (fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal) ∧
        cauchyRepReal.IsComputablePoint
          (∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal)) :=
  rfl

/-- Logical characterization of `Computability.IsTotalSolovayTest`. -/
lemma isTotalSolovayTest_iff {S : ℕ → List (List Bool)} :
    IsTotalSolovayTest S ↔
      Computable S ∧
        Summable (fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal) ∧
        cauchyRepReal.IsComputablePoint
          (∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal) :=
  Iff.rfl

/-- Every total Solovay test `S : ℕ → List (List Bool)` is computable. -/
lemma IsTotalSolovayTest.computable {S : ℕ → List (List Bool)} (hS : IsTotalSolovayTest S) :
    Computable S :=
  hS.1

/-- For every total Solovay test `S`, the level-measure series
`n ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal` is summable in `ℝ`. -/
lemma IsTotalSolovayTest.summable_measure {S : ℕ → List (List Bool)}
    (hS : IsTotalSolovayTest S) :
    Summable (fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal) :=
  hS.2.1

/-- For every total Solovay test `S`, the total measure sum
`∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal` is `cauchyRepReal`-computable. -/
lemma IsTotalSolovayTest.isComputablePoint_tsum {S : ℕ → List (List Bool)}
    (hS : IsTotalSolovayTest S) :
    cauchyRepReal.IsComputablePoint
      (∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal) :=
  hS.2.2

/-- For every total Solovay test `S`, the `ℝ≥0∞` measure series
`∑' n : ℕ, fairCoinMeasure (cylinderListSet (S n))` is not `⊤`. -/
theorem IsTotalSolovayTest.tsum_measure_ne_top {S : ℕ → List (List Bool)}
    (hS : IsTotalSolovayTest S) :
    (∑' n : ℕ, fairCoinMeasure (cylinderListSet (S n))) ≠ ⊤ := by
  let α : ℝ := ∑' n : ℕ, (fairCoinMeasure (cylinderListSet (S n))).toReal
  have hle : (∑' n : ℕ, fairCoinMeasure (cylinderListSet (S n))) ≤ ENNReal.ofReal α := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun T ↦ ?_
    have hsum_eq : (∑ n ∈ Finset.range T, fairCoinMeasure (cylinderListSet (S n))) =
        ENNReal.ofReal (∑ n ∈ Finset.range T,
          (fairCoinMeasure (cylinderListSet (S n))).toReal) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      exact (ENNReal.ofReal_toReal (fairCoinMeasure_cylinderListSet_ne_top (S n))).symm
    rw [hsum_eq]
    exact ENNReal.ofReal_le_ofReal
      (hS.summable_measure.sum_le_tsum (Finset.range T) (fun _ _ ↦ ENNReal.toReal_nonneg))
  exact ne_of_lt (hle.trans_lt ENNReal.ofReal_lt_top)

/-- The cylinder-set sequence `n ↦ cylinderListSet (S n)` induced by any total Solovay test `S` is
uniformly c.e. open. -/
theorem IsTotalSolovayTest.isUniformCEOpenSeq {S : ℕ → List (List Bool)}
    (hS : IsTotalSolovayTest S) :
    IsUniformCEOpenSeq (fun n ↦ cylinderListSet (S n)) := by
  have hcomp : ComputablePred (fun p : ℕ × List Bool ↦ p.2 ∈ S p.1) :=
    Computable.computablePred <|
      ((PrimrecRel.exists_mem_list Primrec.eq).decide.to_comp.comp
        (hS.computable.comp Computable.fst) Computable.snd).of_eq fun _ ↦ by simp
  refine isUniformCEOpenSeq_iff.mpr ⟨fun p ↦ p.2 ∈ S p.1, hcomp.to_re, fun n ↦ ?_⟩
  simp [cylinderListSet_def]

/-- Every total Solovay test `S` induces an `IsSolovayTest` via `n ↦ cylinderListSet (S n)`. -/
theorem IsTotalSolovayTest.isSolovayTest {S : ℕ → List (List Bool)} (hS : IsTotalSolovayTest S) :
    IsSolovayTest (fun n ↦ cylinderListSet (S n)) :=
  isSolovayTest_iff.mpr ⟨hS.isUniformCEOpenSeq, hS.tsum_measure_ne_top⟩

/-- A total Solovay test `S : ℕ → List (List Bool)` captures `X : ℕ → Bool` if
`X ∈ cylinderListSet (S n)` for infinitely many `n : ℕ`. -/
@[expose]
def CapturesTotalSolovay (S : ℕ → List (List Bool)) (X : ℕ → Bool) : Prop :=
  ∃ᶠ n in Filter.atTop, X ∈ cylinderListSet (S n)

/-- Definitional equality unfolding `Computability.CapturesTotalSolovay`. -/
lemma capturesTotalSolovay_def (S : ℕ → List (List Bool)) (X : ℕ → Bool) :
    CapturesTotalSolovay S X = (∃ᶠ n in Filter.atTop, X ∈ cylinderListSet (S n)) :=
  rfl

/-- Logical characterization of `Computability.CapturesTotalSolovay`. -/
lemma capturesTotalSolovay_iff {S : ℕ → List (List Bool)} {X : ℕ → Bool} :
    CapturesTotalSolovay S X ↔ ∃ᶠ n in Filter.atTop, X ∈ cylinderListSet (S n) :=
  Iff.rfl

/-- `CapturesTotalSolovay S X` holds iff `{n : ℕ | X ∈ cylinderListSet (S n)}` is infinite. -/
theorem capturesTotalSolovay_iff_infinite {S : ℕ → List (List Bool)} {X : ℕ → Bool} :
    CapturesTotalSolovay S X ↔ {n : ℕ | X ∈ cylinderListSet (S n)}.Infinite :=
  Nat.frequently_atTop_iff_infinite

/-- `CapturesTotalSolovay S X` holds iff `∀ N : ℕ, ∃ n ≥ N, X ∈ cylinderListSet (S n)`. -/
theorem capturesTotalSolovay_iff_forall_exists_ge {S : ℕ → List (List Bool)} {X : ℕ → Bool} :
    CapturesTotalSolovay S X ↔ ∀ N : ℕ, ∃ n ≥ N, X ∈ cylinderListSet (S n) :=
  Filter.frequently_atTop

end TotalSolovayTests

section DowneyGriffithsEquivalence

private def partialSumRat (g : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => partialSumRat g n + g n

private lemma partialSumRat_zero (g : ℕ → ℚ) : partialSumRat g 0 = 0 := rfl

private lemma partialSumRat_succ (g : ℕ → ℚ) (n : ℕ) :
    partialSumRat g (n + 1) = partialSumRat g n + g n := rfl

private lemma computable_partialSumRat {g : ℕ → ℚ} (hg : Computable g) :
    Computable (partialSumRat g) := by
  have hrec := Computable.nat_rec (α := ℕ) Computable.id (Computable.const (0 : ℚ))
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp (Computable.fst.comp Computable.snd))).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [partialSumRat_succ, ← ih]; rfl

private lemma coe_partialSumRat (g : ℕ → ℚ) (n : ℕ) :
    (partialSumRat g n : ℝ) = ∑ i ∈ Finset.range n, (g i : ℝ) := by
  induction n with
  | zero => simp [partialSumRat_zero]
  | succ n ih =>
    rw [partialSumRat_succ, Rat.cast_add, ih, Finset.sum_range_succ]

private def unionWordsRange (S : ℕ → List (List Bool)) (a : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | d + 1 => unionWordsRange S a d ++ S (a + d)

private lemma unionWordsRange_zero (S : ℕ → List (List Bool)) (a : ℕ) :
    unionWordsRange S a 0 = [] := rfl

private lemma unionWordsRange_succ (S : ℕ → List (List Bool)) (a d : ℕ) :
    unionWordsRange S a (d + 1) = unionWordsRange S a d ++ S (a + d) := rfl

private lemma computable₂_unionWordsRange {S : ℕ → List (List Bool)} (hS : Computable S) :
    Computable₂ (unionWordsRange S) := by
  have hrec := Computable.nat_rec (α := ℕ × ℕ) Computable.snd
    (Computable.const ([] : List (List Bool)))
    (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
      (hS.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
        (Computable.fst.comp Computable.snd)))).to₂
  refine Computable₂.mk <| hrec.of_eq fun ⟨a, d⟩ ↦ ?_
  induction d with
  | zero => rfl
  | succ d ih => rw [unionWordsRange_succ, ← ih]

private lemma mem_unionWordsRange_iff {S : ℕ → List (List Bool)} {a d : ℕ} {σ : List Bool} :
    σ ∈ unionWordsRange S a d ↔ ∃ i < d, σ ∈ S (a + i) := by
  induction d with
  | zero => simp [unionWordsRange_zero]
  | succ d ih =>
    rw [unionWordsRange_succ, List.mem_append, ih]
    refine ⟨fun h ↦ h.elim (fun ⟨i, hi, hmem⟩ ↦ ⟨i, Nat.lt_succ_of_lt hi, hmem⟩)
        (fun hmem ↦ ⟨d, Nat.lt_succ_self d, hmem⟩),
      fun ⟨i, hi, hmem⟩ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, hmem⟩
    · exact Or.inr hmem

private lemma exists_schnorrTest_of_totalSolovayTest {S : ℕ → List (List Bool)}
    (hS : IsTotalSolovayTest S) {X : ℕ → Bool} (hcap : CapturesTotalSolovay S X) :
    ∃ V : ℕ → Set (ℕ → Bool), IsSchnorrTest V ∧ X ∈ ⋂ m : ℕ, V m := by
  classical
  let g : ℕ → ℚ := fun n ↦ cylinderListMeasureRat (S n)
  have hg : Computable g := computable_cylinderListMeasureRat.comp hS.computable
  let a : ℕ → ℝ := fun n ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal
  have ha_eq : ∀ n : ℕ, (g n : ℝ) = a n := fun n ↦ coe_cylinderListMeasureRat (S n)
  let α : ℝ := ∑' n : ℕ, a n
  obtain ⟨p, hpcomp, hαp⟩ :=
    Weihrauch.Representation.isComputablePoint_iff.mp hS.isComputablePoint_tsum
  let q : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (p n)
  have hq : Computable q := (Computable.ofNat ℚ).comp hpcomp
  let s : ℕ → ℚ := partialSumRat g
  have hs : Computable s := computable_partialSumRat hg
  let lhsRat : ℕ × ℕ → ℚ := fun x ↦ q x.2 + (2 : ℚ) ^ (-(x.2 : ℤ)) - s x.2
  let rhsRat : ℕ × ℕ → ℚ := fun x ↦ (2 : ℚ) ^ (-(x.1 : ℤ))
  let P (r n : ℕ) : Prop := lhsRat (r, n) ≤ rhsRat (r, n)
  have hP : ComputablePred (fun x : ℕ × ℕ ↦ P x.1 x.2) := by
    obtain ⟨fle, hfle, hfle_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
    have hlhs : Computable lhsRat :=
      computable_rat_sub.comp
        (computable_rat_add.comp (hq.comp Computable.snd)
          (computable_rat_zpow.comp (Computable.const (2 : ℚ))
            (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.snd))))
        (hs.comp Computable.snd)
    have hrhs : Computable rhsRat :=
      computable_rat_zpow.comp (Computable.const (2 : ℚ))
        (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.fst))
    refine ComputablePred.computable_iff.mpr ⟨fun x ↦ fle (lhsRat x, rhsRat x),
      hfle.comp (hlhs.pair hrhs), funext fun x ↦ propext ?_⟩
    exact Eq.to_iff (congr_fun hfle_eq (lhsRat x, rhsRat x))
  have hex : ∀ r : ℕ, ∃ n : ℕ, P r n := by
    intro r
    have htend_s : Filter.Tendsto (fun n : ℕ ↦ (s n : ℝ)) Filter.atTop (nhds α) := by
      have hts := hS.summable_measure.hasSum.tendsto_sum_nat
      refine hts.congr fun n ↦ ?_
      rw [coe_partialSumRat]
      exact Finset.sum_congr rfl fun i _ ↦ (ha_eq i).symm
    have htend_q : Filter.Tendsto (fun n : ℕ ↦ (q n : ℝ)) Filter.atTop (nhds α) :=
      (mem_cauchyRepReal_iff.mp hαp).2
    have htend_pow : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) Filter.atTop (nhds 0) := by
      simpa only [two_zpow_neg_cast_eq_inv_pow] using summable_two_inv_pow_real.tendsto_atTop_zero
    have htend_diff : Filter.Tendsto
        (fun n : ℕ ↦ (q n : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) - (s n : ℝ))
        Filter.atTop (nhds (α + 0 - α)) :=
      (htend_q.add htend_pow).sub htend_s
    rw [add_zero, sub_self] at htend_diff
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(r : ℤ)) := zpow_pos (by positivity) _
    obtain ⟨n, hn⟩ := (htend_diff.eventually (gt_mem_nhds hpos)).exists
    refine ⟨n, ?_⟩
    have hlt : (lhsRat (r, n) : ℝ) < (rhsRat (r, n) : ℝ) := by
      dsimp only [lhsRat, rhsRat]
      push_cast
      exact hn
    exact (Rat.cast_lt.mp hlt).le
  let N : ℕ → ℕ := fun r ↦ Nat.find (hex r)
  have hN_comp : Computable N := Computable.find hP hex
  have hN_tail : ∀ r : ℕ, (∑' i : ℕ, a (i + N r)) ≤ (2 : ℝ) ^ (-(r : ℤ)) := by
    intro r
    have hspec : (lhsRat (r, N r) : ℝ) ≤ (rhsRat (r, N r) : ℝ) := by
      exact_mod_cast Nat.find_spec (hex r)
    dsimp only [lhsRat, rhsRat] at hspec
    push_cast at hspec
    have hq_err := abs_sub_ofNat_le_of_mem_cauchyRepReal hαp (N r)
    have hα_le : α ≤ (q (N r) : ℝ) + (2 : ℝ) ^ (-(N r : ℤ)) := by
      have h1 : α - (q (N r) : ℝ) ≤ (2 : ℝ) ^ (-(N r : ℤ)) := (abs_le.mp hq_err).2
      linarith
    have hsplit : (∑ i ∈ Finset.range (N r), a i) + (∑' i : ℕ, a (i + N r)) = α :=
      hS.summable_measure.sum_add_tsum_nat_add (N r)
    have hs_eq : (s (N r) : ℝ) = ∑ i ∈ Finset.range (N r), a i := by
      rw [coe_partialSumRat]
      exact Finset.sum_congr rfl fun i _ ↦ ha_eq i
    linarith
  let V : ℕ → Set (ℕ → Bool) := fun m ↦
    ⋃ (σ : List Bool) (_ : ∃ n : ℕ, N m ≤ n ∧ σ ∈ S n), PiNat.wordCylinder σ
  have hV_eq : ∀ m : ℕ, V m = ⋃ i : ℕ, cylinderListSet (S (i + N m)) := by
    intro m
    ext Y
    simp only [V, cylinderListSet_def, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨σ, ⟨n, hn, hσ⟩, hY⟩ ↦ ⟨n - N m, σ, ?_, hY⟩,
      fun ⟨i, σ, hσ, hY⟩ ↦ ⟨σ, ⟨i + N m, Nat.le_add_left _ _, hσ⟩, hY⟩⟩
    rwa [Nat.sub_add_cancel hn]
  have hV_ce : IsUniformCEOpenSeq V := by
    have hpred : ComputablePred (fun x : (ℕ × List Bool) × ℕ ↦
        N x.1.1 ≤ x.2 ∧ x.1.2 ∈ S x.2) := by
      have hle : ComputablePred (fun x : (ℕ × List Bool) × ℕ ↦ N x.1.1 ≤ x.2) :=
        Computable.computablePred <|
          (Primrec.nat_le.decide.to_comp.comp
            (hN_comp.comp (Computable.fst.comp Computable.fst)) Computable.snd).of_eq
            fun _ ↦ by simp
      have hmem : ComputablePred (fun x : (ℕ × List Bool) × ℕ ↦ x.1.2 ∈ S x.2) :=
        Computable.computablePred <|
          ((PrimrecRel.exists_mem_list Primrec.eq).decide.to_comp.comp
            (hS.computable.comp Computable.snd)
            (Computable.snd.comp Computable.fst)).of_eq fun _ ↦ by simp
      exact hle.and hmem
    exact isUniformCEOpenSeq_iff.mpr
      ⟨fun p : ℕ × List Bool ↦ ∃ n : ℕ, N p.1 ≤ n ∧ p.2 ∈ S n,
        ComputablePred.rePred_exists hpred, fun _ ↦ rfl⟩
  have hV_meas : ∀ m : ℕ, fairCoinMeasure (V m) ≤ (2 : ℝ≥0∞)⁻¹ ^ m := by
    intro m
    rw [hV_eq m]
    have hsub : (∑' i : ℕ, fairCoinMeasure (cylinderListSet (S (i + N m)))) ≤
        (2 : ℝ≥0∞)⁻¹ ^ m := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun T ↦ ?_
      have hsum_eq : (∑ i ∈ Finset.range T, fairCoinMeasure (cylinderListSet (S (i + N m)))) =
          ENNReal.ofReal (∑ i ∈ Finset.range T, a (i + N m)) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact (ENNReal.ofReal_toReal (fairCoinMeasure_cylinderListSet_ne_top (S (i + N m)))).symm
      have ha_shift : Summable (fun i : ℕ ↦ a (i + N m)) :=
        hS.summable_measure.comp_injective (add_left_injective (N m))
      have hle_real : (∑ i ∈ Finset.range T, a (i + N m)) ≤ (2 : ℝ) ^ (-(m : ℤ)) :=
        (ha_shift.sum_le_tsum (Finset.range T) (fun _ _ ↦ ENNReal.toReal_nonneg)).trans
          (hN_tail m)
      rw [hsum_eq, ← ofReal_two_zpow_neg_cast]
      exact ENNReal.ofReal_le_ofReal hle_real
    exact (MeasureTheory.measure_iUnion_le _).trans hsub
  have hV_ML : IsMartinLofTest V := isMartinLofTest_iff.mpr ⟨hV_ce, hV_meas⟩
  let L : ℕ → ℕ → List (List Bool) := fun m k ↦
    unionWordsRange S (N m) (max (N m) (N k) - N m)
  have hL_comp : Computable₂ L :=
    Computable₂.mk <| (computable₂_unionWordsRange hS.computable).comp
      (hN_comp.comp Computable.fst)
      (Primrec.nat_sub.to_comp.comp
        (Primrec.nat_max.to_comp.comp (hN_comp.comp Computable.fst)
          (hN_comp.comp Computable.snd))
        (hN_comp.comp Computable.fst))
  let μ : ℕ → ℕ → ℚ := fun m k ↦ cylinderListMeasureRat (L m k)
  have hμ_comp : Computable₂ μ :=
    Computable₂.mk <|
      computable_cylinderListMeasureRat.comp (hL_comp.comp Computable.fst Computable.snd)
  have hV_approx : ∀ m k : ℕ,
      |(fairCoinMeasure (V m)).toReal - (μ m k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro m k
    rw [coe_cylinderListMeasureRat]
    have hsub1 : cylinderListSet (L m k) ⊆ V m := by
      intro Y hY
      rcases mem_cylinderListSet_iff.mp hY with ⟨σ, hσ, hYσ⟩
      rcases mem_unionWordsRange_iff.mp hσ with ⟨i, -, hσS⟩
      exact Set.mem_iUnion₂.mpr ⟨σ, ⟨N m + i, Nat.le_add_right _ _, hσS⟩, hYσ⟩
    have hle1 : (fairCoinMeasure (cylinderListSet (L m k))).toReal ≤
        (fairCoinMeasure (V m)).toReal :=
      ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) (MeasureTheory.measure_mono hsub1)
    have hsub2 : V m ⊆ cylinderListSet (L m k) ∪ V k := by
      intro Y hY
      rcases Set.mem_iUnion₂.mp hY with ⟨σ, ⟨n, hn, hσS⟩, hYσ⟩
      by_cases hlt : n < max (N m) (N k)
      · refine Or.inl (mem_cylinderListSet_iff.mpr ⟨σ, mem_unionWordsRange_iff.mpr
          ⟨n - N m, by omega, ?_⟩, hYσ⟩)
        rwa [Nat.add_sub_cancel' hn]
      · refine Or.inr (Set.mem_iUnion₂.mpr ⟨σ, ⟨n, ?_, hσS⟩, hYσ⟩)
        exact le_trans (le_max_right (N m) (N k)) (not_lt.mp hlt)
    have hle2_enn : fairCoinMeasure (V m) ≤
        fairCoinMeasure (cylinderListSet (L m k)) + fairCoinMeasure (V k) :=
      (MeasureTheory.measure_mono hsub2).trans (MeasureTheory.measure_union_le _ _)
    have hle2 : (fairCoinMeasure (V m)).toReal ≤
        (fairCoinMeasure (cylinderListSet (L m k))).toReal +
          (fairCoinMeasure (V k)).toReal := by
      have h := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr
          ⟨MeasureTheory.measure_ne_top _ _, MeasureTheory.measure_ne_top _ _⟩)
        hle2_enn
      rwa [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ _)
        (MeasureTheory.measure_ne_top _ _)] at h
    have hVk : (fairCoinMeasure (V k)).toReal ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      have hle : fairCoinMeasure (V k) ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(k : ℤ))) := by
        rw [ofReal_two_zpow_neg_cast]
        exact hV_meas k
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  refine ⟨V, isSchnorrTest_iff.mpr ⟨hV_ML, μ, hμ_comp, hV_approx⟩,
    Set.mem_iInter.mpr fun m ↦ ?_⟩
  obtain ⟨n, hn, hXn⟩ := capturesTotalSolovay_iff_forall_exists_ge.mp hcap (N m)
  rcases mem_cylinderListSet_iff.mp hXn with ⟨σ, hσ, hXσ⟩
  exact Set.mem_iUnion₂.mpr ⟨σ, ⟨n, hn, hσ⟩, hXσ⟩

private def rawStageList (c : Nat.Partrec.Code) (m : ℕ) : ℕ → List (List Bool)
  | 0 => []
  | s + 1 =>
    let acc := rawStageList c m s
    let σ := stageProg s
    if (c.evaln s.unpair.1 (Encodable.encode (m, σ))).isSome then
      acc ++ [σ]
    else
      acc

private lemma rawStageList_zero (c : Nat.Partrec.Code) (m : ℕ) :
    rawStageList c m 0 = [] := rfl

private lemma rawStageList_succ (c : Nat.Partrec.Code) (m s : ℕ) :
    rawStageList c m (s + 1) =
      if (c.evaln s.unpair.1 (Encodable.encode (m, stageProg s))).isSome then
        rawStageList c m s ++ [stageProg s]
      else
        rawStageList c m s := rfl

private lemma primrec₂_rawStageList (c : Nat.Partrec.Code) : Primrec₂ (rawStageList c) := by
  have hm : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦ q.1) := Primrec.fst
  have hs : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦ q.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun q : ℕ × (ℕ × List (List Bool)) ↦ q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have hσ := primrec_stageProg.comp hs
  have hthen := Primrec.list_append.comp hacc (Primrec.list_cons.comp hσ (Primrec.const []))
  have hcond : PrimrecPred (fun q : ℕ × (ℕ × List (List Bool)) ↦
      (c.evaln q.2.1.unpair.1 (Encodable.encode (q.1, stageProg q.2.1))).isSome = true) :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp hs)).pair (Primrec.const c)).pair
        (Primrec.encode.comp (hm.pair hσ))))) (Primrec.const true)
  refine (Primrec.nat_rec (Primrec.const ([] : List (List Bool)))
    (Primrec.ite hcond hthen hacc).to₂).of_eq fun m s ↦ ?_
  induction s with
  | zero => rfl
  | succ s ih => rw [rawStageList_succ, ← ih]

private lemma isPrefix_rawStageList_of_le (c : Nat.Partrec.Code) {m s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    rawStageList c m s₁ <+: rawStageList c m s₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step k _ ih =>
    rw [rawStageList_succ]
    split_ifs
    · exact ih.trans (List.prefix_append _ _)
    · exact ih

private lemma mem_rawStageList_of_le (c : Nat.Partrec.Code) {m s₁ s₂ : ℕ} (h : s₁ ≤ s₂)
    {σ : List Bool} (hσ : σ ∈ rawStageList c m s₁) : σ ∈ rawStageList c m s₂ :=
  (isPrefix_rawStageList_of_le c h).subset hσ

private lemma dom_of_mem_rawStageList (c : Nat.Partrec.Code) {m s : ℕ} {σ : List Bool}
    (hσ : σ ∈ rawStageList c m s) :
    (c.eval (Encodable.encode (m, σ))).Dom := by
  induction s with
  | zero => simp [rawStageList_zero] at hσ
  | succ s ih =>
    rw [rawStageList_succ] at hσ
    split_ifs at hσ with hc
    · rcases List.mem_append.mp hσ with hmem | hmem
      · exact ih hmem
      · rw [List.mem_singleton] at hmem
        subst hmem
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hc
        exact Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩
    · exact ih hσ

private lemma iUnion_cylinderListSet_rawStageList {R : ℕ × List Bool → Prop}
    (c : Nat.Partrec.Code)
    (hc : ∀ (m : ℕ) (σ : List Bool), R (m, σ) ↔ (c.eval (Encodable.encode (m, σ))).Dom)
    {V : ℕ → Set (ℕ → Bool)}
    (hVEq : ∀ m : ℕ, V m = ⋃ (σ : List Bool) (_ : R (m, σ)), PiNat.wordCylinder σ)
    (m : ℕ) :
    (⋃ s : ℕ, cylinderListSet (rawStageList c m s)) = V m := by
  rw [hVEq m]
  ext X
  simp only [Set.mem_iUnion, mem_cylinderListSet_iff, exists_prop]
  refine ⟨fun ⟨s, σ, hσ, hX⟩ ↦ ⟨σ, (hc m σ).mpr (dom_of_mem_rawStageList c hσ), hX⟩,
    fun ⟨σ, hR, hX⟩ ↦ ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc m σ).mp hR)
  obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
  let s := Nat.pair k (Encodable.encode σ)
  have hstage : stageProg s = σ := stageProg_pair_encode k σ
  have heval : (c.evaln s.unpair.1 (Encodable.encode (m, σ))).isSome = true := by
    rw [Nat.unpair_pair, Option.isSome_iff_exists]
    exact ⟨y, hk⟩
  have hmem : σ ∈ rawStageList c m (s + 1) := by
    rw [rawStageList_succ, hstage]
    split_ifs
    exact List.mem_append_right _ (List.mem_singleton_self σ)
  exact ⟨s + 1, σ, hmem, hX⟩

private def listDiffList : List (List Bool) → List (List Bool) → List (List Bool)
  | [], _ => []
  | σ :: L₁, L₂ => cylinderDiffList σ L₂ ++ listDiffList L₁ L₂

private lemma listDiffList_nil (L₂ : List (List Bool)) : listDiffList [] L₂ = [] := rfl

private lemma listDiffList_cons (σ : List Bool) (L₁ L₂ : List (List Bool)) :
    listDiffList (σ :: L₁) L₂ = cylinderDiffList σ L₂ ++ listDiffList L₁ L₂ := rfl

private lemma primrec₂_listDiffList : Primrec₂ listDiffList := by
  have hL₂ : Primrec (fun p : (List (List Bool) × List (List Bool)) ×
      (List Bool × List (List Bool) × List (List Bool)) ↦ p.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hσ : Primrec (fun p : (List (List Bool) × List (List Bool)) ×
      (List Bool × List (List Bool) × List (List Bool)) ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hih : Primrec (fun p : (List (List Bool) × List (List Bool)) ×
      (List Bool × List (List Bool) × List (List Bool)) ↦ p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  refine Primrec₂.mk <| (Primrec.list_rec Primrec.fst (Primrec.const ([] : List (List Bool)))
    (Primrec.list_append.comp (primrec_cylinderDiffList.comp hσ hL₂) hih).to₂).of_eq
    fun ⟨L₁, L₂⟩ ↦ ?_
  induction L₁ with
  | nil => rfl
  | cons σ L₁ ih => rw [listDiffList_cons, ← ih]

private lemma cylinderListSet_listDiffList (L₁ L₂ : List (List Bool)) :
    cylinderListSet (listDiffList L₁ L₂) = cylinderListSet L₁ \ cylinderListSet L₂ := by
  induction L₁ with
  | nil => simp [listDiffList_nil]
  | cons σ L₁ ih =>
    have hcons : cylinderListSet (σ :: L₁) = PiNat.wordCylinder σ ∪ cylinderListSet L₁ := by
      ext X
      simp
    rw [listDiffList_cons, cylinderListSet_append, ih, hcons, Set.union_sdiff_distrib]
    congr 1
    rw [cylinderListSet_def, cylinderListSet_def, wordCylinder_diff_biUnion_eq_cylinderDiffList]

private lemma exists_totalSolovayTest_of_schnorrTest {V : ℕ → Set (ℕ → Bool)}
    (hV : IsSchnorrTest V) {X : ℕ → Bool} (hX : X ∈ ⋂ m : ℕ, V m) :
    ∃ S : ℕ → List (List Bool), IsTotalSolovayTest S ∧ CapturesTotalSolovay S X := by
  classical
  obtain ⟨R, hR, hVEq⟩ := isUniformCEOpenSeq_iff.mp hV.isUniformCEOpenSeq
  obtain ⟨c, hc⟩ := exists_code_for_pair hR
  let S : ℕ → List (List Bool) := fun n ↦
    listDiffList (rawStageList c n.unpair.1 (n.unpair.2 + 1))
      (rawStageList c n.unpair.1 n.unpair.2)
  have hS_comp : Computable S := by
    have hm : Primrec (fun n : ℕ ↦ n.unpair.1) := Primrec.fst.comp Primrec.unpair
    have hs : Primrec (fun n : ℕ ↦ n.unpair.2) := Primrec.snd.comp Primrec.unpair
    have h1 := (primrec₂_rawStageList c).comp hm (Primrec.succ.comp hs)
    have h2 := (primrec₂_rawStageList c).comp hm hs
    exact (primrec₂_listDiffList.comp h1 h2).to_comp
  let U : ℕ → ℕ → Set (ℕ → Bool) := fun m s ↦ cylinderListSet (rawStageList c m s)
  let D : ℕ → ℕ → Set (ℕ → Bool) := fun m s ↦
    cylinderListSet (listDiffList (rawStageList c m (s + 1)) (rawStageList c m s))
  have hD_eq : ∀ m s : ℕ, D m s = U m (s + 1) \ U m s :=
    fun m s ↦ cylinderListSet_listDiffList _ _
  have hU_mono : ∀ m : ℕ, Monotone (U m) := by
    intro m s₁ s₂ hle Y hY
    rcases mem_cylinderListSet_iff.mp hY with ⟨σ, hσ, hYσ⟩
    exact mem_cylinderListSet_iff.mpr ⟨σ, mem_rawStageList_of_le c hle hσ, hYσ⟩
  have hrow_hasSum : ∀ m : ℕ,
      HasSum (fun s : ℕ ↦ (fairCoinMeasure (D m s)).toReal)
        (fairCoinMeasure (V m)).toReal := by
    intro m
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg) _).mpr ?_
    have hstep : ∀ s : ℕ, (fairCoinMeasure (D m s)).toReal =
        (fairCoinMeasure (U m (s + 1))).toReal - (fairCoinMeasure (U m s)).toReal := by
      intro s
      rw [hD_eq m s, MeasureTheory.measure_sdiff (hU_mono m (Nat.le_succ s))
        (measurableSet_cylinderListSet _).nullMeasurableSet (MeasureTheory.measure_ne_top _ _),
        ENNReal.toReal_sub_of_le (MeasureTheory.measure_mono (hU_mono m (Nat.le_succ s)))
          (MeasureTheory.measure_ne_top _ _)]
    have hsum_range : ∀ T : ℕ,
        (∑ s ∈ Finset.range T, (fairCoinMeasure (D m s)).toReal) =
          (fairCoinMeasure (U m T)).toReal := by
      intro T
      have hcongr : (∑ s ∈ Finset.range T, (fairCoinMeasure (D m s)).toReal) =
          ∑ s ∈ Finset.range T,
            ((fairCoinMeasure (U m (s + 1))).toReal - (fairCoinMeasure (U m s)).toReal) :=
        Finset.sum_congr rfl fun s _ ↦ hstep s
      rw [hcongr, Finset.sum_range_sub (fun s ↦ (fairCoinMeasure (U m s)).toReal) T]
      simp [U, rawStageList_zero]
    have htend_enn : Filter.Tendsto (fun T : ℕ ↦ fairCoinMeasure (U m T))
        Filter.atTop (nhds (fairCoinMeasure (V m))) := by
      rw [← iUnion_cylinderListSet_rawStageList c hc hVEq m]
      exact MeasureTheory.tendsto_measure_iUnion_atTop (hU_mono m)
    have htend_real : Filter.Tendsto (fun T : ℕ ↦ (fairCoinMeasure (U m T)).toReal)
        Filter.atTop (nhds (fairCoinMeasure (V m)).toReal) :=
      (ENNReal.tendsto_toReal (MeasureTheory.measure_ne_top _ _)).comp htend_enn
    exact htend_real.congr fun T ↦ (hsum_range T).symm
  let g : ℕ × ℕ → ℝ := fun p ↦ (fairCoinMeasure (D p.1 p.2)).toReal
  have hg_sum : Summable g := by
    refine (summable_prod_of_nonneg (fun _ ↦ ENNReal.toReal_nonneg)).mpr
      ⟨fun m ↦ (hrow_hasSum m).summable, ?_⟩
    have hts_eq : (fun m : ℕ ↦ ∑' s : ℕ, g (m, s)) =
        fun m : ℕ ↦ (fairCoinMeasure (V m)).toReal :=
      funext fun m ↦ (hrow_hasSum m).tsum_eq
    rw [hts_eq]
    exact hV.summable_measure_real
  have hg_tsum : (∑' p : ℕ × ℕ, g p) = ∑' m : ℕ, (fairCoinMeasure (V m)).toReal := by
    rw [hg_sum.tsum_prod]
    congr 1
    ext m
    exact (hrow_hasSum m).tsum_eq
  let f : ℕ → ℝ := fun n ↦ (fairCoinMeasure (cylinderListSet (S n))).toReal
  have hf_eq : f = fun n ↦ g (Nat.pairEquiv.symm n) := rfl
  have hf_sum : Summable f := by
    rw [hf_eq]
    exact (Equiv.summable_iff Nat.pairEquiv.symm).mpr hg_sum
  have hf_tsum : (∑' n : ℕ, f n) = ∑' m : ℕ, (fairCoinMeasure (V m)).toReal := by
    rw [hf_eq, Equiv.tsum_eq Nat.pairEquiv.symm g, hg_tsum]
  have hS_test : IsTotalSolovayTest S :=
    isTotalSolovayTest_iff.mpr ⟨hS_comp, hf_sum, hf_tsum ▸ hV.isComputablePoint_tsum_measure⟩
  have hS_cap : CapturesTotalSolovay S X := by
    rw [capturesTotalSolovay_iff_forall_exists_ge]
    intro N
    let m := N + 1
    have hXm : X ∈ V m := Set.mem_iInter.mp hX m
    rw [← iUnion_cylinderListSet_rawStageList c hc hVEq m] at hXm
    obtain ⟨T, hXT⟩ := Set.mem_iUnion.mp hXm
    let T₀ := Nat.find (⟨T, hXT⟩ : ∃ t : ℕ, X ∈ U m t)
    have hT₀_spec : X ∈ U m T₀ := Nat.find_spec (⟨T, hXT⟩ : ∃ t : ℕ, X ∈ U m t)
    have hT₀_ne : T₀ ≠ 0 := by
      intro h0
      rw [h0] at hT₀_spec
      simp [U, rawStageList_zero] at hT₀_spec
    obtain ⟨s, hs⟩ : ∃ s : ℕ, T₀ = s + 1 := ⟨T₀ - 1, by omega⟩
    have hnot_s : X ∉ U m s := Nat.find_min (⟨T, hXT⟩ : ∃ t : ℕ, X ∈ U m t) (by omega)
    have hmem_D : X ∈ D m s := by
      rw [hD_eq m s, ← hs]
      exact ⟨hT₀_spec, hnot_s⟩
    refine ⟨Nat.pair m s, (Nat.le_add_right N 1).trans (Nat.left_le_pair m s), ?_⟩
    simpa [S, D, Nat.unpair_pair] using hmem_D
  exact ⟨S, hS_test, hS_cap⟩

/-- **Downey–Griffiths Characterization of Schnorr Randomness**: an infinite binary sequence
`X : ℕ → Bool` is Schnorr random if and only if no total Solovay test captures `X` infinitely
often. -/
theorem isSchnorrRandom_iff_forall_totalSolovay {X : ℕ → Bool} :
    IsSchnorrRandom X ↔
      ∀ S : ℕ → List (List Bool), IsTotalSolovayTest S → ¬ CapturesTotalSolovay S X := by
  refine ⟨fun hX S hS hcap ↦ ?_, fun h V hV hmem ↦ ?_⟩
  · obtain ⟨V, hV, hmem⟩ := exists_schnorrTest_of_totalSolovayTest hS hcap
    exact hX V hV hmem
  · obtain ⟨S, hS, hcap⟩ := exists_totalSolovayTest_of_schnorrTest hV hmem
    exact h S hS hcap

/-- `X : ℕ → Bool` fails to be Schnorr random iff some total Solovay test captures `X` infinitely
often. -/
theorem not_isSchnorrRandom_iff_exists_totalSolovay {X : ℕ → Bool} :
    ¬ IsSchnorrRandom X ↔
      ∃ S : ℕ → List (List Bool), IsTotalSolovayTest S ∧ CapturesTotalSolovay S X := by
  rw [isSchnorrRandom_iff_forall_totalSolovay]
  push Not
  rfl

end DowneyGriffithsEquivalence

section Witnesses

/-- Non-vacuity witness: there exists a Schnorr test on `ℕ → Bool`. -/
theorem exists_isSchnorrTest : ∃ V : ℕ → Set (ℕ → Bool), IsSchnorrTest V :=
  ⟨fun m ↦ PiNat.wordCylinder (prefixWord (fun _ ↦ false) m),
    isSchnorrTest_prefixWord (Computable.const false)⟩

/-- Non-tautology witness: some sequence of subsets of `ℕ → Bool` is not a Schnorr test. -/
theorem exists_not_isSchnorrTest : ∃ V : ℕ → Set (ℕ → Bool), ¬ IsSchnorrTest V :=
  ⟨fun _ ↦ Set.univ, fun hV ↦ by
    have hle := hV.measure_le 1
    rw [fairCoinMeasure_univ, pow_one] at hle
    norm_num at hle⟩

private def falseWord : ℕ → List Bool
  | 0 => []
  | n + 1 => false :: falseWord n

private lemma length_falseWord (n : ℕ) : (falseWord n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [falseWord, ih]

private lemma getElem_falseWord (n i : ℕ) (hi : i < (falseWord n).length) :
    (falseWord n)[i] = false := by
  induction n generalizing i with
  | zero => simp [falseWord] at hi
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa [falseWord] using hi)

private lemma primrec_falseWord : Primrec falseWord := by
  refine (Primrec.nat_rec₁ ([] : List Bool)
    (Primrec.list_cons.comp (Primrec.const false) Primrec.snd).to₂).of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [falseWord, ih]

/-- Strict separation from Martin-Löf tests: there exists a Martin-Löf test `V` on `ℕ → Bool`
that is not a Schnorr test. -/
theorem exists_isMartinLofTest_not_isSchnorrTest :
    ∃ V : ℕ → Set (ℕ → Bool), IsMartinLofTest V ∧ ¬ IsSchnorrTest V := by
  let A : ℕ → Prop := fun m ↦ ((Denumerable.ofNat Nat.Partrec.Code m).eval 0).Dom
  have hA_re : REPred A :=
    (ComputablePred.halting_problem_re 0).comp (Primrec.ofNat Nat.Partrec.Code).to_comp
  have hA_not_comp : ¬ ComputablePred A := fun hA ↦ by
    obtain ⟨fA, hfA, hfA_eq⟩ := ComputablePred.computable_iff.mp hA
    refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr
      ⟨fun c ↦ fA (Encodable.encode c), hfA.comp Computable.encode, funext fun c ↦ propext ?_⟩)
    simpa [A] using Eq.to_iff (congr_fun hfA_eq (Encodable.encode c))
  let V : ℕ → Set (ℕ → Bool) :=
    fun m ↦ {X | A m ∧ X ∈ PiNat.wordCylinder (falseWord (m + 1))}
  have hV_eq_of : ∀ {m : ℕ}, A m → V m = PiNat.wordCylinder (falseWord (m + 1)) :=
    fun hm ↦ Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hm, h⟩⟩
  have hV_eq_empty : ∀ {m : ℕ}, ¬ A m → V m = ∅ :=
    fun hm ↦ Set.ext fun _ ↦ ⟨fun h ↦ (hm h.1).elim, False.elim⟩
  have heq_pred : ComputablePred (fun p : ℕ × List Bool ↦ p.2 = falseWord (p.1 + 1)) :=
    Computable.computablePred <|
      Primrec.eq.decide.to_comp.comp Computable.snd
        ((primrec_falseWord.comp (Primrec.succ.comp Primrec.fst)).to_comp)
  have hML : IsMartinLofTest V := by
    refine isMartinLofTest_iff.mpr
      ⟨isUniformCEOpenSeq_iff.mpr
        ⟨fun p ↦ A p.1 ∧ p.2 = falseWord (p.1 + 1),
          rePred_and (hA_re.comp Computable.fst) heq_pred.to_re, fun m ↦ ?_⟩,
        fun m ↦ ?_⟩
    · ext X
      simp [V]
    · by_cases hm : A m
      · rw [hV_eq_of hm, fairCoinMeasure_wordCylinder, length_falseWord, pow_succ']
        exact mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.mpr (by norm_num))
      · rw [hV_eq_empty hm, MeasureTheory.measure_empty]
        exact zero_le
  refine ⟨V, hML, fun hS ↦ hA_not_comp ?_⟩
  obtain ⟨_, μ, hμ, hdist⟩ := isSchnorrTest_iff.mp hS
  obtain ⟨fle, hfle, hfle_eq⟩ := ComputablePred.computable_iff.mp computablePred_rat_le
  have hlhs : Computable (fun m : ℕ ↦ (2 : ℚ)⁻¹ ^ (m + 2)) :=
    computable_rat_pow.comp (Computable.const (2 : ℚ)⁻¹)
      (Primrec.succ.comp (Primrec.succ.comp Primrec.id)).to_comp
  have hrhs : Computable (fun m : ℕ ↦ μ m (m + 3)) :=
    hμ.comp Computable.id
      (Primrec.succ.comp (Primrec.succ.comp (Primrec.succ.comp Primrec.id))).to_comp
  refine ComputablePred.computable_iff.mpr
    ⟨fun m ↦ fle ((2 : ℚ)⁻¹ ^ (m + 2), μ m (m + 3)), hfle.comp (hlhs.pair hrhs),
      funext fun m ↦ propext ?_⟩
  rw [← Eq.to_iff (congr_fun hfle_eq ((2 : ℚ)⁻¹ ^ (m + 2), μ m (m + 3)))]
  have hd := abs_le.mp (hdist m (m + 3))
  rw [two_zpow_neg_cast_eq_inv_pow (m + 3)] at hd
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := pow_pos (by positivity) m
  have hp3 : (2 : ℝ)⁻¹ ^ (m + 3) = (1 / 8 : ℝ) * (2 : ℝ)⁻¹ ^ m := by ring
  have hp2 : (((2 : ℚ)⁻¹ ^ (m + 2) : ℚ) : ℝ) = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ m := by
    push_cast; ring
  constructor
  · intro hm
    have hvm : (fairCoinMeasure (V m)).toReal = (1 / 2 : ℝ) * (2 : ℝ)⁻¹ ^ m := by
      rw [hV_eq_of hm, fairCoinMeasure_wordCylinder, length_falseWord, ENNReal.toReal_pow,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      ring
    rw [← Rat.cast_le (K := ℝ), hp2]
    linarith [hd.1]
  · intro hle
    by_contra hm
    have hvm : (fairCoinMeasure (V m)).toReal = 0 := by
      rw [hV_eq_empty hm, MeasureTheory.measure_empty, ENNReal.toReal_zero]
    have hle_r : (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ (μ m (m + 3) : ℝ) := by
      rw [← hp2]; exact Rat.cast_le.mpr hle
    linarith [hd.2]

private def geomTotalSolovayTest (n : ℕ) : List (List Bool) :=
  [falseWord (n + 1)]

private lemma computable_geomTotalSolovayTest : Computable geomTotalSolovayTest :=
  (Primrec.list_cons.comp (primrec_falseWord.comp (Primrec.succ.comp Primrec.id))
    (Primrec.const ([] : List (List Bool)))).to_comp

private lemma isTotalSolovayTest_geom : IsTotalSolovayTest geomTotalSolovayTest := by
  have hmeas : (fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (geomTotalSolovayTest n))).toReal) =
      fun n : ℕ ↦ ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) := by
    ext n
    rw [geomTotalSolovayTest, cylinderListSet_singleton, fairCoinMeasure_wordCylinder,
      length_falseWord, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, pow_succ']
    ring
  have hhasSum : HasSum
      (fun n : ℕ ↦ (fairCoinMeasure (cylinderListSet (geomTotalSolovayTest n))).toReal) 1 := by
    rw [hmeas]
    have hgeo :=
      (hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by positivity) (by norm_num)).mul_left
        (1 / 2 : ℝ)
    have h1 : (1 / 2 : ℝ) * (1 - (1 / 2 : ℝ))⁻¹ = 1 := by norm_num
    rwa [h1] at hgeo
  refine isTotalSolovayTest_iff.mpr
    ⟨computable_geomTotalSolovayTest, hhasSum.summable, hhasSum.tsum_eq ▸ ?_⟩
  simpa using isComputablePoint_cauchyRepReal_rat 1

/-- Non-vacuity witness: there exists a total Solovay test on `ℕ → Bool`. -/
theorem exists_isTotalSolovayTest : ∃ S : ℕ → List (List Bool), IsTotalSolovayTest S :=
  ⟨geomTotalSolovayTest, isTotalSolovayTest_geom⟩

/-- Non-tautology witness: some sequence `S : ℕ → List (List Bool)` is not a total Solovay test. -/
theorem exists_not_isTotalSolovayTest : ∃ S : ℕ → List (List Bool), ¬ IsTotalSolovayTest S := by
  refine ⟨fun _ ↦ [[]], fun hS ↦ ?_⟩
  have hsum := hS.summable_measure
  have heq : (fun _ : ℕ ↦ (fairCoinMeasure (cylinderListSet ([[]] : List (List Bool)))).toReal) =
      fun _ : ℕ ↦ (1 : ℝ) := by
    ext _
    simp
  rw [heq, summable_const_iff] at hsum
  norm_num at hsum

/-- Active witness: there exist a total Solovay test `S` and a sequence `X` captured by `S`. -/
theorem exists_capturesTotalSolovay :
    ∃ (S : ℕ → List (List Bool)) (X : ℕ → Bool),
      IsTotalSolovayTest S ∧ CapturesTotalSolovay S X := by
  refine ⟨geomTotalSolovayTest, fun _ ↦ false, isTotalSolovayTest_geom,
    capturesTotalSolovay_iff_forall_exists_ge.mpr fun N ↦ ⟨N, le_rfl, ?_⟩⟩
  rw [geomTotalSolovayTest, cylinderListSet_singleton, PiNat.mem_wordCylinder_iff]
  intro i hi
  exact (getElem_falseWord (N + 1) i hi).symm

/-- Separation witness: there exist a total Solovay test `S` and a sequence `X` not captured by
`S`. -/
theorem exists_not_capturesTotalSolovay :
    ∃ (S : ℕ → List (List Bool)) (X : ℕ → Bool),
      IsTotalSolovayTest S ∧ ¬ CapturesTotalSolovay S X := by
  obtain ⟨X, hX⟩ := exists_isMartinLofRandom
  exact ⟨geomTotalSolovayTest, X, isTotalSolovayTest_geom,
    isSchnorrRandom_iff_forall_totalSolovay.mp hX.isSchnorrRandom
      geomTotalSolovayTest isTotalSolovayTest_geom⟩

/-- Existence witness: there exists a Schnorr random sequence `X : ℕ → Bool`. -/
theorem exists_isSchnorrRandom : ∃ X : ℕ → Bool, IsSchnorrRandom X :=
  let ⟨X, hX⟩ := exists_isMartinLofRandom
  ⟨X, hX.isSchnorrRandom⟩

/-- Non-tautology witness: there exists a sequence `X : ℕ → Bool` that is not Schnorr random. -/
theorem exists_not_isSchnorrRandom : ∃ X : ℕ → Bool, ¬ IsSchnorrRandom X :=
  ⟨fun _ ↦ false, not_isSchnorrRandom_of_computable (Computable.const false)⟩

end Witnesses

end Computability

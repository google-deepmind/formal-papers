module

public import PaperLib.Computability.ComputableAnalysis.CauchyReal
public import TauCeti.Computability.SingleOracle.Code

import PaperLib.Computability.Halting.Completeness
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Computability.RE
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Left- and Right-Computable Reals, Specker–Turing Halting Reals, and Semi-Computable Functions

This module develops the theory of one-sided computable real numbers,
Specker–Turing halting reals, ascending real representations, and uniformly left-computable real
functions:

- Left-computable (`IsLeftComputableReal`) and right-computable (`IsRightComputableReal`) real
  numbers, negation duality, strict-monotonicity and dyadic-rational characterizations, equivalence
  with computably enumerable Dedekind cuts, Post's two-sided characterization of `cauchyRepReal`-
  computable reals, and algebraic closure under addition, extrema, and nonnegative multiplication.
- Turing's ternary halting real `haltingTernaryReal P = ∑' n, 1_{P(n)} 3^{-(n+1)}` with explicit
  `Summable` guard and `[0, 1 / 2]` bounds, left-computability for every `REPred P`, the
  unconditional equivalence `cauchyRepReal.IsComputablePoint (haltingTernaryReal P) ↔
  ComputablePred P`, and instantiation at `Nat.Partrec.diagonalHaltingSet` yielding Specker–Turing
  left-computable non-computable reals.
- The ascending representation `ascendingRealRep : Representation ℝ`, single-oracle uniform left-
  computability `IsLeftComputableOn f S` over dyadic rapid Cauchy oracles, the exact representation
  bridge `isLeftComputableOn_iff_isComputableMap`, closure under Cauchy-computable maps, domain
  restriction, constants, addition, nonnegative multiplication, `Finset.sum`, precomposition, and
  countable `tsum` of uniformly left-computable nonnegative families, evaluation at computable
  points, lower semicontinuity (`LowerSemicontinuousOn`), and nontrivial separation witnesses.

## Main declarations

- `Computability.IsLeftComputableReal`, `Computability.isLeftComputableReal_iff_strictMono`,
  `Computability.isLeftComputableReal_iff_dyadic`,
  `Computability.isLeftComputableReal_iff_rePred_lt`,
  `Computability.IsRightComputableReal`, `Computability.isRightComputableReal_neg_iff`,
  `Computability.isLeftComputableReal_neg_iff`,
  `Computability.isComputablePoint_cauchyRepReal_iff_left_and_right`,
  `Computability.IsLeftComputableReal.add`, `Computability.IsLeftComputableReal.mul_of_nonneg`,
  `Computability.isLeftComputableReal_ratCast`.
- `Computability.haltingTernaryReal`, `Computability.summable_haltingTernaryReal`,
  `Computability.haltingTernaryReal_bounds`,
  `Computability.isLeftComputableReal_haltingTernaryReal`,
  `Computability.isComputablePoint_haltingTernaryReal_iff`,
  `Computability.exists_isLeftComputableReal_and_not_isComputablePoint`,
  `Computability.exists_isLeftComputableReal_and_not_isRightComputableReal`.
- `Computability.ascendingRealRep`, `Computability.isComputablePoint_ascendingRealRep_iff`,
  `Computability.IsLeftComputableOn`, `Computability.isLeftComputableOn_iff_isComputableMap`,
  `Computability.IsLeftComputableOn.of_isComputableMap`, `Computability.IsLeftComputableOn.mono`,
  `Computability.IsLeftComputableOn.add`, `Computability.IsLeftComputableOn.mul_of_nonneg`,
  `Computability.isLeftComputableOn_finset_sum`, `Computability.IsLeftComputableOn.comp_mapsTo`,
  `Computability.isLeftComputableOn_tsum_of_isComputableMap`,
  `Computability.isLeftComputableOn_tsum`,
  `Computability.IsLeftComputableOn.isLeftComputableReal_apply`,
  `Computability.IsLeftComputableOn.lowerSemicontinuousOn`.

## References

* Floris Persiau, Jasper De Bock, Gert de Cooman, *On the (dis)similarities between stationary
  imprecise and non-stationary precise uncertainty models in algorithmic randomness*,
  arXiv:2204.09499 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology

namespace Computability

open Weihrauch

/-! ### Left- and right-computable real numbers -/

section LeftAndRightComputable

private abbrev encodeRat (q : ℚ) : ℕ := @Encodable.encode ℚ Primcodable.toEncodable q

private abbrev encodeInt (z : ℤ) : ℕ := @Encodable.encode ℤ Primcodable.toEncodable z

private lemma ofNat_encodeRat (q : ℚ) : Denumerable.ofNat ℚ (encodeRat q) = q :=
  Denumerable.ofNat_encode q

private lemma ofNat_encodeInt (z : ℤ) : Denumerable.ofNat ℤ (encodeInt z) = z :=
  Denumerable.ofNat_encode z

private lemma computable_rat_floor : Computable (Int.floor : ℚ → ℤ) := by
  have hz : Computable fun p : ℚ × ℕ ↦ (Denumerable.ofNat ℤ p.2 : ℚ) :=
    computable_rat_ofInt.comp ((Primrec.ofNat ℤ).to_comp.comp Computable.snd)
  have hpred : ComputablePred fun p : ℚ × ℕ ↦
      (Denumerable.ofNat ℤ p.2 : ℚ) ≤ p.1 ∧ p.1 < (Denumerable.ofNat ℤ p.2 : ℚ) + 1 :=
    (ComputablePred.computable_of_manyOneReducible
        ⟨_, hz.pair Computable.fst, fun _ ↦ Iff.rfl⟩ computablePred_rat_le).and
      (ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.fst.pair (computable_rat_add.comp hz (Computable.const 1)),
          fun _ ↦ Iff.rfl⟩ computablePred_rat_lt)
  have hex : ∀ q : ℚ, ∃ k : ℕ,
      (Denumerable.ofNat ℤ k : ℚ) ≤ q ∧ q < (Denumerable.ofNat ℤ k : ℚ) + 1 :=
    fun q ↦ ⟨encodeInt ⌊q⌋, by rw [ofNat_encodeInt]; exact ⟨Int.floor_le q, Int.lt_floor_add_one q⟩⟩
  exact ((Primrec.ofNat ℤ).to_comp.comp (Computable.find hpred hex)).of_eq fun q ↦
    (Int.floor_eq_iff.mpr (Nat.find_spec (hex q))).symm

private lemma computable_rat_max : Computable₂ (Max.max : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.snd Computable.fst).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private lemma computable_rat_min : Computable₂ (Min.min : ℚ → ℚ → ℚ) := by
  classical
  exact Computable₂.mk <| (Computable.cond computablePred_rat_le.decide
    Computable.fst Computable.snd).of_eq fun p ↦ by
    by_cases h : p.1 ≤ p.2 <;> simp [h, le_of_not_ge]

private def ratRunningMax (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => f 0
  | n + 1 => Max.max (ratRunningMax f n) (f (n + 1))

private lemma computable_ratRunningMax {f : ℕ → ℚ} (hf : Computable f) :
    Computable (ratRunningMax f) :=
  (Computable.nat_rec Computable.id (Computable.const (f 0))
    (computable_rat_max.comp (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂).of_eq fun n ↦ by
    induction n with | zero => rfl | succ n ih => exact congrArg (Max.max · (f (n + 1))) ih

private lemma monotone_ratRunningMax (f : ℕ → ℚ) : Monotone (ratRunningMax f) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

private lemma le_ratRunningMax (f : ℕ → ℚ) : ∀ n : ℕ, f n ≤ ratRunningMax f n
  | 0 => le_rfl | _ + 1 => le_max_right _ _

private lemma ratRunningMax_lt_of_forall_lt {f : ℕ → ℚ} {x : ℝ}
    (hf : ∀ n : ℕ, (f n : ℝ) < x) : ∀ n : ℕ, (ratRunningMax f n : ℝ) < x
  | 0 => hf 0
  | n + 1 => by
    rw [ratRunningMax, Rat.cast_max]; exact max_lt (ratRunningMax_lt_of_forall_lt hf n) (hf (n + 1))

private lemma tendsto_two_inv_pow :
    Filter.Tendsto (fun n : ℕ ↦ ((2⁻¹ : ℝ)) ^ n) Filter.atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

private def dyadicFloor (n : ℕ) (q : ℚ) : ℚ :=
  (⌊(2 : ℚ) ^ n * q⌋ : ℚ) * (2 : ℚ) ^ (-(n : ℤ))

private lemma computable_dyadicFloor : Computable₂ dyadicFloor :=
  (computable_rat_mul.comp
    (computable_rat_ofInt.comp (computable_rat_floor.comp
      (computable_rat_mul.comp (computable_rat_pow.comp (Computable.const 2) Computable.fst)
        Computable.snd)))
    (computable_rat_zpow.comp (Computable.const 2)
      (primrec_int_neg.to_comp.comp (primrec_int_ofNat.to_comp.comp Computable.fst)))).to₂

private lemma dyadicFloor_isDyadic (n : ℕ) (q : ℚ) :
    ∃ p k : ℤ, dyadicFloor n q = p * 2 ^ k :=
  ⟨⌊(2 : ℚ) ^ n * q⌋, -(n : ℤ), rfl⟩

private lemma dyadicFloor_le (n : ℕ) (q : ℚ) : dyadicFloor n q ≤ q := by
  refine (mul_le_mul_of_nonneg_right (Int.floor_le ((2 : ℚ) ^ n * q))
    (zpow_nonneg (a := (2 : ℚ)) (by positivity) _)).trans_eq ?_
  rw [zpow_neg, zpow_natCast, mul_comm ((2 : ℚ) ^ n) q, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

private lemma sub_two_zpow_lt_dyadicFloor (n : ℕ) (q : ℚ) :
    q - (2 : ℚ) ^ (-(n : ℤ)) < dyadicFloor n q := by
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right
    (sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one ((2 : ℚ) ^ n * q)))
    (zpow_pos (a := (2 : ℚ)) (by positivity) _))
  rw [sub_mul, one_mul, zpow_neg, zpow_natCast, mul_comm ((2 : ℚ) ^ n) q, mul_assoc,
    mul_inv_cancel₀ (by positivity), mul_one]

private lemma monotone_dyadicFloor_comp {b : ℕ → ℚ} (hb : Monotone b) :
    Monotone fun n ↦ dyadicFloor n (b n) := by
  intro m n hmn; dsimp only [dyadicFloor]; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  have hd : (((⌊(2 : ℚ) ^ m * b m⌋ * (2 : ℤ) ^ d : ℤ) : ℚ)) ≤ (2 : ℚ) ^ (m + d) * b (m + d) := by
    push_cast
    calc (⌊(2 : ℚ) ^ m * b m⌋ : ℚ) * (2 : ℚ) ^ d
        ≤ ((2 : ℚ) ^ m * b (m + d)) * (2 : ℚ) ^ d := mul_le_mul_of_nonneg_right
          ((Int.floor_le _).trans (mul_le_mul_of_nonneg_left (hb hmn) (by positivity)))
          (by positivity)
      _ = (2 : ℚ) ^ (m + d) * b (m + d) := by rw [pow_add]; ring
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Int.le_floor.mpr hd :
      (⌊(2 : ℚ) ^ m * b m⌋ : ℚ) * (2 : ℚ) ^ d ≤ (⌊(2 : ℚ) ^ (m + d) * b (m + d)⌋ : ℚ))
    (zpow_nonneg (a := (2 : ℚ)) (by positivity) (-((m + d : ℕ) : ℤ))))
  rw [mul_assoc, ← zpow_natCast (2 : ℚ) d, ← zpow_add₀ (by norm_num)]; congr 2; omega

private lemma tendsto_dyadicFloor_comp {b : ℕ → ℚ} {x : ℝ}
    (htend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 x)) :
    Filter.Tendsto (fun n ↦ (dyadicFloor n (b n) : ℝ)) Filter.atTop (𝓝 x) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using htend.sub tendsto_two_inv_pow) htend (fun n ↦ ?_)
    (fun n ↦ by exact_mod_cast dyadicFloor_le n (b n))
  have hcast : ((b n - (2 : ℚ) ^ (-(n : ℤ)) : ℚ) : ℝ) = (b n : ℝ) - ((2 : ℝ) ^ n)⁻¹ := by
    push_cast; rw [zpow_neg, zpow_natCast]
  exact hcast ▸ Rat.cast_le.mpr (sub_two_zpow_lt_dyadicFloor n (b n)).le

/-- A real number $x \in \mathbb{R}$ is left-computable (lower semi-computable) if it is the limit
of a computable nondecreasing sequence of rational numbers. -/
def IsLeftComputableReal (x : ℝ) : Prop :=
  ∃ a : ℕ → ℚ, Computable a ∧ Monotone a ∧
    Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x)

/-- Definitional equality for `IsLeftComputableReal`. -/
theorem isLeftComputableReal_def (x : ℝ) :
    IsLeftComputableReal x =
      ∃ a : ℕ → ℚ, Computable a ∧ Monotone a ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x) := by rfl

/-- Unfolding equivalence for `IsLeftComputableReal`. -/
@[simp, grind =]
theorem isLeftComputableReal_iff {x : ℝ} :
    IsLeftComputableReal x ↔
      ∃ a : ℕ → ℚ, Computable a ∧ Monotone a ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x) := Iff.rfl

/-- A real number $x \in \mathbb{R}$ is right-computable (upper semi-computable) if it is the limit
of a computable nonincreasing sequence of rational numbers. -/
def IsRightComputableReal (x : ℝ) : Prop :=
  ∃ b : ℕ → ℚ, Computable b ∧ Antitone b ∧
    Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 x)

/-- Definitional equality for `IsRightComputableReal`. -/
theorem isRightComputableReal_def (x : ℝ) :
    IsRightComputableReal x =
      ∃ b : ℕ → ℚ, Computable b ∧ Antitone b ∧
        Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 x) := by rfl

/-- Unfolding equivalence for `IsRightComputableReal`. -/
@[simp, grind =]
theorem isRightComputableReal_iff {x : ℝ} :
    IsRightComputableReal x ↔
      ∃ b : ℕ → ℚ, Computable b ∧ Antitone b ∧
        Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 x) := Iff.rfl

/-- Negating a real number swaps left-computability and right-computability: $-x$ is
right-computable if and only if $x$ is left-computable. -/
theorem isRightComputableReal_neg_iff {x : ℝ} :
    IsRightComputableReal (-x) ↔ IsLeftComputableReal x :=
  ⟨fun ⟨b, hb, hanti, ht⟩ ↦
      ⟨fun n ↦ -b n, computable_rat_neg.comp hb, hanti.neg, by simpa using ht.neg⟩,
    fun ⟨a, ha, hmono, ht⟩ ↦
      ⟨fun n ↦ -a n, computable_rat_neg.comp ha, hmono.neg, by simpa using ht.neg⟩⟩

/-- Negating a real number swaps right-computability and left-computability: $-x$ is
left-computable if and only if $x$ is right-computable. -/
theorem isLeftComputableReal_neg_iff {x : ℝ} :
    IsLeftComputableReal (-x) ↔ IsRightComputableReal x := by
  rw [← isRightComputableReal_neg_iff, neg_neg]

/-- A real number is left-computable if and only if it is the limit of a computable strictly
increasing rational sequence. -/
theorem isLeftComputableReal_iff_strictMono {x : ℝ} :
    IsLeftComputableReal x ↔
      ∃ a : ℕ → ℚ, Computable a ∧ StrictMono a ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x) := by
  refine ⟨fun ⟨a, ha, hmono, htend⟩ ↦ ?_, fun ⟨a, ha, hstrict, htend⟩ ↦
    ⟨a, ha, hstrict.monotone, htend⟩⟩
  refine ⟨fun n ↦ a n - (2⁻¹ : ℚ) ^ n,
    computable_rat_sub.comp ha (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.id),
    fun m n hmn ↦ ?_, by simpa using htend.sub tendsto_two_inv_pow⟩
  linarith [hmono hmn.le,
    pow_lt_pow_right_of_lt_one₀ (a := (2⁻¹ : ℚ)) (by positivity) (by norm_num) hmn]

/-- A real number is left-computable if and only if it is the limit of a computable nondecreasing
sequence of dyadic rationals $p \cdot 2^k$ ($p, k \in \mathbb{Z}$). -/
theorem isLeftComputableReal_iff_dyadic {x : ℝ} :
    IsLeftComputableReal x ↔
      ∃ a : ℕ → ℚ, Computable a ∧ (∀ n, ∃ p k : ℤ, a n = p * 2 ^ k) ∧ Monotone a ∧
        Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x) :=
  ⟨fun ⟨b, hb, hmono, htend⟩ ↦ ⟨fun n ↦ dyadicFloor n (b n),
      computable_dyadicFloor.comp Computable.id hb, fun n ↦ dyadicFloor_isDyadic n (b n),
      monotone_dyadicFloor_comp hmono, tendsto_dyadicFloor_comp htend⟩,
    fun ⟨a, ha, _, hmono, htend⟩ ↦ ⟨a, ha, hmono, htend⟩⟩

private lemma le_of_monotone_tendsto {a : ℕ → ℚ} {x : ℝ} (hmono : Monotone a)
    (htend : Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 x)) (n : ℕ) : (a n : ℝ) ≤ x :=
  ge_of_tendsto htend (Filter.eventually_ge_atTop n |>.mono fun _ hmn ↦ by exact_mod_cast hmono hmn)

private lemma ge_of_antitone_tendsto {b : ℕ → ℚ} {x : ℝ} (hanti : Antitone b)
    (htend : Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 x)) (n : ℕ) : x ≤ (b n : ℝ) :=
  le_of_tendsto htend (Filter.eventually_ge_atTop n |>.mono fun _ hmn ↦ by exact_mod_cast hanti hmn)

/-- Dedekind-cut characterization of left-computable reals: $x \in \mathbb{R}$ is left-computable
if and only if its strict lower rational cut $\{q \in \mathbb{Q} \mid q < x\}$ is computably
enumerable (`REPred`). -/
theorem isLeftComputableReal_iff_rePred_lt {x : ℝ} :
    IsLeftComputableReal x ↔ REPred fun q : ℚ ↦ (q : ℝ) < x := by
  refine ⟨fun ⟨a, ha, hmono, htend⟩ ↦ ?_, fun hre ↦ ?_⟩
  · have hpred : ComputablePred fun p : ℚ × ℕ ↦ p.1 < a p.2 :=
      ComputablePred.computable_of_manyOneReducible
        ⟨_, Computable.fst.pair (ha.comp Computable.snd), fun _ ↦ Iff.rfl⟩ computablePred_rat_lt
    refine (ComputablePred.rePred_exists (p := fun q n ↦ q < a n) hpred).of_eq fun q ↦
      ⟨fun ⟨n, hqn⟩ ↦ (Rat.cast_lt.mpr hqn).trans_le (le_of_monotone_tendsto hmono htend n),
        fun hqx ↦
          let ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hqx)).exists; ⟨n, Rat.cast_lt.mp hn⟩⟩
  · let A : Set ℕ := {k : ℕ | (Denumerable.ofNat ℚ k : ℝ) < x}
    obtain ⟨q₀, hq₀⟩ := exists_rat_lt x
    have hA_inf : A.Infinite := Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ encodeRat (q₀ - m))
      (fun m₁ m₂ heq ↦ Nat.cast_injective (R := ℚ) (by
        have h := congrArg (Denumerable.ofNat ℚ) heq
        rw [ofNat_encodeRat, ofNat_encodeRat] at h; linarith))
      (fun m ↦ by
        change (Denumerable.ofNat ℚ (encodeRat (q₀ - m)) : ℝ) < x
        rw [ofNat_encodeRat]; push_cast; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    obtain ⟨e, he_comp, -, he_range⟩ := exists_computable_injective_range_of_rePred_infinite
      (show REPred (· ∈ A) from hre.comp (Computable.ofNat ℚ)) hA_inf
    let qSeq : ℕ → ℚ := fun n ↦ Denumerable.ofNat ℚ (e n)
    have hq_lt : ∀ n : ℕ, (qSeq n : ℝ) < x := fun n ↦ (he_range ▸ ⟨n, rfl⟩ : e n ∈ A)
    refine ⟨ratRunningMax qSeq, computable_ratRunningMax ((Computable.ofNat ℚ).comp he_comp),
      monotone_ratRunningMax qSeq, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show x - ε < x by linarith)
    obtain ⟨N, hN⟩ : encodeRat r ∈ Set.range e := he_range.symm ▸ (show encodeRat r ∈ A by
      change (Denumerable.ofNat ℚ (encodeRat r) : ℝ) < x; rwa [ofNat_encodeRat])
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle_rn : (r : ℝ) ≤ (ratRunningMax qSeq n : ℝ) := by
      exact_mod_cast ((show qSeq N = r by dsimp only [qSeq]; rw [hN, ofNat_encodeRat]) ▸
        (le_ratRunningMax qSeq N).trans (monotone_ratRunningMax qSeq hn))
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [ratRunningMax_lt_of_forall_lt hq_lt n],
      by linarith [ratRunningMax_lt_of_forall_lt hq_lt n]⟩

/-- Dedekind-cut characterization of right-computable reals: $x \in \mathbb{R}$ is right-computable
if and only if its strict upper rational cut $\{q \in \mathbb{Q} \mid x < q\}$ is computably
enumerable (`REPred`). -/
theorem isRightComputableReal_iff_rePred_lt {x : ℝ} :
    IsRightComputableReal x ↔ REPred fun q : ℚ ↦ x < (q : ℝ) := by
  rw [← isLeftComputableReal_neg_iff, isLeftComputableReal_iff_rePred_lt]
  exact ManyOneEquiv.rePred_iff
    ⟨⟨(- ·), computable_rat_neg, fun _ ↦ by push_cast; constructor <;> intro h <;> linarith⟩,
      ⟨(- ·), computable_rat_neg, fun _ ↦ by push_cast; constructor <;> intro h <;> linarith⟩⟩

private lemma monotone_sub_two_mul_inv_pow {p : ℕ → ℕ} (hp : IsRapidCauchyRat p) :
    Monotone fun m : ℕ ↦ Denumerable.ofNat ℚ (p m) - 2 * (2⁻¹ : ℚ) ^ m := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hsub : (Denumerable.ofNat ℚ (p m) : ℝ) - (Denumerable.ofNat ℚ (p (m + 1)) : ℝ) ≤
      (((2⁻¹ : ℚ) ^ m : ℚ) : ℝ) := by
    refine ((le_abs_self _).trans ((isRapidCauchyRat_iff.mp hp) (Nat.le_succ m))).trans_eq ?_
    push_cast; rw [zpow_neg, zpow_natCast, inv_pow]
  have hrat : Denumerable.ofNat ℚ (p m) - Denumerable.ofNat ℚ (p (m + 1)) ≤ (2⁻¹ : ℚ) ^ m := by
    exact_mod_cast hsub
  have hstep : 2 * (2⁻¹ : ℚ) ^ (m + 1) = (2⁻¹ : ℚ) ^ m := by rw [pow_succ]; ring
  linarith

/-- Every `cauchyRepReal`-computable real number is left-computable. -/
theorem isLeftComputableReal_of_isComputablePoint {x : ℝ}
    (hx : cauchyRepReal.IsComputablePoint x) : IsLeftComputableReal x := by
  obtain ⟨p, hpcomp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
  obtain ⟨hcau, htend⟩ := mem_cauchyRepReal_iff.mp hxp
  exact ⟨fun m ↦ Denumerable.ofNat ℚ (p m) - 2 * (2⁻¹ : ℚ) ^ m,
    computable_rat_sub.comp ((Computable.ofNat ℚ).comp hpcomp)
      (computable_rat_mul.comp (Computable.const 2)
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.id)),
    monotone_sub_two_mul_inv_pow hcau,
    by simpa using htend.sub (tendsto_two_inv_pow.const_mul 2)⟩

/-- Every `cauchyRepReal`-computable real number is right-computable. -/
theorem isRightComputableReal_of_isComputablePoint {x : ℝ}
    (hx : cauchyRepReal.IsComputablePoint x) : IsRightComputableReal x :=
  isLeftComputableReal_neg_iff.mp <| isLeftComputableReal_of_isComputablePoint <|
    mem_computableRealSubring_iff.mp (computableRealSubring.neg_mem
      (mem_computableRealSubring_iff.mpr hx))

/-- **Post's theorem for real numbers**: a real number $x \in \mathbb{R}$ is `cauchyRepReal`-
computable if and only if $x$ is both left-computable and right-computable. -/
theorem isComputablePoint_cauchyRepReal_iff_left_and_right {x : ℝ} :
    cauchyRepReal.IsComputablePoint x ↔ IsLeftComputableReal x ∧ IsRightComputableReal x := by
  refine ⟨fun hx ↦ ⟨isLeftComputableReal_of_isComputablePoint hx,
      isRightComputableReal_of_isComputablePoint hx⟩,
    fun ⟨⟨a, ha, hmono, ha_tend⟩, ⟨b, hb, hanti, hb_tend⟩⟩ ↦ ?_⟩
  have hpred : ComputablePred fun kn : ℕ × ℕ ↦ b kn.2 - a kn.2 ≤ (2⁻¹ : ℚ) ^ (kn.1 + 1) :=
    ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_sub.comp (hb.comp Computable.snd) (ha.comp Computable.snd)).pair
        (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ))
          (Computable.succ.comp Computable.fst)),
        fun _ ↦ Iff.rfl⟩ computablePred_rat_le
  have hex : ∀ k : ℕ, ∃ n : ℕ, b n - a n ≤ (2⁻¹ : ℚ) ^ (k + 1) := fun k ↦ by
    obtain ⟨n, hn⟩ := ((by simpa using hb_tend.sub ha_tend : Filter.Tendsto
      (fun n ↦ (b n : ℝ) - (a n : ℝ)) Filter.atTop (𝓝 0)).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1)))).exists
    exact ⟨n, Rat.cast_le (K := ℝ).mp (by push_cast; exact hn.le)⟩
  let idx : ℕ → ℕ := fun k ↦ Nat.find (hex k)
  refine Representation.isComputablePoint_iff.mpr ⟨fun k ↦ encodeRat (a (idx k)),
    Computable.encode.comp (ha.comp (Computable.find hpred hex)),
    mem_cauchyRepReal_of_abs_sub_le fun k ↦ ?_⟩
  have hspec : (b (idx k) : ℝ) - (a (idx k) : ℝ) ≤ ((2⁻¹ : ℝ)) ^ (k + 1) := by
    have h := Rat.cast_le (K := ℝ).mpr (Nat.find_spec (hex k)); push_cast at h; exact h
  have hale := le_of_monotone_tendsto hmono ha_tend (idx k)
  have hble := ge_of_antitone_tendsto hanti hb_tend (idx k)
  have hpow : ((2⁻¹ : ℝ)) ^ (k + 1) = (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
    rw [zpow_neg, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, zpow_natCast, inv_pow]
  rw [ofNat_encodeRat, abs_of_nonneg (sub_nonneg.mpr hale), ← hpow]; linarith

/-- Every rational number $q \in \mathbb{Q}$ is left-computable. -/
theorem isLeftComputableReal_ratCast (q : ℚ) : IsLeftComputableReal (q : ℝ) :=
  ⟨fun _ ↦ q, Computable.const q, monotone_const, tendsto_const_nhds⟩

/-- Every rational number $q \in \mathbb{Q}$ is right-computable. -/
theorem isRightComputableReal_ratCast (q : ℚ) : IsRightComputableReal (q : ℝ) :=
  ⟨fun _ ↦ q, Computable.const q, antitone_const, tendsto_const_nhds⟩

/-- Left-computable real numbers are closed under addition. -/
theorem IsLeftComputableReal.add {x y : ℝ}
    (hx : IsLeftComputableReal x) (hy : IsLeftComputableReal y) :
    IsLeftComputableReal (x + y) :=
  let ⟨a, ha, hma, hta⟩ := hx; let ⟨b, hb, hmb, htb⟩ := hy
  ⟨fun n ↦ a n + b n, computable_rat_add.comp ha hb, hma.add hmb,
    by simpa only [Rat.cast_add] using hta.add htb⟩

/-- Right-computable real numbers are closed under addition. -/
theorem IsRightComputableReal.add {x y : ℝ}
    (hx : IsRightComputableReal x) (hy : IsRightComputableReal y) :
    IsRightComputableReal (x + y) := by
  rw [← isLeftComputableReal_neg_iff, neg_add]
  exact (isLeftComputableReal_neg_iff.mpr hx).add (isLeftComputableReal_neg_iff.mpr hy)

/-- Left-computable real numbers are closed under binary `max`. -/
theorem IsLeftComputableReal.max {x y : ℝ}
    (hx : IsLeftComputableReal x) (hy : IsLeftComputableReal y) :
    IsLeftComputableReal (Max.max x y) :=
  let ⟨a, ha, hma, hta⟩ := hx; let ⟨b, hb, hmb, htb⟩ := hy
  ⟨fun n ↦ Max.max (a n) (b n), computable_rat_max.comp ha hb, hma.max hmb,
    by simpa only [Rat.cast_max] using hta.max htb⟩

/-- Left-computable real numbers are closed under binary `min`. -/
theorem IsLeftComputableReal.min {x y : ℝ}
    (hx : IsLeftComputableReal x) (hy : IsLeftComputableReal y) :
    IsLeftComputableReal (Min.min x y) :=
  let ⟨a, ha, hma, hta⟩ := hx; let ⟨b, hb, hmb, htb⟩ := hy
  ⟨fun n ↦ Min.min (a n) (b n), computable_rat_min.comp ha hb, hma.min hmb,
    by simpa only [Rat.cast_min] using hta.min htb⟩

/-- Left-computable nonnegative real numbers are closed under multiplication. -/
theorem IsLeftComputableReal.mul_of_nonneg {x y : ℝ}
    (hx : IsLeftComputableReal x) (hy : IsLeftComputableReal y) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    IsLeftComputableReal (x * y) := by
  obtain ⟨a, ha, hma, hta⟩ := hx; obtain ⟨b, hb, hmb, htb⟩ := hy
  exact ⟨fun n ↦ Max.max 0 (a n) * Max.max 0 (b n),
    computable_rat_mul.comp (computable_rat_max.comp (Computable.const 0) ha)
      (computable_rat_max.comp (Computable.const 0) hb),
    fun m n hmn ↦ mul_le_mul ((monotone_const.max hma) hmn) ((monotone_const.max hmb) hmn)
      (le_max_left 0 _) (le_max_left 0 _),
    by simpa only [Rat.cast_mul, Rat.cast_max, Rat.cast_zero, max_eq_right hx0,
        max_eq_right hy0] using
      ((tendsto_const_nhds (x := (0 : ℝ))).max hta).mul
        ((tendsto_const_nhds (x := (0 : ℝ))).max htb)⟩

end LeftAndRightComputable

/-! ### Turing's halting ternary real and Specker–Turing separation -/

section HaltingTernaryReal

private lemma computable_finset_range_sum {α : Type*} [Primcodable α] {f : α → ℕ}
    {g : α → ℕ → ℚ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun a ↦ ∑ j ∈ Finset.range (f a), g a j := by
  refine (Computable.nat_rec hf (Computable.const 0)
    (computable_rat_add.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun a ↦ by
    induction f a with | zero => simp | succ k ih => simp [Finset.sum_range_succ, ← ih]

private lemma hasSum_three_inv_pow_succ :
    HasSum (fun n : ℕ ↦ ((3 : ℝ)⁻¹) ^ (n + 1)) ((1 : ℝ) / 2) := by
  have hgeo := (hasSum_geometric_of_lt_one (r := (3 : ℝ)⁻¹)
    (by positivity) (by norm_num)).mul_left (3 : ℝ)⁻¹
  have heq : (fun n : ℕ ↦ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ n) = fun n ↦ ((3 : ℝ)⁻¹) ^ (n + 1) :=
    funext fun _ ↦ (pow_succ' _ _).symm
  rwa [heq, show (3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹)⁻¹ = (1 : ℝ) / 2 by norm_num] at hgeo

private lemma hasSum_three_inv_pow_add_two :
    HasSum (fun j : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ (j + 2)) ((1 : ℝ) / 6) := by
  have hgeo := (hasSum_geometric_of_lt_one (r := (1 / 3 : ℝ))
    (by positivity) (by norm_num)).mul_left ((1 : ℝ) / 9)
  have heq : (fun j : ℕ ↦ ((1 : ℝ) / 9) * (1 / 3 : ℝ) ^ j) =
      fun j : ℕ ↦ (1 : ℝ) / (3 : ℝ) ^ (j + 2) := funext fun _ ↦ by rw [div_pow, one_pow]; ring
  rwa [heq, show ((1 : ℝ) / 9) * (1 - (1 / 3 : ℝ))⁻¹ = (1 : ℝ) / 6 by norm_num] at hgeo

/-- Turing's ternary series $\sum_{n=0}^\infty \mathbf{1}_{P(n)} 3^{-(n+1)}$ encoding an arbitrary
predicate $P : \mathbb{N} \to \mathrm{Prop}$ into $[0, 1 / 2]$ with positive digit gap. -/
noncomputable def haltingTernaryReal (P : ℕ → Prop) : ℝ :=
  ∑' n : ℕ, @ite ℝ (P n) (Classical.propDecidable (P n)) 1 0 * ((3 : ℝ)⁻¹) ^ (n + 1)

/-- Definitional equality for `haltingTernaryReal`. -/
theorem haltingTernaryReal_def (P : ℕ → Prop) :
    haltingTernaryReal P =
      ∑' n : ℕ, @ite ℝ (P n) (Classical.propDecidable (P n)) 1 0 * ((3 : ℝ)⁻¹) ^ (n + 1) := by rfl

/-- Equivalent `Set.indicator` form of `haltingTernaryReal`. -/
theorem haltingTernaryReal_eq_tsum_indicator (P : ℕ → Prop) :
    haltingTernaryReal P =
      ∑' n : ℕ, ({n : ℕ | P n}.indicator (fun _ ↦ (1 : ℝ)) n) * ((3 : ℝ)⁻¹) ^ (n + 1) := by
  classical
  exact haltingTernaryReal_def P ▸ tsum_congr fun n ↦ by by_cases h : P n <;> simp [h]

/-- Evaluating `haltingTernaryReal` on the identically false predicate yields `0`. -/
@[simp, grind =]
theorem haltingTernaryReal_false : haltingTernaryReal (fun _ ↦ False) = 0 := by
  simp [haltingTernaryReal_def]

/-- Evaluating `haltingTernaryReal` on the identically true predicate yields `1 / 2`. -/
@[simp, grind =]
theorem haltingTernaryReal_true : haltingTernaryReal (fun _ ↦ True) = 1 / 2 := by
  rw [haltingTernaryReal_def]; simpa using hasSum_three_inv_pow_succ.tsum_eq

/-- Explicit summability guard for the ternary series defining `haltingTernaryReal P`. -/
theorem summable_haltingTernaryReal (P : ℕ → Prop) :
    Summable fun n : ℕ ↦
      @ite ℝ (P n) (Classical.propDecidable (P n)) 1 0 * ((3 : ℝ)⁻¹) ^ (n + 1) := by
  classical
  exact Summable.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
    (fun _ ↦ by split_ifs <;> simp) hasSum_three_inv_pow_succ.summable

/-- For every predicate `P`, `haltingTernaryReal P` is nonnegative. -/
theorem haltingTernaryReal_nonneg (P : ℕ → Prop) : 0 ≤ haltingTernaryReal P := by
  classical
  exact (summable_haltingTernaryReal P).hasSum.nonneg fun _ ↦ by split_ifs <;> positivity

/-- For every predicate `P`, `haltingTernaryReal P` is at most `1 / 2`. -/
theorem haltingTernaryReal_le_half (P : ℕ → Prop) : haltingTernaryReal P ≤ 1 / 2 := by
  classical
  exact ((summable_haltingTernaryReal P).tsum_le_tsum (fun _ ↦ by split_ifs <;> simp)
    hasSum_three_inv_pow_succ.summable).trans_eq hasSum_three_inv_pow_succ.tsum_eq

/-- Combined interval bounds $0 \le \mathrm{haltingTernaryReal}(P) \le 1 / 2$. -/
theorem haltingTernaryReal_bounds (P : ℕ → Prop) :
    0 ≤ haltingTernaryReal P ∧ haltingTernaryReal P ≤ 1 / 2 :=
  ⟨haltingTernaryReal_nonneg P, haltingTernaryReal_le_half P⟩

/-- Complementary predicates sum to $1 / 2$ under `haltingTernaryReal`. -/
theorem haltingTernaryReal_add_not (P : ℕ → Prop) :
    haltingTernaryReal P + haltingTernaryReal (fun n ↦ ¬ P n) = 1 / 2 := by
  classical
  rw [haltingTernaryReal_def, haltingTernaryReal_def,
    ← (summable_haltingTernaryReal P).tsum_add (summable_haltingTernaryReal (fun n ↦ ¬ P n)),
    tsum_congr (g := fun n : ℕ ↦ ((3 : ℝ)⁻¹) ^ (n + 1)) fun n ↦ by by_cases h : P n <;> simp [h],
    hasSum_three_inv_pow_succ.tsum_eq]

/-- For every computably enumerable predicate `P : ℕ → Prop`, `haltingTernaryReal P` is a
left-computable real number, approximated from below by finite stagewise bounded-halting sums
$a_s = \sum_{j < s,\; M_c(j) \downarrow_{\le s}} 3^{-(j+1)}$. -/
theorem isLeftComputableReal_haltingTernaryReal {P : ℕ → Prop} (hP : REPred P) :
    IsLeftComputableReal (haltingTernaryReal P) := by
  classical
  obtain ⟨c, hc⟩ :=
    Nat.Partrec.Code.rePred_iff_exists_domSet.mp (show REPred (· ∈ {j | P j}) from hP)
  have hdom : ∀ j : ℕ, (c.eval j).Dom ↔ P j := fun j ↦ by
    simpa [Nat.Partrec.Code.mem_domSet] using Set.ext_iff.mp hc j
  let term : ℕ → ℕ → ℚ := fun s j ↦
    bif (Nat.Partrec.Code.evaln s c j).isSome then (3⁻¹ : ℚ) ^ (j + 1) else 0
  have hterm_comp : Computable₂ term := (Computable.cond (Primrec.option_isSome.comp
      (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.fst.pair (Primrec.const c)).pair Primrec.snd))).to_comp
    (computable_rat_pow.comp (Computable.const (3⁻¹ : ℚ)) (Computable.succ.comp Computable.snd))
    (Computable.const 0)).to₂
  let a : ℕ → ℚ := fun s ↦ ∑ j ∈ Finset.range s, term s j
  have hterm_nonneg : ∀ s j : ℕ, 0 ≤ term s j := fun s j ↦ by
    dsimp only [term]; cases (Nat.Partrec.Code.evaln s c j).isSome
    · simp
    · simp only [Bool.cond_true]; positivity
  have hterm_mono : ∀ {s₁ s₂ j : ℕ}, s₁ ≤ s₂ → term s₁ j ≤ term s₂ j := fun {s₁ s₂ j} hs ↦ by
    cases h1 : (Nat.Partrec.Code.evaln s₁ c j).isSome
    · simpa [term, h1] using hterm_nonneg s₂ j
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h1
      simp [term, h1, Option.isSome_iff_exists.mpr ⟨y, Nat.Partrec.Code.evaln_mono hs hy⟩]
  refine ⟨a, computable_finset_range_sum Computable.id hterm_comp,
    monotone_nat_of_le_succ fun s ↦ by
      dsimp only [a]; rw [Finset.sum_range_succ]
      exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ ↦ hterm_mono (Nat.le_succ s))
        (hterm_nonneg (s + 1) s), ?_⟩
  let t : ℕ → ℝ := fun j ↦
    @ite ℝ (P j) (Classical.propDecidable (P j)) 1 0 * ((3 : ℝ)⁻¹) ^ (j + 1)
  have ht_sum : Summable t := summable_haltingTernaryReal P
  have hterm_le : ∀ s j : ℕ, (term s j : ℝ) ≤ t j := fun s j ↦ by
    dsimp only [term, t]; cases h : (Nat.Partrec.Code.evaln s c j).isSome
    · simp only [Bool.cond_false, Rat.cast_zero]; split_ifs <;> positivity
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
      simp [(hdom j).mp (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_complete.mpr ⟨s, hy⟩⟩)]
  have ha_le : ∀ s : ℕ, (a s : ℝ) ≤ haltingTernaryReal P := fun s ↦ by
    dsimp only [a]; rw [Rat.cast_sum, haltingTernaryReal_def]
    exact (Finset.sum_le_sum fun j _ ↦ hterm_le s j).trans
      (ht_sum.sum_le_tsum (Finset.range s) fun _ _ ↦ by dsimp only [t]; split_ifs <;> positivity)
  choose fuel hfuel_spec using fun j : ℕ ↦
    (by
      by_cases hPj : P j
      · obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hdom j).mpr hPj)
        obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
        exact ⟨s, fun _ ↦ Option.isSome_iff_exists.mpr ⟨y, hs⟩⟩
      · exact ⟨0, fun h ↦ absurd h hPj⟩ :
      ∃ s, P j → (Nat.Partrec.Code.evaln s c j).isSome = true)
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  have hpart := ht_sum.hasSum.tendsto_sum_nat; rw [← haltingTernaryReal_def P] at hpart
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hpart ε hε
  let S : ℕ := Max.max N ((Finset.range N).sup fuel)
  refine ⟨S, fun s hs ↦ ?_⟩
  have hsum_eq : ∑ j ∈ Finset.range N, (term S j : ℝ) = ∑ j ∈ Finset.range N, t j :=
    Finset.sum_congr rfl fun j hj ↦ by
      by_cases hPj : P j
      · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hfuel_spec j hPj)
        have hS : (Nat.Partrec.Code.evaln S c j).isSome = true := Option.isSome_iff_exists.mpr
          ⟨y, Nat.Partrec.Code.evaln_mono ((Finset.le_sup hj).trans (le_max_right _ _)) hy⟩
        simp [term, t, hS, hPj]
      · cases h : (Nat.Partrec.Code.evaln S c j).isSome
        · simp [term, t, h, hPj]
        · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
          exact absurd ((hdom j).mp (Part.dom_iff_mem.mpr
            ⟨y, Nat.Partrec.Code.evaln_complete.mpr ⟨S, hy⟩⟩)) hPj
  have hAS : ∑ j ∈ Finset.range N, t j ≤ (a S : ℝ) := by
    dsimp only [a]; rw [← hsum_eq, Rat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
      fun j _ _ ↦ Rat.cast_nonneg.mpr (hterm_nonneg S j)
  have hAs : (a S : ℝ) ≤ (a s : ℝ) := by
    exact_mod_cast monotone_nat_of_le_succ (fun u ↦ by
      dsimp only [a]; rw [Finset.sum_range_succ]
      exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun j _ ↦ hterm_mono (Nat.le_succ u))
        (hterm_nonneg (u + 1) u)) hs
  have hdist := hN N le_rfl; rw [Real.dist_eq, abs_lt] at hdist ⊢
  exact ⟨by linarith [ha_le s], by linarith [ha_le s]⟩

private lemma three_pow_mul_haltingTernaryReal_decomp (P : ℕ → Prop) (n : ℕ) :
    let c : ℕ → ℝ := fun k ↦ @ite ℝ (P k) (Classical.propDecidable (P k)) 1 0
    ∃ M : ℤ, ∃ R : ℝ, 0 ≤ R ∧ R ≤ 1 / 6 ∧
      (3 : ℝ) ^ n * haltingTernaryReal P = (M : ℝ) + c n / 3 + R := by
  classical
  intro c
  have hc0 : ∀ k : ℕ, 0 ≤ c k := fun k ↦ by dsimp only [c]; split_ifs <;> norm_num
  have hc1 : ∀ k : ℕ, c k ≤ 1 := fun k ↦ by dsimp only [c]; split_ifs <;> norm_num
  let M : ℤ := ∑ k ∈ Finset.range n,
    @ite ℤ (P k) (Classical.propDecidable (P k)) 1 0 * (3 : ℤ) ^ (n - 1 - k)
  let R : ℝ := ∑' j : ℕ, c (j + (n + 1)) / (3 : ℝ) ^ (j + 2)
  have hR_sum : Summable fun j : ℕ ↦ c (j + (n + 1)) / (3 : ℝ) ^ (j + 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ div_nonneg (hc0 _) (by positivity))
      (fun _ ↦ div_le_div_of_nonneg_right (hc1 _) (by positivity))
      hasSum_three_inv_pow_add_two.summable
  refine ⟨M, R, hR_sum.hasSum.nonneg fun _ ↦ div_nonneg (hc0 _) (by positivity),
    (hR_sum.tsum_le_tsum (fun _ ↦ div_le_div_of_nonneg_right (hc1 _) (by positivity))
      hasSum_three_inv_pow_add_two.summable).trans_eq hasSum_three_inv_pow_add_two.tsum_eq, ?_⟩
  have hterm_eq : (fun k : ℕ ↦
        @ite ℝ (P k) (Classical.propDecidable (P k)) 1 0 * ((3 : ℝ)⁻¹) ^ (k + 1)) =
      fun k ↦ c k / (3 : ℝ) ^ (k + 1) :=
    funext fun k ↦ by dsimp only [c]; rw [inv_pow, div_eq_mul_inv]
  have hc_sum : Summable fun k : ℕ ↦ c k / (3 : ℝ) ^ (k + 1) :=
    hterm_eq ▸ summable_haltingTernaryReal P
  have hM_eq : (3 : ℝ) ^ n * (∑ k ∈ Finset.range n, c k / (3 : ℝ) ^ (k + 1)) = (M : ℝ) := by
    rw [Finset.mul_sum]; push_cast [M]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 1 - k) * (3 : ℝ) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    have hne : (3 : ℝ) ^ (k + 1) ≠ 0 := by positivity
    dsimp only [c]; rw [hpow]; split_ifs <;> field_simp
  have htail_eq :
      (3 : ℝ) ^ n * (∑' j : ℕ, c (j + (n + 1)) / (3 : ℝ) ^ (j + (n + 1) + 1)) = R := by
    rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    have hpow : (3 : ℝ) ^ (j + (n + 1) + 1) = (3 : ℝ) ^ n * (3 : ℝ) ^ (j + 2) := by
      rw [← pow_add]; congr 1; omega
    have hne : (3 : ℝ) ^ n ≠ 0 := by positivity
    rw [hpow]; field_simp
  rw [haltingTernaryReal_def, hterm_eq, ← hc_sum.sum_add_tsum_nat_add (n + 1),
    Finset.sum_range_succ, mul_add, mul_add, hM_eq, htail_eq,
    pow_succ', div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity)]

/-- Unconditional ternary digit recovery: for EVERY predicate `P : ℕ → Prop`, `haltingTernaryReal P`
is a `cauchyRepReal`-computable real number if and only if `P` is a computable predicate
(`ComputablePred P`). -/
theorem isComputablePoint_haltingTernaryReal_iff {P : ℕ → Prop} :
    cauchyRepReal.IsComputablePoint (haltingTernaryReal P) ↔ ComputablePred P := by
  classical
  refine ⟨fun hx ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨p, hpcomp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
    let sSeq : ℕ → ℚ := fun n ↦ (3 : ℚ) ^ n * Denumerable.ofNat ℚ (p (2 * n + 5)) + 1 / 4
    have hsComp : Computable sSeq := computable_rat_add.comp (computable_rat_mul.comp
      (computable_rat_pow.comp (Computable.const 3) Computable.id)
      ((Computable.ofNat ℚ).comp (hpcomp.comp (Primrec.nat_add.to_comp.comp
        (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.id) (Computable.const 5)))))
      (Computable.const (1 / 4 : ℚ))
    refine (ComputablePred.computable_of_manyOneReducible
      ⟨_, (computable_rat_add.comp (computable_rat_ofInt.comp (computable_rat_floor.comp hsComp))
        (Computable.const (1 / 2 : ℚ))).pair hsComp, fun _ ↦ Iff.rfl⟩ computablePred_rat_le).of_eq
      fun n ↦ ?_
    obtain ⟨M, R, hR0, hR1, h3nx⟩ := three_pow_mul_haltingTernaryReal_decomp P n
    have h3nq_err : |(3 : ℝ) ^ n * haltingTernaryReal P -
        (3 : ℝ) ^ n * (Denumerable.ofNat ℚ (p (2 * n + 5)) : ℝ)| ≤ 1 / 32 := by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity)]
      have h3le4 : (3 : ℝ) ^ n ≤ (2 : ℝ) ^ ((2 * n : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_mul]; norm_num; exact pow_le_pow_left₀ (by positivity) (by norm_num) n
      have hzpow : (2 : ℝ) ^ ((2 * n : ℕ) : ℤ) * (2 : ℝ) ^ (-((2 * n + 5 : ℕ) : ℤ)) = 1 / 32 := by
        rw [← zpow_add₀ (by norm_num),
          show ((2 * n : ℕ) : ℤ) + -((2 * n + 5 : ℕ) : ℤ) = -5 by omega]; norm_num
      exact (mul_le_mul h3le4 (abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (2 * n + 5))
        (abs_nonneg _) (zpow_nonneg (a := (2 : ℝ)) (by positivity) _)).trans_eq hzpow
    have hs_cast : (sSeq n : ℝ) =
        (3 : ℝ) ^ n * (Denumerable.ofNat ℚ (p (2 * n + 5)) : ℝ) + 1 / 4 := by
      dsimp only [sSeq]; push_cast; rfl
    have herr := abs_le.mp h3nq_err
    have hc_bnds : 0 ≤ (@ite ℝ (P n) (Classical.propDecidable (P n)) 1 0) / 3 ∧
        (@ite ℝ (P n) (Classical.propDecidable (P n)) 1 0) / 3 ≤ 1 / 3 := by
      split_ifs <;> constructor <;> norm_num
    rw [Int.floor_eq_iff.mpr ⟨by exact_mod_cast (by linarith : (M : ℝ) ≤ (sSeq n : ℝ)),
      by exact_mod_cast (by linarith : (sSeq n : ℝ) < (M : ℝ) + 1)⟩]
    by_cases hnP : P n
    · simp only [hnP, ↓reduceIte] at h3nx
      exact ⟨fun _ ↦ hnP, fun _ ↦ by
        exact_mod_cast (show (((M : ℚ) + 1 / 2 : ℚ) : ℝ) ≤ (sSeq n : ℝ) by push_cast; linarith)⟩
    · simp only [hnP, ↓reduceIte] at h3nx
      have hnot : ¬ ((M : ℚ) + 1 / 2 ≤ sSeq n) := not_le.mpr <| by
        exact_mod_cast (show (sSeq n : ℝ) < (((M : ℚ) + 1 / 2 : ℚ) : ℝ) by push_cast; linarith)
      exact ⟨fun h ↦ (hnot h).elim, fun h ↦ (hnP h).elim⟩
  · rw [isComputablePoint_cauchyRepReal_iff_left_and_right]
    refine ⟨isLeftComputableReal_haltingTernaryReal hP.to_re, isLeftComputableReal_neg_iff.mp ?_⟩
    have heq : haltingTernaryReal (fun n ↦ ¬ P n) + ((-1 / 2 : ℚ) : ℝ) = -haltingTernaryReal P := by
      push_cast; linarith [haltingTernaryReal_add_not P]
    exact heq ▸ (isLeftComputableReal_haltingTernaryReal hP.not.to_re).add
      (isLeftComputableReal_ratCast (-1 / 2 : ℚ))

private noncomputable def turingHaltingReal : ℝ :=
  haltingTernaryReal (· ∈ Nat.Partrec.diagonalHaltingSet)

private lemma isLeftComputableReal_turingHaltingReal : IsLeftComputableReal turingHaltingReal :=
  isLeftComputableReal_haltingTernaryReal Nat.Partrec.isOneOneComplete_diagonalHaltingSet.rePred

private lemma not_isRightComputableReal_turingHaltingReal :
    ¬ IsRightComputableReal turingHaltingReal := fun hR ↦
  isComputablePoint_haltingTernaryReal_iff.not.mpr
    Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    (isComputablePoint_cauchyRepReal_iff_left_and_right.mpr
      ⟨isLeftComputableReal_turingHaltingReal, hR⟩)

/-- **Specker–Turing separation**: there exists a left-computable real number
$\alpha \in \mathbb{R}$ that is not `cauchyRepReal`-computable. -/
theorem exists_isLeftComputableReal_and_not_isComputablePoint :
    ∃ α : ℝ, IsLeftComputableReal α ∧ ¬ cauchyRepReal.IsComputablePoint α :=
  ⟨turingHaltingReal, isLeftComputableReal_turingHaltingReal, fun h ↦
    not_isRightComputableReal_turingHaltingReal
      (isComputablePoint_cauchyRepReal_iff_left_and_right.mp h).2⟩

/-- There exists a left-computable real number that is not right-computable (and hence not
`cauchyRepReal`-computable). -/
theorem exists_isLeftComputableReal_and_not_isRightComputableReal :
    ∃ α : ℝ, IsLeftComputableReal α ∧ ¬ IsRightComputableReal α :=
  ⟨turingHaltingReal, isLeftComputableReal_turingHaltingReal,
    not_isRightComputableReal_turingHaltingReal⟩

/-- There exists a right-computable real number that is not `cauchyRepReal`-computable (and hence
not left-computable). -/
theorem exists_isRightComputableReal_and_not_isComputablePoint :
    ∃ β : ℝ, IsRightComputableReal β ∧ ¬ cauchyRepReal.IsComputablePoint β :=
  ⟨-turingHaltingReal, isRightComputableReal_neg_iff.mpr isLeftComputableReal_turingHaltingReal,
    fun h ↦ not_isRightComputableReal_turingHaltingReal
      (isLeftComputableReal_neg_iff.mp
        (isComputablePoint_cauchyRepReal_iff_left_and_right.mp h).1)⟩

/-- Positive non-vacuity witness for `IsLeftComputableReal`. -/
theorem exists_isLeftComputableReal : ∃ x : ℝ, IsLeftComputableReal x :=
  ⟨turingHaltingReal, isLeftComputableReal_turingHaltingReal⟩

/-- Negative non-tautology witness for `IsLeftComputableReal`. -/
theorem exists_not_isLeftComputableReal : ∃ x : ℝ, ¬ IsLeftComputableReal x :=
  ⟨-turingHaltingReal,
    fun h ↦ not_isRightComputableReal_turingHaltingReal (isLeftComputableReal_neg_iff.mp h)⟩

/-- Positive non-vacuity witness for `IsRightComputableReal`. -/
theorem exists_isRightComputableReal : ∃ x : ℝ, IsRightComputableReal x :=
  ⟨-turingHaltingReal, isRightComputableReal_neg_iff.mpr isLeftComputableReal_turingHaltingReal⟩

/-- Negative non-tautology witness for `IsRightComputableReal`. -/
theorem exists_not_isRightComputableReal : ∃ x : ℝ, ¬ IsRightComputableReal x :=
  ⟨turingHaltingReal, not_isRightComputableReal_turingHaltingReal⟩

end HaltingTernaryReal

/-! ### Ascending representation and uniformly left-computable real functions -/

section AscendingAndLeftComputableOn

private lemma computable_list_range_map {β γ : Type*} [Primcodable β] [Primcodable γ]
    {f : β → ℕ} {g : β → ℕ → γ} (hf : Computable f) (hg : Computable₂ g) :
    Computable fun b ↦ (List.range (f b)).map (g b) := by
  refine (Computable.nat_rec hf (Computable.const ([] : List γ))
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd))).to₂).of_eq fun b ↦ ?_
  induction f b with
  | zero => simp
  | succ k ih => simp [List.range_succ, ih]

private lemma rat_encode_eq (q : ℚ) :
    Encodable.encode q = Nat.pair (encodeInt q.num) q.den := rfl

private lemma computable_rat_encode : Computable (Encodable.encode : ℚ → ℕ) :=
  (Primrec₂.natPair.to_comp.comp
    (Computable.encode.comp computable_rat_num) computable_rat_den).of_eq fun _ ↦ rfl

private def decodeRatEnc (k : ℕ) : ℚ :=
  Rat.divInt (Denumerable.ofNat ℤ k.unpair.1) (Int.ofNat k.unpair.2)

private lemma computable_decodeRatEnc : Computable decodeRatEnc :=
  computable_divInt.comp ((Primrec.ofNat ℤ).to_comp.comp (Computable.fst.comp Computable.unpair))
    (primrec_int_ofNat.to_comp.comp (Computable.snd.comp Computable.unpair))

private lemma decodeRatEnc_encode (q : ℚ) : decodeRatEnc (Encodable.encode q) = q := by
  rw [decodeRatEnc, rat_encode_eq, Nat.unpair_pair, ofNat_encodeInt, Int.ofNat_eq_natCast,
    Rat.num_divInt_den]

private def IsAscendingRatStream (p : ℕ → ℕ) : Prop :=
  Monotone (fun n ↦ Denumerable.ofNat ℚ (p n)) ∧
    ∃ x : ℝ, Filter.Tendsto (fun n ↦ (Denumerable.ofNat ℚ (p n) : ℝ)) Filter.atTop (𝓝 x)

/-- The ascending rational representation of $\mathbb{R}$, whose names are streams
$p : \mathbb{N} \to \mathbb{N}$ such that $n \mapsto \nu_{\mathbb{Q}}(p(n))$ is nondecreasing and
converges in $\mathbb{R}$. -/
noncomputable def ascendingRealRep : Representation ℝ where
  toPFun p := ⟨IsAscendingRatStream p, fun hp ↦ Classical.choose hp.2⟩
  surjective x := by
    classical
    choose r hr using fun n : ℕ ↦ exists_rat_btwn
      (show x - ((2 : ℝ) ^ n)⁻¹ < x by
        linarith [inv_pos.mpr (pow_pos (by positivity : (0 : ℝ) < 2) n)])
    let p : ℕ → ℕ := fun n ↦ encodeRat (ratRunningMax r n)
    have htend : Filter.Tendsto (fun n ↦ (Denumerable.ofNat ℚ (p n) : ℝ)) Filter.atTop (𝓝 x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.sub tendsto_two_inv_pow) tendsto_const_nhds
        (fun n ↦ by
          rw [show Denumerable.ofNat ℚ (p n) = ratRunningMax r n from ofNat_encodeRat _]
          exact (hr n).1.le.trans (Rat.cast_le.mpr (le_ratRunningMax r n)))
        (fun n ↦ by
          rw [show Denumerable.ofNat ℚ (p n) = ratRunningMax r n from ofNat_encodeRat _]
          exact (ratRunningMax_lt_of_forall_lt (fun k ↦ (hr k).2) n).le)
    have hdom : IsAscendingRatStream p :=
      ⟨by simpa only [p, ofNat_encodeRat] using monotone_ratRunningMax r, x, htend⟩
    exact ⟨p, hdom, tendsto_nhds_unique (Classical.choose_spec hdom.2) htend⟩

/-- Membership characterization for `ascendingRealRep`: $x \in \mathrm{ascendingRealRep}(p)$ iff
$n \mapsto \nu_{\mathbb{Q}}(p(n))$ is monotone and converges to $x$. -/
@[simp, grind =]
theorem mem_ascendingRealRep_iff {p : ℕ → ℕ} {x : ℝ} :
    x ∈ ascendingRealRep p ↔ Monotone (fun n ↦ Denumerable.ofNat ℚ (p n)) ∧
      Filter.Tendsto (fun n ↦ (Denumerable.ofNat ℚ (p n) : ℝ)) Filter.atTop (𝓝 x) := by
  change x ∈ (⟨IsAscendingRatStream p, fun hp ↦ Classical.choose hp.2⟩ : Part ℝ) ↔ _
  rw [Part.mem_mk_iff]
  refine ⟨fun ⟨hp, hx⟩ ↦ ⟨hp.1, hx ▸ Classical.choose_spec hp.2⟩, fun ⟨hm, ht⟩ ↦ ?_⟩
  have hdom : IsAscendingRatStream p := ⟨hm, x, ht⟩
  exact ⟨hdom, tendsto_nhds_unique (Classical.choose_spec hdom.2) ht⟩

/-- Computable points of `ascendingRealRep` are precisely the left-computable real numbers. -/
theorem isComputablePoint_ascendingRealRep_iff {x : ℝ} :
    ascendingRealRep.IsComputablePoint x ↔ IsLeftComputableReal x := by
  rw [Representation.isComputablePoint_iff]
  refine ⟨fun ⟨p, hp, hxp⟩ ↦ ?_, fun ⟨a, ha, hmono, htend⟩ ↦ ?_⟩
  · obtain ⟨hmono, htend⟩ := mem_ascendingRealRep_iff.mp hxp
    exact ⟨fun n ↦ Denumerable.ofNat ℚ (p n), (Computable.ofNat ℚ).comp hp, hmono, htend⟩
  · refine ⟨fun n ↦ encodeRat (a n), Computable.encode.comp ha, mem_ascendingRealRep_iff.mpr ?_⟩
    simpa only [ofNat_encodeRat] using ⟨hmono, htend⟩

/-- The identity map on $\mathbb{R}$ is computable from `cauchyRepReal` to `ascendingRealRep`. -/
theorem isComputableMap_id_cauchyRepReal_ascendingRealRep :
    IsComputableMap cauchyRepReal ascendingRealRep (PFun.id ℝ) := by
  let val : List ℕ → ℕ → ℚ := fun w m ↦ Denumerable.ofNat ℚ ((w[m]?).getD 0) - 2 * (2⁻¹ : ℚ) ^ m
  have hval : Computable₂ val := (computable_rat_sub.comp ((Computable.ofNat ℚ).comp
    (Primrec.option_getD.to_comp.comp (Computable.list_getElem?.comp Computable.fst Computable.snd)
      (Computable.const 0)))
    (computable_rat_mul.comp (Computable.const 2)
      (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) Computable.snd))).to₂
  let Φ : (ℕ → ℕ) → ℕ → ℕ := fun p m ↦ encodeRat (Denumerable.ofNat ℚ (p m) - 2 * (2⁻¹ : ℚ) ^ m)
  refine isComputableMap_iff.mpr ⟨fun p ↦ Part.some (Φ p), IsType2Computable.of_req_out
      (req := fun _ m ↦ m + 1) (out := fun w m ↦ encodeRat (val w m))
      (Computable.succ.comp Computable.snd).to₂ (Computable.encode.comp hval).to₂
      (fun _ _ _ _ _ ↦ rfl) (fun u v m huv hle ↦ by
        simp only [val, List.getElem?_eq_getElem hle,
          List.getElem?_eq_getElem (lt_of_lt_of_le hle huv.length_le),
          Option.getD_some, huv.getElem hle])
      (fun p m ↦ ⟨m + 1, le_rfl, by simp [val, Φ]⟩),
    isRealizer_iff.mpr fun p x y hxp hy ↦ ?_⟩
  rw [PFun.id_apply, Part.mem_some_iff] at hy; subst hy
  obtain ⟨hcau, htend⟩ := mem_cauchyRepReal_iff.mp hxp
  refine ⟨Φ p, Part.mem_some _, mem_ascendingRealRep_iff.mpr ?_⟩
  simp only [Φ, ofNat_encodeRat]
  exact ⟨monotone_sub_two_mul_inv_pow hcau,
    by simpa using htend.sub (tendsto_two_inv_pow.const_mul 2)⟩

/-- A real function $f : \mathbb{R} \to \mathbb{R}$ is uniformly left-computable on $S \subseteq
\mathbb{R}$ if there exists a single-oracle program `c : TauCeti.Oracle.Single.Code` that transforms
every rapid dyadic rational Cauchy oracle $\varphi$ for any $x \in S$ ($|\varphi(n) - x| < 2^{-n}$)
into an `Encodable.encode`-coded nondecreasing dyadic rational sequence converging to $f(x)$. -/
def IsLeftComputableOn (f : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∃ c : TauCeti.Oracle.Single.Code, ∀ x ∈ S, ∀ φ : ℕ → ℚ,
    ((∀ n, ∃ p k : ℤ, φ n = p * 2 ^ k) ∧
      ∀ n, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))) →
    ∃ a : ℕ → ℚ, (∀ n, ∃ p k : ℤ, a n = p * 2 ^ k) ∧
      (∀ n, Encodable.encode (a n) ∈ c.eval (fun k ↦ Encodable.encode (φ k)) n) ∧
      Monotone a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 (f x))

/-- Definitional equality for `IsLeftComputableOn`. -/
theorem isLeftComputableOn_def (f : ℝ → ℝ) (S : Set ℝ) :
    IsLeftComputableOn f S =
      ∃ c : TauCeti.Oracle.Single.Code, ∀ x ∈ S, ∀ φ : ℕ → ℚ,
        ((∀ n, ∃ p k : ℤ, φ n = p * 2 ^ k) ∧
          ∀ n, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))) →
        ∃ a : ℕ → ℚ, (∀ n, ∃ p k : ℤ, a n = p * 2 ^ k) ∧
          (∀ n, Encodable.encode (a n) ∈ c.eval (fun k ↦ Encodable.encode (φ k)) n) ∧
          Monotone a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 (f x)) := by rfl

/-- Unfolding equivalence for `IsLeftComputableOn`. -/
@[simp, grind =]
theorem isLeftComputableOn_iff {f : ℝ → ℝ} {S : Set ℝ} :
    IsLeftComputableOn f S ↔
      ∃ c : TauCeti.Oracle.Single.Code, ∀ x ∈ S, ∀ φ : ℕ → ℚ,
        ((∀ n, ∃ p k : ℤ, φ n = p * 2 ^ k) ∧
          ∀ n, |(φ n : ℝ) - x| < (2 : ℝ) ^ (-(n : ℤ))) →
        ∃ a : ℕ → ℚ, (∀ n, ∃ p k : ℤ, a n = p * 2 ^ k) ∧
          (∀ n, Encodable.encode (a n) ∈ c.eval (fun k ↦ Encodable.encode (φ k)) n) ∧
          Monotone a ∧ Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 (f x)) := Iff.rfl

private lemma mem_eval_comp {O : ℕ →. ℕ} {cf cg : TauCeti.Oracle.Single.Code} {n x y : ℕ}
    (hg : x ∈ cg.eval O n) (hf : y ∈ cf.eval O x) : y ∈ (cf.comp cg).eval O n := by
  rw [TauCeti.Oracle.Single.Code.eval_comp]; exact Part.mem_bind hg hf

private lemma mem_eval_pair' {O : ℕ →. ℕ} {cf cg : TauCeti.Oracle.Single.Code} {n x y : ℕ}
    (hf : x ∈ cf.eval O n) (hg : y ∈ cg.eval O n) : Nat.pair x y ∈ (cf.pair cg).eval O n :=
  TauCeti.Oracle.Single.Code.mem_eval_pair.mpr ⟨x, hf, y, hg, rfl⟩

private def oracleCodeId : TauCeti.Oracle.Single.Code := .pair .left .right

private lemma mem_eval_oracleCodeId (O : ℕ →. ℕ) (x : ℕ) :
    x ∈ oracleCodeId.eval O x := by
  simp [oracleCodeId]

private lemma exists_oracleAnswersCode :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (O : ℕ → ℕ) (M : ℕ),
      Encodable.encode ((List.range M).map O) ∈ c.eval (O : ℕ →. ℕ) M := by
  obtain ⟨cNil, hcNil⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp (Computable.const (Encodable.encode ([] : List ℕ))).partrec)
  have hsnoc : Computable fun p : ℕ ↦
      Encodable.encode ((Denumerable.ofNat (List ℕ) p.unpair.1) ++ [p.unpair.2]) :=
    Computable.encode.comp (Computable.list_concat.comp
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair))
  obtain ⟨cSnoc, hcSnoc⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp hsnoc.partrec)
  let cStep : TauCeti.Oracle.Single.Code :=
    .comp cSnoc (.pair (.comp .right .right) (.comp .oracle (.comp .left .right)))
  let cRec : TauCeti.Oracle.Single.Code := .prec cNil cStep
  refine ⟨.comp cRec (.pair .zero oracleCodeId), fun O M ↦ ?_⟩
  suffices hrec : ∀ m : ℕ, Encodable.encode ((List.range m).map O) ∈
      cRec.eval (O : ℕ →. ℕ) (Nat.pair 0 m) from
    mem_eval_comp (mem_eval_pair' (by simp) (mem_eval_oracleCodeId _ M)) (hrec M)
  intro m; induction m with
  | zero => simp [cRec, hcNil]
  | succ m ih =>
    rw [TauCeti.Oracle.Single.Code.eval_prec_succ]
    refine Part.mem_bind ih (mem_eval_comp (mem_eval_pair'
      (x := Encodable.encode ((List.range m).map O)) (y := O m)
      (mem_eval_comp (x := Nat.pair m (Encodable.encode ((List.range m).map O)))
        (by simp) (by simp))
      (mem_eval_comp (x := m)
        (mem_eval_comp (x := Nat.pair m (Encodable.encode ((List.range m).map O)))
          (by simp) (by simp)) (by simp)))
      (by rw [hcSnoc]; simp [List.range_succ]))

private lemma exists_oracleCode_of_find {test : ℕ → List ℕ → Bool} {out : ℕ → List ℕ → ℕ}
    (htest : Computable₂ test) (hout : Computable₂ out) :
    ∃ c : TauCeti.Oracle.Single.Code, ∀ (O : ℕ → ℕ) (n : ℕ)
      (h : ∃ M : ℕ, test n ((List.range M).map O) = true),
      out n ((List.range (Nat.find h)).map O) ∈ c.eval (O : ℕ →. ℕ) n := by
  obtain ⟨cAns, hcAns⟩ := exists_oracleAnswersCode
  have htestN : Computable fun p : ℕ ↦
      bif test p.unpair.1 (Denumerable.ofNat (List ℕ) p.unpair.2) then (0 : ℕ) else 1 :=
    Computable.cond (htest.comp (Computable.fst.comp Computable.unpair)
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp Computable.unpair)))
      (Computable.const 0) (Computable.const 1)
  have houtN : Computable fun p : ℕ ↦ out p.unpair.1 (Denumerable.ofNat (List ℕ) p.unpair.2) :=
    hout.comp (Computable.fst.comp Computable.unpair)
      ((Primrec.ofNat (List ℕ)).to_comp.comp (Computable.snd.comp Computable.unpair))
  obtain ⟨cTest, hcTest⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp htestN.partrec)
  obtain ⟨cOut, hcOut⟩ := TauCeti.Oracle.Single.Code.exists_forall_eval_eq_of_partrec
    (Partrec.nat_iff.mp houtN.partrec)
  let cBody : TauCeti.Oracle.Single.Code := .comp cTest (.pair .left (.comp cAns .right))
  let cFind : TauCeti.Oracle.Single.Code := .comp (.rfind' cBody) (.pair oracleCodeId .zero)
  refine ⟨.comp cOut (.pair oracleCodeId (.comp cAns cFind)), fun O n h ↦ ?_⟩
  have hbody : ∀ M : ℕ, cBody.eval (O : ℕ →. ℕ) (Nat.pair n M) =
      Part.some (bif test n ((List.range M).map O) then 0 else 1) := fun M ↦
    Part.eq_some_iff.mpr (mem_eval_comp (mem_eval_pair' (x := n) (by simp)
      (mem_eval_comp (x := M) (by simp) (hcAns O M))) (by rw [hcTest]; simp))
  have hfind : Nat.find h ∈ cFind.eval (O : ℕ →. ℕ) n := by
    refine mem_eval_comp (mem_eval_pair' (mem_eval_oracleCodeId _ n) (y := 0) (by simp)) ?_
    rw [TauCeti.Oracle.Single.Code.eval_rfind', Part.mem_map_iff]
    refine ⟨Nat.find h, Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩, Nat.add_zero _⟩
    · rw [Nat.add_zero, hbody (Nat.find h)]; simp [Nat.find_spec h]
    · rw [Nat.add_zero, hbody m]; simp [Bool.eq_false_iff.mpr (Nat.find_min h hm)]
  refine mem_eval_comp
    (mem_eval_pair' (mem_eval_oracleCodeId _ n) (mem_eval_comp hfind (hcAns O (Nat.find h)))) ?_
  rw [hcOut]; simp

private def oracleWordOfStreamWord (w : List ℕ) : List ℕ :=
  (List.range (w.length - 2)).map fun k ↦
    Encodable.encode (dyadicFloor (k + 2) (Denumerable.ofNat ℚ ((w[k + 2]?).getD 0)))

private lemma computable_oracleWordOfStreamWord : Computable oracleWordOfStreamWord :=
  computable_list_range_map
    (Primrec.nat_sub.to_comp.comp Computable.list_length (Computable.const 2))
    (computable_rat_encode.comp (computable_dyadicFloor.comp
      (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2))
      ((Computable.ofNat ℚ).comp (Primrec.option_getD.to_comp.comp
        (Computable.list_getElem?.comp Computable.fst
          (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 2)))
        (Computable.const 0))))).to₂

private lemma isPrefix_oracleWordOfStreamWord {u v : List ℕ} (huv : u <+: v) :
    oracleWordOfStreamWord u <+: oracleWordOfStreamWord v := by
  have := huv.length_le; rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [oracleWordOfStreamWord]; omega) fun k hk₁ _ ↦ ?_
  have hku : k + 2 < u.length := by simp [oracleWordOfStreamWord] at hk₁; omega
  have hkv : k + 2 < v.length := lt_of_lt_of_le hku huv.length_le
  simp [oracleWordOfStreamWord, List.getElem_take, List.getElem?_eq_getElem hku,
    List.getElem?_eq_getElem hkv, huv.getElem hku]

private lemma dyadicFloor_oracle_spec {p : ℕ → ℕ} {x : ℝ} (hxp : x ∈ cauchyRepReal p) :
    let φ : ℕ → ℚ := fun k ↦ dyadicFloor (k + 2) (Denumerable.ofNat ℚ (p (k + 2)))
    (∀ k, ∃ a b : ℤ, φ k = a * 2 ^ b) ∧ ∀ k, |(φ k : ℝ) - x| < (2 : ℝ) ^ (-(k : ℤ)) := by
  refine ⟨fun k ↦ dyadicFloor_isDyadic (k + 2) _, fun k ↦ ?_⟩
  set q := Denumerable.ofNat ℚ (p (k + 2))
  have hfl_gt : (q : ℝ) - (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) < (dyadicFloor (k + 2) q : ℝ) := by
    simpa [Rat.cast_sub, Rat.cast_zpow] using
      Rat.cast_lt (K := ℝ).mpr (sub_two_zpow_lt_dyadicFloor (k + 2) q)
  have hφq : |(dyadicFloor (k + 2) q : ℝ) - (q : ℝ)| < (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) :=
    abs_lt.mpr ⟨by linarith, by
      have : (dyadicFloor (k + 2) q : ℝ) ≤ (q : ℝ) := by exact_mod_cast dyadicFloor_le (k + 2) q
      linarith [zpow_pos (a := (2 : ℝ)) (by positivity) (-((k + 2 : ℕ) : ℤ))]⟩
  have htri : |(dyadicFloor (k + 2) q : ℝ) - x| ≤
      |(dyadicFloor (k + 2) q : ℝ) - (q : ℝ)| + |x - (q : ℝ)| := by
    simpa [sub_sub_sub_cancel_right] using abs_sub ((dyadicFloor (k + 2) q : ℝ) - q) (x - q)
  have hquarter : (2 : ℝ) ^ (-((k + 2 : ℕ) : ℤ)) = (1 / 4) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [show -((k + 2 : ℕ) : ℤ) = (-2 : ℤ) + -(k : ℤ) by omega, zpow_add₀ (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℤ)) := zpow_pos (by positivity) _
  linarith [abs_sub_ofNat_le_of_mem_cauchyRepReal hxp (k + 2)]

/-- **Representation bridge for `IsLeftComputableOn`**: a real function $f : \mathbb{R} \to
\mathbb{R}$ is uniformly left-computable on $S \subseteq \mathbb{R}$ via single-oracle programs over
dyadic Cauchy oracles if and only if its restriction $S \to \mathbb{R}$ is
`(cauchyRepReal.subtype (· ∈ S), ascendingRealRep)`-computable. -/
theorem isLeftComputableOn_iff_isComputableMap {f : ℝ → ℝ} {S : Set ℝ} :
    IsLeftComputableOn f S ↔
      IsComputableMap (cauchyRepReal.subtype (· ∈ S)) ascendingRealRep
        ((fun x : S ↦ f x.val) : S →. ℝ) := by
  refine ⟨fun ⟨c, hc⟩ ↦ isComputableMap_iff.mpr ?_, fun hf ↦ ?_⟩
  · let step : List ℕ → ℕ → Option ℕ := fun w n ↦
      (TauCeti.Oracle.Single.Code.evaln (fun z ↦ (oracleWordOfStreamWord w)[z]?)
        (w.length - 2) c n).map fun d ↦ encodeRat (decodeRatEnc d.output)
    have hstep_comp : Computable₂ step := (Computable.option_map
      (TauCeti.Oracle.Single.Code.primrec_evaln_list.to_comp.comp
        ((computable_oracleWordOfStreamWord.comp Computable.fst).pair
          ((Primrec.nat_sub.to_comp.comp
              (Computable.list_length.comp Computable.fst) (Computable.const 2)).pair
            ((Computable.const c).pair Computable.snd))))
      (Computable.encode.comp (computable_decodeRatEnc.comp
        (TauCeti.Oracle.Single.Code.Halt.primrec_output.to_comp.comp Computable.snd))).to₂).to₂
    have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n y hy ↦ by
      simp only [step, Option.map_eq_some_iff] at hy ⊢; obtain ⟨d, hd, rfl⟩ := hy
      have hd_v := TauCeti.Oracle.Single.Code.evaln_eq_some_of_eqOn hd fun z hz ↦ by
        have hzu : z < (oracleWordOfStreamWord u).length := by
          simp only [oracleWordOfStreamWord, List.length_map, List.length_range]
          exact lt_of_lt_of_le (Set.mem_Iio.mp hz) (TauCeti.Oracle.Single.Code.evaln_use_le hd)
        exact (List.getElem?_eq_getElem hzu).trans
          (List.prefix_iff_getElem?.mp (isPrefix_oracleWordOfStreamWord huv) z hzu).symm
      exact ⟨d, TauCeti.Oracle.Single.Code.evaln_mono (Nat.sub_le_sub_right huv.length_le 2) hd_v,
        rfl⟩
    refine ⟨evalWordMachine (wordMachineOfStep step),
      isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep hstep_comp,
        hstep_cons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
      isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
    let φ : ℕ → ℚ := fun k ↦ dyadicFloor (k + 2) (Denumerable.ofNat ℚ (p (k + 2)))
    obtain ⟨a, _, ha_eval, ha_mono, ha_tend⟩ :=
      hc x.val x.property φ (dyadicFloor_oracle_spec (Representation.mem_subtype_iff.mp hxp))
    refine ⟨fun n ↦ encodeRat (a n),
      hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ?_,
      mem_ascendingRealRep_iff.mpr (by simpa only [ofNat_encodeRat] using ⟨ha_mono, ha_tend⟩)⟩
    obtain ⟨K, d, hd, hout⟩ :=
      TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln_range_map.mp (ha_eval n)
    have horw : oracleWordOfStreamWord (prefixWord p (K + 2)) =
        (List.range K).map fun k ↦ Encodable.encode (φ k) := by
      refine List.ext_getElem (by simp [oracleWordOfStreamWord]) fun k _ hk₂ ↦ ?_
      rw [List.length_map, List.length_range] at hk₂
      have hklt : k + 2 < (prefixWord p (K + 2)).length := by simp; omega
      simp [oracleWordOfStreamWord, φ, List.getElem?_eq_getElem hklt]
    refine ⟨K + 2, ?_⟩; dsimp only [step]
    rw [horw, show (prefixWord p (K + 2)).length - 2 = K by simp, hd, Option.map_some, hout,
      decodeRatEnc_encode]
  · obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp hf
    obtain ⟨ψ, hψ_comp, hψ_mono, rfl⟩ := isType2Computable_iff.mp hF
    let cauchyWord : List ℕ → List ℕ := fun L ↦
      (List.range (L.length - 1)).map fun m ↦ encodeRat (decodeRatEnc ((L[m + 1]?).getD 0))
    have hcauchyWord : Computable cauchyWord := computable_list_range_map
      (Primrec.nat_sub.to_comp.comp Computable.list_length (Computable.const 1))
      (Computable.encode.comp (computable_decodeRatEnc.comp (Primrec.option_getD.to_comp.comp
        (Computable.list_getElem?.comp Computable.fst (Computable.succ.comp Computable.snd))
        (Computable.const 0)))).to₂
    let test : ℕ → List ℕ → Bool := fun n L ↦ decide (n < (ψ (cauchyWord L)).length)
    let out : ℕ → List ℕ → ℕ := fun n L ↦
      Encodable.encode (dyadicFloor n (Denumerable.ofNat ℚ (((ψ (cauchyWord L))[n]?).getD 0)))
    obtain ⟨c, hc⟩ := exists_oracleCode_of_find
      (Primrec.nat_lt.decide.to_comp.comp Computable.fst
        (Computable.list_length.comp (hψ_comp.comp (hcauchyWord.comp Computable.snd)))).to₂
      (computable_rat_encode.comp (computable_dyadicFloor.comp Computable.fst
        ((Computable.ofNat ℚ).comp (Primrec.option_getD.to_comp.comp
          (Computable.list_getElem?.comp (hψ_comp.comp (hcauchyWord.comp Computable.snd))
            Computable.fst) (Computable.const 0))))).to₂
    refine ⟨c, fun x hxS φ ⟨_, hφ_err⟩ ↦ ?_⟩
    let O : ℕ → ℕ := fun k ↦ Encodable.encode (φ k)
    let p : ℕ → ℕ := fun m ↦ encodeRat (decodeRatEnc (O (m + 1)))
    have hxp : (⟨x, hxS⟩ : S) ∈ (cauchyRepReal.subtype (· ∈ S)) p := by
      rw [Representation.mem_subtype_iff]; refine mem_cauchyRepReal_of_abs_sub_le fun m ↦ ?_
      have hp_eq : Denumerable.ofNat ℚ (p m) = φ (m + 1) := by
        dsimp only [p, O]; rw [decodeRatEnc_encode, ofNat_encodeRat]
      rw [hp_eq, abs_sub_comm]
      exact (hφ_err (m + 1)).le.trans_eq (by simp [Nat.cast_add, Nat.cast_one])
    obtain ⟨r, hr, hfr⟩ := isRealizer_lift_iff.mp hreal hxp
    obtain ⟨hr_mono, hr_tend⟩ := mem_ascendingRealRep_iff.mp hfr
    obtain ⟨hr_len, hr_cyl⟩ := hψ_mono.mem_evalWordMachine_iff.mp hr
    have hcauchy_eq : ∀ M : ℕ, cauchyWord ((List.range M).map O) = prefixWord p (M - 1) := fun M ↦
      List.ext_getElem (by simp [cauchyWord]) fun m hm₁ _ ↦ by
        have hm' : m + 1 < M := by simp [cauchyWord] at hm₁; omega
        simp [cauchyWord, p, List.getElem?_map, List.getElem?_range hm']
    let a : ℕ → ℚ := fun n ↦ dyadicFloor n (Denumerable.ofNat ℚ (r n))
    refine ⟨a, fun n ↦ dyadicFloor_isDyadic n _, fun n ↦ ?_,
      monotone_dyadicFloor_comp hr_mono, tendsto_dyadicFloor_comp hr_tend⟩
    have hex : ∃ M : ℕ, test n ((List.range M).map O) = true :=
      let ⟨m, hm⟩ := hr_len n
      ⟨m + 1, by dsimp only [test]; rw [hcauchy_eq (m + 1)]; exact decide_eq_true hm⟩
    have hspec : n < (ψ (prefixWord p (Nat.find hex - 1))).length := by
      have h := Nat.find_spec hex; dsimp only [test] at h; rw [hcauchy_eq] at h
      exact of_decide_eq_true h
    have hval : out n ((List.range (Nat.find hex)).map O) = Encodable.encode (a n) := by
      dsimp only [out, a]
      rw [hcauchy_eq, List.getElem?_eq_getElem hspec, Option.getD_some,
        PiNat.mem_wordCylinder_iff.mp (hr_cyl (Nat.find hex - 1)) n hspec]
    exact hval ▸ hc O n hex

private lemma isType2Computable_ascendingBinOp {op : ℚ → ℚ → ℚ} (hop : Computable₂ op) :
    IsType2Computable (fun r : ℕ → ℕ ↦ Part.some fun m : ℕ ↦
      encodeRat (op (Denumerable.ofNat ℚ (evenSubseq r m))
        (Denumerable.ofNat ℚ (oddSubseq r m)))) := by
  let get : (List ℕ × ℕ → ℕ) → List ℕ × ℕ → ℚ := fun idx wm ↦
    Denumerable.ofNat ℚ ((wm.1[idx wm]?).getD 0)
  have hget : ∀ {idx : List ℕ × ℕ → ℕ}, Computable idx → Computable (get idx) := fun hi ↦
    (Computable.ofNat ℚ).comp (Primrec.option_getD.to_comp.comp
      (Computable.list_getElem?.comp Computable.fst hi) (Computable.const 0))
  have h2m : Computable fun wm : List ℕ × ℕ ↦ 2 * wm.2 :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd
  refine IsType2Computable.of_req_out (req := fun _ m ↦ 2 * m + 2)
    (out := fun w m ↦ encodeRat (op (get (fun p ↦ 2 * p.2) (w, m))
      (get (fun p ↦ 2 * p.2 + 1) (w, m))))
    (Computable.succ.comp (Computable.succ.comp h2m)).to₂
    (Computable.encode.comp (hop.comp (hget h2m) (hget (Computable.succ.comp h2m)))).to₂
    (fun _ _ _ _ _ ↦ rfl) (fun u v m huv hle ↦ by
      have hu1 : 2 * m < u.length := by omega
      have hu2 : 2 * m + 1 < u.length := by omega
      simp only [get, List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hu2,
        List.getElem?_eq_getElem (lt_of_lt_of_le hu1 huv.length_le),
        List.getElem?_eq_getElem (lt_of_lt_of_le hu2 huv.length_le),
        Option.getD_some, huv.getElem hu1, huv.getElem hu2])
    (fun r m ↦ ⟨2 * m + 2, le_rfl, by simp [get]⟩)

private lemma isLeftComputableOn_binOp {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsLeftComputableOn f S) (hg : IsLeftComputableOn g S)
    {op : ℚ → ℚ → ℚ} (hop : Computable₂ op) {rop : ℝ → ℝ → ℝ}
    (hprop : ∀ x ∈ S, ∀ a b : ℕ → ℚ, Monotone a → Monotone b →
      Filter.Tendsto (fun n ↦ (a n : ℝ)) Filter.atTop (𝓝 (f x)) →
      Filter.Tendsto (fun n ↦ (b n : ℝ)) Filter.atTop (𝓝 (g x)) →
      Monotone (fun n ↦ op (a n) (b n)) ∧
        Filter.Tendsto (fun n ↦ ((op (a n) (b n) : ℚ) : ℝ)) Filter.atTop (𝓝 (rop (f x) (g x)))) :
    IsLeftComputableOn (fun x ↦ rop (f x) (g x)) S := by
  rw [isLeftComputableOn_iff_isComputableMap] at hf hg ⊢
  obtain ⟨F, hF, hrealF⟩ := isComputableMap_iff.mp (hf.prodMk_total hg)
  refine isComputableMap_iff.mpr ⟨fun p ↦ (F p).bind fun r ↦ Part.some fun m ↦
      encodeRat (op (Denumerable.ofNat ℚ (evenSubseq r m)) (Denumerable.ofNat ℚ (oddSubseq r m))),
    (isType2Computable_ascendingBinOp hop).comp hF, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  obtain ⟨r, hrp, hrxy⟩ := isRealizer_lift_iff.mp hrealF hxp
  obtain ⟨⟨hmx, htx⟩, ⟨hmy, hty⟩⟩ := by
    simpa only [Representation.mem_prod_iff, mem_ascendingRealRep_iff] using hrxy
  refine ⟨_, Part.mem_bind_iff.mpr ⟨r, hrp, Part.mem_some _⟩, mem_ascendingRealRep_iff.mpr ?_⟩
  simpa only [ofNat_encodeRat] using hprop x.val x.property _ _ hmx hmy htx hty

/-- Any `(cauchyRepReal.subtype (· ∈ S), cauchyRepReal)`-computable map on `S` is uniformly
left-computable on `S`. -/
theorem IsLeftComputableOn.of_isComputableMap {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsComputableMap (cauchyRepReal.subtype (· ∈ S)) cauchyRepReal
      ((fun x : S ↦ f x.val) : S →. ℝ)) : IsLeftComputableOn f S := by
  rw [isLeftComputableOn_iff_isComputableMap, ← PFun.id_comp ((fun x : S ↦ f x.val) : S →. ℝ)]
  exact isComputableMap_id_cauchyRepReal_ascendingRealRep.comp hf

/-- Uniform left-computability is antitone in the domain set `S`. -/
theorem IsLeftComputableOn.mono {f : ℝ → ℝ} {S T : Set ℝ}
    (hf : IsLeftComputableOn f S) (hTS : T ⊆ S) : IsLeftComputableOn f T :=
  let ⟨c, hc⟩ := hf; ⟨c, fun x hx ↦ hc x (hTS hx)⟩

/-- Evaluating a uniformly left-computable function on `S` at a `cauchyRepReal`-computable point
`x ∈ S` yields a left-computable real number. -/
theorem IsLeftComputableOn.isLeftComputableReal_apply {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsLeftComputableOn f S) {x : ℝ} (hxS : x ∈ S)
    (hx : cauchyRepReal.IsComputablePoint x) : IsLeftComputableReal (f x) := by
  rw [← isComputablePoint_ascendingRealRep_iff]
  obtain ⟨p, hp, hxp⟩ := Representation.isComputablePoint_iff.mp hx
  exact (isLeftComputableOn_iff_isComputableMap.mp hf).isComputablePoint_apply
    (f := fun y : S ↦ f y.val) (Representation.isComputablePoint_iff.mpr
      ⟨p, hp, (Representation.mem_subtype_iff (x := (⟨x, hxS⟩ : S))).mpr hxp⟩)

/-- Any constant function with a left-computable value is uniformly left-computable on every set
`S ⊆ ℝ`. -/
theorem IsLeftComputableOn.const {c : ℝ} (hc : IsLeftComputableReal c) (S : Set ℝ) :
    IsLeftComputableOn (fun _ ↦ c) S :=
  isLeftComputableOn_iff_isComputableMap.mpr <|
    IsComputableMap.const (cauchyRepReal.subtype (· ∈ S))
      (isComputablePoint_ascendingRealRep_iff.mpr hc)

/-- Sum of two functions uniformly left-computable on `S` is uniformly left-computable on `S`. -/
theorem IsLeftComputableOn.add {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsLeftComputableOn f S) (hg : IsLeftComputableOn g S) :
    IsLeftComputableOn (fun x ↦ f x + g x) S :=
  isLeftComputableOn_binOp hf hg computable_rat_add (rop := (· + ·))
    fun _ _ _ _ hma hmb hta htb ↦ ⟨hma.add hmb, by simpa only [Rat.cast_add] using hta.add htb⟩

/-- Product of two nonnegative functions uniformly left-computable on `S` is uniformly
left-computable on `S`. -/
theorem IsLeftComputableOn.mul_of_nonneg {f g : ℝ → ℝ} {S : Set ℝ}
    (hf : IsLeftComputableOn f S) (hg : IsLeftComputableOn g S)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hg0 : ∀ x ∈ S, 0 ≤ g x) :
    IsLeftComputableOn (fun x ↦ f x * g x) S :=
  isLeftComputableOn_binOp hf hg
    (computable_rat_mul.comp (computable_rat_max.comp (Computable.const 0) Computable.fst)
      (computable_rat_max.comp (Computable.const 0) Computable.snd)).to₂
    (rop := (· * ·)) fun x hx _ _ hma hmb hta htb ↦
      ⟨fun _ _ hmn ↦ mul_le_mul ((monotone_const.max hma) hmn) ((monotone_const.max hmb) hmn)
          (le_max_left 0 _) (le_max_left 0 _),
        by simpa only [Rat.cast_mul, Rat.cast_max, Rat.cast_zero,
            max_eq_right (hf0 x hx), max_eq_right (hg0 x hx)] using
          ((tendsto_const_nhds (x := (0 : ℝ))).max hta).mul
            ((tendsto_const_nhds (x := (0 : ℝ))).max htb)⟩

/-- A finite sum of functions uniformly left-computable on `S` is uniformly left-computable on `S`.
-/
theorem isLeftComputableOn_finset_sum {ι : Type*} (t : Finset ι) {f : ι → ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ i ∈ t, IsLeftComputableOn (f i) S) :
    IsLeftComputableOn (fun x ↦ ∑ i ∈ t, f i x) S := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IsLeftComputableOn.const (isLeftComputableReal_ratCast 0) S
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Precomposing a uniformly left-computable function on `T` with a computable map `g` mapping `S`
into `T` yields a uniformly left-computable function on `S`. -/
theorem IsLeftComputableOn.comp_mapsTo {f g : ℝ → ℝ} {S T : Set ℝ}
    (hf : IsLeftComputableOn f T)
    (hg : IsComputableMap (cauchyRepReal.subtype (· ∈ S)) cauchyRepReal
      ((fun x : S ↦ g x.val) : S →. ℝ))
    (hST : Set.MapsTo g S T) : IsLeftComputableOn (fun x ↦ f (g x)) S := by
  rw [isLeftComputableOn_iff_isComputableMap] at hf ⊢
  obtain ⟨G, hG, hrealG⟩ := isComputableMap_iff.mp hg
  refine hf.comp_total (f := fun x : S ↦ (⟨g x.val, hST x.property⟩ : T))
    (isComputableMap_iff.mpr ⟨G, hG, isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩)
  obtain ⟨q, hqp, hgx⟩ := isRealizer_lift_iff.mp hrealG hxp
  exact ⟨q, hqp, Representation.mem_subtype_iff.mpr hgx⟩

private def interleaveConstWord (k : ℕ) (w : List ℕ) : List ℕ :=
  (List.range (2 * w.length)).map fun j ↦ bif decide (j % 2 = 0) then k else (w[j / 2]?).getD 0

private lemma computable_interleaveConstWord : Computable₂ interleaveConstWord :=
  (computable_list_range_map
    (Primrec.nat_mul.to_comp.comp (Computable.const 2) (Computable.list_length.comp Computable.snd))
    (Computable.cond (Primrec.eq.decide.to_comp.comp
        (Primrec.nat_mod.to_comp.comp Computable.snd (Computable.const 2)) (Computable.const 0))
      (Computable.fst.comp Computable.fst)
      (Primrec.option_getD.to_comp.comp (Computable.list_getElem?.comp
        (Computable.snd.comp Computable.fst) (Primrec.nat_div.to_comp.comp Computable.snd
          (Computable.const 2))) (Computable.const 0))).to₂).to₂

private lemma isPrefix_interleaveConstWord {k : ℕ} {u v : List ℕ} (huv : u <+: v) :
    interleaveConstWord k u <+: interleaveConstWord k v := by
  have := huv.length_le; rw [List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [interleaveConstWord]; omega) fun j hj₁ _ ↦ ?_
  have hju : j / 2 < u.length := by simp [interleaveConstWord] at hj₁; omega
  simp only [interleaveConstWord, List.getElem_take, List.getElem_map, List.getElem_range]
  cases decide (j % 2 = 0)
  · simp [List.getElem?_eq_getElem hju, List.getElem?_eq_getElem (lt_of_lt_of_le hju huv.length_le),
      huv.getElem hju]
  · rfl

private lemma interleaveConstWord_prefixWord (k : ℕ) (p : ℕ → ℕ) (m : ℕ) :
    interleaveConstWord k (prefixWord p m) = prefixWord (interleaveSeq (fun _ ↦ k) p) (2 * m) := by
  refine List.ext_getElem (by simp [interleaveConstWord]) fun j hj₁ _ ↦ ?_
  have hjp : j / 2 < (prefixWord p m).length := by
    simp [interleaveConstWord] at hj₁; simp; omega
  simp only [interleaveConstWord, List.getElem_map, List.getElem_range, getElem_prefixWord,
    interleaveSeq_def]
  by_cases h : j % 2 = 0 <;> simp [h, List.getElem?_eq_getElem hjp]

private def allLt {α : Type*} (p : α → ℕ → Bool) (a : α) : ℕ → Bool
  | 0 => true | n + 1 => allLt p a n && p a n

private lemma computable_allLt {α : Type*} [Primcodable α] {p : α → ℕ → Bool}
    (hp : Computable₂ p) : Computable₂ (allLt p) :=
  Computable₂.mk <| (Computable.nat_rec Computable.snd (Computable.const true)
    (Computable.cond (Computable.snd.comp Computable.snd)
      (hp.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
      (Computable.const false)).to₂).of_eq fun ⟨a, n⟩ ↦ by
    induction n with | zero => rfl | succ n ih => simp [allLt, ← ih]

private lemma allLt_eq_true_iff {α : Type*} {p : α → ℕ → Bool} {a : α} {n : ℕ} :
    allLt p a n = true ↔ ∀ k < n, p a k = true := by
  induction n with
  | zero => simp [allLt]
  | succ n ih =>
    simp only [allLt, Bool.and_eq_true, ih, Nat.lt_succ_iff]
    exact ⟨fun ⟨h₁, h₂⟩ k hk ↦ hk.lt_or_eq.elim (h₁ k) (· ▸ h₂),
      fun h ↦ ⟨fun k hk ↦ h k hk.le, h n le_rfl⟩⟩

/-- Countable `tsum` of a uniformly left-computable nonnegative family `f : ℕ → ℝ → ℝ` is
uniformly left-computable on `S`. -/
theorem isLeftComputableOn_tsum {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : IsComputableMap (Representation.natRep.prod (cauchyRepReal.subtype (· ∈ S)))
      ascendingRealRep ((fun kx : ℕ × S ↦ f kx.1 kx.2.val) : ℕ × S →. ℝ))
    (hnonneg : ∀ k : ℕ, ∀ x ∈ S, 0 ≤ f k x) (hsum : ∀ x ∈ S, Summable fun k ↦ f k x) :
    IsLeftComputableOn (fun x ↦ ∑' k, f k x) S := by
  rw [isLeftComputableOn_iff_isComputableMap]
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp hf
  obtain ⟨φ, hφ_comp, hφ_mono, rfl⟩ := isType2Computable_iff.mp hF
  let φw : (List ℕ × ℕ) × ℕ → List ℕ := fun wnk ↦ φ (interleaveConstWord wnk.2 wnk.1.1)
  have hφw : Computable φw := hφ_comp.comp
    (computable_interleaveConstWord.comp Computable.snd (Computable.fst.comp Computable.fst))
  let ready : List ℕ × ℕ → Bool := fun wn ↦
    allLt (fun wn k ↦ decide (wn.2 < (φw (wn, k)).length)) wn wn.2
  have hready : Computable ready := (computable_allLt (Primrec.nat_lt.decide.to_comp.comp
    (Computable.snd.comp Computable.fst) (Computable.list_length.comp hφw)).to₂).comp
    Computable.id Computable.snd
  let term : List ℕ × ℕ → ℕ → ℚ := fun wn k ↦
    Max.max 0 (Denumerable.ofNat ℚ (((φw (wn, k))[wn.2]?).getD 0))
  have hterm : Computable₂ term := (computable_rat_max.comp (Computable.const 0)
    ((Computable.ofNat ℚ).comp (Primrec.option_getD.to_comp.comp
      (Computable.list_getElem?.comp hφw (Computable.snd.comp Computable.fst))
      (Computable.const 0)))).to₂
  let step : List ℕ → ℕ → Option ℕ := fun w n ↦
    bif ready (w, n) then some (encodeRat (∑ k ∈ Finset.range n, term (w, n) k)) else none
  have hstep_cons : IsPrefixConsistent step := isPrefixConsistent_iff.mpr fun u v huv n b hb ↦ by
    dsimp only [step] at hb ⊢; cases hr : ready (u, n)
    · simp [hr] at hb
    · have hu_lt : ∀ k < n, n < (φw ((u, n), k)).length :=
        fun k hk ↦ of_decide_eq_true (allLt_eq_true_iff.mp hr k hk)
      have hrv : ready (v, n) = true := allLt_eq_true_iff.mpr fun k hk ↦ decide_eq_true
        (lt_of_lt_of_le (hu_lt k hk)
          ((isPrefixMonotone_iff.mp hφ_mono) (isPrefix_interleaveConstWord huv)).length_le)
      have hsum_eq : ∑ k ∈ Finset.range n, term (v, n) k = ∑ k ∈ Finset.range n, term (u, n) k :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hku := hu_lt k (Finset.mem_range.mp hk); dsimp only [term, φw]
          rw [hφ_mono.getElem?_eq_some (isPrefix_interleaveConstWord huv)
            (List.getElem?_eq_getElem hku), List.getElem?_eq_getElem hku]
      simp only [hr, Bool.cond_true, Option.some.injEq] at hb; simp [hrv, hsum_eq, hb]
  refine isComputableMap_iff.mpr ⟨evalWordMachine (wordMachineOfStep step),
    isType2Computable_iff.mpr ⟨wordMachineOfStep step, computable_wordMachineOfStep
      ((Computable.cond hready (Computable.option_some.comp (Computable.encode.comp
        (computable_finset_range_sum Computable.snd hterm))) (Computable.const none)).to₂),
      hstep_cons.isPrefixMonotone_wordMachineOfStep, rfl⟩,
    isRealizer_lift_iff.mpr fun p x hxp ↦ ?_⟩
  choose q hqp hfq using fun k : ℕ ↦ isRealizer_lift_iff.mp hreal
    (p := interleaveSeq (fun _ ↦ k) p) (x := (k, x))
    (Representation.mem_prod_iff.mpr ⟨by simp, by simpa using hxp⟩)
  let s : ℕ → ℚ := fun n ↦ ∑ k ∈ Finset.range n, Max.max 0 (Denumerable.ofNat ℚ (q k n))
  have hq_mono : ∀ k, Monotone fun n ↦ Denumerable.ofNat ℚ (q k n) :=
    fun k ↦ (mem_ascendingRealRep_iff.mp (hfq k)).1
  have hq_tend : ∀ k, Filter.Tendsto (fun n ↦ (Denumerable.ofNat ℚ (q k n) : ℝ))
      Filter.atTop (𝓝 (f k x.val)) := fun k ↦ (mem_ascendingRealRep_iff.mp (hfq k)).2
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    dsimp only [s]; rw [Finset.sum_range_succ]
    exact le_add_of_le_of_nonneg (Finset.sum_le_sum fun k _ ↦
      (monotone_const.max (hq_mono k)) (Nat.le_succ n)) (le_max_left 0 _)
  have hs_tend : Filter.Tendsto (fun n ↦ (s n : ℝ)) Filter.atTop (𝓝 (∑' k, f k x.val)) := by
    let b : ℕ → ℕ → ℝ := fun n k ↦
      if k < n then ((Max.max 0 (Denumerable.ofNat ℚ (q k n)) : ℚ) : ℝ) else 0
    have hsum_eq : ∀ n, (s n : ℝ) = ∑' k, b n k := fun n ↦ by
      rw [tsum_eq_sum (s := Finset.range n) fun k hk ↦ by simp [b, Finset.mem_range.not.mp hk],
        Rat.cast_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by simp [b, Finset.mem_range.mp hk]
    simp_rw [hsum_eq]
    refine tendsto_tsum_of_dominated_convergence (hsum x.val x.property) (fun k ↦ ?_)
      (Filter.Eventually.of_forall fun n k ↦ ?_)
    · exact (by
        simpa only [Rat.cast_max, Rat.cast_zero, max_eq_right (hnonneg k x.val x.property)] using
          (tendsto_const_nhds (x := (0 : ℝ))).max (hq_tend k) :
        Filter.Tendsto (fun n ↦ ((Max.max 0 (Denumerable.ofNat ℚ (q k n)) : ℚ) : ℝ))
          Filter.atTop (𝓝 (f k x.val))).congr'
        ((Filter.eventually_gt_atTop k).mono fun n hn ↦ by simp [b, hn])
    · by_cases hkn : k < n
      · rw [Real.norm_of_nonneg (by simp only [b, hkn, ↓reduceIte]; positivity)]
        simpa only [b, hkn, ↓reduceIte, Rat.cast_max, Rat.cast_zero] using
          max_le (hnonneg k x.val x.property) (le_of_monotone_tendsto (hq_mono k) (hq_tend k) n)
      · simp [b, hkn, hnonneg k x.val x.property]
  refine ⟨fun n ↦ encodeRat (s n),
    hstep_cons.mem_evalWordMachine_wordMachineOfStep_iff.mpr fun n ↦ ?_,
    mem_ascendingRealRep_iff.mpr (by simpa only [ofNat_encodeRat] using ⟨hs_mono, hs_tend⟩)⟩
  have hlen : ∀ k : ℕ, ∃ m : ℕ, n < (φw ((prefixWord p m, n), k)).length := fun k ↦ by
    obtain ⟨m, hm⟩ := (hφ_mono.mem_evalWordMachine_iff.mp (hqp k)).1 n
    refine ⟨m, lt_of_lt_of_le hm ?_⟩; dsimp only [φw]; rw [interleaveConstWord_prefixWord]
    exact ((isPrefixMonotone_iff.mp hφ_mono) (prefixWord_isPrefix_iff.mpr (by omega))).length_le
  choose m hm using hlen; let M : ℕ := (Finset.range n).sup m
  have hM_lt : ∀ k < n, n < (φw ((prefixWord p M, n), k)).length := fun k hk ↦
    lt_of_lt_of_le (hm k) ((isPrefixMonotone_iff.mp hφ_mono) (isPrefix_interleaveConstWord
      (prefixWord_isPrefix_iff.mpr (Finset.le_sup (Finset.mem_range.mpr hk))))).length_le
  refine ⟨M, ?_⟩; dsimp only [step, ready]
  rw [allLt_eq_true_iff.mpr fun k hk ↦ decide_eq_true (hM_lt k hk), Bool.cond_true]
  congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hlt := hM_lt k (Finset.mem_range.mp hk)
  have hcyl := (hφ_mono.mem_evalWordMachine_iff.mp (hqp k)).2 (2 * M)
  rw [← interleaveConstWord_prefixWord] at hcyl; dsimp only [term, φw]
  rw [List.getElem?_eq_getElem hlt, Option.getD_some, PiNat.mem_wordCylinder_iff.mp hcyl n hlt]

/-- Countable `tsum` of a uniformly `cauchyRepReal`-computable nonnegative family `f : ℕ → ℝ → ℝ`
is uniformly left-computable on `S`. -/
theorem isLeftComputableOn_tsum_of_isComputableMap {f : ℕ → ℝ → ℝ} {S : Set ℝ}
    (hf : IsComputableMap (Representation.natRep.prod (cauchyRepReal.subtype (· ∈ S)))
      cauchyRepReal ((fun kx : ℕ × S ↦ f kx.1 kx.2.val) : ℕ × S →. ℝ))
    (hnonneg : ∀ k : ℕ, ∀ x ∈ S, 0 ≤ f k x) (hsum : ∀ x ∈ S, Summable fun k ↦ f k x) :
    IsLeftComputableOn (fun x ↦ ∑' k, f k x) S := by
  refine isLeftComputableOn_tsum ?_ hnonneg hsum
  rw [← PFun.id_comp ((fun kx : ℕ × S ↦ f kx.1 kx.2.val) : ℕ × S →. ℝ)]
  exact isComputableMap_id_cauchyRepReal_ascendingRealRep.comp hf

/-- Every function uniformly left-computable on `S ⊆ ℝ` is lower semicontinuous on `S`. -/
theorem IsLeftComputableOn.lowerSemicontinuousOn {f : ℝ → ℝ} {S : Set ℝ}
    (hf : IsLeftComputableOn f S) : LowerSemicontinuousOn f S := by
  classical
  have hex_rat : ∀ (z : ℝ) (j : ℤ), ∃ r : ℚ, |z - (r : ℝ)| ≤ (2 : ℝ) ^ j := fun z j ↦
    let ⟨r, hr₁, hr₂⟩ := exists_rat_btwn
      (show z < z + (2 : ℝ) ^ j by linarith [zpow_pos (by positivity : (0 : ℝ) < 2) j])
    ⟨r, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨F, hF, hreal⟩ := isComputableMap_iff.mp (isLeftComputableOn_iff_isComputableMap.mp hf)
  intro x hxS y hy
  choose r hr using fun k : ℕ ↦ hex_rat x (-((k : ℤ) + 2))
  let p : ℕ → ℕ := fun k ↦ encodeRat (r k)
  have hxp : (⟨x, hxS⟩ : S) ∈ (cauchyRepReal.subtype (· ∈ S)) p :=
    Representation.mem_subtype_iff.mpr <| mem_cauchyRepReal_of_abs_sub_le fun k ↦ by
      rw [show Denumerable.ofNat ℚ (p k) = r k from ofNat_encodeRat (r k)]
      exact (hr k).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  obtain ⟨q, hqp, hfq⟩ := isRealizer_lift_iff.mp hreal hxp
  obtain ⟨N, hN⟩ := ((mem_ascendingRealRep_iff.mp hfq).2.eventually (lt_mem_nhds hy)).exists
  obtain ⟨m, hm⟩ := hF.isType2Continuous.exists_cylinder_eq_of_mem hqp (N + 1)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds x
      (zpow_pos (a := (2 : ℝ)) (by positivity) (-((m : ℤ) + 2)))),
    self_mem_nhdsWithin] with x' hx'_ball hx'S
  have hx'_abs : |x' - x| < (2 : ℝ) ^ (-((m : ℤ) + 2)) := by simpa [Real.dist_eq] using hx'_ball
  choose r' hr' using fun k : ℕ ↦ hex_rat x' (-((k : ℤ) + 1))
  let p' : ℕ → ℕ := fun k ↦ if k < m then p k else encodeRat (r' k)
  have hx'p' : (⟨x', hx'S⟩ : S) ∈ (cauchyRepReal.subtype (· ∈ S)) p' :=
    Representation.mem_subtype_iff.mpr <| mem_cauchyRepReal_of_abs_sub_le fun k ↦ by
      by_cases hk : k < m
      · simp only [p', hk, ↓reduceIte, p, ofNat_encodeRat]
        have htri : |x' - (r k : ℝ)| ≤ |x' - x| + |x - (r k : ℝ)| := by
          simpa [sub_add_sub_cancel] using abs_add_le (x' - x) (x - (r k : ℝ))
        have h1 : (2 : ℝ) ^ (-((m : ℤ) + 2)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 2)) :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ (-((k : ℤ) + 2)) + (2 : ℝ) ^ (-((k : ℤ) + 2)) =
            (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
          rw [show -((k : ℤ) + 2) = -((k : ℤ) + 1) - 1 by omega, zpow_sub₀ (by norm_num)]; ring
        linarith [hr k]
      · simp only [p', hk, ↓reduceIte, ofNat_encodeRat]; exact hr' k
  obtain ⟨q', hq'p', hfq'⟩ := isRealizer_lift_iff.mp hreal hx'p'
  have hle : (Denumerable.ofNat ℚ (q' N) : ℝ) ≤ f x' := le_of_monotone_tendsto
    (mem_ascendingRealRep_iff.mp hfq').1 (mem_ascendingRealRep_iff.mp hfq').2 N
  rw [hm p' (PiNat.mem_cylinder_iff.mpr fun k hk ↦ by simp [p', hk])
    q' hq'p' N (Nat.lt_succ_self N)] at hle
  exact lt_of_lt_of_le hN hle

/-- Positive non-vacuity witness for `IsLeftComputableOn`. -/
theorem exists_isLeftComputableOn : ∃ (f : ℝ → ℝ) (S : Set ℝ), IsLeftComputableOn f S :=
  ⟨fun _ ↦ 0, Set.univ, by
    simpa only [Rat.cast_zero] using
      IsLeftComputableOn.const (isLeftComputableReal_ratCast 0) Set.univ⟩

/-- Negative non-tautology witness for `IsLeftComputableOn`: a step function failing lower
semicontinuity at `0` is not uniformly left-computable on `Set.univ`. -/
theorem exists_not_isLeftComputableOn : ∃ (f : ℝ → ℝ) (S : Set ℝ), ¬ IsLeftComputableOn f S := by
  let f : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else 0
  refine ⟨f, Set.univ, fun hf ↦ ?_⟩
  have hlsc := hf.lowerSemicontinuousOn 0 (Set.mem_univ 0) (1 / 2) (by norm_num [f])
  rw [nhdsWithin_univ, Metric.eventually_nhds_iff] at hlsc
  obtain ⟨ε, hε, hball⟩ := hlsc
  have hpt := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  simp only [f, show ¬ (ε / 2 ≤ 0) by linarith, ↓reduceIte] at hpt; norm_num at hpt

end AscendingAndLeftComputableOn

end Computability

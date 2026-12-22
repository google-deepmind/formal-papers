module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Canonical Binary Encodings of Rationals, Rational Lists, and Variable-Dimension Rational Vectors

This module defines canonical prefix-free binary encodings of rational numbers
(`Computability.encodeBinaryRat`), rational lists (`Computability.encodeBinaryRatList`), and
variable-dimension rational vectors (`Computability.RatVec`, `Computability.encodeRatVec`),
together with their Euclidean embedding (`Computability.ratVecToEuclid`), density in
`EuclideanSpace ℝ (Fin n)`, and polynomial-time binary arithmetic and coordinate-extraction
combinators.

## Main declarations

- `Computability.ratTriple`, `Computability.encodeBinaryRat`, `Computability.encodeBinaryRatList`,
  `Computability.RatVec`, `Computability.encodeRatVec`, `Computability.ratVecToEuclid`,
  `Computability.denseRange_ratVecToEuclid`.
- `Computability.succBinaryBits`, `Computability.computableInPolyTime_encodeBinaryNat`,
  `Computability.computableInPolyTime_encodeBinaryPowTwoMul`,
  `Computability.wrapBinaryNatBits`, `Computability.computableInPolyTime_wrapBinaryNatBits`,
  `Computability.computableInPolyTime_encodeBinaryRat_of_parts`,
  `Computability.computableInPolyTime_encodeBinaryRat_int`.
- `Computability.computableInPolyTime_ratVec_dim`,
  `Computability.computableInPolyTime_ratVec_entry`,
  `Computability.computableInPolyTime_ratVec_signList`,
  `Computability.computableInPolyTime_ratVec_slice`,
  `Computability.computableInPolyTime_ratVec_take`.

## References

* Amir Ali Ahmadi, Georgina Hall, *On Approximate Computation of Critical Points*,
  arXiv:2601.21917 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical Binary Encodings of `ℚ`, `List ℚ`, and `RatVec` -/

/-- Canonical three-integer decomposition `[signFlag, |num|, den]` of `q : ℚ`, where
`signFlag = 1` if `q < 0` and `0` otherwise. -/
def ratTriple (q : ℚ) : List ℕ := [cond (decide (q < 0)) 1 0, q.num.natAbs, q.den]

/-- Definitional equality for `ratTriple`. -/
lemma ratTriple_def (q : ℚ) : ratTriple q = [cond (decide (q < 0)) 1 0, q.num.natAbs, q.den] := rfl

@[simp, grind =] lemma length_ratTriple (q : ℚ) : (ratTriple q).length = 3 := rfl

@[simp, grind =] lemma ratTriple_zero : ratTriple 0 = [0, 0, 1] := rfl

/-- `ratTriple` uniquely determines `q : ℚ`. -/
theorem ratTriple_injective : Function.Injective ratTriple := by
  intro p q h; simp only [ratTriple_def, List.cons.injEq, and_true] at h
  obtain ⟨hsgn, hnum, hden⟩ := h
  have hlt : decide (p < 0) = decide (q < 0) := by
    cases hp : decide (p < 0) <;> cases hq : decide (q < 0) <;> simp_all
  have hlt_iff : ∀ r : ℚ, r < 0 ↔ r.num < 0 := fun r ↦ by
    have hd : (0 : ℚ) < r.den := Nat.cast_pos.mpr r.den_pos
    conv_lhs => rw [← Rat.num_div_den r]
    rw [div_lt_iff₀ hd, zero_mul]; exact Int.cast_lt_zero (R := ℚ)
  have hlt_num : p.num < 0 ↔ q.num < 0 := by
    rw [← hlt_iff p, ← hlt_iff q, ← decide_eq_decide]; exact hlt
  exact Rat.ext (by omega) hden

@[simp, grind =] theorem encodeBinaryNatList_append (ds₁ ds₂ : List ℕ) :
    encodeBinaryNatList (ds₁ ++ ds₂) = encodeBinaryNatList ds₁ ++ encodeBinaryNatList ds₂ := by
  induction ds₁ with | nil => simp | cons _ _ ih => simp [ih, List.append_assoc]

/-- Canonical prefix-free binary encoding of `q : ℚ` via `encodeBinaryNatList (ratTriple q)`. -/
def encodeBinaryRat (q : ℚ) : List Bool := encodeBinaryNatList (ratTriple q)

/-- Definitional equality for `encodeBinaryRat`. -/
lemma encodeBinaryRat_def (q : ℚ) : encodeBinaryRat q = encodeBinaryNatList (ratTriple q) := rfl

@[simp, grind =] lemma encodeBinaryRat_zero :
    encodeBinaryRat 0 = [false, false, false, false, true, true, false, false] := by
  simp [encodeBinaryRat_def, encodeBinaryNat_def, Nat.one_bits]

/-- `encodeBinaryRat` is injective. -/
theorem encodeBinaryRat_injective : Function.Injective encodeBinaryRat :=
  encodeBinaryNatList_injective.comp ratTriple_injective

/-- Canonical prefix-free binary encoding of `qs : List ℚ`. -/
def encodeBinaryRatList (qs : List ℚ) : List Bool := encodeBinaryNatList (qs.flatMap ratTriple)

/-- Definitional equality for `encodeBinaryRatList`. -/
lemma encodeBinaryRatList_def (qs : List ℚ) :
    encodeBinaryRatList qs = encodeBinaryNatList (qs.flatMap ratTriple) := rfl

@[simp, grind =] lemma encodeBinaryRatList_nil : encodeBinaryRatList [] = [] := by
  simp [encodeBinaryRatList_def]

@[simp, grind =] lemma encodeBinaryRatList_cons (q : ℚ) (qs : List ℚ) :
    encodeBinaryRatList (q :: qs) = encodeBinaryRat q ++ encodeBinaryRatList qs := by
  simp [encodeBinaryRatList_def, encodeBinaryRat_def]

@[simp, grind =] lemma encodeBinaryRatList_append (qs₁ qs₂ : List ℚ) :
    encodeBinaryRatList (qs₁ ++ qs₂) = encodeBinaryRatList qs₁ ++ encodeBinaryRatList qs₂ := by
  simp [encodeBinaryRatList_def, List.flatMap_append]

/-- `List.flatMap ratTriple` is injective on `List ℚ`. -/
theorem flatMap_ratTriple_injective : Function.Injective (List.flatMap ratTriple) := by
  intro xs ys h; induction xs generalizing ys with
  | nil => cases ys with | nil => rfl | cons _ _ => simp [ratTriple_def] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [ratTriple_def] at h
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := List.append_inj (by simpa using h) (by simp)
      rw [ratTriple_injective hxy, ih hrest]

/-- `encodeBinaryRatList` is injective. -/
theorem encodeBinaryRatList_injective : Function.Injective encodeBinaryRatList :=
  encodeBinaryNatList_injective.comp flatMap_ratTriple_injective

/-- Variable-dimension rational vector `⟨n, x⟩` with `x : Fin n → ℚ`. -/
abbrev RatVec : Type := Σ n : ℕ, Fin n → ℚ

/-- Canonical prefix-free binary encoding of `v : RatVec`, storing dimension `v.1` followed by
the `ratTriple`s of `v.2 0, ..., v.2 (v.1 - 1)`. -/
def encodeRatVec (v : RatVec) : List Bool :=
  encodeBinaryNatList (v.1 :: (List.finRange v.1).flatMap fun i ↦ ratTriple (v.2 i))

/-- Definitional equality for `encodeRatVec`. -/
lemma encodeRatVec_def (v : RatVec) : encodeRatVec v =
    encodeBinaryNatList (v.1 :: (List.finRange v.1).flatMap fun i ↦ ratTriple (v.2 i)) := rfl

/-- Decomposition of `encodeRatVec` into its dimension header and `encodeBinaryRatList` body. -/
lemma encodeRatVec_eq_append (v : RatVec) : encodeRatVec v =
    encodeBinaryNatList [v.1] ++ encodeBinaryRatList ((List.finRange v.1).map v.2) := by
  simp [encodeRatVec_def, encodeBinaryRatList_def, List.flatMap_map]

/-- `encodeRatVec` is injective. -/
theorem encodeRatVec_injective : Function.Injective encodeRatVec := by
  rintro ⟨n, x⟩ ⟨m, y⟩ h
  obtain ⟨rfl, hflat⟩ := List.cons.inj (encodeBinaryNatList_injective h)
  have hmap : (List.finRange n).map x = (List.finRange n).map y :=
    flatMap_ratTriple_injective (by simpa [List.flatMap_map] using hflat)
  congr 1; funext i; simpa using congrArg (fun l : List ℚ ↦ l[i.val]?) hmap

/-- The dimension `v.1` of a `RatVec` is bounded by its binary encoding length. -/
theorem le_length_encodeRatVec (v : RatVec) : v.1 ≤ (encodeRatVec v).length := by
  have hlen := length_le_length_encodeBinaryNatList
    (v.1 :: (List.finRange v.1).flatMap fun i ↦ ratTriple (v.2 i))
  have hfl : ((List.finRange v.1).flatMap fun i ↦ ratTriple (v.2 i)).length = v.1 * 3 := by
    rw [List.length_flatMap]; simp [List.map_const']
  rw [← encodeRatVec_def, List.length_cons, hfl] at hlen; omega

/-- Canonical inclusion of `Fin n → ℚ` into Euclidean space `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ratVecToEuclid {n : ℕ} (x : Fin n → ℚ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

/-- Definitional equality for `ratVecToEuclid`. -/
lemma ratVecToEuclid_def {n : ℕ} (x : Fin n → ℚ) :
    ratVecToEuclid x = WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := rfl

@[simp, grind =] lemma ratVecToEuclid_apply {n : ℕ} (x : Fin n → ℚ) (i : Fin n) :
    ratVecToEuclid x i = (x i : ℝ) := rfl

/-- `ratVecToEuclid` is injective. -/
theorem ratVecToEuclid_injective {n : ℕ} : Function.Injective (ratVecToEuclid (n := n)) := by
  intro x y h; funext i; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h

/-- Rational vectors `ratVecToEuclid` have dense range in `EuclideanSpace ℝ (Fin n)`. -/
theorem denseRange_ratVecToEuclid {n : ℕ} : DenseRange (ratVecToEuclid (n := n)) := by
  rw [Metric.denseRange_iff]; intro y ε hε
  by_cases hn : n = 0
  · subst hn; refine ⟨Fin.elim0, ?_⟩
    have hy0 : y - ratVecToEuclid Fin.elim0 = 0 := by ext i; exact Fin.elim0 i
    simpa [dist_eq_norm, hy0] using hε
  · let δ : ℝ := ε / (n + 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hex : ∀ i : Fin n, ∃ q : ℚ, |y i - (q : ℝ)| < δ := fun i ↦ by
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show y i - δ < y i + δ by linarith)
      exact ⟨q, abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩⟩
    choose x hx using hex; refine ⟨x, ?_⟩; rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin n, dist (y i) (ratVecToEuclid x i) ^ 2 ≤ (n : ℝ) * δ ^ 2 :=
      (Finset.sum_le_sum (g := fun _ : Fin n ↦ δ ^ 2) fun i _ ↦ by
        rw [Real.dist_eq, ratVecToEuclid_apply]
        exact sq_le_sq.mpr (by rw [abs_of_nonneg (abs_nonneg _), abs_of_pos hδ]; exact (hx i).le)
      ).trans_eq (by simp)
    calc Real.sqrt (∑ i : Fin n, dist (y i) (ratVecToEuclid x i) ^ 2)
        ≤ Real.sqrt (((n : ℝ) + 1) ^ 2 * δ ^ 2) := Real.sqrt_le_sqrt <|
            hsum.trans (mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg δ))
      _ = ((n : ℝ) + 1) * δ := by rw [← mul_pow, Real.sqrt_sq (mul_nonneg (by positivity) hδ.le)]
      _ < ((n : ℝ) + 2) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := mul_div_cancel₀ ε (by positivity)

/-! ### Section 2: Polynomial-Time Combinators for Binary Integers & `RatVec` Extraction -/

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma range_flatMap_pair_true (bs : List Bool) :
    ((List.range bs.length).flatMap fun r ↦ [true, bs.getD r false]) =
      bs.flatMap fun b ↦ [true, b] := by
  induction bs using List.reverseRecOn with
  | nil => rfl
  | append_singleton bs b ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.flatMap_append,
      List.flatMap_append, List.flatMap_singleton, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    have hpre : (List.range bs.length).flatMap (fun r ↦ [true, (bs ++ [b]).getD r false]) =
        (List.range bs.length).flatMap (fun r ↦ [true, bs.getD r false]) :=
      List.flatMap_congr fun r hr ↦ by
        rw [List.mem_range] at hr
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hr]
    rw [hpre, ih]; simp [List.getD_eq_getElem?_getD]

/-- LSB-first binary increment on bit-lists (`[] ↦ [true]`, `false :: bs ↦ true :: bs`,
`true :: bs ↦ false :: succBinaryBits bs`). -/
def succBinaryBits : List Bool → List Bool
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: succBinaryBits bs

/-- Definitional equality for `succBinaryBits`. -/
lemma succBinaryBits_def (bs : List Bool) : succBinaryBits bs =
    match bs with
    | [] => [true]
    | false :: rest => true :: rest
    | true :: rest => false :: succBinaryBits rest := by
  cases bs with | nil => rfl | cons b _ => cases b <;> rfl

@[simp, grind =] lemma succBinaryBits_nil : succBinaryBits [] = [true] := rfl

@[simp, grind =] lemma succBinaryBits_cons_false (bs : List Bool) :
    succBinaryBits (false :: bs) = true :: bs := rfl

@[simp, grind =] lemma succBinaryBits_cons_true (bs : List Bool) :
    succBinaryBits (true :: bs) = false :: succBinaryBits bs := rfl

/-- LSB-first bit-splitting equation for `encodeBinaryNat n` when `n ≠ 0`. -/
theorem encodeBinaryNat_eq_cons_of_ne (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega,
      Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega,
      Nat.bit1_bits k]; rfl

/-- `succBinaryBits` implements successor on `encodeBinaryNat`. -/
@[simp, grind =] theorem succBinaryBits_encodeBinaryNat (k : ℕ) :
    succBinaryBits (encodeBinaryNat k) = encodeBinaryNat (k + 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [encodeBinaryNat_def, Nat.one_bits]
    · rw [encodeBinaryNat_eq_cons_of_ne k hk0, encodeBinaryNat_eq_cons_of_ne (k + 1) (by omega)]
      by_cases hmod : k % 2 = 1
      · rw [decide_eq_true hmod, succBinaryBits_cons_true, show (k + 1) % 2 = 0 by omega,
          show (k + 1) / 2 = k / 2 + 1 by omega,
          ih (k / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hk0) (by decide))]; rfl
      · rw [decide_eq_false hmod, succBinaryBits_cons_false, show (k + 1) % 2 = 1 by omega,
          show (k + 1) / 2 = k / 2 by omega]; rfl

private lemma succBinaryBits_eq_carry (bs : List Bool) :
    succBinaryBits bs =
      ((List.range bs.length).map fun j ↦
        if (List.range j).all (fun r ↦ bs.getD r false) then !(bs.getD j false)
        else bs.getD j false) ++
      if (List.range bs.length).all (fun r ↦ bs.getD r false) then [true] else [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hall_succ : ∀ j, ((List.range (j + 1)).all fun r ↦ (b :: bs).getD r false) =
        (b && (List.range j).all fun r ↦ bs.getD r false) := fun j ↦ by
      rw [List.range_succ_eq_map, List.all_cons, List.getD_cons_zero, List.all_map]; rfl
    cases b
    · rw [succBinaryBits_cons_false, List.length_cons, hall_succ bs.length, List.range_succ_eq_map,
        List.map_cons, List.range_zero, List.all_nil, List.getD_cons_zero]
      simp only [↓reduceIte, Bool.not_false, List.map_map, Function.comp_def, Bool.false_and,
        Bool.false_eq_true, List.append_nil, List.cons.injEq, true_and]
      refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      rw [List.getElem_map, List.getElem_range]
      change bs[j] = if ((List.range (j + 1)).all fun r ↦ (false :: bs).getD r false) then
        !((false :: bs).getD (j + 1) false) else (false :: bs).getD (j + 1) false
      rw [hall_succ j, Bool.false_and, List.getD_cons_succ, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj]; rfl
    · rw [succBinaryBits_cons_true, ih, List.length_cons, hall_succ bs.length,
        List.range_succ_eq_map, List.map_cons, List.range_zero, List.all_nil, List.getD_cons_zero]
      simp only [↓reduceIte, Bool.not_true, List.map_map, Function.comp_def, Bool.true_and,
        List.cons_append, List.cons.injEq, true_and]
      congr 1; refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
      simp only [List.length_map, List.length_range] at hj
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      change _ = if ((List.range (j + 1)).all fun r ↦ (true :: bs).getD r false) then
        !((true :: bs).getD (j + 1) false) else (true :: bs).getD (j + 1) false
      rw [hall_succ j, Bool.true_and, List.getD_cons_succ]

/-- `succBinaryBits` is computable in polynomial time on `List Bool`. -/
theorem computableInPolyTime_succBinaryBits :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) succBinaryBits := by
  let enc0 := (id : List Bool → List Bool)
  let enc1 := encodeProdList enc0 unaryUnit
  have hall : ComputableInPolyTime enc1 encodeBool
      (fun p : List Bool × ℕ ↦ (List.range p.2).all fun r ↦ p.1.getD r false) :=
    psnd.forall_lt (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_list_getD)
  have hbit := ComputableInPolyTime.ite hall
    (computableInPolyTime_list_getD.not) computableInPolyTime_list_getD
  have hlen := computableInPolyTime_length enc0
  have htail := ComputableInPolyTime.ite (((computableInPolyTime_id enc0).prodMk hlen).comp hall)
    (pconst (ea := enc0) (eb := enc0) [true]) (pconst (ea := enc0) (eb := enc0) [])
  exact (((hlen.build_bool_list hbit).prodMk htail).comp computableInPolyTime_list_append).of_eq
    fun bs ↦ (succBinaryBits_eq_carry bs).symm

/-- Converting a unary natural number `n` (`unaryUnit n`) to its LSB-first binary encoding
`encodeBinaryNat n` is computable in polynomial time. -/
theorem computableInPolyTime_encodeBinaryNat :
    ComputableInPolyTime unaryUnit (id : List Bool → List Bool) encodeBinaryNat := by
  let step : (ℕ × ℕ) × List Bool → List Bool := succBinaryBits ∘ Prod.snd
  have hinv : ∀ n j, iterUnary step (fun _ ↦ []) n j = encodeBinaryNat j := fun n j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step, Function.comp_apply]
      rw [ih, succBinaryBits_encodeBinaryNat]
  have hlen : ∀ k, (encodeBinaryNat k).length ≤ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← succBinaryBits_encodeBinaryNat k]
      have hsb : ∀ bs, (succBinaryBits bs).length ≤ bs.length + 1 := fun bs ↦ by
        induction bs with | nil => simp | cons b _ ihb => cases b <;> simp [ihb]
      exact (hsb _).trans (by omega)
  exact ((computableInPolyTime_id unaryUnit).iterate_unary (pconst [])
    (psnd.comp computableInPolyTime_succBinaryBits) Polynomial.X fun n j hj ↦ by
      change (iterUnary step (fun _ ↦ []) n j).length ≤ _
      rw [hinv n j]; simpa [length_unaryUnit] using (hlen j).trans hj).of_eq fun n ↦ hinv n n

/-- LSB-first binary expansion of `2 ^ k * m`. -/
theorem encodeBinaryNat_pow_two_mul (k m : ℕ) :
    encodeBinaryNat (2 ^ k * m) =
      if m = 0 then [] else List.replicate k false ++ encodeBinaryNat m := by
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]; induction k with
    | zero => simp
    | succ k ih =>
      have hpos : 2 ^ (k + 1) * m ≠ 0 := Nat.mul_ne_zero (by positivity) hm
      rw [encodeBinaryNat_eq_cons_of_ne _ hpos, show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by ring,
        show 2 * (2 ^ k * m) % 2 = 0 by omega, show 2 * (2 ^ k * m) / 2 = 2 ^ k * m by omega,
        List.replicate_succ, List.cons_append, ih]; rfl

/-- Computing `encodeBinaryNat (2 ^ p.1 * p.2)` from `(p.1, p.2)` in unary is computable in
polynomial time. -/
theorem computableInPolyTime_encodeBinaryPowTwoMul :
    ComputableInPolyTime (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
      (fun p : ℕ × ℕ ↦ encodeBinaryNat (2 ^ p.1 * p.2)) := by
  let enc := encodeProdList unaryUnit unaryUnit
  have hm0 := (psnd (ea := unaryUnit).prodMk (pconst (ea := enc) 0)).comp
    computableInPolyTime_eq_unary
  have hzeros := (pfst (eb := unaryUnit).prodMk (pconst (ea := enc) false)).comp
    computableInPolyTime_list_replicate
  have hbits := psnd (ea := unaryUnit).comp computableInPolyTime_encodeBinaryNat
  exact (ComputableInPolyTime.ite hm0 (pconst (ea := enc) [])
    ((hzeros.prodMk hbits).comp computableInPolyTime_list_append)).of_eq fun ⟨k, m⟩ ↦ by
      rw [encodeBinaryNat_pow_two_mul]; by_cases h : m = 0 <;> simp [h]

/-- Prefix-free 2-bit pair wrapper turning `encodeBinaryNat d` into `encodeBinaryNatList [d]`. -/
def wrapBinaryNatBits (bs : List Bool) : List Bool :=
  bs.flatMap (fun b ↦ [true, b]) ++ [false, false]

/-- Definitional equality for `wrapBinaryNatBits`. -/
lemma wrapBinaryNatBits_def (bs : List Bool) :
    wrapBinaryNatBits bs = bs.flatMap (fun b ↦ [true, b]) ++ [false, false] := rfl

@[simp, grind =] lemma wrapBinaryNatBits_encodeBinaryNat (d : ℕ) :
    wrapBinaryNatBits (encodeBinaryNat d) = encodeBinaryNatList [d] := by
  simp [wrapBinaryNatBits_def]

/-- `wrapBinaryNatBits` is computable in polynomial time on `List Bool`. -/
theorem computableInPolyTime_wrapBinaryNatBits :
    ComputableInPolyTime (id : List Bool → List Bool)
      (id : List Bool → List Bool) wrapBinaryNatBits := by
  have hpair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ [true, p.1.getD p.2 false]) :=
    ((pconst true).prodMk (computableInPolyTime_list_getD.comp
      computableInPolyTime_list_encodeBool_to_list)).comp computableInPolyTime_list_cons
  have hbody := (computableInPolyTime_length (id : List Bool → List Bool)).build_flatMap_bool hpair
  refine ((hbody.prodMk (pconst [false, false])).comp computableInPolyTime_list_append).of_eq
    fun bs ↦ ?_
  dsimp only [Function.comp_apply, id_eq]; rw [wrapBinaryNatBits_def, range_flatMap_pair_true]

/-- Building `encodeBinaryRat (q x)` in polynomial time from polynomial-time sign bit,
numerator magnitude bits `encodeBinaryNat (q x).num.natAbs`, and denominator bits
`encodeBinaryNat (q x).den`. -/
theorem computableInPolyTime_encodeBinaryRat_of_parts {α αΓ : Type} {ea : α → List αΓ}
    (q : α → ℚ) (isNeg : α → Bool) (numBits denBits : α → List Bool)
    (hneg : ComputableInPolyTime ea encodeBool isNeg)
    (hnum : ComputableInPolyTime ea (id : List Bool → List Bool) numBits)
    (hden : ComputableInPolyTime ea (id : List Bool → List Bool) denBits)
    (hspec_neg : ∀ x, isNeg x = decide (q x < 0))
    (hspec_num : ∀ x, numBits x = encodeBinaryNat (q x).num.natAbs)
    (hspec_den : ∀ x, denBits x = encodeBinaryNat (q x).den) :
    ComputableInPolyTime ea encodeBinaryRat q := by
  rcases computableInPolyTime_iff.mp hneg with ⟨M⟩
  let _ := M.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ M.inputAlphabet
  have hsgn := ComputableInPolyTime.ite hneg
    (pconst (ea := ea) (eb := (id : List Bool → List Bool)) [true, true, false, false])
    (pconst (ea := ea) (eb := (id : List Bool → List Bool)) [false, false])
  have hw_num := hnum.comp computableInPolyTime_wrapBinaryNatBits
  have hw_den := hden.comp computableInPolyTime_wrapBinaryNatBits
  refine ((((hsgn.prodMk hw_num).comp computableInPolyTime_list_append).prodMk hw_den).comp
    computableInPolyTime_list_append).of_encode_eq fun x ↦ ?_
  dsimp only [Function.comp_apply]
  rw [hspec_neg x, hspec_num x, hspec_den x, wrapBinaryNatBits_encodeBinaryNat,
    wrapBinaryNatBits_encodeBinaryNat, encodeBinaryRat_def, ratTriple_def]
  cases decide (q x < 0) <;> simp [encodeBinaryNat_def, Nat.one_bits, List.append_assoc]

/-- Building `encodeBinaryRat` for a signed integer `if isNeg x then -(mag x : ℚ) else (mag x : ℚ)`
from `isNeg x` and `encodeBinaryNat (mag x)` in polynomial time. -/
theorem computableInPolyTime_encodeBinaryRat_int {α αΓ : Type} {ea : α → List αΓ}
    (isNeg : α → Bool) (mag : α → ℕ) (hneg : ComputableInPolyTime ea encodeBool isNeg)
    (hmag : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeBinaryNat (mag x))) :
    ComputableInPolyTime ea encodeBinaryRat
      (fun x ↦ if isNeg x then -(mag x : ℚ) else (mag x : ℚ)) := by
  rcases computableInPolyTime_iff.mp hneg with ⟨M⟩
  let _ := M.tm.Γk₀Fin; let _ : Fintype αΓ := Fintype.ofEquiv _ M.inputAlphabet
  have hnonempty : ComputableInPolyTime ea encodeBool (fun x ↦ decide (mag x ≠ 0)) :=
    ((hmag.comp (computableInPolyTime_map (fun _ : Bool ↦ true))).comp
      computableInPolyTime_list_headD).of_eq fun x ↦ by
        dsimp only [Function.comp_apply]
        by_cases hm : mag x = 0 <;>
          [simp [hm]; (rw [encodeBinaryNat_eq_cons_of_ne _ hm]; simp [hm])]
  refine computableInPolyTime_encodeBinaryRat_of_parts
    (fun x ↦ if isNeg x then -(mag x : ℚ) else (mag x : ℚ))
    (fun x ↦ isNeg x && decide (mag x ≠ 0)) (fun x ↦ encodeBinaryNat (mag x)) (fun _ ↦ [true])
    (hneg.and hnonempty) hmag (pconst (ea := ea) (eb := (id : List Bool → List Bool)) [true])
    (fun x ↦ ?_) (fun x ↦ by cases isNeg x <;> simp)
    (fun x ↦ by cases isNeg x <;> simp [encodeBinaryNat_def, Nat.one_bits])
  cases isNeg x
  · simp [Nat.cast_nonneg (mag x)]
  · by_cases hm : mag x = 0
    · simp [hm]
    · simp [hm, neg_lt_zero.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm) : (0 : ℚ) < mag x)]

/-! #### Pair-Block Delimiter Counting & Extraction on `encodeBinaryNatList` -/

/-- Number of `[false, false]` delimiter pairs occurring strictly before pair-index `r` in `L`. -/
def delimBefore (L : List Bool) (r : ℕ) : ℕ :=
  ((List.range r).filter fun q ↦ !(L.getD (2 * q) false)).length

/-- Number of `[false, false]` delimiter pairs in a pair-encoded bit-list `L`. -/
def natListLenBits (L : List Bool) : ℕ := delimBefore L (L.length / 2)

/-- Extracts the `t`-th pair-encoded natural number block (`encodeBinaryNatList [ds[t]]`) from
`L = encodeBinaryNatList ds`. -/
def extractNatEntryBits (L : List Bool) (t : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun r ↦
    if decide (delimBefore L r = t) then [L.getD (2 * r) false, L.getD (2 * r + 1) false] else []

private lemma list_range_add_eq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma pair_block_cons (d : ℕ) (ds : List ℕ) :
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    let L' := encodeBinaryNatList ds
    L.length / 2 = m + 1 + L'.length / 2 ∧
    (∀ p < m, L.getD (2 * p) false = true ∧
      L.getD (2 * p + 1) false = (encodeBinaryNat d).getD p false) ∧
    L.getD (2 * m) false = false ∧ L.getD (2 * m + 1) false = false ∧
    (∀ q, L.getD (2 * (m + 1 + q)) false = L'.getD (2 * q) false ∧
      L.getD (2 * (m + 1 + q) + 1) false = L'.getD (2 * q + 1) false) := by
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hev : ∀ l, (encodeBinaryNatList l).length % 2 = 0 := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih =>
      rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  have haux : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  have hev_ds := hev ds
  let R := [false, false] ++ encodeBinaryNatList ds
  refine ⟨?_, ?_, ?_, ?_, fun q ↦ ⟨?_, ?_⟩⟩
  · rw [encodeBinaryNatList_cons, List.length_append, List.length_append, hfm]; simp; omega
  · intro p hp
    rw [encodeBinaryNatList_cons, List.append_assoc]; exact (haux (encodeBinaryNat d) R p).1 hp
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa [R] using (haux (encodeBinaryNat d) R 0).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    simpa [R] using (haux (encodeBinaryNat d) R 1).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have hidx : 2 * ((encodeBinaryNat d).length + 1 + q) =
        2 * (encodeBinaryNat d).length + (2 * q + 2) := by omega
    simpa [R, hidx] using (haux (encodeBinaryNat d) R (2 * q + 2)).2
  · rw [encodeBinaryNatList_cons, List.append_assoc]
    have hidx : 2 * ((encodeBinaryNat d).length + 1 + q) + 1 =
        2 * (encodeBinaryNat d).length + (2 * q + 3) := by omega
    simpa [R, hidx] using (haux (encodeBinaryNat d) R (2 * q + 3)).2

private lemma delimBefore_cons (d : ℕ) (ds : List ℕ) :
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds)
    (∀ r ≤ m, delimBefore L r = 0) ∧
    (∀ q, delimBefore L (m + 1 + q) = 1 + delimBefore (encodeBinaryNatList ds) q) := by
  obtain ⟨_, hdata, hd0, _, hshift⟩ := pair_block_cons d ds
  let m := (encodeBinaryNat d).length; let L := encodeBinaryNatList (d :: ds)
  have h0 : ∀ r ≤ m, delimBefore L r = 0 := fun r hr ↦ by
    change ((List.range r).filter fun p ↦ !(L.getD (2 * p) false)).length = 0
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp; rw [List.mem_range] at hp; rw [(hdata p (by omega)).1]; simp
  refine ⟨h0, fun q ↦ ?_⟩
  change ((List.range (m + 1 + q)).filter fun p ↦ !(L.getD (2 * p) false)).length = _
  rw [show m + 1 + q = (m + 1) + q by omega, list_range_add_eq (m + 1) q,
    List.filter_append, List.length_append, List.range_succ, List.filter_append, List.length_append]
  have hm0 : ((List.range m).filter (fun p ↦ !(L.getD (2 * p) false))).length = 0 := h0 m le_rfl
  have hm1 : ([m].filter (fun p ↦ !(L.getD (2 * p) false))).length = 1 := by
    rw [List.filter_cons, List.filter_nil, hd0]; rfl
  rw [hm0, hm1, zero_add, List.filter_map, List.length_map]; congr 1
  have hfn : ((fun p ↦ !(L.getD (2 * p) false)) ∘ (m + 1 + ·)) =
      (fun p ↦ !((encodeBinaryNatList ds).getD (2 * p) false)) := by
    funext p; dsimp only [Function.comp_apply]; rw [(hshift p).1]
  rw [hfn]; rfl

/-- `natListLenBits` recovers `ds.length` from `encodeBinaryNatList ds`. -/
@[simp, grind =] theorem natListLenBits_encodeBinaryNatList (ds : List ℕ) :
    natListLenBits (encodeBinaryNatList ds) = ds.length := by
  induction ds with
  | nil => simp [natListLenBits, delimBefore]
  | cons d ds ih =>
    obtain ⟨hhalf, _⟩ := pair_block_cons d ds; obtain ⟨_, hdel⟩ := delimBefore_cons d ds
    simp only [natListLenBits] at ih ⊢; rw [hhalf, hdel, ih, List.length_cons]; omega

/-- `extractNatEntryBits` recovers `encodeBinaryNatList [ds[t]]` for `t < ds.length`. -/
theorem extractNatEntryBits_encodeBinaryNatList (ds : List ℕ) (t : ℕ) (ht : t < ds.length) :
    extractNatEntryBits (encodeBinaryNatList ds) t = encodeBinaryNatList [ds[t]] := by
  induction ds generalizing t with
  | nil => simp at ht
  | cons d ds ih =>
    obtain ⟨hhalf, hdata, hd0, hd1, hshift⟩ := pair_block_cons d ds
    obtain ⟨hdel0, hdelS⟩ := delimBefore_cons d ds
    let m := (encodeBinaryNat d).length
    let L := encodeBinaryNatList (d :: ds); let L' := encodeBinaryNatList ds
    change (List.range (L.length / 2)).flatMap (fun r ↦
      if decide (delimBefore L r = t) then [L.getD (2 * r) false, L.getD (2 * r + 1) false]
      else []) = _
    rw [hhalf, show m + 1 + L'.length / 2 = (m + 1) + L'.length / 2 by omega,
      list_range_add_eq (m + 1) (L'.length / 2), List.flatMap_append]
    cases t with
    | zero =>
      have hright : ((List.range (L'.length / 2)).map (m + 1 + ·)).flatMap (fun r ↦
          if decide (delimBefore L r = 0) then [L.getD (2 * r) false, L.getD (2 * r + 1) false]
          else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro r hr; rcases List.mem_map.mp hr with ⟨q, _, rfl⟩
        have hpos : delimBefore L (m + 1 + q) ≠ 0 := by rw [hdelS q]; omega
        simp [hpos]
      rw [hright, List.append_nil, List.range_succ, List.flatMap_append, List.flatMap_singleton,
        ite_eq_left (by rw [hdel0 m le_rfl]; rfl), hd0, hd1]
      have hleft : (List.range m).flatMap (fun r ↦
          if decide (delimBefore L r = 0) then [L.getD (2 * r) false, L.getD (2 * r + 1) false]
          else []) = (encodeBinaryNat d).flatMap (fun b ↦ [true, b]) := by
        refine (List.flatMap_congr fun r hr ↦ ?_).trans
          (range_flatMap_pair_true (encodeBinaryNat d))
        rw [List.mem_range] at hr
        rw [ite_eq_left (by rw [hdel0 r hr.le]; rfl), (hdata r hr).1, (hdata r hr).2]
      rw [hleft]; simp
    | succ t' =>
      have hleft : (List.range (m + 1)).flatMap (fun r ↦
          if decide (delimBefore L r = t' + 1) then
            [L.getD (2 * r) false, L.getD (2 * r + 1) false] else []) = [] := by
        rw [List.flatMap_eq_nil_iff]; intro r hr; rw [List.mem_range] at hr
        rw [hdel0 r (by omega)]; simp
      rw [hleft, List.nil_append, List.flatMap_map]
      have hright : (List.range (L'.length / 2)).flatMap (fun q ↦
          if decide (delimBefore L (m + 1 + q) = t' + 1) then
            [L.getD (2 * (m + 1 + q)) false, L.getD (2 * (m + 1 + q) + 1) false] else []) =
          extractNatEntryBits L' t' := List.flatMap_congr fun q _ ↦ by
        rw [hdelS q, (hshift q).1, (hshift q).2,
          show decide (1 + delimBefore L' q = t' + 1) = decide (delimBefore L' q = t') by
            simp [decide_eq_decide]; omega]
      rw [hright]; exact ih t' (by simpa using ht)

private lemma computableInPolyTime_delimBefore :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) unaryUnit
      (fun p : List Bool × ℕ ↦ delimBefore p.1 p.2) :=
  psnd.count_lt ((((pfst.comp pfst).prodMk
    (((pconst 2).prodMk psnd).comp computableInPolyTime_mul_unary)).comp
      computableInPolyTime_list_getD).not)

/-- `natListLenBits` is computable in polynomial time into `unaryUnit`. -/
theorem computableInPolyTime_natListLenBits :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit natListLenBits :=
  ((computableInPolyTime_id (id : List Bool → List Bool)).prodMk
    (((computableInPolyTime_length (id : List Bool → List Bool)).prodMk (pconst 2)).comp
      computableInPolyTime_div_unary)).comp computableInPolyTime_delimBefore

/-- `extractNatEntryBits` is computable in polynomial time. -/
theorem computableInPolyTime_extractNatEntryBits :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ extractNatEntryBits p.1 p.2) := by
  let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
  let enc2 := encodeProdList enc unaryUnit
  have hhalf := ((pfst (eb := unaryUnit).comp
    (computableInPolyTime_length (id : List Bool → List Bool))).prodMk
      (pconst (ea := enc) 2)).comp computableInPolyTime_div_unary
  have hL : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hcond := (((hL.prodMk psnd).comp computableInPolyTime_delimBefore).prodMk
    (pfst.comp psnd)).comp computableInPolyTime_eq_unary
  have h2r := ((pconst (ea := enc2) 2).prodMk psnd).comp computableInPolyTime_mul_unary
  have hb0 := (hL.prodMk h2r).comp computableInPolyTime_list_getD
  have hb1 := (hL.prodMk (h2r.comp computableInPolyTime_succ_unary)).comp
    computableInPolyTime_list_getD
  have hpair := (hb0.prodMk (hb1.comp computableInPolyTime_list_encodeBool_to_list)).comp
    computableInPolyTime_list_cons
  exact hhalf.build_flatMap_bool (ComputableInPolyTime.ite hcond hpair (pconst (ea := enc2) []))

/-- Extracting the dimension `v.1` of `v : RatVec` in unary is computable in polynomial time. -/
theorem computableInPolyTime_ratVec_dim :
    ComputableInPolyTime encodeRatVec unaryUnit (fun v ↦ v.1) := by
  let enc0 := (id : List Bool → List Bool)
  have hlen := (((computableInPolyTime_natListLenBits.prodMk (pconst (ea := enc0) 1)).comp
    computableInPolyTime_sub_unary).prodMk (pconst (ea := enc0) 3)).comp
      computableInPolyTime_div_unary
  refine ((computableInPolyTime_id enc0).reencode (ea := encodeRatVec) (eb := enc0)
    (f := encodeRatVec) (fun _ ↦ rfl) |>.comp hlen).of_eq fun v ↦ ?_
  dsimp only [Function.comp_apply]; rw [encodeRatVec_def, natListLenBits_encodeBinaryNatList]
  have hfl : ((List.finRange v.1).flatMap fun i ↦ ratTriple (v.2 i)).length = v.1 * 3 := by
    rw [List.length_flatMap]; simp [List.map_const']
  simp only [List.length_cons, hfl]; omega

/-- Indexed coordinate read `(v, i) ↦ if h : i < v.1 then v.2 ⟨i, h⟩ else 0` is computable in
polynomial time from `(encodeRatVec, unaryUnit)` into `encodeBinaryRat`. -/
theorem computableInPolyTime_ratVec_entry :
    ComputableInPolyTime (encodeProdList encodeRatVec unaryUnit) encodeBinaryRat
      (fun p : RatVec × ℕ ↦ if h : p.2 < p.1.1 then p.1.2 ⟨p.2, h⟩ else 0) := by
  let enc := encodeProdList encodeRatVec unaryUnit
  have hv_bits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : RatVec × ℕ ↦ encodeRatVec p.1) :=
    pfst.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hin := (psnd.prodMk (pfst.comp computableInPolyTime_ratVec_dim)).comp
    computableInPolyTime_lt_unary
  have h3i := ((pconst (ea := enc) 3).prodMk psnd).comp computableInPolyTime_mul_unary
  have he (c : ℕ) := (hv_bits.prodMk (((pconst (ea := enc) c).prodMk h3i).comp
    computableInPolyTime_add_unary)).comp computableInPolyTime_extractNatEntryBits
  have htriple := (((he 1).prodMk (he 2)).comp computableInPolyTime_list_append).prodMk (he 3)
    |>.comp computableInPolyTime_list_append
  refine (ComputableInPolyTime.ite hin htriple
    (pconst (ea := enc) (encodeBinaryRat 0))).of_encode_eq fun ⟨v, i⟩ ↦ ?_
  by_cases hlt : i < v.1
  · let tail := (List.finRange v.1).flatMap fun j ↦ ratTriple (v.2 j)
    have hsplit : List.finRange v.1 =
        (List.finRange v.1).take i ++ ⟨i, hlt⟩ :: (List.finRange v.1).drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i (List.finRange v.1)]
      congr 1; rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp
    have hpre_len :
        (((List.finRange v.1).take i).flatMap fun j ↦ ratTriple (v.2 j)).length = i * 3 := by
      rw [List.length_flatMap]; simp [List.map_const', Nat.min_eq_left hlt.le]
    have htail_eq : tail = (((List.finRange v.1).take i).flatMap fun j ↦ ratTriple (v.2 j)) ++
        (ratTriple (v.2 ⟨i, hlt⟩) ++
          (((List.finRange v.1).drop (i + 1)).flatMap fun j ↦ ratTriple (v.2 j))) := by
      simp only [tail]; conv_lhs => rw [hsplit]
      simp [List.flatMap_append]
    have htail_len : tail.length = v.1 * 3 := by rw [List.length_flatMap]; simp [List.map_const']
    have hget (c : ℕ) (hc1 : 1 ≤ c) (hc3 : c ≤ 3) :
        (v.1 :: tail)[c + 3 * i]'(by simp [htail_len]; omega) =
          (ratTriple (v.2 ⟨i, hlt⟩)).getD (c - 1) 0 := by
      rw [← Option.some_inj, ← List.getElem?_eq_getElem,
        show c + 3 * i = (3 * i + (c - 1)) + 1 by omega,
        List.getElem?_cons_succ, htail_eq, List.getElem?_append_right (by rw [hpre_len]; omega),
        hpre_len, show 3 * i + (c - 1) - i * 3 = c - 1 by omega,
        List.getElem?_append_left (by simp; omega),
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
    simp only [hlt, decide_true, ↓reduceDIte, ↓reduceIte, Function.comp_apply]
    rw [encodeRatVec_def,
      extractNatEntryBits_encodeBinaryNatList (v.1 :: tail) (1 + 3 * i)
        (by simp [htail_len]; omega),
      extractNatEntryBits_encodeBinaryNatList (v.1 :: tail) (2 + 3 * i)
        (by simp [htail_len]; omega),
      extractNatEntryBits_encodeBinaryNatList (v.1 :: tail) (3 + 3 * i)
        (by simp [htail_len]; omega),
      hget 1 (by decide) (by decide), hget 2 (by decide) (by decide),
      hget 3 (by decide) (by decide), ← encodeBinaryNatList_append, ← encodeBinaryNatList_append]
    simp [encodeBinaryRat_def, ratTriple_def]
  · simp [hlt]

/-- Extracting the first `m` coordinate sign flags `decide (0 ≤ v.2 i)` (padded with `false` out
of bounds) from `(v, m) : RatVec × ℕ` is computable in polynomial time. -/
theorem computableInPolyTime_ratVec_signList :
    ComputableInPolyTime (encodeProdList encodeRatVec unaryUnit) (id : List Bool → List Bool)
      (fun p : RatVec × ℕ ↦
        (List.range p.2).map fun i ↦
          if h : i < p.1.1 then decide (0 ≤ p.1.2 ⟨i, h⟩) else false) := by
  let enc := encodeProdList encodeRatVec unaryUnit; let enc2 := encodeProdList enc unaryUnit
  have hdim : ComputableInPolyTime enc2 unaryUnit (fun q : (RatVec × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_ratVec_dim
  have hin := (psnd.prodMk hdim).comp computableInPolyTime_lt_unary
  have hentry_bits : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (RatVec × ℕ) × ℕ ↦
        encodeBinaryRat (if h : q.2 < q.1.1.1 then q.1.1.2 ⟨q.2, h⟩ else 0)) :=
    (((pfst.comp pfst).prodMk psnd).comp computableInPolyTime_ratVec_entry).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hsgn := (hentry_bits.comp computableInPolyTime_list_headD).not
  refine (psnd.build_bool_list (ComputableInPolyTime.ite hin hsgn
    (pconst (ea := enc2) false))).of_eq fun ⟨v, m⟩ ↦ List.map_congr_left fun i _ ↦ ?_
  by_cases hlt : i < v.1
  · simp only [hlt, decide_true, ↓reduceIte, ↓reduceDIte, Function.comp_apply, encodeBinaryRat_def,
      ratTriple_def]
    cases hneg : decide (v.2 ⟨i, hlt⟩ < 0)
    · simp [not_lt.mp (decide_eq_false_iff_not.mp hneg)]
    · simp [not_le.mpr (of_decide_eq_true hneg), encodeBinaryNat_def, Nat.one_bits]
  · simp [hlt]

/-- Extracting a slice `(List.range len).map (fun j ↦ v[start + j])` (padded with `0 : ℚ` out of
bounds) from `(v, (start, len))` is computable in polynomial time into `encodeBinaryRatList`. -/
theorem computableInPolyTime_ratVec_slice :
    ComputableInPolyTime (encodeProdList encodeRatVec (encodeProdList unaryUnit unaryUnit))
      encodeBinaryRatList
      (fun p : RatVec × (ℕ × ℕ) ↦
        (List.range p.2.2).map fun j ↦
          if h : p.2.1 + j < p.1.1 then p.1.2 ⟨p.2.1 + j, h⟩ else 0) := by
  let enc := encodeProdList encodeRatVec (encodeProdList unaryUnit unaryUnit)
  let enc2 := encodeProdList enc unaryUnit
  have hidx : ComputableInPolyTime enc2 unaryUnit
      (fun q : (RatVec × (ℕ × ℕ)) × ℕ ↦ q.1.2.1 + q.2) :=
    (((pfst.comp psnd).comp pfst).prodMk psnd).comp computableInPolyTime_add_unary
  have hchunk := (((pfst.comp pfst).prodMk hidx).comp computableInPolyTime_ratVec_entry).comp
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  refine ((psnd (ea := encodeRatVec).comp psnd).build_flatMap_bool hchunk).of_encode_eq
    fun ⟨v, start, len⟩ ↦ ?_
  have hfl_rat : ∀ l : List ℚ, encodeBinaryRatList l = l.flatMap encodeBinaryRat := fun l ↦ by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [encodeBinaryRatList_cons, List.flatMap_cons, ih]
  rw [hfl_rat, List.flatMap_map]; rfl

/-- Taking the first `m` coordinates of `v : RatVec` (padded with `0 : ℚ` when `m > v.1`) as a
`RatVec` of dimension `m` is computable in polynomial time. -/
theorem computableInPolyTime_ratVec_take :
    ComputableInPolyTime (encodeProdList encodeRatVec unaryUnit) encodeRatVec
      (fun p : RatVec × ℕ ↦
        ⟨p.2, fun j : Fin p.2 ↦ if h : j.val < p.1.1 then p.1.2 ⟨j.val, h⟩ else 0⟩) := by
  let enc := encodeProdList encodeRatVec unaryUnit
  have hhead : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : RatVec × ℕ ↦ encodeBinaryNatList [p.2]) :=
    ((psnd.comp computableInPolyTime_encodeBinaryNat).comp
      computableInPolyTime_wrapBinaryNatBits).of_eq fun ⟨_, m⟩ ↦ wrapBinaryNatBits_encodeBinaryNat m
  have hbody : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : RatVec × ℕ ↦ encodeBinaryRatList ((List.range p.2).map fun j ↦
        if h : j < p.1.1 then p.1.2 ⟨j, h⟩ else 0)) :=
    (((pfst.prodMk ((pconst (ea := enc) 0).prodMk psnd)).comp
      computableInPolyTime_ratVec_slice).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode
        (ea := encodeBinaryRatList) (eb := id) (f := encodeBinaryRatList)
        fun _ ↦ rfl)).of_eq fun ⟨_, _⟩ ↦ by simp
  refine ((hhead.prodMk hbody).comp computableInPolyTime_list_append).of_encode_eq fun ⟨v, m⟩ ↦ ?_
  rw [encodeRatVec_eq_append]; dsimp only [Function.comp_apply]; congr 2
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp only [List.length_map, List.length_finRange] at hj; simp

end Computability

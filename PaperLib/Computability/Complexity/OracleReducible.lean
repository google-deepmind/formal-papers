module

public import PaperLib.Computability.Complexity.OracleReduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Binary Division and Single-Query `#P` Oracle Reductions

Extends `PaperLib.Computability.Complexity.OracleReduction` with polynomial-time computability of
binary power-of-two right-shifts (`divPowTwo_binary`), power-of-two remainders (`modPowTwo_binary`),
and simultaneous quotient-remainder long division (`divMod_binary`) under
`Computability.encodeBinaryNat`, together with a `#P`-specialized single-query Turing reduction
combinator `Computability.PolyTimeTuringReducibleFun.of_poly_map_post_of_inSharpP` delegating to
`Computability.PolyTimeTuringReducibleFun.of_singleQuery`.

## Main declarations

- `Computability.computableInPolyTime_divPowTwo_binary`,
  `Computability.computableInPolyTime_modPowTwo_binary`: polynomial-time binary division and
  remainder by `2 ^ k`.
- `Computability.computableInPolyTime_divMod_binary`: polynomial-time simultaneous binary
  quotient-remainder long division on `encodeBinaryNat × encodeBinaryNat`.
- `Computability.PolyTimeTuringReducibleFun.of_poly_map_post_of_inSharpP`: single-query
  polynomial-time Turing reduction combinator for targets in `InSharpP`.
-/

public section

namespace Computability

/-! ### Section 1: Polynomial-Time Binary Power-of-Two Shifts and Long Division -/

section DivModHelpers

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma reencode_target {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → β} {g : α → List βΓ}
    (hg : ComputableInPolyTime ea (id : List βΓ → List βΓ) g)
    (heq : ∀ x, eb (f x) = g x) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩

private lemma encBinPoly :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma natOfBitsPoly :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBinaryNat natOfBits :=
  computableInPolyTime_stripTrailingFalse.reencode fun L ↦
    (stripTrailingFalse_eq_encodeBinaryNat L).symm

private lemma encodeBinaryNat_eq_cons' (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]; rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]
    rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]
    rfl

private lemma tail_encodeBinaryNat (n : ℕ) :
    (encodeBinaryNat n).tail = encodeBinaryNat (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [encodeBinaryNat_def]
  · rw [encodeBinaryNat_eq_cons' n hn]; rfl

private lemma getD_encodeBinaryNat (n k : ℕ) :
    (encodeBinaryNat n).getD k false = decide ((n / 2 ^ k) % 2 = 1) := by
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_def]
    · rw [encodeBinaryNat_eq_cons' n hn]; simp
  | succ k ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp [encodeBinaryNat_def]
    · rw [encodeBinaryNat_eq_cons' n hn, List.getD_cons_succ, ih (n / 2),
        Nat.div_div_eq_div_mul, pow_succ']

private lemma encodeBinaryNat_length_le_of_lt' :
    ∀ {k n : ℕ}, n < 2 ^ k → (encodeBinaryNat n).length ≤ k
  | 0, n, h => by
    simp only [pow_zero] at h
    have hn : n = 0 := by omega
    subst hn
    simp
  | k + 1, 0, _ => by simp
  | k + 1, n + 1, h => by
    rw [encodeBinaryNat_eq_cons' (n + 1) (Nat.succ_ne_zero n), List.length_cons]
    exact Nat.succ_le_succ (encodeBinaryNat_length_le_of_lt' (by rw [pow_succ'] at h; omega))

private lemma natOfBits_take_encodeBinaryNat (n k : ℕ) :
    natOfBits ((List.range k).map fun i ↦ (encodeBinaryNat n).getD i false) = n % 2 ^ k := by
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, natOfBits_append,
      List.length_map, List.length_range, ih, natOfBits_cons, natOfBits_nil, mul_zero, add_zero,
      getD_encodeBinaryNat]
    have hsplit : n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
      have hp : 0 < 2 ^ k := by positivity
      have hm1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hp
      have hm2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by decide)
      have hrem_lt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ (k + 1) := by
        rw [pow_succ]; nlinarith
      have hn_eq : n = 2 ^ (k + 1) * ((n / 2 ^ k) / 2) +
          (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
        have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
        have h2 : n / 2 ^ k = 2 * ((n / 2 ^ k) / 2) + (n / 2 ^ k) % 2 :=
          (Nat.div_add_mod (n / 2 ^ k) 2).symm
        conv_lhs => rw [h1, h2]
        rw [pow_succ]; ring
      conv_lhs => rw [hn_eq, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hrem_lt
    rw [hsplit]
    by_cases hodd : (n / 2 ^ k) % 2 = 1
    · simp [hodd]
    · have hev : (n / 2 ^ k) % 2 = 0 := by omega
      simp [hev]

end DivModHelpers

/-- Binary right-shift `(n, k) ↦ n / 2 ^ k` (`encodeBinaryNat × unaryUnit → encodeBinaryNat`) is
computable in polynomial time. -/
theorem computableInPolyTime_divPowTwo_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 / 2 ^ p.2) := by
  let enc := encodeProdList encodeBinaryNat unaryUnit
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun q ↦ q.2.tail
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) id) id step :=
    psnd.comp computableInPolyTime_list_tail
  have hinv : ∀ (n k j : ℕ), iterUnary step (encodeBinaryNat ∘ Prod.fst) (n, k) j =
      encodeBinaryNat (n / 2 ^ j) := fun n k j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iterUnary_succ]; dsimp only [step]; rw [ih, tail_encodeBinaryNat,
        Nat.div_div_eq_div_mul, pow_succ]
  have hiter := psnd.iterate_unary (pfst.comp encBinPoly) hstep Polynomial.X
    fun ⟨n, k⟩ j _ ↦ by
      rw [hinv n k j, Polynomial.eval_X, length_encodeProdList]
      exact (encodeBinaryNat_length_le_of_lt' (Nat.lt_of_le_of_lt (Nat.div_le_self _ _)
        (by simpa using natOfBits_lt_two_pow (encodeBinaryNat n)))).trans (Nat.le_add_right _ _)
  exact reencode_target hiter fun ⟨n, k⟩ ↦ by simpa using (hinv n k k).symm

/-- Binary power-of-two remainder `(n, k) ↦ n % 2 ^ k`
(`encodeBinaryNat × unaryUnit → encodeBinaryNat`) is computable in polynomial time. -/
theorem computableInPolyTime_modPowTwo_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBinaryNat
      (fun p ↦ p.1 % 2 ^ p.2) := by
  have hbit : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat unaryUnit) unaryUnit) encodeBool
      (fun q : (ℕ × ℕ) × ℕ ↦ (encodeBinaryNat q.1.1).getD q.2 false) :=
    (((pfst.comp pfst).comp encBinPoly).prodMk psnd).comp computableInPolyTime_list_getD
  have hbits := psnd.build_bool_list hbit
  exact (hbits.comp natOfBitsPoly).of_eq fun ⟨n, k⟩ ↦ by
    dsimp only [Function.comp_apply]
    exact natOfBits_take_encodeBinaryNat n k

/-- Simultaneous binary Euclidean division `(a, b) ↦ (a / b, a % b)` (with `a / 0 = 0`,
`a % 0 = a`) under `encodeBinaryNat` is computable in polynomial time. -/
theorem computableInPolyTime_divMod_binary :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat)
      (encodeProdList encodeBinaryNat encodeBinaryNat) (fun p ↦ (p.1 / p.2, p.1 % p.2)) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let encS := encodeProdList (encodeProdList enc unaryUnit) (id : List Bool → List Bool)
  let N (a : ℕ) : ℕ := (encodeBinaryNat a).length
  let r1Fn : ((ℕ × ℕ) × ℕ) × List Bool → ℕ := fun w ↦
    natOfBits w.2 / 2 ^ N w.1.1.1 + natOfBits w.2 / 2 ^ N w.1.1.1 +
      if (encodeBinaryNat w.1.1.1).getD (N w.1.1.1 - 1 - w.1.2) false then 1 else 0
  let condFn : ((ℕ × ℕ) × ℕ) × List Bool → Bool := fun w ↦ decide (w.1.1.2 ≤ r1Fn w)
  let step : ((ℕ × ℕ) × ℕ) × List Bool → List Bool := fun w ↦
    let a := w.1.1.1; let b := w.1.1.2; let j := w.1.2
    let q := natOfBits w.2 % 2 ^ N a
    let r := natOfBits w.2 / 2 ^ N a
    let bit := (encodeBinaryNat a).getD (N a - 1 - j) false
    let r1 := r + r + (if bit then 1 else 0)
    let q' := q + q + (if b ≤ r1 then 1 else 0)
    let r' := if b ≤ r1 then r1 - b else r1
    encodeBinaryNat (q' + r' * 2 ^ N a)
  have hA : ComputableInPolyTime encS encodeBinaryNat (fun w ↦ w.1.1.1) :=
    pfst.comp (pfst.comp pfst)
  have hB : ComputableInPolyTime encS encodeBinaryNat (fun w ↦ w.1.1.2) :=
    pfst.comp (pfst.comp psnd)
  have hJ : ComputableInPolyTime encS unaryUnit (fun w ↦ w.1.2) := pfst.comp psnd
  have hN : ComputableInPolyTime encS unaryUnit (fun w ↦ N w.1.1.1) :=
    hA.comp computableInPolyTime_natBitLength_binary
  have hS : ComputableInPolyTime encS encodeBinaryNat (fun w ↦ natOfBits w.2) :=
    psnd.comp natOfBitsPoly
  have hq : ComputableInPolyTime encS encodeBinaryNat (fun w ↦ natOfBits w.2 % 2 ^ N w.1.1.1) :=
    (hS.prodMk hN).comp computableInPolyTime_modPowTwo_binary
  have hr : ComputableInPolyTime encS encodeBinaryNat (fun w ↦ natOfBits w.2 / 2 ^ N w.1.1.1) :=
    (hS.prodMk hN).comp computableInPolyTime_divPowTwo_binary
  have hidx : ComputableInPolyTime encS unaryUnit (fun w ↦ N w.1.1.1 - 1 - w.1.2) :=
    (((hN.prodMk (pconst 1)).comp computableInPolyTime_sub_unary).prodMk hJ).comp
      computableInPolyTime_sub_unary
  have hbit : ComputableInPolyTime encS encodeBool
      (fun w ↦ (encodeBinaryNat w.1.1.1).getD (N w.1.1.1 - 1 - w.1.2) false) :=
    ((hA.comp encBinPoly).prodMk hidx).comp computableInPolyTime_list_getD
  have hr1 : ComputableInPolyTime encS encodeBinaryNat r1Fn :=
    (((hr.prodMk hr).comp computableInPolyTime_add_binary).prodMk
      (ComputableInPolyTime.ite hbit (pconst 1) (pconst 0))).comp computableInPolyTime_add_binary
  have hcmp : ComputableInPolyTime encS encodeBool condFn :=
    (hB.prodMk hr1).comp computableInPolyTime_le_binary
  have hq' : ComputableInPolyTime encS encodeBinaryNat
      (fun w ↦ natOfBits w.2 % 2 ^ N w.1.1.1 + natOfBits w.2 % 2 ^ N w.1.1.1 +
        if condFn w = true then 1 else 0) :=
    (((hq.prodMk hq).comp computableInPolyTime_add_binary).prodMk
      (ComputableInPolyTime.ite hcmp (pconst 1) (pconst 0))).comp computableInPolyTime_add_binary
  have hr' : ComputableInPolyTime encS encodeBinaryNat
      (fun w ↦ if condFn w = true then r1Fn w - w.1.1.2 else r1Fn w) :=
    ComputableInPolyTime.ite hcmp ((hr1.prodMk hB).comp computableInPolyTime_sub_binary) hr1
  have hstep : ComputableInPolyTime encS id step :=
    (((hq'.prodMk ((hr'.prodMk hN).comp computableInPolyTime_shiftLeft_binary)).comp
      computableInPolyTime_add_binary).comp encBinPoly).of_eq fun w ↦ by
        simp [step, condFn, r1Fn]
  have hbound : ComputableInPolyTime enc unaryUnit (fun p : ℕ × ℕ ↦ N p.1) :=
    pfst.comp computableInPolyTime_natBitLength_binary
  have hinv_bds : ∀ a b j, j ≤ N a → ∃ q r, q < 2 ^ j ∧ r < 2 ^ j ∧
      iterUnary step (fun _ ↦ []) (a, b) j = encodeBinaryNat (q + r * 2 ^ N a) := by
    intro a b j hj
    induction j with
    | zero => exact ⟨0, 0, by simp, by simp, by simp⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨q, r, hq_lt, hr_lt, hst⟩
      rw [iterUnary_succ, hst]; dsimp only [step]
      have hqN : q < 2 ^ N a := hq_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hv : natOfBits (encodeBinaryNat (q + r * 2 ^ N a)) = q + r * 2 ^ N a :=
        natOfBits_encodeBinaryNat _
      rw [hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hqN,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hqN, add_comm 0 r, add_zero]
      refine ⟨q + q + if b ≤ r + r + if (encodeBinaryNat a).getD (N a - 1 - j) false then 1 else 0
          then 1 else 0,
        if b ≤ r + r + if (encodeBinaryNat a).getD (N a - 1 - j) false then 1 else 0 then
          r + r + (if (encodeBinaryNat a).getD (N a - 1 - j) false then 1 else 0) - b
        else r + r + if (encodeBinaryNat a).getD (N a - 1 - j) false then 1 else 0, ?_, ?_, rfl⟩
      · split_ifs <;> rw [pow_succ] <;> omega
      · split_ifs <;> rw [pow_succ] <;> omega
  have hiter := hbound.iterate_unary (pconst []) hstep (Polynomial.C 2 * Polynomial.X)
    fun ⟨a, b⟩ j hj ↦ by
      rcases hinv_bds a b j hj with ⟨q, r, hq_lt, hr_lt, heq⟩
      rw [heq, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, length_encodeProdList]
      have hqN : q < 2 ^ N a := hq_lt.trans_le (Nat.pow_le_pow_right (by decide) hj)
      have hrN : r < 2 ^ N a := hr_lt.trans_le (Nat.pow_le_pow_right (by decide) hj)
      have hsum_lt : q + r * 2 ^ N a < 2 ^ (2 * N a) := by
        rw [show 2 * N a = N a + N a by omega, pow_add]
        nlinarith
      exact (encodeBinaryNat_length_le_of_lt' hsum_lt).trans (by change _ ≤ 2 * (N a + N b); omega)
  have hinv_div : ∀ a b, 0 < b → ∀ j ≤ N a,
      iterUnary step (fun _ ↦ []) (a, b) j =
        encodeBinaryNat ((a / 2 ^ (N a - j)) / b + ((a / 2 ^ (N a - j)) % b) * 2 ^ N a) := by
    intro a b hb j hj
    induction j with
    | zero =>
      have ha_lt : a < 2 ^ N a := by simpa [N] using natOfBits_lt_two_pow (encodeBinaryNat a)
      simp [Nat.div_eq_of_lt ha_lt]
    | succ j ih =>
      rw [iterUnary_succ, ih (by omega)]; dsimp only [step]
      set X := a / 2 ^ (N a - j)
      have ha_lt : a < 2 ^ N a := by simpa [N] using natOfBits_lt_two_pow (encodeBinaryNat a)
      have hq_lt : X / b < 2 ^ N a :=
        (Nat.div_le_self X b).trans_lt ((Nat.div_le_self a _).trans_lt ha_lt)
      have hv : natOfBits (encodeBinaryNat (X / b + (X % b) * 2 ^ N a)) =
          X / b + (X % b) * 2 ^ N a := natOfBits_encodeBinaryNat _
      rw [hv, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hq_lt, zero_add]
      set k := N a - 1 - j
      have hNj : N a - j = k + 1 := by omega
      have hNj1 : N a - (j + 1) = k := by omega
      rw [getD_encodeBinaryNat, hNj1]
      have hX_step : a / 2 ^ k = X + X + (if decide ((a / 2 ^ k) % 2 = 1) then 1 else 0) := by
        have hXeq : X = (a / 2 ^ k) / 2 := by
          dsimp only [X]; rw [hNj, pow_succ, ← Nat.div_div_eq_div_mul]
        rw [hXeq]
        by_cases hodd : (a / 2 ^ k) % 2 = 1
        · simp [hodd]; omega
        · have hev : (a / 2 ^ k) % 2 = 0 := by omega
          simp [hev]; omega
      set bit : ℕ := if decide ((a / 2 ^ k) % 2 = 1) then 1 else 0
      set r1 := X % b + X % b + bit
      have hdiv_mod : X = b * (X / b) + X % b := (Nat.div_add_mod X b).symm
      have hr_lt : X % b < b := Nat.mod_lt X hb
      have hr1_eq : a / 2 ^ k = b * (2 * (X / b)) + r1 := by
        dsimp only [r1]; linarith
      by_cases hle : b ≤ r1
      · have hbit_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
        have hr1_lt : r1 - b < b := by dsimp only [r1]; omega
        have hdecomp : a / 2 ^ k = b * (X / b + X / b + 1) + (r1 - b) := by
          dsimp only [r1] at *; rw [hr1_eq]; zify [hle]; ring
        have hqeq : (a / 2 ^ k) / b = X / b + X / b + 1 := by
          rw [hdecomp, Nat.mul_add_div hb, Nat.div_eq_of_lt hr1_lt, add_zero]
        have hreq : (a / 2 ^ k) % b = r1 - b := by
          rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
        rw [ite_eq_left hle, ite_eq_left hle, hqeq, hreq]
      · have hr1_lt : r1 < b := by omega
        have hdecomp : a / 2 ^ k = b * (X / b + X / b) + r1 := by
          rw [hr1_eq]; ring
        have hqeq : (a / 2 ^ k) / b = X / b + X / b := by
          rw [hdecomp, Nat.mul_add_div hb, Nat.div_eq_of_lt hr1_lt, add_zero]
        have hreq : (a / 2 ^ k) % b = r1 := by
          rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hr1_lt]
        rw [ite_eq_right hle, ite_eq_right hle, add_zero, hqeq, hreq]
  have hpacked := hiter.comp natOfBitsPoly
  have hQ_pos : ComputableInPolyTime enc encodeBinaryNat (fun p : ℕ × ℕ ↦
      natOfBits (iterUnary step (fun _ ↦ []) p (N p.1)) % 2 ^ N p.1) :=
    (hpacked.prodMk hbound).comp computableInPolyTime_modPowTwo_binary
  have hR_pos : ComputableInPolyTime enc encodeBinaryNat (fun p : ℕ × ℕ ↦
      natOfBits (iterUnary step (fun _ ↦ []) p (N p.1)) / 2 ^ N p.1) :=
    (hpacked.prodMk hbound).comp computableInPolyTime_divPowTwo_binary
  have hzero : ComputableInPolyTime enc encodeBool (fun p : ℕ × ℕ ↦ decide (p.2 = 0)) :=
    (psnd.prodMk (pconst 0)).comp computableInPolyTime_eq_binary
  have hQ := ComputableInPolyTime.ite hzero (pconst 0) hQ_pos
  have hR := ComputableInPolyTime.ite hzero pfst hR_pos
  refine (hQ.prodMk hR).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only
  by_cases hb0 : b = 0
  · simp [hb0]
  · have hb : 0 < b := Nat.pos_of_ne_zero hb0
    have ha_lt : a < 2 ^ N a := by simpa [N] using natOfBits_lt_two_pow (encodeBinaryNat a)
    have hq_lt : a / b < 2 ^ N a := (Nat.div_le_self a b).trans_lt ha_lt
    simp only [hb0, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hinv_div a b hb (N a) le_rfl, Nat.sub_self, pow_zero, Nat.div_one,
      natOfBits_encodeBinaryNat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hq_lt,
      Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hq_lt, zero_add]


/-! ### Section 2: Single-Query `#P` Oracle Reduction Combinator -/

/-- Single-query polynomial-time Turing reduction combinator for counting targets `h` in
`InSharpP eb`: if `eb` is injective, `red : α → β` and `post : α × ℕ → ℕ` are polynomial-time
computable, and `f x = post (x, h (red x))`, then `f` is polynomial-time Turing reducible to `h`.
-/
theorem PolyTimeTuringReducibleFun.of_poly_map_post_of_inSharpP
    {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} (heb : Function.Injective eb)
    {f : α → ℕ} {h : β → ℕ} (hh : InSharpP eb h)
    (red : α → β) (hred : ComputableInPolyTime ea eb red)
    (post : α × ℕ → ℕ)
    (hpost : ComputableInPolyTime (encodeProdList ea encodeBinaryNat) encodeBinaryNat post)
    (heq : ∀ x, f x = post (x, h (red x))) :
    PolyTimeTuringReducibleFun ea eb f h :=
  PolyTimeTuringReducibleFun.of_singleQuery heb hred hpost hh.length_encodeBinaryNat_le_poly heq

end Computability

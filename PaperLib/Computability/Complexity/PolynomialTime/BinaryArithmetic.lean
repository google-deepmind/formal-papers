module

public import PaperLib.Computability.Complexity.Partition
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Binary Natural-Number Arithmetic on Multi-Stack Turing Machines

Deterministic polynomial-time (`Computability.ComputableInPolyTime` on `Turing.FinTM2`) combinators
for natural numbers under the canonical least-significant-bit-first binary representation
`Computability.encodeBinaryNat`: column-carry binary synthesis, unary-to-binary conversion,
bit-length and bit-test extraction, bounded range summation and range suprema, order and equality
comparisons, addition, doubling, saturating subtraction, and multiplication.

## Main declarations

- **Column-carry synthesis and bit primitives**:
  `Computability.computableInPolyTime_binary_of_colSum`,
  `Computability.computableInPolyTime_unary_to_bin`,
  `Computability.computableInPolyTime_bitLen_bin`,
  `Computability.computableInPolyTime_testBit_bin`.
- **Bounded range aggregations**: `Computability.computableInPolyTime_sum_range_bin`,
  `Computability.computableInPolyTime_max_range_bin`.
- **Arithmetic and comparisons**: `Computability.computableInPolyTime_add_bin`,
  `Computability.computableInPolyTime_double_bin`, `Computability.computableInPolyTime_lt_bin`,
  `Computability.computableInPolyTime_le_bin`, `Computability.computableInPolyTime_eq_bin`,
  `Computability.computableInPolyTime_sub_bin`, `Computability.computableInPolyTime_mul_bin`.

## References

* Carolin Bauerhenne, Rainer Kolisch, Andreas S. Schulz, *Robust Appointment Scheduling with
  Waiting Time Guarantees*, arXiv:2402.12561 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

section ShortCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma cfst [Finite αΓ] [Finite βΓ] {γ γΓ : Type} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  (computableInPolyTime_fst ea eb).comp hf

private lemma csnd [Finite αΓ] [Finite βΓ] {γ γΓ : Type} {ec : γ → List γΓ} {f : β → γ}
    (hf : ComputableInPolyTime eb ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.2) :=
  (computableInPolyTime_snd ea eb).comp hf

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pmod2 [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % 2) :=
  (psub hf (pmul (pconst 2) (pdiv hf (pconst 2)))).of_eq fun _ ↦ by omega

private lemma of_raw_eq {f : α → List βΓ} {g : α → β}
    (hf : ComputableInPolyTime ea (id : List βΓ → List βΓ) f) (heq : ∀ x, eb (g x) = f x) :
    ComputableInPolyTime ea eb g :=
  let ⟨M⟩ := computableInPolyTime_iff.mp hf
  computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [heq a] using M.outputsFun a }⟩
end ShortCombinators

/-! ### Section 1: Binary Bit-Expansion Lemmas and Column-Carry Synthesis -/

private lemma bin_to_raw :
    ComputableInPolyTime encodeBinaryNat (id : List Bool → List Bool) encodeBinaryNat :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma bin_cons (n : ℕ) (hn : n ≠ 0) :
    encodeBinaryNat n = decide (n % 2 = 1) :: encodeBinaryNat (n / 2) := by
  rw [encodeBinaryNat_def, encodeBinaryNat_def]
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · rw [show 2 * k / 2 = k by omega, show (2 * k) % 2 = 0 by omega, Nat.bit0_bits k (by omega)]; rfl
  · rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega, Nat.bit1_bits k]; rfl

private lemma sum_bits_exact (n : ℕ) :
    ∑ j ∈ Finset.range (encodeBinaryNat n).length,
      (if (encodeBinaryNat n).getD j false then (1 : ℕ) else 0) * 2 ^ j = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases eq_or_ne n 0 with rfl | hn0; · simp [encodeBinaryNat_zero]
    rw [bin_cons n hn0, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, pow_succ']
    have hmul : ∑ k ∈ Finset.range (encodeBinaryNat (n / 2)).length,
        (if (encodeBinaryNat (n / 2)).getD k false then (1 : ℕ) else 0) * (2 * 2 ^ k) =
        2 * ∑ k ∈ Finset.range (encodeBinaryNat (n / 2)).length,
          (if (encodeBinaryNat (n / 2)).getD k false then (1 : ℕ) else 0) * 2 ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hn0) (by decide))]
    by_cases hmod : n % 2 = 1 <;> simp [hmod] <;> omega

private lemma sum_bits_eq (n M : ℕ) (hM : (encodeBinaryNat n).length ≤ M) :
    ∑ j ∈ Finset.range M,
      (if (encodeBinaryNat n).getD j false then (1 : ℕ) else 0) * 2 ^ j = n := by
  conv_rhs => rw [← sum_bits_exact n]
  symm; refine Finset.sum_subset (Finset.range_mono hM) fun j _ hj ↦ ?_
  have hge : (encodeBinaryNat n).length ≤ j := by simp only [Finset.mem_range] at hj; omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; simp

private lemma length_bin_le_of_lt_two_pow :
    ∀ (W n : ℕ), n < 2 ^ W → (encodeBinaryNat n).length ≤ W
  | 0, n, hn => by
    rw [pow_zero] at hn; obtain rfl : n = 0 := (by omega); simp [encodeBinaryNat_zero]
  | W + 1, n, hn => by
    rcases eq_or_ne n 0 with rfl | hn0; · simp [encodeBinaryNat_zero]
    rw [bin_cons n hn0, List.length_cons]
    exact Nat.succ_le_succ (length_bin_le_of_lt_two_pow W (n / 2) (by rw [pow_succ'] at hn; omega))

private lemma getD_pred_len_true :
    ∀ n : ℕ, 0 < n → (encodeBinaryNat n).getD ((encodeBinaryNat n).length - 1) false = true := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn; by_cases h1 : n = 1
    · subst h1; simp [encodeBinaryNat_def, Nat.one_bits]
    · set bs := encodeBinaryNat (n / 2)
      have hlen_pos : 0 < bs.length := by
        by_contra h0; have := encodeBinaryNat_injective
          ((List.length_eq_zero_iff.mp (by omega : bs.length = 0)).trans encodeBinaryNat_zero.symm)
        omega
      rw [bin_cons n (by omega), show encodeBinaryNat (n / 2) = bs from rfl, List.length_cons,
        Nat.add_sub_cancel, show bs.length = (bs.length - 1) + 1 by omega, List.getD_cons_succ]
      exact ih (n / 2) (Nat.div_lt_self hn (by decide)) (by omega)

private def carryRec (c : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | j + 1 => (carryRec c j + c j) / 2

private lemma carryRec_le (c : ℕ → ℕ) (C : ℕ) (hc : ∀ j, c j ≤ C) : ∀ j, carryRec c j ≤ C
  | 0 => Nat.zero_le C
  | j + 1 => by have := carryRec_le c C hc j; have := hc j; rw [carryRec]; omega

private lemma sum_col_eq_bits_add_carry (c : ℕ → ℕ) :
    ∀ m, (∑ j ∈ Finset.range m, c j * 2 ^ j) =
      (∑ j ∈ Finset.range m, ((carryRec c j + c j) % 2) * 2 ^ j) + carryRec c m * 2 ^ m
  | 0 => by simp [carryRec]
  | m + 1 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_col_eq_bits_add_carry c m, carryRec,
      pow_succ']
    have hdm := Nat.div_add_mod (carryRec c m + c m) 2
    have hpow : (carryRec c m + c m) * 2 ^ m = ((carryRec c m + c m) % 2) * 2 ^ m +
        ((carryRec c m + c m) / 2) * (2 * 2 ^ m) := by
      conv_lhs => rw [← hdm]
      ring
    linarith

private lemma bits_eq_of_sum_pow_eq (b₁ b₂ : ℕ → ℕ) :
    ∀ m, (∀ j < m, b₁ j < 2 ∧ b₂ j < 2) →
      (∑ j ∈ Finset.range m, b₁ j * 2 ^ j) = (∑ j ∈ Finset.range m, b₂ j * 2 ^ j) →
      ∀ j < m, b₁ j = b₂ j := by
  have haux : ∀ m k₁ k₂, (∀ j < m, b₁ j < 2 ∧ b₂ j < 2) →
      (∑ j ∈ Finset.range m, b₁ j * 2 ^ j) + k₁ * 2 ^ m =
      (∑ j ∈ Finset.range m, b₂ j * 2 ^ j) + k₂ * 2 ^ m → (∀ j < m, b₁ j = b₂ j) ∧ k₁ = k₂ := by
    intro m; induction m with
    | zero => intro k₁ k₂ _ h; simpa using h
    | succ m ih =>
      intro k₁ k₂ hlt h; simp only [Finset.sum_range_succ, pow_succ'] at h
      obtain ⟨hp, ht⟩ := ih (b₁ m + 2 * k₁) (b₂ m + 2 * k₂) (fun j hj ↦ hlt j (by omega))
        (by linarith)
      have hm := hlt m (Nat.lt_succ_self m)
      exact ⟨fun j hj ↦ if hjm : j < m then hp j hjm else by rw [show j = m by omega]; omega,
        by omega⟩
  intro m hlt h; exact (haux m 0 0 hlt (by simpa using h)).1

private lemma sum_col_lt_two_pow (B C : ℕ) (c : ℕ → ℕ) (hc : ∀ j < B, c j ≤ C) :
    ∑ j ∈ Finset.range B, c j * 2 ^ j < 2 ^ (B + C) := by
  have hgeom : ∀ k, ∑ j ∈ Finset.range k, 2 ^ j < 2 ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, pow_succ']; omega
  have hle : ∑ j ∈ Finset.range B, c j * 2 ^ j ≤ C * ∑ j ∈ Finset.range B, 2 ^ j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj ↦ Nat.mul_le_mul_right _ (hc j (Finset.mem_range.mp hj))
  have hlt1 := Nat.mul_le_mul_left C (hgeom B).le
  have hlt2 := Nat.mul_lt_mul_of_pos_right C.lt_two_pow_self (by positivity : 0 < 2 ^ B)
  rw [Nat.add_comm B C, pow_add]; omega

private lemma count_lt_eq_self (W M : ℕ) (hMW : M ≤ W) :
    ((List.range W).filter (fun i ↦ decide (i < M))).length = M := by
  induction W with
  | zero => simp [show M = 0 by omega]
  | succ W ih =>
    by_cases h : M ≤ W
    · simp only [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
        List.filter_nil, show decide (W < M) = false by simp; omega]; simpa using ih h
    · obtain rfl : M = W + 1 := by omega
      rw [List.filter_eq_self.mpr fun i hi ↦ by simp only [List.mem_range] at hi; simp [hi],
        List.length_range]

/-- Synthesizes the canonical least-significant-bit-first binary output
`encodeBinaryNat (∑_{j < B x} col (x, j) * 2 ^ j)` in deterministic polynomial time whenever `B`,
`C`, and `col` are unary polynomial-time computable and `col (x, j) ≤ C x` for all `j < B x`. -/
theorem computableInPolyTime_binary_of_colSum {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {B C : α → ℕ} {col : α × ℕ → ℕ} (hB : ComputableInPolyTime ea unaryUnit B)
    (hC : ComputableInPolyTime ea unaryUnit C)
    (hcol : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit col)
    (hle : ∀ x j, j < B x → col (x, j) ≤ C x) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ ∑ j ∈ Finset.range (B x), col (x, j) * 2 ^ j) := by
  let enc1 := encodeProdList ea unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  let cClamp (x : α) (j : ℕ) : ℕ := if decide (j < B x) then col (x, j) else 0
  have hcClamp : ComputableInPolyTime enc1 unaryUnit (fun q ↦ cClamp q.1 q.2) :=
    ComputableInPolyTime.ite (plt psnd (cfst hB)) hcol (pconst 0)
  let stepCarry : ((α × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    List.replicate ((p.2.length + cClamp p.1.1.1 p.1.2) / 2) true
  have hstepCarry : ComputableInPolyTime (encodeProdList enc2 (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepCarry := by
    let encS := encodeProdList enc2 (id : List Bool → List Bool)
    have hstLen : ComputableInPolyTime encS unaryUnit _ :=
      csnd (computableInPolyTime_length (id : List Bool → List Bool))
    have hcAtR : ComputableInPolyTime encS unaryUnit _ :=
      ((cfst (cfst (cfst (computableInPolyTime_id ea)))).prodMk (cfst psnd)).comp hcClamp
    exact ((pdiv (padd hstLen hcAtR) (pconst 2)).prodMk (pconst true)).comp
      computableInPolyTime_list_replicate
  have hinvCarry : ∀ (q : α × ℕ) (r : ℕ), iterUnary stepCarry (fun _ ↦ []) q r =
      List.replicate (carryRec (cClamp q.1) r) true := fun q r ↦ by
    induction r with
    | zero => simp [carryRec]
    | succ r ih => rw [iterUnary_succ, ih]; simp [stepCarry, carryRec]
  rcases hC.exists_output_length_poly with ⟨BC, hBC⟩
  have hCarry : ComputableInPolyTime enc1 unaryUnit (fun q ↦ carryRec (cClamp q.1) q.2) := by
    have hiter := psnd.iterate_unary (ea := enc1) (pconst []) hstepCarry BC fun ⟨x, j⟩ r _ ↦ by
      rw [hinvCarry (x, j) r, List.length_replicate]
      have hcr : carryRec (cClamp x) r ≤ C x := carryRec_le (cClamp x) (C x) (fun t ↦ by
        dsimp only [cClamp]; split_ifs with ht; exacts [hle x t (by simpa using ht),
          Nat.zero_le _]) r
      have h1 : C x ≤ BC.eval (ea x).length := by simpa [length_unaryUnit] using hBC x
      exact hcr.trans (h1.trans (BC.monotone_eval_nat (by simp [enc1])))
    exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun q ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hinvCarry q q.2, List.length_replicate]
  let bitFn (q : α × ℕ) : Bool := decide ((carryRec (cClamp q.1) q.2 + cClamp q.1 q.2) % 2 = 1)
  have hBit : ComputableInPolyTime enc1 encodeBool bitFn :=
    peq (pmod2 (padd hCarry hcClamp)) (pconst 1)
  have hW : ComputableInPolyTime ea unaryUnit (fun x ↦ B x + C x) := padd hB hC
  have hPredLen : ComputableInPolyTime enc1 encodeBool (fun q ↦
      (List.range (B q.1 + C q.1)).any (fun j ↦ decide (q.2 ≤ j) && bitFn (q.1, j))) :=
    (cfst hW).exists_lt ((ple (cfst psnd) psnd).and (((cfst pfst).prodMk psnd).comp hBit))
  refine of_raw_eq ((hW.count_lt hPredLen).build_bool_list hBit) fun x ↦ ?_
  set W := B x + C x; set val := ∑ j ∈ Finset.range (B x), col (x, j) * 2 ^ j
  have hval_eq_W : ∑ j ∈ Finset.range W, cClamp x j * 2 ^ j = val := by
    rw [show W = B x + C x from rfl, Finset.sum_range_add,
      show ∑ j ∈ Finset.range (B x), cClamp x j * 2 ^ j = val from
        Finset.sum_congr rfl fun j hj ↦ by simp [cClamp, Finset.mem_range.mp hj],
      show ∑ r ∈ Finset.range (C x), cClamp x (B x + r) * 2 ^ (B x + r) = 0 from
        Finset.sum_eq_zero fun r _ ↦ by simp [cClamp], add_zero]
  have hval_lt : val < 2 ^ W := sum_col_lt_two_pow (B x) (C x) (fun j ↦ col (x, j)) (hle x)
  have hM_le : (encodeBinaryNat val).length ≤ W := length_bin_le_of_lt_two_pow W val hval_lt
  have hcarry_eq := hval_eq_W.symm.trans (sum_col_eq_bits_add_carry (cClamp x) W)
  have hkW0 : carryRec (cClamp x) W = 0 := by
    by_contra hne
    have := Nat.mul_le_mul_right (2 ^ W) (Nat.pos_of_ne_zero hne); omega
  rw [hkW0, zero_mul, add_zero] at hcarry_eq
  have hbits := bits_eq_of_sum_pow_eq
    (fun j ↦ if (encodeBinaryNat val).getD j false then 1 else 0)
    (fun j ↦ (carryRec (cClamp x) j + cClamp x j) % 2) W
    (fun j _ ↦ ⟨by split_ifs <;> decide, Nat.mod_lt _ (by decide)⟩)
    ((sum_bits_eq val W hM_le).trans hcarry_eq)
  have hbit_eq : ∀ j < W, bitFn (x, j) = (encodeBinaryNat val).getD j false := fun j hj ↦ by
    have hb := hbits j hj; dsimp only [bitFn]
    cases hget : (encodeBinaryNat val).getD j false <;> rw [hget] at hb
    · rw [ite_eq_right Bool.false_ne_true] at hb; exact decide_eq_false (by omega)
    · rw [ite_eq_left rfl] at hb; exact decide_eq_true (by omega)
  set M := (encodeBinaryNat val).length
  have hflt : (fun t ↦ (List.range W).any (fun j ↦ decide (t ≤ j) && bitFn (x, j))) =
      (fun t ↦ decide (t < M)) := funext fun t ↦ by
    by_cases htW : t < M
    · have hvpos : 0 < val := Nat.pos_of_ne_zero fun hv0 ↦ by
        dsimp only [M] at htW; rw [hv0, encodeBinaryNat_zero] at htW; simp at htW
      simp only [htW, decide_true, List.any_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      exact ⟨M - 1, by omega, by omega,
        (hbit_eq (M - 1) (by omega)).trans (getD_pred_len_true val hvpos)⟩
    · simp only [htW, decide_false, Bool.eq_false_iff, ne_eq, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, decide_eq_true_eq, not_exists, not_and]
      intro j hjW htj hbj; rw [hbit_eq j hjW, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by omega)] at hbj; cases hbj
  have hcnt : ((List.range W).filter (fun t ↦
      (List.range W).any (fun j ↦ decide (t ≤ j) && bitFn (x, j)))).length = M := by
    simp only [hflt]; exact count_lt_eq_self W M hM_le
  change encodeBinaryNat val = (List.range ((List.range W).filter _).length).map _
  rw [hcnt]; refine List.ext_getElem (by simp [M]) fun j hj1 hj2 ↦ ?_
  simp only [List.length_map, List.length_range] at hj2
  rw [List.getElem_map, List.getElem_range, hbit_eq j (hj2.trans_le hM_le),
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]

/-! ### Section 2: Bit Primitives, Bounded Range Aggregations, Comparisons, and Arithmetic -/

/-- Unary-to-binary conversion `n ↦ n` from `unaryUnit` to `encodeBinaryNat` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_unary_to_bin :
    ComputableInPolyTime unaryUnit encodeBinaryNat id :=
  (computableInPolyTime_binary_of_colSum (pconst 1) (computableInPolyTime_id unaryUnit) pfst
    fun _ _ _ ↦ le_rfl).of_eq fun _ ↦ by simp

/-- Bit-length `n ↦ (encodeBinaryNat n).length` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_bitLen_bin :
    ComputableInPolyTime encodeBinaryNat unaryUnit (fun n ↦ (encodeBinaryNat n).length) :=
  bin_to_raw.comp (computableInPolyTime_length (id : List Bool → List Bool))

/-- Bit extraction `(n, j) ↦ (encodeBinaryNat n).getD j false` is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_testBit_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat unaryUnit) encodeBool
      (fun p ↦ (encodeBinaryNat p.1).getD p.2 false) :=
  pgetD (pfst.comp bin_to_raw) psnd

/-- Bounded range sum `x ↦ ∑_{i < N x} term (x, i)` of binary natural numbers is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_sum_range_bin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N : α → ℕ} {term : α × ℕ → ℕ} (hN : ComputableInPolyTime ea unaryUnit N)
    (hterm : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat term) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ ∑ i ∈ Finset.range (N x), term (x, i)) := by
  rcases hN.exists_output_length_poly with ⟨BN, hBN⟩
  rcases hterm.exists_output_length_poly with ⟨BT, hBT⟩
  let P : Polynomial ℕ := BT.comp (Polynomial.X + BN)
  have hB := computableInPolyTime_evalPoly_unary ea P
  let enc2 := encodeProdList (encodeProdList ea unaryUnit) unaryUnit
  have hBitTerm : ComputableInPolyTime enc2 encodeBool
      (fun r : (α × ℕ) × ℕ ↦ (encodeBinaryNat (term (r.1.1, r.2))).getD r.1.2 false) :=
    ((((cfst pfst).prodMk psnd).comp hterm).prodMk (cfst psnd)).comp
      computableInPolyTime_testBit_bin
  have hcol := (cfst hN).count_lt hBitTerm
  refine (computableInPolyTime_binary_of_colSum hB hN hcol fun x _ _ ↦ ?_).of_eq fun x ↦ ?_
  · simpa using List.length_filter_le _ (List.range (N x))
  · set B := P.eval (ea x).length
    have hlen_i : ∀ i < N x, (encodeBinaryNat (term (x, i))).length ≤ B := fun i hi ↦ by
      have h1 := hBT (x, i)
      have h2 : i < BN.eval (ea x).length := hi.trans_le (by simpa [length_unaryUnit] using hBN x)
      simp only [length_encodeProdList, length_unaryUnit] at h1
      exact h1.trans (by
        simp only [B, P, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
        exact BT.monotone_eval_nat (by omega))
    have hcnt_sum : ∀ j, ((List.range (N x)).filter
        (fun i ↦ (encodeBinaryNat (term (x, i))).getD j false)).length * 2 ^ j =
        ∑ i ∈ Finset.range (N x),
          (if (encodeBinaryNat (term (x, i))).getD j false then 1 else 0) * 2 ^ j := fun j ↦ by
      rw [← Finset.sum_mul]; congr 1; clear hB hBitTerm hcol hlen_i
      induction N x with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih,
          List.filter_cons, List.filter_nil]
        cases (encodeBinaryNat (term (x, k))).getD j false <;> simp
    simp_rw [hcnt_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ sum_bits_eq (term (x, i)) B
      (hlen_i i (Finset.mem_range.mp hi))

/-- Binary natural-number addition `(a, b) ↦ a + b` under `encodeBinaryNat` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_add_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 + p.2) := by
  have hterm : ComputableInPolyTime
      (encodeProdList (encodeProdList encodeBinaryNat encodeBinaryNat) unaryUnit)
      encodeBinaryNat (fun q : (ℕ × ℕ) × ℕ ↦ if decide (q.2 = 0) then q.1.1 else q.1.2) :=
    ComputableInPolyTime.ite (peq psnd (pconst 0)) (cfst pfst) (cfst psnd)
  refine (computableInPolyTime_sum_range_bin (pconst 2) hterm).of_eq fun _ ↦ ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- Doubling `n ↦ 2 * n` under `encodeBinaryNat` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_double_bin :
    ComputableInPolyTime encodeBinaryNat encodeBinaryNat (fun n ↦ 2 * n) :=
  (computableInPolyTime_id encodeBinaryNat).prodMk (computableInPolyTime_id encodeBinaryNat)
    |>.comp computableInPolyTime_add_bin |>.of_eq fun _ ↦ by
      dsimp only [Function.comp_apply, id_eq]; omega

private lemma sum_bits_lt_two_pow (u : ℕ → ℕ) :
    ∀ r, (∀ j < r, u j < 2) → ∑ j ∈ Finset.range r, u j * 2 ^ j < 2 ^ r
  | 0, _ => by simp
  | r + 1, hr => by
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := sum_bits_lt_two_pow u r fun j hj ↦ hr j (by omega)
    have h2 := hr r (Nat.lt_succ_self r)
    rcases (by omega : u r = 0 ∨ u r = 1) with h | h <;> simp [h] <;> omega

private lemma lt_iff_msb_diff (f g : ℕ → ℕ) :
    ∀ M, (∀ j < M, f j < 2 ∧ g j < 2) →
      ((∑ j ∈ Finset.range M, f j * 2 ^ j) < (∑ j ∈ Finset.range M, g j * 2 ^ j) ↔
        ∃ j < M, f j < g j ∧ ∀ k, j < k → k < M → f k = g k) := by
  intro M; induction M with
  | zero => simp
  | succ M ih =>
    intro hbd; have hbd' : ∀ j < M, f j < 2 ∧ g j < 2 := fun j hj ↦ hbd j (by omega)
    have hm := hbd M (Nat.lt_succ_self M); rw [Finset.sum_range_succ, Finset.sum_range_succ]
    rcases lt_trichotomy (f M) (g M) with hlt | heq | hgt
    · have hL := sum_bits_lt_two_pow f M fun j hj ↦ (hbd' j hj).1
      exact ⟨fun _ ↦ ⟨M, Nat.lt_succ_self M, hlt, fun _ hk1 hk2 ↦ by omega⟩,
        fun _ ↦ by rw [show f M = 0 by omega, show g M = 1 by omega]; omega⟩
    · rw [heq, add_lt_add_iff_right, ih hbd']
      refine ⟨fun ⟨j, hj, hfg, hhi⟩ ↦ ⟨j, by omega, hfg,
          fun k hk1 hk2 ↦ if hkM : k = M then hkM ▸ heq else hhi k hk1 (by omega)⟩,
        fun ⟨j, hj, hfg, hhi⟩ ↦ ⟨j, if h : j = M then by subst h; omega else by omega,
          hfg, fun k hk1 hk2 ↦ hhi k hk1 (by omega)⟩⟩
    · have hR := sum_bits_lt_two_pow g M fun j hj ↦ (hbd' j hj).2
      refine ⟨fun h ↦ by rw [show f M = 1 by omega, show g M = 0 by omega] at h; omega,
        fun ⟨j, hj, hfg, hhi⟩ ↦ ?_⟩
      by_cases hjM : j = M; · subst hjM; omega
      · have := hhi M (by omega) (Nat.lt_succ_self M); omega

/-- Strict inequality `(a, b) ↦ decide (a < b)` under `encodeBinaryNat` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_lt_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 < p.2)) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  have hM : ComputableInPolyTime enc unaryUnit
      (fun p : ℕ × ℕ ↦ (encodeBinaryNat p.1).length + (encodeBinaryNat p.2).length) :=
    padd (cfst computableInPolyTime_bitLen_bin) (csnd computableInPolyTime_bitLen_bin)
  have haBit1 : ComputableInPolyTime enc1 encodeBool _ :=
    ((cfst pfst).prodMk psnd).comp computableInPolyTime_testBit_bin
  have hbBit1 : ComputableInPolyTime enc1 encodeBool _ :=
    ((cfst psnd).prodMk psnd).comp computableInPolyTime_testBit_bin
  have haBit2 : ComputableInPolyTime enc2 encodeBool _ :=
    (((cfst (cfst pfst))).prodMk psnd).comp computableInPolyTime_testBit_bin
  have hbBit2 : ComputableInPolyTime enc2 encodeBool _ :=
    (((cfst (cfst psnd))).prodMk psnd).comp computableInPolyTime_testBit_bin
  have hSame := (cfst hM).forall_lt ((plt (cfst psnd) psnd).not.or (haBit2.beq_bool hbBit2))
  refine (hM.exists_lt ((haBit1.not.and hbBit1).and hSame)).of_eq fun ⟨a, b⟩ ↦ ?_
  set M := (encodeBinaryNat a).length + (encodeBinaryNat b).length
  let fa (j : ℕ) : ℕ := if (encodeBinaryNat a).getD j false then 1 else 0
  let fb (j : ℕ) : ℕ := if (encodeBinaryNat b).getD j false then 1 else 0
  have hiff : a < b ↔ ∃ j < M, fa j < fb j ∧ ∀ k, j < k → k < M → fa k = fb k := by
    conv_lhs => rw [← sum_bits_eq a M (by omega), ← sum_bits_eq b M (by omega)]
    exact lt_iff_msb_diff fa fb M fun _ _ ↦
      ⟨by dsimp only [fa]; split_ifs <;> decide, by dsimp only [fb]; split_ifs <;> decide⟩
  refine Bool.eq_iff_iff.mpr ?_
  simp only [Function.comp_apply, List.any_eq_true, List.mem_range, Bool.and_eq_true,
    Bool.not_eq_true', List.all_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not,
    decide_eq_true_eq, hiff]
  refine ⟨fun ⟨j, hjM, ⟨ha0, hb1⟩, hall⟩ ↦ ⟨j, hjM, by dsimp only [fa, fb]; rw [ha0, hb1]; decide,
      fun k hjk hkM ↦ ?_⟩,
    fun ⟨j, hjM, hlt, hall⟩ ↦ ⟨j, hjM, ?_, fun k hkM ↦ ?_⟩⟩
  · rcases hall k hkM with hnot | heq; exacts [(hnot hjk).elim, by dsimp only [fa, fb]; rw [heq]]
  · dsimp only [fa, fb] at hlt
    cases ha : (encodeBinaryNat a).getD j false <;>
      cases hb : (encodeBinaryNat b).getD j false <;> rw [ha, hb] at hlt <;> simp at hlt ⊢
  · by_cases hjk : j < k
    · right; have hk := hall k hjk hkM; dsimp only [fa, fb] at hk
      cases ha : (encodeBinaryNat a).getD k false <;>
        cases hb : (encodeBinaryNat b).getD k false <;> rw [ha, hb] at hk <;> simp at hk ⊢
    · exact Or.inl hjk

/-- Non-strict inequality `(a, b) ↦ decide (a ≤ b)` under `encodeBinaryNat` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_le_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 ≤ p.2)) :=
  ((psnd.prodMk pfst).comp computableInPolyTime_lt_bin).not.of_eq fun ⟨a, b⟩ ↦ by
    dsimp only [Function.comp_apply]
    by_cases h : b < a <;> simp [h, show (a ≤ b) ↔ ¬ b < a by omega]

/-- Equality `(a, b) ↦ decide (a = b)` under `encodeBinaryNat` is computable in deterministic
polynomial time. -/
theorem computableInPolyTime_eq_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBool
      (fun p ↦ decide (p.1 = p.2)) :=
  (computableInPolyTime_le_bin.and ((psnd.prodMk pfst).comp computableInPolyTime_le_bin)).of_eq
    fun ⟨a, b⟩ ↦ by
      dsimp only [Function.comp_apply]; by_cases h : a = b
      · simp [h]
      · simp only [decide_eq_false h, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

private lemma pltB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_bin

private lemma pleB {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_bin

/-- Bounded range supremum `x ↦ (Finset.range (N x)).sup (fun l ↦ term (x, l))` of binary natural
numbers is computable in deterministic polynomial time. -/
theorem computableInPolyTime_max_range_bin {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N : α → ℕ} {term : α × ℕ → ℕ} (hN : ComputableInPolyTime ea unaryUnit N)
    (hterm : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBinaryNat term) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ (Finset.range (N x)).sup (fun l ↦ term (x, l))) := by
  let enc1 := encodeProdList ea unaryUnit
  have hGeAll : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ (List.range (N q.1)).all (fun r ↦ decide (term (q.1, r) ≤ term q))) :=
    (cfst hN).forall_lt (pleB (((cfst pfst).prodMk psnd).comp hterm) (cfst hterm))
  have hGtPrev : ComputableInPolyTime enc1 encodeBool
      (fun q ↦ (List.range q.2).all (fun r ↦ decide (term (q.1, r) < term q))) :=
    psnd.forall_lt (pltB (((cfst pfst).prodMk psnd).comp hterm) (cfst hterm))
  have hSel : ComputableInPolyTime enc1 encodeBinaryNat _ :=
    ComputableInPolyTime.ite (hGeAll.and hGtPrev) hterm (pconst 0)
  refine (computableInPolyTime_sum_range_bin hN hSel).of_eq fun x ↦ ?_
  rcases eq_or_ne (N x) 0 with h0 | hpos
  · simp [h0]
  · have hne : (Finset.range (N x)).Nonempty := Finset.nonempty_range_iff.mpr hpos
    obtain ⟨l₀, hl₀, hsup₀⟩ := Finset.exists_mem_eq_sup' hne (fun l ↦ term (x, l))
    rw [Finset.sup'_eq_sup] at hsup₀
    let S := (Finset.range (N x)).filter (fun l ↦ ∀ r < N x, term (x, r) ≤ term (x, l))
    have hSne : S.Nonempty := ⟨l₀, Finset.mem_filter.mpr ⟨hl₀, fun r hr ↦ by
      rw [← hsup₀]; exact Finset.le_sup (f := fun t ↦ term (x, t)) (Finset.mem_range.mpr hr)⟩⟩
    let lStar := S.min' hSne
    have hlStar_S : lStar ∈ S := Finset.min'_mem S hSne
    obtain ⟨hlStar_rng, hlStar_ge⟩ := Finset.mem_filter.mp hlStar_S
    have hlStar_gt : ∀ r < lStar, term (x, r) < term (x, lStar) := fun r hr ↦ by
      by_contra hnot; push Not at hnot
      have hrS : r ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (hr.trans (Finset.mem_range.mp hlStar_rng)),
          fun t ht ↦ (hlStar_ge t ht).trans hnot⟩
      exact absurd (S.min'_le r hrS) (not_le_of_gt hr)
    have huniq : ∀ l ∈ Finset.range (N x),
        (((List.range (N x)).all (fun r ↦ decide (term (x, r) ≤ term (x, l))) &&
          (List.range l).all (fun r ↦ decide (term (x, r) < term (x, l)))) = true) ↔
          l = lStar := fun l hl ↦ by
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ h ▸ ⟨hlStar_ge, hlStar_gt⟩⟩
      have hlS : l ∈ S := Finset.mem_filter.mpr ⟨hl, h1⟩
      rcases eq_or_lt_of_le (S.min'_le l hlS) with heq | hlt
      · exact heq.symm
      · exact absurd (h2 lStar hlt) (not_lt_of_ge (hlStar_ge l (Finset.mem_range.mp hl)))
    rw [Finset.sum_eq_single lStar
      (fun l hl hne' ↦ ite_eq_right (mt (huniq l hl).mp hne'))
      (fun h ↦ (h hlStar_rng).elim),
      ite_eq_left ((huniq lStar hlStar_rng).mpr rfl)]
    exact le_antisymm (Finset.le_sup (f := fun t ↦ term (x, t)) hlStar_rng)
      (hsup₀ ▸ hlStar_ge l₀ (Finset.mem_range.mp hl₀))

private def borrowRec (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if (if (encodeBinaryNat a).getD j false then 1 else 0) <
      (if (encodeBinaryNat b).getD j false then 1 else 0) + borrowRec a b j then 1 else 0

private lemma sum_borrow_identity (a b : ℕ) :
    ∀ m, (∑ j ∈ Finset.range m, (if (encodeBinaryNat b).getD j false then 1 else 0) * 2 ^ j) +
      (∑ j ∈ Finset.range m,
        ((2 + (if (encodeBinaryNat a).getD j false then 1 else 0) -
          ((if (encodeBinaryNat b).getD j false then 1 else 0) + borrowRec a b j)) % 2) * 2 ^ j) =
      (∑ j ∈ Finset.range m, (if (encodeBinaryNat a).getD j false then 1 else 0) * 2 ^ j) +
        borrowRec a b m * 2 ^ m
  | 0 => by simp [borrowRec]
  | m + 1 => by
    have hbm : borrowRec a b m ≤ 1 := by
      cases m with | zero => simp [borrowRec] | succ _ => simp only [borrowRec]; split_ifs <;> omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have ih := sum_borrow_identity a b m
    set ai : ℕ := if (encodeBinaryNat a).getD m false then 1 else 0
    set bi : ℕ := if (encodeBinaryNat b).getD m false then 1 else 0
    have hai : ai ≤ 1 := by dsimp only [ai]; split_ifs <;> decide
    have hbi : bi ≤ 1 := by dsimp only [bi]; split_ifs <;> decide
    have hstep : bi + (2 + ai - (bi + borrowRec a b m)) % 2 + borrowRec a b m =
        ai + 2 * borrowRec a b (m + 1) := by
      simp only [borrowRec]; change bi + _ + _ = ai + 2 * (if ai < bi + _ then 1 else 0)
      split_ifs <;> omega
    have hpow : bi * 2 ^ m + ((2 + ai - (bi + borrowRec a b m)) % 2) * 2 ^ m +
        borrowRec a b m * 2 ^ m = ai * 2 ^ m + borrowRec a b (m + 1) * 2 ^ (m + 1) := by
      rw [pow_succ', show bi * 2 ^ m + ((2 + ai - (bi + borrowRec a b m)) % 2) * 2 ^ m +
        borrowRec a b m * 2 ^ m = (bi + (2 + ai - (bi + borrowRec a b m)) % 2 + borrowRec a b m) *
          2 ^ m by ring, hstep]; ring
    linarith

/-- Saturating binary subtraction `(a, b) ↦ a - b` under `encodeBinaryNat` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_sub_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 - p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc1 := encodeProdList enc unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let b2n (b : Bool) : ℕ := if b then 1 else 0
  have hb2n : ComputableInPolyTime encodeBool unaryUnit b2n :=
    ComputableInPolyTime.ite (computableInPolyTime_id encodeBool) (pconst 1) (pconst 0)
  have hai1 : ComputableInPolyTime enc1 unaryUnit _ :=
    (((cfst pfst).prodMk psnd).comp computableInPolyTime_testBit_bin).comp hb2n
  have hbi1 : ComputableInPolyTime enc1 unaryUnit _ :=
    (((cfst psnd).prodMk psnd).comp computableInPolyTime_testBit_bin).comp hb2n
  let stepBrw : (((ℕ × ℕ) × ℕ) × ℕ) × List Bool → List Bool := fun p ↦
    if decide (b2n ((encodeBinaryNat p.1.1.1.1).getD p.1.2 false) <
        b2n ((encodeBinaryNat p.1.1.1.2).getD p.1.2 false) + p.2.length) then [true] else []
  have hstepBrw : ComputableInPolyTime (encodeProdList enc2 (id : List Bool → List Bool))
      (id : List Bool → List Bool) stepBrw :=
    ComputableInPolyTime.ite
      (plt (((cfst (cfst pfst)).prodMk (cfst psnd)).comp hai1)
        (padd (((cfst (cfst pfst)).prodMk (cfst psnd)).comp hbi1)
          (csnd (computableInPolyTime_length (id : List Bool → List Bool)))))
      (pconst [true]) (pconst [])
  have hinvBrw : ∀ (q : (ℕ × ℕ) × ℕ) (r : ℕ),
      (iterUnary stepBrw (fun _ ↦ []) q r).length = borrowRec q.1.1 q.1.2 r :=
    fun ⟨⟨a, b⟩, _⟩ r ↦ by
      dsimp only; induction r with
      | zero => simp [borrowRec]
      | succ r ih =>
        rw [iterUnary_succ]; dsimp only [stepBrw, borrowRec, b2n]; rw [ih]
        by_cases hlt : (if (encodeBinaryNat a).getD r false then 1 else 0) <
            (if (encodeBinaryNat b).getD r false then 1 else 0) + borrowRec a b r
        · rw [ite_eq_left (decide_eq_true hlt), ite_eq_left hlt]; rfl
        · rw [ite_eq_right (mt decide_eq_true_eq.mp hlt), ite_eq_right hlt]; rfl
  have hBrw : ComputableInPolyTime enc1 unaryUnit (fun q ↦ borrowRec q.1.1 q.1.2 q.2) := by
    have hiter := psnd.iterate_unary (ea := enc1) (pconst []) hstepBrw (Polynomial.C 1) fun q r _ ↦
      by rw [hinvBrw q r, Polynomial.eval_C]; cases r with
         | zero => simp [borrowRec]
         | succ _ => simp only [borrowRec]; split_ifs <;> omega
    exact (hiter.comp (computableInPolyTime_length (id : List Bool → List Bool))).of_eq fun q ↦
      hinvBrw q q.2
  have hDiffCol : ComputableInPolyTime enc1 unaryUnit _ :=
    pmod2 (psub (padd (pconst 2) hai1) (padd hbi1 hBrw))
  have hRawSub := computableInPolyTime_binary_of_colSum
    (cfst computableInPolyTime_bitLen_bin) (pconst 1) hDiffCol
    fun _ _ _ ↦ Nat.le_sub_one_of_lt (Nat.mod_lt _ (by decide))
  refine (ComputableInPolyTime.ite ((psnd.prodMk pfst).comp computableInPolyTime_le_bin)
      hRawSub (pconst 0)).of_eq fun ⟨a, b⟩ ↦ ?_
  dsimp only [Function.comp_apply]; by_cases hba : b ≤ a
  · rw [ite_eq_left (decide_eq_true hba)]
    set M := (encodeBinaryNat a).length
    have ha_lt : a < 2 ^ M := by
      conv_lhs => rw [← sum_bits_exact a]
      exact sum_bits_lt_two_pow (fun j ↦ if (encodeBinaryNat a).getD j false then 1 else 0) M
        fun _ _ ↦ by split_ifs <;> decide
    have hid := sum_borrow_identity a b M
    rw [sum_bits_eq b M (length_bin_le_of_lt_two_pow M b (hba.trans_lt ha_lt)),
      sum_bits_exact a] at hid
    have hdiff_lt := sum_bits_lt_two_pow
      (fun j ↦ (2 + (if (encodeBinaryNat a).getD j false then 1 else 0) -
        ((if (encodeBinaryNat b).getD j false then 1 else 0) + borrowRec a b j)) % 2) M
      fun _ _ ↦ Nat.mod_lt _ (by decide)
    have hbrw0 : borrowRec a b M = 0 := by
      by_contra hne; have := Nat.mul_le_mul_right (2 ^ M) (Nat.pos_of_ne_zero hne); omega
    rw [hbrw0, zero_mul, add_zero] at hid; dsimp only [b2n]; omega
  · rw [ite_eq_right (by simp [hba])]; omega

/-- Binary natural-number multiplication `(a, b) ↦ a * b` under `encodeBinaryNat` is computable in
deterministic polynomial time. -/
theorem computableInPolyTime_mul_bin :
    ComputableInPolyTime (encodeProdList encodeBinaryNat encodeBinaryNat) encodeBinaryNat
      (fun p ↦ p.1 * p.2) := by
  let enc := encodeProdList encodeBinaryNat encodeBinaryNat
  let enc1 := encodeProdList enc unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hShift : ComputableInPolyTime enc1 encodeBinaryNat
      (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 * 2 ^ q.2) := by
    have hB : ComputableInPolyTime enc1 unaryUnit
        (fun q ↦ q.2 + (encodeBinaryNat q.1.2).length) :=
      padd psnd (cfst (csnd computableInPolyTime_bitLen_bin))
    have hCond : ComputableInPolyTime enc2 encodeBool (fun z ↦ decide (z.1.2 ≤ z.2) &&
        (encodeBinaryNat z.1.1.2).getD (z.2 - z.1.2) false) :=
      (ple (cfst psnd) psnd).and
        (((cfst (cfst psnd)).prodMk (psub psnd (cfst psnd))).comp computableInPolyTime_testBit_bin)
    have hCol : ComputableInPolyTime enc2 unaryUnit _ :=
      ComputableInPolyTime.ite hCond (pconst 1) (pconst 0)
    refine (computableInPolyTime_binary_of_colSum hB (pconst 1) hCol
      (fun _ _ _ ↦ by split_ifs <;> decide)).of_eq fun ⟨⟨_, b⟩, r⟩ ↦ ?_
    rw [Finset.sum_range_add]
    have hpre : (∑ j ∈ Finset.range r,
        (if (decide (r ≤ j) && (encodeBinaryNat b).getD (j - r) false) = true then 1 else 0) *
          2 ^ j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [not_le_of_gt (Finset.mem_range.mp hj)]
    have hpost : (∑ k ∈ Finset.range (encodeBinaryNat b).length,
        (if (decide (r ≤ r + k) && (encodeBinaryNat b).getD (r + k - r) false) = true
          then 1 else 0) * 2 ^ (r + k)) = b * 2 ^ r := by
      calc _ = (∑ k ∈ Finset.range (encodeBinaryNat b).length,
            (if (encodeBinaryNat b).getD k false then 1 else 0) * 2 ^ k) * 2 ^ r := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [Nat.le_add_right, decide_true, Bool.true_and, Nat.add_sub_cancel_left]
            split_ifs <;> rw [pow_add] <;> ring
        _ = b * 2 ^ r := by rw [sum_bits_exact]
    rw [hpre, zero_add, hpost]
  have hTerm : ComputableInPolyTime enc1 encodeBinaryNat _ := ComputableInPolyTime.ite
    (((cfst pfst).prodMk psnd).comp computableInPolyTime_testBit_bin) hShift (pconst 0)
  refine (computableInPolyTime_sum_range_bin (cfst computableInPolyTime_bitLen_bin) hTerm).of_eq
    fun ⟨a, b⟩ ↦ ?_
  calc _ = (∑ r ∈ Finset.range (encodeBinaryNat a).length,
        (if (encodeBinaryNat a).getD r false then 1 else 0) * 2 ^ r) * b := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [Function.comp_apply]
        split_ifs <;> ring
    _ = a * b := by rw [sum_bits_exact]

end Computability

module

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card

/-!
# Elias Gamma Universal Integer Code and Prefix-Free Variable-Length Framing

The Elias $\gamma$ universal representation `eliasGamma : ℕ+ → List Bool` (Elias 1975), exact
length formula $|\gamma(j)| = 1 + 2 \lfloor \log_2 j \rfloor \le 1 + 2 \log_2 j$, prefix-free
property `IsPrefixFreeCode eliasGamma`, linear-time prefix-free decoder `eliasGammaDecode`,
length-prefixed framing `eliasTag` / `eliasUntag`, and sequential concatenation coding
`encodeBitSeq` / `decodeBitSeq`.

## Main declarations

- `InformationTheory.eliasGamma`, `InformationTheory.eliasGamma_one`,
  `InformationTheory.eliasGamma_length`, `InformationTheory.eliasGamma_length_le_logb`,
  `InformationTheory.eliasGamma_append_inj`, `InformationTheory.isPrefixFreeCode_eliasGamma`,
  `InformationTheory.eliasGammaDecode`, `InformationTheory.eliasGammaDecode_nil`,
  `InformationTheory.eliasGammaDecode_eliasGamma_append`.
- `InformationTheory.eliasTag`, `InformationTheory.eliasTag_def`,
  `InformationTheory.eliasTag_length`, `InformationTheory.eliasTag_length_le_logb`,
  `InformationTheory.eliasUntag`, `InformationTheory.eliasUntag_def`,
  `InformationTheory.eliasUntag_eliasTag_append`.
- `InformationTheory.encodeBitSeq`, `InformationTheory.encodeBitSeq_zero`,
  `InformationTheory.encodeBitSeq_succ`, `InformationTheory.decodeBitSeq`,
  `InformationTheory.decodeBitSeq_zero`, `InformationTheory.decodeBitSeq_succ`,
  `InformationTheory.encodeBitSeq_length`, `InformationTheory.decodeBitSeq_encodeBitSeq_append`.

## References

* Jiakun Liu, H. Vincent Poor, Iickho Song, Wenyi Zhang, *A Rate-Distortion Analysis for
  Composite Sources Under Subsource-Dependent Fidelity Criteria*, arXiv:2405.11818 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace InformationTheory

section EliasGammaCode

/-- Auxiliary binary body encoder for Elias $\gamma$ on $n \ge 1$. -/
private def eliasGammaBody : ℕ → List Bool
  | 0 => []
  | 1 => []
  | n + 2 => eliasGammaBody ((n + 2) / 2) ++ [false, decide ((n + 2) % 2 = 1)]

private lemma eliasGammaBody_length :
    ∀ n : ℕ, 1 ≤ n → (eliasGammaBody n).length = 2 * Nat.log 2 n
  | 0, h => by omega
  | 1, _ => by simp [eliasGammaBody]
  | n + 2, _ => by
    have hq : 1 ≤ (n + 2) / 2 := by omega
    have hlog : Nat.log 2 (n + 2) = Nat.log 2 ((n + 2) / 2) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
    rw [eliasGammaBody, List.length_append, eliasGammaBody_length ((n + 2) / 2) hq, hlog]
    simp [Nat.mul_add]

/-- Auxiliary accumulator decoder for Elias $\gamma$ bit streams. -/
private def eliasGammaDecodeAux (acc : ℕ) : List Bool → Option (ℕ × List Bool)
  | [] => none
  | true :: rest => some (acc, rest)
  | false :: [] => none
  | false :: b :: rest => eliasGammaDecodeAux (2 * acc + if b then 1 else 0) rest

private lemma eliasGammaDecodeAux_body :
    ∀ (n : ℕ), 1 ≤ n → ∀ (acc : ℕ) (tail : List Bool),
      eliasGammaDecodeAux acc (eliasGammaBody n ++ tail) =
        eliasGammaDecodeAux (acc * 2 ^ Nat.log 2 n + (n - 2 ^ Nat.log 2 n)) tail
  | 0, h, _, _ => by omega
  | 1, _, acc, tail => by simp [eliasGammaBody]
  | n + 2, _, acc, tail => by
    have hq : 1 ≤ (n + 2) / 2 := by omega
    have hlog : Nat.log 2 (n + 2) = Nat.log 2 ((n + 2) / 2) + 1 := by
      rw [Nat.log_of_one_lt_of_le (by omega) (by omega)]
    have hpow_le : 2 ^ Nat.log 2 ((n + 2) / 2) ≤ (n + 2) / 2 :=
      Nat.pow_log_le_self 2 (by omega)
    rw [eliasGammaBody, List.append_assoc, List.cons_append, List.singleton_append,
      eliasGammaDecodeAux_body ((n + 2) / 2) hq acc, eliasGammaDecodeAux]
    congr 1
    have hmod : (if decide ((n + 2) % 2 = 1) then 1 else 0) = (n + 2) % 2 := by
      split_ifs with h1
      · simp at h1; omega
      · simp at h1; omega
    have hdiv : 2 * ((n + 2) / 2) + (n + 2) % 2 = n + 2 := Nat.div_add_mod (n + 2) 2
    have hmul_assoc : acc * (2 ^ Nat.log 2 ((n + 2) / 2) * 2) =
        2 * (acc * 2 ^ Nat.log 2 ((n + 2) / 2)) := by ring
    rw [hmod, hlog, pow_succ, hmul_assoc]
    rcases Nat.mod_two_eq_zero_or_one (n + 2) with hr | hr <;> rw [hr] at hdiv ⊢ <;> omega

/-- Elias $\gamma$ universal representation of a positive integer $j \in \mathbb{N}_+$, obtained
by interleaving binary digits below the leading $1$ with continuation `0` bits and terminating
with `1`. -/
def eliasGamma (j : ℕ+) : List Bool :=
  eliasGammaBody j.val ++ [true]

private lemma eliasGamma_def (j : ℕ+) : eliasGamma j = eliasGammaBody j.val ++ [true] := rfl

/-- The Elias $\gamma$ codeword for $1$ is the single bit `[true]`. -/
@[simp]
theorem eliasGamma_one : eliasGamma 1 = [true] := by
  rw [eliasGamma_def]
  change eliasGammaBody 1 ++ [true] = [true]
  simp [eliasGammaBody]

/-- Exact length formula $|\gamma(j)| = 1 + 2 \lfloor \log_2 j \rfloor$ for $j \in \mathbb{N}_+$. -/
@[simp]
theorem eliasGamma_length (j : ℕ+) : (eliasGamma j).length = 1 + 2 * Nat.log 2 j.val := by
  rw [eliasGamma_def, List.length_append, List.length_singleton, eliasGammaBody_length j.val
      j.property]
  omega

/-- Real-valued logarithmic upper bound $|\gamma(j)| \le 1 + 2 \log_2 j$. -/
theorem eliasGamma_length_le_logb (j : ℕ+) :
    ((eliasGamma j).length : ℝ) ≤ 1 + 2 * Real.logb 2 (j.val : ℝ) := by
  rw [eliasGamma_length, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  have hj_pos : (0 : ℝ) < (j.val : ℝ) := Nat.cast_pos.mpr j.property
  have hlog_le : (Nat.log 2 j.val : ℝ) ≤ Real.logb 2 (j.val : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hj_pos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 j.property.ne'
  linarith

/-- Prefix-free decoder for Elias $\gamma$ codewords, returning `(j, rest)` when the input begins
with `eliasGamma j ++ rest`. -/
def eliasGammaDecode (bs : List Bool) : Option (ℕ+ × List Bool) :=
  match eliasGammaDecodeAux 1 bs with
  | none => none
  | some (n, rest) =>
    if hn : 0 < n then some (⟨n, hn⟩, rest) else none

private lemma eliasGammaDecode_def (bs : List Bool) :
    eliasGammaDecode bs =
      match eliasGammaDecodeAux 1 bs with
      | none => none
      | some (n, rest) => if hn : 0 < n then some (⟨n, hn⟩, rest) else none := rfl

/-- Decoding the empty bit stream returns `none`. -/
@[simp]
theorem eliasGammaDecode_nil : eliasGammaDecode [] = none := by rfl

/-- Decoding a stream prefixed by `eliasGamma j` recovers `j` and the remaining suffix. -/
@[simp]
theorem eliasGammaDecode_eliasGamma_append (j : ℕ+) (rest : List Bool) :
    eliasGammaDecode (eliasGamma j ++ rest) = some (j, rest) := by
  have hpow_le : 2 ^ Nat.log 2 j.val ≤ j.val := Nat.pow_log_le_self 2 j.property.ne'
  have haux : eliasGammaDecodeAux 1 (eliasGamma j ++ rest) = some (j.val, rest) := by
    rw [eliasGamma_def, List.append_assoc, List.singleton_append,
      eliasGammaDecodeAux_body j.val j.property 1 (true :: rest), eliasGammaDecodeAux]
    congr 2
    omega
  rw [eliasGammaDecode_def, haux]
  exact (dite_eq_left j.property).trans (congrArg (fun x : ℕ+ ↦ some (x, rest)) (Subtype.ext rfl))

/-- Concatenation injectivity of `eliasGamma`: if `eliasGamma i ++ r₁ = eliasGamma j ++ r₂`, then
`i = j` and `r₁ = r₂`. -/
theorem eliasGamma_append_inj {i j : ℕ+} {r₁ r₂ : List Bool}
    (h : eliasGamma i ++ r₁ = eliasGamma j ++ r₂) : i = j ∧ r₁ = r₂ := by
  have hdec := congrArg eliasGammaDecode h
  rw [eliasGammaDecode_eliasGamma_append, eliasGammaDecode_eliasGamma_append] at hdec
  injection hdec with hpair
  injection hpair with hij hr
  exact ⟨hij, hr⟩

/-- The Elias $\gamma$ code is prefix-free on $\mathbb{N}_+$. -/
theorem isPrefixFreeCode_eliasGamma : IsPrefixFreeCode eliasGamma :=
  isPrefixFreeCode_iff_forall_prefix.mpr fun x y hpref ↦ by
    obtain ⟨w, hrest⟩ := hpref
    exact (eliasGamma_append_inj (by simpa using hrest : eliasGamma x ++ w = eliasGamma y ++ [])).1

end EliasGammaCode

section FramingAndConcat

/-- Length-prefixed Elias framing `γ(|b| + 1) ++ b` of an arbitrary bit string `b`. -/
def eliasTag (b : List Bool) : List Bool :=
  eliasGamma b.length.succPNat ++ b

/-- Definitional unfolding of `eliasTag`. -/
lemma eliasTag_def (b : List Bool) :
    eliasTag b = eliasGamma b.length.succPNat ++ b := by rfl

/-- Exact bit length of `eliasTag b`. -/
@[simp]
theorem eliasTag_length (b : List Bool) :
    (eliasTag b).length = 1 + 2 * Nat.log 2 (b.length + 1) + b.length := by
  rw [eliasTag_def, List.length_append, eliasGamma_length]
  change 1 + 2 * Nat.log 2 (b.length + 1) + b.length = _
  omega

/-- Logarithmic upper bound on the bit length of `eliasTag b`. -/
theorem eliasTag_length_le_logb (b : List Bool) :
    ((eliasTag b).length : ℝ) ≤ 1 + 2 * Real.logb 2 ((b.length : ℝ) + 1) + (b.length : ℝ) := by
  rw [eliasTag_def, List.length_append, Nat.cast_add]
  have h : ((eliasGamma b.length.succPNat).length : ℝ) ≤
      1 + 2 * Real.logb 2 ((b.length + 1 : ℕ) : ℝ) := eliasGamma_length_le_logb b.length.succPNat
  push_cast at h
  linarith

/-- Decoder for `eliasTag`-framed bit strings. -/
def eliasUntag (bs : List Bool) : Option (List Bool × List Bool) :=
  match eliasGammaDecode bs with
  | none => none
  | some (lenPlusOne, rest) =>
    let len := lenPlusOne.val - 1
    if len ≤ rest.length then some (rest.take len, rest.drop len) else none

/-- Definitional unfolding of `eliasUntag`. -/
lemma eliasUntag_def (bs : List Bool) :
    eliasUntag bs =
      match eliasGammaDecode bs with
      | none => none
      | some (lenPlusOne, rest) =>
        let len := lenPlusOne.val - 1
        if len ≤ rest.length then some (rest.take len, rest.drop len) else none := by rfl

/-- Decoding a stream prefixed by `eliasTag b` recovers `b` and the remaining suffix. -/
@[simp]
theorem eliasUntag_eliasTag_append (b rest : List Bool) :
    eliasUntag (eliasTag b ++ rest) = some (b, rest) := by
  rw [eliasTag_def, List.append_assoc, eliasUntag_def, eliasGammaDecode_eliasGamma_append]
  simp [Nat.succPNat]

/-- Sequential encoder concatenating `k` variable-length bit strings. -/
def encodeBitSeq : ∀ {k : ℕ} {α : Fin k → Type*},
    (∀ i, α i → List Bool) → (∀ i, α i) → List Bool
  | 0, _, _, _ => []
  | _ + 1, _, enc, a => enc 0 (a 0) ++ encodeBitSeq (fun j ↦ enc j.succ) (fun j ↦ a j.succ)

/-- Base simplification equation for `encodeBitSeq` at length `0`. -/
@[simp]
lemma encodeBitSeq_zero {α : Fin 0 → Type*} (enc : ∀ i, α i → List Bool) (a : ∀ i, α i) :
    encodeBitSeq enc a = [] := by rfl

/-- Step simplification equation for `encodeBitSeq` at length `k + 1`. -/
@[simp]
lemma encodeBitSeq_succ {k : ℕ} {α : Fin (k + 1) → Type*} (enc : ∀ i, α i → List Bool)
    (a : ∀ i, α i) :
    encodeBitSeq enc a =
      enc 0 (a 0) ++ encodeBitSeq (fun j ↦ enc j.succ) (fun j ↦ a j.succ) := by rfl

/-- Sequential decoder parsing `k` self-delimiting bit segments in order. -/
def decodeBitSeq : ∀ {k : ℕ} {α : Fin k → Type*},
    (∀ i, List Bool → Option (α i × List Bool)) → List Bool → Option ((∀ i, α i) × List Bool)
  | 0, _, _, bs => some (fun i ↦ Fin.elim0 i, bs)
  | _ + 1, _, dec, bs =>
    match dec 0 bs with
    | none => none
    | some (a₀, rest₁) =>
      match decodeBitSeq (fun j ↦ dec j.succ) rest₁ with
      | none => none
      | some (arest, rest₂) => some (Fin.cons a₀ arest, rest₂)

/-- Base simplification equation for `decodeBitSeq` at length `0`. -/
@[simp]
lemma decodeBitSeq_zero {α : Fin 0 → Type*} (dec : ∀ i, List Bool → Option (α i × List Bool))
    (bs : List Bool) :
    decodeBitSeq dec bs = some (fun i ↦ Fin.elim0 i, bs) := by rfl

/-- Step simplification equation for `decodeBitSeq` at length `k + 1`. -/
@[simp]
lemma decodeBitSeq_succ {k : ℕ} {α : Fin (k + 1) → Type*}
    (dec : ∀ i, List Bool → Option (α i × List Bool)) (bs : List Bool) :
    decodeBitSeq dec bs =
      match dec 0 bs with
      | none => none
      | some (a₀, rest₁) =>
        match decodeBitSeq (fun j ↦ dec j.succ) rest₁ with
        | none => none
        | some (arest, rest₂) => some (Fin.cons a₀ arest, rest₂) := by rfl

/-- Total bit length of `encodeBitSeq enc a` equals the sum of component codeword lengths. -/
@[simp]
theorem encodeBitSeq_length : ∀ {k : ℕ} {α : Fin k → Type*}
    (enc : ∀ i, α i → List Bool) (a : ∀ i, α i),
    (encodeBitSeq enc a).length = ∑ i : Fin k, (enc i (a i)).length
  | 0, _, _, _ => by simp
  | _ + 1, _, enc, a => by
    rw [encodeBitSeq_succ, List.length_append, encodeBitSeq_length, Fin.sum_univ_succ]

/-- Correctness of `decodeBitSeq` on streams prefixed by `encodeBitSeq enc a`. -/
theorem decodeBitSeq_encodeBitSeq_append : ∀ {k : ℕ} {α : Fin k → Type*}
    {enc : ∀ i, α i → List Bool} {dec : ∀ i, List Bool → Option (α i × List Bool)},
    (∀ i x rest, dec i (enc i x ++ rest) = some (x, rest)) →
    ∀ (a : ∀ i, α i) (rest : List Bool),
      decodeBitSeq dec (encodeBitSeq enc a ++ rest) = some (a, rest)
  | 0, _, _, _, _, a, rest => by
    rw [encodeBitSeq_zero, List.nil_append, decodeBitSeq_zero]
    congr 2
    ext i
    exact Fin.elim0 i
  | _ + 1, _, enc, dec, hdec, a, rest => by
    rw [encodeBitSeq_succ, List.append_assoc, decodeBitSeq_succ, hdec 0 (a 0)]
    dsimp only
    rw [decodeBitSeq_encodeBitSeq_append (fun j ↦ hdec j.succ)]
    dsimp only
    congr 2
    ext i
    refine Fin.cases rfl (fun _ ↦ rfl) i

end FramingAndConcat

end InformationTheory

end

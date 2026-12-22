/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import PaperLib.InformationTheory.Coding.FoldableCode
public import PaperLib.InformationTheory.Coding.TensorProximityGap

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Coupled BaseFold + Sumcheck Multilinear Evaluation IOP

Under standard Lean axioms, this module builds on `PaperLib.InformationTheory.Coding.FoldableCode`
to formalize the coupled BaseFold + Sumcheck multilinear polynomial evaluation protocol over
arbitrary fields with `(2 : F) ≠ 0` (and finite fields for soundness):

1. **Honest strategies and verifier predicate (`baseFoldHonestH`, `baseFoldHonestPi`,
   `baseFoldAccepts`)**: runs `μ` coupled folding and degree-`2` sumcheck rounds on any foldable
   code `fc : FoldableCode F c μ` (`1 ≤ c`), followed by `q` independent random fold checks per
   level.
2. **Perfect completeness (`baseFoldAccepts_honest`)**: on every valid codeword `fc.encode μ m`
   and evaluation point `z : Fin μ → F`, the honest prover passes deterministically for every
   choice of challenges `β` and query indices `J`.
3. **Single-vector soundness (`baseFold_soundness`, `baseFold_soundness_three_fourths`)**: for
   any foldable code with relative distance `≥ δ` at every level and proximity `γ > 0` satisfying
   `4 * γ ≤ δ`, whenever `πTop` is either `> γ`-far from `C_μ` or `≤ γ`-close to
   `fc.encode μ m*` with `mleEval m* z ≠ v`, any causal cheating prover passes `q` fold checks per
   level with probability at most `(3 * μ + ⌊γ * c * 2 ^ μ⌋₊) / |F| + exp(-q * γ)`; for
   `(3 / 4)`-distance codes with `c ≥ 8`, `γ = 1 / 8`, and `q = 64`, this specializes to
   `(2 * μ + c * 2 ^ μ) / |F| + 1 / 1000`.
4. **Batched multi-vector soundness (`baseFold_batch_soundness`,
   `baseFold_batch_soundness_three_fourths`)**: combining `r` committed words via a uniform linear
   combination `η : Fin r → F` enforces correlated proximity within `⌊γ * c * 2 ^ μ⌋₊` to
   `interleavedLinear (Fin r) C_μ` and simultaneous multilinear evaluation at `z` with soundness
   error at most `(3 * μ + 2 * ⌊γ * c * 2 ^ μ⌋₊ + 1) / |F| + exp(-q * γ)` (and
   `(2 * μ + 2 * (c * 2 ^ μ) + 2) / |F| + 1 / 1000` for `(3 / 4)`-distance, `c ≥ 8`, `q = 64`).

## Main definitions

* `PaperLib.Coding.evalQuad`, `PaperLib.Coding.honestSumcheckQuad`: quadratic polynomial evaluation
  and honest degree-`2` sumcheck round polynomial.
* `PaperLib.Coding.eqPrefix`, `PaperLib.Coding.foldMsgPrefix`: partial indicator product and
  prefix message folding.
* `PaperLib.Coding.baseFoldHonestH`, `PaperLib.Coding.baseFoldHonestPi`,
  `PaperLib.Coding.baseFoldAccepts`: honest prover and verifier acceptance predicate for coupled
  BaseFold + Sumcheck.

## Main results

* `PaperLib.Coding.baseFoldAccepts_honest`: deterministic perfect completeness.
* `PaperLib.Coding.baseFold_soundness`, `PaperLib.Coding.baseFold_soundness_three_fourths`:
  proximity-plus-evaluation soundness for single-vector BaseFold.
* `PaperLib.Coding.baseFold_batch_soundness`,
  `PaperLib.Coding.baseFold_batch_soundness_three_fourths`:
  correlated-proximity and simultaneous-evaluation soundness for `r`-vector batched BaseFold.

## References

* H. Zeilberger, B. Chen, and B. Fisch, *BaseFold: Efficient Field-Agnostic Polynomial Commitment
  Schemes from Foldable Codes*, Advances in Cryptology – CRYPTO 2024, Springer.
* C. Lund, L. Fortnow, H. J. Karloff, and N. Nisan, *Algebraic methods for interactive proof
  systems*, Journal of the ACM **39**(4), 859–868, `doi:10.1145/146585.146605`.
* S. Ames, C. Hazay, Y. Ishai, and M. Venkitasubramaniam, *Ligero: Lightweight sublinear arguments
  without a trusted setup*, Proceedings of CCS 2017, ACM, 2087–2104,
  `doi:10.1145/3133956.3134104`.

## Tags

BaseFold, sumcheck, polynomial commitments, foldable codes, interactive oracle proofs
-/

open scoped BigOperators ENNReal

namespace PaperLib.Coding

universe u

/-- Evaluate a quadratic polynomial `c₀ + c₁ * x + c₂ * x ^ 2` represented by `Fin 3 → F`. -/
@[expose]
public def evalQuad {F : Type u} [CommRing F] (coeffs : Fin 3 → F) (x : F) : F :=
  coeffs 0 + coeffs 1 * x + coeffs 2 * x * x

/-- Honest degree-2 sumcheck round polynomial `∑_{x'} m(X, x') * eq(z, (X, x'))` at round `k`
given current folded message `cur : Fin (2 ^ (m + 1)) → F` and remaining point `zRest`. -/
@[expose]
public def honestSumcheckQuad {F : Type u} [CommRing F] {m : ℕ} (cur : Fin (2 ^ (m + 1)) → F)
    (z₀ : F) (zRest : Fin m → F) : Fin 3 → F :=
  let v0 := mleEval (splitLeft cur) zRest
  let v1 := mleEval (splitRight cur) zRest
  let a := v0
  let b := v1 - v0
  let p := 1 - z₀
  let q := 2 * z₀ - 1
  fun idx ↦
    match idx.val with
    | 0 => a * p
    | 1 => a * q + b * p
    | _ => b * q

public theorem evalQuad_honestSumcheckQuad {F : Type u} [CommRing F] {m : ℕ}
    (cur : Fin (2 ^ (m + 1)) → F) (z₀ : F) (zRest : Fin m → F) (x : F) :
    evalQuad (honestSumcheckQuad cur z₀ zRest) x =
      mleEval (foldMsg x cur) zRest * ((1 - z₀) * (1 - x) + z₀ * x) := by
  have hfm : mleEval (foldMsg x cur) zRest =
      (1 - x) * mleEval (splitLeft cur) zRest + x * mleEval (splitRight cur) zRest := by
    have h1 : foldMsg x cur = (1 - x) • splitLeft cur + x • splitRight cur := by
      funext i; simp [foldMsg_apply]
    rw [h1, mleEval_add, mleEval_smul, mleEval_smul]
  rw [hfm]
  simp only [evalQuad, honestSumcheckQuad, Fin.val_zero, Fin.val_one, Fin.val_two]
  ring

/-- Prefix of `β : Fin μ → F` of length `k ≤ μ`. -/
@[expose]
public def prefixVec {F : Type u} {μ k : ℕ} (hk : k ≤ μ) (β : Fin μ → F) : Fin k → F :=
  fun t ↦ β ⟨t.val, lt_of_lt_of_le t.isLt hk⟩

/-- Suffix of `z : Fin μ → F` starting at index `k ≤ μ`. -/
@[expose]
public def suffixVec {F : Type u} {μ k : ℕ} (hk : k ≤ μ) (z : Fin μ → F) : Fin (μ - k) → F :=
  fun t ↦ z ⟨k + t.val, by omega⟩

/-- Partial product `∏_{t < k} ((1 - z t) * (1 - β t) + z t * β t)`. -/
@[expose]
public def eqPrefix {F : Type u} [CommRing F] {μ : ℕ} (z β : Fin μ → F) (k : ℕ) (hk : k ≤ μ) : F :=
  ∏ t : Fin k, ((1 - z ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) *
    (1 - β ⟨t.val, lt_of_lt_of_le t.isLt hk⟩) +
    z ⟨t.val, lt_of_lt_of_le t.isLt hk⟩ * β ⟨t.val, lt_of_lt_of_le t.isLt hk⟩)

private lemma eqPrefix_zero {F : Type u} [CommRing F] {μ : ℕ} (z β : Fin μ → F) :
    eqPrefix z β 0 (Nat.zero_le μ) = 1 := by
  simp [eqPrefix]

private lemma eqPrefix_succ {F : Type u} [CommRing F] {μ k : ℕ} (hk : k + 1 ≤ μ)
    (z β : Fin μ → F) :
    eqPrefix z β (k + 1) hk =
      eqPrefix z β k (Nat.le_of_succ_le hk) *
        ((1 - z ⟨k, hk⟩) * (1 - β ⟨k, hk⟩) + z ⟨k, hk⟩ * β ⟨k, hk⟩) := by
  unfold eqPrefix
  rw [Fin.prod_univ_castSucc]
  rfl

/-- `eqPrefix z β μ le_rfl` equals `∑ i, eqVec z i * eqVec β i` (the multilinear `eq(z, β)`). -/
public theorem eqPrefix_full_eq_mleEval_eqVec {F : Type u} [CommRing F] :
    ∀ {μ : ℕ} (z β : Fin μ → F),
      eqPrefix z β μ le_rfl = mleEval (eqVec z) β
  | 0, z, β => by simp [eqPrefix]
  | μ + 1, z, β => by
    have hsplit : eqPrefix z β (μ + 1) le_rfl =
        ((1 - z 0) * (1 - β 0) + z 0 * β 0) *
          eqPrefix (z ∘ Fin.succ) (β ∘ Fin.succ) μ le_rfl := by
      unfold eqPrefix
      rw [Fin.prod_univ_succ]
      rfl
    rw [hsplit, eqPrefix_full_eq_mleEval_eqVec (z ∘ Fin.succ) (β ∘ Fin.succ), mleEval_succ]
    have hfold : foldMsg (β 0) (eqVec z) =
        ((1 - z 0) * (1 - β 0) + z 0 * β 0) • eqVec (z ∘ Fin.succ) := by
      funext i
      have hnot : ¬ (2 ^ μ + i.val < 2 ^ μ) := by omega
      rw [foldMsg_apply, splitLeft_apply, splitRight_apply,
        eqVec_succ_of_lt z _ i.isLt, eqVec_succ_of_ge z _ hnot]
      have hsub : (⟨2 ^ μ + i.val - 2 ^ μ, by omega⟩ : Fin (2 ^ μ)) = i := by ext; simp
      rw [hsub]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hfold, mleEval_smul]

/-- Recursively fold a message `m : Fin (2 ^ μ) → F` along `k ≤ μ` challenges `β : Fin k → F`. -/
@[expose]
public def foldMsgPrefix {F : Type u} [CommRing F] :
    {μ k : ℕ} → (hk : k ≤ μ) → (Fin (2 ^ μ) → F) → (Fin k → F) → (Fin (2 ^ (μ - k)) → F)
  | _, 0, _, m, _ => m
  | 0, _ + 1, hk, _, _ => absurd hk (by omega)
  | μ' + 1, k' + 1, hk, m, β =>
    fun idx ↦ foldMsgPrefix (μ := μ') (k := k') (Nat.le_of_succ_le_succ hk)
      (foldMsg (β 0) m) (β ∘ Fin.succ) (idx.cast (by congr 1; omega))

private lemma foldMsgPrefix_succ_snoc {F : Type u} [CommRing F] :
    ∀ {μ k : ℕ} (hk : k + 1 ≤ μ) (m : Fin (2 ^ μ) → F) (β : Fin μ → F),
      foldMsgPrefix hk m (prefixVec hk β) =
        foldMsg (β ⟨k, hk⟩)
          (fun idx : Fin (2 ^ ((μ - (k + 1)) + 1)) ↦
            foldMsgPrefix (Nat.le_of_succ_le hk) m (prefixVec (Nat.le_of_succ_le hk) β)
              (idx.cast (by congr 1; omega)))
  | 0, _, hk, _, _ => absurd hk (by omega)
  | _ + 1, 0, _, m, β => by
    funext i
    simp [foldMsgPrefix, foldMsg_apply, splitLeft_apply, splitRight_apply, prefixVec]
  | μ' + 1, k' + 1, hk, m, β => by
    funext i
    have ih := congrFun (foldMsgPrefix_succ_snoc (μ := μ') (k := k') (Nat.le_of_succ_le_succ hk)
      (foldMsg (β 0) m) (β ∘ Fin.succ)) (i.cast (by congr 1; omega))
    have hpre1 : prefixVec hk β ∘ Fin.succ =
        prefixVec (Nat.le_of_succ_le_succ hk) (β ∘ Fin.succ) := rfl
    have hpre2 : prefixVec (Nat.le_of_succ_le hk) β ∘ Fin.succ =
        prefixVec (Nat.le_of_succ_le (Nat.le_of_succ_le_succ hk)) (β ∘ Fin.succ) := rfl
    have h0a : prefixVec hk β 0 = β 0 := rfl
    have h0b : prefixVec (Nat.le_of_succ_le hk) β 0 = β 0 := rfl
    simp only [foldMsgPrefix, hpre1, hpre2, h0a, h0b]
    rw [ih]
    simp only [foldMsg_apply, splitLeft_apply, splitRight_apply, Function.comp_apply, Fin.succ_mk]
    have hfin : ∀ {n : ℕ} (f : Fin n → F) {a b : Fin n}, a.val = b.val → f a = f b :=
      fun f _ _ h ↦ congrArg f (Fin.ext h)
    congr 1; congr 1; apply hfin
    simp [show μ' + 1 - (k' + 1 + 1) = μ' - (k' + 1) by omega]

private lemma foldMsgPrefix_full {F : Type u} [CommRing F] :
    ∀ {μ : ℕ} (m : Fin (2 ^ μ) → F) (β : Fin μ → F),
      foldMsgPrefix le_rfl m β ⟨0, by positivity⟩ = mleEval m β
  | 0, m, β => by simp [foldMsgPrefix]
  | μ' + 1, m, β => by
    rw [foldMsgPrefix]
    exact (foldMsgPrefix_full (μ := μ') (foldMsg (β 0) m) (β ∘ Fin.succ)).trans
      (mleEval_succ m β).symm

/-- Honest sumcheck polynomials `H k` for BaseFold on `(m, z)`. -/
@[expose]
public def baseFoldHonestH {F : Type u} [CommRing F] {μ : ℕ}
    (m : Fin (2 ^ μ) → F) (z : Fin μ → F) :
    (k : Fin μ) → (Fin k.val → F) → Fin 3 → F :=
  fun k βprev ↦
    let cur : Fin (2 ^ ((μ - 1 - k.val) + 1)) → F := fun idx ↦
      foldMsgPrefix (Nat.le_of_lt k.isLt) m βprev (idx.cast (by congr 1; omega))
    let pref : F := ∏ t : Fin k.val,
      ((1 - z ⟨t.val, lt_trans t.isLt k.isLt⟩) * (1 - βprev t) +
        z ⟨t.val, lt_trans t.isLt k.isLt⟩ * βprev t)
    let zRest : Fin (μ - 1 - k.val) → F := fun t ↦
      suffixVec (Nat.succ_le_of_lt k.isLt) z (t.cast (by omega))
    let q := honestSumcheckQuad cur (z k) zRest
    fun j ↦ pref * q j

/-- Honest folded codewords `Π k` at level `μ - 1 - k` for BaseFold on `(fc, m)`. -/
@[expose]
public def baseFoldHonestPi {F : Type u} [Field F] {c μ : ℕ}
    (fc : FoldableCode F c μ) (m : Fin (2 ^ μ) → F) :
    (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F :=
  fun k βupto ↦
    fc.encode (μ - 1 - k.val) (by omega)
      (fun idx ↦ foldMsgPrefix (Nat.succ_le_of_lt k.isLt) m βupto
        (idx.cast (by congr 1; omega)))

/-- Oracle string entering level `k : Fin μ` of BaseFold (`πTop` for `k = 0`, else `Pi (k - 1)`). -/
@[expose]
public def baseFoldPrevOracle {F : Type u} {c μ : ℕ}
    (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) (k : Fin μ) : Fin (c * 2 ^ ((μ - 1 - k.val) + 1)) → F :=
  if hk0 : k.val = 0 then
    fun idx ↦ πTop (idx.cast (by congr 1; congr 1; omega))
  else
    fun idx ↦ Pi ⟨k.val - 1, by omega⟩ (prefixVec (by dsimp only; omega) β)
      (idx.cast (by congr 1; congr 1; dsimp only; omega))

public theorem baseFoldPrevOracle_of_zero {F : Type u} {c μ : ℕ} (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) {k : Fin μ} (hk0 : k.val = 0) :
    baseFoldPrevOracle πTop Pi β k = fun idx ↦ πTop (idx.cast (by congr 1; congr 1; omega)) := by
  simp [baseFoldPrevOracle, hk0]

public theorem baseFoldPrevOracle_of_ne_zero {F : Type u} {c μ : ℕ} (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) {k : Fin μ} (hk0 : k.val ≠ 0) :
    baseFoldPrevOracle πTop Pi β k = fun idx ↦
      Pi ⟨k.val - 1, by omega⟩ (prefixVec (by dsimp only; omega) β)
        (idx.cast (by congr 1; congr 1; dsimp only; omega)) := by
  simp [baseFoldPrevOracle, hk0]

/-- Running sumcheck claim at round `k ≤ μ` from initial claim `v` and prover polynomials `H`. -/
@[expose]
public def baseFoldClaim {F : Type u} [CommRing F] {μ : ℕ} (v : F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F) (β : Fin μ → F) :
    (k : ℕ) → k ≤ μ → F
  | 0, _ => v
  | k + 1, hk => evalQuad (H ⟨k, hk⟩ (prefixVec (Nat.le_of_lt hk) β)) (β ⟨k, hk⟩)

@[simp] public theorem baseFoldClaim_zero {F : Type u} [CommRing F] {μ : ℕ} (v : F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F) (β : Fin μ → F) (h : 0 ≤ μ) :
    baseFoldClaim v H β 0 h = v := rfl

@[simp] public theorem baseFoldClaim_succ {F : Type u} [CommRing F] {μ k : ℕ} (v : F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F) (β : Fin μ → F) (hk : k + 1 ≤ μ) :
    baseFoldClaim v H β (k + 1) hk =
      evalQuad (H ⟨k, hk⟩ (prefixVec (Nat.le_of_lt hk) β)) (β ⟨k, hk⟩) := rfl

/-- Final level-`0` length-`c` oracle word (`Pi (μ - 1)` when `μ > 0`, else `πTop`). -/
@[expose] public def baseFoldBaseWord {F : Type u} {c μ : ℕ}
    (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) : Fin c → F :=
  if hμ : 0 < μ then
    fun j ↦ Pi ⟨μ - 1, by omega⟩ (prefixVec (by omega) β)
      (j.cast (by rw [show μ - 1 - (μ - 1) = 0 by omega, pow_zero, mul_one]))
  else
    fun j ↦ πTop (j.cast (by rw [show μ = 0 by omega, pow_zero, mul_one]))

public theorem baseFoldBaseWord_of_pos {F : Type u} {c μ : ℕ} (hμ : 0 < μ)
    (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) (j : Fin c) :
    baseFoldBaseWord πTop Pi β j = Pi ⟨μ - 1, by omega⟩ (prefixVec (by omega) β)
      (j.cast (by rw [show μ - 1 - (μ - 1) = 0 by omega, pow_zero, mul_one])) := by
  simp [baseFoldBaseWord, hμ]

public theorem baseFoldBaseWord_of_zero {F : Type u} {c μ : ℕ} (hμ : ¬ 0 < μ)
    (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) (j : Fin c) :
    baseFoldBaseWord πTop Pi β j =
      πTop (j.cast (by rw [show μ = 0 by omega, pow_zero, mul_one])) := by
  simp [baseFoldBaseWord, hμ]

/-- Verifier acceptance predicate for coupled BaseFold + Sumcheck evaluation on `(fc, z, v, πTop)`
against causal prover `(H, Pi)` under challenges `β : Fin μ → F` and `q` fold query indices `J`
per level. -/
@[expose] public def baseFoldAccepts {F : Type u} [Field F] [DecidableEq F] {c μ q : ℕ}
    (hc : 1 ≤ c) (fc : FoldableCode F c μ) (z : Fin μ → F) (v : F)
    (πTop : Fin (c * 2 ^ μ) → F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F)
    (J : (k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val))) : Bool :=
  let sumcheckOk : Bool :=
    (List.finRange μ).all fun k ↦
      let h := H k (prefixVec (Nat.le_of_lt k.isLt) β)
      decide (evalQuad h 0 + evalQuad h 1 = baseFoldClaim v H β k.val (Nat.le_of_lt k.isLt))
  let baseWord : Fin c → F := baseFoldBaseWord πTop Pi β
  let m0 : F := baseWord ⟨0, hc⟩
  let baseConstOk : Bool := (List.finRange c).all fun j ↦ decide (baseWord j = m0)
  let finalOk : Bool := decide (m0 * eqPrefix z β μ le_rfl = baseFoldClaim v H β μ le_rfl)
  let foldOk : Bool :=
    (List.finRange μ).all fun k ↦
      let prev := baseFoldPrevOracle πTop Pi β k
      let next := Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β)
      let folded := fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) prev
      (List.finRange q).all fun t ↦
        decide (next (J k t) = folded (J k t))
  sumcheckOk && baseConstOk && finalOk && foldOk

private lemma baseFoldClaim_honest_eq {F : Type u} [CommRing F] {μ : ℕ}
    (m : Fin (2 ^ μ) → F) (z β : Fin μ → F) (k : ℕ) (hk : k ≤ μ) :
    baseFoldClaim (mleEval m z) (baseFoldHonestH m z) β k hk =
      eqPrefix z β k hk *
        mleEval (foldMsgPrefix hk m (prefixVec hk β)) (suffixVec hk z) := by
  cases k with
  | zero =>
    simp only [baseFoldClaim, eqPrefix_zero, one_mul, foldMsgPrefix]
    congr 1; funext t; simp [suffixVec]
  | succ k =>
    simp only [baseFoldClaim, baseFoldHonestH]
    have hscale : ∀ (s : F) (q : Fin 3 → F) (x : F),
        evalQuad (fun j ↦ s * q j) x = s * evalQuad q x := fun s q x ↦ by
      simp [evalQuad]; ring
    rw [hscale, evalQuad_honestSumcheckQuad, ← mul_assoc, eqPrefix_succ hk]
    have hpref : (∏ t : Fin k,
        ((1 - z ⟨t.val, lt_trans t.isLt hk⟩) * (1 - prefixVec (Nat.le_of_lt hk) β t) +
          z ⟨t.val, lt_trans t.isLt hk⟩ * prefixVec (Nat.le_of_lt hk) β t)) =
        eqPrefix z β k (Nat.le_of_succ_le hk) := rfl
    rw [hpref]
    have hfm : foldMsg (β ⟨k, hk⟩)
        (fun idx : Fin (2 ^ (μ - 1 - k + 1)) ↦
          foldMsgPrefix (Nat.le_of_lt hk) m (prefixVec (Nat.le_of_lt hk) β)
            (idx.cast (by congr 1; omega))) =
        fun idx : Fin (2 ^ (μ - 1 - k)) ↦
          foldMsgPrefix hk m (prefixVec hk β) (idx.cast (by congr 1; omega)) := by
      have hsub : μ - 1 - k = μ - (k + 1) := by omega
      funext i
      rw [congrFun (foldMsgPrefix_succ_snoc hk m β) (i.cast (congrArg (2 ^ ·) hsub))]
      simp only [foldMsg_apply, splitLeft_apply, splitRight_apply]
      have hfin : ∀ {n : ℕ} (f : Fin n → F) {a b : Fin n}, a.val = b.val → f a = f b :=
        fun f _ _ h ↦ congrArg f (Fin.ext h)
      congr 1; congr 1; apply hfin; simp [hsub]
    have hmle : mleEval (foldMsg (β ⟨k, hk⟩)
          (fun idx : Fin (2 ^ (μ - 1 - k + 1)) ↦
            foldMsgPrefix (Nat.le_of_lt hk) m (prefixVec (Nat.le_of_lt hk) β)
              (idx.cast (by congr 1; omega))))
          (fun t : Fin (μ - 1 - k) ↦ suffixVec hk z (t.cast (by omega))) =
        mleEval (foldMsgPrefix hk m (prefixVec hk β)) (suffixVec hk z) := by
      rw [hfm]
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin (2 ^ n₂) → F) (w : Fin n₂ → F),
          mleEval (fun idx : Fin (2 ^ n₁) ↦ u (idx.cast (congrArg (2 ^ ·) h)))
            (fun j : Fin n₁ ↦ w (j.cast h)) = mleEval u w := by
        rintro n₁ _ rfl u w; rfl
      exact hcast (show μ - 1 - k = μ - (k + 1) by omega)
        (foldMsgPrefix hk m (prefixVec hk β)) (suffixVec hk z)
    rw [hmle]
    ring

/-- **Perfect completeness of coupled BaseFold + Sumcheck**: on any message `m : Fin (2 ^ μ) → F`
and evaluation point `z`, the honest prover passes deterministically for every `(β, J)`. -/
public theorem baseFoldAccepts_honest {F : Type u} [Field F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ q : ℕ} (hc : 1 ≤ c) (fc : FoldableCode F c μ)
    (m : Fin (2 ^ μ) → F) (z : Fin μ → F) (β : Fin μ → F)
    (J : (k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val))) :
    baseFoldAccepts hc fc z (mleEval m z) (fc.encode μ le_rfl m)
      (baseFoldHonestH m z) (baseFoldHonestPi fc m) β J = true := by
  have hsum : ∀ k : Fin μ,
      evalQuad (baseFoldHonestH m z k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
      evalQuad (baseFoldHonestH m z k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 =
        baseFoldClaim (mleEval m z) (baseFoldHonestH m z) β k.val (Nat.le_of_lt k.isLt) := by
    intro k
    rw [baseFoldClaim_honest_eq m z β k.val (Nat.le_of_lt k.isLt)]
    simp only [baseFoldHonestH]
    have hscale : ∀ (s : F) (q : Fin 3 → F) (x : F),
        evalQuad (fun j ↦ s * q j) x = s * evalQuad q x := fun s q x ↦ by
      simp [evalQuad]; ring
    rw [hscale, hscale, evalQuad_honestSumcheckQuad, evalQuad_honestSumcheckQuad]
    have hpref : (∏ t : Fin k.val,
        ((1 - z ⟨t.val, lt_trans t.isLt k.isLt⟩) * (1 - prefixVec (Nat.le_of_lt k.isLt) β t) +
          z ⟨t.val, lt_trans t.isLt k.isLt⟩ * prefixVec (Nat.le_of_lt k.isLt) β t)) =
        eqPrefix z β k.val (Nat.le_of_lt k.isLt) := rfl
    rw [hpref, ← mul_add]
    congr 1
    let cur : Fin (2 ^ ((μ - 1 - k.val) + 1)) → F := fun idx ↦
      foldMsgPrefix (Nat.le_of_lt k.isLt) m (prefixVec (Nat.le_of_lt k.isLt) β)
        (idx.cast (by congr 1; omega))
    change mleEval (foldMsg 0 cur) _ * _ + mleEval (foldMsg 1 cur) _ * _ = _
    rw [foldMsg_zero cur, foldMsg_one cur]
    have hcast_mle : mleEval (foldMsgPrefix (Nat.le_of_lt k.isLt) m
          (prefixVec (Nat.le_of_lt k.isLt) β)) (suffixVec (Nat.le_of_lt k.isLt) z) =
        mleEval cur (fun j : Fin ((μ - 1 - k.val) + 1) ↦
          suffixVec (Nat.le_of_lt k.isLt) z (j.cast (by omega))) := by
      have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u : Fin (2 ^ n₂) → F) (w : Fin n₂ → F),
          mleEval (fun idx : Fin (2 ^ n₁) ↦ u (idx.cast (congrArg (2 ^ ·) h)))
            (fun j : Fin n₁ ↦ w (j.cast h)) = mleEval u w := by rintro n₁ _ rfl u w; rfl
      exact (hcast (show (μ - 1 - k.val) + 1 = μ - k.val by omega) _ _).symm
    rw [hcast_mle, mleEval_succ]
    have hz0 : suffixVec (Nat.le_of_lt k.isLt) z
        (Fin.cast (show (μ - 1 - k.val) + 1 = μ - k.val by omega) 0) = z k := by
      simp [suffixVec]
    have hzrest : (fun j : Fin ((μ - 1 - k.val) + 1) ↦
        suffixVec (Nat.le_of_lt k.isLt) z (j.cast (by omega))) ∘ Fin.succ =
        (fun j : Fin (μ - 1 - k.val) ↦ suffixVec (Nat.succ_le_of_lt k.isLt) z
          (j.cast (by omega))) := by
      funext j; simp only [Function.comp_apply, suffixVec]
      congr 1; ext; simp only [Fin.val_cast, Fin.val_succ]; omega
    have hfmz : foldMsg (z k) cur = (1 - z k) • splitLeft cur + z k • splitRight cur := by
      funext i; simp [foldMsg_apply]
    rw [hz0, hfmz, mleEval_add, mleEval_smul, mleEval_smul, hzrest]; ring
  have hbase_val : ∀ j : Fin c,
      baseFoldBaseWord (fc.encode μ le_rfl m) (baseFoldHonestPi fc m) β j = mleEval m β := by
    intro j; by_cases hμ : 0 < μ
    · simp only [baseFoldBaseWord, hμ, ↓reduceDIte, baseFoldHonestPi]
      have henc0 : ∀ (n : ℕ) (hn : n = 0) (hnle : n ≤ μ) (u : Fin (2 ^ n) → F)
          (idx : Fin (c * 2 ^ n)), fc.encode n hnle u idx = u ⟨0, by positivity⟩ := by
        rintro n rfl hnle u idx; exact fc.encode_zero hnle u idx
      rw [henc0 (μ - 1 - (μ - 1)) (by omega)]
      have hβ : prefixVec (show μ - 1 + 1 ≤ μ by omega) β =
          β ∘ Fin.cast (show μ - 1 + 1 = μ by omega) := rfl
      have hcast_f : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hk₁ : k₁ ≤ μ) (hk₂ : k₂ ≤ μ) (v : Fin k₂ → F),
          foldMsgPrefix hk₁ m (v ∘ Fin.cast hk) ⟨0, by positivity⟩ =
            foldMsgPrefix hk₂ m v ⟨0, by positivity⟩ := by rintro k₁ _ rfl _ _ v; rfl
      have h0eq : (⟨0, by positivity⟩ : Fin (2 ^ (μ - 1 - (μ - 1)))).cast
            (show 2 ^ (μ - 1 - (μ - 1)) = 2 ^ (μ - (μ - 1 + 1)) by congr 1; omega) =
          ⟨0, by positivity⟩ := rfl
      rw [h0eq, hβ, hcast_f (show μ - 1 + 1 = μ by omega) _ le_rfl β]
      exact foldMsgPrefix_full m β
    · have hμ0 : μ = 0 := by omega
      subst hμ0; simp [baseFoldBaseWord, fc.encode_zero]
  have hfold_ok : ∀ (k : Fin μ) (j : Fin (c * 2 ^ (μ - 1 - k.val))),
      baseFoldHonestPi fc m k (prefixVec (Nat.succ_le_of_lt k.isLt) β) j =
        fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k)
          (baseFoldPrevOracle (fc.encode μ le_rfl m) (baseFoldHonestPi fc m) β k) j := by
    intro k j
    have hprev_eq : baseFoldPrevOracle (fc.encode μ le_rfl m) (baseFoldHonestPi fc m) β k =
        fc.encode ((μ - 1 - k.val) + 1) (by omega)
          (fun idx : Fin (2 ^ ((μ - 1 - k.val) + 1)) ↦
            foldMsgPrefix (Nat.le_of_lt k.isLt) m (prefixVec (Nat.le_of_lt k.isLt) β)
              (idx.cast (by congr 1; omega))) := by
      have henc_cast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (hn₁ : n₁ ≤ μ) (hn₂ : n₂ ≤ μ)
          (u : Fin (2 ^ n₂) → F),
          (fun idx : Fin (c * 2 ^ n₁) ↦ fc.encode n₂ hn₂ u (idx.cast (by rw [h]))) =
            fc.encode n₁ hn₁ (fun idx : Fin (2 ^ n₁) ↦ u (idx.cast (by rw [h]))) := by
        rintro n₁ _ rfl _ _ u; rfl
      by_cases hk0 : k.val = 0
      · simp only [baseFoldPrevOracle, hk0, ↓reduceDIte]
        rw [henc_cast (show (μ - 1 - k.val) + 1 = μ by omega) (by omega) le_rfl m]
        congr 1; funext idx
        have hfp0 : ∀ {k₀ : ℕ} (hk₀ : k₀ = 0) (hle : k₀ ≤ μ) (v : Fin k₀ → F)
            (i : Fin (2 ^ (μ - k₀))),
            foldMsgPrefix hle m v i = m (i.cast (by congr 1; omega)) := by
          rintro _ rfl _ _ _; simp [foldMsgPrefix]
        rw [hfp0 hk0]; rfl
      · simp only [baseFoldPrevOracle, hk0, ↓reduceDIte, baseFoldHonestPi]
        rw [henc_cast (show (μ - 1 - k.val) + 1 = μ - 1 - (k.val - 1) by omega)
          (by omega) (by omega)]
        congr 1; funext idx
        have hfp_eq : ∀ {k₁ k₂ : ℕ} (h : k₁ = k₂) (h1 : k₁ ≤ μ) (h2 : k₂ ≤ μ)
            (i : Fin (2 ^ (μ - k₁))),
            foldMsgPrefix h1 m (prefixVec h1 β) i =
              foldMsgPrefix h2 m (prefixVec h2 β) (i.cast (by congr 1; omega)) := by
          rintro k₁ _ rfl _ _ _; rfl
        exact hfp_eq (show k.val - 1 + 1 = k.val by omega) _ _ _
    rw [hprev_eq, fc.foldCode_encode h2 ⟨μ - 1 - k.val, by omega⟩ (β k)]
    simp only [baseFoldHonestPi]
    refine congrFun (congrArg (fc.encode (μ - 1 - k.val) (by omega)) ?_) j
    have hsub : μ - 1 - k.val = μ - (k.val + 1) := by omega
    funext idx
    rw [congrFun (foldMsgPrefix_succ_snoc (Nat.succ_le_of_lt k.isLt) m β)
      (idx.cast (congrArg (2 ^ ·) hsub))]
    simp only [foldMsg_apply, splitLeft_apply, splitRight_apply]
    have hfin : ∀ {n : ℕ} (f : Fin n → F) {a b : Fin n}, a.val = b.val → f a = f b :=
      fun f _ _ h ↦ congrArg f (Fin.ext h)
    congr 1; congr 1; apply hfin; simp [hsub]
  simp only [baseFoldAccepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨fun k _ ↦ hsum k, fun j _ ↦ ?_⟩, ?_⟩, fun k _ t _ ↦ hfold_ok k (J k t)⟩
  · rw [hbase_val j, hbase_val ⟨0, hc⟩]
  · rw [hbase_val ⟨0, hc⟩, baseFoldClaim_honest_eq m z β μ le_rfl]
    have hm0 : mleEval (foldMsgPrefix le_rfl m (prefixVec le_rfl β)) (suffixVec le_rfl z) =
        mleEval m β := by
      have hcast : ∀ {n : ℕ} (h : n = 0) (u : Fin (2 ^ n) → F) (w : Fin n → F),
          mleEval u w = u ⟨0, by positivity⟩ := by rintro _ rfl u w; simp
      rw [hcast (Nat.sub_self μ)]; exact foldMsgPrefix_full m β
    rw [hm0, mul_comm]

private lemma real_exp_neg_eight_lt : Real.exp (-8) < (1 : ℝ) / 1000 := by
  have h8 : (1000 : ℝ) < Real.exp 8 := by
    have hp : ((5 : ℝ) / 2) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)
    rw [← Real.exp_natCast_mul] at hp; norm_num at hp; linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 8) (by norm_num)]; linarith

private lemma quad_eval_agreement_le {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h1 h2 : Fin 3 → F) (hne : ∃ x : F, evalQuad h1 x ≠ evalQuad h2 x) :
    (Finset.univ.filter fun x : F ↦ evalQuad h1 x = evalQuad h2 x).card ≤ 2 := by
  let p1 : Polynomial F :=
    Polynomial.C (h1 0) + Polynomial.C (h1 1) * Polynomial.X +
      Polynomial.C (h1 2) * Polynomial.X ^ 2
  let p2 : Polynomial F :=
    Polynomial.C (h2 0) + Polynomial.C (h2 1) * Polynomial.X +
      Polynomial.C (h2 2) * Polynomial.X ^ 2
  have hev1 : ∀ x : F, p1.eval x = evalQuad h1 x := fun x ↦ by simp [p1, evalQuad, sq]; ring
  have hev2 : ∀ x : F, p2.eval x = evalQuad h2 x := fun x ↦ by simp [p2, evalQuad, sq]; ring
  have hpne : p1 ≠ p2 := fun hEq ↦ by
    obtain ⟨x, hx⟩ := hne; exact hx (by rw [← hev1, ← hev2, hEq])
  have hdeg : ∀ h : Fin 3 → F,
      (Polynomial.C (h 0) + Polynomial.C (h 1) * Polynomial.X +
        Polynomial.C (h 2) * Polynomial.X ^ 2).natDegree ≤ 2 := fun h ↦ by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hsub : (Finset.univ.filter fun x : F ↦ evalQuad h1 x = evalQuad h2 x).val ⊆
      (p1 - p2).roots := fun x hx ↦ by
    rw [Finset.mem_val, Finset.mem_filter] at hx
    rw [Polynomial.mem_roots (sub_ne_zero.mpr hpne), Polynomial.IsRoot, Polynomial.eval_sub,
      hev1, hev2, sub_eq_zero]
    exact hx.2
  calc (Finset.univ.filter fun x : F ↦ evalQuad h1 x = evalQuad h2 x).card
      ≤ (p1 - p2).roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr hsub)
    _ ≤ (p1 - p2).natDegree := Polynomial.card_roots' _
    _ ≤ max p1.natDegree p2.natDegree := Polynomial.natDegree_sub_le _ _
    _ ≤ 2 := max_le (hdeg h1) (hdeg h2)

private lemma baseFold_query_pass_prob_le {F : Type u} [Field F] [DecidableEq F]
    {c μ : ℕ} [NeZero c] (q : ℕ) (fc : FoldableCode F c μ)
    (πTop : Fin (c * 2 ^ μ) → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (β : Fin μ → F) {γ : ℝ}
    (hsum_ge : γ ≤ ∑ k : Fin μ,
      finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
        (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k))) :
    (uniformPMF
      ((k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val)))).toOuterMeasure
      {J | ∀ (k : Fin μ) (t : Fin q),
        Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β) (J k t) =
          fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k) (J k t)} ≤
      ENNReal.ofReal (Real.exp (-(q : ℝ) * γ)) := by
  classical
  let αType := (k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val))
  let goodSet (k : Fin μ) : Finset (Fin (c * 2 ^ (μ - 1 - k.val))) :=
    Finset.univ.filter fun j ↦
      Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β) j =
        fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k) j
  let passFinset : Finset αType :=
    Fintype.piFinset fun k ↦ Fintype.piFinset fun _ : Fin q ↦ goodSet k
  have hsub : {J : αType | ∀ (k : Fin μ) (t : Fin q),
      Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β) (J k t) =
        fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k) (J k t)} ⊆
      (passFinset : Set αType) := fun J hJ ↦ by
    rw [Finset.mem_coe, Fintype.mem_piFinset]; intro k; rw [Fintype.mem_piFinset]
    intro t; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hJ k t⟩
  have hcard_pass : (passFinset.card : ℝ) / (Fintype.card αType : ℝ) =
      ∏ k : Fin μ, (1 - finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
        (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k))) ^ q := by
    have hnum : passFinset.card = ∏ k : Fin μ, (goodSet k).card ^ q := by
      dsimp only [passFinset]; rw [Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun k _ ↦ Fintype.card_piFinset_const (goodSet k) _
    have hden : Fintype.card αType = ∏ k : Fin μ, (c * 2 ^ (μ - 1 - k.val)) ^ q := by
      simp [αType]
    rw [hnum, hden]; push_cast; rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← div_pow]; congr 1
    have hadd : (goodSet k).card +
        hammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
          (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) =
        c * 2 ^ (μ - 1 - k.val) := by
      unfold goodSet hammingDist
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (fun j : Fin (c * 2 ^ (μ - 1 - k.val)) ↦
          Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β) j =
            fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k) j)
    have hc0 : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
    have hpos : (0 : ℝ) < ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ) := by positivity
    rw [finRelHammingDist_eq_div]
    have h' : ((goodSet k).card : ℝ) +
        (hammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
          (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) : ℝ) =
        ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ) := by exact_mod_cast hadd
    have hreal : ((goodSet k).card : ℝ) = ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ) -
        (hammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
          (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) : ℝ) := by
      linarith
    rw [show (c : ℝ) * 2 ^ (μ - 1 - k.val) = ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ) by
      push_cast; rfl, hreal, sub_div, div_self hpos.ne']
  have hdens_le : (passFinset.dens : ℝ) ≤ Real.exp (-(q : ℝ) * γ) := by
    rw [show (passFinset.dens : ℝ) = (passFinset.card : ℝ) / (Fintype.card αType : ℝ) by
      simp [Finset.dens_eq_card_div_card], hcard_pass]
    let d (k : Fin μ) : ℝ := finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
      (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k))
    have hterm : ∀ k : Fin μ, 0 ≤ (1 - d k) ^ q ∧
        (1 - d k) ^ q ≤ Real.exp (-(q : ℝ) * d k) := fun k ↦ by
      have hc0 : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
      have hle1 : d k ≤ 1 :=
        finRelHammingDist_le_one (by positivity : 0 < c * 2 ^ (μ - 1 - k.val)) _ _
      have hexp := Real.add_one_le_exp (-d k)
      refine ⟨pow_nonneg (by linarith) _, ?_⟩
      calc (1 - d k) ^ q ≤ (Real.exp (-d k)) ^ q := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = Real.exp (-(q : ℝ) * d k) := by rw [← Real.exp_natCast_mul]; ring_nf
    have hstep : ∀ s : Finset (Fin μ), (∏ k ∈ s, (1 - d k) ^ q) ≤
        ∏ k ∈ s, Real.exp (-(q : ℝ) * d k) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hterm a).2 ih (Finset.prod_nonneg fun k _ ↦ (hterm k).1)
          (le_trans (hterm a).1 (hterm a).2)
    calc (∏ k : Fin μ, (1 - d k) ^ q)
        ≤ ∏ k : Fin μ, Real.exp (-(q : ℝ) * d k) := hstep Finset.univ
      _ = Real.exp (-(q : ℝ) * ∑ k : Fin μ, d k) := by rw [← Real.exp_sum, ← Finset.mul_sum]
      _ ≤ Real.exp (-(q : ℝ) * γ) := Real.exp_le_exp.mpr <| by
          have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q; nlinarith
  exact toOuterMeasure_uniformOfFintype_le_of_dens_le _ passFinset
    hsub hdens_le

private lemma sigma_subtype_heq {α β : Type*} (Q : α → β → Prop) {x₁ x₂ : α} (hx : x₁ = x₂)
    {a b : β} (hab : a = b) (ha : Q x₁ a) (hb : Q x₂ b) :
    (⟨a, ha⟩ : {v : β // Q x₁ v}) ≍ (⟨b, hb⟩ : {v : β // Q x₂ v}) := by
  subst hx; subst hab; rfl

private lemma uniform_bad_round_prob_le {F : Type u} [Field F] [Fintype F]
    {μ : ℕ} (k : Fin μ) (P : (Fin k.val → F) → F → Prop) [∀ pre, DecidablePred (P pre)]
    (B : ℕ) (hB : ∀ pre : Fin k.val → F, (Finset.univ.filter fun α : F ↦ P pre α).card ≤ B) :
    (uniformPMF (Fin μ → F)).toOuterMeasure
      {β | P (prefixVec (Nat.le_of_lt k.isLt) β) (β k)} ≤
      (B : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
  classical
  refine toOuterMeasure_uniformOfFintype_le_div
    (Fintype.card_pos (α := F)) ?_
  let restEquiv : (Fin μ → F) ≃ F × ({j : Fin μ // j ≠ k} → F) :=
    { toFun := fun β ↦ (β k, fun j ↦ β j.val)
      invFun := fun p j ↦ if hj : j = k then p.1 else p.2 ⟨j, hj⟩
      left_inv := fun β ↦ by funext j; by_cases hj : j = k <;> simp [hj]
      right_inv := fun ⟨a, f⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.property]) }
  have hcard_eq : (Finset.univ.filter fun β : Fin μ → F ↦
      P (prefixVec (Nat.le_of_lt k.isLt) β) (β k)).card =
      ∑ f : {j : Fin μ // j ≠ k} → F, (Finset.univ.filter fun α : F ↦
          P (prefixVec (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f))) α).card := by
    rw [← Fintype.card_subtype]
    have heq : Fintype.card {β : Fin μ → F // P (prefixVec (Nat.le_of_lt k.isLt) β) (β k)} =
        Fintype.card (Σ f : {j : Fin μ // j ≠ k} → F,
          {α : F // P (prefixVec (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f))) α}) :=
      Fintype.card_congr
        { toFun := fun ⟨β, hβ⟩ ↦ ⟨fun j ↦ β j.val, ⟨β k, by
            have hinv : restEquiv.symm (β k, fun j ↦ β j.val) = β := restEquiv.left_inv β
            simpa [hinv] using hβ⟩⟩
          invFun := fun ⟨f, ⟨α, hα⟩⟩ ↦ ⟨restEquiv.symm (α, f), by simpa [restEquiv] using hα⟩
          left_inv := fun ⟨β, _⟩ ↦ by ext j; by_cases hj : j = k <;> simp [restEquiv, hj]
          right_inv := fun ⟨f, ⟨α, hα⟩⟩ ↦ by
            have hf : (fun j : {j : Fin μ // j ≠ k} ↦ restEquiv.symm (α, f) j.val) = f :=
              funext fun j ↦ by simp [restEquiv, j.property]
            exact Sigma.ext hf (sigma_subtype_heq
              (fun g a ↦ P (prefixVec (Nat.le_of_lt k.isLt) (restEquiv.symm (a, g))) a)
              hf (by simp [restEquiv]) _ hα) }
    rw [heq, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun f _ ↦ by rw [Fintype.card_subtype]
  have hpre_indep : ∀ (f : {j : Fin μ // j ≠ k} → F) (α : F),
      prefixVec (Nat.le_of_lt k.isLt) (restEquiv.symm (α, f)) =
        fun t : Fin k.val ↦ f ⟨⟨t.val, lt_trans t.isLt k.isLt⟩, fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega⟩ := fun f α ↦ funext fun t ↦ by
    have hne : (⟨t.val, lt_trans t.isLt k.isLt⟩ : Fin μ) ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp [prefixVec, restEquiv, hne]
  have hsum_le : (Finset.univ.filter fun β : Fin μ → F ↦
      P (prefixVec (Nat.le_of_lt k.isLt) β) (β k)).card ≤
      B * Fintype.card ({j : Fin μ // j ≠ k} → F) := by
    rw [hcard_eq]
    calc _ ≤ ∑ _f : {j : Fin μ // j ≠ k} → F, B :=
            Finset.sum_le_sum fun f _ ↦ by simp_rw [hpre_indep f]; exact hB _
      _ = B * Fintype.card ({j : Fin μ // j ≠ k} → F) := by simp [mul_comm]
  rw [Fintype.card_congr restEquiv, Fintype.card_prod]
  calc Fintype.card F * (Finset.univ.filter fun β : Fin μ → F ↦
          P (prefixVec (Nat.le_of_lt k.isLt) β) (β k)).card
      ≤ Fintype.card F * (B * Fintype.card ({j : Fin μ // j ≠ k} → F)) :=
        Nat.mul_le_mul_left _ hsum_le
    _ = B * (Fintype.card F * Fintype.card ({j : Fin μ // j ≠ k} → F)) := by ring

/-- **General soundness of coupled BaseFold + Sumcheck**: for any foldable code with `1 ≤ c`
and relative minimum distance at least `δ` at every level, any proximity parameter `γ > 0` with
`4 * γ ≤ δ`, and any query count `q : ℕ`, if either `πTop` is `> γ`-far from `C_μ` or `πTop` is
`≤ γ`-close to `fc.encode μ le_rfl m*` with `mleEval m* z ≠ v`, then against any causal prover
`(H, Pi)`, `baseFoldAccepts` accepts with probability at most
`(3 * μ + ⌊γ * c * 2 ^ μ⌋₊) / |F| + exp(-q * γ)`. -/
public theorem baseFold_soundness {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ : ℕ} [NeZero c] (q : ℕ) (fc : FoldableCode F c μ)
    {δ γ : ℝ} (hγ : 0 < γ) (h4γ : 4 * γ ≤ δ)
    (hdist : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      δ * ((c * 2 ^ j : ℕ) : ℝ) ≤ (hammingNorm (fc.encode j hj m) : ℝ))
    (z : Fin μ → F) (v : F) (πTop : Fin (c * 2 ^ μ) → F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse : γ < relHammingDistSet πTop (fc.codeSubmodule μ le_rfl : Set _) ∨
      ∃ mStar : Fin (2 ^ μ) → F,
        finRelHammingDist πTop (fc.encode μ le_rfl mStar) ≤ γ ∧ mleEval mStar z ≠ v) :
    (uniformPMF
      ((Fin μ → F) × ((k : Fin μ) → Fin q →
        Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {p | baseFoldAccepts (Nat.pos_of_ne_zero (NeZero.ne c)) fc z v πTop H Pi p.1 p.2 = true} ≤
      ((3 * μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal (Real.exp (-(q : ℝ) * γ)) := by
  classical
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have h3γ : 3 * γ ≤ δ := by linarith
  let BadFold (β : Fin μ → F) : Prop :=
    ∃ k : Fin μ,
      relHammingDistSet
        (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k))
        (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _) <
      min (relHammingDistSet (baseFoldPrevOracle πTop Pi β k)
            (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ
  have hBadFold_prob : (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadFold β} ≤
      ((μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
    have hsub : {β : Fin μ → F | BadFold β} ⊆ ⋃ k : Fin μ, {β : Fin μ → F |
        relHammingDistSet
          (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k))
          (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _) <
        min (relHammingDistSet (baseFoldPrevOracle πTop Pi β k)
              (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ} :=
      fun _ ⟨k, hk⟩ ↦ Set.mem_iUnion.mpr ⟨k, hk⟩
    have hprev_eq_pre : ∀ (k : Fin μ) (β : Fin μ → F),
        baseFoldPrevOracle πTop Pi β k =
          if hk0 : k.val = 0 then fun idx ↦ πTop (idx.cast (by congr 1; congr 1; omega))
          else fun idx ↦ Pi ⟨k.val - 1, by omega⟩
            (fun t ↦ prefixVec (Nat.le_of_lt k.isLt) β
              ⟨t.val, by have ht := t.isLt; simp only at ht; omega⟩)
            (idx.cast (by congr 1; congr 1; dsimp only; omega)) := by
      intro k β; by_cases hk0 : k.val = 0 <;>
        simp only [baseFoldPrevOracle, hk0, ↓reduceDIte, prefixVec]; funext idx; rfl
    have hunion : (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadFold β} ≤
        ∑ k : Fin μ, ((⌈γ * ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ)⌉₊ : ℝ≥0∞) /
            (Fintype.card F : ℝ≥0∞)) := by
      calc (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadFold β}
          ≤ (uniformPMF (Fin μ → F)).toOuterMeasure (⋃ k : Fin μ, _) :=
            MeasureTheory.measure_mono hsub
        _ ≤ ∑ k : Fin μ, (uniformPMF (Fin μ → F)).toOuterMeasure _ :=
            MeasureTheory.measure_iUnion_fintype_le _ _
        _ ≤ ∑ k : Fin μ, _ := Finset.sum_le_sum fun k _ ↦ by
            let prevOf (pre : Fin k.val → F) : Fin (c * 2 ^ ((μ - 1 - k.val) + 1)) → F :=
              if hk0 : k.val = 0 then fun idx ↦ πTop (idx.cast (by congr 1; congr 1; omega))
              else fun idx ↦ Pi ⟨k.val - 1, by omega⟩
                (fun t ↦ pre ⟨t.val, by have ht := t.isLt; simp only at ht; omega⟩)
                (idx.cast (by congr 1; congr 1; dsimp only; omega))
            have hEqSet : {β : Fin μ → F |
                relHammingDistSet
                  (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k))
                  (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _) <
                min (relHammingDistSet (baseFoldPrevOracle πTop Pi β k)
                      (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ} =
              {β : Fin μ → F |
                relHammingDistSet
                  (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k)
                    (prevOf (prefixVec (Nat.le_of_lt k.isLt) β)))
                  (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _) <
                min (relHammingDistSet (prevOf (prefixVec (Nat.le_of_lt k.isLt) β))
                      (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ} := by
              ext β; simp only [Set.mem_ofPred_eq, prevOf, hprev_eq_pre k β]
            rw [hEqSet]
            exact uniform_bad_round_prob_le k (fun pre α ↦
                relHammingDistSet (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ α (prevOf pre))
                  (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _) <
                min (relHammingDistSet (prevOf pre)
                      (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ)
              ⌈γ * ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ)⌉₊
              (fun pre ↦ card_bad_fold_le_of_relDist h2 hc1 fc hγ h3γ hdist
                ⟨μ - 1 - k.val, by omega⟩ (prevOf pre))
    have hsum_nat : (∑ k : Fin μ, ⌈γ * ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ)⌉₊) ≤
        μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ := by
      have hgeo : ∀ n : ℕ, ∑ j : Fin n, 2 ^ j.val ≤ 2 ^ n := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [Fin.sum_univ_castSucc, pow_succ]; simp; omega
      have hbij : ∑ k : Fin μ, ⌈γ * ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ)⌉₊ =
          ∑ j : Fin μ, ⌈γ * ((c * 2 ^ j.val : ℕ) : ℝ)⌉₊ :=
        Fintype.sum_equiv Fin.revPerm _ _ fun k ↦ by
          simp only [Fin.revPerm_apply, Fin.val_rev, Nat.sub_sub, Nat.add_comm 1]
      rw [hbij]
      have hreal : ((∑ j : Fin μ, ⌈γ * ((c * 2 ^ j.val : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) ≤
          γ * ((c * 2 ^ μ : ℕ) : ℝ) + (μ : ℝ) := by
        rw [Nat.cast_sum]
        calc ∑ j : Fin μ, (⌈γ * ((c * 2 ^ j.val : ℕ) : ℝ)⌉₊ : ℝ)
            ≤ ∑ j : Fin μ, (γ * ((c * 2 ^ j.val : ℕ) : ℝ) + 1) :=
              Finset.sum_le_sum fun j _ ↦ (Nat.ceil_lt_add_one (by positivity)).le
          _ = γ * (c : ℝ) * (∑ j : Fin μ, ((2 ^ j.val : ℕ) : ℝ)) + (μ : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]; simp only [Nat.cast_mul, ← mul_assoc, ← Finset.mul_sum]
          _ ≤ γ * (c : ℝ) * ((2 ^ μ : ℕ) : ℝ) + (μ : ℝ) := by
              nlinarith [show (∑ j : Fin μ, ((2 ^ j.val : ℕ) : ℝ)) ≤ ((2 ^ μ : ℕ) : ℝ)
                by exact_mod_cast hgeo μ, mul_nonneg hγ.le (Nat.cast_nonneg c)]
          _ = γ * ((c * 2 ^ μ : ℕ) : ℝ) + (μ : ℝ) := by push_cast; ring
      have hfl := Nat.le_floor hreal
      rwa [Nat.floor_add_natCast (by positivity), add_comm] at hfl
    calc (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadFold β}
        ≤ ∑ k : Fin μ, ((⌈γ * ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ)⌉₊ : ℝ≥0∞) /
            (Fintype.card F : ℝ≥0∞)) := hunion
      _ = ((∑ k : Fin μ, ⌈γ * ((c * 2 ^ (μ - 1 - k.val) : ℕ) : ℝ)⌉₊ : ℕ) : ℝ≥0∞) /
            (Fintype.card F : ℝ≥0∞) := by
          simp_rw [ENNReal.div_eq_inv_mul]; rw [Nat.cast_sum, Finset.mul_sum]
      _ ≤ ((μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by gcongr
  have htele : ∀ (β : Fin μ → F), ¬ BadFold β →
      (∀ j : Fin c, baseFoldBaseWord πTop Pi β j = baseFoldBaseWord πTop Pi β ⟨0, hc1⟩) →
      ∀ (k₀ : ℕ) (hk₀ : k₀ ≤ μ),
        γ ≤
          (if h0 : k₀ = 0 then relHammingDistSet πTop (fc.codeSubmodule μ le_rfl : Set _)
           else relHammingDistSet
             (Pi ⟨k₀ - 1, by omega⟩ (prefixVec (by dsimp only; omega) β))
             (fc.codeSubmodule (μ - 1 - (k₀ - 1)) (by omega) : Set _)) →
        γ ≤ ∑ k : Fin μ,
          finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
            (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) := by
    intro β hgoodF hbaseConst k₀ hk₀ hfar0
    let τ (j : ℕ) (hj : j ≤ μ) : ℝ :=
      min (if hj0 : j = 0 then relHammingDistSet πTop (fc.codeSubmodule μ le_rfl : Set _)
           else relHammingDistSet
             (Pi ⟨j - 1, by omega⟩ (prefixVec (by dsimp only; omega) β))
             (fc.codeSubmodule (μ - 1 - (j - 1)) (by omega) : Set _)) γ
    have hτ_k₀ : τ k₀ hk₀ = γ := min_eq_right hfar0
    have hτ_μ : τ μ le_rfl = 0 := by
      have hzero : (if hμ0 : μ = 0 then relHammingDistSet πTop (fc.codeSubmodule μ le_rfl : Set _)
          else relHammingDistSet
            (Pi ⟨μ - 1, by omega⟩ (prefixVec (by dsimp only; omega) β))
            (fc.codeSubmodule (μ - 1 - (μ - 1)) (by omega) : Set _)) = 0 := by
        by_cases hμ0 : μ = 0
        · subst hμ0; simp only [↓reduceDIte]
          refine relHammingDistSet_eq_zero_of_mem ((fc.mem_codeSubmodule_iff 0 le_rfl πTop).mpr
            ⟨fun _ ↦ πTop ⟨0, by positivity⟩, funext fun idx ↦ ?_⟩)
          have hidx : idx = (⟨idx.val, by simpa using idx.isLt⟩ : Fin c).cast (by simp) := rfl
          rw [hidx, fc.encode_zero le_rfl]
          have hbc := (hbaseConst ⟨idx.val, by simpa using idx.isLt⟩).symm
          simp only [baseFoldBaseWord, Nat.not_lt_zero, ↓reduceDIte] at hbc; simpa using hbc
        · simp only [hμ0, ↓reduceDIte]
          have hposμ : 0 < μ := by omega
          have heq0 : ∀ {n : ℕ} (h : n = 0) (hle : n ≤ μ) (w : Fin (c * 2 ^ n) → F),
              (∀ j : Fin c, w (j.cast (by rw [h, pow_zero, mul_one])) =
                w ((⟨0, hc1⟩ : Fin c).cast (by rw [h, pow_zero, mul_one]))) →
              w ∈ fc.codeSubmodule n hle := by
            rintro n rfl hle w hw
            refine (fc.mem_codeSubmodule_iff 0 hle w).mpr
              ⟨fun _ ↦ w ((⟨0, hc1⟩ : Fin c).cast (by simp)), funext fun idx ↦ ?_⟩
            have hidx : idx = (⟨idx.val, by simpa using idx.isLt⟩ : Fin c).cast (by simp) := rfl
            rw [hidx, fc.encode_zero hle]; exact (hw ⟨idx.val, by simpa using idx.isLt⟩).symm
          exact relHammingDistSet_eq_zero_of_mem (heq0 (show μ - 1 - (μ - 1) = 0 by omega)
            (by omega) (Pi ⟨μ - 1, by omega⟩ (prefixVec (by dsimp only; omega) β))
            (fun j ↦ by simpa [baseFoldBaseWord, hposμ] using hbaseConst j))
      simp [τ, hzero, min_eq_left hγ.le]
    have hstep : ∀ k : Fin μ,
        τ k.val (Nat.le_of_lt k.isLt) - τ (k.val + 1) (Nat.succ_le_of_lt k.isLt) ≤
          finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
            (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) := by
      intro k
      let cur := Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β)
      let folded := fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)
      let Ccur : Set (Fin (c * 2 ^ (μ - 1 - k.val)) → F) :=
        (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _)
      have hnotB : min (relHammingDistSet (baseFoldPrevOracle πTop Pi β k)
            (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ ≤
          relHammingDistSet folded Ccur := by
        by_contra hlt; exact hgoodF ⟨k, lt_of_not_ge hlt⟩
      have hτ_prev : τ k.val (Nat.le_of_lt k.isLt) =
          min (relHammingDistSet (baseFoldPrevOracle πTop Pi β k)
            (fc.codeSubmodule ((μ - 1 - k.val) + 1) (by omega) : Set _)) γ := by
        dsimp [τ]; congr 1
        have hcast_dist : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (h1 : n₁ ≤ μ) (h2 : n₂ ≤ μ)
            (w : Fin (c * 2 ^ n₂) → F),
            relHammingDistSet (fun idx : Fin (c * 2 ^ n₁) ↦ w (idx.cast (by rw [h])))
              (fc.codeSubmodule n₁ h1 : Set _) =
              relHammingDistSet w (fc.codeSubmodule n₂ h2 : Set _) := by
          rintro n₁ _ rfl _ _ w; rfl
        by_cases hk0 : k.val = 0
        · simp only [hk0, ↓reduceDIte, baseFoldPrevOracle]
          exact (hcast_dist (show (μ - 1 - k.val) + 1 = μ by omega) (by omega) le_rfl πTop).symm
        · simp only [hk0, ↓reduceDIte, baseFoldPrevOracle]
          exact (hcast_dist (show (μ - 1 - k.val) + 1 = μ - 1 - (k.val - 1) by omega)
            (by omega) (by omega) _).symm
      have hτ_next_le : relHammingDistSet folded Ccur ≤
          finRelHammingDist cur folded + relHammingDistSet cur Ccur := by
        obtain ⟨cw, hcw_mem, hcw_eq⟩ := exists_mem_relHammingDistSet_eq (u := cur)
          ⟨0, (fc.codeSubmodule (μ - 1 - k.val) (by omega)).zero_mem⟩
        calc relHammingDistSet folded Ccur
            ≤ finRelHammingDist folded cw := relHammingDistSet_le_of_mem hcw_mem
          _ ≤ finRelHammingDist folded cur + finRelHammingDist cur cw :=
              finRelHammingDist_triangle folded cur cw
          _ = finRelHammingDist cur folded + relHammingDistSet cur Ccur := by
              rw [finRelHammingDist_comm folded cur, hcw_eq]
      have hτ_le1 : τ k.val (Nat.le_of_lt k.isLt) ≤ γ := min_le_right _ _
      by_cases hbig : γ ≤ relHammingDistSet cur Ccur
      · have hτn : τ (k.val + 1) (Nat.succ_le_of_lt k.isLt) = γ := min_eq_right hbig
        have hnn := finRelHammingDist_nonneg cur folded; linarith
      · have hτn : τ (k.val + 1) (Nat.succ_le_of_lt k.isLt) = relHammingDistSet cur Ccur :=
          min_eq_left (le_of_not_ge hbig)
        linarith
    have hτ_congr : ∀ {j₁ j₂ : ℕ} (h : j₁ = j₂) (h1 : j₁ ≤ μ) (h2 : j₂ ≤ μ),
        τ j₁ h1 = τ j₂ h2 := by rintro j₁ _ rfl _ _; rfl
    have htele_from : ∀ (d : ℕ) (hd : k₀ + d ≤ μ),
        τ k₀ hk₀ - τ (k₀ + d) hd ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin μ ↦ k₀ ≤ k.val ∧ k.val < k₀ + d),
            finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
              (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) := by
      intro d; induction d with
      | zero =>
        intro hd; rw [hτ_congr (by omega) hd hk₀, sub_self]
        exact Finset.sum_nonneg fun _ _ ↦ finRelHammingDist_nonneg _ _
      | succ d ihd =>
        intro hd
        have hstep_d := hstep ⟨k₀ + d, by omega⟩; have ih := ihd (by omega)
        have hfilt : Finset.univ.filter (fun k : Fin μ ↦ k₀ ≤ k.val ∧ k.val < k₀ + (d + 1)) =
            insert ⟨k₀ + d, by omega⟩
              (Finset.univ.filter (fun k : Fin μ ↦ k₀ ≤ k.val ∧ k.val < k₀ + d)) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp),
          hτ_congr (j₂ := k₀ + d + 1) (by omega) hd (by omega)]
        linarith
    have hfull := htele_from (μ - k₀) (by omega)
    rw [hτ_k₀, (hτ_congr (by omega) (by omega) le_rfl).trans hτ_μ, sub_zero] at hfull
    exact hfull.trans (Finset.sum_le_univ_sum_of_nonneg fun k ↦ finRelHammingDist_nonneg _ _)
  rcases hfalse with hfarTop | ⟨mStar, hcloseTop, hvalNe⟩
  · refine (toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun β ↦ ¬ BadFold β) (fun p ↦ baseFoldAccepts hc1 fc z v πTop H Pi p.1 p.2 = true)
      (p_top := ((μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (p_bot := ENNReal.ofReal (Real.exp (-(q : ℝ) * γ))) ?_ ?_).trans ?_
    · simpa only [not_not] using hBadFold_prob
    · intro β hgoodF
      by_cases hbc : ∀ j : Fin c,
          baseFoldBaseWord πTop Pi β j = baseFoldBaseWord πTop Pi β ⟨0, hc1⟩
      · have hsum := htele β hgoodF hbc 0 (Nat.zero_le μ) (by simpa using hfarTop.le)
        refine (MeasureTheory.measure_mono ?_).trans
          (baseFold_query_pass_prob_le q fc πTop Pi β hsum)
        intro J hJ k t
        simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, baseFoldAccepts,
          Bool.and_eq_true, List.all_eq_true] at hJ
        exact of_decide_eq_true (hJ.2 k (List.mem_finRange k) t (List.mem_finRange t))
      · have hemp : {J : (k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val)) |
            baseFoldAccepts hc1 fc z v πTop H Pi β J = true} = ∅ := by
          ext J; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hacc
          simp only [baseFoldAccepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hacc
          exact hbc fun j ↦ hacc.1.1.2 j (List.mem_finRange j)
        dsimp only [Equiv.refl_symm, Equiv.refl_apply]; rw [hemp]; simp
    · gcongr; omega
  · let honestClaim (k : ℕ) (hk : k ≤ μ) (β : Fin μ → F) : F :=
      eqPrefix z β k hk * mleEval (foldMsgPrefix hk mStar (prefixVec hk β)) (suffixVec hk z)
    let BadSum (β : Fin μ → F) : Prop :=
      ∃ k : Fin μ, baseFoldClaim v H β k.val (Nat.le_of_lt k.isLt) ≠
          honestClaim k.val (Nat.le_of_lt k.isLt) β ∧
        evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
          evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 =
            baseFoldClaim v H β k.val (Nat.le_of_lt k.isLt) ∧
        baseFoldClaim v H β (k.val + 1) (Nat.succ_le_of_lt k.isLt) =
          honestClaim (k.val + 1) (Nat.succ_le_of_lt k.isLt) β
    have hBadSum_prob : (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadSum β} ≤
        ((2 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      have hsub : {β : Fin μ → F | BadSum β} ⊆
          ⋃ k : Fin μ, {β : Fin μ → F |
            evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
              evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 ≠
                evalQuad (baseFoldHonestH mStar z k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
                evalQuad (baseFoldHonestH mStar z k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 ∧
            evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) (β k) =
              evalQuad (baseFoldHonestH mStar z k (prefixVec (Nat.le_of_lt k.isLt) β)) (β k)} := by
        intro β ⟨k, hneC, hsumH, hnextEq⟩
        refine Set.mem_iUnion.mpr ⟨k, ?_, ?_⟩
        · have hhonSum :
              evalQuad (baseFoldHonestH mStar z k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
              evalQuad (baseFoldHonestH mStar z k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 =
              honestClaim k.val (Nat.le_of_lt k.isLt) β := by
            have hcomp := baseFoldAccepts_honest h2 hc1 fc mStar z β
              (fun _ (_ : Fin 0) ↦ ⟨0, by positivity⟩)
            simp only [baseFoldAccepts, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hcomp
            exact (hcomp.1.1.1 k (List.mem_finRange k)).trans
              (baseFoldClaim_honest_eq mStar z β k.val (Nat.le_of_lt k.isLt))
          rw [hsumH, hhonSum]; exact hneC
        · have hhonNext := baseFoldClaim_honest_eq mStar z β (k.val + 1) (Nat.succ_le_of_lt k.isLt)
          simpa [baseFoldClaim, honestClaim] using hnextEq.trans hhonNext.symm
      calc (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadSum β}
          ≤ (uniformPMF (Fin μ → F)).toOuterMeasure (⋃ k : Fin μ, _) :=
            MeasureTheory.measure_mono hsub
        _ ≤ ∑ k : Fin μ, (uniformPMF (Fin μ → F)).toOuterMeasure _ :=
            MeasureTheory.measure_iUnion_fintype_le _ _
        _ ≤ ∑ _k : Fin μ, ((2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun k _ ↦ uniform_bad_round_prob_le k (fun pre α ↦
                evalQuad (H k pre) 0 + evalQuad (H k pre) 1 ≠
                  evalQuad (baseFoldHonestH mStar z k pre) 0 +
                  evalQuad (baseFoldHonestH mStar z k pre) 1 ∧
                evalQuad (H k pre) α = evalQuad (baseFoldHonestH mStar z k pre) α) 2 fun pre ↦ ?_
            by_cases hdiff : evalQuad (H k pre) 0 + evalQuad (H k pre) 1 ≠
                evalQuad (baseFoldHonestH mStar z k pre) 0 +
                evalQuad (baseFoldHonestH mStar z k pre) 1
            · have hne : ∃ x : F, evalQuad (H k pre) x ≠
                  evalQuad (baseFoldHonestH mStar z k pre) x := by
                by_contra hall; push Not at hall; exact hdiff (by rw [hall 0, hall 1])
              refine (Finset.card_le_card fun α hα ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2.2⟩).trans
                (quad_eval_agreement_le (H k pre) (baseFoldHonestH mStar z k pre) hne)
            · simp [hdiff]
        _ = ((2 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.div_eq_inv_mul, Nat.cast_mul]; ring
    refine (toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun β ↦ ¬ BadFold β ∧ ¬ BadSum β)
      (fun p ↦ baseFoldAccepts hc1 fc z v πTop H Pi p.1 p.2 = true)
      (p_top := ((3 * μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞))
      (p_bot := ENNReal.ofReal (Real.exp (-(q : ℝ) * γ))) ?_ ?_).trans le_rfl
    · have hsub : {β : Fin μ → F | ¬ (¬ BadFold β ∧ ¬ BadSum β)} ⊆
          {β | BadSum β} ∪ {β | BadFold β} := fun β hβ ↦ by
        by_cases h1 : BadSum β
        · exact Set.mem_union_left _ h1
        · exact Set.mem_union_right _ (by by_contra hF; exact hβ ⟨hF, h1⟩)
      calc (uniformPMF (Fin μ → F)).toOuterMeasure _
          ≤ (uniformPMF (Fin μ → F)).toOuterMeasure
              ({β | BadSum β} ∪ {β | BadFold β}) := MeasureTheory.measure_mono hsub
        _ ≤ (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadSum β} +
            (uniformPMF (Fin μ → F)).toOuterMeasure {β | BadFold β} :=
            MeasureTheory.measure_union_le _ _
        _ ≤ ((2 * μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
            ((μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
            add_le_add hBadSum_prob hBadFold_prob
        _ = ((3 * μ + ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ : ℕ) : ℝ≥0∞) /
              (Fintype.card F : ℝ≥0∞) := by
            rw [← ENNReal.add_div, ← Nat.cast_add]; congr 2; omega
    · intro β ⟨hgoodF, hgoodS⟩
      by_cases hchecks :
          (∀ k : Fin μ,
            evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) 0 +
              evalQuad (H k (prefixVec (Nat.le_of_lt k.isLt) β)) 1 =
              baseFoldClaim v H β k.val (Nat.le_of_lt k.isLt)) ∧
          (∀ j : Fin c, baseFoldBaseWord πTop Pi β j = baseFoldBaseWord πTop Pi β ⟨0, hc1⟩) ∧
          (baseFoldBaseWord πTop Pi β ⟨0, hc1⟩ * eqPrefix z β μ le_rfl =
            baseFoldClaim v H β μ le_rfl)
      · obtain ⟨hsumAll, hbc, hfin⟩ := hchecks
        have hclaim_ne : ∀ (k : ℕ) (hk : k ≤ μ),
            baseFoldClaim v H β k hk ≠ honestClaim k hk β := fun k ↦ by
          induction k with
          | zero =>
            intro _; simp only [baseFoldClaim, honestClaim, eqPrefix_zero, one_mul, foldMsgPrefix]
            rw [show suffixVec (Nat.zero_le μ) z = z from funext fun t ↦ by simp [suffixVec]]
            exact hvalNe.symm
          | succ k ihk =>
            intro hk hEq; exact hgoodS ⟨⟨k, hk⟩, ihk (Nat.le_of_succ_le hk), hsumAll ⟨k, hk⟩, hEq⟩
        have hfin_ne : baseFoldClaim v H β μ le_rfl ≠ mleEval mStar β * eqPrefix z β μ le_rfl := by
          have hhon_μ : honestClaim μ le_rfl β = mleEval mStar β * eqPrefix z β μ le_rfl := by
            simp only [honestClaim]
            have hcast : ∀ {n : ℕ} (h : n = 0) (u : Fin (2 ^ n) → F) (w : Fin n → F),
                mleEval u w = u ⟨0, by positivity⟩ := by rintro _ rfl u w; simp
            rw [hcast (Nat.sub_self μ), mul_comm]
            exact congrArg (· * _) (foldMsgPrefix_full mStar β)
          rw [← hhon_μ]; exact hclaim_ne μ le_rfl
        have hm0_ne : baseFoldBaseWord πTop Pi β ⟨0, hc1⟩ ≠ mleEval mStar β :=
          fun hEq ↦ hfin_ne (by rw [← hfin, hEq])
        have hsum_ge : γ ≤ ∑ k : Fin μ,
            finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
              (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)) := by
          by_cases hexFar : ∃ k : Fin μ,
              γ < relHammingDistSet (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
                (fc.codeSubmodule (μ - 1 - k.val) (by omega) : Set _)
          · obtain ⟨k, hkFar⟩ := hexFar
            refine htele β hgoodF hbc (k.val + 1) (Nat.succ_le_of_lt k.isLt) ?_
            have hne0 : k.val + 1 ≠ 0 := Nat.succ_ne_zero _; simp only [hne0, ↓reduceDIte]
            exact hkFar.le
          · push Not at hexFar
            have hnot_all_honest : ∃ k : Fin μ,
                ¬ (finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
                    (baseFoldHonestPi fc mStar k (prefixVec (Nat.succ_le_of_lt k.isLt) β)) ≤
                  γ) := by
              by_contra hall; push Not at hall
              rcases Nat.eq_zero_or_pos μ with rfl | hμ_pos
              · have hconst : πTop = fc.encode 0 le_rfl (fun _ ↦ πTop ⟨0, by positivity⟩) := by
                  funext idx
                  have hidx : idx = (⟨idx.val, by simpa using idx.isLt⟩ : Fin c).cast (by simp) :=
                    rfl
                  rw [hidx, fc.encode_zero le_rfl]
                  have hbc' := hbc ⟨idx.val, by simpa using idx.isLt⟩
                  simp only [baseFoldBaseWord, Nat.not_lt_zero, ↓reduceDIte] at hbc'
                  simpa using hbc'
                have hEqM := eq_of_relHammingDist_lt_half
                  (fc.injective_encode_of_relDist hc1 (by linarith) hdist 0 le_rfl)
                  (lt_of_lt_of_le (by linarith : γ < δ / 2)
                    (div_le_div_of_nonneg_right
                      (fc.le_encodingRelDist hc1 hdist 0 le_rfl) (by norm_num)))
                  (by rw [← hconst, finRelHammingDist_self]; exact hγ.le) hcloseTop
                have h0 := congrFun hEqM 0
                simp only [baseFoldBaseWord, Nat.lt_irrefl, ↓reduceDIte, mleEval_zero] at hm0_ne
                exact hm0_ne (by simpa using h0)
              · have hlast := hall ⟨μ - 1, by omega⟩
                have hconst : Pi ⟨μ - 1, by omega⟩ (prefixVec (by omega) β) =
                    fc.encode (μ - 1 - (μ - 1)) (by omega)
                      (fun _ ↦ Pi ⟨μ - 1, by omega⟩ (prefixVec (by omega) β)
                        ((⟨0, hc1⟩ : Fin c).cast
                          (by rw [show μ - 1 - (μ - 1) = 0 by omega, pow_zero, mul_one]))) := by
                  have heq0 : ∀ {n : ℕ} (h : n = 0) (hle : n ≤ μ) (w : Fin (c * 2 ^ n) → F),
                      (∀ j : Fin c, w (j.cast (by rw [h, pow_zero, mul_one])) =
                        w ((⟨0, hc1⟩ : Fin c).cast (by rw [h, pow_zero, mul_one]))) →
                      w = fc.encode n hle (fun _ ↦ w ((⟨0, hc1⟩ : Fin c).cast
                        (by rw [h, pow_zero, mul_one]))) := by
                    rintro n rfl hle w hw; funext idx
                    have hidx : idx = (⟨idx.val, by simpa using idx.isLt⟩ : Fin c).cast (by simp) :=
                      rfl
                    rw [hidx, fc.encode_zero hle]; exact hw ⟨idx.val, by simpa using idx.isLt⟩
                  exact heq0 (show μ - 1 - (μ - 1) = 0 by omega) (by omega) _
                    (fun j ↦ by simpa [baseFoldBaseWord, hμ_pos] using hbc j)
                have hEqM := eq_of_relHammingDist_lt_half
                  (fc.injective_encode_of_relDist hc1 (by linarith) hdist
                    (μ - 1 - (μ - 1)) (by omega))
                  (lt_of_lt_of_le (by linarith : γ < δ / 2)
                    (div_le_div_of_nonneg_right
                      (fc.le_encodingRelDist hc1 hdist (μ - 1 - (μ - 1)) (by omega))
                      (by norm_num)))
                  (by rw [← hconst, finRelHammingDist_self]; exact hγ.le) hlast
                have h0 := congrFun hEqM ⟨0, by positivity⟩
                have hfull_eq : foldMsgPrefix (show μ - 1 + 1 ≤ μ by omega) mStar
                    (prefixVec (show μ - 1 + 1 ≤ μ by omega) β) ⟨0, by positivity⟩ =
                    mleEval mStar β := by
                  have hcast_f : ∀ {k₁ k₂ : ℕ} (hk : k₁ = k₂) (hk₁ : k₁ ≤ μ) (hk₂ : k₂ ≤ μ)
                      (v : Fin k₂ → F),
                      foldMsgPrefix hk₁ mStar (v ∘ Fin.cast hk) ⟨0, by positivity⟩ =
                        foldMsgPrefix hk₂ mStar v ⟨0, by positivity⟩ := by
                    rintro k₁ _ rfl _ _ v; rfl
                  have hβ : prefixVec (show μ - 1 + 1 ≤ μ by omega) β =
                      β ∘ Fin.cast (show μ - 1 + 1 = μ by omega) := rfl
                  rw [hβ, hcast_f (show μ - 1 + 1 = μ by omega) _ le_rfl β]
                  exact foldMsgPrefix_full mStar β
                simp only [baseFoldBaseWord, hμ_pos, ↓reduceDIte] at hm0_ne
                exact hm0_ne (h0.trans hfull_eq)
            let badIdx := Finset.univ.filter fun k : Fin μ ↦
              ¬ (finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
                  (baseFoldHonestPi fc mStar k (prefixVec (Nat.succ_le_of_lt k.isLt) β)) ≤ γ)
            have hbadIdx_ne : badIdx.Nonempty := by
              obtain ⟨k, hk⟩ := hnot_all_honest
              exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
            let k₀ := badIdx.min' hbadIdx_ne
            have hk₀_bad : ¬ (finRelHammingDist (Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
                (baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β)) ≤ γ) :=
              (Finset.mem_filter.mp (Finset.min'_mem badIdx hbadIdx_ne)).2
            have hprev_close : finRelHammingDist (baseFoldPrevOracle πTop Pi β k₀)
                (baseFoldPrevOracle (fc.encode μ le_rfl mStar)
                  (baseFoldHonestPi fc mStar) β k₀) ≤ γ := by
              have hcast_r : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (u w : Fin n₂ → F),
                  finRelHammingDist (fun i : Fin n₁ ↦ u (i.cast h))
                    (fun i : Fin n₁ ↦ w (i.cast h)) = finRelHammingDist u w := by
                rintro n₁ _ rfl u w; rfl
              by_cases hk0 : k₀.val = 0
              · simp only [baseFoldPrevOracle, hk0, ↓reduceDIte]
                rw [hcast_r (by congr 1; congr 1; omega)]; exact hcloseTop
              · have hprev_not_bad : (⟨k₀.val - 1, by omega⟩ : Fin μ) ∉ badIdx := fun hmem ↦
                  not_lt.mpr (Finset.min'_le badIdx _ hmem) (show k₀.val - 1 < k₀.val by omega)
                have hprev_ok : finRelHammingDist
                    (Pi ⟨k₀.val - 1, by omega⟩ (prefixVec (by omega) β))
                    (baseFoldHonestPi fc mStar ⟨k₀.val - 1, by omega⟩
                      (prefixVec (by omega) β)) ≤ γ :=
                  by_contra fun h ↦ hprev_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                simp only [baseFoldPrevOracle, hk0, ↓reduceDIte]
                rw [hcast_r (by congr 1; congr 1; omega)]; exact hprev_ok
            have hfold_honest : fc.foldCode ⟨μ - 1 - k₀.val, by omega⟩ (β k₀)
                (baseFoldPrevOracle (fc.encode μ le_rfl mStar) (baseFoldHonestPi fc mStar) β k₀) =
                baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β) := funext
              fun j ↦ by
                have hcomp := baseFoldAccepts_honest h2 hc1 fc mStar z β
                  (fun k (_ : Fin 1) ↦
                    if hk : k = k₀ then j.cast (by rw [hk]) else ⟨0, by positivity⟩)
                simp only [baseFoldAccepts, Bool.and_eq_true, List.all_eq_true,
                  decide_eq_true_eq] at hcomp
                simpa using (hcomp.2 k₀ (List.mem_finRange k₀) ⟨0, by decide⟩
                  (List.mem_finRange _)).symm
            have hfold_close : finRelHammingDist
                (fc.foldCode ⟨μ - 1 - k₀.val, by omega⟩ (β k₀) (baseFoldPrevOracle πTop Pi β k₀))
                (baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β)) ≤
                2 * γ := by
              rw [← hfold_honest]
              linarith [fc.relHammingDist_foldCode_le ⟨μ - 1 - k₀.val, by omega⟩ (β k₀)
                (baseFoldPrevOracle πTop Pi β k₀)
                (baseFoldPrevOracle (fc.encode μ le_rfl mStar) (baseFoldHonestPi fc mStar) β k₀)]
            obtain ⟨cw, hcw_mem, hcw_eq⟩ := exists_mem_relHammingDistSet_eq
              (u := Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
              ⟨0, (fc.codeSubmodule (μ - 1 - k₀.val) (by omega)).zero_mem⟩
            have hPi_cw : finRelHammingDist (Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β)) cw ≤
                γ := hcw_eq.trans_le (hexFar k₀)
            have hcw_ne : cw ≠
                baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β) :=
              fun hEq ↦ hk₀_bad (hEq ▸ hPi_cw)
            have hcw_dist : δ ≤ finRelHammingDist cw
                (baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β)) :=
              (fc.le_encodingRelDist hc1 hdist (μ - 1 - k₀.val) (by omega)).trans
                (codeMinRelDist_le_finRelHammingDist
                  ((fc.mem_codeSubmodule_iff (μ - 1 - k₀.val) (by omega) cw).mp hcw_mem)
                  ⟨_, rfl⟩ hcw_ne)
            have hdk₀ : γ ≤ finRelHammingDist
                (Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
                (fc.foldCode ⟨μ - 1 - k₀.val, by omega⟩ (β k₀)
                  (baseFoldPrevOracle πTop Pi β k₀)) := by
              have htri1 := finRelHammingDist_triangle cw
                (Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
                (baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
              have htri2 := finRelHammingDist_triangle
                (Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
                (fc.foldCode ⟨μ - 1 - k₀.val, by omega⟩ (β k₀) (baseFoldPrevOracle πTop Pi β k₀))
                (baseFoldHonestPi fc mStar k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))
              rw [finRelHammingDist_comm cw
                (Pi k₀ (prefixVec (Nat.succ_le_of_lt k₀.isLt) β))] at htri1
              linarith
            exact hdk₀.trans (Finset.single_le_sum
              (f := fun k : Fin μ ↦
                finRelHammingDist (Pi k (prefixVec (Nat.succ_le_of_lt k.isLt) β))
                  (fc.foldCode ⟨μ - 1 - k.val, by omega⟩ (β k) (baseFoldPrevOracle πTop Pi β k)))
              (fun k _ ↦ finRelHammingDist_nonneg _ _) (Finset.mem_univ k₀))
        refine (MeasureTheory.measure_mono ?_).trans
          (baseFold_query_pass_prob_le q fc πTop Pi β hsum_ge)
        intro J hJ k t
        simp only [Set.mem_ofPred_eq, Equiv.refl_symm, Equiv.refl_apply, baseFoldAccepts,
          Bool.and_eq_true, List.all_eq_true] at hJ
        exact of_decide_eq_true (hJ.2 k (List.mem_finRange k) t (List.mem_finRange t))
      · have hemp : {J : (k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val)) |
            baseFoldAccepts hc1 fc z v πTop H Pi β J = true} = ∅ := by
          ext J; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hacc
          simp only [baseFoldAccepts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hacc
          exact hchecks ⟨fun k ↦ hacc.1.1.1 k (List.mem_finRange k),
            fun j ↦ hacc.1.1.2 j (List.mem_finRange j), hacc.1.2⟩
        dsimp only [Equiv.refl_symm, Equiv.refl_apply]; rw [hemp]; simp

/-- **General batched multi-vector BaseFold soundness**: given `r` committed words
`πs : Fin r → Fin (c * 2 ^ μ) → F`, an evaluation point `z : Fin μ → F`, and claimed evaluations
`ys : Fin r → F`, combine them via uniform `η : Fin r → F` and run single-vector BaseFold on a
foldable code of expansion `1 ≤ c` and relative distance `≥ δ` at every level (`0 < γ`,
`4 * γ ≤ δ`, `q` queries per level). If either `πs` does not lie within column-Hamming distance
`⌊γ * c * 2 ^ μ⌋₊` of `interleavedLinear (Fin r) C_μ`, or its nearby messages violate
`mleEval (mStar a) z = ys a` for some `a`, acceptance occurs with probability at most
`(3 * μ + 2 * ⌊γ * c * 2 ^ μ⌋₊ + 1) / |F| + exp(-q * γ)`. -/
public theorem baseFold_batch_soundness {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ r : ℕ} [NeZero c] (q : ℕ) (fc : FoldableCode F c μ)
    {δ γ : ℝ} (hγ : 0 < γ) (h4γ : 4 * γ ≤ δ)
    (hdist : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      δ * ((c * 2 ^ j : ℕ) : ℝ) ≤ (hammingNorm (fc.encode j hj m) : ℝ))
    (z : Fin μ → F) (πs : Fin r → Fin (c * 2 ^ μ) → F) (ys : Fin r → F)
    (H : (Fin r → F) → (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (Fin r → F) → (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse :
      (∀ V ∈ interleavedLinear (Fin r) (fc.codeSubmodule μ le_rfl),
        ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ < hammingDist (fun j a ↦ πs a j) V) ∨
      ∃ mStar : Fin r → Fin (2 ^ μ) → F,
        hammingDist (fun j a ↦ πs a j) (fun j a ↦ fc.encode μ le_rfl (mStar a) j) ≤
          ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ ∧
        ∃ a : Fin r, mleEval (mStar a) z ≠ ys a) :
    (uniformPMF
      ((Fin r → F) × (Fin μ → F) ×
        ((k : Fin μ) → Fin q → Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {p | baseFoldAccepts (Nat.pos_of_ne_zero (NeZero.ne c)) fc z (∑ a : Fin r, p.1 a * ys a)
        (fun j ↦ ∑ a : Fin r, p.1 a * πs a j) (H p.1) (Pi p.1) p.2.1 p.2.2 = true} ≤
      ((3 * μ + 2 * ⌊γ * ((c * 2 ^ μ : ℕ) : ℝ)⌋₊ + 1 : ℕ) : ℝ≥0∞) /
        (Fintype.card F : ℝ≥0∞) + ENNReal.ofReal (Real.exp (-(q : ℝ) * γ)) := by
  classical
  have hc1 : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  let n := c * 2 ^ μ
  let e := ⌊γ * (n : ℝ)⌋₊
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hmin : 3 * (e : ℕ∞) < minDist (fc.codeSubmodule μ le_rfl : Set (Fin n → F)) := by
    have hlt : ((3 * e : ℕ) : ℕ∞) <
        minDist (fc.codeSubmodule μ le_rfl : Set (Fin n → F)) := by
      rw [natCast_lt_minDist_iff]
      intro x hx y hy hxy
      obtain ⟨mx, rfl⟩ := (fc.mem_codeSubmodule_iff μ le_rfl x).mp hx
      obtain ⟨my, rfl⟩ := (fc.mem_codeSubmodule_iff μ le_rfl y).mp hy
      have hne : mx - my ≠ 0 := sub_ne_zero.mpr fun h ↦ hxy (congrArg _ h)
      have hhd : hammingDist (fc.encode μ le_rfl mx) (fc.encode μ le_rfl my) =
          hammingNorm (fc.encode μ le_rfl (mx - my)) := by
        unfold hammingDist hammingNorm; congr 1; ext j; simp [map_sub, sub_eq_zero]
      have hbound : δ * (n : ℝ) ≤ (hammingDist (fc.encode μ le_rfl mx)
          (fc.encode μ le_rfl my) : ℝ) := by rw [hhd]; exact hdist μ le_rfl (mx - my) hne
      have he_le : (e : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
      have hreal : ((3 * e : ℕ) : ℝ) <
          (hammingDist (fc.encode μ le_rfl mx) (fc.encode μ le_rfl my) : ℝ) := by
        push_cast; nlinarith [mul_pos hγ hn_pos, mul_le_mul_of_nonneg_right h4γ hn_pos.le]
      exact_mod_cast hreal
    simpa [Nat.cast_mul] using hlt
  rcases hfalse with hfar | ⟨mStar, hclose, a₀, ha₀_ne⟩
  · let BadEta (η : Fin r → F) : Prop :=
      ∃ cw ∈ fc.codeSubmodule μ le_rfl, hammingDist (fun j ↦ ∑ a : Fin r, η a • πs a j) cw ≤ e
    have hBadEta : (uniformPMF (Fin r → F)).toOuterMeasure {η | BadEta η} ≤
        ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
      toOuterMeasure_sum_smul_close_le_of_three_mul_lt_minDist hmin hfar
    refine (toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun η ↦ ¬ BadEta η) _ (p_top := ((e + 1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (p_bot := ((3 * μ + e : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal (Real.exp (-(q : ℝ) * γ))) ?_ ?_).trans ?_
    · simpa only [not_not] using hBadEta
    · intro η hgoodEta
      have hfarComb : γ < relHammingDistSet (fun j ↦ ∑ a : Fin r, η a * πs a j)
            (fc.codeSubmodule μ le_rfl : Set _) := by
        obtain ⟨cw, hcw_mem, hcw_eq⟩ := exists_mem_relHammingDistSet_eq
          (u := fun j ↦ ∑ a : Fin r, η a * πs a j) ⟨0, (fc.codeSubmodule μ le_rfl).zero_mem⟩
        rw [← hcw_eq]
        have hgt : e < hammingDist (fun j ↦ ∑ a : Fin r, η a * πs a j) cw := by
          by_contra hle; exact hgoodEta ⟨cw, hcw_mem, Nat.le_of_not_lt hle⟩
        have hlt_fl : γ * (n : ℝ) < (e : ℝ) + 1 := Nat.lt_floor_add_one _
        have hgt_r : ((e : ℝ) + 1) ≤ (hammingDist (fun j ↦ ∑ a : Fin r, η a * πs a j) cw : ℝ) :=
          by exact_mod_cast hgt
        rw [finRelHammingDist_eq_div, lt_div_iff₀ hn_pos]; linarith
      exact baseFold_soundness h2 q fc hγ h4γ hdist z (∑ a : Fin r, η a * ys a)
        (fun j ↦ ∑ a : Fin r, η a * πs a j) (H η) (Pi η) (Or.inl hfarComb)
    · rw [← add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
      exact add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by dsimp [e, n]; omega)) _)
        le_rfl
  · let BadEta (η : Fin r → F) : Prop := ∑ a : Fin r, η a * (mleEval (mStar a) z - ys a) = 0
    have hBadEta : (uniformPMF (Fin r → F)).toOuterMeasure {η | BadEta η} ≤
        ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) := by
      refine toOuterMeasure_uniformOfFintype_le_div
        (Fintype.card_pos (α := F)) ?_
      let restE : (Fin r → F) ≃ F × ({a : Fin r // a ≠ a₀} → F) :=
        { toFun := fun η ↦ (η a₀, fun a ↦ η a.val)
          invFun := fun p a ↦ if ha : a = a₀ then p.1 else p.2 ⟨a, ha⟩
          left_inv := fun η ↦ by funext a; by_cases ha : a = a₀ <;> simp [ha]
          right_inv := fun ⟨x, f⟩ ↦ Prod.ext (by simp) (funext fun a ↦ by simp [a.property]) }
      have huniq : ∀ f : {a : Fin r // a ≠ a₀} → F,
          (Finset.univ.filter fun x : F ↦ BadEta (restE.symm (x, f))).card ≤ 1 := fun f ↦
        Finset.card_le_one.mpr fun x₁ hx₁ x₂ hx₂ ↦ by
          have hsub : ∑ a : Fin r,
              (restE.symm (x₁, f) a - restE.symm (x₂, f) a) * (mleEval (mStar a) z - ys a) = 0 :=
            by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
            exact sub_eq_zero.mpr
              ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
          rw [Finset.sum_eq_single a₀] at hsub
          · exact sub_eq_zero.mp ((mul_eq_zero.mp (by simpa [restE] using hsub)).resolve_right
              (sub_ne_zero.mpr ha₀_ne))
          · intro a _ hne; simp [restE, hne]
          · intro h; exact absurd (Finset.mem_univ a₀) h
      have hcard_le : (Finset.univ.filter fun η : Fin r → F ↦ BadEta η).card ≤
          Fintype.card ({a : Fin r // a ≠ a₀} → F) := by
        rw [← Fintype.card_subtype]
        have heq : Fintype.card {η : Fin r → F // BadEta η} =
            Fintype.card (Σ f : {a : Fin r // a ≠ a₀} → F,
              {x : F // BadEta (restE.symm (x, f))}) :=
          Fintype.card_congr
            { toFun := fun ⟨η, hη⟩ ↦ ⟨fun a ↦ η a.val, ⟨η a₀, by
                have hinv : restE.symm (η a₀, fun a ↦ η a.val) = η := restE.left_inv η
                simpa [hinv] using hη⟩⟩
              invFun := fun ⟨f, ⟨x, hx⟩⟩ ↦ ⟨restE.symm (x, f), hx⟩
              left_inv := fun ⟨η, _⟩ ↦ by ext a; by_cases ha : a = a₀ <;> simp [restE, ha]
              right_inv := fun ⟨f, ⟨x, hx⟩⟩ ↦ by
                have hf : (fun a : {a : Fin r // a ≠ a₀} ↦ restE.symm (x, f) a.val) = f :=
                  funext fun a ↦ by simp [restE, a.property]
                exact Sigma.ext hf (sigma_subtype_heq (fun g a ↦ BadEta (restE.symm (a, g)))
                  hf (by simp [restE]) _ hx) }
        rw [heq, Fintype.card_sigma]
        calc ∑ f, Fintype.card {x : F // BadEta (restE.symm (x, f))}
            ≤ ∑ _f : {a : Fin r // a ≠ a₀} → F, 1 :=
              Finset.sum_le_sum fun f _ ↦ by rw [Fintype.card_subtype]; exact huniq f
          _ = Fintype.card ({a : Fin r // a ≠ a₀} → F) := by simp
      rw [Fintype.card_congr restE, Fintype.card_prod, one_mul]
      exact Nat.mul_le_mul_left _ hcard_le
    refine (toOuterMeasure_uniformOfFintype_cond_le (Equiv.refl _)
      (fun η ↦ ¬ BadEta η) _ (p_top := ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞))
      (p_bot := ((3 * μ + e : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal (Real.exp (-(q : ℝ) * γ))) ?_ ?_).trans ?_
    · simpa only [not_not] using hBadEta
    · intro η hgoodEta
      let mComb : Fin (2 ^ μ) → F := fun i ↦ ∑ a : Fin r, η a * mStar a i
      have hencComb : fc.encode μ le_rfl mComb =
          fun j ↦ ∑ a : Fin r, η a * fc.encode μ le_rfl (mStar a) j := by
        have hmEq : mComb = ∑ a : Fin r, η a • mStar a := by
          funext i; simp [mComb, Finset.sum_apply]
        rw [hmEq, map_sum]; funext j; simp [Finset.sum_apply, map_smul]
      have hcloseComb : finRelHammingDist (fun j ↦ ∑ a : Fin r, η a * πs a j)
          (fc.encode μ le_rfl mComb) ≤ γ := by
        rw [hencComb]
        have hhd' : hammingDist (fun j ↦ ∑ a : Fin r, η a * πs a j)
            (fun j ↦ ∑ a : Fin r, η a * fc.encode μ le_rfl (mStar a) j) ≤ e := by
          simpa only [smul_eq_mul] using (hammingDist_sum_smul_le η (fun j a ↦ πs a j)
            (fun j a ↦ fc.encode μ le_rfl (mStar a) j)).trans hclose
        have hreal : (hammingDist (fun j ↦ ∑ a : Fin r, η a * πs a j)
            (fun j ↦ ∑ a : Fin r, η a * fc.encode μ le_rfl (mStar a) j) : ℝ) ≤ (e : ℝ) :=
          by exact_mod_cast hhd'
        have he_le : (e : ℝ) ≤ γ * (n : ℝ) := Nat.floor_le (by positivity)
        rw [finRelHammingDist_eq_div, div_le_iff₀ hn_pos]; linarith
      have hneComb : mleEval mComb z ≠ ∑ a : Fin r, η a * ys a := by
        intro hEq; apply hgoodEta
        have hmle : mleEval mComb z = ∑ a : Fin r, η a * mleEval (mStar a) z :=
          (mleEval_sum Finset.univ (fun a i ↦ η a * mStar a i) z).trans
            (Finset.sum_congr rfl fun a _ ↦ mleEval_smul (η a) (mStar a) z)
        rw [hmle] at hEq; dsimp only [BadEta]
        simp_rw [mul_sub, Finset.sum_sub_distrib]; exact sub_eq_zero.mpr hEq
      exact baseFold_soundness h2 q fc hγ h4γ hdist z (∑ a : Fin r, η a * ys a)
        (fun j ↦ ∑ a : Fin r, η a * πs a j) (H η) (Pi η) (Or.inr ⟨mComb, hcloseComb, hneComb⟩)
    · rw [← add_assoc, ← ENNReal.add_div, ← Nat.cast_add]
      exact add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr (by dsimp [e, n]; omega)) _)
        le_rfl

private lemma three_fourths_relDist_of_nat {F : Type u} [Field F] [DecidableEq F] {c μ : ℕ}
    (fc : FoldableCode F c μ) (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m)) (j : ℕ) (hj : j ≤ μ)
    (m : Fin (2 ^ j) → F) (hm : m ≠ 0) :
    ((3 : ℝ) / 4) * ((c * 2 ^ j : ℕ) : ℝ) ≤ (hammingNorm (fc.encode j hj m) : ℝ) := by
  linarith [show (3 : ℝ) * ((c * 2 ^ j : ℕ) : ℝ) ≤ 4 * (hammingNorm (fc.encode j hj m) : ℝ)
    by exact_mod_cast hgood j hj m hm]

private lemma floor_eighth_eq (n : ℕ) : ⌊((1 : ℝ) / 8) * (n : ℝ)⌋₊ = n / 8 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : ((n / 8 : ℕ) : ℝ) * 8 ≤ (n : ℝ) := by exact_mod_cast (by omega : n / 8 * 8 ≤ n)
  have h2 : (n : ℝ) < (((n / 8 : ℕ) + 1 : ℕ) : ℝ) * 8 := by
    exact_mod_cast (by omega : n < (n / 8 + 1) * 8)
  constructor <;> push_cast at h1 h2 ⊢ <;> linarith

/-- **Single-vector BaseFold soundness specialization**: for a `(3 / 4)`-distance foldable code
with `c ≥ 8`, `γ = 1 / 8`, and `q = 64` fold checks per level, `baseFoldAccepts` accepts with
probability at most `(2 * μ + c * 2 ^ μ) / |F| + 1 / 1000`. -/
public theorem baseFold_soundness_three_fourths {F : Type u} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) {c μ : ℕ} [NeZero c] (hc : 8 ≤ c) (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (z : Fin μ → F) (v : F) (πTop : Fin (c * 2 ^ μ) → F)
    (H : (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse : (1 : ℝ) / 8 < relHammingDistSet πTop (fc.codeSubmodule μ le_rfl : Set _) ∨
      ∃ mStar : Fin (2 ^ μ) → F,
        finRelHammingDist πTop (fc.encode μ le_rfl mStar) ≤ (1 : ℝ) / 8 ∧ mleEval mStar z ≠ v) :
    (uniformPMF
      ((Fin μ → F) × ((k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {p | baseFoldAccepts (by omega) fc z v πTop H Pi p.1 p.2 = true} ≤
      ((2 * μ + c * 2 ^ μ : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal ((1 : ℝ) / 1000) := by
  have hgen := baseFold_soundness h2 64 fc (δ := 3 / 4) (γ := 1 / 8) (by norm_num) (by norm_num)
    (three_fourths_relDist_of_nat fc hgood) z v πTop H Pi hfalse
  rw [floor_eighth_eq] at hgen
  refine hgen.trans (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
    (ENNReal.ofReal_le_ofReal (by norm_num; exact real_exp_neg_eight_lt.le)))
  have := Nat.lt_two_pow_self (n := μ); have := Nat.mul_le_mul_right (2 ^ μ) hc; omega

/-- **Batched multi-vector BaseFold soundness specialization**: for a `(3 / 4)`-distance foldable
code with `c ≥ 8`, proximity `c * 2 ^ μ / 8`, and `q = 64` fold checks per level, batched BaseFold
accepts with probability at most `(2 * μ + 2 * (c * 2 ^ μ) + 2) / |F| + 1 / 1000`. -/
public theorem baseFold_batch_soundness_three_fourths {F : Type u} [Field F] [Fintype F]
    [DecidableEq F] (h2 : (2 : F) ≠ 0) {c μ r : ℕ} [NeZero c] (hc : 8 ≤ c)
    (fc : FoldableCode F c μ)
    (hgood : ∀ (j : ℕ) (hj : j ≤ μ) (m : Fin (2 ^ j) → F), m ≠ 0 →
      3 * (c * 2 ^ j) ≤ 4 * hammingNorm (fc.encode j hj m))
    (z : Fin μ → F) (πs : Fin r → Fin (c * 2 ^ μ) → F) (ys : Fin r → F)
    (H : (Fin r → F) → (k : Fin μ) → (Fin k.val → F) → Fin 3 → F)
    (Pi : (Fin r → F) → (k : Fin μ) → (Fin (k.val + 1) → F) → Fin (c * 2 ^ (μ - 1 - k.val)) → F)
    (hfalse :
      (∀ V ∈ interleavedLinear (Fin r) (fc.codeSubmodule μ le_rfl),
        c * 2 ^ μ / 8 < hammingDist (fun j a ↦ πs a j) V) ∨
      ∃ mStar : Fin r → Fin (2 ^ μ) → F,
        hammingDist (fun j a ↦ πs a j) (fun j a ↦ fc.encode μ le_rfl (mStar a) j) ≤
          c * 2 ^ μ / 8 ∧ ∃ a : Fin r, mleEval (mStar a) z ≠ ys a) :
    (uniformPMF
      ((Fin r → F) × (Fin μ → F) ×
        ((k : Fin μ) → Fin 64 → Fin (c * 2 ^ (μ - 1 - k.val))))).toOuterMeasure
      {p | baseFoldAccepts (by omega) fc z (∑ a : Fin r, p.1 a * ys a)
        (fun j ↦ ∑ a : Fin r, p.1 a * πs a j) (H p.1) (Pi p.1) p.2.1 p.2.2 = true} ≤
      ((2 * μ + 2 * (c * 2 ^ μ) + 2 : ℕ) : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) +
        ENNReal.ofReal ((1 : ℝ) / 1000) := by
  have hgen := baseFold_batch_soundness h2 64 fc (δ := 3 / 4) (γ := 1 / 8) (by norm_num)
    (by norm_num) (three_fourths_relDist_of_nat fc hgood) z πs ys H Pi
    ((floor_eighth_eq (c * 2 ^ μ)).symm ▸ hfalse)
  rw [floor_eighth_eq] at hgen
  refine hgen.trans (add_le_add (ENNReal.div_le_div_right (Nat.cast_le.mpr ?_) _)
    (ENNReal.ofReal_le_ofReal (by norm_num; exact real_exp_neg_eight_lt.le)))
  have := Nat.lt_two_pow_self (n := μ); have := Nat.mul_le_mul_right (2 ^ μ) hc; omega

end PaperLib.Coding

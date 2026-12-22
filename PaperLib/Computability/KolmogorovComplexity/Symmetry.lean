module

public import PaperLib.Computability.KolmogorovComplexity.Kraft

/-!
# Kolmogorov–Levin Decomposition and Symmetry of Plain Algorithmic Information

This module develops the Kolmogorov–Levin chain rule (1967) for plain Kolmogorov complexity of
self-delimiting pairs, establishes symmetry up to logarithmic additive terms of plain algorithmic
mutual information, and proves that the $O(\log C(x, y))$ defect in both the chain rule and
mutual-information symmetry is asymptotically sharp:

- Primitive-recursive pair unparsing `Computability.unpairStrings` inverting
  `Computability.pairStrings` (with `selfDelim x ++ y = pairStrings x y`), fixed-width
  least-significant-bit padding `Computability.padBits` recovering `n % 2 ^ k` under
  `Computability.ofBits`, and the plain logarithmic upper bound
  $C(n) \le^+ \lfloor \log_2 n \rfloor$ (`Computability.plainComplexityNat_le_log2`).
- Plain pair complexity `Computability.plainComplexityPair`
  ($C(x, y) := C(\langle x, y \rangle_{\mathrm{sd}})$), pair-conditioned plain complexity
  `Computability.plainComplexityGivenPair`
  ($C(x \mid y, z) := C(x \mid \langle y, z \rangle_{\mathrm{sd}})$), and integer-valued plain
  algorithmic mutual information `Computability.plainMutualInfo`
  ($I_C(x : y) := C(y) - C(y \mid x)$), together with projection, swap-symmetry,
  almost-nonnegativity, and length-prefixed upper chain-rule bounds
  (`Computability.plainComplexityPair_le_add_two_log2`, `Computability.plainComplexity_le_add_cond`,
  `Computability.plainComplexityPair_le_add_log2_pair`).
- Constructive stage-enumeration proof of the Kolmogorov–Levin lower bound
  $C(x) + C(y \mid x) \le C(x, y) + O(\log_2(C(x, y) + 2))$
  (`Computability.add_le_plainComplexityPair_add_log2`), yielding the two-sided plain chain rule
  (`Computability.abs_plainComplexityPair_sub_add_le_log2`) and symmetry up to
  $O(\log_2(C(x, y) + 2))$ of plain mutual information
  (`Computability.abs_sub_plainMutualInfo_le_log2`).
- Logarithmic sharpness (`Computability.exists_plainComplexityPair_gap_log2`): infinitely many pairs
  $(x, y) = (0^m, w)$ at exponentially growing complexity scales satisfy both
  $C(x) + C(y \mid x) - C(x, y) \ge \lfloor \log_2(C(x, y) + 2) \rfloor - c$ and
  $|I_C(x : y) - I_C(y : x)| \ge \lfloor \log_2(C(x, y) + 2) \rfloor - c$.

## Main declarations

- `Computability.unpairStrings`, `Computability.padBits`,
  `Computability.plainComplexityNat_le_log2`: primitive-recursive pair unparsing, fixed-width binary
  bit padding, and logarithmic plain complexity upper bound on `ℕ`.
- `Computability.plainComplexityPair`, `Computability.plainComplexityGivenPair`,
  `Computability.plainMutualInfo`, `Computability.plainComplexityPair_le_add_two_log2`,
  `Computability.plainComplexityPair_le_add_log2_pair`: plain pair complexity, mutual information,
  and upper chain-rule bounds.
- `Computability.add_le_plainComplexityPair_add_log2`,
  `Computability.abs_plainComplexityPair_sub_add_le_log2`,
  `Computability.abs_sub_plainMutualInfo_le_log2`: Kolmogorov–Levin decomposition and logarithmic
  symmetry of plain algorithmic mutual information.
- `Computability.exists_mem_Ico_and_le_plainComplexityNat`,
  `Computability.exists_plainComplexityPair_gap_log2`: dyadic incompressible integers and
  logarithmic sharpness of the plain chain-rule and mutual-information asymmetry defects.

## References

* Alexey Semenov, Alexander Shen, Nikolay Vereshchagin, *Kolmogorov Last Discovery? (Kolmogorov
  and Algorithmic Statictics)*, arXiv:2303.13185 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Encodable Denumerable Computable
open scoped KolmogorovComplexity

section UnpairingAndPadding

/-- Concatenating `Computability.selfDelim x` with `y` coincides with
`Computability.pairStrings x y`. -/
@[simp, grind =]
lemma selfDelim_append (x y : List Bool) : selfDelim x ++ y = pairStrings x y := by
  rw [selfDelim_def, pairStrings_def, encodeWithIndex_def, encodeWithIndex_def,
    List.append_assoc, List.cons_append]

/-- Partial parser inverting `Computability.pairStrings`: parses `u` via
`Computability.decodeWithIndex` into `(n, z)`, checks `n ≤ z.length`, and splits `z` into
`(z.take n, z.drop n)`. -/
def unpairStrings (u : List Bool) : Option (List Bool × List Bool) :=
  match decodeWithIndex u with
  | none => none
  | some (n, z) => if n ≤ z.length then some (z.take n, z.drop n) else none

/-- Definitional characterization of `Computability.unpairStrings`. -/
lemma unpairStrings_def (u : List Bool) :
    unpairStrings u =
      match decodeWithIndex u with
      | none => none
      | some (n, z) => if n ≤ z.length then some (z.take n, z.drop n) else none := rfl

/-- `Computability.unpairStrings` on `[]` returns `none`. -/
@[simp, grind =] lemma unpairStrings_nil : unpairStrings [] = none := rfl

/-- `Computability.unpairStrings` is a left inverse to `Computability.pairStrings`. -/
@[simp, grind =]
lemma unpairStrings_pairStrings (x y : List Bool) :
    unpairStrings (pairStrings x y) = some (x, y) := by
  rw [pairStrings_def, unpairStrings_def, decodeWithIndex_encodeWithIndex]
  simp

/-- `Computability.unpairStrings u` equals `some (x, y)` if and only if
`u = Computability.pairStrings x y`. -/
lemma unpairStrings_eq_some_iff {u x y : List Bool} :
    unpairStrings u = some (x, y) ↔ u = pairStrings x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; exact unpairStrings_pairStrings x y⟩
  rw [unpairStrings_def] at h
  rcases hd : decodeWithIndex u with _ | ⟨n, z⟩
  · simp [hd] at h
  · simp only [hd] at h
    split_ifs at h with hle
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rw [pairStrings_def, List.length_take_of_le hle, List.take_append_drop]
    exact decodeWithIndex_eq_some_iff.mp hd

private def splitAtLen (n : ℕ) (z : List Bool) : Option (List Bool × List Bool) :=
  if n ≤ z.length then some (z.take n, z.drop n) else none

private lemma primrec_splitAtLen : Primrec₂ splitAtLen :=
  Primrec.ite (Primrec.nat_le.comp Primrec.fst (Primrec.list_length.comp Primrec.snd))
    (Primrec.option_some.comp (Primrec.pair Primrec.list_take Primrec.list_drop))
    (Primrec.const none)

/-- The partial parser `Computability.unpairStrings` is primitive recursive. -/
theorem primrec_unpairStrings : Primrec unpairStrings := by
  refine ((Primrec.option_bind₁ (primrec_splitAtLen.comp Primrec.fst Primrec.snd)).comp
    primrec_decodeWithIndex).of_eq fun u ↦ ?_
  rw [unpairStrings_def]
  rcases decodeWithIndex u with _ | ⟨n, z⟩ <;> rfl

/-- Fixed-width least-significant-bit-first binary representation of `n : ℕ` of exact length `k`,
recursively prepending `decide (n % 2 = 1)` to `padBits (k - 1) (n / 2)`. -/
def padBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: padBits k (n / 2)

/-- Definitional characterization of `Computability.padBits` by recursion on the bit width `k`. -/
lemma padBits_def (k n : ℕ) :
    padBits k n =
      match k with
      | 0 => []
      | k + 1 => decide (n % 2 = 1) :: padBits k (n / 2) := by
  cases k <;> rfl

/-- `Computability.padBits` of width `0` is the empty binary word `[]`. -/
@[simp, grind =] lemma padBits_zero (n : ℕ) : padBits 0 n = [] := rfl

/-- `Computability.padBits` of width `k + 1` prepends `decide (n % 2 = 1)` to
`padBits k (n / 2)`. -/
@[simp, grind =]
lemma padBits_succ (k n : ℕ) : padBits (k + 1) n = decide (n % 2 = 1) :: padBits k (n / 2) := rfl

/-- For all `k n : ℕ`, `Computability.padBits k n` has exact length `k`. -/
@[simp, grind =]
lemma length_padBits (k n : ℕ) : (padBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [ih]

/-- Evaluating `Computability.ofBits` on `Computability.padBits k n` yields `n % 2 ^ k`. -/
@[simp, grind =]
lemma ofBits_padBits (k n : ℕ) : ofBits (padBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    rw [padBits_succ, ofBits_cons, ih]
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; ring
    have hlt : 2 * (n / 2 % 2 ^ k) + n % 2 < 2 ^ (k + 1) := by
      have := Nat.mod_lt (n / 2) (Nat.two_pow_pos k)
      omega
    have heq : n = (2 * (n / 2 % 2 ^ k) + n % 2) + 2 ^ (k + 1) * (n / 2 / 2 ^ k) := by
      have h₁ := Nat.div_add_mod (n / 2) (2 ^ k)
      have h₂ := Nat.div_add_mod n 2
      rw [hpow]
      linarith
    have hmod : n % 2 ^ (k + 1) = 2 * (n / 2 % 2 ^ k) + n % 2 := by
      conv_lhs => rw [heq]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0, Nat.bit]
    · simp [h1, Nat.bit]

/-- When `n < 2 ^ k`, `Computability.ofBits (Computability.padBits k n)` recovers `n`. -/
lemma ofBits_padBits_of_lt {k n : ℕ} (h : n < 2 ^ k) : ofBits (padBits k n) = n := by
  rw [ofBits_padBits, Nat.mod_eq_of_lt h]

/-- On `{0, …, 2 ^ k - 1}`, `Computability.padBits k` is injective. -/
lemma padBits_inj {k m n : ℕ} (hm : m < 2 ^ k) (hn : n < 2 ^ k) :
    padBits k m = padBits k n ↔ m = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hb := congr_arg ofBits h
  rwa [ofBits_padBits_of_lt hm, ofBits_padBits_of_lt hn] at hb

/-- The fixed-width binary padding map `Computability.padBits` is primitive recursive. -/
theorem primrec_padBits : Primrec₂ padBits := by
  let step : ℕ × List Bool → ℕ × List Bool :=
    fun st ↦ (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)])
  have hodd : Primrec (fun st : ℕ × List Bool ↦ decide (st.1 % 2 = 1)) :=
    (Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2)) (Primrec.const 1)).decide
  have hstep : Primrec step :=
    (Primrec.nat_div.comp Primrec.fst (Primrec.const 2)).pair
      (Primrec.list_concat.comp Primrec.snd hodd)
  have hit : Primrec (fun kn : ℕ × ℕ ↦ (step^[kn.1] (kn.2, [])).2) :=
    Primrec.snd.comp
      (Primrec.nat_iterate Primrec.fst (Primrec.snd.pair (Primrec.const []))
        (hstep.comp Primrec.snd).to₂)
  have hiter_eq : ∀ k n (acc : List Bool), (step^[k] (n, acc)).2 = acc ++ padBits k n := by
    intro k
    induction k with
    | zero => intro n acc; simp
    | succ k ih =>
      intro n acc
      rw [Function.iterate_succ_apply, ih (n / 2) (acc ++ [decide (n % 2 = 1)]),
        List.append_assoc, List.singleton_append, padBits_succ]
  exact hit.of_eq fun ⟨k, n⟩ ↦ by simpa using hiter_eq k n []

/-- Plain Kolmogorov complexity of `n : ℕ` is bounded above by the binary bit-length `n.bits.length`
up to a uniform additive constant: `∃ c, ∀ n, C(n) ≤ |bits(n)| + c`. -/
theorem plainComplexityNat_le_length_bits :
    ∃ c : ℕ, ∀ n : ℕ, plainComplexityNat n ≤ n.bits.length + c := by
  have hM : IsPlainMachine (fun p _ ↦ Part.some (natAsString (ofBits p))) :=
    isPlainMachine_iff.mpr
      ((primrec_natAsString.comp primrec_ofBits).comp Primrec.fst).to_comp.partrec
  obtain ⟨c, hc⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨c, fun n ↦ ?_⟩
  rw [plainComplexityNat_def]
  refine hc n.bits (natAsString n) ?_
  simp only [ofBits_bits, Part.mem_some_iff]

/-- Logarithmic upper bound on the plain Kolmogorov complexity of `n : ℕ` (under the standard
convention `Nat.log2 0 = 0`): there exists `c : ℕ` such that $C(n) \le \lfloor \log_2 n \rfloor + c$
for every `n : ℕ`. -/
theorem plainComplexityNat_le_log2 :
    ∃ c : ℕ, ∀ n : ℕ, plainComplexityNat n ≤ Nat.log2 n + c := by
  obtain ⟨c, hc⟩ := plainComplexityNat_le_length_bits
  refine ⟨c + 1, fun n ↦ ?_⟩
  have h₁ := hc n
  have h₂ := length_bits_le_log2_add_one n
  omega

/-- Plain Kolmogorov complexity on `ℕ` is asymptotically bounded above by `Nat.log2`
($C(n) \le^+ \lfloor \log_2 n \rfloor$, with `Nat.log2 0 = 0`). -/
theorem asymptoticLe_plainComplexityNat_log2 : plainComplexityNat ≤⁺ Nat.log2 :=
  asymptoticLe_iff.mpr plainComplexityNat_le_log2

end UnpairingAndPadding

section PairComplexityAndMutualInfo

/-- Plain Kolmogorov complexity $C(x, y) := C(\langle x, y \rangle_{\mathrm{sd}})$ of a pair of
binary words `(x, y)` encoded via `Computability.pairStrings`. -/
noncomputable def plainComplexityPair (x y : List Bool) : ℕ :=
  plainComplexity (pairStrings x y)

/-- Definitional characterization of `Computability.plainComplexityPair`. -/
lemma plainComplexityPair_def (x y : List Bool) :
    plainComplexityPair x y = plainComplexity (pairStrings x y) := rfl

/-- Conditional plain Kolmogorov complexity
$C(x \mid y, z) := C(x \mid \langle y, z \rangle_{\mathrm{sd}})$ of `x` given a pair `(y, z)`
encoded via `Computability.pairStrings`. -/
noncomputable def plainComplexityGivenPair (x y z : List Bool) : ℕ :=
  plainComplexityCond x (pairStrings y z)

/-- Definitional characterization of `Computability.plainComplexityGivenPair`. -/
lemma plainComplexityGivenPair_def (x y z : List Bool) :
    plainComplexityGivenPair x y z = plainComplexityCond x (pairStrings y z) := rfl

/-- Plain algorithmic mutual information $I_C(x : y) := C(y) - C(y \mid x) \in \mathbb{Z}$ of `x`
about `y`, measuring the number of bits saved in describing `y` when `x` is provided as auxiliary
input. -/
noncomputable def plainMutualInfo (x y : List Bool) : ℤ :=
  (plainComplexity y : ℤ) - (plainComplexityCond y x : ℤ)

/-- Definitional characterization of `Computability.plainMutualInfo`. -/
lemma plainMutualInfo_def (x y : List Bool) :
    plainMutualInfo x y = (plainComplexity y : ℤ) - (plainComplexityCond y x : ℤ) := rfl

/-- Unconditional plain complexity of the first component is bounded above by plain pair complexity
up to a uniform additive constant: `∃ c, ∀ x y, C(x) ≤ C(x, y) + c`. -/
theorem plainComplexity_le_plainComplexityPair_left :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexity x ≤ plainComplexityPair x y + c := by
  have hf : Computable (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).1) :=
    (Primrec.fst.comp
      (Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], [])))).to_comp
  obtain ⟨c, hc⟩ := plainComplexity_map_le hf
  refine ⟨c, fun x y ↦ ?_⟩
  simpa [plainComplexityPair_def] using hc (pairStrings x y)

/-- Unconditional plain complexity of the second component is bounded above by plain pair complexity
up to a uniform additive constant: `∃ c, ∀ x y, C(y) ≤ C(x, y) + c`. -/
theorem plainComplexity_le_plainComplexityPair_right :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexity y ≤ plainComplexityPair x y + c := by
  have hf : Computable (fun u : List Bool ↦ ((unpairStrings u).getD ([], [])).2) :=
    (Primrec.snd.comp
      (Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], [])))).to_comp
  obtain ⟨c, hc⟩ := plainComplexity_map_le hf
  refine ⟨c, fun x y ↦ ?_⟩
  simpa [plainComplexityPair_def] using hc (pairStrings x y)

/-- Plain pair complexity is symmetric up to a uniform additive constant:
`∃ c, ∀ x y, C(x, y) ≤ C(y, x) + c`. -/
theorem plainComplexityPair_comm_le :
    ∃ c : ℕ, ∀ x y : List Bool, plainComplexityPair x y ≤ plainComplexityPair y x + c := by
  have hunp : Primrec (fun u : List Bool ↦ (unpairStrings u).getD ([], [])) :=
    Primrec.option_getD.comp primrec_unpairStrings (Primrec.const ([], []))
  have hf : Computable (fun u : List Bool ↦
      pairStrings ((unpairStrings u).getD ([], [])).2 ((unpairStrings u).getD ([], [])).1) :=
    (primrec_pairStrings.comp ((Primrec.snd.comp hunp).pair (Primrec.fst.comp hunp))).to_comp
  obtain ⟨c, hc⟩ := plainComplexity_map_le hf
  refine ⟨c, fun x y ↦ ?_⟩
  simpa [plainComplexityPair_def] using hc (pairStrings y x)

/-- Plain pair complexity is asymptotically symmetric (`=⁺`) on `List Bool × List Bool`. -/
theorem asymptoticEq_plainComplexityPair_swap :
    (fun xy : List Bool × List Bool ↦ plainComplexityPair xy.1 xy.2) =⁺
      (fun xy : List Bool × List Bool ↦ plainComplexityPair xy.2 xy.1) := by
  obtain ⟨c, hc⟩ := plainComplexityPair_comm_le
  exact asymptoticEq_iff.mpr
    ⟨asymptoticLe_iff.mpr ⟨c, fun ⟨x, y⟩ ↦ hc x y⟩,
      asymptoticLe_iff.mpr ⟨c, fun ⟨x, y⟩ ↦ hc y x⟩⟩

/-- Plain algorithmic mutual information is non-negative up to a uniform additive constant:
`∃ c : ℕ, ∀ x y, -(c : ℤ) ≤ I_C(x : y)`. -/
theorem neg_le_plainMutualInfo :
    ∃ c : ℕ, ∀ x y : List Bool, -(c : ℤ) ≤ plainMutualInfo x y := by
  obtain ⟨c, hc⟩ := plainComplexityCond_le_plainComplexity
  refine ⟨c, fun x y ↦ ?_⟩
  have h := hc y x
  rw [plainMutualInfo_def]
  omega

/-- Plain algorithmic mutual information $I_C(x : y)$ never exceeds $C(y)$. -/
theorem plainMutualInfo_le_plainComplexity_right (x y : List Bool) :
    plainMutualInfo x y ≤ (plainComplexity y : ℤ) := by
  rw [plainMutualInfo_def]
  omega

private def parseSeqProg (p : List Bool) : Option (List Bool × List Bool) :=
  match unpairStrings p with
  | none => none
  | some (b, rest) =>
    if ofBits b ≤ rest.length then
      some (rest.take (ofBits b), rest.drop (ofBits b))
    else
      none

private lemma parseSeqProg_pairStrings (px py : List Bool) :
    parseSeqProg (pairStrings px.length.bits (px ++ py)) = some (px, py) := by
  simp [parseSeqProg]

private lemma primrec_parseSeqProg : Primrec parseSeqProg := by
  refine ((Primrec.option_bind₁
    (primrec_splitAtLen.comp (primrec_ofBits.comp Primrec.fst) Primrec.snd)).comp
    primrec_unpairStrings).of_eq fun p ↦ ?_
  simp only [parseSeqProg]
  rcases unpairStrings p with _ | ⟨b, r⟩ <;> rfl

/-- Upper bound in the Kolmogorov–Levin chain rule with $2 \lfloor \log_2 C(x) \rfloor$ delimiter
overhead: there exists `c : ℕ` such that
$C(x, y) \le C(x) + C(y \mid x) + 2 \lfloor \log_2 C(x) \rfloor + c$ for all `x y : List Bool`. -/
theorem plainComplexityPair_le_add_two_log2 :
    ∃ c : ℕ, ∀ x y : List Bool,
      plainComplexityPair x y ≤
        plainComplexity x + plainComplexityCond y x +
          2 * Nat.log2 (plainComplexity x) + c := by
  let M : List Bool → List Bool →. List Bool :=
    fun p _ ↦ (Part.ofOption (parseSeqProg p)).bind fun q ↦
      (univPlainMachine q.1 []).bind fun x ↦
        (univPlainMachine q.2 x).map fun y ↦ pairStrings x y
  have hU := isPlainMachine_iff.mp isPlainMachine_univPlainMachine
  have hM : IsPlainMachine M := by
    have hparse : Partrec (fun pz : List Bool × List Bool ↦ Part.ofOption (parseSeqProg pz.1)) :=
      (primrec_parseSeqProg.to_comp.comp fst).ofOption
    have hstep₁ :
        Partrec (fun a : (List Bool × List Bool) × (List Bool × List Bool) ↦
          univPlainMachine a.2.1 []) :=
      Partrec₂.comp hU (fst.comp snd) (Computable.const [])
    have hstep₂ :
        Partrec (fun b : ((List Bool × List Bool) × (List Bool × List Bool)) × List Bool ↦
          (univPlainMachine b.1.2.2 b.2).map fun y ↦ pairStrings b.2 y) :=
      Partrec.map (Partrec₂.comp hU (snd.comp (snd.comp fst)) snd)
        (primrec_pairStrings.to_comp.comp ((snd.comp fst).pair snd)).to₂
    exact isPlainMachine_iff.mpr (Partrec.bind hparse (Partrec.bind hstep₁ hstep₂.to₂).to₂)
  obtain ⟨cM, hcM⟩ := plainComplexity_le_of_isPlainMachine hM
  refine ⟨cM + 3, fun x y ↦ ?_⟩
  let px := minPlainProg x []
  let py := minPlainProg y x
  let p := pairStrings px.length.bits (px ++ py)
  have hmem : pairStrings x y ∈ M p [] := by
    simp only [M, Part.mem_bind_iff, Part.mem_ofOption, Part.mem_map_iff]
    exact ⟨(px, py), parseSeqProg_pairStrings px py, x, mem_univPlainMachine_minPlainProg x [],
      y, mem_univPlainMachine_minPlainProg y x, rfl⟩
  have hle := hcM p (pairStrings x y) hmem
  have hplen : p.length =
      2 * (plainComplexity x).bits.length + plainComplexity x + plainComplexityCond y x + 1 := by
    simp only [p, px, py, length_pairStrings, List.length_append, length_minPlainProg,
      plainComplexityCond_nil]
    omega
  have hbits := length_bits_le_log2_add_one (plainComplexity x)
  rw [plainComplexityPair_def]
  omega

/-- Subadditivity of unconditional plain Kolmogorov complexity via conditional complexity: there
exists `c : ℕ` such that $C(y) \le C(x) + C(y \mid x) + 2 \lfloor \log_2 C(x) \rfloor + c$ for all
`x y : List Bool`. -/
theorem plainComplexity_le_add_cond :
    ∃ c : ℕ, ∀ x y : List Bool,
      plainComplexity y ≤
        plainComplexity x + plainComplexityCond y x +
          2 * Nat.log2 (plainComplexity x) + c := by
  obtain ⟨c₁, hc₁⟩ := plainComplexity_le_plainComplexityPair_right
  obtain ⟨c₂, hc₂⟩ := plainComplexityPair_le_add_two_log2
  refine ⟨c₁ + c₂, fun x y ↦ ?_⟩
  have h₁ := hc₁ x y
  have h₂ := hc₂ x y
  omega

private lemma log2_le_of_le_add {a b c : ℕ} (h : a ≤ b + c) :
    Nat.log2 a ≤ Nat.log2 (b + 2) + c := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have h₁ : b + 3 ≤ 2 ^ (Nat.log2 (b + 2) + 1) := Nat.lt_log2_self
    have h₂ : c + 1 ≤ 2 ^ c := Nat.lt_two_pow_self
    have h₃ : a < (b + 3) * (c + 1) := by nlinarith
    have h₄ : (b + 3) * (c + 1) ≤ 2 ^ (Nat.log2 (b + 2) + c + 1) := by
      rw [Nat.add_right_comm _ c 1, Nat.pow_add]
      exact Nat.mul_le_mul h₁ h₂
    exact Nat.le_of_lt_succ ((Nat.log2_lt ha).mpr (h₃.trans_le h₄))

/-- Upper bound in the Kolmogorov–Levin chain rule with $\log_2(C(x, y) + 2)$ error term: there
exist `c₁ c₀ : ℕ` such that
$C(x, y) \le C(x) + C(y \mid x) + c₁ \lfloor \log_2(C(x, y) + 2) \rfloor + c₀$ for all
`x y : List Bool`. -/
theorem plainComplexityPair_le_add_log2_pair :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      plainComplexityPair x y ≤
        plainComplexity x + plainComplexityCond y x +
          c₁ * Nat.log2 (plainComplexityPair x y + 2) + c₀ := by
  obtain ⟨cL, hcL⟩ := plainComplexity_le_plainComplexityPair_left
  obtain ⟨cU, hcU⟩ := plainComplexityPair_le_add_two_log2
  refine ⟨2, 2 * cL + cU, fun x y ↦ ?_⟩
  have hlog := log2_le_of_le_add (hcL x y)
  have hU := hcU x y
  omega

end PairComplexityAndMutualInfo

section KolmogorovLevinSymmetry

private def stagePairAt (c : Nat.Partrec.Code) (m σ : ℕ) : Option (List Bool × List Bool) :=
  if (stageProg σ).length ≤ m then
    (evalPlainStep c (stageProg σ) [] σ.unpair.1).bind unpairStrings
  else
    none

private lemma primrec_stagePairAt (c : Nat.Partrec.Code) : Primrec₂ (stagePairAt c) := by
  have hprog : Primrec (fun mσ : ℕ × ℕ ↦ stageProg mσ.2) :=
    primrec_stageProg.comp Primrec.snd
  have hcond : PrimrecPred (fun mσ : ℕ × ℕ ↦ (stageProg mσ.2).length ≤ mσ.1) :=
    Primrec.nat_le.comp (Primrec.list_length.comp hprog) Primrec.fst
  have hstep : Primrec (fun mσ : ℕ × ℕ ↦ evalPlainStep c (stageProg mσ.2) [] mσ.2.unpair.1) :=
    (primrec_evalPlainStep_code c).comp
      ((hprog.pair (Primrec.const [])).pair (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have hbind : Primrec (fun mσ : ℕ × ℕ ↦
      (evalPlainStep c (stageProg mσ.2) [] mσ.2.unpair.1).bind unpairStrings) :=
    (Primrec.option_bind₁ primrec_unpairStrings).comp hstep
  exact Primrec.ite hcond hbind (Primrec.const none)

private lemma plainComplexityPair_le_of_stagePairAt {c : Nat.Partrec.Code}
    (hc : evalPlainCode c = univPlainMachine) {m σ : ℕ} {uv : List Bool × List Bool}
    (h : stagePairAt c m σ = some uv) : plainComplexityPair uv.1 uv.2 ≤ m := by
  simp only [stagePairAt] at h
  split_ifs at h with hlen
  rcases Option.bind_eq_some_iff.mp h with ⟨w, hw, hunp⟩
  rw [unpairStrings_eq_some_iff.mp hunp] at hw
  have hmem := mem_evalPlainCode_of_mem_evalPlainStep hw
  rw [hc] at hmem
  rw [plainComplexityPair_def]
  exact (plainComplexity_le hmem).trans hlen

private lemma exists_stagePairAt_of_plainComplexityPair_le {c : Nat.Partrec.Code}
    (hc : evalPlainCode c = univPlainMachine) {x y : List Bool} {m : ℕ}
    (h : plainComplexityPair x y ≤ m) : ∃ σ : ℕ, stagePairAt c m σ = some (x, y) := by
  rw [plainComplexityPair_def, plainComplexity_le_iff] at h
  obtain ⟨p, hp, hmem⟩ := h
  rw [← hc] at hmem
  obtain ⟨t, ht⟩ := exists_mem_evalPlainStep_of_mem_evalPlainCode hmem
  rw [Option.mem_def] at ht
  refine ⟨Nat.pair t (encode p), ?_⟩
  simp only [stagePairAt, stageProg_pair_encode, Nat.unpair_pair, hp, ↓reduceIte, ht,
    Option.bind_some, unpairStrings_pairStrings]

private lemma primrecRel_list_mem {α : Type*} [Primcodable α] :
    PrimrecRel (fun (L : List α) (b : α) ↦ b ∈ L) := by
  classical
  exact (PrimrecRel.exists_mem_list Primrec.eq).of_eq fun _ _ ↦ by simp

private def accumOpt {α : Type*} [DecidableEq α] (step : ℕ → Option α) : ℕ → List α
  | 0 => []
  | N + 1 =>
    let L := accumOpt step N
    match step N with
    | none => L
    | some a => if a ∈ L then L else L ++ [a]

private lemma primrec_accumOpt {α β : Type*} [Primcodable α] [Primcodable β] [DecidableEq β]
    {g : α → ℕ → Option β} (hg : Primrec₂ g) {f : α → ℕ} (hf : Primrec f) :
    Primrec (fun a ↦ accumOpt (g a) (f a)) := by
  let recStep : α → (ℕ × List β) → List β :=
    fun a nL ↦ Option.casesOn (g a nL.1) nL.2 (fun b ↦ if b ∈ nL.2 then nL.2 else nL.2 ++ [b])
  have ho : Primrec (fun p : α × (ℕ × List β) ↦ g p.1 p.2.1) :=
    hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hL : Primrec (fun p : α × (ℕ × List β) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hbranch : Primrec₂ (fun (p : α × (ℕ × List β)) (b : β) ↦
      if b ∈ p.2.2 then p.2.2 else p.2.2 ++ [b]) :=
    Primrec.ite (primrecRel_list_mem.comp (hL.comp Primrec.fst) Primrec.snd)
      (hL.comp Primrec.fst) (Primrec.list_concat.comp (hL.comp Primrec.fst) Primrec.snd)
  refine (Primrec.nat_rec' hf (Primrec.const [])
    (Primrec.option_casesOn ho hL hbranch).to₂).of_eq fun a ↦ ?_
  dsimp only [recStep]
  induction f a with
  | zero => rfl
  | succ N ih =>
    change Option.casesOn (g a N) (Nat.rec [] _ N) _ = accumOpt (g a) (N + 1)
    rw [ih]; simp only [accumOpt]; rcases g a N <;> rfl

private lemma isPrefix_accumOpt {α : Type*} [DecidableEq α] (step : ℕ → Option α) {N₁ N₂ : ℕ}
    (h : N₁ ≤ N₂) : accumOpt step N₁ <+: accumOpt step N₂ := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step n _ ih =>
    refine ih.trans ?_
    rcases hst : step n with _ | a <;> simp only [accumOpt, hst]
    · exact List.prefix_refl _
    · split_ifs <;> [exact List.prefix_refl _; exact List.prefix_append _ [a]]

private lemma nodup_accumOpt {α : Type*} [DecidableEq α] (step : ℕ → Option α) (N : ℕ) :
    (accumOpt step N).Nodup := by
  induction N with
  | zero => exact List.nodup_nil
  | succ N ih =>
    rcases hst : step N with _ | a <;> simp only [accumOpt, hst]
    · exact ih
    · split_ifs with hmem
      · exact ih
      · exact List.nodup_append.mpr
          ⟨ih, List.nodup_singleton a, fun x hx y hy hxy ↦ hmem (by subst hxy; simp_all)⟩

private lemma mem_accumOpt_iff {α : Type*} [DecidableEq α] {step : ℕ → Option α} {N : ℕ} {a : α} :
    a ∈ accumOpt step N ↔ ∃ σ < N, step σ = some a := by
  induction N with
  | zero => simp [accumOpt]
  | succ N ih =>
    have hstep_iff : (∃ σ < N + 1, step σ = some a) ↔
        (∃ σ < N, step σ = some a) ∨ step N = some a := by
      refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, ?_⟩
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hσ) with rfl | hlt
        · exact Or.inr h
        · exact Or.inl ⟨σ, hlt, h⟩
      · rintro (⟨σ, hσ, h⟩ | h)
        · exact ⟨σ, Nat.lt_succ_of_lt hσ, h⟩
        · exact ⟨N, Nat.lt_succ_self N, h⟩
    rw [hstep_iff, ← ih]
    rcases hst : step N with _ | b <;> simp only [accumOpt, hst, reduceCtorEq, or_false]
    split_ifs with hmem
    · simp only [Option.some.injEq, iff_self_or]
      rintro rfl
      exact hmem
    · simp [Option.some.injEq, eq_comm]

private def enumPairsUpTo (c : Nat.Partrec.Code) (m N : ℕ) : List (List Bool × List Bool) :=
  accumOpt (stagePairAt c m) N

private lemma primrec_enumPairsUpTo (c : Nat.Partrec.Code) : Primrec₂ (enumPairsUpTo c) :=
  primrec_accumOpt ((primrec_stagePairAt c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
    Primrec.snd

private lemma isPrefix_enumPairsUpTo {c : Nat.Partrec.Code} {m N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    enumPairsUpTo c m N₁ <+: enumPairsUpTo c m N₂ :=
  isPrefix_accumOpt (stagePairAt c m) h

private lemma nodup_enumPairsUpTo (c : Nat.Partrec.Code) (m N : ℕ) :
    (enumPairsUpTo c m N).Nodup :=
  nodup_accumOpt (stagePairAt c m) N

private lemma mem_enumPairsUpTo_iff {c : Nat.Partrec.Code} {m N : ℕ}
    {uv : List Bool × List Bool} :
    uv ∈ enumPairsUpTo c m N ↔ ∃ σ < N, stagePairAt c m σ = some uv :=
  mem_accumOpt_iff

private def fiberUpTo (c : Nat.Partrec.Code) (m : ℕ) (x : List Bool) (N : ℕ) : List (List Bool) :=
  ((enumPairsUpTo c m N).filter (fun uv ↦ decide (uv.1 = x))).map Prod.snd

private lemma primrec_fiberUpTo (c : Nat.Partrec.Code) :
    Primrec (fun a : (ℕ × List Bool) × ℕ ↦ fiberUpTo c a.1.1 a.1.2 a.2) := by
  have henum : Primrec (fun a : (ℕ × List Bool) × ℕ ↦ enumPairsUpTo c a.1.1 a.2) :=
    (primrec_enumPairsUpTo c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hR : PrimrecRel (fun (uv : List Bool × List Bool) (x : List Bool) ↦ uv.1 = x) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  exact Primrec.list_map (hR.listFilter.comp henum (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp Primrec.snd).to₂

private lemma mem_fiberUpTo_iff {c : Nat.Partrec.Code} {m N : ℕ} {x v : List Bool} :
    v ∈ fiberUpTo c m x N ↔ (x, v) ∈ enumPairsUpTo c m N := by
  simp only [fiberUpTo, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨⟨_, _⟩, ⟨hmem, rfl⟩, rfl⟩ ↦ hmem, fun h ↦ ⟨(x, v), ⟨h, rfl⟩, rfl⟩⟩

private lemma nodup_fiberUpTo (c : Nat.Partrec.Code) (m : ℕ) (x : List Bool) (N : ℕ) :
    (fiberUpTo c m x N).Nodup := by
  refine ((nodup_enumPairsUpTo c m N).filter _).map_on ?_
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ (rfl : v₁ = v₂)
  simp only [List.mem_filter, decide_eq_true_eq] at h₁ h₂
  rw [h₁.2, h₂.2]

private lemma isPrefix_fiberUpTo {c : Nat.Partrec.Code} {m : ℕ} {x : List Bool} {N₁ N₂ : ℕ}
    (h : N₁ ≤ N₂) : fiberUpTo c m x N₁ <+: fiberUpTo c m x N₂ := by
  rcases isPrefix_enumPairsUpTo (c := c) (m := m) h with ⟨R, hR⟩
  exact ⟨(R.filter (fun uv ↦ decide (uv.1 = x))).map Prod.snd,
    by simp only [fiberUpTo, ← hR, List.filter_append, List.map_append]⟩

private lemma primrec_two_pow : Primrec (fun s : ℕ ↦ 2 ^ s) := by
  refine (Primrec.nat_iterate Primrec.id (Primrec.const 1)
    (Primrec.nat_double.comp Primrec.snd).to₂).of_eq fun s ↦ ?_
  dsimp only [id_eq]
  induction s with
  | zero => rfl
  | succ s ih => rw [Function.iterate_succ_apply', ih, Nat.pow_succ]; ring

private def heavyStepAt (c : Nat.Partrec.Code) (m s σ : ℕ) : Option (List Bool) :=
  (stagePairAt c m σ).bind fun uv ↦
    if 2 ^ s ≤ (fiberUpTo c m uv.1 (σ + 1)).length then some uv.1 else none

private lemma primrec_heavyStepAt (c : Nat.Partrec.Code) :
    Primrec (fun msσ : (ℕ × ℕ) × ℕ ↦ heavyStepAt c msσ.1.1 msσ.1.2 msσ.2) := by
  have hst : Primrec (fun msσ : (ℕ × ℕ) × ℕ ↦ stagePairAt c msσ.1.1 msσ.2) :=
    (primrec_stagePairAt c).comp (Primrec.fst.comp Primrec.fst) Primrec.snd
  have hfib : Primrec (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) ↦
      (fiberUpTo c q.1.1.1 q.2.1 (q.1.2 + 1)).length) :=
    Primrec.list_length.comp <| (primrec_fiberUpTo c).comp <|
      (((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  have hcond : PrimrecPred (fun q : ((ℕ × ℕ) × ℕ) × (List Bool × List Bool) ↦
      2 ^ q.1.1.2 ≤ (fiberUpTo c q.1.1.1 q.2.1 (q.1.2 + 1)).length) :=
    Primrec.nat_le.comp
      (primrec_two_pow.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) hfib
  exact Primrec.option_bind hst
    (Primrec.ite hcond (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.const none))

private def heavyUpTo (c : Nat.Partrec.Code) (m s N : ℕ) : List (List Bool) :=
  accumOpt (heavyStepAt c m s) N

private lemma primrec_heavyUpTo (c : Nat.Partrec.Code) :
    Primrec (fun a : (ℕ × ℕ) × ℕ ↦ heavyUpTo c a.1.1 a.1.2 a.2) :=
  primrec_accumOpt
    ((primrec_heavyStepAt c).comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)).to₂
    Primrec.snd

private lemma isPrefix_heavyUpTo {c : Nat.Partrec.Code} {m s N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    heavyUpTo c m s N₁ <+: heavyUpTo c m s N₂ :=
  isPrefix_accumOpt (heavyStepAt c m s) h

private lemma nodup_heavyUpTo (c : Nat.Partrec.Code) (m s N : ℕ) :
    (heavyUpTo c m s N).Nodup :=
  nodup_accumOpt (heavyStepAt c m s) N

private lemma mem_heavyUpTo_iff {c : Nat.Partrec.Code} {m s N : ℕ} {u : List Bool} :
    u ∈ heavyUpTo c m s N ↔ 2 ^ s ≤ (fiberUpTo c m u N).length := by
  rw [heavyUpTo, mem_accumOpt_iff]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, fun hge ↦ ?_⟩
  · simp only [heavyStepAt, Option.bind_eq_some_iff] at h
    rcases h with ⟨uv, _, hif⟩
    split_ifs at hif with hlen
    simp only [Option.some.injEq] at hif; subst hif
    exact hlen.trans (isPrefix_fiberUpTo (Nat.succ_le_of_lt hσ)).length_le
  · induction N with
    | zero =>
      simp only [fiberUpTo, enumPairsUpTo, accumOpt, List.filter_nil, List.map_nil,
        List.length_nil] at hge
      exact absurd hge (not_le.mpr (Nat.two_pow_pos s))
    | succ N ih =>
      by_cases hprev : 2 ^ s ≤ (fiberUpTo c m u N).length
      · rcases ih hprev with ⟨σ, hσ, h⟩
        exact ⟨σ, Nat.lt_succ_of_lt hσ, h⟩
      · refine ⟨N, Nat.lt_succ_self N, ?_⟩
        have hne_fib : fiberUpTo c m u (N + 1) ≠ fiberUpTo c m u N := fun heq ↦
          hprev (heq ▸ hge)
        rcases hst : stagePairAt c m N with _ | uv
        · exact absurd (by simp [fiberUpTo, enumPairsUpTo, accumOpt, hst]) hne_fib
        · have huv : uv.1 = u := by
            by_contra hne_u
            refine hne_fib ?_
            simp only [fiberUpTo, enumPairsUpTo, accumOpt, hst]
            split_ifs <;> simp [List.filter_append, hne_u]
          simp [heavyStepAt, hst, huv, hge]

private lemma card_finset_plainComplexityPair_le_lt {F : Finset (List Bool × List Bool)} {m : ℕ}
    (hF : ∀ uv ∈ F, plainComplexityPair uv.1 uv.2 ≤ m) :
    F.card < 2 ^ (m + 1) := by
  have : Finite {z : List Bool | plainComplexity z < m + 1} :=
    (finite_plainComplexity_lt (m + 1)).to_subtype
  let f : {uv : List Bool × List Bool // uv ∈ F} →
      {z : List Bool | plainComplexity z < m + 1} :=
    fun uv ↦ ⟨pairStrings uv.val.1 uv.val.2, by
      have h := hF uv.val uv.property
      rw [plainComplexityPair_def] at h
      simp only [Set.mem_ofPred_eq]
      omega⟩
  have hinj : Function.Injective f := by
    intro a b hab
    have hval : pairStrings a.val.1 a.val.2 = pairStrings b.val.1 b.val.2 :=
        congr_arg Subtype.val hab
    exact Subtype.ext (pairStrings_uncurry_injective hval)
  have hle : Nat.card {uv : List Bool × List Bool // uv ∈ F} ≤ 2 ^ (m + 1) - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexity_lt (m + 1))
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
  omega

private lemma length_heavyUpTo_lt {c : Nat.Partrec.Code} (hc : evalPlainCode c = univPlainMachine)
    {m s : ℕ} (hs : s ≤ m) (N : ℕ) :
    (heavyUpTo c m s N).length < 2 ^ (m + 1 - s) := by
  let H := (heavyUpTo c m s N).toFinset
  let E := (enumPairsUpTo c m N).toFinset
  let fib (u : List Bool) : Finset (List Bool × List Bool) :=
    (fiberUpTo c m u N).toFinset.map ⟨fun v ↦ (u, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  have hsub : H.biUnion fib ⊆ E := by
    intro uv huv
    simp only [Finset.mem_biUnion, fib, Finset.mem_map, List.mem_toFinset] at huv
    rcases huv with ⟨u, -, v, hv, rfl⟩
    exact List.mem_toFinset.mpr (mem_fiberUpTo_iff.mp hv)
  have hdisj : (H : Set (List Bool)).PairwiseDisjoint fib := by
    intro u₁ _ u₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro uv h₁ h₂
    simp only [fib, Finset.mem_map] at h₁ h₂
    rcases h₁ with ⟨v₁, -, rfl⟩
    rcases h₂ with ⟨v₂, -, heq⟩
    exact hne (Prod.mk.inj heq).1.symm
  have hfib_card : ∀ u ∈ H, 2 ^ s ≤ (fib u).card := by
    intro u hu
    rw [List.mem_toFinset, mem_heavyUpTo_iff] at hu
    simp only [fib, Finset.card_map, List.toFinset_card_of_nodup (nodup_fiberUpTo c m u N)]
    exact hu
  have hmul_le : H.card * 2 ^ s ≤ E.card := by
    calc H.card * 2 ^ s
        = ∑ _u ∈ H, 2 ^ s := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ H, (fib u).card := Finset.sum_le_sum hfib_card
      _ = (H.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ E.card := Finset.card_le_card hsub
  have hE_lt : E.card < 2 ^ (m + 1) := by
    refine card_finset_plainComplexityPair_le_lt fun uv huv ↦ ?_
    rw [List.mem_toFinset, mem_enumPairsUpTo_iff] at huv
    rcases huv with ⟨σ, -, hσ⟩
    exact plainComplexityPair_le_of_stagePairAt hc hσ
  have hpow : 2 ^ (m + 1) = 2 ^ (m + 1 - s) * 2 ^ s := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have hH_len : (heavyUpTo c m s N).length = H.card :=
    (List.toFinset_card_of_nodup (nodup_heavyUpTo c m s N)).symm
  rw [hH_len]
  have hlt : H.card * 2 ^ s < 2 ^ (m + 1 - s) * 2 ^ s := hpow ▸ hmul_le.trans_lt hE_lt
  exact Nat.lt_of_mul_lt_mul_right hlt

private lemma getElem?_eq_of_isPrefix {α : Type*} {L₁ L₂ : List α} {j : ℕ} {a : α}
    (hpref : L₁ <+: L₂) (hj : L₁[j]? = some a) : L₂[j]? = some a := by
  rcases hpref with ⟨R, rfl⟩
  rcases List.getElem?_eq_some_iff.mp hj with ⟨hlt, rfl⟩
  rwa [List.getElem?_append_left hlt]

private lemma mem_rfindOpt_getElem?_of_isPrefix {α : Type*} {f : ℕ → List α}
    (hmono : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → f n₁ <+: f n₂) {j n₀ : ℕ} {a : α}
    (h : (f n₀)[j]? = some a) :
    a ∈ Nat.rfindOpt (fun n ↦ (f n)[j]?) := by
  have hdom : (Nat.rfindOpt (fun n ↦ (f n)[j]?)).Dom := Nat.rfindOpt_dom.mpr ⟨n₀, a, h⟩
  have hmem := Part.get_mem hdom
  obtain ⟨n₁, hn₁⟩ := Nat.rfindOpt_spec hmem
  rw [Option.mem_def] at hn₁
  rcases le_total n₀ n₁ with hle | hle
  · have heq := (getElem?_eq_of_isPrefix (hmono hle) h).symm.trans hn₁
    cases heq; exact hmem
  · have heq := (getElem?_eq_of_isPrefix (hmono hle) hn₁).symm.trans h
    cases heq; exact hmem

private def fiberEnumStage (c : Nat.Partrec.Code) (p x : List Bool) (N : ℕ) : Option (List Bool) :=
  match unpairStrings p with
  | none => none
  | some (mb, jb) => (fiberUpTo c (ofBits mb) x N)[ofBits jb]?

private lemma primrec_fiberEnumStage (c : Nat.Partrec.Code) :
    Primrec (fun pxN : (List Bool × List Bool) × ℕ ↦
      fiberEnumStage c pxN.1.1 pxN.1.2 pxN.2) := by
  have hunp : Primrec (fun pxN : (List Bool × List Bool) × ℕ ↦ unpairStrings pxN.1.1) :=
    primrec_unpairStrings.comp (Primrec.fst.comp Primrec.fst)
  have hbranch : Primrec₂
      (fun (pxN : (List Bool × List Bool) × ℕ) (mj : List Bool × List Bool) ↦
        (fiberUpTo c (ofBits mj.1) pxN.1.2 pxN.2)[ofBits mj.2]?) :=
    Primrec.list_getElem?.comp
      ((primrec_fiberUpTo c).comp
        (((primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)).pair
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))).pair
          (Primrec.snd.comp Primrec.fst)))
      (primrec_ofBits.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn hunp (Primrec.const none) hbranch).of_eq fun ⟨⟨p, x⟩, N⟩ ↦ ?_
  simp only [fiberEnumStage]
  rcases unpairStrings p <;> rfl

private def fiberEnumMachine (c : Nat.Partrec.Code) (p x : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (fiberEnumStage c p x)

private lemma isPlainMachine_fiberEnumMachine (c : Nat.Partrec.Code) :
    IsPlainMachine (fiberEnumMachine c) :=
  isPlainMachine_iff.mpr (Partrec.rfindOpt (primrec_fiberEnumStage c).to_comp.to₂)

private def heavyEnumStage (c : Nat.Partrec.Code) (p : List Bool) (N : ℕ) : Option (List Bool) :=
  match unpairStrings p with
  | none => none
  | some (mb, ib) =>
    let m := ofBits mb
    (heavyUpTo c m (m + 1 - ib.length) N)[ofBits ib]?

private lemma primrec_heavyEnumStage (c : Nat.Partrec.Code) :
    Primrec (fun pyN : (List Bool × List Bool) × ℕ ↦ heavyEnumStage c pyN.1.1 pyN.2) := by
  have hunp : Primrec (fun pyN : (List Bool × List Bool) × ℕ ↦ unpairStrings pyN.1.1) :=
    primrec_unpairStrings.comp (Primrec.fst.comp Primrec.fst)
  have hm : Primrec
      (fun q : ((List Bool × List Bool) × ℕ) × (List Bool × List Bool) ↦ ofBits q.2.1) :=
    primrec_ofBits.comp (Primrec.fst.comp Primrec.snd)
  have hs : Primrec
      (fun q : ((List Bool × List Bool) × ℕ) × (List Bool × List Bool) ↦
        ofBits q.2.1 + 1 - q.2.2.length) :=
    Primrec.nat_sub.comp (Primrec.succ.comp hm)
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
  have hbranch : Primrec₂
      (fun (pyN : (List Bool × List Bool) × ℕ) (mi : List Bool × List Bool) ↦
        (heavyUpTo c (ofBits mi.1) (ofBits mi.1 + 1 - mi.2.length) pyN.2)[ofBits mi.2]?) :=
    Primrec.list_getElem?.comp
      ((primrec_heavyUpTo c).comp
        ((hm.pair hs).pair (Primrec.snd.comp Primrec.fst)))
      (primrec_ofBits.comp (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn hunp (Primrec.const none) hbranch).of_eq fun ⟨⟨p, _⟩, N⟩ ↦ ?_
  simp only [heavyEnumStage]
  rcases unpairStrings p <;> rfl

private def heavyEnumMachine (c : Nat.Partrec.Code) (p _ : List Bool) : Part (List Bool) :=
  Nat.rfindOpt (heavyEnumStage c p)

private lemma isPlainMachine_heavyEnumMachine (c : Nat.Partrec.Code) :
    IsPlainMachine (heavyEnumMachine c) :=
  isPlainMachine_iff.mpr (Partrec.rfindOpt (primrec_heavyEnumStage c).to_comp.to₂)

private lemma finite_fiber_plainComplexityPair_le (x : List Bool) (m : ℕ) :
    {v : List Bool | plainComplexityPair x v ≤ m}.Finite := by
  have : Finite {z : List Bool | plainComplexity z < m + 1} :=
    (finite_plainComplexity_lt (m + 1)).to_subtype
  let f : {v : List Bool | plainComplexityPair x v ≤ m} →
      {z : List Bool | plainComplexity z < m + 1} :=
    fun v ↦ ⟨pairStrings x v.val, by
      have hv := v.property
      simp only [Set.mem_ofPred_eq] at hv ⊢
      rw [plainComplexityPair_def] at hv
      omega⟩
  have hinj : Function.Injective f := fun a b h ↦
    Subtype.ext (eq_right_of_pairStrings_eq (congr_arg Subtype.val h))
  exact Set.finite_coe_iff.mp (Finite.of_injective f hinj)

private lemma log2_mono {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (Nat.le_log2 (by omega)).mpr ((Nat.log2_self_le ha).trans h)

/-- Kolmogorov–Levin lower bound (1967) for plain pair complexity: there exist uniform constants
`c₁ c₀ : ℕ` such that
$C(x) + C(y \mid x) \le C(x, y) + c₁ \lfloor \log_2(C(x, y) + 2) \rfloor + c₀$ for all binary
words `x` and `y`. -/
theorem add_le_plainComplexityPair_add_log2 :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      plainComplexity x + plainComplexityCond y x ≤
        plainComplexityPair x y + c₁ * Nat.log2 (plainComplexityPair x y + 2) + c₀ := by
  obtain ⟨cU, hcU⟩ := exists_evalPlainCode_eq isPlainMachine_univPlainMachine
  obtain ⟨cA, hcA⟩ := plainComplexityCond_le_of_isPlainMachine
    (isPlainMachine_fiberEnumMachine cU)
  obtain ⟨cB, hcB⟩ := plainComplexity_le_of_isPlainMachine
    (isPlainMachine_heavyEnumMachine cU)
  refine ⟨4, cA + cB + 8, fun x y ↦ ?_⟩
  classical
  let m := plainComplexityPair x y
  have hfin := finite_fiber_plainComplexityPair_le x m
  let Fx := hfin.toFinset
  have hy_mem : y ∈ Fx := hfin.mem_toFinset.mpr (le_refl m)
  have hFx_pos : 0 < Fx.card := Finset.card_pos.mpr ⟨y, hy_mem⟩
  have hFx_lt : Fx.card < 2 ^ (m + 1) := by
    have hmap : (Fx.map ⟨fun v ↦ (x, v), fun _ _ h ↦ (Prod.mk.inj h).2⟩).card < 2 ^ (m + 1) := by
      refine card_finset_plainComplexityPair_le_lt fun uv huv ↦ ?_
      rcases Finset.mem_map.mp huv with ⟨v, hv, rfl⟩
      exact hfin.mem_toFinset.mp hv
    simpa using hmap
  let s := Nat.log2 Fx.card
  have hs_pow_le : 2 ^ s ≤ Fx.card := Nat.log2_self_le hFx_pos.ne'
  have hFx_lt_pow : Fx.card < 2 ^ (s + 1) := Nat.lt_log2_self
  have hs_le_m : s ≤ m := by
    have hlt : s < m + 1 := (Nat.log2_lt hFx_pos.ne').mpr hFx_lt
    omega
  -- Part (a): bound `plainComplexityCond y x` via `fiberEnumMachine cU`
  obtain ⟨σ₀, hσ₀⟩ := exists_stagePairAt_of_plainComplexityPair_le hcU (le_refl m)
  have hy_fib : y ∈ fiberUpTo cU m x (σ₀ + 1) :=
    mem_fiberUpTo_iff.mpr (mem_enumPairsUpTo_iff.mpr ⟨σ₀, Nat.lt_succ_self σ₀, hσ₀⟩)
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hy_fib
  have hfib_sub : (fiberUpTo cU m x (σ₀ + 1)).toFinset ⊆ Fx := by
    intro v hv
    rw [List.mem_toFinset, mem_fiberUpTo_iff, mem_enumPairsUpTo_iff] at hv
    rcases hv with ⟨σ, -, hσ⟩
    exact hfin.mem_toFinset.mpr (plainComplexityPair_le_of_stagePairAt hcU hσ)
  have hj_pow : j < 2 ^ (s + 1) := by
    have hlen : (fiberUpTo cU m x (σ₀ + 1)).length ≤ Fx.card := by
      rw [← List.toFinset_card_of_nodup (nodup_fiberUpTo cU m x (σ₀ + 1))]
      exact Finset.card_le_card hfib_sub
    omega
  let pA := pairStrings m.bits (padBits (s + 1) j)
  have hmemA : y ∈ fiberEnumMachine cU pA x := by
    have hstage : fiberEnumStage cU pA x = fun N ↦ (fiberUpTo cU m x N)[j]? := funext fun N ↦ by
      simp only [fiberEnumStage, pA, unpairStrings_pairStrings, ofBits_bits,
        ofBits_padBits_of_lt hj_pow]
    rw [fiberEnumMachine, hstage]
    exact mem_rfindOpt_getElem?_of_isPrefix (fun _ _ h ↦ isPrefix_fiberUpTo h)
      (List.getElem?_eq_some_iff.mpr ⟨hj_lt, hj_eq⟩)
  have hcond_le : plainComplexityCond y x ≤ 2 * m.bits.length + s + 2 + cA := by
    have h := hcA pA y x hmemA
    simp only [pA, length_pairStrings, length_padBits] at h
    omega
  -- Part (b): bound `plainComplexity x` via `heavyEnumMachine cU`
  have hex_stage : ∀ v ∈ Fx, ∃ σ, stagePairAt cU m σ = some (x, v) := fun v hv ↦
    exists_stagePairAt_of_plainComplexityPair_le hcU (hfin.mem_toFinset.mp hv)
  let stageOf (v : List Bool) : ℕ :=
    if hv : v ∈ Fx then Classical.choose (hex_stage v hv) + 1 else 0
  let M := Fx.sup stageOf
  have hFx_sub : Fx ⊆ (fiberUpTo cU m x M).toFinset := by
    intro v hv
    have hlt_M : Classical.choose (hex_stage v hv) < M := by
      have hle_M : stageOf v ≤ M := Finset.le_sup hv
      simp only [stageOf, hv, ↓reduceDIte] at hle_M
      omega
    exact List.mem_toFinset.mpr (mem_fiberUpTo_iff.mpr
      (mem_enumPairsUpTo_iff.mpr ⟨_, hlt_M, Classical.choose_spec (hex_stage v hv)⟩))
  have hx_heavy : x ∈ heavyUpTo cU m s M := by
    rw [mem_heavyUpTo_iff, ← List.toFinset_card_of_nodup (nodup_fiberUpTo cU m x M)]
    exact hs_pow_le.trans (Finset.card_le_card hFx_sub)
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hx_heavy
  have hi_pow : i < 2 ^ (m + 1 - s) := hi_lt.trans (length_heavyUpTo_lt hcU hs_le_m M)
  let pB := pairStrings m.bits (padBits (m + 1 - s) i)
  have hmemB : x ∈ heavyEnumMachine cU pB [] := by
    have hs_sub : m + 1 - (m + 1 - s) = s := by omega
    have hstage : heavyEnumStage cU pB = fun N ↦ (heavyUpTo cU m s N)[i]? := funext fun N ↦ by
      simp only [heavyEnumStage, pB, unpairStrings_pairStrings, ofBits_bits, length_padBits,
        hs_sub, ofBits_padBits_of_lt hi_pow]
    rw [heavyEnumMachine, hstage]
    exact mem_rfindOpt_getElem?_of_isPrefix (fun _ _ h ↦ isPrefix_heavyUpTo h)
      (List.getElem?_eq_some_iff.mpr ⟨hi_lt, hi_eq⟩)
  have hplain_le : plainComplexity x ≤ 2 * m.bits.length + (m + 1 - s) + 1 + cB := by
    have h := hcB pB x hmemB
    simp only [pB, length_pairStrings, length_padBits] at h
    omega
  -- Part (c): combine (a) and (b)
  have hbits : m.bits.length ≤ Nat.log2 (m + 2) + 1 := by
    have h₁ := length_bits_le_log2_add_one m
    have h₂ := log2_mono (Nat.le_add_right m 2)
    omega
  change plainComplexity x + plainComplexityCond y x ≤ m + 4 * Nat.log2 (m + 2) + (cA + cB + 8)
  omega

/-- Two-sided Kolmogorov–Levin chain rule for plain Kolmogorov complexity: there exist uniform
constants `c₁ c₀ : ℕ` such that
$|C(x, y) - (C(x) + C(y \mid x))| \le c₁ \lfloor \log_2(C(x, y) + 2) \rfloor + c₀$ for all
`x y : List Bool`. -/
theorem abs_plainComplexityPair_sub_add_le_log2 :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |(plainComplexityPair x y : ℤ) -
          ((plainComplexity x : ℤ) + (plainComplexityCond y x : ℤ))| ≤
        (c₁ : ℤ) * (Nat.log2 (plainComplexityPair x y + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨u₁, u₀, hu⟩ := plainComplexityPair_le_add_log2_pair
  obtain ⟨l₁, l₀, hl⟩ := add_le_plainComplexityPair_add_log2
  refine ⟨max u₁ l₁, max u₀ l₀, fun x y ↦ ?_⟩
  have hu' := hu x y
  have hl' := hl x y
  have hm₁ : u₁ * Nat.log2 (plainComplexityPair x y + 2) ≤
      max u₁ l₁ * Nat.log2 (plainComplexityPair x y + 2) :=
    Nat.mul_le_mul_right _ (le_max_left u₁ l₁)
  have hm₂ : l₁ * Nat.log2 (plainComplexityPair x y + 2) ≤
      max u₁ l₁ * Nat.log2 (plainComplexityPair x y + 2) :=
    Nat.mul_le_mul_right _ (le_max_right u₁ l₁)
  have hc₁ : u₀ ≤ max u₀ l₀ := le_max_left u₀ l₀
  have hc₂ : l₀ ≤ max u₀ l₀ := le_max_right u₀ l₀
  rw [abs_le]
  omega

/-- Kolmogorov–Levin symmetry of plain algorithmic mutual information up to a logarithmic error
term: there exist uniform constants `c₁ c₀ : ℕ` such that
$|I_C(x : y) - I_C(y : x)| \le c₁ \lfloor \log_2(C(x, y) + 2) \rfloor + c₀$ for all
`x y : List Bool`. -/
theorem abs_sub_plainMutualInfo_le_log2 :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      |plainMutualInfo x y - plainMutualInfo y x| ≤
        (c₁ : ℤ) * (Nat.log2 (plainComplexityPair x y + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨k₁, k₀, hk⟩ := abs_plainComplexityPair_sub_add_le_log2
  obtain ⟨cs, hcs⟩ := plainComplexityPair_comm_le
  refine ⟨2 * k₁, 2 * k₀ + k₁ * (cs + 2) + cs, fun x y ↦ ?_⟩
  have h₁ := hk x y
  have h₂ := hk y x
  have hsw₁ := hcs x y
  have hsw₂ := hcs y x
  have hlog_yx : Nat.log2 (plainComplexityPair y x + 2) ≤
      Nat.log2 (plainComplexityPair x y + 2) + (cs + 2) :=
    log2_le_of_le_add (by omega)
  have hmul : (k₁ : ℤ) * (Nat.log2 (plainComplexityPair y x + 2) : ℤ) ≤
      (k₁ : ℤ) * (Nat.log2 (plainComplexityPair x y + 2) : ℤ) + (k₁ : ℤ) * ((cs + 2 : ℕ) : ℤ) := by
    have hcast : (Nat.log2 (plainComplexityPair y x + 2) : ℤ) ≤
        (Nat.log2 (plainComplexityPair x y + 2) : ℤ) + ((cs + 2 : ℕ) : ℤ) := by
      exact_mod_cast hlog_yx
    nlinarith
  rw [abs_le] at h₁ h₂ ⊢
  rw [plainMutualInfo_def, plainMutualInfo_def]
  have hsw₁' : (plainComplexityPair x y : ℤ) ≤ (plainComplexityPair y x : ℤ) + (cs : ℤ) := by
    exact_mod_cast hsw₁
  have hsw₂' : (plainComplexityPair y x : ℤ) ≤ (plainComplexityPair x y : ℤ) + (cs : ℤ) := by
    exact_mod_cast hsw₂
  push_cast at hmul ⊢
  exact ⟨by linarith, by linarith⟩

/-- Plain algorithmic mutual information $I_C(x : y)$ is bounded above by $C(x)$ up to a
logarithmic error term in $C(x, y)$. -/
theorem plainMutualInfo_le_plainComplexity_left_add_log2 :
    ∃ c₁ c₀ : ℕ, ∀ x y : List Bool,
      plainMutualInfo x y ≤
        (plainComplexity x : ℤ) +
          (c₁ : ℤ) * (Nat.log2 (plainComplexityPair x y + 2) : ℤ) + (c₀ : ℤ) := by
  obtain ⟨c₁, c₀, h⟩ := abs_sub_plainMutualInfo_le_log2
  refine ⟨c₁, c₀, fun x y ↦ ?_⟩
  have hsym := (abs_le.mp (h x y)).2
  have hle := plainMutualInfo_le_plainComplexity_right y x
  omega

end KolmogorovLevinSymmetry

section LogarithmicSharpness

/-- In every dyadic interval $[2^r, 2^{r+1})$, some integer `m : ℕ` has plain Kolmogorov complexity
`plainComplexityNat m ≥ r`. -/
theorem exists_mem_Ico_and_le_plainComplexityNat (r : ℕ) :
    ∃ m ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1)), r ≤ plainComplexityNat m := by
  by_contra h
  push Not at h
  have : Finite {z : List Bool | plainComplexity z < r} :=
    (finite_plainComplexity_lt r).to_subtype
  let f : {m : ℕ // m ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1))} →
      {z : List Bool | plainComplexity z < r} :=
    fun m ↦ ⟨natAsString m.val, by
      have hm := h m.val m.property
      rwa [plainComplexityNat_def] at hm⟩
  have hinj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (natAsString_injective (congr_arg Subtype.val hab))
  have hle : Nat.card {m : ℕ // m ∈ Finset.Ico (2 ^ r) (2 ^ (r + 1))} ≤ 2 ^ r - 1 :=
    (Nat.card_le_card_of_injective f hinj).trans (card_plainComplexity_lt r)
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_Ico] at hle
  have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  omega

/-- Logarithmic sharpness of the Kolmogorov–Levin decomposition and plain mutual-information
symmetry: there exists a uniform constant `c : ℕ` such that for every `k ≥ 1` there exist binary
words `x` and `y` with `2 ^ (k - 1) ≤ plainComplexityPair x y` for which both the chain-rule gap
$C(x) + C(y \mid x) - C(x, y)$ and the mutual-information asymmetry $|I_C(x : y) - I_C(y : x)|$ are
at least $\lfloor \log_2(C(x, y) + 2) \rfloor - c$. -/
theorem exists_plainComplexityPair_gap_log2 :
    ∃ c : ℕ, ∀ k : ℕ, 1 ≤ k →
      ∃ x y : List Bool,
        2 ^ (k - 1) ≤ plainComplexityPair x y ∧
          (Nat.log2 (plainComplexityPair x y + 2) : ℤ) - (c : ℤ) ≤
            (plainComplexity x : ℤ) + (plainComplexityCond y x : ℤ) -
              (plainComplexityPair x y : ℤ) ∧
          (Nat.log2 (plainComplexityPair x y + 2) : ℤ) - (c : ℤ) ≤
            |plainMutualInfo x y - plainMutualInfo y x| := by
  have hf_pair : Computable (fun z : List Bool ↦ pairStrings (natAsString z.length) z) :=
    (primrec_pairStrings.comp
      ((primrec_natAsString.comp Primrec.list_length).pair Primrec.id)).to_comp
  obtain ⟨c₁, hc₁⟩ := plainComplexity_map_le hf_pair
  obtain ⟨c₂, hc₂⟩ := plainComplexity_le_length
  obtain ⟨c₃, hc₃⟩ := plainComplexityCond_le_plainComplexity
  obtain ⟨c₄, hc₄⟩ := plainComplexity_le_plainComplexityPair_right
  have hM_len : IsPlainMachine (fun _ z ↦ Part.some (natAsString z.length)) :=
    isPlainMachine_iff.mpr
      ((primrec_natAsString.comp Primrec.list_length).comp Primrec.snd).to_comp.partrec
  obtain ⟨c₅, hc₅⟩ := plainComplexityCond_le_of_isPlainMachine hM_len
  let d := c₃ + c₄ + 1
  refine ⟨2 * c₁ + 2 * c₂ + c₅ + 2, fun k hk ↦ ?_⟩
  let r := k + d
  obtain ⟨m, hm_Ico, hm_compl⟩ := exists_mem_Ico_and_le_plainComplexityNat r
  rw [Finset.mem_Ico] at hm_Ico
  rcases hm_Ico with ⟨hm_lo, hm_hi⟩
  obtain ⟨w, hw_len, hw_cond⟩ := exists_length_eq_and_le_plainComplexityCond m (natAsString m)
  rw [plainComplexityNat_def] at hm_compl
  have hpair_ub : plainComplexityPair (natAsString m) w ≤ m + c₁ + c₂ := by
    have h₁ : plainComplexityPair (natAsString m) w ≤ plainComplexity w + c₁ := by
      rw [plainComplexityPair_def, ← hw_len]
      exact hc₁ w
    have h₂ := hc₂ w
    omega
  have hlog_ub : Nat.log2 (plainComplexityPair (natAsString m) w + 2) ≤ r + c₁ + c₂ + 2 := by
    have hA : 2 ≤ 2 ^ (r + 1) := by
      have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hB : c₁ + c₂ + 2 < 2 ^ (c₁ + c₂ + 2) := Nat.lt_two_pow_self
    have hB₂ : 2 ≤ 2 ^ (c₁ + c₂ + 2) := by omega
    have hlt_pow : plainComplexityPair (natAsString m) w + 2 < 2 ^ (r + c₁ + c₂ + 3) := by
      have hmul : 2 ^ (r + c₁ + c₂ + 3) = 2 ^ (r + 1) * 2 ^ (c₁ + c₂ + 2) := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hmul]
      nlinarith
    exact Nat.le_of_lt_succ ((Nat.log2_lt (by positivity)).mpr hlt_pow)
  refine ⟨natAsString m, w, ?_, ?_, ?_⟩
  · -- Lower bound `2 ^ (k - 1) ≤ plainComplexityPair (natAsString m) w`
    have ha : 1 ≤ 2 ^ (k - 1) := Nat.one_le_two_pow
    have hb : d < 2 ^ d := Nat.lt_two_pow_self
    have hb' : c₃ + c₄ + 1 ≤ 2 ^ d := by omega
    have hr_eq : r = (k - 1) + (d + 1) := by omega
    have hpow_r : 2 ^ r = 2 ^ (k - 1) * (2 * 2 ^ d) := by
      rw [hr_eq, Nat.pow_add, Nat.pow_succ]; ring
    have hlo : 2 ^ (k - 1) + (c₃ + c₄) ≤ 2 ^ r := by rw [hpow_r]; nlinarith
    have hw_plain : m ≤ plainComplexity w + c₃ := hw_cond.trans (hc₃ w (natAsString m))
    have hw_pair : plainComplexity w ≤ plainComplexityPair (natAsString m) w + c₄ :=
      hc₄ (natAsString m) w
    omega
  · -- Logarithmic lower bound on `C(x) + C(y | x) - C(x, y)`
    omega
  · -- Logarithmic lower bound on `|I_C(x : y) - I_C(y : x)|`
    have hw_ub : plainComplexity w ≤ m + c₂ := by
      have h := hc₂ w
      omega
    have hx_cond_ub : plainComplexityCond (natAsString m) w ≤ c₅ := by
      have h := hc₅ [] (natAsString w.length) w (Part.mem_some _)
      rw [hw_len, List.length_nil, Nat.zero_add] at h
      exact h
    have hmut : (Nat.log2 (plainComplexityPair (natAsString m) w + 2) : ℤ) -
        ((2 * c₁ + 2 * c₂ + c₅ + 2 : ℕ) : ℤ) ≤
          plainMutualInfo w (natAsString m) - plainMutualInfo (natAsString m) w := by
      rw [plainMutualInfo_def, plainMutualInfo_def]
      omega
    exact hmut.trans ((le_abs_self _).trans_eq (abs_sub_comm _ _))

end LogarithmicSharpness

end Computability

end

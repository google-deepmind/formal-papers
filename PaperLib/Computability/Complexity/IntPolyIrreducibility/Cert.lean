module

public import PaperLib.Computability.Complexity.BinaryArith.Basic
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.CslibBridge

import Mathlib.Data.Nat.Bits
import PaperLib.Computability.Complexity.BinaryArith.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Combinators
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.SignedArithmetic

/-!
# Polynomial-Time Certificate Verifier for Integer Polynomial Irreducibility

Defines the witness representation `IrredCert`, its framed binary encoding `encIrredCert`, and the
deterministic polynomial-time boolean verifier `checkIrredCert` checking primitivity, primality of
a small modulus `p`, Hensel lifting modulo `p^k`, witness-assisted repeated-squaring Rabin
irreducibility modulo `p`, and a pure-integer orthogonal lattice lower-bound certificate.

## Main definitions

- `PaperLib.Computability.IntPolyIrred.IrredCert`: structured NP witness type.
- `PaperLib.Computability.IntPolyIrred.encIrredCert`: framed binary encoding of `IrredCert`.
- `PaperLib.Computability.IntPolyIrred.checkIrredCert`: deterministic boolean certificate verifier.

## Main results

- `PaperLib.Computability.IntPolyIrred.computableInPolyTime_checkIrredCert`: `checkIrredCert` is
  computable in deterministic polynomial time.
- `PaperLib.Computability.IntPolyIrred.inNP_of_checkIrredCert`: reduces `_root_.Computability.InNP`
  under `encodeBinaryIntList` directly to soundness and polynomial-size completeness of
  `checkIrredCert`, together with encoding length helpers `length_encList_le` and
  `length_encPair_eq`.

## References

- D. G. Cantor, *Irreducible polynomials with integral coefficients have succinct certificates*,
  Journal of Algorithms 2 (1981), no. 4, 385–392, `doi:10.1016/0196-6774(81)90036-5`.
- A. K. Lenstra, H. W. Lenstra, Jr., and L. Lovász, *Factoring polynomials with rational
  coefficients*, Math. Ann. 261 (1982), no. 4, 515–534, `doi:10.1007/BF01457454`.
-/

public section

namespace PaperLib.Computability.IntPolyIrred

open _root_.Computability PaperLib.Computability PaperLib.Computability.PolyCombinators

/-! ### Witness Representation and Encoding -/

/-- Witness for one `p`-th powering step `y ≡ x ^ p (mod h, p)` via repeated squaring along the
little-endian binary expansion of `p`: `(sqs, accs)` with `sqs[j] = (s_j, u_j)` and
`accs[j] = (c_j, v_j)`. -/
abbrev PowStep := List (List ℤ × List ℤ) × List (List ℤ × List ℤ)

/-- Witness for one Rabin irreducibility step `1 ≤ m < l`: powering witness for
`g_m ≡ g_{m-1} ^ p (mod h, p)` and Bézout pair `(a_m, b_m)` for
`a_m * h + b_m * (g_m - X) ≡ 1 (mod p)`. -/
abbrev RabinStep := PowStep × (List ℤ × List ℤ)

/-- Prime modulus `p`, Hensel exponent `k` (both unary-encoded), and Hensel lift witness
`(h_k, q_k, r_k, s, t, w)`. -/
abbrev HenselPart := (ℕ × ℕ) × (List ℤ × List ℤ × List ℤ × List ℤ × List ℤ × List ℤ)

/-- Pure-integer orthogonal lattice lower-bound certificate `(B, V, Q)`. -/
abbrev LatticePart := List (List ℤ) × List (List ℤ) × List (List ℤ)

/-- Complete NP irreducibility certificate `(u, hensel, rabin, lattice)`. -/
abbrev IrredCert := List ℤ × HenselPart × List RabinStep × LatticePart

/-- Canonical signed binary embedding of integers `ℤ ↪ List Bool` agreeing with
`Computability.encodeBinaryInt`. -/
@[expose] def encIntBin : ℤ ↪ List Bool :=
  ⟨_root_.Computability.encodeBinaryInt, _root_.Computability.encodeBinaryInt_injective⟩

/-- Exact bit length of `encIntBin z`. -/
theorem length_encIntBin (z : ℤ) : (encIntBin z).length = z.natAbs.size + 1 := by
  change (_root_.Computability.encodeBinaryInt z).length = z.natAbs.size + 1
  rw [_root_.Computability.length_encodeBinaryInt, _root_.Computability.encodeBinaryNat_def,
    Nat.size_eq_bits_len]

/-- Framing-based binary encoding of integer coefficient lists matching `encList encIntBin`. -/
@[expose] def encPoly : List ℤ ↪ List Bool := encList encIntBin

/-- Binary encoding of `PowStep`. -/
@[expose] def encPowStep : PowStep ↪ List Bool :=
  encPair (encList (encPair encPoly encPoly)) (encList (encPair encPoly encPoly))

/-- Binary encoding of `RabinStep`. -/
@[expose] def encRabinStep : RabinStep ↪ List Bool :=
  encPair encPowStep (encPair encPoly encPoly)

/-- Binary encoding of `HenselPart`, with `p` and `k` encoded in unary. -/
@[expose] def encHenselPart : HenselPart ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair encPoly (encPair encPoly (encPair encPoly
      (encPair encPoly (encPair encPoly encPoly)))))

/-- Binary encoding of `LatticePart`. -/
@[expose] def encLatticePart : LatticePart ↪ List Bool :=
  encPair (encList encPoly) (encPair (encList encPoly) (encList encPoly))

/-- Binary encoding of `IrredCert`. -/
@[expose] def encIrredCert : IrredCert ↪ List Bool :=
  encPair encPoly (encPair encHenselPart (encPair (encList encRabinStep) encLatticePart))

/-! ### Elementary Pure-Integer Polynomial and Vector Operations -/

/-- Coefficient-wise sum of two integer polynomial coefficient lists. -/
@[expose] def polyAdd (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 + b.getD i 0

/-- Coefficient-wise difference of two integer polynomial coefficient lists. -/
@[expose] def polySub (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 - b.getD i 0

/-- Scalar multiplication of an integer polynomial coefficient list. -/
@[expose] def polyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map fun x ↦ c * x

/-- Convolution product of two integer polynomial coefficient lists. -/
@[expose] def polyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun k ↦
    ((List.range (k + 1)).map fun i ↦ a.getD i 0 * b.getD (k - i) 0).sum

/-- Exact polynomial equality up to trailing zeros. -/
@[expose] def polyEq (a b : List ℤ) : Bool :=
  (List.range (max a.length b.length)).all fun i ↦ decide (a.getD i 0 = b.getD i 0)

/-- Congruence of two integer polynomials modulo `p` (for `p > 0`). -/
@[expose] def polyEqModP (a b : List ℤ) (p : ℕ) : Bool :=
  (List.range (max a.length b.length)).all fun i ↦
    decide (((a.getD i 0 - b.getD i 0) % (p : ℤ)).toNat = 0)

/-- Integer dot product over the length of the first list. -/
@[expose] def dotProd (a b : List ℤ) : ℤ :=
  ((List.range a.length).map fun i ↦ a.getD i 0 * b.getD i 0).sum

/-- Height bound `H = ∑ |c_i| + 1` as an integer. -/
@[expose] def heightBound (cs : List ℤ) : ℤ :=
  (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1

/-- Entry `(i, j)` of the standard Hensel lattice basis `B_0` of dimension `d`: rows `i < l`
are `p^k e_i` and rows `l ≤ i < d` are `X^(i - l) h_k`. -/
@[expose] def b0Entry (l : ℕ) (pk : ℤ) (hk : List ℤ) (i j : ℕ) : ℤ :=
  if i < l then (if i = j then pk else 0)
  else if i - l ≤ j then hk.getD (j - (i - l)) 0 else 0

/-- Trial-division primality check for unary-encoded `p`. -/
@[expose] def checkPrime (p : ℕ) : Bool :=
  decide (2 ≤ p) && (List.range p).all fun q ↦ decide (q < 2) || decide (p % q ≠ 0)

/-- Verify a repeated-squaring witness for `accs[p.bits.length].1 ≡ prev ^ p (mod hk, p)`. -/
@[expose] def checkPowStep (p : ℕ) (hk prev : List ℤ) (ps : PowStep) : Bool :=
  let bits := p.bits
  let b := bits.length
  let sqs := ps.1
  let accs := ps.2
  decide (sqs.length = b) &&
  decide (accs.length = b + 1) &&
  polyEqModP (sqs.getD 0 ([], [])).1 prev p &&
  polyEqModP (accs.getD 0 ([], [])).1 [1] p &&
  (List.range b).all fun j ↦
    let sj := (sqs.getD j ([], [])).1
    let uj := (sqs.getD j ([], [])).2
    let sNext := (sqs.getD (j + 1) ([], [])).1
    let cj := (accs.getD j ([], [])).1
    let vj := (accs.getD j ([], [])).2
    let cNext := (accs.getD (j + 1) ([], [])).1
    (if j + 1 < b then polyEqModP (polyMul sj sj) (polyAdd sNext (polyMul uj hk)) p else true) &&
    polyEqModP (if bits.getD j false then polyMul cj sj else cj)
      (polyAdd cNext (polyMul vj hk)) p

/-- Verify the Rabin irreducibility witnesses for `h_k mod p` of degree `l = hk.length - 1`. -/
@[expose] def checkRabin (p : ℕ) (hk : List ℤ) (rabin : List RabinStep) : Bool :=
  let l := hk.length - 1
  let b := p.bits.length
  decide (rabin.length = l - 1) &&
  (List.range (l - 1)).all fun m ↦
    let prev :=
      if m = 0 then [0, 1]
      else ((rabin.getD (m - 1) (([], []), ([], []))).1.2.getD b ([], [])).1
    let step := rabin.getD m (([], []), ([], []))
    let gm := (step.1.2.getD b ([], [])).1
    checkPowStep p hk prev step.1 &&
    polyEqModP (polyAdd (polyMul step.2.1 hk) (polyMul step.2.2 (polySub gm [0, 1]))) [1] p

/-- Verify the pure-integer orthogonal lattice lower-bound certificate `(B, V, Q)`. -/
@[expose] def checkLattice (d l : ℕ) (pk Msq : ℤ) (hk : List ℤ) (lat : LatticePart) : Bool :=
  let B := lat.1
  let V := lat.2.1
  let Q := lat.2.2
  decide (B.length = d) &&
  decide (V.length = d) &&
  decide (Q.length = d) &&
  B.all (fun row ↦ decide (row.length = d)) &&
  V.all (fun row ↦ decide (row.length = d)) &&
  Q.all (fun row ↦ decide (row.length = d)) &&
  (List.range d).all (fun i ↦
    (List.range d).all fun j ↦
      decide (dotProd (V.getD i []) (B.map fun row ↦ row.getD j 0) = b0Entry l pk hk i j)) &&
  (List.range d).all (fun i ↦
    (List.range i).all fun j ↦
      decide (dotProd (B.getD j []) (Q.getD i []) = 0)) &&
  (List.range d).all fun i ↦
    let dq := dotProd (Q.getD i []) (Q.getD i [])
    let dbq := dotProd (B.getD i []) (Q.getD i [])
    decide (Msq * dq < dbq * dbq)

/-- Complete deterministic boolean verifier for integer polynomial irreducibility certificates. -/
@[expose] def checkIrredCert (x : List ℤ × IrredCert) : Bool :=
  let cs := x.1
  let u := x.2.1
  let p := x.2.2.1.1.1
  let k := x.2.2.1.1.2
  let hk := x.2.2.1.2.1
  let qk := x.2.2.1.2.2.1
  let rk := x.2.2.1.2.2.2.1
  let s := x.2.2.1.2.2.2.2.1
  let t := x.2.2.1.2.2.2.2.2.1
  let w := x.2.2.1.2.2.2.2.2.2
  let rabin := x.2.2.2.1
  let lat := x.2.2.2.2
  let d := cs.length - 1
  let l := hk.length - 1
  let pk := (p : ℤ) ^ k
  let H := heightBound cs
  let Msq := (H + 1) ^ (2 * d)
  decide (2 ≤ cs.length) &&
  decide (cs.getD d 0 ≠ 0) &&
  decide (u.length = cs.length) &&
  decide (dotProd u cs = 1) &&
  checkPrime p &&
  decide (((cs.getD d 0) % (p : ℤ)).toNat ≠ 0) &&
  decide (1 ≤ k) &&
  decide (2 ≤ hk.length) &&
  decide (hk.length ≤ cs.length) &&
  decide (hk.getD l 0 = 1) &&
  polyEq cs (polyAdd (polyMul hk qk) (polyScale pk rk)) &&
  polyEq [1] (polySub (polyAdd (polyMul s hk) (polyMul t qk)) (polyScale (p : ℤ) w)) &&
  checkRabin p hk rabin &&
  (if hk.length < cs.length then checkLattice d l pk Msq hk lat else true)

/-! ### Polynomial-Time Complexity of `checkIrredCert` -/

section PolyTime

private theorem pfstE {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (encPair encA encB) encA Prod.fst :=
  (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
    (instHasCslibEncodingEmb encA) (instHasCslibEncodingEmb encB)).of_cslib.comp pfst

private theorem psndE {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool) :
    ComputableInPolyTime (encPair encA encB) encB Prod.snd :=
  (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
    (instHasCslibEncodingEmb encA) (instHasCslibEncodingEmb encB)).of_cslib.comp psnd

private theorem pmkE {γ α β : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α} {g : γ → β}
    (hf : ComputableInPolyTime encIn encA f) (hg : ComputableInPolyTime encIn encB g) :
    ComputableInPolyTime encIn (encPair encA encB) (fun x ↦ (f x, g x)) :=
  (hf.prodMk hg).comp
    (@instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (instHasCslibEncodingEmb encA) (instHasCslibEncodingEmb encB)).to_cslib

private theorem encList_bridge {α : Type} (enc : α ↪ List Bool) :
    HasCslibEncoding (fun xs : List α ↦ encodeFramedBoolLists (xs.map enc)) (encList enc) :=
  HasCslibEncoding.of_framedList fun xs ↦ by
    simp [encodeFramedBoolLists_def, List.flatMap_map]

private theorem encList_length_poly {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (encList enc) unaryUnit List.length :=
  (encList_bridge enc).of_cslib.comp
    (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_length
      (List.map enc) (fun _ ↦ rfl) (fun xs ↦ by simp))

private theorem encList_getD_poly {α : Type} (enc : α ↪ List Bool) (d : α) :
    ComputableInPolyTime (encodeProdList (encList enc) unaryUnit) enc
      (fun p : List α × ℕ ↦ p.1.getD p.2 d) := by
  let eIn := encodeProdList (encList enc) unaryUnit
  have hraw : ComputableInPolyTime eIn (id : List Bool → List Bool)
      (fun p : List α × ℕ ↦ (p.1.map enc).getD p.2 []) :=
    ((pfst.comp (encList_bridge enc).of_cslib).prodMk psnd).comp
      (computableInPolyTime_reencode_along computableInPolyTime_framedBoolLists_getD
        (fun p : List α × ℕ ↦ (p.1.map enc, p.2))
        (fun ⟨_, _⟩ ↦ by simp [encodeProdList_apply]) (fun _ ↦ rfl))
  have hcond := plt psnd (pfst.comp (encList_length_poly enc))
  exact computableInPolyTime_of_encode_eq
    (ComputableInPolyTime.ite hcond hraw (pconst (enc d))) fun p ↦ by
      dsimp only [Function.comp_apply, id_eq]
      by_cases h : p.2 < p.1.length <;> simp [h]

private theorem encList_getD {α β : Type} {encIn : α ↪ List Bool} {enc : β ↪ List Bool}
    {fl : α → List β} {fi : α → ℕ} (d : β)
    (hl : ComputableInPolyTime encIn (encList enc) fl)
    (hi : ComputableInPolyTime encIn unaryUnit fi) :
    ComputableInPolyTime encIn enc (fun x ↦ (fl x).getD (fi x) d) :=
  (hl.prodMk hi).comp (encList_getD_poly enc d)

private theorem encList_build {α β : Type} {encIn : α ↪ List Bool} {enc : β ↪ List Bool}
    {bound : α → ℕ} {f : α × ℕ → β}
    (hb : ComputableInPolyTime encIn unaryUnit bound)
    (hf : ComputableInPolyTime (encodeProdList encIn unaryUnit) enc f) :
    ComputableInPolyTime encIn (encList enc)
      (fun x ↦ (List.range (bound x)).map fun i ↦ f (x, i)) := by
  have hraw : ComputableInPolyTime (encodeProdList encIn unaryUnit) (id : List Bool → List Bool)
      (fun p ↦ enc (f p)) :=
    computableInPolyTime_of_encode_eq hf fun _ ↦ rfl
  have hbuild := computableInPolyTime_framedBoolLists_build hb hraw
  have hfr : ComputableInPolyTime encIn
      (fun xs : List β ↦ encodeFramedBoolLists (xs.map enc))
      (fun x ↦ (List.range (bound x)).map fun i ↦ f (x, i)) :=
    computableInPolyTime_of_encode_eq hbuild fun x ↦ by
      simp [List.map_map, Function.comp_def]
  exact hfr.comp (encList_bridge enc).to_cslib

private theorem list_map_eq_range {α β : Type*} (d : α) (l : List α) (f : α → β) :
    l.map f = (List.range l.length).map fun i ↦ f (l.getD i d) := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  have hi : i < l.length := by simpa using hi₁
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi]

private theorem list_all_eq_range {α : Type*} (d : α) (l : List α) (p : α → Bool) :
    l.all p = (List.range l.length).all fun i ↦ p (l.getD i d) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi; rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · intro h a ha
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    have hi' := h i hi; rwa [List.getD_eq_getElem _ _ hi] at hi'

private theorem encList_map {α β γ : Type} {encIn : α ↪ List Bool}
    {encB : β ↪ List Bool} {encC : γ ↪ List Bool} (d : β)
    {fl : α → List β} {f : α × β → γ}
    (hl : ComputableInPolyTime encIn (encList encB) fl)
    (hf : ComputableInPolyTime (encodeProdList encIn encB) encC f) :
    ComputableInPolyTime encIn (encList encC) (fun x ↦ (fl x).map fun b ↦ f (x, b)) := by
  have hget : ComputableInPolyTime (encodeProdList encIn unaryUnit) encB
      (fun q : α × ℕ ↦ (fl q.1).getD q.2 d) :=
    ((pfst.comp hl).prodMk psnd).comp (encList_getD_poly encB d)
  exact (encList_build (hl.comp (encList_length_poly encB)) ((pfst.prodMk hget).comp hf)).of_eq
    fun x ↦ (list_map_eq_range d (fl x) fun b ↦ f (x, b)).symm

private theorem encList_all {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} (d : β)
    {fl : α → List β} {p : α × β → Bool}
    (hl : ComputableInPolyTime encIn (encList encB) fl)
    (hp : ComputableInPolyTime (encodeProdList encIn encB) encodeBool p) :
    ComputableInPolyTime encIn encodeBool (fun x ↦ (fl x).all fun b ↦ p (x, b)) := by
  have hget : ComputableInPolyTime (encodeProdList encIn unaryUnit) encB
      (fun q : α × ℕ ↦ (fl q.1).getD q.2 d) :=
    ((pfst.comp hl).prodMk psnd).comp (encList_getD_poly encB d)
  exact ((hl.comp (encList_length_poly encB)).forall_lt ((pfst.prodMk hget).comp hp)).of_eq
    fun x ↦ (list_all_eq_range d (fl x) fun b ↦ p (x, b)).symm

private theorem hasCslibEncoding_encodeBinaryIntList :
    HasCslibEncoding encodeBinaryIntList encPoly :=
  HasCslibEncoding.of_framedList fun xs ↦ by
    rw [encodeBinaryIntList_def, encodeFramedBoolLists_def, List.flatMap_map]
    rfl

private theorem pmax_u {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ max (f x) (g x)) :=
  (ComputableInPolyTime.ite (ple hf hg) hg hf).of_eq fun x ↦ by simp [max_def]

private theorem pIntAdd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encIntBin f) (hg : ComputableInPolyTime ea encIntBin g) :
    ComputableInPolyTime ea encIntBin (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_add

private theorem pIntSub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encIntBin f) (hg : ComputableInPolyTime ea encIntBin g) :
    ComputableInPolyTime ea encIntBin (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_sub

private theorem pIntMul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encIntBin f) (hg : ComputableInPolyTime ea encIntBin g) :
    ComputableInPolyTime ea encIntBin (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_mul

private theorem pIntEq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encIntBin f) (hg : ComputableInPolyTime ea encIntBin g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_eq

private theorem pIntLt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encIntBin f) (hg : ComputableInPolyTime ea encIntBin g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_binaryInt_lt

private theorem pIntSum {α αΓ : Type} {ea : α → List αΓ} {fl : α → List ℤ}
    (hl : ComputableInPolyTime ea encPoly fl) :
    ComputableInPolyTime ea encIntBin (fun x ↦ (fl x).sum) :=
  (hl.comp hasCslibEncoding_encodeBinaryIntList.of_cslib).comp
    computableInPolyTime_binaryIntList_sum

private theorem pIntPow {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {a : α → ℤ} {k : α → ℕ}
    (ha : ComputableInPolyTime ea encIntBin a) (hk : ComputableInPolyTime ea unaryUnit k) :
    ComputableInPolyTime ea encIntBin (fun x ↦ a x ^ k x) :=
  (hk.prod_range_binaryInt (pfst.comp ha)).of_eq fun x ↦ by
    simp [Finset.prod_const, Finset.card_range]

private theorem int_mod_toNat_eq_zero_iff (z : ℤ) (p : ℕ) :
    ((z % (p : ℤ)).toNat = 0) ↔
      (if p = 0 then z ≤ 0 else z.natAbs % p = 0) := by
  by_cases hp : p = 0
  · subst hp
    simp only [Nat.cast_zero, Int.emod_zero, ↓reduceIte, Int.toNat_eq_zero]
  · simp only [hp, ↓reduceIte]
    have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hp)
    have hnn : 0 ≤ z % (p : ℤ) := Int.emod_nonneg z (ne_of_gt hp_pos)
    constructor
    · intro h
      have hz0 : z % (p : ℤ) = 0 := by omega
      have hdvd : (p : ℤ) ∣ z := Int.dvd_of_emod_eq_zero hz0
      exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd.mp hdvd)
    · intro h
      have hdvd : (p : ℤ) ∣ z := Int.natCast_dvd.mpr (Nat.dvd_of_mod_eq_zero h)
      rw [Int.emod_eq_zero_of_dvd hdvd]; rfl

private theorem pIntModToNatZero {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {z : α → ℤ} {p : α → ℕ}
    (hz : ComputableInPolyTime ea encIntBin z) (hp : ComputableInPolyTime ea unaryUnit p) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (((z x % (p x : ℤ)).toNat) = 0)) := by
  have hzle0 : ComputableInPolyTime ea encodeBool (fun x ↦ decide (z x ≤ 0)) :=
    (hz.prodMk (pconst (0 : ℤ))).comp computableInPolyTime_binaryInt_le
  have hmod : ComputableInPolyTime ea unaryUnit
      (fun x ↦ if p x = 0 then 0 else (z x).natAbs % p x) :=
    ((hz.comp computableInPolyTime_int_natAbs).prodMk hp).comp
      computableInPolyTime_binaryNat_mod_unary_pos
  have hite := ComputableInPolyTime.ite (peq hp (pconst 0)) hzle0 (peq hmod (pconst 0))
  exact hite.of_eq fun x ↦ Bool.eq_iff_iff.mpr <| by
    have h1 := int_mod_toNat_eq_zero_iff (z x) (p x)
    by_cases h : p x = 0 <;> simp only [h, decide_true, decide_false, Bool.false_eq_true,
      ↓reduceIte, decide_eq_true_eq] at h1 ⊢ <;> exact h1.symm

private theorem cpt_polyAdd {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime encIn encPoly a) (hb : ComputableInPolyTime encIn encPoly b) :
    ComputableInPolyTime encIn encPoly (fun x ↦ polyAdd (a x) (b x)) := by
  have hmax := pmax_u (ha.comp (encList_length_poly encIntBin))
    (hb.comp (encList_length_poly encIntBin))
  exact encList_build hmax
    (pIntAdd
      (((pfst.comp ha).prodMk psnd).comp (encList_getD_poly encIntBin 0))
      (((pfst.comp hb).prodMk psnd).comp (encList_getD_poly encIntBin 0)))

private theorem cpt_polySub {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime encIn encPoly a) (hb : ComputableInPolyTime encIn encPoly b) :
    ComputableInPolyTime encIn encPoly (fun x ↦ polySub (a x) (b x)) := by
  have hmax := pmax_u (ha.comp (encList_length_poly encIntBin))
    (hb.comp (encList_length_poly encIntBin))
  exact encList_build hmax
    (pIntSub
      (((pfst.comp ha).prodMk psnd).comp (encList_getD_poly encIntBin 0))
      (((pfst.comp hb).prodMk psnd).comp (encList_getD_poly encIntBin 0)))

private theorem cpt_polyScale {α : Type} {encIn : α ↪ List Bool} {c : α → ℤ} {a : α → List ℤ}
    (hc : ComputableInPolyTime encIn encIntBin c) (ha : ComputableInPolyTime encIn encPoly a) :
    ComputableInPolyTime encIn encPoly (fun x ↦ polyScale (c x) (a x)) :=
  encList_map (0 : ℤ) ha (pIntMul (pfst.comp hc) psnd)

private theorem cpt_polyMul {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime encIn encPoly a) (hb : ComputableInPolyTime encIn encPoly b) :
    ComputableInPolyTime encIn encPoly (fun x ↦ polyMul (a x) (b x)) := by
  have hlen := padd (ha.comp (encList_length_poly encIntBin))
    (hb.comp (encList_length_poly encIntBin))
  have hterm : ComputableInPolyTime (encodeProdList (encodeProdList encIn unaryUnit) unaryUnit)
      encIntBin (fun q : (α × ℕ) × ℕ ↦ (a q.1.1).getD q.2 0 * (b q.1.1).getD (q.1.2 - q.2) 0) :=
    pIntMul
      ((((pfst.comp (pfst.comp ha)).prodMk psnd).comp (encList_getD_poly encIntBin 0)))
      ((((pfst.comp (pfst.comp hb)).prodMk (psub (pfst.comp psnd) psnd)).comp
        (encList_getD_poly encIntBin 0)))
  have hcoeff : ComputableInPolyTime (encodeProdList encIn unaryUnit) encIntBin
      (fun p : α × ℕ ↦ ((List.range (p.2 + 1)).map fun i ↦
        (a p.1).getD i 0 * (b p.1).getD (p.2 - i) 0).sum) :=
    ((padd psnd (pconst 1)).build_binaryIntList hterm).comp computableInPolyTime_binaryIntList_sum
  exact encList_build hlen hcoeff

private theorem cpt_polyEq {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime encIn encPoly a) (hb : ComputableInPolyTime encIn encPoly b) :
    ComputableInPolyTime encIn encodeBool (fun x ↦ polyEq (a x) (b x)) := by
  have hmax := pmax_u (ha.comp (encList_length_poly encIntBin))
    (hb.comp (encList_length_poly encIntBin))
  exact hmax.forall_lt
    (pIntEq
      (((pfst.comp ha).prodMk psnd).comp (encList_getD_poly encIntBin 0))
      (((pfst.comp hb).prodMk psnd).comp (encList_getD_poly encIntBin 0)))

private theorem cpt_polyEqModP {α : Type} {encIn : α ↪ List Bool}
    {a b : α → List ℤ} {p : α → ℕ}
    (ha : ComputableInPolyTime encIn encPoly a) (hb : ComputableInPolyTime encIn encPoly b)
    (hp : ComputableInPolyTime encIn unaryUnit p) :
    ComputableInPolyTime encIn encodeBool (fun x ↦ polyEqModP (a x) (b x) (p x)) := by
  have hmax := pmax_u (ha.comp (encList_length_poly encIntBin))
    (hb.comp (encList_length_poly encIntBin))
  have hdiff := pIntSub
    (((pfst.comp ha).prodMk psnd).comp (encList_getD_poly encIntBin 0))
    (((pfst.comp hb).prodMk psnd).comp (encList_getD_poly encIntBin 0))
  exact hmax.forall_lt (pIntModToNatZero hdiff (pfst.comp hp))

private theorem cpt_dotProd {α : Type} {encIn : α ↪ List Bool} {a b : α → List ℤ}
    (ha : ComputableInPolyTime encIn encPoly a) (hb : ComputableInPolyTime encIn encPoly b) :
    ComputableInPolyTime encIn encIntBin (fun x ↦ dotProd (a x) (b x)) :=
  pIntSum <| encList_build (ha.comp (encList_length_poly encIntBin))
    (pIntMul
      (((pfst.comp ha).prodMk psnd).comp (encList_getD_poly encIntBin 0))
      (((pfst.comp hb).prodMk psnd).comp (encList_getD_poly encIntBin 0)))

private theorem cpt_heightBound {α : Type} {encIn : α ↪ List Bool} {cs : α → List ℤ}
    (hcs : ComputableInPolyTime encIn encPoly cs) :
    ComputableInPolyTime encIn encIntBin (fun x ↦ heightBound (cs x)) :=
  pIntAdd
    (pIntSum (encList_map (0 : ℤ) hcs
      ((psnd.comp computableInPolyTime_int_natAbs).comp computableInPolyTime_int_ofNat)))
    (pconst (1 : ℤ))

private theorem cpt_b0Entry {α : Type} {encIn : α ↪ List Bool}
    {l : α → ℕ} {pk : α → ℤ} {hk : α → List ℤ} {i j : α → ℕ}
    (hl : ComputableInPolyTime encIn unaryUnit l)
    (hpk : ComputableInPolyTime encIn encIntBin pk)
    (hhk : ComputableInPolyTime encIn encPoly hk)
    (hi : ComputableInPolyTime encIn unaryUnit i)
    (hj : ComputableInPolyTime encIn unaryUnit j) :
    ComputableInPolyTime encIn encIntBin (fun x ↦ b0Entry (l x) (pk x) (hk x) (i x) (j x)) :=
  (ComputableInPolyTime.ite (plt hi hl)
    (ComputableInPolyTime.ite (peq hi hj) hpk (pconst (0 : ℤ)))
    (ComputableInPolyTime.ite (ple (psub hi hl) hj)
      (encList_getD (0 : ℤ) hhk (psub hj (psub hi hl)))
      (pconst (0 : ℤ)))).of_eq fun x ↦ by simp only [b0Entry, decide_eq_true_eq]

private theorem cpt_checkPrime {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ}
    (hp : ComputableInPolyTime encIn unaryUnit p) :
    ComputableInPolyTime encIn encodeBool (fun x ↦ checkPrime (p x)) := by
  have hge2 := ple (pconst 2) hp
  have htest : ComputableInPolyTime (encodeProdList encIn unaryUnit) encodeBool
      (fun q : α × ℕ ↦ decide (q.2 < 2) || decide (p q.1 % q.2 ≠ 0)) :=
    ((plt psnd (pconst 2)).or (peq (pmod (pfst.comp hp) psnd) (pconst 0)).not).of_eq
      fun q ↦ by simp
  exact hge2.and (hp.forall_lt htest)

private theorem pNatBits {α : Type} {encIn : α ↪ List Bool} {p : α → ℕ}
    (hp : ComputableInPolyTime encIn unaryUnit p) :
    ComputableInPolyTime encIn (id : List Bool → List Bool) (fun x ↦ (p x).bits) :=
  computableInPolyTime_of_encode_eq (hp.comp computableInPolyTime_unaryUnit_to_binaryNat)
    fun x ↦ (encodeBinaryNat_def (p x)).symm

private theorem cpt_checkPowStep {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {hk prev : α → List ℤ} {ps : α → PowStep}
    (hp : ComputableInPolyTime encIn unaryUnit p)
    (hhk : ComputableInPolyTime encIn encPoly hk)
    (hprev : ComputableInPolyTime encIn encPoly prev)
    (hps : ComputableInPolyTime encIn encPowStep ps) :
    ComputableInPolyTime encIn encodeBool
      (fun x ↦ checkPowStep (p x) (hk x) (prev x) (ps x)) := by
  let encPP := encPair encPoly encPoly
  have hbits := pNatBits hp
  have hb := plen hbits
  have hsqs := hps.comp (pfstE (encList encPP) (encList encPP))
  have haccs := hps.comp (psndE (encList encPP) (encList encPP))
  have hc1 := peq (hsqs.comp (encList_length_poly encPP)) hb
  have hc2 := peq (haccs.comp (encList_length_poly encPP)) (padd hb (pconst 1))
  have hc3 := cpt_polyEqModP
    ((encList_getD ([], []) hsqs (pconst 0)).comp (pfstE encPoly encPoly)) hprev hp
  have hc4 := cpt_polyEqModP
    ((encList_getD ([], []) haccs (pconst 0)).comp (pfstE encPoly encPoly)) (pconst [1]) hp
  have hStep : ComputableInPolyTime (encPair encIn encUnary) encodeBool
      (fun q : α × ℕ ↦
        let sj := ((ps q.1).1.getD q.2 ([], [])).1
        let uj := ((ps q.1).1.getD q.2 ([], [])).2
        let sNext := ((ps q.1).1.getD (q.2 + 1) ([], [])).1
        let cj := ((ps q.1).2.getD q.2 ([], [])).1
        let vj := ((ps q.1).2.getD q.2 ([], [])).2
        let cNext := ((ps q.1).2.getD (q.2 + 1) ([], [])).1
        (if q.2 + 1 < (p q.1).bits.length then
            polyEqModP (polyMul sj sj) (polyAdd sNext (polyMul uj (hk q.1))) (p q.1)
          else true) &&
        polyEqModP (if (p q.1).bits.getD q.2 false then polyMul cj sj else cj)
          (polyAdd cNext (polyMul vj (hk q.1))) (p q.1)) := by
    have hq1 := pfstE encIn encUnary
    have hq2 := (psndE encIn encUnary).comp instHasCslibEncodingUnary.of_cslib
    have hpq := hq1.comp hp
    have hhkq := hq1.comp hhk
    have hbitsq := hq1.comp hbits
    have hbq := hq1.comp hb
    have hsq := encList_getD ([], []) (hq1.comp hsqs) hq2
    have hsNext := (encList_getD ([], []) (hq1.comp hsqs) (padd hq2 (pconst 1))).comp
      (pfstE encPoly encPoly)
    have hacc := encList_getD ([], []) (hq1.comp haccs) hq2
    have hcNext := (encList_getD ([], []) (hq1.comp haccs) (padd hq2 (pconst 1))).comp
      (pfstE encPoly encPoly)
    have hsj := hsq.comp (pfstE encPoly encPoly)
    have huj := hsq.comp (psndE encPoly encPoly)
    have hcj := hacc.comp (pfstE encPoly encPoly)
    have hvj := hacc.comp (psndE encPoly encPoly)
    have hpart1 := ComputableInPolyTime.ite (plt (padd hq2 (pconst 1)) hbq)
      (cpt_polyEqModP (cpt_polyMul hsj hsj) (cpt_polyAdd hsNext (cpt_polyMul huj hhkq)) hpq)
      (pconst true)
    have hrhs := ComputableInPolyTime.ite (pget_d hbitsq hq2) (cpt_polyMul hcj hsj) hcj
    have hpart2 := cpt_polyEqModP hrhs (cpt_polyAdd hcNext (cpt_polyMul hvj hhkq)) hpq
    exact (hpart1.and hpart2).of_eq fun q ↦ by
      simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
  have hBr : HasCslibEncoding (encodeProdList encIn unaryUnit) (encPair encIn encUnary) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (instHasCslibEncodingEmb encIn) instHasCslibEncodingUnary
  have hc5 := hb.forall_lt (hBr.to_cslib.comp hStep)
  exact (((hc1.and hc2).and hc3).and hc4).and hc5

private theorem cpt_checkRabin {α : Type} {encIn : α ↪ List Bool}
    {p : α → ℕ} {hk : α → List ℤ} {rabin : α → List RabinStep}
    (hp : ComputableInPolyTime encIn unaryUnit p)
    (hhk : ComputableInPolyTime encIn encPoly hk)
    (hrabin : ComputableInPolyTime encIn (encList encRabinStep) rabin) :
    ComputableInPolyTime encIn encodeBool (fun x ↦ checkRabin (p x) (hk x) (rabin x)) := by
  let encPP := encPair encPoly encPoly
  have hl := psub (hhk.comp (encList_length_poly encIntBin)) (pconst 1)
  have hl1 := psub hl (pconst 1)
  have hb := plen (pNatBits hp)
  have hc1 := peq (hrabin.comp (encList_length_poly encRabinStep)) hl1
  have hStep : ComputableInPolyTime (encPair encIn encUnary) encodeBool
      (fun q : α × ℕ ↦
        let prev :=
          if q.2 = 0 then [0, 1]
          else (((rabin q.1).getD (q.2 - 1) (([], []), ([], []))).1.2.getD
            (p q.1).bits.length ([], [])).1
        let step := (rabin q.1).getD q.2 (([], []), ([], []))
        let gm := (step.1.2.getD (p q.1).bits.length ([], [])).1
        checkPowStep (p q.1) (hk q.1) prev step.1 &&
        polyEqModP (polyAdd (polyMul step.2.1 (hk q.1))
          (polyMul step.2.2 (polySub gm [0, 1]))) [1] (p q.1)) := by
    have hq1 := pfstE encIn encUnary
    have hq2 := (psndE encIn encUnary).comp instHasCslibEncodingUnary.of_cslib
    have hpq := hq1.comp hp
    have hhkq := hq1.comp hhk
    have hbq := hq1.comp hb
    have hprevStep := encList_getD (([], []), ([], [])) (hq1.comp hrabin) (psub hq2 (pconst 1))
    have hprevAcc := encList_getD ([], [])
      ((hprevStep.comp (pfstE encPowStep encPP)).comp (psndE (encList encPP) (encList encPP))) hbq
    have hprev : ComputableInPolyTime (encPair encIn encUnary) encPoly
        (fun q : α × ℕ ↦
          if q.2 = 0 then [0, 1]
          else (((rabin q.1).getD (q.2 - 1) (([], []), ([], []))).1.2.getD
            (p q.1).bits.length ([], [])).1) :=
      (ComputableInPolyTime.ite (peq hq2 (pconst 0)) (pconst [0, 1])
        (hprevAcc.comp (pfstE encPoly encPoly))).of_eq fun q ↦ by
          simp only [Function.comp_apply, id_eq, decide_eq_true_eq]
    have hcur := encList_getD (([], []), ([], [])) (hq1.comp hrabin) hq2
    have hcurPow := hcur.comp (pfstE encPowStep encPP)
    have hcurBez := hcur.comp (psndE encPowStep encPP)
    have ham := hcurBez.comp (pfstE encPoly encPoly)
    have hbm := hcurBez.comp (psndE encPoly encPoly)
    have hgm := (encList_getD ([], [])
      (hcurPow.comp (psndE (encList encPP) (encList encPP))) hbq).comp (pfstE encPoly encPoly)
    have hpow := cpt_checkPowStep hpq hhkq hprev hcurPow
    have hbez := cpt_polyEqModP
      (cpt_polyAdd (cpt_polyMul ham hhkq) (cpt_polyMul hbm (cpt_polySub hgm (pconst [0, 1]))))
      (pconst [1]) hpq
    exact hpow.and hbez
  have hBr : HasCslibEncoding (encodeProdList encIn unaryUnit) (encPair encIn encUnary) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (instHasCslibEncodingEmb encIn) instHasCslibEncodingUnary
  exact hc1.and (hl1.forall_lt (hBr.to_cslib.comp hStep))

private theorem cpt_checkLattice {α : Type} {encIn : α ↪ List Bool}
    {d l : α → ℕ} {pk Msq : α → ℤ} {hk : α → List ℤ} {lat : α → LatticePart}
    (hd : ComputableInPolyTime encIn unaryUnit d)
    (hl : ComputableInPolyTime encIn unaryUnit l)
    (hpk : ComputableInPolyTime encIn encIntBin pk)
    (hMsq : ComputableInPolyTime encIn encIntBin Msq)
    (hhk : ComputableInPolyTime encIn encPoly hk)
    (hlat : ComputableInPolyTime encIn encLatticePart lat) :
    ComputableInPolyTime encIn encodeBool
      (fun x ↦ checkLattice (d x) (l x) (pk x) (Msq x) (hk x) (lat x)) := by
  let encM := encList encPoly
  have hB := hlat.comp (pfstE encM (encPair encM encM))
  have hVQ := hlat.comp (psndE encM (encPair encM encM))
  have hV := hVQ.comp (pfstE encM encM)
  have hQ := hVQ.comp (psndE encM encM)
  have hcB := peq (hB.comp (encList_length_poly encPoly)) hd
  have hcV := peq (hV.comp (encList_length_poly encPoly)) hd
  have hcQ := peq (hQ.comp (encList_length_poly encPoly)) hd
  have hrowLen : ∀ {M : α → List (List ℤ)},
      ComputableInPolyTime encIn encM M →
      ComputableInPolyTime encIn encodeBool (fun x ↦ (M x).all fun row ↦ decide (row.length = d x))
        := fun hM ↦
    encList_all ([] : List ℤ) hM (peq (psnd.comp (encList_length_poly encIntBin)) (pfst.comp hd))
  have hcBr := hrowLen hB
  have hcVr := hrowLen hV
  have hcQr := hrowLen hQ
  have hBr1 : HasCslibEncoding (encodeProdList encIn unaryUnit) (encPair encIn encUnary) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (instHasCslibEncodingEmb encIn) instHasCslibEncodingUnary
  have hBr2 : HasCslibEncoding (encodeProdList (encodeProdList encIn unaryUnit) unaryUnit)
      (encPair (encPair encIn encUnary) encUnary) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _ hBr1 instHasCslibEncodingUnary
  have hmulCell : ComputableInPolyTime (encPair (encPair encIn encUnary) encUnary) encodeBool
      (fun q : (α × ℕ) × ℕ ↦
        decide (dotProd ((lat q.1.1).2.1.getD q.1.2 [])
          ((lat q.1.1).1.map fun row ↦ row.getD q.2 0) =
          b0Entry (l q.1.1) (pk q.1.1) (hk q.1.1) q.1.2 q.2)) := by
    have hx := (pfstE (encPair encIn encUnary) encUnary).comp (pfstE encIn encUnary)
    have hi := ((pfstE (encPair encIn encUnary) encUnary).comp (psndE encIn encUnary)).comp
      instHasCslibEncodingUnary.of_cslib
    have hj := (psndE (encPair encIn encUnary) encUnary).comp instHasCslibEncodingUnary.of_cslib
    have hVi := encList_getD [] (hx.comp hV) hi
    have hBcol : ComputableInPolyTime (encPair (encPair encIn encUnary) encUnary) encPoly
        (fun q : (α × ℕ) × ℕ ↦ (lat q.1.1).1.map fun row ↦ row.getD q.2 0) :=
      encList_map ([] : List ℤ) (hx.comp hB)
        ((psnd.prodMk (pfst.comp hj)).comp (encList_getD_poly encIntBin 0))
    exact pIntEq (cpt_dotProd hVi hBcol)
      (cpt_b0Entry (hx.comp hl) (hx.comp hpk) (hx.comp hhk) hi hj)
  have hcMul := hd.forall_lt ((pfst.comp hd).forall_lt (hBr2.to_cslib.comp hmulCell))
  have horthCell : ComputableInPolyTime (encPair (encPair encIn encUnary) encUnary) encodeBool
      (fun q : (α × ℕ) × ℕ ↦
        decide (dotProd ((lat q.1.1).1.getD q.2 []) ((lat q.1.1).2.2.getD q.1.2 []) = 0)) := by
    have hx := (pfstE (encPair encIn encUnary) encUnary).comp (pfstE encIn encUnary)
    have hi := ((pfstE (encPair encIn encUnary) encUnary).comp (psndE encIn encUnary)).comp
      instHasCslibEncodingUnary.of_cslib
    have hj := (psndE (encPair encIn encUnary) encUnary).comp instHasCslibEncodingUnary.of_cslib
    exact pIntEq (cpt_dotProd (encList_getD [] (hx.comp hB) hj) (encList_getD [] (hx.comp hQ) hi))
      (pconst (0 : ℤ))
  have hcOrth := hd.forall_lt (psnd.forall_lt (hBr2.to_cslib.comp horthCell))
  have hnormCell : ComputableInPolyTime (encPair encIn encUnary) encodeBool
      (fun q : α × ℕ ↦
        let dq := dotProd ((lat q.1).2.2.getD q.2 []) ((lat q.1).2.2.getD q.2 [])
        let dbq := dotProd ((lat q.1).1.getD q.2 []) ((lat q.1).2.2.getD q.2 [])
        decide (Msq q.1 * dq < dbq * dbq)) := by
    have hx := pfstE encIn encUnary
    have hi := (psndE encIn encUnary).comp instHasCslibEncodingUnary.of_cslib
    have hQi := encList_getD [] (hx.comp hQ) hi
    have hBi := encList_getD [] (hx.comp hB) hi
    have hdq := cpt_dotProd hQi hQi
    have hdbq := cpt_dotProd hBi hQi
    exact pIntLt (pIntMul (hx.comp hMsq) hdq) (pIntMul hdbq hdbq)
  have hcNorm := hd.forall_lt (hBr1.to_cslib.comp hnormCell)
  exact (((((((hcB.and hcV).and hcQ).and hcBr).and hcVr).and hcQr).and hcMul).and hcOrth).and hcNorm

/-- `checkIrredCert` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_checkIrredCert :
    MultiTapePolyTime checkIrredCert (encPair encPoly encIrredCert) encBool := by
  let eIn := encPair encPoly encIrredCert
  have hcs := pfstE encPoly encIrredCert
  have hcert := psndE encPoly encIrredCert
  have hu := hcert.comp (pfstE encPoly _)
  have hrest1 := hcert.comp (psndE encPoly _)
  have hhen := hrest1.comp (pfstE encHenselPart _)
  have hrest2 := hrest1.comp (psndE encHenselPart _)
  have hrabin := hrest2.comp (pfstE (encList encRabinStep) encLatticePart)
  have hlat := hrest2.comp (psndE (encList encRabinStep) encLatticePart)
  have hpkPair := hhen.comp (pfstE (encPair encUnary encUnary) _)
  have hp := (hpkPair.comp (pfstE encUnary encUnary)).comp instHasCslibEncodingUnary.of_cslib
  have hkExp := (hpkPair.comp (psndE encUnary encUnary)).comp instHasCslibEncodingUnary.of_cslib
  have hpolys := hhen.comp (psndE (encPair encUnary encUnary) _)
  have hhk := hpolys.comp (pfstE encPoly _)
  have hpolys1 := hpolys.comp (psndE encPoly _)
  have hqk := hpolys1.comp (pfstE encPoly _)
  have hpolys2 := hpolys1.comp (psndE encPoly _)
  have hrk := hpolys2.comp (pfstE encPoly _)
  have hpolys3 := hpolys2.comp (psndE encPoly _)
  have hs := hpolys3.comp (pfstE encPoly _)
  have hpolys4 := hpolys3.comp (psndE encPoly _)
  have ht := hpolys4.comp (pfstE encPoly encPoly)
  have hw := hpolys4.comp (psndE encPoly encPoly)
  have hcsLen := hcs.comp (encList_length_poly encIntBin)
  have hhkLen := hhk.comp (encList_length_poly encIntBin)
  have hd := psub hcsLen (pconst 1)
  have hl := psub hhkLen (pconst 1)
  have hpInt := (hp.comp computableInPolyTime_unaryUnit_to_binaryNat).comp
    computableInPolyTime_int_ofNat
  have hpk := pIntPow hpInt hkExp
  have hH := cpt_heightBound hcs
  have hMsq := pIntPow (pIntAdd hH (pconst (1 : ℤ))) (pmul (pconst 2) hd)
  have hlast := encList_getD (0 : ℤ) hcs hd
  have hc1 := ple (pconst 2) hcsLen
  have hc2 : ComputableInPolyTime eIn encodeBool (fun x : List ℤ × IrredCert ↦
      decide (x.1.getD (x.1.length - 1) 0 ≠ 0)) :=
    (pIntEq hlast (pconst (0 : ℤ))).not.of_eq fun _ ↦ by simp
  have hc3 := peq (hu.comp (encList_length_poly encIntBin)) hcsLen
  have hc4 := pIntEq (cpt_dotProd hu hcs) (pconst (1 : ℤ))
  have hc5 := cpt_checkPrime hp
  have hc6 : ComputableInPolyTime eIn encodeBool (fun x : List ℤ × IrredCert ↦
      decide (((x.1.getD (x.1.length - 1) 0) % (x.2.2.1.1.1 : ℤ)).toNat ≠ 0)) :=
    (pIntModToNatZero hlast hp).not.of_eq fun _ ↦ Bool.eq_iff_iff.mpr <| by
      simp only [Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not, ne_eq,
        Function.comp_apply, id_eq]
  have hc7 := ple (pconst 1) hkExp
  have hc8 := ple (pconst 2) hhkLen
  have hc9 := ple hhkLen hcsLen
  have hc10 := pIntEq (encList_getD (0 : ℤ) hhk hl) (pconst (1 : ℤ))
  have hc11 := cpt_polyEq hcs (cpt_polyAdd (cpt_polyMul hhk hqk) (cpt_polyScale hpk hrk))
  have hc12 := cpt_polyEq (pconst [1])
    (cpt_polySub (cpt_polyAdd (cpt_polyMul hs hhk) (cpt_polyMul ht hqk))
      (cpt_polyScale hpInt hw))
  have hc13 := cpt_checkRabin hp hhk hrabin
  have hc14 : ComputableInPolyTime eIn encodeBool (fun x : List ℤ × IrredCert ↦
      if x.2.2.1.2.1.length < x.1.length then
        checkLattice (x.1.length - 1) (x.2.2.1.2.1.length - 1)
          ((x.2.2.1.1.1 : ℤ) ^ x.2.2.1.1.2)
          ((heightBound x.1 + 1) ^ (2 * (x.1.length - 1)))
          x.2.2.1.2.1 x.2.2.2.2
      else true) :=
    (ComputableInPolyTime.ite (plt hhkLen hcsLen)
      (cpt_checkLattice hd hl hpk hMsq hhk hlat) (pconst true)).of_eq
      fun _ ↦ by simp only [Function.comp_apply, id_eq, decide_eq_true_eq, Int.ofNat_eq_natCast]
  exact ((((((((((((hc1.and hc2).and hc3).and hc4).and hc5).and hc6).and hc7).and hc8).and
    hc9).and hc10).and hc11).and hc12).and hc13).and hc14

end PolyTime

/-! ### Self-Contained Polynomial-Time Total Witness Decoder and `InNP` Bridge -/

section WitnessBridge

private structure TotalDecoder {α : Type} (enc : α ↪ List Bool) where
  decode : List Bool → α
  decode_enc : ∀ a, decode (enc a) = a
  decode_poly : ComputableInPolyTime (id : List Bool → List Bool) enc decode

private def decUnary : TotalDecoder encUnary where
  decode w := w.length
  decode_enc n := by simp [encUnary_apply]
  decode_poly := (plen (computableInPolyTime_id _)).comp instHasCslibEncodingUnary.to_cslib

private def effLen (L : List Bool) : ℕ :=
  ((List.range L.length).filter fun i ↦
    (List.range (L.length - i)).any fun j ↦ L.getD (i + j) false).length

private theorem effLen_eq_length_encodeBinaryNat (L : List Bool) :
    effLen L = (encodeBinaryNat (evalBits L)).length := by
  set n := evalBits L
  have hbit : ∀ i, L.getD i false = n.testBit i := getD_eq_testBit_evalBits L
  rcases eq_or_ne n 0 with hn0 | hn
  · unfold effLen
    rw [hn0, encodeBinaryNat_zero, List.length_nil, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro i _
    simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true]
    intro j _; rw [hbit, hn0]; simp
  · set m := (encodeBinaryNat n).length
    have hm_pos : 0 < m := by
      by_contra h0
      exact hn ((length_encodeBinaryNat_eq_zero_iff n).mp (by omega))
    have hmsb : n.testBit (m - 1) = true := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
      have hlog := length_encodeBinaryNat_of_pos (Nat.pos_of_ne_zero hn)
      have hlo : 2 ^ (m - 1) ≤ n := by
        rw [show m - 1 = Nat.log 2 n by omega]; exact Nat.pow_log_le_self 2 hn
      have hhi : n < 2 ^ m := lt_two_pow_length_encodeBinaryNat n
      have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
      have hge : 1 ≤ n / 2 ^ (m - 1) := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
      have hlt : n / 2 ^ (m - 1) < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
      have hdiv1 : n / 2 ^ (m - 1) = 1 := by omega
      simp [hdiv1]
    have hm_le : m ≤ L.length := by
      by_contra hlt
      have hf : L.getD (m - 1) false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
      rw [hbit, hmsb] at hf; cases hf
    have hcongr : (List.range L.length).filter
        (fun i ↦ (List.range (L.length - i)).any fun j ↦ L.getD (i + j) false) =
        (List.range L.length).filter (fun i ↦ decide (i < m)) := by
      refine List.filter_congr fun i hi ↦ ?_
      have hi' := List.mem_range.mp hi
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨j, _, ht⟩
        rw [hbit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two] at ht
        by_contra hge
        have hlt : n < 2 ^ (i + j) := lt_of_lt_of_le (lt_two_pow_length_encodeBinaryNat n)
          (Nat.pow_le_pow_right (by decide) (by omega))
        rw [Nat.div_eq_of_lt hlt] at ht; simp at ht
      · intro hlt
        exact ⟨m - 1 - i, by omega, by
          rw [show i + (m - 1 - i) = m - 1 by omega, hbit]; exact hmsb⟩
    unfold effLen
    rw [hcongr, length_filter_range_lt L.length m hm_le]

private theorem map_effLen_eq_encodeBinaryNat (L : List Bool) :
    (List.range (effLen L)).map (fun i ↦ L.getD i false) = encodeBinaryNat (evalBits L) := by
  have hlen := effLen_eq_length_encodeBinaryNat L
  refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
  have hi : i < (encodeBinaryNat (evalBits L)).length := by simpa [hlen] using hi₁
  simp only [List.getElem_map, List.getElem_range]
  rw [getD_eq_testBit_evalBits L i, ← getD_encodeBinaryNat (evalBits L) i,
    List.getD_eq_getElem _ _ hi]

private def decIntBin : TotalDecoder encIntBin where
  decode := evalIntBits
  decode_enc := evalIntBits_encodeBinaryInt
  decode_poly := by
    have htrim : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        (fun L : List Bool ↦ (List.range (effLen L)).map fun i ↦ L.getD i false) := by
      have hid := computableInPolyTime_id (id : List Bool → List Bool)
      have heff : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit effLen :=
        (plen hid).count_lt
          ((psub (plen pfst) psnd).exists_lt
            (pget_d (pfst.comp pfst) (padd (pfst.comp psnd) psnd)))
      exact heff.build_bool_list (pget_d pfst psnd)
    have hmag := computableInPolyTime_list_tail.comp htrim
    have hsign := computableInPolyTime_list_headD.and ((peq (plen hmag) (pconst 0)).not)
    exact computableInPolyTime_of_encode_eq (polyTime_list_cons hsign hmag) fun w ↦ by
      change encodeBinaryInt (evalIntBits w) =
        (w.headD false && !decide (((List.range (effLen w.tail)).map
          fun i ↦ w.tail.getD i false).length = 0)) ::
          ((List.range (effLen w.tail)).map fun i ↦ w.tail.getD i false)
      rw [map_effLen_eq_encodeBinaryNat, encodeBinaryInt_def, natAbs_evalIntBits]
      congr 1
      rw [evalIntBits_def]
      by_cases h0 : evalBits w.tail = 0
      · simp [h0]
      · have hpos : 0 < (encodeBinaryNat (evalBits w.tail)).length := by
          by_contra hc
          exact h0 ((length_encodeBinaryNat_eq_zero_iff _).mp (by omega))
        cases w.headD false <;>
          simp [show (encodeBinaryNat (evalBits w.tail)).length ≠ 0 by omega]
        omega

private def splitK0 (w : List Bool) : ℕ :=
  ((List.range ((w.length + 1) / 2)).filter fun k ↦
    (List.range (k + 1)).all fun j ↦ w.getD (2 * j) false).length

private theorem splitK0_frameBits (u v : List Bool) :
    splitK0 (frameBits u ++ v) = u.length ∧
    (List.range u.length).map (fun j ↦ (frameBits u ++ v).getD (2 * j + 1) false) = u ∧
    (frameBits u ++ v).drop (2 * u.length + 1) = v := by
  induction u with
  | nil =>
    have hk0 : splitK0 (false :: v) = 0 := by
      unfold splitK0
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro k _
      simp only [List.all_eq_true, not_forall, Bool.not_eq_true]
      exact ⟨0, List.mem_range.mpr (Nat.zero_lt_succ k), by simp⟩
    simpa [frameBits] using hk0
  | cons b u ih =>
    rcases ih with ⟨hk, hmap, hdrop⟩
    have hlen : ((frameBits (b :: u) ++ v).length + 1) / 2 =
        ((frameBits u ++ v).length + 1) / 2 + 1 := by simp [frameBits_cons]; omega
    have hk' : splitK0 (frameBits (b :: u) ++ v) = splitK0 (frameBits u ++ v) + 1 := by
      unfold splitK0
      rw [hlen, List.range_succ_eq_map, List.filter_cons]
      have h0 : (List.range 1).all (fun j ↦ (frameBits (b :: u) ++ v).getD (2 * j) false) = true :=
        by simp [frameBits_cons]
      simp only [h0, ↓reduceIte, List.length_cons, List.filter_map, List.length_map]
      congr 1
      refine congrArg List.length (List.filter_congr fun k _ ↦ ?_)
      have h0' : (frameBits (b :: u) ++ v).getD 0 false = true := rfl
      simp only [Function.comp_def, Nat.succ_eq_add_one]
      conv_lhs =>
        rw [List.range_succ_eq_map, List.all_cons, List.all_map, mul_zero, h0', Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_def]
      refine forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
      simp only [Nat.succ_eq_add_one, frameBits_cons, List.cons_append]
      rw [show 2 * (j + 1) = (2 * j) + 2 by omega, List.getD_cons_succ, List.getD_cons_succ]
    refine ⟨by rw [hk', hk]; rfl, ?_, ?_⟩
    · rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons rfl ?_
      have heq : (List.map ((fun j ↦ (frameBits (b :: u) ++ v).getD (2 * j + 1) false) ∘
          Nat.succ) (List.range u.length)) =
          List.map (fun j ↦ (frameBits u ++ v).getD (2 * j + 1) false) (List.range u.length) := by
        refine List.map_congr_left fun j _ ↦ ?_
        simp only [Function.comp_def, Nat.succ_eq_add_one, frameBits_cons, List.cons_append]
        rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by omega,
          List.getD_cons_succ, List.getD_cons_succ]
      rw [heq, hmap]
    · simp only [List.length_cons, show 2 * (u.length + 1) + 1 = (2 * u.length + 1) + 2 by omega,
        frameBits_cons, List.cons_append, List.drop_succ_cons, hdrop]

private def decPair {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    (dA : TotalDecoder encA) (dB : TotalDecoder encB) :
    TotalDecoder (encPair encA encB) where
  decode w :=
    (dA.decode ((List.range (splitK0 w)).map fun j ↦ w.getD (2 * j + 1) false),
      dB.decode (w.drop (2 * splitK0 w + 1)))
  decode_enc p := by
    rcases splitK0_frameBits (encA p.1) (encB p.2) with ⟨hk, hmap, hdrop⟩
    rw [encPair_apply, hk, hmap, hdrop, dA.decode_enc, dB.decode_enc]
  decode_poly := by
    have hid := computableInPolyTime_id (id : List Bool → List Bool)
    have hk0 : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit splitK0 :=
      (pdiv (padd (plen hid) (pconst 1)) (pconst 2)).count_lt
        ((padd psnd (pconst 1)).forall_lt (pget_d (pfst.comp pfst) (pmul (pconst 2) psnd)))
    have hu := hk0.build_bool_list (pget_d pfst (padd (pmul (pconst 2) psnd) (pconst 1)))
    have hv := polyTime_list_drop hid (padd (pmul (pconst 2) hk0) (pconst 1))
    exact pmkE (encIn := encBits) (hu.comp dA.decode_poly) (hv.comp dB.decode_poly)

private def padStep (p : (List Bool × ℕ) × List Bool) : List Bool :=
  let b := p.1.1.getD p.1.2 false
  if p.2.headD false then false :: b :: true :: p.2.tail
  else if b then true :: p.2.tail
  else false :: false :: false :: p.2.tail

private theorem iterUnary_padStep_prefix (u v init : List Bool) {k : ℕ} (hk : k ≤ u.length) :
    iterUnary padStep (fun _ ↦ init) (u ++ v) k = iterUnary padStep (fun _ ↦ init) u k := by
  induction k with
  | zero => simp [iterUnary_zero]
  | succ k ih =>
    rw [iterUnary_succ, iterUnary_succ, ih (by omega)]
    simp only [padStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (show k < u.length by omega)]

private theorem iterUnary_padStep_append (u v init : List Bool) (k : ℕ) :
    iterUnary padStep (fun _ ↦ init) (u ++ v) (u.length + k) =
      iterUnary padStep (fun _ ↦ iterUnary padStep (fun _ ↦ init) u u.length) v k := by
  induction k with
  | zero => simpa using iterUnary_padStep_prefix u v init le_rfl
  | succ k ih =>
    rw [← Nat.add_assoc, iterUnary_succ, ih, iterUnary_succ]
    simp only [padStep, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right u.length k), Nat.add_sub_cancel_left]

private theorem iterUnary_padStep_frame (u acc : List Bool) :
    iterUnary padStep (fun _ ↦ false :: acc) (frameBits u) (frameBits u).length =
      false :: ((u.flatMap (fun b ↦ [true, b]) ++ [false, false]).reverse ++ acc) := by
  induction u generalizing acc with
  | nil => simp [frameBits, iterUnary_succ, iterUnary_zero, padStep]
  | cons b u ih =>
    have hEq : frameBits (b :: u) = [true, b] ++ frameBits u := rfl
    rw [hEq, List.length_append, iterUnary_padStep_append [true, b] (frameBits u)]
    have h2 : iterUnary padStep (fun _ ↦ false :: acc) [true, b] ([true, b] : List Bool).length =
        false :: (b :: true :: acc) := by
      simp [iterUnary_succ, iterUnary_zero, padStep]
    rw [h2, ih (b :: true :: acc)]
    simp [List.append_assoc]

private theorem iterUnary_padStep_encList {α : Type} (enc : α ↪ List Bool) (xs : List α)
    (acc : List Bool) :
    iterUnary padStep (fun _ ↦ false :: acc) (encList enc xs) (encList enc xs).length =
      false :: ((encodeFramedBoolLists (xs.map enc)).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp [encList_nil, iterUnary_zero]
  | cons x xs ih =>
    rw [encList_cons, List.length_append, iterUnary_padStep_append (frameBits (enc x)),
      iterUnary_padStep_frame (enc x) acc, ih]
    simp [encodeFramedBoolLists_cons, List.append_assoc]

private def unpadFramed (w : List Bool) : List Bool :=
  (iterUnary padStep (fun _ ↦ [false]) w w.length).tail.reverse

private def rawFramedGetD (L : List Bool) (i : ℕ) : List Bool :=
  (List.range (L.length / 2)).flatMap fun q ↦
    if L.getD (2 * q) false && decide (framedDelimCount L q = i) then [L.getD (2 * q + 1) false]
    else []

private def decList {α : Type} {enc : α ↪ List Bool} (dA : TotalDecoder enc) :
    TotalDecoder (encList enc) where
  decode w :=
    let F := unpadFramed w
    (List.range (framedDelimCount F (F.length / 2))).map fun i ↦ dA.decode (rawFramedGetD F i)
  decode_enc xs := by
    have hF : unpadFramed (encList enc xs) = encodeFramedBoolLists (xs.map enc) := by
      simp [unpadFramed, iterUnary_padStep_encList]
    dsimp only
    rw [hF, framedDelimCount_encodeFramedBoolLists_half_len, List.length_map]
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    have hi : i < xs.length := by simpa using hi₂
    simp only [List.getElem_map, List.getElem_range]
    have hget : rawFramedGetD (encodeFramedBoolLists (xs.map enc)) i = (xs.map enc).getD i [] :=
      framedGetD_encodeFramedBoolLists (xs.map enc) i
    rw [hget, List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, dA.decode_enc]
  decode_poly := by
    have hfst := computableInPolyTime_fst (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    have hsnd := computableInPolyTime_snd (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List Bool → List Bool)
    have hb := pget_d (hfst.comp pfst) (hfst.comp psnd)
    have htail := hsnd.comp computableInPolyTime_list_tail
    have hstep : ComputableInPolyTime
        (encodeProdList (encodeProdList (id : List Bool → List Bool) unaryUnit)
          (id : List Bool → List Bool))
        (id : List Bool → List Bool) padStep :=
      ComputableInPolyTime.ite (hsnd.comp computableInPolyTime_list_headD)
        (polyTime_list_cons (pconst false)
          (polyTime_list_cons hb (polyTime_list_cons (pconst true) htail)))
        (ComputableInPolyTime.ite hb
          (polyTime_list_cons (pconst true) htail)
          (polyTime_list_cons (pconst false)
            (polyTime_list_cons (pconst false) (polyTime_list_cons (pconst false) htail))))
    have hlen : ∀ (w : List Bool) (k : ℕ),
        (iterUnary padStep (fun _ ↦ [false]) w k).length ≤ 2 * k + 1 := by
      intro w k; induction k with
      | zero => simp [iterUnary_zero]
      | succ k ih => rw [iterUnary_succ]; simp only [padStep]; split_ifs <;> simp <;> omega
    have hiter := (plen (computableInPolyTime_id _)).iterate_unary (pconst [false]) hstep
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) fun w j hj ↦ by
        have h1 := hlen w j
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X, id_eq] at hj ⊢
        omega
    have hF : ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
        unpadFramed :=
      (hiter.comp computableInPolyTime_list_tail).comp computableInPolyTime_list_reverse
    have hrawLen : ComputableInPolyTime (id : List Bool → List Bool) unaryUnit
        (fun L : List Bool ↦ framedDelimCount L (L.length / 2)) :=
      ((pdiv (plen (computableInPolyTime_id _)) (pconst 2)).count_lt
        (pget_d pfst (pmul (pconst 2) psnd)).not).of_eq fun L ↦ by
          dsimp only [Function.comp_apply, id_eq]; rw [← framedDelimCount_def]
    have hrawGet : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
        (id : List Bool → List Bool) (fun p : List Bool × ℕ ↦ rawFramedGetD p.1 p.2) := by
      let enc := encodeProdList (id : List Bool → List Bool) unaryUnit
      let enc1 := encodeProdList enc unaryUnit
      have hL1 : ComputableInPolyTime enc1 (id : List Bool → List Bool) (fun q ↦ q.1.1) :=
        pfst.comp pfst
      have hidx1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
      have hq1 : ComputableInPolyTime enc1 unaryUnit (fun q ↦ q.2) := psnd
      have hdelim : ComputableInPolyTime enc1 unaryUnit
          (fun q : (List Bool × ℕ) × ℕ ↦ framedDelimCount q.1.1 q.2) :=
        (hq1.count_lt (pget_d (pfst.comp hL1) (pmul (pconst 2) psnd)).not).of_eq fun q ↦ by
          dsimp only [Function.comp_apply]; rw [← framedDelimCount_def]
      have hcond := (pget_d hL1 (pmul (pconst 2) hq1)).and (peq hdelim hidx1)
      have hchunk := ComputableInPolyTime.ite hcond
        (polyTime_list_cons (pget_d hL1 (padd (pmul (pconst 2) hq1) (pconst 1))) (pconst []))
        (pconst [])
      exact (pdiv (plen pfst) (pconst 2)).build_flatMap_bool hchunk
    exact encList_build (encIn := encBits) (hF.comp hrawLen)
      ((((pfst.comp hF).prodMk psnd).comp hrawGet).comp dA.decode_poly)

private def decIrredCert : TotalDecoder encIrredCert :=
  let dPoly : TotalDecoder encPoly := decList decIntBin
  let dPolyPair : TotalDecoder (encPair encPoly encPoly) := decPair dPoly dPoly
  let dPow : TotalDecoder encPowStep := decPair (decList dPolyPair) (decList dPolyPair)
  let dRabin : TotalDecoder encRabinStep := decPair dPow dPolyPair
  let dHensel : TotalDecoder encHenselPart :=
    decPair (decPair decUnary decUnary)
      (decPair dPoly (decPair dPoly (decPair dPoly
        (decPair dPoly (decPair dPoly dPoly)))))
  let dMat : TotalDecoder (encList encPoly) := decList dPoly
  let dLat : TotalDecoder encLatticePart := decPair dMat (decPair dMat dMat)
  decPair dPoly (decPair dHensel (decPair (decList dRabin) dLat))

/-- If `checkIrredCert` is sound and complete with polynomially bounded witnesses, then `L` belongs
to `_root_.Computability.InNP _root_.Computability.encodeBinaryIntList`. -/
theorem inNP_of_checkIrredCert {L : Set (List ℤ)} {q : Polynomial ℕ}
    (hsound : ∀ cs cert, checkIrredCert (cs, cert) = true → cs ∈ L)
    (hcomplete : ∀ cs ∈ L, ∃ cert : IrredCert,
      checkIrredCert (cs, cert) = true ∧
      (encIrredCert cert).length ≤ q.eval (_root_.Computability.encodeBinaryIntList cs).length) :
    _root_.Computability.InNP _root_.Computability.encodeBinaryIntList L := by
  let V : List ℤ × List Bool → Bool := fun p ↦ checkIrredCert (p.1, decIrredCert.decode p.2)
  have hPair : HasCslibEncoding (encodeProdList encPoly encIrredCert)
      (encPair encPoly encIrredCert) :=
    @instHasCslibEncodingProd _ _ _ _ _ _ _ _ _ _
      (instHasCslibEncodingEmb encPoly) (instHasCslibEncodingEmb encIrredCert)
  have hV : ComputableInPolyTime (encodeProdList encodeBinaryIntList id) encodeBool V :=
    (((pfst.comp hasCslibEncoding_encodeBinaryIntList.to_cslib).prodMk
      (psnd.comp decIrredCert.decode_poly)).comp hPair.to_cslib).comp
      computableInPolyTime_checkIrredCert
  rw [_root_.Computability.inNP_def]
  refine ⟨q, V, hV, fun cs ↦ ⟨?_, ?_⟩⟩
  · intro hcs
    rcases hcomplete cs hcs with ⟨cert, hcheck, hlen⟩
    exact ⟨encIrredCert cert, hlen, by simpa [V, decIrredCert.decode_enc] using hcheck⟩
  · rintro ⟨w, _, hw⟩
    exact hsound cs (decIrredCert.decode w) hw

end WitnessBridge

/-! ### Encoding Length Bounds for Completeness -/

private theorem length_frameBits (w : List Bool) :
    (frameBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => simp [frameBits]
  | cons _ _ ih => simp [frameBits_cons, ih]; omega

/-- Upper bound on the encoded length of a list whose elements have encoded length at most `M`. -/
theorem length_encList_le {α : Type} (enc : α ↪ List Bool) (l : List α) (M : ℕ)
    (h : ∀ a ∈ l, (enc a).length ≤ M) :
    (encList enc l).length ≤ l.length * (2 * M + 1) := by
  induction l with
  | nil => simp [encList_nil]
  | cons a t ih =>
    rw [encList_cons, List.length_append, length_frameBits]
    have ha := h a List.mem_cons_self
    have ht := ih fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Upper bound on the encoded length of a framed pair. -/
theorem length_encPair_eq {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (a : α) (b : β) :
    (encPair encA encB (a, b)).length = 2 * (encA a).length + 1 + (encB b).length := by
  simp [encPair_apply, length_frameBits]

/-- Input length lower bound: `cs.length` and the sum of coefficient bit-sizes are bounded by
`(_root_.Computability.encodeBinaryIntList cs).length`. -/
theorem length_and_bits_le_encodeBinaryIntList (cs : List ℤ) :
    cs.length + (cs.map fun z ↦ z.natAbs.size + 1).sum ≤
      (_root_.Computability.encodeBinaryIntList cs).length := by
  rw [_root_.Computability.encodeBinaryIntList_def,
    _root_.Computability.length_encodeFramedBoolLists]
  induction cs with
  | nil => simp
  | cons z t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    have hz : (_root_.Computability.encodeBinaryInt z).length = z.natAbs.size + 1 :=
      length_encIntBin z
    omega

/-! ### Public API Lemmas for Verifier and Encoding Definitions -/

@[simp] theorem polyAdd_length (a b : List ℤ) :
    (polyAdd a b).length = max a.length b.length := by
  simp [polyAdd]

@[simp] theorem polySub_length (a b : List ℤ) :
    (polySub a b).length = max a.length b.length := by
  simp [polySub]

@[simp] theorem polyScale_length (c : ℤ) (a : List ℤ) :
    (polyScale c a).length = a.length := by
  simp [polyScale]

@[simp] theorem polyMul_length (a b : List ℤ) :
    (polyMul a b).length = a.length + b.length := by
  simp [polyMul]

@[simp] theorem b0Entry_of_lt {l : ℕ} {pk : ℤ} {hk : List ℤ} {i j : ℕ} (hi : i < l) :
    b0Entry l pk hk i j = if i = j then pk else 0 := by
  simp [b0Entry, hi]

@[simp] theorem b0Entry_of_ge {l : ℕ} {pk : ℤ} {hk : List ℤ} {i j : ℕ} (hi : l ≤ i) :
    b0Entry l pk hk i j = if i - l ≤ j then hk.getD (j - (i - l)) 0 else 0 := by
  simp [b0Entry, Nat.not_lt.mpr hi]

theorem encPowStep_def :
    encPowStep =
      encPair (encList (encPair encPoly encPoly)) (encList (encPair encPoly encPoly)) := rfl

theorem encRabinStep_def :
    encRabinStep = encPair encPowStep (encPair encPoly encPoly) := rfl

theorem encHenselPart_def :
    encHenselPart =
      encPair (encPair encUnary encUnary)
        (encPair encPoly (encPair encPoly (encPair encPoly
          (encPair encPoly (encPair encPoly encPoly))))) := rfl

theorem encLatticePart_def :
    encLatticePart =
      encPair (encList encPoly) (encPair (encList encPoly) (encList encPoly)) := rfl

theorem encIrredCert_def :
    encIrredCert =
      encPair encPoly (encPair encHenselPart (encPair (encList encRabinStep) encLatticePart)) := rfl

theorem polyAdd_def (a b : List ℤ) :
    polyAdd a b =
      (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 + b.getD i 0 := rfl

theorem polySub_def (a b : List ℤ) :
    polySub a b =
      (List.range (max a.length b.length)).map fun i ↦ a.getD i 0 - b.getD i 0 := rfl

theorem polyScale_def (c : ℤ) (a : List ℤ) :
    polyScale c a = a.map fun x ↦ c * x := rfl

theorem polyMul_def (a b : List ℤ) :
    polyMul a b =
      (List.range (a.length + b.length)).map fun k ↦
        ((List.range (k + 1)).map fun i ↦ a.getD i 0 * b.getD (k - i) 0).sum := rfl

theorem polyEq_def (a b : List ℤ) :
    polyEq a b =
      (List.range (max a.length b.length)).all fun i ↦ decide (a.getD i 0 = b.getD i 0) := rfl

theorem polyEqModP_def (a b : List ℤ) (p : ℕ) :
    polyEqModP a b p =
      (List.range (max a.length b.length)).all fun i ↦
        decide (((a.getD i 0 - b.getD i 0) % (p : ℤ)).toNat = 0) := rfl

theorem dotProd_def (a b : List ℤ) :
    dotProd a b = ((List.range a.length).map fun i ↦ a.getD i 0 * b.getD i 0).sum := rfl

theorem heightBound_def (cs : List ℤ) :
    heightBound cs = (cs.map fun z ↦ (z.natAbs : ℤ)).sum + 1 := rfl

theorem b0Entry_def (l : ℕ) (pk : ℤ) (hk : List ℤ) (i j : ℕ) :
    b0Entry l pk hk i j =
      if i < l then (if i = j then pk else 0)
      else if i - l ≤ j then hk.getD (j - (i - l)) 0 else 0 := rfl

theorem checkPrime_def (p : ℕ) :
    checkPrime p =
      (decide (2 ≤ p) && (List.range p).all fun q ↦ decide (q < 2) || decide (p % q ≠ 0)) := rfl

theorem checkPowStep_def (p : ℕ) (hk prev : List ℤ) (ps : PowStep) :
    checkPowStep p hk prev ps =
      (let bits := p.bits
      let b := bits.length
      let sqs := ps.1
      let accs := ps.2
      decide (sqs.length = b) &&
      decide (accs.length = b + 1) &&
      polyEqModP (sqs.getD 0 ([], [])).1 prev p &&
      polyEqModP (accs.getD 0 ([], [])).1 [1] p &&
      (List.range b).all fun j ↦
        let sj := (sqs.getD j ([], [])).1
        let uj := (sqs.getD j ([], [])).2
        let sNext := (sqs.getD (j + 1) ([], [])).1
        let cj := (accs.getD j ([], [])).1
        let vj := (accs.getD j ([], [])).2
        let cNext := (accs.getD (j + 1) ([], [])).1
        (if j + 1 < b then polyEqModP (polyMul sj sj) (polyAdd sNext (polyMul uj hk)) p
          else true) &&
        polyEqModP (if bits.getD j false then polyMul cj sj else cj)
          (polyAdd cNext (polyMul vj hk)) p) := rfl

theorem checkRabin_def (p : ℕ) (hk : List ℤ) (rabin : List RabinStep) :
    checkRabin p hk rabin =
      (let l := hk.length - 1
      let b := p.bits.length
      decide (rabin.length = l - 1) &&
      (List.range (l - 1)).all fun m ↦
        let prev :=
          if m = 0 then [0, 1]
          else ((rabin.getD (m - 1) (([], []), ([], []))).1.2.getD b ([], [])).1
        let step := rabin.getD m (([], []), ([], []))
        let gm := (step.1.2.getD b ([], [])).1
        checkPowStep p hk prev step.1 &&
        polyEqModP (polyAdd (polyMul step.2.1 hk) (polyMul step.2.2 (polySub gm [0, 1])))
          [1] p) := rfl

theorem checkLattice_def (d l : ℕ) (pk Msq : ℤ) (hk : List ℤ) (lat : LatticePart) :
    checkLattice d l pk Msq hk lat =
      (let B := lat.1
      let V := lat.2.1
      let Q := lat.2.2
      decide (B.length = d) &&
      decide (V.length = d) &&
      decide (Q.length = d) &&
      B.all (fun row ↦ decide (row.length = d)) &&
      V.all (fun row ↦ decide (row.length = d)) &&
      Q.all (fun row ↦ decide (row.length = d)) &&
      (List.range d).all (fun i ↦
        (List.range d).all fun j ↦
          decide (dotProd (V.getD i []) (B.map fun row ↦ row.getD j 0) =
            b0Entry l pk hk i j)) &&
      (List.range d).all (fun i ↦
        (List.range i).all fun j ↦
          decide (dotProd (B.getD j []) (Q.getD i []) = 0)) &&
      (List.range d).all fun i ↦
        let dq := dotProd (Q.getD i []) (Q.getD i [])
        let dbq := dotProd (B.getD i []) (Q.getD i [])
        decide (Msq * dq < dbq * dbq)) := rfl

theorem checkIrredCert_def (x : List ℤ × IrredCert) :
    checkIrredCert x =
      (let cs := x.1
      let u := x.2.1
      let p := x.2.2.1.1.1
      let k := x.2.2.1.1.2
      let hk := x.2.2.1.2.1
      let qk := x.2.2.1.2.2.1
      let rk := x.2.2.1.2.2.2.1
      let s := x.2.2.1.2.2.2.2.1
      let t := x.2.2.1.2.2.2.2.2.1
      let w := x.2.2.1.2.2.2.2.2.2
      let rabin := x.2.2.2.1
      let lat := x.2.2.2.2
      let d := cs.length - 1
      let l := hk.length - 1
      let pk := (p : ℤ) ^ k
      let H := heightBound cs
      let Msq := (H + 1) ^ (2 * d)
      decide (2 ≤ cs.length) &&
      decide (cs.getD d 0 ≠ 0) &&
      decide (u.length = cs.length) &&
      decide (dotProd u cs = 1) &&
      checkPrime p &&
      decide (((cs.getD d 0) % (p : ℤ)).toNat ≠ 0) &&
      decide (1 ≤ k) &&
      decide (2 ≤ hk.length) &&
      decide (hk.length ≤ cs.length) &&
      decide (hk.getD l 0 = 1) &&
      polyEq cs (polyAdd (polyMul hk qk) (polyScale pk rk)) &&
      polyEq [1] (polySub (polyAdd (polyMul s hk) (polyMul t qk)) (polyScale (p : ℤ) w)) &&
      checkRabin p hk rabin &&
      (if hk.length < cs.length then checkLattice d l pk Msq hk lat else true)) := rfl

end PaperLib.Computability.IntPolyIrred

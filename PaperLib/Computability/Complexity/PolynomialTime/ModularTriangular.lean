module

public import PaperLib.Computability.Complexity.PolynomialTime.ExtendedGCD
public import PaperLib.LinearAlgebra.Matrix.Bareiss

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Modulo-D Lower-Triangularization and Forward Substitution

Following the modulo-determinant lattice reduction framework of Domich, Kannan, and Trotter (1987)
and Iliopoulos (1989), this module formalizes an executable modulo-`D` column
lower-triangularization algorithm and an executable modulo-`D` forward-substitution membership test
over binary-encoded natural-number lists, proves exact lattice invariants and entry bounds `≤ D` at
every step, and establishes deterministic polynomial-time computability in `Turing.FinTM2` under
standard Lean axioms.

## Main definitions

- `PaperLib.Computability.modTriangInit`, `PaperLib.Computability.modTriangStep`,
  `PaperLib.Computability.modTriangRun`, `PaperLib.Computability.modTriangExtractT`: executable
  modulo-`D` column lower-triangularization on flattened `List ℕ` states and matrix extraction.
- `PaperLib.Computability.modForwardInit`, `PaperLib.Computability.modForwardStep`,
  `PaperLib.Computability.modForwardRun`, `PaperLib.Computability.modForwardAccepts`: executable
  modulo-`D` forward-substitution membership test for lower-triangular integer lattices.

## Main results

- `PaperLib.Computability.modTriangRun_spec`: exact lower-triangularity, positivity and `≤ D`
  entry bounds, and column-lattice equivalence `suffixColSpan T 0 = {A *ᵥ x + D • u}`.
- `PaperLib.Computability.computableInPolyTime_modTriangRun`,
  `PaperLib.Computability.computableInPolyTime_modTriangExtractT`: deterministic polynomial-time
  computability of modulo-`D` lower-triangularization and matrix extraction.
- `PaperLib.Computability.modForwardAccepts_eq_true_iff`: exact soundness and completeness of
  executable modulo-`D` forward substitution for `b ∈ suffixColSpan T 0`.
- `PaperLib.Computability.computableInPolyTime_modForwardAccepts`: deterministic polynomial-time
  computability of modulo-`D` forward substitution.

## References

- P. D. Domich, R. Kannan, and L. E. Trotter, Jr., *Hermite normal form computation using modulo
  determinant arithmetic*, Mathematics of Operations Research **12** (1987), 50–59,
  doi:10.1287/moor.12.1.50.
- C. S. Iliopoulos, *Worst-case complexity bounds on algorithms for computing the canonical
  structure of finite abelian groups and the Hermite and Smith normal forms of an integer matrix*,
  SIAM Journal on Computing **18** (1989), 658–669, doi:10.1137/0218045.
* Demian Banakh, Lorenzo Ciardo, Marcin Kozik, Jan Tułowiecki, *Classical Simulation of Quantum
  CSP Strategies*, arXiv:2503.23206 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open _root_.Computability
open scoped _root_.Matrix

section Helpers

private lemma getD_map_range {N idx : ℕ} (f : ℕ → ℕ) (h : idx < N) :
    ((List.range N).map f).getD idx 0 = f idx := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using h)]
  simp

private lemma getD_cons_one_add (x : ℕ) (xs : List ℕ) (k : ℕ) :
    (x :: xs).getD (1 + k) 0 = xs.getD k 0 := by
  rw [Nat.add_comm 1 k, List.getD_cons_succ]

private lemma getD_le_of_forall_mem_le {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) (i : ℕ) :
    l.getD i 0 ≤ B := by
  by_cases hi : i < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hl l[i] (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    exact Nat.zero_le B

private lemma gcd_le_of_le_of_le {a b D : ℕ} (ha : a ≤ D) (hb : b ≤ D) : Nat.gcd a b ≤ D := by
  rcases Nat.eq_zero_or_pos a with rfl | ha'
  · simpa using hb
  · exact le_trans (Nat.gcd_le_left b ha') ha

private lemma mul_add_lt_mul {a b m n : ℕ} (ha : a < m) (hb : b < n) : a * n + b < m * n := by
  calc
    a * n + b < a * n + n := Nat.add_lt_add_left hb (a * n)
    _ = (a + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt ha)

private lemma mul_add_div_right (a b c : ℕ) (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < b), Nat.div_eq_of_lt hc, add_zero]

private lemma mul_add_mod_right (a b c : ℕ) (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private lemma single_int_eq_smul {r : ℕ} (D : ℕ) (k : Fin r) :
    (D : ℤ) • (Pi.single k (1 : ℤ) : Fin r → ℤ) = Pi.single k (D : ℤ) := by
  ext a
  by_cases h : a = k <;> simp [h]

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma paddU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmulU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psubU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdivU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmodU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma pltU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma pleU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peqU {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma peqB {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_nat_binary

private lemma pdivB {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_nat_binary

private lemma pmodB {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_nat_binary

private lemma pnatZ {f : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ (f x : ℤ)) :=
  hf.comp computableInPolyTime_natCast_int

private lemma pnegZ {f : α → ℤ}
    (hf : ComputableInPolyTime ea encodeSignedBinaryInt f) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ -f x) :=
  hf.comp computableInPolyTime_neg_int

private lemma paddZ {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_int

private lemma psubZ {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_int

private lemma pmulZ {f g : α → ℤ}
    (hf : ComputableInPolyTime ea encodeSignedBinaryInt f)
    (hg : ComputableInPolyTime ea encodeSignedBinaryInt g) :
    ComputableInPolyTime ea encodeSignedBinaryInt (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_int

private lemma pgetD {fl : α → List ℕ} {fi : α → ℕ}
    (hfl : ComputableInPolyTime ea encodeBinaryNatList fl)
    (hfi : ComputableInPolyTime ea unaryUnit fi) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ (fl x).getD (fi x) 0) :=
  (hfl.prodMk hfi).comp computableInPolyTime_getD_binNatList

private lemma pconsNat {f : α → ℕ} {g : α → List ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNatList g) :
    ComputableInPolyTime ea encodeBinaryNatList (fun x ↦ f x :: g x) :=
  (hf.prodMk hg).comp computableInPolyTime_cons_binNatList

private lemma pmodNatD {fz : α → ℤ} {fD : α → ℕ}
    (hfz : ComputableInPolyTime ea encodeSignedBinaryInt fz)
    (hfD : ComputableInPolyTime ea encodeBinaryNat fD) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ modNatD (fz x) (fD x)) :=
  (hfz.prodMk hfD).comp computableInPolyTime_modNatD

private lemma pite [Finite βΓ] {P : α → Prop} [DecidablePred P] {f g : α → β}
    (hP : ComputableInPolyTime ea encodeBool (fun x ↦ decide (P x)))
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea eb g) :
    ComputableInPolyTime ea eb (fun x ↦ if P x then f x else g x) :=
  (ComputableInPolyTime.ite hP hf hg).of_eq fun x ↦ by by_cases h : P x <;> simp [h]

end Helpers

/-! ### 1. Executable Modulo-`D` Lower-Triangularization -/

/-- Initial state for executable modulo-`D` lower-triangularization: a list of length
`r * r + r * n + r` storing `T = 0` (`0..r*r-1`), `W[k, c] = modNatD (A k c) D`
(`r*r..r*r+r*n-1`), and `v = 0` (`r*r+r*n..`). -/
def modTriangInit (r n D : ℕ) (aEnc : List ℕ) : List ℕ :=
  (List.range (r * r + r * n + r)).map fun idx ↦
    if idx < r * r then 0
    else if idx < r * r + r * n then
      modNatD (natCodeToInt (aEnc.getD (idx - r * r) 0)) D
    else 0

/-- Single flattened transition step of executable modulo-`D` lower-triangularization. When
`D = 0`, returns `st` unchanged. Otherwise, for `step = i * (n + 2) + sub`:
- `sub = 0` sets `v := D • e_i`;
- `1 ≤ sub ≤ n` eliminates `W[i, sub - 1]` against `v[i]` via `extGcd` and reduces rows `> i`
  modulo `D`;
- `sub = n + 1` copies `v` into column `i` of `T`. -/
def modTriangStep (r n D step : ℕ) (st : List ℕ) : List ℕ :=
  if D = 0 then st
  else
    let i := step / (n + 2)
    let sub := step % (n + 2)
    let rr := r * r
    let rr_rn := rr + r * n
    let tot := rr_rn + r
    if sub = 0 then
      (List.range tot).map fun idx ↦
        if idx < rr_rn then st.getD idx 0
        else if idx - rr_rn = i then D
        else 0
    else if sub ≤ n then
      let c := sub - 1
      let a := st.getD (rr_rn + i) 0
      let b := st.getD (rr + i * n + c) 0
      let g := extGcdG a b
      let α := extGcdCoeffA a b
      let β := extGcdCoeffB a b
      if g = 0 then st
      else
        let p := a / g
        let q := b / g
        (List.range tot).map fun idx ↦
          if idx < rr then st.getD idx 0
          else if idx < rr_rn then
            let off := idx - rr
            let k := off / n
            let col := off % n
            if col = c then
              if k ≤ i then 0
              else
                modNatD (-(q : ℤ) * (st.getD (rr_rn + k) 0 : ℤ) + (p : ℤ) * (st.getD idx 0 : ℤ)) D
            else st.getD idx 0
          else
            let k := idx - rr_rn
            if k < i then 0
            else if k = i then g
            else
              modNatD (α * (st.getD idx 0 : ℤ) + β * (st.getD (rr + k * n + c) 0 : ℤ)) D
    else
      (List.range tot).map fun idx ↦
        if idx < rr then
          if idx % r = i then st.getD (rr_rn + idx / r) 0
          else st.getD idx 0
        else st.getD idx 0

/-- Full run of executable modulo-`D` lower-triangularization (`r * (n + 2)` iterations of
`modTriangStep` starting from `modTriangInit`). -/
def modTriangRun (r n D : ℕ) (aEnc : List ℕ) : List ℕ :=
  iterNatList
    (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦
      modTriangStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
    (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ modTriangInit p.1.1.1 p.1.1.2 p.1.2 p.2)
    (((r, n), D), aEnc) (r * (n + 2))

/-- Extract the flattened `r × r` lower-triangular matrix `T` from the prefix of a working state. -/
def modTriangExtractT (r : ℕ) (st : List ℕ) : List ℕ :=
  (List.range (r * r)).map fun idx ↦ st.getD idx 0

private def modTriangIter (r n D : ℕ) (aEnc : List ℕ) (t : ℕ) : List ℕ :=
  iterNatList
    (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦
      modTriangStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
    (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ modTriangInit p.1.1.1 p.1.1.2 p.1.2 p.2)
    (((r, n), D), aEnc) t

private lemma modTriangIter_zero (r n D : ℕ) (aEnc : List ℕ) :
    modTriangIter r n D aEnc 0 = modTriangInit r n D aEnc :=
  iterNatList_zero _ _ _

private lemma modTriangIter_succ (r n D : ℕ) (aEnc : List ℕ) (t : ℕ) :
    modTriangIter r n D aEnc (t + 1) =
      modTriangStep r n D t (modTriangIter r n D aEnc t) :=
  iterNatList_succ _ _ _ _

private lemma modTriangInit_length_and_le (r n D : ℕ) (aEnc : List ℕ) :
    (modTriangInit r n D aEnc).length = r * r + r * n + r ∧
    ∀ x ∈ modTriangInit r n D aEnc, x ≤ D := by
  refine ⟨by simp [modTriangInit], fun x hx ↦ ?_⟩
  simp only [modTriangInit, List.mem_map, List.mem_range] at hx
  rcases hx with ⟨idx, _, rfl⟩
  split_ifs
  · exact Nat.zero_le D
  · exact modNatD_le _ D
  · exact Nat.zero_le D

private lemma modTriangStep_length_and_le (r n D step : ℕ) (st : List ℕ)
    (hlen : st.length = r * r + r * n + r) (hle : ∀ x ∈ st, x ≤ D) :
    (modTriangStep r n D step st).length = r * r + r * n + r ∧
    ∀ x ∈ modTriangStep r n D step st, x ≤ D := by
  unfold modTriangStep
  dsimp only
  by_cases hD : D = 0
  · subst hD; simp only [↓reduceIte]; exact ⟨hlen, hle⟩
  · simp only [hD, ↓reduceIte]
    split_ifs
    · refine ⟨by simp, fun x hx ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨idx, _, rfl⟩
      split_ifs
      · exact getD_le_of_forall_mem_le hle idx
      · exact le_rfl
      · exact Nat.zero_le D
    · exact ⟨hlen, hle⟩
    · refine ⟨by simp, fun x hx ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨idx, _, rfl⟩
      split_ifs
      · exact getD_le_of_forall_mem_le hle idx
      · exact Nat.zero_le D
      · exact modNatD_le _ D
      · exact getD_le_of_forall_mem_le hle idx
      · exact Nat.zero_le D
      · rw [extGcdG_eq_gcd]
        exact gcd_le_of_le_of_le (getD_le_of_forall_mem_le hle _)
          (getD_le_of_forall_mem_le hle _)
      · exact modNatD_le _ D
    · refine ⟨by simp, fun x hx ↦ ?_⟩
      simp only [List.mem_map, List.mem_range] at hx
      rcases hx with ⟨idx, _, rfl⟩
      split_ifs <;> exact getD_le_of_forall_mem_le hle _

private lemma modTriangIter_length_and_le (r n D : ℕ) (aEnc : List ℕ) (t : ℕ) :
    (modTriangIter r n D aEnc t).length = r * r + r * n + r ∧
    ∀ x ∈ modTriangIter r n D aEnc t, x ≤ D := by
  induction t with
  | zero => rw [modTriangIter_zero]; exact modTriangInit_length_and_le r n D aEnc
  | succ t ih => rw [modTriangIter_succ]; exact modTriangStep_length_and_le r n D t _ ih.1 ih.2

/-- The initial state of `modTriangInit` has length `r * r + r * n + r`. -/
@[simp]
theorem length_modTriangInit (r n D : ℕ) (aEnc : List ℕ) :
    (modTriangInit r n D aEnc).length = r * r + r * n + r :=
  (modTriangInit_length_and_le r n D aEnc).1

/-- When the modulus is `0`, `modTriangStep` leaves the state unchanged. -/
@[simp]
theorem modTriangStep_zero_modulus (r n step : ℕ) (st : List ℕ) :
    modTriangStep r n 0 step st = st := by
  simp [modTriangStep]

/-- The final state of `modTriangRun` has length `r * r + r * n + r`. -/
@[simp]
theorem length_modTriangRun (r n D : ℕ) (aEnc : List ℕ) :
    (modTriangRun r n D aEnc).length = r * r + r * n + r :=
  (modTriangIter_length_and_le r n D aEnc (r * (n + 2))).1

/-- Extracting the `r × r` prefix matrix via `modTriangExtractT` produces a list of length
`r * r`. -/
@[simp]
theorem length_modTriangExtractT (r : ℕ) (st : List ℕ) :
    (modTriangExtractT r st).length = r * r := by
  simp [modTriangExtractT]

/-! #### Correctness Invariants for `modTriangRun` -/

private def extractTCol (r : ℕ) (st : List ℕ) (j : ℕ) : Fin r → ℤ :=
  fun k ↦ (st.getD (k.val * r + j) 0 : ℤ)

private def extractWCol (r n : ℕ) (st : List ℕ) (c : Fin n) : Fin r → ℤ :=
  fun k ↦ (st.getD (r * r + k.val * n + c.val) 0 : ℤ)

private def extractV (r n : ℕ) (st : List ℕ) : Fin r → ℤ :=
  fun k ↦ (st.getD (r * r + r * n + k.val) 0 : ℤ)

private def extractTColsPrefix (r : ℕ) (st : List ℕ) (i : ℕ) : List (Fin r → ℤ) :=
  (List.range i).map (extractTCol r st)

private def extractWCols (r n : ℕ) (st : List ℕ) : List (Fin r → ℤ) :=
  List.ofFn (extractWCol r n st)

private lemma modColLattice_append_congr_mod {r : ℕ} (acc l₁ l₂ : List (Fin r → ℤ)) (D : ℕ)
    (hlen : l₁.length = l₂.length)
    (hmod : ∀ (j : ℕ) (hj₁ : j < l₁.length) (hj₂ : j < l₂.length) (k : Fin r),
      (D : ℤ) ∣ l₂[j] k - l₁[j] k) :
    PaperLib.Matrix.modColLattice r (acc ++ l₁) D 0 =
      PaperLib.Matrix.modColLattice r (acc ++ l₂) D 0 := by
  induction l₁ generalizing acc l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b l₂ =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hhead := PaperLib.Matrix.modColLattice_replace_mod acc l₁ a b D 0
        (fun _ hk ↦ absurd hk (Nat.not_lt_zero _))
        (fun k _ ↦ hmod 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) k)
      have htail := ih (acc ++ [b]) l₂ hlen fun j hj₁ hj₂ k ↦
        hmod (j + 1) (Nat.succ_lt_succ hj₁) (Nat.succ_lt_succ hj₂) k
      rw [List.append_assoc, List.append_assoc] at htail
      exact hhead.trans htail

private lemma modTriangStep_sub0_reads {r n D i : ℕ} (hD : 0 < D) (st : List ℕ) :
    let st' := modTriangStep r n D (i * (n + 2)) st
    (∀ k : Fin r, ∀ j < r, extractTCol r st' j k = extractTCol r st j k) ∧
    (∀ c : Fin n, extractWCol r n st' c = extractWCol r n st c) ∧
    (∀ hi : i < r, extractV r n st' = Pi.single (⟨i, hi⟩ : Fin r) (D : ℤ)) := by
  have hD0 : D ≠ 0 := Nat.ne_of_gt hD
  have hstep : modTriangStep r n D (i * (n + 2)) st =
      (List.range (r * r + r * n + r)).map fun idx ↦
        if idx < r * r + r * n then st.getD idx 0
        else if idx - (r * r + r * n) = i then D
        else 0 := by
    simp [modTriangStep, hD0, Nat.mul_div_cancel i (by omega : 0 < n + 2),
      Nat.mul_mod_left i (n + 2)]
  refine ⟨fun k j hj ↦ ?_, fun c ↦ ?_, fun hi ↦ ?_⟩
  · have hidx : k.val * r + j < r * r := mul_add_lt_mul k.isLt hj
    simp only [extractTCol, hstep, getD_map_range _ (by omega : k.val * r + j < r * r + r * n + r),
      show k.val * r + j < r * r + r * n by omega, ↓reduceIte]
  · ext k
    have hkc : k.val * n + c.val < r * n := mul_add_lt_mul k.isLt c.isLt
    simp only [extractWCol, hstep,
      getD_map_range _ (by omega : r * r + k.val * n + c.val < r * r + r * n + r),
      show r * r + k.val * n + c.val < r * r + r * n by omega, ↓reduceIte]
  · ext k
    simp only [extractV, hstep,
      getD_map_range _ (by omega : r * r + r * n + k.val < r * r + r * n + r),
      show ¬ (r * r + r * n + k.val < r * r + r * n) by omega, ↓reduceIte,
      show r * r + r * n + k.val - (r * r + r * n) = k.val by omega]
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simp
    · simp [show k.val ≠ i from fun h ↦ hk (Fin.ext h), Pi.single_eq_of_ne hk]

private lemma modTriangStep_subLast_reads {r n D i : ℕ} (hD : 0 < D) (hi : i < r) (st : List ℕ) :
    let st' := modTriangStep r n D (i * (n + 2) + (n + 1)) st
    (∀ j < r, j ≠ i → extractTCol r st' j = extractTCol r st j) ∧
    extractTCol r st' i = extractV r n st ∧
    (∀ c : Fin n, extractWCol r n st' c = extractWCol r n st c) := by
  have hstep : modTriangStep r n D (i * (n + 2) + (n + 1)) st =
      (List.range (r * r + r * n + r)).map fun idx ↦
        if idx < r * r then
          if idx % r = i then st.getD (r * r + r * n + idx / r) 0
          else st.getD idx 0
        else st.getD idx 0 := by
    simp [modTriangStep, Nat.ne_of_gt hD, mul_add_div_right i (n + 2) (n + 1) (by omega),
      mul_add_mod_right i (n + 2) (n + 1) (by omega)]
  refine ⟨fun j hj hji ↦ ?_, ?_, fun c ↦ ?_⟩
  · ext k
    have hidx : k.val * r + j < r * r := mul_add_lt_mul k.isLt hj
    simp only [extractTCol, hstep, getD_map_range _ (by omega : k.val * r + j < r * r + r * n + r),
      hidx, ↓reduceIte, mul_add_mod_right k.val r j hj, hji]
  · ext k
    have hidx : k.val * r + i < r * r := mul_add_lt_mul k.isLt hi
    simp only [extractTCol, extractV, hstep,
      getD_map_range _ (by omega : k.val * r + i < r * r + r * n + r), hidx, ↓reduceIte,
      mul_add_mod_right k.val r i hi, mul_add_div_right k.val r i hi]
  · ext k
    have hkc : k.val * n + c.val < r * n := mul_add_lt_mul k.isLt c.isLt
    simp only [extractWCol, hstep,
      getD_map_range _ (by omega : r * r + k.val * n + c.val < r * r + r * n + r),
      show ¬ (r * r + k.val * n + c.val < r * r) by omega, ↓reduceIte]

private lemma modTriangStep_elim_reads {r n D i c : ℕ} (hD : 0 < D) (hi : i < r) (hc : c < n)
    (st : List ℕ) (ha_pos : 0 < st.getD (r * r + r * n + i) 0) :
    let a := st.getD (r * r + r * n + i) 0
    let b := st.getD (r * r + i * n + c) 0
    let g := extGcdG a b
    let α := extGcdCoeffA a b
    let β := extGcdCoeffB a b
    let p := a / g
    let q := b / g
    let st' := modTriangStep r n D (i * (n + 2) + (c + 1)) st
    (0 < g) ∧
    (∀ j < r, extractTCol r st' j = extractTCol r st j) ∧
    (∀ c' : Fin n, c'.val ≠ c → extractWCol r n st' c' = extractWCol r n st c') ∧
    (∀ k : Fin r, extractWCol r n st' ⟨c, hc⟩ k =
      if k.val ≤ i then 0
      else (-(q : ℤ) * extractV r n st k + (p : ℤ) * extractWCol r n st ⟨c, hc⟩ k) % (D : ℤ)) ∧
    (∀ k : Fin r, extractV r n st' k =
      if k.val < i then 0
      else if k.val = i then (g : ℤ)
      else (α * extractV r n st k + β * extractWCol r n st ⟨c, hc⟩ k) % (D : ℤ)) := by
  set a := st.getD (r * r + r * n + i) 0
  set b := st.getD (r * r + i * n + c) 0
  set g := extGcdG a b
  have hg_pos : 0 < g := by
    dsimp [g]; rw [extGcdG_eq_gcd]; exact Nat.gcd_pos_of_pos_left b ha_pos
  have hstep : modTriangStep r n D (i * (n + 2) + (c + 1)) st =
      (List.range (r * r + r * n + r)).map fun idx ↦
        if idx < r * r then st.getD idx 0
        else if idx < r * r + r * n then
          let off := idx - r * r
          if off % n = c then
            if off / n ≤ i then 0
            else modNatD
              (-((b / g : ℕ) : ℤ) * (st.getD (r * r + r * n + off / n) 0 : ℤ) +
                ((a / g : ℕ) : ℤ) * (st.getD idx 0 : ℤ)) D
          else st.getD idx 0
        else
          let k := idx - (r * r + r * n)
          if k < i then 0
          else if k = i then g
          else modNatD
            (extGcdCoeffA a b * (st.getD idx 0 : ℤ) +
              extGcdCoeffB a b * (st.getD (r * r + k * n + c) 0 : ℤ)) D := by
    have hc1_le : c + 1 ≤ n := hc
    simp only [modTriangStep, Nat.ne_of_gt hD, ↓reduceIte,
      mul_add_div_right i (n + 2) (c + 1) (by omega),
      mul_add_mod_right i (n + 2) (c + 1) (by omega),
      Nat.succ_ne_zero c, hc1_le, Nat.add_sub_cancel]
    simp only [a, b, g, Nat.ne_of_gt hg_pos, ↓reduceIte]
  refine ⟨hg_pos, fun j hj ↦ ?_, fun c' hc' ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · ext k
    have hidx : k.val * r + j < r * r := mul_add_lt_mul k.isLt hj
    simp only [extractTCol, hstep, getD_map_range _ (by omega : k.val * r + j < r * r + r * n + r),
      hidx, ↓reduceIte]
  · ext k
    have hkc : k.val * n + c'.val < r * n := mul_add_lt_mul k.isLt c'.isLt
    simp only [extractWCol, hstep,
      getD_map_range _ (by omega : r * r + k.val * n + c'.val < r * r + r * n + r),
      show ¬ (r * r + k.val * n + c'.val < r * r) by omega,
      show r * r + k.val * n + c'.val < r * r + r * n by omega, ↓reduceIte,
      show r * r + k.val * n + c'.val - r * r = k.val * n + c'.val by omega,
      mul_add_mod_right k.val n c'.val c'.isLt, hc']
  · have hkc : k.val * n + c < r * n := mul_add_lt_mul k.isLt hc
    simp only [extractWCol, extractV, hstep,
      getD_map_range _ (by omega : r * r + k.val * n + c < r * r + r * n + r),
      show ¬ (r * r + k.val * n + c < r * r) by omega,
      show r * r + k.val * n + c < r * r + r * n by omega, ↓reduceIte,
      show r * r + k.val * n + c - r * r = k.val * n + c by omega,
      mul_add_mod_right k.val n c hc, mul_add_div_right k.val n c hc]
    by_cases hki : k.val ≤ i
    · simp [hki]
    · simp only [hki, ↓reduceIte, intCast_modNatD_of_pos _ hD]; rfl
  · simp only [extractV, extractWCol, hstep,
      getD_map_range _ (by omega : r * r + r * n + k.val < r * r + r * n + r),
      show ¬ (r * r + r * n + k.val < r * r) by omega,
      show ¬ (r * r + r * n + k.val < r * r + r * n) by omega, ↓reduceIte,
      show r * r + r * n + k.val - (r * r + r * n) = k.val by omega]
    by_cases hki : k.val < i
    · simp [hki]
    · by_cases heq : k.val = i
      · simp only [heq, lt_irrefl, ↓reduceIte]; rfl
      · simp only [hki, heq, ↓reduceIte, intCast_modNatD_of_pos _ hD]

private lemma modTriang_inner_inv {r n D i : ℕ} (hD : 0 < D) (hi : i < r)
    (A : Matrix (Fin r) (Fin n) ℤ) (aEnc : List ℕ)
    (st₀ : List ℕ) (hst₀ : st₀ = modTriangIter r n D aEnc (i * (n + 2)))
    (hW0 : ∀ c : Fin n, ∀ k : Fin r, k.val < i → extractWCol r n st₀ c k = 0)
    (hlat0 : PaperLib.Matrix.modColLattice r
        (extractWCols r n st₀ ++ extractTColsPrefix r st₀ i) D i =
      PaperLib.Matrix.modColLattice r
        (List.ofFn fun c : Fin n ↦ fun k : Fin r ↦ A k c) D 0) :
    ∀ c ≤ n,
      let st := modTriangIter r n D aEnc (i * (n + 2) + 1 + c)
      extractTColsPrefix r st i = extractTColsPrefix r st₀ i ∧
      (∀ k : Fin r, k.val < i → extractV r n st k = 0) ∧
      0 < extractV r n st ⟨i, hi⟩ ∧
      (∀ c' : Fin n, ∀ k : Fin r, k.val < i → extractWCol r n st c' k = 0) ∧
      (∀ c' : Fin n, c'.val < c → extractWCol r n st c' ⟨i, hi⟩ = 0) ∧
      PaperLib.Matrix.modColLattice r
          (extractV r n st :: (extractWCols r n st ++ extractTColsPrefix r st i)) D (i + 1) =
        PaperLib.Matrix.modColLattice r
          (List.ofFn fun c : Fin n ↦ fun k : Fin r ↦ A k c) D 0 := by
  intro c
  induction c with
  | zero =>
    intro _
    have hst1 : modTriangIter r n D aEnc (i * (n + 2) + 1 + 0) =
        modTriangStep r n D (i * (n + 2)) st₀ := by
      rw [Nat.add_zero, modTriangIter_succ, hst₀]
    obtain ⟨hT, hW, hV⟩ := modTriangStep_sub0_reads (r := r) (n := n) (i := i) hD st₀
    have hVeq := hV hi
    have hTeq : extractTColsPrefix r (modTriangStep r n D (i * (n + 2)) st₀) i =
        extractTColsPrefix r st₀ i :=
      List.map_congr_left fun j hj ↦ funext fun k ↦ hT k j (lt_trans (List.mem_range.mp hj) hi)
    have hWeq : extractWCols r n (modTriangStep r n D (i * (n + 2)) st₀) =
        extractWCols r n st₀ := congrArg List.ofFn (funext hW)
    rw [hst1]
    refine ⟨hTeq, fun k hk ↦ ?_, ?_, fun c' k hk ↦ by rw [hW c']; exact hW0 c' k hk,
      fun _ hc' ↦ absurd hc' (Nat.not_lt_zero _), ?_⟩
    · rw [hVeq, Pi.single_eq_of_ne (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)]
    · rw [hVeq, Pi.single_eq_same]; exact Int.natCast_pos.mpr hD
    · rw [hVeq, hWeq, hTeq, ← PaperLib.Matrix.modColLattice_split_basis r _ D ⟨i, hi⟩, hlat0]
  | succ c ih =>
    intro hcs
    have hclt : c < n := hcs
    obtain ⟨hT_c, hVlt_c, hVi_c, hWlt_c, hWi_c, hlat_c⟩ := ih (Nat.le_of_succ_le hcs)
    set st := modTriangIter r n D aEnc (i * (n + 2) + 1 + c)
    have hst' : modTriangIter r n D aEnc (i * (n + 2) + 1 + (c + 1)) =
        modTriangStep r n D (i * (n + 2) + (c + 1)) st := by
      rw [show i * (n + 2) + 1 + (c + 1) = (i * (n + 2) + (c + 1)) + 1 by omega,
        modTriangIter_succ, show i * (n + 2) + (c + 1) = i * (n + 2) + 1 + c by omega]
    have ha_pos : 0 < st.getD (r * r + r * n + i) 0 := Int.natCast_pos.mp hVi_c
    obtain ⟨hg_pos, hT_step, hW_ne, hW_eq, hV_step⟩ :=
      modTriangStep_elim_reads hD hi hclt st ha_pos
    set st' := modTriangStep r n D (i * (n + 2) + (c + 1)) st
    set a := st.getD (r * r + r * n + i) 0
    set b := st.getD (r * r + i * n + c) 0
    set g := extGcdG a b
    set α := extGcdCoeffA a b
    set β := extGcdCoeffB a b
    set p := a / g
    set q := b / g
    have hg_eq : g = Nat.gcd a b := extGcdG_eq_gcd a b
    have hpg : p * g = a := Nat.div_mul_cancel (hg_eq ▸ Nat.gcd_dvd_left a b)
    have hqg : q * g = b := Nat.div_mul_cancel (hg_eq ▸ Nat.gcd_dvd_right a b)
    have hbez : α * (a : ℤ) + β * (b : ℤ) = (g : ℤ) := by
      simpa [g, hg_eq, α, β] using extGcd_bezout a b
    have hdet : α * (p : ℤ) + β * (q : ℤ) = 1 := by
      have hpgZ : (p : ℤ) * (g : ℤ) = (a : ℤ) := by exact_mod_cast hpg
      have hqgZ : (q : ℤ) * (g : ℤ) = (b : ℤ) := by exact_mod_cast hqg
      have hmul : (α * (p : ℤ) + β * (q : ℤ)) * (g : ℤ) = 1 * (g : ℤ) := by
        calc
          (α * (p : ℤ) + β * (q : ℤ)) * (g : ℤ) =
              α * ((p : ℤ) * (g : ℤ)) + β * ((q : ℤ) * (g : ℤ)) := by ring
          _ = α * (a : ℤ) + β * (b : ℤ) := by rw [hpgZ, hqgZ]
          _ = 1 * (g : ℤ) := by rw [hbez, one_mul]
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt hg_pos)) hmul
    have hT' : extractTColsPrefix r st' i = extractTColsPrefix r st i :=
      List.map_congr_left fun j hj ↦ hT_step j (lt_trans (List.mem_range.mp hj) hi)
    let fc : Fin n := ⟨c, hclt⟩
    let cols := extractWCols r n st ++ extractTColsPrefix r st i
    let vTilde : Fin r → ℤ := α • extractV r n st + β • extractWCol r n st fc
    let wTilde : Fin r → ℤ := -(q : ℤ) • extractV r n st + (p : ℤ) • extractWCol r n st fc
    have hcw : c < (extractWCols r n st).length := by simp [extractWCols, hclt]
    have hc_cols : c < cols.length := by simp only [cols, List.length_append]; omega
    have hcols_c : cols[c]'hc_cols = extractWCol r n st fc := by
      dsimp only [cols]
      rw [List.getElem_append_left hcw]
      simp [extractWCols, fc]
    have hcols_set : extractWCols r n st' ++ extractTColsPrefix r st' i =
        cols.set c (extractWCol r n st' fc) := by
      rw [hT']
      have hWset : extractWCols r n st' = (extractWCols r n st).set c (extractWCol r n st' fc) := by
        refine List.ext_getElem (by simp [extractWCols]) fun j hj _ ↦ ?_
        simp only [extractWCols, List.length_ofFn] at hj
        by_cases hjc : j = c
        · subst hjc; simp [extractWCols, fc]
        · simp [extractWCols, List.getElem_set_ne (Ne.symm hjc), hW_ne ⟨j, hj⟩ hjc]
      rw [hWset]
      simp [cols, List.set_append_left, hcw]
    have hV_congr_lt : ∀ k : Fin r, k.val < i + 1 → extractV r n st' k = vTilde k := by
      intro k hk
      rw [hV_step k]
      by_cases hlt : k.val < i
      · simp [hlt, vTilde, hVlt_c k hlt, hWlt_c fc k hlt]
      · have heq : k.val = i := by omega
        have hkf : k = ⟨i, hi⟩ := Fin.ext heq
        subst hkf
        simp only [hlt, ↓reduceIte, vTilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hbez.symm
    have hV_congr_ge : ∀ k : Fin r, i + 1 ≤ k.val → (D : ℤ) ∣ extractV r n st' k - vTilde k := by
      intro k hk
      rw [hV_step k]
      simp only [show ¬ (k.val < i) by omega, show k.val ≠ i by omega, ↓reduceIte]
      refine ⟨-(vTilde k / (D : ℤ)), ?_⟩
      have hmod := Int.emod_add_mul_ediv (vTilde k) (D : ℤ)
      simp only [vTilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmod ⊢
      linarith
    have hW_congr_lt : ∀ k : Fin r, k.val < i + 1 → extractWCol r n st' fc k = wTilde k := by
      intro k hk
      rw [hW_eq k]
      simp only [Nat.le_of_lt_succ hk, ↓reduceIte, wTilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hlt : k.val < i
      · simp [hVlt_c k hlt, hWlt_c fc k hlt]
      · have heq : k.val = i := by omega
        have hkf : k = ⟨i, hi⟩ := Fin.ext heq
        subst hkf
        have hpgZ : (p : ℤ) * (g : ℤ) = (a : ℤ) := by exact_mod_cast hpg
        have hqgZ : (q : ℤ) * (g : ℤ) = (b : ℤ) := by exact_mod_cast hqg
        change (0 : ℤ) = -(q : ℤ) * (a : ℤ) + (p : ℤ) * (b : ℤ)
        rw [← hpgZ, ← hqgZ]; ring
    have hW_congr_ge : ∀ k : Fin r, i + 1 ≤ k.val →
        (D : ℤ) ∣ extractWCol r n st' fc k - wTilde k := by
      intro k hk
      rw [hW_eq k]
      simp only [show ¬ (k.val ≤ i) by omega, ↓reduceIte]
      refine ⟨-(wTilde k / (D : ℤ)), ?_⟩
      have hmod := Int.emod_add_mul_ediv (wTilde k) (D : ℤ)
      simp only [wTilde, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hmod ⊢
      linarith
    have hlat' :
        PaperLib.Matrix.modColLattice r
            (extractV r n st' :: (extractWCols r n st' ++ extractTColsPrefix r st' i)) D (i + 1) =
          PaperLib.Matrix.modColLattice r
            (List.ofFn fun c : Fin n ↦ fun k : Fin r ↦ A k c) D 0 := by
      rw [hcols_set]
      have h1 := (PaperLib.Matrix.modColLattice_cons_mod vTilde (extractV r n st')
        (cols.set c (extractWCol r n st' fc)) D (i + 1) hV_congr_lt hV_congr_ge).symm
      have h2 :
          PaperLib.Matrix.modColLattice r
              (vTilde :: cols.set c (extractWCol r n st' fc)) D (i + 1) =
            PaperLib.Matrix.modColLattice r (vTilde :: cols.set c wTilde) D (i + 1) := by
        have hlen_set : c + 1 < (vTilde :: cols.set c wTilde).length := by simp [hc_cols]
        have hset_eq : (vTilde :: cols.set c wTilde).set (c + 1) (extractWCol r n st' fc) =
            vTilde :: cols.set c (extractWCol r n st' fc) := by
          simp [List.set_cons_succ, List.set_set]
        have hget_eq : (vTilde :: cols.set c wTilde)[c + 1]'hlen_set = wTilde := by simp
        rw [← hset_eq]
        exact PaperLib.Matrix.modColLattice_set_mod (vTilde :: cols.set c wTilde) (c + 1) hlen_set
          (extractWCol r n st' fc) D (i + 1)
          (fun k hk ↦ by rw [hget_eq]; exact hW_congr_lt k hk)
          (fun k hk ↦ by rw [hget_eq]; exact hW_congr_ge k hk)
      have h3 :
          PaperLib.Matrix.modColLattice r (vTilde :: cols.set c wTilde) D (i + 1) =
            PaperLib.Matrix.modColLattice r (extractV r n st :: cols) D (i + 1) := by
        simpa [vTilde, wTilde, hcols_c] using
          PaperLib.Matrix.modColLattice_cons_set_unimodular (extractV r n st) cols c hc_cols
            D (i + 1) α β (p : ℤ) (q : ℤ) hdet
      rw [h1, h2, h3, hlat_c]
    rw [hst']
    refine ⟨hT'.trans hT_c, fun k hk ↦ by rw [hV_step k]; simp [hk], ?_, ?_, ?_, hlat'⟩
    · rw [hV_step ⟨i, hi⟩]; simp [hg_pos]
    · intro c' k hk
      by_cases hcc' : c'.val = c
      · have hcf : c' = fc := Fin.ext hcc'; subst hcf; rw [hW_eq k]; simp [Nat.le_of_lt hk]
      · rw [hW_ne c' hcc']; exact hWlt_c c' k hk
    · intro c' hc'
      by_cases hcc' : c'.val = c
      · have hcf : c' = fc := Fin.ext hcc'; subst hcf; rw [hW_eq ⟨i, hi⟩]; simp
      · rw [hW_ne c' hcc']; exact hWi_c c' (by omega)

private lemma modTriang_outer_inv {r n D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin r) (Fin n) ℤ) (aEnc : List ℕ)
    (haEnc : ∀ (i : Fin r) (j : Fin n), natCodeToInt (aEnc.getD (i.val * n + j.val) 0) = A i j) :
    ∀ i ≤ r,
      let st := modTriangIter r n D aEnc (i * (n + 2))
      (∀ j : Fin r, j.val < i →
        (∀ k : Fin r, k < j → extractTCol r st j.val k = 0) ∧ 0 < extractTCol r st j.val j) ∧
      (∀ c : Fin n, ∀ k : Fin r, k.val < i → extractWCol r n st c k = 0) ∧
      PaperLib.Matrix.modColLattice r
          (extractWCols r n st ++ extractTColsPrefix r st i) D i =
        PaperLib.Matrix.modColLattice r
          (List.ofFn fun c : Fin n ↦ fun k : Fin r ↦ A k c) D 0 := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _), ?_⟩
    simp only [Nat.zero_mul, modTriangIter_zero, extractTColsPrefix, List.range_zero, List.map_nil,
      List.append_nil]
    have hcongr := modColLattice_append_congr_mod []
      (List.ofFn fun c : Fin n ↦ fun k : Fin r ↦ A k c)
      (extractWCols r n (modTriangInit r n D aEnc)) D (by simp [extractWCols])
      (fun j hj₁ hj₂ k ↦ by
        simp only [List.length_ofFn] at hj₁
        let fj : Fin n := ⟨j, hj₁⟩
        have hkc : k.val * n + j < r * n := mul_add_lt_mul k.isLt hj₁
        have hval : extractWCol r n (modTriangInit r n D aEnc) fj k = A k fj % (D : ℤ) := by
          simp only [extractWCol, fj, modTriangInit,
            getD_map_range _ (by omega : r * r + k.val * n + j < r * r + r * n + r),
            show ¬ (r * r + k.val * n + j < r * r) by omega,
            show r * r + k.val * n + j < r * r + r * n by omega, ↓reduceIte,
            show r * r + k.val * n + j - r * r = k.val * n + j by omega,
            haEnc k fj, intCast_modNatD_of_pos _ hD]
        have hget2 : (extractWCols r n (modTriangInit r n D aEnc))[j]'hj₂ =
            extractWCol r n (modTriangInit r n D aEnc) fj := by
          simp [extractWCols, fj]
        rw [hget2, List.getElem_ofFn]
        change (D : ℤ) ∣ extractWCol r n (modTriangInit r n D aEnc) fj k - A k fj
        rw [hval]
        refine ⟨-(A k fj / (D : ℤ)), ?_⟩
        linarith [Int.emod_add_mul_ediv (A k fj) (D : ℤ)])
    simpa using hcongr.symm
  | succ i ih =>
    intro his
    have hi : i < r := his
    obtain ⟨hT_i, hW_i, hlat_i⟩ := ih (Nat.le_of_succ_le his)
    set st₀ := modTriangIter r n D aEnc (i * (n + 2))
    obtain ⟨hT_end, hVlt_end, hVi_end, hWlt_end, hWi_end, hlat_end⟩ :=
      modTriang_inner_inv hD hi A aEnc st₀ rfl hW_i hlat_i n le_rfl
    set stEnd := modTriangIter r n D aEnc (i * (n + 2) + 1 + n)
    have hstNext : modTriangIter r n D aEnc ((i + 1) * (n + 2)) =
        modTriangStep r n D (i * (n + 2) + (n + 1)) stEnd := by
      rw [show (i + 1) * (n + 2) = (i * (n + 2) + (n + 1)) + 1 by ring,
        modTriangIter_succ, show i * (n + 2) + (n + 1) = i * (n + 2) + 1 + n by omega]
    obtain ⟨hT_ne, hT_eq, hW_eq⟩ := modTriangStep_subLast_reads hD hi stEnd
    set stNext := modTriangStep r n D (i * (n + 2) + (n + 1)) stEnd
    have hT_pre : ∀ j < i, extractTCol r stEnd j = extractTCol r st₀ j := by
      intro j hj
      have hget := congrArg (fun l : List (Fin r → ℤ) ↦ l[j]?) hT_end
      rw [List.getElem?_eq_getElem (by simp [extractTColsPrefix, hj]),
        List.getElem?_eq_getElem (by simp [extractTColsPrefix, hj])] at hget
      simpa [extractTColsPrefix] using hget
    have hT_next_pref : extractTColsPrefix r stNext (i + 1) =
        extractTColsPrefix r stEnd i ++ [extractV r n stEnd] := by
      simp only [extractTColsPrefix, List.range_succ, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · exact List.map_congr_left fun j hj ↦
          hT_ne j (lt_trans (List.mem_range.mp hj) hi) (Nat.ne_of_lt (List.mem_range.mp hj))
      · rw [hT_eq]
    have hW_next : extractWCols r n stNext = extractWCols r n stEnd :=
      congrArg List.ofFn (funext hW_eq)
    rw [hstNext]
    refine ⟨fun j hj ↦ ?_, fun c k hk ↦ ?_, ?_⟩
    · by_cases hji : j.val < i
      · rw [hT_ne j.val j.isLt (Nat.ne_of_lt hji), hT_pre j.val hji]; exact hT_i j hji
      · have heq : j.val = i := by omega
        have hjf : j = ⟨i, hi⟩ := Fin.ext heq; subst hjf
        rw [hT_eq]; exact ⟨fun k hk ↦ hVlt_end k hk, hVi_end⟩
    · rw [hW_eq c]
      by_cases hki : k.val < i
      · exact hWlt_end c k hki
      · have heq : k.val = i := by omega
        have hkf : k = ⟨i, hi⟩ := Fin.ext heq; subst hkf; exact hWi_end c c.isLt
    · rw [hW_next, hT_next_pref]
      have hmem : ∀ v, v ∈ extractWCols r n stEnd ++ (extractTColsPrefix r stEnd i ++
            [extractV r n stEnd]) ↔
          v ∈ extractV r n stEnd :: (extractWCols r n stEnd ++ extractTColsPrefix r stEnd i) := by
        intro v; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto
      rw [PaperLib.Matrix.modColLattice_of_mem_iff hmem, hlat_end]

/-- Exact specification of executable modulo-`D` lower-triangularization: for `0 < D` and any
zigzag-encoded `r × n` integer matrix `A`, the extracted `r × r` matrix `T` is lower triangular
with entries in `[0, D]` and strictly positive diagonal entries in `(0, D]`, and its column span
`suffixColSpan T 0` equals `{ A *ᵥ x + D • u | x : Fin n → ℤ, u : Fin r → ℤ }`. -/
theorem modTriangRun_spec {r n D : ℕ} (hD : 0 < D) (A : Matrix (Fin r) (Fin n) ℤ) (aEnc : List ℕ)
    (haEnc : ∀ (i : Fin r) (j : Fin n), natCodeToInt (aEnc.getD (i.val * n + j.val) 0) = A i j) :
    let tList := modTriangExtractT r (modTriangRun r n D aEnc)
    let T : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun k j ↦ (tList.getD (k.val * r + j.val) 0 : ℤ)
    (∀ k j : Fin r, k < j → T k j = 0) ∧
    (∀ j : Fin r, 0 < T j j ∧ T j j ≤ D) ∧
    (∀ k j : Fin r, 0 ≤ T k j ∧ T k j ≤ D) ∧
    (∀ b : Fin r → ℤ,
      b ∈ PaperLib.Matrix.suffixColSpan T 0 ↔
        ∃ (x : Fin n → ℤ) (u : Fin r → ℤ), A *ᵥ x + (D : ℤ) • u = b) ∧
    (∀ k : Fin r, (D : ℤ) • Pi.single k 1 ∈ PaperLib.Matrix.suffixColSpan T 0) := by
  intro tList T
  set st := modTriangRun r n D aEnc
  have hst_eq : st = modTriangIter r n D aEnc (r * (n + 2)) := rfl
  obtain ⟨_, hle⟩ := modTriangIter_length_and_le r n D aEnc (r * (n + 2))
  obtain ⟨hT_inv, hW_inv, hlat_inv⟩ := modTriang_outer_inv hD A aEnc haEnc r le_rfl
  have hT_entry : ∀ k j : Fin r, T k j = extractTCol r st j.val k := fun k j ↦ by
    simp only [T, Matrix.of_apply, tList, modTriangExtractT,
      getD_map_range _ (mul_add_lt_mul k.isLt j.isLt), extractTCol]
    rfl
  have hT_le : ∀ k j : Fin r, 0 ≤ T k j ∧ T k j ≤ D := fun k j ↦ by
    rw [hT_entry k j]
    exact ⟨Int.natCast_nonneg _,
      Int.ofNat_le.mpr (getD_le_of_forall_mem_le (hst_eq ▸ hle) (k.val * r + j.val))⟩
  have hspan : PaperLib.Matrix.suffixColSpan T 0 =
      PaperLib.Matrix.modColLattice r
        (List.ofFn fun c : Fin n ↦ fun k : Fin r ↦ A k c) D 0 := by
    have hW_zeros : extractWCols r n st = List.replicate n 0 := by
      refine List.ext_getElem (by simp [extractWCols]) fun c hc _ ↦ ?_
      simp only [extractWCols, List.length_ofFn] at hc
      simp only [extractWCols, List.getElem_ofFn, List.getElem_replicate]
      exact funext fun k ↦ hW_inv ⟨c, hc⟩ k k.isLt
    have hT_cols : extractTColsPrefix r st r =
        List.ofFn fun j : Fin r ↦ fun k : Fin r ↦ T k j := by
      refine List.ext_getElem (by simp [extractTColsPrefix]) fun j hj _ ↦ ?_
      simp only [extractTColsPrefix, List.length_map, List.length_range] at hj
      simp only [extractTColsPrefix, List.getElem_map, List.getElem_range, List.getElem_ofFn]
      exact funext fun k ↦ (hT_entry k ⟨j, hj⟩).symm
    have hmem : ∀ v,
        v ∈ (List.ofFn fun j : Fin r ↦ fun k : Fin r ↦ T k j) ++ List.replicate n 0 ↔
        v ∈ extractWCols r n st ++ extractTColsPrefix r st r := fun v ↦ by
      rw [hW_zeros, hT_cols]; simp only [List.mem_append]; tauto
    rw [← PaperLib.Matrix.modColLattice_eq_suffixColSpan_zero T D,
      ← PaperLib.Matrix.modColLattice_append_zeros _ n D r,
      PaperLib.Matrix.modColLattice_of_mem_iff hmem]
    exact hlat_inv
  have hiff : ∀ b : Fin r → ℤ,
      b ∈ PaperLib.Matrix.suffixColSpan T 0 ↔
        ∃ (x : Fin n → ℤ) (u : Fin r → ℤ), A *ᵥ x + (D : ℤ) • u = b := fun b ↦ by
    rw [hspan]; exact PaperLib.Matrix.mem_modColLattice_zero_iff A D b
  refine ⟨fun k j hkj ↦ by rw [hT_entry k j]; exact (hT_inv j j.isLt).1 k hkj,
    fun j ↦ ⟨by rw [hT_entry j j]; exact (hT_inv j j.isLt).2, (hT_le j j).2⟩,
    hT_le, hiff, fun k ↦ (hiff _).mpr ⟨0, Pi.single k 1, by simp⟩⟩

/-! #### Polynomial-Time Complexity of `modTriangExtractT` and `modTriangRun` -/

/-- Extracting the `r × r` prefix matrix `T` from a binary-encoded list state is computable in
polynomial time. -/
theorem computableInPolyTime_modTriangExtractT :
    ComputableInPolyTime (encodeProdList unaryUnit encodeBinaryNatList) encodeBinaryNatList
      (fun p : ℕ × List ℕ ↦ modTriangExtractT p.1 p.2) :=
  computableInPolyTime_build_binNatList
    (pmulU (pfst (ea := unaryUnit) (eb := encodeBinaryNatList))
      (pfst (ea := unaryUnit) (eb := encodeBinaryNatList)))
    (pgetD (pfst.comp psnd) psnd)

private lemma computableInPolyTime_modTriangInit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNat)
        encodeBinaryNatList)
      encodeBinaryNatList
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ modTriangInit p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNat) encodeBinaryNatList
  have hr : ComputableInPolyTime enc unaryUnit (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hn : ComputableInPolyTime enc unaryUnit (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have htot := paddU (paddU (pmulU hr hr) (pmulU hr hn)) hr
  let encI := encodeProdList enc unaryUnit
  have hrI : ComputableInPolyTime encI unaryUnit (fun q : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦
      q.1.1.1.1) := pfst.comp hr
  have hnI : ComputableInPolyTime encI unaryUnit (fun q : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦
      q.1.1.1.2) := pfst.comp hn
  have hDI : ComputableInPolyTime encI encodeBinaryNat (fun q : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦
      q.1.1.2) := pfst.comp (pfst.comp psnd)
  have haI : ComputableInPolyTime encI encodeBinaryNatList
      (fun q : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hidx : ComputableInPolyTime encI unaryUnit (fun q : (((ℕ × ℕ) × ℕ) × List ℕ) × ℕ ↦ q.2) :=
    psnd
  have hrr := pmulU hrI hrI
  have hrrn := paddU hrr (pmulU hrI hnI)
  have hW := pmodNatD ((pgetD haI (psubU hidx hrr)).comp computableInPolyTime_natCodeToInt) hDI
  exact computableInPolyTime_build_binNatList htot
    (pite (pltU hidx hrr) (pconst 0) (pite (pltU hidx hrrn) hW (pconst 0)))

private lemma computableInPolyTime_modTriangStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNat)
            encodeBinaryNatList)
          unaryUnit)
        encodeBinaryNatList)
      encodeBinaryNatList
      (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦
        modTriangStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2) := by
  let encA := encodeProdList
    (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNat) encodeBinaryNatList
  let enc := encodeProdList (encodeProdList encA unaryUnit) encodeBinaryNatList
  let encI := encodeProdList enc unaryUnit
  have hr : ComputableInPolyTime enc unaryUnit
      (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp pfst
  have hn : ComputableInPolyTime enc unaryUnit
      (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1.1.2) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp psnd
  have hD : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hstep : ComputableInPolyTime enc unaryUnit
      (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime enc encodeBinaryNatList
      (fun q : ((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.2) := psnd
  have hn2 := paddU hn (pconst 2)
  have hi := pdivU hstep hn2
  have hsub := pmodU hstep hn2
  have hrr := pmulU hr hr
  have hrrn := paddU hrr (pmulU hr hn)
  have htot := paddU hrrn hr
  have hc := psubU hsub (pconst 1)
  have ha := pgetD hst (paddU hrrn hi)
  have hb := pgetD hst (paddU (paddU hrr (pmulU hi hn)) hc)
  have hg := (ha.prodMk hb).comp computableInPolyTime_extGcdG
  have hrI := pfst (ea := enc) (eb := unaryUnit) |>.comp hr
  have hnI := pfst (ea := enc) (eb := unaryUnit) |>.comp hn
  have hDI := pfst (ea := enc) (eb := unaryUnit) |>.comp hD
  have hstI := pfst (ea := enc) (eb := unaryUnit) |>.comp hst
  have hiI := pfst (ea := enc) (eb := unaryUnit) |>.comp hi
  have hrrI := pfst (ea := enc) (eb := unaryUnit) |>.comp hrr
  have hrrnI := pfst (ea := enc) (eb := unaryUnit) |>.comp hrrn
  have hcI := pfst (ea := enc) (eb := unaryUnit) |>.comp hc
  have haI := pfst (ea := enc) (eb := unaryUnit) |>.comp ha
  have hbI := pfst (ea := enc) (eb := unaryUnit) |>.comp hb
  have hgI := pfst (ea := enc) (eb := unaryUnit) |>.comp hg
  have hidx : ComputableInPolyTime encI unaryUnit
      (fun p : (((((ℕ × ℕ) × ℕ) × List ℕ) × ℕ) × List ℕ) × ℕ ↦ p.2) := psnd
  have hbr0 := computableInPolyTime_build_binNatList htot
    (pite (pltU hidx hrrnI) (pgetD hstI hidx)
      (pite (peqU (psubU hidx hrrnI) hiI) hDI (pconst 0)))
  have hαI : ComputableInPolyTime encI encodeSignedBinaryInt
      (fun p ↦ extGcdCoeffA (p.1.2.getD (p.1.1.1.1.1.1 * p.1.1.1.1.1.1 +
          p.1.1.1.1.1.1 * p.1.1.1.1.1.2 + p.1.1.2 / (p.1.1.1.1.1.2 + 2)) 0)
        (p.1.2.getD (p.1.1.1.1.1.1 * p.1.1.1.1.1.1 +
          p.1.1.2 / (p.1.1.1.1.1.2 + 2) * p.1.1.1.1.1.2 +
          (p.1.1.2 % (p.1.1.1.1.1.2 + 2) - 1)) 0)) :=
    (haI.prodMk hbI).comp computableInPolyTime_extGcdCoeffA
  have hβI : ComputableInPolyTime encI encodeSignedBinaryInt
      (fun p ↦ extGcdCoeffB (p.1.2.getD (p.1.1.1.1.1.1 * p.1.1.1.1.1.1 +
          p.1.1.1.1.1.1 * p.1.1.1.1.1.2 + p.1.1.2 / (p.1.1.1.1.1.2 + 2)) 0)
        (p.1.2.getD (p.1.1.1.1.1.1 * p.1.1.1.1.1.1 +
          p.1.1.2 / (p.1.1.1.1.1.2 + 2) * p.1.1.1.1.1.2 +
          (p.1.1.2 % (p.1.1.1.1.1.2 + 2) - 1)) 0)) :=
    (haI.prodMk hbI).comp computableInPolyTime_extGcdCoeffB
  have hpZ := pnatZ (pdivB haI hgI)
  have hqZ := pnatZ (pdivB hbI hgI)
  have hoff := psubU hidx hrrI
  have hkW := pdivU hoff hnI
  have hcolW := pmodU hoff hnI
  have hvkW := pnatZ (pgetD hstI (paddU hrrnI hkW))
  have hstIdxZ := pnatZ (pgetD hstI hidx)
  have hWnew := pmodNatD (paddZ (pmulZ (pnegZ hqZ) hvkW) (pmulZ hpZ hstIdxZ)) hDI
  have hWblock := pite (peqU hcolW hcI) (pite (pleU hkW hiI) (pconst 0) hWnew) (pgetD hstI hidx)
  have hkV := psubU hidx hrrnI
  have hWkcZ := pnatZ (pgetD hstI (paddU (paddU hrrI (pmulU hkV hnI)) hcI))
  have hVnew := pmodNatD (paddZ (pmulZ hαI hstIdxZ) (pmulZ hβI hWkcZ)) hDI
  have hVblock := pite (pltU hkV hiI) (pconst 0) (pite (peqU hkV hiI) hgI hVnew)
  have hbrMid := computableInPolyTime_build_binNatList htot
    (pite (pltU hidx hrrI) (pgetD hstI hidx) (pite (pltU hidx hrrnI) hWblock hVblock))
  have hbrLast := computableInPolyTime_build_binNatList htot
    (pite (pltU hidx hrrI)
      (pite (peqU (pmodU hidx hrI) hiI)
        (pgetD hstI (paddU hrrnI (pdivU hidx hrI)))
        (pgetD hstI hidx))
      (pgetD hstI hidx))
  have hfull := pite (peqB hD (pconst 0)) hst
    (pite (peqU hsub (pconst 0)) hbr0
      (pite (pleU hsub hn) (pite (peqB hg (pconst 0)) hst hbrMid) hbrLast))
  exact hfull.of_eq fun _ ↦ rfl

/-- Full modulo-`D` column lower-triangularization `modTriangRun` is computable in deterministic
polynomial time on unary dimensions `(r, n)`, binary modulus `D`, and binary-encoded list `aEnc`. -/
theorem computableInPolyTime_modTriangRun :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNat)
        encodeBinaryNatList)
      encodeBinaryNatList
      (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ modTriangRun p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNat) encodeBinaryNatList
  have hr : ComputableInPolyTime enc unaryUnit (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hn : ComputableInPolyTime enc unaryUnit (fun p : ((ℕ × ℕ) × ℕ) × List ℕ ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hbound := pmulU hr (paddU hn (pconst 2))
  refine computableInPolyTime_iterate_natList hbound computableInPolyTime_modTriangInit
    computableInPolyTime_modTriangStep
    (Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 6 * Polynomial.X ^ 2 +
      Polynomial.C 2 * Polynomial.X) fun ⟨⟨⟨r, n⟩, D⟩, aEnc⟩ j _ ↦ ?_
  obtain ⟨hlen, hmem⟩ := modTriangIter_length_and_le r n D aEnc j
  have hboundEnc := length_encodeBinaryNatList_le_of_forall_le
    (modTriangIter r n D aEnc j) D hmem
  change (encodeBinaryNatList (modTriangIter r n D aEnc j)).length ≤ _
  rw [hlen] at hboundEnc
  set L := (enc (((r, n), D), aEnc)).length
  have hL : L = r + n + (encodeBinaryNat D).length + (encodeBinaryNatList aEnc).length := by
    simp [L, enc, length_encodeProdList, length_unaryUnit]; omega
  have h1 : r * r + r * n + r ≤ 2 * L ^ 2 + L := by nlinarith
  have h2 : 2 * (encodeBinaryNat D).length + 2 ≤ 2 * L + 2 := by omega
  have h3 : (r * r + r * n + r) * (2 * (encodeBinaryNat D).length + 2) ≤
      (2 * L ^ 2 + L) * (2 * L + 2) := Nat.mul_le_mul h1 h2
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X]
  nlinarith

/-! ### 2. Executable Modulo-`D` Forward Substitution -/

/-- Initial state `[1, u_0, ..., u_{r-1}]` for executable modulo-`D` forward substitution, reducing
each right-hand-side coordinate modulo `D`. -/
def modForwardInit (r D : ℕ) (bEnc : List ℕ) : List ℕ :=
  1 :: (List.range r).map fun k ↦ modNatD (natCodeToInt (bEnc.getD k 0)) D

/-- Single step `i` of executable modulo-`D` forward substitution on `[ok, u_0, ..., u_{r-1}]`.
When `D = 0`, returns `st` unchanged. Otherwise, checks `ok ≠ 0`, `T[i, i] ≠ 0`, and
`T[i, i] ∣ u[i]`, setting `ok' := 0` on failure or eliminating coordinate `i` and reducing rows
`> i` modulo `D`. -/
def modForwardStep (r D : ℕ) (tList : List ℕ) (i : ℕ) (st : List ℕ) : List ℕ :=
  if D = 0 then st
  else
    let ok := st.getD 0 0
    let diag := tList.getD (i * r + i) 0
    let ui := st.getD (1 + i) 0
    if ok = 0 ∨ diag = 0 ∨ ui % diag ≠ 0 then
      0 :: (List.range r).map fun k ↦ st.getD (1 + k) 0
    else
      let q := ui / diag
      1 :: (List.range r).map fun k ↦
        if k ≤ i then 0
        else modNatD ((st.getD (1 + k) 0 : ℤ) - (q : ℤ) * (tList.getD (k * r + i) 0 : ℤ)) D

/-- Full `r`-step run of executable modulo-`D` forward substitution. -/
def modForwardRun (r D : ℕ) (tList bEnc : List ℕ) : List ℕ :=
  iterNatList
    (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦
      modForwardStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
    (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ modForwardInit p.1.1.1 p.1.1.2 p.2)
    (((r, D), tList), bEnc) r

/-- Boolean acceptance output of executable modulo-`D` forward substitution (`ok = 1`). -/
def modForwardAccepts (r D : ℕ) (tList bEnc : List ℕ) : Bool :=
  decide ((modForwardRun r D tList bEnc).getD 0 0 = 1)

private def modForwardIter (r D : ℕ) (tList bEnc : List ℕ) (s : ℕ) : List ℕ :=
  iterNatList
    (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦
      modForwardStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
    (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ modForwardInit p.1.1.1 p.1.1.2 p.2)
    (((r, D), tList), bEnc) s

private lemma modForwardIter_zero (r D : ℕ) (tList bEnc : List ℕ) :
    modForwardIter r D tList bEnc 0 = modForwardInit r D bEnc :=
  iterNatList_zero _ _ _

private lemma modForwardIter_succ (r D : ℕ) (tList bEnc : List ℕ) (s : ℕ) :
    modForwardIter r D tList bEnc (s + 1) =
      modForwardStep r D tList s (modForwardIter r D tList bEnc s) :=
  iterNatList_succ _ _ _ _

private lemma modForwardIter_length_and_le (r D : ℕ) (tList bEnc : List ℕ) (s : ℕ) :
    (modForwardIter r D tList bEnc s).length = 1 + r ∧
    ∀ x ∈ modForwardIter r D tList bEnc s, x ≤ max 1 D := by
  induction s with
  | zero =>
    rw [modForwardIter_zero]
    refine ⟨by simp [modForwardInit]; omega, fun x hx ↦ ?_⟩
    simp only [modForwardInit, List.mem_cons, List.mem_map, List.mem_range] at hx
    rcases hx with rfl | ⟨k, _, rfl⟩
    · exact le_max_left 1 D
    · exact le_trans (modNatD_le _ D) (le_max_right 1 D)
  | succ s ih =>
    rw [modForwardIter_succ]
    unfold modForwardStep
    dsimp only
    by_cases hD : D = 0
    · subst hD; simp only [↓reduceIte]; exact ⟨ih.1, ih.2⟩
    · simp only [hD, ↓reduceIte]
      split_ifs
      · refine ⟨by simp; omega, fun x hx ↦ ?_⟩
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | ⟨k, _, rfl⟩
        · exact Nat.zero_le _
        · exact getD_le_of_forall_mem_le ih.2 (1 + k)
      · refine ⟨by simp; omega, fun x hx ↦ ?_⟩
        simp only [List.mem_cons, List.mem_map, List.mem_range] at hx
        rcases hx with rfl | ⟨k, _, rfl⟩
        · exact le_max_left 1 D
        · split_ifs
          · exact Nat.zero_le _
          · exact le_trans (modNatD_le _ D) (le_max_right 1 D)

/-- The initial state of `modForwardInit` has length `r + 1`. -/
@[simp]
theorem length_modForwardInit (r D : ℕ) (bEnc : List ℕ) :
    (modForwardInit r D bEnc).length = r + 1 := by
  simp [modForwardInit]

/-- When the modulus is `0`, `modForwardStep` leaves the state unchanged. -/
@[simp]
theorem modForwardStep_zero_modulus (r : ℕ) (tList : List ℕ) (i : ℕ) (st : List ℕ) :
    modForwardStep r 0 tList i st = st := by
  simp [modForwardStep]

/-- The final state of `modForwardRun` has length `r + 1`. -/
@[simp]
theorem length_modForwardRun (r D : ℕ) (tList bEnc : List ℕ) :
    (modForwardRun r D tList bEnc).length = r + 1 := by
  have h := (modForwardIter_length_and_le r D tList bEnc r).1
  simpa [modForwardRun, modForwardIter, Nat.add_comm] using h

/-- Soundness and completeness of executable modulo-`D` forward substitution: for any positive
modulus `D`, lower-triangular matrix `T` with positive diagonal entries and `D • e_k ∈ suffixColSpan
T 0`, and zigzag-encoded right-hand side `b`, `modForwardAccepts r D tList bEnc = true` if and only
if `b ∈ suffixColSpan T 0`. -/
theorem modForwardAccepts_eq_true_iff {r D : ℕ} (hD : 0 < D)
    (T : Matrix (Fin r) (Fin r) ℤ) (tList bEnc : List ℕ) (b : Fin r → ℤ)
    (hT : ∀ k j : Fin r, (tList.getD (k.val * r + j.val) 0 : ℤ) = T k j)
    (hlow : ∀ k j : Fin r, k < j → T k j = 0)
    (hdiag : ∀ j : Fin r, 0 < T j j)
    (hbasis : ∀ k : Fin r, (D : ℤ) • Pi.single k 1 ∈ PaperLib.Matrix.suffixColSpan T 0)
    (hbEnc : ∀ k : Fin r, natCodeToInt (bEnc.getD k.val 0) = b k) :
    modForwardAccepts r D tList bEnc = true ↔ b ∈ PaperLib.Matrix.suffixColSpan T 0 := by
  have hbasis' : ∀ k : Fin r, Pi.single k (D : ℤ) ∈ PaperLib.Matrix.suffixColSpan T 0 := fun k ↦ by
    rw [← single_int_eq_smul D k]; exact hbasis k
  have hD0 : D ≠ 0 := Nat.ne_of_gt hD
  let uOf : List ℕ → Fin r → ℤ := fun st k ↦ (st.getD (1 + k.val) 0 : ℤ)
  have hinv : ∀ s ≤ r,
      let st := modForwardIter r D tList bEnc s
      (st.getD 0 0 = 0 ∨ st.getD 0 0 = 1) ∧
      (st.getD 0 0 = 1 → ∀ a : Fin r, a.val < s → uOf st a = 0) ∧
      (b ∈ PaperLib.Matrix.suffixColSpan T 0 ↔
        st.getD 0 0 = 1 ∧ uOf st ∈ PaperLib.Matrix.suffixColSpan T s) := by
    intro s
    induction s with
    | zero =>
      intro _
      rw [modForwardIter_zero]
      have hu0 : uOf (modForwardInit r D bEnc) = fun k : Fin r ↦ b k % (D : ℤ) := funext fun k ↦ by
        simp only [uOf, modForwardInit, getD_cons_one_add, getD_map_range _ k.isLt, hbEnc k,
          intCast_modNatD_of_pos _ hD]
      refine ⟨Or.inr rfl, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), ?_⟩
      rw [hu0]
      simp only [modForwardInit, List.getD_cons_zero, true_and]
      exact PaperLib.Matrix.mem_suffixColSpan_zero_iff_mod T D hbasis' b
    | succ i ih =>
      intro his
      have hi : i < r := his
      let fi : Fin r := ⟨i, hi⟩
      obtain ⟨hok_i, hzero_i, hiff_i⟩ := ih (Nat.le_of_succ_le his)
      set st := modForwardIter r D tList bEnc i
      set st' := modForwardStep r D tList i st
      rw [modForwardIter_succ]
      change (st'.getD 0 0 = 0 ∨ st'.getD 0 0 = 1) ∧
        (st'.getD 0 0 = 1 → ∀ a : Fin r, a.val < i + 1 → uOf st' a = 0) ∧
        (b ∈ PaperLib.Matrix.suffixColSpan T 0 ↔
          st'.getD 0 0 = 1 ∧ uOf st' ∈ PaperLib.Matrix.suffixColSpan T (i + 1))
      set diag := tList.getD (i * r + i) 0
      set ui := st.getD (1 + i) 0
      have hdiagZ : (diag : ℤ) = T fi fi := hT fi fi
      have hdiag_ne : diag ≠ 0 := Nat.ne_of_gt (Int.natCast_pos.mp (hdiagZ.symm ▸ hdiag fi))
      rcases hok_i with hok0 | hok1
      · have hst'_val : st' = 0 :: (List.range r).map fun k ↦ st.getD (1 + k) 0 := by
          simp only [st', modForwardStep, hD0, ↓reduceIte, hok0, true_or]
        rw [hst'_val]
        refine ⟨Or.inl rfl, fun h ↦ by simp at h, ?_⟩
        rw [hiff_i, hok0]; simp
      · have hstep_iff := PaperLib.Matrix.mem_suffixColSpan_step_iff T D hlow hdiag hbasis' fi
          (uOf st) (fun a ha ↦ hzero_i hok1 a ha)
        dsimp only [fi] at hstep_iff
        have hdvd_iff : T fi fi ∣ uOf st fi ↔ ui % diag = 0 := by
          rw [← hdiagZ]
          change ((diag : ℤ) ∣ (ui : ℤ)) ↔ ui % diag = 0
          rw [Int.ofNat_dvd, Nat.dvd_iff_mod_eq_zero]
        by_cases hrem : ui % diag = 0
        · have hdvd : T fi fi ∣ uOf st fi := hdvd_iff.mpr hrem
          have hcond : ¬ (st.getD 0 0 = 0 ∨ diag = 0 ∨ ui % diag ≠ 0) := by
            rw [hok1]; intro h; rcases h with h | h | h <;> contradiction
          have hst'_val : st' = 1 :: (List.range r).map fun k ↦
              if k ≤ i then 0
              else modNatD
                ((st.getD (1 + k) 0 : ℤ) - ((ui / diag : ℕ) : ℤ) * (tList.getD (k * r + i) 0 : ℤ))
                D := by
            simp only [st', modForwardStep, hD0, ↓reduceIte]
            exact ite_eq_right_iff.mpr fun h ↦ absurd h hcond
          have hu' : uOf st' = fun a : Fin r ↦
              if a ≤ fi then 0 else (uOf st a - (uOf st fi / T fi fi) * T a fi) % (D : ℤ) := by
            ext a
            simp only [uOf, hst'_val, getD_cons_one_add, getD_map_range _ a.isLt]
            by_cases ha : a.val ≤ i
            · have haf : a ≤ fi := ha; simp [ha, haf]
            · have haf : ¬ (a ≤ fi) := ha
              simp only [ha, haf, ↓reduceIte, intCast_modNatD_of_pos _ hD]
              rw [hT a fi, ← hdiagZ]
              change ((st.getD (1 + a.val) 0 : ℤ) - ((ui / diag : ℕ) : ℤ) * T a fi) % (D : ℤ) =
                ((st.getD (1 + a.val) 0 : ℤ) - (ui : ℤ) / (diag : ℤ) * T a fi) % (D : ℤ)
              rw [Int.natCast_ediv]
          have hok' : st'.getD 0 0 = 1 := by simp [hst'_val]
          refine ⟨Or.inr hok', fun _ a ha ↦ by
            rw [hu']; simp [show a ≤ fi from Nat.le_of_lt_succ ha], ?_⟩
          rw [hiff_i, hok1, hok', hu']
          simp only [true_and]
          rw [hstep_iff]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨hdvd, h⟩⟩
        · have hndvd : ¬ (T fi fi ∣ uOf st fi) := fun h ↦ hrem (hdvd_iff.mp h)
          have hcond : st.getD 0 0 = 0 ∨ diag = 0 ∨ ui % diag ≠ 0 := Or.inr (Or.inr hrem)
          have hst'_val : st' = 0 :: (List.range r).map fun k ↦ st.getD (1 + k) 0 := by
            simp only [st', modForwardStep, hD0, ↓reduceIte]
            exact ite_eq_left_iff.mpr fun h ↦ absurd hcond h
          rw [hst'_val]
          refine ⟨Or.inl rfl, fun h ↦ by simp at h, ?_⟩
          rw [hiff_i, hok1]
          simp only [true_and, List.getD_cons_zero, zero_ne_one, false_and, iff_false]
          rw [hstep_iff]
          exact fun h ↦ hndvd h.1
  obtain ⟨_, hzero_r, hiff_r⟩ := hinv r le_rfl
  change decide ((modForwardIter r D tList bEnc r).getD 0 0 = 1) = true ↔
    b ∈ PaperLib.Matrix.suffixColSpan T 0
  rw [decide_eq_true_eq, hiff_r]
  exact ⟨fun h1 ↦ ⟨h1, PaperLib.Matrix.mem_suffixColSpan_of_eq_zero T r
    (funext fun a ↦ hzero_r h1 a a.isLt)⟩, fun h ↦ h.1⟩

/-! #### Polynomial-Time Complexity of `modForwardAccepts` -/

private lemma computableInPolyTime_modForwardInit :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNatList)
        encodeBinaryNatList)
      encodeBinaryNatList
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ modForwardInit p.1.1.1 p.1.1.2 p.2) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNatList)
    encodeBinaryNatList
  have hr : ComputableInPolyTime enc unaryUnit
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  let encI := encodeProdList enc unaryUnit
  have hDI : ComputableInPolyTime encI encodeBinaryNat
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ ↦ q.1.1.1.2) :=
    pfst.comp ((pfst.comp pfst).comp psnd)
  have hbI : ComputableInPolyTime encI encodeBinaryNatList
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hkI : ComputableInPolyTime encI unaryUnit
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ ↦ q.2) := psnd
  exact pconsNat (pconst 1)
    (computableInPolyTime_build_binNatList hr
      (pmodNatD ((pgetD hbI hkI).comp computableInPolyTime_natCodeToInt) hDI))

private lemma computableInPolyTime_modForwardStep :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList
          (encodeProdList
            (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNatList)
            encodeBinaryNatList)
          unaryUnit)
        encodeBinaryNatList)
      encodeBinaryNatList
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦
        modForwardStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2) := by
  let encA := encodeProdList
    (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNatList)
    encodeBinaryNatList
  let enc := encodeProdList (encodeProdList encA unaryUnit) encodeBinaryNatList
  let encI := encodeProdList enc unaryUnit
  have hr : ComputableInPolyTime enc unaryUnit
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1.1.1) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp pfst
  have hD : ComputableInPolyTime enc encodeBinaryNat
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1.1.2) :=
    (((pfst.comp pfst).comp pfst).comp pfst).comp psnd
  have htList : ComputableInPolyTime enc encodeBinaryNatList
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have hi : ComputableInPolyTime enc unaryUnit
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime enc encodeBinaryNatList
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦ q.2) := psnd
  have hok := pgetD hst (pconst 0)
  have hdiag := pgetD htList (paddU (pmulU hi hr) hi)
  have hui := pgetD hst (paddU (pconst 1) hi)
  have hremNe := (peqB (pmodB hui hdiag) (pconst 0)).not
  have hfailCond : ComputableInPolyTime enc encodeBool
      (fun q : ((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ ↦
        decide (q.2.getD 0 0 = 0 ∨ q.1.1.1.2.getD (q.1.2 * q.1.1.1.1.1 + q.1.2) 0 = 0 ∨
          q.2.getD (1 + q.1.2) 0 % q.1.1.1.2.getD (q.1.2 * q.1.1.1.1.1 + q.1.2) 0 ≠ 0)) :=
    ((peqB hok (pconst 0)).or ((peqB hdiag (pconst 0)).or hremNe)).of_eq
      fun q ↦ by
        set a := q.2.getD 0 0
        set b := q.1.1.1.2.getD (q.1.2 * q.1.1.1.1.1 + q.1.2) 0
        set c := q.2.getD (1 + q.1.2) 0
        cases h1 : decide (a = 0) <;> cases h2 : decide (b = 0) <;>
          cases h3 : decide (c % b = 0) <;> simp_all
  have hrI := pfst (ea := enc) (eb := unaryUnit) |>.comp hr
  have hDI := pfst (ea := enc) (eb := unaryUnit) |>.comp hD
  have htI := pfst (ea := enc) (eb := unaryUnit) |>.comp htList
  have hiI := pfst (ea := enc) (eb := unaryUnit) |>.comp hi
  have hstI := pfst (ea := enc) (eb := unaryUnit) |>.comp hst
  have hqZ := pnatZ (pdivB (pfst (ea := enc) (eb := unaryUnit) |>.comp hui)
    (pfst (ea := enc) (eb := unaryUnit) |>.comp hdiag))
  have hkI : ComputableInPolyTime encI unaryUnit
      (fun p : (((((ℕ × ℕ) × List ℕ) × List ℕ) × ℕ) × List ℕ) × ℕ ↦ p.2) := psnd
  have hst1k := pgetD hstI (paddU (pconst 1) hkI)
  have hfail := pconsNat (pconst 0) (computableInPolyTime_build_binNatList hr hst1k)
  have hTkiZ := pnatZ (pgetD htI (paddU (pmulU hkI hrI) hiI))
  have hukNew := pmodNatD (psubZ (pnatZ hst1k) (pmulZ hqZ hTkiZ)) hDI
  have hsucc := pconsNat (pconst 1)
    (computableInPolyTime_build_binNatList hr (pite (pleU hkI hiI) (pconst 0) hukNew))
  exact (pite (peqB hD (pconst 0)) hst (pite hfailCond hfail hsucc)).of_eq fun _ ↦ rfl

/-- Executable modulo-`D` forward substitution `modForwardAccepts` is computable in deterministic
polynomial time on unary `r`, binary `D`, and binary-encoded lists `tList` and `bEnc`. -/
theorem computableInPolyTime_modForwardAccepts :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNatList)
        encodeBinaryNatList)
      encodeBool
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ modForwardAccepts p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc := encodeProdList
    (encodeProdList (encodeProdList unaryUnit encodeBinaryNat) encodeBinaryNatList)
    encodeBinaryNatList
  have hr : ComputableInPolyTime enc unaryUnit
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  have hrun : ComputableInPolyTime enc encodeBinaryNatList
      (fun p : ((ℕ × ℕ) × List ℕ) × List ℕ ↦ modForwardRun p.1.1.1 p.1.1.2 p.1.2 p.2) := by
    refine computableInPolyTime_iterate_natList hr computableInPolyTime_modForwardInit
      computableInPolyTime_modForwardStep
      (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 6 * Polynomial.X + Polynomial.C 4)
      fun ⟨⟨⟨r, D⟩, tList⟩, bEnc⟩ j _ ↦ ?_
    obtain ⟨hlen, hmem⟩ := modForwardIter_length_and_le r D tList bEnc j
    have hboundEnc := length_encodeBinaryNatList_le_of_forall_le
      (modForwardIter r D tList bEnc j) (max 1 D) hmem
    change (encodeBinaryNatList (modForwardIter r D tList bEnc j)).length ≤ _
    rw [hlen] at hboundEnc
    have hmaxLen : (encodeBinaryNat (max 1 D)).length ≤ (encodeBinaryNat D).length + 1 := by
      have h1 : (encodeBinaryNat 1).length ≤ 1 :=
        length_encodeBinaryNat_le_of_lt_two_pow 1 1 (by omega)
      rcases le_total 1 D with hle | hle
      · rw [max_eq_right hle]; omega
      · rw [max_eq_left hle]; omega
    set L := (enc (((r, D), tList), bEnc)).length
    have hL : L = r + (encodeBinaryNat D).length + (encodeBinaryNatList tList).length +
        (encodeBinaryNatList bEnc).length := by
      simp [L, enc, length_encodeProdList, length_unaryUnit]; omega
    have h1 : 1 + r ≤ L + 1 := by omega
    have h2 : 2 * (encodeBinaryNat (max 1 D)).length + 2 ≤ 2 * L + 4 := by omega
    have h3 : (1 + r) * (2 * (encodeBinaryNat (max 1 D)).length + 2) ≤ (L + 1) * (2 * L + 4) :=
      Nat.mul_le_mul h1 h2
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    nlinarith
  exact peqB (pgetD hrun (pconst 0)) (pconst 1)

end PaperLib.Computability

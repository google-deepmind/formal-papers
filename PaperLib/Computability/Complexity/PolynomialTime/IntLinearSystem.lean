module

public import PaperLib.Computability.Complexity.PolynomialTime.BareissElimination
public import PaperLib.Computability.Complexity.PolynomialTime.ModularTriangular

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Tactic.FinCases

/-!
# Polynomial-Time Feasibility of Integer Linear Systems

Combines fraction-free Bareiss elimination
(`PaperLib.Computability.Complexity.PolynomialTime.BareissElimination`) with modulo-determinant
lower-triangularization and forward substitution
(`PaperLib.Computability.Complexity.PolynomialTime.ModularTriangular`) to prove under standard Lean
axioms that exact integer linear feasibility (`∃ x : Fin n → ℤ, A *ᵥ x = b`) for binary-encoded
integer matrices `A : Matrix (Fin m) (Fin n) ℤ` and vectors `b : Fin m → ℤ` is decidable in
deterministic polynomial time (`ComputableInPolyTime`).

## Main definitions

- `PaperLib.Computability.intLinearSystemFeasible`: deterministic Boolean feasibility decider for
  flattened zigzag-encoded integer linear systems `[A | b]`.

## Main results

- `PaperLib.Computability.intLinearSystemFeasible_eq_true_iff`: exact soundness and completeness of
  `intLinearSystemFeasible` on `encodeAugMatrix A b` for every `m n : ℕ`,
  `A : Matrix (Fin m) (Fin n) ℤ`, and `b : Fin m → ℤ`.
- `PaperLib.Computability.computableInPolyTime_intLinearSystemFeasible`: deterministic
  polynomial-time computability of `intLinearSystemFeasible` on unary dimensions `(m, n)` paired
  with `encodeBinaryNatList`-encoded augmented matrices.

## References

- E. H. Bareiss, *Sylvester's identity and multistep integer-preserving Gaussian elimination*,
  Math. Comp. 22 (1968), 565–578, doi:10.1090/S0025-5718-1968-0226829-0.
- R. Kannan and A. Bachem, *Polynomial algorithms for computing the Smith and Hermite normal forms
  of an integer matrix*, SIAM J. Comput. 8 (1979), no. 4, 499–507, doi:10.1137/0208040.
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986, Chapter 5,
  ISBN 978-0-471-90854-8.
- P. D. Domich, R. Kannan, and L. E. Trotter Jr., *Hermite normal form computation using modulo
  determinant arithmetic*, Math. Oper. Res. 12 (1987), no. 1, 50–59, doi:10.1287/moor.12.1.50.
- C. S. Iliopoulos, *Worst-case complexity bounds on algorithms for computing the canonical
  structure of finite abelian groups and the Hermite and Smith normal forms of an integer matrix*,
  SIAM J. Comput. 18 (1989), no. 4, 658–669, doi:10.1137/0218045.
* Demian Banakh, Lorenzo Ciardo, Marcin Kozik, Jan Tułowiecki, *Classical Simulation of Quantum
  CSP Strategies*, arXiv:2503.23206 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Computability

open _root_.Computability
open scoped _root_.Matrix

/-! ### Section 1: Combined Integer Linear Feasibility Decider -/

/-- Deterministic Boolean decision procedure for integer linear system feasibility
`∃ x : Fin n → ℤ, A *ᵥ x = b` on a flattened zigzag-encoded `m × (n + 1)` augmented matrix `aug`:
runs fraction-free Bareiss elimination, checks rational consistency, extracts the leading
full-row-rank block and determinant modulus `D = |d|`, computes a modulo-`D` lower-triangular
lattice basis, and tests right-hand-side membership via modulo-`D` forward substitution. -/
def intLinearSystemFeasible (m n : ℕ) (aug : List ℕ) : Bool :=
  let s := bareissRun m n aug
  if bareissConsistent m n s then
    let r := min (bareissRank s) m
    let D := (bareissDet s).natAbs
    let topA := bareissTopA m n s
    let topB := bareissTopB m n s
    let tList := modTriangExtractT r (modTriangRun r n D topA)
    modForwardAccepts r D tList topB
  else
    false

/-! ### Section 2: Exact Soundness and Completeness -/

/-- Exact soundness and completeness of `intLinearSystemFeasible`: for every `m n : ℕ`,
`A : Matrix (Fin m) (Fin n) ℤ`, and `b : Fin m → ℤ`, `intLinearSystemFeasible m n
(encodeAugMatrix A b) = true` holds if and only if `A *ᵥ x = b` admits an integer solution
`x : Fin n → ℤ`. -/
theorem intLinearSystemFeasible_eq_true_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ)
    (b : Fin m → ℤ) :
    intLinearSystemFeasible m n (encodeAugMatrix A b) = true ↔
      ∃ x : Fin n → ℤ, A *ᵥ x = b := by
  dsimp only [intLinearSystemFeasible]
  rcases bareissRun_spec A b with
    ⟨σ, τ, hr_m, hr_n, hd_eq, hd_ne, htopA_enc, htopB_enc, hfalse, htrue⟩
  set s := bareissRun m n (encodeAugMatrix A b)
  set r := bareissRank s
  have hmin : min r m = r := Nat.min_eq_left hr_m
  cases hcons : bareissConsistent m n s with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, false_iff]
    exact hfalse hcons
  | true =>
    simp only [↓reduceIte, hmin]
    set D : ℕ := (bareissDet s).natAbs
    have hD : 0 < D := Int.natAbs_pos.mpr hd_ne
    set topA : Matrix (Fin r) (Fin n) ℤ :=
      (A.submatrix σ τ).submatrix (fun k : Fin r ↦ ⟨k.val, lt_of_lt_of_le k.isLt hr_m⟩) id
    set topB : Fin r → ℤ := fun k ↦ (b ∘ σ) ⟨k.val, lt_of_lt_of_le k.isLt hr_m⟩
    set tList := modTriangExtractT r (modTriangRun r n D (bareissTopA m n s))
    set T : Matrix (Fin r) (Fin r) ℤ :=
      Matrix.of fun k j ↦ (tList.getD (k.val * r + j.val) 0 : ℤ)
    obtain ⟨hlow, hdiag, _, hspan, hbasis⟩ :=
      modTriangRun_spec hD topA (bareissTopA m n s) htopA_enc
    have hT_entry : ∀ k j : Fin r, (tList.getD (k.val * r + j.val) 0 : ℤ) = T k j :=
      fun _ _ ↦ rfl
    have hfwd := modForwardAccepts_eq_true_iff hD T tList (bareissTopB m n s) topB
      hT_entry hlow (fun j ↦ (hdiag j).1) hbasis htopB_enc
    rw [hfwd, hspan topB, htrue hcons, PaperLib.Matrix.exists_int_mulVec_iff_mod_det topA topB hr_n]
    have hD_det :
        (topA.submatrix id (fun k : Fin r ↦ ⟨k.val, lt_of_lt_of_le k.isLt hr_n⟩)).det.natAbs = D :=
      congrArg Int.natAbs hd_eq.symm
    rw [hD_det]

/-! ### Section 3: Deterministic Polynomial-Time Computability -/

/-- `intLinearSystemFeasible` is computable in deterministic polynomial time on unary dimensions
`(m, n)` paired with a binary-encoded integer list `aug`. -/
theorem computableInPolyTime_intLinearSystemFeasible :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit unaryUnit) encodeBinaryNatList) encodeBool
      (fun p : (ℕ × ℕ) × List ℕ ↦ intLinearSystemFeasible p.1.1 p.1.2 p.2) := by
  let encMN := encodeProdList unaryUnit unaryUnit
  let encIn := encodeProdList encMN encodeBinaryNatList
  have hmn : ComputableInPolyTime encIn encMN Prod.fst :=
    computableInPolyTime_fst encMN encodeBinaryNatList
  have hn : ComputableInPolyTime encIn unaryUnit (fun p : (ℕ × ℕ) × List ℕ ↦ p.1.2) :=
    hmn.comp (computableInPolyTime_snd unaryUnit unaryUnit)
  have hs : ComputableInPolyTime encIn encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissRun p.1.1 p.1.2 p.2) :=
    computableInPolyTime_bareissRun
  have hpair : ComputableInPolyTime encIn encIn
      (fun p : (ℕ × ℕ) × List ℕ ↦ (p.1, bareissRun p.1.1 p.1.2 p.2)) :=
    hmn.prodMk hs
  have hcons : ComputableInPolyTime encIn encodeBool
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissConsistent p.1.1 p.1.2 (bareissRun p.1.1 p.1.2 p.2)) :=
    hpair.comp computableInPolyTime_bareissConsistent
  have hr : ComputableInPolyTime encIn unaryUnit
      (fun p : (ℕ × ℕ) × List ℕ ↦ min (bareissRank (bareissRun p.1.1 p.1.2 p.2)) p.1.1) :=
    hpair.comp computableInPolyTime_bareissRank_unary
  have hD : ComputableInPolyTime encIn encodeBinaryNat
      (fun p : (ℕ × ℕ) × List ℕ ↦ (bareissDet (bareissRun p.1.1 p.1.2 p.2)).natAbs) :=
    hs.comp computableInPolyTime_bareissDetAbs
  have htopA : ComputableInPolyTime encIn encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissTopA p.1.1 p.1.2 (bareissRun p.1.1 p.1.2 p.2)) :=
    hpair.comp computableInPolyTime_bareissTopA
  have htopB : ComputableInPolyTime encIn encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦ bareissTopB p.1.1 p.1.2 (bareissRun p.1.1 p.1.2 p.2)) :=
    hpair.comp computableInPolyTime_bareissTopB
  have htriRun : ComputableInPolyTime encIn encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦
        let s := bareissRun p.1.1 p.1.2 p.2
        modTriangRun (min (bareissRank s) p.1.1) p.1.2 (bareissDet s).natAbs
          (bareissTopA p.1.1 p.1.2 s)) :=
    (((hr.prodMk hn).prodMk hD).prodMk htopA).comp computableInPolyTime_modTriangRun
  have htList : ComputableInPolyTime encIn encodeBinaryNatList
      (fun p : (ℕ × ℕ) × List ℕ ↦
        let s := bareissRun p.1.1 p.1.2 p.2
        let r := min (bareissRank s) p.1.1
        modTriangExtractT r
          (modTriangRun r p.1.2 (bareissDet s).natAbs (bareissTopA p.1.1 p.1.2 s))) :=
    (hr.prodMk htriRun).comp computableInPolyTime_modTriangExtractT
  have hfwd : ComputableInPolyTime encIn encodeBool
      (fun p : (ℕ × ℕ) × List ℕ ↦
        let s := bareissRun p.1.1 p.1.2 p.2
        let r := min (bareissRank s) p.1.1
        let D := (bareissDet s).natAbs
        modForwardAccepts r D
          (modTriangExtractT r (modTriangRun r p.1.2 D (bareissTopA p.1.1 p.1.2 s)))
          (bareissTopB p.1.1 p.1.2 s)) :=
    (((hr.prodMk hD).prodMk htList).prodMk htopB).comp computableInPolyTime_modForwardAccepts
  exact (ComputableInPolyTime.ite hcons hfwd
    (computableInPolyTime_const encIn encodeBool false)).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-! ### Section 4: Private Non-Vacuity and Integrality-Gap Witnesses -/

private example :
    intLinearSystemFeasible 2 3
      (encodeAugMatrix (Matrix.of fun (i : Fin 2) (j : Fin 3) ↦
        match i.val, j.val with
        | 0, 0 => (2 : ℤ) | 0, 1 => 0 | 0, 2 => 3
        | 1, 0 => 0 | 1, 1 => 2 | _, _ => 1)
      (fun i : Fin 2 ↦ if i.val = 0 then (5 : ℤ) else 7)) = true := by
  rw [intLinearSystemFeasible_eq_true_iff]
  refine ⟨fun j : Fin 3 ↦ match j.val with | 0 => -2 | 1 => 2 | _ => 3, ?_⟩
  ext i
  fin_cases i <;> decide

private example :
    intLinearSystemFeasible 1 2
      (encodeAugMatrix (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦
        if j.val = 0 then (2 : ℤ) else 4)
      (fun _ : Fin 1 ↦ (3 : ℤ))) = false := by
  rw [Bool.eq_false_iff]
  intro h
  obtain ⟨x, hx⟩ := (intLinearSystemFeasible_eq_true_iff _ _).mp h
  have h0 := congrFun hx 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.val_zero,
    Fin.val_one, ↓reduceIte, one_ne_zero] at h0
  omega

end PaperLib.Computability

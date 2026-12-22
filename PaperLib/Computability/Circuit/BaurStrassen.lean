/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import PaperLib.Computability.Circuit.StraightLineProgram

/-!
# Baur–Strassen Reverse-Mode Automatic Differentiation for Straight-Line Programs

This module establishes the Baur–Strassen (1983) / Morgenstern (1985) reverse-mode automatic
differentiation theorem for division-free algebraic straight-line programs
(`Computability.StraightLineProgram`) over an arbitrary commutative ring `K`:

- Given a straight-line program `γ` of length `L` in `n` variables (`0 < n`) and any target node
  `out`, there exists an extended straight-line program `γ'` of length `L' ≤ 5 * L + 2` that
  preserves every node of `γ` and simultaneously computes all `n` formal partial derivatives
  `∂(γ.polyNodes out) / ∂xⱼ` (`j : Fin n`).
- More generally, given `m` target nodes `outs : Fin m → Fin (n + L)` (with `0 < n`), there exists
  an extended straight-line program `γ'` of length `L' ≤ L + 2 + 4 * m * L` preserving all nodes of
  `γ` and computing the entire `m × n` Jacobian matrix `∂(γ.polyNodes (outs i)) / ∂xⱼ`.
- Evaluating `γ'` at any point `x : Fin n → A` in any commutative `K`-algebra `A` recovers the
  evaluated partial derivatives `MvPolynomial.aeval x (MvPolynomial.pderiv j (γ.polyNodes _))`.

The proof implements reverse-mode adjoint propagation by induction on `γ`: each gate of `γ`
propagates its adjoint weight into its operand(s) in at most `4` arithmetic gates (`1` gate for
scalar addition or subtraction, `2` gates for scalar multiplication or binary addition/subtraction,
and `4` gates for binary multiplication), while preserving the weighted derivative sum invariant
`∑ k, Γ.polyNodes (w k) * MvPolynomial.pderiv j (γ.polyNodes k)`.

## Main results

- `Computability.StraightLineProgram.exists_reversePass`: core reverse-mode adjoint propagation
  invariant appending at most `4 * L` gates.
- `Computability.StraightLineProgram.exists_reversePass_of_node`: single-target reverse pass
  appending at most `4 * L` gates given precomputed `0` and `1` nodes.
- `Computability.StraightLineProgram.exists_reversePass_of_nodes`: multi-target reverse pass
  appending at most `4 * m * L` gates given precomputed `0` and `1` nodes.
- `Computability.StraightLineProgram.exists_slp_pderivs_of_node`: Baur–Strassen theorem for a
  designated node (`L' ≤ 5 * L + 2`).
- `Computability.StraightLineProgram.exists_slp_pderivs`: Baur–Strassen theorem for
  `ComputesPoly`.
- `Computability.StraightLineProgram.exists_slp_jacobian_of_nodes`: multi-output Jacobian
  Baur–Strassen theorem for a tuple of output nodes (`L' ≤ L + 2 + 4 * m * L`).
- `Computability.StraightLineProgram.exists_slp_jacobian`: multi-output Jacobian Baur–Strassen
  theorem for `ComputesFamily`.
- `Computability.StraightLineProgram.evalNodes_gradIdx_eq_aeval_pderiv`,
  `Computability.StraightLineProgram.evalNodes_jacIdx_eq_aeval_pderiv`,
  `Computability.StraightLineProgram.evalNodes_jacIdx_eq_eval_pderiv`: concrete evaluation
  corollaries in arbitrary commutative `K`-algebras `A` and in `K`.

## References

- W. Baur and V. Strassen, *The complexity of partial derivatives*, Theoretical Computer Science
  **22** (1983), 317–330, `doi:10.1016/0304-3975(83)90110-x`.
- J. Morgenstern, *How to compute fast a function and all its derivatives*, ACM SIGACT News
  **16** (1985), 60–62, `doi:10.1145/382242.382836`.
- P. Bürgisser, M. Clausen, and M. A. Shokrollahi, *Algebraic Complexity Theory*, Springer,
  Berlin, 1997, ISBN 3-540-60582-7.
- X. Chen, N. Kayal, and A. Wigderson, *Partial Derivatives in Arithmetic Complexity and Beyond*,
  Foundations and Trends in Theoretical Computer Science **6** (2010),
  `doi:10.1561/9781601984814`.
* Thi Xuan Vu, *Computing Polynomial Representation in Subrings of Multivariate Polynomial
  Rings*, arXiv:2504.21708 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

section PrivateHelpers

variable {K : Type*} [CommRing K]

/-! ### Partial Derivatives of Gate Instructions -/

private theorem pderiv_eval_scalarOp_add {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) K)
    (a : K) (p : Fin m) (j : Fin n) :
    MvPolynomial.pderiv j ((SLPInstr.scalarOp .add a p).eval v) =
      MvPolynomial.pderiv j (v p) := by
  simp [MvPolynomial.algebraMap_eq]

private theorem pderiv_eval_scalarOp_sub {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) K)
    (a : K) (p : Fin m) (j : Fin n) :
    MvPolynomial.pderiv j ((SLPInstr.scalarOp .sub a p).eval v) =
      -MvPolynomial.pderiv j (v p) := by
  simp [MvPolynomial.algebraMap_eq]

private theorem pderiv_eval_scalarOp_mul {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) K)
    (a : K) (p : Fin m) (j : Fin n) :
    MvPolynomial.pderiv j ((SLPInstr.scalarOp .mul a p).eval v) =
      MvPolynomial.C a * MvPolynomial.pderiv j (v p) := by
  simp [MvPolynomial.algebraMap_eq]

private theorem pderiv_eval_binaryOp_add {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) K)
    (p q : Fin m) (j : Fin n) :
    MvPolynomial.pderiv j ((SLPInstr.binaryOp (K := K) .add p q).eval v) =
      MvPolynomial.pderiv j (v p) + MvPolynomial.pderiv j (v q) := by
  simp

private theorem pderiv_eval_binaryOp_sub {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) K)
    (p q : Fin m) (j : Fin n) :
    MvPolynomial.pderiv j ((SLPInstr.binaryOp (K := K) .sub p q).eval v) =
      MvPolynomial.pderiv j (v p) - MvPolynomial.pderiv j (v q) := by
  simp

private theorem pderiv_eval_binaryOp_mul {n m : ℕ} (v : Fin m → MvPolynomial (Fin n) K)
    (p q : Fin m) (j : Fin n) :
    MvPolynomial.pderiv j ((SLPInstr.binaryOp (K := K) .mul p q).eval v) =
      MvPolynomial.pderiv j (v p) * v q + v p * MvPolynomial.pderiv j (v q) := by
  simp
  ring

/-! ### Atomic Single-Node Adjoint Weight Updates -/

private def addWeightProg {n L M : ℕ} (Γ : StraightLineProgram K n M)
    (w : Fin (n + L) → Fin (n + M)) (p : Fin (n + L)) (d : Fin (n + M)) :
    StraightLineProgram K n (M + 1) :=
  Γ.snoc (SLPInstr.binaryOp .add (w p) d)

private def subWeightProg {n L M : ℕ} (Γ : StraightLineProgram K n M)
    (w : Fin (n + L) → Fin (n + M)) (p : Fin (n + L)) (d : Fin (n + M)) :
    StraightLineProgram K n (M + 1) :=
  Γ.snoc (SLPInstr.binaryOp .sub (w p) d)

private def updateWeightMap {n L M : ℕ} (w : Fin (n + L) → Fin (n + M))
    (p : Fin (n + L)) : Fin (n + L) → Fin (n + (M + 1)) :=
  fun k ↦ if k = p then StraightLineProgram.lastIdx n M else ⟨(w k).val, by omega⟩

private theorem addWeightProg_polyNodes_castLE {n L M : ℕ} (Γ : StraightLineProgram K n M)
    (w : Fin (n + L) → Fin (n + M)) (p : Fin (n + L)) (d : Fin (n + M)) (k : Fin (n + M)) :
    (addWeightProg Γ w p d).polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k :=
  Γ.polyNodes_snoc_castLE _ k

private theorem subWeightProg_polyNodes_castLE {n L M : ℕ} (Γ : StraightLineProgram K n M)
    (w : Fin (n + L) → Fin (n + M)) (p : Fin (n + L)) (d : Fin (n + M)) (k : Fin (n + M)) :
    (subWeightProg Γ w p d).polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k :=
  Γ.polyNodes_snoc_castLE _ k

private theorem sum_addWeightProg {n L M : ℕ} (Γ : StraightLineProgram K n M)
    (w : Fin (n + L) → Fin (n + M)) (p : Fin (n + L)) (d : Fin (n + M))
    (g : Fin (n + L) → MvPolynomial (Fin n) K) :
    ∑ k : Fin (n + L), (addWeightProg Γ w p d).polyNodes (updateWeightMap w p k) * g k =
      (∑ k : Fin (n + L), Γ.polyNodes (w k) * g k) + Γ.polyNodes d * g p := by
  have hterm : ∀ k : Fin (n + L),
      (addWeightProg Γ w p d).polyNodes (updateWeightMap w p k) * g k =
        Γ.polyNodes (w k) * g k + (if k = p then Γ.polyNodes d * g p else 0) := by
    intro k
    by_cases hkp : k = p
    · subst hkp
      simp [addWeightProg, updateWeightMap, add_mul]
    · simp [addWeightProg, updateWeightMap, hkp]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private theorem sum_subWeightProg {n L M : ℕ} (Γ : StraightLineProgram K n M)
    (w : Fin (n + L) → Fin (n + M)) (p : Fin (n + L)) (d : Fin (n + M))
    (g : Fin (n + L) → MvPolynomial (Fin n) K) :
    ∑ k : Fin (n + L), (subWeightProg Γ w p d).polyNodes (updateWeightMap w p k) * g k =
      (∑ k : Fin (n + L), Γ.polyNodes (w k) * g k) - Γ.polyNodes d * g p := by
  have hterm : ∀ k : Fin (n + L),
      (subWeightProg Γ w p d).polyNodes (updateWeightMap w p k) * g k =
        Γ.polyNodes (w k) * g k - (if k = p then Γ.polyNodes d * g p else 0) := by
    intro k
    by_cases hkp : k = p
    · subst hkp
      simp [subWeightProg, updateWeightMap, sub_mul]
    · simp [subWeightProg, updateWeightMap, hkp]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Single Reverse-Mode Adjoint Propagation Step -/

/-- The `scalarOp .mul` case of `exists_reverseStep`: appends 2 gates (`a * v_{w(last)}` and an
additive weight update at `p`). -/
private theorem exists_reverseStep_scalarMul {n L M : ℕ}
    (prog : StraightLineProgram K n L) (a : K) (p : Fin (n + L))
    (Γ : StraightLineProgram K n M) (wBase : Fin (n + L) → Fin (n + M)) (wv : Fin (n + M)) :
    ∃ (M₁ : ℕ) (_ : M₁ ≤ M + 4) (hge : M ≤ M₁)
      (Γ₁ : StraightLineProgram K n M₁) (w₁ : Fin (n + L) → Fin (n + M₁)),
      (∀ k : Fin (n + M), Γ₁.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k) ∧
      (∀ j : Fin n,
        ∑ k : Fin (n + L), Γ₁.polyNodes (w₁ k) * MvPolynomial.pderiv j (prog.polyNodes k) =
        (∑ k : Fin (n + L), Γ.polyNodes (wBase k) * MvPolynomial.pderiv j (prog.polyNodes k)) +
          Γ.polyNodes wv *
            MvPolynomial.pderiv j ((SLPInstr.scalarOp .mul a p).eval prog.polyNodes)) := by
  let Γ₁ : StraightLineProgram K n (M + 1) := Γ.snoc (SLPInstr.scalarOp .mul a wv)
  let wBase₁ : Fin (n + L) → Fin (n + (M + 1)) := fun k ↦ ⟨(wBase k).val, by omega⟩
  let d₁ : Fin (n + (M + 1)) := StraightLineProgram.lastIdx n M
  let Γ₂ : StraightLineProgram K n (M + 2) := addWeightProg Γ₁ wBase₁ p d₁
  let w₂ : Fin (n + L) → Fin (n + (M + 2)) := updateWeightMap wBase₁ p
  refine ⟨M + 2, by omega, by omega, Γ₂, w₂, ?_, ?_⟩
  · intro k
    have h1 := addWeightProg_polyNodes_castLE Γ₁ wBase₁ p d₁ ⟨k.val, by omega⟩
    have h2 := Γ.polyNodes_snoc_castLE (SLPInstr.scalarOp .mul a wv) k
    exact h1.trans h2
  · intro j
    rw [pderiv_eval_scalarOp_mul,
      sum_addWeightProg Γ₁ wBase₁ p d₁ (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k))]
    have hsum : ∑ k : Fin (n + L),
          Γ₁.polyNodes (wBase₁ k) * MvPolynomial.pderiv j (prog.polyNodes k) =
        ∑ k : Fin (n + L),
          Γ.polyNodes (wBase k) * MvPolynomial.pderiv j (prog.polyNodes k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Γ.polyNodes_snoc_castLE (SLPInstr.scalarOp .mul a wv) (wBase k)]
    have hd₁ : Γ₁.polyNodes d₁ = MvPolynomial.C a * Γ.polyNodes wv := by
      simp [Γ₁, d₁, MvPolynomial.algebraMap_eq]
    rw [hsum, hd₁]
    ring

/-- The `binaryOp .mul` case of `exists_reverseStep`: appends 4 gates computing `W * poly(q)` and
`W * poly(p)` and accumulating them into the adjoint weights at `p` and `q`. -/
private theorem exists_reverseStep_binaryMul {n L M : ℕ}
    (prog : StraightLineProgram K n L) (p q : Fin (n + L))
    (Γ : StraightLineProgram K n M) (np nq : Fin (n + M))
    (hnp : Γ.polyNodes np = prog.polyNodes p) (hnq : Γ.polyNodes nq = prog.polyNodes q)
    (wBase : Fin (n + L) → Fin (n + M)) (wv : Fin (n + M)) :
    ∃ (M₁ : ℕ) (_ : M₁ ≤ M + 4) (hge : M ≤ M₁)
      (Γ₁ : StraightLineProgram K n M₁) (w₁ : Fin (n + L) → Fin (n + M₁)),
      (∀ k : Fin (n + M), Γ₁.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k) ∧
      (∀ j : Fin n,
        ∑ k : Fin (n + L), Γ₁.polyNodes (w₁ k) * MvPolynomial.pderiv j (prog.polyNodes k) =
        (∑ k : Fin (n + L), Γ.polyNodes (wBase k) * MvPolynomial.pderiv j (prog.polyNodes k)) +
          Γ.polyNodes wv *
            MvPolynomial.pderiv j ((SLPInstr.binaryOp (K := K) .mul p q).eval prog.polyNodes)) := by
  -- Step 1: Append `v_{wv} * v_{nq}` and add it to the adjoint weight at `p`.
  let Γ₁ : StraightLineProgram K n (M + 1) := Γ.snoc (SLPInstr.binaryOp .mul wv nq)
  let wBase₁ : Fin (n + L) → Fin (n + (M + 1)) := fun k ↦ ⟨(wBase k).val, by omega⟩
  let d₁ : Fin (n + (M + 1)) := StraightLineProgram.lastIdx n M
  let Γ₂ : StraightLineProgram K n (M + 2) := addWeightProg Γ₁ wBase₁ p d₁
  let w₂ : Fin (n + L) → Fin (n + (M + 2)) := updateWeightMap wBase₁ p
  -- Step 2: Append `v_{wv} * v_{np}` and add it to the adjoint weight at `q`.
  let wv₂ : Fin (n + (M + 2)) := ⟨wv.val, by omega⟩
  let np₂ : Fin (n + (M + 2)) := ⟨np.val, by omega⟩
  let Γ₃ : StraightLineProgram K n (M + 3) := Γ₂.snoc (SLPInstr.binaryOp .mul wv₂ np₂)
  let w₃ : Fin (n + L) → Fin (n + (M + 3)) := fun k ↦ ⟨(w₂ k).val, by omega⟩
  let d₃ : Fin (n + (M + 3)) := StraightLineProgram.lastIdx n (M + 2)
  let Γ₄ : StraightLineProgram K n (M + 4) := addWeightProg Γ₃ w₃ q d₃
  let w₄ : Fin (n + L) → Fin (n + (M + 4)) := updateWeightMap w₃ q
  have hpres2 : ∀ k : Fin (n + M), Γ₂.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k := by
    intro k
    have h1 := addWeightProg_polyNodes_castLE Γ₁ wBase₁ p d₁ ⟨k.val, by omega⟩
    have h2 := Γ.polyNodes_snoc_castLE (SLPInstr.binaryOp .mul wv nq) k
    exact h1.trans h2
  have hpres4 : ∀ k : Fin (n + M), Γ₄.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k := by
    intro k
    have h1 := addWeightProg_polyNodes_castLE Γ₃ w₃ q d₃ ⟨k.val, by omega⟩
    have h2 := Γ₂.polyNodes_snoc_castLE (SLPInstr.binaryOp .mul wv₂ np₂) ⟨k.val, by omega⟩
    exact (h1.trans h2).trans (hpres2 k)
  refine ⟨M + 4, by omega, by omega, Γ₄, w₄, hpres4, ?_⟩
  intro j
  rw [pderiv_eval_binaryOp_mul,
    sum_addWeightProg Γ₃ w₃ q d₃ (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k))]
  have hsum3 : ∑ k : Fin (n + L),
        Γ₃.polyNodes (w₃ k) * MvPolynomial.pderiv j (prog.polyNodes k) =
      ∑ k : Fin (n + L),
        Γ₂.polyNodes (w₂ k) * MvPolynomial.pderiv j (prog.polyNodes k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Γ₂.polyNodes_snoc_castLE (SLPInstr.binaryOp .mul wv₂ np₂) (w₂ k)]
  have hsum1 : ∑ k : Fin (n + L),
        Γ₁.polyNodes (wBase₁ k) * MvPolynomial.pderiv j (prog.polyNodes k) =
      ∑ k : Fin (n + L),
        Γ.polyNodes (wBase k) * MvPolynomial.pderiv j (prog.polyNodes k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Γ.polyNodes_snoc_castLE (SLPInstr.binaryOp .mul wv nq) (wBase k)]
  have hd₁ : Γ₁.polyNodes d₁ = Γ.polyNodes wv * prog.polyNodes q := by
    simp [Γ₁, d₁, hnq]
  have hd₃ : Γ₃.polyNodes d₃ = Γ.polyNodes wv * prog.polyNodes p := by
    have hwv₂ : Γ₂.polyNodes wv₂ = Γ.polyNodes wv := hpres2 wv
    have hnp₂ : Γ₂.polyNodes np₂ = prog.polyNodes p := (hpres2 np).trans hnp
    simp [Γ₃, d₃, hwv₂, hnp₂]
  rw [hsum3,
    sum_addWeightProg Γ₁ wBase₁ p d₁ (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k)),
    hsum1, hd₁, hd₃]
  ring

/-- One reverse-mode step peels off the final gate `instr` of `prog.snoc instr`, appending at most
`4` gates to `Γ` and producing updated adjoint weights `w₁` on the `n + L` nodes of `prog` with
the exact same weighted partial-derivative sum for every variable `j : Fin n`. -/
private theorem exists_reverseStep {n L M : ℕ}
    (prog : StraightLineProgram K n L) (instr : SLPInstr K (n + L))
    (Γ : StraightLineProgram K n M)
    (nodeMap : Fin (n + (L + 1)) → Fin (n + M))
    (hnode : ∀ k : Fin (n + (L + 1)),
      Γ.polyNodes (nodeMap k) = (prog.snoc instr).polyNodes k)
    (w : Fin (n + (L + 1)) → Fin (n + M)) :
    ∃ (M₁ : ℕ) (_ : M₁ ≤ M + 4) (hge : M ≤ M₁)
      (Γ₁ : StraightLineProgram K n M₁) (w₁ : Fin (n + L) → Fin (n + M₁)),
      (∀ k : Fin (n + M), Γ₁.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k) ∧
      (∀ j : Fin n,
        ∑ k : Fin (n + L), Γ₁.polyNodes (w₁ k) * MvPolynomial.pderiv j (prog.polyNodes k) =
        ∑ k : Fin (n + (L + 1)),
          Γ.polyNodes (w k) * MvPolynomial.pderiv j ((prog.snoc instr).polyNodes k)) := by
  let wBase : Fin (n + L) → Fin (n + M) := fun k ↦ w k.castSucc
  let wv : Fin (n + M) := w (Fin.last (n + L))
  have hsplit : ∀ j : Fin n,
      ∑ k : Fin (n + (L + 1)),
          Γ.polyNodes (w k) * MvPolynomial.pderiv j ((prog.snoc instr).polyNodes k) =
        (∑ k : Fin (n + L), Γ.polyNodes (wBase k) * MvPolynomial.pderiv j (prog.polyNodes k)) +
        Γ.polyNodes wv * MvPolynomial.pderiv j (instr.eval prog.polyNodes) := by
    intro j
    have hcast : ∀ k : Fin (n + L), (prog.snoc instr).polyNodes k.castSucc = prog.polyNodes k :=
      fun k ↦ prog.polyNodes_snoc_castLE instr k
    have hlast : (prog.snoc instr).polyNodes (Fin.last (n + L)) = instr.eval prog.polyNodes := by
      have hidx : Fin.last (n + L) = StraightLineProgram.lastIdx n L := by
        ext; simp [StraightLineProgram.lastIdx_def]
      rw [hidx, prog.polyNodes_snoc_last]
    have hsum := Fin.sum_univ_castSucc (n := n + L)
      (fun k : Fin (n + (L + 1)) ↦
        Γ.polyNodes (w k) * MvPolynomial.pderiv j ((prog.snoc instr).polyNodes k))
    refine hsum.trans ?_
    simp_rw [hcast, hlast]
    rfl
  cases instr with
  | scalarOp op a p =>
    cases op with
    | add =>
      refine ⟨M + 1, by omega, by omega,
        addWeightProg Γ wBase p wv, updateWeightMap wBase p, ?_, ?_⟩
      · intro k; exact addWeightProg_polyNodes_castLE Γ wBase p wv k
      · intro j
        rw [hsplit j, pderiv_eval_scalarOp_add,
          sum_addWeightProg Γ wBase p wv (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k))]
    | sub =>
      refine ⟨M + 1, by omega, by omega,
        subWeightProg Γ wBase p wv, updateWeightMap wBase p, ?_, ?_⟩
      · intro k; exact subWeightProg_polyNodes_castLE Γ wBase p wv k
      · intro j
        rw [hsplit j, pderiv_eval_scalarOp_sub,
          sum_subWeightProg Γ wBase p wv (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k))]
        ring
    | mul =>
      rcases exists_reverseStep_scalarMul prog a p Γ wBase wv with
        ⟨M₁, hM₁, hge, Γ₁, w₁, hpres, hstep⟩
      exact ⟨M₁, hM₁, hge, Γ₁, w₁, hpres, fun j ↦ (hstep j).trans (hsplit j).symm⟩
  | binaryOp op p q =>
    cases op with
    | add =>
      let Γ₁ : StraightLineProgram K n (M + 1) := addWeightProg Γ wBase p wv
      let w₁ : Fin (n + L) → Fin (n + (M + 1)) := updateWeightMap wBase p
      let wv₁ : Fin (n + (M + 1)) := ⟨wv.val, by omega⟩
      let Γ₂ : StraightLineProgram K n (M + 2) := addWeightProg Γ₁ w₁ q wv₁
      let w₂ : Fin (n + L) → Fin (n + (M + 2)) := updateWeightMap w₁ q
      refine ⟨M + 2, by omega, by omega, Γ₂, w₂, ?_, ?_⟩
      · intro k
        have h1 := addWeightProg_polyNodes_castLE Γ₁ w₁ q wv₁ ⟨k.val, by omega⟩
        have h2 := addWeightProg_polyNodes_castLE Γ wBase p wv k
        exact h1.trans h2
      · intro j
        rw [hsplit j, pderiv_eval_binaryOp_add,
          sum_addWeightProg Γ₁ w₁ q wv₁ (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k)),
          sum_addWeightProg Γ wBase p wv (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k)),
          addWeightProg_polyNodes_castLE Γ wBase p wv wv]
        ring
    | sub =>
      let Γ₁ : StraightLineProgram K n (M + 1) := addWeightProg Γ wBase p wv
      let w₁ : Fin (n + L) → Fin (n + (M + 1)) := updateWeightMap wBase p
      let wv₁ : Fin (n + (M + 1)) := ⟨wv.val, by omega⟩
      let Γ₂ : StraightLineProgram K n (M + 2) := subWeightProg Γ₁ w₁ q wv₁
      let w₂ : Fin (n + L) → Fin (n + (M + 2)) := updateWeightMap w₁ q
      refine ⟨M + 2, by omega, by omega, Γ₂, w₂, ?_, ?_⟩
      · intro k
        have h1 := subWeightProg_polyNodes_castLE Γ₁ w₁ q wv₁ ⟨k.val, by omega⟩
        have h2 := addWeightProg_polyNodes_castLE Γ wBase p wv k
        exact h1.trans h2
      · intro j
        rw [hsplit j, pderiv_eval_binaryOp_sub,
          sum_subWeightProg Γ₁ w₁ q wv₁ (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k)),
          sum_addWeightProg Γ wBase p wv (fun k ↦ MvPolynomial.pderiv j (prog.polyNodes k)),
          addWeightProg_polyNodes_castLE Γ wBase p wv wv]
        ring
    | mul =>
      have hnp : Γ.polyNodes (nodeMap p.castSucc) = prog.polyNodes p :=
        (hnode p.castSucc).trans (prog.polyNodes_snoc_castLE _ p)
      have hnq : Γ.polyNodes (nodeMap q.castSucc) = prog.polyNodes q :=
        (hnode q.castSucc).trans (prog.polyNodes_snoc_castLE _ q)
      rcases exists_reverseStep_binaryMul prog p q Γ
          (nodeMap p.castSucc) (nodeMap q.castSucc) hnp hnq wBase wv with
        ⟨M₁, hM₁, hge, Γ₁, w₁, hpres, hstep⟩
      exact ⟨M₁, hM₁, hge, Γ₁, w₁, hpres, fun j ↦ (hstep j).trans (hsplit j).symm⟩

end PrivateHelpers

/-! ### Core Reverse-Mode Adjoint Propagation -/

section ReverseMode

variable {K : Type*} [CommRing K]

/-- Core Baur–Strassen / Morgenstern reverse-mode adjoint propagation theorem.
Given a straight-line program `γ` of length `L`, an ambient program `Γ` of length `M` containing
every node of `γ` via `nodeMap`, and arbitrary adjoint weight indices `w`, there exists an
extension `Γ'` of length `M' ≤ M + 4 * L` preserving all nodes of `Γ` and computing the weighted
partial-derivative sum `∑ k, Γ.polyNodes (w k) * MvPolynomial.pderiv j (γ.polyNodes k)` for every
input variable `j : Fin n`. -/
theorem StraightLineProgram.exists_reversePass {n L M : ℕ}
    (γ : StraightLineProgram K n L) (Γ : StraightLineProgram K n M)
    (nodeMap : Fin (n + L) → Fin (n + M))
    (hnode : ∀ k : Fin (n + L), Γ.polyNodes (nodeMap k) = γ.polyNodes k)
    (w : Fin (n + L) → Fin (n + M)) :
    ∃ (M' : ℕ) (_ : M' ≤ M + 4 * L) (hge : M ≤ M')
      (Γ' : StraightLineProgram K n M') (gradIdx : Fin n → Fin (n + M')),
      (∀ k : Fin (n + M), Γ'.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k) ∧
      (∀ j : Fin n, Γ'.polyNodes (gradIdx j) =
        ∑ k : Fin (n + L), Γ.polyNodes (w k) * MvPolynomial.pderiv j (γ.polyNodes k)) := by
  induction γ generalizing M with
  | nil =>
    refine ⟨M, by omega, le_rfl, Γ, fun j ↦ w ⟨j.val, by omega⟩, fun _ ↦ rfl, ?_⟩
    intro j
    rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin (n + 0))]
    · simp
    · intro k _ hk
      have hne : (⟨k.val, by omega⟩ : Fin n) ≠ j := fun heq ↦ hk (Fin.ext (congrArg Fin.val heq))
      rw [StraightLineProgram.polyNodes_nil, MvPolynomial.pderiv_X_of_ne hne, mul_zero]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  | @snoc L prog instr ih =>
    rcases exists_reverseStep prog instr Γ nodeMap hnode w with
      ⟨M₁, hM₁, hge₁, Γ₁, w₁, hpres₁, hsum₁⟩
    let nodeMap₁ : Fin (n + L) → Fin (n + M₁) :=
      fun k ↦ ⟨(nodeMap k.castSucc).val, by omega⟩
    have hnode₁ : ∀ k : Fin (n + L), Γ₁.polyNodes (nodeMap₁ k) = prog.polyNodes k := by
      intro k
      have h1 := hpres₁ (nodeMap k.castSucc)
      have h2 := hnode k.castSucc
      have h3 := prog.polyNodes_snoc_castLE instr k
      exact (h1.trans h2).trans h3
    rcases ih Γ₁ nodeMap₁ hnode₁ w₁ with ⟨M', hM', hge₂, Γ', gradIdx, hpres₂, hgrad⟩
    refine ⟨M', by omega, by omega, Γ', gradIdx, ?_, ?_⟩
    · intro k
      exact (hpres₂ ⟨k.val, by omega⟩).trans (hpres₁ k)
    · intro j
      exact (hgrad j).trans (hsum₁ j)

/-- Single-target reverse pass: given an ambient program `Γ` of length `M` containing every node
of `γ` together with precomputed `0` and `1` nodes, appends at most `4 * L` gates to compute all
`n` partial derivatives of `γ.polyNodes out` while preserving all nodes of `Γ`. -/
theorem StraightLineProgram.exists_reversePass_of_node {n L M : ℕ}
    (γ : StraightLineProgram K n L) (Γ : StraightLineProgram K n M)
    (nodeMap : Fin (n + L) → Fin (n + M))
    (hnode : ∀ k : Fin (n + L), Γ.polyNodes (nodeMap k) = γ.polyNodes k)
    (zeroIdx oneIdx : Fin (n + M))
    (hzero : Γ.polyNodes zeroIdx = 0) (hone : Γ.polyNodes oneIdx = 1)
    (out : Fin (n + L)) :
    ∃ (M' : ℕ) (_ : M' ≤ M + 4 * L) (hge : M ≤ M')
      (Γ' : StraightLineProgram K n M') (gradIdx : Fin n → Fin (n + M')),
      (∀ k : Fin (n + M), Γ'.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k) ∧
      (∀ j : Fin n, Γ'.polyNodes (gradIdx j) = MvPolynomial.pderiv j (γ.polyNodes out)) := by
  let w₀ : Fin (n + L) → Fin (n + M) := fun k ↦ if k = out then oneIdx else zeroIdx
  rcases γ.exists_reversePass Γ nodeMap hnode w₀ with
    ⟨M', hM', hge, Γ', gradIdx, hpres, hgrad⟩
  refine ⟨M', hM', hge, Γ', gradIdx, hpres, ?_⟩
  intro j
  rw [hgrad j, Finset.sum_eq_single out]
  · simp [w₀, hone]
  · intro k _ hk
    simp [w₀, hk, hzero]
  · intro hout
    exact (hout (Finset.mem_univ _)).elim

/-- Multi-target reverse pass: given an ambient program `Γ` of length `M` containing every node of
`γ` together with precomputed `0` and `1` nodes, appends at most `4 * m * L` gates to compute all
partial derivatives `∂(γ.polyNodes (outs i)) / ∂xⱼ` for `i : Fin m` and `j : Fin n`, while
preserving all nodes of `Γ`. -/
theorem StraightLineProgram.exists_reversePass_of_nodes {n m L M : ℕ}
    (γ : StraightLineProgram K n L) (Γ : StraightLineProgram K n M)
    (nodeMap : Fin (n + L) → Fin (n + M))
    (hnode : ∀ k : Fin (n + L), Γ.polyNodes (nodeMap k) = γ.polyNodes k)
    (zeroIdx oneIdx : Fin (n + M))
    (hzero : Γ.polyNodes zeroIdx = 0) (hone : Γ.polyNodes oneIdx = 1)
    (outs : Fin m → Fin (n + L)) :
    ∃ (M' : ℕ) (_ : M' ≤ M + 4 * m * L) (hge : M ≤ M')
      (Γ' : StraightLineProgram K n M') (jacIdx : Fin m → Fin n → Fin (n + M')),
      (∀ k : Fin (n + M), Γ'.polyNodes ⟨k.val, by omega⟩ = Γ.polyNodes k) ∧
      (∀ (i : Fin m) (j : Fin n),
        Γ'.polyNodes (jacIdx i j) = MvPolynomial.pderiv j (γ.polyNodes (outs i))) := by
  induction m with
  | zero =>
    refine ⟨M, by omega, le_rfl, Γ, Fin.elim0, fun _ ↦ rfl, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    rcases ih (fun i ↦ outs i.castSucc) with ⟨M₁, hM₁, hge₁, Γ₁, jacIdx₁, hpres₁, hjac₁⟩
    let nodeMap₁ : Fin (n + L) → Fin (n + M₁) := fun k ↦ ⟨(nodeMap k).val, by omega⟩
    let zeroIdx₁ : Fin (n + M₁) := ⟨zeroIdx.val, by omega⟩
    let oneIdx₁ : Fin (n + M₁) := ⟨oneIdx.val, by omega⟩
    have hnode₁ : ∀ k : Fin (n + L), Γ₁.polyNodes (nodeMap₁ k) = γ.polyNodes k :=
      fun k ↦ (hpres₁ (nodeMap k)).trans (hnode k)
    have hzero₁ : Γ₁.polyNodes zeroIdx₁ = 0 := (hpres₁ zeroIdx).trans hzero
    have hone₁ : Γ₁.polyNodes oneIdx₁ = 1 := (hpres₁ oneIdx).trans hone
    rcases γ.exists_reversePass_of_node Γ₁ nodeMap₁ hnode₁ zeroIdx₁ oneIdx₁ hzero₁ hone₁
      (outs (Fin.last m)) with ⟨M₂, hM₂, hge₂, Γ₂, gradIdx, hpres₂, hgrad⟩
    have hbound : M₂ ≤ M + 4 * (m + 1) * L := by
      have hmul : 4 * (m + 1) * L = 4 * m * L + 4 * L := by ring
      omega
    let jacIdx : Fin (m + 1) → Fin n → Fin (n + M₂) :=
      Fin.lastCases gradIdx (fun i j ↦ ⟨(jacIdx₁ i j).val, by omega⟩)
    refine ⟨M₂, hbound, by omega, Γ₂, jacIdx, ?_, ?_⟩
    · intro k
      exact (hpres₂ ⟨k.val, by omega⟩).trans (hpres₁ k)
    · intro i j
      refine Fin.lastCases ?_ ?_ i
      · simpa [jacIdx] using hgrad j
      · intro i'
        simpa [jacIdx] using (hpres₂ (jacIdx₁ i' j)).trans (hjac₁ i' j)

end ReverseMode

/-! ### Baur–Strassen Gradient and Jacobian Theorems -/

section BaurStrassenTheorems

variable {K : Type*} [CommRing K]

private theorem exists_withZeroOne {n L : ℕ} (hn : 0 < n) (γ : StraightLineProgram K n L) :
    ∃ (Γ₀ : StraightLineProgram K n (L + 2)) (zeroIdx oneIdx : Fin (n + (L + 2))),
      (∀ k : Fin (n + L), Γ₀.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      Γ₀.polyNodes zeroIdx = 0 ∧ Γ₀.polyNodes oneIdx = 1 := by
  let Γz : StraightLineProgram K n (L + 1) := γ.appendZero hn
  let zIdx : Fin (n + (L + 1)) := StraightLineProgram.lastIdx n L
  let Γ₀ : StraightLineProgram K n (L + 2) := Γz.appendOne zIdx
  let zeroIdx : Fin (n + (L + 2)) := ⟨zIdx.val, by omega⟩
  let oneIdx : Fin (n + (L + 2)) := StraightLineProgram.lastIdx n (L + 1)
  refine ⟨Γ₀, zeroIdx, oneIdx, ?_, ?_, ?_⟩
  · intro k
    have h1 := Γz.polyNodes_appendOne_castLE zIdx ⟨k.val, by omega⟩
    have h2 := γ.polyNodes_appendZero_castLE hn k
    exact h1.trans h2
  · have h1 := Γz.polyNodes_appendOne_castLE zIdx zIdx
    have h2 := γ.polyNodes_appendZero_last hn
    exact h1.trans h2
  · exact Γz.polyNodes_appendOne_last zIdx (γ.polyNodes_appendZero_last hn)

/-- **Baur–Strassen theorem (single output node).**
Given a straight-line program `γ` of length `L` in `n` variables (`0 < n`) and any node
`out : Fin (n + L)`, there exist `L' ≤ 5 * L + 2` (`L ≤ L'`), an extended straight-line program
`γ'` of length `L'`, and indices `gradIdx : Fin n → Fin (n + L')` such that `γ'` preserves every
node polynomial of `γ` and computes `MvPolynomial.pderiv j (γ.polyNodes out)` at `gradIdx j` for
every `j : Fin n`. -/
theorem StraightLineProgram.exists_slp_pderivs_of_node {n L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) (out : Fin (n + L)) :
    ∃ (L' : ℕ) (_ : L' ≤ 5 * L + 2) (hge : L ≤ L')
      (γ' : StraightLineProgram K n L') (gradIdx : Fin n → Fin (n + L')),
      (∀ k : Fin (n + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      (∀ j : Fin n, γ'.polyNodes (gradIdx j) = MvPolynomial.pderiv j (γ.polyNodes out)) := by
  rcases exists_withZeroOne hn γ with ⟨Γ₀, zeroIdx, oneIdx, hpres₀, hzero, hone⟩
  let nodeMap : Fin (n + L) → Fin (n + (L + 2)) := fun k ↦ ⟨k.val, by omega⟩
  rcases γ.exists_reversePass_of_node Γ₀ nodeMap hpres₀ zeroIdx oneIdx hzero hone out with
    ⟨L', hL', hge₀, γ', gradIdx, hpres', hgrad⟩
  refine ⟨L', by omega, by omega, γ', gradIdx, ?_, hgrad⟩
  intro k
  exact (hpres' (nodeMap k)).trans (hpres₀ k)

/-- **Baur–Strassen theorem (`ComputesPoly` form).**
If a straight-line program `γ` of length `L` in `n` variables (`0 < n`) computes `f`, then there
exists a straight-line program `γ'` of length `L' ≤ 5 * L + 2` that computes `f` together with all
`n` formal partial derivatives `MvPolynomial.pderiv j f`. -/
theorem StraightLineProgram.exists_slp_pderivs {n L : ℕ} (hn : 0 < n)
    {γ : StraightLineProgram K n L} {f : MvPolynomial (Fin n) K}
    (hf : γ.ComputesPoly f) :
    ∃ (L' : ℕ) (_ : L' ≤ 5 * L + 2) (γ' : StraightLineProgram K n L'),
      γ'.ComputesPoly f ∧ ∀ j : Fin n, γ'.ComputesPoly (MvPolynomial.pderiv j f) := by
  rcases (γ.computesPoly_iff f).mp hf with ⟨out, hout⟩
  rcases γ.exists_slp_pderivs_of_node hn out with ⟨L', hL', hge, γ', gradIdx, hpres, hgrad⟩
  refine ⟨L', hL', γ', ?_, ?_⟩
  · exact (γ'.computesPoly_iff f).mpr ⟨⟨out.val, by omega⟩, (hpres out).trans hout⟩
  · intro j
    exact (γ'.computesPoly_iff _).mpr ⟨gradIdx j, by rw [hgrad j, hout]⟩

/-- **Multi-output Baur–Strassen Jacobian theorem (designated output nodes).**
Given a straight-line program `γ` of length `L` in `n` variables (`0 < n`) and `m` output nodes
`outs : Fin m → Fin (n + L)`, there exist `L' ≤ L + 2 + 4 * m * L` (`L ≤ L'`), an extended
straight-line program `γ'` of length `L'`, and Jacobian node indices
`jacIdx : Fin m → Fin n → Fin (n + L')` such that `γ'` preserves every node polynomial of `γ` and
computes `MvPolynomial.pderiv j (γ.polyNodes (outs i))` at `jacIdx i j`. -/
theorem StraightLineProgram.exists_slp_jacobian_of_nodes {n m L : ℕ} (hn : 0 < n)
    (γ : StraightLineProgram K n L) (outs : Fin m → Fin (n + L)) :
    ∃ (L' : ℕ) (_ : L' ≤ L + 2 + 4 * m * L) (hge : L ≤ L')
      (γ' : StraightLineProgram K n L') (jacIdx : Fin m → Fin n → Fin (n + L')),
      (∀ k : Fin (n + L), γ'.polyNodes ⟨k.val, by omega⟩ = γ.polyNodes k) ∧
      (∀ (i : Fin m) (j : Fin n),
        γ'.polyNodes (jacIdx i j) = MvPolynomial.pderiv j (γ.polyNodes (outs i))) := by
  rcases exists_withZeroOne hn γ with ⟨Γ₀, zeroIdx, oneIdx, hpres₀, hzero, hone⟩
  let nodeMap : Fin (n + L) → Fin (n + (L + 2)) := fun k ↦ ⟨k.val, by omega⟩
  rcases γ.exists_reversePass_of_nodes Γ₀ nodeMap hpres₀ zeroIdx oneIdx hzero hone outs with
    ⟨L', hL', hge₀, γ', jacIdx, hpres', hjac⟩
  refine ⟨L', by omega, by omega, γ', jacIdx, ?_, hjac⟩
  intro k
  exact (hpres' (nodeMap k)).trans (hpres₀ k)

/-- **Multi-output Baur–Strassen Jacobian theorem (`ComputesFamily` form).**
If a straight-line program `γ` of length `L` in `n` variables (`0 < n`) computes a polynomial
family `P : Fin m → MvPolynomial (Fin n) K`, then there exists a straight-line program `γ'` of
length `L' ≤ L + 2 + 4 * m * L` computing `P` together with every Jacobian entry
`MvPolynomial.pderiv j (P i)`. -/
theorem StraightLineProgram.exists_slp_jacobian {n m L : ℕ} (hn : 0 < n)
    {γ : StraightLineProgram K n L} {P : Fin m → MvPolynomial (Fin n) K}
    (hP : γ.ComputesFamily P) :
    ∃ (L' : ℕ) (_ : L' ≤ L + 2 + 4 * m * L) (γ' : StraightLineProgram K n L'),
      γ'.ComputesFamily P ∧
      ∀ (i : Fin m) (j : Fin n), γ'.ComputesPoly (MvPolynomial.pderiv j (P i)) := by
  have hex : ∀ i : Fin m, ∃ out : Fin (n + L), γ.polyNodes out = P i :=
    fun i ↦ (γ.computesPoly_iff (P i)).mp ((γ.computesFamily_iff P).mp hP i)
  let outs : Fin m → Fin (n + L) := fun i ↦ Classical.choose (hex i)
  have houts : ∀ i : Fin m, γ.polyNodes (outs i) = P i :=
    fun i ↦ Classical.choose_spec (hex i)
  rcases γ.exists_slp_jacobian_of_nodes hn outs with ⟨L', hL', hge, γ', jacIdx, hpres, hjac⟩
  refine ⟨L', hL', γ', ?_, ?_⟩
  · refine (γ'.computesFamily_iff P).mpr fun i ↦ ?_
    exact (γ'.computesPoly_iff (P i)).mpr
      ⟨⟨(outs i).val, by omega⟩, (hpres (outs i)).trans (houts i)⟩
  · intro i j
    exact (γ'.computesPoly_iff _).mpr ⟨jacIdx i j, by rw [hjac i j, houts i]⟩

end BaurStrassenTheorems

/-! ### Concrete Evaluation Corollaries -/

section ConcreteEvaluation

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Evaluating a gradient node `gradIdx j` of `γ'` at `x : Fin n → A` in any commutative
`K`-algebra `A` yields `MvPolynomial.aeval x (MvPolynomial.pderiv j (γ.polyNodes out))`. -/
theorem StraightLineProgram.evalNodes_gradIdx_eq_aeval_pderiv {n L L' : ℕ}
    {γ : StraightLineProgram K n L} {γ' : StraightLineProgram K n L'}
    {out : Fin (n + L)} {gradIdx : Fin n → Fin (n + L')}
    (hgrad : ∀ j : Fin n, γ'.polyNodes (gradIdx j) = MvPolynomial.pderiv j (γ.polyNodes out))
    (x : Fin n → A) (j : Fin n) :
    γ'.evalNodes x (gradIdx j) =
      MvPolynomial.aeval x (MvPolynomial.pderiv j (γ.polyNodes out)) := by
  rw [γ'.evalNodes_eq_aeval_polyNodes, hgrad j]

/-- Evaluating a Jacobian node `jacIdx i j` of `γ'` at `x : Fin n → A` in any commutative
`K`-algebra `A` yields `MvPolynomial.aeval x (MvPolynomial.pderiv j (γ.polyNodes (outs i)))`. -/
theorem StraightLineProgram.evalNodes_jacIdx_eq_aeval_pderiv {n m L L' : ℕ}
    {γ : StraightLineProgram K n L} {γ' : StraightLineProgram K n L'}
    {outs : Fin m → Fin (n + L)} {jacIdx : Fin m → Fin n → Fin (n + L')}
    (hjac : ∀ (i : Fin m) (j : Fin n),
      γ'.polyNodes (jacIdx i j) = MvPolynomial.pderiv j (γ.polyNodes (outs i)))
    (x : Fin n → A) (i : Fin m) (j : Fin n) :
    γ'.evalNodes x (jacIdx i j) =
      MvPolynomial.aeval x (MvPolynomial.pderiv j (γ.polyNodes (outs i))) := by
  rw [γ'.evalNodes_eq_aeval_polyNodes, hjac i j]

/-- Evaluating a Jacobian node `jacIdx i j` of `γ'` at `x : Fin n → K` yields
`MvPolynomial.eval x (MvPolynomial.pderiv j (γ.polyNodes (outs i)))`. -/
theorem StraightLineProgram.evalNodes_jacIdx_eq_eval_pderiv {n m L L' : ℕ}
    {γ : StraightLineProgram K n L} {γ' : StraightLineProgram K n L'}
    {outs : Fin m → Fin (n + L)} {jacIdx : Fin m → Fin n → Fin (n + L')}
    (hjac : ∀ (i : Fin m) (j : Fin n),
      γ'.polyNodes (jacIdx i j) = MvPolynomial.pderiv j (γ.polyNodes (outs i)))
    (x : Fin n → K) (i : Fin m) (j : Fin n) :
    γ'.evalNodes x (jacIdx i j) =
      MvPolynomial.eval x (MvPolynomial.pderiv j (γ.polyNodes (outs i))) := by
  rw [γ'.evalNodes_eq_eval_polyNodes, hjac i j]

end ConcreteEvaluation

end Computability

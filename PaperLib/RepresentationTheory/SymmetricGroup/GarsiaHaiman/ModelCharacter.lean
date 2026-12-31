/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

public import PaperLib.RepresentationTheory.GarsiaHaiman.Defs
public import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.ColumnVanishing
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.GradedTrace
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulLaplacian
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.KoszulTrace
import PaperLib.RepresentationTheory.SymmetricGroup.GarsiaHaiman.Triangularity

/-!
# The two column tests for the Garsia–Haiman character

A weighted trace on the Koszul complex tests the permutations preserving the
columns of a diagram. Interchanging the commuting families transposes the
diagram, so a single argument gives both tests.

## References

* M. Haiman, *Hilbert schemes, polygraphs and the Macdonald positivity conjecture*,
  J. Amer. Math. Soc. **14** (2001), §3.9, Theorem 3.2.
* J. Haglund, M. Haiman and N. Loehr, *A combinatorial formula for Macdonald polynomials*,
  J. Amer. Math. Soc. **18** (2005), §5, (A1) and (A2).
-/

public section

namespace PaperLib.GarsiaHaiman

open Equiv Finset Matrix

variable {n : ℕ} {μ : YoungDiagram}

local notation "Mat" => Matrix (Perm (Fin n)) (Perm (Fin n)) ℝ

private lemma columnVanishing_trace (e : Fin n ≃ ↥μ.cells)
    (Z : Fin n ⊕ Fin n → Mat)
    (hcomm : ∀ i j, Commute (Z i) (Z j))
    (heqv : ∀ (σ : Perm (Fin n)) i,
      regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (hbal : moment Z = -swapSum (Fin n))
    (hs : ∑ i, Z (.inl i) * Z (.inr i) = 0)
    {u : Perm (Fin n) → ℝ} (hu : u ≠ 0)
    (hur : ∀ i j, (e i).val.1 = (e j).val.1 → regularMatrix (swap i j) *ᵥ u = u)
    (huq : ∀ i, Z (.inr i) *ᵥ u = 0)
    (T : Mat) (q : ℝ) (hT : ∀ i, T * Z (.inl i) = q • (Z (.inl i) * T)) :
    ColumnVanishing μ q (fun σ : Perm (Fin n) ↦ ((trace (T * regularMatrix σ) : ℝ) : ℂ)) := by
  classical
  rw [columnVanishing_iff]
  intro ν f hne hle
  let K := TauCeti.fiberSubgroup (fun i ↦ (f i).val.2)
  rw [← sum_filter, sum_subtype (p := fun σ ↦ σ ∈ K) _
    (by intro σ; simp [K, TauCeti.mem_fiberSubgroup])]
  refine sum_trace_cycle_eq_zero_of_sum_sign_eq_zero K
    (fun σ ↦ trace (T * regularMatrix σ)) q ?_
  let P := fun i ↦ Z (.inl i)
  let Q := fun i ↦ Z (.inr i)
  have hZ : Sum.elim P Q = Z := by funext i; cases i <;> rfl
  have hc := cherednikPair_of_balanced P Q (hZ ▸ hcomm) (hZ ▸ heqv) (hZ ▸ hbal)
  refine sum_sign_trace_eq_zero P regularMatrix K T q
    (fun i j ↦ hcomm (.inl i) (.inl j)) (fun σ i ↦ heqv σ (.inl i))
    regularMatrix_transpose hT ?_
  intro _ v hd ht hv
  refine harmonic_eq_zero e f hne hle P Q (fun i j ↦ hcomm (.inl i) (.inr j))
    hs hc hu hur huq v hd ht (fun i j hij hcol ↦ ?_)
  have hswap : swap i j ∈ K := TauCeti.swap_mem_fiberSubgroup hcol
  simpa [Perm.sign_swap hij] using hv (swap i j) hswap

/-- The Garsia–Haiman character satisfies both column tests and has one copy
of the trivial representation, in bidegree zero. -/
theorem gradedCharacter_conditions (μ : YoungDiagram) (t q : ℝ) :
    let f := fun σ : Perm (Fin μ.card) ↦
      ∑ i ∈ Finset.range (μ.garsiaHaimanBidegX + 1),
        ∑ j ∈ Finset.range (μ.garsiaHaimanBidegY + 1),
          (t : ℂ) ^ i * (q : ℂ) ^ j * ((μ.garsiaHaimanBidegreeRep i j).character σ : ℂ)
    f ∈ TauCeti.ClassFunction ℂ _ ∧ (∑ σ, f σ = (μ.card.factorial : ℂ)) ∧
      ColumnVanishing μ q f ∧ ColumnVanishing μ.transpose t f := by
  intro f
  obtain ⟨M⟩ := exists_regularModel μ
  obtain ⟨T, ht, hq, htr, hsum⟩ := M.exists_grading t q
  have hf : f = fun σ ↦ ((trace (T * regularMatrix σ) : ℝ) : ℂ) := by
    funext σ
    simp [f, htr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact TauCeti.ClassFunction.mem_iff.mpr fun σ τ ↦ by simp [f, Representation.char_conj]
  · rw [hf, ← Complex.ofReal_sum, hsum, Complex.ofReal_natCast]
  · rw [hf]
    obtain ⟨u, hu, hur, huq⟩ := M.row_witness μ.garsiaHaimanCellEquiv
    let Z := M.Z ∘ sumComm (Fin μ.card) (Fin μ.card)
    refine columnVanishing_trace μ.garsiaHaimanCellEquiv Z (fun _ _ ↦ M.comm _ _)
      ?_ ?_ ?_ hu hur huq T q hq
    · intro σ i
      cases i with
      | inl i => exact M.eqv σ (.inr i)
      | inr i => exact M.eqv σ (.inl i)
    · rw [← M.moment_eq, moment_def, moment_def]
      exact Equiv.sum_comp (sumComm _ _) (fun i ↦ ⁅M.Z i, (M.Z i)ᵀ⁆)
    · rw [← M.prod_sum_eq_zero]
      exact sum_congr rfl fun i _ ↦ (M.comm (.inr i) (.inl i)).eq
  · rw [hf]
    obtain ⟨u, hu, hur, huq⟩ := M.col_witness μ.garsiaHaimanCellEquiv
    refine columnVanishing_trace (μ.garsiaHaimanCellEquiv.trans μ.transposeCellsEquiv.symm)
      M.Z M.comm M.eqv M.moment_eq M.prod_sum_eq_zero hu ?_ huq T t ht
    simpa using hur

end PaperLib.GarsiaHaiman

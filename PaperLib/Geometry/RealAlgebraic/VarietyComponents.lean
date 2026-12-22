/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Topology.Connected.TotallyDisconnected
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import PaperLib.Geometry.RealAlgebraic.Dimension
import PaperLib.Geometry.RealAlgebraic.PolarSystemBezout
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Separation.Basic
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Components
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Strata
import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic

/-!
# Connected Components of Sign Conditions on Lower-Dimensional Real Algebraic Sets

Let `V = TauCeti.affineZeroLocus f ⊆ (Fin d → ℝ)` be a real algebraic set defined by a finite
family `f : Fin r → MvPolynomial (Fin d) ℝ` of polynomials of total degree at most `e`, and
suppose `TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞)` with `k ≤ d`. For any real polynomial `P`
of total degree at most `D ≥ 1`, this module proves the Barone--Basu quantitative refinement of
the Warren--Milnor--Thom component bound:

* `Nat.card (ConnectedComponents ↥(V ∩ {x | 0 < eval x P})) ≤ varietyPosComponentConst d e * D ^ k`
* `Nat.card (ConnectedComponents ↥(V ∩ {x | eval x P ≠ 0})) ≤
    2 * varietyPosComponentConst d e * D ^ k`

Crucially, the exponent of `D` is the semialgebraic dimension bound `k` of `V` rather than the
ambient dimension `d`, and `varietyPosComponentConst d e` depends only on `d` and `e` (not on the
number `r` of defining equations).

## Main declarations

- `PaperLib.MvPolynomial.varietyPosComponentConst`: explicit constant `C_pos(d, e) ≥ 1`.
- `PaperLib.MvPolynomial.one_le_varietyPosComponentConst`: positivity lower bound
  `1 ≤ C_pos(d, e)`.
- `PaperLib.MvPolynomial.card_connectedComponents_affineZeroLocus_inter_pos_le`: `O_{d, e}(D ^ k)`
  bound on the connected components of `V ∩ {x | 0 < eval x P}`.
- `PaperLib.MvPolynomial.card_connectedComponents_affineZeroLocus_inter_ne_zero_le`:
  `O_{d, e}(D ^ k)` bound on the connected components of `V ∩ {x | eval x P ≠ 0}`.
- `PaperLib.MvPolynomial.card_connectedComponents_line_inter_pos_fin_two`: concrete planar line
  specialization (`d = 2`, `k = 1`).

## References

- S. Barone and S. Basu (2012), *Refined bounds on the number of connected components of sign
  conditions on a variety*, Discrete & Computational Geometry 47, 577–597,
  `doi:10.1007/s00454-011-9391-3`.
- J. Milnor (1964), *On the Betti numbers of real varieties*, Proceedings of the American
  Mathematical Society 15, 275–280, `doi:10.1090/s0002-9939-1964-0161339-9`.
- S. Basu, R. Pollack, and M.-F. Roy (2006), *Algorithms in Real Algebraic Geometry*, Springer,
  `doi:10.1007/3-540-33099-2`.
- J. Bochnak, M. Coste, and M.-F. Roy (1998), *Real Algebraic Geometry*, Springer,
  `doi:10.1007/978-3-662-03718-8`.
- L. Guth (2016), *Polynomial Methods in Combinatorics*, American Mathematical Society,
  `doi:10.1090/ulect/064`.
* Conrad Crowley, Marco Vitturi, *A conditional bound on sphere tangencies in all dimensions*,
  arXiv:2301.06414 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology MeasureTheory MvPolynomial
open scoped ContDiff

namespace PaperLib.MvPolynomial

/-! ### 1. Explicit Constant and Coordinate-Fiber Isolation per Semialgebraic Component -/

/-- Explicit dimension-and-degree constant in the lower-dimensional real algebraic sign-component
bound (`PaperLib.MvPolynomial.card_connectedComponents_affineZeroLocus_inter_pos_le`), depending
only on the ambient dimension `d` and defining degree bound `e` (and independent of the number `r`
of defining equations). -/
@[expose] def varietyPosComponentConst (d e : ℕ) : ℕ :=
  let e' := max (2 * e) 1
  2 ^ (d + 1) * max (d ^ d) 1 * e' ^ d * ((d + 2) * e' + 3) ^ d

/-- The constant `varietyPosComponentConst d e` is always at least `1`. -/
theorem one_le_varietyPosComponentConst (d e : ℕ) : 1 ≤ varietyPosComponentConst d e := by
  dsimp only [varietyPosComponentConst]
  exact Nat.one_le_iff_ne_zero.mpr (by positivity)

section FiberIsolation

private lemma isSemialgebraic_affineZeroLocus_fin {d r : ℕ}
    (f : Fin r → MvPolynomial (Fin d) ℝ) :
    TauCeti.IsSemialgebraic (TauCeti.affineZeroLocus f) := by
  let F : MvPolynomial (Fin d) ℝ := ∑ i : Fin r, f i ^ 2
  have hEq : TauCeti.affineZeroLocus f = {x : Fin d → ℝ | eval x F = 0} := by
    ext x
    rw [TauCeti.mem_affineZeroLocus]
    simp only [F, map_sum, map_pow, Set.mem_ofPred_eq]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
    simp
  rw [hEq]
  exact TauCeti.isSemialgebraic_eval_eq_zero F

private lemma finite_connectedComponents_of_isSemialgebraic {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) : Finite (ConnectedComponents S) := by
  let j : ConnectedComponents S → Set (Fin d → ℝ) :=
    fun C ↦ connectedComponentIn S (Quotient.out C).val
  have hj : Function.Injective j := fun C D hCD ↦ by
    have h := (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
      (Quotient.out C).property (Quotient.out D).property).mpr hCD
    exact (Quotient.out_eq' C).symm.trans (h.trans (Quotient.out_eq' D))
  exact (Set.finite_range_iff hj).mp <| hS.finite_image_connectedComponentIn.subset <| by
    rintro _ ⟨C, rfl⟩; exact ⟨(Quotient.out C).val, (Quotient.out C).property, rfl⟩

private lemma isSemialgebraicOn_coordProj {d m : ℕ} (ι : Fin m → Fin d) {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraicOn (fun x : Fin d → ℝ ↦ x ∘ ι) S := by
  convert TauCeti.isSemialgebraicOn_eval (fun a : Fin m ↦ X (ι a)) hS using 1
  funext x a; simp

private lemma exists_coord_isolated_witness {d k : ℕ} {V : Set (Fin d → ℝ)}
    (hV_sa : TauCeti.IsSemialgebraic V) (hV_dim : TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞))
    (P : MvPolynomial (Fin d) ℝ) {x₀ : Fin d → ℝ}
    (hx₀ : x₀ ∈ V ∩ {x : Fin d → ℝ | 0 < eval x P}) :
    let S_pos := V ∩ {x : Fin d → ℝ | 0 < eval x P}
    ∃ (I : Finset (Fin d)) (x_w : Fin d → ℝ) (U_iso : Set (Fin d → ℝ)),
      I.card ≤ k ∧ x_w ∈ connectedComponentIn S_pos x₀ ∧ IsOpen U_iso ∧ x_w ∈ U_iso ∧
      U_iso ⊆ {x : Fin d → ℝ | 0 < eval x P} ∧
      V ∩ U_iso ∩ {z : Fin d → ℝ | ∀ i ∈ I, z i = x_w i} = {x_w} := by
  intro S_pos
  have hS_sa : TauCeti.IsSemialgebraic S_pos := hV_sa.inter (TauCeti.isSemialgebraic_eval_pos P)
  let W := connectedComponentIn S_pos x₀
  have hx₀_W : x₀ ∈ W := mem_connectedComponentIn hx₀
  have hW_ne : W.Nonempty := ⟨x₀, hx₀_W⟩
  have hW_sub : W ⊆ S_pos := connectedComponentIn_subset S_pos x₀
  have hW_sa : TauCeti.IsSemialgebraic W := hS_sa.connectedComponentIn x₀
  obtain ⟨O_rel, hO_open, hO_eq⟩ := isOpen_induced_iff.mp
    (hS_sa.finite_image_connectedComponentIn.isOpen_preimage_connectedComponentIn x₀)
  let U_W : Set (Fin d → ℝ) := {x : Fin d → ℝ | 0 < eval x P} ∩ O_rel
  have hUW_open : IsOpen U_W := (isOpen_lt continuous_const (continuous_eval P)).inter hO_open
  have hW_eq : W = V ∩ U_W := by
    ext y; refine ⟨fun hyW ↦ ?_, fun ⟨hyV, hyP, hyO⟩ ↦ ?_⟩
    · have hyS := hW_sub hyW
      have hy_pre : (⟨y, hyS⟩ : S_pos) ∈ Subtype.val ⁻¹' W := hyW
      rw [← hO_eq] at hy_pre; exact ⟨hyS.1, hyS.2, hy_pre⟩
    · have hy_pre : (⟨y, hyV, hyP⟩ : S_pos) ∈ Subtype.val ⁻¹' O_rel := hyO
      rwa [hO_eq] at hy_pre
  obtain ⟨k', hk'_d, hdim_W⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hW_ne
  have hk'_le_k : k' ≤ k := by
    have hle : (k' : WithBot ℕ∞) ≤ (k : WithBot ℕ∞) :=
      hdim_W ▸ (TauCeti.semialgebraicDim_mono (hW_sub.trans inter_subset_left)).trans hV_dim
    exact_mod_cast hle
  rcases Nat.eq_zero_or_pos k' with rfl | hk'_pos
  · have hW_fin : W.Finite := hW_sa.finite_iff_semialgebraicDim_le_zero.mpr (by simp [hdim_W])
    let U_iso : Set (Fin d → ℝ) := U_W \ (W \ {x₀})
    refine ⟨∅, x₀, U_iso, Nat.zero_le k, hx₀_W, hUW_open.sdiff hW_fin.sdiff.isClosed,
      ⟨(hW_eq ▸ hx₀_W).2, fun h ↦ h.2 rfl⟩, fun y hy ↦ hy.1.1, ?_⟩
    ext z
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Set.ofPred_true, inter_univ,
      mem_inter_iff, mem_singleton_iff, U_iso, Set.mem_sdiff]
    refine ⟨fun ⟨hzV, hzU, hz_not⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hne; exact hz_not ⟨hW_eq.symm ▸ ⟨hzV, hzU⟩, hne⟩
    · subst hEq; exact ⟨hx₀.1, (hW_eq ▸ hx₀_W).2, fun h ↦ h.2 rfl⟩
  · obtain ⟨𝒞, h𝒞, hsub⟩ := hW_sa.exists_isCAD_subset_or_disjoint
    have htop_ex : ∃ E ∈ 𝒞, E ⊆ W ∧ TauCeti.semialgebraicDim E = (k' : WithBot ℕ∞) := by
      by_contra hno; push Not at hno
      have hle_pred : TauCeti.semialgebraicDim W ≤ ((k' - 1 : ℕ) : WithBot ℕ∞) := by
        rw [h𝒞.semialgebraicDim_eq_iSup hsub]; refine iSup₂_le fun E hE ↦ ?_
        rcases E.eq_empty_or_nonempty with rfl | hE_ne
        · simp
        · obtain ⟨d_E, _, hd_E⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hE_ne
          have hd_le : (d_E : WithBot ℕ∞) ≤ (k' : WithBot ℕ∞) :=
            hd_E ▸ hdim_W ▸ TauCeti.semialgebraicDim_mono hE.2
          have hd_ne : (d_E : WithBot ℕ∞) ≠ (k' : WithBot ℕ∞) := hd_E ▸ hno E hE.1 hE.2
          have hd_lt : d_E < k' := lt_of_le_of_ne (by exact_mod_cast hd_le) fun hEq ↦
            hd_ne (by rw [hEq])
          rw [hd_E]; exact_mod_cast Nat.le_sub_one_of_lt hd_lt
      rw [hdim_W] at hle_pred
      have hbad : k' ≤ k' - 1 := by exact_mod_cast hle_pred
      omega
    obtain ⟨E, hE_mem, hE_sub, hE_dim⟩ := htop_ex
    have hE_ne : E.Nonempty := ne_empty_iff_nonempty.mp fun h0 ↦ by simp [h0] at hE_dim
    obtain ⟨d_E, ι, hι_inj, hg_open⟩ := h𝒞.exists_injective_isOpenEmbedding_comp hE_mem
    have hd_eq : k' = d_E := by
      have h1 := TauCeti.semialgebraicDim_eq_of_isOpenEmbedding hE_ne hg_open
      rw [hE_dim] at h1; exact_mod_cast h1
    cases hd_eq
    let π : (Fin d → ℝ) → (Fin k' → ℝ) := fun x ↦ x ∘ ι
    let O_E : Set (Fin k' → ℝ) := Set.range (fun x : E ↦ x.val ∘ ι)
    have hOE_open : IsOpen O_E := hg_open.isOpen_range
    have hOE_ne : O_E.Nonempty := let ⟨x_e, hx_e⟩ := hE_ne; ⟨x_e ∘ ι, ⟨⟨x_e, hx_e⟩, rfl⟩⟩
    have hOE_dim : TauCeti.semialgebraicDim O_E = (k' : WithBot ℕ∞) :=
      TauCeti.semialgebraicDim_eq_of_isOpenEmbedding hOE_ne hOE_open.isOpenEmbedding_subtypeVal
    let B_str (e : ℕ) : Set (Fin k' → ℝ) :=
      {y : Fin k' → ℝ | TauCeti.semialgebraicDim (W ∩ π ⁻¹' {y}) = (e : WithBot ℕ∞)}
    have hB_sa : ∀ e : ℕ, TauCeti.IsSemialgebraic (B_str e) := fun e ↦
      (isSemialgebraicOn_coordProj ι hW_sa).setOf_semialgebraicDim_fiber_eq (e : WithBot ℕ∞)
    have hB_dim : ∀ e ∈ Finset.Icc 1 d,
        TauCeti.semialgebraicDim (B_str e) ≤ ((k' - 1 : ℕ) : WithBot ℕ∞) := fun e he ↦ by
      have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
      rcases (B_str e).eq_empty_or_nonempty with hemp | hne_B
      · simp [hemp]
      · obtain ⟨b_dim, _, hb_dim⟩ := TauCeti.exists_natCast_eq_semialgebraicDim hne_B
        have hle_sum : TauCeti.semialgebraicDim (B_str e) + (e : WithBot ℕ∞) ≤
            TauCeti.semialgebraicDim W :=
          (hW_sa.semialgebraicDim_eq_iSup_fiber_comp ι).symm ▸
            le_iSup (fun m : ℕ ↦ TauCeti.semialgebraicDim (B_str m) + (m : WithBot ℕ∞)) e
        rw [hb_dim, hdim_W] at hle_sum
        have hnat : b_dim + e ≤ k' := by exact_mod_cast hle_sum
        rw [hb_dim]; exact_mod_cast (by omega : b_dim ≤ k' - 1)
    have hBad_dim : ∀ F_set : Finset ℕ, F_set ⊆ Finset.Icc 1 d →
        TauCeti.IsSemialgebraic (⋃ e ∈ F_set, B_str e) ∧
          TauCeti.semialgebraicDim (⋃ e ∈ F_set, B_str e) ≤ ((k' - 1 : ℕ) : WithBot ℕ∞) := by
      intro F_set hF
      induction F_set using Finset.induction_on with
      | empty =>
        refine ⟨?_, by simp⟩
        simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
        exact Set.finite_empty.isSemialgebraic
      | insert a s _ ih =>
        obtain ⟨hsa_s, hdim_s⟩ := ih (Finset.subset_iff.mpr fun x hx ↦
          hF (Finset.mem_insert_of_mem hx))
        rw [Finset.set_biUnion_insert]
        refine ⟨(hB_sa a).union hsa_s, ?_⟩
        rw [(hB_sa a).semialgebraicDim_union]
        exact max_le (hB_dim a (hF (Finset.mem_insert_self a s))) hdim_s
    let Bad := ⋃ e ∈ Finset.Icc 1 d, B_str e
    have hBad_le : TauCeti.semialgebraicDim Bad ≤ ((k' - 1 : ℕ) : WithBot ℕ∞) :=
      (hBad_dim (Finset.Icc 1 d) Finset.Subset.rfl).2
    have hnot_sub : ¬ O_E ⊆ Bad := fun hsub_bad ↦ by
      have hle := (hOE_dim ▸ TauCeti.semialgebraicDim_mono hsub_bad).trans hBad_le
      have hnat : k' ≤ k' - 1 := by exact_mod_cast hle
      omega
    obtain ⟨y₀, ⟨⟨x_w, hx_w_E⟩, rfl⟩, hy₀_notBad⟩ := Set.not_subset.mp hnot_sub
    have hx_w_W : x_w ∈ W := hE_sub hx_w_E
    let Fib : Set (Fin d → ℝ) := W ∩ π ⁻¹' {π x_w}
    have hFib_sa : TauCeti.IsSemialgebraic Fib := by
      have hpre_eq : π ⁻¹' {π x_w} =
          ⋂ a : Fin k', {z : Fin d → ℝ | eval z (X (ι a) - C (x_w (ι a))) = 0} := by
        ext z; simp [π, funext_iff, sub_eq_zero]
      rw [show Fib = W ∩ π ⁻¹' {π x_w} from rfl, hpre_eq]
      exact hW_sa.inter (TauCeti.IsSemialgebraic.iInter fun a ↦
        TauCeti.isSemialgebraic_eval_eq_zero _)
    obtain ⟨e₀, he₀_d, hFib_dim⟩ :=
      TauCeti.exists_natCast_eq_semialgebraicDim (s := Fib) ⟨x_w, hx_w_W, rfl⟩
    have he₀_zero : e₀ = 0 := by
      by_contra he₀_ne
      exact hy₀_notBad (Set.mem_iUnion₂.mpr
        ⟨e₀, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero he₀_ne, he₀_d⟩, hFib_dim⟩)
    have hFib_fin : Fib.Finite :=
      hFib_sa.finite_iff_semialgebraicDim_le_zero.mpr (by simp [hFib_dim, he₀_zero])
    classical
    let I : Finset (Fin d) := Finset.univ.image ι
    have hI_card : I.card = k' := by rw [Finset.card_image_of_injective _ hι_inj, Finset.card_fin]
    have hpre_I : {z : Fin d → ℝ | ∀ i ∈ I, z i = x_w i} = π ⁻¹' {π x_w} := by
      ext z; simp [I, π, funext_iff]
    let U_iso : Set (Fin d → ℝ) := U_W \ (Fib \ {x_w})
    refine ⟨I, x_w, U_iso, hI_card ▸ hk'_le_k, hx_w_W, hUW_open.sdiff hFib_fin.sdiff.isClosed,
      ⟨(hW_eq ▸ hx_w_W).2, fun h ↦ h.2 rfl⟩, fun y hy ↦ hy.1.1, ?_⟩
    rw [hpre_I]; ext z
    simp only [mem_inter_iff, U_iso, Set.mem_sdiff, mem_singleton_iff]
    refine ⟨fun ⟨⟨hzV, hzU, hz_not⟩, hz_pi⟩ ↦ ?_, fun hEq ↦ ?_⟩
    · by_contra hne; exact hz_not ⟨⟨hW_eq.symm ▸ ⟨hzV, hzU⟩, hz_pi⟩, hne⟩
    · subst hEq; exact ⟨⟨(hW_sub hx_w_W).1, (hW_eq ▸ hx_w_W).2, fun h ↦ h.2 rfl⟩, rfl⟩

end FiberIsolation

/-! ### 2. Smooth Tangent Curves on Regular Zero Loci and Constrained Optimality -/

section TangentOptimality

private lemma contDiff_eval_mvPoly' {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : Fin d → ℝ ↦ eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show (fun x : Fin d → ℝ ↦ eval x (C r)) = fun _ ↦ r by ext; simp]; exact contDiff_const
  | add p₁ p₂ h₁ h₂ =>
    rw [show (fun x : Fin d → ℝ ↦ eval x (p₁ + p₂)) = fun x ↦ eval x p₁ + eval x p₂ by ext; simp]
    exact h₁.add h₂
  | mul_X p₁ i h₁ =>
    rw [show (fun x : Fin d → ℝ ↦ eval x (p₁ * X i)) = fun x ↦ eval x p₁ * x i by ext; simp]
    exact h₁.mul (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i).contDiff

private lemma fderiv_eval_family_apply {d s : ℕ} (P_fam : Fin s → MvPolynomial (Fin d) ℝ)
    (x dx : Fin d → ℝ) :
    fderiv ℝ (fun y : Fin d → ℝ ↦ fun b : Fin s ↦ eval y (P_fam b)) x dx =
      (TauCeti.jacobiMatrixAt P_fam x).mulVec dx := by
  have hd : HasFDerivAt (fun y : Fin d → ℝ ↦ fun b : Fin s ↦ eval y (P_fam b))
      (ContinuousLinearMap.pi fun b : Fin s ↦ ∑ j : Fin d, eval x (pderiv j (P_fam b)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) x :=
    hasFDerivAt_pi.mpr fun b ↦ (P_fam b).hasFDerivAt_eval x
  rw [hd.fderiv]; ext b
  simp [TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct, smul_eq_mul]

private lemma surjective_jacobiMatrixAt_sub_const_iff {d s : ℕ}
    (P_fam : Fin s → MvPolynomial (Fin d) ℝ) (val : Fin s → ℝ) (x : Fin d → ℝ) :
    Function.Surjective (TauCeti.jacobiMatrixAt (fun b ↦ P_fam b - C (val b)) x).mulVec ↔
      Function.Surjective (fderiv ℝ (fun y : Fin d → ℝ ↦ fun b ↦ eval y (P_fam b)) x) := by
  have hmat : TauCeti.jacobiMatrixAt (fun b ↦ P_fam b - C (val b)) x =
      TauCeti.jacobiMatrixAt P_fam x := by ext b j; simp [TauCeti.jacobiMatrixAt_apply]
  have hfun : (TauCeti.jacobiMatrixAt P_fam x).mulVec =
      ⇑(fderiv ℝ (fun y : Fin d → ℝ ↦ fun b ↦ eval y (P_fam b)) x) := by
    ext dx b; exact (congrFun (fderiv_eval_family_apply P_fam x dx) b).symm
  rw [hmat, hfun]

private lemma exists_rowSpan_of_ker_orthog {d s : ℕ} (B : Matrix (Fin s) (Fin d) ℝ)
    (c : Fin d → ℝ) (horth : ∀ v : Fin d → ℝ, B.mulVec v = 0 → dotProduct c v = 0) :
    ∃ lam : Fin s → ℝ, ∀ j : Fin d, c j = ∑ b : Fin s, lam b * B b j := by
  let W : Submodule ℝ (Fin d → ℝ) := LinearMap.range B.transpose.mulVecLin
  suffices hc_mem : c ∈ W by
    obtain ⟨lam, hlam⟩ := hc_mem
    refine ⟨lam, fun j ↦ ?_⟩
    rw [← congrFun hlam j]
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
  by_contra hc_not
  obtain ⟨φ, hφ_ne, hW_ker⟩ := Submodule.exists_le_ker_of_notMem hc_not
  let v : Fin d → ℝ := fun j ↦ φ (Pi.single j 1)
  have hφ_eq : ∀ x : Fin d → ℝ, φ x = dotProduct x v := fun x ↦ by
    conv_lhs => rw [show x = ∑ j : Fin d, x j • Pi.single j (1 : ℝ) by
      ext j; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul, dotProduct, v, smul_eq_mul]
  have hBv : B.mulVec v = 0 := by
    ext b
    have h0 : φ (B.transpose.mulVec (Pi.single b 1)) = 0 := hW_ker ⟨Pi.single b 1, rfl⟩
    rw [hφ_eq] at h0
    have heq : B.transpose.mulVec (Pi.single b 1) = B b := by
      ext j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [heq] at h0; simpa [Matrix.mulVec] using h0
  exact hφ_ne ((hφ_eq c).trans (horth v hBv))

private lemma exists_tangent_curve_affineZeroLocus {d m : ℕ}
    (G : Fin m → MvPolynomial (Fin d) ℝ) {q : Fin d → ℝ}
    (hq : q ∈ TauCeti.affineZeroLocus G)
    (hsurj : Function.Surjective (TauCeti.jacobiMatrixAt G q).mulVec)
    {v : Fin d → ℝ} (hv : (TauCeti.jacobiMatrixAt G q).mulVec v = 0) :
    ∃ γ : ℝ → (Fin d → ℝ),
      γ 0 = q ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t ∈ TauCeti.affineZeroLocus G := by
  let L_G : (Fin d → ℝ) →ₗ[ℝ] (Fin m → ℝ) := (TauCeti.jacobiMatrixAt G q).mulVecLin
  let K : Submodule ℝ (Fin d → ℝ) := LinearMap.ker L_G
  obtain ⟨Q_compl, hK_compl⟩ := K.exists_isCompl
  let π_K : (Fin d → ℝ) →L[ℝ] K := (K.projectionOnto Q_compl hK_compl).toContinuousLinearMap
  let F_map : (Fin d → ℝ) → (Fin m → ℝ) × K := fun x ↦ (fun b ↦ eval x (G b), π_K (x - q))
  have hF_q : F_map q = 0 :=
    Prod.ext (funext fun b ↦ (TauCeti.mem_affineZeroLocus.mp hq) b) (by simp [F_map])
  have hF_cd : ContDiff ℝ ∞ F_map :=
    (contDiff_pi.mpr fun b ↦ contDiff_eval_mvPoly' (G b)).prodMk
      (π_K.contDiff.comp (contDiff_id.sub contDiff_const))
  let DF_q : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) × K :=
    (fderiv ℝ (fun y : Fin d → ℝ ↦ fun b ↦ eval y (G b)) q).prod π_K
  have hF_fderiv : HasFDerivAt F_map DF_q q := by
    have hd1 := ((contDiff_pi.mpr fun b ↦ contDiff_eval_mvPoly' (G b)).differentiable
      (by simp) q).hasFDerivAt
    have hd2 : HasFDerivAt (fun x ↦ π_K (x - q)) π_K q := by
      simp_rw [map_sub]
      exact π_K.hasFDerivAt.sub_const (π_K q)
    exact hd1.prodMk hd2
  have hF_strict : HasStrictFDerivAt F_map DF_q q :=
    hF_cd.contDiffAt.hasStrictFDerivAt hF_fderiv (by simp)
  have hDF_inj : Function.Injective DF_q := by
    rw [injective_iff_map_eq_zero]; intro dx hdx
    have hdx_K : dx ∈ K := by
      have hfst := congrArg Prod.fst hdx
      change (TauCeti.jacobiMatrixAt G q).mulVec dx = 0
      simpa [DF_q, fderiv_eval_family_apply] using hfst
    have h2 : π_K dx = 0 := congrArg Prod.snd hdx
    have hproj : π_K (⟨dx, hdx_K⟩ : K) = ⟨dx, hdx_K⟩ :=
      Submodule.projectionOnto_apply_left hK_compl ⟨dx, hdx_K⟩
    exact congrArg Subtype.val (hproj.symm.trans h2)
  have hdim_eq : Module.finrank ℝ (Fin d → ℝ) = Module.finrank ℝ ((Fin m → ℝ) × K) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker L_G
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrk
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    exact hrk.symm
  let eL : (Fin d → ℝ) ≃L[ℝ] (Fin m → ℝ) × K :=
    (LinearEquiv.ofBijective DF_q.toLinearMap
      ⟨hDF_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim_eq).mp
        hDF_inj⟩).toContinuousLinearEquiv
  have heL : (eL : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) × K) = DF_q :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  have hse : HasStrictFDerivAt F_map (eL : (Fin d → ℝ) →L[ℝ] (Fin m → ℝ) × K) q :=
    heL.symm ▸ hF_strict
  have hv_K : v ∈ K := hv
  let inrK := ContinuousLinearMap.inr ℝ (Fin m → ℝ) K
  let line : ℝ → (Fin m → ℝ) × K := fun t ↦ inrK (t • ⟨v, hv_K⟩)
  let γ : ℝ → (Fin d → ℝ) := fun t ↦ hse.localInverse F_map eL q (line t)
  have hline_0 : line 0 = F_map q := by simp [line, inrK, hF_q]
  have hγ0 : γ 0 = q := by dsimp [γ]; rw [hline_0]; exact hse.localInverse_apply_image
  have hline_deriv : HasDerivAt line ((0 : Fin m → ℝ), (⟨v, hv_K⟩ : K)) 0 := by
    have hsm : HasDerivAt (fun t : ℝ ↦ t • (⟨v, hv_K⟩ : K)) ⟨v, hv_K⟩ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const (⟨v, hv_K⟩ : K)
    have hcomp := (inrK.hasFDerivAt (x := (0 : ℝ) • (⟨v, hv_K⟩ : K))).comp_hasDerivAt 0 hsm
    simpa [line, inrK, Function.comp_def] using hcomp
  have hinv_fderiv : HasFDerivAt (hse.localInverse F_map eL q)
      (eL.symm : ((Fin m → ℝ) × K) →L[ℝ] (Fin d → ℝ)) (line 0) := by
    rw [hline_0]; exact hse.to_localInverse.hasFDerivAt
  have heL_v : eL v = (0, ⟨v, hv_K⟩) := by
    change DF_q v = (0, ⟨v, hv_K⟩)
    refine Prod.ext (funext fun b ↦ ?_) ?_
    · simpa [DF_q, fderiv_eval_family_apply] using congrFun hv b
    · exact Submodule.projectionOnto_apply_left hK_compl ⟨v, hv_K⟩
  have hγ_deriv : HasDerivAt γ v 0 := by
    have hd := hinv_fderiv.comp_hasDerivAt 0 hline_deriv
    have hsymm : eL.symm (0, ⟨v, hv_K⟩) = v := by rw [← heL_v]; exact eL.symm_apply_apply v
    simpa [γ, Function.comp_def, hsymm] using hd
  have hev_right : ∀ᶠ t in 𝓝 0, F_map (γ t) = line t :=
    hline_deriv.continuousAt.eventually (hline_0 ▸ hse.eventually_right_inverse)
  refine ⟨γ, hγ0, hγ_deriv, hev_right.mono fun t ht ↦ ?_⟩
  rw [TauCeti.mem_affineZeroLocus]; intro b; exact congrFun (congrArg Prod.fst ht) b

/-- First-order optimality at an interior (`ε_s < eval q H_tot`) or boundary (`eval q H_tot = ε_s`)
maximizer of `x ↦ dotProduct c x` on `M_G ∩ U_nbhd ∩ {x | ε_s ≤ eval x H_tot}`. -/
private lemma rowSpan_at_maximizer_on_superlevel {d m : ℕ}
    (G : Fin m → MvPolynomial (Fin d) ℝ) (H_tot : MvPolynomial (Fin d) ℝ) (ε_s : ℝ)
    (c : Fin d → ℝ) {U_nbhd : Set (Fin d → ℝ)} (hU_open : IsOpen U_nbhd)
    {q : Fin d → ℝ} (hq_G : q ∈ TauCeti.affineZeroLocus G) (hq_U : q ∈ U_nbhd)
    (hsurj_G : Function.Surjective (TauCeti.jacobiMatrixAt G q).mulVec)
    (hmax : ∀ x ∈ TauCeti.affineZeroLocus G ∩ U_nbhd ∩ {x | ε_s ≤ eval x H_tot},
      dotProduct c x ≤ dotProduct c q) :
    (ε_s < eval q H_tot →
      ∃ lam : Fin m → ℝ, ∀ j : Fin d, c j = ∑ b : Fin m, lam b * eval q (pderiv j (G b))) ∧
    (eval q H_tot = ε_s →
      Function.Surjective
        (TauCeti.jacobiMatrixAt
          (Fin.snoc G (H_tot - C ε_s) : Fin (m + 1) → MvPolynomial (Fin d) ℝ) q).mulVec →
      ∃ lam : Fin (m + 1) → ℝ, ∀ j : Fin d,
        c j = ∑ b : Fin (m + 1), lam b * eval q (pderiv j
          ((Fin.snoc G (H_tot - C ε_s) : Fin (m + 1) → MvPolynomial (Fin d) ℝ) b))) := by
  let L_lin : (Fin d → ℝ) →L[ℝ] ℝ :=
    ∑ j : Fin d, c j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j
  have hL_eq : ∀ x : Fin d → ℝ, L_lin x = dotProduct c x := fun x ↦ by
    simp [L_lin, dotProduct, smul_eq_mul]
  constructor
  · intro hlt
    have hopen_int : IsOpen (U_nbhd ∩ {x : Fin d → ℝ | ε_s < eval x H_tot}) :=
      hU_open.inter (isOpen_lt continuous_const (continuous_eval H_tot))
    simp_rw [← TauCeti.jacobiMatrixAt_apply]
    refine exists_rowSpan_of_ker_orthog (TauCeti.jacobiMatrixAt G q) c fun v hv ↦ ?_
    obtain ⟨γ, hγ0, hγ_deriv, hγ_G⟩ := exists_tangent_curve_affineZeroLocus G hq_G hsurj_G hv
    have hγ_open : ∀ᶠ t in 𝓝 0, γ t ∈ U_nbhd ∩ {x : Fin d → ℝ | ε_s < eval x H_tot} :=
      hγ_deriv.continuousAt.eventually (hγ0.symm ▸ hopen_int.mem_nhds ⟨hq_U, hlt⟩)
    have hloc_max : IsLocalMax (fun t ↦ L_lin (γ t)) 0 :=
      (hγ_G.and hγ_open).mono fun t ⟨htG, htU, htH⟩ ↦ by
        dsimp only; rw [hγ0, hL_eq, hL_eq]
        have ht_le : ε_s ≤ eval (γ t) H_tot := le_of_lt (htH : ε_s < eval (γ t) H_tot)
        exact hmax (γ t) ⟨⟨htG, htU⟩, ht_le⟩
    have hderiv_L : HasDerivAt (fun t ↦ L_lin (γ t)) (dotProduct c v) 0 := by
      have hd := (L_lin.hasFDerivAt (x := γ 0)).comp_hasDerivAt 0 hγ_deriv
      simpa [Function.comp_def, hL_eq v] using hd
    exact hloc_max.hasDerivAt_eq_zero hderiv_L
  · intro hEq hsurj_E2
    let E2 : Fin (m + 1) → MvPolynomial (Fin d) ℝ := Fin.snoc G (H_tot - C ε_s)
    change ∃ lam : Fin (m + 1) → ℝ,
      ∀ j : Fin d, c j = ∑ b : Fin (m + 1), lam b * eval q (pderiv j (E2 b))
    simp_rw [← TauCeti.jacobiMatrixAt_apply]
    refine exists_rowSpan_of_ker_orthog (TauCeti.jacobiMatrixAt E2 q) c fun v hv ↦ ?_
    obtain ⟨v_pos, hv_pos⟩ := hsurj_E2 (Fin.snoc 0 1)
    have hv_G : (TauCeti.jacobiMatrixAt G q).mulVec v = 0 := funext fun b ↦ by
      simpa [E2, TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct] using
        congrFun hv b.castSucc
    have hv_H : ∑ j : Fin d, eval q (pderiv j H_tot) * v j = 0 := by
      simpa [E2, TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct] using
        congrFun hv (Fin.last m)
    have hvpos_G : (TauCeti.jacobiMatrixAt G q).mulVec v_pos = 0 := funext fun b ↦ by
      simpa [E2, TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct] using
        congrFun hv_pos b.castSucc
    have hvpos_H : ∑ j : Fin d, eval q (pderiv j H_tot) * v_pos j = 1 := by
      simpa [E2, TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct] using
        congrFun hv_pos (Fin.last m)
    have hineq : ∀ s_sign η : ℝ, 0 < η →
        s_sign * dotProduct c v + η * dotProduct c v_pos ≤ 0 := fun s_sign η hη ↦ by
      let w_dir : Fin d → ℝ := s_sign • v + η • v_pos
      have hw_G : (TauCeti.jacobiMatrixAt G q).mulVec w_dir = 0 := by
        change (TauCeti.jacobiMatrixAt G q).mulVecLin (s_sign • v + η • v_pos) = 0
        rw [map_add, map_smul, map_smul]
        rw [show (TauCeti.jacobiMatrixAt G q).mulVecLin v = 0 from hv_G,
          show (TauCeti.jacobiMatrixAt G q).mulVecLin v_pos = 0 from hvpos_G]
        simp
      obtain ⟨γ, hγ0, hγ_deriv, hγ_G⟩ := exists_tangent_curve_affineZeroLocus G hq_G hsurj_G hw_G
      have hH_deriv : HasDerivAt (fun t ↦ eval (γ t) H_tot) η 0 := by
        have hd1 := (H_tot.hasFDerivAt_eval (γ 0)).comp_hasDerivAt 0 hγ_deriv
        have hval : (∑ j : Fin d, eval (γ 0) (pderiv j H_tot) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) w_dir = η := by
          rw [hγ0]
          simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
            w_dir, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have hlin : (∑ j : Fin d, eval q (pderiv j H_tot) * (s_sign * v j + η * v_pos j)) =
              s_sign * (∑ j : Fin d, eval q (pderiv j H_tot) * v j) +
                η * (∑ j : Fin d, eval q (pderiv j H_tot) * v_pos j) := by
            simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [hlin, hv_H, hvpos_H]; ring
        simpa [Function.comp_def, hval] using hd1
      have hslope_H : Tendsto (fun t ↦ (eval (γ t) H_tot - ε_s) / t) (𝓝[>] 0) (𝓝 η) := by
        simpa [hγ0, hEq, div_eq_inv_mul, smul_eq_mul] using hH_deriv.tendsto_slope_zero_right
      have hev_H_gt : ∀ᶠ t in 𝓝[>] (0 : ℝ), ε_s < eval (γ t) H_tot :=
        ((hslope_H.eventually (lt_mem_nhds hη)).and self_mem_nhdsWithin).mono
          fun t ⟨hdiv_pos, ht_pos⟩ ↦ by
            have hdiv : 0 < (eval (γ t) H_tot - ε_s) / t := hdiv_pos
            linarith [(div_pos_iff_of_pos_right (ht_pos : 0 < t)).mp hdiv]
      have hev_U : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ TauCeti.affineZeroLocus G ∧ γ t ∈ U_nbhd :=
        eventually_nhdsWithin_of_eventually_nhds
          (hγ_G.and (hγ_deriv.continuousAt.eventually (hγ0.symm ▸ hU_open.mem_nhds hq_U)))
      have hL_deriv : HasDerivAt (fun t ↦ L_lin (γ t))
          (s_sign * dotProduct c v + η * dotProduct c v_pos) 0 := by
        have hd := (L_lin.hasFDerivAt (x := γ 0)).comp_hasDerivAt 0 hγ_deriv
        have hval : L_lin w_dir = s_sign * dotProduct c v + η * dotProduct c v_pos := by
          rw [hL_eq]
          simp [w_dir, dotProduct, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, mul_left_comm]
        simpa [Function.comp_def, hval] using hd
      have hslope_L : Tendsto (fun t ↦ (L_lin (γ t) - L_lin (γ 0)) / t) (𝓝[>] 0)
          (𝓝 (s_sign * dotProduct c v + η * dotProduct c v_pos)) := by
        simpa [div_eq_inv_mul, smul_eq_mul] using hL_deriv.tendsto_slope_zero_right
      have hev_nonpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), (L_lin (γ t) - L_lin (γ 0)) / t ≤ 0 :=
        (((hev_U.and hev_H_gt).and self_mem_nhdsWithin).mono fun t ⟨⟨⟨htG, htU⟩, htH⟩, ht_pos⟩ ↦ by
          have hle : L_lin (γ t) ≤ L_lin (γ 0) := by
            rw [hγ0, hL_eq, hL_eq]; exact hmax (γ t) ⟨⟨htG, htU⟩, htH.le⟩
          exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (ht_pos : 0 < t).le)
      exact le_of_tendsto hslope_L hev_nonpos
    have hle_zero : ∀ s_sign : ℝ, s_sign * dotProduct c v ≤ 0 := fun s_sign ↦ by
      by_contra hpos; push Not at hpos
      let η : ℝ := (s_sign * dotProduct c v) / (2 * (|dotProduct c v_pos| + 1))
      have h1 := hineq s_sign η (div_pos hpos (by positivity))
      have habs : η * |dotProduct c v_pos| < s_sign * dotProduct c v := by
        dsimp [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        have := abs_nonneg (dotProduct c v_pos); nlinarith
      have hneg_bd : -(η * |dotProduct c v_pos|) ≤ η * dotProduct c v_pos := by
        have := neg_abs_le (dotProduct c v_pos); have : 0 < η := div_pos hpos (by positivity)
        nlinarith
      linarith
    linarith [show dotProduct c v ≤ 0 by simpa using hle_zero 1,
      show -dotProduct c v ≤ 0 by simpa using hle_zero (-1)]

end TangentOptimality

/-! ### 3. Simultaneous Sard Regular Value Selection -/

section SimultaneousSard

private lemma exists_mem_open_compl_null {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure]
    {U Bad : Set E} (hU_open : IsOpen U) (hU_ne : U.Nonempty) (hBad : μ Bad = 0) :
    ∃ y ∈ U, y ∉ Bad := by
  have hU_pos : μ U ≠ 0 := hU_open.measure_ne_zero μ hU_ne
  have hdiff_ne : μ (U \ Bad) ≠ 0 := fun h0 ↦ hU_pos <| measure_mono_null
    (fun x hx ↦ by
      by_cases hxB : x ∈ Bad
      · exact Or.inr hxB
      · exact Or.inl ⟨hx, hxB⟩)
    (measure_union_null h0 hBad)
  obtain ⟨y, hyU, hyB⟩ := nonempty_of_measure_ne_zero hdiff_ne
  exact ⟨y, hyU, hyB⟩

private lemma exists_simultaneous_regular_value {d m : ℕ}
    (G_0 : Fin m → MvPolynomial (Fin d) ℝ) (H_tot : MvPolynomial (Fin d) ℝ)
    {τ_w a_lo a_hi : ℝ} (hτ_pos : 0 < τ_w) (ha_lt : a_lo < a_hi) :
    ∃ (w : Fin m → ℝ) (ε_s : ℝ),
      (∀ b : Fin m, |w b| < τ_w) ∧ a_lo < ε_s ∧ ε_s < a_hi ∧
      (∀ x ∈ TauCeti.affineZeroLocus (fun b ↦ G_0 b - C (w b)),
        Function.Surjective (TauCeti.jacobiMatrixAt (fun b ↦ G_0 b - C (w b)) x).mulVec) ∧
      ∀ x ∈ TauCeti.affineZeroLocus
          (Fin.snoc (fun b ↦ G_0 b - C (w b)) (H_tot - C ε_s) :
            Fin (m + 1) → MvPolynomial (Fin d) ℝ),
        Function.Surjective
          (TauCeti.jacobiMatrixAt
            (Fin.snoc (fun b ↦ G_0 b - C (w b)) (H_tot - C ε_s) :
              Fin (m + 1) → MvPolynomial (Fin d) ℝ) x).mulVec := by
  let P_all : Fin (m + 1) → MvPolynomial (Fin d) ℝ := Fin.snoc G_0 H_tot
  let Φ_vert : (Fin d → ℝ) → (Fin m → ℝ) := fun x b ↦ eval x (G_0 b)
  let Φ_all : (Fin d → ℝ) → (Fin (m + 1) → ℝ) := fun x idx ↦ eval x (P_all idx)
  have hΦv_cd : ContDiff ℝ ∞ Φ_vert := contDiff_pi.mpr fun b ↦ contDiff_eval_mvPoly' (G_0 b)
  have hΦa_cd : ContDiff ℝ ∞ Φ_all := contDiff_pi.mpr fun idx ↦ contDiff_eval_mvPoly' (P_all idx)
  let Crit_v : Set (Fin m → ℝ) := Φ_vert '' {x | ¬ Function.Surjective (fderiv ℝ Φ_vert x)}
  let Crit_a : Set (Fin (m + 1) → ℝ) := Φ_all '' {x | ¬ Function.Surjective (fderiv ℝ Φ_all x)}
  have hCrit_v_null : volume Crit_v = 0 :=
    hΦv_cd.addHaar_image_criticalPoints_eq_zero (ν := volume) (by simp)
  have hCrit_a_null : volume Crit_a = 0 :=
    hΦa_cd.addHaar_image_criticalPoints_eq_zero (ν := volume) (by simp)
  let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hCyl_null : volume (e_split ⁻¹' ((Set.univ : Set ℝ) ×ˢ Crit_v)) = 0 := by
    rw [(MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ)
      (Fin.last m)).measure_preimage_emb e_split.measurableEmbedding,
      show (volume : Measure (ℝ × (Fin m → ℝ))) = volume.prod volume from rfl,
      Measure.prod_prod, hCrit_v_null, mul_zero]
  let Box_all : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ
    (Fin.snoc (fun _ : Fin m ↦ Set.Ioo (-τ_w) τ_w) (Set.Ioo a_lo a_hi))
  have hBox_open : IsOpen Box_all :=
    isOpen_set_pi finite_univ fun idx _ ↦ Fin.lastCases
      (by simp only [Fin.snoc_last]; exact isOpen_Ioo)
      (fun _ ↦ by simp only [Fin.snoc_castSucc]; exact isOpen_Ioo) idx
  have hBox_ne : Box_all.Nonempty :=
    ⟨Fin.snoc 0 ((a_lo + a_hi) / 2), fun idx _ ↦ Fin.lastCases
      (by simp only [Fin.snoc_last, mem_Ioo]; constructor <;> linarith)
      (fun _ ↦ by simp only [Fin.snoc_castSucc, Pi.zero_apply, mem_Ioo]; constructor <;> linarith)
      idx⟩
  obtain ⟨v_reg, hv_box, hv_not_bad⟩ :=
    exists_mem_open_compl_null volume hBox_open hBox_ne (measure_union_null hCyl_null hCrit_a_null)
  let w : Fin m → ℝ := Fin.init v_reg
  let ε_s : ℝ := v_reg (Fin.last m)
  have hw_abs : ∀ b : Fin m, |w b| < τ_w := fun b ↦ by
    have hb := hv_box b.castSucc trivial
    simp only [Fin.snoc_castSucc, mem_Ioo] at hb
    exact abs_lt.mpr hb
  have hε_int : a_lo < ε_s ∧ ε_s < a_hi := by
    have hl := hv_box (Fin.last m) trivial
    simpa only [Fin.snoc_last, mem_Ioo] using hl
  have hw_reg : w ∉ Crit_v := fun h ↦ hv_not_bad <| Or.inl <| by
    have hsnd : (e_split v_reg).2 = w := by
      ext b; simp [e_split, MeasurableEquiv.piFinSuccAbove, w, Fin.init]
    exact ⟨trivial, hsnd.symm ▸ h⟩
  have hva_reg : v_reg ∉ Crit_a := fun h ↦ hv_not_bad (Or.inr h)
  refine ⟨w, ε_s, hw_abs, hε_int.1, hε_int.2, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [surjective_jacobiMatrixAt_sub_const_iff]
    by_contra hns; apply hw_reg
    refine ⟨x, hns, funext fun b ↦ ?_⟩
    simpa [Φ_vert, sub_eq_zero] using (TauCeti.mem_affineZeroLocus.mp hx) b
  · have hEq_fam : (Fin.snoc (fun b ↦ G_0 b - C (w b)) (H_tot - C ε_s) :
        Fin (m + 1) → MvPolynomial (Fin d) ℝ) = fun idx ↦ P_all idx - C (v_reg idx) := by
      ext idx; refine Fin.lastCases ?_ (fun b ↦ ?_) idx <;> simp [P_all, w, ε_s, Fin.init]
    rw [hEq_fam, surjective_jacobiMatrixAt_sub_const_iff]
    by_contra hns; apply hva_reg
    refine ⟨x, hns, funext fun idx ↦ ?_⟩
    have hidx := (TauCeti.mem_affineZeroLocus.mp hx) idx
    rw [hEq_fam] at hidx
    simpa [Φ_all, sub_eq_zero] using hidx

end SimultaneousSard

/-! ### 4. Proof of the Component Bounds -/

section MainTheorem

private lemma compact_euclidClosedBall {m : ℕ} (ρ : ℝ) :
    IsCompact {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 ≤ ρ ^ 2} := by
  let eLp : (Fin m → ℝ) ≃ₜ EuclideanSpace ℝ (Fin m) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.toHomeomorph
  have hEq : {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 ≤ ρ ^ 2} =
      eLp ⁻¹' Metric.closedBall 0 |ρ| := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    have hnorm : ‖eLp z‖ ^ 2 = ∑ b : Fin m, (z b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [eLp, Real.norm_eq_abs, sq_abs]
    rw [← hnorm, ← sq_abs ρ, sq_le_sq, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (abs_nonneg _)]
  rw [hEq]; exact eLp.isClosedEmbedding.isCompact_preimage (isCompact_closedBall 0 |ρ|)

private lemma compact_euclidSphere {m : ℕ} (ρ : ℝ) :
    IsCompact {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 = ρ ^ 2} := by
  have hEq : {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 = ρ ^ 2} =
      {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 ≤ ρ ^ 2} ∩
        {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 = ρ ^ 2} :=
    (Set.inter_eq_self_of_subset_right fun _ h ↦ le_of_eq h).symm
  rw [hEq]
  exact (compact_euclidClosedBall ρ).inter_right
    (isClosed_eq (by fun_prop : Continuous fun z : Fin m → ℝ ↦ ∑ b, (z b) ^ 2)
      (continuous_const (y := ρ ^ 2)))

private lemma polar_nat_bound_one {d e' m k' k D q : ℕ}
    (hd : 0 < d) (he' : 0 < e') (hm : m ≤ d) (hk'_d : k' ≤ d) (hD : 1 ≤ D)
    (hq : q ≤ d ^ m * e' ^ m * (m * e') ^ k') :
    q ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := by
  have hd_pow : d ^ m ≤ d ^ d := Nat.pow_le_pow_right hd hm
  have he_pow : e' ^ m ≤ e' ^ d := Nat.pow_le_pow_right he' hm
  have hbase_le : (m * e') ^ k' ≤ ((d + 2) * e' + 3) ^ d :=
    (Nat.pow_le_pow_left
      (Nat.le_add_right_of_le (Nat.mul_le_mul_right e' (hm.trans (Nat.le_add_right d 2)))) k').trans
      (Nat.pow_le_pow_right (by omega) hk'_d)
  calc q ≤ d ^ m * e' ^ m * (m * e') ^ k' := hq
    _ ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d :=
        Nat.mul_le_mul (Nat.mul_le_mul hd_pow he_pow) hbase_le
    _ = d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * 1 := (mul_one _).symm
    _ ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k :=
        Nat.mul_le_mul_left _ (Nat.one_le_pow k D hD)

private lemma polar_nat_bound_two {d e' m k' k D q : ℕ}
    (hd : 0 < d) (he' : 0 < e') (hm1 : m + 1 ≤ d) (hk'_pos : 0 < k')
    (hk'_k : k' ≤ k) (hk_d : k ≤ d) (hD : 1 ≤ D)
    (hq : q ≤ d ^ (m + 1) * (e' ^ m * ((2 * e' + 3) * D)) *
      (m * e' + (2 * e' + 3) * D) ^ (k' - 1)) :
    q ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := by
  have hm : m ≤ d := by omega
  have hd_pow : d ^ (m + 1) ≤ d ^ d := Nat.pow_le_pow_right hd hm1
  have he_pow : e' ^ m ≤ e' ^ d := Nat.pow_le_pow_right he' hm
  let C_sum : ℕ := (d + 2) * e' + 3
  let B_H : ℕ := 2 * e' + 3
  have hBH_le : B_H ≤ C_sum :=
    Nat.add_le_add_right (Nat.mul_le_mul_right e' (Nat.le_add_left 2 d)) 3
  have hsum_le : m * e' + B_H * D ≤ C_sum * D := by
    have hmD : m * e' ≤ d * e' * D :=
      (Nat.mul_le_mul_right e' hm).trans ((mul_one _).symm.le.trans (Nat.mul_le_mul_left _ hD))
    have hCD : d * e' * D + B_H * D = C_sum * D := by dsimp [C_sum, B_H]; ring
    omega
  have hpow_sum : (m * e' + B_H * D) ^ (k' - 1) ≤ C_sum ^ (k' - 1) * D ^ (k' - 1) :=
    (Nat.pow_le_pow_left hsum_le (k' - 1)).trans_eq (Nat.mul_pow C_sum D (k' - 1))
  have hC_pow : C_sum * C_sum ^ (k' - 1) ≤ C_sum ^ d := by
    rw [← pow_succ', show (k' - 1) + 1 = k' by omega]
    exact Nat.pow_le_pow_right (by dsimp [C_sum]; omega) (hk'_k.trans hk_d)
  have hD_pow : D * D ^ (k' - 1) ≤ D ^ k := by
    rw [← pow_succ', show (k' - 1) + 1 = k' by omega]
    exact Nat.pow_le_pow_right hD hk'_k
  calc q ≤ d ^ (m + 1) * (e' ^ m * (B_H * D)) * (m * e' + B_H * D) ^ (k' - 1) := hq
    _ ≤ d ^ d * (e' ^ d * (C_sum * D)) * (C_sum ^ (k' - 1) * D ^ (k' - 1)) :=
        Nat.mul_le_mul
          (Nat.mul_le_mul hd_pow (Nat.mul_le_mul he_pow (Nat.mul_le_mul_right D hBH_le)))
          hpow_sum
    _ = d ^ d * e' ^ d * (C_sum * C_sum ^ (k' - 1)) * (D * D ^ (k' - 1)) := by ring
    _ ≤ d ^ d * e' ^ d * C_sum ^ d * D ^ k :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hC_pow) hD_pow

private lemma polar_nat_sum_eq {d e' k D q1 q2 n : ℕ}
    (hn : n ≤ q1 + q2)
    (hq1 : q1 ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k)
    (hq2 : q2 ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k) :
    n ≤ 2 * d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := by
  calc n ≤ q1 + q2 := hn
    _ ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k +
        d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := Nat.add_le_add hq1 hq2
    _ = 2 * d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := by ring

private lemma polar_nat_total_eq (d e k D : ℕ) (hd : 0 < d) :
    2 ^ d * (2 * d ^ d * (max (2 * e) 1) ^ d * ((d + 2) * max (2 * e) 1 + 3) ^ d * D ^ k) =
      varietyPosComponentConst d e * D ^ k := by
  have hd_max : max (d ^ d) 1 = d ^ d := max_eq_left (Nat.one_le_pow d d hd)
  dsimp [varietyPosComponentConst]
  rw [hd_max, pow_succ]; ring

/-- **Positive sign-component bound on lower-dimensional real algebraic sets**
(Barone--Basu / Warren--Milnor--Thom): for `V = TauCeti.affineZeroLocus f ⊆ (Fin d → ℝ)` defined
by polynomials of total degree at most `e` with `TauCeti.semialgebraicDim V ≤ (k : WithBot ℕ∞)`
(`k ≤ d`) and any polynomial `P` of total degree at most `D ≥ 1`,
`Nat.card (ConnectedComponents ↥(V ∩ {x | 0 < eval x P})) ≤ varietyPosComponentConst d e * D ^ k`.
-/
theorem card_connectedComponents_affineZeroLocus_inter_pos_le {d r e k D : ℕ}
    (hk : k ≤ d) (f : Fin r → MvPolynomial (Fin d) ℝ) (hf_deg : ∀ i, (f i).totalDegree ≤ e)
    (hV_dim : TauCeti.semialgebraicDim (TauCeti.affineZeroLocus f) ≤ (k : WithBot ℕ∞))
    (hD : 1 ≤ D) (P : MvPolynomial (Fin d) ℝ) (hP_deg : P.totalDegree ≤ D) :
    Nat.card (ConnectedComponents ↥(TauCeti.affineZeroLocus f ∩ {x | 0 < eval x P})) ≤
      varietyPosComponentConst d e * D ^ k := by
  classical
  let V := TauCeti.affineZeroLocus f
  let S_pos := V ∩ {x : Fin d → ℝ | 0 < eval x P}
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · have _ : Subsingleton ↥S_pos := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
    have _ : Subsingleton (ConnectedComponents ↥S_pos) :=
      Function.Surjective.subsingleton ConnectedComponents.surjective_coe
    have hle1 : Nat.card (ConnectedComponents ↥S_pos) ≤ 1 :=
      Finite.card_le_one_iff_subsingleton.mpr inferInstance
    have h1 : 1 ≤ varietyPosComponentConst 0 e * D ^ k :=
      Nat.one_le_iff_ne_zero.mpr (mul_ne_zero
        (Nat.one_le_iff_ne_zero.mp (one_le_varietyPosComponentConst 0 e))
        (pow_ne_zero k (by omega)))
    exact hle1.trans h1
  let F : MvPolynomial (Fin d) ℝ := ∑ i : Fin r, f i ^ 2
  have hF_deg : F.totalDegree ≤ 2 * e := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    have hpow : (f i ^ 2).totalDegree ≤ 2 * (f i).totalDegree := by
      simpa [sq, two_mul] using totalDegree_mul (f i) (f i)
    exact hpow.trans (Nat.mul_le_mul_left 2 (hf_deg i))
  have hF_nonneg : ∀ x : Fin d → ℝ, 0 ≤ eval x F := fun x ↦ by
    simp only [F, map_sum, map_pow]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hF_zero_iff : ∀ x : Fin d → ℝ, eval x F = 0 ↔ x ∈ V := fun x ↦ by
    rw [TauCeti.mem_affineZeroLocus]; simp only [F, map_sum, map_pow]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp
  have hV_sa : TauCeti.IsSemialgebraic V := isSemialgebraic_affineZeroLocus_fin f
  have hS_sa : TauCeti.IsSemialgebraic S_pos := hV_sa.inter (TauCeti.isSemialgebraic_eval_pos P)
  have _ : Finite (ConnectedComponents ↥S_pos) :=
    finite_connectedComponents_of_isSemialgebraic hS_sa
  set N := Nat.card (ConnectedComponents ↥S_pos)
  rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
  · omega
  have _ : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
  let eCC : Fin N ≃ ConnectedComponents ↥S_pos := (Finite.equivFinOfCardEq rfl).symm
  choose x_rep hx_rep using fun s : Fin N ↦ ConnectedComponents.surjective_coe (eCC s)
  let W_all : Fin N → Set (Fin d → ℝ) := fun s ↦ connectedComponentIn S_pos (x_rep s).val
  choose I_of x_wit U_iso h_wit using fun s : Fin N ↦
    exists_coord_isolated_witness hV_sa hV_dim P (x_rep s).property
  have hx_wit_S : ∀ s : Fin N, x_wit s ∈ S_pos := fun s ↦
    connectedComponentIn_subset S_pos (x_rep s).val (h_wit s).2.1
  -- Step 3: Global ball damping, disjoint open component separation, and `F`-penalty `H_tot`.
  let R : ℝ := 2 + ∑ s : Fin N, ∑ j : Fin d, |x_wit s j|
  have hR_ge_two : 2 ≤ R := by
    have : 0 ≤ ∑ s : Fin N, ∑ j : Fin d, |x_wit s j| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have _hR_pos : 0 < R := by linarith
  have hxw_sq_lt : ∀ s : Fin N, ∑ j : Fin d, (x_wit s j) ^ 2 < (R - 1) ^ 2 := fun s ↦ by
    let Ss : ℝ := ∑ j : Fin d, |x_wit s j|
    have hSs_nn : 0 ≤ Ss := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hSs_lt : Ss < R - 1 := by
      have hle : Ss ≤ ∑ s' : Fin N, ∑ j : Fin d, |x_wit s' j| :=
        Finset.single_le_sum (f := fun s' : Fin N ↦ ∑ j : Fin d, |x_wit s' j|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
      linarith
    have hsum_le : ∑ j : Fin d, (x_wit s j) ^ 2 ≤ Ss ^ 2 := by
      rw [show (∑ j : Fin d, (x_wit s j) ^ 2) = ∑ j : Fin d, |x_wit s j| ^ 2 from
        Finset.sum_congr rfl fun j _ ↦ (sq_abs _).symm]
      dsimp only [Ss]
      induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have := abs_nonneg (x_wit s a)
        have : 0 ≤ ∑ j ∈ t, |x_wit s j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        nlinarith
    exact hsum_le.trans_lt (sq_lt_sq.mpr
      (by rw [abs_of_nonneg hSs_nn, abs_of_pos (by linarith)]; exact hSs_lt))
  let B_closed : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∑ j : Fin d, (y j) ^ 2 ≤ R ^ 2}
  let B_open : Set (Fin d → ℝ) := {y : Fin d → ℝ | ∑ j : Fin d, (y j) ^ 2 < R ^ 2}
  have hBc_compact : IsCompact B_closed := compact_euclidClosedBall R
  have hBo_open : IsOpen B_open :=
    isOpen_lt (by fun_prop : Continuous fun y : Fin d → ℝ ↦ ∑ j, (y j) ^ 2) continuous_const
  let ballPoly : MvPolynomial (Fin d) ℝ := ∑ j : Fin d, X j ^ 2
  have hball_deg : ballPoly.totalDegree ≤ 2 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    have hpow : (X j ^ 2 : MvPolynomial (Fin d) ℝ).totalDegree ≤
        2 * (X j : MvPolynomial (Fin d) ℝ).totalDegree := by
      simpa [sq, two_mul] using totalDegree_mul (X j : MvPolynomial (Fin d) ℝ) (X j)
    rwa [totalDegree_X] at hpow
  let H_tilde : MvPolynomial (Fin d) ℝ := P * (C (R ^ 2) - ballPoly)
  have hHtilde_deg : H_tilde.totalDegree ≤ D + 2 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add hP_deg ?_)
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ hball_deg)
    rw [totalDegree_C]; exact Nat.zero_le 2
  have hHtilde_pos_wit : ∀ s : Fin N, 0 < eval (x_wit s) H_tilde := fun s ↦ by
    have hsq_s : ∑ j : Fin d, (x_wit s j) ^ 2 < R ^ 2 := (hxw_sq_lt s).trans (by nlinarith)
    have hval : eval (x_wit s) H_tilde =
        eval (x_wit s) P * (R ^ 2 - ∑ j : Fin d, (x_wit s j) ^ 2) := by simp [H_tilde, ballPoly]
    rw [hval]; exact mul_pos (hx_wit_S s).2 (sub_pos.mpr hsq_s)
  let ε₀ : ℝ := (Finset.univ.inf' Finset.univ_nonempty fun s : Fin N ↦ eval (x_wit s) H_tilde) / 2
  have hε₀_pos : 0 < ε₀ :=
    half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hHtilde_pos_wit s)
  have hε₀_wit : ∀ s : Fin N, 2 * ε₀ ≤ eval (x_wit s) H_tilde := fun s ↦ by
    have := Finset.inf'_le (fun s' : Fin N ↦ eval (x_wit s') H_tilde) (Finset.mem_univ s)
    dsimp [ε₀]; linarith
  -- Every `y ∈ V ∩ B_closed ∩ {ε₀ ≤ H_tilde}` lies in `S_pos` and `B_open`.
  have hVBH_sub : ∀ y ∈ V ∩ B_closed ∩ {y | ε₀ ≤ eval y H_tilde}, y ∈ S_pos ∧ y ∈ B_open := by
    rintro y ⟨⟨hyV, hyB⟩, hyH⟩
    have hH_val : eval y H_tilde = eval y P * (R ^ 2 - ∑ j : Fin d, (y j) ^ 2) := by
      simp [H_tilde, ballPoly]
    have hprod_pos : 0 < eval y P * (R ^ 2 - ∑ j : Fin d, (y j) ^ 2) :=
      hH_val ▸ hε₀_pos.trans_le hyH
    have hdiff_ne : R ^ 2 - ∑ j : Fin d, (y j) ^ 2 ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
    have hdiff_pos : 0 < R ^ 2 - ∑ j : Fin d, (y j) ^ 2 :=
      lt_of_le_of_ne (sub_nonneg.mpr hyB) hdiff_ne.symm
    exact ⟨⟨hyV, (mul_pos_iff_of_pos_right hdiff_pos).mp hprod_pos⟩, sub_pos.mp hdiff_pos⟩
  let K_gl : Fin N → Set (Fin d → ℝ) :=
    fun s ↦ closure (W_all s) ∩ (V ∩ B_closed ∩ {y | ε₀ ≤ eval y H_tilde})
  have hKgl_eq : ∀ s : Fin N,
      K_gl s = W_all s ∩ (V ∩ B_closed ∩ {y | ε₀ ≤ eval y H_tilde}) := fun s ↦ by
    ext y
    refine ⟨fun ⟨hy_cl, hy_VBH⟩ ↦ ⟨?_, hy_VBH⟩, fun ⟨hyW, hy_VBH⟩ ↦ ⟨subset_closure hyW, hy_VBH⟩⟩
    have hyS : y ∈ S_pos := (hVBH_sub y hy_VBH).1
    obtain ⟨C_amb, hC_closed, hC_pre⟩ :=
      isClosed_induced_iff.mp (isClosed_connectedComponent (x := x_rep s))
    have hW_sub_C : W_all s ⊆ C_amb := by
      dsimp only [W_all]; rw [connectedComponentIn_eq_image (x_rep s).property]
      rintro _ ⟨z, hz, rfl⟩
      have hz_pre : z ∈ Subtype.val ⁻¹' C_amb := hC_pre.symm ▸ hz
      exact hz_pre
    have hy_C : y ∈ C_amb := (hC_closed.closure_subset_iff.mpr hW_sub_C) hy_cl
    have hy_pre : (⟨y, hyS⟩ : S_pos) ∈ Subtype.val ⁻¹' C_amb := hy_C
    have hy_cc : (⟨y, hyS⟩ : S_pos) ∈ connectedComponent (x_rep s) := hC_pre ▸ hy_pre
    dsimp only [W_all]; rw [connectedComponentIn_eq_image (x_rep s).property]
    exact ⟨⟨y, hyS⟩, hy_cc, rfl⟩
  have hKgl_compact : ∀ s : Fin N, IsCompact (K_gl s) := fun s ↦ by
    have hclosed_part : IsClosed (closure (W_all s) ∩ V ∩ {y | ε₀ ≤ eval y H_tilde}) :=
      (isClosed_closure.inter (TauCeti.isClosed_affineZeroLocus f isClosed_singleton)).inter
        (isClosed_le continuous_const (continuous_eval H_tilde))
    have hEq : K_gl s = B_closed ∩ (closure (W_all s) ∩ V ∩ {y | ε₀ ≤ eval y H_tilde}) := by
      ext y; simp only [K_gl, mem_inter_iff]; tauto
    rw [hEq]; exact hBc_compact.inter_right hclosed_part
  have hKgl_disj : Pairwise fun s₁ s₂ ↦ Disjoint (K_gl s₁) (K_gl s₂) := by
    intro s₁ s₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
    rw [hKgl_eq s₁] at hy₁; rw [hKgl_eq s₂] at hy₂
    have hcc : W_all s₁ = W_all s₂ :=
      (connectedComponentIn_eq hy₁.1).trans (connectedComponentIn_eq hy₂.1).symm
    have heq_mk : ConnectedComponents.mk (x_rep s₁) = ConnectedComponents.mk (x_rep s₂) :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq
        (x_rep s₁).property (x_rep s₂).property).mpr hcc
    exact hne (eCC.injective ((hx_rep s₁).symm.trans (heq_mk.trans (hx_rep s₂))))
  have hVBH_cover : V ∩ B_closed ∩ {y | ε₀ ≤ eval y H_tilde} ⊆ ⋃ s : Fin N, K_gl s := by
    intro y hy
    have hyS : y ∈ S_pos := (hVBH_sub y hy).1
    let s : Fin N := eCC.symm (ConnectedComponents.mk ⟨y, hyS⟩)
    refine Set.mem_iUnion.mpr ⟨s, ?_⟩
    rw [hKgl_eq s]; refine ⟨?_, hy⟩
    have heq_mk : ConnectedComponents.mk (x_rep s) = ConnectedComponents.mk ⟨y, hyS⟩ :=
      (hx_rep s).trans (eCC.apply_symm_apply _)
    have hcc : W_all s = connectedComponentIn S_pos y :=
      (ConnectedComponents.coe_eq_coe_iff_connectedComponentIn_eq (x_rep s).property hyS).mp heq_mk
    rw [hcc]; exact mem_connectedComponentIn hyS
  have hsep_pair : ∀ (s₁ s₂ : Fin N), s₁ ≠ s₂ →
      ∃ (O₁ O₂ : Set (Fin d → ℝ)), IsOpen O₁ ∧ IsOpen O₂ ∧
        K_gl s₁ ⊆ O₁ ∧ K_gl s₂ ⊆ O₂ ∧ Disjoint O₁ O₂ :=
    fun s₁ s₂ hne ↦ SeparatedNhds.of_isCompact_isCompact
      (hKgl_compact s₁) (hKgl_compact s₂) (hKgl_disj hne)
  let O_pair₁ : Fin N → Fin N → Set (Fin d → ℝ) := fun s₁ s₂ ↦
    if h : s₁ = s₂ then Set.univ else (hsep_pair s₁ s₂ h).choose
  let O_pair₂ : Fin N → Fin N → Set (Fin d → ℝ) := fun s₁ s₂ ↦
    if h : s₁ = s₂ then Set.univ else (hsep_pair s₁ s₂ h).choose_spec.choose
  let U_gl : Fin N → Set (Fin d → ℝ) := fun s ↦
    B_open ∩ (⋂ t : Fin N, O_pair₁ s t) ∩ (⋂ t : Fin N, O_pair₂ t s)
  have hUgl_open : ∀ s : Fin N, IsOpen (U_gl s) := fun s ↦ by
    refine (hBo_open.inter (isOpen_iInter_of_finite fun t ↦ ?_)).inter
      (isOpen_iInter_of_finite fun t ↦ ?_)
    · dsimp [O_pair₁]; split_ifs with h
      · exact isOpen_univ
      · exact (hsep_pair s t h).choose_spec.choose_spec.1
    · dsimp [O_pair₂]; split_ifs with h
      · exact isOpen_univ
      · exact (hsep_pair t s h).choose_spec.choose_spec.2.1
  have hKgl_sub_U : ∀ s : Fin N, K_gl s ⊆ U_gl s := fun s y hy ↦ by
    refine ⟨⟨(hVBH_sub y hy.2).2, Set.mem_iInter.mpr fun t ↦ ?_⟩, Set.mem_iInter.mpr fun t ↦ ?_⟩
    · dsimp [O_pair₁]; split_ifs with h
      · exact trivial
      · exact (hsep_pair s t h).choose_spec.choose_spec.2.2.1 hy
    · dsimp [O_pair₂]; split_ifs with h
      · exact trivial
      · exact (hsep_pair t s h).choose_spec.choose_spec.2.2.2.1 hy
  have hUgl_disj : Pairwise fun s₁ s₂ ↦ Disjoint (U_gl s₁) (U_gl s₂) := by
    intro s₁ s₂ hne; rw [Set.disjoint_left]; intro y hy₁ hy₂
    have h1 : y ∈ O_pair₁ s₁ s₂ := Set.mem_iInter.mp hy₁.1.2 s₂
    have h2 : y ∈ O_pair₂ s₁ s₂ := Set.mem_iInter.mp hy₂.2 s₁
    simp only [O_pair₁, O_pair₂, hne, ↓reduceDIte] at h1 h2
    exact Set.disjoint_left.mp (hsep_pair s₁ s₂ hne).choose_spec.choose_spec.2.2.2.2 h1 h2
  let U_all : Set (Fin d → ℝ) := ⋃ s : Fin N, U_gl s
  let Out_comp : Set (Fin d → ℝ) := (B_closed ∩ {y | ε₀ ≤ eval y H_tilde}) \ U_all
  have hOut_compact : IsCompact Out_comp :=
    (hBc_compact.inter_right (isClosed_le continuous_const (continuous_eval H_tilde))).diff
      (isOpen_iUnion hUgl_open)
  have hF_pos_Out : ∀ y ∈ Out_comp, 0 < eval y F := fun y ⟨hyBH, hy_notU⟩ ↦ by
    refine lt_of_le_of_ne (hF_nonneg y) (Ne.symm fun h0 ↦ hy_notU ?_)
    obtain ⟨s, hs⟩ := Set.mem_iUnion.mp (hVBH_cover ⟨⟨(hF_zero_iff y).mp h0, hyBH.1⟩, hyBH.2⟩)
    exact Set.mem_iUnion.mpr ⟨s, hKgl_sub_U s hs⟩
  have hη_out_ex : ∃ η_out : ℝ, 0 < η_out ∧ ∀ y ∈ Out_comp, η_out ≤ eval y F := by
    rcases Out_comp.eq_empty_or_nonempty with h0 | hne_out
    · exact ⟨1, zero_lt_one, fun y hy ↦ (h0 ▸ hy).elim⟩
    · obtain ⟨y_m, hy_m, hmin⟩ :=
        hOut_compact.exists_isMinOn hne_out (continuous_eval F).continuousOn
      exact ⟨eval y_m F, hF_pos_Out y_m hy_m, fun y hy ↦ hmin hy⟩
  obtain ⟨η_out, hη_out_pos, hη_out_le⟩ := hη_out_ex
  have hBc_ne : B_closed.Nonempty := ⟨0, by simpa [B_closed] using sq_nonneg R⟩
  obtain ⟨y_maxH, _, hmaxH⟩ :=
    hBc_compact.exists_isMaxOn hBc_ne (continuous_eval H_tilde).continuousOn
  let M_H : ℝ := max 1 (eval y_maxH H_tilde)
  have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let α_pen : ℝ := 2 * M_H / η_out
  have hα_pos : 0 < α_pen := by positivity
  let H_tot : MvPolynomial (Fin d) ℝ := H_tilde - C α_pen * F
  let e' : ℕ := max (2 * e) 1
  let B_H : ℕ := 2 * e' + 3
  have hHtot_deg : H_tot.totalDegree ≤ B_H * D := by
    have he1 : 2 * e ≤ e' := le_max_left _ _
    have he2 : 1 ≤ e' := le_max_right _ _
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact hHtilde_deg.trans (by dsimp only [B_H]; nlinarith)
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      exact hF_deg.trans (by dsimp only [B_H]; nlinarith)
  have hHtot_sub_Uall : ∀ y ∈ B_closed, ε₀ ≤ eval y H_tot → y ∈ U_all := by
    intro y hyB hyH
    have hev : eval y H_tot = eval y H_tilde - α_pen * eval y F := by simp [H_tot]
    have hpen_nn : 0 ≤ α_pen * eval y F := mul_nonneg hα_pos.le (hF_nonneg y)
    have hyHt_ge : ε₀ ≤ eval y H_tilde := by linarith
    by_contra hy_notU
    have hy_out : y ∈ Out_comp := ⟨⟨hyB, hyHt_ge⟩, hy_notU⟩
    have hF_ge : η_out ≤ eval y F := hη_out_le y hy_out
    have hHt_le : eval y H_tilde ≤ M_H := (hmaxH hyB).trans (le_max_right _ _)
    have hpen_ge : 2 * M_H ≤ α_pen * eval y F := by
      calc 2 * M_H = α_pen * η_out := by dsimp [α_pen]; field_simp [hη_out_pos.ne']
        _ ≤ α_pen * eval y F := mul_le_mul_of_nonneg_left hF_ge hα_pos.le
    linarith
  let K_box : Fin N → Set (Fin d → ℝ) := fun s ↦ U_gl s ∩ {y | ε₀ ≤ eval y H_tot}
  have hKbox_compact : ∀ s : Fin N, IsCompact (K_box s) := fun s ↦ by
    have hEq : K_box s = B_closed ∩ closure (U_gl s) ∩ {y | ε₀ ≤ eval y H_tot} := by
      ext y
      refine ⟨fun ⟨hyU, hyH⟩ ↦ ?_, fun ⟨⟨hyB, hy_cl⟩, hyH⟩ ↦ ⟨?_, hyH⟩⟩
      · have hyBo : ∑ j : Fin d, (y j) ^ 2 < R ^ 2 := hyU.1.1
        exact ⟨⟨hyBo.le, subset_closure hyU⟩, hyH⟩
      · obtain ⟨s', hs'⟩ := Set.mem_iUnion.mp (hHtot_sub_Uall y hyB hyH)
        rcases eq_or_ne s' s with rfl | hne
        · exact hs'
        · exact False.elim (Set.disjoint_left.mp
            ((hUgl_disj hne.symm).closure_left (hUgl_open s')) hy_cl hs')
    rw [hEq]
    exact (hBc_compact.inter_right isClosed_closure).inter_right
      (isClosed_le continuous_const (continuous_eval H_tot))
  have hxw_Ugl : ∀ s : Fin N, x_wit s ∈ U_gl s ∧ 2 * ε₀ ≤ eval (x_wit s) H_tot := fun s ↦ by
    have hxK : x_wit s ∈ K_gl s := by
      rw [hKgl_eq s]
      have hx_Bc : x_wit s ∈ B_closed :=
        ((hxw_sq_lt s).trans (by nlinarith [hR_ge_two] : (R - 1) ^ 2 < R ^ 2)).le
      have hx_Ht : ε₀ ≤ eval (x_wit s) H_tilde := by linarith [hε₀_wit s, hε₀_pos]
      exact ⟨(h_wit s).2.1, ⟨(hx_wit_S s).1, hx_Bc⟩, hx_Ht⟩
    have hF0 : eval (x_wit s) F = 0 := (hF_zero_iff (x_wit s)).mpr (hx_wit_S s).1
    have hH_eq : eval (x_wit s) H_tot = eval (x_wit s) H_tilde := by simp [H_tot, hF0]
    exact ⟨hKgl_sub_U s hxK, hH_eq.symm ▸ hε₀_wit s⟩
  -- Step 4: Bound each coordinate-subset fiber `(Finset.univ.filter fun s ↦ I_of s = I).card`.
  let M_per_I : ℕ := 2 * d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k
  have hcard_per_I : ∀ I : Finset (Fin d),
      (Finset.univ.filter fun s : Fin N ↦ I_of s = I).card ≤ M_per_I := fun I ↦ by
    let S_I := Finset.univ.filter fun s : Fin N ↦ I_of s = I
    set N_I := S_I.card
    rcases Nat.eq_zero_or_pos N_I with hNI0 | hNI_pos
    · omega
    have _ : Nonempty (Fin N_I) := Fin.pos_iff_nonempty.mp hNI_pos
    let eSI : Fin N_I ≃ S_I := (Fintype.equivFinOfCardEq (by simp [N_I])).symm
    let idx_s : Fin N_I → Fin N := fun a ↦ (eSI a).val
    have hidx_inj : Function.Injective idx_s := fun a₁ a₂ h ↦ eSI.injective (Subtype.ext h)
    have hI_eq_zero : ∀ a : Fin N_I, I_of (idx_s a) = I :=
      fun a ↦ (Finset.mem_filter.mp (eSI a).property).2
    let k' : ℕ := I.card
    have hk'_le_k : k' ≤ k := by
      have h0 := (h_wit (idx_s ⟨0, hNI_pos⟩)).1; rwa [hI_eq_zero ⟨0, hNI_pos⟩] at h0
    have hk'_le_d : k' ≤ d := hk'_le_k.trans hk
    let m : ℕ := d - k'
    have hcompl_card : (Finset.univ \ I).card = m := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_fin]
    let vertEmb : Fin m ↪ Fin d := ((Finset.univ \ I).orderEmbOfFin hcompl_card).toEmbedding
    have hvert_notMem : ∀ b : Fin m, vertEmb b ∉ I := fun b ↦
      (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem (Finset.univ \ I) hcompl_card b)).2
    let vertLin : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) :=
      ∑ b : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) b).smulRight
        (Pi.single (vertEmb b) (1 : ℝ))
    have hvertLin_I : ∀ (z : Fin m → ℝ) (i : Fin d), i ∈ I → vertLin z i = 0 := fun z i hi ↦ by
      simp only [vertLin, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : i ≠ vertEmb b := fun hEq ↦ hvert_notMem b (hEq ▸ hi)
      simp [hne]
    have hvertLin_emb : ∀ (z : Fin m → ℝ) (b : Fin m), vertLin z (vertEmb b) = z b := fun z b ↦ by
      simp only [vertLin, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        have hne : vertEmb b ≠ vertEmb b' := fun h ↦ hb' (vertEmb.injective h).symm
        simp [hne]
      · intro hb; exact (hb (Finset.mem_univ b)).elim
    have hρ_ex : ∀ a : Fin N_I, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
        ∀ z : Fin m → ℝ, ∑ b : Fin m, (z b) ^ 2 ≤ ρ ^ 2 →
          x_wit (idx_s a) + vertLin z ∈
            U_gl (idx_s a) ∩ U_iso (idx_s a) ∩ {y | 3 * ε₀ / 2 < eval y H_tot} := fun a ↦ by
      let s := idx_s a
      let O_good := U_gl s ∩ U_iso s ∩ {y | 3 * ε₀ / 2 < eval y H_tot}
      have hO_open : IsOpen O_good :=
        ((hUgl_open s).inter (h_wit s).2.2.1).inter
          (isOpen_lt continuous_const (continuous_eval H_tot))
      have h0_mem : (0 : Fin m → ℝ) ∈ (fun z ↦ x_wit s + vertLin z) ⁻¹' O_good := by
        simp only [mem_preimage, map_zero, add_zero, O_good, mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨⟨(hxw_Ugl s).1, (h_wit s).2.2.2.1⟩, by linarith [(hxw_Ugl s).2]⟩
      have hcont : Continuous (fun z : Fin m → ℝ ↦ x_wit s + vertLin z) :=
        continuous_const.add vertLin.continuous
      obtain ⟨r_ball, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (hO_open.preimage hcont) 0 h0_mem
      let ρ := min 1 (r_ball / 2)
      have hρ_pos : 0 < ρ := lt_min zero_lt_one (half_pos hr_pos)
      refine ⟨ρ, hρ_pos, min_le_left _ _, fun z hz ↦ hr_sub ?_⟩
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr_pos]; intro b
      have hzb_sq : (z b) ^ 2 ≤ ρ ^ 2 :=
        (Finset.single_le_sum (f := fun b' : Fin m ↦ (z b') ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans hz
      rw [Real.norm_eq_abs]
      exact ((sq_le_sq.mp hzb_sq).trans_eq (abs_of_pos hρ_pos)).trans_lt
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos))
    choose ρ_of hρ_pos hρ_le_one hρ_mem using hρ_ex
    have hη_sph_ex : ∀ a : Fin N_I, ∃ η : ℝ, 0 < η ∧
        ∀ z : Fin m → ℝ, ∑ b : Fin m, (z b) ^ 2 = (ρ_of a) ^ 2 →
          η ≤ eval (x_wit (idx_s a) + vertLin z) F := fun a ↦ by
      let Sph := {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 = (ρ_of a) ^ 2}
      rcases Sph.eq_empty_or_nonempty with h0 | hne_sph
      · refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
        have hmem : z ∈ Sph := hz; rw [h0] at hmem; exact hmem.elim
      have hF_pos_sph : ∀ z ∈ Sph, 0 < eval (x_wit (idx_s a) + vertLin z) F := fun z hz ↦ by
        refine lt_of_le_of_ne (hF_nonneg _) (Ne.symm fun hF0 ↦ ?_)
        let y := x_wit (idx_s a) + vertLin z
        have hy_mem := hρ_mem a z (le_of_eq hz)
        have hy_I : ∀ i ∈ I_of (idx_s a), y i = x_wit (idx_s a) i := fun i hi ↦ by
          rw [hI_eq_zero a] at hi; simp [y, hvertLin_I z i hi]
        have hy_eq : y = x_wit (idx_s a) := by
          have hmem_inter : y ∈ V ∩ U_iso (idx_s a) ∩
              {w : Fin d → ℝ | ∀ i ∈ I_of (idx_s a), w i = x_wit (idx_s a) i} :=
            ⟨⟨(hF_zero_iff y).mp hF0, hy_mem.1.2⟩, hy_I⟩
          rwa [(h_wit (idx_s a)).2.2.2.2.2, mem_singleton_iff] at hmem_inter
        have hvz_zero : ∀ b : Fin m, z b = 0 := fun b ↦ by
          have hb := congrFun hy_eq (vertEmb b)
          simpa [y, hvertLin_emb] using hb
        have hsum0 : ∑ b : Fin m, (z b) ^ 2 = 0 :=
          Finset.sum_eq_zero fun b _ ↦ by rw [hvz_zero b, sq, zero_mul]
        exact (pow_ne_zero 2 (hρ_pos a).ne') (hsum0 ▸ hz.symm)
      obtain ⟨z_m, hz_m, hmin⟩ := (compact_euclidSphere (ρ_of a)).exists_isMinOn hne_sph
        ((continuous_eval F).comp (continuous_const.add vertLin.continuous)).continuousOn
      exact ⟨eval (x_wit (idx_s a) + vertLin z_m) F, hF_pos_sph z_m hz_m, fun z hz ↦ hmin hz⟩
    choose η_sph_of hη_sph_pos hη_sph_le using hη_sph_ex
    let η_sph : ℝ := Finset.univ.inf' Finset.univ_nonempty η_sph_of
    have hη_sph : 0 < η_sph :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ hη_sph_pos a
    let δ_reg : ℝ := η_sph / (4 * R ^ 2 + 1)
    have hδ_pos : 0 < δ_reg := by positivity
    let τ_w : ℝ := η_sph / (4 * (m + 1 : ℝ))
    have hτ_pos : 0 < τ_w := by positivity
    let G_0 : Fin m → MvPolynomial (Fin d) ℝ :=
      fun b ↦ pderiv (vertEmb b) F + C (2 * δ_reg) * X (vertEmb b)
    obtain ⟨w, ε_s, hw_abs, hε_gt, hε_lt, hreg_G, hreg_E2⟩ :=
      exists_simultaneous_regular_value G_0 H_tot hτ_pos (show ε₀ < 3 * ε₀ / 2 by linarith)
    let G : Fin m → MvPolynomial (Fin d) ℝ := fun b ↦ G_0 b - C (w b)
    have hG_deg : ∀ b : Fin m, (G b).totalDegree ≤ e' := fun b ↦ by
      refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
      · exact (MvPolynomial.totalDegree_pderiv_le _ _).trans
          ((Nat.sub_le _ _).trans (hF_deg.trans (le_max_left _ _)))
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add, totalDegree_X]; exact le_max_right _ _
    let Ψ_obj : (Fin d → ℝ) → ℝ := fun x ↦
      eval x F + δ_reg * (∑ j : Fin d, (x j) ^ 2) - ∑ b : Fin m, w b * x (vertEmb b)
    have hΨ_cont : Continuous Ψ_obj :=
      ((continuous_eval F).add (continuous_const.mul (by fun_prop))).sub (by fun_prop)
    have hx_star_ex : ∀ a : Fin N_I, ∃ x_s : Fin d → ℝ,
        x_s ∈ TauCeti.affineZeroLocus G ∧ x_s ∈ U_gl (idx_s a) ∧ ε_s < eval x_s H_tot := fun a ↦ by
      let x₀ := x_wit (idx_s a)
      let VBall := {z : Fin m → ℝ | ∑ b : Fin m, (z b) ^ 2 ≤ (ρ_of a) ^ 2}
      have h0_VBall : (0 : Fin m → ℝ) ∈ VBall := by simpa [VBall] using sq_nonneg (ρ_of a)
      have hVB_ne : VBall.Nonempty := ⟨0, h0_VBall⟩
      obtain ⟨z_min, hz_min_ball, hz_isMin⟩ := (compact_euclidClosedBall (ρ_of a)).exists_isMinOn
        hVB_ne (hΨ_cont.comp (continuous_const.add vertLin.continuous)).continuousOn
      have hz_lt : ∑ b : Fin m, (z_min b) ^ 2 < (ρ_of a) ^ 2 := by
        refine lt_of_le_of_ne hz_min_ball fun hEq_sph ↦ ?_
        have hle_zero : Ψ_obj (x₀ + vertLin z_min) ≤ Ψ_obj x₀ := by
          simpa using hz_isMin h0_VBall
        have hF_x₀ : eval x₀ F = 0 := (hF_zero_iff x₀).mpr (hx_wit_S (idx_s a)).1
        have hF_sph : η_sph ≤ eval (x₀ + vertLin z_min) F :=
          (Finset.inf'_le η_sph_of (Finset.mem_univ a)).trans (hη_sph_le a z_min hEq_sph)
        have hx₀_sq_le : ∑ j : Fin d, (x₀ j) ^ 2 ≤ R ^ 2 :=
          ((hxw_sq_lt (idx_s a)).trans (by nlinarith)).le
        have hδ_term : δ_reg * (∑ j : Fin d, (x₀ j) ^ 2) < η_sph / 4 := by
          dsimp [δ_reg]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
        have hw_diff : |∑ b : Fin m, w b * z_min b| ≤ η_sph / 4 := by
          calc |∑ b : Fin m, w b * z_min b|
              ≤ ∑ b : Fin m, |w b * z_min b| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin m, τ_w * 1 := Finset.sum_le_sum fun b _ ↦ by
                rw [abs_mul]
                have h1 : (z_min b) ^ 2 ≤ (ρ_of a) ^ 2 :=
                  (Finset.single_le_sum (f := fun b' : Fin m ↦ (z_min b') ^ 2)
                    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ b)).trans hz_min_ball
                have hzb_le : |z_min b| ≤ 1 :=
                  ((sq_le_sq.mp h1).trans_eq (abs_of_pos (hρ_pos a))).trans (hρ_le_one a)
                exact mul_le_mul (hw_abs b).le hzb_le (abs_nonneg _) hτ_pos.le
            _ = (m : ℝ) * τ_w := by simp
            _ ≤ η_sph / 4 := by
                dsimp [τ_w]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        have hw_expand : (∑ b : Fin m, w b * (x₀ + vertLin z_min) (vertEmb b)) -
            (∑ b : Fin m, w b * x₀ (vertEmb b)) = ∑ b : Fin m, w b * z_min b := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun b _ ↦ by simp only [Pi.add_apply, hvertLin_emb]; ring
        have hsq_nn : 0 ≤ δ_reg * ∑ j : Fin d, ((x₀ + vertLin z_min) j) ^ 2 :=
          mul_nonneg hδ_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have _hdiff_Ψ : Ψ_obj (x₀ + vertLin z_min) - Ψ_obj x₀ =
            eval (x₀ + vertLin z_min) F + δ_reg * (∑ j : Fin d, ((x₀ + vertLin z_min) j) ^ 2) -
              δ_reg * (∑ j : Fin d, (x₀ j) ^ 2) - ∑ b : Fin m, w b * z_min b := by
          simp only [Ψ_obj, hF_x₀, zero_add]; linarith [hw_expand]
        linarith [le_abs_self (∑ b : Fin m, w b * z_min b)]
      let x_s := x₀ + vertLin z_min
      have hx_mem := hρ_mem a z_min hz_min_ball
      refine ⟨x_s, TauCeti.mem_affineZeroLocus.mpr fun b ↦ ?_, hx_mem.1.1, hε_lt.trans hx_mem.2⟩
      let VOpen := {z : Fin m → ℝ | ∑ b' : Fin m, (z b') ^ 2 < (ρ_of a) ^ 2}
      have hVO_open : IsOpen VOpen :=
        isOpen_lt (by fun_prop : Continuous fun z : Fin m → ℝ ↦ ∑ b', (z b') ^ 2) continuous_const
      let z_curve : ℝ → (Fin m → ℝ) := fun t ↦ z_min + t • Pi.single b (1 : ℝ)
      have hz_curve_cont : Continuous z_curve :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hz_curve_0 : z_curve 0 = z_min := by simp [z_curve]
      have hloc_min : IsLocalMin (fun t : ℝ ↦ Ψ_obj (x₀ + vertLin (z_curve t))) 0 := by
        have hz0_VO : z_curve 0 ∈ VOpen := hz_curve_0.symm ▸ hz_lt
        refine Filter.eventually_of_mem ((hVO_open.preimage hz_curve_cont).mem_nhds hz0_VO)
          fun t ht ↦ ?_
        have ht_lt : ∑ b', (z_curve t b') ^ 2 < (ρ_of a) ^ 2 := ht
        dsimp only; rw [hz_curve_0]; exact hz_isMin ht_lt.le
      have hvert_single : vertLin (Pi.single b (1 : ℝ)) =
          (Pi.single (vertEmb b) (1 : ℝ) : Fin d → ℝ) := by
        ext j
        simp only [vertLin, sum_apply, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single b]
        · simp
        · intro b' _ hb'; simp [hb']
        · intro hb; exact (hb (Finset.mem_univ b)).elim
      let e_vb : Fin d → ℝ := Pi.single (vertEmb b) (1 : ℝ)
      have hcurve_eq : ∀ t : ℝ, x₀ + vertLin (z_curve t) = x_s + t • e_vb := fun t ↦ by
        dsimp only [z_curve, x_s, e_vb]
        rw [map_add, map_smul, hvert_single, add_assoc]
      simp_rw [hcurve_eq] at hloc_min
      let γ_b : ℝ → (Fin d → ℝ) := fun t ↦ x_s + t • e_vb
      have hγb_fderiv : HasFDerivAt γ_b ((ContinuousLinearMap.id ℝ ℝ).smulRight e_vb) 0 := by
        have hc1 := hasFDerivAt_const (𝕜 := ℝ) x_s (0 : ℝ)
        have hc2 := ((ContinuousLinearMap.id ℝ ℝ).smulRight e_vb).hasFDerivAt (x := (0 : ℝ))
        simpa [γ_b] using hc1.add hc2
      let Ψ_poly : MvPolynomial (Fin d) ℝ :=
        F + C δ_reg * ballPoly - ∑ b' : Fin m, C (w b') * X (vertEmb b')
      have hΨ_eq : ∀ y : Fin d → ℝ, Ψ_obj y = eval y Ψ_poly := fun y ↦ by
        simp [Ψ_obj, Ψ_poly, ballPoly]
      have hΨ_d : HasDerivAt (fun t ↦ Ψ_obj (γ_b t))
          (eval x_s (pderiv (vertEmb b) Ψ_poly)) 0 := by
        simp_rw [hΨ_eq]
        have hd := ((Ψ_poly.hasFDerivAt_eval (γ_b 0)).comp (0 : ℝ) hγb_fderiv).hasDerivAt
        rw [show γ_b 0 = x_s by simp [γ_b]] at hd
        simpa [Function.comp_def, e_vb, Pi.single_apply] using hd
      have hpderiv_Ψ : eval x_s (pderiv (vertEmb b) Ψ_poly) = eval x_s (G b) := by
        simp only [Ψ_poly, ballPoly, G, G_0, map_sub, map_add, map_sum, pderiv_C_mul, pderiv_pow,
          pderiv_X, Pi.single_apply, map_mul, Nat.cast_ofNat, map_ofNat, apply_ite (eval x_s),
          eval_C, eval_X, map_one, map_zero, pow_one, Nat.add_one_sub_one]
        have h1 : (∑ j : Fin d, 2 * x_s j * (if j = vertEmb b then (1 : ℝ) else 0)) =
            2 * x_s (vertEmb b) := by
          rw [Finset.sum_eq_single (vertEmb b)]
          · simp
          · intro j _ hj; simp [hj]
          · intro hb; exact (hb (Finset.mem_univ _)).elim
        have h2 : (∑ b' : Fin m, w b' * (if vertEmb b' = vertEmb b then (1 : ℝ) else 0)) =
            w b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'; simp [vertEmb.injective.ne hb']
          · intro hb; exact (hb (Finset.mem_univ b)).elim
        rw [h1, h2]; ring
      exact hpderiv_Ψ ▸ hloc_min.hasDerivAt_eq_zero hΨ_d
    choose x_star hx_star_G hx_star_U hx_star_H using hx_star_ex
    rcases Nat.eq_zero_or_pos k' with hk'0 | hk'_pos
    · have hm_eq : m = d := by dsimp [m]; omega
      let e_md : Fin d ≃ Fin m := finCongr hm_eq.symm
      let G_sq : Fin d → MvPolynomial (Fin d) ℝ := G ∘ e_md
      have hstar_inj : Function.Injective x_star := fun a₁ a₂ hEq ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hUgl_disj (hidx_inj.ne hne))
          (hx_star_U a₁) (hEq ▸ hx_star_U a₂)
      let S_pts : Finset (Fin d → ℝ) := Finset.univ.image x_star
      have hS_card : S_pts.card = N_I := by
        rw [Finset.card_image_of_injective _ hstar_inj, Finset.card_fin]
      have hbez := finset_card_le_prod_of_jacobianDet_ne_zero G_sq (fun _ ↦ e')
        (fun j ↦ hG_deg (e_md j)) S_pts fun x hx ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
          refine ⟨fun j ↦ (TauCeti.mem_affineZeroLocus.mp (hx_star_G a)) (e_md j), ?_⟩
          have hsurj_a := hreg_G (x_star a) (hx_star_G a)
          have hsurj_sq : Function.Surjective (TauCeti.jacobiMatrixAt G_sq (x_star a)).mulVec := by
            intro y; obtain ⟨v, hv⟩ := hsurj_a (y ∘ e_md.symm)
            refine ⟨v, funext fun j ↦ ?_⟩
            simpa [G_sq, G, TauCeti.jacobiMatrixAt_apply, Matrix.mulVec, dotProduct] using
              congrFun hv (e_md j)
          choose col_inv hcol_inv using fun j : Fin d ↦ hsurj_sq (Pi.single j (1 : ℝ))
          let J_mat : Matrix (Fin d) (Fin d) ℝ :=
            Matrix.of fun k_1 l ↦ eval (x_star a) (pderiv l (G_sq k_1))
          let B_inv : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun l j ↦ col_inv j l
          have hright : J_mat * B_inv = 1 := by
            ext k_1 j
            simpa [J_mat, B_inv, TauCeti.jacobiMatrixAt_apply, Matrix.mul_apply, Matrix.mulVec,
              dotProduct, Matrix.one_apply, Pi.single_apply, eq_comm] using
              congrFun (hcol_inv j) k_1
          exact Matrix.det_ne_zero_of_right_inverse hright
      rw [hS_card, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hbez
      have h1_le : 1 ≤ 2 * d ^ d * ((d + 2) * e' + 3) ^ d * D ^ k :=
        Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hmul := Nat.mul_le_mul_right (e' ^ d) h1_le
      have heq_m : (2 * d ^ d * ((d + 2) * e' + 3) ^ d * D ^ k) * e' ^ d = M_per_I := by
        dsimp [M_per_I]; ring
      exact hbez.trans ((one_mul (e' ^ d)).symm.le.trans (hmul.trans_eq heq_m))
    · have hm1_le : m + 1 ≤ d := by dsimp [m]; omega
      have hm_le : m ≤ d := by omega
      let E2 : Fin (m + 1) → MvPolynomial (Fin d) ℝ := Fin.snoc G (H_tot - C ε_s)
      let δ2 : Fin (m + 1) → ℕ := Fin.snoc (fun _ : Fin m ↦ e') (B_H * D)
      have hE2_deg : ∀ b : Fin (m + 1), (E2 b).totalDegree ≤ δ2 b := fun b ↦
        Fin.lastCases
          (by simp only [E2, δ2, Fin.snoc_last]; exact (totalDegree_sub_C_le _ _).trans hHtot_deg)
          (fun b₀ ↦ by simp only [E2, δ2, Fin.snoc_castSucc]; exact hG_deg b₀) b
      have hae1 := ae_finset_card_polar_le_of_surjective_jacobiMatrix hm_le G
        (fun _ ↦ e') hG_deg
      have hae2 := ae_finset_card_polar_le_of_surjective_jacobiMatrix hm1_le E2 δ2 hE2_deg
      let O_c : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (1 : ℝ) 2
      have hOc_open : IsOpen O_c := isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo
      have hOc_ne : O_c.Nonempty := ⟨fun _ ↦ 3 / 2, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
      obtain ⟨c, _, hc_not_bad⟩ := exists_mem_open_compl_null volume hOc_open hOc_ne
        (measure_union_null (ae_iff.mp hae1) (ae_iff.mp hae2))
      have hc_polar1 : ∀ Q : Finset (Fin d → ℝ),
          (∀ q ∈ Q, (∀ b : Fin m, eval q (G b) = 0) ∧
            Function.Surjective (TauCeti.jacobiMatrixAt G q).mulVec ∧
            ∃ lam : Fin m → ℝ, ∀ j : Fin d, c j = ∑ b : Fin m, lam b * eval q (pderiv j (G b))) →
          Q.card ≤ d ^ m * (∏ _ : Fin m, e') * (∑ _ : Fin m, e') ^ (d - m) :=
        fun Q hQ ↦ by_contra fun hnc ↦ hc_not_bad (Or.inl fun hall ↦ hnc (hall Q hQ))
      have hc_polar2 : ∀ Q : Finset (Fin d → ℝ),
          (∀ q ∈ Q, (∀ b : Fin (m + 1), eval q (E2 b) = 0) ∧
            Function.Surjective (TauCeti.jacobiMatrixAt E2 q).mulVec ∧
            ∃ lam : Fin (m + 1) → ℝ, ∀ j : Fin d,
              c j = ∑ b : Fin (m + 1), lam b * eval q (pderiv j (E2 b))) →
          Q.card ≤ d ^ (m + 1) * (∏ b : Fin (m + 1), δ2 b) *
            (∑ b : Fin (m + 1), δ2 b) ^ (d - (m + 1)) :=
        fun Q hQ ↦ by_contra fun hnc ↦ hc_not_bad (Or.inr fun hall ↦ hnc (hall Q hQ))
      let K_star : Fin N_I → Set (Fin d → ℝ) := fun a ↦
        TauCeti.affineZeroLocus G ∩ K_box (idx_s a) ∩ {y | ε_s ≤ eval y H_tot}
      have hq_ex : ∀ a : Fin N_I, ∃ q : Fin d → ℝ,
          q ∈ K_star a ∧ ∀ y ∈ K_star a, dotProduct c y ≤ dotProduct c q := fun a ↦ by
        have hKs_compact : IsCompact (K_star a) :=
          ((hKbox_compact (idx_s a)).inter_left
            (TauCeti.isClosed_affineZeroLocus G isClosed_singleton)).inter_right
            (isClosed_le continuous_const (continuous_eval H_tot))
        have hKs_ne : (K_star a).Nonempty :=
          ⟨x_star a, ⟨⟨hx_star_G a, hx_star_U a, (hε_gt.trans (hx_star_H a)).le⟩,
            (hx_star_H a).le⟩⟩
        have hcont_c : Continuous (fun y : Fin d → ℝ ↦ dotProduct c y) := by
          dsimp [dotProduct]; fun_prop
        obtain ⟨q, hq_mem, hq_max⟩ := hKs_compact.exists_isMaxOn hKs_ne hcont_c.continuousOn
        exact ⟨q, hq_mem, fun y hy ↦ hq_max hy⟩
      choose q_of hq_mem hq_max using hq_ex
      have hq_inj : Function.Injective q_of := fun a₁ a₂ hEq ↦ by
        by_contra hne
        exact Set.disjoint_left.mp (hUgl_disj (hidx_inj.ne hne))
          (hq_mem a₁).1.2.1 (hEq ▸ (hq_mem a₂).1.2.1)
      let Q_all : Finset (Fin d → ℝ) := Finset.univ.image q_of
      let Q_1 : Finset (Fin d → ℝ) := Q_all.filter fun q ↦ ε_s < eval q H_tot
      let Q_2 : Finset (Fin d → ℝ) := Q_all.filter fun q ↦ eval q H_tot = ε_s
      have hQ_card_le : N_I ≤ Q_1.card + Q_2.card := by
        have hQ_eq : Q_all.card = N_I := by
          rw [Finset.card_image_of_injective _ hq_inj, Finset.card_fin]
        rw [← hQ_eq]
        have hsub : Q_all ⊆ Q_1 ∪ Q_2 := fun q hq ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq
          have hle_a : ε_s ≤ eval (q_of a) H_tot := (hq_mem a).2
          rcases lt_or_eq_of_le hle_a with hlt | heq
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, hlt⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, heq.symm⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le Q_1 Q_2)
      have hopt_a : ∀ a : Fin N_I,
          (ε_s < eval (q_of a) H_tot →
            ∃ lam : Fin m → ℝ, ∀ j : Fin d,
              c j = ∑ b : Fin m, lam b * eval (q_of a) (pderiv j (G b))) ∧
          (eval (q_of a) H_tot = ε_s →
            Function.Surjective (TauCeti.jacobiMatrixAt E2 (q_of a)).mulVec →
            ∃ lam : Fin (m + 1) → ℝ, ∀ j : Fin d,
              c j = ∑ b : Fin (m + 1), lam b * eval (q_of a) (pderiv j (E2 b))) := fun a ↦ by
        let U_nbhd := U_gl (idx_s a) ∩ {y : Fin d → ℝ | ε₀ < eval y H_tot}
        have hUn_open : IsOpen U_nbhd :=
          (hUgl_open (idx_s a)).inter (isOpen_lt continuous_const (continuous_eval H_tot))
        exact rowSpan_at_maximizer_on_superlevel G H_tot ε_s c hUn_open
          (hq_mem a).1.1 ⟨(hq_mem a).1.2.1, hε_gt.trans_le (hq_mem a).2⟩
          (hreg_G (q_of a) (hq_mem a).1.1)
          fun x ⟨⟨hxG, hxU, hxH0⟩, hxH⟩ ↦ by
            have hx_le : ε₀ ≤ eval x H_tot := le_of_lt (hxH0 : ε₀ < eval x H_tot)
            exact hq_max a x ⟨⟨hxG, hxU, hx_le⟩, hxH⟩
      have he'_pos : 0 < e' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hQ1_le : Q_1.card ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := by
        have h1 := hc_polar1 Q_1 fun q hq ↦ by
          obtain ⟨hq_all, hlt⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq_all
          exact ⟨TauCeti.mem_affineZeroLocus.mp (hq_mem a).1.1,
            hreg_G (q_of a) (hq_mem a).1.1, (hopt_a a).1 hlt⟩
        simp only [Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul] at h1
        rw [show d - m = k' by dsimp [m]; omega] at h1
        exact polar_nat_bound_one hd_pos he'_pos hm_le hk'_le_d hD h1
      have hQ2_le : Q_2.card ≤ d ^ d * e' ^ d * ((d + 2) * e' + 3) ^ d * D ^ k := by
        have h2 := hc_polar2 Q_2 fun q hq ↦ by
          obtain ⟨hq_all, heq⟩ := Finset.mem_filter.mp hq
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hq_all
          have hq_E2 : q_of a ∈ TauCeti.affineZeroLocus E2 :=
            TauCeti.mem_affineZeroLocus.mpr fun b ↦ Fin.lastCases (by simp [E2, heq])
              (fun b₀ ↦ by simpa [E2] using (TauCeti.mem_affineZeroLocus.mp (hq_mem a).1.1) b₀) b
          have hsurj2 := hreg_E2 (q_of a) hq_E2
          exact ⟨TauCeti.mem_affineZeroLocus.mp hq_E2, hsurj2, (hopt_a a).2 heq hsurj2⟩
        have hprod_δ2 : (∏ b : Fin (m + 1), δ2 b) = e' ^ m * (B_H * D) := by
          rw [Fin.prod_univ_castSucc]; simp [δ2, mul_comm]
        have hsum_δ2 : (∑ b : Fin (m + 1), δ2 b) = m * e' + B_H * D := by
          rw [Fin.sum_univ_castSucc]; simp [δ2]
        rw [hprod_δ2, hsum_δ2, show d - (m + 1) = k' - 1 by dsimp [m]; omega] at h2
        exact polar_nat_bound_two hd_pos he'_pos hm1_le hk'_pos hk'_le_k hk hD h2
      exact polar_nat_sum_eq hQ_card_le hQ1_le hQ2_le
  have hpart : N = ∑ I : Finset (Fin d),
      (Finset.univ.filter fun s : Fin N ↦ I_of s = I).card := by
    simpa using Finset.card_eq_sum_card_fiberwise
      (f := I_of) (s := (Finset.univ : Finset (Fin N))) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
  calc N = ∑ I : Finset (Fin d), (Finset.univ.filter fun s : Fin N ↦ I_of s = I).card := hpart
    _ ≤ ∑ _ : Finset (Fin d), M_per_I := Finset.sum_le_sum fun I _ ↦ hcard_per_I I
    _ = 2 ^ d * M_per_I := by simp [Finset.card_univ]
    _ = varietyPosComponentConst d e * D ^ k := polar_nat_total_eq d e k D hd_pos

/-- **Nonzero sign-component bound on lower-dimensional real algebraic sets**: under the
hypotheses of `PaperLib.MvPolynomial.card_connectedComponents_affineZeroLocus_inter_pos_le`,
`Nat.card (ConnectedComponents ↥(V ∩ {x | eval x P ≠ 0}))` is at most
`2 * varietyPosComponentConst d e * D ^ k`. -/
theorem card_connectedComponents_affineZeroLocus_inter_ne_zero_le {d r e k D : ℕ}
    (hk : k ≤ d) (f : Fin r → MvPolynomial (Fin d) ℝ) (hf_deg : ∀ i, (f i).totalDegree ≤ e)
    (hV_dim : TauCeti.semialgebraicDim (TauCeti.affineZeroLocus f) ≤ (k : WithBot ℕ∞))
    (hD : 1 ≤ D) (P : MvPolynomial (Fin d) ℝ) (hP_deg : P.totalDegree ≤ D) :
    Nat.card (ConnectedComponents ↥(TauCeti.affineZeroLocus f ∩ {x | eval x P ≠ 0})) ≤
      2 * varietyPosComponentConst d e * D ^ k := by
  let V := TauCeti.affineZeroLocus f
  let S_ne := V ∩ {x : Fin d → ℝ | eval x P ≠ 0}
  let S_pos := V ∩ {x : Fin d → ℝ | 0 < eval x P}
  let S_neg := V ∩ {x : Fin d → ℝ | 0 < eval x (-P)}
  have hV_sa : TauCeti.IsSemialgebraic V := isSemialgebraic_affineZeroLocus_fin f
  have _ : Finite (ConnectedComponents ↥S_pos) :=
    finite_connectedComponents_of_isSemialgebraic (hV_sa.inter (TauCeti.isSemialgebraic_eval_pos P))
  have _ : Finite (ConnectedComponents ↥S_neg) :=
    finite_connectedComponents_of_isSemialgebraic
      (hV_sa.inter (TauCeti.isSemialgebraic_eval_pos (-P)))
  let g_pos : ↥S_pos → ConnectedComponents ↥S_ne :=
    fun x ↦ ConnectedComponents.mk ⟨x.val, x.property.1, ne_of_gt x.property.2⟩
  let g_neg : ↥S_neg → ConnectedComponents ↥S_ne :=
    fun x ↦ ConnectedComponents.mk ⟨x.val, x.property.1, by
      have h : 0 < -eval x.val P := by simpa using x.property.2
      exact ne_of_lt (neg_pos.mp h)⟩
  have hg_pos : Continuous g_pos :=
    ConnectedComponents.continuous_coe.comp (Continuous.subtype_mk continuous_subtypeVal _)
  have hg_neg : Continuous g_neg :=
    ConnectedComponents.continuous_coe.comp (Continuous.subtype_mk continuous_subtypeVal _)
  let Φ : ConnectedComponents ↥S_pos ⊕ ConnectedComponents ↥S_neg → ConnectedComponents ↥S_ne :=
    Sum.elim hg_pos.connectedComponentsLift hg_neg.connectedComponentsLift
  have hΦ_surj : Function.Surjective Φ := fun C ↦ by
    obtain ⟨⟨x, hxV, hx_ne⟩, rfl⟩ := ConnectedComponents.surjective_coe C
    rcases lt_or_gt_of_ne hx_ne with hneg | hpos
    · have hx_neg : x ∈ S_neg := ⟨hxV, by simp; linarith⟩
      refine ⟨Sum.inr (ConnectedComponents.mk ⟨x, hx_neg⟩), ?_⟩
      simp [Φ, Continuous.connectedComponentsLift_apply_coe, g_neg]
    · have hx_pos : x ∈ S_pos := ⟨hxV, hpos⟩
      refine ⟨Sum.inl (ConnectedComponents.mk ⟨x, hx_pos⟩), ?_⟩
      simp [Φ, Continuous.connectedComponentsLift_apply_coe, g_pos]
  have hcard_le : Nat.card (ConnectedComponents ↥S_ne) ≤
      Nat.card (ConnectedComponents ↥S_pos) + Nat.card (ConnectedComponents ↥S_neg) :=
    (Nat.card_le_card_of_surjective Φ hΦ_surj).trans_eq Nat.card_sum
  have hpos_bd := card_connectedComponents_affineZeroLocus_inter_pos_le hk f hf_deg hV_dim hD P
    hP_deg
  have hneg_deg : (-P).totalDegree ≤ D := (MvPolynomial.totalDegree_neg P).le.trans hP_deg
  have hneg_bd := card_connectedComponents_affineZeroLocus_inter_pos_le hk f hf_deg hV_dim hD (-P)
    hneg_deg
  calc Nat.card (ConnectedComponents ↥S_ne)
      ≤ Nat.card (ConnectedComponents ↥S_pos) + Nat.card (ConnectedComponents ↥S_neg) := hcard_le
    _ ≤ varietyPosComponentConst d e * D ^ k + varietyPosComponentConst d e * D ^ k :=
        Nat.add_le_add hpos_bd hneg_bd
    _ = 2 * varietyPosComponentConst d e * D ^ k := by ring

/-- Concrete planar specialization (`d = 2`, `k = 1`): for any affine line or curve
`L = TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ ℓ)` in `ℝ²` defined by a polynomial `ℓ` of total
degree at most `1` with `TauCeti.semialgebraicDim L ≤ 1`, and any polynomial `P` of total degree
at most `D ≥ 1`, `L ∩ {x | 0 < eval x P}` has at most `varietyPosComponentConst 2 1 * D`
connected components. -/
theorem card_connectedComponents_line_inter_pos_fin_two {D : ℕ}
    (ℓ : MvPolynomial (Fin 2) ℝ) (hℓ : ℓ.totalDegree ≤ 1)
    (hdim : TauCeti.semialgebraicDim (TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ ℓ)) ≤ 1)
    (hD : 1 ≤ D) (P : MvPolynomial (Fin 2) ℝ) (hP : P.totalDegree ≤ D) :
    Nat.card (ConnectedComponents
      ↥(TauCeti.affineZeroLocus (fun _ : Fin 1 ↦ ℓ) ∩ {x | 0 < eval x P})) ≤
      varietyPosComponentConst 2 1 * D := by
  have h := card_connectedComponents_affineZeroLocus_inter_pos_le (d := 2) (r := 1) (e := 1)
    (k := 1) (by omega) (fun _ ↦ ℓ) (fun _ ↦ hℓ) (by simpa using hdim) hD P hP
  simpa using h

end MainTheorem

end PaperLib.MvPolynomial

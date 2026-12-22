/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.HestenesStiefel

import TauCeti.LinearAlgebra.Matrix.Range
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Singular Positive Semidefinite Quadratic Subproblems and CG Breakdown Dichotomy

Theory of singular positive semidefinite quadratic minimization
$C(y) = g^{\mathsf{T}} y + \tfrac{1}{2} y^{\mathsf{T}} H y$ ($H \succeq 0$, $\det H = 0$) and the
unpreconditioned Hestenes–Stiefel conjugate gradient recurrence `Matrix.cgRun` initialized at
$y_0 = 0$. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Singular kernel dimension**: using Mathlib's `Matrix.PosSemidef.dotProduct_mulVec_zero_iff`
   ($y^{\mathsf{T}} H y = 0 \iff H y = 0$) and TauCeti's `Matrix.mem_range_mulVecLin_transpose_iff`
   and `Matrix.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose` (range–kernel orthogonal
   complementarity), $\det H = 0 \implies \mathrm{Nonempty}\, I$ and
   $1 \le \dim \ker(H) = |I| - \mathrm{rank}(H)$.
2. **Variational solvability vs. unboundedness dichotomy**: either $g \in \mathrm{range}(H)$ (in
   which case `Optimization.qpObj H g` is bounded below on `Set.univ` and its global minimizer set
   is the infinite affine subspace $y_* + \ker H$) or $g \notin \mathrm{range}(H)$ (in which case
   a nullvector $d \in \ker H$ with $g^{\mathsf{T}} d < 0$ witnesses unboundedness below and no
   global minimizer exists).
3. **Algorithmic CG convergence vs. zero-curvature breakdown dichotomy**: for `H.cgRun g 0`:
   - if $g \in \mathrm{range}(H)$, all iterates $(y_j, r_j, p_j)$ stay in $\mathrm{range}(H)$,
     active steps satisfy $p_j^{\mathsf{T}} H p_j > 0$, $(H.\mathrm{cgRun}\, g\, 0\,
     H.\mathrm{rank}).r = 0$
     ($k \le \mathrm{rank}(H) = |I| - \dim \ker H$),
     and $y_k$ is the unique minimum-Euclidean-norm global minimizer of `qpObj H g`;
   - if $g \notin \mathrm{range}(H)$, $r_j \ne 0$ for all $j$ and there is a least step
     $k \le \mathrm{rank}(H)$ with $p_k^{\mathsf{T}} H p_k = 0$, where $H p_k = 0$,
     $r_k^{\mathsf{T}} p_k = -\|r_k\|_2^2 < 0$, $C(y_k + \alpha p_k) = C(y_k) - \alpha \|r_k\|_2^2$,
     and $g^{\mathsf{T}} (y_k + \alpha p_k) < 0$ for every $\alpha > 0$.
4. **Concrete `Fin 2` witnesses**: consistent minimum-norm convergence and step-$1$ inconsistent
   zero-curvature breakdown for $H = \mathrm{diag}(2, 0)$.

## Main results

- `Matrix.finrank_ker_mulVecLin_pos_of_det_eq_zero`: nonemptiness and positive kernel dimension
  for singular matrices.
- `Matrix.PosSemidef.singular_qp_consistent_dichotomy`,
  `Matrix.PosSemidef.singular_qp_inconsistent_dichotomy`,
  `Matrix.PosSemidef.singular_qp_dichotomy`: variational solvability vs. unboundedness dichotomy.
- `Matrix.PosSemidef.cgRun_mem_range_mulVecLin`, `Matrix.PosSemidef.cgRun_pos_curv_of_mem_range`,
  `Matrix.PosSemidef.cgRun_r_rank_eq_zero_of_mem_range`,
  `Matrix.PosSemidef.cgRun_eq_minNorm_of_mem_range`,
  `Matrix.PosSemidef.cgRun_r_ne_zero_of_not_mem_range`,
  `Matrix.PosSemidef.cgRun_breakdown_of_not_mem_range`,
  `Matrix.PosSemidef.singular_cg_dichotomy`: algorithmic CG convergence vs. nullspace breakdown
  dichotomy.
- `Matrix.exists_singular_cg_consistent_witness_fin_two`,
  `Matrix.exists_singular_cg_inconsistent_witness_fin_two`: concrete `Fin 2` consistent and
  inconsistent breakdown witnesses.

## References

- M. R. Hestenes and E. Stiefel, *Methods of conjugate gradients for solving linear systems*,
  J. Research Nat. Bur. Standards **49** (1952), 409–436, `doi:10.6028/jres.049.044`.
- A. Greenbaum, *Iterative Methods for Solving Linear Systems*, Frontiers in Applied Mathematics
  **17**, SIAM, Philadelphia, PA, 1997, ISBN 978-0-89871-393-0, `doi:10.1137/1.9781611970937`.
- Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, Philadelphia, PA, 2003,
  Chapter 6, ISBN 978-0-89871-534-7, `doi:10.1137/1.9780898718003`.
- J. Liesen and Z. Strakoš, *Krylov Subspace Methods: Principles and Analysis*, Oxford University
  Press, 2012, `doi:10.1093/acprof:oso/9780199655410.001.0001`.
* Dimitri P. Bertsekas, *Centralized and Distributed Newton Methods for Network Optimization and
  Extensions*, arXiv:1507.00702 (2015) (source licensed under CC0 1.0).

## Tags

singular linear system, positive semidefinite, conjugate gradient, Krylov subspace, breakdown
-/

public section

namespace Matrix

open scoped Matrix

/-! ### 1. Singular Kernel Dimension Helpers -/

section KernelAndRange

variable {I : Type*} [Fintype I]

private lemma dotProduct_mulVec_symm' {H : Matrix I I ℝ} (hH : H.IsSymm) (u v : I → ℝ) :
    u ⬝ᵥ (H *ᵥ v) = v ⬝ᵥ (H *ᵥ u) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm]

private lemma dotProduct_self_pos {v : I → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
    (Ne.symm fun h ↦ hv (_root_.dotProduct_self_eq_zero.mp h))

/-- If `H.det = 0`, then `I` is nonempty and `1 ≤ dim ker H = |I| - rank H`. -/
theorem finrank_ker_mulVecLin_pos_of_det_eq_zero [DecidableEq I] {H : Matrix I I ℝ}
    (hdet : H.det = 0) :
    Nonempty I ∧ 1 ≤ Module.finrank ℝ (LinearMap.ker H.mulVecLin) ∧
      Module.finrank ℝ (LinearMap.ker H.mulVecLin) = Fintype.card I - H.rank := by
  have hne : Nonempty I := by
    by_contra h
    have : IsEmpty I := not_nonempty_iff.mp h
    have h1 : H.det = 1 := Matrix.det_isEmpty
    exact one_ne_zero (h1.symm.trans hdet)
  have hker_pos : 1 ≤ Module.finrank ℝ (LinearMap.ker H.mulVecLin) := by
    obtain ⟨v, hv0, hHv⟩ := (Matrix.exists_mulVec_eq_zero_iff (M := H)).mpr hdet
    have hv_mem : v ∈ LinearMap.ker H.mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply]; exact hHv
    have hnt : Nontrivial (LinearMap.ker H.mulVecLin) :=
      ⟨⟨⟨v, hv_mem⟩, 0, Subtype.coe_ne_coe.mp hv0⟩⟩
    exact Module.finrank_pos_iff.mpr hnt
  exact ⟨hne, hker_pos, H.finrank_ker_mulVecLin⟩

end KernelAndRange

/-! ### 2. Variational Solvability versus Unboundedness Dichotomy -/

section QPDichotomy
variable {I : Type*} [Fintype I]

/-- **Consistent singular PSD QP characterization** (`g ∈ range H`): `qpObj H g` is bounded
below on `Set.univ` with global minimizer set equal to the infinite affine subspace `y_* + ker H`.
-/
theorem PosSemidef.singular_qp_consistent_dichotomy [DecidableEq I] {H : Matrix I I ℝ}
    (hH : H.PosSemidef) (hdet : H.det = 0) {g : I → ℝ} (hg : g ∈ LinearMap.range H.mulVecLin) :
    ∃ yStar : I → ℝ, g + H *ᵥ yStar = 0 ∧
      BddBelow (Set.range (Optimization.qpObj H g)) ∧
      Optimization.qpObj H g yStar = -(1 / 2 : ℝ) * (yStar ⬝ᵥ (H *ᵥ yStar)) ∧
      Optimization.qpObj H g yStar = (1 / 2 : ℝ) * (g ⬝ᵥ yStar) ∧
      (∀ y : I → ℝ, IsMinOn (Optimization.qpObj H g) Set.univ y ↔
        g + H *ᵥ y = 0) ∧
      (∀ y : I → ℝ, g + H *ᵥ y = 0 ↔ y - yStar ∈ LinearMap.ker H.mulVecLin) ∧
      1 ≤ Module.finrank ℝ (LinearMap.ker H.mulVecLin) ∧
      Set.Infinite {y : I → ℝ | IsMinOn (Optimization.qpObj H g) Set.univ y} := by
  have hsymm : H.IsSymm := hH.isHermitian.isSymm
  -- Step 1: Choose `yStar = -w` solving `g + H *ᵥ yStar = 0` and expand `qpObj` around `yStar`.
  rcases hg with ⟨w, hw⟩
  let yStar := -w
  have hyStar : g + H *ᵥ yStar = 0 := by
    rw [show yStar = -w from rfl, mulVec_neg, ← mulVecLin_apply, hw, add_neg_cancel]
  have hexp : ∀ y : I → ℝ,
      Optimization.qpObj H g y - Optimization.qpObj H g yStar =
        (1 / 2 : ℝ) * ((y - yStar) ⬝ᵥ (H *ᵥ (y - yStar))) := fun y ↦ by
    rw [Optimization.qpObj_sub_eq hsymm, hyStar, zero_dotProduct, zero_add]
  have hmin : IsMinOn (Optimization.qpObj H g) Set.univ yStar := fun y _ ↦ by
    have hnn : 0 ≤ (y - yStar) ⬝ᵥ (H *ᵥ (y - yStar)) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (y - yStar)
    have hdiff := hexp y
    dsimp only [Set.mem_ofPred_eq]; linarith
  have hbdd : BddBelow (Set.range (Optimization.qpObj H g)) :=
    ⟨Optimization.qpObj H g yStar, by rintro _ ⟨y, rfl⟩; exact hmin (Set.mem_univ y)⟩
  have hval1 : Optimization.qpObj H g yStar = -(1 / 2 : ℝ) * (yStar ⬝ᵥ (H *ᵥ yStar)) := by
    have hg_eq : g = -(H *ᵥ yStar) := eq_neg_of_add_eq_zero_left hyStar
    rw [Optimization.qpObj_def, hg_eq, neg_dotProduct, dotProduct_comm (H *ᵥ yStar) yStar]; ring
  have hval2 : Optimization.qpObj H g yStar = (1 / 2 : ℝ) * (g ⬝ᵥ yStar) := by
    have hg_eq : H *ᵥ yStar = -g := eq_neg_of_add_eq_zero_right hyStar
    rw [Optimization.qpObj_def, hg_eq, dotProduct_neg yStar g, dotProduct_comm yStar g]; ring
  -- Step 2: Identify global minimizers with `{y | g + H *ᵥ y = 0} = yStar + ker H`.
  have hiff_grad : ∀ y : I → ℝ, IsMinOn (Optimization.qpObj H g) Set.univ y ↔ g + H *ᵥ y = 0 := by
    intro y; constructor
    · intro hy
      have hle : Optimization.qpObj H g y ≤ Optimization.qpObj H g yStar := hy (Set.mem_univ yStar)
      have hnn : 0 ≤ (y - yStar) ⬝ᵥ (H *ᵥ (y - yStar)) := by
        simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (y - yStar)
      have hq0 : (y - yStar) ⬝ᵥ (H *ᵥ (y - yStar)) = 0 := by linarith [hexp y]
      have hHz : H *ᵥ (y - yStar) = 0 :=
        hH.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hq0)
      rw [mulVec_sub, sub_eq_zero] at hHz
      rw [hHz, hyStar]
    · intro hy z _
      have hle1 : Optimization.qpObj H g yStar ≤ Optimization.qpObj H g z := hmin (Set.mem_univ z)
      have hsub : H *ᵥ (y - yStar) = 0 := by
        rw [mulVec_sub]; linear_combination hy - hyStar
      have hq0 : (y - yStar) ⬝ᵥ (H *ᵥ (y - yStar)) = 0 := by rw [hsub, dotProduct_zero]
      have hdiff := hexp y
      dsimp only [Set.mem_ofPred_eq]; linarith
  have hiff_ker : ∀ y : I → ℝ, g + H *ᵥ y = 0 ↔ y - yStar ∈ LinearMap.ker H.mulVecLin := fun y ↦ by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
    constructor
    · intro hy; linear_combination hy - hyStar
    · intro hsub; linear_combination hsub + hyStar
  -- Step 3: Deduce infinitude of minimizers from `det H = 0`.
  have hker_pos := (finrank_ker_mulVecLin_pos_of_det_eq_zero hdet).2.1
  have hinf : Set.Infinite {y : I → ℝ | IsMinOn (Optimization.qpObj H g) Set.univ y} := by
    have hbot : LinearMap.ker H.mulVecLin ≠ ⊥ := by
      intro h; rw [h, finrank_bot] at hker_pos; omega
    obtain ⟨z, hz_mem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine Set.infinite_of_injective_forall_mem
      (f := fun t : ℝ ↦ yStar + t • z) (fun t₁ t₂ h ↦ ?_) (fun t ↦ ?_)
    · have hsmul : t₁ • z = t₂ • z := add_left_cancel h
      exact smul_left_injective ℝ hz0 hsmul
    · rw [Set.mem_ofPred_eq, hiff_grad, hiff_ker, add_sub_cancel_left]
      exact Submodule.smul_mem _ t hz_mem
  exact ⟨yStar, hyStar, hbdd, hval1, hval2, hiff_grad, hiff_ker, hker_pos, hinf⟩

/-- **Inconsistent singular PSD QP characterization** (`g ∉ range H`): there exists a descent
nullvector `d ∈ ker H` with `gᵀ d < 0` along which `qpObj H g (t • d) = t * (gᵀ d) → -∞`, so
`qpObj H g` is unbounded below and admits no global minimizer. -/
theorem PosSemidef.singular_qp_inconsistent_dichotomy {H : Matrix I I ℝ} (hH : H.PosSemidef)
    {g : I → ℝ} (hg : g ∉ LinearMap.range H.mulVecLin) :
    ∃ d ∈ LinearMap.ker H.mulVecLin, H *ᵥ d = 0 ∧ g ⬝ᵥ d < 0 ∧
      (∀ t : ℝ, Optimization.qpObj H g (t • d) = t * (g ⬝ᵥ d)) ∧
      Filter.Tendsto (fun t : ℝ ↦ Optimization.qpObj H g (t • d)) Filter.atTop Filter.atBot ∧
      ¬ BddBelow (Set.range (Optimization.qpObj H g)) ∧
      (∀ y : I → ℝ, ¬ IsMinOn (Optimization.qpObj H g) Set.univ y) := by
  have hnot_all : ¬ ∀ z ∈ LinearMap.ker H.mulVecLin, g ⬝ᵥ z = 0 :=
    mt (by simpa only [hH.isHermitian.isSymm.eq] using (H.mem_range_mulVecLin_transpose_iff g).mpr)
      hg
  push Not at hnot_all
  rcases hnot_all with ⟨u, hu_ker, hu_ne⟩
  let d : I → ℝ := if g ⬝ᵥ u < 0 then u else -u
  have hd_ker : d ∈ LinearMap.ker H.mulVecLin := by
    dsimp [d]; split_ifs
    · exact hu_ker
    · exact Submodule.neg_mem _ hu_ker
  have hd_mul : H *ᵥ d = 0 := by simpa [LinearMap.mem_ker, mulVecLin_apply] using hd_ker
  have hd_neg : g ⬝ᵥ d < 0 := by
    dsimp [d]; split_ifs with hlt
    · exact hlt
    · rw [dotProduct_neg]; exact neg_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hlt) hu_ne.symm)
  have hray : ∀ t : ℝ, Optimization.qpObj H g (t • d) = t * (g ⬝ᵥ d) := fun t ↦ by
    rw [Optimization.qpObj_smul, hd_mul, dotProduct_zero, mul_zero, add_zero]
  have htend :
      Filter.Tendsto (fun t : ℝ ↦ Optimization.qpObj H g (t • d)) Filter.atTop Filter.atBot := by
    simp_rw [hray]
    exact Filter.tendsto_id.atTop_mul_const_of_neg hd_neg
  have hnbdd : ¬ BddBelow (Set.range (Optimization.qpObj H g)) := by
    rintro ⟨M, hM⟩
    obtain ⟨t, ht⟩ := (htend.eventually (Filter.eventually_lt_atBot M)).exists
    have hle : M ≤ Optimization.qpObj H g (t • d) := hM ⟨t • d, rfl⟩
    linarith
  have hnmin : ∀ y : I → ℝ, ¬ IsMinOn (Optimization.qpObj H g) Set.univ y := fun y hy ↦
    hnbdd ⟨Optimization.qpObj H g y, by rintro _ ⟨z, rfl⟩; exact hy (Set.mem_univ z)⟩
  exact ⟨d, hd_ker, hd_mul, hd_neg, hray, htend, hnbdd, hnmin⟩

/-- **Combined solvability vs. unboundedness dichotomy for singular PSD quadratics**. -/
theorem PosSemidef.singular_qp_dichotomy [DecidableEq I] {H : Matrix I I ℝ} (hH : H.PosSemidef)
    (hdet : H.det = 0) (g : I → ℝ) :
    (g ∈ LinearMap.range H.mulVecLin ∧
      BddBelow (Set.range (Optimization.qpObj H g)) ∧
      Set.Infinite {y : I → ℝ | IsMinOn (Optimization.qpObj H g) Set.univ y}) ∨
    (g ∉ LinearMap.range H.mulVecLin ∧
      ¬ BddBelow (Set.range (Optimization.qpObj H g)) ∧
      {y : I → ℝ | IsMinOn (Optimization.qpObj H g) Set.univ y} = ∅) := by
  by_cases hg : g ∈ LinearMap.range H.mulVecLin
  · rcases hH.singular_qp_consistent_dichotomy hdet hg with ⟨_, _, hbdd, _, _, _, _, _, hinf⟩
    exact Or.inl ⟨hg, hbdd, hinf⟩
  · rcases hH.singular_qp_inconsistent_dichotomy hg with ⟨_, _, _, _, _, _, hnbdd, hnmin⟩
    exact Or.inr ⟨hg, hnbdd, Set.eq_empty_iff_forall_notMem.mpr hnmin⟩

end QPDichotomy

/-! ### 3. Algorithmic Convergence vs. Nullspace Breakdown Dichotomy for Singular CG -/

section SingularCGDichotomy
variable {I : Type*} [Fintype I]

private lemma cgRun_p_pos_curv_rank_absurd {H : Matrix I I ℝ} (hH : H.IsSymm) (g : I → ℝ)
    (hpos : ∀ j < H.rank + 1, 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p)) :
    False := by
  have horth := cgRun_orthog_of_pos_curv hH g 0 (k := H.rank) fun j hj ↦
    hpos j (Nat.lt_succ_of_lt hj)
  let hpFam : Fin (H.rank + 1) → (I → ℝ) := fun i ↦ H *ᵥ (H.cgRun g 0 i.val).p
  have hli : LinearIndependent ℝ hpFam := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hdot := congrArg (fun v ↦ v ⬝ᵥ (H.cgRun g 0 i.val).p) hc
    rw [sum_dotProduct, zero_dotProduct, Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (H *ᵥ _) _]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
        · rw [horth.2.1 i.val j.val hlt (Nat.le_of_lt_succ j.isLt), mul_zero]
        · rw [dotProduct_mulVec_symm' hH,
            horth.2.1 j.val i.val hgt (Nat.le_of_lt_succ i.isLt), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), smul_dotProduct, smul_eq_mul,
      dotProduct_comm (H *ᵥ _) _] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (hpos i.val i.isLt).ne'
  have hle : Submodule.span ℝ (Set.range hpFam) ≤ LinearMap.range H.mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨(H.cgRun g 0 i.val).p, rfl⟩
  have hfin_le := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin, H.finrank_range_mulVecLin] at hfin_le
  omega

/-- When `g ∈ range H`, every `(y_j, r_j, p_j)` produced by `H.cgRun g 0` stays in `range H`. -/
theorem PosSemidef.cgRun_mem_range_mulVecLin {H : Matrix I I ℝ} {g : I → ℝ}
    (hg : g ∈ LinearMap.range H.mulVecLin) (j : ℕ) :
    (H.cgRun g 0 j).y ∈ LinearMap.range H.mulVecLin ∧
      (H.cgRun g 0 j).r ∈ LinearMap.range H.mulVecLin ∧
      (H.cgRun g 0 j).p ∈ LinearMap.range H.mulVecLin := by
  induction j with
  | zero =>
    simp only [cgRun_zero, cgInit_def, mulVec_zero, add_zero]
    exact ⟨Submodule.zero_mem _, hg, Submodule.neg_mem _ hg⟩
  | succ j ih =>
    rcases ih with ⟨hy, _, hp⟩
    have hy' : (H.cgRun g 0 (j + 1)).y ∈ LinearMap.range H.mulVecLin := by
      rw [cgRun_y_succ]
      exact Submodule.add_mem _ hy (Submodule.smul_mem _ _ hp)
    have hr' : (H.cgRun g 0 (j + 1)).r ∈ LinearMap.range H.mulVecLin := by
      rw [cgRun_r_eq]
      exact Submodule.add_mem _ hg ⟨(H.cgRun g 0 (j + 1)).y, rfl⟩
    have hp' : (H.cgRun g 0 (j + 1)).p ∈ LinearMap.range H.mulVecLin := by
      rw [cgRun_p_succ]
      exact Submodule.add_mem _ (Submodule.neg_mem _ hr') (Submodule.smul_mem _ _ hp)
    exact ⟨hy', hr', hp'⟩

/-- In the consistent case `g ∈ range H`, every nonzero residual `r_j ≠ 0` gives `p_j ≠ 0` and
positive curvature `p_jᵀ H p_j > 0`. -/
theorem PosSemidef.cgRun_pos_curv_of_mem_range {H : Matrix I I ℝ} (hH : H.PosSemidef) {g : I → ℝ}
    (hg : g ∈ LinearMap.range H.mulVecLin) {j : ℕ} (hr : (H.cgRun g 0 j).r ≠ 0) :
    (H.cgRun g 0 j).p ≠ 0 ∧ 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    have hcurv : ∀ i < j, 0 < (H.cgRun g 0 i).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 i).p) := fun i hij ↦
      (ih i hij fun hr0 ↦ hr (cgRun_stationary_of_r_eq_zero hr0 hij.le).2.1).2
    have horth := cgRun_orthog_of_pos_curv hH.isHermitian.isSymm g 0 hcurv
    have hrr : 0 < (H.cgRun g 0 j).r ⬝ᵥ (H.cgRun g 0 j).r := dotProduct_self_pos hr
    have hp_ne : (H.cgRun g 0 j).p ≠ 0 := fun hp0 ↦ by
      have halign := horth.2.2.2
      rw [hp0, dotProduct_zero] at halign
      linarith
    have hp_mem : (H.cgRun g 0 j).p ∈ LinearMap.range H.mulVecLin :=
      (cgRun_mem_range_mulVecLin hg j).2.2
    have hHp_ne : H *ᵥ (H.cgRun g 0 j).p ≠ 0 := fun hHp0 ↦ by
      have hp_ker : (H.cgRun g 0 j).p ∈ LinearMap.ker H.mulVecLin := by
        rw [LinearMap.mem_ker, mulVecLin_apply]; exact hHp0
      have hcompl := H.isCompl_ker_mulVecLin_range_mulVecLin_conjTranspose
      rw [hH.isHermitian.eq] at hcompl
      exact hp_ne (Submodule.disjoint_def.mp hcompl.disjoint _ hp_ker hp_mem)
    have hpH_nn : 0 ≤ (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (H.cgRun g 0 j).p
    have hpH_ne0 : (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p) ≠ 0 :=
      mt (fun h ↦ hH.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using h)) hHp_ne
    exact ⟨hp_ne, lt_of_le_of_ne hpH_nn hpH_ne0.symm⟩

/-- In the consistent case `g ∈ range H`, unpreconditioned CG reaches zero residual by step
`H.rank = |I| - dim ker H`: `(H.cgRun g 0 H.rank).r = 0`. -/
theorem PosSemidef.cgRun_r_rank_eq_zero_of_mem_range {H : Matrix I I ℝ} (hH : H.PosSemidef)
    {g : I → ℝ} (hg : g ∈ LinearMap.range H.mulVecLin) :
    (H.cgRun g 0 H.rank).r = 0 := by
  by_contra hr_ne
  let d := H.rank
  have hall_ne : ∀ j ≤ d, (H.cgRun g 0 j).r ≠ 0 := fun j hj hr0 ↦
    hr_ne (cgRun_stationary_of_r_eq_zero hr0 hj).2.1
  have hcurv : ∀ j < d, 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p) := fun j hj ↦
    (hH.cgRun_pos_curv_of_mem_range hg (hall_ne j hj.le)).2
  have horth := (cgRun_orthog_of_pos_curv hH.isHermitian.isSymm g 0 hcurv).1
  let rFam : Fin (d + 1) → (I → ℝ) := fun i ↦ (H.cgRun g 0 i.val).r
  have hli : LinearIndependent ℝ rFam := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hdot := congrArg (fun v ↦ v ⬝ᵥ rFam i) hc
    rw [sum_dotProduct, zero_dotProduct, Finset.sum_eq_single i
      (fun j _ hji ↦ by
        rw [smul_dotProduct, smul_eq_mul]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji.symm) with hlt | hgt
        · rw [dotProduct_comm, horth i.val j.val hlt (Nat.le_of_lt_succ j.isLt), mul_zero]
        · rw [horth j.val i.val hgt (Nat.le_of_lt_succ i.isLt), mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), smul_dotProduct, smul_eq_mul] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right
      (dotProduct_self_pos (hall_ne i.val (Nat.le_of_lt_succ i.isLt))).ne'
  have hle : Submodule.span ℝ (Set.range rFam) ≤ LinearMap.range H.mulVecLin := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact (cgRun_mem_range_mulVecLin hg i.val).2.1
  have hfin_le := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hli, Fintype.card_fin, H.finrank_range_mulVecLin] at hfin_le
  omega

/-- Whenever `(H.cgRun g 0 k).r = 0` in the consistent case `g ∈ range H`, `y_k` is the unique
minimum-Euclidean-norm global minimizer of `qpObj H g` on `Set.univ`. -/
theorem PosSemidef.cgRun_eq_minNorm_of_mem_range {H : Matrix I I ℝ} (hH : H.PosSemidef)
    {g : I → ℝ} (hg : g ∈ LinearMap.range H.mulVecLin) {k : ℕ}
    (hrk : (H.cgRun g 0 k).r = 0) :
    g + H *ᵥ (H.cgRun g 0 k).y = 0 ∧
      IsMinOn (Optimization.qpObj H g) Set.univ (H.cgRun g 0 k).y ∧
      ∀ y : I → ℝ, IsMinOn (Optimization.qpObj H g) Set.univ y →
        y ≠ (H.cgRun g 0 k).y → (H.cgRun g 0 k).y ⬝ᵥ (H.cgRun g 0 k).y < y ⬝ᵥ y := by
  have hsymm := hH.isHermitian.isSymm
  have hy_sol : g + H *ᵥ (H.cgRun g 0 k).y = 0 := by rw [← cgRun_r_eq, hrk]
  have hmin : IsMinOn (Optimization.qpObj H g) Set.univ (H.cgRun g 0 k).y := fun z _ ↦ by
    dsimp only [Set.mem_ofPred_eq]
    rw [← sub_nonneg, Optimization.qpObj_sub_eq hsymm, hy_sol, zero_dotProduct, zero_add]
    have hnn : 0 ≤ (z - (H.cgRun g 0 k).y) ⬝ᵥ (H *ᵥ (z - (H.cgRun g 0 k).y)) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (z - (H.cgRun g 0 k).y)
    linarith
  refine ⟨hy_sol, hmin, fun y hy_min hy_ne ↦ ?_⟩
  have hsub_grad : g + H *ᵥ y = 0 := by
    by_contra hne
    have hexp : Optimization.qpObj H g y - Optimization.qpObj H g (H.cgRun g 0 k).y =
        (1 / 2 : ℝ) * ((y - (H.cgRun g 0 k).y) ⬝ᵥ (H *ᵥ (y - (H.cgRun g 0 k).y))) := by
      rw [Optimization.qpObj_sub_eq hsymm, hy_sol, zero_dotProduct, zero_add]
    have hle : Optimization.qpObj H g y ≤ Optimization.qpObj H g (H.cgRun g 0 k).y :=
      hy_min (Set.mem_univ _)
    have hnn : 0 ≤ (y - (H.cgRun g 0 k).y) ⬝ᵥ (H *ᵥ (y - (H.cgRun g 0 k).y)) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (y - (H.cgRun g 0 k).y)
    have hq0 : (y - (H.cgRun g 0 k).y) ⬝ᵥ (H *ᵥ (y - (H.cgRun g 0 k).y)) = 0 := by linarith
    have hHz := hH.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hq0)
    rw [mulVec_sub, sub_eq_zero] at hHz
    exact hne (by rw [hHz, hy_sol])
  have hz_ker : y - (H.cgRun g 0 k).y ∈ LinearMap.ker H.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]; linear_combination hsub_grad - hy_sol
  have hy_range : (H.cgRun g 0 k).y ∈ LinearMap.range H.mulVecLin :=
    (cgRun_mem_range_mulVecLin hg k).1
  have horth : (H.cgRun g 0 k).y ⬝ᵥ (y - (H.cgRun g 0 k).y) = 0 :=
    (H.mem_range_mulVecLin_transpose_iff _).mp (by rwa [hsymm.eq]) _ hz_ker
  have hz_pos : 0 < (y - (H.cgRun g 0 k).y) ⬝ᵥ (y - (H.cgRun g 0 k).y) :=
    dotProduct_self_pos (sub_ne_zero.mpr hy_ne)
  have hpyth : y ⬝ᵥ y = (H.cgRun g 0 k).y ⬝ᵥ (H.cgRun g 0 k).y +
      (y - (H.cgRun g 0 k).y) ⬝ᵥ (y - (H.cgRun g 0 k).y) := by
    have hsum : y = (H.cgRun g 0 k).y + (y - (H.cgRun g 0 k).y) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hsum]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, horth,
      dotProduct_comm (y - (H.cgRun g 0 k).y) (H.cgRun g 0 k).y, horth]
    ring
  linarith

/-- In the inconsistent case `g ∉ range H`, the residual `r_j` is nonzero for every `j`. -/
theorem PosSemidef.cgRun_r_ne_zero_of_not_mem_range {H : Matrix I I ℝ} {g : I → ℝ}
    (hg : g ∉ LinearMap.range H.mulVecLin) (j : ℕ) : (H.cgRun g 0 j).r ≠ 0 := fun hr0 ↦ by
  apply hg
  refine ⟨-((H.cgRun g 0 j).y), ?_⟩
  rw [mulVecLin_apply, mulVec_neg]
  have heq : g + H *ᵥ (H.cgRun g 0 j).y = 0 := by rw [← cgRun_r_eq, hr0]
  rw [eq_neg_of_add_eq_zero_right heq, neg_neg]

/-- In the inconsistent case `g ∉ range H`, there exists a least step `k ≤ H.rank` at which
`p_kᵀ H p_k = 0`, where `p_k ∈ ker H \ {0}` is a strict descent ray:
`C(y_k + α p_k) = C(y_k) - α ‖r_k‖₂²` and `gᵀ (y_k + α p_k) < 0` for every `α > 0`. -/
theorem PosSemidef.cgRun_breakdown_of_not_mem_range {H : Matrix I I ℝ} (hH : H.PosSemidef)
    {g : I → ℝ} (hg : g ∉ LinearMap.range H.mulVecLin) :
    ∃ k ≤ H.rank,
      (∀ j < k, 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p)) ∧
      (H.cgRun g 0 k).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).p) = 0 ∧
      (H.cgRun g 0 k).r ≠ 0 ∧ (H.cgRun g 0 k).p ≠ 0 ∧
      (H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).p = -((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) ∧
      H *ᵥ (H.cgRun g 0 k).p = 0 ∧
      (∀ α : ℝ, Optimization.qpObj H g ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) =
        Optimization.qpObj H g (H.cgRun g 0 k).y - α * ((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r)) ∧
      (∀ α : ℝ, 0 < α →
        g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) =
          -((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) -
            α * ((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) ∧
        g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) < 0) := by
  classical
  have hsymm := hH.isHermitian.isSymm
  -- Step 1: Curvature must vanish at some step `k ≤ H.rank` by `H`-orthogonality.
  have hex_curv0 : ∃ k : ℕ, (H.cgRun g 0 k).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).p) = 0 := by
    by_contra hnot
    push Not at hnot
    have hpos : ∀ j : ℕ, 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p) := fun j ↦
      lt_of_le_of_ne (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg _)
        (Ne.symm (hnot j))
    exact cgRun_p_pos_curv_rank_absurd hsymm g fun j _ ↦ hpos j
  let k := Nat.find hex_curv0
  have hcurv_k0 : (H.cgRun g 0 k).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).p) = 0 := Nat.find_spec hex_curv0
  have hpos_lt : ∀ j < k, 0 < (H.cgRun g 0 j).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 j).p) := fun j hjk ↦
    lt_of_le_of_ne (by simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg _)
      (Ne.symm (Nat.find_min hex_curv0 hjk))
  have hk_le : k ≤ H.rank := by
    by_contra hk_gt
    exact cgRun_p_pos_curv_rank_absurd hsymm g fun j hj ↦
      hpos_lt j (Nat.lt_of_lt_of_le hj (Nat.lt_of_not_ge hk_gt))
  -- Step 2: At breakdown step `k`, `p_k ∈ ker H \ {0}` yields linear descent along `p_k`.
  have hrk_ne : (H.cgRun g 0 k).r ≠ 0 := cgRun_r_ne_zero_of_not_mem_range hg k
  have horth_k := cgRun_orthog_of_pos_curv hsymm g 0 hpos_lt
  have halign : (H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).p =
      -((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) := horth_k.2.2.2
  have hrk_pos : 0 < (H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r := dotProduct_self_pos hrk_ne
  have hpk_ne : (H.cgRun g 0 k).p ≠ 0 := fun hp0 ↦ by
    rw [hp0, dotProduct_zero] at halign; linarith
  have hHpk0 : H *ᵥ (H.cgRun g 0 k).p = 0 :=
    hH.dotProduct_mulVec_zero_iff.mp (by simpa only [star_trivial] using hcurv_k0)
  have hray_C : ∀ α : ℝ, Optimization.qpObj H g ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) =
      Optimization.qpObj H g (H.cgRun g 0 k).y - α * ((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) :=
    fun α ↦ by
    rw [Optimization.qpObj_add hsymm, ← cgRun_r_eq, dotProduct_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, hcurv_k0, halign, smul_eq_mul]; ring
  -- Step 3: Evaluate the gradient inner product `gᵀ (y_k + α p_k) < 0` for `α > 0`.
  have hgy : g ⬝ᵥ (H.cgRun g 0 k).y = -((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) :=
    cgRun_dotProduct_grad_eq_neg_quad_of_pos_curv hsymm g hpos_lt
  have hgp : g ⬝ᵥ (H.cgRun g 0 k).p = -((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) := by
    have hg_eq : g = (H.cgRun g 0 k).r - H *ᵥ (H.cgRun g 0 k).y := by rw [cgRun_r_eq]; abel
    set pk := (H.cgRun g 0 k).p
    set rk := (H.cgRun g 0 k).r
    conv_lhs => rw [hg_eq]
    rw [sub_dotProduct, halign, dotProduct_comm (H *ᵥ _) _,
      dotProduct_mulVec_symm' hsymm, hHpk0, dotProduct_zero, sub_zero]
  have hdesc : ∀ α : ℝ, 0 < α →
      g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) =
        -((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) -
          α * ((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) ∧
      g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) < 0 := fun α hα ↦ by
    have heq : g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) =
        -((H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y)) -
          α * ((H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r) := by
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul, hgy, hgp]; ring
    have hyHy_nn : 0 ≤ (H.cgRun g 0 k).y ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).y) := by
      simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg (H.cgRun g 0 k).y
    exact ⟨heq, by nlinarith [mul_pos hα hrk_pos]⟩
  exact ⟨k, hk_le, hpos_lt, hcurv_k0, hrk_ne, hpk_ne, halign, hHpk0, hray_C, hdesc⟩

/-- **Combined algorithmic dichotomy for singular PSD CG (`H.cgRun g 0`)**. -/
theorem PosSemidef.singular_cg_dichotomy [DecidableEq I] {H : Matrix I I ℝ} (hH : H.PosSemidef)
    (hdet : H.det = 0) (g : I → ℝ) :
    (g ∈ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card I - Module.finrank ℝ (LinearMap.ker H.mulVecLin),
        (H.cgRun g 0 k).r = 0 ∧
        IsMinOn (Optimization.qpObj H g) Set.univ (H.cgRun g 0 k).y ∧
        ∀ y : I → ℝ, IsMinOn (Optimization.qpObj H g) Set.univ y →
          y ≠ (H.cgRun g 0 k).y → (H.cgRun g 0 k).y ⬝ᵥ (H.cgRun g 0 k).y < y ⬝ᵥ y) ∨
    (g ∉ LinearMap.range H.mulVecLin ∧
      ∃ k ≤ Fintype.card I - Module.finrank ℝ (LinearMap.ker H.mulVecLin),
        (H.cgRun g 0 k).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 k).p) = 0 ∧
        H *ᵥ (H.cgRun g 0 k).p = 0 ∧
        (H.cgRun g 0 k).p ≠ 0 ∧
        ∀ α : ℝ, 0 < α →
          Optimization.qpObj H g ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) <
            Optimization.qpObj H g (H.cgRun g 0 k).y ∧
          g ⬝ᵥ ((H.cgRun g 0 k).y + α • (H.cgRun g 0 k).p) < 0) := by
  have hrank : H.rank = Fintype.card I - Module.finrank ℝ (LinearMap.ker H.mulVecLin) := by
    have hker := (finrank_ker_mulVecLin_pos_of_det_eq_zero hdet).2.2
    have hnull := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    have hcard : Module.finrank ℝ (I → ℝ) = Fintype.card I := by simp
    rw [H.finrank_range_mulVecLin] at hnull
    omega
  by_cases hg : g ∈ LinearMap.range H.mulVecLin
  · have hr : (H.cgRun g 0 H.rank).r = 0 := hH.cgRun_r_rank_eq_zero_of_mem_range hg
    rcases hH.cgRun_eq_minNorm_of_mem_range hg hr with ⟨_, hmin, hminNorm⟩
    exact Or.inl ⟨hg, H.rank, hrank.le, hr, hmin, hminNorm⟩
  · rcases hH.cgRun_breakdown_of_not_mem_range hg with
      ⟨k, hk, _, hcurv, hr_ne, hp_ne, _, hHp0, hray, hdesc⟩
    refine Or.inr ⟨hg, k, hk.trans hrank.le, hcurv, hHp0, hp_ne, fun α hα ↦ ?_⟩
    have hr_pos : 0 < (H.cgRun g 0 k).r ⬝ᵥ (H.cgRun g 0 k).r := dotProduct_self_pos hr_ne
    exact ⟨by rw [hray α]; nlinarith [mul_pos hα hr_pos], (hdesc α hα).2⟩

end SingularCGDichotomy

/-! ### 4. Concrete Two-Dimensional Consistent and Inconsistent Witnesses -/

section Witnesses

private lemma singularWitnessH_posSemidef : (diagonal (![2, 0] : Fin 2 → ℝ)).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num

private lemma singularWitnessH_det : (diagonal (![2, 0] : Fin 2 → ℝ)).det = 0 := by
  rw [Matrix.det_diagonal]; simp

private lemma singularWitnessH_rank : (diagonal (![2, 0] : Fin 2 → ℝ)).rank = 1 := by
  have hrange : LinearMap.range (diagonal (![2, 0] : Fin 2 → ℝ)).mulVecLin =
      ℝ ∙ (![1, 0] : Fin 2 → ℝ) := by
    ext v; simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, hw⟩; refine ⟨2 * w 0, ?_⟩
      rw [← hw]; ext i; fin_cases i <;> simp [mulVec_diagonal]
    · rintro ⟨c, hc⟩; refine ⟨![c / 2, 0], ?_⟩
      rw [← hc]; ext i; fin_cases i <;> simp [mulVec_diagonal]; ring
  rw [← Matrix.finrank_range_mulVecLin, hrange]
  exact finrank_span_singleton (fun h ↦ by have h0 := congr_fun h 0; norm_num at h0)

/-- **Consistent singular PSD witness** on `Fin 2`: for `H = diag(2, 0)` and `g = (2, 0)`, CG
from `0` terminates at `k = 1 = rank H` at the unique minimum-norm minimizer `(-1, 0)` among the
infinite affine line of global minimizers `{(-1, t)}`. -/
theorem exists_singular_cg_consistent_witness_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ),
      H.PosSemidef ∧ H.det = 0 ∧ H.rank = 1 ∧
      g ∈ LinearMap.range H.mulVecLin ∧
      (H.cgRun g 0 1).y = ![-1, 0] ∧ (H.cgRun g 0 1).r = 0 ∧
      IsMinOn (Optimization.qpObj H g) Set.univ (H.cgRun g 0 1).y ∧
      Set.Infinite {y : Fin 2 → ℝ | IsMinOn (Optimization.qpObj H g) Set.univ y} := by
  have hg : (![2, 0] : Fin 2 → ℝ) ∈
      LinearMap.range (diagonal (![2, 0] : Fin 2 → ℝ)).mulVecLin :=
    ⟨![1, 0], by ext i; fin_cases i <;> simp [mulVec_diagonal]⟩
  have hy1 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 0] 0 1).y = ![-1, 0] := by
    ext i; fin_cases i <;>
      simp [cgRun_succ, cgRun_zero, cgStep_def, cgInit_def, PCGState.cgAlpha_def,
        mulVec_diagonal, dotProduct, Fin.sum_univ_two]; norm_num
  have hr1 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 0] 0 1).r = 0 := by
    rw [cgRun_r_eq, hy1]; ext i; fin_cases i <;> simp [mulVec_diagonal]
  refine ⟨diagonal ![2, 0], ![2, 0], singularWitnessH_posSemidef, singularWitnessH_det,
    singularWitnessH_rank, hg, hy1, hr1, ?_, ?_⟩
  · exact (singularWitnessH_posSemidef.cgRun_eq_minNorm_of_mem_range hg hr1).2.1
  · rcases singularWitnessH_posSemidef.singular_qp_consistent_dichotomy
      singularWitnessH_det hg with ⟨_, _, _, _, _, _, _, _, hinf⟩
    exact hinf

/-- **Inconsistent singular PSD breakdown witness** on `Fin 2`: for `H = diag(2, 0)` and
`g = (2, 1)`, CG from `0` takes a positive-curvature step at `j = 0` (`p₀ᵀ H p₀ = 8 > 0`,
`y₁ = (-5/4, -5/8)`), then breaks down at `k = 1` with `p₁ = (0, -5/4) ≠ 0`, `H p₁ = 0`, and
strict objective & gradient descent along `y₁ + α p₁` for every `α > 0`. -/
theorem exists_singular_cg_inconsistent_witness_fin_two :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℝ) (g : Fin 2 → ℝ),
      H.PosSemidef ∧ H.det = 0 ∧ H.rank = 1 ∧
      g ∉ LinearMap.range H.mulVecLin ∧
      ¬ BddBelow (Set.range (Optimization.qpObj H g)) ∧
      0 < (H.cgRun g 0 0).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 0).p) ∧
      (H.cgRun g 0 1).y = ![-5 / 4, -5 / 8] ∧
      (H.cgRun g 0 1).r = ![-1 / 2, 1] ∧
      (H.cgRun g 0 1).p = ![0, -5 / 4] ∧
      H *ᵥ (H.cgRun g 0 1).p = 0 ∧
      (H.cgRun g 0 1).p ⬝ᵥ (H *ᵥ (H.cgRun g 0 1).p) = 0 ∧
      ∀ α : ℝ, 0 < α →
        Optimization.qpObj H g ((H.cgRun g 0 1).y + α • (H.cgRun g 0 1).p) =
          -25 / 16 - (5 / 4 : ℝ) * α ∧
        g ⬝ᵥ ((H.cgRun g 0 1).y + α • (H.cgRun g 0 1).p) = -25 / 8 - (5 / 4 : ℝ) * α ∧
        g ⬝ᵥ ((H.cgRun g 0 1).y + α • (H.cgRun g 0 1).p) < 0 := by
  have hg : (![2, 1] : Fin 2 → ℝ) ∉
      LinearMap.range (diagonal (![2, 0] : Fin 2 → ℝ)).mulVecLin := by
    rintro ⟨w, hw⟩
    have h1 := congr_fun hw 1
    simp [mulVec_diagonal] at h1
  have hy1 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).y = ![-5 / 4, -5 / 8] := by
    ext i; fin_cases i <;>
      simp [cgRun_succ, cgRun_zero, cgStep_def, cgInit_def, PCGState.cgAlpha_def,
        mulVec_diagonal, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hr1 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).r = ![-1 / 2, 1] := by
    rw [cgRun_r_eq, hy1]; ext i
    fin_cases i <;> simp [mulVec_diagonal]; norm_num
  have hp1 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).p = ![0, -5 / 4] := by
    rw [cgRun_p_succ, hr1]
    have hr0 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 0).r = ![2, 1] := by
      simp [cgRun_zero, cgInit_def]
    have hp0 : ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 0).p = ![-2, -1] := by
      simp [cgRun_zero, cgInit_def]
    rw [hr0, hp0, cgBeta_def]
    ext i; fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_two] <;> norm_num
  have hHp1 : (diagonal (![2, 0] : Fin 2 → ℝ)) *ᵥ
      ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).p = 0 := by
    rw [hp1]; ext i; fin_cases i <;> simp [mulVec_diagonal]
  refine ⟨diagonal ![2, 0], ![2, 1], singularWitnessH_posSemidef, singularWitnessH_det,
    singularWitnessH_rank, hg, ?_, ?_, hy1, hr1, hp1, hHp1, ?_, fun α _ ↦ ?_⟩
  · rcases singularWitnessH_posSemidef.singular_qp_inconsistent_dichotomy hg with
      ⟨_, _, _, _, _, _, hnbdd, _⟩
    exact hnbdd
  · have hp0_curv :
        ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 0).p ⬝ᵥ
          ((diagonal (![2, 0] : Fin 2 → ℝ)) *ᵥ
            ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 0).p) = 8 := by
      simp [cgRun_zero, cgInit_def, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
      norm_num
    linarith
  · rw [hHp1, dotProduct_zero]
  · have hC : Optimization.qpObj (diagonal ![2, 0]) ![2, 1]
        (((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).y +
          α • ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).p) =
        -25 / 16 - (5 / 4 : ℝ) * α := by
      rw [hy1, hp1, Optimization.qpObj_def]
      simp [mulVec_diagonal, dotProduct, Fin.sum_univ_two]
      ring
    have hdg : (![2, 1] : Fin 2 → ℝ) ⬝ᵥ
        (((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).y +
          α • ((diagonal (![2, 0] : Fin 2 → ℝ)).cgRun ![2, 1] 0 1).p) =
        -25 / 8 - (5 / 4 : ℝ) * α := by
      rw [hy1, hp1]
      simp [dotProduct, Fin.sum_univ_two]
      ring
    exact ⟨hC, hdg, by linarith⟩

end Witnesses

end Matrix


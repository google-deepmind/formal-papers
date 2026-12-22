/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebras.JordanBanach.CoordAlgebra

import PaperLib.Algebra.Jordan.QuadraticOperator
import PaperLib.Algebra.NonAssociative.Jordan.Peirce

/-!
# Matrix Entries and Row-Sum Multiplication Law for Type I Factors of Rank $\ge 4$

Following Hanche-Olsen and Størmer, *Jordan Operator Algebras* (Pitman, 1984), §5.2–§5.3, this
module develops the half-Peirce norm identity, coordinate-algebra matrix entries `matEntry`,
conjugation symmetry, norm-convergent half-Peirce off-diagonal expansions (`tendsto_sum_offDiag`),
and the exact matrix-square identity (`matEntry_mul_self`) for Type I JBW-factors of rank $\ge 4$.

## Main declarations

* `PaperLib.JBAlgebra.TypeIFactorCoordMatrix.offDiag`
* `PaperLib.JBAlgebra.TypeIFactorCoordMatrix.matEntry`
* `PaperLib.JBAlgebra.TypeIFactorCoordMatrix.tendsto_sum_offDiag`
* `PaperLib.JBAlgebra.TypeIFactorCoordMatrix.matEntry_mul_self`

## References

* H. Hanche-Olsen and E. Størmer, *Jordan Operator Algebras*, Monographs and Studies in
  Mathematics, Vol. 21, Pitman, Boston, 1984, §5.2–§5.3.
-/

public section

noncomputable section

open CommJordan PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib.JBAlgebra.TypeIFactorPeirce PaperLib.JBAlgebra.TypeIFactorCoordFrame
open PaperLib.JBAlgebra.TypeIFactorCoordAlg
open scoped JordanAlgHom InnerProductSpace

namespace PaperLib.JBAlgebra.TypeIFactorCoordMatrix

/-! ### 1. Half-Peirce Norm Identity and Off-Diagonal Decomposition -/

section HalfPeirce

variable {M : Type*} [JBAlgebra M]

private theorem norm_sq_eq_minCoeff_of_peirceHalf {f w : M}
    (hf : IsMinimalProj f) (hfw : f * w = (1 / 2 : ℝ) • w) :
    ‖w‖ ^ 2 = minCoeff hf (w * w) := by
  by_cases hw : w = 0
  · subst hw; simp [minCoeff_zero]
  · have hq : (1 - f) * (1 - f) = 1 - f := by
      rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hf.1]; abel
    have hfq : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf.1, sub_self]
    have hqw : (1 - f) * w = (1 / 2 : ℝ) • w := by
      rw [sub_mul, one_mul, hfw]; module
    obtain ⟨g, s, _, _, hfg, _, _, hss, hw_eq, _, _⟩ :=
      exists_minimal_proj_of_peirceHalf_ne_zero hf hq hfq hw hfw hqw
    have hww : w * w = (‖w‖ ^ 2) • (f + g) := by
      conv_lhs => rw [hw_eq]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, hss]
    have hmg : minCoeff hf g = 0 := by
      refine minCoeff_eq_of_quadOp hf ?_
      rw [CommJordan.quadOp_apply, hf.1, hfg, mul_zero, smul_zero, sub_self, zero_smul]
    rw [hww, minCoeff_smul, minCoeff_add, minCoeff_self, hmg, add_zero, mul_one]

private theorem peirceHalf_eq_zero_of_orthog_all {F : Set M}
    (hF_min : ∀ g ∈ F, IsMinimalProj g)
    (hF_orth : ∀ g ∈ F, ∀ h ∈ F, g ≠ h → g * h = 0)
    (hF_max : ∀ y : M, (∀ g ∈ F, g * y = 0) → y = 0)
    {f w : M} (hfF : f ∈ F) (hfw : f * w = (1 / 2 : ℝ) • w)
    (horth : ∀ g ∈ F, g ≠ f → g * w = 0) : w = 0 := by
  by_contra hw
  have hf := hF_min f hfF
  have hq : (1 - f) * (1 - f) = 1 - f := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hf.1]; abel
  have hfq : f * (1 - f) = 0 := by rw [mul_sub, mul_one, hf.1, sub_self]
  have hqw : (1 - f) * w = (1 / 2 : ℝ) • w := by
    rw [sub_mul, one_mul, hfw]; module
  obtain ⟨g, s, hg, _, hfg, _, _, hss, hw_eq, _, _⟩ :=
    exists_minimal_proj_of_peirceHalf_ne_zero hf hq hfq hw hfw hqw
  have hg0 : g = 0 := hF_max g fun h hhF ↦ by
    by_cases hhf : h = f
    · subst hhf; exact hfg
    · have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
      have hhs : h * s = 0 := by
        have h1 : h * (‖w‖ • s) = 0 := hw_eq ▸ horth h hhF hhf
        rw [mul_smul_comm] at h1
        exact (smul_eq_zero.mp h1).resolve_left hnw
      have hh_idem : h * h = h := (hF_min h hhF).1
      have hs0 : s ∈ CommJordan.peirceZero ℝ h := (CommJordan.mem_peirceZero_iff ℝ).mpr hhs
      have hss0 : h * (s * s) = 0 :=
        (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hh_idem hs0 hs0)
      rw [hss, mul_add, hF_orth h hhF f hfF hhf, zero_add] at hss0
      exact hss0
  exact hg.2.1 hg0

private theorem minCoeff_mul_eq_zero_of_orthog_peirceHalf {f h u v : M}
    (hf : IsMinimalProj f) (hh : h * h = h) (hfh : f * h = 0)
    (hfu : f * u = (1 / 2 : ℝ) • u) (hhu : h * u = (1 / 2 : ℝ) • u)
    (hfv : f * v = (1 / 2 : ℝ) • v) (hhv : h * v = 0) :
    minCoeff hf (u * v) = 0 := by
  have hu_f : u ∈ CommJordan.peirceHalf ℝ f :=
    (CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfu)
  have hv_f : v ∈ CommJordan.peirceHalf ℝ f :=
    (CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfv)
  have huv_f := CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ hf.1 hu_f hv_f
  obtain ⟨a₁, ha₁, a₀, ha₀, hsum⟩ := Submodule.mem_sup.mp huv_f
  have ha₁' : f * a₁ = a₁ := (CommJordan.mem_peirceOne_iff ℝ).mp ha₁
  have ha₀' : f * a₀ = 0 := (CommJordan.mem_peirceZero_iff ℝ).mp ha₀
  have hu_h : u ∈ CommJordan.peirceHalf ℝ h :=
    (CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hhu)
  have hv_h : v ∈ CommJordan.peirceZero ℝ h := (CommJordan.mem_peirceZero_iff ℝ).mpr hhv
  have huv_h : h * (u * v) = (1 / 2 : ℝ) • (u * v) := by
    have := (CommJordan.mem_peirceHalf_iff ℝ).mp
      (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hh hu_h hv_h)
    simpa [one_div] using this
  have hha₁ : h * a₁ = 0 := mul_eq_zero_of_orthog_proj_mem hf.1 (by rwa [mul_comm]) ha₁'
  have hh0 : h ∈ CommJordan.peirceZero ℝ f := (CommJordan.mem_peirceZero_iff ℝ).mpr hfh
  have hha₀_f : f * (h * a₀) = 0 :=
    (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hf.1 hh0 ha₀)
  have hfh_uv : f * (h * (u * v)) = 0 := by
    rw [← hsum, mul_add, hha₁, zero_add, hha₀_f]
  have hfh_uv' : f * (h * (u * v)) = (1 / 2 : ℝ) • a₁ := by
    rw [huv_h, mul_smul_comm, ← hsum, mul_add, ha₁', ha₀', add_zero]
  have ha₁_zero : a₁ = 0 := by
    have h1 : (1 / 2 : ℝ) • a₁ = 0 := hfh_uv'.symm.trans hfh_uv
    exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
  refine minCoeff_eq_of_quadOp hf ?_
  rw [← hsum, ha₁_zero, zero_add, zero_smul, CommJordan.quadOp_apply, hf.1, ha₀',
    mul_zero, smul_zero, sub_self]

private theorem minCoeff_mul_self_eq_sq_add_norm_sq {f : M} (hf : IsMinimalProj f) (y : M) :
    minCoeff hf (y * y) =
      (minCoeff hf y) ^ 2 + ‖(2 : ℝ) • (f * y - CommJordan.quadOp ℝ f y)‖ ^ 2 := by
  set y₁ : M := CommJordan.quadOp ℝ f y
  set yh : M := (2 : ℝ) • (f * y - CommJordan.quadOp ℝ f y)
  set y₀ : M := CommJordan.quadOp ℝ (1 - f) y
  have hy₁_eq : y₁ = minCoeff hf y • f := quadOp_eq_minCoeff hf y
  have hyh_eq : yh = CommJordan.peirceProjHalf ℝ f y := by
    dsimp only [yh]
    rw [quadOp_proj_eq_peirceProjOne hf.1, CommJordan.peirceProjOne_apply,
      CommJordan.peirceProjHalf_apply]
    module
  have hy₀_eq : y₀ = CommJordan.peirceProjZero ℝ f y :=
    (peirceProjZero_eq_quadOp_one_sub hf.1 y).symm
  have hy_split : y = y₁ + yh + y₀ := by
    rw [hy₁_eq, ← quadOp_eq_minCoeff hf y, quadOp_proj_eq_peirceProjOne hf.1, hyh_eq, hy₀_eq]
    exact CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ f y
  have hfyh : f * yh = (1 / 2 : ℝ) • yh := by
    rw [hyh_eq]; simpa [one_div] using mul_peirceProjHalf hf.1 y
  have hfy₀ : f * y₀ = 0 := by rw [hy₀_eq]; exact mul_peirceProjZero hf.1 y
  have hy₁_y₀ : y₁ * y₀ = 0 := by rw [hy₁_eq, smul_mul_assoc, hfy₀, smul_zero]
  have hU_zero : ∀ z : M, f * z = 0 → minCoeff hf z = 0 := fun z hz ↦ by
    refine minCoeff_eq_of_quadOp hf ?_
    rw [CommJordan.quadOp_apply, hf.1, hz, mul_zero, smul_zero, sub_self, zero_smul]
  have hU_half : ∀ z : M, f * z = (1 / 2 : ℝ) • z → minCoeff hf z = 0 := fun z hz ↦ by
    refine minCoeff_eq_of_quadOp hf ?_
    rw [CommJordan.quadOp_apply, hf.1, hz, mul_smul_comm, hz, smul_smul]; module
  have hy₀_sq : f * (y₀ * y₀) = 0 :=
    (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hf.1
      ((CommJordan.mem_peirceZero_iff ℝ).mpr hfy₀) ((CommJordan.mem_peirceZero_iff ℝ).mpr hfy₀))
  have hy₁_yh : f * (y₁ * yh) = (1 / 2 : ℝ) • (y₁ * yh) := by
    rw [hy₁_eq, smul_mul_assoc, hfyh, mul_smul_comm, mul_smul_comm, hfyh, smul_comm]
  have hyh_y₀ : f * (yh * y₀) = (1 / 2 : ℝ) • (yh * y₀) := by
    have := (CommJordan.mem_peirceHalf_iff ℝ).mp
      (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hf.1
        ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfyh))
        ((CommJordan.mem_peirceZero_iff ℝ).mpr hfy₀))
    simpa [one_div] using this
  have hyy : y * y = y₁ * y₁ + yh * yh + y₀ * y₀ + (2 : ℝ) • (y₁ * yh) + (2 : ℝ) • (yh * y₀) := by
    conv_lhs => rw [hy_split]
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
      hy₁_y₀, mul_comm y₀ y₁, hy₁_y₀, mul_comm yh y₁, mul_comm y₀ yh, two_smul, two_smul]
    abel
  rw [hyy, minCoeff_add, minCoeff_add, minCoeff_add, minCoeff_add, minCoeff_smul, minCoeff_smul,
    hU_zero _ hy₀_sq, hU_half _ hy₁_yh, hU_half _ hyh_y₀,
    ← norm_sq_eq_minCoeff_of_peirceHalf hf hfyh]
  have hm1 : minCoeff hf (y₁ * y₁) = (minCoeff hf y) ^ 2 := by
    rw [hy₁_eq, smul_mul_assoc, mul_smul_comm, smul_smul, hf.1, minCoeff_smul, minCoeff_self,
      mul_one, sq]
  rw [hm1]; ring

private theorem minCoeff_sum {ι : Type*} {f : M} (hf : IsMinimalProj f) (s : Finset ι)
    (φ : ι → M) : minCoeff hf (∑ i ∈ s, φ i) = ∑ i ∈ s, minCoeff hf (φ i) := by
  induction s using Finset.cons_induction_on with
  | empty => simp [minCoeff_zero]
  | cons a s has ih => rw [Finset.sum_cons, Finset.sum_cons, minCoeff_add, ih]

end HalfPeirce

/-! ### 2. Matrix Entries, Conjugation Symmetry, and Row-Sum Convergence -/

section MatrixEntries

variable {M : Type*} [JBAlgebra M] (fr : CoordFrame M)

/-- The `(f, g)` off-diagonal Peirce component `4 • (f * (g * y))`. -/
def offDiag (f g : ↥fr.F) (y : M) : M := (4 : ℝ) • (f.val * (g.val * y))

theorem offDiag_def (f g : ↥fr.F) (y : M) :
    offDiag fr f g y = (4 : ℝ) • (f.val * (g.val * y)) := by rfl

theorem offDiag_zero (f g : ↥fr.F) : offDiag fr f g 0 = 0 := by
  simp [offDiag]

theorem offDiag_add (f g : ↥fr.F) (x y : M) :
    offDiag fr f g (x + y) = offDiag fr f g x + offDiag fr f g y := by
  simp [offDiag, mul_add, smul_add]

theorem offDiag_smul (f g : ↥fr.F) (c : ℝ) (y : M) :
    offDiag fr f g (c • y) = c • offDiag fr f g y := by
  dsimp only [offDiag]
  rw [mul_smul_comm, mul_smul_comm, smul_comm]

theorem offDiag_comm {f g : ↥fr.F} (hfg : f ≠ g) (y : M) :
    offDiag fr f g y = offDiag fr g f y := by
  dsimp only [offDiag]
  rw [mul_mul_comm_of_orthog_proj (fr.idem_of f) (fr.orth_of hfg) y]

theorem offDiag_one {f g : ↥fr.F} (hfg : f ≠ g) : offDiag fr f g 1 = 0 := by
  dsimp only [offDiag]; rw [mul_one, fr.orth_of hfg, smul_zero]

/-- For `f ≠ g`, `offDiag fr f g y` lies in `M_{1/2}(f) ∩ M_{1/2}(g)`. -/
theorem offDiag_mem {f g : ↥fr.F} (hfg : f ≠ g) (y : M) :
    f.val * offDiag fr f g y = (1 / 2 : ℝ) • offDiag fr f g y ∧
    g.val * offDiag fr f g y = (1 / 2 : ℝ) • offDiag fr f g y := by
  have h1 : ∀ {p q : M}, p * p = p → q * q = q → p * q = 0 →
      p * (p * (q * y)) = (1 / 2 : ℝ) • (p * (q * y)) := by
    intro p q hp hq hpq
    have hsplit : y = CommJordan.peirceProjOne ℝ p y + CommJordan.peirceProjHalf ℝ p y +
        CommJordan.peirceProjZero ℝ p y :=
      CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ p y
    have hq1 : q * CommJordan.peirceProjOne ℝ p y = 0 :=
      mul_eq_zero_of_orthog_proj_mem hp (by rwa [mul_comm]) (mul_peirceProjOne hp y)
    have hq0 : p * (q * CommJordan.peirceProjZero ℝ p y) = 0 :=
      (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ hp
        ((CommJordan.mem_peirceZero_iff ℝ).mpr hpq)
        ((CommJordan.mem_peirceZero_iff ℝ).mpr (mul_peirceProjZero hp y)))
    have hqh : p * (q * CommJordan.peirceProjHalf ℝ p y) =
        (1 / 2 : ℝ) • (q * CommJordan.peirceProjHalf ℝ p y) := by
      have := (CommJordan.mem_peirceHalf_iff ℝ).mp
        (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ hp
          ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using mul_peirceProjHalf hp y))
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hpq))
      rw [mul_comm q (CommJordan.peirceProjHalf ℝ p y)]
      simpa [one_div, CommJordan.peirceProjHalf_apply] using this
    have hpqy : p * (q * y) = (1 / 2 : ℝ) • (q * CommJordan.peirceProjHalf ℝ p y) := by
      conv_lhs => rw [hsplit]
      rw [mul_add q, mul_add q, hq1, zero_add, mul_add p, hq0, add_zero, hqh]
    rw [hpqy, mul_smul_comm, hqh]
  refine ⟨?_, ?_⟩
  · dsimp only [offDiag]
    rw [mul_smul_comm, h1 (fr.idem_of f) (fr.idem_of g) (fr.orth_of hfg), smul_comm]
  · rw [offDiag_comm fr hfg]
    dsimp only [offDiag]
    rw [mul_smul_comm, h1 (fr.idem_of g) (fr.idem_of f) (fr.orth_of hfg.symm), smul_comm]

theorem offDiag_eq_self {f g : ↥fr.F} {w : M}
    (hfw : f.val * w = (1 / 2 : ℝ) • w) (hgw : g.val * w = (1 / 2 : ℝ) • w) :
    offDiag fr f g w = w := by
  dsimp only [offDiag]
  rw [hgw, mul_smul_comm, hfw, smul_smul, smul_smul]; norm_num

theorem offDiag_eq_zero_of_mul_zero_left {f g : ↥fr.F} (hfg : f ≠ g) {z : M}
    (hfz : f.val * z = 0) : offDiag fr f g z = 0 := by
  rw [offDiag_comm fr hfg]; dsimp only [offDiag]; rw [hfz, mul_zero, smul_zero]

theorem offDiag_eq_zero_of_mul_zero_right {f g : ↥fr.F} {z : M}
    (hgz : g.val * z = 0) : offDiag fr f g z = 0 := by
  dsimp only [offDiag]; rw [hgz, mul_zero, smul_zero]

private theorem offDiag_eq_zero_of_mem_peirceOne_sup_peirceZero {f g : ↥fr.F} (hfg : f ≠ g)
    {z : M} (hz : z ∈ CommJordan.peirceOne ℝ f.val ⊔ CommJordan.peirceZero ℝ f.val) :
    offDiag fr f g z = 0 := by
  obtain ⟨z₁, hz₁, z₀, hz₀, rfl⟩ := Submodule.mem_sup.mp hz
  rw [offDiag_add]
  have h1 : g.val * z₁ = 0 := mul_eq_zero_of_orthog_proj_mem (fr.idem_of f) (fr.orth_of hfg.symm)
    ((CommJordan.mem_peirceOne_iff ℝ).mp hz₁)
  have h0 : f.val * (g.val * z₀) = 0 :=
    (CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ (fr.idem_of f)
      ((CommJordan.mem_peirceZero_iff ℝ).mpr (fr.orth_of hfg)) hz₀)
  simp [offDiag, h1, h0]

/-- The `(f, g)` matrix entry of `y : M` in the coordinate `*-algebra` `CoordAlg fr`. -/
def matEntry [DecidableEq ↥fr.F] (y : M) (f g : ↥fr.F) : CoordAlg fr :=
  if h : f = g then
    minCoeff (fr.min_of f) y • CoordAlg.one fr
  else
    CoordAlg.ofTransport h (offDiag_mem fr h y).1 (offDiag_mem fr h y).2

theorem matEntry_diag [DecidableEq ↥fr.F] (y : M) (f : ↥fr.F) :
    matEntry fr y f f = minCoeff (fr.min_of f) y • CoordAlg.one fr := by
  simp [matEntry]

theorem matEntry_offDiag [DecidableEq ↥fr.F] (y : M) {f g : ↥fr.F} (hfg : f ≠ g) :
    (matEntry fr y f g).val = fr.transport f g (offDiag fr f g y) := by
  simp [matEntry, hfg, CoordAlg.val_ofTransport]

theorem matEntry_zero [DecidableEq ↥fr.F] (f g : ↥fr.F) :
    matEntry fr 0 f g = 0 := by
  by_cases h : f = g
  · subst h; simp [matEntry, minCoeff_zero]
  · apply CoordAlg.ext
    rw [matEntry_offDiag fr 0 h, offDiag_zero, fr.transport_zero]; rfl

theorem matEntry_add [DecidableEq ↥fr.F] (x y : M) (f g : ↥fr.F) :
    matEntry fr (x + y) f g = matEntry fr x f g + matEntry fr y f g := by
  by_cases h : f = g
  · subst h; simp [matEntry, minCoeff_add, add_smul]
  · apply CoordAlg.ext
    change (matEntry fr (x + y) f g).val = (matEntry fr x f g).val + (matEntry fr y f g).val
    rw [matEntry_offDiag fr _ h, matEntry_offDiag fr _ h, matEntry_offDiag fr _ h,
      offDiag_add, fr.transport_add]

theorem matEntry_smul [DecidableEq ↥fr.F] (c : ℝ) (y : M) (f g : ↥fr.F) :
    matEntry fr (c • y) f g = c • matEntry fr y f g := by
  by_cases h : f = g
  · subst h; simp [matEntry, minCoeff_smul, mul_smul]
  · apply CoordAlg.ext
    change (matEntry fr (c • y) f g).val = c • (matEntry fr y f g).val
    rw [matEntry_offDiag fr _ h, matEntry_offDiag fr _ h, offDiag_smul, fr.transport_smul]

theorem matEntry_one [DecidableEq ↥fr.F] (f g : ↥fr.F) :
    matEntry fr 1 f g = if f = g then CoordAlg.one fr else 0 := by
  by_cases h : f = g
  · subst h; simp [matEntry, minCoeff_one]
  · simp only [h, ↓reduceIte]
    apply CoordAlg.ext
    rw [matEntry_offDiag fr 1 h, offDiag_one fr h, fr.transport_zero]; rfl

theorem matEntry_conj_symm [DecidableEq ↥fr.F] (y : M) (f g : ↥fr.F) :
    CoordAlg.conj (matEntry fr y f g) = matEntry fr y g f := by
  by_cases h : f = g
  · subst h
    rw [matEntry_diag, CoordAlg.conj_smul, CoordAlg.conj_one]
  · apply CoordAlg.ext
    have hmem := offDiag_mem fr h y
    rw [CoordAlg.val_conj]
    rw [matEntry_offDiag fr y h, matEntry_offDiag fr y (Ne.symm h), offDiag_comm fr (Ne.symm h),
      fr.transport_swap_eq_swapQuad_e0_e1 h hmem.1 hmem.2]

theorem norm_matEntry_offDiag [DecidableEq ↥fr.F] (y : M) {f g : ↥fr.F} (hfg : f ≠ g) :
    ‖matEntry fr y f g‖ = ‖offDiag fr f g y‖ := by
  change ‖(matEntry fr y f g).val‖ = ‖offDiag fr f g y‖
  rw [matEntry_offDiag fr y hfg, fr.norm_transport]

theorem norm_matEntry_diag [DecidableEq ↥fr.F] (y : M) (f : ↥fr.F) :
    ‖matEntry fr y f f‖ = |minCoeff (fr.min_of f) y| := by
  rw [matEntry_diag, norm_smul, Real.norm_eq_abs, CoordAlg.norm_one, mul_one]

private theorem cmul_conj_self [DecidableEq ↥fr.F] (u : CoordAlg fr) :
    CoordAlg.cmul u (CoordAlg.conj u) = (‖u‖ ^ 2) • CoordAlg.one fr := by
  have h := CoordAlg.conj_cmul_cmul (CoordAlg.conj u) (CoordAlg.one fr)
  rw [CoordAlg.conj_conj, CoordAlg.cmul_one] at h
  have hnc : ‖CoordAlg.conj u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (CoordAlg.conj u), CoordAlg.inner_conj_conj,
      real_inner_self_eq_norm_sq]
  rw [hnc] at h
  exact h

/-- Norm convergence of the half-Peirce off-diagonal series `∑ h ∈ K.erase f, offDiag fr f h y`
to `y_half = 2 • (f * y - U_f y)`, together with the row-wise Parseval identity. -/
theorem tendsto_sum_offDiag [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (f : ↥fr.F) (y : M) :
    Filter.Tendsto (fun K : Finset ↥fr.F ↦ ∑ h ∈ K.erase f, offDiag fr f h y)
      Filter.atTop (nhds ((2 : ℝ) • (f.val * y - CommJordan.quadOp ℝ f.val y))) ∧
    HasSum (fun h : ↥fr.F ↦ ‖matEntry fr y f h‖ ^ 2) (minCoeff (fr.min_of f) (y * y)) := by
  set yh : M := (2 : ℝ) • (f.val * y - CommJordan.quadOp ℝ f.val y)
  have hyh_eq : yh = CommJordan.peirceProjHalf ℝ f.val y := by
    dsimp only [yh]
    rw [quadOp_proj_eq_peirceProjOne (fr.idem_of f), CommJordan.peirceProjOne_apply,
      CommJordan.peirceProjHalf_apply]
    module
  have hfyh : f.val * yh = (1 / 2 : ℝ) • yh := by
    rw [hyh_eq]; simpa [one_div] using mul_peirceProjHalf (fr.idem_of f) y
  have hgh_yh : ∀ {g : ↥fr.F}, g ≠ f → g.val * yh = (1 / 2 : ℝ) • offDiag fr f g y := by
    intro g hgf
    have hgUf : g.val * CommJordan.quadOp ℝ f.val y = 0 :=
      mul_eq_zero_of_orthog_proj_mem (fr.idem_of f) (fr.orth_of hgf)
        (by rw [quadOp_proj_eq_peirceProjOne (fr.idem_of f)]
            exact mul_peirceProjOne (fr.idem_of f) y)
    dsimp only [yh, offDiag]
    rw [mul_smul_comm, mul_sub, hgUf, sub_zero,
      mul_mul_comm_of_orthog_proj (fr.idem_of g) (fr.orth_of hgf) y, smul_smul]
    norm_num
  have hpyth_sum : ∀ S : Finset ↥fr.F, f ∉ S →
      ‖∑ h ∈ S, offDiag fr f h y‖ ^ 2 = ∑ h ∈ S, ‖offDiag fr f h y‖ ^ 2 := by
    intro S hfS
    have hfwS : f.val * (∑ h ∈ S, offDiag fr f h y) =
        (1 / 2 : ℝ) • (∑ h ∈ S, offDiag fr f h y) := by
      rw [Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun h hh ↦ (offDiag_mem fr (fun (e : f = h) ↦ hfS (e ▸ hh)) y).1
    rw [norm_sq_eq_minCoeff_of_peirceHalf (fr.min_of f) hfwS, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [minCoeff_sum (fr.min_of f)]
    refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
    rw [minCoeff_sum (fr.min_of f)]
    have hfh₁ : f ≠ h₁ := fun h ↦ hfS (h ▸ hh₁)
    rw [Finset.sum_eq_single h₁]
    · exact (norm_sq_eq_minCoeff_of_peirceHalf (fr.min_of f) (offDiag_mem fr hfh₁ y).1).symm
    · intro h₂ hh₂ h₂₁
      have hfh₂ : f ≠ h₂ := fun h ↦ hfS (h ▸ hh₂)
      exact minCoeff_mul_eq_zero_of_orthog_peirceHalf (fr.min_of f) (fr.idem_of h₁)
        (fr.orth_of hfh₁) (offDiag_mem fr hfh₁ y).1 (offDiag_mem fr hfh₁ y).2
        (offDiag_mem fr hfh₂ y).1
        (fr.mul_eq_zero_of_peirceHalf_pair hfh₂ hfh₁ h₂₁
          (offDiag_mem fr hfh₂ y).1 (offDiag_mem fr hfh₂ y).2)
    · intro hnot; exact absurd hh₁ hnot
  have hpyth : ∀ S : Finset ↥fr.F, f ∉ S →
      ‖yh‖ ^ 2 = (∑ h ∈ S, ‖offDiag fr f h y‖ ^ 2) + ‖yh - ∑ h ∈ S, offDiag fr f h y‖ ^ 2 := by
    intro S hfS
    set wS : M := ∑ h ∈ S, offDiag fr f h y
    set rS : M := yh - wS
    have hfwS : f.val * wS = (1 / 2 : ℝ) • wS := by
      dsimp only [wS]
      rw [Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun h hh ↦ (offDiag_mem fr (fun (e : f = h) ↦ hfS (e ▸ hh)) y).1
    have hfrS : f.val * rS = (1 / 2 : ℝ) • rS := by
      dsimp only [rS]; rw [mul_sub, hfyh, hfwS, smul_sub]
    have hhrS : ∀ h ∈ S, h.val * rS = 0 := by
      intro h hh
      have hhf : h ≠ f := fun (e : h = f) ↦ hfS (e ▸ hh)
      dsimp only [rS, wS]
      rw [mul_sub, hgh_yh hhf, Finset.mul_sum, Finset.sum_eq_single h]
      · rw [(offDiag_mem fr hhf.symm y).2, sub_self]
      · intro h' hh' hh'h
        have hfh' : f ≠ h' := fun (e : f = h') ↦ hfS (e ▸ hh')
        exact fr.mul_eq_zero_of_peirceHalf_pair hfh' hhf.symm hh'h
          (offDiag_mem fr hfh' y).1 (offDiag_mem fr hfh' y).2
      · intro hnot; exact absurd hh hnot
    have hcross : minCoeff (fr.min_of f) (wS * rS) = 0 := by
      dsimp only [wS]
      rw [Finset.sum_mul, minCoeff_sum (fr.min_of f)]
      refine Finset.sum_eq_zero fun h hh ↦ ?_
      have hfh : f ≠ h := fun (e : f = h) ↦ hfS (e ▸ hh)
      exact minCoeff_mul_eq_zero_of_orthog_peirceHalf (fr.min_of f) (fr.idem_of h)
        (fr.orth_of hfh) (offDiag_mem fr hfh y).1 (offDiag_mem fr hfh y).2 hfrS (hhrS h hh)
    have hyh_wr : yh = wS + rS := by dsimp only [rS]; abel
    rw [norm_sq_eq_minCoeff_of_peirceHalf (fr.min_of f) hfyh,
      norm_sq_eq_minCoeff_of_peirceHalf (fr.min_of f) hfrS,
      ← hpyth_sum S hfS, norm_sq_eq_minCoeff_of_peirceHalf (fr.min_of f) hfwS]
    conv_lhs => rw [hyh_wr]
    rw [add_mul, mul_add, mul_add, mul_comm rS wS, minCoeff_add, minCoeff_add, minCoeff_add,
      hcross]
    ring
  let gfn : ↥fr.F → ℝ := fun h ↦ if h = f then 0 else ‖offDiag fr f h y‖ ^ 2
  have hgfn_sum : ∀ K : Finset ↥fr.F, ∑ h ∈ K, gfn h = ∑ h ∈ K.erase f, ‖offDiag fr f h y‖ ^ 2 := by
    intro K
    by_cases hfK : f ∈ K
    · rw [← Finset.add_sum_erase K gfn hfK]
      have h0 : gfn f = 0 := by simp [gfn]
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hhf : h ≠ f := Finset.ne_of_mem_erase hh
      simp [gfn, hhf]
    · rw [Finset.erase_eq_of_notMem hfK]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hhf : h ≠ f := fun e ↦ hfK (e ▸ hh)
      simp [gfn, hhf]
  have hsumm_gfn : Summable gfn := by
    refine summable_of_sum_le (c := ‖yh‖ ^ 2)
      (fun h ↦ by dsimp only [gfn]; split_ifs <;> positivity) fun K ↦ ?_
    rw [hgfn_sum K]
    linarith [hpyth (K.erase f) (Finset.notMem_erase f K),
      sq_nonneg ‖yh - ∑ h ∈ K.erase f, offDiag fr f h y‖]
  let wNet : Finset ↥fr.F → M := fun K ↦ ∑ h ∈ K.erase f, offDiag fr f h y
  have hcauchy : Cauchy (Filter.map wNet Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    have hε2 : 0 < ε ^ 2 / 4 := by positivity
    have hlim := Metric.tendsto_atTop.mp hsumm_gfn.hasSum (ε ^ 2 / 4) hε2
    obtain ⟨K₀, hK₀⟩ := hlim
    refine ⟨wNet '' {K | K₀ ⊆ K}, Filter.image_mem_map (Filter.mem_atTop K₀), ?_⟩
    rintro _ ⟨K₁, hK₁, rfl⟩ _ ⟨K₂, hK₂, rfl⟩
    have hstep : ∀ K : Finset ↥fr.F, K₀ ⊆ K → ‖wNet K - wNet K₀‖ < ε / 2 := by
      intro K hK
      have hdiff : wNet K - wNet K₀ = ∑ h ∈ (K.erase f) \ (K₀.erase f), offDiag fr f h y := by
        dsimp only [wNet]
        exact (Finset.sum_sdiff_eq_sub (Finset.erase_subset_erase f hK)).symm
      have hfnot : f ∉ (K.erase f) \ (K₀.erase f) := fun h ↦
        (Finset.notMem_erase f K) (Finset.mem_sdiff.mp h).1
      have hsq : ‖wNet K - wNet K₀‖ ^ 2 =
          (∑ h ∈ K, gfn h) - (∑ h ∈ K₀, gfn h) := by
        rw [hdiff, hpyth_sum _ hfnot, hgfn_sum K, hgfn_sum K₀,
          Finset.sum_sdiff_eq_sub (Finset.erase_subset_erase f hK)]
      have hle_sum : ∑ h ∈ K, gfn h ≤ ∑' h, gfn h :=
        hsumm_gfn.sum_le_tsum K fun h _ ↦ by dsimp only [gfn]; split_ifs <;> positivity
      have hK0_dist : |∑ h ∈ K₀, gfn h - ∑' h, gfn h| < ε ^ 2 / 4 := by
        simpa [Real.dist_eq] using hK₀ K₀ le_rfl
      have hsq_lt : ‖wNet K - wNet K₀‖ ^ 2 < (ε / 2) ^ 2 := by
        have habs := (abs_lt.mp hK0_dist).1
        rw [hsq]; nlinarith
      nlinarith [norm_nonneg (wNet K - wNet K₀)]
    calc
      dist (wNet K₁) (wNet K₂) = ‖wNet K₁ - wNet K₂‖ := dist_eq_norm _ _
      _ = ‖(wNet K₁ - wNet K₀) - (wNet K₂ - wNet K₀)‖ := by congr 1; abel
      _ ≤ ‖wNet K₁ - wNet K₀‖ + ‖wNet K₂ - wNet K₀‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hstep K₁ hK₁) (hstep K₂ hK₂)
      _ = ε := add_halves ε
  obtain ⟨wLim, hwLim⟩ := CompleteSpace.complete hcauchy
  have htend : Filter.Tendsto wNet Filter.atTop (nhds wLim) := hwLim
  set rLim : M := yh - wLim
  have hfrLim : f.val * rLim = (1 / 2 : ℝ) • rLim := by
    have ht1 : Filter.Tendsto (fun K ↦ f.val * wNet K) Filter.atTop (nhds (f.val * wLim)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp htend
    have ht2 : Filter.Tendsto (fun K ↦ (1 / 2 : ℝ) • wNet K) Filter.atTop
        (nhds ((1 / 2 : ℝ) • wLim)) :=
      (continuous_const.smul continuous_id).continuousAt.tendsto.comp htend
    have heq : (fun K ↦ f.val * wNet K) = (fun K ↦ (1 / 2 : ℝ) • wNet K) := by
      funext K; dsimp only [wNet]
      rw [Finset.mul_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun h hh ↦ (offDiag_mem fr (Finset.ne_of_mem_erase hh).symm y).1
    have hfwLim : f.val * wLim = (1 / 2 : ℝ) • wLim := tendsto_nhds_unique (heq ▸ ht1) ht2
    dsimp only [rLim]; rw [mul_sub, hfyh, hfwLim, smul_sub]
  have hgrLim : ∀ g ∈ fr.F, g ≠ f.val → g * rLim = 0 := by
    intro g hgF hgf
    let g' : ↥fr.F := ⟨g, hgF⟩
    have hgf' : g' ≠ f := fun h ↦ hgf (congrArg Subtype.val h)
    have ht1 : Filter.Tendsto (fun K ↦ g'.val * wNet K) Filter.atTop (nhds (g'.val * wLim)) :=
      (continuous_const.mul continuous_id).continuousAt.tendsto.comp htend
    have hev : ∀ᶠ K : Finset ↥fr.F in Filter.atTop,
        g'.val * wNet K = (1 / 2 : ℝ) • offDiag fr f g' y := by
      refine Filter.eventually_atTop.mpr ⟨{g'}, fun K hK ↦ ?_⟩
      have hg'K : g' ∈ K.erase f := Finset.mem_erase.mpr ⟨hgf', hK (Finset.mem_singleton_self g')⟩
      dsimp only [wNet]
      rw [Finset.mul_sum, Finset.sum_eq_single g']
      · exact (offDiag_mem fr hgf'.symm y).2
      · intro h hh hhg'
        have hfh : f ≠ h := (Finset.ne_of_mem_erase hh).symm
        exact fr.mul_eq_zero_of_peirceHalf_pair hfh hgf'.symm hhg'
          (offDiag_mem fr hfh y).1 (offDiag_mem fr hfh y).2
      · intro hnot; exact absurd hg'K hnot
    have hgwLim : g'.val * wLim = (1 / 2 : ℝ) • offDiag fr f g' y :=
      tendsto_nhds_unique ht1 (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    dsimp only [rLim]
    rw [mul_sub, hgh_yh hgf', hgwLim, sub_self]
  have hrLim0 : rLim = 0 :=
    peirceHalf_eq_zero_of_orthog_all fr.hF_min fr.hF_orth hmax f.property hfrLim hgrLim
  have hwLim_eq : wLim = yh := (sub_eq_zero.mp hrLim0).symm
  rw [hwLim_eq] at htend
  refine ⟨htend, ?_⟩
  have hnorm_tend : Filter.Tendsto (fun K : Finset ↥fr.F ↦ ‖yh - wNet K‖ ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun K ↦ yh - wNet K) Filter.atTop (nhds (yh - yh)) :=
      tendsto_const_nhds.sub htend
    rw [sub_self] at h1
    simpa using h1.norm.pow 2
  have hsum_gfn_tend : Filter.Tendsto (fun K : Finset ↥fr.F ↦ ∑ h ∈ K, gfn h)
      Filter.atTop (nhds (‖yh‖ ^ 2)) := by
    have hsub : (fun K : Finset ↥fr.F ↦ ∑ h ∈ K, gfn h) =
        fun K ↦ ‖yh‖ ^ 2 - ‖yh - wNet K‖ ^ 2 := by
      funext K; rw [hgfn_sum K]
      linarith [hpyth (K.erase f) (Finset.notMem_erase f K)]
    rw [hsub]
    simpa using (tendsto_const_nhds (x := ‖yh‖ ^ 2)).sub hnorm_tend
  have hhas_gfn : HasSum gfn (‖yh‖ ^ 2) := hsum_gfn_tend
  have hhas_diag : HasSum (fun h : ↥fr.F ↦ if h = f then (minCoeff (fr.min_of f) y) ^ 2 else 0)
      ((minCoeff (fr.min_of f) y) ^ 2) := hasSum_ite_eq f _
  have hhas_add := hhas_diag.add hhas_gfn
  rw [← minCoeff_mul_self_eq_sq_add_norm_sq (fr.min_of f) y] at hhas_add
  refine hhas_add.congr_fun fun h ↦ ?_
  by_cases hhf : h = f
  · subst hhf
    rw [ite_eq_left rfl, norm_matEntry_diag, sq_abs]
    simp [gfn]
  · simp [gfn, hhf, norm_matEntry_offDiag fr y (Ne.symm hhf)]

/-! ### 3. Exact Matrix-Square Formula -/

/-- Exact matrix-square identity:
`HasSum (fun h ↦ cmul (matEntry fr y f h) (matEntry fr y h g)) (matEntry fr (y * y) f g)`. -/
theorem matEntry_mul_self [DecidableEq ↥fr.F]
    (hmax : ∀ y : M, (∀ f ∈ fr.F, f * y = 0) → y = 0) (y : M) (f g : ↥fr.F) :
    HasSum (fun h : ↥fr.F ↦ CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g))
      (matEntry fr (y * y) f g) := by
  by_cases hfg : f = g
  · subst hfg
    have hparseval := (tendsto_sum_offDiag fr hmax f y).2
    have hcont : Continuous (fun r : ℝ ↦ r • CoordAlg.one fr) :=
      continuous_id.smul continuous_const
    have hsm := hparseval.map (LinearMap.smulRight (LinearMap.id (R := ℝ)) (CoordAlg.one fr)) hcont
    rw [LinearMap.smulRight_apply, LinearMap.id_apply, ← matEntry_diag fr (y * y) f] at hsm
    refine hsm.congr_fun fun h ↦ ?_
    change CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h f) =
      ‖matEntry fr y f h‖ ^ 2 • CoordAlg.one fr
    rw [← matEntry_conj_symm fr y f h, cmul_conj_self]
  · -- Off-diagonal case `f ≠ g`.
    have hfg : f ≠ g := hfg
    set df : ℝ := minCoeff (fr.min_of f) y
    set dg : ℝ := minCoeff (fr.min_of g) y
    set wfg : M := offDiag fr f g y
    set yf : M := (2 : ℝ) • (f.val * y - CommJordan.quadOp ℝ f.val y)
    set yg : M := (2 : ℝ) • (g.val * y - CommJordan.quadOp ℝ g.val y)
    set uf : M := yf - wfg
    set ug : M := yg - wfg
    set p : M := f.val + g.val
    set z00 : M := CommJordan.quadOp ℝ (1 - p) y
    have hp_idem : p * p = p := by
      dsimp only [p]
      rw [add_mul, mul_add, mul_add, fr.idem_of f, fr.idem_of g, fr.orth_of hfg,
        mul_comm g.val f.val, fr.orth_of hfg, add_zero, zero_add]
    have hUp_y : CommJordan.quadOp ℝ p y = df • f.val + dg • g.val + wfg := by
      have hUf : CommJordan.quadOp ℝ f.val y = df • f.val := quadOp_eq_minCoeff (fr.min_of f) y
      have hUg : CommJordan.quadOp ℝ g.val y = dg • g.val := quadOp_eq_minCoeff (fr.min_of g) y
      rw [← hUf, ← hUg]
      dsimp only [p, wfg, offDiag]
      rw [CommJordan.quadOp_apply, CommJordan.quadOp_apply, CommJordan.quadOp_apply,
        hp_idem, fr.idem_of f, fr.idem_of g,
        add_mul f.val g.val y, add_mul f.val g.val (f.val * y + g.val * y),
        mul_add f.val (f.val * y) (g.val * y), mul_add g.val (f.val * y) (g.val * y),
        mul_mul_comm_of_orthog_proj (fr.idem_of g) (fr.orth_of hfg.symm) y]
      module
    have hPh_y : CommJordan.peirceProjHalf ℝ p y = uf + ug := by
      have h2 : CommJordan.peirceProjHalf ℝ p y = (2 : ℝ) • (p * y - CommJordan.quadOp ℝ p y) := by
        rw [CommJordan.peirceProjHalf_apply, CommJordan.quadOp_apply, hp_idem]; module
      have hUf : CommJordan.quadOp ℝ f.val y = df • f.val := quadOp_eq_minCoeff (fr.min_of f) y
      have hUg : CommJordan.quadOp ℝ g.val y = dg • g.val := quadOp_eq_minCoeff (fr.min_of g) y
      rw [h2, hUp_y]
      dsimp only [uf, ug, yf, yg, p]
      rw [hUf, hUg, add_mul]; module
    have hy_split : y = (df • f.val + dg • g.val) + wfg + uf + ug + z00 := by
      have h := CommJordan.eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ p y
      rw [← quadOp_proj_eq_peirceProjOne hp_idem, peirceProjZero_eq_quadOp_one_sub hp_idem,
        hUp_y, hPh_y] at h
      conv_lhs => rw [h]
      dsimp only [z00]; abel
    have hfwfg : f.val * wfg = (1 / 2 : ℝ) • wfg := (offDiag_mem fr hfg y).1
    have hgwfg : g.val * wfg = (1 / 2 : ℝ) • wfg := (offDiag_mem fr hfg y).2
    have hfyf : f.val * yf = (1 / 2 : ℝ) • yf := by
      have : yf = CommJordan.peirceProjHalf ℝ f.val y := by
        dsimp only [yf]
        rw [quadOp_proj_eq_peirceProjOne (fr.idem_of f), CommJordan.peirceProjOne_apply,
          CommJordan.peirceProjHalf_apply]; module
      rw [this]; simpa [one_div] using mul_peirceProjHalf (fr.idem_of f) y
    have hgyg : g.val * yg = (1 / 2 : ℝ) • yg := by
      have : yg = CommJordan.peirceProjHalf ℝ g.val y := by
        dsimp only [yg]
        rw [quadOp_proj_eq_peirceProjOne (fr.idem_of g), CommJordan.peirceProjOne_apply,
          CommJordan.peirceProjHalf_apply]; module
      rw [this]; simpa [one_div] using mul_peirceProjHalf (fr.idem_of g) y
    have hgyf : g.val * yf = (1 / 2 : ℝ) • wfg := by
      have hgUf : g.val * CommJordan.quadOp ℝ f.val y = 0 :=
        mul_eq_zero_of_orthog_proj_mem (fr.idem_of f) (fr.orth_of hfg.symm)
          (by rw [quadOp_proj_eq_peirceProjOne (fr.idem_of f)]
              exact mul_peirceProjOne (fr.idem_of f) y)
      dsimp only [yf, wfg, offDiag]
      rw [mul_smul_comm, mul_sub, hgUf, sub_zero,
        mul_mul_comm_of_orthog_proj (fr.idem_of g) (fr.orth_of hfg.symm) y, smul_smul]; norm_num
    have hfyg : f.val * yg = (1 / 2 : ℝ) • wfg := by
      have hfUg : f.val * CommJordan.quadOp ℝ g.val y = 0 :=
        mul_eq_zero_of_orthog_proj_mem (fr.idem_of g) (fr.orth_of hfg)
          (by rw [quadOp_proj_eq_peirceProjOne (fr.idem_of g)]
              exact mul_peirceProjOne (fr.idem_of g) y)
      dsimp only [yg, wfg, offDiag]
      rw [mul_smul_comm, mul_sub, hfUg, sub_zero, smul_smul]; norm_num
    have hfuf : f.val * uf = (1 / 2 : ℝ) • uf := by
      dsimp only [uf]; rw [mul_sub, hfyf, hfwfg, smul_sub]
    have hguf : g.val * uf = 0 := by
      dsimp only [uf]; rw [mul_sub, hgyf, hgwfg, sub_self]
    have hgug : g.val * ug = (1 / 2 : ℝ) • ug := by
      dsimp only [ug]; rw [mul_sub, hgyg, hgwfg, smul_sub]
    have hfug : f.val * ug = 0 := by
      dsimp only [ug]; rw [mul_sub, hfyg, hfwfg, sub_self]
    have hpz00 : p * z00 = 0 := by
      dsimp only [z00]
      rw [← peirceProjZero_eq_quadOp_one_sub hp_idem]
      exact mul_peirceProjZero hp_idem y
    have hfz00 : f.val * z00 = 0 := by
      have h1 : (1 - p) * z00 = z00 := by rw [sub_mul, one_mul, hpz00, sub_zero]
      have hq : (1 - p) * (1 - p) = 1 - p := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp_idem]; abel
      have hfq : f.val * (1 - p) = 0 := by
        dsimp only [p]; rw [mul_sub, mul_one, mul_add, fr.idem_of f, fr.orth_of hfg, add_zero,
          sub_self]
      exact mul_eq_zero_of_orthog_proj_mem hq hfq h1
    have hgz00 : g.val * z00 = 0 := by
      have h1 : (1 - p) * z00 = z00 := by rw [sub_mul, one_mul, hpz00, sub_zero]
      have hq : (1 - p) * (1 - p) = 1 - p := by
        rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, hp_idem]; abel
      have hgq : g.val * (1 - p) = 0 := by
        dsimp only [p]; rw [mul_sub, mul_one, mul_add, fr.orth_of hfg.symm, fr.idem_of g, zero_add,
          sub_self]
      exact mul_eq_zero_of_orthog_proj_mem hq hgq h1
    -- Compute `offDiag fr f g (y * y) = (df + dg) • wfg + 2 • (uf * ug)`.
    have hoff_yy : offDiag fr f g (y * y) = (df + dg) • wfg + (2 : ℝ) • (uf * ug) := by
      set d : M := df • f.val + dg • g.val
      have hdd : offDiag fr f g (d * d) = 0 := by
        dsimp only [d]
        rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, fr.idem_of f,
          smul_mul_assoc, mul_smul_comm, fr.orth_of hfg,
          smul_mul_assoc, mul_smul_comm, fr.orth_of hfg.symm,
          smul_mul_assoc, mul_smul_comm, fr.idem_of g]
        simp only [smul_zero, add_zero, zero_add]
        rw [offDiag_add, offDiag_smul, offDiag_smul, offDiag_smul, offDiag_smul,
          offDiag_eq_zero_of_mul_zero_right fr (fr.orth_of hfg.symm),
          offDiag_eq_zero_of_mul_zero_left fr hfg (fr.orth_of hfg)]
        simp
      have hdw : offDiag fr f g (d * wfg) = ((df + dg) / 2) • wfg := by
        have h1 : d * wfg = ((df + dg) / 2) • wfg := by
          dsimp only [d]
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, hfwfg, hgwfg, smul_smul, smul_smul,
            ← add_smul]
          congr 1; ring
        rw [h1, offDiag_smul, offDiag_eq_self fr hfwfg hgwfg]
      have hduf : offDiag fr f g (d * uf) = 0 := by
        have h1 : d * uf = (df / 2) • uf := by
          dsimp only [d]
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, hfuf, hguf, smul_zero, add_zero, smul_smul]
          congr 1; ring
        rw [h1, offDiag_smul, offDiag_eq_zero_of_mul_zero_right fr hguf, smul_zero]
      have hdug : offDiag fr f g (d * ug) = 0 := by
        have h1 : d * ug = (dg / 2) • ug := by
          dsimp only [d]
          rw [add_mul, smul_mul_assoc, smul_mul_assoc, hfug, hgug, smul_zero, zero_add, smul_smul]
          congr 1; ring
        rw [h1, offDiag_smul, offDiag_eq_zero_of_mul_zero_left fr hfg hfug, smul_zero]
      have hdz : d * z00 = 0 := by
        dsimp only [d]
        rw [add_mul, smul_mul_assoc, smul_mul_assoc, hfz00, hgz00, smul_zero, smul_zero, add_zero]
      have hww : offDiag fr f g (wfg * wfg) = 0 := by
        rw [mul_self_of_peirceHalf_minimal_pair (fr.min_of f) (fr.min_of g) (fr.orth_of hfg)
          hfwfg hgwfg, offDiag_smul, offDiag_add,
          offDiag_eq_zero_of_mul_zero_right fr (fr.orth_of hfg.symm),
          offDiag_eq_zero_of_mul_zero_left fr hfg (fr.orth_of hfg), add_zero, smul_zero]
      have hwuf : offDiag fr f g (wfg * uf) = 0 :=
        offDiag_eq_zero_of_mem_peirceOne_sup_peirceZero fr hfg
          (CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ (fr.idem_of f)
            ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfwfg))
            ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfuf)))
      have hwug : offDiag fr f g (wfg * ug) = 0 := by
        rw [offDiag_comm fr hfg]
        exact offDiag_eq_zero_of_mem_peirceOne_sup_peirceZero fr hfg.symm
          (CommJordan.mul_mem_peirceOne_sup_peirceZero_of_mem_peirceHalf ℝ (fr.idem_of g)
            ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hgwfg))
            ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hgug)))
      have hwz : wfg * z00 = 0 := by
        have hpw : p * wfg = wfg := by
          dsimp only [p]; rw [add_mul, hfwfg, hgwfg, ← add_smul]; norm_num
        exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hp_idem
          ((CommJordan.mem_peirceOne_iff ℝ).mpr hpw) ((CommJordan.mem_peirceZero_iff ℝ).mpr hpz00)
      have hufuf : offDiag fr f g (uf * uf) = 0 :=
        offDiag_eq_zero_of_mul_zero_right fr
          ((CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ (fr.idem_of g)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hguf)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hguf)))
      have hugug : offDiag fr f g (ug * ug) = 0 :=
        offDiag_eq_zero_of_mul_zero_left fr hfg
          ((CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ (fr.idem_of f)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hfug)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hfug)))
      have hufz : offDiag fr f g (uf * z00) = 0 :=
        offDiag_eq_zero_of_mul_zero_right fr
          ((CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ (fr.idem_of g)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hguf)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hgz00)))
      have hugz : offDiag fr f g (ug * z00) = 0 :=
        offDiag_eq_zero_of_mul_zero_left fr hfg
          ((CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ (fr.idem_of f)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hfug)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hfz00)))
      have hzz : offDiag fr f g (z00 * z00) = 0 :=
        offDiag_eq_zero_of_mul_zero_left fr hfg
          ((CommJordan.mem_peirceZero_iff ℝ).mp (CommJordan.mul_mem_peirceZero ℝ (fr.idem_of f)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hfz00)
            ((CommJordan.mem_peirceZero_iff ℝ).mpr hfz00)))
      have hufug_mem : f.val * (uf * ug) = (1 / 2 : ℝ) • (uf * ug) ∧
          g.val * (uf * ug) = (1 / 2 : ℝ) • (uf * ug) := by
        refine ⟨?_, ?_⟩
        · have := (CommJordan.mem_peirceHalf_iff ℝ).mp
            (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of f)
              ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hfuf))
              ((CommJordan.mem_peirceZero_iff ℝ).mpr hfug))
          simpa [one_div] using this
        · have := (CommJordan.mem_peirceHalf_iff ℝ).mp
            (CommJordan.mul_mem_peirceHalf_of_mem_peirceZero ℝ (fr.idem_of g)
              ((CommJordan.mem_peirceHalf_iff ℝ).mpr (by simpa [one_div] using hgug))
              ((CommJordan.mem_peirceZero_iff ℝ).mpr hguf))
          rw [mul_comm ug uf] at this
          simpa [one_div] using this
      have hufug : offDiag fr f g (uf * ug) = uf * ug :=
        offDiag_eq_self fr hufug_mem.1 hufug_mem.2
      have hexp : y * y = d * d + wfg * wfg + uf * uf + ug * ug + z00 * z00 +
          (2 : ℝ) • (d * wfg) + (2 : ℝ) • (d * uf) + (2 : ℝ) • (d * ug) + (2 : ℝ) • (d * z00) +
          (2 : ℝ) • (wfg * uf) + (2 : ℝ) • (wfg * ug) + (2 : ℝ) • (wfg * z00) +
          (2 : ℝ) • (uf * ug) + (2 : ℝ) • (uf * z00) + (2 : ℝ) • (ug * z00) := by
        conv_lhs => rw [hy_split]
        simp only [add_mul, mul_add, two_smul, mul_comm wfg d, mul_comm uf d, mul_comm ug d,
          mul_comm z00 d, mul_comm uf wfg, mul_comm ug wfg, mul_comm z00 wfg,
          mul_comm ug uf, mul_comm z00 uf, mul_comm z00 ug]
        abel
      rw [hexp]
      simp only [offDiag_add, offDiag_smul, hdd, hww, hufuf, hugug, hzz, hdw, hduf,
        hdug, hdz, hwuf, hwug, hwz, hufug, hufz, hugz, smul_zero, add_zero, zero_add]
      rw [smul_smul, show (2 : ℝ) * ((df + dg) / 2) = df + dg by ring]
    -- Now pass to the limit `K → atTop` using `tendsto_sum_offDiag`.
    have htend_f := (tendsto_sum_offDiag fr hmax f y).1
    have htend_g := (tendsto_sum_offDiag fr hmax g y).1
    have htend_uf : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        ∑ h ∈ (K.erase f).erase g, offDiag fr f h y) Filter.atTop (nhds uf) := by
      have hev : ∀ᶠ K : Finset ↥fr.F in Filter.atTop,
          ∑ h ∈ (K.erase f).erase g, offDiag fr f h y =
            (∑ h ∈ K.erase f, offDiag fr f h y) - wfg := by
        refine Filter.eventually_atTop.mpr ⟨{g}, fun K hK ↦ ?_⟩
        have hgK : g ∈ K.erase f :=
          Finset.mem_erase.mpr ⟨hfg.symm, hK (Finset.mem_singleton_self g)⟩
        have h := Finset.add_sum_erase (K.erase f) (fun h ↦ offDiag fr f h y) hgK
        exact eq_sub_of_add_eq' h
      exact (htend_f.sub tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm)
    have htend_ug : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        ∑ h ∈ (K.erase f).erase g, offDiag fr g h y) Filter.atTop (nhds ug) := by
      have hev : ∀ᶠ K : Finset ↥fr.F in Filter.atTop,
          ∑ h ∈ (K.erase f).erase g, offDiag fr g h y =
            (∑ h ∈ K.erase g, offDiag fr g h y) - wfg := by
        refine Filter.eventually_atTop.mpr ⟨{f}, fun K hK ↦ ?_⟩
        have hfK : f ∈ K.erase g := Finset.mem_erase.mpr ⟨hfg, hK (Finset.mem_singleton_self f)⟩
        have h := Finset.add_sum_erase (K.erase g) (fun h ↦ offDiag fr g h y) hfK
        rw [offDiag_comm fr hfg.symm] at h
        rw [Finset.erase_right_comm]
        exact eq_sub_of_add_eq' h
      exact (htend_g.sub tendsto_const_nhds).congr' (hev.mono fun _ h ↦ h.symm)
    have htend_prod : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        (2 : ℝ) • ((∑ h ∈ (K.erase f).erase g, offDiag fr f h y) *
          (∑ h ∈ (K.erase f).erase g, offDiag fr g h y)))
        Filter.atTop (nhds ((2 : ℝ) • (uf * ug))) :=
      tendsto_const_nhds.smul (htend_uf.mul htend_ug)
    have htr_cont : Continuous (fr.transport f g) := by
      let L : M →ₗ[ℝ] M :=
        { toFun := fr.transport f g
          map_add' := fr.transport_add f g
          map_smul' := fun c x ↦ fr.transport_smul f g c x }
      exact (L.mkContinuous 1 fun x ↦ by
        change ‖fr.transport f g x‖ ≤ 1 * ‖x‖; rw [fr.norm_transport, one_mul]).continuous
    have htend_tr : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        fr.transport f g ((df + dg) • wfg + (2 : ℝ) •
          ((∑ h ∈ (K.erase f).erase g, offDiag fr f h y) *
            (∑ h ∈ (K.erase f).erase g, offDiag fr g h y))))
        Filter.atTop (nhds (fr.transport f g (offDiag fr f g (y * y)))) := by
      rw [hoff_yy]
      exact htr_cont.continuousAt.tendsto.comp (tendsto_const_nhds.add htend_prod)
    -- Identify the finite sum inside `htend_tr` with `∑ h ∈ K, (cmul ...).val`.
    have hev_val : ∀ᶠ K : Finset ↥fr.F in Filter.atTop,
        (∑ h ∈ K, CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g)).val =
          fr.transport f g ((df + dg) • wfg + (2 : ℝ) •
            ((∑ h ∈ (K.erase f).erase g, offDiag fr f h y) *
              (∑ h ∈ (K.erase f).erase g, offDiag fr g h y))) := by
      refine Filter.eventually_atTop.mpr ⟨{f, g}, fun K hK ↦ ?_⟩
      have hfK : f ∈ K := hK (by simp)
      have hgK : g ∈ K.erase f := Finset.mem_erase.mpr ⟨hfg.symm, hK (by simp)⟩
      let S : Finset ↥fr.F := (K.erase f).erase g
      have hK_split : ∑ h ∈ K, CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g) =
          CoordAlg.cmul (matEntry fr y f f) (matEntry fr y f g) +
          CoordAlg.cmul (matEntry fr y f g) (matEntry fr y g g) +
          ∑ h ∈ S, CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g) := by
        rw [← Finset.add_sum_erase K _ hfK, ← Finset.add_sum_erase (K.erase f) _ hgK, add_assoc]
      have hterm_fg : (CoordAlg.cmul (matEntry fr y f f) (matEntry fr y f g) +
          CoordAlg.cmul (matEntry fr y f g) (matEntry fr y g g)).val =
          fr.transport f g ((df + dg) • wfg) := by
        rw [matEntry_diag, matEntry_diag, CoordAlg.smul_cmul, CoordAlg.one_cmul,
          CoordAlg.cmul_smul, CoordAlg.cmul_one, ← add_smul]
        change (df + dg) • (matEntry fr y f g).val = _
        rw [matEntry_offDiag fr y hfg, fr.transport_smul]
      have hcross_zero : ∀ h₁ ∈ S, ∀ h₂ ∈ S, h₁ ≠ h₂ →
          offDiag fr f h₁ y * offDiag fr g h₂ y = 0 := by
        intro h₁ hh₁ h₂ hh₂ h12
        have hfh₁ : f ≠ h₁ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh₁)).symm
        have hgh₁ : g ≠ h₁ := (Finset.ne_of_mem_erase hh₁).symm
        have hfh₂ : f ≠ h₂ := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh₂)).symm
        have hgh₂ : g ≠ h₂ := (Finset.ne_of_mem_erase hh₂).symm
        let p₁ : M := f.val + h₁.val
        have hp₁ : p₁ * p₁ = p₁ := by
          dsimp only [p₁]
          rw [add_mul, mul_add, mul_add, fr.idem_of f, fr.idem_of h₁, fr.orth_of hfh₁,
            mul_comm h₁.val f.val, fr.orth_of hfh₁, add_zero, zero_add]
        have hmem1 : p₁ * offDiag fr f h₁ y = offDiag fr f h₁ y := by
          dsimp only [p₁]
          rw [add_mul, (offDiag_mem fr hfh₁ y).1, (offDiag_mem fr hfh₁ y).2, ← add_smul]; norm_num
        have hmem0 : p₁ * offDiag fr g h₂ y = 0 := by
          dsimp only [p₁]
          rw [add_mul,
            fr.mul_eq_zero_of_peirceHalf_pair hgh₂ hfg.symm hfh₂.symm
              (offDiag_mem fr hgh₂ y).1 (offDiag_mem fr hgh₂ y).2,
            fr.mul_eq_zero_of_peirceHalf_pair hgh₂ hgh₁ h12.symm
              (offDiag_mem fr hgh₂ y).1 (offDiag_mem fr hgh₂ y).2,
            add_zero]
        exact CommJordan.mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ hp₁
          ((CommJordan.mem_peirceOne_iff ℝ).mpr hmem1)
          ((CommJordan.mem_peirceZero_iff ℝ).mpr hmem0)
      have hprod_eq : (2 : ℝ) • ((∑ h ∈ S, offDiag fr f h y) * (∑ h ∈ S, offDiag fr g h y)) =
          ∑ h ∈ S, (2 : ℝ) • (offDiag fr f h y * offDiag fr g h y) := by
        rw [Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun h₁ hh₁ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_eq_single h₁]
        · intro h₂ hh₂ h21; exact hcross_zero h₁ hh₁ h₂ hh₂ h21.symm
        · intro hnot; exact absurd hh₁ hnot
      have hval_sum : ∀ (T : Finset ↥fr.F) (φ : ↥fr.F → CoordAlg fr),
          (∑ h ∈ T, φ h).val = ∑ h ∈ T, (φ h).val := by
        intro T φ
        induction T using Finset.induction_on with
        | empty => rfl
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has]
          exact congrArg ((φ a).val + ·) ih
      have htr_sum : ∀ (T : Finset ↥fr.F) (φ : ↥fr.F → M),
          fr.transport f g (∑ h ∈ T, φ h) = ∑ h ∈ T, fr.transport f g (φ h) := by
        intro T φ
        induction T using Finset.induction_on with
        | empty => simp [fr.transport_zero]
        | insert a s has ih =>
          rw [Finset.sum_insert has, Finset.sum_insert has, fr.transport_add, ih]
      rw [hK_split]
      change (CoordAlg.cmul (matEntry fr y f f) (matEntry fr y f g) +
          CoordAlg.cmul (matEntry fr y f g) (matEntry fr y g g)).val +
          (∑ h ∈ S, CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g)).val = _
      rw [hterm_fg, hval_sum, fr.transport_add, hprod_eq, htr_sum]
      congr 1
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      have hfh : f ≠ h := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hh)).symm
      have hgh : g ≠ h := (Finset.ne_of_mem_erase hh).symm
      have hhg : h ≠ g := hgh.symm
      have htr := CoordAlg.transport_two_mul hfh hhg hfg
        (offDiag_mem fr hfh y).1 (offDiag_mem fr hfh y).2
        (offDiag_mem fr hhg y).1 (offDiag_mem fr hhg y).2
      have hm1 : matEntry fr y f h =
          CoordAlg.ofTransport hfh (offDiag_mem fr hfh y).1 (offDiag_mem fr hfh y).2 := by
        simp [matEntry, hfh]
      have hm2 : matEntry fr y h g =
          CoordAlg.ofTransport hhg (offDiag_mem fr hhg y).1 (offDiag_mem fr hhg y).2 := by
        simp [matEntry, hhg]
      rw [hm1, hm2, offDiag_comm fr hgh, ← htr]
    -- Lift convergence from `M` back to `CoordAlg fr` (since `CoordAlg.val` is an isometry).
    change Filter.Tendsto (fun K : Finset ↥fr.F ↦
      ∑ h ∈ K, CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g))
      Filter.atTop (nhds (matEntry fr (y * y) f g))
    rw [Metric.tendsto_atTop]
    intro ε hε
    have htend_val : Filter.Tendsto (fun K : Finset ↥fr.F ↦
        (∑ h ∈ K, CoordAlg.cmul (matEntry fr y f h) (matEntry fr y h g)).val)
        Filter.atTop (nhds (matEntry fr (y * y) f g).val) := by
      rw [matEntry_offDiag fr (y * y) hfg]
      exact htend_tr.congr' (hev_val.mono fun _ h ↦ h.symm)
    obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp htend_val ε hε
    exact ⟨K₀, fun K hK ↦ by
      simpa [dist_eq_norm, CoordAlg.norm_def] using hK₀ K hK⟩


end MatrixEntries

end PaperLib.JBAlgebra.TypeIFactorCoordMatrix

end

end

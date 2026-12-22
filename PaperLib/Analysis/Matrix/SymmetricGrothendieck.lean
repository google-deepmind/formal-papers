module

public import PaperLib.Combinatorics.WeightedSpectrum.MatrixEnergy

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Distributions.Gaussian.Concentration
import TauCeti.Probability.Distributions.Gaussian.L2
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# Symmetric and Asymmetric Grothendieck Inequalities, Cut Surplus, and Energy Additivity

This module develops four connected matrix-analytic results over `ℝ`:

1. **Weyl energy subadditivity** (`Matrix.IsHermitian.energy_add_le`): for real Hermitian matrices
   `A, B : Matrix n n ℝ`, `(hA.add hB).energy ≤ 4 * (hA.energy + hB.energy)`, proved via Weyl's
   additive eigenvalue inequalities `Matrix.IsHermitian.eigenvalues₀_add_le` and
   `Matrix.IsHermitian.le_eigenvalues₀_add`.
2. **Cut surplus, quadratic cube/SDP extrema, and Gram equivalence**:
   - `Matrix.cutSurplus`, `Matrix.sdpSurplus`, `Matrix.symmQuadCubeSup`, and
     `Matrix.symmQuadSDPSup`, together with their `_def`, nonnegativity, `2 × 2` minor boundedness
     (`Matrix.PosSemidef.abs_apply_le_one`), `[-1, 1]^n` multilinear convexity extension on
     zero-diagonal matrices (`Matrix.cutSurplus_eq_sSup_Icc`), and Gram vector characterization
     (`Matrix.posSemidef_and_diag_le_one_iff_exists_gram`,
     `Matrix.symmQuadSDPSup_eq_sSup_inner`, `Matrix.sdpSurplus_eq_sSup_inner`).
3. **Symmetric Grothendieck inequality** (`Matrix.symmQuadSDPSup_le_mul_log`,
   `Matrix.exists_pos_symmQuadSDPSup_le`): for `2 ≤ Fintype.card n` and symmetric `M`,
   `M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n)`, proved by combining
   Hahn–Banach semidefinite duality
   (`Matrix.IsSymm.exists_nonneg_diag_sub_posSemidef_of_symmQuadSDPSup_lt`)
   with a global Gaussian cutoff on `stdGaussian (EuclideanSpace ℝ (Fin (Fintype.card n)))`, and
   verified sharp against `n = 1` (`Matrix.not_symmQuadSDPSup_le_mul_log_fin_one`).
4. **Asymmetric Grothendieck inequality and cut-surplus application**
   (`Matrix.symmQuadSDPSup_le_mul_log_of_asym`, `Matrix.sdpSurplus_le_mul_log`): symmetrization
   `(1 / 2 : ℝ) • (M + Mᵀ)` removes the symmetry hypothesis on `M`, yielding
   `A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log (Fintype.card n)` for arbitrary zero-diagonal
   matrices `A`, illustrated by `Fin 2` and strict-gap `Fin 3` witnesses.

## Main declarations

- `Matrix.IsHermitian.energy_add_le`
- `Matrix.cutSurplus`, `Matrix.cutSurplus_def`, `Matrix.cutSurplus_eq_sSup_Icc`,
  `Matrix.cutSurplus_nonneg`, `Matrix.cutSurplus_le_iff`, `Matrix.cutSurplus_zero`
- `Matrix.sdpSurplus`, `Matrix.sdpSurplus_def`, `Matrix.sdpSurplus_nonneg`,
  `Matrix.sdpSurplus_le_iff`, `Matrix.sdpSurplus_zero`, `Matrix.cutSurplus_le_sdpSurplus`
- `Matrix.symmQuadCubeSup`, `Matrix.symmQuadCubeSup_def`, `Matrix.symmQuadCubeSup_nonneg`,
  `Matrix.sum_sum_mul_mul_le_symmQuadCubeSup`, `Matrix.symmQuadCubeSup_le_iff`,
  `Matrix.symmQuadCubeSup_zero`
- `Matrix.symmQuadSDPSup`, `Matrix.symmQuadSDPSup_def`, `Matrix.symmQuadSDPSup_nonneg`,
  `Matrix.sum_sum_mul_le_symmQuadSDPSup`, `Matrix.symmQuadSDPSup_le_iff`,
  `Matrix.symmQuadSDPSup_zero`, `Matrix.symmQuadCubeSup_le_symmQuadSDPSup`
- `Matrix.cutSurplus_eq_symmQuadCubeSup`, `Matrix.sdpSurplus_eq_symmQuadSDPSup`
- `Matrix.PosSemidef.abs_apply_le_one`, `Matrix.posSemidef_and_diag_le_one_iff_exists_gram`,
  `Matrix.sum_sum_mul_inner_le_symmQuadSDPSup`, `Matrix.symmQuadSDPSup_eq_sSup_inner`,
  `Matrix.sdpSurplus_eq_sSup_inner`
- `Matrix.IsSymm.exists_nonneg_diag_sub_posSemidef_of_symmQuadSDPSup_lt`,
  `Matrix.symmQuadSDPSup_le_mul_log`, `Matrix.exists_pos_symmQuadSDPSup_le`,
  `Matrix.not_symmQuadSDPSup_le_mul_log_fin_one`
- `Matrix.symmQuadCubeSup_symmetrize`, `Matrix.symmQuadSDPSup_symmetrize`,
  `Matrix.symmQuadSDPSup_le_mul_log_of_asym`, `Matrix.sdpSurplus_le_mul_log`
- `Matrix.exists_cutSurplus_sdpSurplus_witness_fin_two`,
  `Matrix.exists_cutSurplus_lt_sdpSurplus_witness_fin_three`

## References

* Eero Räty, István Tomon, *Large cuts in hypergraphs via energy*, arXiv:2410.01682 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped InnerProductSpace MatrixOrder NNReal

namespace Matrix

noncomputable section

/-! ### 1. Weyl Energy Subadditivity -/

section EnergyAdditivity

private lemma sum_comp_pair_inj_le_two_mul {N : ℕ} (s : Finset (Fin N))
    (g : Fin N → Fin N) (h : Fin N → Fin 2)
    (hinj : Function.Injective (fun k ↦ (g k, h k)))
    (f : Fin N → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ k ∈ s, f (g k) ≤ 2 * ∑ m : Fin N, f m := by
  calc ∑ k ∈ s, f (g k)
      ≤ ∑ k : Fin N, f (g k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun k _ _ ↦ hf (g k))
    _ = ∑ p ∈ Finset.univ.image (fun k ↦ (g k, h k)), f p.1 := by
        rw [Finset.sum_image (fun k _ k' _ hk ↦ hinj hk)]
    _ ≤ ∑ p : Fin N × Fin 2, f p.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun p _ _ ↦ hf p.1)
    _ = 2 * ∑ m : Fin N, f m := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_ofNat, ← Finset.mul_sum]

/-- **Weyl energy subadditivity.** For real Hermitian matrices `A, B : Matrix n n ℝ`, the
eigenvalue energy of `A + B` satisfies `(hA.add hB).energy ≤ 4 * (hA.energy + hB.energy)`. -/
theorem IsHermitian.energy_add_le {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (hA.add hB).energy ≤ 4 * (hA.energy + hB.energy) := by
  let N := Fintype.card n
  rw [(hA.add hB).energy_eq_sum_eigenvalues₀, hA.energy_eq_sum_eigenvalues₀,
    hB.energy_eq_sum_eigenvalues₀]
  let spos : Finset (Fin N) := Finset.univ.filter fun k ↦ 0 ≤ (hA.add hB).eigenvalues₀ k
  let sneg : Finset (Fin N) := Finset.univ.filter fun k ↦ ¬ 0 ≤ (hA.add hB).eigenvalues₀ k
  have hsplit : ∑ k : Fin N, |(hA.add hB).eigenvalues₀ k| =
      (∑ k ∈ spos, |(hA.add hB).eigenvalues₀ k|) +
        (∑ k ∈ sneg, |(hA.add hB).eigenvalues₀ k|) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  let gApos : Fin N → Fin N := fun k ↦ ⟨k.val / 2, by omega⟩
  let gBpos : Fin N → Fin N := fun k ↦ ⟨k.val - k.val / 2, by omega⟩
  let hmod : Fin N → Fin 2 := fun k ↦ ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩
  have hinjApos : Function.Injective (fun k ↦ (gApos k, hmod k)) := by
    intro a b hab
    have h1 : a.val / 2 = b.val / 2 := congrArg (fun p ↦ p.1.val) hab
    have h2 : a.val % 2 = b.val % 2 := congrArg (fun p ↦ p.2.val) hab
    exact Fin.ext (by omega)
  have hinjBpos : Function.Injective (fun k ↦ (gBpos k, hmod k)) := by
    intro a b hab
    have h1 : a.val - a.val / 2 = b.val - b.val / 2 := congrArg (fun p ↦ p.1.val) hab
    have h2 : a.val % 2 = b.val % 2 := congrArg (fun p ↦ p.2.val) hab
    exact Fin.ext (by omega)
  have hpos_le : ∑ k ∈ spos, |(hA.add hB).eigenvalues₀ k| ≤
      2 * (∑ m : Fin N, |hA.eigenvalues₀ m| + ∑ m : Fin N, |hB.eigenvalues₀ m|) := by
    have hterm : ∑ k ∈ spos, |(hA.add hB).eigenvalues₀ k| ≤
        ∑ k ∈ spos, (|hA.eigenvalues₀ (gApos k)| + |hB.eigenvalues₀ (gBpos k)|) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk0 : 0 ≤ (hA.add hB).eigenvalues₀ k := (Finset.mem_filter.mp hk).2
      have hweyl := IsHermitian.eigenvalues₀_add_le hA hB (i := gApos k) (j := gBpos k) (k := k)
        (by simp only [gApos, gBpos]; omega)
      rw [abs_of_nonneg hk0]
      exact hweyl.trans (add_le_add (le_abs_self _) (le_abs_self _))
    rw [Finset.sum_add_distrib] at hterm
    have hA' := sum_comp_pair_inj_le_two_mul spos gApos hmod hinjApos
      (fun m ↦ |hA.eigenvalues₀ m|) (fun _ ↦ abs_nonneg _)
    have hB' := sum_comp_pair_inj_le_two_mul spos gBpos hmod hinjBpos
      (fun m ↦ |hB.eigenvalues₀ m|) (fun _ ↦ abs_nonneg _)
    linarith
  let gAneg : Fin N → Fin N := fun k ↦ Fin.rev ⟨(Fin.rev k).val / 2, by omega⟩
  let gBneg : Fin N → Fin N := fun k ↦ Fin.rev ⟨(Fin.rev k).val - (Fin.rev k).val / 2, by omega⟩
  let hmodNeg : Fin N → Fin 2 := fun k ↦ hmod (Fin.rev k)
  have hinjAneg : Function.Injective (fun k ↦ (gAneg k, hmodNeg k)) := by
    intro a b hab
    dsimp only [gAneg, hmodNeg, hmod] at hab
    have h1 : (Fin.rev a).val / 2 = (Fin.rev b).val / 2 :=
      congrArg Fin.val (Fin.rev_injective (congrArg Prod.fst hab))
    have h2 : (Fin.rev a).val % 2 = (Fin.rev b).val % 2 :=
      congrArg (fun p ↦ p.2.val) hab
    exact Fin.rev_injective (Fin.ext (by omega))
  have hinjBneg : Function.Injective (fun k ↦ (gBneg k, hmodNeg k)) := by
    intro a b hab
    dsimp only [gBneg, hmodNeg, hmod] at hab
    have h1 : (Fin.rev a).val - (Fin.rev a).val / 2 = (Fin.rev b).val - (Fin.rev b).val / 2 :=
      congrArg Fin.val (Fin.rev_injective (congrArg Prod.fst hab))
    have h2 : (Fin.rev a).val % 2 = (Fin.rev b).val % 2 :=
      congrArg (fun p ↦ p.2.val) hab
    exact Fin.rev_injective (Fin.ext (by omega))
  have hneg_le : ∑ k ∈ sneg, |(hA.add hB).eigenvalues₀ k| ≤
      2 * (∑ m : Fin N, |hA.eigenvalues₀ m| + ∑ m : Fin N, |hB.eigenvalues₀ m|) := by
    have hterm : ∑ k ∈ sneg, |(hA.add hB).eigenvalues₀ k| ≤
        ∑ k ∈ sneg, (|hA.eigenvalues₀ (gAneg k)| + |hB.eigenvalues₀ (gBneg k)|) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk0 : (hA.add hB).eigenvalues₀ k < 0 := lt_of_not_ge (Finset.mem_filter.mp hk).2
      have hweyl := IsHermitian.le_eigenvalues₀_add hA hB (i := gAneg k) (j := gBneg k) (k := k)
        (by
          simp only [gAneg, gBneg, Fin.val_rev]
          have hlt : (k : ℕ) < N := k.isLt
          omega)
      rw [abs_of_neg hk0]
      linarith [neg_le_abs (hA.eigenvalues₀ (gAneg k)), neg_le_abs (hB.eigenvalues₀ (gBneg k))]
    rw [Finset.sum_add_distrib] at hterm
    have hA' := sum_comp_pair_inj_le_two_mul sneg gAneg hmodNeg hinjAneg
      (fun m ↦ |hA.eigenvalues₀ m|) (fun _ ↦ abs_nonneg _)
    have hB' := sum_comp_pair_inj_le_two_mul sneg gBneg hmodNeg hinjBneg
      (fun m ↦ |hB.eigenvalues₀ m|) (fun _ ↦ abs_nonneg _)
    linarith
  linarith

end EnergyAdditivity

/-! ### 2. Cut Surplus, Quadratic Cube/SDP Extrema, and Gram Equivalence -/

section DefinitionsAndGram

variable {n : Type*} [Fintype n]

/-- The **cut surplus** of a real matrix `A : Matrix n n ℝ`, defined as the supremum of
`-(1 / 2) * ∑ i, ∑ j, A i j * x i * x j` over `±1`-valued vectors `x : n → ℝ`. -/
def cutSurplus (A : Matrix n n ℝ) : ℝ :=
  sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j |
    (x : n → ℝ) (_ : ∀ i, x i ∈ ({-1, 1} : Set ℝ)) }

/-- Definitional expansion of `Matrix.cutSurplus`. -/
theorem cutSurplus_def (A : Matrix n n ℝ) :
    A.cutSurplus = sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j |
      (x : n → ℝ) (_ : ∀ i, x i ∈ ({-1, 1} : Set ℝ)) } := rfl

/-- The **SDP surplus** of a real matrix `A : Matrix n n ℝ`, defined as the supremum of
`-(1 / 2) * ∑ i, ∑ j, A i j * X i j` over positive semidefinite matrices `X` with
diagonal entries at most `1`. -/
def sdpSurplus (A : Matrix n n ℝ) : ℝ :=
  sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j |
    (X : Matrix n n ℝ) (_ : X.PosSemidef ∧ ∀ i, X i i ≤ 1) }

/-- Definitional expansion of `Matrix.sdpSurplus`. -/
theorem sdpSurplus_def (A : Matrix n n ℝ) :
    A.sdpSurplus = sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j |
      (X : Matrix n n ℝ) (_ : X.PosSemidef ∧ ∀ i, X i i ≤ 1) } := rfl

/-- The **quadratic cube supremum** of a real matrix `M : Matrix n n ℝ`: the supremum of
`∑ i, ∑ j, M i j * x i * x j` over vectors `x : n → ℝ` in the unit cube `[-1, 1]^n`. -/
def symmQuadCubeSup (M : Matrix n n ℝ) : ℝ :=
  sSup { ∑ i, ∑ j, M i j * x i * x j | (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) }

/-- Definitional expansion of `Matrix.symmQuadCubeSup`. -/
theorem symmQuadCubeSup_def (M : Matrix n n ℝ) :
    M.symmQuadCubeSup =
      sSup { ∑ i, ∑ j, M i j * x i * x j | (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } := rfl

/-- The **quadratic SDP supremum** of a real matrix `M : Matrix n n ℝ`: the supremum of
`∑ i, ∑ j, M i j * X i j` over positive semidefinite matrices `X` with `X i i ≤ 1`. -/
def symmQuadSDPSup (M : Matrix n n ℝ) : ℝ :=
  sSup { ∑ i, ∑ j, M i j * X i j |
    (X : Matrix n n ℝ) (_ : X.PosSemidef ∧ ∀ i, X i i ≤ 1) }

/-- Definitional expansion of `Matrix.symmQuadSDPSup`. -/
theorem symmQuadSDPSup_def (M : Matrix n n ℝ) :
    M.symmQuadSDPSup = sSup { ∑ i, ∑ j, M i j * X i j |
      (X : Matrix n n ℝ) (_ : X.PosSemidef ∧ ∀ i, X i i ≤ 1) } := rfl

/-- Every entry of a real positive semidefinite matrix with diagonal entries at most `1` has
absolute value at most `1` (by the `2 × 2` principal minor Cauchy–Schwarz bound). -/
theorem PosSemidef.abs_apply_le_one {ι : Type*} {X : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hdiag : ∀ i, X i i ≤ 1) (i j : ι) : |X i j| ≤ 1 := by
  have hnorm : ∀ k, ‖X k k‖ ≤ (1 : ℝ) := fun k ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hX.diag_nonneg]
    exact hdiag k
  simpa only [Real.norm_eq_abs] using hX.norm_le_of_norm_apply_self_le hnorm i j

private lemma abs_sum_sum_mul_mul_le_sum_abs (M : Matrix n n ℝ) {x : n → ℝ}
    (hx : ∀ i, |x i| ≤ 1) :
    |∑ i, ∑ j, M i j * x i * x j| ≤ ∑ i, ∑ j, |M i j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul, abs_mul]
  calc |M i j| * |x i| * |x j| ≤ |M i j| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hx i) (abs_nonneg _))
          (hx j) (abs_nonneg _) (by positivity)
    _ = |M i j| := by ring

private lemma abs_sum_sum_mul_le_sum_abs (M : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hdiag : ∀ i, X i i ≤ 1) :
    |∑ i, ∑ j, M i j * X i j| ≤ ∑ i, ∑ j, |M i j| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hX.abs_apply_le_one hdiag i j)

private lemma bddAbove_symmQuadCubeSup (M : Matrix n n ℝ) :
    BddAbove { ∑ i, ∑ j, M i j * x i * x j |
      (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } := by
  refine ⟨∑ i, ∑ j, |M i j|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (le_abs_self _).trans
    (abs_sum_sum_mul_mul_le_sum_abs M fun i ↦ abs_le.mpr (hx i))

private lemma bddAbove_symmQuadSDPSup (M : Matrix n n ℝ) :
    BddAbove { ∑ i, ∑ j, M i j * X i j |
      (X : Matrix n n ℝ) (_ : X.PosSemidef ∧ ∀ i, X i i ≤ 1) } := by
  refine ⟨∑ i, ∑ j, |M i j|, ?_⟩
  rintro _ ⟨X, ⟨hX, hdiag⟩, rfl⟩
  exact (le_abs_self _).trans (abs_sum_sum_mul_le_sum_abs M hX hdiag)

private lemma bddAbove_cutSurplus (A : Matrix n n ℝ) :
    BddAbove { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j |
      (x : n → ℝ) (_ : ∀ i, x i ∈ ({-1, 1} : Set ℝ)) } := by
  refine ⟨(1 / 2 : ℝ) * ∑ i, ∑ j, |A i j|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have h1 : ∀ i, |x i| ≤ 1 := fun i ↦ by
    have hi := hx i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h <;> rw [h] <;> norm_num
  calc -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j
      ≤ |-(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j| := le_abs_self _
    _ = (1 / 2 : ℝ) * |∑ i, ∑ j, A i j * x i * x j| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, |A i j| :=
        mul_le_mul_of_nonneg_left (abs_sum_sum_mul_mul_le_sum_abs A h1) (by norm_num)

private lemma bddAbove_sdpSurplus (A : Matrix n n ℝ) :
    BddAbove { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j |
      (X : Matrix n n ℝ) (_ : X.PosSemidef ∧ ∀ i, X i i ≤ 1) } := by
  refine ⟨(1 / 2 : ℝ) * ∑ i, ∑ j, |A i j|, ?_⟩
  rintro _ ⟨X, ⟨hX, hdiag⟩, rfl⟩
  calc -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j
      ≤ |-(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j| := le_abs_self _
    _ = (1 / 2 : ℝ) * |∑ i, ∑ j, A i j * X i j| := by
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num)]
    _ ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, |A i j| :=
        mul_le_mul_of_nonneg_left (abs_sum_sum_mul_le_sum_abs A hX hdiag) (by norm_num)

/-- Every quadratic form on the unit cube `[-1, 1]^n` is bounded by `M.symmQuadCubeSup`. -/
theorem sum_sum_mul_mul_le_symmQuadCubeSup (M : Matrix n n ℝ) {x : n → ℝ}
    (hx : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) :
    ∑ i, ∑ j, M i j * x i * x j ≤ M.symmQuadCubeSup :=
  le_csSup (bddAbove_symmQuadCubeSup M) ⟨x, hx, rfl⟩

/-- `M.symmQuadCubeSup` is nonnegative (tested at `x = 0`). -/
theorem symmQuadCubeSup_nonneg (M : Matrix n n ℝ) : 0 ≤ M.symmQuadCubeSup := by
  have h0 : ∑ i, ∑ j, M i j * (0 : n → ℝ) i * (0 : n → ℝ) j = 0 := by simp
  exact h0 ▸ sum_sum_mul_mul_le_symmQuadCubeSup M (fun _ ↦ ⟨by norm_num, by norm_num⟩)

/-- Characterization of upper bounds on `M.symmQuadCubeSup`. -/
theorem symmQuadCubeSup_le_iff (M : Matrix n n ℝ) {c : ℝ} :
    M.symmQuadCubeSup ≤ c ↔
      ∀ x : n → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) → ∑ i, ∑ j, M i j * x i * x j ≤ c := by
  refine ⟨fun h x hx ↦ (sum_sum_mul_mul_le_symmQuadCubeSup M hx).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

@[simp]
theorem symmQuadCubeSup_zero : (0 : Matrix n n ℝ).symmQuadCubeSup = 0 :=
  le_antisymm ((symmQuadCubeSup_le_iff _).mpr fun _ _ ↦ by simp) (symmQuadCubeSup_nonneg _)

/-- Every positive semidefinite test matrix with `X i i ≤ 1` evaluates to at most
`M.symmQuadSDPSup`. -/
theorem sum_sum_mul_le_symmQuadSDPSup (M : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hdiag : ∀ i, X i i ≤ 1) :
    ∑ i, ∑ j, M i j * X i j ≤ M.symmQuadSDPSup :=
  le_csSup (bddAbove_symmQuadSDPSup M) ⟨X, ⟨hX, hdiag⟩, rfl⟩

/-- `M.symmQuadSDPSup` is nonnegative (tested at `X = 0`). -/
theorem symmQuadSDPSup_nonneg (M : Matrix n n ℝ) : 0 ≤ M.symmQuadSDPSup := by
  have h0 : ∑ i, ∑ j, M i j * (0 : Matrix n n ℝ) i j = 0 := by simp
  exact h0 ▸ sum_sum_mul_le_symmQuadSDPSup M PosSemidef.zero (fun _ ↦ zero_le_one)

/-- Characterization of upper bounds on `M.symmQuadSDPSup`. -/
theorem symmQuadSDPSup_le_iff (M : Matrix n n ℝ) {c : ℝ} :
    M.symmQuadSDPSup ≤ c ↔
      ∀ X : Matrix n n ℝ, X.PosSemidef → (∀ i, X i i ≤ 1) → ∑ i, ∑ j, M i j * X i j ≤ c := by
  refine ⟨fun h X hX hdiag ↦ (sum_sum_mul_le_symmQuadSDPSup M hX hdiag).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, 0, ⟨PosSemidef.zero, fun _ ↦ zero_le_one⟩, by simp⟩ ?_
  rintro _ ⟨X, ⟨hX, hdiag⟩, rfl⟩
  exact h X hX hdiag

@[simp]
theorem symmQuadSDPSup_zero : (0 : Matrix n n ℝ).symmQuadSDPSup = 0 :=
  le_antisymm ((symmQuadSDPSup_le_iff _).mpr fun _ _ _ ↦ by simp) (symmQuadSDPSup_nonneg _)

/-- The quadratic cube supremum is always at most the quadratic SDP supremum. -/
theorem symmQuadCubeSup_le_symmQuadSDPSup (M : Matrix n n ℝ) :
    M.symmQuadCubeSup ≤ M.symmQuadSDPSup := by
  rw [symmQuadCubeSup_le_iff]
  intro x hx
  let X : Matrix n n ℝ := Matrix.vecMulVec x x
  have hX : X.PosSemidef := by
    simpa only [X, star_trivial] using posSemidef_vecMulVec_self_star x
  have hdiag : ∀ i, X i i ≤ 1 := fun i ↦ by
    have hsq : |x i| ≤ 1 := abs_le.mpr (hx i)
    have hle : x i * x i ≤ 1 := by
      have := mul_self_le_mul_self (abs_nonneg _) hsq
      simpa only [abs_mul_abs_self, mul_one] using this
    simpa only [X, vecMulVec_apply] using hle
  calc ∑ i, ∑ j, M i j * x i * x j
      = ∑ i, ∑ j, M i j * X i j := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [X, vecMulVec_apply, mul_assoc]
    _ ≤ M.symmQuadSDPSup := sum_sum_mul_le_symmQuadSDPSup M hX hdiag

/-- Coordinatewise multilinear convexity: for any zero-diagonal matrix `A`, `A.cutSurplus` equals
the supremum of `-(1 / 2) * ∑ i, ∑ j, A i j * x i * x j` over the full cube `[-1, 1]^n`. -/
theorem cutSurplus_eq_sSup_Icc (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0) :
    A.cutSurplus =
      sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j |
        (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } := by
  classical
  let F : (n → ℝ) → ℝ := fun x ↦ -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j
  have hsub : { F x | (x : n → ℝ) (_ : ∀ i, x i ∈ ({-1, 1} : Set ℝ)) } ⊆
      { F x | (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x, fun i ↦ ?_, rfl⟩
    have hi := hx i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h <;> rw [h] <;> norm_num
  have hle : A.cutSurplus ≤ sSup { F x | (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } := by
    refine csSup_le ⟨_, fun _ ↦ (1 : ℝ), fun _ ↦ Or.inr rfl, rfl⟩ ?_
    rintro r hr
    refine le_csSup ?_ (hsub hr)
    refine ⟨(1 / 2 : ℝ) * ∑ i, ∑ j, |A i j|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc F x ≤ |F x| := le_abs_self _
      _ = (1 / 2 : ℝ) * |∑ i, ∑ j, A i j * x i * x j| := by
          simp only [F, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * ∑ i, ∑ j, |A i j| :=
          mul_le_mul_of_nonneg_left
            (abs_sum_sum_mul_mul_le_sum_abs A fun i ↦ abs_le.mpr (hx i)) (by norm_num)
  have hge : sSup { F x | (x : n → ℝ) (_ : ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) } ≤ A.cutSurplus := by
    refine csSup_le ⟨0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [F]⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hind : ∀ s : Finset n, ∀ x : n → ℝ, (∀ i, x i ∈ Set.Icc (-1 : ℝ) 1) →
        ∃ y : n → ℝ, (∀ i, y i ∈ Set.Icc (-1 : ℝ) 1) ∧
          (∀ i ∈ s, y i ∈ ({-1, 1} : Set ℝ)) ∧ F x ≤ F y := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
          intro x hx
          exact ⟨x, hx, fun _ h ↦ absurd h (Finset.notMem_empty _), le_rfl⟩
      | insert a s ha ih =>
          intro x hx
          obtain ⟨y, hy, hys, hxy⟩ := ih x hx
          let c : ℝ := -(1 / 2 : ℝ) *
            ((∑ j, (if j = a then 0 else A a j * y j)) +
              (∑ i, (if i = a then 0 else A i a * y i)))
          let F₀ : ℝ := -(1 / 2 : ℝ) *
            ∑ i, ∑ j, if i = a ∨ j = a then 0 else A i j * y i * y j
          have haffine : ∀ t : ℝ, F (Function.update y a t) = F₀ + c * t := by
            intro t
            simp only [F, F₀, c]
            have hsum : ∑ i, ∑ j, A i j * Function.update y a t i * Function.update y a t j =
                (∑ i, ∑ j, if i = a ∨ j = a then 0 else A i j * y i * y j) +
                  ((∑ j, (if j = a then 0 else A a j * y j)) +
                    (∑ i, (if i = a then 0 else A i a * y i))) * t := by
              have hterm : ∀ i j : n,
                  A i j * Function.update y a t i * Function.update y a t j =
                    (if i = a ∨ j = a then 0 else A i j * y i * y j) +
                      (if i = a then (if j = a then 0 else A a j * y j) * t else 0) +
                      (if j = a then (if i = a then 0 else A i a * y i) * t else 0) := by
                intro i j
                by_cases hi : i = a <;> by_cases hj : j = a
                · subst hi hj; simp [hdiag]
                · subst hi; simp [hj, mul_assoc, mul_comm t]
                · subst hj; simp [hi, mul_assoc]
                · simp [hi, hj]
              simp_rw [hterm, Finset.sum_add_distrib]
              have h1 : (∑ i : n, ∑ j : n,
                  if i = a then (if j = a then 0 else A a j * y j) * t else 0) =
                  (∑ j, if j = a then 0 else A a j * y j) * t := by
                rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi])
                  (fun h ↦ absurd (Finset.mem_univ a) h)]
                simp only [↓reduceIte, ← Finset.sum_mul]
              have h2 : (∑ i : n, ∑ j : n,
                  if j = a then (if i = a then 0 else A i a * y i) * t else 0) =
                  (∑ i, if i = a then 0 else A i a * y i) * t := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.sum_eq_single a (fun j _ hj ↦ by simp [hj])
                  (fun h ↦ absurd (Finset.mem_univ a) h)]
                simp only [↓reduceIte]
              rw [h1, h2]
              ring
            rw [hsum]
            ring
          have hya : y a ∈ Set.Icc (-1 : ℝ) 1 := hy a
          have hFy : F y = F₀ + c * y a := by
            conv_lhs => rw [← Function.update_eq_self a y]
            exact haffine (y a)
          have hchoose : ∃ t ∈ ({-1, 1} : Set ℝ), F y ≤ F (Function.update y a t) := by
            by_cases hc : 0 ≤ c
            · refine ⟨1, Or.inr rfl, ?_⟩
              rw [hFy, haffine 1]
              nlinarith [hya.2]
            · refine ⟨-1, Or.inl rfl, ?_⟩
              rw [hFy, haffine (-1)]
              nlinarith [hya.1]
          obtain ⟨t, ht, hyt⟩ := hchoose
          refine ⟨Function.update y a t, fun i ↦ ?_, fun i hi ↦ ?_, hxy.trans hyt⟩
          · by_cases hi : i = a
            · subst hi; simp only [Function.update_self]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
              rcases ht with rfl | rfl <;> norm_num
            · simp only [Function.update_of_ne hi]; exact hy i
          · rcases Finset.mem_insert.mp hi with rfl | his
            · simpa only [Function.update_self] using ht
            · have hia : i ≠ a := fun h ↦ ha (h ▸ his)
              simpa only [Function.update_of_ne hia] using hys i his
    obtain ⟨y, _, hy, hxy⟩ := hind Finset.univ x hx
    exact hxy.trans (le_csSup (bddAbove_cutSurplus A) ⟨y, fun i ↦ hy i (Finset.mem_univ i), rfl⟩)
  exact le_antisymm hle hge

/-- For any zero-diagonal matrix `A`, `A.cutSurplus = ((-1 / 2 : ℝ) • A).symmQuadCubeSup`. -/
theorem cutSurplus_eq_symmQuadCubeSup (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0) :
    A.cutSurplus = ((-1 / 2 : ℝ) • A).symmQuadCubeSup := by
  rw [cutSurplus_eq_sSup_Icc A hdiag, symmQuadCubeSup_def]
  congr 1
  ext r
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
  · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `A.cutSurplus` is nonnegative whenever `A` has zero diagonal. -/
theorem cutSurplus_nonneg (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0) : 0 ≤ A.cutSurplus := by
  rw [cutSurplus_eq_symmQuadCubeSup A hdiag]
  exact symmQuadCubeSup_nonneg _

/-- Characterization of upper bounds on `A.cutSurplus`. -/
theorem cutSurplus_le_iff (A : Matrix n n ℝ) {c : ℝ} :
    A.cutSurplus ≤ c ↔
      ∀ x : n → ℝ, (∀ i, x i ∈ ({-1, 1} : Set ℝ)) →
        -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j ≤ c := by
  refine ⟨fun h x hx ↦ (le_csSup (bddAbove_cutSurplus A) ⟨x, hx, rfl⟩).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨_, fun _ ↦ (1 : ℝ), fun _ ↦ Or.inr rfl, rfl⟩ ?_
  rintro _ ⟨x, hx, rfl⟩
  exact h x hx

@[simp]
theorem cutSurplus_zero : (0 : Matrix n n ℝ).cutSurplus = 0 :=
  le_antisymm ((cutSurplus_le_iff _).mpr fun _ _ ↦ by simp)
    (cutSurplus_nonneg _ fun _ ↦ rfl)

/-- For any real matrix `A`, `A.sdpSurplus = ((-1 / 2 : ℝ) • A).symmQuadSDPSup`. -/
theorem sdpSurplus_eq_symmQuadSDPSup (A : Matrix n n ℝ) :
    A.sdpSurplus = ((-1 / 2 : ℝ) • A).symmQuadSDPSup := by
  rw [sdpSurplus_def, symmQuadSDPSup_def]
  congr 1
  ext r
  constructor <;> rintro ⟨X, hX, rfl⟩ <;> refine ⟨X, hX, ?_⟩ <;>
  · simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `A.sdpSurplus` is nonnegative. -/
theorem sdpSurplus_nonneg (A : Matrix n n ℝ) : 0 ≤ A.sdpSurplus := by
  rw [sdpSurplus_eq_symmQuadSDPSup]
  exact symmQuadSDPSup_nonneg _

/-- Characterization of upper bounds on `A.sdpSurplus`. -/
theorem sdpSurplus_le_iff (A : Matrix n n ℝ) {c : ℝ} :
    A.sdpSurplus ≤ c ↔
      ∀ X : Matrix n n ℝ, X.PosSemidef → (∀ i, X i i ≤ 1) →
        -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j ≤ c := by
  refine ⟨fun h X hX hdiag ↦
    (le_csSup (bddAbove_sdpSurplus A) ⟨X, ⟨hX, hdiag⟩, rfl⟩).trans h, fun h ↦ ?_⟩
  refine csSup_le ⟨0, 0, ⟨PosSemidef.zero, fun _ ↦ zero_le_one⟩, by simp⟩ ?_
  rintro _ ⟨X, ⟨hX, hdiag⟩, rfl⟩
  exact h X hX hdiag

@[simp]
theorem sdpSurplus_zero : (0 : Matrix n n ℝ).sdpSurplus = 0 :=
  le_antisymm ((sdpSurplus_le_iff _).mpr fun _ _ _ ↦ by simp) (sdpSurplus_nonneg _)

/-- The cut surplus is always bounded above by the SDP surplus. -/
theorem cutSurplus_le_sdpSurplus (A : Matrix n n ℝ) : A.cutSurplus ≤ A.sdpSurplus := by
  rw [cutSurplus_le_iff]
  intro x hx
  let X : Matrix n n ℝ := Matrix.vecMulVec x x
  have hX : X.PosSemidef := by
    simpa only [X, star_trivial] using posSemidef_vecMulVec_self_star x
  have hdiag : ∀ i, X i i ≤ 1 := fun i ↦ by
    have hi := hx i
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with h | h <;> simp [X, vecMulVec_apply, h]
  calc -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j
      = -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp [X, vecMulVec_apply, mul_assoc]
    _ ≤ A.sdpSurplus := le_csSup (bddAbove_sdpSurplus A) ⟨X, ⟨hX, hdiag⟩, rfl⟩

/-- **Gram vector equivalence**: a real matrix `X : Matrix n n ℝ` is positive semidefinite with
diagonal entries at most `1` if and only if it is the Gram matrix `X i j = ⟪z i, z j⟫_ℝ` of a
family of vectors `z : n → EuclideanSpace ℝ (Fin (Fintype.card n))` of norm at most `1`. -/
theorem posSemidef_and_diag_le_one_iff_exists_gram (X : Matrix n n ℝ) :
    (X.PosSemidef ∧ ∀ i, X i i ≤ 1) ↔
      ∃ z : n → EuclideanSpace ℝ (Fin (Fintype.card n)),
        (∀ i, ‖z i‖ ≤ 1) ∧ ∀ i j, X i j = ⟪z i, z j⟫_ℝ := by
  constructor
  · rintro ⟨hX, hdiag⟩
    classical
    let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
    let U : Matrix n n ℝ := hX.isHermitian.eigenvectorUnitary
    let s : n → ℝ := fun k ↦ Real.sqrt (hX.isHermitian.eigenvalues k)
    let z : n → EuclideanSpace ℝ (Fin (Fintype.card n)) :=
      fun i ↦ WithLp.toLp 2 fun r ↦ U i (e.symm r) * s (e.symm r)
    have hgram : ∀ i j, X i j = ⟪z i, z j⟫_ℝ := by
      intro i j
      have hspec : X = U * diagonal hX.isHermitian.eigenvalues * Uᴴ := by
        simpa only [U, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp,
          Matrix.star_eq_conjTranspose] using hX.isHermitian.spectral_theorem
      have hXij : X i j = ∑ k : n, U i k * hX.isHermitian.eigenvalues k * U j k := by
        conv_lhs => rw [hspec]
        rw [Matrix.mul_apply]
        simp only [Matrix.mul_diagonal, conjTranspose_apply, star_trivial, mul_assoc]
      rw [hXij, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, z]
      refine (Fintype.sum_equiv e.symm _ _ fun r ↦ ?_).symm
      have hsq : s (e.symm r) * s (e.symm r) = hX.isHermitian.eigenvalues (e.symm r) :=
        Real.mul_self_sqrt (hX.eigenvalues_nonneg _)
      calc (U j (e.symm r) * s (e.symm r)) * (U i (e.symm r) * s (e.symm r))
          = U i (e.symm r) * (s (e.symm r) * s (e.symm r)) * U j (e.symm r) := by ring
        _ = U i (e.symm r) * hX.isHermitian.eigenvalues (e.symm r) * U j (e.symm r) := by
          rw [hsq]
    refine ⟨z, fun i ↦ ?_, hgram⟩
    have hsq : ‖z i‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hgram i i, one_pow]
      exact hdiag i
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · rintro ⟨z, hz, hgram⟩
    refine ⟨?_, fun i ↦ ?_⟩
    · let B : Matrix (Fin (Fintype.card n)) n ℝ := Matrix.of fun r i ↦ (z i).ofLp r
      have hX : X = Bᴴ * B := by
        ext i j
        rw [hgram i j, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mul_apply]
        simp only [dotProduct, star_trivial, conjTranspose_apply, B, Matrix.of_apply]
        exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      rw [hX]
      exact posSemidef_conjTranspose_mul_self B
    · rw [hgram i i, real_inner_self_eq_norm_sq]
      exact (pow_le_one₀ (norm_nonneg _) (hz i))

/-- In any real inner product space `E`, `∑ i, ∑ j, M i j * ⟪z i, z j⟫_ℝ ≤ M.symmQuadSDPSup`
for vectors of norm at most `1`. -/
theorem sum_sum_mul_inner_le_symmQuadSDPSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (M : Matrix n n ℝ) {z : n → E} (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∑ i, ∑ j, M i j * ⟪z i, z j⟫_ℝ ≤ M.symmQuadSDPSup := by
  let X : Matrix n n ℝ := Matrix.of fun i j ↦ ⟪z i, z j⟫_ℝ
  have hX : X.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · ext i j
      simp [X, real_inner_comm]
    · have hsum : star v ⬝ᵥ (X *ᵥ v) = ‖∑ i, v i • z i‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, dotProduct, mulVec,
          star_trivial, Finset.mul_sum, X, Matrix.of_apply]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      exact sq_nonneg _
  have hdiag : ∀ i, X i i ≤ 1 := fun i ↦ by
    simp only [X, Matrix.of_apply, real_inner_self_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) (hz i)
  simpa only [X, Matrix.of_apply] using sum_sum_mul_le_symmQuadSDPSup M hX hdiag

/-- Gram-vector characterization of `Matrix.symmQuadSDPSup`. -/
theorem symmQuadSDPSup_eq_sSup_inner (M : Matrix n n ℝ) :
    M.symmQuadSDPSup =
      sSup { ∑ i, ∑ j, M i j * ⟪z i, z j⟫_ℝ |
        (z : n → EuclideanSpace ℝ (Fin (Fintype.card n))) (_ : ∀ i, ‖z i‖ ≤ 1) } := by
  rw [symmQuadSDPSup_def]
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨z, hz, hgram⟩ := (posSemidef_and_diag_le_one_iff_exists_gram X).mp hX
    refine ⟨z, hz, ?_⟩
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hgram i j]
  · rintro ⟨z, hz, rfl⟩
    let X : Matrix n n ℝ := Matrix.of fun i j ↦ ⟪z i, z j⟫_ℝ
    have hX : X.PosSemidef ∧ ∀ i, X i i ≤ 1 :=
      (posSemidef_and_diag_le_one_iff_exists_gram X).mpr ⟨z, hz, fun _ _ ↦ rfl⟩
    exact ⟨X, hX, rfl⟩

/-- Gram-vector characterization of `Matrix.sdpSurplus`. -/
theorem sdpSurplus_eq_sSup_inner (A : Matrix n n ℝ) :
    A.sdpSurplus =
      sSup { -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * ⟪z i, z j⟫_ℝ |
        (z : n → EuclideanSpace ℝ (Fin (Fintype.card n))) (_ : ∀ i, ‖z i‖ ≤ 1) } := by
  rw [sdpSurplus_def]
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨z, hz, hgram⟩ := (posSemidef_and_diag_le_one_iff_exists_gram X).mp hX
    refine ⟨z, hz, ?_⟩
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hgram i j]
  · rintro ⟨z, hz, rfl⟩
    let X : Matrix n n ℝ := Matrix.of fun i j ↦ ⟪z i, z j⟫_ℝ
    have hX : X.PosSemidef ∧ ∀ i, X i i ≤ 1 :=
      (posSemidef_and_diag_le_one_iff_exists_gram X).mpr ⟨z, hz, fun _ _ ↦ rfl⟩
    exact ⟨X, hX, rfl⟩

end DefinitionsAndGram

/-! ### 3. Symmetric Grothendieck Inequality -/

section SymmetricGrothendieck

private lemma diagonal_smul_single {n : Type*} [DecidableEq n] (t : ℝ) (k₀ : n) :
    Matrix.diagonal (t • Pi.single k₀ (1 : ℝ)) = t • Matrix.single k₀ k₀ (1 : ℝ) := by
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.single_apply, Pi.smul_apply,
    smul_eq_mul, Pi.single_apply]
  rcases eq_or_ne i j with rfl | hij
  · rcases eq_or_ne i k₀ with rfl | hik
    · simp
    · simp [hik, hik.symm]
  · rcases eq_or_ne i k₀ with rfl | hik
    · simp [hij]
    · simp [hij, hik.symm]

variable {n : Type*} [Fintype n]

private lemma eq_sum_smul_single [DecidableEq n] (B : Matrix n n ℝ) :
    B = ∑ i : n, ∑ j : n, B i j • Matrix.single i j (1 : ℝ) := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a _ (fun ha ↦ absurd (Finset.mem_univ a) ha)]
  · rw [Finset.sum_eq_single b _ (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    · simp
    · intro j _ hj; simp [hj]
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]

private lemma linearMap_apply_matrix [DecidableEq n] (f : Matrix n n ℝ →ₗ[ℝ] ℝ)
    (B : Matrix n n ℝ) : f B = ∑ i : n, ∑ j : n, B i j * f (Matrix.single i j (1 : ℝ)) := by
  conv_lhs => rw [eq_sum_smul_single B]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- **Hahn–Banach semidefinite duality.** For a symmetric matrix `M : Matrix n n ℝ` and any
strict upper bound `t > M.symmQuadSDPSup`, there exists a nonnegative vector `y : n → ℝ` with
`∑ i, y i ≤ t` and `Matrix.diagonal y - M` positive semidefinite. -/
theorem IsSymm.exists_nonneg_diag_sub_posSemidef_of_symmQuadSDPSup_lt [DecidableEq n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) {t : ℝ} (ht : M.symmQuadSDPSup < t) :
    ∃ y : n → ℝ, (∀ i, 0 ≤ y i) ∧ (∑ i, y i ≤ t) ∧ (Matrix.diagonal y - M).PosSemidef := by
  rcases isEmpty_or_nonempty n with hn | hn
  · refine ⟨0, fun i ↦ (hn.false i).elim, ?_, ?_⟩
    · simp only [Pi.zero_apply, Finset.sum_const_zero]
      exact M.symmQuadSDPSup_nonneg.trans ht.le
    · refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun _ ↦ by simp)
      ext i; exact (hn.false i).elim
  have ht_pos : 0 < t := M.symmQuadSDPSup_nonneg.trans_lt ht
  by_contra hno
  push Not at hno
  let K : Set (n → ℝ) := { y : n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ t }
  let E := EuclideanSpace ℝ (n × n)
  let toE : Matrix n n ℝ →ₗ[ℝ] E :=
    { toFun := fun Z ↦ WithLp.toLp 2 (fun p : n × n ↦ Z p.1 p.2)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let ofE : E →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun v i j ↦ v.ofLp (i, j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have htoE_cont : Continuous toE :=
    (PiLp.continuous_toLp 2 (fun _ : n × n ↦ ℝ)).comp (continuous_pi fun p ↦
      (continuous_apply p.2).comp (continuous_apply p.1))
  have hofE_cont : Continuous ofE :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (i, j)).comp (PiLp.continuous_ofLp 2 (fun _ : n × n ↦ ℝ))
  let A_mat : Set (Matrix n n ℝ) := (fun y : n → ℝ ↦ Matrix.diagonal y - M) '' K
  let A_comp : Set E := toE '' A_mat
  let P_cone : Set E := ofE ⁻¹' { Z : Matrix n n ℝ | Z.PosSemidef }
  have hK_closed : IsClosed K := by
    have h1 : IsClosed { y : n → ℝ | ∀ i, 0 ≤ y i } := by
      simpa only [Set.ofPred_forall] using
        isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { y : n → ℝ | ∑ i, y i ≤ t } :=
      isClosed_le (by fun_prop) continuous_const
    exact h1.inter h2
  have hK_compact : IsCompact K := by
    have hbox : IsCompact (Set.pi Set.univ fun _ : n ↦ Set.Icc (0 : ℝ) t) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    refine hbox.of_isClosed_subset hK_closed fun y hy i _ ↦ ⟨hy.1 i, ?_⟩
    exact (Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)).trans hy.2
  have hA_mat_compact : IsCompact A_mat :=
    hK_compact.image (continuous_id.matrix_diagonal.sub continuous_const)
  have hA_compact : IsCompact A_comp := hA_mat_compact.image htoE_cont
  have hA_mat_convex : Convex ℝ A_mat := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, ⟨fun i ↦ add_nonneg (mul_nonneg ha (hy₁.1 i))
      (mul_nonneg hb (hy₂.1 i)), ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      nlinarith [hy₁.2, hy₂.2]
    · ext i j
      have hMij : a * M i j + b * M i j = M i j := by rw [← add_mul, hab, one_mul]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
          ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply,
          hij, ↓reduceIte, smul_eq_mul, zero_sub]
        linarith
  have hA_convex : Convex ℝ A_comp := hA_mat_convex.linear_image toE
  have hP_closed : IsClosed P_cone := isClosed_setOfPred_posSemidef.preimage hofE_cont
  have hP_convex : Convex ℝ P_cone := fun _ hZ₁ _ hZ₂ a b ha hb _ ↦ by
    change ((ofE _)).PosSemidef
    rw [map_add, map_smul, map_smul]
    exact (hZ₁.smul ha).add (hZ₂.smul hb)
  have hdisj : Disjoint A_comp P_cone := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ hZ
    exact hno y hy.1 hy.2 hZ
  obtain ⟨fE, u, v, hA_ltE, huv, hP_gtE⟩ :=
    geometric_hahn_banach_compact_closed hA_convex hA_compact hP_convex hP_closed hdisj
  let f : Matrix n n ℝ →ₗ[ℝ] ℝ := fE.toLinearMap.comp toE
  have hA_lt : ∀ Z ∈ A_mat, f Z < u := fun Z hZ ↦ hA_ltE (toE Z) ⟨Z, hZ, rfl⟩
  have hP_gt : ∀ Z : Matrix n n ℝ, Z.PosSemidef → v < f Z :=
    fun Z hZ ↦ hP_gtE (toE Z) hZ
  have hv_neg : v < 0 := by simpa only [map_zero] using hP_gt 0 PosSemidef.zero
  have hu_neg : u < 0 := huv.trans hv_neg
  have hf_nonneg : ∀ Z : Matrix n n ℝ, Z.PosSemidef → 0 ≤ f Z := by
    intro Z hZ
    by_contra hneg
    push Not at hneg
    let c : ℝ := (v - 1) / f Z
    have hc : 0 ≤ c := div_nonneg_of_nonpos (by linarith) hneg.le
    have hfc : f (c • Z) = v - 1 := by
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hneg.ne]
    have hlt := hP_gt (c • Z) (hZ.smul hc)
    linarith
  let W : Matrix n n ℝ := Matrix.of fun i j ↦ f (Matrix.single i j (1 : ℝ))
  have hf_eq : ∀ B : Matrix n n ℝ, f B = ∑ i, ∑ j, B i j * W i j :=
    fun B ↦ linearMap_apply_matrix f B
  let X₀ : Matrix n n ℝ := (1 / 2 : ℝ) • (W + Wᵀ)
  have hX₀_psd : X₀.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, X₀, Matrix.smul_apply,
        Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
      ring
    · have hdot : star w ⬝ᵥ (X₀ *ᵥ w) = f (Matrix.vecMulVec w w) := by
        rw [hf_eq]
        simp only [dotProduct, mulVec, star_trivial, X₀, Matrix.smul_apply, Matrix.add_apply,
          transpose_apply, smul_eq_mul, Finset.mul_sum, vecMulVec_apply]
        have hswap : ∑ i, ∑ j, w i * ((1 / 2 : ℝ) * W j i * w j) =
            (1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * W i j := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hmain : ∑ i, ∑ j, w i * ((1 / 2 : ℝ) * W i j * w j) =
            (1 / 2 : ℝ) * ∑ i, ∑ j, w i * w j * W i j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hsplit : ∑ i, ∑ j, w i * ((1 / 2 : ℝ) * (W i j + W j i) * w j) =
            (∑ i, ∑ j, w i * ((1 / 2 : ℝ) * W i j * w j)) +
              (∑ i, ∑ j, w i * ((1 / 2 : ℝ) * W j i * w j)) := by
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsplit, hmain, hswap]
        ring
      rw [hdot]
      exact hf_nonneg _ (by simpa only [star_trivial] using posSemidef_vecMulVec_self_star w)
  have hfM_eq : ∑ i, ∑ j, M i j * X₀ i j = f M := by
    rw [hf_eq M]
    simp only [X₀, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
    have hsplit : ∑ i, ∑ j, M i j * ((1 / 2 : ℝ) * (W i j + W j i)) =
        (1 / 2 : ℝ) * (∑ i, ∑ j, M i j * W i j) + (1 / 2 : ℝ) * (∑ i, ∑ j, M i j * W j i) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hswap : ∑ i, ∑ j, M i j * W j i = ∑ i, ∑ j, M i j * W i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM.apply i j]
    rw [hsplit, hswap]
    ring
  have hfM_pos : 0 < f M := by
    have h0mem : -M ∈ A_mat := ⟨0, ⟨fun _ ↦ le_rfl, by simpa using ht_pos.le⟩, by simp⟩
    have h0 := hA_lt (-M) h0mem
    rw [map_neg] at h0
    linarith
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ X₀ i i
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun i ↦ X₀ i i
  have hm_pos : 0 < m := by
    by_contra hm0
    have hmle : m ≤ 0 := le_of_not_gt hm0
    have hdiag0 : ∀ i, X₀ i i = 0 := fun i ↦
      le_antisymm ((Finset.le_sup' (fun i ↦ X₀ i i) (Finset.mem_univ i)).trans hmle)
        hX₀_psd.diag_nonneg
    have hX₀0 : X₀ = 0 := by
      ext i j
      exact hX₀_psd.eq_zero_of_apply_self_eq_zero_left (hdiag0 i)
    rw [hX₀0] at hfM_eq
    simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero] at hfM_eq
    linarith
  have htest : Matrix.diagonal (t • Pi.single k₀ (1 : ℝ)) - M ∈ A_mat := by
    refine ⟨t • Pi.single k₀ 1, ⟨fun i ↦ ?_, ?_⟩, rfl⟩
    · by_cases hi : i = k₀
      · subst hi; simp [ht_pos.le]
      · simp [hi]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, le_refl]
  have hf_test := hA_lt _ htest
  have hdiag_eval : f (Matrix.diagonal (t • Pi.single k₀ (1 : ℝ))) = t * m := by
    rw [diagonal_smul_single t k₀, map_smul, smul_eq_mul]
    have hXk : X₀ k₀ k₀ = W k₀ k₀ := by
      simp only [X₀, Matrix.smul_apply, Matrix.add_apply, transpose_apply, smul_eq_mul]
      ring
    change t * W k₀ k₀ = t * m
    rw [← hXk]
    exact congrArg (t * ·) hk₀.symm
  have htm_lt : t * m < f M := by
    rw [map_sub, hdiag_eval] at hf_test
    linarith
  let X : Matrix n n ℝ := m⁻¹ • X₀
  have hX_psd : X.PosSemidef := hX₀_psd.smul (inv_nonneg.mpr hm_pos.le)
  have hX_diag : ∀ i, X i i ≤ 1 := fun i ↦ by
    simp only [X, Matrix.smul_apply, smul_eq_mul]
    rw [inv_mul_le_one₀ hm_pos]
    exact Finset.le_sup' (fun j ↦ X₀ j j) (Finset.mem_univ i)
  have hX_val : t < ∑ i, ∑ j, M i j * X i j := by
    have hmul : ∑ i, ∑ j, M i j * X i j = m⁻¹ * ∑ i, ∑ j, M i j * X₀ i j := by
      simp only [X, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, hfM_eq, lt_inv_mul_iff₀ hm_pos]
    simpa only [mul_comm t m] using htm_lt
  have hle_sup := sum_sum_mul_le_symmQuadSDPSup M hX_psd hX_diag
  linarith

private lemma real_inner_gaussianL2_eq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E) :
    (∫ ω, ⟪u, ω⟫_ℝ * ⟪v, ω⟫_ℝ ∂stdGaussian E) = ⟪u, v⟫_ℝ := by
  have h1 : ⟪gaussianL2 u, gaussianL2 v⟫_ℝ = ⟪u, v⟫_ℝ := gaussianL2.inner_map_map u v
  rw [← h1, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [gaussianL2_ae_eq u, gaussianL2_ae_eq v] with ω hω₁ hω₂
  rw [hω₁, hω₂, Real.inner_apply, mul_comm]

private lemma integrable_mul_inner_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u v : E) :
    Integrable (fun ω ↦ ⟪u, ω⟫_ℝ * ⟪v, ω⟫_ℝ) (stdGaussian E) := by
  have hint : Integrable (fun ω ↦ ⟪gaussianL2 u ω, gaussianL2 v ω⟫_ℝ) (stdGaussian E) :=
    L2.integrable_inner (gaussianL2 u) (gaussianL2 v)
  refine hint.congr ?_
  filter_upwards [gaussianL2_ae_eq u, gaussianL2_ae_eq v] with ω hω₁ hω₂
  rw [hω₁, hω₂, Real.inner_apply, mul_comm]

private lemma memLp_sq_inner_stdGaussian (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (u : E) :
    MemLp (fun ω ↦ ⟪u, ω⟫_ℝ ^ 2) 2 (stdGaussian E) := by
  have h4 := memLp_inner_stdGaussian u 4 (by simp)
  have hsm : AEStronglyMeasurable (fun ω ↦ ⟪u, ω⟫_ℝ ^ 2) (stdGaussian E) :=
    ((innerSL ℝ u).continuous.pow 2).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hsm]
  have hint : Integrable (fun ω ↦ ⟪u, ω⟫_ℝ ^ 4) (stdGaussian E) := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      h4.integrable_norm_pow (by norm_num)
  refine hint.congr (Filter.Eventually.of_forall fun ω ↦ by ring)

private lemma integral_indicator_mul_sq_inner_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {B : Set E} (hB : MeasurableSet B) (hBmeas : (stdGaussian E).real B ≤ 1 / 16)
    {u : E} (hu : ‖u‖ ≤ 1) :
    (∫ ω, B.indicator (fun ω ↦ ⟪u, ω⟫_ℝ ^ 2) ω ∂stdGaussian E) ≤ 1 / 2 := by
  let μ := stdGaussian E
  let f₁ : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  let f₂ : E → ℝ := fun ω ↦ ⟪u, ω⟫_ℝ ^ 2
  have hf₁ : MemLp f₁ 2 μ :=
    MemLp.of_bound (Measurable.indicator measurable_const hB).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ B <;> simp [f₁, hω])
  have hf₂ : MemLp f₂ 2 μ := memLp_sq_inner_stdGaussian E u
  let F₁ : Lp ℝ 2 μ := hf₁.toLp f₁
  let F₂ : Lp ℝ 2 μ := hf₂.toLp f₂
  have hinner : ⟪F₁, F₂⟫_ℝ = ∫ ω, B.indicator (fun ω ↦ ⟪u, ω⟫_ℝ ^ 2) ω ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf₁.coeFn_toLp, hf₂.coeFn_toLp] with ω hω₁ hω₂
    rw [hω₁, hω₂, Real.inner_apply]
    by_cases hω : ω ∈ B <;> simp [f₁, f₂, hω]
  have hnorm₁ : ‖F₁‖ ≤ 1 / 4 := by
    have hsq : ‖F₁‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc (∫ ω, ‖F₁ ω‖ ^ 2 ∂μ) = ∫ ω, f₁ ω ^ 2 ∂μ := by
            apply integral_congr_ae
            filter_upwards [hf₁.coeFn_toLp] with ω hω
            rw [hω, Real.norm_eq_abs, sq_abs]
        _ = ∫ ω, B.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
            by_cases hω : ω ∈ B <;> simp [f₁, hω]
        _ = μ.real B := by
            rw [MeasureTheory.integral_indicator hB, MeasureTheory.setIntegral_const,
              smul_eq_mul, mul_one]
        _ ≤ 1 / 16 := hBmeas
        _ = (1 / 4 : ℝ) ^ 2 := by norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hnorm₂ : ‖F₂‖ ≤ 2 := by
    have hsq : ‖F₂‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq]
      calc (∫ ω, ‖F₂ ω‖ ^ 2 ∂μ) = ∫ ω, ⟪u, ω⟫_ℝ ^ 4 ∂μ := by
            apply integral_congr_ae
            filter_upwards [hf₂.coeFn_toLp] with ω hω
            rw [hω, Real.norm_eq_abs, sq_abs]
            simp only [f₂]; ring
        _ = 3 * ‖u‖ ^ 4 := integral_pow_four_inner_stdGaussian u
        _ ≤ 3 * 1 ^ 4 := by gcongr
        _ ≤ (2 : ℝ) ^ 2 := by norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  calc (∫ ω, B.indicator (fun ω ↦ ⟪u, ω⟫_ℝ ^ 2) ω ∂μ) = ⟪F₁, F₂⟫_ℝ := hinner.symm
    _ ≤ ‖F₁‖ * ‖F₂‖ := real_inner_le_norm F₁ F₂
    _ ≤ (1 / 4) * 2 := mul_le_mul hnorm₁ hnorm₂ (norm_nonneg _) (by norm_num)
    _ = 1 / 2 := by norm_num

private lemma symmQuadSDPSup_le_mul_log_aux (M : Matrix n n ℝ)
    (hM : M.IsSymm) (hn : 2 ≤ Fintype.card n) {t : ℝ} (ht : M.symmQuadSDPSup < t) :
    M.symmQuadSDPSup ≤ 3 * Real.pi ^ 2 * Real.log (Fintype.card n) * M.symmQuadCubeSup + t / 2 := by
  classical
  obtain ⟨y, hy0, hysum, hD⟩ := hM.exists_nonneg_diag_sub_posSemidef_of_symmQuadSDPSup_lt ht
  let N : ℕ := Fintype.card n
  have hN_ge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog_pos : 0 < Real.log N := Real.log_pos (by linarith)
  let T : ℝ := Real.sqrt (3 * Real.pi ^ 2 * Real.log N)
  have hT_sq : T ^ 2 = 3 * Real.pi ^ 2 * Real.log N := Real.sq_sqrt (by positivity)
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (by positivity)
  let E := EuclideanSpace ℝ (Fin N)
  borelize E
  let μ : Measure E := stdGaussian E
  rw [symmQuadSDPSup_le_iff]
  intro X hX hXdiag
  obtain ⟨v, hv, hgram⟩ := (posSemidef_and_diag_le_one_iff_exists_gram X).mp ⟨hX, hXdiag⟩
  let g : n → E → ℝ := fun i ω ↦ ⟪v i, ω⟫_ℝ
  let Bᵢ : n → Set E := fun i ↦ { ω | T ≤ |g i ω| }
  let B : Set E := ⋃ i, Bᵢ i
  let G : Set E := Bᶜ
  have hBᵢ_meas : ∀ i, MeasurableSet (Bᵢ i) := fun i ↦
    measurableSet_le measurable_const ((innerSL ℝ (v i)).continuous.abs.measurable)
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hBᵢ_meas
  have hG_meas : MeasurableSet G := hB_meas.compl
  have htail_i : ∀ i : n, μ.real (Bᵢ i) ≤ 2 / (N : ℝ) ^ 6 := fun i ↦ by
    have hmean : ∫ ω, g i ω ∂stdGaussian E = 0 := by
      simpa only [g, innerSL_apply_apply] using integral_strongDual_stdGaussian (innerSL ℝ (v i))
    have hlip : LipschitzWith 1 (g i) := (innerSL ℝ (v i)).lipschitzWith.weaken
      (by simpa [← NNReal.coe_le_coe, innerSL_apply_norm] using hv i)
    have hconc := hlip.measureReal_stdGaussian_setOf_le_abs_sub_integral_le hT_pos.le
    rw [hmean] at hconc
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one] at hconc
    have hexp : Real.exp (-2 * T ^ 2 / Real.pi ^ 2) = 1 / (N : ℝ) ^ 6 := by
      have harg : -2 * T ^ 2 / Real.pi ^ 2 = Real.log (((N : ℝ) ^ 6)⁻¹) := by
        rw [hT_sq, Real.log_inv, Real.log_pow]
        field_simp [Real.pi_ne_zero]
        ring
      rw [harg, Real.exp_log (by positivity), one_div]
    simpa only [Bᵢ, μ, hexp, mul_one_div] using hconc
  have hB_prob : μ.real B ≤ 1 / 16 := by
    calc μ.real B ≤ ∑ i : n, μ.real (Bᵢ i) := measureReal_iUnion_fintype_le Bᵢ
      _ ≤ ∑ _i : n, (2 : ℝ) / (N : ℝ) ^ 6 := Finset.sum_le_sum fun i _ ↦ htail_i i
      _ = 2 / (N : ℝ) ^ 5 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          change (N : ℝ) * (2 / (N : ℝ) ^ 6) = 2 / (N : ℝ) ^ 5
          field_simp [hN_pos.ne']
      _ ≤ 2 / (2 : ℝ) ^ 5 := by
          gcongr
      _ = 1 / 16 := by norm_num
  let h : n → E → ℝ := fun i ω ↦ G.indicator (g i) ω
  have hint_prod : ∀ i j, Integrable (fun ω ↦ g i ω * g j ω) μ :=
    fun i j ↦ integrable_mul_inner_stdGaussian E (v i) (v j)
  have hint_G : ∀ i j, Integrable (fun ω ↦ M i j * (h i ω * h j ω)) μ := fun i j ↦ by
    have heq : (fun ω ↦ M i j * (h i ω * h j ω)) =
        G.indicator (fun ω ↦ M i j * (g i ω * g j ω)) := by
      ext ω
      by_cases hω : ω ∈ G <;> simp [h, hω]
    rw [heq]
    exact ((hint_prod i j).const_mul (M i j)).indicator hG_meas
  have hint_B : ∀ i j, Integrable (B.indicator fun ω ↦ M i j * (g i ω * g j ω)) μ :=
    fun i j ↦ ((hint_prod i j).const_mul (M i j)).indicator hB_meas
  have hsplit : ∑ i, ∑ j, M i j * X i j =
      (∫ ω, ∑ i, ∑ j, M i j * (h i ω * h j ω) ∂μ) +
        (∫ ω, B.indicator (fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) ω ∂μ) := by
    have hsplit_ij : ∀ i j, M i j * X i j =
        (∫ ω, M i j * (h i ω * h j ω) ∂μ) +
          (∫ ω, B.indicator (fun ω ↦ M i j * (g i ω * g j ω)) ω ∂μ) := by
      intro i j
      rw [hgram i j, ← real_inner_gaussianL2_eq E (v i) (v j)]
      rw [← integral_add (hint_G i j) (hint_B i j), ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      by_cases hω : ω ∈ B
      · have hωG : ω ∉ G := fun hc ↦ hc hω
        simp only [g, h, Set.indicator_of_mem hω, Set.indicator_of_notMem hωG,
          mul_zero, zero_add]
      · have hωG : ω ∈ G := hω
        simp only [g, h, Set.indicator_of_notMem hω, Set.indicator_of_mem hωG, add_zero]
    simp_rw [hsplit_ij, Finset.sum_add_distrib]
    congr 1
    · rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_G i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum _ fun j _ ↦ hint_G i j).symm
    · have hind_sum :
          (fun ω ↦ B.indicator (fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) ω) =
            fun ω ↦ ∑ i, ∑ j, B.indicator (fun ω ↦ M i j * (g i ω * g j ω)) ω := by
        ext ω
        by_cases hω : ω ∈ B <;> simp [hω]
      rw [hind_sum, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_B i j]
      exact Finset.sum_congr rfl fun i _ ↦
        (integral_finsetSum _ fun j _ ↦ hint_B i j).symm
  have hgood_bound :
      (∫ ω, ∑ i, ∑ j, M i j * (h i ω * h j ω) ∂μ) ≤ T ^ 2 * M.symmQuadCubeSup := by
    have hint_good : Integrable (fun ω ↦ ∑ i, ∑ j, M i j * (h i ω * h j ω)) μ :=
      integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_G i j
    have hpt : ∀ ω, ∑ i, ∑ j, M i j * (h i ω * h j ω) ≤ T ^ 2 * M.symmQuadCubeSup := by
      intro ω
      by_cases hω : ω ∈ G
      · have hx : ∀ i, h i ω / T ∈ Set.Icc (-1 : ℝ) 1 := fun i ↦ by
          have hlt : |g i ω| < T := by
            by_contra hle
            push Not at hle
            exact hω (Set.mem_iUnion.mpr ⟨i, hle⟩)
          have habs : |h i ω / T| ≤ 1 := by
            rw [abs_div, abs_of_pos hT_pos, div_le_one hT_pos]
            simpa only [h, Set.indicator_of_mem hω] using hlt.le
          exact abs_le.mp habs
        have hfac : ∑ i, ∑ j, M i j * (h i ω * h j ω) =
            T ^ 2 * ∑ i, ∑ j, M i j * (h i ω / T) * (h j ω / T) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hT_pos.ne']
        rw [hfac]
        exact mul_le_mul_of_nonneg_left (sum_sum_mul_mul_le_symmQuadCubeSup M hx) (sq_nonneg _)
      · have hzero : ∀ i, h i ω = 0 := fun i ↦ Set.indicator_of_notMem hω _
        simp only [hzero, mul_zero, Finset.sum_const_zero]
        exact mul_nonneg (sq_nonneg _) M.symmQuadCubeSup_nonneg
    calc (∫ ω, ∑ i, ∑ j, M i j * (h i ω * h j ω) ∂μ)
        ≤ ∫ _ : E, T ^ 2 * M.symmQuadCubeSup ∂μ :=
          integral_mono hint_good (integrable_const _) hpt
      _ = T ^ 2 * M.symmQuadCubeSup := by simp
  have hbad_bound :
      (∫ ω, B.indicator (fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) ω ∂μ) ≤ t / 2 := by
    have hpt : ∀ ω, B.indicator (fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) ω ≤
        ∑ i, y i * B.indicator (fun ω ↦ g i ω ^ 2) ω := by
      intro ω
      have hquad : ∑ i, ∑ j, M i j * (g i ω * g j ω) ≤ ∑ i, y i * g i ω ^ 2 := by
        have h0 := hD.dotProduct_mulVec_nonneg (fun i ↦ g i ω)
        simp only [dotProduct, mulVec, star_trivial, Matrix.sub_apply, Matrix.diagonal_apply,
          sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte] at h0
        have hsum_eq : ∑ i, g i ω * (y i * g i ω - ∑ j, M i j * g j ω) =
            (∑ i, y i * g i ω ^ 2) - ∑ i, ∑ j, M i j * (g i ω * g j ω) := by
          simp_rw [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ by ring
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hsum_eq] at h0
        linarith
      by_cases hω : ω ∈ B
      · simp only [Set.indicator_of_mem hω]
        exact hquad
      · simp [hω]
    have hint_lhs : Integrable (B.indicator fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) μ := by
      have heq : (B.indicator fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) =
          fun ω ↦ ∑ i, ∑ j, B.indicator (fun ω ↦ M i j * (g i ω * g j ω)) ω := by
        ext ω
        by_cases hω : ω ∈ B <;> simp [hω]
      rw [heq]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_B i j
    have hint_term : ∀ i, Integrable (fun ω ↦ y i * B.indicator (fun ω ↦ g i ω ^ 2) ω) μ :=
      fun i ↦ (((by simpa only [sq] using hint_prod i i) :
        Integrable (fun ω ↦ g i ω ^ 2) μ).indicator hB_meas).const_mul (y i)
    calc (∫ ω, B.indicator (fun ω ↦ ∑ i, ∑ j, M i j * (g i ω * g j ω)) ω ∂μ)
        ≤ ∫ ω, ∑ i, y i * B.indicator (fun ω ↦ g i ω ^ 2) ω ∂μ :=
          integral_mono hint_lhs (integrable_finsetSum _ fun i _ ↦ hint_term i) hpt
      _ = ∑ i, y i * ∫ ω, B.indicator (fun ω ↦ g i ω ^ 2) ω ∂μ := by
          rw [integral_finsetSum _ fun i _ ↦ hint_term i]
          exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _
      _ ≤ ∑ i, y i * (1 / 2 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (integral_indicator_mul_sq_inner_le E hB_meas hB_prob (hv i)) (hy0 i)
      _ = (∑ i, y i) / 2 := by rw [← Finset.sum_mul]; ring
      _ ≤ t / 2 := by linarith
  rw [hsplit, hT_sq] at *
  linarith [hgood_bound, hbad_bound]

/-- **Symmetric Grothendieck inequality.** For any finite index type `n` with `2 ≤ Fintype.card n`
and any real symmetric matrix `M : Matrix n n ℝ`,
`M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n)`. -/
theorem symmQuadSDPSup_le_mul_log (M : Matrix n n ℝ) (hM : M.IsSymm)
    (hn : 2 ≤ Fintype.card n) :
    M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n) := by
  have hhalf : M.symmQuadSDPSup ≤
      3 * Real.pi ^ 2 * Real.log (Fintype.card n) * M.symmQuadCubeSup +
        M.symmQuadSDPSup / 2 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have haux := symmQuadSDPSup_le_mul_log_aux M hM hn
      (lt_add_of_pos_right M.symmQuadSDPSup (by positivity : 0 < 2 * ε))
    linarith
  have h6pi : M.symmQuadSDPSup ≤
      6 * Real.pi ^ 2 * M.symmQuadCubeSup * Real.log (Fintype.card n) := by
    linarith
  have hpi_sq : 6 * Real.pi ^ 2 ≤ 60 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi0 : 0 ≤ Real.pi := Real.pi_nonneg
    nlinarith
  have hN_ge : (2 : ℝ) ≤ (Fintype.card n : ℝ) := by exact_mod_cast hn
  have hlog_nonneg : 0 ≤ Real.log (Fintype.card n) := Real.log_nonneg (by linarith)
  have hprod_nonneg : 0 ≤ M.symmQuadCubeSup * Real.log (Fintype.card n) :=
    mul_nonneg M.symmQuadCubeSup_nonneg hlog_nonneg
  calc M.symmQuadSDPSup
      ≤ (6 * Real.pi ^ 2) * (M.symmQuadCubeSup * Real.log (Fintype.card n)) := by
        linarith
    _ ≤ 60 * (M.symmQuadCubeSup * Real.log (Fintype.card n)) :=
        mul_le_mul_of_nonneg_right hpi_sq hprod_nonneg
    _ = 60 * M.symmQuadCubeSup * Real.log (Fintype.card n) := by ring

/-- Existential universal-constant form of the symmetric Grothendieck inequality. -/
theorem exists_pos_symmQuadSDPSup_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n : Type*} [Fintype n], 2 ≤ Fintype.card n →
        ∀ (M : Matrix n n ℝ), M.IsSymm →
          M.symmQuadSDPSup ≤ C * M.symmQuadCubeSup * Real.log (Fintype.card n) :=
  ⟨60, by norm_num, fun hn M hM ↦ symmQuadSDPSup_le_mul_log M hM hn⟩

/-- **Sharpness of `2 ≤ Fintype.card n` at `n = 1`.** On `Fin 1`, the `1 × 1` all-ones matrix
has `symmQuadSDPSup = 1`, `symmQuadCubeSup = 1`, and `Real.log 1 = 0`, so no logarithmic bound
`M.symmQuadSDPSup ≤ C * M.symmQuadCubeSup * Real.log (Fintype.card (Fin 1))` can hold. -/
theorem not_symmQuadSDPSup_le_mul_log_fin_one :
    ∃ M : Matrix (Fin 1) (Fin 1) ℝ,
      M.IsSymm ∧ M.symmQuadSDPSup = 1 ∧ M.symmQuadCubeSup = 1 ∧
        ∀ C : ℝ, ¬ (M.symmQuadSDPSup ≤
          C * M.symmQuadCubeSup * Real.log (Fintype.card (Fin 1))) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  have hM : M.IsSymm := by ext i j; rfl
  have hsdp : M.symmQuadSDPSup = 1 := by
    have hM1 : M = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp [M]
    refine le_antisymm ?_ ?_
    · rw [symmQuadSDPSup_le_iff]
      intro X _ hdiag
      simpa [M] using hdiag 0
    · have h11 : ∑ i, ∑ j, M i j * M i j = 1 := by simp [M]
      have hpos : M.PosSemidef := hM1 ▸ PosSemidef.one
      have hdiag1 : ∀ i, M i i ≤ 1 := fun i ↦ by simp [M]
      exact h11 ▸ sum_sum_mul_le_symmQuadSDPSup M hpos hdiag1
  have hcube : M.symmQuadCubeSup = 1 := by
    refine le_antisymm ?_ ?_
    · rw [symmQuadCubeSup_le_iff]
      intro x hx
      have hx0 := hx 0
      have hsq : x 0 * x 0 ≤ 1 := by nlinarith [hx0.1, hx0.2]
      simpa [M] using hsq
    · simpa [M] using sum_sum_mul_mul_le_symmQuadCubeSup M (x := fun _ ↦ 1)
        (fun _ ↦ ⟨by norm_num, le_rfl⟩)
  refine ⟨M, hM, hsdp, hcube, fun C hle ↦ ?_⟩
  simp only [hsdp, hcube, Fintype.card_fin, Nat.cast_one, Real.log_one, mul_zero] at hle
  linarith

end SymmetricGrothendieck

/-! ### 4. Asymmetric Grothendieck Inequality, Cut-Surplus Application, and Witnesses -/

section AsymmetricAndCutSurplus

variable {n : Type*} [Fintype n]

/-- Symmetrizing `M` to `(1 / 2 : ℝ) • (M + Mᵀ)` preserves `symmQuadCubeSup`. -/
theorem symmQuadCubeSup_symmetrize (M : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).symmQuadCubeSup = M.symmQuadCubeSup := by
  have heq : ∀ x : n → ℝ,
      ∑ i, ∑ j, ((1 / 2 : ℝ) • (M + Mᵀ)) i j * x i * x j = ∑ i, ∑ j, M i j * x i * x j := by
    intro x
    have hswap : ∑ i, ∑ j, Mᵀ i j * x i * x j = ∑ i, ∑ j, M i j * x i * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [transpose_apply, mul_assoc, mul_comm (x j), ← mul_assoc]
    have hsplit : ∑ i, ∑ j, ((1 / 2 : ℝ) • (M + Mᵀ)) i j * x i * x j =
        (1 / 2 : ℝ) * (∑ i, ∑ j, M i j * x i * x j) +
          (1 / 2 : ℝ) * (∑ i, ∑ j, Mᵀ i j * x i * x j) := by
      simp_rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hswap]
    ring
  rw [symmQuadCubeSup_def, symmQuadCubeSup_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (heq x).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, heq x⟩

/-- Symmetrizing `M` to `(1 / 2 : ℝ) • (M + Mᵀ)` preserves `symmQuadSDPSup`. -/
theorem symmQuadSDPSup_symmetrize (M : Matrix n n ℝ) :
    ((1 / 2 : ℝ) • (M + Mᵀ)).symmQuadSDPSup = M.symmQuadSDPSup := by
  have heq : ∀ {X : Matrix n n ℝ}, X.IsSymm →
      ∑ i, ∑ j, ((1 / 2 : ℝ) • (M + Mᵀ)) i j * X i j = ∑ i, ∑ j, M i j * X i j := by
    intro X hXsym
    have hswap : ∑ i, ∑ j, Mᵀ i j * X i j = ∑ i, ∑ j, M i j * X i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [transpose_apply, hXsym.apply i j]
    have hsplit : ∑ i, ∑ j, ((1 / 2 : ℝ) • (M + Mᵀ)) i j * X i j =
        (1 / 2 : ℝ) * (∑ i, ∑ j, M i j * X i j) +
          (1 / 2 : ℝ) * (∑ i, ∑ j, Mᵀ i j * X i j) := by
      simp_rw [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, hswap]
    ring
  rw [symmQuadSDPSup_def, symmQuadSDPSup_def]
  congr 1
  ext r
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, (heq hX.1.1).symm⟩
  · rintro ⟨X, hX, rfl⟩
    exact ⟨X, hX, heq hX.1.1⟩

/-- **Asymmetric Grothendieck inequality.** For an arbitrary (not necessarily symmetric) real
matrix `M : Matrix n n ℝ` with `2 ≤ Fintype.card n`,
`M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n)`. -/
theorem symmQuadSDPSup_le_mul_log_of_asym (M : Matrix n n ℝ) (hn : 2 ≤ Fintype.card n) :
    M.symmQuadSDPSup ≤ 60 * M.symmQuadCubeSup * Real.log (Fintype.card n) := by
  have hsymm : ((1 / 2 : ℝ) • (M + Mᵀ)).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [← symmQuadSDPSup_symmetrize M, ← symmQuadCubeSup_symmetrize M]
  exact symmQuadSDPSup_le_mul_log _ hsymm hn

/-- **Cut-surplus Grothendieck inequality.** For any zero-diagonal matrix `A : Matrix n n ℝ` with
`2 ≤ Fintype.card n`, `A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log (Fintype.card n)`. -/
theorem sdpSurplus_le_mul_log (A : Matrix n n ℝ) (hdiag : ∀ i, A i i = 0)
    (hn : 2 ≤ Fintype.card n) :
    A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log (Fintype.card n) := by
  rw [sdpSurplus_eq_symmQuadSDPSup, cutSurplus_eq_symmQuadCubeSup A hdiag]
  exact symmQuadSDPSup_le_mul_log_of_asym _ hn

/-- Concrete `Fin 2` non-vacuity witness: the adjacency matrix of `K₂` satisfies
`0 < A.cutSurplus = 1 = A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log 2`. -/
theorem exists_cutSurplus_sdpSurplus_witness_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      A.IsSymm ∧ (∀ i, A i i = 0) ∧ 0 < A.cutSurplus ∧
        A.cutSurplus = 1 ∧ A.sdpSurplus = 1 ∧ A.cutSurplus ≤ A.sdpSurplus ∧
        A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log (Fintype.card (Fin 2)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = j then 0 else 1
  have hsym : A.IsSymm := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by simp [A]
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  have hcut_ge : 1 ≤ A.cutSurplus := by
    let x : Fin 2 → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else -1
    have hx : ∀ i, x i ∈ ({-1, 1} : Set ℝ) := fun i ↦ by
      fin_cases i <;> simp [x]
    have hval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j = 1 := by
      simp only [A, x, Fin.sum_univ_two, Matrix.of_apply, h0, h1]
      norm_num
    exact hval ▸ le_csSup (bddAbove_cutSurplus A) ⟨x, hx, rfl⟩
  have hsdp_le : A.sdpSurplus ≤ 1 := by
    rw [sdpSurplus_le_iff]
    intro X hX hXdiag
    have h01 : |X 0 1| ≤ 1 := hX.abs_apply_le_one hXdiag 0 1
    have hsymX : X 1 0 = X 0 1 := hX.isHermitian.apply 0 1
    have heval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j = -X 0 1 := by
      simp only [A, Fin.sum_univ_two, Matrix.of_apply, h0, h1, hsymX]
      norm_num
      ring
    rw [heval]
    linarith [(abs_le.mp h01).1]
  have hcut_eq : A.cutSurplus = 1 := le_antisymm (A.cutSurplus_le_sdpSurplus.trans hsdp_le) hcut_ge
  have hsdp_eq : A.sdpSurplus = 1 := le_antisymm hsdp_le (hcut_ge.trans A.cutSurplus_le_sdpSurplus)
  refine ⟨A, hsym, hdiag, by linarith, hcut_eq, hsdp_eq, A.cutSurplus_le_sdpSurplus,
    sdpSurplus_le_mul_log A hdiag (by decide)⟩

/-- Concrete `Fin 3` strict-gap witness: the adjacency matrix of `K₃` satisfies
`A.cutSurplus = 1 < 3 / 2 ≤ A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log 3`. -/
theorem exists_cutSurplus_lt_sdpSurplus_witness_fin_three :
    ∃ A : Matrix (Fin 3) (Fin 3) ℝ,
      A.IsSymm ∧ (∀ i, A i i = 0) ∧ A.cutSurplus = 1 ∧ 3 / 2 ≤ A.sdpSurplus ∧
        A.cutSurplus < A.sdpSurplus ∧
        A.sdpSurplus ≤ 60 * A.cutSurplus * Real.log (Fintype.card (Fin 3)) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = j then 0 else 1
  have hsym : A.IsSymm := by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.of_apply, eq_comm]
  have hdiag : ∀ i, A i i = 0 := fun i ↦ by simp [A]
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  have hcut_le : A.cutSurplus ≤ 1 := by
    rw [cutSurplus_le_iff]
    intro x hx
    have hsq : ∀ i, x i * x i = 1 := fun i ↦ by
      have hi := hx i
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
      rcases hi with h | h <;> rw [h] <;> norm_num
    have hval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j =
        (3 - (x 0 + x 1 + x 2) ^ 2) / 2 := by
      simp only [A, Fin.sum_univ_three, Matrix.of_apply, h0, h1, h2]
      norm_num
      linarith [hsq 0, hsq 1, hsq 2]
    have hsum_abs : 1 ≤ |x 0 + x 1 + x 2| := by
      have hx0 := hx 0
      have hx1 := hx 1
      have hx2 := hx 2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx0 hx1 hx2
      rcases hx0 with h0' | h0' <;> rcases hx1 with h1' | h1' <;>
        rcases hx2 with h2' | h2' <;> simp only [h0', h1', h2'] <;> norm_num
    have hsum_sq : 1 ≤ (x 0 + x 1 + x 2) ^ 2 := by
      simpa only [one_pow, sq_abs] using pow_le_pow_left₀ zero_le_one hsum_abs 2
    rw [hval]
    linarith
  have hcut_ge : 1 ≤ A.cutSurplus := by
    let x : Fin 3 → ℝ := ![1, 1, -1]
    have hx : ∀ i, x i ∈ ({-1, 1} : Set ℝ) := fun i ↦ by
      fin_cases i <;> simp [x]
    have hval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * x i * x j = 1 := by
      simp only [A, x, Fin.sum_univ_three, Matrix.of_apply, h0, h1, h2,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    exact hval ▸ le_csSup (bddAbove_cutSurplus A) ⟨x, hx, rfl⟩
  have hcut_eq : A.cutSurplus = 1 := le_antisymm hcut_le hcut_ge
  have hsdp_ge : 3 / 2 ≤ A.sdpSurplus := by
    let X : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦ if (i : ℕ) = j then 1 else -(1 / 2 : ℝ)
    let B : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of fun r i ↦
      if (r : ℕ) = 0 then
        (if (i : ℕ) = 0 then 1 else -(1 / 2 : ℝ))
      else
        (if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then Real.sqrt 3 / 2 else -(Real.sqrt 3 / 2))
    have hb0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have hb1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    have hX_eq : X = Bᵀ * B := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      fin_cases i <;> fin_cases j <;>
        simp only [X, B, Matrix.of_apply, Matrix.transpose_apply, hb0, hb1] <;>
        norm_num <;>
        linarith
    have hX_psd : X.PosSemidef := by
      rw [hX_eq]
      exact posSemidef_conjTranspose_mul_self B
    have hX_diag : ∀ i, X i i ≤ 1 := fun i ↦ by simp [X]
    have hval : -(1 / 2 : ℝ) * ∑ i, ∑ j, A i j * X i j = 3 / 2 := by
      simp only [A, X, Fin.sum_univ_three, Matrix.of_apply, h0, h1, h2]
      norm_num
    exact hval ▸ le_csSup (bddAbove_sdpSurplus A) ⟨X, ⟨hX_psd, hX_diag⟩, rfl⟩
  refine ⟨A, hsym, hdiag, hcut_eq, hsdp_ge, by linarith,
    sdpSurplus_le_mul_log A hdiag (by decide)⟩

end AsymmetricAndCutSurplus

end

end Matrix
